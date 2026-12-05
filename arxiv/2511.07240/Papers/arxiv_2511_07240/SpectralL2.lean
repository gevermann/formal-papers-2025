module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Masyutka, Mikhail Moklyachuk,
   Maria Sidei, "Interpolation Problem for Multidimensional Stationary Processes with Missing
   Observations", arXiv:2511.07240, https://arxiv.org/abs/2511.07240. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07240.Defs

/-!
# Weighted Spectral $L_2(W)$ Space and Sesquilinear Quadratic Form Geometry

Sesquilinear matrix quadratic form identities, Cauchy–Schwarz bounds, row-matrix congruence,
and inner-product / norm-squared calculus in the weighted spectral Hilbert space $L_2(W)$ for
Masyutka, Moklyachuk, and Sidei, *Interpolation Problem for Multidimensional Stationary
Processes with Missing Observations* (`arXiv:2511.07240`, *Stat. Optim. Inf. Comput.* 7 (2019),
118–136).

## Main declarations

* `quadForm_conjTranspose`, `quadForm_hermitian_symm`, `quadForm_hermitian_im_eq_zero`,
  `quadForm_hermitian_add_re`, `quadForm_hermitian_sub_re`: conjugate symmetry and real-part
  polarization identities for $u^\top M \overline{v}$.
* `quadForm_posSemidef_nonneg`, `quadForm_posSemidef_cauchy_schwarz`,
  `quadForm_posSemidef_norm_le_half_add`: positive-semidefiniteness, Cauchy–Schwarz inequality, and
  AM–GM bound for $u^\top M \overline{v}$.
* `vecMulRow`, `vecMulRow_apply`, `quadForm_vecMulRow`: row-vector multiplication and matrix
  congruence $(u^\top B_1) M \overline{(v^\top B_2)} = u^\top (B_1 M B_2^*) \overline{v}$.
* `integrable_quadForm_of_inSpectralL2`, `inSpectralL2_zero`, `InSpectralL2.add`,
  `InSpectralL2.smul`, `InSpectralL2.sub`, `inSpectralL2_add_iff_left_right`: vector-space closure
  and integrability in $L_2(W)$.
* `spectralWeightedNormSq_nonneg`, `spectralWeightedNormSq_eq_inner_re`,
  `spectralWeightedInner_sub_left`, `spectralWeightedInner_smul_right`,
  `spectralWeightedNormSq_add`, `spectralWeightedNormSq_sub`, `norm_spectralWeightedInner_le`:
  inner-product and norm-squared geometry in $L_2(W)$.

## Source correspondence

Corresponds to `ArXiv-SOIC-2018-mult-int-proc.tex`
(`arXiv:2511.07240`), Section 2 (definition of $L_2(F + G)$ and $\Delta(h; F, G)$).
-/

public section

open Complex ComplexConjugate Filter MeasureTheory
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2511_07240

section QuadraticFormGeometry

/-- Helper pulling `(2 * Real.pi)⁻¹` outside `Complex.re`. -/
private lemma inv_two_pi_mul_re (z : ℂ) :
    (((2 * Real.pi)⁻¹ : ℂ) * z).re = (2 * Real.pi)⁻¹ * z.re := by
  have h : ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.re_ofReal_mul]

/-- Helper commuting `Complex.re` with Bochner integration over `ℝ`. -/
private lemma complex_re_integral {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ lam : ℝ, f lam).re = ∫ lam : ℝ, (f lam).re :=
  (integral_re hf).symm

/-- Row-vector right multiplication $(u^\top B)_j = \sum_i u_i B_{ij}$. -/
@[expose] def vecMulRow {ι : Type*} [Fintype ι] (u : ι → ℂ) (B : Matrix ι ι ℂ) : ι → ℂ :=
  fun j ↦ ∑ i : ι, u i * B i j

@[simp]
lemma vecMulRow_apply {ι : Type*} [Fintype ι] (u : ι → ℂ) (B : Matrix ι ι ℂ) (j : ι) :
    vecMulRow u B j = ∑ i : ι, u i * B i j := rfl

variable {ι : Type*} [Fintype ι]

/-- Conjugate symmetry of the sesquilinear quadratic form:
$\overline{u^\top M \overline{v}} = v^\top M^* \overline{u}$. -/
theorem quadForm_conjTranspose (M : Matrix ι ι ℂ) (u v : ι → ℂ) :
    star (quadForm M u v) = quadForm Mᴴ v u := by
  simp only [quadForm_def, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- For a Hermitian matrix $M$, $\overline{u^\top M \overline{v}} = v^\top M \overline{u}$. -/
theorem quadForm_hermitian_symm {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (u v : ι → ℂ) :
    star (quadForm M u v) = quadForm M v u := by
  rw [quadForm_conjTranspose, hM.eq]

/-- For a Hermitian matrix $M$, $u^\top M \overline{u}$ has zero imaginary part. -/
theorem quadForm_hermitian_im_eq_zero {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (u : ι → ℂ) :
    (quadForm M u u).im = 0 :=
  Complex.conj_eq_iff_im.mp (quadForm_hermitian_symm hM u u)

/-- Real-part expansion of $u^\top M \overline{u}$ at $u + v$ for Hermitian $M$. -/
theorem quadForm_hermitian_add_re {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (u v : ι → ℂ) :
    (quadForm M (u + v) (u + v)).re =
      (quadForm M u u).re + 2 * (quadForm M u v).re + (quadForm M v v).re := by
  have hexp : quadForm M (u + v) (u + v) =
      quadForm M u u + quadForm M u v + quadForm M v u + quadForm M v v := by
    rw [quadForm_add_left, quadForm_add_right, quadForm_add_right]; ring
  have hsym : (quadForm M v u).re = (quadForm M u v).re := by
    rw [← quadForm_hermitian_symm hM u v, Complex.star_def, Complex.conj_re]
  rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, hsym]; ring

/-- Real-part expansion of $u^\top M \overline{u}$ at $u - v$ for Hermitian $M$. -/
theorem quadForm_hermitian_sub_re {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (u v : ι → ℂ) :
    (quadForm M (u - v) (u - v)).re =
      (quadForm M u u).re - 2 * (quadForm M u v).re + (quadForm M v v).re := by
  have hexp : quadForm M (u - v) (u - v) =
      quadForm M u u - quadForm M u v - quadForm M v u + quadForm M v v := by
    rw [quadForm_sub_left, quadForm_sub_right, quadForm_sub_right]; ring
  have hsym : (quadForm M v u).re = (quadForm M u v).re := by
    rw [← quadForm_hermitian_symm hM u v, Complex.star_def, Complex.conj_re]
  rw [hexp, Complex.add_re, Complex.sub_re, Complex.sub_re, hsym]; ring

/-- Nonnegativity of $\mathrm{Re}(u^\top M \overline{u})$ for positive-semidefinite $M$. -/
theorem quadForm_posSemidef_nonneg {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (u : ι → ℂ) :
    0 ≤ (quadForm M u u).re := by
  have hdot : quadForm M u u = star (star u) ⬝ᵥ (M *ᵥ star u) := by
    simp only [quadForm_def, dotProduct, Matrix.mulVec, Pi.star_apply, star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hdot]
  exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (star u))).1

/-- Cauchy–Schwarz inequality $|u^\top M \overline{v}|^2 \le \mathrm{Re}(u^\top M \overline{u})
\cdot \mathrm{Re}(v^\top M \overline{v})$ for positive-semidefinite $M$. -/
theorem quadForm_posSemidef_cauchy_schwarz {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (u v : ι → ℂ) :
    ‖quadForm M u v‖ ^ 2 ≤ (quadForm M u u).re * (quadForm M v v).re := by
  set z : ℂ := quadForm M u v
  set a : ℝ := (quadForm M u u).re
  set b : ℝ := (quadForm M v v).re
  have ha : 0 ≤ a := quadForm_posSemidef_nonneg hM u
  have hb : 0 ≤ b := quadForm_posSemidef_nonneg hM v
  by_cases hz : z = 0
  · simp [hz, mul_nonneg ha hb]
  · set ω : ℂ := z / (‖z‖ : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      simp [ω, norm_real, div_self (norm_ne_zero_iff.mpr hz)]
    have hω_mul : star ω * ω = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hω_norm]; norm_num
    have hinner_ω : quadForm M u (ω • v) = (‖z‖ : ℂ) := by
      rw [quadForm_smul_right]
      have hstarω : star ω = (‖z‖ : ℂ) / z := by
        simp only [ω, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)) hz,
          Complex.conj_mul', sq]
      rw [hstarω]
      exact div_mul_cancel₀ _ hz
    have hdiag_ω : (quadForm M (ω • v) (ω • v)).re = b := by
      rw [quadForm_smul_left, quadForm_smul_right, ← mul_assoc, mul_comm ω (star ω), hω_mul,
        one_mul]
    have hdiag_t (t : ℝ) : (quadForm M ((t : ℂ) • (ω • v)) ((t : ℂ) • (ω • v))).re = t ^ 2 * b := by
      rw [quadForm_smul_left, quadForm_smul_right, Complex.star_def, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, hdiag_ω]
      ring
    have hquad_real : ∀ t : ℝ, 0 ≤ a + 2 * t * ‖z‖ + t ^ 2 * b := by
      intro t
      have hnn := quadForm_posSemidef_nonneg hM (u + (t : ℂ) • (ω • v))
      rw [quadForm_hermitian_add_re hM.isHermitian, quadForm_smul_right, hinner_ω, hdiag_t] at hnn
      have h1 : ((t : ℂ) * (‖z‖ : ℂ)).re = t * ‖z‖ := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [Complex.star_def, Complex.conj_ofReal, h1] at hnn
      linarith
    by_cases hb0 : b = 0
    · by_contra hgt
      push Not at hgt
      rw [hb0, mul_zero] at hgt
      have hznz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hneg := hquad_real (-(a + 1) / (2 * ‖z‖))
      have hcalc : a + 2 * (-(a + 1) / (2 * ‖z‖)) * ‖z‖ + (-(a + 1) / (2 * ‖z‖)) ^ 2 * b = -1 := by
        rw [hb0]; field_simp [hznz.ne']; ring
      linarith
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hneg := hquad_real (-‖z‖ / b)
      have hcalc : a + 2 * (-‖z‖ / b) * ‖z‖ + (-‖z‖ / b) ^ 2 * b = (a * b - ‖z‖ ^ 2) / b := by
        field_simp [hb_pos.ne']; ring
      rw [hcalc, le_div_iff₀ hb_pos, zero_mul] at hneg
      linarith

/-- AM–GM bound $|u^\top M \overline{v}| \le \frac{1}{2}(\mathrm{Re}(u^\top M \overline{u}) +
\mathrm{Re}(v^\top M \overline{v}))$ for positive-semidefinite $M$. -/
theorem quadForm_posSemidef_norm_le_half_add {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (u v : ι → ℂ) :
    ‖quadForm M u v‖ ≤ ((quadForm M u u).re + (quadForm M v v).re) / 2 := by
  have hcs := quadForm_posSemidef_cauchy_schwarz hM u v
  have ha : 0 ≤ (quadForm M u u).re := quadForm_posSemidef_nonneg hM u
  have hb : 0 ≤ (quadForm M v v).re := quadForm_posSemidef_nonneg hM v
  have hdiff : 0 ≤ ((quadForm M u u).re - (quadForm M v v).re) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (quadForm M u v), ha, hb]

/-- Matrix congruence identity for row multiplication:
$(u^\top B_1) M \overline{(v^\top B_2)} = u^\top (B_1 M B_2^*) \overline{v}$. -/
theorem quadForm_vecMulRow (M B₁ B₂ : Matrix ι ι ℂ) (u v : ι → ℂ) :
    quadForm M (vecMulRow u B₁) (vecMulRow v B₂) = quadForm (B₁ * M * B₂ᴴ) u v := by
  simp only [quadForm_def, vecMulRow_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine (Finset.sum_congr rfl fun _ _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Any two elements of $L_2(W)$ have integrable cross-quadratic form. -/
theorem integrable_quadForm_of_inSpectralL2 {W : ℝ → Matrix ι ι ℂ}
    (hW : IsSpectralDensityMatrix W) {h₁ h₂ : ℝ → ι → ℂ}
    (hh₁ : InSpectralL2 W h₁) (hh₂ : InSpectralL2 W h₂) :
    Integrable (fun lam : ℝ ↦ quadForm (W lam) (h₁ lam) (h₂ lam)) := by
  rw [inSpectralL2_iff] at hh₁ hh₂
  have hmeas : AEStronglyMeasurable (fun lam : ℝ ↦ quadForm (W lam) (h₁ lam) (h₂ lam)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
        ((hh₁.1 k).aestronglyMeasurable.mul (hW.integrable k l).1).mul
          (hh₂.1 l).aestronglyMeasurable.star
  refine ((hh₁.2.add hh₂.2).div_const 2).mono' hmeas (Filter.Eventually.of_forall fun lam ↦ ?_)
  exact quadForm_posSemidef_norm_le_half_add (hW.posSemidef lam) (h₁ lam) (h₂ lam)

/-- Zero belongs to $L_2(W)$. -/
theorem inSpectralL2_zero (W : ℝ → Matrix ι ι ℂ) : InSpectralL2 W 0 := by
  rw [inSpectralL2_iff]
  exact ⟨fun _ ↦ measurable_const, by simp⟩

/-- $L_2(W)$ is closed under addition. -/
theorem InSpectralL2.add {W : ℝ → Matrix ι ι ℂ} (hW : IsSpectralDensityMatrix W)
    {h₁ h₂ : ℝ → ι → ℂ} (hh₁ : InSpectralL2 W h₁) (hh₂ : InSpectralL2 W h₂) :
    InSpectralL2 W (h₁ + h₂) := by
  have hcross := integrable_quadForm_of_inSpectralL2 hW hh₁ hh₂
  rw [inSpectralL2_iff] at hh₁ hh₂ ⊢
  refine ⟨fun k ↦ (hh₁.1 k).add (hh₂.1 k), ?_⟩
  have heq : (fun lam : ℝ ↦ (quadForm (W lam) ((h₁ + h₂) lam) ((h₁ + h₂) lam)).re) =
      fun lam : ℝ ↦ (quadForm (W lam) (h₁ lam) (h₁ lam)).re +
        2 * (quadForm (W lam) (h₁ lam) (h₂ lam)).re +
        (quadForm (W lam) (h₂ lam) (h₂ lam)).re := by
    funext lam; exact quadForm_hermitian_add_re (hW.posSemidef lam).isHermitian (h₁ lam) (h₂ lam)
  rw [heq]
  exact (hh₁.2.add (hcross.re.const_mul 2)).add hh₂.2

/-- $L_2(W)$ is closed under scalar multiplication. -/
theorem InSpectralL2.smul {W : ℝ → Matrix ι ι ℂ} (c : ℂ) {h : ℝ → ι → ℂ} (hh : InSpectralL2 W h) :
    InSpectralL2 W (c • h) := by
  rw [inSpectralL2_iff] at hh ⊢
  refine ⟨fun k ↦ (hh.1 k).const_mul c, ?_⟩
  have heq : (fun lam : ℝ ↦ (quadForm (W lam) ((c • h) lam) ((c • h) lam)).re) =
      fun lam : ℝ ↦ ‖c‖ ^ 2 * (quadForm (W lam) (h lam) (h lam)).re := by
    funext lam
    rw [Pi.smul_apply, quadForm_smul_left, quadForm_smul_right, ← mul_assoc,
      Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [heq]
  exact hh.2.const_mul (‖c‖ ^ 2)

/-- $L_2(W)$ is closed under subtraction. -/
theorem InSpectralL2.sub {W : ℝ → Matrix ι ι ℂ} (hW : IsSpectralDensityMatrix W)
    {h₁ h₂ : ℝ → ι → ℂ} (hh₁ : InSpectralL2 W h₁) (hh₂ : InSpectralL2 W h₂) :
    InSpectralL2 W (h₁ - h₂) := by
  have hneg : h₁ - h₂ = h₁ + (-1 : ℂ) • h₂ := by ext lam k; simp [sub_eq_add_neg]
  rw [hneg]
  exact hh₁.add hW (hh₂.smul (-1))

/-- For spectral densities $F, G$, $h \in L_2(F + G)$ iff $h \in L_2(F)$ and $h \in L_2(G)$. -/
theorem inSpectralL2_add_iff_left_right {F G : ℝ → Matrix ι ι ℂ}
    (hF : IsSpectralDensityMatrix F) (hG : IsSpectralDensityMatrix G) (h : ℝ → ι → ℂ) :
    InSpectralL2 (fun lam ↦ F lam + G lam) h ↔ InSpectralL2 F h ∧ InSpectralL2 G h := by
  rw [inSpectralL2_iff, inSpectralL2_iff, inSpectralL2_iff]
  constructor
  · rintro ⟨hm, hint⟩
    have hF_le : ∀ lam, 0 ≤ (quadForm (F lam) (h lam) (h lam)).re := fun lam ↦
      quadForm_posSemidef_nonneg (hF.posSemidef lam) (h lam)
    have hG_le : ∀ lam, 0 ≤ (quadForm (G lam) (h lam) (h lam)).re := fun lam ↦
      quadForm_posSemidef_nonneg (hG.posSemidef lam) (h lam)
    have hsum : ∀ lam, (quadForm (F lam + G lam) (h lam) (h lam)).re =
        (quadForm (F lam) (h lam) (h lam)).re +
          (quadForm (G lam) (h lam) (h lam)).re := fun lam ↦ by
      rw [quadForm_add_matrix, Complex.add_re]
    have hmF : AEStronglyMeasurable (fun lam ↦ (quadForm (F lam) (h lam) (h lam)).re) :=
      Complex.continuous_re.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
            ((hm k).aestronglyMeasurable.mul (hF.integrable k l).1).mul
              (hm l).aestronglyMeasurable.star)
    have hmG : AEStronglyMeasurable (fun lam ↦ (quadForm (G lam) (h lam) (h lam)).re) :=
      Complex.continuous_re.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
            ((hm k).aestronglyMeasurable.mul (hG.integrable k l).1).mul
              (hm l).aestronglyMeasurable.star)
    refine ⟨⟨hm, hint.mono' hmF (Filter.Eventually.of_forall fun lam ↦ ?_)⟩,
      ⟨hm, hint.mono' hmG (Filter.Eventually.of_forall fun lam ↦ ?_)⟩⟩
    · rw [Real.norm_of_nonneg (hF_le lam), hsum lam]; linarith [hG_le lam]
    · rw [Real.norm_of_nonneg (hG_le lam), hsum lam]; linarith [hF_le lam]
  · rintro ⟨⟨hm, hintF⟩, ⟨_, hintG⟩⟩
    refine ⟨hm, ?_⟩
    have hsum : (fun lam ↦ (quadForm (F lam + G lam) (h lam) (h lam)).re) =
        fun lam ↦ (quadForm (F lam) (h lam) (h lam)).re +
          (quadForm (G lam) (h lam) (h lam)).re := by
      funext lam; rw [quadForm_add_matrix, Complex.add_re]
    rw [hsum]
    exact hintF.add hintG

/-- Nonnegativity of `spectralWeightedNormSq` for a spectral density matrix $W$. -/
theorem spectralWeightedNormSq_nonneg {W : ℝ → Matrix ι ι ℂ}
    (hW : IsSpectralDensityMatrix W) (h : ℝ → ι → ℂ) :
    0 ≤ spectralWeightedNormSq W h := by
  rw [spectralWeightedNormSq_def]
  exact mul_nonneg (by positivity)
    (integral_nonneg fun lam ↦ quadForm_posSemidef_nonneg (hW.posSemidef lam) (h lam))

/-- Relation `spectralWeightedNormSq W h = (spectralWeightedInner W h h).re` in $L_2(W)$. -/
theorem spectralWeightedNormSq_eq_inner_re {W : ℝ → Matrix ι ι ℂ}
    (hW : IsSpectralDensityMatrix W) {h : ℝ → ι → ℂ} (hh : InSpectralL2 W h) :
    spectralWeightedNormSq W h = (spectralWeightedInner W h h).re := by
  rw [spectralWeightedNormSq_def, spectralWeightedInner_def, inv_two_pi_mul_re,
    complex_re_integral (integrable_quadForm_of_inSpectralL2 hW hh hh)]

/-- Subtractivity of `spectralWeightedInner` in the first argument. -/
theorem spectralWeightedInner_sub_left {W : ℝ → Matrix ι ι ℂ}
    (hW : IsSpectralDensityMatrix W) {h₁ h₂ g : ℝ → ι → ℂ}
    (hh₁ : InSpectralL2 W h₁) (hh₂ : InSpectralL2 W h₂) (hg : InSpectralL2 W g) :
    spectralWeightedInner W (h₁ - h₂) g =
      spectralWeightedInner W h₁ g - spectralWeightedInner W h₂ g := by
  rw [spectralWeightedInner_def, spectralWeightedInner_def, spectralWeightedInner_def]
  have heq : (fun lam ↦ quadForm (W lam) ((h₁ - h₂) lam) (g lam)) =
      fun lam ↦ quadForm (W lam) (h₁ lam) (g lam) - quadForm (W lam) (h₂ lam) (g lam) := by
    funext lam; exact quadForm_sub_left (W lam) (h₁ lam) (h₂ lam) (g lam)
  rw [heq, integral_sub (integrable_quadForm_of_inSpectralL2 hW hh₁ hg)
    (integrable_quadForm_of_inSpectralL2 hW hh₂ hg), mul_sub]

/-- Conjugate homogeneity of `spectralWeightedInner` in the second argument. -/
theorem spectralWeightedInner_smul_right {W : ℝ → Matrix ι ι ℂ}
    (c : ℂ) (h g : ℝ → ι → ℂ) :
    spectralWeightedInner W h (c • g) = star c * spectralWeightedInner W h g := by
  rw [spectralWeightedInner_def, spectralWeightedInner_def]
  have heq : (fun lam ↦ quadForm (W lam) (h lam) ((c • g) lam)) =
      fun lam ↦ star c * quadForm (W lam) (h lam) (g lam) := by
    funext lam; exact quadForm_smul_right (W lam) c (h lam) (g lam)
  rw [heq, integral_const_mul]; ring

/-- Quadratic expansion of `spectralWeightedNormSq W (h₁ + h₂)` in $L_2(W)$. -/
theorem spectralWeightedNormSq_add {W : ℝ → Matrix ι ι ℂ}
    (hW : IsSpectralDensityMatrix W) {h₁ h₂ : ℝ → ι → ℂ}
    (hh₁ : InSpectralL2 W h₁) (hh₂ : InSpectralL2 W h₂) :
    spectralWeightedNormSq W (h₁ + h₂) =
      spectralWeightedNormSq W h₁ + 2 * (spectralWeightedInner W h₁ h₂).re +
        spectralWeightedNormSq W h₂ := by
  have hcross := integrable_quadForm_of_inSpectralL2 hW hh₁ hh₂
  have hcross_re : Integrable (fun lam : ℝ ↦ (quadForm (W lam) (h₁ lam) (h₂ lam)).re) :=
    hcross.re
  rw [inSpectralL2_iff] at hh₁ hh₂
  rw [spectralWeightedNormSq_def, spectralWeightedNormSq_def, spectralWeightedNormSq_def,
    spectralWeightedInner_def, inv_two_pi_mul_re, complex_re_integral hcross]
  have heq : (fun lam ↦ (quadForm (W lam) ((h₁ + h₂) lam) ((h₁ + h₂) lam)).re) =
      fun lam ↦ (quadForm (W lam) (h₁ lam) (h₁ lam)).re +
        2 * (quadForm (W lam) (h₁ lam) (h₂ lam)).re +
        (quadForm (W lam) (h₂ lam) (h₂ lam)).re := by
    funext lam; exact quadForm_hermitian_add_re (hW.posSemidef lam).isHermitian (h₁ lam) (h₂ lam)
  have hint1 : Integrable (fun lam : ℝ ↦ (quadForm (W lam) (h₁ lam) (h₁ lam)).re +
      2 * (quadForm (W lam) (h₁ lam) (h₂ lam)).re) :=
    hh₁.2.add (hcross_re.const_mul 2)
  rw [heq, integral_add hint1 hh₂.2, integral_add hh₁.2 (hcross_re.const_mul 2), integral_const_mul]
  ring

/-- Quadratic expansion of `spectralWeightedNormSq W (h₁ - h₂)` in $L_2(W)$. -/
theorem spectralWeightedNormSq_sub {W : ℝ → Matrix ι ι ℂ}
    (hW : IsSpectralDensityMatrix W) {h₁ h₂ : ℝ → ι → ℂ}
    (hh₁ : InSpectralL2 W h₁) (hh₂ : InSpectralL2 W h₂) :
    spectralWeightedNormSq W (h₁ - h₂) =
      spectralWeightedNormSq W h₁ - 2 * (spectralWeightedInner W h₁ h₂).re +
        spectralWeightedNormSq W h₂ := by
  have hcross := integrable_quadForm_of_inSpectralL2 hW hh₁ hh₂
  have hcross_re : Integrable (fun lam : ℝ ↦ (quadForm (W lam) (h₁ lam) (h₂ lam)).re) :=
    hcross.re
  rw [inSpectralL2_iff] at hh₁ hh₂
  rw [spectralWeightedNormSq_def, spectralWeightedNormSq_def, spectralWeightedNormSq_def,
    spectralWeightedInner_def, inv_two_pi_mul_re, complex_re_integral hcross]
  have heq : (fun lam ↦ (quadForm (W lam) ((h₁ - h₂) lam) ((h₁ - h₂) lam)).re) =
      fun lam ↦ (quadForm (W lam) (h₁ lam) (h₁ lam)).re -
        2 * (quadForm (W lam) (h₁ lam) (h₂ lam)).re +
        (quadForm (W lam) (h₂ lam) (h₂ lam)).re := by
    funext lam; exact quadForm_hermitian_sub_re (hW.posSemidef lam).isHermitian (h₁ lam) (h₂ lam)
  have hint1 : Integrable (fun lam : ℝ ↦ (quadForm (W lam) (h₁ lam) (h₁ lam)).re -
      2 * (quadForm (W lam) (h₁ lam) (h₂ lam)).re) :=
    hh₁.2.sub (hcross_re.const_mul 2)
  rw [heq, integral_add hint1 hh₂.2, integral_sub hh₁.2 (hcross_re.const_mul 2), integral_const_mul]
  ring

/-- Cauchy–Schwarz inequality for `spectralWeightedInner` in $L_2(W)$. -/
theorem norm_spectralWeightedInner_le {W : ℝ → Matrix ι ι ℂ}
    (hW : IsSpectralDensityMatrix W) {h₁ h₂ : ℝ → ι → ℂ}
    (hh₁ : InSpectralL2 W h₁) (hh₂ : InSpectralL2 W h₂) :
    ‖spectralWeightedInner W h₁ h₂‖ ≤
      Real.sqrt (spectralWeightedNormSq W h₁) * Real.sqrt (spectralWeightedNormSq W h₂) := by
  set z : ℂ := spectralWeightedInner W h₁ h₂
  set a : ℝ := spectralWeightedNormSq W h₁
  set b : ℝ := spectralWeightedNormSq W h₂
  have ha : 0 ≤ a := spectralWeightedNormSq_nonneg hW h₁
  have hb : 0 ≤ b := spectralWeightedNormSq_nonneg hW h₂
  by_cases hz : z = 0
  · simp [hz, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  · set ω : ℂ := z / (‖z‖ : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      simp [ω, norm_real, div_self (norm_ne_zero_iff.mpr hz)]
    have hω_mul : star ω * ω = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hω_norm]; norm_num
    have hinner_ω : spectralWeightedInner W h₁ (ω • h₂) = (‖z‖ : ℂ) := by
      rw [spectralWeightedInner_smul_right]
      have hstarω : star ω = (‖z‖ : ℂ) / z := by
        simp only [ω, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)) hz,
          Complex.conj_mul', sq]
      rw [hstarω]
      exact div_mul_cancel₀ _ hz
    have hsmul_norm : ∀ (c : ℂ) (g : ℝ → ι → ℂ),
        spectralWeightedNormSq W (c • g) = ‖c‖ ^ 2 * spectralWeightedNormSq W g := by
      intro c g
      rw [spectralWeightedNormSq_def, spectralWeightedNormSq_def]
      have heq : (fun lam ↦ (quadForm (W lam) ((c • g) lam) ((c • g) lam)).re) =
          fun lam ↦ ‖c‖ ^ 2 * (quadForm (W lam) (g lam) (g lam)).re := by
        funext lam
        rw [Pi.smul_apply, quadForm_smul_left, quadForm_smul_right, ← mul_assoc,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      rw [heq, integral_const_mul]; ring
    have hquad_real : ∀ t : ℝ, 0 ≤ a + 2 * t * ‖z‖ + t ^ 2 * b := by
      intro t
      have hnn := spectralWeightedNormSq_nonneg hW (h₁ + (t : ℂ) • (ω • h₂))
      rw [spectralWeightedNormSq_add hW hh₁ ((hh₂.smul ω).smul (t : ℂ)),
        spectralWeightedInner_smul_right, hinner_ω, hsmul_norm, hsmul_norm, hω_norm] at hnn
      have h1 : ((t : ℂ) * (‖z‖ : ℂ)).re = t * ‖z‖ := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [Complex.star_def, Complex.conj_ofReal, h1, Complex.norm_real, Real.norm_eq_abs,
        sq_abs] at hnn
      linarith
    have hsq : ‖z‖ ^ 2 ≤ a * b := by
      by_cases hb0 : b = 0
      · by_contra hgt
        push Not at hgt
        rw [hb0, mul_zero] at hgt
        have hznz : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hneg := hquad_real (-(a + 1) / (2 * ‖z‖))
        have hcalc : a + 2 * (-(a + 1) / (2 * ‖z‖)) * ‖z‖ +
            (-(a + 1) / (2 * ‖z‖)) ^ 2 * b = -1 := by
          rw [hb0]; field_simp [hznz.ne']; ring
        linarith
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hneg := hquad_real (-‖z‖ / b)
        have hcalc : a + 2 * (-‖z‖ / b) * ‖z‖ + (-‖z‖ / b) ^ 2 * b = (a * b - ‖z‖ ^ 2) / b := by
          field_simp [hb_pos.ne']; ring
        rw [hcalc, le_div_iff₀ hb_pos, zero_mul] at hneg
        linarith
    have hsqrt_sq : (Real.sqrt a * Real.sqrt b) ^ 2 = a * b := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [norm_nonneg z, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

end QuadraticFormGeometry

end Papers.arxiv_2511_07240
