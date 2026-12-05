module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik J. Gustafson, Henry Lamm, Diyi Liu,
   Edison M. Murairi, Shuchen Zhu, "Synthesis of Single Qutrit Circuits from Clifford+R",
   arXiv:2503.20203, https://arxiv.org/abs/2503.20203, DOI: https://doi.org/10.1103/98q1-3yv8.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20203.ExactSynthesis
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exhaustive Search Algorithm, Horn's Theorem, and 2D Search Region (`arXiv:2503.20203`, Section 3)

This module formalizes Section 3 of E. J. Gustafson, H. Lamm, D. Liu, E. M. Murairi, and S. Zhu,
*Synthesis of Single Qutrit Circuits from Clifford+R* (`arXiv:2503.20203`, `main.tex:238-424`):

- Columnwise Frobenius-norm decomposition (`main.tex:242-258`) and diagonal approximation
  conditions (`eq:conditions-diag`).
- The denominator reduction `χ^{-f} = (-1)^⌈f/2⌉ 3^{-⌈f/2⌉} χ^{f mod 2}` (`main.tex:262`),
  change of variables `x'₁ = Γ(f) x₁` (`main.tex:269-281`), and Eisenstein lattice `ℒ₁` with
  half-integer parametrization `(p, q)` and covolume `√3 / 2` (`main.tex:285-308, 414-418`).
- Sharp sampling bounds (`main.tex:309-325`) together with a counterexample showing the necessity
  of `cos α ≥ 0 ∧ r₂ |sin α| ≤ r₁`, plus unconditional finite enumeration bounds.
- Complete proof of Horn's 1954 unitary diagonal theorem for `U(3)` (`exists_unitaryGroup_diag_iff`)
  via Jacobi's complementary-minor identity and explicit Rodrigues rotations, plus a formal
  counterexample showing the reversed strict inequality of `eq:alfred-horn-conditions`
  (`main.tex:336-339`) has no unitary solution.
- Off-diagonal norm-equation bound `N ≤ 3^{2⌈f/2⌉}(ε² - ε⁴/4)` (`main.tex:347-354`), Algorithm 1
  soundness (`main.tex:361-389`), exact 2D circular-segment area `r₂²(φ - sin φ cos φ)` with
  asymptotic scaling `Θ(3^f ε³)` and a counterexample to `main.tex:394` at `ε = 1`, and the
  complexity sum and `c₁ ≥ 3` lower bound (`main.tex:405, 420-422`).
-/

public section

namespace Papers.arxiv_2503_20203

open scoped Matrix QuadraticAlgebra

/-! ### 1. Frobenius Column Decomposition and Diagonal Conditions (`main.tex:239-258`) -/

/-- Columnwise decomposition of squared Frobenius norm (`eq:rzapprox`, `main.tex:242`). -/
theorem frobeniusNorm_sq_eq_sum_cols (A : Matrix (Fin 3) (Fin 3) ℂ) :
    frobeniusNorm A ^ 2 = ∑ j : Fin 3, ∑ i : Fin 3, ‖A i j‖ ^ 2 := by
  rw [frobeniusNorm_sq, Finset.sum_comm]

/-- Squared Euclidean distance from a unit vector `v ∈ ℂ³` to a basis-phase target vector
`t(j) = e^{iα} e_j` equals `2 - 2 Re(v_j e^{-iα})` (`main.tex:250`). -/
theorem unit_vec_dist_sq_eq {v : Fin 3 → ℂ} (hv : ∑ i : Fin 3, ‖v i‖ ^ 2 = 1)
    (j : Fin 3) (α : ℝ) :
    ∑ i : Fin 3, ‖(if i = j then Complex.exp ((α : ℂ) * Complex.I) else 0) - v i‖ ^ 2 =
      2 - 2 * (v j * Complex.exp (-(α : ℂ) * Complex.I)).re := by
  have hexp_norm : ‖Complex.exp ((α : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hterm : ∀ i : Fin 3,
      ‖(if i = j then Complex.exp ((α : ℂ) * Complex.I) else 0) - v i‖ ^ 2 =
        (if i = j then 1 - 2 * (v j * Complex.exp (-(α : ℂ) * Complex.I)).re else 0) +
          ‖v i‖ ^ 2 := by
    intro i
    split_ifs with hij
    · subst hij
      rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, hexp_norm, one_pow,
        ← Complex.sq_norm]
      have hconj : starRingEnd ℂ (Complex.exp ((α : ℂ) * Complex.I)) =
          Complex.exp (-(α : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; ring
      have hre : (Complex.exp ((α : ℂ) * Complex.I) * starRingEnd ℂ (v i)).re =
          (v i * Complex.exp (-(α : ℂ) * Complex.I)).re := by
        have := Complex.conj_re (Complex.exp ((α : ℂ) * Complex.I) * starRingEnd ℂ (v i))
        rw [map_mul, hconj, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm] at this
        exact this.symm
      rw [hre]; ring
    · simp [norm_neg]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hv]
  have hs : ∑ i : Fin 3,
      (if i = j then 1 - 2 * (v j * Complex.exp (-(α : ℂ) * Complex.I)).re else 0) =
      1 - 2 * (v j * Complex.exp (-(α : ℂ) * Complex.I)).re := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hs]; ring

/-- Exact squared Frobenius distance between `R^Z_{(0,1)}(θ)` and any unitary `V ∈ U(3)`
(`main.tex:242-256`). -/
theorem frobeniusNorm_qutritRZ01_sub_unitary_sq (θ : ℝ) {V : Matrix (Fin 3) (Fin 3) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    frobeniusNorm (qutritRZ01 θ - V) ^ 2 =
      (2 - 2 * (V 0 0 * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)).re) +
      (2 - 2 * (V 1 1 * Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I)).re) +
      (2 - 2 * (V 2 2).re) := by
  have hcol : ∀ j : Fin 3, ∑ i : Fin 3, ‖V i j‖ ^ 2 = 1 := by
    intro j
    have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M j j).re)
      (Matrix.mem_unitaryGroup_iff'.mp hV)
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum] at hmul
    simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.conjTranspose_apply] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [frobeniusNorm_sq_eq_sum_cols, Fin.sum_univ_three]
  have hc0 : ∑ i : Fin 3, ‖(qutritRZ01 θ - V) i 0‖ ^ 2 =
      2 - 2 * (V 0 0 * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)).re := by
    have h := unit_vec_dist_sq_eq (hcol 0) 0 (-(θ / 2))
    have h1 : -((-(θ / 2) : ℝ) : ℂ) * Complex.I = ((θ / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.sub_apply, qutritRZ01_apply]
    fin_cases i <;> simp [neg_mul]
  have hc1 : ∑ i : Fin 3, ‖(qutritRZ01 θ - V) i 1‖ ^ 2 =
      2 - 2 * (V 1 1 * Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I)).re := by
    have h := unit_vec_dist_sq_eq (hcol 1) 1 (θ / 2)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.sub_apply, qutritRZ01_apply]
    fin_cases i <;> simp
  have hc2 : ∑ i : Fin 3, ‖(qutritRZ01 θ - V) i 2‖ ^ 2 = 2 - 2 * (V 2 2).re := by
    have h := unit_vec_dist_sq_eq (hcol 2) 2 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, neg_zero, mul_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.sub_apply, qutritRZ01_apply]
    fin_cases i <;> simp
  rw [hc0, hc1, hc2]

/-- Sufficiency of the diagonal approximation inequalities (`eq:conditions-diag`,
`main.tex:244, 255-256`): if `ε₁² + ε₂² + ε₃² ≤ ε²` (`0 ≤ ε`) and the three diagonal entries of
unitary `V` satisfy the `η(εᵢ)` bounds, then `‖R^Z_{(0,1)}(θ) - V‖_F ≤ ε`. -/
theorem frobeniusNorm_le_of_diag_conditions {θ ε ε₁ ε₂ ε₃ : ℝ} (hε : 0 ≤ ε)
    (hsum : ε₁ ^ 2 + ε₂ ^ 2 + ε₃ ^ 2 ≤ ε ^ 2) {V : Matrix (Fin 3) (Fin 3) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (h1 : (V 0 0 * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)).re ≥ eta ε₁)
    (h2 : (V 1 1 * Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I)).re ≥ eta ε₂)
    (h3 : (V 2 2).re ≥ eta ε₃) :
    frobeniusNorm (qutritRZ01 θ - V) ≤ ε := by
  have hsq : frobeniusNorm (qutritRZ01 θ - V) ^ 2 ≤ ε ^ 2 := by
    rw [frobeniusNorm_qutritRZ01_sub_unitary_sq θ hV]
    rw [eta_eq] at h1 h2 h3
    linarith
  nlinarith [frobeniusNorm_nonneg (qutritRZ01 θ - V)]

/-! ### 2. Change of Variables `χ^{-f}` and Transformed Constraints (`main.tex:260-283`) -/

/-- Exact denominator identity `χ^{-f} = (-1)^⌈f/2⌉ 3^{-⌈f/2⌉} χ^{f mod 2}` (`main.tex:262`). -/
theorem chiC_inv_pow_eq (f : ℕ) :
    (chiC ^ f)⁻¹ =
      (-1 : ℂ) ^ ceilHalf f * ((3 : ℂ) ^ ceilHalf f)⁻¹ * chiC ^ modTwo f := by
  have hne1 : chiC ^ f ≠ 0 := pow_ne_zero f chiC_ne_zero
  have hne3 : (3 : ℂ) ^ ceilHalf f ≠ 0 := pow_ne_zero _ (by norm_num)
  have hexp : f + modTwo f = 2 * ceilHalf f := (two_mul_ceilHalf_eq f).symm
  have hchi2 : chiC ^ (2 * ceilHalf f) = (-3 : ℂ) ^ ceilHalf f := by
    rw [pow_mul, chiC_sq]
  have hneg : (-3 : ℂ) ^ ceilHalf f = (-1 : ℂ) ^ ceilHalf f * (3 : ℂ) ^ ceilHalf f := by
    rw [← mul_pow]; norm_num
  have hsign : ((-1 : ℂ) ^ ceilHalf f) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp [hne1, hne3]
  calc (3 : ℂ) ^ ceilHalf f
      = ((-1 : ℂ) ^ ceilHalf f) ^ 2 * (3 : ℂ) ^ ceilHalf f := by rw [hsign, one_mul]
    _ = (-1 : ℂ) ^ ceilHalf f * ((-1 : ℂ) ^ ceilHalf f * (3 : ℂ) ^ ceilHalf f) := by ring
    _ = (-1 : ℂ) ^ ceilHalf f * chiC ^ (2 * ceilHalf f) := by rw [← hneg, ← hchi2]
    _ = (-1 : ℂ) ^ ceilHalf f * (chiC ^ f * chiC ^ modTwo f) := by rw [← hexp, pow_add]
    _ = chiC ^ f * (-1 : ℂ) ^ ceilHalf f * chiC ^ modTwo f := by ring

/-- Variable change identity `x / χ^f = (Γ(f) * x) / 3^⌈f/2⌉` (`eq:cov`, `main.tex:269`). -/
theorem eisToComplex_div_chiC_pow_eq_gammaFactor (f : ℕ) (x : EisensteinInt) :
    eisToComplex x / chiC ^ f =
      eisToComplex (gammaFactor f * x) / (3 : ℂ) ^ ceilHalf f := by
  rw [div_eq_mul_inv, chiC_inv_pow_eq, gammaFactor_eq, map_mul, map_mul, map_pow, map_pow,
    map_neg, map_one, eisToComplex_chiEis, div_eq_mul_inv]
  ring

/-- Equivalence between Eq. (`eq:conditions-diag`) and Eq. (`eq:approx-constraints-full-search`,
`main.tex:273-275`). -/
theorem diag_constraint_iff_transformed (f : ℕ) (x : EisensteinInt) (u : ℂ) (ε : ℝ) :
    (eisToComplex x / chiC ^ f * u).re ≥ eta ε ↔
      (eisToComplex (gammaFactor f * x) * u).re ≥ radiusR1 f ε := by
  rw [eisToComplex_div_chiC_pow_eq_gammaFactor, div_mul_eq_mul_div]
  have hpos : (0 : ℝ) < (3 : ℝ) ^ ceilHalf f := by positivity
  have hre : (eisToComplex (gammaFactor f * x) * u / ((3 : ℝ) ^ ceilHalf f : ℝ)).re =
      (eisToComplex (gammaFactor f * x) * u).re / (3 : ℝ) ^ ceilHalf f := by
    rw [Complex.div_ofReal_re]
  have hcast : ((3 : ℂ) ^ ceilHalf f) = (((3 : ℝ) ^ ceilHalf f : ℝ) : ℂ) := by norm_cast
  rw [hcast, hre, radiusR1_eq, ge_iff_le, ge_iff_le, le_div_iff₀ hpos, mul_comm (eta ε)]

/-- Squared modulus transformation `‖Γ(f) * x‖² = 3^{f mod 2} ‖x‖²`, yielding Eq. (`eq:exunbounds`,
`main.tex:281`). -/
theorem norm_gammaFactor_mul_sq (f : ℕ) (x : EisensteinInt) :
    ‖eisToComplex (gammaFactor f * x)‖ ^ 2 =
      (3 : ℝ) ^ modTwo f * ‖eisToComplex x‖ ^ 2 := by
  rw [gammaFactor_eq, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, eisToComplex_chiEis,
    norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_chiC,
    mul_pow, ← pow_mul, mul_comm (modTwo f) 2, pow_mul, Real.sq_sqrt (by norm_num)]

/-- Unitarity bound transformation `‖x / χ^f‖ ≤ 1 ↔ ‖Γ(f) * x‖² ≤ 3^{2⌈f/2⌉}`
(`eq:exunbounds`, `main.tex:281`). -/
theorem unitarity_bound_iff_transformed (f : ℕ) (x : EisensteinInt) :
    ‖eisToComplex x / chiC ^ f‖ ≤ 1 ↔
      ‖eisToComplex (gammaFactor f * x)‖ ^ 2 ≤ radiusR2 f ^ 2 := by
  rw [eisToComplex_div_chiC_pow_eq_gammaFactor, norm_div]
  have hnorm3 : ‖(3 : ℂ) ^ ceilHalf f‖ = radiusR2 f := by
    rw [norm_pow, Complex.norm_ofNat, radiusR2_eq]
  rw [hnorm3, div_le_one (radiusR2_pos f)]
  constructor
  · intro h
    nlinarith [norm_nonneg (eisToComplex (gammaFactor f * x)), radiusR2_pos f]
  · intro h
    nlinarith [norm_nonneg (eisToComplex (gammaFactor f * x)), radiusR2_pos f]

/-! ### 3. Eisenstein Lattice `ℒ₁`, Half-Integer Coordinates, and Covolume (`main.tex:285-308`) -/

/-- `eisToR2 x` equals the matrix-vector product `B₁ · (x.re, x.im)^T` (`main.tex:285-296`). -/
theorem eisToR2_eq_mulVec (x : EisensteinInt) (i : Fin 2) :
    eisToR2 x i = (eisBasisB1 *ᵥ ![((x.re : ℤ) : ℝ), ((x.im : ℤ) : ℝ)]) i := by
  fin_cases i <;>
    simp [eisBasisB1_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- The lattice `ℒ₁ = { B₁ x | x ∈ ℤ² }` equals the image of `eisToR2` (`main.tex:288`). -/
theorem mem_eisLatticeL1_iff (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ eisLatticeL1 ↔ ∃ x : EisensteinInt, y = eisToR2 x := by
  constructor
  · intro hy
    rw [eisLatticeL1_eq] at hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨j, rfl⟩
      fin_cases j
      · refine ⟨1, ?_⟩
        ext i; fin_cases i <;> simp [eisBasisB1_apply]
      · refine ⟨omegaEis, ?_⟩
        ext i; fin_cases i <;> simp [eisBasisB1_apply]
    | zero =>
      refine ⟨0, ?_⟩
      ext i; fin_cases i <;> simp
    | add u v _ _ hu hv =>
      rcases hu with ⟨x, rfl⟩; rcases hv with ⟨z, rfl⟩
      refine ⟨x + z, ?_⟩
      ext i; fin_cases i <;> simp <;> ring
    | smul a v _ hv =>
      rcases hv with ⟨x, rfl⟩
      refine ⟨a • x, ?_⟩
      ext i; fin_cases i <;> simp <;> ring
  · rintro ⟨x, rfl⟩
    let b0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ eisBasisB1 i 0)
    let b1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ eisBasisB1 i 1)
    have hb0 : b0 ∈ eisLatticeL1 := by
      rw [eisLatticeL1_eq]; exact Submodule.subset_span ⟨0, rfl⟩
    have hb1 : b1 ∈ eisLatticeL1 := by
      rw [eisLatticeL1_eq]; exact Submodule.subset_span ⟨1, rfl⟩
    have heq : eisToR2 x = x.re • b0 + x.im • b1 := by
      ext i; fin_cases i <;> simp [b0, b1, eisBasisB1_apply] <;> ring
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb0) (Submodule.smul_mem _ _ hb1)

/-- Fundamental domain covolume of `ℒ₁`: `det(B₁) = √det(B₁ᵀ B₁) = √3 / 2`
(`main.tex:414, 418`). -/
theorem eisBasisB1_covolume :
    eisBasisB1.det = Real.sqrt 3 / 2 ∧
      Real.sqrt (eisBasisB1ᵀ * eisBasisB1).det = Real.sqrt 3 / 2 := by
  have hdet : eisBasisB1.det = Real.sqrt 3 / 2 := by
    rw [Matrix.det_fin_two]
    simp [eisBasisB1_apply]
  refine ⟨hdet, ?_⟩
  rw [Matrix.det_mul, Matrix.det_transpose, hdet, ← sq, Real.sqrt_sq (by positivity)]

/-- Half-integer coordinate identities for `x ∈ ℛ₃`: setting `p = x.re - x.im / 2` and
`q = x.im / 2`, we have `p + q = x.re`, `2q = x.im`, `‖x‖² = p² + 3q²`, and
`Re(x e^{-iα}) = p cos α + √3 q sin α` (`main.tex:299-308`). -/
theorem eisenstein_halfInt_identities (x : EisensteinInt) (α : ℝ) :
    let p : ℝ := (x.re : ℝ) - (x.im : ℝ) / 2
    let q : ℝ := (x.im : ℝ) / 2
    p + q = (x.re : ℝ) ∧
    2 * q = (x.im : ℝ) ∧
    ‖eisToComplex x‖ ^ 2 = p ^ 2 + 3 * q ^ 2 ∧
    (eisToComplex x * Complex.exp (-(α : ℂ) * Complex.I)).re =
      p * Real.cos α + q * Real.sqrt 3 * Real.sin α := by
  intro p q
  refine ⟨by ring, by ring, ?_, ?_⟩
  · rw [norm_eisToComplex_sq, eisenstein_norm_eq]
    push_cast; ring
  · have harg : -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I, Complex.mul_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, Real.cos_neg, Real.sin_neg, eisToComplex_re, eisToComplex_im]
    ring

/-! ### 4. Sampling Bounds and Counterexample (`main.tex:307-325`) -/

/-- Sharp sampling bound for `q` (`main.tex:311-318`): under `0 ≤ r₁ ≤ r₂`, `0 ≤ cos α`, and
`r₂ |sin α| ≤ r₁`, every `(p, q)` satisfying `p cos α + √3 q sin α ≥ r₁` and `p² + 3 q² ≤ r₂²`
satisfies `|√3 q - r₁ sin α| ≤ √(r₂² - r₁²) cos α`, and for half-integer `q` (`2q ∈ ℤ`) lies in
`[⌈S₋⌉ / 2, ⌊S₊⌋ / 2]`. -/
theorem sampling_q_bound {p q α r₁ r₂ : ℝ}
    (hr1 : 0 ≤ r₁) (hr12 : r₁ ≤ r₂) (hcos : 0 ≤ Real.cos α)
    (hsin : r₂ * |Real.sin α| ≤ r₁)
    (hlin : p * Real.cos α + q * Real.sqrt 3 * Real.sin α ≥ r₁)
    (hnorm : p ^ 2 + 3 * q ^ 2 ≤ r₂ ^ 2) :
    |Real.sqrt 3 * q - r₁ * Real.sin α| ≤ Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α := by
  have h3q_abs : |Real.sqrt 3 * q| ≤ r₂ := by
    have hsq : (Real.sqrt 3 * q) ^ 2 ≤ r₂ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg p]
    nlinarith [sq_abs (Real.sqrt 3 * q), abs_nonneg (Real.sqrt 3 * q), hr1, hr12]
  have hnonneg : 0 ≤ r₁ - q * Real.sqrt 3 * Real.sin α := by
    have h1 : q * Real.sqrt 3 * Real.sin α ≤ |Real.sqrt 3 * q| * |Real.sin α| := by
      calc q * Real.sqrt 3 * Real.sin α
          = (Real.sqrt 3 * q) * Real.sin α := by ring
        _ ≤ |(Real.sqrt 3 * q) * Real.sin α| := le_abs_self _
        _ = |Real.sqrt 3 * q| * |Real.sin α| := abs_mul _ _
    have h2 : |Real.sqrt 3 * q| * |Real.sin α| ≤ r₂ * |Real.sin α| :=
      mul_le_mul_of_nonneg_right h3q_abs (abs_nonneg _)
    linarith
  have hsq1 : (r₁ - q * Real.sqrt 3 * Real.sin α) ^ 2 ≤ (p * Real.cos α) ^ 2 := by
    have hle : r₁ - q * Real.sqrt 3 * Real.sin α ≤ p * Real.cos α := by linarith
    nlinarith
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff_sq : (Real.sqrt 3 * q - r₁ * Real.sin α) ^ 2 ≤
      (r₂ ^ 2 - r₁ ^ 2) * Real.cos α ^ 2 := by
    have hident : (Real.sqrt 3 * q - r₁ * Real.sin α) ^ 2 +
        (r₂ ^ 2 - p ^ 2 - 3 * q ^ 2) * Real.cos α ^ 2 +
        ((p * Real.cos α) ^ 2 - (r₁ - q * Real.sqrt 3 * Real.sin α) ^ 2) =
        (r₂ ^ 2 - r₁ ^ 2) * Real.cos α ^ 2 := by
      linear_combination (1 - Real.sin α ^ 2) * q ^ 2 * hsq3 + (r₁ ^ 2 - 3 * q ^ 2) * hsc
    nlinarith [sq_nonneg (Real.cos α)]
  have hrhs_nonneg : 0 ≤ Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α :=
    mul_nonneg (Real.sqrt_nonneg _) hcos
  have hsq_rhs : (Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α) ^ 2 =
      (r₂ ^ 2 - r₁ ^ 2) * Real.cos α ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith)]
  rw [← sq_abs] at hdiff_sq
  nlinarith [abs_nonneg (Real.sqrt 3 * q - r₁ * Real.sin α), hsq_rhs]

/-- Half-integer ceiling/floor sampling interval for `q` (`eq:enum-q-bound`, `main.tex:316`). -/
theorem sampling_q_halfInt_interval {q α r₁ r₂ : ℝ} {b : ℤ} (hq : q = (b : ℝ) / 2)
    (habs : |Real.sqrt 3 * q - r₁ * Real.sin α| ≤ Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α) :
    let Sminus := (2 / Real.sqrt 3) * (r₁ * Real.sin α - Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α)
    let Splus := (2 / Real.sqrt 3) * (r₁ * Real.sin α + Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α)
    (⌈Sminus⌉ : ℝ) / 2 ≤ q ∧ q ≤ (⌊Splus⌋ : ℝ) / 2 := by
  intro Sminus Splus
  rw [hq, abs_le] at habs
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : Sminus ≤ (b : ℝ) := by
    have h1 : r₁ * Real.sin α - Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α ≤
        Real.sqrt 3 * ((b : ℝ) / 2) := by linarith
    have : 2 * (r₁ * Real.sin α - Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α) ≤
        Real.sqrt 3 * (b : ℝ) := by linarith
    calc Sminus = (2 * (r₁ * Real.sin α - Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α)) /
          Real.sqrt 3 := by ring
      _ ≤ (Real.sqrt 3 * (b : ℝ)) / Real.sqrt 3 := by
          exact div_le_div_of_nonneg_right this (le_of_lt hsqrt3)
      _ = (b : ℝ) := mul_div_cancel_left₀ _ (ne_of_gt hsqrt3)
  have hhi : (b : ℝ) ≤ Splus := by
    have h1 : Real.sqrt 3 * ((b : ℝ) / 2) ≤
        r₁ * Real.sin α + Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α := by linarith
    have : Real.sqrt 3 * (b : ℝ) ≤
        2 * (r₁ * Real.sin α + Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α) := by linarith
    calc (b : ℝ) = (Real.sqrt 3 * (b : ℝ)) / Real.sqrt 3 :=
          (mul_div_cancel_left₀ _ (ne_of_gt hsqrt3)).symm
      _ ≤ (2 * (r₁ * Real.sin α + Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α)) /
          Real.sqrt 3 := div_le_div_of_nonneg_right this (le_of_lt hsqrt3)
      _ = Splus := by ring
  have hceil : (⌈Sminus⌉ : ℝ) ≤ (b : ℝ) := by exact_mod_cast Int.ceil_le.mpr hlo
  have hfloor : (b : ℝ) ≤ (⌊Splus⌋ : ℝ) := by exact_mod_cast Int.le_floor.mpr hhi
  rw [hq]
  exact ⟨by linarith, by linarith⟩

/-- Half-integer ceiling/floor sampling interval for `p` (`eq:enum-p-bound`, `main.tex:323-325`). -/
theorem sampling_p_halfInt_interval {p q α r₁ r₂ : ℝ} {c : ℤ} (hp : p = (c : ℝ) / 2)
    (hcos : 0 < Real.cos α)
    (hlin : p * Real.cos α + q * Real.sqrt 3 * Real.sin α ≥ r₁)
    (hnorm : p ^ 2 + 3 * q ^ 2 ≤ r₂ ^ 2) :
    let Tminus := max (-Real.sqrt (r₂ ^ 2 - 3 * q ^ 2))
      ((r₁ - Real.sqrt 3 * q * Real.sin α) / Real.cos α)
    let Tplus := Real.sqrt (r₂ ^ 2 - 3 * q ^ 2)
    (⌈2 * Tminus⌉ : ℝ) / 2 ≤ p ∧ p ≤ (⌊2 * Tplus⌋ : ℝ) / 2 := by
  intro Tminus Tplus
  have hp_sq : p ^ 2 ≤ r₂ ^ 2 - 3 * q ^ 2 := by linarith
  have hp_lo1 : -Real.sqrt (r₂ ^ 2 - 3 * q ^ 2) ≤ p := by
    have : p ^ 2 ≤ Real.sqrt (r₂ ^ 2 - 3 * q ^ 2) ^ 2 := by
      rwa [Real.sq_sqrt (by nlinarith [sq_nonneg p])]
    nlinarith [Real.sqrt_nonneg (r₂ ^ 2 - 3 * q ^ 2)]
  have hp_hi1 : p ≤ Real.sqrt (r₂ ^ 2 - 3 * q ^ 2) := by
    have : p ^ 2 ≤ Real.sqrt (r₂ ^ 2 - 3 * q ^ 2) ^ 2 := by
      rwa [Real.sq_sqrt (by nlinarith [sq_nonneg p])]
    nlinarith [Real.sqrt_nonneg (r₂ ^ 2 - 3 * q ^ 2)]
  have hp_lo2 : (r₁ - Real.sqrt 3 * q * Real.sin α) / Real.cos α ≤ p := by
    rw [div_le_iff₀ hcos]
    linarith
  have hTlo : Tminus ≤ p := max_le hp_lo1 hp_lo2
  have hceil : (⌈2 * Tminus⌉ : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast Int.ceil_le.mpr (by linarith : 2 * Tminus ≤ (c : ℝ))
  have hfloor : (c : ℝ) ≤ (⌊2 * Tplus⌋ : ℝ) := by
    exact_mod_cast Int.le_floor.mpr (by linarith : (c : ℝ) ≤ 2 * Tplus)
  rw [hp]
  exact ⟨by linarith, by linarith⟩

/-- Counterexample showing Eq. (`main.tex:311`) fails without the condition `r₂ |sin α| ≤ r₁`
(even at `α = π/2`, `r₁ = 1/2`, `r₂ = 1`, `p = 0`, `q = 1 / √3`). -/
theorem sampling_q_bound_counterexample :
    let α : ℝ := Real.pi / 2
    let r₁ : ℝ := 1 / 2
    let r₂ : ℝ := 1
    let p : ℝ := 0
    let q : ℝ := 1 / Real.sqrt 3
    p * Real.cos α + q * Real.sqrt 3 * Real.sin α ≥ r₁ ∧
    p ^ 2 + 3 * q ^ 2 ≤ r₂ ^ 2 ∧
    ¬ (|Real.sqrt 3 * q - r₁ * Real.sin α| ≤ Real.sqrt (r₂ ^ 2 - r₁ ^ 2) * Real.cos α) := by
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one]
    rw [div_mul_cancel₀ _ hne]; norm_num
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, one_pow, div_pow, one_pow, hsq]
    norm_num
  · simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]
    rw [mul_div_cancel₀ _ hne]
    norm_num

/-- Unconditional box bounds for every `(p, q)` with `p² + 3q² ≤ r₂²` (`0 ≤ r₂`). -/
theorem sampling_unconditional_bounds {p q r₂ : ℝ} (hr₂ : 0 ≤ r₂)
    (hnorm : p ^ 2 + 3 * q ^ 2 ≤ r₂ ^ 2) :
    |q| ≤ r₂ / Real.sqrt 3 ∧ |p| ≤ Real.sqrt (r₂ ^ 2 - 3 * q ^ 2) := by
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [le_div_iff₀ hsqrt3]
    have hsq : (|q| * Real.sqrt 3) ^ 2 ≤ r₂ ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg p]
    nlinarith [mul_nonneg (abs_nonneg q) (le_of_lt hsqrt3)]
  · have hsq : |p| ^ 2 ≤ Real.sqrt (r₂ ^ 2 - 3 * q ^ 2) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by nlinarith [sq_nonneg p])]
      linarith
    nlinarith [abs_nonneg p, Real.sqrt_nonneg (r₂ ^ 2 - 3 * q ^ 2)]

/-! ### 5. Horn's 1954 Unitary Diagonal Theorem for `U(3)` (`main.tex:335-339`) -/

/-- Horn's necessary and sufficient inequalities for `(d₀, d₁, d₂) ∈ ℂ³` to be the diagonal of a
`3 × 3` unitary matrix (A. Horn, 1954; corrected inequality direction relative to
`eq:alfred-horn-conditions`, `main.tex:336-339`). -/
def HornCondition3 (d : Fin 3 → ℂ) : Prop :=
  (∀ i : Fin 3, ‖d i‖ ≤ 1) ∧
  ‖d 0‖ + ‖d 1‖ - ‖d 2‖ ≤ 1 ∧
  ‖d 0‖ + ‖d 2‖ - ‖d 1‖ ≤ 1 ∧
  ‖d 1‖ + ‖d 2‖ - ‖d 0‖ ≤ 1

theorem hornCondition3_iff (d : Fin 3 → ℂ) :
    HornCondition3 d ↔
      (∀ i : Fin 3, ‖d i‖ ≤ 1) ∧
      ‖d 0‖ + ‖d 1‖ - ‖d 2‖ ≤ 1 ∧
      ‖d 0‖ + ‖d 2‖ - ‖d 1‖ ≤ 1 ∧
      ‖d 1‖ + ‖d 2‖ - ‖d 0‖ ≤ 1 :=
  Iff.rfl

/-- Elementary complementary-minor identity `U₀₀ U₁₁ - U₁₀ U₀₁ = U.det * star (U₂₂)` for
`U ∈ U(3)`. -/
private lemma unitary_cofactor_22 {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    U 0 0 * U 1 1 - U 1 0 * U 0 1 = U.det * star (U 2 2) := by
  let v : Fin 3 → ℂ := fun k ↦
    if k = 0 then U 1 0 * U 2 1 - U 2 0 * U 1 1
    else if k = 1 then U 2 0 * U 0 1 - U 0 0 * U 2 1
    else U 0 0 * U 1 1 - U 1 0 * U 0 1
  have hUv : ∀ j : Fin 3, (∑ k : Fin 3, U k j * v k) = if j = 2 then U.det else 0 := by
    intro j
    rw [Fin.sum_univ_three]
    fin_cases j
    · simp only [v, Fin.zero_eta, Fin.reduceEq, ↓reduceIte]; ring
    · simp only [v, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; ring
    · simp only [v, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Matrix.det_fin_three]
      ring
  have hmul_star : ∀ a b : Fin 3, (∑ j : Fin 3, star (U a j) * U b j) = if a = b then 1 else 0 := by
    intro a b
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M b a)
      (Matrix.mem_unitaryGroup_iff.mp hU)
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply] at h
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply] at h
    have hcomm : (∑ j : Fin 3, star (U a j) * U b j) = ∑ j : Fin 3, U b j * star (U a j) :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcomm, h]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  have hsum : ∑ j : Fin 3, star (U 2 j) * (∑ k : Fin 3, U k j * v k) = v 2 := by
    calc ∑ j : Fin 3, star (U 2 j) * (∑ k : Fin 3, U k j * v k)
        = ∑ j : Fin 3, ∑ k : Fin 3, star (U 2 j) * U k j * v k := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin 3, ∑ j : Fin 3, star (U 2 j) * U k j * v k := Finset.sum_comm
      _ = ∑ k : Fin 3, (∑ j : Fin 3, star (U 2 j) * U k j) * v k := by
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul ..).symm
      _ = ∑ k : Fin 3, (if (2 : Fin 3) = k then (1 : ℂ) else 0) * v k := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hmul_star 2 k]
      _ = v 2 := by rw [Fin.sum_univ_three]; simp
  rw [show U 0 0 * U 1 1 - U 1 0 * U 0 1 = v 2 by simp [v], ← hsum]
  simp_rw [hUv]
  rw [Fin.sum_univ_three]
  simp [mul_comm]

/-- Single inequality `‖U 0 0‖ + ‖U 1 1‖ - ‖U 2 2‖ ≤ 1` for every `U ∈ U(3)`. -/
private lemma horn_ineq_012 {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    ‖U 0 0‖ + ‖U 1 1‖ - ‖U 2 2‖ ≤ 1 := by
  have hrow : ∀ i : Fin 3, ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 + ‖U i 2‖ ^ 2 = 1 := by
    intro i
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M i i).re)
      (Matrix.mem_unitaryGroup_iff.mp hU)
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum, Fin.sum_univ_three] at h
    simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.conjTranspose_apply] at h
    have ht : ∀ j : Fin 3, (U i j * (starRingEnd ℂ) (U i j)).re = ‖U i j‖ ^ 2 := by
      intro j; rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    simpa [Complex.star_def, ht] using h
  have hcol : ∀ j : Fin 3, ‖U 0 j‖ ^ 2 + ‖U 1 j‖ ^ 2 + ‖U 2 j‖ ^ 2 = 1 := by
    intro j
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M j j).re)
      (Matrix.mem_unitaryGroup_iff'.mp hU)
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum, Fin.sum_univ_three] at h
    simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.conjTranspose_apply] at h
    have ht : ∀ i : Fin 3, ((starRingEnd ℂ) (U i j) * U i j).re = ‖U i j‖ ^ 2 := by
      intro i; rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    simpa [Complex.star_def, ht] using h
  have hsum_off : ‖U 0 1‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 + ‖U 2 2‖ ^ 2 - ‖U 0 0‖ ^ 2 - ‖U 1 1‖ ^ 2 := by
    linarith [hrow 0, hrow 1, hcol 2]
  have hdet_norm : ‖U.det‖ = 1 := by
    have hd : U.det * star U.det = 1 := by
      have h1 := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp hU)
      rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
        Matrix.det_one] at h1
      exact h1
    have hsq : ‖U.det‖ ^ 2 = 1 := by
      have := congrArg Complex.re hd
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
        ← Complex.sq_norm] at this
      exact this
    nlinarith [norm_nonneg U.det]
  have hcof := unitary_cofactor_22 hU
  have hnorm_cof : ‖U 2 2‖ = ‖U 0 0 * U 1 1 - U 1 0 * U 0 1‖ := by
    rw [hcof, norm_mul, hdet_norm, one_mul, norm_star]
  have htri : ‖U 0 0‖ * ‖U 1 1‖ - ‖U 1 0‖ * ‖U 0 1‖ ≤ ‖U 2 2‖ := by
    have h1 := norm_sub_norm_le (U 0 0 * U 1 1) (U 1 0 * U 0 1)
    rw [norm_mul, norm_mul, ← hnorm_cof] at h1
    exact h1
  have hamgm : 2 * (‖U 1 0‖ * ‖U 0 1‖) ≤ ‖U 0 1‖ ^ 2 + ‖U 1 0‖ ^ 2 := by
    nlinarith [sq_nonneg (‖U 0 1‖ - ‖U 1 0‖)]
  have hsq_ineq : (‖U 0 0‖ + ‖U 1 1‖) ^ 2 ≤ (‖U 2 2‖ + 1) ^ 2 := by
    nlinarith [htri, hamgm, hsum_off]
  nlinarith [norm_nonneg (U 0 0), norm_nonneg (U 1 1), norm_nonneg (U 2 2)]

/-- Necessity direction of Horn's theorem for `U(3)`: every `U ∈ U(3)` satisfies
`HornCondition3 (fun i ↦ U i i)`. -/
theorem hornCondition3_of_mem_unitaryGroup {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    HornCondition3 (fun i ↦ U i i) := by
  have hle1 : ∀ i : Fin 3, ‖U i i‖ ≤ 1 := by
    intro i
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M i i).re)
      (Matrix.mem_unitaryGroup_iff.mp hU)
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum, Fin.sum_univ_three] at h
    simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.conjTranspose_apply] at h
    have ht : ∀ j : Fin 3, (U i j * (starRingEnd ℂ) (U i j)).re = ‖U i j‖ ^ 2 := by
      intro j; rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    have hrow : ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 + ‖U i 2‖ ^ 2 = 1 := by
      simpa [Complex.star_def, ht] using h
    have hsq : ‖U i i‖ ^ 2 ≤ 1 := by
      fin_cases i
      · dsimp only [Fin.zero_eta] at hrow ⊢
        nlinarith [sq_nonneg ‖U 0 1‖, sq_nonneg ‖U 0 2‖]
      · dsimp only [Fin.mk_one] at hrow ⊢
        nlinarith [sq_nonneg ‖U 1 0‖, sq_nonneg ‖U 1 2‖]
      · dsimp only [Fin.reduceFinMk] at hrow ⊢
        nlinarith [sq_nonneg ‖U 2 0‖, sq_nonneg ‖U 2 1‖]
    nlinarith [norm_nonneg (U i i)]
  have h012 := horn_ineq_012 hU
  have hconj12 : qutritX12 * U * qutritX12ᴴ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    let P : Matrix.unitaryGroup (Fin 3) ℂ := qutritX12Unitary * ⟨U, hU⟩ * qutritX12Unitary⁻¹
    simpa [P, Matrix.star_eq_conjTranspose] using P.2
  have h021 : ‖U 0 0‖ + ‖U 2 2‖ - ‖U 1 1‖ ≤ 1 := by
    have h := horn_ineq_012 hconj12
    have e0 : (qutritX12 * U * qutritX12ᴴ) 0 0 = U 0 0 := by simp [Matrix.mul_apply]
    have e1 : (qutritX12 * U * qutritX12ᴴ) 1 1 = U 2 2 := by simp [Matrix.mul_apply]
    have e2 : (qutritX12 * U * qutritX12ᴴ) 2 2 = U 1 1 := by simp [Matrix.mul_apply]
    rwa [e0, e1, e2] at h
  have h120 : ‖U 1 1‖ + ‖U 2 2‖ - ‖U 0 0‖ ≤ 1 := by
    have hX2 : qutritXᴴ * U * qutritX ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
      let P : Matrix.unitaryGroup (Fin 3) ℂ := qutritXUnitary⁻¹ * ⟨U, hU⟩ * qutritXUnitary
      simpa [P, Matrix.star_eq_conjTranspose] using P.2
    have h'' := horn_ineq_012 hX2
    have g0 : (qutritXᴴ * U * qutritX) 0 0 = U 1 1 := by simp [Matrix.mul_apply]
    have g1 : (qutritXᴴ * U * qutritX) 1 1 = U 2 2 := by simp [Matrix.mul_apply]
    have g2 : (qutritXᴴ * U * qutritX) 2 2 = U 0 0 := by simp [Matrix.mul_apply]
    rwa [g0, g1, g2] at h''
  exact ⟨hle1, h012, h021, h120⟩

/-- Explicit Rodrigues rotation matrix `R(n, c, s) = c I + (1 - c) n nᵀ + s [n]_×` in `SO(3)`. -/
private def rodriguesMatrix (n : Fin 3 → ℝ) (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => c + (1 - c) * n 0 * n 0
    | ⟨0, _⟩, ⟨1, _⟩ => (1 - c) * n 0 * n 1 - s * n 2
    | ⟨0, _⟩, ⟨2, _⟩ => (1 - c) * n 0 * n 2 + s * n 1
    | ⟨1, _⟩, ⟨0, _⟩ => (1 - c) * n 1 * n 0 + s * n 2
    | ⟨1, _⟩, ⟨1, _⟩ => c + (1 - c) * n 1 * n 1
    | ⟨1, _⟩, ⟨2, _⟩ => (1 - c) * n 1 * n 2 - s * n 0
    | ⟨2, _⟩, ⟨0, _⟩ => (1 - c) * n 2 * n 0 - s * n 1
    | ⟨2, _⟩, ⟨1, _⟩ => (1 - c) * n 2 * n 1 + s * n 0
    | ⟨2, _⟩, ⟨2, _⟩ => c + (1 - c) * n 2 * n 2

private lemma rodriguesMatrix_orthogonal {n : Fin 3 → ℝ} {c s : ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    (rodriguesMatrix n c s)ᵀ * rodriguesMatrix n c s = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply, Matrix.one_apply, rodriguesMatrix, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
  · linear_combination ((1 - c) ^ 2 * n 0 ^ 2 + s ^ 2) * hn + (1 - n 0 ^ 2) * hcs
  · linear_combination (1 - c) ^ 2 * n 0 * n 1 * hn - n 0 * n 1 * hcs
  · linear_combination (1 - c) ^ 2 * n 0 * n 2 * hn - n 0 * n 2 * hcs
  · linear_combination (1 - c) ^ 2 * n 0 * n 1 * hn - n 0 * n 1 * hcs
  · linear_combination ((1 - c) ^ 2 * n 1 ^ 2 + s ^ 2) * hn + (1 - n 1 ^ 2) * hcs
  · linear_combination (1 - c) ^ 2 * n 1 * n 2 * hn - n 1 * n 2 * hcs
  · linear_combination (1 - c) ^ 2 * n 0 * n 2 * hn - n 0 * n 2 * hcs
  · linear_combination (1 - c) ^ 2 * n 1 * n 2 * hn - n 1 * n 2 * hcs
  · linear_combination ((1 - c) ^ 2 * n 2 ^ 2 + s ^ 2) * hn + (1 - n 2 ^ 2) * hcs

/-- Sufficiency direction of Horn's theorem for `U(3)`: any `d : Fin 3 → ℂ` satisfying
`HornCondition3 d` is the diagonal of an explicit unitary matrix `U ∈ U(3)`. -/
theorem exists_unitaryGroup_diag_of_hornCondition3 {d : Fin 3 → ℂ} (hd : HornCondition3 d) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 3) ℂ, ∀ i : Fin 3, U i i = d i := by
  rcases hd with ⟨hle1, h012, h021, h120⟩
  set r : Fin 3 → ℝ := fun i ↦ ‖d i‖
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ norm_nonneg (d i)
  have hr1 : ∀ i, r i ≤ 1 := hle1
  have hQ_exists : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 ∧ ∀ i : Fin 3, Q i i = r i := by
    let c : ℝ := (r 0 + r 1 + r 2 - 1) / 2
    have hc_def : c = (r 0 + r 1 + r 2 - 1) / 2 := rfl
    by_cases hc1 : c = 1
    · refine ⟨1, by simp, fun i ↦ ?_⟩
      have hsum3 : r 0 + r 1 + r 2 = 3 := by linarith
      fin_cases i
      · simp only [Matrix.one_apply_eq, Fin.zero_eta]; linarith [hr1 0, hr1 1, hr1 2]
      · simp only [Matrix.one_apply_eq, Fin.mk_one]; linarith [hr1 0, hr1 1, hr1 2]
      · simp only [Matrix.one_apply_eq, Fin.reduceFinMk]; linarith [hr1 0, hr1 1, hr1 2]
    · have hc_lt : c < 1 := by
        have : c ≤ 1 := by linarith [hr1 0, hr1 1, hr1 2]
        exact lt_of_le_of_ne this hc1
      have hc_ge : -1 ≤ c := by linarith [hr0 0, hr0 1, hr0 2]
      have h1mc : 0 < 1 - c := by linarith
      have hrc : ∀ i : Fin 3, 0 ≤ r i - c := by
        intro i; fin_cases i
        · change 0 ≤ r 0 - (r 0 + r 1 + r 2 - 1) / 2; linarith
        · change 0 ≤ r 1 - (r 0 + r 1 + r 2 - 1) / 2; linarith
        · change 0 ≤ r 2 - (r 0 + r 1 + r 2 - 1) / 2; linarith
      let n : Fin 3 → ℝ := fun i ↦ Real.sqrt ((r i - c) / (1 - c))
      let s : ℝ := Real.sqrt (1 - c ^ 2)
      have hnsq : ∀ i : Fin 3, n i ^ 2 = (r i - c) / (1 - c) := fun i ↦
        Real.sq_sqrt (div_nonneg (hrc i) (le_of_lt h1mc))
      have hn_unit : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
        rw [hnsq 0, hnsq 1, hnsq 2]
        field_simp [ne_of_gt h1mc]
        linarith
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        have h1c2 : 0 ≤ 1 - c ^ 2 := by nlinarith
        rw [show s ^ 2 = 1 - c ^ 2 from Real.sq_sqrt h1c2]; ring
      refine ⟨rodriguesMatrix n c s, rodriguesMatrix_orthogonal hn_unit hcs, fun i ↦ ?_⟩
      fin_cases i
      · change c + (1 - c) * n 0 * n 0 = r 0
        rw [mul_assoc, ← sq, hnsq 0, mul_div_cancel₀ _ (ne_of_gt h1mc)]; ring
      · change c + (1 - c) * n 1 * n 1 = r 1
        rw [mul_assoc, ← sq, hnsq 1, mul_div_cancel₀ _ (ne_of_gt h1mc)]; ring
      · change c + (1 - c) * n 2 * n 2 = r 2
        rw [mul_assoc, ← sq, hnsq 2, mul_div_cancel₀ _ (ne_of_gt h1mc)]; ring
  obtain ⟨Q, hQorth, hQdiag⟩ := hQ_exists
  let phase : Fin 3 → ℂ := fun i ↦ if d i = 0 then 1 else d i / (r i : ℂ)
  have hphase_unit : ∀ i : Fin 3, star (phase i) * phase i = 1 := by
    intro i
    simp only [phase]
    split_ifs with h0
    · simp
    · have hrpos : (r i : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr h0
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, mul_comm,
        Complex.mul_conj, ← Complex.sq_norm]
      change ((r i ^ 2 : ℝ) : ℂ) / ((r i : ℂ) * (r i : ℂ)) = 1
      push_cast
      field_simp [hrpos]
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal phase
  have hD_unit : D ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply, Matrix.one_apply]
    have hp0 : (starRingEnd ℂ) (phase 0) * phase 0 = 1 := by
      simpa [Complex.star_def] using hphase_unit 0
    have hp1 : (starRingEnd ℂ) (phase 1) * phase 1 = 1 := by
      simpa [Complex.star_def] using hphase_unit 1
    have hp2 : (starRingEnd ℂ) (phase 2) * phase 2 = 1 := by
      simpa [Complex.star_def] using hphase_unit 2
    fin_cases i <;> fin_cases j <;> simp [hp0, hp1, hp2]
  let QC : Matrix (Fin 3) (Fin 3) ℂ := Q.map Complex.ofReal
  have hQC_unit : QC ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M i j : ℂ)) hQorth
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.conjTranspose_apply, QC, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal, Matrix.one_apply]
    simp only [Matrix.one_apply, Matrix.transpose_apply, Complex.ofReal_add,
      Complex.ofReal_mul] at h
    split_ifs at h ⊢ <;> simpa using h
  refine ⟨D * QC, Submonoid.mul_mem _ hD_unit hQC_unit, fun i ↦ ?_⟩
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · simp only [D, QC, Matrix.diagonal_apply_eq, Matrix.map_apply, hQdiag i, phase]
    split_ifs with h0
    · simp [r, h0]
    · have hrpos : (r i : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      exact div_mul_cancel₀ _ hrpos
  · intro k _ hk
    simp [D, Matrix.diagonal_apply_ne _ (Ne.symm hk)]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Horn's Theorem (1954) for `U(3)`**: `(d₀, d₁, d₂) ∈ ℂ³` occurs as the diagonal of a `3 × 3`
unitary matrix iff `HornCondition3 d` holds (`main.tex:335-339`, corrected inequality sign). -/
theorem exists_unitaryGroup_diag_iff (d : Fin 3 → ℂ) :
    (∃ U ∈ Matrix.unitaryGroup (Fin 3) ℂ, ∀ i : Fin 3, U i i = d i) ↔ HornCondition3 d :=
  ⟨fun ⟨_, hU, hd⟩ ↦ by simpa [hd] using hornCondition3_of_mem_unitaryGroup hU,
    exists_unitaryGroup_diag_of_hornCondition3⟩

/-- Scaled Horn condition for `(x₁, y₂, z₃) / χ^f` (`main.tex:336-339`, repaired). -/
theorem exists_unitaryGroup_diag_scaled_iff (f : ℕ) (x₁ y₂ z₃ : ℂ) :
    (∃ U ∈ Matrix.unitaryGroup (Fin 3) ℂ,
        U 0 0 = x₁ / chiC ^ f ∧ U 1 1 = y₂ / chiC ^ f ∧ U 2 2 = z₃ / chiC ^ f) ↔
      let B := Real.sqrt 3 ^ f
      ‖x₁‖ ≤ B ∧ ‖y₂‖ ≤ B ∧ ‖z₃‖ ≤ B ∧
      ‖x₁‖ + ‖y₂‖ - ‖z₃‖ ≤ B ∧
      ‖x₁‖ + ‖z₃‖ - ‖y₂‖ ≤ B ∧
      ‖y₂‖ + ‖z₃‖ - ‖x₁‖ ≤ B := by
  have hBpos : 0 < Real.sqrt 3 ^ f := by positivity
  have hchi : ‖chiC ^ f‖ = Real.sqrt 3 ^ f := by rw [norm_pow, norm_chiC]
  let d : Fin 3 → ℂ := fun i ↦
    if i = 0 then x₁ / chiC ^ f else if i = 1 then y₂ / chiC ^ f else z₃ / chiC ^ f
  have hiff : (∃ U ∈ Matrix.unitaryGroup (Fin 3) ℂ,
        U 0 0 = x₁ / chiC ^ f ∧ U 1 1 = y₂ / chiC ^ f ∧ U 2 2 = z₃ / chiC ^ f) ↔
      (∃ U ∈ Matrix.unitaryGroup (Fin 3) ℂ, ∀ i : Fin 3, U i i = d i) := by
    constructor
    · rintro ⟨U, hU, h0, h1, h2⟩
      refine ⟨U, hU, fun i ↦ ?_⟩
      fin_cases i <;> simp [d, h0, h1, h2]
    · rintro ⟨U, hU, hall⟩
      exact ⟨U, hU, by simpa [d] using hall 0, by simpa [d] using hall 1, by simpa [d] using hall 2⟩
  rw [hiff, exists_unitaryGroup_diag_iff, hornCondition3_iff]
  have hd0 : ‖d 0‖ = ‖x₁‖ / Real.sqrt 3 ^ f := by simp [d, hchi]
  have hd1 : ‖d 1‖ = ‖y₂‖ / Real.sqrt 3 ^ f := by simp [d, hchi]
  have hd2 : ‖d 2‖ = ‖z₃‖ / Real.sqrt 3 ^ f := by simp [d, hchi]
  constructor
  · rintro ⟨hle, h1, h2, h3⟩
    have h0' := hle 0; have h1' := hle 1; have h2' := hle 2
    rw [hd0, div_le_one hBpos] at h0'
    rw [hd1, div_le_one hBpos] at h1'
    rw [hd2, div_le_one hBpos] at h2'
    rw [hd0, hd1, hd2, ← add_div, ← sub_div, div_le_one hBpos] at h1 h2 h3
    exact ⟨h0', h1', h2', h1, h2, h3⟩
  · rintro ⟨h0', h1', h2', h1, h2, h3⟩
    refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
    · fin_cases i
      · dsimp only [Fin.zero_eta]; rw [hd0, div_le_one hBpos]; exact h0'
      · dsimp only [Fin.mk_one]; rw [hd1, div_le_one hBpos]; exact h1'
      · dsimp only [Fin.reduceFinMk]; rw [hd2, div_le_one hBpos]; exact h2'
    · rw [hd0, hd1, hd2, ← add_div, ← sub_div, div_le_one hBpos]; exact h1
    · rw [hd0, hd1, hd2, ← add_div, ← sub_div, div_le_one hBpos]; exact h2
    · rw [hd0, hd1, hd2, ← add_div, ← sub_div, div_le_one hBpos]; exact h3

/-- **Refutation of the literal reversed strict inequality in Eq. (`eq:alfred-horn-conditions`,
`main.tex:337`)**: no `3 × 3` unitary matrix ever satisfies `|U₀₀| + |U₁₁| - |U₂₂| > 1`. -/
theorem not_paper_horn_literal_of_mem_unitaryGroup {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    ¬ (‖U 0 0‖ + ‖U 1 1‖ - ‖U 2 2‖ > 1) := by
  have h := (hornCondition3_of_mem_unitaryGroup hU).2.1
  linarith

/-- Concrete counterexample to literal Eq. (`eq:alfred-horn-conditions`, `main.tex:337`):
the identity matrix `I₃ ∈ U(3, ℛ_{3,χ})` (`f = 0`, `x₁ = y₂ = z₃ = 1`) fails
`|x₁| + |y₂| - |z₃| > √3^0`. -/
theorem paper_horn_literal_counterexample_id :
    let U : Matrix (Fin 3) (Fin 3) ℂ := 1
    U ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    ¬ (‖U 0 0‖ + ‖U 1 1‖ - ‖U 2 2‖ > Real.sqrt 3 ^ 0) := by
  refine ⟨one_mem _, ?_⟩
  simp

/-! ### 6. Off-Diagonal Norm Bound & Algorithm 1 Soundness (`main.tex:344-389`) -/

/-- Column norm equation `|x₁|² + |x₂|² + |x₃|² = 3^f` (`eq:off-diag`, `main.tex:347`). -/
theorem off_diag_norm_sum_eq {f : ℕ} {x₁ x₂ x₃ : EisensteinInt}
    (hunit : ‖eisToComplex x₁ / chiC ^ f‖ ^ 2 + ‖eisToComplex x₂ / chiC ^ f‖ ^ 2 +
      ‖eisToComplex x₃ / chiC ^ f‖ ^ 2 = 1) :
    ‖eisToComplex x₁‖ ^ 2 + ‖eisToComplex x₂‖ ^ 2 + ‖eisToComplex x₃‖ ^ 2 = (3 : ℝ) ^ f := by
  have h3f : ‖chiC ^ f‖ ^ 2 = (3 : ℝ) ^ f := by
    rw [norm_pow, norm_chiC, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [norm_div, norm_div, norm_div, div_pow, div_pow, div_pow, h3f, ← add_div, ← add_div] at hunit
  have hpos : (3 : ℝ) ^ f ≠ 0 := by positivity
  exact (div_eq_one_iff_eq hpos).mp hunit

/-- Upper bound on the off-diagonal norm equation target `N ≤ 3^{2⌈f/2⌉}(ε² - ε⁴/4)`
(`main.tex:352-355`). -/
theorem off_diag_norm_bound {f : ℕ} {x : EisensteinInt} {u : ℂ} {ε : ℝ}
    (hu : ‖u‖ = 1) (hε0 : 0 ≤ ε) (hε2 : ε ≤ Real.sqrt 2)
    (hre : (eisToComplex x / chiC ^ f * u).re ≥ eta ε) :
    (3 : ℝ) ^ f - ‖eisToComplex x‖ ^ 2 ≤ (3 : ℝ) ^ (2 * ceilHalf f) * (ε ^ 2 - ε ^ 4 / 4) := by
  have h3f : ‖chiC ^ f‖ = Real.sqrt 3 ^ f := by rw [norm_pow, norm_chiC]
  have h3f_sq : (Real.sqrt 3 ^ f) ^ 2 = (3 : ℝ) ^ f := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have heta_nn : 0 ≤ eta ε := by
    rw [eta_eq]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hnorm_ge : eta ε ≤ ‖eisToComplex x / chiC ^ f‖ := by
    calc eta ε ≤ (eisToComplex x / chiC ^ f * u).re := hre
      _ ≤ ‖eisToComplex x / chiC ^ f * u‖ := Complex.re_le_norm _
      _ = ‖eisToComplex x / chiC ^ f‖ * ‖u‖ := norm_mul _ _
      _ = ‖eisToComplex x / chiC ^ f‖ := by rw [hu, mul_one]
  have hsq : eta ε ^ 2 ≤ ‖eisToComplex x‖ ^ 2 / (3 : ℝ) ^ f := by
    rw [← h3f_sq, ← h3f, ← div_pow, ← norm_div]
    nlinarith [norm_nonneg (eisToComplex x / chiC ^ f)]
  have hpos3 : (0 : ℝ) < (3 : ℝ) ^ f := by positivity
  have hx_ge : (3 : ℝ) ^ f * eta ε ^ 2 ≤ ‖eisToComplex x‖ ^ 2 := (le_div_iff₀' hpos3).mp hsq
  have h1 : (3 : ℝ) ^ f - ‖eisToComplex x‖ ^ 2 ≤ (3 : ℝ) ^ f * (ε ^ 2 - ε ^ 4 / 4) := by
    have heq : (3 : ℝ) ^ f * (1 - eta ε ^ 2) = (3 : ℝ) ^ f * (ε ^ 2 - ε ^ 4 / 4) := by
      rw [eta_eq]; ring
    linarith
  have hexp_le : f ≤ 2 * ceilHalf f := by
    have := two_mul_ceilHalf_eq f; omega
  have hpow_le : (3 : ℝ) ^ f ≤ (3 : ℝ) ^ (2 * ceilHalf f) := by
    exact pow_le_pow_right₀ (by norm_num) hexp_le
  have hfac_nn : 0 ≤ ε ^ 2 - ε ^ 4 / 4 := by
    have : ε ^ 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [sq_nonneg ε]
  exact le_trans h1 (mul_le_mul_of_nonneg_right hpow_le hfac_nn)

/-- **Algorithm 1 Soundness (`alg:full-approx-algorithm`, `main.tex:361-389`)**: any unitary matrix
`V ∈ U(3, ℛ_{3,χ})` completed from a candidate diagonal `(x₁, y₂, z₃) / χ^f` satisfying
Eq. (`eq:conditions-diag`) with `ε₁² + ε₂² + ε₃² ≤ ε²` belongs to `(C + R)₃` and approximates
`R^Z_{(0,1)}(θ)` within Frobenius error `ε`. -/
theorem exhaustive_search_sound {θ ε ε₁ ε₂ ε₃ : ℝ} {f : ℕ}
    {x₁ y₂ z₃ : EisensteinInt} {V : Matrix.unitaryGroup (Fin 3) ℂ}
    (hε : 0 ≤ ε) (hsum : ε₁ ^ 2 + ε₂ ^ 2 + ε₃ ^ 2 ≤ ε ^ 2)
    (hV_loc : V ∈ unitaryEisensteinLoc)
    (hdiag0 : V.1 0 0 = eisToComplex x₁ / chiC ^ f)
    (hdiag1 : V.1 1 1 = eisToComplex y₂ / chiC ^ f)
    (hdiag2 : V.1 2 2 = eisToComplex z₃ / chiC ^ f)
    (h1 : (eisToComplex (gammaFactor f * x₁) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)).re ≥
      radiusR1 f ε₁)
    (h2 : (eisToComplex (gammaFactor f * y₂) * Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I)).re ≥
      radiusR1 f ε₂)
    (h3 : (eisToComplex (gammaFactor f * z₃)).re ≥ radiusR1 f ε₃) :
    V ∈ cliffordRGroup ∧ frobeniusNorm (qutritRZ01 θ - V.1) ≤ ε := by
  refine ⟨by rw [cliffordRGroup_eq_unitaryEisensteinLoc]; exact hV_loc, ?_⟩
  apply frobeniusNorm_le_of_diag_conditions hε hsum V.2
  · rw [hdiag0]
    exact (diag_constraint_iff_transformed f x₁ _ ε₁).mpr h1
  · rw [hdiag1]
    exact (diag_constraint_iff_transformed f y₂ _ ε₂).mpr h2
  · rw [hdiag2]
    simpa using (diag_constraint_iff_transformed f z₃ 1 ε₃).mpr (by simpa using h3)

/-! ### 7. 2D Circular Segment Area, Counterexample to `main.tex:394`, and Complexity -/

/-- Exact area `r₂² (φ - sin φ cos φ)` of the 2D circular segment
`{ (x, y) ∈ ℝ² | x ≥ r₂ (1 - ε²/2), x² + y² ≤ r₂² }` where `φ = arccos(1 - ε²/2)`. -/
noncomputable def circularSegmentArea (r₂ ε : ℝ) : ℝ :=
  let φ := Real.arccos (eta ε)
  r₂ ^ 2 * (φ - Real.sin φ * Real.cos φ)

/-- Exact integral formula for the 2D circular segment area (`∫_{r₁}^{r₂} 2 √(r₂² - t²) dt =
r₂² (φ - sin φ cos φ)`). -/
theorem integral_circularSegment_eq {r₂ ε : ℝ} (hr₂ : 0 < r₂)
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ Real.sqrt 2) :
    ∫ t in (r₂ * eta ε)..r₂, 2 * Real.sqrt (r₂ ^ 2 - t ^ 2) = circularSegmentArea r₂ ε := by
  set φ := Real.arccos (eta ε)
  have heta_lo : 0 ≤ eta ε := by
    rw [eta_eq]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have heta_hi : eta ε ≤ 1 := by rw [eta_eq]; nlinarith [sq_nonneg ε]
  have hcos_φ : Real.cos φ = eta ε := Real.cos_arccos (by linarith) heta_hi
  have hφ_nonneg : 0 ≤ φ := Real.arccos_nonneg _
  have hφ_le_pi : φ ≤ Real.pi := Real.arccos_le_pi _
  -- Change of variable `t = r₂ cos u`, `u ∈ [0, φ]`:
  have hderiv : ∀ u ∈ Set.uIcc 0 φ,
      HasDerivAt (fun u ↦ r₂ * Real.cos u) (-r₂ * Real.sin u) u := fun u _ ↦ by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos u).const_mul r₂
  have hcont : ContinuousOn (fun u ↦ -r₂ * Real.sin u) (Set.uIcc 0 φ) :=
    (Real.continuous_sin.const_mul (-r₂)).continuousOn
  have hfcont : ContinuousOn (fun t ↦ 2 * Real.sqrt (r₂ ^ 2 - t ^ 2))
      ((fun u ↦ r₂ * Real.cos u) '' Set.uIcc 0 φ) :=
    ((continuous_const.sub (continuous_pow 2)).sqrt.const_mul 2).continuousOn
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := φ) hderiv hcont hfcont
  rw [Real.cos_zero, mul_one, hcos_φ] at hsub
  have hflip : ∫ t in (r₂ * eta ε)..r₂, 2 * Real.sqrt (r₂ ^ 2 - t ^ 2) =
      -(∫ t in r₂..(r₂ * eta ε), 2 * Real.sqrt (r₂ ^ 2 - t ^ 2)) :=
    intervalIntegral.integral_symm _ _
  rw [hflip, ← hsub]
  dsimp only [Function.comp_apply]
  have hsimp : ∫ u in (0 : ℝ)..φ,
      (2 * Real.sqrt (r₂ ^ 2 - (r₂ * Real.cos u) ^ 2)) * (-r₂ * Real.sin u) =
      -(2 * r₂ ^ 2) * ∫ u in (0 : ℝ)..φ, Real.sin u ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hφ_nonneg] at hu
    have hsin_nn : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (le_trans hu.2 hφ_le_pi)
    have hrad : r₂ ^ 2 - (r₂ * Real.cos u) ^ 2 = (r₂ * Real.sin u) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq u
      nlinarith
    rw [hrad, Real.sqrt_sq (mul_nonneg (le_of_lt hr₂) hsin_nn)]
    ring
  rw [hsimp, neg_mul, neg_neg]
  have hint_sin2 : ∫ u in (0 : ℝ)..φ, Real.sin u ^ 2 = (φ - Real.sin φ * Real.cos φ) / 2 := by
    have h := integral_sin_pow (a := 0) (b := φ) (n := 0)
    simp only [Nat.zero_add, pow_zero, pow_one, Real.sin_zero, Real.cos_zero, zero_sub,
      Nat.cast_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
    linarith
  rw [hint_sin2]
  simp only [circularSegmentArea, φ]
  ring

/-- Elementary lower bound `x - x³ / 6 ≤ sin x` for all `x ≥ 0`. -/
private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t ↦ Real.sin t - (t - t ^ 3 / 6))
      (Real.cos t - (1 - t ^ 2 / 2)) t := fun t ↦ by
    have d3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (t ^ 2 / 2) t := by
      simpa [show (3 : ℝ) * t ^ (3 - 1) / 6 = t ^ 2 / 2 by ring] using
        (hasDerivAt_pow 3 t).div_const (6 : ℝ)
    exact (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub d3)
  have hmono : MonotoneOn (fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hderiv t).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)])
  have h0 := hmono (le_refl (0 : ℝ)) hx hx
  simp at h0
  linarith

/-- Exact closed form in terms of `ε`: `circularSegmentArea r₂ ε = r₂² (arccos(1 - ε²/2) -
(1 - ε²/2) ε √(1 - ε²/4))`. -/
theorem circularSegmentArea_eq_arccos {r₂ ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) :
    circularSegmentArea r₂ ε =
      r₂ ^ 2 * (Real.arccos (1 - ε ^ 2 / 2) -
        (1 - ε ^ 2 / 2) * (ε * Real.sqrt (1 - ε ^ 2 / 4))) := by
  simp only [circularSegmentArea, eta_eq]
  have hlo : -1 ≤ 1 - ε ^ 2 / 2 := by nlinarith
  have hhi : 1 - ε ^ 2 / 2 ≤ 1 := by nlinarith [sq_nonneg ε]
  rw [Real.cos_arccos hlo hhi, Real.sin_arccos]
  have hrad : 1 - (1 - ε ^ 2 / 2) ^ 2 = ε ^ 2 * (1 - ε ^ 2 / 4) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0]
  ring

/-- Asymptotic `Θ(r₂² ε³)` two-sided bound on the 2D circular segment area (`main.tex:396`):
for `0 ≤ ε ≤ 1`, `(1 / 2) r₂² ε³ ≤ circularSegmentArea r₂ ε ≤ (4 / 3) r₂² ε³`. -/
theorem circularSegmentArea_bounds {r₂ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 / 2 : ℝ) * r₂ ^ 2 * ε ^ 3 ≤ circularSegmentArea r₂ ε ∧
      circularSegmentArea r₂ ε ≤ (4 / 3 : ℝ) * r₂ ^ 2 * ε ^ 3 := by
  set φ := Real.arccos (eta ε)
  have heta_lo : 1 / 2 ≤ eta ε := by rw [eta_eq]; nlinarith
  have heta_hi : eta ε ≤ 1 := by rw [eta_eq]; nlinarith [sq_nonneg ε]
  have hcos : Real.cos φ = eta ε := Real.cos_arccos (by linarith) heta_hi
  have hφ_nn : 0 ≤ φ := Real.arccos_nonneg _
  have hφ_le_pi3 : φ ≤ Real.pi / 3 := by
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 3) (by linarith [Real.pi_pos])]
    rw [Real.cos_pi_div_three]
    exact Real.arccos_le_arccos heta_lo
  have hhalf : Real.sin (φ / 2) = ε / 2 := by
    have hsin_sq : Real.sin (φ / 2) ^ 2 = (1 - Real.cos φ) / 2 := by
      have h2 := Real.cos_two_mul' (φ / 2)
      have hsc := Real.sin_sq_add_cos_sq (φ / 2)
      have h2f : 2 * (φ / 2) = φ := by ring
      rw [h2f] at h2
      linarith
    rw [hcos, eta_eq] at hsin_sq
    have hnn : 0 ≤ Real.sin (φ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    nlinarith
  have hφ_ge_ε : ε ≤ φ := by
    have := Real.sin_le (by linarith : (0 : ℝ) ≤ φ / 2)
    rw [hhalf] at this; linarith
  have hφ_le_eps : φ ≤ (7 / 6 : ℝ) * ε := by
    have hlb : φ / 2 - (φ / 2) ^ 3 / 6 ≤ Real.sin (φ / 2) :=
      sub_cube_div_six_le_sin (by linarith)
    rw [hhalf] at hlb
    have hφ2_lt : φ / 2 < 2 / 3 := by linarith [Real.pi_lt_four]
    have hsq_le : (φ / 2) ^ 2 ≤ 4 / 9 := by nlinarith
    have hcube' : (φ / 2) ^ 3 / 6 ≤ (φ / 2) / 10 := by
      have hpow : (φ / 2) ^ 3 = (φ / 2) * (φ / 2) ^ 2 := by ring
      rw [hpow]; nlinarith
    nlinarith
  have hseg_int : φ - Real.sin φ * Real.cos φ = 2 * ∫ t in (0 : ℝ)..φ, Real.sin t ^ 2 := by
    have h := integral_sin_pow (a := 0) (b := φ) (n := 0)
    simp only [Nat.zero_add, pow_zero, pow_one, Real.sin_zero, Real.cos_zero, zero_sub,
      Nat.cast_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
    linarith
  have hcont_sin2 : Continuous (fun t : ℝ ↦ Real.sin t ^ 2) := Real.continuous_sin.pow 2
  have hupper_int : ∫ t in (0 : ℝ)..φ, Real.sin t ^ 2 ≤ φ ^ 3 / 3 := by
    have hle : ∫ t in (0 : ℝ)..φ, Real.sin t ^ 2 ≤ ∫ t in (0 : ℝ)..φ, t ^ 2 := by
      refine intervalIntegral.integral_mono_on hφ_nn
        (hcont_sin2.intervalIntegrable 0 φ) ((continuous_pow 2).intervalIntegrable 0 φ)
        fun t ht ↦ ?_
      have hsn : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
      have hst : Real.sin t ≤ t := Real.sin_le ht.1
      nlinarith
    have hint : ∫ t in (0 : ℝ)..φ, t ^ 2 = φ ^ 3 / 3 := by
      rw [integral_pow]; norm_num
    linarith
  have hlower_int : (1 / 4 : ℝ) * ε ^ 3 ≤ ∫ t in (0 : ℝ)..φ, Real.sin t ^ 2 := by
    have hsplit : ∫ t in (0 : ℝ)..ε, Real.sin t ^ 2 ≤ ∫ t in (0 : ℝ)..φ, Real.sin t ^ 2 := by
      have := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont_sin2.intervalIntegrable 0 ε) (hcont_sin2.intervalIntegrable ε φ)
      have hnonneg : 0 ≤ ∫ t in ε..φ, Real.sin t ^ 2 :=
        intervalIntegral.integral_nonneg hφ_ge_ε fun t _ ↦ sq_nonneg _
      linarith
    have hcont_poly : Continuous (fun t : ℝ ↦ t ^ 2 - t ^ 4 / 3) :=
      (continuous_pow 2).sub ((continuous_pow 4).div_const 3)
    have hpoly : ∫ t in (0 : ℝ)..ε, (t ^ 2 - t ^ 4 / 3) ≤ ∫ t in (0 : ℝ)..ε, Real.sin t ^ 2 := by
      refine intervalIntegral.integral_mono_on hε0
        (hcont_poly.intervalIntegrable 0 ε) (hcont_sin2.intervalIntegrable 0 ε) fun t ht ↦ ?_
      have h1 := sub_cube_div_six_le_sin ht.1
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have h2 : 0 ≤ t - t ^ 3 / 6 := by
        rw [show t ^ 3 = t * t ^ 2 by ring]; nlinarith [ht.1]
      nlinarith [sq_nonneg (t ^ 3 / 6)]
    have hint_poly : ∫ t in (0 : ℝ)..ε, (t ^ 2 - t ^ 4 / 3) = ε ^ 3 / 3 - ε ^ 5 / 15 := by
      rw [intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable 0 ε)
        (((continuous_pow 4).div_const 3).intervalIntegrable 0 ε),
        intervalIntegral.integral_div, integral_pow, integral_pow]
      ring
    have hbound : (1 / 4 : ℝ) * ε ^ 3 ≤ ε ^ 3 / 3 - ε ^ 5 / 15 := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hε3 : 0 ≤ ε ^ 3 := pow_nonneg hε0 3
      have hε5 : ε ^ 5 ≤ ε ^ 3 := by rw [show ε ^ 5 = ε ^ 3 * ε ^ 2 by ring]; nlinarith
      linarith
    linarith
  simp only [circularSegmentArea]
  rw [hseg_int]
  constructor
  · nlinarith [sq_nonneg r₂]
  · have hcube : φ ^ 3 ≤ ((7 / 6 : ℝ) * ε) ^ 3 := pow_le_pow_left₀ hφ_nn hφ_le_eps 3
    have h76 : (2 : ℝ) * (((7 / 6 : ℝ) * ε) ^ 3 / 3) ≤ (4 / 3 : ℝ) * ε ^ 3 := by
      have : (2 : ℝ) * ((7 / 6 : ℝ) ^ 3 / 3) ≤ 4 / 3 := by norm_num
      have hpow : ((7 / 6 : ℝ) * ε) ^ 3 = (7 / 6 : ℝ) ^ 3 * ε ^ 3 := by ring
      rw [hpow]
      nlinarith [pow_nonneg hε0 3]
    nlinarith [sq_nonneg r₂]

/-- Concrete counterexample to the 2D search-region area formula in Eq. (`main.tex:394`) at
`f = 0, r₂ = 1, ε = 1`: the true area is `π/3 - √3/4`, whereas `main.tex:394` gives `π/4`. -/
theorem searchRegion2D_area_paper_counterexample :
    let r₂ : ℝ := radiusR2 0
    let ε : ℝ := 1
    circularSegmentArea r₂ ε ≠
      r₂ ^ 2 * ε ^ 2 * (1 - ε ^ 2 / 4) * Real.arccos (1 - ε ^ 2 / 2) := by
  intro r₂ ε
  dsimp only [r₂, ε]
  rw [circularSegmentArea_eq_arccos (by norm_num) (by norm_num)]
  have hr2 : radiusR2 0 = 1 := by simp [radiusR2_eq, ceilHalf_eq]
  rw [hr2]
  have harccos : Real.arccos (1 - (1 : ℝ) ^ 2 / 2) = Real.pi / 3 := by
    have : (1 - (1 : ℝ) ^ 2 / 2) = 1 / 2 := by norm_num
    rw [this, ← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [harccos]
  have hsqrt : Real.sqrt (1 - (1 : ℝ) ^ 2 / 4) = Real.sqrt 3 / 2 := by
    have h1 : 1 - (1 : ℝ) ^ 2 / 4 = 3 / 4 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsqrt]
  intro heq
  have hpi : Real.pi = 3 * Real.sqrt 3 := by linarith
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have h3sq : 4 < 3 * Real.sqrt 3 := by
    have hsq3 : (3 / 2 : ℝ) < Real.sqrt 3 := by
      have : (3 / 2 : ℝ) ^ 2 < 3 := by norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    linarith
  linarith

/-- Geometric-series bound for the exhaustive-search complexity (`eq:full-complexity`,
`main.tex:405`). -/
theorem exhaustive_complexity_sum_le (fmax : ℕ) (ε : ℝ) :
    ∑ f ∈ Finset.range (fmax + 1), (3 : ℝ) ^ ((7 / 2 : ℝ) * (f : ℝ)) * ε ^ 10 ≤
      ((3 : ℝ) ^ (7 / 2 : ℝ) / ((3 : ℝ) ^ (7 / 2 : ℝ) - 1)) *
        (3 : ℝ) ^ ((7 / 2 : ℝ) * (fmax : ℝ)) * ε ^ 10 := by
  set r : ℝ := (3 : ℝ) ^ (7 / 2 : ℝ)
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr_sub_pos : 0 < r - 1 := by linarith
  have hterm : ∀ f : ℕ, (3 : ℝ) ^ ((7 / 2 : ℝ) * (f : ℝ)) = r ^ f := fun f ↦ by
    rw [← Real.rpow_natCast r f, ← Real.rpow_mul (by norm_num)]
  simp_rw [hterm, ← Finset.sum_mul]
  have hgeom : ∑ f ∈ Finset.range (fmax + 1), r ^ f = (r ^ (fmax + 1) - 1) / (r - 1) := by
    rw [geom_sum_eq (ne_of_gt hr_gt1)]
  rw [hgeom, pow_succ]
  have hle : (r ^ fmax * r - 1) / (r - 1) ≤ r / (r - 1) * r ^ fmax := by
    rw [div_mul_eq_mul_div, mul_comm r (r ^ fmax)]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hr_sub_pos)
  have hε10 : 0 ≤ ε ^ 10 := by positivity
  calc (r ^ fmax * r - 1) / (r - 1) * ε ^ 10
      ≤ (r / (r - 1) * r ^ fmax) * ε ^ 10 := mul_le_mul_of_nonneg_right hle hε10
    _ = r / (r - 1) * r ^ fmax * ε ^ 10 := rfl

/-- Exponent identity `3^{(7/2) c₁ log₃(1/ε)} ε¹⁰ = ε^{10 - (7/2) c₁}` (`eq:full-complexity`,
`main.tex:405`). -/
theorem exhaustive_complexity_exponent_eq {c₁ ε : ℝ} (hε : 0 < ε) :
    (3 : ℝ) ^ ((7 / 2 : ℝ) * (c₁ * Real.logb 3 (1 / ε))) * ε ^ (10 : ℝ) =
      ε ^ (10 - (7 / 2 : ℝ) * c₁) := by
  have hlog : (3 : ℝ) ^ (Real.logb 3 (1 / ε)) = 1 / ε :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have h1 : (3 : ℝ) ^ ((7 / 2 : ℝ) * (c₁ * Real.logb 3 (1 / ε))) =
      ((3 : ℝ) ^ (Real.logb 3 (1 / ε))) ^ ((7 / 2 : ℝ) * c₁) := by
    rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [h1, hlog, one_div, Real.inv_rpow (le_of_lt hε), ← Real.rpow_neg (le_of_lt hε),
    ← Real.rpow_add hε]
  congr 1; ring

/-- Volume-ratio lower bound on `c₁` (`main.tex:420-422`): if
`1 ≤ 2 · 3^{c₁ log₃(1/ε) - 1/2} · ε³` holds for all `ε ∈ (0, 1)`, then `3 ≤ c₁`. -/
theorem exhaustive_c1_lower_bound {c₁ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 : ℝ) ≤ 2 * (3 : ℝ) ^ (c₁ * Real.logb 3 (1 / ε) - 1 / 2) * ε ^ 3) :
    3 ≤ c₁ := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := 3 - c₁
  have hδ : 0 < δ := by linarith
  -- Choose `ε = 3^(-n)` with `n` large enough that `2 * 3^(-n * δ - 1/2) < 1`, i.e. `3^(n*δ) > 2`.
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn
  set ε : ℝ := (3 : ℝ) ^ (-(n : ℝ))
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by norm_num) _
  have hε1 : ε < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbound := h ε hε0 hε1
  have hlog : Real.logb 3 (1 / ε) = (n : ℝ) := by
    rw [one_div, show ε⁻¹ = (3 : ℝ) ^ (n : ℝ) by rw [← Real.rpow_neg (by norm_num)]; simp]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  have hε3 : ε ^ 3 = (3 : ℝ) ^ (-(3 * (n : ℝ))) := by
    rw [← Real.rpow_natCast ε 3, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  rw [hlog, hε3, mul_assoc, ← Real.rpow_add (by norm_num)] at hbound
  have hexp : c₁ * (n : ℝ) - 1 / 2 + -(3 * (n : ℝ)) = -((n : ℝ) * δ + 1 / 2) := by
    simp only [δ]; ring
  rw [hexp] at hbound
  have hnδ : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  have hpow_lt : (3 : ℝ) ^ (-((n : ℝ) * δ + 1 / 2)) < (3 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h3inv : (3 : ℝ) ^ (-1 : ℝ) = 1 / 3 := by
    rw [Real.rpow_neg_one]; ring
  linarith

end Papers.arxiv_2503_20203
