module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Haag, "Circularity and Symmetries of
   $p$ and $p^{2}$-polygons", arXiv:2511.15834, https://arxiv.org/abs/2511.15834. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_15834/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2511_15834.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Regular Unit-Circle Vertices and Planar Dihedral Isometries

Regular unit-circle vertex sets $V_n = \{v_k := e^{2\pi i k / n}\} \subset S^1 \subset \mathbb{C}$
and planar Euclidean linear isometries `dihedralComplexIsometry` realizing `DihedralGroup n` on
`ℂ ≃ₗᵢ[ℝ] ℂ`.

## Main declarations

- **Regular unit-circle vertices ($V_n \subset S^1 \subset \mathbb{C}$)**: `circleVertex`,
  `circleVertex_def`, `circleVertex_zero`, `circleVertexSet`, `circleVertexSet_def`,
  `mem_circleVertexSet_iff`, `norm_circleVertex`, `circleVertex_mem_sphere`, `circleVertex_ne_zero`,
  `circleVertex_add`, `circleVertex_neg`, `circleVertex_sub`, `circleVertex_inv`,
  `circleVertex_injective`, `ncard_circleVertexSet`.
- **Planar dihedral isometries (`ℂ ≃ₗᵢ[ℝ] ℂ`)**: `unitComplexIsometry`,
  `dihedralComplexIsometry`, `dihedralComplexIsometry_def`, `dihedralComplexIsometry_r_apply`,
  `dihedralComplexIsometry_sr_apply`, `dihedralComplexIsometry_one`,
  `dihedralComplexIsometry_mul`, `dihedralComplexIsometry_circleVertex`,
  `dihedralComplexIsometry_sr_involutive`, `dihedralComplexIsometry_sr_mem_axis`,
  `dihedralComplexIsometry_sr_eq_self_iff`.

## Source correspondence

Corresponds to `p_und_pQuadrat_merged_for_Arxiv.tex`:
- Part I, Section 2: `circleVertex`, `circleVertexSet`,
  `norm_circleVertex`, `circleVertex_mem_sphere`, `circleVertex_injective`,
  `ncard_circleVertexSet`.
- Part I, Section 4:
  `dihedralComplexIsometry`, `dihedralComplexIsometry_mul`, `dihedralComplexIsometry_circleVertex`,
  `dihedralComplexIsometry_sr_eq_self_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15834

open scoped Papers.arxiv_2511_15834

/-! ### 1. Regular Unit-Circle Vertices $V_n \subset S^1 \subset \mathbb{C}$ -/

section CircleVertices

/-- The $k$-th regular unit-circle vertex $v_k = \exp(2 \pi i k / n) \in \mathbb{C}$ indexed by
`k : ZMod n`. -/
noncomputable def circleVertex (n : ℕ) (k : ZMod n) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))

theorem circleVertex_def (n : ℕ) (k : ZMod n) :
    circleVertex n k = Complex.exp (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) := by rfl

/-- The `0`-th regular vertex on the unit circle is `1 : ℂ`. -/
@[simp] theorem circleVertex_zero (n : ℕ) : circleVertex n 0 = 1 := by
  simp [circleVertex_def]

/-- The set $V_n = \{ v_k \mid k \in \mathbb{Z}/n\mathbb{Z} \} \subset \mathbb{C}$ of regular
$n$-polygon vertices on the unit circle. -/
noncomputable def circleVertexSet (n : ℕ) : Set ℂ := Set.range (circleVertex n)

theorem circleVertexSet_def (n : ℕ) : circleVertexSet n = Set.range (circleVertex n) := by rfl

@[simp, grind =] theorem mem_circleVertexSet_iff {n : ℕ} {z : ℂ} :
    z ∈ circleVertexSet n ↔ ∃ k : ZMod n, circleVertex n k = z := by rfl

/-- Real-angle exponential form of `circleVertex n k`. -/
theorem circleVertex_eq_exp_ofReal_mul_I (n : ℕ) (k : ZMod n) :
    circleVertex n k = Complex.exp (↑(2 * Real.pi * (k.val : ℝ) / (n : ℝ)) * Complex.I) := by
  rw [circleVertex_def]; congr 1; push_cast; ring

/-- Every `circleVertex n k` has Euclidean norm `1` in `ℂ`. -/
@[simp] theorem norm_circleVertex (n : ℕ) (k : ZMod n) : ‖circleVertex n k‖ = 1 := by
  rw [circleVertex_eq_exp_ofReal_mul_I]; exact Complex.norm_exp_ofReal_mul_I _

/-- Every `circleVertex n k` lies on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem circleVertex_mem_sphere (n : ℕ) (k : ZMod n) :
    circleVertex n k ∈ Metric.sphere (0 : ℂ) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_circleVertex n k)

/-- Every `circleVertex n k` is nonzero. -/
theorem circleVertex_ne_zero (n : ℕ) (k : ZMod n) : circleVertex n k ≠ 0 := by
  rw [circleVertex_def]; exact Complex.exp_ne_zero _

private lemma exp_two_pi_I_int_div (n : ℕ) [NeZero n] (m : ℤ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) =
      circleVertex n (m : ZMod n) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmod : (((m : ZMod n).val : ℤ) : ZMod n) = (m : ZMod n) := by simp
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod
  rw [circleVertex_def, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨q, ?_⟩
  have hm : (m : ℂ) = ((m : ZMod n).val : ℂ) + (n : ℂ) * (q : ℂ) := by
    exact_mod_cast (show m = ((m : ZMod n).val : ℤ) + (n : ℤ) * q by linarith)
  rw [hm]; field_simp [hn0]

/-- Addition in `ZMod n` (`n ≠ 0`) corresponds to complex multiplication on `circleVertex n`. -/
theorem circleVertex_add (n : ℕ) [NeZero n] (a b : ZMod n) :
    circleVertex n (a + b) = circleVertex n a * circleVertex n b := by
  have hab : (((a.val : ℤ) + (b.val : ℤ) : ℤ) : ZMod n) = a + b := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hab, ← exp_two_pi_I_int_div n ((a.val : ℤ) + (b.val : ℤ)), circleVertex_def,
    circleVertex_def, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Negation in `ZMod n` (`n ≠ 0`) corresponds to complex conjugation on `circleVertex n`. -/
theorem circleVertex_neg (n : ℕ) [NeZero n] (a : ZMod n) :
    circleVertex n (-a) = starRingEnd ℂ (circleVertex n a) := by
  have ha : ((-(a.val : ℤ) : ℤ) : ZMod n) = -a := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [← ha, ← exp_two_pi_I_int_div n (-(a.val : ℤ)), circleVertex_eq_exp_ofReal_mul_I,
    ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

/-- Subtraction in `ZMod n` (`n ≠ 0`) sends `a - b` to
`circleVertex n a * starRingEnd ℂ (circleVertex n b)`. -/
theorem circleVertex_sub (n : ℕ) [NeZero n] (a b : ZMod n) :
    circleVertex n (a - b) = circleVertex n a * starRingEnd ℂ (circleVertex n b) := by
  rw [sub_eq_add_neg, circleVertex_add, circleVertex_neg]

/-- Multiplicative inverse of `circleVertex n a` (`n ≠ 0`) equals its complex conjugate. -/
theorem circleVertex_inv (n : ℕ) [NeZero n] (a : ZMod n) :
    (circleVertex n a)⁻¹ = starRingEnd ℂ (circleVertex n a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← circleVertex_neg, ← circleVertex_add, add_neg_cancel, circleVertex_zero]

/-- For `n ≠ 0`, the vertex map `circleVertex n : ZMod n → ℂ` is injective. -/
theorem circleVertex_injective (n : ℕ) [NeZero n] : Function.Injective (circleVertex n) := by
  intro a b hab
  have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [circleVertex_def, circleVertex_def, Complex.exp_eq_exp_iff_exists_int] at hab
  obtain ⟨q, hq⟩ := hab
  have hmul : 2 * ↑Real.pi * Complex.I * (a.val : ℂ) =
      2 * ↑Real.pi * Complex.I * ((b.val : ℂ) + (q : ℂ) * (n : ℂ)) := by
    have hq' := congrArg (· * (n : ℂ)) hq
    simp only [add_mul, div_mul_cancel₀ _ hn0] at hq'; linear_combination hq'
  have hint : (a.val : ℤ) = (b.val : ℤ) + q * (n : ℤ) := by
    exact_mod_cast mul_left_cancel₀ h2piI hmul
  have hq0 : q = 0 := by
    nlinarith [Nat.cast_lt (α := ℤ).mpr a.val_lt, Nat.cast_lt (α := ℤ).mpr b.val_lt,
      Nat.cast_nonneg (α := ℤ) a.val, Nat.cast_nonneg (α := ℤ) b.val]
  subst hq0
  exact ZMod.val_injective n (by omega)

/-- For `0 < n`, the unit-circle vertex set `circleVertexSet n` has cardinality `n`. -/
theorem ncard_circleVertexSet {n : ℕ} (hn : 0 < n) : (circleVertexSet n).ncard = n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [circleVertexSet_def, ← Set.image_univ,
    Set.ncard_image_of_injective _ (circleVertex_injective n), Set.ncard_univ,
    Nat.card_eq_fintype_card, ZMod.card]

end CircleVertices

/-! ### 2. Planar Dihedral Isometries on $\mathbb{C}$ (`dihedralComplexIsometry`) -/

section DihedralIsometry

/-- Multiplication in `ℂ` by a unit-norm complex number `u` (`‖u‖ = 1`), bundled as an `ℝ`-linear
isometric equivalence `ℂ ≃ₗᵢ[ℝ] ℂ`. -/
noncomputable def unitComplexIsometry (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun z ↦ u * z
      map_add' := fun x y ↦ mul_add u x y
      map_smul' := fun r x ↦ by simp [Algebra.smul_def, mul_left_comm]
      invFun := fun z ↦ starRingEnd ℂ u * z
      left_inv := fun z ↦ by
        dsimp only
        rw [← mul_assoc, mul_comm (starRingEnd ℂ u) u, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one, one_mul]
      right_inv := fun z ↦ by
        dsimp only
        rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
          Complex.ofReal_one, one_mul] }
  norm_map' z := show ‖u * z‖ = ‖z‖ by rw [norm_mul, hu, one_mul]

theorem unitComplexIsometry_def (u : ℂ) (hu : ‖u‖ = 1) :
    (unitComplexIsometry u hu : ℂ → ℂ) = fun z ↦ u * z := by rfl

@[simp, grind =] theorem unitComplexIsometry_apply (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    unitComplexIsometry u hu z = u * z := by rfl

@[simp, grind =] theorem unitComplexIsometry_symm_apply (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    (unitComplexIsometry u hu).symm z = starRingEnd ℂ u * z := by rfl

/-- Planar Euclidean linear isometry (`ℂ ≃ₗᵢ[ℝ] ℂ`) realizing `g : DihedralGroup n`: for `n ≠ 0`,
`DihedralGroup.r r` acts as rotation `z ↦ circleVertex n (-r) * z` and `DihedralGroup.sr s` acts as
reflection `z ↦ circleVertex n s * starRingEnd ℂ z` (degenerating at `n = 0` to the identity on
rotations and complex conjugation on reflections). -/
noncomputable def dihedralComplexIsometry (n : ℕ) (g : DihedralGroup n) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  if hn : n = 0 then
    match g with
    | .r _ => LinearIsometryEquiv.refl ℝ ℂ
    | .sr _ => Complex.conjLIE
  else
    have : NeZero n := ⟨hn⟩
    match g with
    | .r r => unitComplexIsometry (circleVertex n (-r)) (norm_circleVertex n (-r))
    | .sr s =>
      Complex.conjLIE.trans (unitComplexIsometry (circleVertex n s) (norm_circleVertex n s))

theorem dihedralComplexIsometry_def (n : ℕ) (g : DihedralGroup n) :
    dihedralComplexIsometry n g =
      if hn : n = 0 then
        match g with
        | .r _ => LinearIsometryEquiv.refl ℝ ℂ
        | .sr _ => Complex.conjLIE
      else
        have : NeZero n := ⟨hn⟩
        match g with
        | .r r => unitComplexIsometry (circleVertex n (-r)) (norm_circleVertex n (-r))
        | .sr s =>
          Complex.conjLIE.trans
            (unitComplexIsometry (circleVertex n s) (norm_circleVertex n s)) := by rfl

@[simp, grind =] theorem dihedralComplexIsometry_r_apply (n : ℕ) [NeZero n] (r : ZMod n) (z : ℂ) :
    dihedralComplexIsometry n (.r r) z = circleVertex n (-r) * z := by
  simp [dihedralComplexIsometry_def, NeZero.ne n]

@[simp, grind =] theorem dihedralComplexIsometry_sr_apply (n : ℕ) [NeZero n] (s : ZMod n) (z : ℂ) :
    dihedralComplexIsometry n (.sr s) z = circleVertex n s * starRingEnd ℂ z := by
  simp [dihedralComplexIsometry_def, NeZero.ne n]

/-- The identity element `1 : DihedralGroup n` acts on `ℂ` as `LinearIsometryEquiv.refl ℝ ℂ`. -/
@[simp] theorem dihedralComplexIsometry_one (n : ℕ) :
    dihedralComplexIsometry n 1 = LinearIsometryEquiv.refl ℝ ℂ := by
  ext z
  by_cases hn : n = 0
  · subst hn; rfl
  · have : NeZero n := ⟨hn⟩
    rw [DihedralGroup.one_def, dihedralComplexIsometry_r_apply, neg_zero, circleVertex_zero,
      one_mul]
    rfl

/-- `dihedralComplexIsometry n` is a left group action homomorphism from `DihedralGroup n` to
isometries of `ℂ`. -/
theorem dihedralComplexIsometry_mul (n : ℕ) (g h : DihedralGroup n) (z : ℂ) :
    dihedralComplexIsometry n (g * h) z =
      dihedralComplexIsometry n g (dihedralComplexIsometry n h z) := by
  by_cases hn : n = 0
  · subst hn
    rcases g with r | s <;> rcases h with r' | s' <;> simp [dihedralComplexIsometry_def]
  · have : NeZero n := ⟨hn⟩
    rcases g with r | s <;> rcases h with r' | s'
    · simp only [DihedralGroup.r_mul_r, dihedralComplexIsometry_r_apply]
      rw [show -(r + r') = -r + -r' by ring, circleVertex_add, mul_assoc]
    · simp only [DihedralGroup.r_mul_sr, dihedralComplexIsometry_sr_apply,
        dihedralComplexIsometry_r_apply]
      rw [show s' - r = -r + s' by ring, circleVertex_add, mul_assoc]
    · simp only [DihedralGroup.sr_mul_r, dihedralComplexIsometry_sr_apply,
        dihedralComplexIsometry_r_apply, map_mul]
      rw [show s + r' = s - (-r') by ring, circleVertex_sub, mul_assoc]
    · simp only [DihedralGroup.sr_mul_sr, dihedralComplexIsometry_r_apply,
        dihedralComplexIsometry_sr_apply, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      rw [show -(s' - s) = s - s' by ring, circleVertex_sub, mul_assoc]

/-- Equivariance of `circleVertex n` (`n ≠ 0`) under the planar dihedral action
`dihedralComplexIsometry n`. -/
@[simp, grind =] theorem dihedralComplexIsometry_circleVertex (n : ℕ) [NeZero n]
    (g : DihedralGroup n) (k : ZMod n) :
    dihedralComplexIsometry n g (circleVertex n k) = circleVertex n (g • k) := by
  rcases g with r | s
  · rw [dihedralComplexIsometry_r_apply, r_smul_zmod, ← circleVertex_add]
    congr 1; ring
  · rw [dihedralComplexIsometry_sr_apply, sr_smul_zmod, ← circleVertex_sub]

/-- Every axial reflection `dihedralComplexIsometry n (.sr s)` is an involution on `ℂ`. -/
theorem dihedralComplexIsometry_sr_involutive (n : ℕ) (s : ZMod n) :
    Function.Involutive (dihedralComplexIsometry n (.sr s)) := fun z ↦ by
  rw [← dihedralComplexIsometry_mul, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero,
    dihedralComplexIsometry_one]
  rfl

/-- For `n ≠ 0` and `s : ZMod n`, a point `z : ℂ` is fixed by the reflection
`dihedralComplexIsometry n (.sr s)` iff it lies on the 1D reflection axis line
`{t • Complex.exp (↑Real.pi * Complex.I * (s.val : ℂ) / (n : ℂ)) | t : ℝ}`. -/
theorem dihedralComplexIsometry_sr_eq_self_iff (n : ℕ) [NeZero n] (s : ZMod n) (z : ℂ) :
    dihedralComplexIsometry n (.sr s) z = z ↔
      z ∈ {t • Complex.exp (↑Real.pi * Complex.I * (s.val : ℂ) / (n : ℂ)) | t : ℝ} := by
  let w : ℂ := Complex.exp (↑Real.pi * Complex.I * (s.val : ℂ) / (n : ℂ))
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hw_eq : w = Complex.exp (↑(Real.pi * (s.val : ℝ) / (n : ℝ)) * Complex.I) := by
    dsimp [w]; congr 1; push_cast; ring
  have hw_sq : w * w = circleVertex n s := by
    dsimp [w]; rw [circleVertex_def, ← Complex.exp_add]; congr 1; ring
  have hw_conj : starRingEnd ℂ w = w⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rw [hw_eq, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal, Complex.conj_I]
  rw [dihedralComplexIsometry_sr_apply, ← hw_sq]
  constructor
  · intro hz
    have hconj : starRingEnd ℂ (w⁻¹ * z) = w⁻¹ * z := by
      rw [map_mul, map_inv₀, hw_conj, inv_inv]
      calc
        w * starRingEnd ℂ z = w⁻¹ * (w * w * starRingEnd ℂ z) := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
        _ = w⁻¹ * z := by rw [hz]
    have him : (w⁻¹ * z).im = 0 := Complex.conj_eq_iff_im.mp hconj
    refine ⟨(w⁻¹ * z).re, ?_⟩
    have hre : ((w⁻¹ * z).re : ℂ) = w⁻¹ * z := Complex.ext rfl (by simp [him])
    change (w⁻¹ * z).re • w = z
    rw [Complex.real_smul, hre]
    calc
      w⁻¹ * z * w = z * (w⁻¹ * w) := by ring
      _ = z := by rw [inv_mul_cancel₀ hw0, mul_one]
  · rintro ⟨t, rfl⟩
    change w * w * starRingEnd ℂ (t • w) = t • w
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, hw_conj]
    calc
      w * w * (↑t * w⁻¹) = ↑t * (w * (w * w⁻¹)) := by ring
      _ = ↑t * w := by rw [mul_inv_cancel₀ hw0, mul_one]

/-- Every point on the 1D reflection axis line
`{t • Complex.exp (↑Real.pi * Complex.I * (s.val : ℂ) / (n : ℂ)) | t : ℝ}` (`n ≠ 0`) is fixed by
the reflection `dihedralComplexIsometry n (.sr s)`. -/
theorem dihedralComplexIsometry_sr_mem_axis (n : ℕ) [NeZero n] (s : ZMod n) {z : ℂ}
    (hz : z ∈ {t • Complex.exp (↑Real.pi * Complex.I * (s.val : ℂ) / (n : ℂ)) | t : ℝ}) :
    dihedralComplexIsometry n (.sr s) z = z :=
  (dihedralComplexIsometry_sr_eq_self_iff n s z).mpr hz

end DihedralIsometry

end Papers.arxiv_2511_15834
