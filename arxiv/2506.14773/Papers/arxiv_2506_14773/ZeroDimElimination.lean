module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Colangelo, "Configurations in the
   Euclidean plane associated to a system of equations", arXiv:2506.14773,
   https://arxiv.org/abs/2506.14773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14773.Configuration
public import Papers.arxiv_2506_14773.LinearRelations

/-!
# Similarity Normalization and Polynomial Elimination for `dim(V) = 0`

Formalizes Section 5, Subsection 5.2 (`Case dim(V) = 0`, lines 433–545) of Francesco Colangelo,
*"Configurations in the Euclidean plane associated to a system of equations"*
(`arXiv:2506.14773v1`):

- Planar similarity normalization sending $A \mapsto (0, 0)$ and $B \mapsto (1, 0)$
  (line 433): `normalizeSimil`, `normalizeComplexSimil`, `normalizeK`,
  `noThreeCollinear_normalizeSimil`, `noThreeCirclesCommonPoint_normalizeSimil`,
  `isRealSystemSolution_normalizeSimil_iff`, `isComplexSystemSolution_normalizeComplexSimil_iff`.
- Shifted rational variables $\bar{\Gamma}_T(Y) = \Gamma_T(Y) + \|T\|^2$ and normalized
  relations (`\label{eq081224A}`, `\label{eqEB1071224}`, `\label{eqG1071224}`,
  `\label{eqA151224}`, `\label{eqB151224}`): `gammaBarVal`,
  `IsComplexSystemSolution.normalized_gammaBar_eqs`,
  `IsComplexSystemSolution.normalized_det_gammaMatrix_eq_zero`,
  `IsComplexSystemSolution.normalized_gammaQuadRel_eq_zero`,
  `IsComplexSystemSolution.normalized_coord_zero_eq`,
  `IsComplexSystemSolution.normalized_coord_one_eq`.
- Eliminated degree-$6$ polynomial $H$ and degree-$4$ multilinear polynomial $F$ (lines 505–545,
  `\label{eq091224}`): `elimPolyH`, `elimPolyHTopCoeff`, `elimPolyU`, `elimPolyV`, `elimPolyF`,
  `elimPolyFTopCoeff`, `coeff_elimPolyH_top`, `coeff_elimPolyF_top`.
-/

@[expose] public section

namespace Papers.arxiv_2506_14773

/-! ### 1. Planar similarity normalization -/

/-- Planar orientation-preserving similarity sending `P 0` to `(0, 0)` and `P 1` to `(1, 0)`
(when `P 0 ≠ P 1`), obtained by translating by `-P 0`, rotating `P 1 - P 0` onto the positive
first axis, and scaling by `‖P 1 - P 0‖⁻¹`. -/
noncomputable def normalizeSimil (P : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (Q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let v := P 1 - P 0
  let s := ‖P 1 - P 0‖ ^ 2
  WithLp.toLp 2
    ![(v 0 * (Q 0 - P 0 0) + v 1 * (Q 1 - P 0 1)) / s,
      (-v 1 * (Q 0 - P 0 0) + v 0 * (Q 1 - P 0 1)) / s]

@[simp, grind =]
theorem normalizeSimil_apply_zero (P : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (Q : EuclideanSpace ℝ (Fin 2)) :
    normalizeSimil P Q 0 =
      ((P 1 0 - P 0 0) * (Q 0 - P 0 0) + (P 1 1 - P 0 1) * (Q 1 - P 0 1)) /
        ‖P 1 - P 0‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem normalizeSimil_apply_one (P : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (Q : EuclideanSpace ℝ (Fin 2)) :
    normalizeSimil P Q 1 =
      (-(P 1 1 - P 0 1) * (Q 0 - P 0 0) + (P 1 0 - P 0 0) * (Q 1 - P 0 1)) /
        ‖P 1 - P 0‖ ^ 2 :=
  rfl

/-- Inverse similarity map to `normalizeSimil P` when `P 0 ≠ P 1`. -/
def normalizeSimilInv (P : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (W : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let v := P 1 - P 0
  P 0 + WithLp.toLp 2 ![v 0 * W 0 - v 1 * W 1, v 1 * W 0 + v 0 * W 1]

/-- Rescaled parameter family `‖P 1 - P 0‖ ^ 2 * k i` accompanying `normalizeSimil P`. -/
noncomputable def normalizeK (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  fun i ↦ ‖P 1 - P 0‖ ^ 2 * k i

@[simp, grind =]
theorem normalizeK_apply (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) (i : Fin 4) :
    normalizeK P k i = ‖P 1 - P 0‖ ^ 2 * k i :=
  rfl

/-- Complexified similarity transformation on `Fin 2 → ℂ` corresponding to `normalizeSimil P`. -/
noncomputable def normalizeComplexSimil (P : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (Z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  let v := P 1 - P 0
  let s : ℂ := ((‖P 1 - P 0‖ ^ 2 : ℝ) : ℂ)
  ![((v 0 : ℂ) * (Z 0 - (P 0 0 : ℂ)) + (v 1 : ℂ) * (Z 1 - (P 0 1 : ℂ))) / s,
    (-(v 1 : ℂ) * (Z 0 - (P 0 0 : ℂ)) + (v 0 : ℂ) * (Z 1 - (P 0 1 : ℂ))) / s]

/-- Inverse complexified similarity transformation on `Fin 2 → ℂ`. -/
noncomputable def normalizeComplexSimilInv (P : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (W : Fin 2 → ℂ) : Fin 2 → ℂ :=
  let v := P 1 - P 0
  ![(P 0 0 : ℂ) + ((v 0 : ℂ) * W 0 - (v 1 : ℂ) * W 1),
    (P 0 1 : ℂ) + ((v 1 : ℂ) * W 0 + (v 0 : ℂ) * W 1)]

/-- Squared Euclidean distance in `EuclideanSpace ℝ (Fin 2)` expanded in coordinates. -/
theorem norm_sub_sq_eq_coords (A B : EuclideanSpace ℝ (Fin 2)) :
    ‖A - B‖ ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- Squared Euclidean distance between distinct points in `EuclideanSpace ℝ (Fin 2)` is
non-zero. -/
theorem norm_sub_sq_ne_zero {A B : EuclideanSpace ℝ (Fin 2)} (hne : A ≠ B) :
    ‖A - B‖ ^ 2 ≠ 0 := by
  rw [ne_eq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact hne

private lemma complex_norm_sub_sq_coords (A B : EuclideanSpace ℝ (Fin 2)) :
    ((‖A - B‖ ^ 2 : ℝ) : ℂ) =
      ((A 0 : ℂ) - (B 0 : ℂ)) ^ 2 + ((A 1 : ℂ) - (B 1 : ℂ)) ^ 2 := by
  exact_mod_cast norm_sub_sq_eq_coords A B

/-- `normalizeSimil P` sends `P 0` to the origin `0`. -/
@[simp]
theorem normalizeSimil_zero (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    normalizeSimil P (P 0) = 0 := by
  ext j; fin_cases j <;> simp

/-- When `P 0 ≠ P 1`, `normalizeSimil P` sends `P 1` to `(1, 0)`. -/
theorem normalizeSimil_one {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} (h01 : P 0 ≠ P 1) :
    normalizeSimil P (P 1) = WithLp.toLp 2 ![1, 0] := by
  set s : ℝ := ‖P 1 - P 0‖ ^ 2
  have hs : s ≠ 0 := norm_sub_sq_ne_zero h01.symm
  have hcoord : s = (P 1 0 - P 0 0) ^ 2 + (P 1 1 - P 0 1) ^ 2 :=
    norm_sub_sq_eq_coords (P 1) (P 0)
  ext j
  fin_cases j
  · change normalizeSimil P (P 1) 0 = 1
    rw [normalizeSimil_apply_zero]; change _ / s = 1; rw [div_eq_one_iff_eq hs, hcoord]; ring
  · change normalizeSimil P (P 1) 1 = 0
    rw [normalizeSimil_apply_one]; change _ / s = 0; rw [div_eq_zero_iff]; exact Or.inl (by ring)

/-- `normalizeSimilInv P` is a left inverse to `normalizeSimil P` when `P 0 ≠ P 1`. -/
theorem normalizeSimil_leftInverse {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} (h01 : P 0 ≠ P 1) :
    Function.LeftInverse (normalizeSimilInv P) (normalizeSimil P) := by
  intro Q
  set s : ℝ := ‖P 1 - P 0‖ ^ 2
  have hs : s ≠ 0 := norm_sub_sq_ne_zero h01.symm
  have hcoord : s = (P 1 0 - P 0 0) ^ 2 + (P 1 1 - P 0 1) ^ 2 :=
    norm_sub_sq_eq_coords (P 1) (P 0)
  ext j
  fin_cases j
  · change P 0 0 + ((P 1 0 - P 0 0) * normalizeSimil P Q 0 -
      (P 1 1 - P 0 1) * normalizeSimil P Q 1) = Q 0
    rw [normalizeSimil_apply_zero, normalizeSimil_apply_one]
    change P 0 0 + ((P 1 0 - P 0 0) * (_ / s) - (P 1 1 - P 0 1) * (_ / s)) = Q 0
    field_simp; rw [hcoord]; ring
  · change P 0 1 + ((P 1 1 - P 0 1) * normalizeSimil P Q 0 +
      (P 1 0 - P 0 0) * normalizeSimil P Q 1) = Q 1
    rw [normalizeSimil_apply_zero, normalizeSimil_apply_one]
    change P 0 1 + ((P 1 1 - P 0 1) * (_ / s) + (P 1 0 - P 0 0) * (_ / s)) = Q 1
    field_simp; rw [hcoord]; ring

/-- `normalizeSimilInv P` is a right inverse to `normalizeSimil P` when `P 0 ≠ P 1`. -/
theorem normalizeSimil_rightInverse {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} (h01 : P 0 ≠ P 1) :
    Function.RightInverse (normalizeSimilInv P) (normalizeSimil P) := by
  intro W
  set s : ℝ := ‖P 1 - P 0‖ ^ 2
  have hs : s ≠ 0 := norm_sub_sq_ne_zero h01.symm
  have hcoord : s = (P 1 0 - P 0 0) ^ 2 + (P 1 1 - P 0 1) ^ 2 :=
    norm_sub_sq_eq_coords (P 1) (P 0)
  have h0 : normalizeSimilInv P W 0 - P 0 0 =
      (P 1 0 - P 0 0) * W 0 - (P 1 1 - P 0 1) * W 1 := by simp [normalizeSimilInv]
  have h1 : normalizeSimilInv P W 1 - P 0 1 =
      (P 1 1 - P 0 1) * W 0 + (P 1 0 - P 0 0) * W 1 := by simp [normalizeSimilInv]
  ext j
  fin_cases j
  · change normalizeSimil P (normalizeSimilInv P W) 0 = W 0
    rw [normalizeSimil_apply_zero, h0, h1]; change _ / s = W 0; rw [div_eq_iff hs, hcoord]; ring
  · change normalizeSimil P (normalizeSimilInv P W) 1 = W 1
    rw [normalizeSimil_apply_one, h0, h1]; change _ / s = W 1; rw [div_eq_iff hs, hcoord]; ring

/-- `normalizeSimil P` scales squared Euclidean distances by `‖P 1 - P 0‖⁻²`. -/
theorem norm_normalizeSimil_sub_sq {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} (h01 : P 0 ≠ P 1)
    (Q T : EuclideanSpace ℝ (Fin 2)) :
    ‖normalizeSimil P Q - normalizeSimil P T‖ ^ 2 = ‖Q - T‖ ^ 2 / ‖P 1 - P 0‖ ^ 2 := by
  set s : ℝ := ‖P 1 - P 0‖ ^ 2
  have hs : s ≠ 0 := norm_sub_sq_ne_zero h01.symm
  have hcoord : s = (P 1 0 - P 0 0) ^ 2 + (P 1 1 - P 0 1) ^ 2 :=
    norm_sub_sq_eq_coords (P 1) (P 0)
  rw [norm_sub_sq_eq_coords, norm_sub_sq_eq_coords]
  simp only [normalizeSimil_apply_zero, normalizeSimil_apply_one]
  change (((P 1 0 - P 0 0) * (Q 0 - P 0 0) + (P 1 1 - P 0 1) * (Q 1 - P 0 1)) / s -
        ((P 1 0 - P 0 0) * (T 0 - P 0 0) + (P 1 1 - P 0 1) * (T 1 - P 0 1)) / s) ^ 2 +
      ((-(P 1 1 - P 0 1) * (Q 0 - P 0 0) + (P 1 0 - P 0 0) * (Q 1 - P 0 1)) / s -
        (-(P 1 1 - P 0 1) * (T 0 - P 0 0) + (P 1 0 - P 0 0) * (T 1 - P 0 1)) / s) ^ 2 =
    ((Q 0 - T 0) ^ 2 + (Q 1 - T 1) ^ 2) / s
  field_simp; rw [hcoord]; ring

/-- `normalizeSimil P` scales planar signed-area determinants by `‖P 1 - P 0‖⁻²`. -/
theorem planarDet_normalizeSimil {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} (h01 : P 0 ≠ P 1)
    (Q R T : EuclideanSpace ℝ (Fin 2)) :
    planarDet (normalizeSimil P Q) (normalizeSimil P R) (normalizeSimil P T) =
      planarDet Q R T / ‖P 1 - P 0‖ ^ 2 := by
  set s : ℝ := ‖P 1 - P 0‖ ^ 2
  have hs : s ≠ 0 := norm_sub_sq_ne_zero h01.symm
  have hcoord : s = (P 1 0 - P 0 0) ^ 2 + (P 1 1 - P 0 1) ^ 2 :=
    norm_sub_sq_eq_coords (P 1) (P 0)
  rw [planarDet_def, planarDet_def]
  simp only [normalizeSimil_apply_zero, normalizeSimil_apply_one]
  rw [show ‖P 1 - P 0‖ ^ 2 = s from rfl]
  field_simp; rw [hcoord]; ring

/-- `normalizeSimil P` preserves the non-collinearity condition `NoThreeCollinear`. -/
theorem noThreeCollinear_normalizeSimil {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hP : NoThreeCollinear P) :
    NoThreeCollinear (normalizeSimil P ∘ P) := by
  have h01 : P 0 ≠ P 1 := hP.injective.ne (by decide)
  have hs : ‖P 1 - P 0‖ ^ 2 ≠ 0 := norm_sub_sq_ne_zero h01.symm
  rw [noThreeCollinear_def]
  intro i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
  rw [not_collinear_triple_iff_planarDet_ne_zero, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, planarDet_normalizeSimil h01]
  exact div_ne_zero (hP.planarDet_ne_zero h₁₂ h₁₃ h₂₃) hs

/-- Under `NoThreeCollinear P`, the second coordinate of `normalizeSimil P (P 2)` is non-zero. -/
theorem normalizeSimil_apply_two_one_ne_zero {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hP : NoThreeCollinear P) :
    (normalizeSimil P (P 2)) 1 ≠ 0 := by
  have h01 : P 0 ≠ P 1 := hP.injective.ne (by decide)
  have hdet := (noThreeCollinear_normalizeSimil hP).planarDet_ne_zero
    (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have h0 : (normalizeSimil P ∘ P) 0 = 0 := normalizeSimil_zero P
  have h1 : (normalizeSimil P ∘ P) 1 = WithLp.toLp 2 ![1, 0] := normalizeSimil_one h01
  rw [h0, h1, planarDet_def] at hdet; simpa using hdet

/-- Under `NoThreeCollinear P`, the second coordinate of `normalizeSimil P (P 3)` is non-zero. -/
theorem normalizeSimil_apply_three_one_ne_zero {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hP : NoThreeCollinear P) :
    (normalizeSimil P (P 3)) 1 ≠ 0 := by
  have h01 : P 0 ≠ P 1 := hP.injective.ne (by decide)
  have hdet := (noThreeCollinear_normalizeSimil hP).planarDet_ne_zero
    (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by decide)
  have h0 : (normalizeSimil P ∘ P) 0 = 0 := normalizeSimil_zero P
  have h1 : (normalizeSimil P ∘ P) 1 = WithLp.toLp 2 ![1, 0] := normalizeSimil_one h01
  rw [h0, h1, planarDet_def] at hdet; simpa using hdet

/-- `normalizeSimil P` with `normalizeK P k` preserves `NoThreeCirclesCommonPoint`. -/
theorem noThreeCirclesCommonPoint_normalizeSimil {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {k : Fin 4 → ℝ} (h01 : P 0 ≠ P 1) (hC : NoThreeCirclesCommonPoint P k) :
    NoThreeCirclesCommonPoint (normalizeSimil P ∘ P) (normalizeK P k) := by
  set s : ℝ := ‖P 1 - P 0‖ ^ 2
  have hs : s ≠ 0 := norm_sub_sq_ne_zero h01.symm
  rw [noThreeCirclesCommonPoint_def]
  intro i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
  rw [Set.eq_empty_iff_forall_notMem]
  rintro W ⟨⟨h₁, h₂⟩, h₃⟩
  have hmem : ∀ i : Fin 4, W ∈ configCircle (normalizeSimil P (P i)) (normalizeK P k i) →
      normalizeSimilInv P W ∈ configCircle (P i) (k i) := by
    intro i hi
    rw [mem_configCircle_iff, normalizeK_apply] at hi
    rw [mem_configCircle_iff]
    have hW := norm_normalizeSimil_sub_sq h01 (normalizeSimilInv P W) (P i)
    rw [normalizeSimil_rightInverse h01 W] at hW
    rw [hW] at hi
    change s * k i * (‖normalizeSimilInv P W - P i‖ ^ 2 / s) = 1 at hi
    have hmul : k i * ‖normalizeSimilInv P W - P i‖ ^ 2 =
        s * k i * (‖normalizeSimilInv P W - P i‖ ^ 2 / s) := by field_simp
    rw [hmul, hi]
  exact hC.not_mem_three h₁₂ h₁₃ h₂₃ (hmem i₁ h₁) (hmem i₂ h₂) (hmem i₃ h₃)

/-- Real solutions of System (*) are preserved under `(normalizeSimil P ∘ P, normalizeK P k)`. -/
theorem isRealSystemSolution_normalizeSimil_iff {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {k : Fin 4 → ℝ} (h01 : P 0 ≠ P 1) {X Y : EuclideanSpace ℝ (Fin 2)} :
    IsRealSystemSolution (normalizeSimil P ∘ P) (normalizeK P k)
        (normalizeSimil P X) (normalizeSimil P Y) ↔
      IsRealSystemSolution P k X Y := by
  set s : ℝ := ‖P 1 - P 0‖ ^ 2
  have hs : s ≠ 0 := norm_sub_sq_ne_zero h01.symm
  have hinj : Function.Injective (normalizeSimil P) := (normalizeSimil_leftInverse h01).injective
  refine forall_congr' fun i ↦ ?_
  simp only [Function.comp_apply, normalizeK_apply, hinj.ne_iff, norm_normalizeSimil_sub_sq h01]
  change X ≠ P i ∧ Y ≠ P i ∧ 1 / (‖X - P i‖ ^ 2 / s) + 1 / (‖Y - P i‖ ^ 2 / s) = s * k i ↔ _
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro heq
  · apply mul_left_cancel₀ hs
    calc s * (1 / ‖X - P i‖ ^ 2 + 1 / ‖Y - P i‖ ^ 2)
        = 1 / (‖X - P i‖ ^ 2 / s) + 1 / (‖Y - P i‖ ^ 2 / s) := by field_simp
      _ = s * k i := heq
  · rw [← heq]; field_simp

/-- `normalizeComplexSimil P` commutes with `embedRealPlane`. -/
theorem normalizeComplexSimil_embedRealPlane (P : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (Q : EuclideanSpace ℝ (Fin 2)) :
    normalizeComplexSimil P (embedRealPlane Q) = embedRealPlane (normalizeSimil P Q) := by
  ext j; fin_cases j <;> simp [normalizeComplexSimil, normalizeSimil]

/-- `normalizeComplexSimilInv P` is a left inverse to `normalizeComplexSimil P` when
`P 0 ≠ P 1`. -/
theorem normalizeComplexSimil_leftInverse {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} (h01 : P 0 ≠ P 1) :
    Function.LeftInverse (normalizeComplexSimilInv P) (normalizeComplexSimil P) := by
  intro Z
  obtain ⟨sC, hsC_eq⟩ : ∃ sC : ℂ, ((‖P 1 - P 0‖ ^ 2 : ℝ) : ℂ) = sC := ⟨_, rfl⟩
  have hsC : sC ≠ 0 := hsC_eq ▸ Complex.ofReal_ne_zero.mpr (norm_sub_sq_ne_zero h01.symm)
  have hcoord : sC = ((P 1 0 : ℂ) - (P 0 0 : ℂ)) ^ 2 + ((P 1 1 : ℂ) - (P 0 1 : ℂ)) ^ 2 :=
    hsC_eq ▸ complex_norm_sub_sq_coords (P 1) (P 0)
  ext j
  fin_cases j
  · simp only [normalizeComplexSimil, normalizeComplexSimilInv, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply, Complex.ofReal_sub, hsC_eq]
    field_simp [hsC]; rw [hcoord]; ring
  · simp only [normalizeComplexSimil, normalizeComplexSimilInv, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply, Complex.ofReal_sub, hsC_eq]
    field_simp [hsC]; rw [hcoord]; ring

/-- `normalizeComplexSimilInv P` is a right inverse to `normalizeComplexSimil P` when
`P 0 ≠ P 1`. -/
theorem normalizeComplexSimil_rightInverse {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (h01 : P 0 ≠ P 1) :
    Function.RightInverse (normalizeComplexSimilInv P) (normalizeComplexSimil P) := by
  intro W
  obtain ⟨sC, hsC_eq⟩ : ∃ sC : ℂ, ((‖P 1 - P 0‖ ^ 2 : ℝ) : ℂ) = sC := ⟨_, rfl⟩
  have hsC : sC ≠ 0 := hsC_eq ▸ Complex.ofReal_ne_zero.mpr (norm_sub_sq_ne_zero h01.symm)
  have hcoord : sC = ((P 1 0 : ℂ) - (P 0 0 : ℂ)) ^ 2 + ((P 1 1 : ℂ) - (P 0 1 : ℂ)) ^ 2 :=
    hsC_eq ▸ complex_norm_sub_sq_coords (P 1) (P 0)
  ext j
  fin_cases j
  · simp only [normalizeComplexSimil, normalizeComplexSimilInv, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply, Complex.ofReal_sub, hsC_eq]
    rw [div_eq_iff hsC, hcoord]; ring
  · simp only [normalizeComplexSimil, normalizeComplexSimilInv, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply, Complex.ofReal_sub, hsC_eq]
    rw [div_eq_iff hsC, hcoord]; ring

/-- `normalizeComplexSimil P` scales `complexDistSq` by `‖P 1 - P 0‖⁻²`. -/
theorem complexDistSq_normalizeComplexSimil {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (h01 : P 0 ≠ P 1) (X Y : Fin 2 → ℂ) :
    complexDistSq (normalizeComplexSimil P X) (normalizeComplexSimil P Y) =
      complexDistSq X Y / ((‖P 1 - P 0‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨sC, hsC_eq⟩ : ∃ sC : ℂ, ((‖P 1 - P 0‖ ^ 2 : ℝ) : ℂ) = sC := ⟨_, rfl⟩
  have hsC : sC ≠ 0 := hsC_eq ▸ Complex.ofReal_ne_zero.mpr (norm_sub_sq_ne_zero h01.symm)
  have hcoord : sC = ((P 1 0 : ℂ) - (P 0 0 : ℂ)) ^ 2 + ((P 1 1 : ℂ) - (P 0 1 : ℂ)) ^ 2 :=
    hsC_eq ▸ complex_norm_sub_sq_coords (P 1) (P 0)
  rw [complexDistSq_def, complexDistSq_def]
  simp only [normalizeComplexSimil, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
    Complex.ofReal_sub, hsC_eq]
  field_simp [hsC]; rw [hcoord]; ring

/-- Complex solutions of System (*) are preserved under `(normalizeSimil P ∘ P, normalizeK P k)`
and `normalizeComplexSimil P`. -/
theorem isComplexSystemSolution_normalizeComplexSimil_iff
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} (h01 : P 0 ≠ P 1)
    {X Y : Fin 2 → ℂ} :
    IsComplexSystemSolution (normalizeSimil P ∘ P) (normalizeK P k)
        (normalizeComplexSimil P X) (normalizeComplexSimil P Y) ↔
      IsComplexSystemSolution P k X Y := by
  set sC : ℂ := ((‖P 1 - P 0‖ ^ 2 : ℝ) : ℂ)
  have hsC : sC ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_sub_sq_ne_zero h01.symm)
  refine forall_congr' fun i ↦ ?_
  simp only [Function.comp_apply, normalizeK_apply, ← normalizeComplexSimil_embedRealPlane,
    complexDistSq_normalizeComplexSimil h01, Complex.ofReal_mul]
  change complexDistSq X (embedRealPlane (P i)) / sC ≠ 0 ∧
      complexDistSq Y (embedRealPlane (P i)) / sC ≠ 0 ∧
      1 / (complexDistSq X (embedRealPlane (P i)) / sC) +
        1 / (complexDistSq Y (embedRealPlane (P i)) / sC) = sC * (k i : ℂ) ↔ _
  rw [div_ne_zero_iff, div_ne_zero_iff]
  simp only [hsC, ne_eq, not_false_eq_true, and_true]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro heq
  · apply mul_left_cancel₀ hsC
    calc sC * (1 / complexDistSq X (embedRealPlane (P i)) +
            1 / complexDistSq Y (embedRealPlane (P i)))
        = 1 / (complexDistSq X (embedRealPlane (P i)) / sC) +
            1 / (complexDistSq Y (embedRealPlane (P i)) / sC) := by field_simp
      _ = sC * (k i : ℂ) := heq
  · rw [← heq]; field_simp

/-! ### 2. Shifted rational functions `\bar{\Gamma}_T` and normalized equations -/

/-- Shifted auxiliary rational function
$\bar{\Gamma}_T(Y) = \Gamma_T(Y) + \|T\|^2 = \frac{\|Y - T\|^2}{k_T \|Y - T\|^2 - 1}$. -/
noncomputable def gammaBarVal (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) (Y : Fin 2 → ℂ) : ℂ :=
  gammaVal T kT Y + ((‖T‖ ^ 2 : ℝ) : ℂ)

/-- Rational fraction form of `gammaBarVal T kT Y`. -/
theorem gammaBarVal_eq_div (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) (Y : Fin 2 → ℂ) :
    gammaBarVal T kT Y =
      complexDistSq Y (embedRealPlane T) /
        ((kT : ℂ) * complexDistSq Y (embedRealPlane T) - 1) :=
  gammaVal_add_normSq T kT Y

/-- At any complex solution `(X, Y)`, `(k i : ℂ) * gammaBarVal (P i) (k i) Y - 1` is non-zero. -/
theorem IsComplexSystemSolution.mul_gammaBarVal_sub_one_ne_zero
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution P k X Y) (i : Fin 4) :
    (k i : ℂ) * gammaBarVal (P i) (k i) Y - 1 ≠ 0 := by
  have hden := h.mul_complexDistSq_sub_one_ne_zero i
  rw [gammaBarVal_eq_div]
  have hid : (k i : ℂ) * (complexDistSq Y (embedRealPlane (P i)) /
      ((k i : ℂ) * complexDistSq Y (embedRealPlane (P i)) - 1)) - 1 =
      1 / ((k i : ℂ) * complexDistSq Y (embedRealPlane (P i)) - 1) := by
    field_simp; ring
  rw [hid]
  exact one_div_ne_zero hden

/-- Polynomial identity $\bar{\Gamma}_T(Y) (k_T \|Y - T\|^2 - 1) = \|Y - T\|^2$ on solutions. -/
theorem IsComplexSystemSolution.gammaBarVal_mul_denom_eq
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution P k X Y) (i : Fin 4) :
    gammaBarVal (P i) (k i) Y * ((k i : ℂ) * complexDistSq Y (embedRealPlane (P i)) - 1) =
      complexDistSq Y (embedRealPlane (P i)) := by
  rw [gammaBarVal_eq_div, div_mul_cancel₀ _ (h.mul_complexDistSq_sub_one_ne_zero i)]

/-- Dual polynomial identity $(k_T \bar{\Gamma}_T(Y) - 1) \|Y - T\|^2 = \bar{\Gamma}_T(Y)$ on
solutions. -/
theorem IsComplexSystemSolution.denom_gammaBarVal_mul_complexDistSq_eq
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution P k X Y) (i : Fin 4) :
    ((k i : ℂ) * gammaBarVal (P i) (k i) Y - 1) * complexDistSq Y (embedRealPlane (P i)) =
      gammaBarVal (P i) (k i) Y := by
  have heq := h.gammaBarVal_mul_denom_eq i
  linear_combination heq

/-- Standard normalized four-point configuration `![(0, 0), (1, 0), (c₁, c₂), (d₁, d₂)]`. -/
def normConfigPoints (c₁ c₂ d₁ d₂ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![c₁, c₂], WithLp.toLp 2 ![d₁, d₂]]

/-- Any configuration `P` with `P 0 ≠ P 1` normalizes under `normalizeSimil P` to
`normConfigPoints` with `(c₁, c₂) = normalizeSimil P (P 2)` and
`(d₁, d₂) = normalizeSimil P (P 3)`. -/
theorem normConfigPoints_of_normalizeSimil {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (h01 : P 0 ≠ P 1) :
    normalizeSimil P ∘ P =
      normConfigPoints ((normalizeSimil P (P 2)) 0) ((normalizeSimil P (P 2)) 1)
        ((normalizeSimil P (P 3)) 0) ((normalizeSimil P (P 3)) 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normConfigPoints, normalizeSimil_zero, normalizeSimil_one h01]

private lemma complexDistSq_normConfig_zero (Y : Fin 2 → ℂ) :
    complexDistSq Y (embedRealPlane (WithLp.toLp 2 ![0, 0])) = Y 0 ^ 2 + Y 1 ^ 2 := by
  simp [complexDistSq_def]

private lemma complexDistSq_normConfig_one (Y : Fin 2 → ℂ) :
    complexDistSq Y (embedRealPlane (WithLp.toLp 2 ![1, 0])) =
      Y 0 ^ 2 + Y 1 ^ 2 - 2 * Y 0 + 1 := by
  simp only [complexDistSq_def, embedRealPlane_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.ofReal_one, Complex.ofReal_zero, sub_zero]
  ring

private lemma complexDistSq_normConfig_pt (t₁ t₂ : ℝ) (Y : Fin 2 → ℂ) :
    complexDistSq Y (embedRealPlane (WithLp.toLp 2 ![t₁, t₂])) =
      Y 0 ^ 2 + Y 1 ^ 2 - 2 * Y 0 * (t₁ : ℂ) - 2 * Y 1 * (t₂ : ℂ) +
        ((t₁ : ℂ) ^ 2 + (t₂ : ℂ) ^ 2) := by
  simp only [complexDistSq_def, embedRealPlane_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma real_normSq_normConfig_pt (t₁ t₂ : ℝ) :
    ‖(WithLp.toLp 2 ![t₁, t₂] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = t₁ ^ 2 + t₂ ^ 2 := by
  simpa using norm_sub_sq_eq_coords (WithLp.toLp 2 ![t₁, t₂]) 0

private lemma IsComplexSystemSolution.mul_gammaBarVal_zero_sub_one_ne_zero
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    (kA : ℂ) * gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y - 1 ≠ 0 := by
  simpa [normConfigPoints] using h.mul_gammaBarVal_sub_one_ne_zero 0

private lemma IsComplexSystemSolution.mul_gammaBarVal_one_sub_one_ne_zero
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    (kB : ℂ) * gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y - 1 ≠ 0 := by
  simpa [normConfigPoints] using h.mul_gammaBarVal_sub_one_ne_zero 1

private lemma IsComplexSystemSolution.mul_gammaBarVal_two_sub_one_ne_zero
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    (kC : ℂ) * gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - 1 ≠ 0 := by
  simpa [normConfigPoints] using h.mul_gammaBarVal_sub_one_ne_zero 2

private lemma IsComplexSystemSolution.denom_gammaBarVal_zero
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    ((kA : ℂ) * gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y - 1) *
      (Y 0 ^ 2 + Y 1 ^ 2) = gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y := by
  simpa [normConfigPoints, complexDistSq_normConfig_zero] using
    h.denom_gammaBarVal_mul_complexDistSq_eq 0

private lemma IsComplexSystemSolution.denom_gammaBarVal_one
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    ((kB : ℂ) * gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y - 1) *
      (Y 0 ^ 2 + Y 1 ^ 2 - 2 * Y 0 + 1) = gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y := by
  simpa [normConfigPoints, complexDistSq_normConfig_one] using
    h.denom_gammaBarVal_mul_complexDistSq_eq 1

private lemma IsComplexSystemSolution.denom_gammaBarVal_two
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    ((kC : ℂ) * gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - 1) *
      (Y 0 ^ 2 + Y 1 ^ 2 - 2 * Y 0 * (c₁ : ℂ) - 2 * Y 1 * (c₂ : ℂ) +
        ((c₁ : ℂ) ^ 2 + (c₂ : ℂ) ^ 2)) =
      gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y := by
  simpa [normConfigPoints, complexDistSq_normConfig_pt] using
    h.denom_gammaBarVal_mul_complexDistSq_eq 2

private lemma IsComplexSystemSolution.denom_gammaBarVal_three
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    ((kD : ℂ) * gammaBarVal (WithLp.toLp 2 ![d₁, d₂]) kD Y - 1) *
      (Y 0 ^ 2 + Y 1 ^ 2 - 2 * Y 0 * (d₁ : ℂ) - 2 * Y 1 * (d₂ : ℂ) +
        ((d₁ : ℂ) ^ 2 + (d₂ : ℂ) ^ 2)) =
      gammaBarVal (WithLp.toLp 2 ![d₁, d₂]) kD Y := by
  simpa [normConfigPoints, complexDistSq_normConfig_pt] using
    h.denom_gammaBarVal_mul_complexDistSq_eq 3

/-- Normalized system of four polynomial relations (`\label{eq081224A}`) linking $\bar{\Gamma}_T$
and the coordinates $(y_1, y_2)$ of $Y$ on `normConfigPoints c₁ c₂ d₁ d₂`. -/
theorem IsComplexSystemSolution.normalized_gammaBar_eqs
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y * ((kA : ℂ) * (Y 0 ^ 2 + Y 1 ^ 2) - 1) =
        Y 0 ^ 2 + Y 1 ^ 2 ∧
      gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y *
          ((kB : ℂ) * (Y 0 ^ 2 + Y 1 ^ 2 - 2 * Y 0 + 1) - 1) =
        Y 0 ^ 2 + Y 1 ^ 2 - 2 * Y 0 + 1 ∧
      gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y *
          ((kC : ℂ) * (Y 0 ^ 2 + Y 1 ^ 2 - 2 * Y 0 * (c₁ : ℂ) - 2 * Y 1 * (c₂ : ℂ) +
            ((c₁ : ℂ) ^ 2 + (c₂ : ℂ) ^ 2)) - 1) =
        Y 0 ^ 2 + Y 1 ^ 2 - 2 * Y 0 * (c₁ : ℂ) - 2 * Y 1 * (c₂ : ℂ) +
          ((c₁ : ℂ) ^ 2 + (c₂ : ℂ) ^ 2) ∧
      gammaBarVal (WithLp.toLp 2 ![d₁, d₂]) kD Y *
          ((kD : ℂ) * (Y 0 ^ 2 + Y 1 ^ 2 - 2 * Y 0 * (d₁ : ℂ) - 2 * Y 1 * (d₂ : ℂ) +
            ((d₁ : ℂ) ^ 2 + (d₂ : ℂ) ^ 2)) - 1) =
        Y 0 ^ 2 + Y 1 ^ 2 - 2 * Y 0 * (d₁ : ℂ) - 2 * Y 1 * (d₂ : ℂ) +
          ((d₁ : ℂ) ^ 2 + (d₂ : ℂ) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [normConfigPoints, complexDistSq_normConfig_zero] using h.gammaBarVal_mul_denom_eq 0
  · simpa [normConfigPoints, complexDistSq_normConfig_one] using h.gammaBarVal_mul_denom_eq 1
  · simpa [normConfigPoints, complexDistSq_normConfig_pt] using h.gammaBarVal_mul_denom_eq 2
  · simpa [normConfigPoints, complexDistSq_normConfig_pt] using h.gammaBarVal_mul_denom_eq 3

/-- Normalized $4 \times 4$ linear syzygy determinant (`\label{eqEB1071224}`) in terms of
$\bar{\Gamma}_A, \bar{\Gamma}_B, \bar{\Gamma}_C, \bar{\Gamma}_D$. -/
theorem IsComplexSystemSolution.normalized_det_gammaMatrix_eq_zero
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    (gammaMatrix (normConfigPoints c₁ c₂ d₁ d₂)
      ![gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y,
        gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y - 1,
        gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ),
        gammaBarVal (WithLp.toLp 2 ![d₁, d₂]) kD Y - ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ)]).det = 0 := by
  have hdet := h.det_gammaMatrix_eq_zero
  have hvec : (fun j : Fin 4 ↦
      gammaVal ((normConfigPoints c₁ c₂ d₁ d₂) j) ((![kA, kB, kC, kD] : Fin 4 → ℝ) j) Y) =
      ![gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y,
        gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y - 1,
        gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ),
        gammaBarVal (WithLp.toLp 2 ![d₁, d₂]) kD Y - ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ)] := by
    ext j; fin_cases j <;> simp [normConfigPoints, gammaBarVal, real_normSq_normConfig_pt]
  rwa [hvec] at hdet

/-- Normalized quadratic compatibility relation (`\label{eqG1071224}`) among
$\bar{\Gamma}_A, \bar{\Gamma}_B, \bar{\Gamma}_C$. -/
theorem IsComplexSystemSolution.normalized_gammaQuadRel_eq_zero
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    gammaQuadRel (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![c₁, c₂])
      (gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y)
      (gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y - 1)
      (gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ)) = 0 := by
  have hq := h.gammaQuadRel_eq_zero 0 1 2
  simpa [normConfigPoints, gammaBarVal, real_normSq_normConfig_pt] using hq

/-- Explicit rational recovery of `Y 0` (`\label{eqA151224}`) from $\bar{\Gamma}_A$ and
$\bar{\Gamma}_B$ on normalized solutions. -/
theorem IsComplexSystemSolution.normalized_coord_zero_eq
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    let gA := gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y
    let gB := gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y
    Y 0 = (1 / 2 : ℂ) *
      (gA * ((kB : ℂ) * gB - 1) - gB * ((kA : ℂ) * gA - 1) +
        ((kA : ℂ) * gA - 1) * ((kB : ℂ) * gB - 1)) /
      (((kA : ℂ) * gA - 1) * ((kB : ℂ) * gB - 1)) := by
  dsimp only
  rw [eq_div_iff
    (mul_ne_zero h.mul_gammaBarVal_zero_sub_one_ne_zero h.mul_gammaBarVal_one_sub_one_ne_zero)]
  linear_combination
    (1 / 2 : ℂ) * ((kB : ℂ) * gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y - 1) *
        h.denom_gammaBarVal_zero -
      (1 / 2 : ℂ) * ((kA : ℂ) * gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y - 1) *
        h.denom_gammaBarVal_one

/-- Explicit rational recovery of `Y 1` (`\label{eqB151224}`) from $\bar{\Gamma}_A, \bar{\Gamma}_B,
\bar{\Gamma}_C$ on normalized solutions when `c₂ ≠ 0`. -/
theorem IsComplexSystemSolution.normalized_coord_one_eq
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    let gA := gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y
    let gC := gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y
    Y 1 = (1 / (2 * (c₂ : ℂ))) *
      ((gA * ((kC : ℂ) * gC - 1) - gC * ((kA : ℂ) * gA - 1) +
        ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * ((kA : ℂ) * gA - 1) * ((kC : ℂ) * gC - 1)) /
      (((kA : ℂ) * gA - 1) * ((kC : ℂ) * gC - 1))) - ((c₁ : ℂ) / (c₂ : ℂ)) * Y 0 := by
  dsimp only
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
  have hdA := h.mul_gammaBarVal_zero_sub_one_ne_zero
  have hdC := h.mul_gammaBarVal_two_sub_one_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hc₂C) (mul_ne_zero hdA hdC))
  have hclear :
      2 * (c₂ : ℂ) * (((kA : ℂ) * gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y - 1) *
        ((kC : ℂ) * gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - 1)) *
      ((1 / (2 * (c₂ : ℂ))) *
        ((gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y *
            ((kC : ℂ) * gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - 1) -
          gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y *
            ((kA : ℂ) * gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y - 1) +
          ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) *
            ((kA : ℂ) * gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y - 1) *
            ((kC : ℂ) * gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - 1)) /
        (((kA : ℂ) * gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y - 1) *
          ((kC : ℂ) * gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - 1))) -
        ((c₁ : ℂ) / (c₂ : ℂ)) * Y 0) =
      (gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y *
          ((kC : ℂ) * gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - 1) -
        gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y *
          ((kA : ℂ) * gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y - 1) +
        ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) *
          ((kA : ℂ) * gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y - 1) *
          ((kC : ℂ) * gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - 1)) -
      2 * (c₁ : ℂ) * (((kA : ℂ) * gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y - 1) *
        ((kC : ℂ) * gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - 1)) * Y 0 := by
    field_simp [hc₂C, hdA, hdC]
  rw [hclear]
  push_cast
  linear_combination
    ((kC : ℂ) * gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y - 1) * h.denom_gammaBarVal_zero -
      ((kA : ℂ) * gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y - 1) * h.denom_gammaBarVal_two

/-! ### 3. Eliminated polynomials `H`, `U`, `V`, `F` -/

/-- Scalar multiplication by a constant does not increase the total degree of a multivariate
polynomial. -/
theorem totalDegree_C_mul_le {σ : Type*} (c : ℂ) (p : MvPolynomial σ ℂ) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private lemma totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℂ) :
    (-p).totalDegree ≤ p.totalDegree := by
  rw [← neg_one_mul, ← map_one MvPolynomial.C, ← map_neg]; exact totalDegree_C_mul_le _ _

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℂ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (le_max_left _ _) ((totalDegree_neg_le q).trans (le_max_right _ _)))

private lemma degreeOf_sub_le' {σ : Type*} (p q : MvPolynomial σ ℂ) (m : σ) :
    (p - q).degreeOf m ≤ max (p.degreeOf m) (q.degreeOf m) := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.degreeOf_add_le m p (-q)).trans (max_le (le_max_left _ _) ?_)
  have hneg : (-q).degreeOf m ≤ q.degreeOf m := by
    rw [← neg_one_mul, ← map_one MvPolynomial.C, ← map_neg]
    exact (MvPolynomial.degreeOf_mul_le m (MvPolynomial.C (-1 : ℂ)) q).trans
      (by rw [MvPolynomial.degreeOf_C, zero_add])
  exact hneg.trans (le_max_right _ _)

/-- A linear univariate factor `C k * X i - 1` has total degree at most `1`. -/
theorem totalDegree_linear_sub_one {σ : Type*} (k : ℝ) (i : σ) :
    (MvPolynomial.C (k : ℂ) * MvPolynomial.X i - 1).totalDegree ≤ 1 :=
  (totalDegree_sub_le _ _).trans
    (max_le ((totalDegree_C_mul_le _ _).trans (by simp)) (by simp))

private lemma degreeOf_X_le {σ : Type*} [DecidableEq σ] (j m : σ) :
    (MvPolynomial.X j : MvPolynomial σ ℂ).degreeOf m ≤ if j = m then 1 else 0 := by
  simp only [MvPolynomial.degreeOf_X]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.symm h2
  · exact Nat.zero_le _
  · exact le_rfl

private lemma degreeOf_linear_sub_one {σ : Type*} [DecidableEq σ] (k : ℝ) (j m : σ) :
    (MvPolynomial.C (k : ℂ) * MvPolynomial.X j - 1).degreeOf m ≤ if j = m then 1 else 0 := by
  refine (degreeOf_sub_le' _ _ _).trans (max_le ?_ (by simp))
  refine (MvPolynomial.degreeOf_mul_le m _ _).trans ?_
  simpa only [MvPolynomial.degreeOf_C, zero_add] using degreeOf_X_le j m

/-- Cross-elimination combination `X i * q - X j * p + p * q` of two degree-`≤ 1` polynomials has
total degree at most `2`. -/
theorem totalDegree_elimCross_le {σ : Type*} {p q : MvPolynomial σ ℂ} {i j : σ}
    (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    (MvPolynomial.X i * q - MvPolynomial.X j * p + p * q).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp; omega)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp; omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

private lemma degreeOf_elimCross_le {σ : Type*} [DecidableEq σ] {p q : MvPolynomial σ ℂ}
    {i j m : σ} (hp : p.degreeOf m ≤ if i = m then 1 else 0)
    (hq : q.degreeOf m ≤ if j = m then 1 else 0) :
    (MvPolynomial.X i * q - MvPolynomial.X j * p + p * q).degreeOf m ≤
      (if i = m then 1 else 0) + (if j = m then 1 else 0) := by
  refine (MvPolynomial.degreeOf_add_le m _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_sub_le' _ _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_mul_le m _ _).trans
        ((Nat.add_le_add (degreeOf_X_le i m) hq).trans (by omega))
    · exact (MvPolynomial.degreeOf_mul_le m _ _).trans
        ((Nat.add_le_add (degreeOf_X_le j m) hp).trans (by omega))
  · exact (MvPolynomial.degreeOf_mul_le m _ _).trans (Nat.add_le_add hp hq)

private lemma totalDegree_elimNumLC_le (c₁ c₂ kA kC : ℝ) :
    (MvPolynomial.X (0 : Fin 3) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) -
      MvPolynomial.X 2 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
      MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) *
        (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
        (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)).totalDegree ≤ 2 := by
  have hdA := totalDegree_linear_sub_one kA (0 : Fin 3)
  have hdC := totalDegree_linear_sub_one kC (2 : Fin 3)
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp; omega)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp; omega)
  · rw [mul_assoc]
    exact (totalDegree_C_mul_le _ _).trans
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hdA hdC))

private lemma degreeOf_elimNumLC_le (c₁ c₂ kA kC : ℝ) (i : Fin 3) :
    (MvPolynomial.X (0 : Fin 3) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) -
      MvPolynomial.X 2 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
      MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) *
        (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
        (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)).degreeOf i ≤
      (if (0 : Fin 3) = i then 1 else 0) + (if (2 : Fin 3) = i then 1 else 0) := by
  have hd := degreeOf_linear_sub_one (σ := Fin 3)
  refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_sub_le' _ _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_mul_le i _ _).trans
        ((Nat.add_le_add (degreeOf_X_le 0 i) (hd kC 2 i)).trans (by omega))
    · exact (MvPolynomial.degreeOf_mul_le i _ _).trans
        ((Nat.add_le_add (degreeOf_X_le 2 i) (hd kA 0 i)).trans (by omega))
  · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    have h1 := (MvPolynomial.degreeOf_mul_le i (MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ))
      (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1)).trans
      (by simpa only [MvPolynomial.degreeOf_C, zero_add] using hd kA 0 i)
    exact Nat.add_le_add h1 (hd kC 2 i)

private lemma coeff_univariate_mul_top {p q : Polynomial ℂ} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (m, n) ?_ ?_
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    rcases lt_or_gt_of_ne (fun h : a = m ↦ hne (Prod.ext h (by omega))) with hlt | hgt
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < b), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < a), zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma coeff_univariate_sq_top {p : Polynomial ℂ} {m : ℕ} (hp : p.natDegree ≤ m) :
    (p ^ 2).coeff (2 * m) = p.coeff m ^ 2 := by
  rw [sq, two_mul, coeff_univariate_mul_top hp hp, sq]

private lemma natDegree_univariate_linear_sub_one (k : ℝ) :
    (Polynomial.C (k : ℂ) * Polynomial.X - 1).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))

private lemma coeff_univariate_linear_sub_one (k : ℝ) :
    (Polynomial.C (k : ℂ) * Polynomial.X - 1).coeff 1 = (k : ℂ) := by
  simp [Polynomial.coeff_one]

private lemma natDegree_univariate_elimCross_le (kA kB : ℝ) :
    let uA := Polynomial.C (kA : ℂ) * Polynomial.X - 1
    let uB := Polynomial.C (kB : ℂ) * Polynomial.X - 1
    (Polynomial.X * uB - Polynomial.X * uA + uA * uB).natDegree ≤ 2 := by
  dsimp only
  have hA := natDegree_univariate_linear_sub_one kA
  have hB := natDegree_univariate_linear_sub_one kB
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by simp at hB ⊢; omega)
    · exact Polynomial.natDegree_mul_le.trans (by simp at hA ⊢; omega)
  · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hA hB)

private lemma coeff_univariate_elimCross_two (kA kB : ℝ) :
    let uA := Polynomial.C (kA : ℂ) * Polynomial.X - 1
    let uB := Polynomial.C (kB : ℂ) * Polynomial.X - 1
    (Polynomial.X * uB - Polynomial.X * uA + uA * uB).coeff 2 =
      (kB : ℂ) - (kA : ℂ) + (kA : ℂ) * (kB : ℂ) := by
  dsimp only
  have hA := natDegree_univariate_linear_sub_one kA
  have hB := natDegree_univariate_linear_sub_one kB
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
  rw [show (2 : ℕ) = 1 + 1 from rfl,
    coeff_univariate_mul_top (by simp) hB,
    coeff_univariate_mul_top (by simp) hA,
    coeff_univariate_mul_top hA hB,
    Polynomial.coeff_X_one, coeff_univariate_linear_sub_one, coeff_univariate_linear_sub_one]
  ring

/-- Cleared-numerator degree-$6$ polynomial $H(\bar{\Gamma}_A, \bar{\Gamma}_B, \bar{\Gamma}_C)$
obtained by substituting the rational formulas for $y_1, y_2$ into the first equation of
`(\ref{eq081224A})` and cancelling $(k_A \bar{\Gamma}_A - 1)$. -/
noncomputable def elimPolyH (c₁ c₂ kA kB kC : ℝ) : MvPolynomial (Fin 3) ℂ :=
  let gA := MvPolynomial.X (0 : Fin 3)
  let gB := MvPolynomial.X (1 : Fin 3)
  let gC := MvPolynomial.X (2 : Fin 3)
  let dA := MvPolynomial.C (kA : ℂ) * gA - 1
  let dB := MvPolynomial.C (kB : ℂ) * gB - 1
  let dC := MvPolynomial.C (kC : ℂ) * gC - 1
  let numY1 := gA * dB - gB * dA + dA * dB
  let numLC := gA * dC - gC * dA + MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC
  let numY2 := numLC * dB - MvPolynomial.C (c₁ : ℂ) * numY1 * dC
  (MvPolynomial.C (c₂ : ℂ) ^ 2 * dC ^ 2 * numY1 ^ 2 + numY2 ^ 2) -
    4 * MvPolynomial.C (c₂ : ℂ) ^ 2 * gA * dA * dB ^ 2 * dC ^ 2

/-- Exact coefficient of $\bar{\Gamma}_A^2 \bar{\Gamma}_B^2 \bar{\Gamma}_C^2$ in `elimPolyH`. -/
def elimPolyHTopCoeff (c₁ c₂ kA kB kC : ℝ) : ℂ :=
  let aTop : ℂ := (kB : ℂ) - (kA : ℂ) + (kA : ℂ) * (kB : ℂ)
  let bTop : ℂ :=
    ((kC : ℂ) - (kA : ℂ) + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * (kA : ℂ) * (kC : ℂ)) * (kB : ℂ) -
      (c₁ : ℂ) * aTop * (kC : ℂ)
  (c₂ : ℂ) ^ 2 * (kC : ℂ) ^ 2 * aTop ^ 2 + bTop ^ 2 -
    4 * (c₂ : ℂ) ^ 2 * (kA : ℂ) * (kB : ℂ) ^ 2 * (kC : ℂ) ^ 2

/-- Unfolding lemma for `elimPolyHTopCoeff`. -/
theorem elimPolyHTopCoeff_def (c₁ c₂ kA kB kC : ℝ) :
    elimPolyHTopCoeff c₁ c₂ kA kB kC =
      (c₂ : ℂ) ^ 2 * (kC : ℂ) ^ 2 * ((kB : ℂ) - (kA : ℂ) + (kA : ℂ) * (kB : ℂ)) ^ 2 +
        (((kC : ℂ) - (kA : ℂ) + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * (kA : ℂ) * (kC : ℂ)) * (kB : ℂ) -
          (c₁ : ℂ) * ((kB : ℂ) - (kA : ℂ) + (kA : ℂ) * (kB : ℂ)) * (kC : ℂ)) ^ 2 -
        4 * (c₂ : ℂ) ^ 2 * (kA : ℂ) * (kB : ℂ) ^ 2 * (kC : ℂ) ^ 2 := rfl

/-- `elimPolyH c₁ c₂ kA kB kC` has total degree at most `6`. -/
theorem totalDegree_elimPolyH_le (c₁ c₂ kA kB kC : ℝ) :
    (elimPolyH c₁ c₂ kA kB kC).totalDegree ≤ 6 := by
  dsimp only [elimPolyH]
  have hdA := totalDegree_linear_sub_one kA (0 : Fin 3)
  have hdB := totalDegree_linear_sub_one kB (1 : Fin 3)
  have hdC := totalDegree_linear_sub_one kC (2 : Fin 3)
  have hY1 := totalDegree_elimCross_le (i := (0 : Fin 3)) (j := (1 : Fin 3)) hdA hdB
  have hLC := totalDegree_elimNumLC_le c₁ c₂ kA kC
  have hY2 : ((MvPolynomial.X (0 : Fin 3) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) -
      MvPolynomial.X 2 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
      MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) *
        (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
        (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)) *
      (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
      MvPolynomial.C (c₁ : ℂ) *
        (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
          MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
          (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
            (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1)) *
        (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)).totalDegree ≤ 3 := by
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hLC hdB)
    · rw [mul_assoc]
      exact (totalDegree_C_mul_le _ _).trans
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hY1 hdC))
  have hC2 : ((MvPolynomial.C (kC : ℂ) * MvPolynomial.X (2 : Fin 3) - 1) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have hB2 : ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X (1 : Fin 3) - 1) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have hY12 : ((MvPolynomial.X (0 : Fin 3) * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
      MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
      (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
        (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1)) ^ 2).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [mul_assoc, ← map_pow]
      exact (totalDegree_C_mul_le _ _).trans
        ((MvPolynomial.totalDegree_mul _ _).trans
          ((Nat.add_le_add hC2 hY12).trans (by norm_num : 2 + 4 ≤ 6)))
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  · have hconst :
        (4 * MvPolynomial.C (c₂ : ℂ) ^ 2 : MvPolynomial (Fin 3) ℂ).totalDegree ≤ 0 := by
      rw [← map_ofNat MvPolynomial.C, ← map_pow, ← map_mul, MvPolynomial.totalDegree_C]
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ hC2)
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ hB2)
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ hdA)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp at hconst ⊢; omega)

/-- `elimPolyH c₁ c₂ kA kB kC` has individual degree at most `2` in each variable. -/
theorem degreeOf_elimPolyH_le_two (c₁ c₂ kA kB kC : ℝ) (i : Fin 3) :
    (elimPolyH c₁ c₂ kA kB kC).degreeOf i ≤ 2 := by
  dsimp only [elimPolyH]
  have hd := degreeOf_linear_sub_one (σ := Fin 3)
  have hY1 :=
    degreeOf_elimCross_le (i := (0 : Fin 3)) (j := (1 : Fin 3)) (hd kA 0 i) (hd kB 1 i)
  have hLC := degreeOf_elimNumLC_le c₁ c₂ kA kC i
  have hY2 : ((MvPolynomial.X (0 : Fin 3) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) -
      MvPolynomial.X 2 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
      MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) *
        (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
        (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)) *
      (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
      MvPolynomial.C (c₁ : ℂ) *
        (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
          MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
          (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
            (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1)) *
        (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)).degreeOf i ≤ 1 := by
    refine (degreeOf_sub_le' _ _ _).trans (max_le ?_ ?_)
    · have h1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add hLC (hd kB 1 i))
      fin_cases i <;> dsimp only <;> simp at h1 ⊢ <;> omega
    · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
      have h1 := (MvPolynomial.degreeOf_mul_le i (MvPolynomial.C (c₁ : ℂ)) _).trans
        (by simpa only [MvPolynomial.degreeOf_C, zero_add] using hY1)
      have htot := Nat.add_le_add h1 (hd kC 2 i)
      fin_cases i <;> dsimp only <;> simp at htot ⊢ <;> omega
  refine (degreeOf_sub_le' _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
      have h1 : (MvPolynomial.C (c₂ : ℂ) ^ 2 *
          (MvPolynomial.C (kC : ℂ) * MvPolynomial.X (2 : Fin 3) - 1) ^ 2).degreeOf i ≤
          2 * (if (2 : Fin 3) = i then 1 else 0) := by
        refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
        have hc0 : (MvPolynomial.C (c₂ : ℂ) ^ 2 : MvPolynomial (Fin 3) ℂ).degreeOf i = 0 := by
          rw [← map_pow]; exact MvPolynomial.degreeOf_C _ _
        rw [hc0, zero_add, sq]
        exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by have := hd kC 2 i; omega)
      have h2 : ((MvPolynomial.X (0 : Fin 3) * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
          MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
          (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
            (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1)) ^ 2).degreeOf i ≤
          2 * ((if (0 : Fin 3) = i then 1 else 0) + (if (1 : Fin 3) = i then 1 else 0)) := by
        rw [sq]; exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by omega)
      fin_cases i <;> dsimp only <;> simp at h1 h2 ⊢ <;> omega
    · rw [sq]; exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by omega)
  · have hdeg0 : (4 * MvPolynomial.C (c₂ : ℂ) ^ 2 : MvPolynomial (Fin 3) ℂ).degreeOf i = 0 := by
      rw [← map_ofNat MvPolynomial.C, ← map_pow, ← map_mul]; exact MvPolynomial.degreeOf_C _ _
    have h1 := MvPolynomial.degreeOf_mul_le i
      (4 * MvPolynomial.C (c₂ : ℂ) ^ 2 : MvPolynomial (Fin 3) ℂ) (MvPolynomial.X 0)
    have h2 := MvPolynomial.degreeOf_mul_le i
      ((4 * MvPolynomial.C (c₂ : ℂ) ^ 2 : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 0)
      (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1)
    have h3 := MvPolynomial.degreeOf_mul_le i
      ((4 * MvPolynomial.C (c₂ : ℂ) ^ 2 : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 0 *
        (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1))
      ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) ^ 2)
    have h4 := MvPolynomial.degreeOf_mul_le i
      ((4 * MvPolynomial.C (c₂ : ℂ) ^ 2 : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 0 *
        (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
        (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) ^ 2)
      ((MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) ^ 2)
    have hB2 : ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X (1 : Fin 3) - 1) ^ 2).degreeOf i ≤
        2 * (if (1 : Fin 3) = i then 1 else 0) := by
      rw [sq]; exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by have := hd kB 1 i; omega)
    have hC2 : ((MvPolynomial.C (kC : ℂ) * MvPolynomial.X (2 : Fin 3) - 1) ^ 2).degreeOf i ≤
        2 * (if (2 : Fin 3) = i then 1 else 0) := by
      rw [sq]; exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by have := hd kC 2 i; omega)
    have hdA := hd kA 0 i
    rw [hdeg0] at h1
    fin_cases i <;> dsimp only at h1 h2 h3 h4 hdA hB2 hC2 ⊢ <;>
      simp [MvPolynomial.degreeOf_X] at h1 h2 h3 h4 hdA hB2 hC2 ⊢ <;> omega

private lemma aeval_X_monomial_coeff {n : ℕ} (b : Fin n →₀ ℕ) (c : ℂ) (d : ℕ) :
    ((MvPolynomial.aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial ℂ)))
      (MvPolynomial.monomial b c)).coeff d =
      if ∑ i : Fin n, b i = d then c else 0 := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finset.prod_pow_eq_pow_sum, ← Polynomial.C_eq_algebraMap, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  simp [eq_comm]

/-- The coefficient of $\bar{\Gamma}_A^2 \bar{\Gamma}_B^2 \bar{\Gamma}_C^2$ in `elimPolyH` equals
`elimPolyHTopCoeff c₁ c₂ kA kB kC`. -/
theorem coeff_elimPolyH_top (c₁ c₂ kA kB kC : ℝ) :
    (elimPolyH c₁ c₂ kA kB kC).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2) =
      elimPolyHTopCoeff c₁ c₂ kA kB kC := by
  let diag : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun _ : Fin 3 ↦ Polynomial.X)
  let m₂₂₂ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2
  have hdiag_eq : (diag (elimPolyH c₁ c₂ kA kB kC)).coeff 6 =
      (elimPolyH c₁ c₂ kA kB kC).coeff m₂₂₂ := by
    conv_lhs => rw [(elimPolyH c₁ c₂ kA kB kC).as_sum]
    dsimp only [diag]
    simp only [map_sum, Polynomial.finsetSum_coeff, aeval_X_monomial_coeff]
    rw [Finset.sum_eq_single m₂₂₂]
    · have hm : ∑ i : Fin 3, m₂₂₂ i = 6 := by simp [Fin.sum_univ_three, m₂₂₂]
      simp [hm]
    · intro b hb hne
      have hb0 := (MvPolynomial.le_degreeOf_of_mem_support 0 hb).trans
        (degreeOf_elimPolyH_le_two c₁ c₂ kA kB kC 0)
      have hb1 := (MvPolynomial.le_degreeOf_of_mem_support 1 hb).trans
        (degreeOf_elimPolyH_le_two c₁ c₂ kA kB kC 1)
      have hb2 := (MvPolynomial.le_degreeOf_of_mem_support 2 hb).trans
        (degreeOf_elimPolyH_le_two c₁ c₂ kA kB kC 2)
      have hsum_ne : ∑ i : Fin 3, b i ≠ 6 := by
        rw [Fin.sum_univ_three]
        intro h6; apply hne; ext i; fin_cases i <;> simp [m₂₂₂] <;> omega
      simp [hsum_ne]
    · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [← hdiag_eq]
  dsimp only [elimPolyHTopCoeff, diag]
  let uA : Polynomial ℂ := Polynomial.C (kA : ℂ) * Polynomial.X - 1
  let uB : Polynomial ℂ := Polynomial.C (kB : ℂ) * Polynomial.X - 1
  let uC : Polynomial ℂ := Polynomial.C (kC : ℂ) * Polynomial.X - 1
  let uY1 : Polynomial ℂ := Polynomial.X * uB - Polynomial.X * uA + uA * uB
  let uLC : Polynomial ℂ :=
    Polynomial.X * uC - Polynomial.X * uA + Polynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * uA * uC
  let uY2 : Polynomial ℂ := uLC * uB - Polynomial.C (c₁ : ℂ) * uY1 * uC
  have huA_deg : uA.natDegree ≤ 1 := natDegree_univariate_linear_sub_one kA
  have huB_deg : uB.natDegree ≤ 1 := natDegree_univariate_linear_sub_one kB
  have huC_deg : uC.natDegree ≤ 1 := natDegree_univariate_linear_sub_one kC
  have hY1_deg : uY1.natDegree ≤ 2 := natDegree_univariate_elimCross_le kA kB
  have hY1_coeff : uY1.coeff 2 = (kB : ℂ) - (kA : ℂ) + (kA : ℂ) * (kB : ℂ) :=
    coeff_univariate_elimCross_two kA kB
  have hLC_deg : uLC.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by simp at huC_deg ⊢; omega)
      · exact Polynomial.natDegree_mul_le.trans (by simp at huA_deg ⊢; omega)
    · rw [mul_assoc]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add huA_deg huC_deg))
  have hLC_coeff : uLC.coeff 2 =
      (kC : ℂ) - (kA : ℂ) + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * (kA : ℂ) * (kC : ℂ) := by
    simp only [uLC, Polynomial.coeff_add, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
    rw [show (2 : ℕ) = 1 + 1 from rfl,
      coeff_univariate_mul_top (by simp) huC_deg,
      coeff_univariate_mul_top (by simp) huA_deg,
      coeff_univariate_mul_top huA_deg huC_deg,
      Polynomial.coeff_X_one, coeff_univariate_linear_sub_one, coeff_univariate_linear_sub_one]
    ring
  have hY2_deg : uY2.natDegree ≤ 3 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hLC_deg huB_deg)
    · rw [mul_assoc]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hY1_deg huC_deg))
  have hY2_coeff : uY2.coeff 3 =
      ((kC : ℂ) - (kA : ℂ) + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * (kA : ℂ) * (kC : ℂ)) * (kB : ℂ) -
        (c₁ : ℂ) * ((kB : ℂ) - (kA : ℂ) + (kA : ℂ) * (kB : ℂ)) * (kC : ℂ) := by
    simp only [uY2, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
    rw [show (3 : ℕ) = 2 + 1 from rfl,
      coeff_univariate_mul_top hLC_deg huB_deg,
      coeff_univariate_mul_top hY1_deg huC_deg, hLC_coeff, hY1_coeff,
      coeff_univariate_linear_sub_one, coeff_univariate_linear_sub_one]
    ring
  have hdiag_val : MvPolynomial.aeval (fun _ : Fin 3 ↦ Polynomial.X)
      (elimPolyH c₁ c₂ kA kB kC) =
      (Polynomial.C ((c₂ : ℂ) ^ 2) * (uC ^ 2 * uY1 ^ 2) + uY2 ^ 2) -
        Polynomial.C (4 * (c₂ : ℂ) ^ 2) * ((Polynomial.X * uA) * (uB ^ 2 * uC ^ 2)) := by
    dsimp only [elimPolyH]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
      MvPolynomial.aeval_C, ← Polynomial.C_eq_algebraMap, MvPolynomial.aeval_X]
    dsimp only [uA, uB, uC, uY1, uLC, uY2]
    ring
  rw [hdiag_val]
  have hC2_deg : (uC ^ 2).natDegree ≤ 2 := Polynomial.natDegree_pow_le.trans (by omega)
  have hB2_deg : (uB ^ 2).natDegree ≤ 2 := Polynomial.natDegree_pow_le.trans (by omega)
  have hY12_deg : (uY1 ^ 2).natDegree ≤ 4 := Polynomial.natDegree_pow_le.trans (by omega)
  have hXA_deg : (Polynomial.X * uA).natDegree ≤ 2 :=
    Polynomial.natDegree_mul_le.trans (by simp at huA_deg ⊢; omega)
  have hBC_deg : (uB ^ 2 * uC ^ 2).natDegree ≤ 4 :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hB2_deg hC2_deg)
  have hC2_c : (uC ^ 2).coeff 2 = uC.coeff 1 ^ 2 := coeff_univariate_sq_top huC_deg
  have hB2_c : (uB ^ 2).coeff 2 = uB.coeff 1 ^ 2 := coeff_univariate_sq_top huB_deg
  have hY12_c : (uY1 ^ 2).coeff 4 = uY1.coeff 2 ^ 2 := coeff_univariate_sq_top hY1_deg
  have hY22_c : (uY2 ^ 2).coeff 6 = uY2.coeff 3 ^ 2 := coeff_univariate_sq_top hY2_deg
  have hXA_c : (Polynomial.X * uA).coeff 2 = (kA : ℂ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, coeff_univariate_mul_top (by simp) huA_deg,
      Polynomial.coeff_X_one, coeff_univariate_linear_sub_one, one_mul]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  rw [show (6 : ℕ) = 2 + 4 from rfl,
    coeff_univariate_mul_top hC2_deg hY12_deg, coeff_univariate_mul_top hXA_deg hBC_deg,
    coeff_univariate_mul_top hB2_deg hC2_deg, hC2_c, hB2_c, hY12_c, hY22_c, hXA_c,
    coeff_univariate_linear_sub_one, coeff_univariate_linear_sub_one, hY1_coeff, hY2_coeff]
  ring

/-- Vanishing of `elimPolyH` at `(Γ̄_A, Γ̄_B, Γ̄_C)` on any normalized complex solution when
`c₂ ≠ 0`. -/
theorem IsComplexSystemSolution.eval_elimPolyH_eq_zero
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    MvPolynomial.eval
      ![gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y,
        gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y,
        gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y]
      (elimPolyH c₁ c₂ kA kB kC) = 0 := by
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
  let gA := gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y
  let gB := gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y
  let gC := gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y
  let dA : ℂ := (kA : ℂ) * gA - 1
  let dB : ℂ := (kB : ℂ) * gB - 1
  let dC : ℂ := (kC : ℂ) * gC - 1
  have hdA : dA ≠ 0 := h.mul_gammaBarVal_zero_sub_one_ne_zero
  have hdB : dB ≠ 0 := h.mul_gammaBarVal_one_sub_one_ne_zero
  have hdC : dC ≠ 0 := h.mul_gammaBarVal_two_sub_one_ne_zero
  have heqA : dA * (Y 0 ^ 2 + Y 1 ^ 2) = gA := h.denom_gammaBarVal_zero
  have hy0 := h.normalized_coord_zero_eq
  dsimp only at hy0
  rw [eq_div_iff (mul_ne_zero hdA hdB)] at hy0
  have hy0' : 2 * dA * dB * Y 0 = gA * dB - gB * dA + dA * dB := by
    linear_combination 2 * hy0
  have hy1 := h.normalized_coord_one_eq hc₂
  dsimp only at hy1
  have hmul := congr_arg (fun z : ℂ ↦ 2 * (c₂ : ℂ) * dA * dB * dC * z) hy1
  have hrhs :
      2 * (c₂ : ℂ) * dA * dB * dC *
        ((1 / (2 * (c₂ : ℂ))) *
          ((gA * dC - gC * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) / (dA * dC)) -
          ((c₁ : ℂ) / (c₂ : ℂ)) * Y 0) =
      (gA * dC - gC * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) * dB -
        (c₁ : ℂ) * dC * (2 * dA * dB * Y 0) := by
    field_simp [hc₂C, hdA, hdC]
  rw [hrhs, hy0'] at hmul
  apply mul_left_cancel₀ hdA
  rw [mul_zero]
  simp only [elimPolyH, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  change dA * ((c₂ : ℂ) ^ 2 * dC ^ 2 * (gA * dB - gB * dA + dA * dB) ^ 2 +
      ((gA * dC - gC * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) * dB -
        (c₁ : ℂ) * (gA * dB - gB * dA + dA * dB) * dC) ^ 2 -
      4 * (c₂ : ℂ) ^ 2 * gA * dA * dB ^ 2 * dC ^ 2) = 0
  linear_combination
    -(dA * (c₂ : ℂ) ^ 2 * dC ^ 2 *
      (2 * dA * dB * Y 0 + (gA * dB - gB * dA + dA * dB))) * sub_eq_zero.mpr hy0' -
    (dA * (2 * (c₂ : ℂ) * dA * dB * dC * Y 1 +
      ((gA * dC - gC * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) * dB -
        (c₁ : ℂ) * (gA * dB - gB * dA + dA * dB) * dC))) * sub_eq_zero.mpr hmul +
    (4 * (c₂ : ℂ) ^ 2 * dA ^ 2 * dB ^ 2 * dC ^ 2) * sub_eq_zero.mpr heqA

/-- Eliminated polynomial $U(y_2, \bar{\Gamma}_A, \bar{\Gamma}_B, \bar{\Gamma}_C)$ obtained by
eliminating $y_1$ between the equations for $A, B, C$; it is linear in $y_2 = X_0$ with leading
coefficient $2 c_2 (k_A \bar{\Gamma}_A - 1)(k_B \bar{\Gamma}_B - 1)(k_C \bar{\Gamma}_C - 1)$. -/
noncomputable def elimPolyU (c₁ c₂ kA kB kC : ℝ) : MvPolynomial (Fin 4) ℂ :=
  let y₂ := MvPolynomial.X (0 : Fin 4)
  let gA := MvPolynomial.X (1 : Fin 4)
  let gB := MvPolynomial.X (2 : Fin 4)
  let gC := MvPolynomial.X (3 : Fin 4)
  let dA := MvPolynomial.C (kA : ℂ) * gA - 1
  let dB := MvPolynomial.C (kB : ℂ) * gB - 1
  let dC := MvPolynomial.C (kC : ℂ) * gC - 1
  let numY1 := gA * dB - gB * dA + dA * dB
  2 * MvPolynomial.C (c₂ : ℂ) * dA * dB * dC * y₂ +
    (dB * (-MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC + gC * dA - gA * dC) +
      MvPolynomial.C (c₁ : ℂ) * dC * numY1)

/-- Eliminated polynomial $V(y_2, \bar{\Gamma}_A, \bar{\Gamma}_B, \bar{\Gamma}_D)$ obtained by
eliminating $y_1$ between the equations for $A, B, D$; it is linear in $y_2 = X_0$ with leading
coefficient $2 d_2 (k_A \bar{\Gamma}_A - 1)(k_B \bar{\Gamma}_B - 1)(k_D \bar{\Gamma}_D - 1)$. -/
noncomputable def elimPolyV (d₁ d₂ kA kB kD : ℝ) : MvPolynomial (Fin 4) ℂ :=
  elimPolyU d₁ d₂ kA kB kD

private lemma eval_elimPolyU_of_eqs {t₁ t₂ kA kB kT gA gB gT y0 y1 : ℂ}
    (heqA : ((kA : ℂ) * gA - 1) * (y0 ^ 2 + y1 ^ 2) = gA)
    (heqB : ((kB : ℂ) * gB - 1) * (y0 ^ 2 + y1 ^ 2 - 2 * y0 + 1) = gB)
    (heqT : ((kT : ℂ) * gT - 1) *
        (y0 ^ 2 + y1 ^ 2 - 2 * y0 * t₁ - 2 * y1 * t₂ + (t₁ ^ 2 + t₂ ^ 2)) = gT) :
    2 * t₂ * ((kA : ℂ) * gA - 1) * ((kB : ℂ) * gB - 1) * ((kT : ℂ) * gT - 1) * y1 +
      (((kB : ℂ) * gB - 1) *
        (-(t₁ ^ 2 + t₂ ^ 2) * ((kA : ℂ) * gA - 1) * ((kT : ℂ) * gT - 1) +
          gT * ((kA : ℂ) * gA - 1) - gA * ((kT : ℂ) * gT - 1)) +
        t₁ * ((kT : ℂ) * gT - 1) *
          (gA * ((kB : ℂ) * gB - 1) - gB * ((kA : ℂ) * gA - 1) +
            ((kA : ℂ) * gA - 1) * ((kB : ℂ) * gB - 1))) = 0 := by
  linear_combination
    (((kB : ℂ) * gB - 1) * ((kT : ℂ) * gT - 1) * (1 - t₁)) * sub_eq_zero.mpr heqA +
      (t₁ * ((kA : ℂ) * gA - 1) * ((kT : ℂ) * gT - 1)) * sub_eq_zero.mpr heqB -
      (((kA : ℂ) * gA - 1) * ((kB : ℂ) * gB - 1)) * sub_eq_zero.mpr heqT

/-- Vanishing of `elimPolyU` at `(Y 1, Γ̄_A, Γ̄_B, Γ̄_C)` on any normalized complex solution. -/
theorem IsComplexSystemSolution.eval_elimPolyU_eq_zero
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    MvPolynomial.eval
      ![Y 1,
        gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y,
        gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y,
        gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y]
      (elimPolyU c₁ c₂ kA kB kC) = 0 := by
  simpa [elimPolyU] using
    eval_elimPolyU_of_eqs h.denom_gammaBarVal_zero h.denom_gammaBarVal_one h.denom_gammaBarVal_two

/-- Vanishing of `elimPolyV` at `(Y 1, Γ̄_A, Γ̄_B, Γ̄_D)` on any normalized complex solution. -/
theorem IsComplexSystemSolution.eval_elimPolyV_eq_zero
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    MvPolynomial.eval
      ![Y 1,
        gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y,
        gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y,
        gammaBarVal (WithLp.toLp 2 ![d₁, d₂]) kD Y]
      (elimPolyV d₁ d₂ kA kB kD) = 0 := by
  simpa [elimPolyV, elimPolyU] using
    eval_elimPolyU_of_eqs
      h.denom_gammaBarVal_zero h.denom_gammaBarVal_one h.denom_gammaBarVal_three

/-- Multilinear degree-$4$ polynomial $F(\bar{\Gamma}_A, \bar{\Gamma}_B, \bar{\Gamma}_C,
\bar{\Gamma}_D)$ obtained by eliminating $y_2$ between $U = 0$ and $V = 0$ and cancelling
$2 (k_A \bar{\Gamma}_A - 1)(k_B \bar{\Gamma}_B - 1)$. -/
noncomputable def elimPolyF (c₁ c₂ d₁ d₂ kA kB kC kD : ℝ) : MvPolynomial (Fin 4) ℂ :=
  let gA := MvPolynomial.X (0 : Fin 4)
  let gB := MvPolynomial.X (1 : Fin 4)
  let gC := MvPolynomial.X (2 : Fin 4)
  let gD := MvPolynomial.X (3 : Fin 4)
  let dA := MvPolynomial.C (kA : ℂ) * gA - 1
  let dB := MvPolynomial.C (kB : ℂ) * gB - 1
  let dC := MvPolynomial.C (kC : ℂ) * gC - 1
  let dD := MvPolynomial.C (kD : ℂ) * gD - 1
  let numY1 := gA * dB - gB * dA + dA * dB
  let u0 := dB * (-MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC + gC * dA - gA * dC) +
    MvPolynomial.C (c₁ : ℂ) * dC * numY1
  let v0 := dB * (-MvPolynomial.C ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) * dA * dD + gD * dA - gA * dD) +
    MvPolynomial.C (d₁ : ℂ) * dD * numY1
  MvPolynomial.C (c₂ : ℂ) * dC * v0 - MvPolynomial.C (d₂ : ℂ) * dD * u0

/-- Exact coefficient of $\bar{\Gamma}_A \bar{\Gamma}_B \bar{\Gamma}_C \bar{\Gamma}_D$ in
`elimPolyF`. -/
def elimPolyFTopCoeff (c₁ c₂ d₁ d₂ kA kB kC kD : ℝ) : ℂ :=
  (kA : ℂ) * (kB : ℂ) * (kC : ℂ) * (kD : ℂ) *
      (((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * (d₂ : ℂ) - ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) * (c₂ : ℂ) -
        (c₁ : ℂ) * (d₂ : ℂ) + (c₂ : ℂ) * (d₁ : ℂ)) +
    (kA : ℂ) * (kC : ℂ) * (kD : ℂ) * ((c₁ : ℂ) * (d₂ : ℂ) - (c₂ : ℂ) * (d₁ : ℂ)) +
    (kB : ℂ) * (kC : ℂ) * (kD : ℂ) *
      ((c₂ : ℂ) * (d₁ : ℂ) - (c₁ : ℂ) * (d₂ : ℂ) + (d₂ : ℂ) - (c₂ : ℂ)) +
    (kA : ℂ) * (kB : ℂ) * (kC : ℂ) * (c₂ : ℂ) -
    (kA : ℂ) * (kB : ℂ) * (kD : ℂ) * (d₂ : ℂ)

/-- Unfolding lemma for `elimPolyFTopCoeff`. -/
theorem elimPolyFTopCoeff_def (c₁ c₂ d₁ d₂ kA kB kC kD : ℝ) :
    elimPolyFTopCoeff c₁ c₂ d₁ d₂ kA kB kC kD =
      (kA : ℂ) * (kB : ℂ) * (kC : ℂ) * (kD : ℂ) *
          (((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * (d₂ : ℂ) - ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) * (c₂ : ℂ) -
            (c₁ : ℂ) * (d₂ : ℂ) + (c₂ : ℂ) * (d₁ : ℂ)) +
        (kA : ℂ) * (kC : ℂ) * (kD : ℂ) * ((c₁ : ℂ) * (d₂ : ℂ) - (c₂ : ℂ) * (d₁ : ℂ)) +
        (kB : ℂ) * (kC : ℂ) * (kD : ℂ) *
          ((c₂ : ℂ) * (d₁ : ℂ) - (c₁ : ℂ) * (d₂ : ℂ) + (d₂ : ℂ) - (c₂ : ℂ)) +
        (kA : ℂ) * (kB : ℂ) * (kC : ℂ) * (c₂ : ℂ) -
        (kA : ℂ) * (kB : ℂ) * (kD : ℂ) * (d₂ : ℂ) := rfl

/-- The $y_2$-free eliminant term in `elimPolyU` and `elimPolyF` has total degree at most `3`. -/
theorem totalDegree_elimTermU_le {σ : Type*} {dA dB dT gA gT : MvPolynomial σ ℂ}
    {numY1 : MvPolynomial σ ℂ} (t₁ t₂ : ℝ)
    (hdA : dA.totalDegree ≤ 1) (hdB : dB.totalDegree ≤ 1) (hdT : dT.totalDegree ≤ 1)
    (hgA : gA.totalDegree ≤ 1) (hgT : gT.totalDegree ≤ 1) (hY1 : numY1.totalDegree ≤ 2) :
    (dB * (-MvPolynomial.C ((t₁ ^ 2 + t₂ ^ 2 : ℝ) : ℂ) * dA * dT + gT * dA - gA * dT) +
      MvPolynomial.C (t₁ : ℂ) * dT * numY1).totalDegree ≤ 3 := by
  have hmid : (-MvPolynomial.C ((t₁ ^ 2 + t₂ ^ 2 : ℝ) : ℂ) * dA * dT +
      gT * dA - gA * dT).totalDegree ≤ 2 := by
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [neg_mul, neg_mul, mul_assoc]
        exact (totalDegree_neg_le _).trans ((totalDegree_C_mul_le _ _).trans
          ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hdA hdT)))
      · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hgT hdA)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hgA hdT)
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hdB hmid)
  · rw [mul_assoc]
    exact (totalDegree_C_mul_le _ _).trans
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hdT hY1))

/-- `elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD` has total degree at most `4`. -/
theorem totalDegree_elimPolyF_le (c₁ c₂ d₁ d₂ kA kB kC kD : ℝ) :
    (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD).totalDegree ≤ 4 := by
  dsimp only [elimPolyF]
  have hdA := totalDegree_linear_sub_one kA (0 : Fin 4)
  have hdB := totalDegree_linear_sub_one kB (1 : Fin 4)
  have hdC := totalDegree_linear_sub_one kC (2 : Fin 4)
  have hdD := totalDegree_linear_sub_one kD (3 : Fin 4)
  have hY1 := totalDegree_elimCross_le (i := (0 : Fin 4)) (j := (1 : Fin 4)) hdA hdB
  have hu := totalDegree_elimTermU_le (gA := MvPolynomial.X (0 : Fin 4))
    (gT := MvPolynomial.X (2 : Fin 4)) c₁ c₂ hdA hdB hdC (by simp) (by simp) hY1
  have hv := totalDegree_elimTermU_le (gA := MvPolynomial.X (0 : Fin 4))
    (gT := MvPolynomial.X (3 : Fin 4)) d₁ d₂ hdA hdB hdD (by simp) (by simp) hY1
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [mul_assoc]
    exact (totalDegree_C_mul_le _ _).trans ((MvPolynomial.totalDegree_mul _ _).trans (by omega))
  · rw [mul_assoc]
    exact (totalDegree_C_mul_le _ _).trans ((MvPolynomial.totalDegree_mul _ _).trans (by omega))

/-- `elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD` is multilinear (of degree at most `1` in each variable). -/
theorem degreeOf_elimPolyF_le_one (c₁ c₂ d₁ d₂ kA kB kC kD : ℝ) (i : Fin 4) :
    (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD).degreeOf i ≤ 1 := by
  dsimp only [elimPolyF]
  have hd := degreeOf_linear_sub_one (σ := Fin 4)
  have hx := degreeOf_X_le (σ := Fin 4)
  have hY1 :=
    degreeOf_elimCross_le (i := (0 : Fin 4)) (j := (1 : Fin 4)) (hd kA 0 i) (hd kB 1 i)
  have hu : ∀ (t₁ t₂ kT : ℝ) (j : Fin 4),
      ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) *
        (-MvPolynomial.C ((t₁ ^ 2 + t₂ ^ 2 : ℝ) : ℂ) *
          (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
          (MvPolynomial.C (kT : ℂ) * MvPolynomial.X j - 1) +
          MvPolynomial.X j * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) -
          MvPolynomial.X 0 * (MvPolynomial.C (kT : ℂ) * MvPolynomial.X j - 1)) +
        MvPolynomial.C (t₁ : ℂ) * (MvPolynomial.C (kT : ℂ) * MvPolynomial.X j - 1) *
          (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
            MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
            (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
              (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1))).degreeOf i ≤
      (if (0 : Fin 4) = i then 1 else 0) + (if (1 : Fin 4) = i then 1 else 0) +
        (if j = i then 1 else 0) := by
    intro t₁ t₂ kT j
    refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
      have hmid : (-MvPolynomial.C ((t₁ ^ 2 + t₂ ^ 2 : ℝ) : ℂ) *
          (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
          (MvPolynomial.C (kT : ℂ) * MvPolynomial.X j - 1) +
          MvPolynomial.X j * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) -
          MvPolynomial.X 0 * (MvPolynomial.C (kT : ℂ) * MvPolynomial.X j - 1)).degreeOf i ≤
          (if (0 : Fin 4) = i then 1 else 0) + (if j = i then 1 else 0) := by
        refine (degreeOf_sub_le' _ _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
          · refine (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add ?_ (hd kT j i))
            have hnegC : (-MvPolynomial.C ((t₁ ^ 2 + t₂ ^ 2 : ℝ) : ℂ) :
                MvPolynomial (Fin 4) ℂ).degreeOf i = 0 := by
              rw [← map_neg]
              exact MvPolynomial.degreeOf_C _ _
            exact (MvPolynomial.degreeOf_mul_le i (-MvPolynomial.C ((t₁ ^ 2 + t₂ ^ 2 : ℝ) : ℂ))
              (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1)).trans
              (by simpa only [hnegC, zero_add] using hd kA 0 i)
          · rw [add_comm]
            exact (MvPolynomial.degreeOf_mul_le i _ _).trans
              (Nat.add_le_add (hx j i) (hd kA 0 i))
        · exact (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add (hx 0 i) (hd kT j i))
      have htot := Nat.add_le_add (hd kB 1 i) hmid
      omega
    · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
      have h1 := (MvPolynomial.degreeOf_mul_le i (MvPolynomial.C (t₁ : ℂ))
        (MvPolynomial.C (kT : ℂ) * MvPolynomial.X j - 1)).trans
        (by simpa only [MvPolynomial.degreeOf_C, zero_add] using hd kT j i)
      have htot := Nat.add_le_add h1 hY1
      omega
  refine (degreeOf_sub_le' _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    have h1 := (MvPolynomial.degreeOf_mul_le i (MvPolynomial.C (c₂ : ℂ))
      (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)).trans
      (by simpa only [MvPolynomial.degreeOf_C, zero_add] using hd kC 2 i)
    have h2 := hu d₁ d₂ kD 3
    fin_cases i <;> dsimp only at h1 h2 ⊢ <;> simp at h1 h2 ⊢ <;> omega
  · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    have h1 := (MvPolynomial.degreeOf_mul_le i (MvPolynomial.C (d₂ : ℂ))
      (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1)).trans
      (by simpa only [MvPolynomial.degreeOf_C, zero_add] using hd kD 3 i)
    have h2 := hu c₁ c₂ kC 2
    fin_cases i <;> dsimp only at h1 h2 ⊢ <;> simp at h1 h2 ⊢ <;> omega

/-- The coefficient of $\bar{\Gamma}_A \bar{\Gamma}_B \bar{\Gamma}_C \bar{\Gamma}_D$ in
`elimPolyF` equals `elimPolyFTopCoeff c₁ c₂ d₁ d₂ kA kB kC kD`. -/
theorem coeff_elimPolyF_top (c₁ c₂ d₁ d₂ kA kB kC kD : ℝ) :
    (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) =
      elimPolyFTopCoeff c₁ c₂ d₁ d₂ kA kB kC kD := by
  let diag : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun _ : Fin 4 ↦ Polynomial.X)
  let m₁₁₁₁ : Fin 4 →₀ ℕ :=
    Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  have hdiag_eq : (diag (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD)).coeff 4 =
      (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD).coeff m₁₁₁₁ := by
    conv_lhs => rw [(elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD).as_sum]
    dsimp only [diag]
    simp only [map_sum, Polynomial.finsetSum_coeff, aeval_X_monomial_coeff]
    rw [Finset.sum_eq_single m₁₁₁₁]
    · have hm : ∑ i : Fin 4, m₁₁₁₁ i = 4 := by simp [Fin.sum_univ_four, m₁₁₁₁]
      simp [hm]
    · intro b hb hne
      have hb0 := (MvPolynomial.le_degreeOf_of_mem_support 0 hb).trans
        (degreeOf_elimPolyF_le_one c₁ c₂ d₁ d₂ kA kB kC kD 0)
      have hb1 := (MvPolynomial.le_degreeOf_of_mem_support 1 hb).trans
        (degreeOf_elimPolyF_le_one c₁ c₂ d₁ d₂ kA kB kC kD 1)
      have hb2 := (MvPolynomial.le_degreeOf_of_mem_support 2 hb).trans
        (degreeOf_elimPolyF_le_one c₁ c₂ d₁ d₂ kA kB kC kD 2)
      have hb3 := (MvPolynomial.le_degreeOf_of_mem_support 3 hb).trans
        (degreeOf_elimPolyF_le_one c₁ c₂ d₁ d₂ kA kB kC kD 3)
      have hsum_ne : ∑ i : Fin 4, b i ≠ 4 := by
        rw [Fin.sum_univ_four]
        intro h4; apply hne; ext i; fin_cases i <;> simp [m₁₁₁₁] <;> omega
      simp [hsum_ne]
    · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [← hdiag_eq]
  dsimp only [elimPolyFTopCoeff, diag]
  let uA : Polynomial ℂ := Polynomial.C (kA : ℂ) * Polynomial.X - 1
  let uB : Polynomial ℂ := Polynomial.C (kB : ℂ) * Polynomial.X - 1
  let uC : Polynomial ℂ := Polynomial.C (kC : ℂ) * Polynomial.X - 1
  let uD : Polynomial ℂ := Polynomial.C (kD : ℂ) * Polynomial.X - 1
  let uY1 : Polynomial ℂ := Polynomial.X * uB - Polynomial.X * uA + uA * uB
  let uU : Polynomial ℂ :=
    uB * (-Polynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * uA * uC + Polynomial.X * uA -
      Polynomial.X * uC) + Polynomial.C (c₁ : ℂ) * uC * uY1
  let uV : Polynomial ℂ :=
    uB * (-Polynomial.C ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) * uA * uD + Polynomial.X * uA -
      Polynomial.X * uD) + Polynomial.C (d₁ : ℂ) * uD * uY1
  have huA_deg : uA.natDegree ≤ 1 := natDegree_univariate_linear_sub_one kA
  have huB_deg : uB.natDegree ≤ 1 := natDegree_univariate_linear_sub_one kB
  have huC_deg : uC.natDegree ≤ 1 := natDegree_univariate_linear_sub_one kC
  have huD_deg : uD.natDegree ≤ 1 := natDegree_univariate_linear_sub_one kD
  have hY1_deg : uY1.natDegree ≤ 2 := natDegree_univariate_elimCross_le kA kB
  have hY1_coeff : uY1.coeff 2 = (kB : ℂ) - (kA : ℂ) + (kA : ℂ) * (kB : ℂ) :=
    coeff_univariate_elimCross_two kA kB
  have huT_props : ∀ (t₁ t₂ kT : ℝ),
      let uT := Polynomial.C (kT : ℂ) * Polynomial.X - 1
      let w := uB * (-Polynomial.C ((t₁ ^ 2 + t₂ ^ 2 : ℝ) : ℂ) * uA * uT + Polynomial.X * uA -
        Polynomial.X * uT) + Polynomial.C (t₁ : ℂ) * uT * uY1
      w.natDegree ≤ 3 ∧
        w.coeff 3 = -(t₁ ^ 2 + t₂ ^ 2 : ℝ) * (kA : ℂ) * (kB : ℂ) * (kT : ℂ) +
          (kA : ℂ) * (kB : ℂ) - (kB : ℂ) * (kT : ℂ) +
          (t₁ : ℂ) * ((kB : ℂ) - (kA : ℂ) + (kA : ℂ) * (kB : ℂ)) * (kT : ℂ) := by
    intro t₁ t₂ kT uT w
    have huT_deg : uT.natDegree ≤ 1 := natDegree_univariate_linear_sub_one kT
    have hmid_deg : (-Polynomial.C ((t₁ ^ 2 + t₂ ^ 2 : ℝ) : ℂ) * (uA * uT) +
        Polynomial.X * uA - Polynomial.X * uT).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [neg_mul, Polynomial.natDegree_neg]
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            (Polynomial.natDegree_mul_le.trans (Nat.add_le_add huA_deg huT_deg))
        · exact Polynomial.natDegree_mul_le.trans (by simp at huA_deg ⊢; omega)
      · exact Polynomial.natDegree_mul_le.trans (by simp at huT_deg ⊢; omega)
    refine ⟨?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [mul_assoc]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add huB_deg hmid_deg)
      · rw [mul_assoc]
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          (Polynomial.natDegree_mul_le.trans (Nat.add_le_add huT_deg hY1_deg))
    · simp only [w, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
      rw [show (3 : ℕ) = 1 + 2 from rfl,
        coeff_univariate_mul_top huB_deg hmid_deg,
        coeff_univariate_mul_top huT_deg hY1_deg, hY1_coeff]
      simp only [neg_mul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg,
        Polynomial.coeff_C_mul]
      rw [show (2 : ℕ) = 1 + 1 from rfl,
        coeff_univariate_mul_top huA_deg huT_deg,
        coeff_univariate_mul_top (by simp) huA_deg,
        coeff_univariate_mul_top (by simp) huT_deg,
        Polynomial.coeff_X_one, coeff_univariate_linear_sub_one,
        coeff_univariate_linear_sub_one, coeff_univariate_linear_sub_one]
      ring
  obtain ⟨hU_deg, hU_coeff⟩ := huT_props c₁ c₂ kC
  obtain ⟨hV_deg, hV_coeff⟩ := huT_props d₁ d₂ kD
  have hdiag_val : MvPolynomial.aeval (fun _ : Fin 4 ↦ Polynomial.X)
      (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD) =
      Polynomial.C (c₂ : ℂ) * (uC * uV) - Polynomial.C (d₂ : ℂ) * (uD * uU) := by
    dsimp only [elimPolyF]
    simp only [map_add, map_sub, map_mul, map_neg, map_one,
      MvPolynomial.aeval_C, ← Polynomial.C_eq_algebraMap, MvPolynomial.aeval_X]
    dsimp only [uA, uB, uC, uD, uY1, uU, uV]
    ring
  rw [hdiag_val]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rw [show (4 : ℕ) = 1 + 3 from rfl,
    coeff_univariate_mul_top huC_deg hV_deg,
    coeff_univariate_mul_top huD_deg hU_deg, hV_coeff, hU_coeff,
    coeff_univariate_linear_sub_one, coeff_univariate_linear_sub_one]
  ring

/-- Vanishing of `elimPolyF` at `(Γ̄_A, Γ̄_B, Γ̄_C, Γ̄_D)` on any normalized complex solution. -/
theorem IsComplexSystemSolution.eval_elimPolyF_eq_zero
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    MvPolynomial.eval
      ![gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y,
        gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y,
        gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y,
        gammaBarVal (WithLp.toLp 2 ![d₁, d₂]) kD Y]
      (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD) = 0 := by
  have hU := h.eval_elimPolyU_eq_zero
  have hV := h.eval_elimPolyV_eq_zero
  have h2_4 : ∀ (a b c d : ℂ), ![a, b, c, d] (2 : Fin 4) = c := fun _ _ _ _ ↦ rfl
  have h3_4 : ∀ (a b c d : ℂ), ![a, b, c, d] (3 : Fin 4) = d := fun _ _ _ _ ↦ rfl
  dsimp only [elimPolyV, elimPolyU, elimPolyF] at hU hV ⊢
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, h2_4, h3_4] at hU hV ⊢
  have hU' := eq_neg_of_add_eq_zero_right hU
  have hV' := eq_neg_of_add_eq_zero_right hV
  rw [hU', hV']; ring

end Papers.arxiv_2506_14773
