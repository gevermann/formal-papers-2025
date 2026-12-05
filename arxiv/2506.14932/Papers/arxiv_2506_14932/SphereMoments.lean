module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Placidi, Anil Misra, Gabriele La
   Valle, Casey Rodriguez, "Revised identification of strain gradient elastic parameters",
   arXiv:2506.14932 (v1), https://arxiv.org/abs/2506.14932. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.SphereWickMoments
public import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Spherical Surface Integration and Degree-0..6 Coordinate Moments

This module establishes the measure bridge between normalized $(d - 1)$-dimensional Euclidean
Hausdorff measure restricted to the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`
and Mathlib's polar surface measure `(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere`,
computes exact sphere areas and spherical Wick constants for dimensions $d = 2$ ($S^1$) and
$d = 3$ ($S^2$), and derives closed-form odd-vanishing and Kronecker-delta moment formulas up to
degree $6$.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2506_14932.kron`, `kron_def`, `kron_apply`, `kronPair6`, `kronPair6_def`,
  `kronPair6_apply`: Kronecker delta and the 15-term degree-6 pairing polynomial.
- `Papers.arxiv_2506_14932.setIntegral_sphere_eq_integral_toSphere`,
  `Papers.arxiv_2506_14932.integrableOn_sphere_of_continuousOn`: Hausdorff-to-`toSphere`
  integral bridge and integrability of continuous functions on `Metric.sphere 0 1`.
- `Papers.arxiv_2506_14932.hausdorff_sphere_fin_two`,
  `Papers.arxiv_2506_14932.hausdorff_sphere_fin_three`, `sphereWickConst_two_*`,
  `sphereWickConst_three_*`: exact 2D ($S^1$) and 3D ($S^2$) surface areas and Wick constants.
- `Papers.arxiv_2506_14932.integral_sphere_one`, `integral_sphere_one_fin_two`,
  `integral_sphere_one_fin_three`, `integral_sphere_prod_two`,
  `integral_sphere_prod_three_eq_zero`, `integral_sphere_prod_four`,
  `integral_sphere_prod_five_eq_zero`, `integral_sphere_prod_six`: degree-0..6 coordinate
  moment formulas on `Metric.sphere 0 1` with respect to `μHE[d - 1]`.
-/

public section

namespace Papers.arxiv_2506_14932

open MeasureTheory

/-! ### Kronecker delta and degree-6 pairing sum -/

section Kronecker

/-- Real-valued Kronecker delta on a type with decidable equality. -/
noncomputable def kron {α : Type*} [DecidableEq α] (i j : α) : ℝ :=
  if i = j then 1 else 0

/-- Definitional unfolding of `kron`. -/
theorem kron_def {α : Type*} [DecidableEq α] :
    (kron (α := α)) = fun i j ↦ if i = j then (1 : ℝ) else 0 := by rfl

/-- Evaluation of the Kronecker delta `kron`. -/
@[simp, grind =]
theorem kron_apply {α : Type*} [DecidableEq α] (i j : α) :
    kron i j = if i = j then 1 else 0 := by rfl

/-- Diagonal identity `kron i i = 1`. -/
theorem kron_self {α : Type*} [DecidableEq α] (i : α) : kron i i = 1 := by simp

/-- Off-diagonal vanishing `kron i j = 0` when `i ≠ j`. -/
theorem kron_of_ne {α : Type*} [DecidableEq α] {i j : α} (h : i ≠ j) : kron i j = 0 := by
  simp [h]

/-- Symmetry of `kron`. -/
theorem kron_comm {α : Type*} [DecidableEq α] (i j : α) : kron i j = kron j i := by
  simp [eq_comm]

/-- Explicit 15-term Kronecker-delta pairing polynomial for degree-6 spherical moments. -/
noncomputable def kronPair6 {α : Type*} [DecidableEq α] (a b c d e f : α) : ℝ :=
  kron a b * kron c d * kron e f + kron a b * kron c e * kron d f +
  kron a b * kron c f * kron d e + kron a c * kron b d * kron e f +
  kron a c * kron b e * kron d f + kron a c * kron b f * kron d e +
  kron a d * kron b c * kron e f + kron a d * kron b e * kron c f +
  kron a d * kron b f * kron c e + kron a e * kron b c * kron d f +
  kron a e * kron b d * kron c f + kron a e * kron b f * kron c d +
  kron a f * kron b c * kron d e + kron a f * kron b d * kron c e +
  kron a f * kron b e * kron c d

/-- Definitional unfolding of `kronPair6`. -/
theorem kronPair6_def {α : Type*} [DecidableEq α] :
    (kronPair6 (α := α)) = fun a b c d e f ↦
      kron a b * kron c d * kron e f + kron a b * kron c e * kron d f +
      kron a b * kron c f * kron d e + kron a c * kron b d * kron e f +
      kron a c * kron b e * kron d f + kron a c * kron b f * kron d e +
      kron a d * kron b c * kron e f + kron a d * kron b e * kron c f +
      kron a d * kron b f * kron c e + kron a e * kron b c * kron d f +
      kron a e * kron b d * kron c f + kron a e * kron b f * kron c d +
      kron a f * kron b c * kron d e + kron a f * kron b d * kron c e +
      kron a f * kron b e * kron c d := by rfl

/-- Evaluation of `kronPair6` as the 15-term sum of triple Kronecker products. -/
@[simp, grind =]
theorem kronPair6_apply {α : Type*} [DecidableEq α] (a b c d e f : α) :
    kronPair6 a b c d e f =
      kron a b * kron c d * kron e f + kron a b * kron c e * kron d f +
      kron a b * kron c f * kron d e + kron a c * kron b d * kron e f +
      kron a c * kron b e * kron d f + kron a c * kron b f * kron d e +
      kron a d * kron b c * kron e f + kron a d * kron b e * kron c f +
      kron a d * kron b f * kron c e + kron a e * kron b c * kron d f +
      kron a e * kron b d * kron c f + kron a e * kron b f * kron c d +
      kron a f * kron b c * kron d e + kron a f * kron b d * kron c e +
      kron a f * kron b e * kron c d := by rfl

end Kronecker

/-! ### Hausdorff-to-`toSphere` measure bridge and integrability -/

section MeasureBridge

/-- Set integration over the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` with
respect to normalized `(d - 1)`-dimensional Hausdorff measure equals integration against
Mathlib's polar surface measure `volume.toSphere`. -/
theorem setIntegral_sphere_eq_integral_toSphere {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f c ∂μHE[d - 1] =
      ∫ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        f (c : EuclideanSpace ℝ (Fin d))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have hmeas :
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (Metric.sphere 0 1) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map (↑) := by
    have h := TauCeti.euclideanHausdorffMeasure_restrict_sphere
      (E := EuclideanSpace ℝ (Fin d))
    simpa [finrank_euclideanSpace_fin] using h
  have hemb :
      MeasurableEmbedding
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
          EuclideanSpace ℝ (Fin d)) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  rw [hmeas, hemb.integral_map]

/-- Every function continuous on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` is
integrable on the sphere with respect to normalized `(d - 1)`-dimensional Hausdorff measure. -/
theorem integrableOn_sphere_of_continuousOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContinuousOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    IntegrableOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) μHE[d - 1] := by
  have hmeas_lt :
      μHE[d - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ := by
    have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal
      (E := EuclideanSpace ℝ (Fin d))
    rw [finrank_euclideanSpace_fin] at h
    rw [h]
    exact ENNReal.ofReal_lt_top
  exact hf.integrableOn_of_subset_isCompact (isCompact_sphere 0 1)
    Metric.isClosed_sphere.measurableSet Set.Subset.rfl hmeas_lt.ne

end MeasureBridge

/-! ### Exact 2D and 3D sphere areas and spherical Wick constants -/

section SphereAreasAndWick

/-- Normalized 1-dimensional Hausdorff measure of the unit circle `S¹ ⊂ ℝ²` is `2π`. -/
theorem hausdorff_sphere_fin_two :
    μHE[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      ENNReal.ofReal (2 * Real.pi) := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal
    (E := EuclideanSpace ℝ (Fin 2))
  rw [finrank_euclideanSpace_fin] at h
  simpa [Real.Gamma_one] using h

/-- Normalized 2-dimensional Hausdorff measure of the unit sphere `S² ⊂ ℝ³` is `4π`. -/
theorem hausdorff_sphere_fin_three :
    μHE[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ENNReal.ofReal (4 * Real.pi) := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal
    (E := EuclideanSpace ℝ (Fin 3))
  rw [finrank_euclideanSpace_fin] at h
  have hthree : ((3 : ℕ) : ℝ) / 2 = (1 : ℝ) / 2 + 1 := by norm_num
  have hpi : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [hthree, Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  have hgamma : Real.Gamma (((3 : ℕ) : ℝ) / 2) = 1 / 2 * √Real.pi := by
    rw [hthree, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  change μHE[3 - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = _
  rw [h, hpi, hgamma]
  have hsqrt : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  congr 1
  field_simp [hsqrt]
  norm_num

/-- Base 2D spherical Wick constant `c_{2,0} = 2π`. -/
theorem sphereWickConst_two_zero : sphereWickConst 2 0 = 2 * Real.pi := by
  rw [sphereWickConst_def]
  simp [Real.Gamma_one]

/-- Degree-2 2D spherical Wick constant `c_{2,1} = π`. -/
theorem sphereWickConst_two_one : sphereWickConst 2 1 = Real.pi := by
  rw [sphereWickConst_succ (by decide : 0 < 2) 0, sphereWickConst_two_zero]
  norm_num

/-- Degree-4 2D spherical Wick constant `c_{2,2} = π / 4`. -/
theorem sphereWickConst_two_two : sphereWickConst 2 2 = Real.pi / 4 := by
  rw [sphereWickConst_succ (by decide : 0 < 2) 1, sphereWickConst_two_one]
  norm_num

/-- Degree-6 2D spherical Wick constant `c_{2,3} = π / 24`. -/
theorem sphereWickConst_two_three : sphereWickConst 2 3 = Real.pi / 24 := by
  rw [sphereWickConst_succ (by decide : 0 < 2) 2, sphereWickConst_two_two]
  norm_num; ring

/-- Base 3D spherical Wick constant `c_{3,0} = 4π`. -/
theorem sphereWickConst_three_zero : sphereWickConst 3 0 = 4 * Real.pi := by
  rw [sphereWickConst_def]
  have hthree : ((3 : ℕ) : ℝ) / 2 = (1 : ℝ) / 2 + 1 := by norm_num
  have hpi : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [hthree, Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  have hgamma : Real.Gamma (((3 : ℕ) : ℝ) / 2 + (0 : ℕ)) = 1 / 2 * √Real.pi := by
    rw [Nat.cast_zero, add_zero, hthree, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [hpi, hgamma]
  have hsqrt : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hsqrt]
  norm_num

/-- Degree-2 3D spherical Wick constant `c_{3,1} = 4π / 3`. -/
theorem sphereWickConst_three_one : sphereWickConst 3 1 = 4 * Real.pi / 3 := by
  rw [sphereWickConst_succ (by decide : 0 < 3) 0, sphereWickConst_three_zero]
  norm_num

/-- Degree-4 3D spherical Wick constant `c_{3,2} = 4π / 15`. -/
theorem sphereWickConst_three_two : sphereWickConst 3 2 = 4 * Real.pi / 15 := by
  rw [sphereWickConst_succ (by decide : 0 < 3) 1, sphereWickConst_three_one]
  norm_num; ring

/-- Degree-6 3D spherical Wick constant `c_{3,3} = 4π / 105`. -/
theorem sphereWickConst_three_three : sphereWickConst 3 3 = 4 * Real.pi / 105 := by
  rw [sphereWickConst_succ (by decide : 0 < 3) 2, sphereWickConst_three_two]
  norm_num; ring

end SphereAreasAndWick

/-! ### Explicit Kronecker pairing sums for `m = 1, 2, 3` -/

section PairingEvaluation

private def pair1 (_ : Fin 1) : Fin 2 × Fin 2 := (0, 1)

private lemma kroneckerPairingSum_one {d : ℕ} (γ : Fin (2 * 1) → Fin d) :
    kroneckerPairingSum γ = if γ 0 = γ 1 then 1 else 0 := by
  have hmem : pair1 ∈ canonicalPairingArrays 1 := by
    rw [mem_canonicalPairingArrays]
    refine ⟨fun y ↦ ?_, fun j ↦ by fin_cases j; decide, fun i j hij ↦ by
      fin_cases i; fin_cases j; simp at hij⟩
    fin_cases y
    · exact ⟨(0, false), rfl⟩
    · exact ⟨(0, true), rfl⟩
  have heq : canonicalPairingArrays 1 = {pair1} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.singleton_subset_iff.mpr hmem
    · rw [card_canonicalPairingArrays_one, Finset.card_singleton]
  rw [kroneckerPairingSum_def, heq, Finset.sum_singleton]
  simp [pair1]; rfl

private def mkPair2 (p₀ p₁ : Fin 4 × Fin 4) (j : Fin 2) : Fin 4 × Fin 4 :=
  if j.val = 0 then p₀ else p₁

private def isCanon2Bool (p₀ p₁ : Fin 4 × Fin 4) : Bool :=
  p₀.1.val < p₀.2.val && p₁.1.val < p₁.2.val && p₀.1.val < p₁.1.val &&
  [0, 1, 2, 3].all (fun y ↦
    y == p₀.1.val || (y == p₀.2.val || (y == p₁.1.val || y == p₁.2.val)))

private lemma isCanonicalPairingArray_mkPair2_of_bool {p₀ p₁ : Fin 4 × Fin 4}
    (hb : isCanon2Bool p₀ p₁ = true) :
    IsCanonicalPairingArray (mkPair2 p₀ p₁) := by
  simp only [isCanon2Bool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with ⟨⟨⟨h0, h1⟩, hm01⟩, hcov⟩
  refine ⟨fun y ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · have hy : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 := by omega
    rcases hcov y.val hy with h | h | h | h
    · exact ⟨(0, false), Fin.ext h.symm⟩
    · exact ⟨(0, true), Fin.ext h.symm⟩
    · exact ⟨(1, false), Fin.ext h.symm⟩
    · exact ⟨(1, true), Fin.ext h.symm⟩
  · fin_cases j <;> simpa [mkPair2]
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    simpa [mkPair2] using hm01

private def pair2 : Fin 3 → Fin 2 → Fin 4 × Fin 4
  | ⟨0, _⟩ => mkPair2 (0, 1) (2, 3)
  | ⟨1, _⟩ => mkPair2 (0, 2) (1, 3)
  | ⟨_, _⟩ => mkPair2 (0, 3) (1, 2)

private def pair2Index (T : Fin 2 → Fin 4 × Fin 4) : ℕ :=
  match (T 0).2.val with
  | 1 => 0
  | 2 => 1
  | _ => 2

private lemma pair2_injective : Function.Injective pair2 := by
  have hleft : ∀ i : Fin 3, pair2Index (pair2 i) = i.val := by
    intro i; fin_cases i <;> rfl
  intro i j hij
  exact Fin.ext (by rw [← hleft i, ← hleft j, hij])

private lemma sum_fin3 (g : Fin 3 → ℕ) :
    (∑ i : Fin 3, g i) =
      g ⟨0, by decide⟩ + (g ⟨1, by decide⟩ + g ⟨2, by decide⟩) := by
  repeat rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_zero, add_zero]
  rfl

private lemma kroneckerPairingSum_two {d : ℕ} (γ : Fin (2 * 2) → Fin d) :
    kroneckerPairingSum γ =
      (if γ 0 = γ 1 then 1 else 0) * (if γ 2 = γ 3 then 1 else 0) +
      (if γ 0 = γ 2 then 1 else 0) * (if γ 1 = γ 3 then 1 else 0) +
      (if γ 0 = γ 3 then 1 else 0) * (if γ 1 = γ 2 then 1 else 0) := by
  have hcanon : ∀ i : Fin 3, IsCanonicalPairingArray (pair2 i) := by
    intro i; fin_cases i <;> exact isCanonicalPairingArray_mkPair2_of_bool rfl
  let S : Finset (Fin 2 → Fin 4 × Fin 4) :=
    Finset.univ.map ⟨pair2, pair2_injective⟩
  have hsub : S ⊆ canonicalPairingArrays 2 := by
    intro T hT
    rcases Finset.mem_map.mp hT with ⟨i, _, rfl⟩
    exact mem_canonicalPairingArrays.mpr (hcanon i)
  have heq : canonicalPairingArrays 2 = S := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [card_canonicalPairingArrays_two, Finset.card_map, Finset.card_fin]
  rw [kroneckerPairingSum_def, heq, Finset.sum_map, sum_fin3]
  simp only [Function.Embedding.coeFn_mk, Fin.prod_univ_two]
  dsimp only [pair2]
  simp only [mkPair2, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  simp only [show (0 : Fin (2 * 2)) = ⟨0, by decide⟩ from rfl,
    show (1 : Fin (2 * 2)) = ⟨1, by decide⟩ from rfl,
    show (2 : Fin (2 * 2)) = ⟨2, by decide⟩ from rfl,
    show (3 : Fin (2 * 2)) = ⟨3, by decide⟩ from rfl]
  ring

private def mkPair3 (p₀ p₁ p₂ : Fin 6 × Fin 6) (j : Fin 3) : Fin 6 × Fin 6 :=
  if j.val = 0 then p₀ else if j.val = 1 then p₁ else p₂

private def isCanon3Bool (p₀ p₁ p₂ : Fin 6 × Fin 6) : Bool :=
  p₀.1.val < p₀.2.val && p₁.1.val < p₁.2.val && p₂.1.val < p₂.2.val &&
  p₀.1.val < p₁.1.val && p₁.1.val < p₂.1.val &&
  [0, 1, 2, 3, 4, 5].all (fun y ↦
    y == p₀.1.val || (y == p₀.2.val || (y == p₁.1.val ||
      (y == p₁.2.val || (y == p₂.1.val || y == p₂.2.val)))))

private lemma isCanonicalPairingArray_mkPair3_of_bool {p₀ p₁ p₂ : Fin 6 × Fin 6}
    (hb : isCanon3Bool p₀ p₁ p₂ = true) :
    IsCanonicalPairingArray (mkPair3 p₀ p₁ p₂) := by
  simp only [isCanon3Bool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, hm01⟩, hm12⟩, hcov⟩
  refine ⟨fun y ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · have hy : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨ y.val = 4 ∨ y.val = 5 := by
      omega
    rcases hcov y.val hy with h | h | h | h | h | h
    · exact ⟨(0, false), Fin.ext h.symm⟩
    · exact ⟨(0, true), Fin.ext h.symm⟩
    · exact ⟨(1, false), Fin.ext h.symm⟩
    · exact ⟨(1, true), Fin.ext h.symm⟩
    · exact ⟨(2, false), Fin.ext h.symm⟩
    · exact ⟨(2, true), Fin.ext h.symm⟩
  · fin_cases j <;> simpa [mkPair3]
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · simpa [mkPair3] using hm01
    · simpa [mkPair3] using hm01.trans hm12
    · simpa [mkPair3] using hm12

private def pair3 : Fin 15 → Fin 3 → Fin 6 × Fin 6
  | ⟨0, _⟩  => mkPair3 (0, 1) (2, 3) (4, 5)
  | ⟨1, _⟩  => mkPair3 (0, 1) (2, 4) (3, 5)
  | ⟨2, _⟩  => mkPair3 (0, 1) (2, 5) (3, 4)
  | ⟨3, _⟩  => mkPair3 (0, 2) (1, 3) (4, 5)
  | ⟨4, _⟩  => mkPair3 (0, 2) (1, 4) (3, 5)
  | ⟨5, _⟩  => mkPair3 (0, 2) (1, 5) (3, 4)
  | ⟨6, _⟩  => mkPair3 (0, 3) (1, 2) (4, 5)
  | ⟨7, _⟩  => mkPair3 (0, 3) (1, 4) (2, 5)
  | ⟨8, _⟩  => mkPair3 (0, 3) (1, 5) (2, 4)
  | ⟨9, _⟩  => mkPair3 (0, 4) (1, 2) (3, 5)
  | ⟨10, _⟩ => mkPair3 (0, 4) (1, 3) (2, 5)
  | ⟨11, _⟩ => mkPair3 (0, 4) (1, 5) (2, 3)
  | ⟨12, _⟩ => mkPair3 (0, 5) (1, 2) (3, 4)
  | ⟨13, _⟩ => mkPair3 (0, 5) (1, 3) (2, 4)
  | ⟨_, _⟩  => mkPair3 (0, 5) (1, 4) (2, 3)

private def pair3Index (T : Fin 3 → Fin 6 × Fin 6) : ℕ :=
  match (T 0).2.val, (T 1).2.val with
  | 1, 3 => 0  | 1, 4 => 1  | 1, 5 => 2
  | 2, 3 => 3  | 2, 4 => 4  | 2, 5 => 5
  | 3, 2 => 6  | 3, 4 => 7  | 3, 5 => 8
  | 4, 2 => 9  | 4, 3 => 10 | 4, 5 => 11
  | 5, 2 => 12 | 5, 3 => 13 | 5, 4 => 14
  | _, _ => 15

private lemma pair3_injective : Function.Injective pair3 := by
  have hleft : ∀ i : Fin 15, pair3Index (pair3 i) = i.val := by
    intro i; fin_cases i <;> rfl
  intro i j hij
  exact Fin.ext (by rw [← hleft i, ← hleft j, hij])

private lemma sum_fin15 (g : Fin 15 → ℕ) :
    (∑ i : Fin 15, g i) =
      g ⟨0, by decide⟩ + (g ⟨1, by decide⟩ + (g ⟨2, by decide⟩ +
      (g ⟨3, by decide⟩ + (g ⟨4, by decide⟩ + (g ⟨5, by decide⟩ +
      (g ⟨6, by decide⟩ + (g ⟨7, by decide⟩ + (g ⟨8, by decide⟩ +
      (g ⟨9, by decide⟩ + (g ⟨10, by decide⟩ + (g ⟨11, by decide⟩ +
      (g ⟨12, by decide⟩ + (g ⟨13, by decide⟩ + g ⟨14, by decide⟩))))))))))))) := by
  repeat rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_zero, add_zero]
  rfl

private lemma kroneckerPairingSum_three {d : ℕ} (γ : Fin (2 * 3) → Fin d) :
    (kroneckerPairingSum γ : ℝ) =
      kronPair6 (γ 0) (γ 1) (γ 2) (γ 3) (γ 4) (γ 5) := by
  have hmem : ∀ i : Fin 15, pair3 i ∈ canonicalPairingArrays 3 := fun i ↦ by
    rw [mem_canonicalPairingArrays]
    fin_cases i <;> exact isCanonicalPairingArray_mkPair3_of_bool rfl
  have heq : canonicalPairingArrays 3 = Finset.univ.map ⟨pair3, pair3_injective⟩ := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro T hT
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hT
      rw [← hi, Function.Embedding.coeFn_mk]
      exact hmem i
    · rw [card_canonicalPairingArrays_succ 2, Finset.card_map, Finset.card_fin]
      decide
  rw [kroneckerPairingSum_def, heq, Finset.sum_map, sum_fin15]
  simp only [Function.Embedding.coeFn_mk, Fin.prod_univ_three]
  dsimp only [pair3]
  simp only [mkPair3, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  simp only [show (0 : Fin (2 * 3)) = ⟨0, by decide⟩ from rfl,
    show (1 : Fin (2 * 3)) = ⟨1, by decide⟩ from rfl,
    show (2 : Fin (2 * 3)) = ⟨2, by decide⟩ from rfl,
    show (3 : Fin (2 * 3)) = ⟨3, by decide⟩ from rfl,
    show (4 : Fin (2 * 3)) = ⟨4, by decide⟩ from rfl,
    show (5 : Fin (2 * 3)) = ⟨5, by decide⟩ from rfl,
    kronPair6_apply, kron_apply]
  push_cast
  simp only [add_assoc]

end PairingEvaluation

/-! ### Coordinate moment formulas of degree 0 through 6 -/

section MomentFormulas

/-- Degree-0 spherical integral: the Hausdorff area of `Metric.sphere 0 1` equals
`sphereWickConst d 0` for every dimension `d : ℕ` (including `0` at `d = 0`). -/
theorem integral_sphere_one (d : ℕ) :
    ∫ _ in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (1 : ℝ) ∂μHE[d - 1] =
      sphereWickConst d 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ := by
      ext x
      simp [Subsingleton.elim x 0]
    simp [hemp, sphereWickConst_zero_zero]
  · rw [setIntegral_sphere_eq_integral_toSphere]
    have h := integral_toSphere_prod_coord_eq_sphereWickConst_mul (n := d) (m := 0) hd
      (fun r ↦ Fin.elim0 r)
    simpa [kroneckerPairingSum_zero] using h

/-- Degree-0 spherical integral in 2D (`Fin 2`): the unit circle has circumference `2π`. -/
theorem integral_sphere_one_fin_two :
    ∫ _ in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 : ℝ) ∂μHE[1] =
      2 * Real.pi := by
  simpa using (integral_sphere_one 2).trans sphereWickConst_two_zero

/-- Degree-0 spherical integral in 3D (`Fin 3`): the unit sphere has surface area `4π`. -/
theorem integral_sphere_one_fin_three :
    ∫ _ in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (1 : ℝ) ∂μHE[2] =
      4 * Real.pi := by
  simpa using (integral_sphere_one 3).trans sphereWickConst_three_zero

/-- Degree-2 coordinate moment on `volume.toSphere`. -/
theorem integral_toSphere_prod_two {d : ℕ} (a b : Fin d) :
    (∫ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (c : EuclideanSpace ℝ (Fin d)) a * (c : EuclideanSpace ℝ (Fin d)) b
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) =
      sphereWickConst d 1 * kron a b := by
  let γ : Fin (2 * 1) → Fin d
    | ⟨0, _⟩ => a
    | ⟨_, _⟩ => b
  have hprod : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (c : EuclideanSpace ℝ (Fin d)) a * (c : EuclideanSpace ℝ (Fin d)) b =
        ∏ r : Fin (2 * 1), (c : EuclideanSpace ℝ (Fin d)) (γ r) := fun c ↦ by
    rw [Fin.prod_univ_two, show γ 0 = a from rfl, show γ 1 = b from rfl]
  simp_rw [hprod]
  rw [integral_toSphere_prod_coord_eq_sphereWickConst_mul a.pos γ, kroneckerPairingSum_one]
  simp [kron_apply, show γ 0 = a from rfl, show γ 1 = b from rfl]

/-- Degree-2 coordinate moment on `Metric.sphere 0 1` with respect to `μHE[d - 1]`. -/
theorem integral_sphere_prod_two {d : ℕ} (a b : Fin d) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, c a * c b ∂μHE[d - 1] =
      sphereWickConst d 1 * kron a b := by
  rw [setIntegral_sphere_eq_integral_toSphere]
  exact integral_toSphere_prod_two a b

/-- Degree-3 coordinate moment vanishing on `volume.toSphere`. -/
theorem integral_toSphere_prod_three_eq_zero {d : ℕ} (a b e : Fin d) :
    (∫ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (c : EuclideanSpace ℝ (Fin d)) a * (c : EuclideanSpace ℝ (Fin d)) b *
          (c : EuclideanSpace ℝ (Fin d)) e
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) = 0 := by
  let γ : Fin (2 * 1 + 1) → Fin d
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨_, _⟩ => e
  have hprod : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (c : EuclideanSpace ℝ (Fin d)) a * (c : EuclideanSpace ℝ (Fin d)) b *
          (c : EuclideanSpace ℝ (Fin d)) e =
        ∏ r : Fin (2 * 1 + 1), (c : EuclideanSpace ℝ (Fin d)) (γ r) := fun c ↦ by
    rw [Fin.prod_univ_three, show γ 0 = a from rfl, show γ 1 = b from rfl,
      show γ 2 = e from rfl]
  simp_rw [hprod]
  exact integral_toSphere_prod_coord_eq_zero_of_odd a.pos γ

/-- Degree-3 coordinate moment vanishing on `Metric.sphere 0 1` with respect to `μHE[d - 1]`. -/
theorem integral_sphere_prod_three_eq_zero {d : ℕ} (a b e : Fin d) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      c a * c b * c e ∂μHE[d - 1] = 0 := by
  rw [setIntegral_sphere_eq_integral_toSphere]
  exact integral_toSphere_prod_three_eq_zero a b e

/-- Degree-4 coordinate moment on `volume.toSphere`. -/
theorem integral_toSphere_prod_four {d : ℕ} (a b e f : Fin d) :
    (∫ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (c : EuclideanSpace ℝ (Fin d)) a * (c : EuclideanSpace ℝ (Fin d)) b *
          (c : EuclideanSpace ℝ (Fin d)) e * (c : EuclideanSpace ℝ (Fin d)) f
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) =
      sphereWickConst d 2 *
        (kron a b * kron e f + kron a e * kron b f + kron a f * kron b e) := by
  let γ : Fin (2 * 2) → Fin d
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => e
    | ⟨_, _⟩ => f
  have hprod : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (c : EuclideanSpace ℝ (Fin d)) a * (c : EuclideanSpace ℝ (Fin d)) b *
          (c : EuclideanSpace ℝ (Fin d)) e * (c : EuclideanSpace ℝ (Fin d)) f =
        ∏ r : Fin (2 * 2), (c : EuclideanSpace ℝ (Fin d)) (γ r) := fun c ↦ by
    rw [Fin.prod_univ_four, show γ 0 = a from rfl, show γ 1 = b from rfl,
      show γ 2 = e from rfl, show γ 3 = f from rfl]
  simp_rw [hprod]
  rw [integral_toSphere_prod_coord_eq_sphereWickConst_mul a.pos γ, kroneckerPairingSum_two,
    show γ 0 = a from rfl, show γ 1 = b from rfl, show γ 2 = e from rfl,
    show γ 3 = f from rfl]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    kron_apply]

/-- Degree-4 coordinate moment on `Metric.sphere 0 1` with respect to `μHE[d - 1]`. -/
theorem integral_sphere_prod_four {d : ℕ} (a b e f : Fin d) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      c a * c b * c e * c f ∂μHE[d - 1] =
      sphereWickConst d 2 *
        (kron a b * kron e f + kron a e * kron b f + kron a f * kron b e) := by
  rw [setIntegral_sphere_eq_integral_toSphere]
  exact integral_toSphere_prod_four a b e f

/-- Degree-5 coordinate moment vanishing on `volume.toSphere`. -/
theorem integral_toSphere_prod_five_eq_zero {d : ℕ} (a b e f g : Fin d) :
    (∫ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (c : EuclideanSpace ℝ (Fin d)) a * (c : EuclideanSpace ℝ (Fin d)) b *
          (c : EuclideanSpace ℝ (Fin d)) e * (c : EuclideanSpace ℝ (Fin d)) f *
          (c : EuclideanSpace ℝ (Fin d)) g
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) = 0 := by
  let γ : Fin (2 * 2 + 1) → Fin d
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => e
    | ⟨3, _⟩ => f
    | ⟨_, _⟩ => g
  have hprod : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (c : EuclideanSpace ℝ (Fin d)) a * (c : EuclideanSpace ℝ (Fin d)) b *
          (c : EuclideanSpace ℝ (Fin d)) e * (c : EuclideanSpace ℝ (Fin d)) f *
          (c : EuclideanSpace ℝ (Fin d)) g =
        ∏ r : Fin (2 * 2 + 1), (c : EuclideanSpace ℝ (Fin d)) (γ r) := fun c ↦ by
    rw [Fin.prod_univ_five, show γ 0 = a from rfl, show γ 1 = b from rfl,
      show γ 2 = e from rfl, show γ 3 = f from rfl, show γ 4 = g from rfl]
  simp_rw [hprod]
  exact integral_toSphere_prod_coord_eq_zero_of_odd a.pos γ

/-- Degree-5 coordinate moment vanishing on `Metric.sphere 0 1` with respect to `μHE[d - 1]`. -/
theorem integral_sphere_prod_five_eq_zero {d : ℕ} (a b e f g : Fin d) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      c a * c b * c e * c f * c g ∂μHE[d - 1] = 0 := by
  rw [setIntegral_sphere_eq_integral_toSphere]
  exact integral_toSphere_prod_five_eq_zero a b e f g

/-- Degree-6 coordinate moment on `volume.toSphere`. -/
theorem integral_toSphere_prod_six {d : ℕ} (a b e f g h : Fin d) :
    (∫ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (c : EuclideanSpace ℝ (Fin d)) a * (c : EuclideanSpace ℝ (Fin d)) b *
          (c : EuclideanSpace ℝ (Fin d)) e * (c : EuclideanSpace ℝ (Fin d)) f *
          (c : EuclideanSpace ℝ (Fin d)) g * (c : EuclideanSpace ℝ (Fin d)) h
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) =
      sphereWickConst d 3 * kronPair6 a b e f g h := by
  let γ : Fin (2 * 3) → Fin d
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => e
    | ⟨3, _⟩ => f
    | ⟨4, _⟩ => g
    | ⟨_, _⟩ => h
  have hprod : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (c : EuclideanSpace ℝ (Fin d)) a * (c : EuclideanSpace ℝ (Fin d)) b *
          (c : EuclideanSpace ℝ (Fin d)) e * (c : EuclideanSpace ℝ (Fin d)) f *
          (c : EuclideanSpace ℝ (Fin d)) g * (c : EuclideanSpace ℝ (Fin d)) h =
        ∏ r : Fin (2 * 3), (c : EuclideanSpace ℝ (Fin d)) (γ r) := fun c ↦ by
    rw [Fin.prod_univ_six, show γ 0 = a from rfl, show γ 1 = b from rfl,
      show γ 2 = e from rfl, show γ 3 = f from rfl, show γ 4 = g from rfl,
      show γ 5 = h from rfl]
  simp_rw [hprod]
  rw [integral_toSphere_prod_coord_eq_sphereWickConst_mul a.pos γ, kroneckerPairingSum_three,
    show γ 0 = a from rfl, show γ 1 = b from rfl, show γ 2 = e from rfl,
    show γ 3 = f from rfl, show γ 4 = g from rfl, show γ 5 = h from rfl]

/-- Degree-6 coordinate moment on `Metric.sphere 0 1` with respect to `μHE[d - 1]`. -/
theorem integral_sphere_prod_six {d : ℕ} (a b e f g h : Fin d) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      c a * c b * c e * c f * c g * c h ∂μHE[d - 1] =
      sphereWickConst d 3 * kronPair6 a b e f g h := by
  rw [setIntegral_sphere_eq_integral_toSphere]
  exact integral_toSphere_prod_six a b e f g h

/-- Degree-2 coordinate moment in 2D (`S¹ ⊂ ℝ²`). -/
theorem integral_sphere_fin_two_prod_two (a b : Fin 2) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, c a * c b ∂μHE[1] =
      Real.pi * kron a b := by
  simpa [sphereWickConst_two_one] using integral_sphere_prod_two a b

/-- Degree-4 coordinate moment in 2D (`S¹ ⊂ ℝ²`). -/
theorem integral_sphere_fin_two_prod_four (a b e f : Fin 2) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      c a * c b * c e * c f ∂μHE[1] =
      (Real.pi / 4) * (kron a b * kron e f + kron a e * kron b f + kron a f * kron b e) := by
  simpa [sphereWickConst_two_two] using integral_sphere_prod_four a b e f

/-- Degree-6 coordinate moment in 2D (`S¹ ⊂ ℝ²`). -/
theorem integral_sphere_fin_two_prod_six (a b e f g h : Fin 2) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      c a * c b * c e * c f * c g * c h ∂μHE[1] =
      (Real.pi / 24) * kronPair6 a b e f g h := by
  simpa [sphereWickConst_two_three] using integral_sphere_prod_six a b e f g h

/-- Degree-2 coordinate moment in 3D (`S² ⊂ ℝ³`). -/
theorem integral_sphere_fin_three_prod_two (a b : Fin 3) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, c a * c b ∂μHE[2] =
      (4 * Real.pi / 3) * kron a b := by
  simpa [sphereWickConst_three_one] using integral_sphere_prod_two a b

/-- Degree-4 coordinate moment in 3D (`S² ⊂ ℝ³`). -/
theorem integral_sphere_fin_three_prod_four (a b e f : Fin 3) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      c a * c b * c e * c f ∂μHE[2] =
      (4 * Real.pi / 15) *
        (kron a b * kron e f + kron a e * kron b f + kron a f * kron b e) := by
  simpa [sphereWickConst_three_two] using integral_sphere_prod_four a b e f

/-- Degree-6 coordinate moment in 3D (`S² ⊂ ℝ³`). -/
theorem integral_sphere_fin_three_prod_six (a b e f g h : Fin 3) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      c a * c b * c e * c f * c g * c h ∂μHE[2] =
      (4 * Real.pi / 105) * kronPair6 a b e f g h := by
  simpa [sphereWickConst_three_three] using integral_sphere_prod_six a b e f g h

end MomentFormulas

end Papers.arxiv_2506_14932
