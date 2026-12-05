module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Díaz Fuentes, J. Estrada Sarlabous, V.
   Hernández Mederos, "ConicCurv: A curvature estimation algorithm for planar polygons",
   arXiv:2503.20938v1, https://arxiv.org/abs/2503.20938. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20938.OsculatingConic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Parabolic Rescaling and Fourth-Order ABFH Tangent Error

Formalization of parabolic rescaling and Section 4 Eq. `(4.1)` (`\eqref{O4}`, lines 542–552) of
R. Díaz Fuentes, J. Estrada Sarlabous, and V. Hernández Mederos, *ConicCurv: A curvature estimation
algorithm for planar polygons* (`arXiv:2503.20938v1`), under standard Lean axioms.

## Main declarations

* **Parabolic rescaling and parabola reproduction**: `parabolicScale`,
  `abfhTangentLine_parabolicScale`, `abfhTangentLine_parabola`, and
  `abfhTangentLine_lipschitz_on_ball`.
* **Unit tangent extraction and fourth-order ABFH error**: `projLineUnitTangent`,
  `projLineUnitTangent_planarRot`, `abfh_unitTangent_normal_expansion_isBigO`, and
  `abfh_unitTangent_sub_planarUnitTangent_isBigO_pow_four`.

## Source correspondence

* Section 4 (`sec:apporder`, Eq. `(4.1)` / `\eqref{O4}`, lines 542–552): `projLineUnitTangent`,
  `abfh_unitTangent_normal_expansion_isBigO`, and
  `abfh_unitTangent_sub_planarUnitTangent_isBigO_pow_four`, proved via exact conic reproduction of
  `abfhTangentLine` on `frenetOsculatingCurve` and parabolic rescaling `parabolicScale`.

## Formalization Notes

* Section 4, Eq. `(4.1)` (`\eqref{O4}`, lines 546–555): five-point osculating conic reproduction
  requires `C^5` regularity (rather than `C^3`), `planarSignedCurvature γ s₀ ≠ 0`, and quasi-uniform
  parameter separation `c_min * h ≤ s h j - s h i` (`i < j`); unit-norm kinematics give
  `⟪τ h, n₀⟫_ℝ = O(h^4)` and tangential remainder `τ h - t₀ - ⟪τ h, n₀⟫_ℝ • n₀ = O(h^8)`.
-/

public section

namespace Papers.arxiv_2503_20938

open Matrix Filter Topology Asymptotics
open scoped Matrix Real ContDiff InnerProductSpace EuclideanSpace

section ParabolicScalingAndABFH

private lemma norm_stdBasis_zero : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]; norm_num [dotProduct, Fin.sum_univ_two]

private lemma isBigO_pow_of_le {m k : ℕ} (hmk : m ≤ k) :
    (fun σ : ℝ ↦ σ ^ k) =O[𝓝 0] fun σ : ℝ ↦ σ ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with σ hσ
  have habs : |σ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hσ : |σ| < 1).le
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [pow_add, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, one_mul]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) m) (pow_le_one₀ (abs_nonneg _) habs)

private lemma isBigO_smul_const_vec {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (h : f =O[l] g) (v : EuclideanSpace ℝ (Fin 2)) : (fun i ↦ f i • v) =O[l] g := by
  obtain ⟨C, hC⟩ := h.bound
  refine IsBigO.of_bound (|C| * ‖v‖) (hC.mono fun i hi ↦ ?_)
  rw [norm_smul, mul_assoc]
  have h1 := mul_le_mul_of_nonneg_right hi (norm_nonneg v)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (g i))) (norm_nonneg v)
  linarith

/-- Parabolic scaling `(x, y) ↦ (h * x, h ^ 2 * y)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def parabolicScale (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![h * p 0, h ^ 2 * p 1]
/-- Definitional unfolding of `parabolicScale`. -/
theorem parabolicScale_def (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    parabolicScale h p = WithLp.toLp 2 ![h * p 0, h ^ 2 * p 1] := by rfl
/-- First coordinate of `parabolicScale`. -/
@[simp] theorem parabolicScale_apply_zero (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    parabolicScale h p 0 = h * p 0 := by rfl
/-- Second coordinate of `parabolicScale`. -/
@[simp] theorem parabolicScale_apply_one (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    parabolicScale h p 1 = h ^ 2 * p 1 := by rfl
/-- Parabolic scaling fixes the origin. -/
@[simp] theorem parabolicScale_zero_pt (h : ℝ) : parabolicScale h 0 = 0 := by
  ext i; fin_cases i <;> simp
/-- Composition of parabolic scalings multiplies scale factors. -/
theorem parabolicScale_mul (h₁ h₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    parabolicScale h₁ (parabolicScale h₂ p) = parabolicScale (h₁ * h₂) p := by
  ext i; fin_cases i <;> simp [parabolicScale_def] <;> ring
/-- Canceling `parabolicScale h` with `parabolicScale h⁻¹` for `h ≠ 0`. -/
theorem parabolicScale_inv_cancel {h : ℝ} (hh : h ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    parabolicScale h (parabolicScale h⁻¹ p) = p := by
  ext i; fin_cases i <;> simp [parabolicScale_def, mul_inv_cancel_left₀, hh]

/-- Parabolic covariance of `abfhTangentLine`: scaling five points by `parabolicScale h` maps
`r = abfhTangentLine Z₀ Z₁ Z₂ Z₃ Z₄` to `h ^ 10 • ![h * r 0, r 1, h ^ 2 * r 2]`. -/
theorem abfhTangentLine_parabolicScale (h : ℝ)
    (Z₀ Z₁ Z₂ Z₃ Z₄ : EuclideanSpace ℝ (Fin 2)) :
    let r := abfhTangentLine Z₀ Z₁ Z₂ Z₃ Z₄
    abfhTangentLine (parabolicScale h Z₀) (parabolicScale h Z₁) (parabolicScale h Z₂)
        (parabolicScale h Z₃) (parabolicScale h Z₄) =
      h ^ 10 • ![h * r 0, r 1, h ^ 2 * r 2] := by
  intro r; let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![h, 0], ![0, h ^ 2]]
  have hmap : ∀ Z : EuclideanSpace ℝ (Fin 2),
      WithLp.toLp 2 (A.mulVec Z.ofLp) + 0 = parabolicScale h Z := fun Z ↦ by
    ext i; fin_cases i <;> simp [A, parabolicScale_def, dotProduct, Fin.sum_univ_two]
  have hcov := abfhTangentLine_affine_covariant A 0 Z₀ Z₁ Z₂ Z₃ Z₄
  simp only [hmap] at hcov; rw [hcov]
  have hAdet : A.det = h ^ 3 := by
    rw [Matrix.det_fin_two]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hAdet]; ext i; fin_cases i <;> simp [affineHomogMatrix_def, A, Matrix.adjugate_fin_three,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, r] <;> ring

/-- Exact closed-form formula for `abfhTangentLine` on five points `(t k, a * t k ^ 2)` lying on
the parabola `y = a * x ^ 2`. -/
theorem abfhTangentLine_parabola (a : ℝ) (t : Fin 5 → ℝ) :
    abfhTangentLine
        (WithLp.toLp 2 ![t 0, a * t 0 ^ 2]) (WithLp.toLp 2 ![t 1, a * t 1 ^ 2])
        (WithLp.toLp 2 ![t 2, a * t 2 ^ 2]) (WithLp.toLp 2 ![t 3, a * t 3 ^ 2])
        (WithLp.toLp 2 ![t 4, a * t 4 ^ 2]) =
      (a ^ 3 * ((t 1 - t 0) * (t 2 - t 0) * (t 3 - t 0) * (t 4 - t 0) * (t 2 - t 1) *
        (t 3 - t 1) * (t 4 - t 1) * (t 3 - t 2) * (t 4 - t 2) * (t 4 - t 3))) •
        ![2 * a * t 2, -1, -(a * t 2 ^ 2)] := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![a, 0, 0], ![0, 0, 1]]
  have hpt : ∀ x : ℝ, EuclideanGeometry.affineToProj (WithLp.toLp 2 ![x, a * x ^ 2]) =
      G.mulVec (EuclideanGeometry.veronese x 1) := fun x ↦ by
    ext i; fin_cases i <;>
      simp [G, EuclideanGeometry.veronese_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [abfhTangentLine_eq_homog, hpt, hpt, hpt, hpt, hpt, abfhHomogTangentLine_mulVec,
    abfhHomogTangentLine_veronese t (fun _ ↦ 1), mulVec_smul, smul_smul]
  have hGdet : G.det = -a := by
    rw [Matrix.det_fin_three]
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have htan : G.adjugateᵀ.mulVec
      (EuclideanGeometry.veroneseConicMatrix.mulVec (EuclideanGeometry.veronese (t 2) 1)) =
      ![2 * a * t 2, -1, -(a * t 2 ^ 2)] := by
    ext i; fin_cases i <;> simp [G, EuclideanGeometry.veroneseConicMatrix_def,
      EuclideanGeometry.veronese_def, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  rw [hGdet, htan]; congr 1; simp only [mul_one, one_mul]; ring

private lemma norm_cross_le (u v : Fin 3 → ℝ) : ‖u ⨯₃ v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  have hstep : ∀ a b c d : Fin 3, |u a * v b - u c * v d| ≤ 2 * ‖u‖ * ‖v‖ := fun a b c d ↦ by
    have hu : ∀ j, |u j| ≤ ‖u‖ := fun j ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
    have hv : ∀ j, |v j| ≤ ‖v‖ := fun j ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
    calc |u a * v b - u c * v d| ≤ |u a| * |v b| + |u c| * |v d| := by
          simpa [abs_mul] using abs_sub (u a * v b) (u c * v d)
      _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr <;> [exact hu a; exact hv b; exact hu c; exact hv d]
      _ = 2 * ‖u‖ * ‖v‖ := by ring
  fin_cases i <;> [exact hstep 1 2 2 1; exact hstep 2 0 0 2; exact hstep 0 1 1 0]

private lemma norm_cross_step {x x' y y' : Fin 3 → ℝ} {Mx My Dx Dy M' D' S : ℝ}
    (hMx : 0 ≤ Mx) (hDx : 0 ≤ Dx) (hS : 0 ≤ S)
    (hx : ‖x‖ ≤ Mx) (hx' : ‖x'‖ ≤ Mx) (hy : ‖y‖ ≤ My) (hy' : ‖y'‖ ≤ My)
    (hdx : ‖x - x'‖ ≤ Dx * S) (hdy : ‖y - y'‖ ≤ Dy * S)
    (hMe : 2 * Mx * My = M') (hDe : 2 * My * Dx + 2 * Mx * Dy = D') :
    ‖x ⨯₃ y‖ ≤ M' ∧ ‖x' ⨯₃ y'‖ ≤ M' ∧ ‖x ⨯₃ y - x' ⨯₃ y'‖ ≤ D' * S := by
  have heq : x ⨯₃ y - x' ⨯₃ y' = (x - x') ⨯₃ y + x' ⨯₃ (y - y') := by
    rw [map_sub, LinearMap.sub_apply, map_sub]; abel
  refine ⟨(norm_cross_le x y).trans (by have := mul_le_mul hx hy (norm_nonneg _) hMx; linarith),
    (norm_cross_le x' y').trans (by have := mul_le_mul hx' hy' (norm_nonneg _) hMx; linarith), ?_⟩
  have h1 := norm_cross_le (x - x') y; have h2 := norm_cross_le x' (y - y')
  have h3 := mul_le_mul hdx hy (norm_nonneg _) (mul_nonneg hDx hS)
  have h4 := mul_le_mul hx' hdy (norm_nonneg _) hMx
  have htri : ‖x ⨯₃ y - x' ⨯₃ y'‖ ≤ ‖(x - x') ⨯₃ y‖ + ‖x' ⨯₃ (y - y')‖ := heq ▸ norm_add_le _ _
  have hlin : ‖x ⨯₃ y - x' ⨯₃ y'‖ ≤ (2 * My * Dx + 2 * Mx * Dy) * S := by linarith
  rwa [hDe] at hlin

private lemma abfhHomogTangentLine_lipschitz {B S : ℝ} (hB : 0 ≤ B) (hS : 0 ≤ S)
    (u₀ u₁ u₂ u₃ u₄ v₀ v₁ v₂ v₃ v₄ : Fin 3 → ℝ)
    (hu₀ : ‖u₀‖ ≤ B) (hu₁ : ‖u₁‖ ≤ B) (hu₂ : ‖u₂‖ ≤ B) (hu₃ : ‖u₃‖ ≤ B) (hu₄ : ‖u₄‖ ≤ B)
    (hv₀ : ‖v₀‖ ≤ B) (hv₁ : ‖v₁‖ ≤ B) (hv₂ : ‖v₂‖ ≤ B) (hv₃ : ‖v₃‖ ≤ B) (hv₄ : ‖v₄‖ ≤ B)
    (hd₀ : ‖u₀ - v₀‖ ≤ 1 * S) (hd₁ : ‖u₁ - v₁‖ ≤ 1 * S) (hd₂ : ‖u₂ - v₂‖ ≤ 1 * S)
    (hd₃ : ‖u₃ - v₃‖ ≤ 1 * S) (hd₄ : ‖u₄ - v₄‖ ≤ 1 * S) :
    ‖abfhHomogTangentLine u₀ u₁ u₂ u₃ u₄ - abfhHomogTangentLine v₀ v₁ v₂ v₃ v₄‖ ≤
      (11264 * B ^ 10) * S := by
  have bp := fun {x x' y y'} hx hx' hy hy' hdx hdy ↦
    norm_cross_step (x := x) (x' := x') (y := y) (y' := y') (My := B) (Dy := 1) hB zero_le_one hS
      hx hx' hy hy' hdx hdy (M' := 2 * B ^ 2) (D' := 4 * B) (by ring) (by ring)
  have p01 := bp hu₀ hv₀ hu₁ hv₁ hd₀ hd₁; have p23 := bp hu₂ hv₂ hu₃ hv₃ hd₂ hd₃
  have p12 := bp hu₁ hv₁ hu₂ hv₂ hd₁ hd₂; have p34 := bp hu₃ hv₃ hu₄ hv₄ hd₃ hd₄
  have p04 := bp hu₀ hv₀ hu₄ hv₄ hd₀ hd₄
  have q0 := norm_cross_step (by positivity) (by positivity) hS p01.1 p01.2.1 p23.1 p23.2.1
    p01.2.2 p23.2.2 (M' := 8 * B ^ 4) (D' := 32 * B ^ 3) (by ring) (by ring)
  have q1 := norm_cross_step (by positivity) (by positivity) hS p12.1 p12.2.1 p34.1 p34.2.1
    p12.2.2 p34.2.2 (M' := 8 * B ^ 4) (D' := 32 * B ^ 3) (by ring) (by ring)
  have q2 := norm_cross_step (by positivity) (by positivity) hS q0.1 q0.2.1 q1.1 q1.2.1
    q0.2.2 q1.2.2 (M' := 128 * B ^ 8) (D' := 1024 * B ^ 7) (by ring) (by ring)
  have q3 := norm_cross_step (by positivity) (by positivity) hS p04.1 p04.2.1 q2.1 q2.2.1
    p04.2.2 q2.2.2 (M' := 512 * B ^ 10) (D' := 5120 * B ^ 9) (by ring) (by ring)
  have q4 := norm_cross_step (by positivity) (by positivity) hS q3.1 q3.2.1 hu₂ hv₂
    q3.2.2 hd₂ (M' := 1024 * B ^ 11) (D' := 11264 * B ^ 10) (by ring) (by ring)
  rw [abfhHomogTangentLine_def, abfhHomogTangentLine_def]; exact q4.2.2

/-- Uniform Lipschitz bound for `abfhTangentLine` on bounded 5-point configurations in `ℝ²`. -/
theorem abfhTangentLine_lipschitz_on_ball {B : ℝ} (hB : 1 ≤ B) :
    ∃ L ≥ 0, ∀ (U V : Fin 5 → EuclideanSpace ℝ (Fin 2)),
      (∀ k, ‖U k‖ ≤ B) → (∀ k, ‖V k‖ ≤ B) →
      ‖abfhTangentLine (U 0) (U 1) (U 2) (U 3) (U 4) -
        abfhTangentLine (V 0) (V 1) (V 2) (V 3) (V 4)‖ ≤ L * ∑ k : Fin 5, ‖U k - V k‖ := by
  have hB0 : 0 ≤ B := by linarith
  refine ⟨11264 * B ^ 10, by positivity, fun U V hU hV ↦ ?_⟩
  have hS : 0 ≤ ∑ k : Fin 5, ‖U k - V k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hp : ∀ {p : EuclideanSpace ℝ (Fin 2)}, ‖p‖ ≤ B → ‖EuclideanGeometry.affineToProj p‖ ≤ B :=
    fun {p} hp ↦ (pi_norm_le_iff_of_nonneg hB0).mpr fun i ↦ by
      fin_cases i
      · simpa [EuclideanGeometry.affineToProj_def] using (PiLp.norm_apply_le p 0).trans hp
      · simpa [EuclideanGeometry.affineToProj_def] using (PiLp.norm_apply_le p 1).trans hp
      · simpa [EuclideanGeometry.affineToProj_def] using hB
  have hd : ∀ k, ‖EuclideanGeometry.affineToProj (U k) - EuclideanGeometry.affineToProj (V k)‖ ≤
      1 * ∑ j : Fin 5, ‖U j - V j‖ := fun k ↦ by
    rw [one_mul]; refine ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_).trans
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (U j - V j)) (Finset.mem_univ k))
    fin_cases i
    · simpa [EuclideanGeometry.affineToProj_def] using PiLp.norm_apply_le (U k - V k) 0
    · simpa [EuclideanGeometry.affineToProj_def] using PiLp.norm_apply_le (U k - V k) 1
    · simp [EuclideanGeometry.affineToProj_def]
  rw [abfhTangentLine_eq_homog, abfhTangentLine_eq_homog]
  exact abfhHomogTangentLine_lipschitz hB0 hS _ _ _ _ _ _ _ _ _ _ (hp (hU 0)) (hp (hU 1))
    (hp (hU 2)) (hp (hU 3)) (hp (hU 4)) (hp (hV 0)) (hp (hV 1)) (hp (hV 2)) (hp (hV 3)) (hp (hV 4))
    (hd 0) (hd 1) (hd 2) (hd 3) (hd 4)

/-- Unit direction vector of a homogeneous planar line `l : Fin 3 → ℝ` (normal `(l 0, l 1)`,
tangent direction `(-l 1, l 0)`), normalized and sign-aligned with reference vector `u_ref` so
that `0 ≤ ⟪u_ref, projLineUnitTangent u_ref l⟫_ℝ`. -/
noncomputable def projLineUnitTangent (u_ref : EuclideanSpace ℝ (Fin 2)) (l : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-l 1, l 0]
  let u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  if 0 ≤ ⟪u_ref, u⟫_ℝ then u else -u
/-- Definitional unfolding of `projLineUnitTangent`. -/
theorem projLineUnitTangent_def (u_ref : EuclideanSpace ℝ (Fin 2)) (l : Fin 3 → ℝ) :
    projLineUnitTangent u_ref l =
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-l 1, l 0]
      let u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
      if 0 ≤ ⟪u_ref, u⟫_ℝ then u else -u := by rfl

/-- `projLineUnitTangent u_ref l` is always nonnegatively aligned with `u_ref`. -/
theorem inner_projLineUnitTangent_nonneg (u_ref : EuclideanSpace ℝ (Fin 2)) (l : Fin 3 → ℝ) :
    0 ≤ ⟪u_ref, projLineUnitTangent u_ref l⟫_ℝ := by
  rw [projLineUnitTangent_def]; dsimp only
  split_ifs with h
  · exact h
  · rw [inner_neg_right]; linarith

/-- When `l 0 ≠ 0 ∨ l 1 ≠ 0`, `projLineUnitTangent u_ref l` has unit norm. -/
theorem norm_projLineUnitTangent (u_ref : EuclideanSpace ℝ (Fin 2)) {l : Fin 3 → ℝ}
    (hl : l 0 ≠ 0 ∨ l 1 ≠ 0) : ‖projLineUnitTangent u_ref l‖ = 1 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-l 1, l 0]
  have hv : v ≠ 0 := fun h0 ↦ hl.elim
    (fun h ↦ h (by simpa [v] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h0))
    (fun h ↦ h (neg_eq_zero.mp (by simpa [v] using congrArg (fun p : _ ↦ p 0) h0)))
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  rw [projLineUnitTangent_def]; dsimp only; split_ifs <;> simp [v, hu]

private lemma affineHomogMatrix_planarRot_inv_transpose_mulVec (θ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) (l : Fin 3 → ℝ) :
    let G := affineHomogMatrix (planarRotMatrix θ) w
    (G⁻¹ᵀ.mulVec l) 0 = Real.cos θ * l 0 - Real.sin θ * l 1 ∧
      (G⁻¹ᵀ.mulVec l) 1 = Real.sin θ * l 0 + Real.cos θ * l 1 := by
  intro G; have hcs := Real.cos_sq_add_sin_sq θ
  have hw0 : Real.cos θ ^ 2 * w.ofLp 0 + Real.sin θ ^ 2 * w.ofLp 0 = w.ofLp 0 := by
    linear_combination w.ofLp 0 * hcs
  have hw1 : Real.cos θ ^ 2 * w.ofLp 1 + Real.sin θ ^ 2 * w.ofLp 1 = w.ofLp 1 := by
    linear_combination w.ofLp 1 * hcs
  let Ginv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![![Real.cos θ, Real.sin θ, -(Real.cos θ * w 0 + Real.sin θ * w 1)],
      ![-Real.sin θ, Real.cos θ, Real.sin θ * w 0 - Real.cos θ * w 1], ![0, 0, 1]]
  have hmul : G * Ginv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, Ginv, affineHomogMatrix_def,
      planarRotMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  rw [Matrix.inv_eq_right_inv hmul]
  exact ⟨by simp [Ginv, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg],
    by simp [Ginv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩

/-- Direct $SE(2)$ equivariance of `projLineUnitTangent` under the dual line action of
`affineHomogMatrix (planarRotMatrix θ) w`. -/
theorem projLineUnitTangent_planarRot (θ : ℝ) (w u_ref : EuclideanSpace ℝ (Fin 2))
    (l : Fin 3 → ℝ) :
    let G := affineHomogMatrix (planarRotMatrix θ) w
    projLineUnitTangent (EuclideanGeometry.planarRot θ u_ref) (G⁻¹ᵀ.mulVec l) =
      EuclideanGeometry.planarRot θ (projLineUnitTangent u_ref l) := by
  intro G; obtain ⟨h0, h1⟩ := affineHomogMatrix_planarRot_inv_transpose_mulVec θ w l
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-l 1, l 0]
  let v' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(G⁻¹ᵀ.mulVec l) 1, (G⁻¹ᵀ.mulVec l) 0]
  have hv' : v' = EuclideanGeometry.planarRot θ v := by
    ext i; fin_cases i
    · change -(G⁻¹ᵀ.mulVec l) 1 = (EuclideanGeometry.planarRot θ v) 0
      rw [h1, EuclideanGeometry.planarRot_apply_zero]
      change -(Real.sin θ * l 0 + Real.cos θ * l 1) = Real.cos θ * (-l 1) - Real.sin θ * l 0; ring
    · change (G⁻¹ᵀ.mulVec l) 0 = (EuclideanGeometry.planarRot θ v) 1
      rw [h0, EuclideanGeometry.planarRot_apply_one]
      change Real.cos θ * l 0 - Real.sin θ * l 1 = Real.sin θ * (-l 1) + Real.cos θ * l 0; ring
  have hu' : ‖v'‖⁻¹ • v' = EuclideanGeometry.planarRot θ (‖v‖⁻¹ • v) := by
    rw [hv', LinearIsometryEquiv.norm_map, map_smul]
  rw [projLineUnitTangent_def, projLineUnitTangent_def]
  change (if 0 ≤ ⟪EuclideanGeometry.planarRot θ u_ref, ‖v'‖⁻¹ • v'⟫_ℝ then ‖v'‖⁻¹ • v'
      else -(‖v'‖⁻¹ • v')) =
    EuclideanGeometry.planarRot θ (if 0 ≤ ⟪u_ref, ‖v‖⁻¹ • v⟫_ℝ then ‖v‖⁻¹ • v else -(‖v‖⁻¹ • v))
  rw [hu', LinearIsometryEquiv.inner_map_map]; split_ifs <;> simp

private lemma norm_le_abs_add_abs (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ≤ |p 0| + |p 1| := by
  have hsq : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two]
    nlinarith [sq_abs (p 0), sq_abs (p 1), abs_nonneg (p 0), abs_nonneg (p 1)]
  nlinarith [norm_nonneg p, abs_nonneg (p 0), abs_nonneg (p 1)]

private lemma prod_ten_ge {a : ℝ} (ha : 0 ≤ a) {t : Fin 5 → ℝ}
    (ht : ∀ i j : Fin 5, i < j → a ≤ t j - t i) :
    a ^ 10 ≤ (t 1 - t 0) * (t 2 - t 0) * (t 3 - t 0) * (t 4 - t 0) * (t 2 - t 1) *
      (t 3 - t 1) * (t 4 - t 1) * (t 3 - t 2) * (t 4 - t 2) * (t 4 - t 3) := by
  have hm : ∀ {p q r s : ℝ}, 0 ≤ p → 0 ≤ r → p ≤ q → r ≤ s → p * r ≤ q * s :=
    fun hp hr hpq hrs ↦ mul_le_mul hpq hrs hr (le_trans hp hpq)
  have p2 := hm ha ha (ht 0 1 (by decide)) (ht 0 2 (by decide))
  have p4 := hm (by positivity) ha (hm (by positivity) ha p2 (ht 0 3 (by decide)))
    (ht 0 4 (by decide))
  have p6 := hm (by positivity) ha (hm (by positivity) ha p4 (ht 1 2 (by decide)))
    (ht 1 3 (by decide))
  have p8 := hm (by positivity) ha (hm (by positivity) ha p6 (ht 1 4 (by decide)))
    (ht 2 3 (by decide))
  convert hm (by positivity) ha (hm (by positivity) ha p8 (ht 2 4 (by decide)))
    (ht 3 4 (by decide)) using 1; ring

private lemma abfh_frenet_ratio_isBigO_pow_four
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ C_max c_min : ℝ}
    (hγ : ContDiffAt ℝ 5 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) (hc_min : 0 < c_min)
    {s : ℝ → Fin 5 → ℝ}
    (hs_mid : ∀ᶠ h in 𝓝[>] 0, s h 2 = s₀)
    (hs_max : ∀ᶠ h in 𝓝[>] 0, ∀ k : Fin 5, |s h k - s₀| ≤ C_max * h)
    (hs_sep : ∀ᶠ h in 𝓝[>] 0, ∀ i j : Fin 5, i < j → c_min * h ≤ s h j - s h i) :
    let r_loc : ℝ → Fin 3 → ℝ := fun h ↦
      abfhTangentLine (frenetLocalCurve γ s₀ (s h 0 - s₀)) (frenetLocalCurve γ s₀ (s h 1 - s₀))
        (frenetLocalCurve γ s₀ (s h 2 - s₀)) (frenetLocalCurve γ s₀ (s h 3 - s₀))
        (frenetLocalCurve γ s₀ (s h 4 - s₀))
    (∀ᶠ h in 𝓝[>] 0, r_loc h 1 ≠ 0) ∧
      ((fun h ↦ r_loc h 0 / r_loc h 1) =O[𝓝[>] 0] fun h ↦ h ^ 4) := by
  intro r_loc; set α := EuclideanGeometry.planarSignedCurvature γ s₀
  set x₁ := ‖deriv γ s₀‖; have hx1_pos : 0 < x₁ := norm_pos_iff.mpr hγ'
  set C₀ := max C_max 1; have hC_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C₅, hC₅_ev⟩ :=
    (frenetLocalCurve_sub_frenetOsculatingCurve_isBigO_pow_five hγ hγ' hκ).bound
  obtain ⟨Cx, hCx_ev⟩ :=
    (frenetLocalCurve_coord0_sub_linear_isBigO_sq (hγ.of_le (by norm_num)) hγ').bound
  obtain ⟨Cy, hCy_ev⟩ :=
    (frenetLocalCurve_coord1_sub_quad_isBigO_cube (hγ.of_le (by norm_num)) hγ').bound
  obtain ⟨δ_osc, hδ_osc, _, hinj_osc, hOn_osc⟩ := exists_Ioo_injOn_frenetOsculatingCurve hγ'
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp (show ∀ᶠ σ in 𝓝 (0 : ℝ),
      ‖frenetLocalCurve γ s₀ σ - frenetOsculatingCurve γ s₀ σ‖ ≤ |C₅| * |σ| ^ 5 ∧
      |frenetLocalCurve γ s₀ σ 0 - x₁ * σ| ≤ |Cx| * |σ| ^ 2 ∧
      |frenetLocalCurve γ s₀ σ 1 - (α / 2) * (x₁ * σ) ^ 2| ≤ |Cy| * |σ| ^ 3 ∧
      σ ∈ Set.Ioo (-δ_osc) δ_osc by
    filter_upwards [hC₅_ev, hCx_ev, hCy_ev, Ioo_mem_nhds (neg_lt_zero.mpr hδ_osc) hδ_osc]
      with σ h1 h2 h3 h4
    exact ⟨(by simpa [Real.norm_eq_abs, abs_pow] using h1 : _ ≤ C₅ * |σ| ^ 5).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)),
      (by simpa [Real.norm_eq_abs, abs_pow] using h2 : _ ≤ Cx * |σ| ^ 2).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)),
      (by simpa [Real.norm_eq_abs, abs_pow] using h3 : _ ≤ Cy * |σ| ^ 3).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)), h4⟩)
  let B : ℝ := max 1 (x₁ * C₀ + |α / 2| * (x₁ * C₀) ^ 2 + |Cx| * C₀ ^ 2 + |Cy| * C₀ ^ 3 +
    2 * |C₅| * C₀ ^ 5 + 1)
  obtain ⟨L, hL0, hLip⟩ := abfhTangentLine_lipschitz_on_ball (le_max_left 1 _ : 1 ≤ B)
  let c_par : ℝ := |α / 2| ^ 3 * (x₁ * c_min) ^ 10
  have hc_par_pos : 0 < c_par := mul_pos (pow_pos (abs_pos.mpr (div_ne_zero hκ two_ne_zero)) 3)
    (pow_pos (mul_pos hx1_pos hc_min) 10)
  let K_par : ℝ := 5 * L * (|Cx| * C₀ ^ 2 + |Cy| * C₀ ^ 3)
  let h_max : ℝ := min 1 (min (δ / C₀) (c_par / (2 * (K_par + 1))))
  have hh_max_pos : 0 < h_max :=
    lt_min zero_lt_one (lt_min (div_pos hδ_pos hC_pos) (div_pos hc_par_pos (by positivity)))
  have hbound_all : ∀ᶠ h in 𝓝[>] (0 : ℝ), c_par / 2 ≤ |r_loc h 1 / h ^ 10| ∧
      |r_loc h 0 / h ^ 11| ≤ (5 * L * (2 * |C₅| * C₀ ^ 5)) * h ^ 3 ∧ 0 < h := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hh_max_pos, hs_mid, hs_max, hs_sep]
      with h hpos hlt hmid hmax₀ hsep
    have hpos' : 0 < h := hpos
    have hmax : ∀ k : Fin 5, |s h k - s₀| ≤ C₀ * h := fun k ↦
      (hmax₀ k).trans (mul_le_mul_of_nonneg_right (le_max_left C_max 1) hpos'.le)
    have hh1 : h ≤ 1 := (lt_of_lt_of_le hlt.2 (min_le_left _ _)).le
    have hhδ : h < δ / C₀ := lt_of_lt_of_le hlt.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hhpar : h < c_par / (2 * (K_par + 1)) :=
      lt_of_lt_of_le hlt.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hmem : ∀ k : Fin 5, s h k - s₀ ∈ Metric.ball (0 : ℝ) δ := fun k ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (hmax k).trans_lt ((mul_lt_mul_of_pos_left hhδ hC_pos).trans_eq
        (mul_div_cancel₀ _ hC_pos.ne'))
    let Z_loc := fun k : Fin 5 ↦ parabolicScale h⁻¹ (frenetLocalCurve γ s₀ (s h k - s₀))
    let Z_osc := fun k : Fin 5 ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s h k - s₀))
    let t : Fin 5 → ℝ := fun k ↦ x₁ * ((s h k - s₀) / h)
    let Z_par : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![t k, (α / 2) * t k ^ 2]
    let R_loc := abfhTangentLine (Z_loc 0) (Z_loc 1) (Z_loc 2) (Z_loc 3) (Z_loc 4)
    let R_osc := abfhTangentLine (Z_osc 0) (Z_osc 1) (Z_osc 2) (Z_osc 3) (Z_osc 4)
    let R_par := abfhTangentLine (Z_par 0) (Z_par 1) (Z_par 2) (Z_par 3) (Z_par 4)
    have hZ_loc_par : ∀ k : Fin 5, ‖Z_loc k - Z_par k‖ ≤ (|Cx| * C₀ ^ 2 + |Cy| * C₀ ^ 3) * h :=
      fun k ↦ by
        have hb := hδ_ball (s h k - s₀) (hmem k)
        have hc0 : |(Z_loc k - Z_par k) 0| ≤ |Cx| * C₀ ^ 2 * h := by
          rw [show (Z_loc k - Z_par k) 0 = (frenetLocalCurve γ s₀ (s h k - s₀) 0 -
              x₁ * (s h k - s₀)) / h by
            change h⁻¹ * frenetLocalCurve γ s₀ (s h k - s₀) 0 - t k = _
            dsimp only [t]; field_simp [hpos'.ne'], abs_div, abs_of_pos hpos', div_le_iff₀ hpos']
          exact hb.2.1.trans ((by gcongr; exact hmax k : |Cx| * |s h k - s₀| ^ 2 ≤
            |Cx| * (C₀ * h) ^ 2).trans_eq (by ring))
        have hc1 : |(Z_loc k - Z_par k) 1| ≤ |Cy| * C₀ ^ 3 * h := by
          rw [show (Z_loc k - Z_par k) 1 = (frenetLocalCurve γ s₀ (s h k - s₀) 1 -
              (α / 2) * (x₁ * (s h k - s₀)) ^ 2) / h ^ 2 by
            change (h⁻¹) ^ 2 * frenetLocalCurve γ s₀ (s h k - s₀) 1 - (α / 2) * t k ^ 2 = _
            dsimp only [t]; field_simp [hpos'.ne'],
            abs_div, abs_of_pos (sq_pos_of_pos hpos'), div_le_iff₀ (sq_pos_of_pos hpos')]
          exact hb.2.2.1.trans ((by gcongr; exact hmax k : |Cy| * |s h k - s₀| ^ 3 ≤
            |Cy| * (C₀ * h) ^ 3).trans_eq (by ring))
        exact (norm_le_abs_add_abs _).trans (by linarith)
    have hZ_loc_osc : ∀ k : Fin 5, ‖Z_loc k - Z_osc k‖ ≤ (2 * |C₅| * C₀ ^ 5) * h ^ 3 := fun k ↦ by
      have hb := ((hδ_ball (s h k - s₀) (hmem k)).1).trans
        (by gcongr; exact hmax k : |C₅| * |s h k - s₀| ^ 5 ≤ |C₅| * (C₀ * h) ^ 5)
      have hcoord : ∀ j : Fin 2, |frenetLocalCurve γ s₀ (s h k - s₀) j -
          frenetOsculatingCurve γ s₀ (s h k - s₀) j| ≤ |C₅| * (C₀ * h) ^ 5 := fun j ↦ by
        have ha := PiLp.norm_apply_le
          (frenetLocalCurve γ s₀ (s h k - s₀) - frenetOsculatingCurve γ s₀ (s h k - s₀)) j
        rw [PiLp.sub_apply, Real.norm_eq_abs] at ha; exact ha.trans hb
      have hc0 : |(Z_loc k - Z_osc k) 0| ≤ |C₅| * C₀ ^ 5 * h ^ 3 := by
        rw [show (Z_loc k - Z_osc k) 0 = (frenetLocalCurve γ s₀ (s h k - s₀) 0 -
            frenetOsculatingCurve γ s₀ (s h k - s₀) 0) / h by
          change h⁻¹ * frenetLocalCurve γ s₀ (s h k - s₀) 0 -
            h⁻¹ * frenetOsculatingCurve γ s₀ (s h k - s₀) 0 = _; field_simp [hpos'.ne'],
          abs_div, abs_of_pos hpos', div_le_iff₀ hpos']
        have hh43 : h ^ 4 ≤ h ^ 3 := by nlinarith [pow_nonneg hpos'.le 3]
        exact (hcoord 0).trans ((le_of_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh43 (by positivity)) hpos'.le))
      have hc1 : |(Z_loc k - Z_osc k) 1| ≤ |C₅| * C₀ ^ 5 * h ^ 3 := by
        rw [show (Z_loc k - Z_osc k) 1 = (frenetLocalCurve γ s₀ (s h k - s₀) 1 -
            frenetOsculatingCurve γ s₀ (s h k - s₀) 1) / h ^ 2 by
          change (h⁻¹) ^ 2 * frenetLocalCurve γ s₀ (s h k - s₀) 1 -
            (h⁻¹) ^ 2 * frenetOsculatingCurve γ s₀ (s h k - s₀) 1 = _; field_simp [hpos'.ne'],
          abs_div, abs_of_pos (sq_pos_of_pos hpos'), div_le_iff₀ (sq_pos_of_pos hpos')]
        exact (hcoord 1).trans_eq (by ring)
      exact (norm_le_abs_add_abs _).trans (by linarith)
    have hZ_par_B : ∀ k : Fin 5, ‖Z_par k‖ ≤ x₁ * C₀ + |α / 2| * (x₁ * C₀) ^ 2 := fun k ↦ by
      have ht : |t k| ≤ x₁ * C₀ := by
        rw [show t k = x₁ * ((s h k - s₀) / h) from rfl, abs_mul, abs_of_pos hx1_pos, abs_div,
          abs_of_pos hpos', mul_div_assoc', div_le_iff₀ hpos']
        linarith [mul_le_mul_of_nonneg_left (hmax k) hx1_pos.le]
      have ht1 : |(Z_par k) 1| ≤ |α / 2| * (x₁ * C₀) ^ 2 := by
        change |(α / 2) * t k ^ 2| ≤ _; rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 2) (abs_nonneg _)
      exact (norm_le_abs_add_abs (Z_par k)).trans (add_le_add ht ht1)
    have hZ_loc_B : ∀ k : Fin 5,
        ‖Z_loc k‖ ≤ x₁ * C₀ + |α / 2| * (x₁ * C₀) ^ 2 + |Cx| * C₀ ^ 2 + |Cy| * C₀ ^ 3 := fun k ↦ by
      have h1 : ‖Z_loc k‖ ≤ ‖Z_par k‖ + ‖Z_loc k - Z_par k‖ := by
        simpa [add_comm] using norm_le_norm_add_norm_sub' (Z_loc k) (Z_par k)
      have h3 := mul_le_of_le_one_right (by positivity : 0 ≤ |Cx| * C₀ ^ 2 + |Cy| * C₀ ^ 3) hh1
      linarith [hZ_par_B k, hZ_loc_par k]
    have hZ_par_le : ∀ k, ‖Z_par k‖ ≤ B := fun k ↦ (by
      have : 0 ≤ |Cx| * C₀ ^ 2 + |Cy| * C₀ ^ 3 + 2 * |C₅| * C₀ ^ 5 + 1 := by positivity
      linarith [hZ_par_B k] : ‖Z_par k‖ ≤ _).trans (le_max_right _ _)
    have hZ_loc_le : ∀ k, ‖Z_loc k‖ ≤ B := fun k ↦ (by
      have : 0 ≤ 2 * |C₅| * C₀ ^ 5 + 1 := by positivity
      linarith [hZ_loc_B k] : ‖Z_loc k‖ ≤ _).trans (le_max_right _ _)
    have hZ_osc_le : ∀ k, ‖Z_osc k‖ ≤ B := fun k ↦ by
      have h1 : ‖Z_osc k‖ ≤ ‖Z_loc k‖ + ‖Z_loc k - Z_osc k‖ := by
        rw [norm_sub_rev]; simpa [add_comm] using norm_le_norm_add_norm_sub' (Z_osc k) (Z_loc k)
      have h3 := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * |C₅| * C₀ ^ 5)
        (pow_le_one₀ (n := 3) hpos'.le hh1)
      exact (by linarith [hZ_loc_B k, hZ_loc_osc k] : ‖Z_osc k‖ ≤ _).trans (le_max_right _ _)
    have hR_osc_0 : R_osc 0 = 0 := by
      have hinj_σ : Function.Injective (fun k : Fin 5 ↦ s h k - s₀) := fun i j hij ↦ by
        rcases lt_trichotomy i j with hlt' | rfl | hgt'
        · exfalso; linarith [hsep i j hlt', mul_pos hc_min hpos']
        · rfl
        · exfalso; linarith [hsep j i hgt', mul_pos hc_min hpos']
      obtain ⟨c, _, hcEq⟩ := abfhTangentLine_eq_smul_mulVec_of_isOnConic
        (frenetOsculatingMatrix_isSymm γ s₀) (frenetOsculatingMatrix_det_ne_zero hκ)
        (fun i j hij ↦ hinj_σ (hinj_osc (hδ_ball _ (hmem i)).2.2.2 (hδ_ball _ (hmem j)).2.2.2 hij))
        (fun k ↦ hOn_osc _ (hδ_ball _ (hmem k)).2.2.2)
      have hsc' : abfhTangentLine (frenetOsculatingCurve γ s₀ (s h 0 - s₀))
          (frenetOsculatingCurve γ s₀ (s h 1 - s₀)) (frenetOsculatingCurve γ s₀ (s h 2 - s₀))
          (frenetOsculatingCurve γ s₀ (s h 3 - s₀)) (frenetOsculatingCurve γ s₀ (s h 4 - s₀)) =
          h ^ 10 • ![h * R_osc 0, R_osc 1, h ^ 2 * R_osc 2] := by
        simpa only [Z_osc, parabolicScale_inv_cancel hpos'.ne'] using
          abfhTangentLine_parabolicScale h (Z_osc 0) (Z_osc 1) (Z_osc 2) (Z_osc 3) (Z_osc 4)
      have hfn : h ^ 10 • ![h * R_osc 0, R_osc 1, h ^ 2 * R_osc 2] = c • ![0, 1, 0] := by
        rw [← hsc', hcEq, hmid, sub_self, frenetOsculatingCurve_zero,
          frenetOsculatingMatrix_mulVec_zero]
      have h0 : h ^ 10 * (h * R_osc 0) = 0 := by simpa using congrFun hfn 0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (pow_ne_zero 10 hpos'.ne'))).resolve_left hpos'.ne'
    have hR_par_1 : c_par ≤ |R_par 1| := by
      have h1 : R_par 1 = -((α / 2) ^ 3 * ((t 1 - t 0) * (t 2 - t 0) * (t 3 - t 0) * (t 4 - t 0) *
          (t 2 - t 1) * (t 3 - t 1) * (t 4 - t 1) * (t 3 - t 2) * (t 4 - t 2) * (t 4 - t 3))) := by
        simpa [R_par, Z_par] using congrFun (abfhTangentLine_parabola (α / 2) t) 1
      have hprod_ge := prod_ten_ge (by positivity : 0 ≤ x₁ * c_min) fun i j hij ↦ by
        rw [show t j - t i = x₁ * ((s h j - s h i) / h) by dsimp only [t]; ring]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos').mpr (by linarith [hsep i j hij]))
          hx1_pos.le
      rw [h1, abs_neg, abs_mul, abs_pow, abs_of_nonneg (le_trans (by positivity) hprod_ge)]
      exact mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    have hsc_loc : r_loc h = h ^ 10 • ![h * R_loc 0, R_loc 1, h ^ 2 * R_loc 2] := by
      simpa only [Z_loc, parabolicScale_inv_cancel hpos'.ne'] using
        abfhTangentLine_parabolicScale h (Z_loc 0) (Z_loc 1) (Z_loc 2) (Z_loc 3) (Z_loc 4)
    have hr0_eq : r_loc h 0 / h ^ 11 = R_loc 0 := by
      rw [hsc_loc]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      field_simp [hpos'.ne']
    have hr1_eq : r_loc h 1 / h ^ 10 = R_loc 1 := by
      rw [hsc_loc]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero]; field_simp [hpos'.ne']
    have hR_loc_osc : |R_loc 0| ≤ (5 * L * (2 * |C₅| * C₀ ^ 5)) * h ^ 3 := by
      have hcoord : |R_loc 0| ≤ ‖R_loc - R_osc‖ := by
        simpa [hR_osc_0, Real.norm_eq_abs] using norm_le_pi_norm (R_loc - R_osc) 0
      have hsum := (Finset.sum_le_sum fun k _ ↦ hZ_loc_osc k).trans_eq (by simp :
        ∑ _ : Fin 5, (2 * |C₅| * C₀ ^ 5) * h ^ 3 = 5 * ((2 * |C₅| * C₀ ^ 5) * h ^ 3))
      exact hcoord.trans ((hLip Z_loc Z_osc hZ_loc_le hZ_osc_le).trans (by nlinarith))
    have hR_loc_par : |R_loc 1 - R_par 1| ≤ K_par * h := by
      have hcoord : |R_loc 1 - R_par 1| ≤ ‖R_loc - R_par‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (R_loc - R_par) 1
      have hsum := (Finset.sum_le_sum fun k _ ↦ hZ_loc_par k).trans_eq (by simp : ∑ _ : Fin 5,
        (|Cx| * C₀ ^ 2 + |Cy| * C₀ ^ 3) * h = 5 * ((|Cx| * C₀ ^ 2 + |Cy| * C₀ ^ 3) * h))
      exact hcoord.trans ((hLip Z_loc Z_par hZ_loc_le hZ_par_le).trans
        (by dsimp only [K_par]; nlinarith))
    have hR1_ge : c_par / 2 ≤ |R_loc 1| := by
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K_par + 1))).mp hhpar
      have htri : |R_par 1| - |R_loc 1| ≤ |R_loc 1 - R_par 1| :=
        abs_sub_comm (R_par 1) (R_loc 1) ▸ abs_sub_abs_le_abs_sub _ _
      linarith
    exact ⟨hr1_eq.symm ▸ hR1_ge, hr0_eq.symm ▸ hR_loc_osc, hpos'⟩
  refine ⟨hbound_all.mono fun h ⟨h1, _, _⟩ h0 ↦ by rw [h0, zero_div, abs_zero] at h1; linarith,
    IsBigO.of_bound ((5 * L * (2 * |C₅| * C₀ ^ 5)) / (c_par / 2))
      (hbound_all.mono fun h ⟨h1, h0, hpos⟩ ↦ ?_)⟩
  have hr1_ne : r_loc h 1 ≠ 0 := fun hz ↦ by rw [hz, zero_div, abs_zero] at h1; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show r_loc h 0 / r_loc h 1 =
      h * ((r_loc h 0 / h ^ 11) / (r_loc h 1 / h ^ 10)) by field_simp [hpos.ne', hr1_ne],
    abs_mul, abs_div, abs_of_pos hpos, abs_of_pos (pow_pos hpos 4)]
  calc h * (|r_loc h 0 / h ^ 11| / |r_loc h 1 / h ^ 10|)
      ≤ h * (((5 * L * (2 * |C₅| * C₀ ^ 5)) * h ^ 3) / (c_par / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h0 (half_pos hc_par_pos) h1) hpos.le
    _ = (5 * L * (2 * |C₅| * C₀ ^ 5)) / (c_par / 2) * h ^ 4 := by ring

/-- **Section 4 Eq. `(4.1)` (`\eqref{O4}`) — normal/tangential decomposition**: for a regular `C⁵`
planar curve `γ` at `s₀` with `planarSignedCurvature γ s₀ ≠ 0` and a quasi-uniform 5-point sample
centered at `s h 2 = s₀`, the unit tangent vector `τ h` of the ABFH tangent line satisfies
`⟪τ h, n₀⟫_ℝ = O(h ^ 4)` and `τ h - t₀ - ⟪τ h, n₀⟫_ℝ • n₀ = O(h ^ 8)` as `h → 0⁺`. -/
theorem abfh_unitTangent_normal_expansion_isBigO
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ C_max c_min : ℝ}
    (hγ : ContDiffAt ℝ 5 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) (hc_min : 0 < c_min)
    {s : ℝ → Fin 5 → ℝ}
    (hs_mid : ∀ᶠ h in 𝓝[>] 0, s h 2 = s₀)
    (hs_max : ∀ᶠ h in 𝓝[>] 0, ∀ k : Fin 5, |s h k - s₀| ≤ C_max * h)
    (hs_sep : ∀ᶠ h in 𝓝[>] 0, ∀ i j : Fin 5, i < j → c_min * h ≤ s h j - s h i) :
    let r : ℝ → Fin 3 → ℝ := fun h ↦
      abfhTangentLine (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3)) (γ (s h 4))
    let t₀ := EuclideanGeometry.planarUnitTangent γ s₀
    let n₀ := EuclideanGeometry.planarUnitNormal γ s₀
    let τ : ℝ → EuclideanSpace ℝ (Fin 2) := fun h ↦ projLineUnitTangent t₀ (r h)
    ((fun h ↦ ⟪τ h, n₀⟫_ℝ) =O[𝓝[>] 0] fun h ↦ h ^ 4) ∧
      ((fun h ↦ τ h - t₀ - ⟪τ h, n₀⟫_ℝ • n₀) =O[𝓝[>] 0] fun h ↦ h ^ 8) := by
  intro r t₀ n₀ τ
  obtain ⟨hr1_ne, hratio⟩ :=
    abfh_frenet_ratio_isBigO_pow_four hγ hγ' hκ hc_min hs_mid hs_max hs_sep
  let r_loc : ℝ → Fin 3 → ℝ := fun h ↦
    abfhTangentLine (frenetLocalCurve γ s₀ (s h 0 - s₀)) (frenetLocalCurve γ s₀ (s h 1 - s₀))
      (frenetLocalCurve γ s₀ (s h 2 - s₀)) (frenetLocalCurve γ s₀ (s h 3 - s₀))
      (frenetLocalCurve γ s₀ (s h 4 - s₀))
  let θ := frenetFrameAngle γ s₀
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let τ_loc : ℝ → EuclideanSpace ℝ (Fin 2) := fun h ↦ projLineUnitTangent e₀ (r_loc h)
  have ht₀ : EuclideanGeometry.planarRot θ e₀ = t₀ := planarRot_frenetFrameAngle_stdBasis_zero hγ'
  have hn₀ : EuclideanGeometry.planarRot θ e₁ = n₀ := planarRot_frenetFrameAngle_stdBasis_one hγ'
  have hτ_eq : ∀ h, τ h = EuclideanGeometry.planarRot θ (τ_loc h) := fun h ↦ by
    have hpt : ∀ k : Fin 5, γ (s h k) =
        EuclideanGeometry.planarRot θ (frenetLocalCurve γ s₀ (s h k - s₀)) + γ s₀ := fun k ↦ by
      simpa only [add_sub_cancel] using curve_eq_planarRot_frenetLocalCurve hγ' (s h k - s₀)
    have hr : r h = (affineHomogMatrix (planarRotMatrix θ) (γ s₀))⁻¹ᵀ.mulVec (r_loc h) := by
      simp only [r, r_loc, hpt]; exact abfhTangentLine_planarRot_covariant θ (γ s₀) _ _ _ _ _
    dsimp only [τ, τ_loc]; rw [hr, ← ht₀]; exact projLineUnitTangent_planarRot θ (γ s₀) e₀ (r_loc h)
  have hinner_eq : ∀ h, ⟪τ h, n₀⟫_ℝ = τ_loc h 1 := fun h ↦ by
    rw [hτ_eq h, ← hn₀, LinearIsometryEquiv.inner_map_map]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, e₁]
  have hnorm_tan : ∀ h, ‖τ h - t₀ - ⟪τ h, n₀⟫_ℝ • n₀‖ = |τ_loc h 0 - 1| := fun h ↦ by
    have h1 : τ h - t₀ - ⟪τ h, n₀⟫_ℝ • n₀ =
        EuclideanGeometry.planarRot θ ((τ_loc h 0 - 1) • e₀) := by
      rw [hinner_eq h, hτ_eq h, ← ht₀, ← hn₀, ← map_smul, ← map_sub, ← map_sub]
      congr 1; ext i; fin_cases i <;> simp [e₀, e₁]
    rw [h1, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, norm_stdBasis_zero, mul_one]
  have hnormal : (fun h ↦ ⟪τ h, n₀⟫_ℝ) =O[𝓝[>] 0] fun h ↦ h ^ 4 := by
    refine ((IsBigO.of_bound 1 (hr1_ne.mono fun h hr1 ↦ ?_)).trans hratio).congr'
      (Eventually.of_forall fun h ↦ (hinner_eq h).symm) EventuallyEq.rfl
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(r_loc h 1), r_loc h 0]
    have hv_ge : |r_loc h 1| ≤ ‖v‖ := by simpa [v, Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have hτ1 : |τ_loc h 1| = |r_loc h 0| / ‖v‖ := by
      dsimp only [τ_loc]; rw [projLineUnitTangent_def]; dsimp only
      split_ifs <;> simp [v, abs_mul, div_eq_inv_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, hτ1, abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hr1) hv_ge
  refine ⟨hnormal, (IsBigO.of_bound 1 ?_).trans
    ((hnormal.mul hnormal).congr' (Eventually.of_forall fun _ ↦ (sq _).symm)
      (Eventually.of_forall fun _ ↦ by ring))⟩
  filter_upwards [hr1_ne] with h hr1
  rw [one_mul, hnorm_tan h, hinner_eq h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (τ_loc h 1))]
  have hsq : τ_loc h 0 ^ 2 + τ_loc h 1 ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) (norm_projLineUnitTangent e₀ (Or.inr hr1))
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa [dotProduct, Fin.sum_univ_two, sq] using h2
  have hnn : 0 ≤ τ_loc h 0 := by
    simpa [τ_loc, e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      using inner_projLineUnitTangent_nonneg e₀ (r_loc h)
  rw [abs_of_nonpos (by nlinarith [sq_nonneg (τ_loc h 1)])]; nlinarith

/-- **Section 4 Eq. `(4.1)` (`\eqref{O4}`)**: for a regular `C⁵` planar curve `γ` at `s₀` with
`planarSignedCurvature γ s₀ ≠ 0` and a quasi-uniform 5-point sample centered at `s h 2 = s₀`, the
unit tangent vector of the ABFH tangent line approximates `planarUnitTangent γ s₀` to order
`O(h ^ 4)` as `h → 0⁺`. -/
theorem abfh_unitTangent_sub_planarUnitTangent_isBigO_pow_four
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ C_max c_min : ℝ}
    (hγ : ContDiffAt ℝ 5 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) (hc_min : 0 < c_min)
    {s : ℝ → Fin 5 → ℝ}
    (hs_mid : ∀ᶠ h in 𝓝[>] 0, s h 2 = s₀)
    (hs_max : ∀ᶠ h in 𝓝[>] 0, ∀ k : Fin 5, |s h k - s₀| ≤ C_max * h)
    (hs_sep : ∀ᶠ h in 𝓝[>] 0, ∀ i j : Fin 5, i < j → c_min * h ≤ s h j - s h i) :
    let r : ℝ → Fin 3 → ℝ := fun h ↦
      abfhTangentLine (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3)) (γ (s h 4))
    let τ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun h ↦ projLineUnitTangent (EuclideanGeometry.planarUnitTangent γ s₀) (r h)
    (fun h ↦ τ h - EuclideanGeometry.planarUnitTangent γ s₀) =O[𝓝[>] 0] fun h ↦ h ^ 4 := by
  intro r τ
  obtain ⟨hnorm, htan⟩ :=
    abfh_unitTangent_normal_expansion_isBigO hγ hγ' hκ hc_min hs_mid hs_max hs_sep
  have h48 :=
    (isBigO_pow_of_le (m := 4) (k := 8) (by norm_num)).mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ((htan.trans h48).add
    (isBigO_smul_const_vec hnorm (EuclideanGeometry.planarUnitNormal γ s₀))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only [r, τ]; abel) EventuallyEq.rfl

end ParabolicScalingAndABFH

end Papers.arxiv_2503_20938
