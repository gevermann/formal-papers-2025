module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13519.AsymptoticFineness
public import Papers.arxiv_2512_13519.BusemannAndCrossRatio
public import Papers.arxiv_2512_13519.LimitSet
public import Papers.arxiv_2512_13519.MainDichotomy
public import Papers.arxiv_2512_13519.SchottkyPingPong
public import Papers.arxiv_2512_13519.SchottkyGroup
import Papers.arxiv_2512_13519.SchottkyWitness

/-!
# Formal Section 3 Errata and Counterexamples for `arXiv:2512.13519v2`

This module formalizes the mathematical errata and counterexamples in Section 3 of Amadou Sy and
Masseye Gaye, *R\'ecurrence ou non minimalit\'e des adh\'erences des d'orbites irr\'eguli\`eres du
flot horocyclique de finesse infinie* (`arXiv:2512.13519v2`, `Minimality.tex`):

1. **Lemma 3.2 height-parameter substitution (Section 3)**:
   `lemma3_2_exponent_formula` and `lemma3_2_exponent_erratum` verify that substituting
   `t = Real.log (b ^ 2)` yields `b⁻¹ ^ 2 + c ^ 2 * b ^ 4` (`65 / 4` at `b = 2, c = 1`), whereas
   `t = Real.log |b|` yields `b ^ 2 * c ^ 2 + 1`.
2. **Proposition 3.3 counterexamples and cross-ratio slot verification (Section 3)**:
   * `proposition3_3_crossRatio_swap_refutation` and `proposition3_3_concrete_angle_witness`:
     verify that for `β < 0 < Z`, Lemma 2.3 gives the `v2` formula
     `cos θ = 2 [β; 0; ∞; Z] - 1 = (Z + β) / (Z - β) ∈ (-1, 1)` rather than the swapped
     expression `2 [β; 0; Z; ∞] - 1 = 1 - 2 * β / Z > 1` (which appeared in `v1` and was
     corrected in `v2`).
   * `proposition3_3_matrix_counterexample`: explicit sequence `A : ℕ → SL(2, ℝ)` satisfying
     all entry, boundary-limit, and uniform-fineness conclusions of Lemmas 3.1–3.2 with
     `A n 1 0 → 1 ≠ 0`.
   * `proposition3_3_literal_counterexample_of_irregularLimitSet`: general refutation for any
     discrete `Γ ≤ PSL(2, ℝ)` with `∞ ∈ irregularLimitSet Γ`, `rayAsymptoticFineness Γ 1 = ⊤`,
     and any element `A₀ ∈ Γ` having `A₀ 1 0 ≠ 0`.
   * `proposition3_3_schottky_counterexample` and `proposition3_3_disproof`: concrete refutation
     of Proposition 3.3 on the torsion-free geometrically infinite Fuchsian group `schottkyGroup`,
     where `B n := (hMat (n + 1))⁻¹ * hMat 0` satisfies all hypotheses of Proposition 3.3 and
     Lemmas 3.1–3.2, yet `B n 1 0 → 3 / 4 ≠ 0` and `|B n 0 0 * B n 1 0| → +∞`, directly refuting
     the universal claim `c_n → 0` in `v2`.
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_zero geodesicAngle)
open scoped ENNReal MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519

/-! ### 1. Geodesic Height Parameter Substitution in Lemma 3.2 -/

/-- Exact comparison of the source substitution `t = Real.log (b ^ 2)` versus the repaired
substitution `t = Real.log |b|` in Lemma 3.2 (`Minimality.tex`, Section 3). -/
theorem lemma3_2_exponent_formula {b c : ℝ} (hb : b ≠ 0) :
    b ^ 2 * Real.exp (-2 * Real.log (b ^ 2)) + c ^ 2 * Real.exp (2 * Real.log (b ^ 2)) =
        b⁻¹ ^ 2 + c ^ 2 * b ^ 4 ∧
      b ^ 2 * Real.exp (-2 * Real.log |b|) + c ^ 2 * Real.exp (2 * Real.log |b|) =
        b ^ 2 * c ^ 2 + 1 := by
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have habs_pos : 0 < |b| := abs_pos.mpr hb
  have hexp_b2 : Real.exp (2 * Real.log (b ^ 2)) = b ^ 4 := by
    rw [two_mul, Real.exp_add, ← sq, Real.exp_log hb2_pos]
    ring
  have hexp_neg_b2 : Real.exp (-2 * Real.log (b ^ 2)) = (b ^ 4)⁻¹ := by
    rw [show (-2 : ℝ) * Real.log (b ^ 2) = -(2 * Real.log (b ^ 2)) by ring, Real.exp_neg,
      hexp_b2]
  have hexp_abs : Real.exp (2 * Real.log |b|) = b ^ 2 := by
    rw [two_mul, Real.exp_add, ← sq, Real.exp_log habs_pos, sq_abs]
  have hexp_neg_abs : Real.exp (-2 * Real.log |b|) = (b ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) * Real.log |b| = -(2 * Real.log |b|) by ring, Real.exp_neg, hexp_abs]
  rw [hexp_b2, hexp_neg_b2, hexp_abs, hexp_neg_abs]
  refine ⟨?_, ?_⟩
  · field_simp [hb]
  · field_simp [hb]
    ring

/-- Concrete numeric check (`b = 2`, `c = 1`) for the Lemma 3.2 displacement substitution:
`t = Real.log (b ^ 2)` gives `65 / 4 ≠ b ^ 2 * c ^ 2 + 1 = 5`, while `t = Real.log |b|`
gives `b ^ 2 * c ^ 2 + 1`. -/
theorem lemma3_2_exponent_erratum :
    let b : ℝ := 2
    let c : ℝ := 1
    let t_source : ℝ := Real.log (b ^ 2)
    let t_repaired : ℝ := Real.log |b|
    b ^ 2 * Real.exp (-2 * t_source) + c ^ 2 * Real.exp (2 * t_source) = 65 / 4 ∧
      b ^ 2 * Real.exp (-2 * t_source) + c ^ 2 * Real.exp (2 * t_source) ≠
        b ^ 2 * c ^ 2 + 1 ∧
      b ^ 2 * Real.exp (-2 * t_repaired) + c ^ 2 * Real.exp (2 * t_repaired) =
        b ^ 2 * c ^ 2 + 1 := by
  have ⟨h1, h2⟩ := lemma3_2_exponent_formula (b := (2 : ℝ)) (c := (1 : ℝ)) two_ne_zero
  dsimp only
  rw [h1, h2]
  refine ⟨by norm_num, by norm_num, rfl⟩

/-! ### 2. Cross-Ratio Slot-Order Verification for Proposition 3.3 -/

/-- Verification of the Lemma 2.3 cross-ratio slot order used in `arXiv:2512.13519v2`
(`Minimality.tex`) versus the swapped expression from `v1`: for all `β < 0 < Z`, the swapped
expression `2 [β; 0; Z; ∞] - 1 = 1 - 2 β / Z` exceeds `1`, whereas Lemma 2.3
(`(a; c; b; d) = (β; 0; Z; ∞)`) gives `2 [β; 0; ∞; Z] - 1 = (Z + β) / (Z - β) ∈ (-1, 1)`. -/
theorem proposition3_3_crossRatio_swap_refutation {β Z : ℝ} (hβ : β < 0) (hZ : 0 < Z) :
    2 * crossRatio (β : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) ∞ (Z : OnePoint ℝ) - 1 =
        (Z + β) / (Z - β) ∧
      -1 < 2 * crossRatio (β : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) ∞ (Z : OnePoint ℝ) - 1 ∧
      2 * crossRatio (β : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) ∞ (Z : OnePoint ℝ) - 1 < 1 ∧
      2 * crossRatio (β : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) (Z : OnePoint ℝ) ∞ - 1 =
        1 - 2 * β / Z ∧
      1 < 2 * crossRatio (β : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) (Z : OnePoint ℝ) ∞ - 1 ∧
      ∀ θ : ℝ, Real.cos θ ≠
        2 * crossRatio (β : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) (Z : OnePoint ℝ) ∞ - 1 := by
  have hZB : 0 < Z - β := sub_pos.mpr (lt_trans hβ hZ)
  have hcr_inf :
      crossRatio (β : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) ∞ (Z : OnePoint ℝ) = Z / (Z - β) := by
    rw [crossRatio_coe_coe_infty_coe]
    rw [← neg_div_neg_eq]
    ring_nf
  have hcr_swap :
      crossRatio (β : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) (Z : OnePoint ℝ) ∞ =
        1 - β / Z := by
    rw [crossRatio_coe_coe_coe_infty]
    field_simp [hZ.ne']
    ring
  rw [hcr_inf, hcr_swap]
  have hid : 2 * (Z / (Z - β)) - 1 = (Z + β) / (Z - β) := by
    field_simp [hZB.ne']
    ring
  refine ⟨hid, ?_, ?_, by ring, ?_, ?_⟩
  · rw [hid, lt_div_iff₀ hZB]
    linarith
  · rw [hid, div_lt_one hZB]
    linarith
  · have hpos : 0 < -β / Z := div_pos (neg_pos.mpr hβ) hZ
    rw [show 2 * (1 - β / Z) - 1 = 1 + 2 * (-β / Z) by ring]
    linarith
  · intro θ hθ
    have hpos : 0 < -β / Z := div_pos (neg_pos.mpr hβ) hZ
    have hle : Real.cos θ ≤ 1 := Real.cos_le_one θ
    rw [show 2 * (1 - β / Z) - 1 = 1 + 2 * (-β / Z) by ring] at hθ
    linarith

/-- Concrete geometric witness on `PSL(2, ℝ)` geodesics `(-1 / 2, 2)` and `(0, ∞)` intersecting
at `UpperHalfPlane.I`: the swapped cross-ratio expression gives `3 / 2 > 1`, whereas the true
geodesic angle (matching the `v2` slot order) satisfies
`Real.cos (geodesicAngle g₁ g₂) = 3 / 5 ∈ (-1, 1)`. -/
theorem proposition3_3_concrete_angle_witness :
    ∃ (g₁ g₂ : PSL(2, ℝ)),
      geodesicLine g₁ 0 = geodesicLine g₂ 0 ∧
      g₁ • ((0 : ℝ) : OnePoint ℝ) = ((-1 / 2 : ℝ) : OnePoint ℝ) ∧
      g₁ • (∞ : OnePoint ℝ) = ((2 : ℝ) : OnePoint ℝ) ∧
      g₂ • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) ∧
      g₂ • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) ∧
      2 * crossRatio ((-1 / 2 : ℝ) : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ)
        ((2 : ℝ) : OnePoint ℝ) ∞ - 1 = 3 / 2 ∧
      Real.cos (geodesicAngle g₁ g₂) = 3 / 5 ∧
      Real.cos (geodesicAngle g₁ g₂) ≠
        2 * crossRatio ((-1 / 2 : ℝ) : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ)
          ((2 : ℝ) : OnePoint ℝ) ∞ - 1 := by
  have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let M₁ : SL(2, ℝ) :=
    ⟨!![2 / Real.sqrt 5, -1 / Real.sqrt 5; 1 / Real.sqrt 5, 2 / Real.sqrt 5], by
      simp only [Matrix.det_fin_two_of]
      field_simp [hsqrt]
      nlinarith⟩
  have hI : (M₁ : PSL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.coe_injective
    rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [M₁, Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hden : ((1 / Real.sqrt 5 : ℝ) : ℂ) * Complex.I + ((2 / Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp [hsqrt] at him
    rw [div_eq_iff hden]
    apply Complex.ext <;> simp
    field_simp [hsqrt]
    linarith [hsq5]
  have hg₁0 : (M₁ : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = ((-1 / 2 : ℝ) : OnePoint ℝ) := by
    rw [mk_smul_coe_eq_div (by simp [M₁, hsqrt])]
    congr 1
    simp only [M₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hsqrt]
    norm_num
  have hg₁_inf : (M₁ : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ((2 : ℝ) : OnePoint ℝ) := by
    rw [mk_smul_infty_eq_div (by simp [M₁, hsqrt])]
    congr 1
    simp only [M₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hsqrt]
  have hline0 : geodesicLine (M₁ : PSL(2, ℝ)) 0 = geodesicLine 1 0 := by
    rw [geodesicLine_zero, geodesicLine_zero, hI, one_smul]
  have hswap :=
    (proposition3_3_crossRatio_swap_refutation (by norm_num : (-1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 2)).2.2.2.1
  have hcos := (cos_geodesicAngle_of_endpoints_neg_pos (by norm_num : (-1 / 2 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 2) hline0 hg₁0 hg₁_inf (one_smul _ _) (one_smul _ _)).1
  refine ⟨(M₁ : PSL(2, ℝ)), 1, hline0, hg₁0, hg₁_inf, one_smul _ _, one_smul _ _,
    by linarith, by linarith, by intro h; linarith⟩

/-! ### 3. Counterexamples Refuting Proposition 3.3 -/

/-- Explicit `SL(2, ℝ)` sequence `A : ℕ → SL(2, ℝ)` satisfying every entry, boundary-limit, and
uniform-infinite-fineness condition of Lemmas 3.1 and 3.2 along `[i, ∞)`, yet `A n 1 0 → 1 ≠ 0`
and `|A n 0 0 * A n 1 0| → +∞`. -/
theorem proposition3_3_matrix_counterexample :
    ∃ (A : ℕ → SL(2, ℝ)),
      (∀ n, A n 1 0 ≠ 0) ∧
      (∀ n, 1 / 2 ≤ (((A n : PSL(2, ℝ))) • UpperHalfPlane.I).im ∧
        (((A n : PSL(2, ℝ))) • UpperHalfPlane.I).im ≤ 1) ∧
      Tendsto (fun n ↦ upperHalfPlaneToSphere (((A n : PSL(2, ℝ))) • UpperHalfPlane.I))
        atTop (𝓝 (∞ : OnePoint ℂ)) ∧
      Tendsto (fun n ↦ ((A n : PSL(2, ℝ))) • (∞ : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) ∧
      Tendsto (fun n ↦ |A n 0 0|) atTop atTop ∧
      (∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ,
        R < dist (geodesicLine 1 t) (((A n : PSL(2, ℝ))) • geodesicLine 1 t)) ∧
      Tendsto (fun n ↦ A n 1 0) atTop (𝓝 (1 : ℝ)) := by
  let lam : ℕ → ℝ := fun n ↦ (n + 2 : ℝ)
  have hlam_pos (n : ℕ) : 0 < lam n := by dsimp [lam]; positivity
  have hlam1_pos (n : ℕ) : 0 < lam n + 1 := by linarith [hlam_pos n]
  let A : ℕ → SL(2, ℝ) := fun n ↦
    ⟨!![(lam n ^ 2 + (lam n)⁻¹) / (lam n + 1), lam n - 1; 1 - (lam n)⁻¹, 1], by
      simp only [Matrix.det_fin_two_of]
      have h1 : lam n ≠ 0 := (hlam_pos n).ne'
      have h2 : lam n + 1 ≠ 0 := (hlam1_pos n).ne'
      field_simp [h1, h2]
      ring⟩
  have hc_ne (n : ℕ) : A n 1 0 ≠ 0 := by
    simp only [A, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, ne_eq, sub_eq_zero]
    have hgt : 1 < lam n := by dsimp [lam]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : (lam n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    linarith
  have hc_bounds (n : ℕ) : 0 ≤ A n 1 0 ∧ A n 1 0 ≤ 1 := by
    simp only [A, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hgt : 1 ≤ lam n := by dsimp [lam]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : (lam n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt
    have h2 : 0 ≤ (lam n)⁻¹ := inv_nonneg.mpr (hlam_pos n).le
    exact ⟨by linarith, by linarith⟩
  have ha_ge (n : ℕ) : (n + 1 : ℝ) ≤ A n 0 0 := by
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero]
    rw [le_div_iff₀ (hlam1_pos n)]
    have hinv : 0 ≤ (lam n)⁻¹ := inv_nonneg.mpr (hlam_pos n).le
    dsimp [lam]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have ha_top : Tendsto (fun n ↦ |A n 0 0|) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    rw [eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (max B 0)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1 := ha_ge n
    have hpos : 0 ≤ A n 0 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_nonneg hpos]
    linarith [le_max_left B 0]
  have hlam_top : Tendsto lam atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hc_lim : Tendsto (fun n ↦ A n 1 0) atTop (𝓝 (1 : ℝ)) := by
    simpa [A] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hlam_top)
  refine ⟨A, hc_ne, ?_, ?_, ?_, ha_top, ?_, hc_lim⟩
  · intro n
    have him : (((A n : PSL(2, ℝ)) • UpperHalfPlane.I).im) =
        1 / (A n 1 0 ^ 2 + A n 1 1 ^ 2) := by
      have hbus := busemannCocycle_infty_smul_I (A n)
      rw [busemannCocycle_infty, UpperHalfPlane.I_im] at hbus
      have hpos : 0 < A n 1 0 ^ 2 + A n 1 1 ^ 2 := by
        simp only [A, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        positivity
      have hexp := congrArg Real.exp hbus
      rw [Real.exp_log (one_div_pos.mpr (((A n : PSL(2, ℝ)) • UpperHalfPlane.I).im_pos)),
        Real.exp_log hpos] at hexp
      have h1 : (((A n : PSL(2, ℝ)) • UpperHalfPlane.I).im)⁻¹ =
          A n 1 0 ^ 2 + A n 1 1 ^ 2 := by simpa [one_div] using hexp
      exact (inv_eq_iff_eq_inv.mp h1).trans (one_div _).symm
    rw [him]
    have hd1 : A n 1 1 = 1 := by simp [A]
    rcases hc_bounds n with ⟨hc0, hc1⟩
    have hsum1 : 1 ≤ A n 1 0 ^ 2 + A n 1 1 ^ 2 := by rw [hd1]; nlinarith
    have hsum2 : A n 1 0 ^ 2 + A n 1 1 ^ 2 ≤ 2 := by rw [hd1]; nlinarith
    refine ⟨?_, div_le_one_of_le₀ hsum1 (by linarith)⟩
    rw [one_div_le_one_div (by positivity) (by linarith)]
    exact hsum2
  · rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨_, hK⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [ha_top.eventually (eventually_gt_atTop (Real.sqrt 2 * max R 0 + 1))] with n hn
    left
    refine ⟨(((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ), fun hmem ↦ ?_, rfl⟩
    have hnorm : ‖(((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have hnsq : Complex.normSq (((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ) =
        (A n 0 0 ^ 2 + A n 0 1 ^ 2) / (A n 1 0 ^ 2 + A n 1 1 ^ 2) := by
      rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply, map_div₀]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I,
        Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.add_im,
        Complex.mul_im, add_zero]
      ring
    have hd1 : A n 1 1 = 1 := by simp [A]
    rcases hc_bounds n with ⟨hc0, hc1⟩
    have hden_pos : 0 < A n 1 0 ^ 2 + A n 1 1 ^ 2 := by rw [hd1]; positivity
    have hden_le : A n 1 0 ^ 2 + A n 1 1 ^ 2 ≤ 2 := by rw [hd1]; nlinarith
    have h1 : A n 0 0 ^ 2 / 2 ≤ ‖(((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hnsq]
      calc A n 0 0 ^ 2 / 2
          ≤ (A n 0 0 ^ 2 + A n 0 1 ^ 2) / 2 :=
            div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) zero_le_two
        _ ≤ (A n 0 0 ^ 2 + A n 0 1 ^ 2) / (A n 1 0 ^ 2 + A n 1 1 ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hR0 : 0 ≤ max R 0 := le_max_right R 0
    have hsq_sqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have h_gt_sq : (Real.sqrt 2 * max R 0 + 1) ^ 2 < A n 0 0 ^ 2 := by
      have h0 : 0 ≤ Real.sqrt 2 * max R 0 + 1 := by positivity
      have h1' : (Real.sqrt 2 * max R 0 + 1) ^ 2 < |A n 0 0| ^ 2 := by
        apply sq_lt_sq.mpr
        rwa [abs_of_nonneg h0, abs_abs]
      rwa [sq_abs] at h1'
    have h_le_sq : ‖(((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ ^ 2 ≤ (max R 0) ^ 2 := by
      nlinarith [le_max_left R 0, norm_nonneg (((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)]
    nlinarith [Real.sqrt_nonneg 2]
  · simp_rw [fun n ↦ mk_smul_infty_eq_div (hc_ne n)]
    rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨_, hK⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [ha_top.eventually (eventually_gt_atTop (max R 0 + 1))] with n hn
    left
    refine ⟨A n 0 0 / A n 1 0, fun hmem ↦ ?_, rfl⟩
    have habs : |A n 0 0| / |A n 1 0| ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR hmem
    rcases hc_bounds n with ⟨hc0, hc1⟩
    have hc_pos : 0 < |A n 1 0| := abs_pos.mpr (hc_ne n)
    have hle1 : |A n 1 0| ≤ 1 := by rwa [abs_of_nonneg hc0]
    have h2 : |A n 0 0| ≤ |A n 0 0| / |A n 1 0| :=
      (le_div_iff₀ hc_pos).mpr (mul_le_of_le_one_right (abs_nonneg _) hle1)
    linarith [le_max_left R 0]
  · intro R
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (ha_top.eventually (eventually_gt_atTop (Real.sqrt (2 * Real.cosh R + 2) + 1)))
    refine ⟨N, fun n hn t ↦ ?_⟩
    have hcosh_eq := cosh_dist_geodesicLine_one_smul (A n) t
    have ha_gt := hN n hn
    have hge_a : A n 0 0 ^ 2 / 2 ≤
        Real.cosh (dist (geodesicLine 1 t) (((A n : PSL(2, ℝ))) • geodesicLine 1 t)) := by
      rw [hcosh_eq]
      have hpos : 0 ≤ A n 0 1 ^ 2 * Real.exp (-2 * t) + A n 1 0 ^ 2 * Real.exp (2 * t) +
          A n 1 1 ^ 2 := by positivity
      linarith
    have hsq_s : Real.sqrt (2 * Real.cosh R + 2) ^ 2 = 2 * Real.cosh R + 2 :=
      Real.sq_sqrt (by have := Real.one_le_cosh R; linarith)
    have hcosh_lt : Real.cosh R <
        Real.cosh (dist (geodesicLine 1 t) (((A n : PSL(2, ℝ))) • geodesicLine 1 t)) := by
      nlinarith [sq_abs (A n 0 0), Real.sqrt_nonneg (2 * Real.cosh R + 2)]
    by_contra hle
    push Not at hle
    have hR0 : 0 ≤ R := le_trans dist_nonneg hle
    have hmon : Real.cosh (dist (geodesicLine 1 t) (((A n : PSL(2, ℝ))) • geodesicLine 1 t)) ≤
        Real.cosh R :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hR0]; exact hle)
    linarith

private theorem im_smul_eq_one_div_sq (A : SL(2, ℝ)) :
    (((A : PSL(2, ℝ)) • UpperHalfPlane.I).im) = 1 / (A 1 0 ^ 2 + A 1 1 ^ 2) := by
  have hbus := busemannCocycle_infty_smul_I A
  rw [busemannCocycle_infty, UpperHalfPlane.I_im] at hbus
  have hpos : 0 < A 1 0 ^ 2 + A 1 1 ^ 2 := by
    have hdet := A.fin_two_mul_sub_mul_eq_one
    by_contra hle
    push Not at hle
    have h0 : A 1 0 ^ 2 + A 1 1 ^ 2 = 0 := le_antisymm hle (by positivity)
    have h1 : A 1 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (A 1 1)])
      (sq_nonneg _))
    have h2 : A 1 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (A 1 0)])
      (sq_nonneg _))
    rw [h1, h2] at hdet
    norm_num at hdet
  have hexp := congrArg Real.exp hbus
  rw [Real.exp_log (one_div_pos.mpr (((A : PSL(2, ℝ)) • UpperHalfPlane.I).im_pos)),
    Real.exp_log hpos] at hexp
  have h1 : (((A : PSL(2, ℝ)) • UpperHalfPlane.I).im)⁻¹ = A 1 0 ^ 2 + A 1 1 ^ 2 := by
    simpa [one_div] using hexp
  exact (inv_eq_iff_eq_inv.mp h1).trans (one_div _).symm

private theorem re_smul_I_eq (A : SL(2, ℝ)) :
    (((A : PSL(2, ℝ)) • UpperHalfPlane.I).re) =
      (A 0 0 * A 1 0 + A 0 1 * A 1 1) / (A 1 0 ^ 2 + A 1 1 ^ 2) := by
  rw [← UpperHalfPlane.coe_re, UpperHalfPlane.pslMk_smul,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I, Complex.div_re,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.add_im,
    Complex.mul_im, add_zero, Complex.normSq_apply]
  ring

private theorem re_sub_div_eq_of_one_zero_ne_zero (B : SL(2, ℝ)) (hc : B 1 0 ≠ 0) :
    B 0 0 / B 1 0 - (((B : PSL(2, ℝ)) • UpperHalfPlane.I).re) =
      B 1 1 / (B 1 0 * (B 1 0 ^ 2 + B 1 1 ^ 2)) := by
  rw [re_smul_I_eq]
  have hden1 : B 1 0 ^ 2 + B 1 1 ^ 2 ≠ 0 := by positivity
  have hden2 : B 1 0 * (B 1 0 ^ 2 + B 1 1 ^ 2) ≠ 0 := mul_ne_zero hc hden1
  have hdet := B.fin_two_mul_sub_mul_eq_one
  field_simp [hc, hden1, hden2]
  linear_combination B 1 1 * hdet

private theorem tendsto_mul_atTop_of_abs_atTop_of_tendsto_ne_zero {x y : ℕ → ℝ}
    (hx : Tendsto (fun n ↦ |x n|) atTop atTop) {c : ℝ} (hc : c ≠ 0)
    (hy : Tendsto y atTop (𝓝 c)) :
    Tendsto (fun n ↦ |x n * y n|) atTop atTop := by
  have hy_abs : Tendsto (fun n ↦ |y n|) atTop (𝓝 |c|) := (continuous_abs.tendsto c).comp hy
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hev : ∀ᶠ n in atTop, |c| / 2 < |y n| :=
    hy_abs.eventually (Ioi_mem_nhds (half_lt_self hc_pos))
  rw [tendsto_atTop] at hx ⊢
  intro B
  filter_upwards [hx (max B 0 / (|c| / 2)), hev] with n hnx hny
  rw [abs_mul]
  have h1 : max B 0 ≤ |x n| * (|c| / 2) := (div_le_iff₀ (half_pos hc_pos)).mp hnx
  have h2 : |x n| * (|c| / 2) ≤ |x n| * |y n| := mul_le_mul_of_nonneg_left hny.le (abs_nonneg _)
  exact (le_max_left B 0).trans (h1.trans h2)

private theorem exists_strictMono_subseq_gt {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {P : ℕ → Prop} (hP : ∀ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, P (φ n)) ∧ (∀ n, 1 < f (φ n)) ∧
      StrictMono (fun n ↦ f (φ n)) := by
  have hex (m : ℕ) (r : ℝ) : ∃ k, m < k ∧ P k ∧ r < f k := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hP
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hf.eventually (eventually_gt_atTop r))
    refine ⟨max (max m N₁) N₂ + 1, ?_, hN₁ _ ?_, hN₂ _ ?_⟩
    · exact Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_succ _)
    · exact le_trans (le_max_right _ _) (Nat.le_succ _)
  choose g hg using fun (p : ℕ × ℝ) ↦ hex p.1 p.2
  let ψ : ℕ → ℕ := Nat.rec (g (0, 1)) (fun _ prev ↦ g (prev, max 1 (f prev)))
  have hψ_step (n : ℕ) : ψ n < ψ (n + 1) := (hg (ψ n, max 1 (f (ψ n)))).1
  have hψ_P (n : ℕ) : P (ψ n) := by
    cases n with
    | zero => exact (hg (0, 1)).2.1
    | succ k => exact (hg (ψ k, max 1 (f (ψ k)))).2.1
  have hψ_gt1 (n : ℕ) : 1 < f (ψ n) := by
    cases n with
    | zero => exact (hg (0, 1)).2.2
    | succ k =>
      have hk := (hg (ψ k, max 1 (f (ψ k)))).2.2
      exact lt_of_le_of_lt (le_max_left (1 : ℝ) (f (ψ k))) hk
  have hψ_inc (n : ℕ) : f (ψ n) < f (ψ (n + 1)) := by
    have hn := (hg (ψ n, max 1 (f (ψ n)))).2.2
    exact lt_of_le_of_lt (le_max_right (1 : ℝ) (f (ψ n))) hn
  exact ⟨ψ, strictMono_nat_of_lt_succ hψ_step, hψ_P, hψ_gt1, strictMono_nat_of_lt_succ hψ_inc⟩

/-- **General refutation of Proposition 3.3 (`Minimality.tex`, Section 3)**: for any discrete
subgroup `Γ ≤ PSL(2, ℝ)` with `∞ ∈ irregularLimitSet Γ`, infinite asymptotic fineness
`rayAsymptoticFineness Γ 1 = ⊤`, and any element `A₀ : SL(2, ℝ)` in `Γ` with `A₀ 1 0 ≠ 0`,
there exists a sequence `B : ℕ → SL(2, ℝ)` satisfying every conclusion of Lemma 3.1 and
Lemma 3.2 in `Γ \ {1}`, yet `B n 1 0 → c' ≠ 0` and `|B n 0 0 * B n 1 0| → +∞`. -/
theorem proposition3_3_literal_counterexample_of_irregularLimitSet
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hinf : (∞ : OnePoint ℝ) ∈ irregularLimitSet Γ)
    (hfin : rayAsymptoticFineness Γ 1 = ⊤)
    {A₀ : SL(2, ℝ)} (hA₀_mem : (A₀ : PSL(2, ℝ)) ∈ Γ) (hA₀_c : A₀ 1 0 ≠ 0) :
    ∃ (m M c' d' : ℝ) (B : ℕ → SL(2, ℝ)),
      0 < m ∧ m < M ∧
      (∀ n, ((B n : PSL(2, ℝ))) ∈ Γ) ∧
      (∀ n, ((B n : PSL(2, ℝ))) ≠ 1) ∧
      Function.Injective (fun n ↦ ((B n : PSL(2, ℝ))) • UpperHalfPlane.I) ∧
      (∀ n, m ≤ (((B n : PSL(2, ℝ))) • UpperHalfPlane.I).im ∧
        (((B n : PSL(2, ℝ))) • UpperHalfPlane.I).im ≤ M) ∧
      Tendsto (fun n ↦ upperHalfPlaneToSphere (((B n : PSL(2, ℝ))) • UpperHalfPlane.I))
        atTop (𝓝 (∞ : OnePoint ℂ)) ∧
      Tendsto (fun n ↦ ((B n : PSL(2, ℝ))) • (∞ : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) ∧
      Tendsto (fun n ↦ B n 1 0) atTop (𝓝 c') ∧
      Tendsto (fun n ↦ B n 1 1) atTop (𝓝 d') ∧
      0 < c' ^ 2 + d' ^ 2 ∧
      Tendsto (fun n ↦ |B n 0 0|) atTop atTop ∧
      c' ≠ 0 ∧
      Tendsto (fun n ↦ |B n 0 0 * B n 1 0|) atTop atTop := by
  obtain ⟨m, M, c, d, A, hm, hmM, hA_mem, hA_ne, hA_inj, hA_im, hA_I, hA_infty, hc, hd, hcd,
    ha_dich⟩ := exists_seq_of_infty_mem_irregularLimitSet Γ hinf
  have ha_top : Tendsto (fun n ↦ |A n 0 0|) atTop atTop :=
    tendsto_abs_topLeft_atTop_of_infiniteFineness Γ hfin A hA_mem hA_ne hA_I hc hd hcd ha_dich
  by_cases hc0 : c = 0
  · have hd0 : d ≠ 0 := by
      intro hd'
      rw [hc0, hd'] at hcd
      norm_num at hcd
    let B₀ : ℕ → SL(2, ℝ) := fun n ↦ A n * A₀
    have hc'_lim : Tendsto (fun n ↦ B₀ n 1 0) atTop (𝓝 (d * A₀ 1 0)) := by
      have heq (n : ℕ) : B₀ n 1 0 = A n 1 0 * A₀ 0 0 + A n 1 1 * A₀ 1 0 := by
        simp [B₀, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp_rw [heq]
      have h := (hc.mul_const (A₀ 0 0)).add (hd.mul_const (A₀ 1 0))
      simpa [hc0] using h
    have hd'_lim : Tendsto (fun n ↦ B₀ n 1 1) atTop (𝓝 (d * A₀ 1 1)) := by
      have heq (n : ℕ) : B₀ n 1 1 = A n 1 0 * A₀ 0 1 + A n 1 1 * A₀ 1 1 := by
        simp [B₀, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp_rw [heq]
      have h := (hc.mul_const (A₀ 0 1)).add (hd.mul_const (A₀ 1 1))
      simpa [hc0] using h
    let c' : ℝ := d * A₀ 1 0
    let d' : ℝ := d * A₀ 1 1
    have hc'_ne : c' ≠ 0 := mul_ne_zero hd0 hA₀_c
    have hcd' : 0 < c' ^ 2 + d' ^ 2 := by positivity
    have hden_lim : Tendsto (fun n ↦ B₀ n 1 0 ^ 2 + B₀ n 1 1 ^ 2) atTop (𝓝 (c' ^ 2 + d' ^ 2)) :=
      (hc'_lim.pow 2).add (hd'_lim.pow 2)
    have him_lim : Tendsto (fun n ↦ (((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).im)) atTop
        (𝓝 (1 / (c' ^ 2 + d' ^ 2))) := by
      simp_rw [im_smul_eq_one_div_sq]
      exact tendsto_const_nhds.div hden_lim hcd'.ne'
    have hL_pos : 0 < 1 / (c' ^ 2 + d' ^ 2) := one_div_pos.mpr hcd'
    let L : ℝ := 1 / (c' ^ 2 + d' ^ 2)
    have himB_pos : ∀ᶠ n in atTop, L / 2 < ((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).im :=
      him_lim.eventually (Ioi_mem_nhds (half_lt_self hL_pos))
    have himB_lt : ∀ᶠ n in atTop, ((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).im < 2 * L :=
      him_lim.eventually (Iio_mem_nhds (lt_two_mul_self hL_pos))
    have hnormA := tendsto_norm_atTop_of_tendsto_upperHalfPlaneToSphere hA_I
    let R₀ : ℝ := dist UpperHalfPlane.I ((A₀ : PSL(2, ℝ)) • UpperHalfPlane.I)
    have hreA : Tendsto (fun n ↦ |((A n : PSL(2, ℝ)) • UpperHalfPlane.I).re|) atTop atTop := by
      rw [tendsto_atTop] at hnormA ⊢
      intro R
      filter_upwards [hnormA (R + M)] with n hn
      have h1 : |((A n : PSL(2, ℝ)) • UpperHalfPlane.I).im| ≤ M := by
        rw [abs_of_pos ((A n : PSL(2, ℝ)) • UpperHalfPlane.I).im_pos]
        exact (hA_im n).2
      have htri : ‖(((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ ≤
          |((A n : PSL(2, ℝ)) • UpperHalfPlane.I).re| +
            |((A n : PSL(2, ℝ)) • UpperHalfPlane.I).im| := by
        simpa [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] using
          Complex.norm_le_abs_re_add_abs_im (((A n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)
      linarith
    have hdist_const (n : ℕ) :
        dist (((A n : PSL(2, ℝ)) • UpperHalfPlane.I))
          (((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I)) = R₀ := by
      have hmul : (B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I =
          (A n : PSL(2, ℝ)) • ((A₀ : PSL(2, ℝ)) • UpperHalfPlane.I) := by
        simp [B₀, QuotientGroup.mk_mul, mul_smul]
      rw [hmul, dist_smul]
    have hreB₀ :
        Tendsto (fun n ↦ |((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).re|) atTop atTop := by
      let C₀ : ℝ := Real.sqrt (2 * Real.cosh R₀ * (M * (2 * L)))
      rw [tendsto_atTop] at hreA ⊢
      intro B
      filter_upwards [hreA (B + C₀), himB_lt] with n hn_re hn_im2
      have hcosh : Real.cosh (dist (((A n : PSL(2, ℝ)) • UpperHalfPlane.I))
          (((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I))) = Real.cosh R₀ :=
        congrArg Real.cosh (hdist_const n)
      rw [UpperHalfPlane.cosh_dist'] at hcosh
      set z₁ := (A n : PSL(2, ℝ)) • UpperHalfPlane.I
      set z₂ := (B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I
      have hre_diff : (z₁.re - z₂.re) ^ 2 ≤ 2 * Real.cosh R₀ * (z₁.im * z₂.im) := by
        have hden : 0 < 2 * z₁.im * z₂.im := mul_pos (mul_pos zero_lt_two z₁.im_pos) z₂.im_pos
        have h1 : (z₁.re - z₂.re) ^ 2 + z₁.im ^ 2 + z₂.im ^ 2 =
            Real.cosh R₀ * (2 * z₁.im * z₂.im) := by
          rw [← hcosh, div_mul_cancel₀ _ hden.ne']
        have hzsq : 0 ≤ z₁.im ^ 2 + z₂.im ^ 2 := by positivity
        linarith
      have hxy : z₁.im * z₂.im ≤ M * (2 * L) :=
        mul_le_mul (hA_im n).2 hn_im2.le z₂.im_pos.le (lt_trans hm hmM).le
      have hre_sq : (z₁.re - z₂.re) ^ 2 ≤ 2 * Real.cosh R₀ * (M * (2 * L)) := by
        have := mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 2 * Real.cosh R₀)
        linarith
      have hdiff_abs : |z₁.re - z₂.re| ≤ C₀ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hre_sq
      have htri : |z₁.re| ≤ |z₁.re - z₂.re| + |z₂.re| := by
        simpa [sub_add_cancel] using abs_add_le (z₁.re - z₂.re) z₂.re
      linarith
    have hnormB₀ :
        Tendsto (fun n ↦ ‖(((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖) atTop atTop := by
      rw [tendsto_atTop] at hreB₀ ⊢
      intro B
      filter_upwards [hreB₀ B] with n hn
      have hle : |((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).re| ≤
          ‖(((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ := by
        simpa [UpperHalfPlane.coe_re] using
          Complex.abs_re_le_norm (((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)
      linarith
    have hB₀_I :
        Tendsto (fun n ↦ upperHalfPlaneToSphere (((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I)))
          atTop (𝓝 (∞ : OnePoint ℂ)) :=
      tendsto_upperHalfPlaneToSphere_of_norm_atTop hnormB₀
    have hc'_ev : ∀ᶠ n in atTop, B₀ n 1 0 ≠ 0 := by
      have hpos : 0 < |c'| := abs_pos.mpr hc'_ne
      filter_upwards [(continuous_abs.tendsto c' |>.comp hc'_lim).eventually
        (Ioi_mem_nhds (half_lt_self hpos))] with n hn
      dsimp only [Function.comp_apply] at hn
      intro h0
      rw [h0, abs_zero] at hn
      linarith
    have hdiv_top : Tendsto (fun n ↦ |B₀ n 0 0 / B₀ n 1 0|) atTop atTop := by
      have herr_lim : Tendsto
          (fun n ↦ B₀ n 1 1 / (B₀ n 1 0 * (B₀ n 1 0 ^ 2 + B₀ n 1 1 ^ 2)))
          atTop (𝓝 (d' / (c' * (c' ^ 2 + d' ^ 2)))) :=
        hd'_lim.div (hc'_lim.mul hden_lim) (mul_ne_zero hc'_ne hcd'.ne')
      let E₀ : ℝ := |d' / (c' * (c' ^ 2 + d' ^ 2))| + 1
      have herr_bdd : ∀ᶠ n in atTop,
          |B₀ n 1 1 / (B₀ n 1 0 * (B₀ n 1 0 ^ 2 + B₀ n 1 1 ^ 2))| < E₀ :=
        ((continuous_abs.tendsto _).comp herr_lim).eventually (Iio_mem_nhds (lt_add_one _))
      rw [tendsto_atTop] at hreB₀ ⊢
      intro R
      filter_upwards [hreB₀ (R + E₀), hc'_ev, herr_bdd] with n hn_re hc_ne hn_err
      have hdiff := re_sub_div_eq_of_one_zero_ne_zero (B₀ n) hc_ne
      have htri : |((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).re| ≤
          |B₀ n 0 0 / B₀ n 1 0 - ((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).re| +
            |B₀ n 0 0 / B₀ n 1 0| := by
        have heq : ((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).re =
            B₀ n 0 0 / B₀ n 1 0 -
              (B₀ n 0 0 / B₀ n 1 0 - ((B₀ n : PSL(2, ℝ)) • UpperHalfPlane.I).re) := by ring
        conv_lhs => rw [heq]
        exact (abs_sub _ _).trans_eq (add_comm _ _)
      rw [hdiff] at htri
      linarith
    have hB₀_infty :
        Tendsto (fun n ↦ ((B₀ n : PSL(2, ℝ))) • (∞ : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) := by
      rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro K ⟨_, hK⟩
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      filter_upwards [hc'_ev, hdiv_top.eventually (eventually_gt_atTop R)] with n hc_ne hn
      rw [mk_smul_infty_eq_div hc_ne]
      left
      refine ⟨B₀ n 0 0 / B₀ n 1 0, fun hmem ↦ ?_, rfl⟩
      have habs : |B₀ n 0 0| / |B₀ n 1 0| ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR hmem
      rw [abs_div] at hn
      linarith
    have haB₀_top : Tendsto (fun n ↦ |B₀ n 0 0|) atTop atTop := by
      have hmul := tendsto_mul_atTop_of_abs_atTop_of_tendsto_ne_zero hdiv_top hc'_ne hc'_lim
      refine hmul.congr' ?_
      filter_upwards [hc'_ev] with n hc_ne
      rw [div_mul_cancel₀ _ hc_ne]
    obtain ⟨φ, hφ_mono, hφ_P, hφ_gt1, hφ_norm⟩ :=
      exists_strictMono_subseq_gt hnormB₀ (himB_pos.and himB_lt)
    let B : ℕ → SL(2, ℝ) := fun n ↦ B₀ (φ n)
    have hB_mem (n : ℕ) : (B n : PSL(2, ℝ)) ∈ Γ := by
      dsimp [B, B₀]
      exact Γ.mul_mem (hA_mem (φ n)) hA₀_mem
    have hB_inj : Function.Injective (fun n ↦ (B n : PSL(2, ℝ)) • UpperHalfPlane.I) := by
      intro i j hij
      apply hφ_norm.injective
      exact congrArg (fun z : ℍ ↦ ‖(z : ℂ)‖) hij
    have hB_ne (n : ℕ) : (B n : PSL(2, ℝ)) ≠ 1 := by
      intro h1
      have hnorm1 : ‖(((B n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ = 1 := by
        rw [h1, one_smul, UpperHalfPlane.coe_I, Complex.norm_I]
      linarith [hφ_gt1 n]
    have hB_im (n : ℕ) :
        L / 2 ≤ ((B n : PSL(2, ℝ)) • UpperHalfPlane.I).im ∧
          ((B n : PSL(2, ℝ)) • UpperHalfPlane.I).im ≤ 2 * L :=
      ⟨(hφ_P n).1.le, (hφ_P n).2.le⟩
    have hB_I :
        Tendsto (fun n ↦ upperHalfPlaneToSphere ((B n : PSL(2, ℝ)) • UpperHalfPlane.I))
          atTop (𝓝 (∞ : OnePoint ℂ)) :=
      hB₀_I.comp hφ_mono.tendsto_atTop
    have hB_infty :
        Tendsto (fun n ↦ ((B n : PSL(2, ℝ))) • (∞ : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) :=
      hB₀_infty.comp hφ_mono.tendsto_atTop
    have hcB_lim : Tendsto (fun n ↦ B n 1 0) atTop (𝓝 c') :=
      hc'_lim.comp hφ_mono.tendsto_atTop
    have hdB_lim : Tendsto (fun n ↦ B n 1 1) atTop (𝓝 d') :=
      hd'_lim.comp hφ_mono.tendsto_atTop
    have haB_top : Tendsto (fun n ↦ |B n 0 0|) atTop atTop :=
      haB₀_top.comp hφ_mono.tendsto_atTop
    exact ⟨L / 2, 2 * L, c', d', B, half_pos hL_pos, by linarith, hB_mem, hB_ne, hB_inj, hB_im,
      hB_I, hB_infty, hcB_lim, hdB_lim, hcd', haB_top, hc'_ne,
      tendsto_mul_atTop_of_abs_atTop_of_tendsto_ne_zero haB_top hc'_ne hcB_lim⟩
  · refine ⟨m, M, c, d, A, hm, hmM, hA_mem, hA_ne, hA_inj, hA_im, hA_I, hA_infty, hc, hd, hcd,
      ha_top, hc0, tendsto_mul_atTop_of_abs_atTop_of_tendsto_ne_zero ha_top hc0 hc⟩

/-- **Concrete refutation of Proposition 3.3 (`Minimality.tex`, Section 3) on `schottkyGroup`**:
on the explicit discrete torsion-free geometrically infinite Fuchsian group `schottkyGroup`
(with `∞ ∈ irregularLimitSet schottkyGroup` and `rayAsymptoticFineness = ⊤`), the explicit
sequence `B n := (hMat (n + 1))⁻¹ * hMat 0` satisfies every hypothesis and conclusion of
Lemma 3.1 and Lemma 3.2, yet `B n 1 0 → 3 / 4 ≠ 0` and `|B n 0 0 * B n 1 0| → +∞`. -/
theorem proposition3_3_schottky_counterexample :
    (∀ γ : schottkyGroup, γ ≠ 1 → orderOf γ = 0) ∧
    (∀ A : SL(2, ℝ), (A : PSL(2, ℝ)) ∈ schottkyGroup → (A : PSL(2, ℝ)) ≠ 1 →
      ¬Matrix.GeneralLinearGroup.IsElliptic (Matrix.SpecialLinearGroup.mapGL ℝ A)) ∧
    ¬IsGeometricallyFinite schottkyGroup ∧
    IsIrregularHorocycleOrbit schottkyGroup (unitTangentProj schottkyGroup 1) ∧
    (∞ : OnePoint ℝ) ∈ irregularLimitSet schottkyGroup ∧
    rayAsymptoticFineness schottkyGroup 1 = ⊤ ∧
    ∃ B : ℕ → SL(2, ℝ),
      (∀ n, ((B n : PSL(2, ℝ))) ∈ schottkyGroup) ∧
      (∀ n, ((B n : PSL(2, ℝ))) ≠ 1) ∧
      Function.Injective (fun n ↦ ((B n : PSL(2, ℝ))) • UpperHalfPlane.I) ∧
      (∀ n, 1 / 200 ≤ (((B n : PSL(2, ℝ))) • UpperHalfPlane.I).im ∧
        (((B n : PSL(2, ℝ))) • UpperHalfPlane.I).im ≤ 1 / 64) ∧
      Tendsto (fun n ↦ upperHalfPlaneToSphere (((B n : PSL(2, ℝ))) • UpperHalfPlane.I))
        atTop (𝓝 (∞ : OnePoint ℂ)) ∧
      Tendsto (fun n ↦ ((B n : PSL(2, ℝ))) • (∞ : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) ∧
      Tendsto (fun n ↦ B n 1 0) atTop (𝓝 (3 / 4 : ℝ)) ∧
      Tendsto (fun n ↦ B n 1 1) atTop (𝓝 (51 / 4 : ℝ)) ∧
      Tendsto (fun n ↦ |B n 0 0|) atTop atTop ∧
      (∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ,
        R < dist (geodesicLine 1 t) (((B n : PSL(2, ℝ))) • geodesicLine 1 t)) ∧
      Tendsto (fun n ↦ |B n 0 0 * B n 1 0|) atTop atTop := by
  let B : ℕ → SL(2, ℝ) := fun n ↦ (hMat (n + 1))⁻¹ * hMat 0
  have hB_def (n : ℕ) : B n = (hMat (n + 1))⁻¹ * hMat 0 := rfl
  have hp₀ : schottkyParam 0 = 4 := by rw [schottkyParam_def]; norm_num
  have hp16 (n : ℕ) : 16 ≤ schottkyParam (n + 1) := by
    have h4 := four_mul_schottkyParam_le_of_lt (Nat.succ_pos n)
    linarith [hp₀]
  have hp_pos (n : ℕ) : 0 < schottkyParam (n + 1) := schottkyParam_pos (n + 1)
  have hp_top : Tendsto (fun n ↦ schottkyParam (n + 1)) atTop atTop := by
    rw [tendsto_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have h1 : (n + 1 : ℝ) + 1 ≤ schottkyParam (n + 1) := by
      rw [schottkyParam_def]
      have hpow : ∀ k : ℕ, (k : ℝ) + 1 ≤ (4 : ℝ) ^ (k + 1) := by
        intro k
        induction k with
        | zero => norm_num
        | succ m ih =>
          push_cast
          have : (1 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
          have heq : (4 : ℝ) ^ (m + 1 + 1) = 4 * (4 : ℝ) ^ (m + 1) := by ring
          linarith
      simpa [Nat.cast_add, Nat.cast_one] using hpow (n + 1)
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hB10_eq (n : ℕ) : B n 1 0 = -(1 / schottkyParam (n + 1)) * (59 / 17) +
      (3 + 2 * schottkyParam (n + 1) / (schottkyParam (n + 1) ^ 2 + 1)) * (1 / 4) := by
    rw [hB_def, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hMat_inv_one_zero, hMat_inv_one_one, hMat_zero_zero, hMat_one_zero, hp₀]
    norm_num
  have hB11_eq (n : ℕ) : B n 1 1 = -(1 / schottkyParam (n + 1)) * 55 +
      (3 + 2 * schottkyParam (n + 1) / (schottkyParam (n + 1) ^ 2 + 1)) * (17 / 4) := by
    rw [hB_def, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hMat_inv_one_zero, hMat_inv_one_one, hMat_zero_one, hMat_one_one, hp₀]
    norm_num
  have hB00_eq (n : ℕ) : B n 0 0 =
      ((schottkyParam (n + 1) ^ 2 + 1) / schottkyParam (n + 1)) * (59 / 17) -
        (schottkyParam (n + 1) + 3 * (schottkyParam (n + 1) ^ 2 + 1)) * (1 / 4) := by
    rw [hB_def, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hMat_inv_zero_zero, hMat_inv_zero_one, hMat_zero_zero, hMat_one_zero, hp₀]
    ring
  have hB10_bounds (n : ℕ) : 1 / 2 < B n 1 0 ∧ B n 1 0 < 1 := by
    rw [hB10_eq]
    set p := schottkyParam (n + 1)
    have hp := hp_pos n
    have hp16' := hp16 n
    have hs : 0 < p ^ 2 + 1 := by positivity
    have h1_pos : 0 < 1 / p := by positivity
    have h1 : 1 / p ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hp16'
    have h2 : 0 < 2 * p / (p ^ 2 + 1) := by positivity
    have h3 : 2 * p / (p ^ 2 + 1) ≤ 1 / 8 := by
      rw [div_le_iff₀ hs]
      nlinarith
    constructor <;> linarith
  have hB11_bounds (n : ℕ) : 8 < B n 1 1 ∧ B n 1 1 < 14 := by
    rw [hB11_eq]
    set p := schottkyParam (n + 1)
    have hp := hp_pos n
    have hp16' := hp16 n
    have hs : 0 < p ^ 2 + 1 := by positivity
    have h1_pos : 0 < 1 / p := by positivity
    have h1 : 1 / p ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hp16'
    have h2 : 0 < 2 * p / (p ^ 2 + 1) := by positivity
    have h3 : 2 * p / (p ^ 2 + 1) ≤ 1 / 8 := by
      rw [div_le_iff₀ hs]
      nlinarith
    constructor <;> linarith
  have hB00_neg_ge (n : ℕ) : schottkyParam (n + 1) ^ 2 / 2 ≤ -B n 0 0 := by
    rw [hB00_eq]
    set p := schottkyParam (n + 1)
    have hp := hp_pos n
    have hp_ne : p ≠ 0 := hp.ne'
    have hp16' := hp16 n
    rw [show -(((p ^ 2 + 1) / p) * (59 / 17) - (p + 3 * (p ^ 2 + 1)) * (1 / 4)) =
        (51 * p ^ 3 - 219 * p ^ 2 + 51 * p - 236) / (68 * p) by field_simp [hp_ne]; ring]
    rw [le_div_iff₀ (by positivity)]
    have hdiff1 : 0 ≤ 17 * p ^ 3 - 219 * p ^ 2 := by nlinarith
    have hdiff2 : 0 ≤ 51 * p - 236 := by linarith
    nlinarith
  have hB00_top : Tendsto (fun n ↦ |B n 0 0|) atTop atTop := by
    rw [tendsto_atTop]
    intro R
    filter_upwards [hp_top.eventually (eventually_gt_atTop (max R 2))] with n hn
    have h1 := hB00_neg_ge n
    have hp16' := hp16 n
    have hneg : B n 0 0 < 0 := by nlinarith
    rw [abs_of_neg hneg]
    have hle : schottkyParam (n + 1) ≤ schottkyParam (n + 1) ^ 2 / 2 := by nlinarith
    linarith [le_max_left R 2]
  have hfrac_lim :
      Tendsto (fun n ↦ 2 * schottkyParam (n + 1) / (schottkyParam (n + 1) ^ 2 + 1))
        atTop (𝓝 (0 : ℝ)) := by
    have hdiv : Tendsto
        (fun n ↦ (2 / schottkyParam (n + 1)) / (1 + (schottkyParam (n + 1) ^ 2)⁻¹))
        atTop (𝓝 ((0 : ℝ) / (1 + 0))) := by
      refine (tendsto_const_nhds.div_atTop hp_top).div ?_ (by norm_num)
      exact tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hp_top))
    simp only [zero_div] at hdiv
    refine hdiv.congr fun n ↦ ?_
    have hp := (hp_pos n).ne'
    have hs : schottkyParam (n + 1) ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hp, hs]
  have hc_lim : Tendsto (fun n ↦ B n 1 0) atTop (𝓝 (3 / 4 : ℝ)) := by
    simp_rw [hB10_eq]
    have h1 : Tendsto (fun n ↦ -(1 / schottkyParam (n + 1)) * (59 / 17 : ℝ))
        atTop (𝓝 (-(0 : ℝ) * (59 / 17))) :=
      (tendsto_const_nhds.div_atTop hp_top).neg.mul_const _
    have h2 : Tendsto
        (fun n ↦ (3 + 2 * schottkyParam (n + 1) / (schottkyParam (n + 1) ^ 2 + 1)) * (1 / 4 : ℝ))
        atTop (𝓝 ((3 + 0) * (1 / 4))) :=
      (tendsto_const_nhds.add hfrac_lim).mul_const _
    have hsum := h1.add h2
    rwa [show -(0 : ℝ) * (59 / 17) + (3 + 0) * (1 / 4) = 3 / 4 by norm_num] at hsum
  have hd_lim : Tendsto (fun n ↦ B n 1 1) atTop (𝓝 (51 / 4 : ℝ)) := by
    simp_rw [hB11_eq]
    have h1 : Tendsto (fun n ↦ -(1 / schottkyParam (n + 1)) * (55 : ℝ))
        atTop (𝓝 (-(0 : ℝ) * 55)) :=
      (tendsto_const_nhds.div_atTop hp_top).neg.mul_const _
    have h2 : Tendsto
        (fun n ↦ (3 + 2 * schottkyParam (n + 1) / (schottkyParam (n + 1) ^ 2 + 1)) * (17 / 4 : ℝ))
        atTop (𝓝 ((3 + 0) * (17 / 4))) :=
      (tendsto_const_nhds.add hfrac_lim).mul_const _
    have hsum := h1.add h2
    rwa [show -(0 : ℝ) * 55 + (3 + 0) * (17 / 4) = 51 / 4 by norm_num] at hsum
  have hB_mem (n : ℕ) : (B n : PSL(2, ℝ)) ∈ schottkyGroup := by
    rw [hB_def, QuotientGroup.mk_mul]
    exact schottkyGroup.mul_mem (inv_hMat_mem_schottkyGroup (n + 1)) (hMat_mem_schottkyGroup 0)
  have hB_hom (n : ℕ) :
      schottkyHom ((FreeGroup.of (n + 1))⁻¹ * FreeGroup.of 0) = (B n : PSL(2, ℝ)) := by
    rw [map_mul, map_inv, schottkyHom_of, schottkyHom_of, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul]
  have hB_ne (n : ℕ) : (B n : PSL(2, ℝ)) ≠ 1 := by
    intro h1
    rw [← hB_hom, ← map_one schottkyHom] at h1
    have hfg := schottkyHom_injective h1
    have heq : (FreeGroup.of (n + 1) : FreeGroup ℕ) = FreeGroup.of 0 := inv_mul_eq_one.mp hfg
    exact Nat.succ_ne_zero n (FreeGroup.of_injective heq)
  have hB_inj : Function.Injective (fun n ↦ (B n : PSL(2, ℝ)) • UpperHalfPlane.I) := by
    intro m n hmn
    have hact :
        ((⟨(B n : PSL(2, ℝ)), hB_mem n⟩⁻¹ * ⟨(B m : PSL(2, ℝ)), hB_mem m⟩ :
          schottkyGroup) : PSL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
      dsimp only at hmn
      change ((B n : PSL(2, ℝ)))⁻¹ • (((B m : PSL(2, ℝ))) • UpperHalfPlane.I) = UpperHalfPlane.I
      rw [hmn, inv_smul_smul]
    have h1 := congrArg Subtype.val
      (free_action_schottkyGroup
        (⟨(B n : PSL(2, ℝ)), hB_mem n⟩⁻¹ * ⟨(B m : PSL(2, ℝ)), hB_mem m⟩) UpperHalfPlane.I hact)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, inv_mul_eq_one] at h1
    change (B n : PSL(2, ℝ)) = (B m : PSL(2, ℝ)) at h1
    rw [← hB_hom, ← hB_hom] at h1
    have hfg := schottkyHom_injective h1.symm
    have hinv : (FreeGroup.of (m + 1) : FreeGroup ℕ)⁻¹ = (FreeGroup.of (n + 1))⁻¹ :=
      mul_right_cancel hfg
    exact Nat.succ.inj (FreeGroup.of_injective (inv_injective hinv))
  have hB_im (n : ℕ) :
      1 / 200 ≤ (((B n : PSL(2, ℝ))) • UpperHalfPlane.I).im ∧
        (((B n : PSL(2, ℝ))) • UpperHalfPlane.I).im ≤ 1 / 64 := by
    rw [im_smul_eq_one_div_sq]
    rcases hB10_bounds n with ⟨hc_lo, hc_hi⟩
    rcases hB11_bounds n with ⟨hd_lo, hd_hi⟩
    have hden_lo : 64 ≤ B n 1 0 ^ 2 + B n 1 1 ^ 2 := by nlinarith
    have hden_hi : B n 1 0 ^ 2 + B n 1 1 ^ 2 ≤ 200 := by nlinarith
    exact ⟨one_div_le_one_div_of_le (by positivity) hden_hi,
      one_div_le_one_div_of_le (by positivity) hden_lo⟩
  have hB_re : Tendsto (fun n ↦ |((B n : PSL(2, ℝ)) • UpperHalfPlane.I).re|) atTop atTop := by
    rw [tendsto_atTop] at hB00_top ⊢
    intro R
    filter_upwards [hB00_top (R + 1)] with n hn
    rcases hB10_bounds n with ⟨hc_lo, hc_hi⟩
    rcases hB11_bounds n with ⟨hd_lo, hd_hi⟩
    have hb10_pos : 0 < B n 1 0 := by linarith
    have hc_ne : B n 1 0 ≠ 0 := hb10_pos.ne'
    have hdiff := re_sub_div_eq_of_one_zero_ne_zero (B n) hc_ne
    have herr_le : |B n 1 1 / (B n 1 0 * (B n 1 0 ^ 2 + B n 1 1 ^ 2))| ≤ 1 := by
      have hden : 32 ≤ B n 1 0 * (B n 1 0 ^ 2 + B n 1 1 ^ 2) := by nlinarith
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]
      linarith
    have hdiv_ge : |B n 0 0| ≤ |B n 0 0 / B n 1 0| := by
      rw [abs_div, abs_of_pos hb10_pos, le_div_iff₀ hb10_pos]
      nlinarith [abs_nonneg (B n 0 0)]
    have htri : |B n 0 0 / B n 1 0| ≤
        |B n 0 0 / B n 1 0 - ((B n : PSL(2, ℝ)) • UpperHalfPlane.I).re| +
          |((B n : PSL(2, ℝ)) • UpperHalfPlane.I).re| := by
      simpa [sub_add_cancel] using
        abs_add_le (B n 0 0 / B n 1 0 - ((B n : PSL(2, ℝ)) • UpperHalfPlane.I).re)
          ((B n : PSL(2, ℝ)) • UpperHalfPlane.I).re
    rw [hdiff] at htri
    linarith
  have hB_I :
      Tendsto (fun n ↦ upperHalfPlaneToSphere ((B n : PSL(2, ℝ)) • UpperHalfPlane.I))
        atTop (𝓝 (∞ : OnePoint ℂ)) := by
    apply tendsto_upperHalfPlaneToSphere_of_norm_atTop
    rw [tendsto_atTop] at hB_re ⊢
    intro R
    filter_upwards [hB_re R] with n hn
    have hle : |((B n : PSL(2, ℝ)) • UpperHalfPlane.I).re| ≤
        ‖(((B n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ := by
      simpa [UpperHalfPlane.coe_re] using
        Complex.abs_re_le_norm (((B n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)
    linarith
  have hB_infty :
      Tendsto (fun n ↦ ((B n : PSL(2, ℝ))) • (∞ : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) := by
    rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨_, hK⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hB00_top.eventually (eventually_gt_atTop (max R 0))] with n hn
    rcases hB10_bounds n with ⟨hc_lo, hc_hi⟩
    have hb10_pos : 0 < B n 1 0 := by linarith
    rw [mk_smul_infty_eq_div hb10_pos.ne']
    left
    refine ⟨B n 0 0 / B n 1 0, fun hmem ↦ ?_, rfl⟩
    have habs : |B n 0 0| / |B n 1 0| ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR hmem
    have hdiv_ge : |B n 0 0| ≤ |B n 0 0| / |B n 1 0| := by
      rw [abs_of_pos hb10_pos, le_div_iff₀ hb10_pos]
      nlinarith [abs_nonneg (B n 0 0)]
    linarith [le_max_left R 0]
  have hB_unif : ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ,
      R < dist (geodesicLine 1 t) (((B n : PSL(2, ℝ))) • geodesicLine 1 t) := by
    intro R
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hB00_top.eventually (eventually_gt_atTop (Real.sqrt (2 * Real.cosh R + 2) + 1)))
    refine ⟨N, fun n hn t ↦ ?_⟩
    have hcosh_eq := cosh_dist_geodesicLine_one_smul (B n) t
    have ha_gt := hN n hn
    have hge_a : B n 0 0 ^ 2 / 2 ≤
        Real.cosh (dist (geodesicLine 1 t) (((B n : PSL(2, ℝ))) • geodesicLine 1 t)) := by
      rw [hcosh_eq]
      have hpos : 0 ≤ B n 0 1 ^ 2 * Real.exp (-2 * t) + B n 1 0 ^ 2 * Real.exp (2 * t) +
          B n 1 1 ^ 2 := by positivity
      linarith
    have hsq_s : Real.sqrt (2 * Real.cosh R + 2) ^ 2 = 2 * Real.cosh R + 2 :=
      Real.sq_sqrt (by have := Real.one_le_cosh R; linarith)
    have hcosh_lt : Real.cosh R <
        Real.cosh (dist (geodesicLine 1 t) (((B n : PSL(2, ℝ))) • geodesicLine 1 t)) := by
      nlinarith [sq_abs (B n 0 0), Real.sqrt_nonneg (2 * Real.cosh R + 2)]
    by_contra hle
    push Not at hle
    have hR0 : 0 ≤ R := le_trans dist_nonneg hle
    have hmon : Real.cosh (dist (geodesicLine 1 t) (((B n : PSL(2, ℝ))) • geodesicLine 1 t)) ≤
        Real.cosh R :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hR0]; exact hle)
    linarith
  exact ⟨torsionFree_schottkyGroup, fun _ hA hne ↦ no_elliptic_schottkyGroup hA hne,
    not_isGeometricallyFinite_schottkyGroup, isIrregularHorocycleOrbit_schottkyGroup,
    infty_mem_irregularLimitSet_schottkyGroup,
    rayAsymptoticFineness_schottkyGroup, B, hB_mem, hB_ne, hB_inj, hB_im, hB_I, hB_infty,
    hc_lim, hd_lim, hB00_top, hB_unif,
    tendsto_mul_atTop_of_abs_atTop_of_tendsto_ne_zero hB00_top (by norm_num) hc_lim⟩

/-- **Formal negation of Proposition 3.3 (`Minimality.tex`, Section 3)**: the universal
statement that every diverging sequence `(A_n)` in `Γ \ {1}` satisfying the conclusions of
Lemmas 3.1 and 3.2 along an infinite-fineness irregular ray `[i, ∞)` of a torsion-free
geometrically infinite Fuchsian group satisfies `c_n → 0` is false. -/
theorem proposition3_3_disproof :
    ¬ (∀ (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ],
      (∀ γ : Γ, γ ≠ 1 → orderOf γ = 0) →
      (∀ A : SL(2, ℝ), (A : PSL(2, ℝ)) ∈ Γ → (A : PSL(2, ℝ)) ≠ 1 →
        ¬Matrix.GeneralLinearGroup.IsElliptic (Matrix.SpecialLinearGroup.mapGL ℝ A)) →
      ¬IsGeometricallyFinite Γ →
      IsIrregularHorocycleOrbit Γ (unitTangentProj Γ 1) →
      (∞ : OnePoint ℝ) ∈ irregularLimitSet Γ →
      rayAsymptoticFineness Γ 1 = ⊤ →
      ∀ (m M c d : ℝ) (A : ℕ → SL(2, ℝ)),
        0 < m → m < M →
        (∀ n, ((A n : PSL(2, ℝ))) ∈ Γ) →
        (∀ n, ((A n : PSL(2, ℝ))) ≠ 1) →
        Function.Injective (fun n ↦ ((A n : PSL(2, ℝ))) • UpperHalfPlane.I) →
        (∀ n, m ≤ (((A n : PSL(2, ℝ))) • UpperHalfPlane.I).im ∧
          (((A n : PSL(2, ℝ))) • UpperHalfPlane.I).im ≤ M) →
        Tendsto (fun n ↦ upperHalfPlaneToSphere (((A n : PSL(2, ℝ))) • UpperHalfPlane.I))
          atTop (𝓝 (∞ : OnePoint ℂ)) →
        Tendsto (fun n ↦ ((A n : PSL(2, ℝ))) • (∞ : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) →
        Tendsto (fun n ↦ A n 1 0) atTop (𝓝 c) →
        Tendsto (fun n ↦ A n 1 1) atTop (𝓝 d) →
        0 < c ^ 2 + d ^ 2 →
        Tendsto (fun n ↦ |A n 0 0|) atTop atTop →
        Tendsto (fun n ↦ A n 1 0) atTop (𝓝 0)) := by
  intro hall
  have := discreteTopology_schottkyGroup
  obtain ⟨htors, hell, hgf, hirr, hinf, hfin, B, hB_mem, hB_ne, hB_inj, hB_im, hB_I, hB_infty,
    hc_lim, hd_lim, hB00_top, -, -⟩ := proposition3_3_schottky_counterexample
  have hc0 := hall schottkyGroup htors hell hgf hirr hinf hfin (1 / 200) (1 / 64) (3 / 4) (51 / 4)
    B (by norm_num) (by norm_num) hB_mem hB_ne hB_inj hB_im hB_I hB_infty hc_lim hd_lim
    (by norm_num) hB00_top
  have heq : (3 / 4 : ℝ) = 0 := tendsto_nhds_unique hc_lim hc0
  norm_num at heq

end Papers.arxiv_2512_13519
