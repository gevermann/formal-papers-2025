module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N. Bhat, Cristian Cobeli, Shuta
   Iwai, Zimeng Ye, Alexandru Zaharescu, "Twisted aughts of alternating involutions",
   arXiv:2509.17838, https://arxiv.org/abs/2509.17838v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2509_17838.LatticeApprox
public import Papers.arxiv_2509_17838.Orbits2D

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Projections of Diameters, Lattice Proportions, and Orbit Averages (Sections 8.1--8.3)

Formalization of `TheoremProjection2D` and Sections 8.1--8.3 of Bhat, Cobeli, Iwai, Ye, and
Zaharescu, *Twisted aughts of alternating involutions* (`arXiv:2509.17838v1`), under standard
Lean axioms: `unitProj` and `belongsToDiam2D_iff_unitProj_mem`, asymptotic diameter proportions
on disks (`(arctan 2 - arctan (1 / 2)) / π`), `[0, M]^2` (`1 / 2`), $\mathcal{H}(M)$ (`1 / 3`),
and `[-R, R]^2` (`1 / 4`), Section 8.2 orbit averages (`7 * √2 / 6 * M`, `7 / 6 * M`,
`14 / 3 * M`), and Section 8.3 exact orbit counts `orbitsWithPerimeter` and cumulative perimeter
averages (`T^2 / 96`, `T^3 / 144`, `2 / 3 * T`). Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2509_17838

open Asymptotics Filter MeasureTheory Set
open scoped Real Topology

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-! ### 0. Asymptotic Ratio Helpers -/

private lemma isBigO_div_sub_const_of_quadratic {ι : Type*} {l : Filter ι}
    {u v r : ι → ℝ} {a b : ℝ} (hb : b ≠ 0) (hr : Tendsto r l atTop)
    (hu : (fun x ↦ u x - a * (r x) ^ 2) =O[l] r)
    (hv : (fun x ↦ v x - b * (r x) ^ 2) =O[l] r) :
    (fun x ↦ u x / v x - a / b) =O[l] (fun x ↦ (r x)⁻¹) := by
  obtain ⟨C₁, hC₁⟩ := hu.bound; obtain ⟨C₂, hC₂⟩ := hv.bound
  set K₁ := max C₁ 0; set K₂ := max C₂ 0
  refine IsBigO.of_bound (2 * (|b| * K₁ + |a| * K₂) / b ^ 2) ?_
  filter_upwards [hC₁, hC₂, hr.eventually_ge_atTop (max 1 (2 * K₂ / |b|))] with x hx1 hx2 hrx
  have hr0 : 0 < r x := by linarith [(le_max_left _ _).trans hrx]
  have hrK : 2 * K₂ ≤ r x * |b| := by
    simpa [div_le_iff₀ (abs_pos.mpr hb)] using (le_max_right _ _).trans hrx
  simp only [Real.norm_eq_abs, abs_of_pos hr0, abs_inv] at hx1 hx2 ⊢
  have hx1' := hx1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hr0.le)
  have hx2' := hx2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hr0.le)
  have htri := abs_sub_comm (v x) (b * (r x) ^ 2) ▸ abs_sub_abs_le_abs_sub (b * (r x) ^ 2) (v x)
  rw [abs_mul, abs_sq] at htri
  have hlb : (|b| / 2) * (r x) ^ 2 ≤ |v x| := by nlinarith
  have hv0 : v x ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hlb; linarith [show 0 < (|b| / 2) * (r x) ^ 2 by positivity]
  have hnum : |b * (u x - a * (r x) ^ 2) - a * (v x - b * (r x) ^ 2)| ≤
      (|b| * K₁ + |a| * K₂) * r x := (abs_sub _ _).trans (by
    simp only [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hx1' (abs_nonneg b),
      mul_le_mul_of_nonneg_left hx2' (abs_nonneg a)])
  have hden : (b ^ 2 / 2) * (r x) ^ 2 ≤ |b * v x| := by
    rw [abs_mul, ← sq_abs]; nlinarith [mul_le_mul_of_nonneg_left hlb (abs_nonneg b)]
  rw [show u x / v x - a / b = (b * (u x - a * (r x) ^ 2) - a * (v x - b * (r x) ^ 2)) /
      (b * v x) by field_simp; ring, abs_div]
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by field_simp)

private lemma tendsto_div_const_of_isBigO_inv {ι : Type*} {l : Filter ι} {f r : ι → ℝ} {c : ℝ}
    (hr : Tendsto r l atTop) (hf : (fun x ↦ f x - c) =O[l] (fun x ↦ (r x)⁻¹)) :
    Tendsto f l (𝓝 c) := by
  simpa using (hf.trans_tendsto (tendsto_inv_atTop_zero.comp hr)).add_const c

private lemma isBigO_div_sub_linear_of_cubic {ι : Type*} {l : Filter ι} {S N r : ι → ℝ}
    {a b : ℝ} (hb : b ≠ 0) (hr : Tendsto r l atTop)
    (hS : (fun x ↦ S x - a * (r x) ^ 3) =O[l] (fun x ↦ (r x) ^ 2))
    (hN : (fun x ↦ N x - b * (r x) ^ 2) =O[l] r) :
    (fun x ↦ S x / N x - (a / b) * r x) =O[l] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := hS.bound
  have hu : (fun x ↦ S x / r x - a * (r x) ^ 2) =O[l] r := by
    refine IsBigO.of_bound (max C 0) (hC.mp <| hr.eventually_ge_atTop 1 |>.mono fun x hr1 hx ↦ ?_)
    have hr0 : 0 < r x := by linarith
    simp only [Real.norm_eq_abs, abs_sq, abs_of_pos hr0] at hx ⊢
    rw [show S x / r x - a * r x ^ 2 = (S x - a * r x ^ 3) / r x by field_simp,
      abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; nlinarith [le_max_left C 0, sq_nonneg (r x)]
  exact ((isBigO_refl r l).mul (isBigO_div_sub_const_of_quadratic hb hr hu hN)).congr'
    (hr.eventually_ge_atTop 1 |>.mono fun _ _ ↦ by dsimp only; field_simp)
    (hr.eventually_ge_atTop 1 |>.mono fun _ hx ↦ by
      dsimp only; exact mul_inv_cancel₀ (by linarith))

private lemma isBigO_quad_nat {f : ℕ → ℕ} {a b c : ℝ}
    (hf : ∀ M : ℕ, (f M : ℝ) = a * (M : ℝ) ^ 2 + b * (M : ℝ) + c) :
    (fun M : ℕ ↦ (f M : ℝ) - a * (M : ℝ) ^ 2) =O[atTop] (fun M : ℕ ↦ (M : ℝ)) :=
  IsBigO.of_bound (|b| + |c|) (eventually_ge_atTop 1 |>.mono fun M hM ↦ by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [hf, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg M), abs_le]
    have := abs_le.mp (le_refl |b|); have := abs_le.mp (le_refl |c|); constructor <;> nlinarith)

/-! ### 1a. Unit-Circle Projections and `TheoremProjection2D` -/

/-- Radial projection of `toEuclid x` onto the unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitProj (x : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := (‖toEuclid x‖⁻¹) • toEuclid x
theorem unitProj_def : unitProj = fun x : ℤ × ℤ ↦ (‖toEuclid x‖⁻¹) • toEuclid x := rfl
theorem unitProj_apply (x : ℤ × ℤ) : unitProj x = (‖toEuclid x‖⁻¹) • toEuclid x := rfl
@[simp] theorem unitProj_apply_zero (x : ℤ × ℤ) : unitProj x 0 = (x.1 : ℝ) / ‖toEuclid x‖ := by
  rw [unitProj_apply, PiLp.smul_apply, smul_eq_mul, toEuclid_apply_zero, div_eq_inv_mul]
@[simp] theorem unitProj_apply_one (x : ℤ × ℤ) : unitProj x 1 = (x.2 : ℝ) / ‖toEuclid x‖ := by
  rw [unitProj_apply, PiLp.smul_apply, smul_eq_mul, toEuclid_apply_one, div_eq_inv_mul]
theorem toEuclid_ne_zero_of_ne {x : ℤ × ℤ} (hx : x ≠ (0, 0)) : toEuclid x ≠ 0 :=
  fun h0 ↦ hx (toEuclid_injective (by simpa [toEuclid_def] using h0))
theorem unitProj_mem_sphere {x : ℤ × ℤ} (hx : x ≠ (0, 0)) :
    unitProj x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, unitProj_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (toEuclid_ne_zero_of_ne hx))
theorem unitProj_neg (x : ℤ × ℤ) : unitProj (-x.1, -x.2) = -unitProj x := by
  rw [unitProj_apply, show toEuclid (-x.1, -x.2) = -toEuclid x by
    ext i; rcases fin2_eq i with rfl | rfl <;> simp, norm_neg, smul_neg, ← unitProj_apply]

/-- Point `(cos θ, sin θ)` on the unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitCirclePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
theorem unitCirclePoint_def :
    unitCirclePoint = fun θ : ℝ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl
@[simp] theorem unitCirclePoint_apply_zero (θ : ℝ) : unitCirclePoint θ 0 = Real.cos θ := rfl
@[simp] theorem unitCirclePoint_apply_one (θ : ℝ) : unitCirclePoint θ 1 = Real.sin θ := rfl
private lemma norm_toLp2_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖WithLp.toLp 2 ![a, b]‖ = 1 := by
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b]), show ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = 1 by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simpa using h]
theorem unitCirclePoint_mem_sphere (θ : ℝ) :
    unitCirclePoint θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_toLp2_eq_one (Real.cos_sq_add_sin_sq θ))
theorem unitCirclePoint_add_pi (θ : ℝ) : unitCirclePoint (θ + Real.pi) = -unitCirclePoint θ := by
  ext i; rcases fin2_eq i with rfl | rfl <;> simp [Real.cos_add_pi, Real.sin_add_pi]
theorem hasDerivAt_unitCirclePoint (θ : ℝ) :
    HasDerivAt unitCirclePoint (WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]) θ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_pi.mpr fun i ↦ by
      rcases fin2_eq i with rfl | rfl; exacts [Real.hasDerivAt_cos θ, Real.hasDerivAt_sin θ])
theorem norm_deriv_unitCirclePoint (θ : ℝ) : ‖deriv unitCirclePoint θ‖ = 1 := by
  rw [(hasDerivAt_unitCirclePoint θ).deriv]
  exact norm_toLp2_eq_one (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq θ)
theorem arcLength_unitCirclePoint_Icc {a b : ℝ} :
    ∫ θ in a..b, ‖deriv unitCirclePoint θ‖ = b - a := by
  simp_rw [norm_deriv_unitCirclePoint]; simp

/-- Positive unit-circle arc corresponding to `[arctan (1 / 2), arctan 2]`. -/
noncomputable def unitProjArcPos : Set (EuclideanSpace ℝ (Fin 2)) :=
  unitCirclePoint '' Set.Icc (Real.arctan (1 / 2)) (Real.arctan 2)
theorem unitProjArcPos_def :
    unitProjArcPos = unitCirclePoint '' Set.Icc (Real.arctan (1 / 2)) (Real.arctan 2) := rfl
theorem mem_unitProjArcPos_iff {v : EuclideanSpace ℝ (Fin 2)} : v ∈ unitProjArcPos ↔
    ∃ θ ∈ Set.Icc (Real.arctan (1 / 2)) (Real.arctan 2), unitCirclePoint θ = v := Iff.rfl

/-- Opposite unit-circle arc corresponding to `[arctan (1 / 2) + π, arctan 2 + π]`. -/
noncomputable def unitProjArcNeg : Set (EuclideanSpace ℝ (Fin 2)) :=
  unitCirclePoint '' Set.Icc (Real.arctan (1 / 2) + Real.pi) (Real.arctan 2 + Real.pi)
theorem unitProjArcNeg_def : unitProjArcNeg =
    unitCirclePoint '' Set.Icc (Real.arctan (1 / 2) + Real.pi) (Real.arctan 2 + Real.pi) := rfl
theorem mem_unitProjArcNeg_iff {v : EuclideanSpace ℝ (Fin 2)} : v ∈ unitProjArcNeg ↔ ∃ θ ∈
    Set.Icc (Real.arctan (1 / 2) + Real.pi) (Real.arctan 2 + Real.pi),
      unitCirclePoint θ = v := Iff.rfl
theorem unitProjArcPos_subset_sphere :
    unitProjArcPos ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  fun _ ⟨θ, _, h⟩ ↦ h ▸ unitCirclePoint_mem_sphere θ
theorem unitProjArcNeg_subset_sphere :
    unitProjArcNeg ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  fun _ ⟨θ, _, h⟩ ↦ h ▸ unitCirclePoint_mem_sphere θ
theorem mem_unitProjArcNeg_iff_neg_mem_pos {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ unitProjArcNeg ↔ -v ∈ unitProjArcPos := by
  simp only [mem_unitProjArcNeg_iff, mem_unitProjArcPos_iff]
  refine ⟨fun ⟨θ, hθ, hEq⟩ ↦ ⟨θ - Real.pi, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩,
    fun ⟨θ, hθ, hnv⟩ ↦ ⟨θ + Real.pi, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩⟩
  · have h := unitCirclePoint_add_pi (θ - Real.pi); rw [sub_add_cancel, hEq] at h; rw [h, neg_neg]
  · rw [unitCirclePoint_add_pi, hnv, neg_neg]
theorem disjoint_unitProjArcPos_unitProjArcNeg : Disjoint unitProjArcPos unitProjArcNeg := by
  rw [Set.disjoint_left]; rintro v ⟨θ₁, hθ₁, h1⟩ ⟨θ₂, hθ₂, h2⟩
  have ha := Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)
  have hcos1 : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hθ₁.1], lt_of_le_of_lt hθ₁.2 (Real.arctan_lt_pi_div_two 2)⟩
  have hp : 0 < Real.cos (θ₂ - Real.pi) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hθ₂.1], by linarith [Real.arctan_lt_pi_div_two 2, hθ₂.2]⟩
  have hc := Real.cos_add_pi (θ₂ - Real.pi); rw [sub_add_cancel] at hc
  linarith [show Real.cos θ₁ = Real.cos θ₂ by
    rw [← unitCirclePoint_apply_zero θ₁, ← unitCirclePoint_apply_zero θ₂, h1, h2]]
theorem unitProjArcPos_arcLength :
    ∫ θ in (Real.arctan (1 / 2))..(Real.arctan 2), ‖deriv unitCirclePoint θ‖ =
      Real.arctan 2 - Real.arctan (1 / 2) := arcLength_unitCirclePoint_Icc
theorem unitProjArcNeg_arcLength :
    ∫ θ in (Real.arctan (1 / 2) + Real.pi)..(Real.arctan 2 + Real.pi),
      ‖deriv unitCirclePoint θ‖ = Real.arctan 2 - Real.arctan (1 / 2) := by
  rw [arcLength_unitCirclePoint_Icc]; ring
theorem arc_length_ratio_eq : (2 * (Real.arctan 2 - Real.arctan (1 / 2))) / (2 * Real.pi) =
    (Real.arctan 2 - Real.arctan (1 / 2)) / Real.pi := by field_simp

private lemma unitProj_mem_pos_of_cone {x : ℤ × ℤ} (hx : x ≠ (0, 0))
    (h1 : 0 ≤ x.1) (h2 : x.1 ≤ 2 * x.2) (h3 : x.2 ≤ 2 * x.1) : unitProj x ∈ unitProjArcPos := by
  have hx1R : (0 : ℝ) < x.1 :=
    Int.cast_pos.mpr (by by_contra; exact hx (Prod.ext (by omega) (by omega)))
  set t : ℝ := (x.2 : ℝ) / (x.1 : ℝ)
  refine mem_unitProjArcPos_iff.mpr ⟨Real.arctan t, ⟨Real.arctan_mono (by
    rw [le_div_iff₀ hx1R, one_div, inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast h2), Real.arctan_mono (by rw [div_le_iff₀ hx1R]; exact_mod_cast h3)⟩, ?_⟩
  have hnorm : ‖toEuclid x‖ = (x.1 : ℝ) * Real.sqrt (1 + t ^ 2) := by
    have hsq : ‖toEuclid x‖ ^ 2 = ((x.1 : ℝ) * Real.sqrt (1 + t ^ 2)) ^ 2 := by
      rw [toEuclid_norm_sq, mul_pow, Real.sq_sqrt (by positivity)]; dsimp [t]; field_simp
    nlinarith [norm_nonneg (toEuclid x), show 0 ≤ (x.1 : ℝ) * Real.sqrt (1 + t ^ 2) by positivity]
  have : 0 < Real.sqrt (1 + t ^ 2) := by positivity
  ext i; rcases fin2_eq i with rfl | rfl
  · rw [unitCirclePoint_apply_zero, unitProj_apply_zero, Real.cos_arctan, hnorm]; field_simp
  · rw [unitCirclePoint_apply_one, unitProj_apply_one, Real.sin_arctan, hnorm]
    dsimp [t]; field_simp

private lemma cone_of_unitProj_mem_pos {x : ℤ × ℤ} (hx : x ≠ (0, 0))
    (hmem : unitProj x ∈ unitProjArcPos) : 0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1 := by
  rcases mem_unitProjArcPos_iff.mp hmem with ⟨θ, hθ, hEq⟩
  have hI : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2), Real.pi_pos, hθ.1],
     lt_of_le_of_lt hθ.2 (Real.arctan_lt_pi_div_two 2)⟩
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hI
  have hn : 0 < ‖toEuclid x‖ := norm_pos_iff.mpr (toEuclid_ne_zero_of_ne hx)
  have hx1R : (x.1 : ℝ) = ‖toEuclid x‖ * Real.cos θ := by
    have h0 := congrArg (· 0) hEq; rw [unitCirclePoint_apply_zero, unitProj_apply_zero,
      eq_div_iff hn.ne'] at h0; linarith
  have hx2R : (x.2 : ℝ) = ‖toEuclid x‖ * Real.sin θ := by
    have h1 := congrArg (· 1) hEq; rw [unitCirclePoint_apply_one, unitProj_apply_one,
      eq_div_iff hn.ne'] at h1; linarith
  have htan : Real.tan θ = (x.2 : ℝ) / (x.1 : ℝ) := by
    rw [Real.tan_eq_sin_div_cos, hx1R, hx2R]; field_simp
  have htan_lb : (1 / 2 : ℝ) ≤ Real.tan θ := (Real.tan_arctan (1 / 2)).symm.trans_le
    (Real.strictMonoOn_tan.monotoneOn
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hI hθ.1)
  have htan_ub : Real.tan θ ≤ 2 := (Real.strictMonoOn_tan.monotoneOn hI
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hθ.2).trans_eq
    (Real.tan_arctan 2)
  have hx1_pos : (0 : ℝ) < x.1 := by rw [hx1R]; positivity
  rw [htan, le_div_iff₀ hx1_pos] at htan_lb; rw [htan, div_le_iff₀ hx1_pos] at htan_ub
  exact ⟨by exact_mod_cast hx1_pos.le, by exact_mod_cast (by linarith : (x.1 : ℝ) ≤ 2 * x.2),
    by exact_mod_cast (by linarith : (x.2 : ℝ) ≤ 2 * x.1)⟩

/-- Exact unit-circle characterization of `belongsToDiam2D`. -/
theorem belongsToDiam2D_iff_unitProj_mem {x : ℤ × ℤ} (hx : x ≠ (0, 0)) :
    belongsToDiam2D x ↔ unitProj x ∈ unitProjArcPos ∪ unitProjArcNeg := by
  have hne : (-x.1, -x.2) ≠ (0, 0) := fun h ↦
    hx (by rcases Prod.ext_iff.mp h with ⟨h1, h2⟩; exact Prod.ext (by omega) (by omega))
  rw [belongsToDiam2D_iff]; constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨_, _, _⟩)
    · exact Or.inl (unitProj_mem_pos_of_cone hx h1 h2 h3)
    · exact Or.inr (mem_unitProjArcNeg_iff_neg_mem_pos.mpr (unitProj_neg x ▸
        unitProj_mem_pos_of_cone hne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)))
  · rintro (hpos | hneg)
    · exact Or.inl (cone_of_unitProj_mem_pos hx hpos)
    · have hc := cone_of_unitProj_mem_pos hne
        (unitProj_neg x ▸ mem_unitProjArcNeg_iff_neg_mem_pos.mp hneg)
      dsimp at hc; exact Or.inr ⟨by omega, by omega, by omega⟩

/-! ### 1b. Disk, Box, Hexagon, and Symmetric Box Diameter Proportions -/

/-- Lattice points in `diskLattice R` that belong to the Euclidean diameter of their orbit. -/
noncomputable def diskDiamSet (R : ℝ) : Finset (ℤ × ℤ) := (diskLattice R).filter fun x ↦
  (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∨ (x.1 ≤ 0 ∧ 2 * x.1 ≤ x.2 ∧ 2 * x.2 ≤ x.1)
theorem diskDiamSet_def : diskDiamSet = fun R : ℝ ↦ (diskLattice R).filter fun x ↦
    (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∨ (x.1 ≤ 0 ∧ 2 * x.1 ≤ x.2 ∧ 2 * x.2 ≤ x.1) := rfl
theorem mem_diskDiamSet_iff {R : ℝ} {x : ℤ × ℤ} :
    x ∈ diskDiamSet R ↔ x ∈ diskLattice R ∧ belongsToDiam2D x := by
  simp only [diskDiamSet, Finset.mem_filter, belongsToDiam2D_iff]

theorem isBigO_card_diskDiamSet_sub : (fun R : ℝ ↦ ((diskDiamSet R).card : ℝ) -
    (Real.arctan 2 - Real.arctan (1 / 2)) * R ^ 2) =O[Filter.atTop] id := by
  let S (R : ℝ) := latticeInSector R (-1, 2) (2, -1)
  let neg : ℤ × ℤ → ℤ × ℤ := fun p ↦ (-p.1, -p.2)
  have hc (x : ℤ × ℤ) : (0 ≤ (-1 : ℝ) * x.1 + 2 * x.2 ∧ 0 ≤ (2 : ℝ) * x.1 + (-1 : ℝ) * x.2)
      ↔ 0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1 := by exact_mod_cast (by omega :
    (0 ≤ (-1 : ℤ) * x.1 + 2 * x.2 ∧ 0 ≤ 2 * x.1 + (-1) * x.2) ↔
      0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1)
  have himg (R : ℝ) (x : ℤ × ℤ) : x ∈ (S R).image neg ↔ 0 ≤ R ∧
      (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 ≤ R ^ 2 ∧ x.1 ≤ 0 ∧ 2 * x.1 ≤ x.2 ∧ 2 * x.2 ≤ x.1 := by
    simp only [Finset.mem_image, mem_latticeInSector_iff, hc, S]
    refine ⟨fun ⟨p, hp, hEq⟩ ↦ ?_, fun ⟨hR, hn, _⟩ ↦ ⟨(-x.1, -x.2),
      ⟨hR, by simpa using hn, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
      Prod.ext (neg_neg x.1) (neg_neg x.2)⟩⟩
    subst hEq; dsimp [neg]; exact ⟨hp.1, by simpa using hp.2.1, by omega, by omega, by omega⟩
  have hun (R : ℝ) : diskDiamSet R = S R ∪ (S R).image neg := by
    ext x; simp only [mem_diskDiamSet_iff, belongsToDiam2D_iff, Finset.mem_union,
      mem_latticeInSector_iff, mem_diskLattice_iff, hc, himg, S]; tauto
  have hint (R : ℝ) (hR : 0 ≤ R) : S R ∩ (S R).image neg = {(0, 0)} := by
    ext x; simp only [Finset.mem_inter, mem_latticeInSector_iff, hc, himg, Finset.mem_singleton,
      S]
    exact ⟨fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (by omega) (by omega),
      fun h ↦ by subst h; norm_num [hR]⟩
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =O[Filter.atTop] id := IsBigO.of_bound 1
    (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR ↦ by
      simp [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R), hR])
  refine ((isBigO_card_latticeInSector_sub_volume (-1, 2) (2, -1)).const_mul_left 2 |>.sub
    h1).congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_) EventuallyEq.rfl
  have huc := Finset.card_union_add_card_inter (S R) ((S R).image neg)
  rw [← hun R, hint R hR, Finset.card_singleton, Finset.card_image_of_injective _ fun _ _ h ↦ by
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩; dsimp [neg] at h1 h2
    exact Prod.ext (neg_inj.mp h1) (neg_inj.mp h2)] at huc
  have hz : ((diskDiamSet R).card : ℝ) + 1 = 2 * ((S R).card : ℝ) :=
    by exact_mod_cast huc.trans (two_mul _).symm
  dsimp only; rw [volume_real_rayDiskSector_proj2D hR]; linarith

/-- Limit probability `(arctan 2 - arctan (1 / 2)) / π` on Euclidean disks. -/
theorem theorem_projection_2D_prob :
    (fun R : ℝ ↦ ((diskDiamSet R).card : ℝ) / ((diskLattice R).card : ℝ) -
      (Real.arctan 2 - Real.arctan (1 / 2)) / Real.pi) =O[Filter.atTop] (fun R ↦ R⁻¹) :=
  isBigO_div_sub_const_of_quadratic Real.pi_ne_zero tendsto_id
    isBigO_card_diskDiamSet_sub isBigO_card_diskLattice_sub_pi_mul_sq
theorem tendsto_projection_2D_prob :
    Tendsto (fun R : ℝ ↦ ((diskDiamSet R).card : ℝ) / ((diskLattice R).card : ℝ))
      Filter.atTop (𝓝 ((Real.arctan 2 - Real.arctan (1 / 2)) / Real.pi)) :=
  tendsto_div_const_of_isBigO_inv tendsto_id theorem_projection_2D_prob

/-- Lattice points in `[0, M]^2 ∩ ℤ^2`. -/
def boxLattice (M : ℕ) : Finset (ℤ × ℤ) := Finset.Icc 0 (M : ℤ) ×ˢ Finset.Icc 0 (M : ℤ)
theorem boxLattice_def :
    boxLattice = fun M : ℕ ↦ Finset.Icc 0 (M : ℤ) ×ˢ Finset.Icc 0 (M : ℤ) := rfl
theorem mem_boxLattice_iff {M : ℕ} {x : ℤ × ℤ} : x ∈ boxLattice M ↔ inBox2D M x := by
  simp only [boxLattice, Finset.mem_product, Finset.mem_Icc, inBox2D_iff, and_assoc]
theorem card_boxLattice_eq (M : ℕ) : (boxLattice M).card = (M + 1) ^ 2 := by
  rw [boxLattice_def, Finset.card_product, Int.card_Icc,
    show ((M : ℤ) + 1 - 0).toNat = M + 1 by omega, sq]
theorem isBigO_card_boxLattice_sub : (fun M : ℕ ↦ ((boxLattice M).card : ℝ) - (M : ℝ) ^ 2)
    =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  simpa using isBigO_quad_nat (f := fun M ↦ (boxLattice M).card) (a := 1) (b := 2) (c := 1)
    fun M ↦ by rw [card_boxLattice_eq]; push_cast; ring

/-- Lattice points in `[0, M]^2 ∩ ℤ^2` belonging to the Euclidean diameter of their orbit. -/
def boxDiamSet (M : ℕ) : Finset (ℤ × ℤ) := (boxLattice M).filter fun x ↦
  (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∨ (x.1 ≤ 0 ∧ 2 * x.1 ≤ x.2 ∧ 2 * x.2 ≤ x.1)
theorem boxDiamSet_def : boxDiamSet = fun M : ℕ ↦ (boxLattice M).filter fun x ↦
    (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∨ (x.1 ≤ 0 ∧ 2 * x.1 ≤ x.2 ∧ 2 * x.2 ≤ x.1) := rfl
theorem mem_boxDiamSet_iff {M : ℕ} {x : ℤ × ℤ} :
    x ∈ boxDiamSet M ↔ x ∈ boxLattice M ∧ belongsToDiam2D x := by
  simp only [boxDiamSet, Finset.mem_filter, belongsToDiam2D_iff]
theorem boxDiamSet_eq_filter_inFundCone2D (M : ℕ) :
    boxDiamSet M = (boxLattice M).filter (fun x ↦ 0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) := by
  ext x; simp only [mem_boxDiamSet_iff, belongsToDiam2D_iff, mem_boxLattice_iff, inBox2D_iff,
    Finset.mem_filter]
  exact ⟨fun ⟨hbx, h⟩ ↦ ⟨hbx, h.elim id fun _ ↦ ⟨by omega, by omega, by omega⟩⟩,
    fun ⟨hbx, h⟩ ↦ ⟨hbx, Or.inl h⟩⟩

private lemma sum_Icc_zero_real_eq (M : ℕ) :
    ∑ a ∈ Finset.Icc 0 M, (a : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  rw [show Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) by ext; simp; omega,
    Finset.sum_insert (by simp), Nat.cast_zero, zero_add, sum_Icc_real_eq]

private lemma sum_boxDiamSet_eq (M : ℕ) (f : ℤ × ℤ → ℝ) (hf : ∀ x, f (Prod.swap x) = f x) :
    ∑ x ∈ boxDiamSet M, f x =
      2 * ∑ a ∈ Finset.Icc 0 M, ∑ b ∈ Finset.Icc ((a + 1) / 2) a, f (a, b) -
        ∑ k ∈ Finset.Icc 0 M, f ((k : ℤ), (k : ℤ)) := by
  let L : Finset (ℤ × ℤ) := (Finset.Icc 0 M).biUnion fun a : ℕ ↦
    (Finset.Icc ((a + 1) / 2) a).image fun b : ℕ ↦ ((a : ℤ), (b : ℤ))
  have hL {x y : ℤ} : (x, y) ∈ L ↔ 0 ≤ x ∧ x ≤ M ∧ x ≤ 2 * y ∧ y ≤ x := by
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, L]
    refine ⟨fun ⟨a, _, b, _, hEq⟩ ↦ ?_, fun _ ↦ ⟨x.toNat, ⟨Nat.zero_le _, by omega⟩, y.toNat,
      ⟨by omega, by omega⟩, Prod.ext (by omega) (by omega)⟩⟩
    rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩; exact ⟨by omega, by omega, by omega, by omega⟩
  have hswap {x y : ℤ} : (x, y) ∈ L.image Prod.swap ↔ (y, x) ∈ L :=
    ⟨fun h ↦ let ⟨⟨c, d⟩, hL, hE⟩ := Finset.mem_image.mp h
      by dsimp only [Prod.swap] at hE; rcases Prod.ext_iff.mp hE with ⟨rfl, rfl⟩; exact hL,
     fun h ↦ Finset.mem_image.mpr ⟨(y, x), h, rfl⟩⟩
  have hun : boxDiamSet M = L ∪ L.image Prod.swap := by
    ext ⟨a, b⟩; simp only [boxDiamSet_eq_filter_inFundCone2D, Finset.mem_filter,
      mem_boxLattice_iff, inBox2D_iff, Finset.mem_union, hswap, hL]; omega
  have hint :
      L ∩ L.image Prod.swap = (Finset.Icc 0 M).image (fun k : ℕ ↦ ((k : ℤ), (k : ℤ))) := by
    ext ⟨a, b⟩; simp only [Finset.mem_inter, hswap, hL, Finset.mem_image, Finset.mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨a.toNat, ⟨Nat.zero_le _, by omega⟩, Prod.ext (by omega) (by omega)⟩,
      fun ⟨k, _, hEq⟩ ↦ by rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩; omega⟩
  have hsumL : ∑ x ∈ L, f x =
      ∑ a ∈ Finset.Icc 0 M, ∑ b ∈ Finset.Icc ((a + 1) / 2) a, f (a, b) := by
    rw [Finset.sum_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
      exact hab (Int.ofNat.inj (Prod.ext_iff.mp h2).1.symm))]
    exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_image fun _ _ _ _ h ↦ Int.ofNat.inj (Prod.ext_iff.mp h).2
  have hsu := Finset.sum_union_inter (s₁ := L) (s₂ := L.image Prod.swap) (f := f)
  rw [← hun, hint, Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_inj.mp h),
    Finset.sum_congr rfl (fun x _ ↦ hf x),
    Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj (Prod.ext_iff.mp h).1), hsumL] at hsu
  linarith

theorem isBigO_card_boxDiamSet_sub : (fun M : ℕ ↦ ((boxDiamSet M).card : ℝ) - (M : ℝ) ^ 2 / 2)
    =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  refine IsBigO.of_bound 3 (eventually_ge_atTop 1 |>.mono fun M hM ↦ ?_)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs := sum_boxDiamSet_eq M (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.sub_zero] at hs
  have hbd (a : ℕ) : (a : ℝ) ≤ 2 * ((a + 1 - (a + 1) / 2 : ℕ) : ℝ) ∧
      2 * ((a + 1 - (a + 1) / 2 : ℕ) : ℝ) ≤ (a : ℝ) + 2 :=
    ⟨by exact_mod_cast (by omega : (a : ℤ) ≤ 2 * ((a + 1 - (a + 1) / 2 : ℕ) : ℤ)),
     by exact_mod_cast (by omega : 2 * ((a + 1 - (a + 1) / 2 : ℕ) : ℤ) ≤ a + 2)⟩
  have hlb := Finset.sum_le_sum (s := Finset.Icc 0 M) fun a _ ↦ (hbd a).1
  have hub := Finset.sum_le_sum (s := Finset.Icc 0 M) fun a _ ↦ (hbd a).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Icc_zero_real_eq, Finset.sum_const,
    nsmul_eq_mul, Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one] at hlb hub
  push_cast at hs
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg M), hs, abs_le]
  constructor <;> linarith

theorem isBigO_prob_boxDiamSet :
    (fun M : ℕ ↦ ((boxDiamSet M).card : ℝ) / ((boxLattice M).card : ℝ) - 1 / 2) =O[Filter.atTop]
      (fun M : ℕ ↦ (M : ℝ)⁻¹) :=
  (isBigO_div_sub_const_of_quadratic (r := fun M : ℕ ↦ (M : ℝ)) (a := 1 / 2) (b := 1)
    (by norm_num) tendsto_natCast_atTop_atTop
    (isBigO_card_boxDiamSet_sub.congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      EventuallyEq.rfl) (by simpa using isBigO_card_boxLattice_sub)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
theorem tendsto_prob_boxDiamSet :
    Tendsto (fun M : ℕ ↦ ((boxDiamSet M).card : ℝ) / ((boxLattice M).card : ℝ))
      Filter.atTop (𝓝 (1 / 2 : ℝ)) :=
  tendsto_div_const_of_isBigO_inv tendsto_natCast_atTop_atTop isBigO_prob_boxDiamSet

/-- Symmetric lattice square `[-R, R]^2 ∩ ℤ^2`. -/
def symBoxLattice (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)
theorem symBoxLattice_def : symBoxLattice = fun R : ℕ ↦
    Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ) := rfl
@[simp] theorem mem_symBoxLattice_iff {R : ℕ} {x : ℤ × ℤ} :
    x ∈ symBoxLattice R ↔ |x.1| ≤ R ∧ |x.2| ≤ R := by
  simp [symBoxLattice, Finset.mem_product, Finset.mem_Icc, abs_le]
theorem card_symBoxLattice_eq (R : ℕ) : (symBoxLattice R).card = (2 * R + 1) ^ 2 := by
  rw [symBoxLattice_def, Finset.card_product, Int.card_Icc,
    show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega, sq]
theorem isBigO_card_symBoxLattice_sub :
    (fun R : ℕ ↦ ((symBoxLattice R).card : ℝ) - 4 * (R : ℝ) ^ 2) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ)) :=
  isBigO_quad_nat (f := fun R ↦ (symBoxLattice R).card) (a := 4) (b := 4) (c := 1) fun R ↦ by
    rw [card_symBoxLattice_eq]; push_cast; ring

/-- Lattice points in the hexagon $\mathcal{H}(M) \cap \mathbb{Z}^2$. -/
def hexLattice (M : ℕ) : Finset (ℤ × ℤ) :=
  (symBoxLattice M).filter (fun x ↦ |x.1 - x.2| ≤ (M : ℤ))
theorem hexLattice_def :
    hexLattice = fun M : ℕ ↦ (symBoxLattice M).filter (fun x ↦ |x.1 - x.2| ≤ (M : ℤ)) := rfl
theorem mem_hexLattice_iff {M : ℕ} {x : ℤ × ℤ} : x ∈ hexLattice M ↔ inHexagonH M x := by
  simp only [hexLattice, Finset.mem_filter, mem_symBoxLattice_iff, inHexagonH_iff, and_assoc]

theorem card_hexLattice_eq (M : ℕ) : (hexLattice M).card = 3 * M ^ 2 + 3 * M + 1 := by
  let U : Finset (ℤ × ℤ) := (Finset.Icc 1 M).biUnion fun a : ℕ ↦
    (Finset.Icc (-(M : ℤ)) ((a : ℤ) - M - 1)).image fun b ↦ ((a : ℤ), b)
  have hU {x y : ℤ} : (x, y) ∈ U ↔ 1 ≤ x ∧ x ≤ M ∧ -(M : ℤ) ≤ y ∧ y ≤ x - M - 1 := by
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, U]
    refine ⟨fun ⟨_, _, _, _, hEq⟩ ↦ ?_,
      fun _ ↦ ⟨x.toNat, ⟨by omega, by omega⟩, y, ⟨by omega, by omega⟩, Prod.ext (by omega) rfl⟩⟩
    rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩; omega
  have hswap {x y : ℤ} : (x, y) ∈ U.image Prod.swap ↔ (y, x) ∈ U :=
    ⟨fun h ↦ let ⟨⟨c, d⟩, hU, hE⟩ := Finset.mem_image.mp h
      by dsimp only [Prod.swap] at hE; rcases Prod.ext_iff.mp hE with ⟨rfl, rfl⟩; exact hU,
     fun h ↦ Finset.mem_image.mpr ⟨(y, x), h, rfl⟩⟩
  have hU_card : 2 * U.card = M * (M + 1) := by
    have hu : U.card = ∑ a ∈ Finset.Icc 1 M, a := by
      rw [Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
        exact hab (Int.ofNat.inj (Prod.ext_iff.mp h2).1.symm))]
      exact Finset.sum_congr rfl fun a ha ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Int.card_Icc]
        rw [Finset.mem_Icc] at ha; omega
    exact Nat.cast_inj (R := ℝ).mp (by push_cast [hu]; rw [sum_Icc_real_eq]; ring)
  have hdecomp : symBoxLattice M \ hexLattice M = U ∪ U.image Prod.swap := by
    ext ⟨x, y⟩; simp only [Finset.mem_sdiff, mem_symBoxLattice_iff, mem_hexLattice_iff,
      inHexagonH_iff, Finset.mem_union, hswap, hU, abs_le]; omega
  have hdisj : Disjoint U (U.image Prod.swap) := Finset.disjoint_left.mpr fun ⟨x, y⟩ hx hy ↦ by
    rw [hswap] at hy; rw [hU] at hx hy; omega
  have hsub : hexLattice M ⊆ symBoxLattice M := fun x hx ↦
    mem_symBoxLattice_iff.mpr ⟨(mem_hexLattice_iff.mp hx).1, (mem_hexLattice_iff.mp hx).2.1⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [hdecomp, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
    (fun _ _ h ↦ Prod.swap_inj.mp h), card_symBoxLattice_eq] at hcard
  nlinarith

theorem isBigO_card_hexLattice_sub : (fun M : ℕ ↦ ((hexLattice M).card : ℝ) - 3 * (M : ℝ) ^ 2)
    =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ)) :=
  isBigO_quad_nat (f := fun M ↦ (hexLattice M).card) (a := 3) (b := 3) (c := 1) fun M ↦ by
    rw [card_hexLattice_eq]; push_cast; ring

/-- Lattice points in $\mathcal{H}(M) \cap \mathbb{Z}^2$ on the Euclidean diameter of their
orbit. -/
def hexDiamSet (M : ℕ) : Finset (ℤ × ℤ) := (hexLattice M).filter fun x ↦
  (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∨ (x.1 ≤ 0 ∧ 2 * x.1 ≤ x.2 ∧ 2 * x.2 ≤ x.1)
theorem hexDiamSet_def : hexDiamSet = fun M : ℕ ↦ (hexLattice M).filter fun x ↦
    (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∨ (x.1 ≤ 0 ∧ 2 * x.1 ≤ x.2 ∧ 2 * x.2 ≤ x.1) := rfl
theorem mem_hexDiamSet_iff {M : ℕ} {x : ℤ × ℤ} :
    x ∈ hexDiamSet M ↔ x ∈ hexLattice M ∧ belongsToDiam2D x := by
  simp only [hexDiamSet, Finset.mem_filter, belongsToDiam2D_iff]

theorem card_hexDiamSet_eq (M : ℕ) : (hexDiamSet M).card = 2 * (boxDiamSet M).card - 1 := by
  let neg : ℤ × ℤ → ℤ × ℤ := fun p ↦ (-p.1, -p.2)
  have hneg_mem (x : ℤ × ℤ) : x ∈ (boxDiamSet M).image neg ↔ neg x ∈ boxDiamSet M :=
    ⟨fun h ↦ let ⟨p, hp, hEq⟩ := Finset.mem_image.mp h; by subst hEq; simpa [neg] using hp,
     fun h ↦ Finset.mem_image.mpr ⟨neg x, h, Prod.ext (neg_neg x.1) (neg_neg x.2)⟩⟩
  have hun : hexDiamSet M = boxDiamSet M ∪ (boxDiamSet M).image neg := by
    ext ⟨a, b⟩; simp only [mem_hexDiamSet_iff, mem_hexLattice_iff, inHexagonH_iff,
      belongsToDiam2D_iff, Finset.mem_union, hneg_mem, mem_boxDiamSet_iff, mem_boxLattice_iff,
      inBox2D_iff, abs_le, neg]; omega
  have hint : boxDiamSet M ∩ (boxDiamSet M).image neg = {(0, 0)} := by
    ext ⟨a, b⟩; simp only [Finset.mem_inter, hneg_mem, mem_boxDiamSet_iff, mem_boxLattice_iff,
      inBox2D_iff, belongsToDiam2D_iff, Finset.mem_singleton, Prod.ext_iff, neg]; omega
  have huc := Finset.card_union_add_card_inter (boxDiamSet M) ((boxDiamSet M).image neg)
  rw [← hun, hint, Finset.card_singleton, Finset.card_image_of_injective _ (fun _ _ h ↦ by
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩; dsimp [neg] at h1 h2
    exact Prod.ext (neg_inj.mp h1) (neg_inj.mp h2))] at huc
  omega

theorem isBigO_card_hexDiamSet_sub : (fun M : ℕ ↦ ((hexDiamSet M).card : ℝ) - (M : ℝ) ^ 2)
    =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  have h1 : (fun _ : ℕ ↦ (1 : ℝ)) =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ)) :=
    IsBigO.of_bound 1 (eventually_ge_atTop 1 |>.mono fun M hM ↦ by
      rw [Real.norm_of_nonneg zero_le_one, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg M)]
      exact_mod_cast hM)
  refine ((isBigO_card_boxDiamSet_sub.const_mul_left 2).sub h1).congr'
    (Eventually.of_forall fun M ↦ ?_) EventuallyEq.rfl
  have : 1 ≤ (boxDiamSet M).card :=
    Finset.card_pos.mpr ⟨(0, 0), by simp [boxDiamSet, boxLattice]⟩
  have hz : ((hexDiamSet M).card : ℝ) + 1 = 2 * ((boxDiamSet M).card : ℝ) := by
    exact_mod_cast
      (by rw [card_hexDiamSet_eq]; omega : (hexDiamSet M).card + 1 = 2 * (boxDiamSet M).card)
  dsimp only; linarith

theorem isBigO_prob_hexDiamSet :
    (fun M : ℕ ↦ ((hexDiamSet M).card : ℝ) / ((hexLattice M).card : ℝ) - 1 / 3) =O[Filter.atTop]
      (fun M : ℕ ↦ (M : ℝ)⁻¹) :=
  isBigO_div_sub_const_of_quadratic (r := fun M : ℕ ↦ (M : ℝ)) (a := 1) (b := 3)
    (by norm_num) tendsto_natCast_atTop_atTop (by simpa using isBigO_card_hexDiamSet_sub)
    isBigO_card_hexLattice_sub
theorem tendsto_prob_hexDiamSet :
    Tendsto (fun M : ℕ ↦ ((hexDiamSet M).card : ℝ) / ((hexLattice M).card : ℝ))
      Filter.atTop (𝓝 (1 / 3 : ℝ)) :=
  tendsto_div_const_of_isBigO_inv tendsto_natCast_atTop_atTop isBigO_prob_hexDiamSet

/-- Lattice points in `[-R, R]^2 ∩ ℤ^2` belonging to the Euclidean diameter of their orbit. -/
def symBoxDiamSet (R : ℕ) : Finset (ℤ × ℤ) := (symBoxLattice R).filter fun x ↦
  (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∨ (x.1 ≤ 0 ∧ 2 * x.1 ≤ x.2 ∧ 2 * x.2 ≤ x.1)
theorem symBoxDiamSet_def : symBoxDiamSet = fun R : ℕ ↦ (symBoxLattice R).filter fun x ↦
    (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∨ (x.1 ≤ 0 ∧ 2 * x.1 ≤ x.2 ∧ 2 * x.2 ≤ x.1) := rfl
theorem mem_symBoxDiamSet_iff {R : ℕ} {x : ℤ × ℤ} :
    x ∈ symBoxDiamSet R ↔ x ∈ symBoxLattice R ∧ belongsToDiam2D x := by
  simp only [symBoxDiamSet, Finset.mem_filter, belongsToDiam2D_iff]
theorem symBoxDiamSet_eq_hexDiamSet (R : ℕ) : symBoxDiamSet R = hexDiamSet R := by
  ext x; simp only [mem_symBoxDiamSet_iff, mem_symBoxLattice_iff, mem_hexDiamSet_iff,
    mem_hexLattice_iff, inHexagonH_iff, belongsToDiam2D_iff, abs_le]
  exact ⟨fun ⟨⟨hx, hy⟩, h⟩ ↦ ⟨⟨hx, hy, by rcases h with h | h <;> omega⟩, h⟩,
    fun ⟨⟨hx, hy, _⟩, h⟩ ↦ ⟨⟨hx, hy⟩, h⟩⟩
theorem isBigO_card_symBoxDiamSet_sub : (fun R : ℕ ↦ ((symBoxDiamSet R).card : ℝ) - (R : ℝ) ^ 2)
    =O[Filter.atTop] (fun R : ℕ ↦ (R : ℝ)) := by
  simpa [symBoxDiamSet_eq_hexDiamSet] using isBigO_card_hexDiamSet_sub
theorem isBigO_prob_symBoxDiamSet :
    (fun R : ℕ ↦ ((symBoxDiamSet R).card : ℝ) / ((symBoxLattice R).card : ℝ) - 1 / 4)
      =O[Filter.atTop] (fun R : ℕ ↦ (R : ℝ)⁻¹) :=
  isBigO_div_sub_const_of_quadratic (r := fun R : ℕ ↦ (R : ℝ)) (a := 1) (b := 4)
    (by norm_num) tendsto_natCast_atTop_atTop (by simpa using isBigO_card_symBoxDiamSet_sub)
    isBigO_card_symBoxLattice_sub
theorem tendsto_prob_symBoxDiamSet :
    Tendsto (fun R : ℕ ↦ ((symBoxDiamSet R).card : ℝ) / ((symBoxLattice R).card : ℝ))
      Filter.atTop (𝓝 (1 / 4 : ℝ)) :=
  tendsto_div_const_of_isBigO_inv tendsto_natCast_atTop_atTop isBigO_prob_symBoxDiamSet

/-! ### 2. Average Diameter, Side Length, and Perimeter on `[0, M]^2` (Section 8.2) -/

/-- Distinct orbits generated by points in `[0, M]^2 ∩ ℤ^2`. -/
def distinctOrbitsBox (M : ℕ) : Finset (Finset (ℤ × ℤ)) := (boxLattice M).image orbit2D
theorem distinctOrbitsBox_def :
    distinctOrbitsBox = fun M : ℕ ↦ (boxLattice M).image orbit2D := rfl
theorem mem_distinctOrbitsBox_iff {M : ℕ} {o : Finset (ℤ × ℤ)} :
    o ∈ distinctOrbitsBox M ↔ ∃ x ∈ boxLattice M, orbit2D x = o := Finset.mem_image

/-- Distinct orbits generated by points in the hexagon $\mathcal{H}(M) \cap \mathbb{Z}^2$. -/
def distinctOrbitsHex (M : ℕ) : Finset (Finset (ℤ × ℤ)) := (hexLattice M).image orbit2D
theorem distinctOrbitsHex_def :
    distinctOrbitsHex = fun M : ℕ ↦ (hexLattice M).image orbit2D := rfl
theorem distinctOrbitsHex_eq_distinctOrbitsBox (M : ℕ) :
    distinctOrbitsHex M = distinctOrbitsBox M := by
  ext o; simp only [distinctOrbitsHex_def, distinctOrbitsBox_def, Finset.mem_image,
    mem_hexLattice_iff, mem_boxLattice_iff]
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun ⟨x, hx, hEq⟩ ↦ ?_⟩
  · obtain ⟨y, ⟨hy, hyc, hyH⟩, _⟩ := existsUnique_inFundCone2D_of_inHexagonH hx
    rw [inFundCone2D_iff] at hyc; rw [inHexagonH_iff, abs_le, abs_le] at hyH
    exact ⟨y, (inBox2D_iff M y).mpr ⟨hyc.1, hyH.1.2, by omega, hyH.2.1.2⟩,
      hEq ▸ orbit2D_eq_of_mem hy⟩
  · rw [inBox2D_iff] at hx; exact ⟨x, (inHexagonH_iff M x).mpr
      ⟨abs_le.mpr ⟨by omega, hx.2.1⟩, abs_le.mpr ⟨by omega, hx.2.2.2⟩, abs_le.mpr ⟨by omega,
        by omega⟩⟩, hEq⟩

private lemma orbit2D_injOn_inFundCone2D : Set.InjOn orbit2D {x : ℤ × ℤ | inFundCone2D x} :=
  fun x hx y hy hEq ↦ (existsUnique_inFundCone2D y).unique ⟨hEq ▸ mem_orbit2D_self x, hx⟩
    ⟨mem_orbit2D_self y, hy⟩
private lemma distinctOrbitsBox_eq_image_boxDiamSet (M : ℕ) :
    distinctOrbitsBox M = (boxDiamSet M).image orbit2D := by
  ext o; simp only [distinctOrbitsBox_def, boxDiamSet_eq_filter_inFundCone2D, Finset.mem_image,
    Finset.mem_filter, mem_boxLattice_iff]
  refine ⟨fun ⟨x, hx, ho⟩ ↦ ?_, fun ⟨x, ⟨hx, _⟩, ho⟩ ↦ ⟨x, hx, ho⟩⟩
  obtain ⟨y, ⟨hy, hyc, hyB⟩, _⟩ := existsUnique_inFundCone2D_of_inBox2D hx
  exact ⟨y, ⟨hyB, (inFundCone2D_iff y).mp hyc⟩, ho ▸ orbit2D_eq_of_mem hy⟩
theorem card_distinctOrbitsBox_eq (M : ℕ) : (distinctOrbitsBox M).card = (boxDiamSet M).card := by
  rw [distinctOrbitsBox_eq_image_boxDiamSet, Finset.card_image_of_injOn]
  intro x hx y hy hEq
  rw [Finset.mem_coe, boxDiamSet_eq_filter_inFundCone2D, Finset.mem_filter] at hx hy
  exact orbit2D_injOn_inFundCone2D ((inFundCone2D_iff x).mpr hx.2)
    ((inFundCone2D_iff y).mpr hy.2) hEq
theorem isBigO_card_distinctOrbitsBox :
    (fun M : ℕ ↦ ((distinctOrbitsBox M).card : ℝ) - (M : ℝ) ^ 2 / 2) =O[Filter.atTop]
      (fun M : ℕ ↦ (M : ℝ)) := by
  simpa [card_distinctOrbitsBox_eq] using isBigO_card_boxDiamSet_sub

/-- Taxicab perimeter of a finite orbit `o` (equals `perimeter2D x` when `o = orbit2D x`). -/
def orbitPerimeter2D (o : Finset (ℤ × ℤ)) : ℕ := o.sum perimeter2D / o.card
theorem orbitPerimeter2D_def :
    orbitPerimeter2D = fun o : Finset (ℤ × ℤ) ↦ o.sum perimeter2D / o.card := rfl
theorem orbitPerimeter2D_orbit2D (x : ℤ × ℤ) : orbitPerimeter2D (orbit2D x) = perimeter2D x := by
  rw [orbitPerimeter2D_def]; dsimp only
  rw [show (orbit2D x).sum perimeter2D = (orbit2D x).card * perimeter2D x by
    rw [Finset.sum_congr rfl fun _ hy ↦ perimeter2D_eq_of_mem hy, Finset.sum_const, smul_eq_mul],
    Nat.mul_div_cancel_left _ (Finset.card_pos.mpr (orbit2D_nonempty x))]

/-- Average Euclidean diameter of the distinct orbits with a node in `[0, M]^2 ∩ ℤ^2`. -/
noncomputable def avgDiamBox (M : ℕ) : ℝ :=
  (∑ o ∈ distinctOrbitsBox M, Metric.diam (toEuclid '' (o : Set (ℤ × ℤ)))) /
    ((distinctOrbitsBox M).card : ℝ)
theorem avgDiamBox_def : avgDiamBox = fun M : ℕ ↦ (∑ o ∈ distinctOrbitsBox M,
    Metric.diam (toEuclid '' (o : Set (ℤ × ℤ)))) / ((distinctOrbitsBox M).card : ℝ) := rfl

/-- Average bounding-box side length of distinct orbits in `[0, M]^2 ∩ ℤ^2`. -/
noncomputable def avgSideBox (M : ℕ) : ℝ :=
  (∑ o ∈ distinctOrbitsBox M,
    if hne : o.Nonempty then ((o.sup' hne Prod.fst - o.inf' hne Prod.fst).natAbs : ℝ) else 0) /
      ((distinctOrbitsBox M).card : ℝ)
theorem avgSideBox_def : avgSideBox = fun M : ℕ ↦ (∑ o ∈ distinctOrbitsBox M,
    if hne : o.Nonempty then ((o.sup' hne Prod.fst - o.inf' hne Prod.fst).natAbs : ℝ) else 0) /
      ((distinctOrbitsBox M).card : ℝ) := rfl

/-- Average taxicab perimeter of distinct orbits in `[0, M]^2 ∩ ℤ^2`. -/
noncomputable def avgPerimBox (M : ℕ) : ℝ :=
  (∑ o ∈ distinctOrbitsBox M, (orbitPerimeter2D o : ℝ)) / ((distinctOrbitsBox M).card : ℝ)
theorem avgPerimBox_def : avgPerimBox = fun M : ℕ ↦ (∑ o ∈ distinctOrbitsBox M,
    (orbitPerimeter2D o : ℝ)) / ((distinctOrbitsBox M).card : ℝ) := rfl

private lemma orbitBoxSide2D_eq_add_of_inFundCone2D {x : ℤ × ℤ} (hx : inFundCone2D x) :
    (orbitBoxSide2D x : ℝ) = (x.1 : ℝ) + (x.2 : ℝ) := by
  rw [inFundCone2D_iff] at hx; rw [orbitBoxSide2D_apply,
    show max (max (x.1 + x.2).natAbs (x.1 - 2 * x.2).natAbs) (x.2 - 2 * x.1).natAbs =
      (x.1 + x.2).natAbs by omega, ← Int.cast_natCast,
    show ((x.1 + x.2).natAbs : ℤ) = x.1 + x.2 by omega, Int.cast_add]

private lemma perimeter2D_eq_four_add_of_inFundCone2D {x : ℤ × ℤ} (hx : inFundCone2D x) :
    (perimeter2D x : ℤ) = 4 * (x.1 + x.2) := by
  have hp : perimeter2D x = 4 * orbitBoxSide2D x := by
    rw [perimeter2D_apply, ← two_mul_orbitBoxSide2D_eq_semiPerimeter2D]; ring
  have hs : (orbitBoxSide2D x : ℝ) = (x.1 : ℝ) + (x.2 : ℝ) :=
    orbitBoxSide2D_eq_add_of_inFundCone2D hx
  exact_mod_cast (by push_cast [hp, hs]; ring : (perimeter2D x : ℝ) = 4 * ((x.1 : ℝ) + x.2))

private lemma abs_sum_lowerTri_row_sub (a : ℕ) :
    |∑ b ∈ Finset.Icc ((a + 1) / 2) a, ((a : ℝ) + (b : ℝ)) - (7 / 8 : ℝ) * (a : ℝ) ^ 2| ≤
      4 * (a : ℝ) + 1 := by
  by_cases ha0 : a = 0
  · subst ha0; norm_num
  · set u := (a + 1) / 2; set v := u - 1
    have hsumB : ∑ b ∈ Finset.Icc u a, (b : ℝ) =
        (a : ℝ) * ((a : ℝ) + 1) / 2 - (v : ℝ) * ((v : ℝ) + 1) / 2 := by
      have h := Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega) (s₁ := Finset.Icc 1 v) (s₂ := Finset.Icc u a)
        (f := fun b : ℕ ↦ (b : ℝ))
      rw [show Finset.Icc 1 v ∪ Finset.Icc u a = Finset.Icc 1 a by
        ext; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
        sum_Icc_real_eq, sum_Icc_real_eq] at h; linarith
    have hcard : ((Finset.Icc u a).card : ℝ) = (a : ℝ) - (v : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : ((a + 1 - u : ℕ) : ℤ) = (a : ℤ) - (v : ℤ))
    have hbd : (0 : ℝ) ≤ (a : ℝ) - 2 * v ∧ (a : ℝ) - 2 * v ≤ 2 ∧ (0 : ℝ) ≤ v ∧ (v : ℝ) ≤ a := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ (a : ℤ) - 2 * v ∧ (a : ℤ) - 2 * v ≤ 2 ∧
        (0 : ℤ) ≤ v ∧ (v : ℤ) ≤ a)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hsumB,
      show ((a : ℝ) - v) * a + ((a : ℝ) * (a + 1) / 2 - (v : ℝ) * (v + 1) / 2) -
        (7 / 8 : ℝ) * a ^ 2 = ((a : ℝ) - 2 * v) * (5 * a + 2 * v) / 8 + ((a : ℝ) - v) / 2 by ring,
      abs_le]; constructor <;> nlinarith

private lemma isBigO_sum_boxDiamSet_sub : (fun M : ℕ ↦
    (∑ x ∈ boxDiamSet M, ((x.1 + x.2 : ℤ) : ℝ)) - (7 / 12 : ℝ) * (M : ℝ) ^ 3)
      =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ) ^ 2) := by
  refine IsBigO.of_bound 24 (eventually_ge_atTop 1 |>.mono fun M hM ↦ ?_)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs := sum_boxDiamSet_eq M (fun x ↦ ((x.1 + x.2 : ℤ) : ℝ)) fun x ↦ by simp [add_comm]
  simp only [Int.cast_add, Int.cast_natCast] at hs
  set S₁ := ∑ a ∈ Finset.Icc 0 M, ∑ b ∈ Finset.Icc ((a + 1) / 2) a, ((a : ℝ) + (b : ℝ))
  set S₂ := ∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ 2
  have hdiag : ∑ k ∈ Finset.Icc 0 M, ((k : ℝ) + (k : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) := by
    simp only [← two_mul, ← Finset.mul_sum, sum_Icc_zero_real_eq]; ring
  have hsq0 : ∑ a ∈ Finset.Icc 0 M, (a : ℝ) ^ 2 = S₂ := by
    rw [show Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) by ext; simp; omega,
      Finset.sum_insert (by simp)]; simp [S₂]
  have hrow : |S₁ - (7 / 8 : ℝ) * S₂| ≤ 10 * (M : ℝ) ^ 2 := by
    rw [← hsq0, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hle := (Finset.abs_sum_le_sum_abs _ (Finset.Icc 0 M)).trans
      (Finset.sum_le_sum fun a _ ↦ abs_sum_lowerTri_row_sub a)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Icc_zero_real_eq] at hle
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.sub_zero, Nat.cast_add,
      Nat.cast_one] at hle; nlinarith
  have hsq : |(7 / 8 : ℝ) * S₂ - (7 / 24 : ℝ) * (M : ℝ) ^ 3| ≤ (M : ℝ) ^ 2 := by
    rw [show (7 / 8 : ℝ) * S₂ - (7 / 24 : ℝ) * (M : ℝ) ^ 3 = (7 / 8 : ℝ) * (S₂ - (M : ℝ) ^ 3 / 3)
      by ring, abs_mul, abs_of_nonneg (by norm_num)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
      (abs_sum_Icc_sq_real_sub_le M)
  rw [hdiag] at hs
  simp only [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), Int.cast_add]
  rw [hs, show 2 * S₁ - (M : ℝ) * ((M : ℝ) + 1) - 7 / 12 * (M : ℝ) ^ 3 =
      2 * (S₁ - 7 / 8 * S₂) + 2 * (7 / 8 * S₂ - 7 / 24 * (M : ℝ) ^ 3) - M * (M + 1) by ring,
    abs_le]; rw [abs_le] at hrow hsq; constructor <;> nlinarith

private lemma isBigO_avgBox_of_eq {f : Finset (ℤ × ℤ) → ℝ} (c : ℝ)
    (hf : ∀ x : ℤ × ℤ, inFundCone2D x → f (orbit2D x) = c * ((x.1 + x.2 : ℤ) : ℝ)) :
    (fun M : ℕ ↦ (∑ o ∈ distinctOrbitsBox M, f o) / ((distinctOrbitsBox M).card : ℝ) -
      (7 * c / 6) * (M : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) := by
  have hS : (fun M : ℕ ↦ ∑ o ∈ distinctOrbitsBox M, f o - (7 * c / 12) * (M : ℝ) ^ 3)
      =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ) ^ 2) := by
    refine (isBigO_sum_boxDiamSet_sub.const_mul_left c).congr'
      (Eventually.of_forall fun M ↦ ?_) EventuallyEq.rfl
    have heq :
        ∑ o ∈ distinctOrbitsBox M, f o = c * ∑ x ∈ boxDiamSet M, ((x.1 + x.2 : ℤ) : ℝ) := by
      rw [distinctOrbitsBox_eq_image_boxDiamSet, Finset.sum_image (fun x hx y hy hEq ↦ by
        rw [Finset.mem_coe, boxDiamSet_eq_filter_inFundCone2D, Finset.mem_filter] at hx hy
        exact orbit2D_injOn_inFundCone2D ((inFundCone2D_iff x).mpr hx.2)
          ((inFundCone2D_iff y).mpr hy.2) hEq), Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx ↦ hf x ((inFundCone2D_iff x).mpr (by
        rw [boxDiamSet_eq_filter_inFundCone2D, Finset.mem_filter] at hx; exact hx.2))
    dsimp only; rw [heq]; ring
  refine (isBigO_div_sub_linear_of_cubic (r := fun M : ℕ ↦ (M : ℝ)) (a := 7 * c / 12) (b := 1 / 2)
    (by norm_num) tendsto_natCast_atTop_atTop hS (isBigO_card_distinctOrbitsBox.congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

theorem isBigO_avgDiamBox :
    (fun M : ℕ ↦ avgDiamBox M - (7 * Real.sqrt 2 / 6) * (M : ℝ)) =O[Filter.atTop]
      (fun _ ↦ (1 : ℝ)) := by
  simpa [avgDiamBox_def] using isBigO_avgBox_of_eq (Real.sqrt 2)
    (f := fun o ↦ Metric.diam (toEuclid '' (o : Set (ℤ × ℤ)))) fun x hx ↦ by
      rw [metricDiam_orbit2D_eq, diam2D_apply, orbitBoxSide2D_eq_add_of_inFundCone2D hx,
        Int.cast_add]

theorem isBigO_avgSideBox :
    (fun M : ℕ ↦ avgSideBox M - (7 / 6 : ℝ) * (M : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) := by
  simpa [avgSideBox_def] using isBigO_avgBox_of_eq 1
    (f := fun o ↦ if hne : o.Nonempty then
      ((o.sup' hne Prod.fst - o.inf' hne Prod.fst).natAbs : ℝ) else 0) fun x hx ↦ by
      split_ifs with hne
      · rw [orbit2D_fst_span, orbitBoxSide2D_eq_add_of_inFundCone2D hx, Int.cast_add, one_mul]
      · exact absurd (orbit2D_nonempty x) hne

theorem isBigO_avgPerimBox :
    (fun M : ℕ ↦ avgPerimBox M - (14 / 3 : ℝ) * (M : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) := by
  simpa [avgPerimBox_def, show (7 : ℝ) * 4 / 6 = 14 / 3 by norm_num] using isBigO_avgBox_of_eq 4
    (f := fun o ↦ (orbitPerimeter2D o : ℝ)) fun x hx ↦ by
      rw [orbitPerimeter2D_orbit2D, ← Int.cast_natCast (perimeter2D x),
        perimeter2D_eq_four_add_of_inFundCone2D hx]; push_cast; ring

/-! ### 3. Orbits of a Given Perimeter (`SectionAughtsGraphics`) -/

/-- Set of distinct 2D orbits of exact taxicab perimeter `X`. -/
def orbitsWithPerimeter (X : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  ((Finset.Icc 0 (X : ℤ) ×ˢ Finset.Icc 0 (X : ℤ)).filter (fun x ↦
    (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∧ perimeter2D x = X)).image orbit2D
theorem orbitsWithPerimeter_def : orbitsWithPerimeter = fun X : ℕ ↦
    ((Finset.Icc 0 (X : ℤ) ×ˢ Finset.Icc 0 (X : ℤ)).filter (fun x ↦
      (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∧ perimeter2D x = X)).image orbit2D := rfl
theorem mem_orbitsWithPerimeter_iff {X : ℕ} {o : Finset (ℤ × ℤ)} :
    o ∈ orbitsWithPerimeter X ↔ ∃ x : ℤ × ℤ, o = orbit2D x ∧ perimeter2D x = X := by
  simp only [orbitsWithPerimeter, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc]
  refine ⟨fun ⟨x, ⟨_, _, hp⟩, hE⟩ ↦ ⟨x, hE.symm, hp⟩, fun ⟨x, hx, hp⟩ ↦ ?_⟩
  obtain ⟨y, ⟨hy, hyc⟩, _⟩ := existsUnique_inFundCone2D x
  have hyp : perimeter2D y = X := (perimeter2D_eq_of_mem hy).trans hp
  have hside : 4 * (y.1 + y.2) = (X : ℤ) :=
    (perimeter2D_eq_four_add_of_inFundCone2D hyc).symm.trans (by exact_mod_cast hyp)
  rw [inFundCone2D_iff] at hyc
  exact ⟨y, ⟨⟨⟨hyc.1, by omega⟩, ⟨by omega, by omega⟩⟩, hyc, hyp⟩, hx ▸ orbit2D_eq_of_mem hy⟩
theorem card_orbitsWithPerimeter_of_not_dvd {X : ℕ} (hX : ¬ 4 ∣ X) :
    (orbitsWithPerimeter X).card = 0 :=
  Finset.card_eq_zero.mpr <| Finset.eq_empty_iff_forall_notMem.mpr fun _ ho ↦
    let ⟨x, _, hp⟩ := mem_orbitsWithPerimeter_iff.mp ho; hX (hp ▸ four_dvd_perimeter2D x)

theorem card_orbitsWithPerimeter_nat_of_dvd {X : ℕ} (hX : 4 ∣ X) :
    (orbitsWithPerimeter X).card = X / 6 + 1 - (X + 11) / 12 := by
  rcases hX with ⟨M, rfl⟩
  have hset : ((Finset.Icc 0 ((4 * M : ℕ) : ℤ) ×ˢ Finset.Icc 0 ((4 * M : ℕ) : ℤ)).filter
      (fun x ↦ (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) ∧ perimeter2D x = 4 * M)) =
      (Finset.Icc ((4 * M + 11) / 12) (4 * M / 6)).image fun a : ℕ ↦ ((a : ℤ), (M : ℤ) - a) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image]
    refine ⟨fun ⟨_, hc, hp⟩ ↦ ?_, fun ⟨a, _, hEq⟩ ↦ ?_⟩
    · have := perimeter2D_eq_four_add_of_inFundCone2D ((inFundCone2D_iff (x, y)).mpr hc)
      exact ⟨x.toNat, by omega, Prod.ext (by omega) (by omega)⟩
    · rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
      have hc : inFundCone2D ((a : ℤ), (M : ℤ) - a) := ⟨by omega, by omega, by omega⟩
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hc, Nat.cast_inj (R := ℤ).mp
        ((perimeter2D_eq_four_add_of_inFundCone2D hc).trans (by dsimp only; push_cast; ring))⟩
  rw [orbitsWithPerimeter_def, Finset.card_image_of_injOn (fun x hx y hy hEq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    exact orbit2D_injOn_inFundCone2D ((inFundCone2D_iff x).mpr hx.2.1)
      ((inFundCone2D_iff y).mpr hy.2.1) hEq), hset, Finset.card_image_of_injective _
    (fun _ _ h ↦ Int.ofNat.inj (Prod.ext_iff.mp h).1), Nat.card_Icc]

theorem card_orbitsWithPerimeter_of_dvd {X : ℕ} (hX : 4 ∣ X) :
    ((orbitsWithPerimeter X).card : ℤ) =
      Int.floor ((X : ℚ) / 6) - Int.ceil ((X : ℚ) / 12) + 1 := by
  have hfl : Int.floor ((X : ℚ) / 6) = ((X / 6 : ℕ) : ℤ) := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : ((X / 6 : ℕ) : ℤ) * 6 ≤ X)),
     (div_lt_iff₀ (by norm_num)).mpr
       (by exact_mod_cast (by omega : (X : ℤ) < (((X / 6 : ℕ) : ℤ) + 1) * 6))⟩
  have hcl : Int.ceil ((X : ℚ) / 12) = (((X + 11) / 12 : ℕ) : ℤ) := Int.ceil_eq_iff.mpr
    ⟨(lt_div_iff₀ (by norm_num)).mpr
       (by exact_mod_cast (by omega : ((((X + 11) / 12 : ℕ) : ℤ) - 1) * 12 < (X : ℤ))),
     (div_le_iff₀ (by norm_num)).mpr
       (by exact_mod_cast (by omega : (X : ℤ) ≤ (((X + 11) / 12 : ℕ) : ℤ) * 12))⟩
  rw [card_orbitsWithPerimeter_nat_of_dvd hX, hfl, hcl]; omega
theorem card_orbitsWithPerimeter_100 : (orbitsWithPerimeter 100).card = 8 := by
  rw [card_orbitsWithPerimeter_nat_of_dvd (by decide)]
theorem card_orbitsWithPerimeter_96 : (orbitsWithPerimeter 96).card = 9 := by
  rw [card_orbitsWithPerimeter_nat_of_dvd (by decide)]

/-- Number of distinct 2D orbits with perimeter at most `T` (`N_{o(x), P}(T)`). -/
def countOrbitsLePerimeter (T : ℕ) : ℕ := ∑ X ∈ Finset.Icc 0 T, (orbitsWithPerimeter X).card
theorem countOrbitsLePerimeter_def :
    countOrbitsLePerimeter = fun T : ℕ ↦ ∑ X ∈ Finset.Icc 0 T, (orbitsWithPerimeter X).card := rfl
@[simp] theorem countOrbitsLePerimeter_apply (T : ℕ) :
    countOrbitsLePerimeter T = ∑ X ∈ Finset.Icc 0 T, (orbitsWithPerimeter X).card := rfl

/-- Total perimeter sum over distinct 2D orbits with perimeter at most `T` (`S_{o(x), P}(T)`). -/
noncomputable def sumPerimetersLe (T : ℕ) : ℝ :=
  ∑ X ∈ Finset.Icc 0 T, (X : ℝ) * ((orbitsWithPerimeter X).card : ℝ)
theorem sumPerimetersLe_def : sumPerimetersLe = fun T : ℕ ↦
    ∑ X ∈ Finset.Icc 0 T, (X : ℝ) * ((orbitsWithPerimeter X).card : ℝ) := rfl
@[simp] theorem sumPerimetersLe_apply (T : ℕ) :
    sumPerimetersLe T = ∑ X ∈ Finset.Icc 0 T, (X : ℝ) * ((orbitsWithPerimeter X).card : ℝ) := rfl

/-- Average perimeter of distinct 2D orbits with perimeter at most `T` (`Av_{o(x), P}(T)`). -/
noncomputable def avgPerimeterLe (T : ℕ) : ℝ := sumPerimetersLe T / (countOrbitsLePerimeter T : ℝ)
theorem avgPerimeterLe_def :
    avgPerimeterLe = fun T : ℕ ↦ sumPerimetersLe T / (countOrbitsLePerimeter T : ℝ) := rfl
theorem avgPerimeterLe_apply (T : ℕ) :
    avgPerimeterLe T = sumPerimetersLe T / (countOrbitsLePerimeter T : ℝ) := rfl

private lemma abs_card_orbitsWithPerimeter_four_mul_sub (Y : ℕ) :
    |((orbitsWithPerimeter (4 * Y)).card : ℝ) - (Y : ℝ) / 3| ≤ 1 := by
  rw [card_orbitsWithPerimeter_nat_of_dvd ⟨Y, rfl⟩]
  have hR := And.imp (Int.cast_le (R := ℝ).mpr) (Int.cast_le (R := ℝ).mpr)
    (by omega : (Y : ℤ) - 3 ≤ 3 * ((4 * Y / 6 + 1 - (4 * Y + 11) / 12 : ℕ) : ℤ) ∧
      3 * ((4 * Y / 6 + 1 - (4 * Y + 11) / 12 : ℕ) : ℤ) ≤ (Y : ℤ) + 3)
  push_cast at hR; rw [abs_le]; constructor <;> linarith

private lemma sum_Icc_filter_four_dvd {α : Type*} [AddCommMonoid α] (T : ℕ) (f : ℕ → α)
    (hf : ∀ X : ℕ, ¬ 4 ∣ X → f X = 0) :
    ∑ X ∈ Finset.Icc 0 T, f X = ∑ Y ∈ Finset.Icc 0 (T / 4), f (4 * Y) := by
  rw [← Finset.sum_filter_of_ne (p := fun X ↦ 4 ∣ X) (fun X _ h ↦ by_contra fun hn ↦ h (hf X hn)),
    show (Finset.Icc 0 T).filter (4 ∣ ·) = (Finset.Icc 0 (T / 4)).image (4 * ·) by
      ext X; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨Y, _⟩⟩ ↦ ⟨Y, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨Y, _, hEq⟩ ↦ ⟨⟨by omega, by omega⟩, ⟨Y, hEq.symm⟩⟩⟩,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

private lemma nat_div_four_bounds (T : ℕ) :
    (T : ℝ) = 4 * ((T / 4 : ℕ) : ℝ) + ((T % 4 : ℕ) : ℝ) ∧ 0 ≤ ((T / 4 : ℕ) : ℝ) ∧
      0 ≤ ((T % 4 : ℕ) : ℝ) ∧ ((T % 4 : ℕ) : ℝ) ≤ 3 :=
  ⟨by exact_mod_cast (by omega : T = 4 * (T / 4) + T % 4), Nat.cast_nonneg _, Nat.cast_nonneg _,
    Nat.cast_le.mpr (by omega : T % 4 ≤ 3)⟩

theorem isBigO_countOrbitsLePerimeter :
    (fun T : ℕ ↦ (countOrbitsLePerimeter T : ℝ) - (T : ℝ) ^ 2 / 96) =O[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ)) := by
  refine IsBigO.of_bound 3 (eventually_ge_atTop 1 |>.mono fun T hT ↦ ?_)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set K : ℝ := ((T / 4 : ℕ) : ℝ); set r : ℝ := ((T % 4 : ℕ) : ℝ)
  obtain ⟨hTdiv, hK0, hr0, hr3⟩ := nat_div_four_bounds T
  have herr : |(countOrbitsLePerimeter T : ℝ) - K * (K + 1) / 6| ≤ K + 1 := by
    rw [countOrbitsLePerimeter_apply, Nat.cast_sum, sum_Icc_filter_four_dvd T _ fun X h ↦
        by simp [card_orbitsWithPerimeter_of_not_dvd h],
      show K * (K + 1) / 6 = ∑ Y ∈ Finset.Icc 0 (T / 4), (Y : ℝ) / 3 by
        rw [← Finset.sum_div, sum_Icc_zero_real_eq]; ring, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Y _ ↦
      abs_card_orbitsWithPerimeter_four_mul_sub Y).trans_eq (by simp [Nat.card_Icc, K]))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg T), abs_le]
  rw [abs_le] at herr; constructor <;> nlinarith

theorem isBigO_sumPerimetersLe :
    (fun T : ℕ ↦ sumPerimetersLe T - (T : ℝ) ^ 3 / 144) =O[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ 2) := by
  refine IsBigO.of_bound 4 (eventually_ge_atTop 1 |>.mono fun T hT ↦ ?_)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set K : ℝ := ((T / 4 : ℕ) : ℝ); set r : ℝ := ((T % 4 : ℕ) : ℝ)
  set M₃ : ℝ := (2 / 9 : ℝ) * K * (K + 1) * (2 * K + 1)
  obtain ⟨hTdiv, hK0, hr0, hr3⟩ := nat_div_four_bounds T
  have hmain : ∑ Y ∈ Finset.Icc 0 (T / 4), (4 / 3 : ℝ) * (Y : ℝ) ^ 2 = M₃ := by
    rw [← Finset.mul_sum, show Finset.Icc 0 (T / 4) = insert 0 (Finset.Icc 1 (T / 4)) by
      ext; simp; omega, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow two_ne_zero,
      zero_add, sum_Icc_sq_real_eq]; dsimp [K, M₃]; ring
  have herr : |sumPerimetersLe T - M₃| ≤ 4 * (K * (K + 1) / 2) := by
    rw [sumPerimetersLe_apply, sum_Icc_filter_four_dvd T _ fun X h ↦
        by simp [card_orbitsWithPerimeter_of_not_dvd h],
      ← hmain, ← Finset.sum_sub_distrib, ← sum_Icc_zero_real_eq (T / 4), Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Y _ ↦ ?_)
    rw [show (((4 * Y : ℕ) : ℝ)) * ((orbitsWithPerimeter (4 * Y)).card : ℝ) -
        (4 / 3 : ℝ) * (Y : ℝ) ^ 2 = (4 * (Y : ℝ)) *
        (((orbitsWithPerimeter (4 * Y)).card : ℝ) - (Y : ℝ) / 3) by push_cast; ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_card_orbitsWithPerimeter_four_mul_sub Y)
  have herr_main : |M₃ - (T : ℝ) ^ 3 / 144| ≤ 2 * (T : ℝ) ^ 2 := by
    rw [show M₃ - (T : ℝ) ^ 3 / 144 = (2 / 3 - r / 3) * K ^ 2 + (2 / 9 - r ^ 2 / 12) * K -
      r ^ 3 / 144 by dsimp [M₃]; rw [hTdiv]; ring, abs_le]
    have hr2 : r ^ 2 ≤ 9 := by nlinarith
    have hr3p : r ^ 3 ≤ 27 := by nlinarith
    constructor <;> nlinarith [sq_nonneg K, sq_nonneg (T : ℝ),
      mul_nonneg (show 0 ≤ 3 - r by linarith) (sq_nonneg K),
      mul_nonneg (show 0 ≤ 9 - r ^ 2 by linarith) hK0]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [abs_sub_le (sumPerimetersLe T) M₃ ((T : ℝ) ^ 3 / 144)]

theorem isBigO_avgPerimeterLe :
    (fun T : ℕ ↦ avgPerimeterLe T - (2 / 3 : ℝ) * (T : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) :=
  (isBigO_div_sub_linear_of_cubic (r := fun T : ℕ ↦ (T : ℝ)) (a := 1 / 144) (b := 1 / 96)
    (by norm_num) tendsto_natCast_atTop_atTop
    (isBigO_sumPerimetersLe.congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      EventuallyEq.rfl) (isBigO_countOrbitsLePerimeter.congr' (Eventually.of_forall fun _ ↦ by
        dsimp only; ring) EventuallyEq.rfl)).congr' (Eventually.of_forall fun _ ↦ by
    dsimp only [avgPerimeterLe]; ring) EventuallyEq.rfl

end Papers.arxiv_2509_17838
