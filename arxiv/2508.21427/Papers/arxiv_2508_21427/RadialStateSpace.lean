module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Defs.Basic

import Mathlib.Topology.Order.OrderClosed

/-!
# Radial State Space, Transformations, and Momentum Flux

Formalization of the 1D radial admissible sets, forward/inverse state transformations
(`\eqref{statetrans}`, `\eqref{inverse_statetrans}`), velocity map
(`\eqref{eq:velocity_transformation}`), and radial momentum flux (`\eqref{cdefinition}`) from
Section 4.2 (`lines 809–840`) of Ferdinand Thein and Hendrik Ranocha, *Computing
Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with Entropy-Stable
Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Radial state spaces and transformations**: `radPrimSet`, `radConsSet`, `convex_radPrimSet`,
  `nonempty_radPrimSet`, `convex_radConsSet`, `nonempty_radConsSet`, `radTheta`, `radThetaInv`,
  `radPrimConsEquiv`, `radSpeedV`, `radUFromV`, `radSpeedEquiv`, `radMomentumFluxC`,
  `radMomentumFluxC_eq_prim`, `radMomentumFluxC_pos_of_mem`,
  `sub_radMomentumFluxC_eq_two_mul_pressure`, `radMomentumFluxC_lt_fst`,
  `abs_add_radMomentumFluxC_div_lt`, `abs_sub_radMomentumFluxC_div_lt`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 4.2
  (`lines 809–840`): `\eqref{statetrans}`, `\eqref{inverse_statetrans}`,
  `\eqref{eq:velocity_transformation}`, `\eqref{cdefinition}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped Topology

/-! ### 1. Radial State Space, Transformations, and Momentum Flux -/

section RadialStateSpace

/-- Admissible set of 1D radial primitive states `{(p, u) : 0 < p}`. -/
def radPrimSet : Set (ℝ × ℝ) := {q | 0 < q.1}
theorem radPrimSet_def : radPrimSet = {q | 0 < q.1} := rfl
@[simp, grind =] theorem mem_radPrimSet {q : ℝ × ℝ} : q ∈ radPrimSet ↔ 0 < q.1 := Iff.rfl

/-- Admissible set of 1D radial conserved states `{(a, b) : |b| < a}`. -/
def radConsSet : Set (ℝ × ℝ) := {w | |w.2| < w.1}
theorem radConsSet_def : radConsSet = {w | |w.2| < w.1} := rfl
@[simp, grind =] theorem mem_radConsSet {w : ℝ × ℝ} : w ∈ radConsSet ↔ |w.2| < w.1 := Iff.rfl

/-- The 1D radial primitive admissible set is open. -/
theorem isOpen_radPrimSet : IsOpen radPrimSet := isOpen_lt continuous_const continuous_fst

/-- The 1D radial primitive admissible set is convex. -/
theorem convex_radPrimSet : Convex ℝ radPrimSet := fun q₁ hq₁ q₂ hq₂ α β hα hβ hαβ ↦ by
  rcases eq_or_lt_of_le hα with rfl | hα'
  · have hβ1 : β = 1 := by linarith
    subst hβ1; simpa using hq₂
  · simp only [mem_radPrimSet, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [mem_radPrimSet.mp hq₁, mem_radPrimSet.mp hq₂]

/-- The 1D radial primitive admissible set is nonempty. -/
theorem nonempty_radPrimSet : radPrimSet.Nonempty := ⟨(1, 0), by simp⟩

/-- The 1D radial conserved admissible set is open. -/
theorem isOpen_radConsSet : IsOpen radConsSet := isOpen_lt continuous_snd.abs continuous_fst

/-- The 1D radial conserved admissible set is convex. -/
theorem convex_radConsSet : Convex ℝ radConsSet := fun w₁ hw₁ w₂ hw₂ α β hα hβ hαβ ↦ by
  simp only [mem_radConsSet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have htri : |α * w₁.2 + β * w₂.2| ≤ α * |w₁.2| + β * |w₂.2| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
  rcases eq_or_lt_of_le hα with rfl | hα'
  · nlinarith [mem_radConsSet.mp hw₂]
  · linarith [mul_lt_mul_of_pos_left (mem_radConsSet.mp hw₁) hα',
      mul_le_mul_of_nonneg_left (mem_radConsSet.mp hw₂).le hβ]

/-- The 1D radial conserved admissible set is nonempty. -/
theorem nonempty_radConsSet : radConsSet.Nonempty := ⟨(1, 0), by simp⟩

/-- Every `(a, b) ∈ radConsSet` has strictly positive energy `0 < a`. -/
theorem fst_pos_of_mem_radConsSet {w : ℝ × ℝ} (hw : w ∈ radConsSet) : 0 < w.1 :=
  lt_of_le_of_lt (abs_nonneg w.2) (mem_radConsSet.mp hw)

/-- Strict discriminant bound `w.1 ^ 2 < 4 * w.1 ^ 2 - 3 * w.2 ^ 2` on `radConsSet`. -/
theorem fst_sq_lt_radDiscriminant {w : ℝ × ℝ} (hw : w ∈ radConsSet) :
    w.1 ^ 2 < 4 * w.1 ^ 2 - 3 * w.2 ^ 2 := by
  have hsq : w.2 ^ 2 < w.1 ^ 2 := by
    simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg w.2)
      (fst_pos_of_mem_radConsSet hw).le).mpr (mem_radConsSet.mp hw)
  linarith

/-- Strict positivity `0 < 4 * w.1 ^ 2 - 3 * w.2 ^ 2` on `radConsSet`. -/
theorem radDiscriminant_pos_of_mem {w : ℝ × ℝ} (hw : w ∈ radConsSet) :
    0 < 4 * w.1 ^ 2 - 3 * w.2 ^ 2 :=
  lt_of_le_of_lt (sq_nonneg w.1) (fst_sq_lt_radDiscriminant hw)

/-- Forward transformation `\eqref{statetrans}`: `Θ(p, u) = (p (3 + 4 u²), 4 p u √(1 + u²))`. -/
noncomputable def radTheta (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 * (3 + 4 * q.2 ^ 2), 4 * q.1 * q.2 * Real.sqrt (1 + q.2 ^ 2))
theorem radTheta_def :
    radTheta = fun q ↦ (q.1 * (3 + 4 * q.2 ^ 2), 4 * q.1 * q.2 * Real.sqrt (1 + q.2 ^ 2)) := rfl
@[simp, grind =] theorem radTheta_fst (q : ℝ × ℝ) : (radTheta q).1 = q.1 * (3 + 4 * q.2 ^ 2) := rfl
@[simp, grind =] theorem radTheta_snd (q : ℝ × ℝ) :
    (radTheta q).2 = 4 * q.1 * q.2 * Real.sqrt (1 + q.2 ^ 2) := rfl

/-- Exact discriminant identity `4 a² - 3 b² = p² (6 + 4 u²)²` for `(a, b) = Θ(p, u)`. -/
theorem radDiscriminant_radTheta (p u : ℝ) :
    4 * (radTheta (p, u)).1 ^ 2 - 3 * (radTheta (p, u)).2 ^ 2 = p ^ 2 * (6 + 4 * u ^ 2) ^ 2 := by
  simp only [radTheta_fst, radTheta_snd]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + u ^ 2)]

/-- Every `(p, u) ∈ radPrimSet` maps into `radConsSet` under `radTheta`. -/
theorem radTheta_mem_radConsSet {q : ℝ × ℝ} (hq : q ∈ radPrimSet) : radTheta q ∈ radConsSet := by
  rcases q with ⟨p, u⟩; have hp : 0 < p := mem_radPrimSet.mp hq
  rw [mem_radConsSet, radTheta_fst, radTheta_snd]
  have hsqrt : (Real.sqrt (1 + u ^ 2)) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : (4 * p * u * Real.sqrt (1 + u ^ 2)) ^ 2 < (p * (3 + 4 * u ^ 2)) ^ 2 := by
    have : (4 * p * u * Real.sqrt (1 + u ^ 2)) ^ 2 = 16 * p ^ 2 * u ^ 2 * (1 + u ^ 2) := by
      calc (4 * p * u * Real.sqrt (1 + u ^ 2)) ^ 2
          = 16 * p ^ 2 * u ^ 2 * (Real.sqrt (1 + u ^ 2)) ^ 2 := by ring
        _ = 16 * p ^ 2 * u ^ 2 * (1 + u ^ 2) := by rw [hsqrt]
    nlinarith [sq_pos_of_pos hp, sq_nonneg u]
  rw [← sq_abs] at hsq; exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp hsq

/-- Inverse transformation `\eqref{inverse_statetrans}`:
`Θ⁻¹(a, b) = (p, b / √(4 p (p + a)))` with `p = (1/3)(√(4a² - 3b²) - a)`. -/
noncomputable def radThetaInv (w : ℝ × ℝ) : ℝ × ℝ :=
  let p := (1 / 3 : ℝ) * (Real.sqrt (4 * w.1 ^ 2 - 3 * w.2 ^ 2) - w.1)
  (p, w.2 / Real.sqrt (4 * p * (p + w.1)))
theorem radThetaInv_def : radThetaInv = fun w ↦
    let p := (1 / 3 : ℝ) * (Real.sqrt (4 * w.1 ^ 2 - 3 * w.2 ^ 2) - w.1)
    (p, w.2 / Real.sqrt (4 * p * (p + w.1))) := rfl
@[simp, grind =] theorem radThetaInv_fst (w : ℝ × ℝ) :
    (radThetaInv w).1 = (1 / 3 : ℝ) * (Real.sqrt (4 * w.1 ^ 2 - 3 * w.2 ^ 2) - w.1) := rfl
@[simp, grind =] theorem radThetaInv_snd (w : ℝ × ℝ) :
    (radThetaInv w).2 = w.2 / Real.sqrt (4 * (radThetaInv w).1 * ((radThetaInv w).1 + w.1)) := rfl

/-- Strict positivity of recovered radial pressure on `radConsSet`. -/
theorem radThetaInv_fst_pos_of_mem {w : ℝ × ℝ} (hw : w ∈ radConsSet) : 0 < (radThetaInv w).1 := by
  have hlt := (Real.lt_sqrt (fst_pos_of_mem_radConsSet hw).le).mpr (fst_sq_lt_radDiscriminant hw)
  rw [radThetaInv_fst]; linarith

/-- Every `w ∈ radConsSet` maps into `radPrimSet` under `radThetaInv`. -/
theorem radThetaInv_mem_radPrimSet {w : ℝ × ℝ} (hw : w ∈ radConsSet) :
    radThetaInv w ∈ radPrimSet := radThetaInv_fst_pos_of_mem hw

/-- Left inverse `radThetaInv (radTheta (p, u)) = (p, u)` for `0 < p`. -/
theorem radThetaInv_radTheta {q : ℝ × ℝ} (hq : q ∈ radPrimSet) : radThetaInv (radTheta q) = q := by
  rcases q with ⟨p, u⟩; have hp : 0 < p := mem_radPrimSet.mp hq
  have hfst : (radThetaInv (radTheta (p, u))).1 = p := by
    rw [radThetaInv_fst, radDiscriminant_radTheta, ← mul_pow,
      Real.sqrt_sq (mul_nonneg hp.le (by positivity)), radTheta_fst]; ring
  have hrad : 4 * (radThetaInv (radTheta (p, u))).1 *
      ((radThetaInv (radTheta (p, u))).1 + (radTheta (p, u)).1) =
      (4 * p * Real.sqrt (1 + u ^ 2)) ^ 2 := by
    rw [hfst, radTheta_fst, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hpos : 0 < 4 * p * Real.sqrt (1 + u ^ 2) := by positivity
  refine Prod.ext hfst ?_
  rw [radThetaInv_snd, hrad, Real.sqrt_sq hpos.le, radTheta_snd]; field_simp [hpos.ne']

/-- Right inverse `radTheta (radThetaInv w) = w` on `radConsSet`. -/
theorem radTheta_radThetaInv {w : ℝ × ℝ} (hw : w ∈ radConsSet) : radTheta (radThetaInv w) = w := by
  rcases w with ⟨a, b⟩
  set p := (radThetaInv (a, b)).1; set u := (radThetaInv (a, b)).2
  have ha : 0 < a := fst_pos_of_mem_radConsSet hw; have hp : 0 < p := radThetaInv_fst_pos_of_mem hw
  have hquad : b ^ 2 = a ^ 2 - 3 * p ^ 2 - 2 * a * p := by
    have hsq := Real.sq_sqrt (radDiscriminant_pos_of_mem hw).le
    have hp_eq : p = (1 / 3 : ℝ) * (Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) - a) := radThetaInv_fst _
    have hsqrt : a + 3 * p = Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) := by linarith
    linarith [hsqrt ▸ hsq]
  have hu_eq : u = b / Real.sqrt (4 * p * (p + a)) := radThetaInv_snd (a, b)
  have hu2 : u ^ 2 = b ^ 2 / (4 * p * (p + a)) := by
    rw [hu_eq, div_pow, Real.sq_sqrt (by positivity)]
  refine Prod.ext ?_ ?_
  · change p * (3 + 4 * u ^ 2) = a; rw [hu2, hquad]; field_simp [hp.ne', (add_pos hp ha).ne']; ring
  have h1u2 : 1 + u ^ 2 = (p + a) / (4 * p) := by
    rw [hu2, hquad]; field_simp [hp.ne', (add_pos hp ha).ne']; ring
  have hsqrt1 : Real.sqrt (1 + u ^ 2) = Real.sqrt (p + a) / (2 * Real.sqrt p) := by
    rw [h1u2, Real.sqrt_div (add_pos hp ha).le, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt4 : Real.sqrt (4 * p * (p + a)) = 2 * Real.sqrt p * Real.sqrt (p + a) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul hp.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), mul_assoc]
  change 4 * p * u * Real.sqrt (1 + u ^ 2) = b; rw [hsqrt1, hu_eq, hsqrt4]
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hspa : Real.sqrt (p + a) ≠ 0 := (Real.sqrt_pos.mpr (add_pos hp ha)).ne'
  field_simp [hsp, hspa]; rw [Real.sq_sqrt hp.le]; ring

/-- Bundled bijection `radPrimSet ≃ radConsSet` realizing `\eqref{statetrans}` and
`\eqref{inverse_statetrans}`. -/
noncomputable def radPrimConsEquiv : radPrimSet ≃ radConsSet where
  toFun q := ⟨radTheta q.1, radTheta_mem_radConsSet q.2⟩
  invFun w := ⟨radThetaInv w.1, radThetaInv_mem_radPrimSet w.2⟩
  left_inv q := Subtype.ext (radThetaInv_radTheta q.2)
  right_inv w := Subtype.ext (radTheta_radThetaInv w.2)
theorem radPrimConsEquiv_def : radPrimConsEquiv =
    { toFun := fun q ↦ ⟨radTheta q.1, radTheta_mem_radConsSet q.2⟩
      invFun := fun w ↦ ⟨radThetaInv w.1, radThetaInv_mem_radPrimSet w.2⟩
      left_inv := fun q ↦ Subtype.ext (radThetaInv_radTheta q.2)
      right_inv := fun w ↦ Subtype.ext (radTheta_radThetaInv w.2) } := rfl
theorem radPrimConsEquiv_apply (q : radPrimSet) :
    radPrimConsEquiv q = ⟨radTheta q.1, radTheta_mem_radConsSet q.2⟩ := rfl
theorem radPrimConsEquiv_symm_apply (w : radConsSet) :
    radPrimConsEquiv.symm w = ⟨radThetaInv w.1, radThetaInv_mem_radPrimSet w.2⟩ := rfl

/-- Physical 1D radial velocity `\eqref{eq:velocity_transformation}`: `v = u / √(1 + u²)`. -/
noncomputable def radSpeedV (u : ℝ) : ℝ := u / Real.sqrt (1 + u ^ 2)
theorem radSpeedV_def : radSpeedV = fun u ↦ u / Real.sqrt (1 + u ^ 2) := rfl
@[simp, grind =] theorem radSpeedV_apply (u : ℝ) : radSpeedV u = u / Real.sqrt (1 + u ^ 2) := rfl

/-- Dimensionless 1D radial velocity `u = v / √(1 - v²)` from subluminal physical speed `v`. -/
noncomputable def radUFromV (v : ℝ) : ℝ := v / Real.sqrt (1 - v ^ 2)
theorem radUFromV_def : radUFromV = fun v ↦ v / Real.sqrt (1 - v ^ 2) := rfl
@[simp, grind =] theorem radUFromV_apply (v : ℝ) : radUFromV v = v / Real.sqrt (1 - v ^ 2) := rfl

/-- Subluminal bound `|radSpeedV u| < 1` for every `u : ℝ`. -/
theorem abs_radSpeedV_lt_one (u : ℝ) : |radSpeedV u| < 1 := by
  have hs : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [radSpeedV_apply, abs_div, abs_of_pos hs, div_lt_one hs,
    ← sq_lt_sq₀ (abs_nonneg u) hs.le, sq_abs, Real.sq_sqrt (by positivity)]; linarith

/-- Recovering `v` from `radUFromV v` when `|v| < 1`. -/
theorem radSpeedV_radUFromV {v : ℝ} (hv : |v| < 1) : radSpeedV (radUFromV v) = v := by
  have hv2 : v ^ 2 < 1 := by simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg v) zero_le_one).mpr hv
  have hsub : 0 < 1 - v ^ 2 := sub_pos.mpr hv2
  have hs : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr hsub
  have h1u2 : 1 + (radUFromV v) ^ 2 = (1 - v ^ 2)⁻¹ := by
    rw [radUFromV_apply, div_pow, Real.sq_sqrt hsub.le]; field_simp [hsub.ne']; ring
  rw [radSpeedV_apply, h1u2, radUFromV_apply, Real.sqrt_inv, div_inv_eq_mul,
    div_mul_cancel₀ _ hs.ne']

/-- Recovering `u` from `radSpeedV u`. -/
theorem radUFromV_radSpeedV (u : ℝ) : radUFromV (radSpeedV u) = u := by
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr h1u2
  have hsub : 1 - (radSpeedV u) ^ 2 = (1 + u ^ 2)⁻¹ := by
    rw [radSpeedV_apply, div_pow, Real.sq_sqrt h1u2.le]; field_simp [h1u2.ne']; ring
  rw [radUFromV_apply, hsub, radSpeedV_apply, Real.sqrt_inv, div_inv_eq_mul,
    div_mul_cancel₀ _ hs.ne']

/-- Bundled bijection `{v : ℝ // |v| < 1} ≃ ℝ` between subluminal `v` and `u`. -/
noncomputable def radSpeedEquiv : {v : ℝ // |v| < 1} ≃ ℝ where
  toFun v := radUFromV v.1
  invFun u := ⟨radSpeedV u, abs_radSpeedV_lt_one u⟩
  left_inv v := Subtype.ext (radSpeedV_radUFromV v.2)
  right_inv u := radUFromV_radSpeedV u
theorem radSpeedEquiv_def : radSpeedEquiv =
    { toFun := fun v ↦ radUFromV v.1, invFun := fun u ↦ ⟨radSpeedV u, abs_radSpeedV_lt_one u⟩,
      left_inv := fun v ↦ Subtype.ext (radSpeedV_radUFromV v.2),
      right_inv := radUFromV_radSpeedV } := rfl
theorem radSpeedEquiv_apply (v : {v : ℝ // |v| < 1}) : radSpeedEquiv v = radUFromV v.1 := rfl
theorem radSpeedEquiv_symm_apply (u : ℝ) :
    radSpeedEquiv.symm u = ⟨radSpeedV u, abs_radSpeedV_lt_one u⟩ := rfl

/-- Radial momentum flux `c(a, b) = (5/3) a - (2/3) √(4 a² - 3 b²)` (`\eqref{cdefinition}`). -/
noncomputable def radMomentumFluxC (a b : ℝ) : ℝ :=
  (5 / 3 : ℝ) * a - (2 / 3 : ℝ) * Real.sqrt (4 * a ^ 2 - 3 * b ^ 2)
theorem radMomentumFluxC_def : radMomentumFluxC =
    fun a b ↦ (5 / 3 : ℝ) * a - (2 / 3 : ℝ) * Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) := rfl
@[simp, grind =] theorem radMomentumFluxC_apply (a b : ℝ) :
    radMomentumFluxC a b = (5 / 3 : ℝ) * a - (2 / 3 : ℝ) * Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) := rfl

/-- Primitive-variable formula `c(Θ(p, u)) = p (1 + 4 u²)` for `0 ≤ p`. -/
theorem radMomentumFluxC_eq_prim {p : ℝ} (hp : 0 ≤ p) (u : ℝ) :
    radMomentumFluxC (radTheta (p, u)).1 (radTheta (p, u)).2 = p * (1 + 4 * u ^ 2) := by
  rw [radMomentumFluxC_apply, radDiscriminant_radTheta, ← mul_pow,
    Real.sqrt_sq (mul_nonneg hp (by positivity)), radTheta_fst]; ring

/-- Symmetry `c(a, -b) = c(a, b)`. -/
theorem radMomentumFluxC_neg (a b : ℝ) : radMomentumFluxC a (-b) = radMomentumFluxC a b := by
  simp only [radMomentumFluxC_apply, neg_sq]

/-- Strict positivity `0 < c(a, b)` on `radConsSet`. -/
theorem radMomentumFluxC_pos_of_mem {a b : ℝ} (hab : (a, b) ∈ radConsSet) :
    0 < radMomentumFluxC a b := by
  have ha := fst_pos_of_mem_radConsSet hab; have hD := radDiscriminant_pos_of_mem hab
  have hlt : 2 * Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) < 5 * a := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt hD.le]
    nlinarith [sq_nonneg b, sq_pos_of_pos ha]
  rw [radMomentumFluxC_apply]; linarith

/-- Exact pressure-difference identity `a - c(a, b) = 2 p(a, b)`. -/
theorem sub_radMomentumFluxC_eq_two_mul_pressure (a b : ℝ) :
    a - radMomentumFluxC a b = 2 * (radThetaInv (a, b)).1 := by
  rw [radMomentumFluxC_apply, radThetaInv_fst]; ring

/-- Strict upper bound `c(a, b) < a` on `radConsSet`. -/
theorem radMomentumFluxC_lt_fst {a b : ℝ} (hab : (a, b) ∈ radConsSet) :
    radMomentumFluxC a b < a := by
  linarith [sub_radMomentumFluxC_eq_two_mul_pressure a b, radThetaInv_fst_pos_of_mem hab]

/-- Sharp characteristic-flux bound `|b + c(a, b) / λ| < a + b / λ` for `(a, b) ∈ radConsSet`
and `1 ≤ λ`. -/
theorem abs_add_radMomentumFluxC_div_lt {a b lam : ℝ} (hab : (a, b) ∈ radConsSet)
    (hlam : 1 ≤ lam) : |b + radMomentumFluxC a b / lam| < a + b / lam := by
  set p := (radThetaInv (a, b)).1; set u := (radThetaInv (a, b)).2
  have hp : 0 < p := radThetaInv_fst_pos_of_mem hab
  have hθ : radTheta (p, u) = (a, b) := radTheta_radThetaInv hab
  have ha : a = p * (3 + 4 * u ^ 2) := (congrArg Prod.fst hθ).symm.trans (radTheta_fst (p, u))
  have hb : b = 4 * p * u * Real.sqrt (1 + u ^ 2) :=
    (congrArg Prod.snd hθ).symm.trans (radTheta_snd (p, u))
  have hc : radMomentumFluxC a b = p * (1 + 4 * u ^ 2) := by
    have h0 := radMomentumFluxC_eq_prim hp.le u
    rwa [congrArg Prod.fst hθ, congrArg Prod.snd hθ] at h0
  have hlam0 : 0 < lam := by linarith
  have h1m : 0 ≤ 1 - 1 / lam := sub_nonneg.mpr ((div_le_one hlam0).mpr hlam)
  have h1p : 0 < 1 + 1 / lam := by positivity
  have hs : (Real.sqrt (1 + u ^ 2)) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  set xp := Real.sqrt (1 + u ^ 2) + u; set xm := Real.sqrt (1 + u ^ 2) - u
  have hxp_pos : 0 < xp := by
    have hqlt : |u| < Real.sqrt (1 + u ^ 2) := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, hs]; linarith
    dsimp [xp]; linarith [neg_abs_le u]
  have hup : (a + b / lam) - (b + radMomentumFluxC a b / lam) =
      p * ((1 + 1 / lam) + 2 * xm ^ 2 * (1 - 1 / lam)) := by
    rw [hc, ha, hb]; dsimp [xm]; field_simp [hlam0.ne']; nlinarith [hs]
  have hlo : (a + b / lam) + (b + radMomentumFluxC a b / lam) =
      p * ((1 - 1 / lam) + 2 * xp ^ 2 * (1 + 1 / lam)) := by
    rw [hc, ha, hb]; dsimp [xp]; field_simp [hlam0.ne']; nlinarith [hs]
  exact abs_lt.mpr ⟨by nlinarith [mul_pos (sq_pos_of_pos hxp_pos) h1p],
    by nlinarith [mul_nonneg (sq_nonneg xm) h1m]⟩

/-- Sharp characteristic-flux bound `|b - c(a, b) / λ| < a - b / λ` for `(a, b) ∈ radConsSet`
and `1 ≤ λ`. -/
theorem abs_sub_radMomentumFluxC_div_lt {a b lam : ℝ} (hab : (a, b) ∈ radConsSet)
    (hlam : 1 ≤ lam) : |b - radMomentumFluxC a b / lam| < a - b / lam := by
  have hab' : (a, -b) ∈ radConsSet := by simpa [mem_radConsSet] using hab
  have h := abs_add_radMomentumFluxC_div_lt hab' hlam; rw [radMomentumFluxC_neg] at h
  have hneg : |-(b - radMomentumFluxC a b / lam)| = |b - radMomentumFluxC a b / lam| := abs_neg _
  rw [show -b + radMomentumFluxC a b / lam = -(b - radMomentumFluxC a b / lam) by ring, hneg,
    show a + -b / lam = a - b / lam by ring] at h
  exact h

end RadialStateSpace

end Papers.arxiv_2508_21427
