module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.DeSitter
public import PaperLib.Geometry.RobertsonWalker.Spacetime
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_13852.LightlikeCylinder

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# De Sitter Nullcones, Warped Product Realization, and Ruling Parametrization (`arXiv:2508.13852`)

Ambient de Sitter geometry and future nullcones `Λ_a⁺`, `Λ⁺`, `Λ_α⁺` in `𝕊_1^{n+2} ⊂ L^{n+3}`,
coordinate-projection lemma `dropLastCoord` into `Λ⁺ ⊂ L^{n+2}`, the warped-product realization
`𝔉 : -ℝ ×_{cosh} 𝕊^{n+1} → 𝕊_1^{n+2}`, parallel `S`, signed distance `r`, Gudermannian `g`,
null graph `f`, hyperplane intersection identity, and ruling parametrization (Section 6.1).

## Main declarations

- `deSitterPole`, `deSitterLightConeAt`, `mem_deSitterLightConeAt_iff_futureNull`,
  `deSitterLightConeStd`, `deSitterLightConeStd_eq_at_pole`.
- `deSitterR`, `deSitterLightConeAlpha`, `deSitterLightConeAlphaNeg`, `deSitterLightConeAlphaPos`,
  `sum_sq_init_eq_deSitterR_sq`, `dropLastCoord`, `isSpacelikeIsometricImmersion_dropLastCoord`.
- `deSitterWarpedMetric`, `isLorentzianMetric_deSitterWarpedMetric`, `deSitterWarpedIso`,
  `deSitterWarpedIso_mem_deSitterSpace`, `deSitterWarpedIso_contMDiff`,
  `deSitterWarpedIso_bijOn`, `deSitterWarpedIso_pullback_minkowskiMetric`.
- `deSitterParallel`, `deSitterSignedDist`, `gudermannian`, `gudermannian_eq_arctan_sinh`,
  `deSitterNullGraph`, `deSitterNullGraph_hyperplane_eq`, `deSitterRulingMap`,
  `deSitterRulingDeriv`, `mem_deSitterSpace_rulingMap`, `hasDerivAt_deSitterRulingMap`,
  `lorentzForm_deSitterRulingDeriv_self`.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold TauCeti Topology

namespace Papers.arxiv_2508_13852

section DeSitterNullcones

/-- Distinguished pole `a = (0, 0, ..., 0, 1) ∈ 𝕊_1^{n+2} ⊂ ℝ × ℝ^{n+2}`. -/
def deSitterPole (n : ℕ) : ℝ × EuclideanSpace ℝ (Fin (n + 2)) :=
  (0, snocCLE (n + 1) (0, 1))

/-- Unfolding lemma for `deSitterPole`. -/
lemma deSitterPole_def (n : ℕ) : deSitterPole n = (0, snocCLE (n + 1) (0, 1)) := by rfl

/-- First (time) coordinate of `deSitterPole`. -/
@[simp, grind =] lemma deSitterPole_fst (n : ℕ) : (deSitterPole n).1 = 0 := by rfl

/-- Second (spatial) coordinate of `deSitterPole`. -/
@[simp, grind =]
lemma deSitterPole_snd (n : ℕ) : (deSitterPole n).2 = snocCLE (n + 1) (0, 1) := by rfl

/-- Initial `n + 1` spatial coordinates of `deSitterPole` vanish. -/
lemma deSitterPole_apply_castSucc (n : ℕ) (i : Fin (n + 1)) :
    (deSitterPole n).2 i.castSucc = 0 := by simp [deSitterPole_snd]

/-- Last spatial coordinate of `deSitterPole` equals `1`. -/
lemma deSitterPole_apply_last (n : ℕ) : (deSitterPole n).2 (Fin.last (n + 1)) = 1 := by
  simp [deSitterPole_snd]

/-- `deSitterPole n` belongs to `deSitterSpace (EuclideanSpace ℝ (Fin (n + 2)))`. -/
theorem deSitterPole_mem_deSitterSpace (n : ℕ) :
    deSitterPole n ∈
      PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) := by
  rw [PaperLib.Geometry.Hyperboloid.mem_deSitterSpace_iff, TauCeti.lorentzForm_apply,
    deSitterPole_fst, deSitterPole_snd, inner_snocCLE]
  simp

/-- Future light cone `Λ_a⁺ = {x ∈ 𝕊_1^{n+2} | ⟨a, x⟩ = 1 ∧ ⟨x - a, e₁⟩ < 0}` with vertex `a`. -/
def deSitterLightConeAt (n : ℕ) (a : ℝ × EuclideanSpace ℝ (Fin (n + 2))) :
    Set (ℝ × EuclideanSpace ℝ (Fin (n + 2))) :=
  {x ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) |
    TauCeti.lorentzForm a x = 1 ∧
      TauCeti.lorentzForm (x - a) (minkowskiTimeVec (EuclideanSpace ℝ (Fin (n + 2)))) < 0}

/-- Unfolding lemma for `deSitterLightConeAt`. -/
lemma deSitterLightConeAt_def (n : ℕ) (a : ℝ × EuclideanSpace ℝ (Fin (n + 2))) :
    deSitterLightConeAt n a =
      {x ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) |
        TauCeti.lorentzForm a x = 1 ∧
          TauCeti.lorentzForm (x - a) (minkowskiTimeVec (EuclideanSpace ℝ (Fin (n + 2)))) < 0} :=
  by rfl

/-- Membership characterization for `deSitterLightConeAt`. -/
@[simp, grind =]
lemma mem_deSitterLightConeAt {n : ℕ} {a x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} :
    x ∈ deSitterLightConeAt n a ↔
      x ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) ∧
        TauCeti.lorentzForm a x = 1 ∧
          TauCeti.lorentzForm (x - a)
            (minkowskiTimeVec (EuclideanSpace ℝ (Fin (n + 2)))) < 0 := Iff.rfl

private lemma lorentzForm_minkowskiTimeVec_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ℝ × E) :
    TauCeti.lorentzForm v (minkowskiTimeVec E) = -v.1 := by
  rw [TauCeti.lorentzForm_apply, minkowskiTimeVec_fst, minkowskiTimeVec_snd, inner_zero_right]
  ring

/-- For `a ∈ 𝕊_1^{n+2}`, `x ∈ Λ_a⁺` iff `x ∈ 𝕊_1^{n+2}` and `x - a` is a future null vector. -/
theorem mem_deSitterLightConeAt_iff_futureNull {n : ℕ}
    {a : ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (ha : a ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))))
    (x : ℝ × EuclideanSpace ℝ (Fin (n + 2))) :
    x ∈ deSitterLightConeAt n a ↔
      x ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) ∧
        TauCeti.lorentzForm (x - a) (x - a) = 0 ∧ 0 < (x - a).1 := by
  rw [mem_deSitterLightConeAt, lorentzForm_minkowskiTimeVec_right, neg_lt_zero]
  refine and_congr_right fun hx ↦ and_congr_left fun _ ↦ ?_
  rw [PaperLib.Geometry.Hyperboloid.lorentzForm_sub_self_eq_of_mem_deSitterSpace hx ha,
    TauCeti.lorentzForm_comm x a]
  constructor <;> intro h <;> linarith

/-- Standard future light cone `Λ⁺ = {x ∈ 𝕊_1^{n+2} | x_{n+3} = 1 ∧ x₁ > 0}`. -/
def deSitterLightConeStd (n : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin (n + 2))) :=
  {x ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) |
    x.2 (Fin.last (n + 1)) = 1 ∧ 0 < x.1}

/-- Unfolding lemma for `deSitterLightConeStd`. -/
lemma deSitterLightConeStd_def (n : ℕ) :
    deSitterLightConeStd n =
      {x ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) |
        x.2 (Fin.last (n + 1)) = 1 ∧ 0 < x.1} := by rfl

/-- Membership characterization for `deSitterLightConeStd`. -/
@[simp, grind =]
lemma mem_deSitterLightConeStd {n : ℕ} {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} :
    x ∈ deSitterLightConeStd n ↔
      x ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) ∧
        x.2 (Fin.last (n + 1)) = 1 ∧ 0 < x.1 := Iff.rfl

/-- `deSitterLightConeStd n` agrees with `deSitterLightConeAt n (deSitterPole n)`. -/
theorem deSitterLightConeStd_eq_at_pole (n : ℕ) :
    deSitterLightConeStd n = deSitterLightConeAt n (deSitterPole n) := by
  ext x
  rw [mem_deSitterLightConeStd, mem_deSitterLightConeAt, lorentzForm_minkowskiTimeVec_right]
  have hl : TauCeti.lorentzForm (deSitterPole n) x = x.2 (Fin.last (n + 1)) := by
    rw [TauCeti.lorentzForm_apply, deSitterPole_fst, deSitterPole_snd, inner_snocCLE_symm (n + 1)]
    simp
  have ht : (x - deSitterPole n).1 = x.1 := by simp
  rw [hl, ht, neg_lt_zero]

/-- Radius function `R(s) = α * s - √(1 - α²)` along the ruling of `Λ_α⁺`. -/
def deSitterR (α s : ℝ) : ℝ := α * s - Real.sqrt (1 - α ^ 2)

/-- Unfolding lemma for `deSitterR`. -/
lemma deSitterR_def (α s : ℝ) : deSitterR α s = α * s - Real.sqrt (1 - α ^ 2) := by rfl

/-- Evaluation of `deSitterR` at `α = 0`. -/
@[simp] lemma deSitterR_zero (s : ℝ) : deSitterR 0 s = -1 := by simp [deSitterR_def]

/-- Evaluation of `deSitterR` at `α = 1`. -/
@[simp] lemma deSitterR_one (s : ℝ) : deSitterR 1 s = s := by simp [deSitterR_def]

/-- Nullcone `Λ_α⁺ = {x ∈ 𝕊_1^{n+2} | x_{n+3} = α + √(1 - α²) x₁ ∧ x₁ > 0}` for `0 ≤ α ≤ 1`. -/
def deSitterLightConeAlpha (n : ℕ) (α : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin (n + 2))) :=
  {x ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) |
    x.2 (Fin.last (n + 1)) = α + Real.sqrt (1 - α ^ 2) * x.1 ∧ 0 < x.1}

/-- Unfolding lemma for `deSitterLightConeAlpha`. -/
lemma deSitterLightConeAlpha_def (n : ℕ) (α : ℝ) :
    deSitterLightConeAlpha n α =
      {x ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) |
        x.2 (Fin.last (n + 1)) = α + Real.sqrt (1 - α ^ 2) * x.1 ∧ 0 < x.1} := by rfl

/-- Membership characterization for `deSitterLightConeAlpha`. -/
@[simp, grind =]
lemma mem_deSitterLightConeAlpha {n : ℕ} {α : ℝ} {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} :
    x ∈ deSitterLightConeAlpha n α ↔
      x ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) ∧
        x.2 (Fin.last (n + 1)) = α + Real.sqrt (1 - α ^ 2) * x.1 ∧ 0 < x.1 := Iff.rfl

/-- Negative-radius component `Λ_{α,-}⁺ = {x ∈ Λ_α⁺ | x₁ < √(1 - α²) / α}`. -/
def deSitterLightConeAlphaNeg (n : ℕ) (α : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin (n + 2))) :=
  {x ∈ deSitterLightConeAlpha n α | x.1 < Real.sqrt (1 - α ^ 2) / α}

/-- Unfolding lemma for `deSitterLightConeAlphaNeg`. -/
lemma deSitterLightConeAlphaNeg_def (n : ℕ) (α : ℝ) :
    deSitterLightConeAlphaNeg n α =
      {x ∈ deSitterLightConeAlpha n α | x.1 < Real.sqrt (1 - α ^ 2) / α} := by rfl

/-- Membership characterization for `deSitterLightConeAlphaNeg`. -/
@[simp, grind =]
lemma mem_deSitterLightConeAlphaNeg {n : ℕ} {α : ℝ} {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} :
    x ∈ deSitterLightConeAlphaNeg n α ↔
      x ∈ deSitterLightConeAlpha n α ∧ x.1 < Real.sqrt (1 - α ^ 2) / α := Iff.rfl

/-- Positive-radius component `Λ_{α,+}⁺ = {x ∈ Λ_α⁺ | √(1 - α²) / α < x₁}`. -/
def deSitterLightConeAlphaPos (n : ℕ) (α : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin (n + 2))) :=
  {x ∈ deSitterLightConeAlpha n α | Real.sqrt (1 - α ^ 2) / α < x.1}

/-- Unfolding lemma for `deSitterLightConeAlphaPos`. -/
lemma deSitterLightConeAlphaPos_def (n : ℕ) (α : ℝ) :
    deSitterLightConeAlphaPos n α =
      {x ∈ deSitterLightConeAlpha n α | Real.sqrt (1 - α ^ 2) / α < x.1} := by rfl

/-- Membership characterization for `deSitterLightConeAlphaPos`. -/
@[simp, grind =]
lemma mem_deSitterLightConeAlphaPos {n : ℕ} {α : ℝ} {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} :
    x ∈ deSitterLightConeAlphaPos n α ↔
      x ∈ deSitterLightConeAlpha n α ∧ Real.sqrt (1 - α ^ 2) / α < x.1 := Iff.rfl

/-- `Λ₁⁺` coincides with the standard light cone `Λ⁺`. -/
theorem deSitterLightConeAlpha_one_eq_std (n : ℕ) :
    deSitterLightConeAlpha n 1 = deSitterLightConeStd n := by
  ext x; simp [deSitterLightConeAlpha_def, deSitterLightConeStd_def]

/-- Characterization of `Λ₀⁺ = {x ∈ 𝕊_1^{n+2} | x_{n+3} = x₁ ∧ x₁ > 0}`. -/
theorem deSitterLightConeAlpha_zero_eq (n : ℕ) :
    deSitterLightConeAlpha n 0 =
      {x ∈ PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) |
        x.2 (Fin.last (n + 1)) = x.1 ∧ 0 < x.1} := by
  ext x; simp [deSitterLightConeAlpha_def]

/-- Along `Λ_α⁺` (`0 ≤ α ≤ 1`), the squared norm of the initial `n + 1` spatial coordinates
equals `deSitterR α x.1 ^ 2`. -/
theorem sum_sq_init_eq_deSitterR_sq {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ deSitterLightConeAlpha n α) :
    ∑ i : Fin (n + 1), x.2 i.castSucc ^ 2 = deSitterR α x.1 ^ 2 := by
  have hnorm := PaperLib.Geometry.Hyperboloid.norm_snd_sq_eq_one_add_fst_sq
    (mem_deSitterLightConeAlpha.mp hx).1
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc,
    (mem_deSitterLightConeAlpha.mp hx).2.1] at hnorm
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 :=
    Real.sq_sqrt (by nlinarith [hα.1, hα.2])
  rw [deSitterR_def]
  have h1 : (α + Real.sqrt (1 - α ^ 2) * x.1) ^ 2 =
      α ^ 2 + 2 * α * Real.sqrt (1 - α ^ 2) * x.1 + Real.sqrt (1 - α ^ 2) ^ 2 * x.1 ^ 2 := by
    ring
  have h2 : (α * x.1 - Real.sqrt (1 - α ^ 2)) ^ 2 =
      α ^ 2 * x.1 ^ 2 - 2 * α * Real.sqrt (1 - α ^ 2) * x.1 + Real.sqrt (1 - α ^ 2) ^ 2 := by
    ring
  rw [h1, hsq] at hnorm
  rw [h2, hsq]
  have hlin : (α ^ 2 + 2 * α * Real.sqrt (1 - α ^ 2) * x.1 + (1 - α ^ 2) * x.1 ^ 2) +
      (α ^ 2 * x.1 ^ 2 - 2 * α * Real.sqrt (1 - α ^ 2) * x.1 + (1 - α ^ 2)) =
      1 + x.1 ^ 2 := by ring
  linarith

/-- Sign of `deSitterR` along `Λ₀⁺`: `deSitterR 0 x.1 < 0`. -/
lemma deSitterR_neg_of_mem_alpha_zero {n : ℕ} {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (_ : x ∈ deSitterLightConeAlpha n 0) : deSitterR 0 x.1 < 0 := by rw [deSitterR_zero]; norm_num

/-- Nonvanishing of `deSitterR` along `Λ₀⁺`. -/
lemma deSitterR_ne_zero_of_mem_alpha_zero {n : ℕ} {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ deSitterLightConeAlpha n 0) : deSitterR 0 x.1 ≠ 0 :=
  (deSitterR_neg_of_mem_alpha_zero hx).ne

/-- Strict positivity of `deSitterR 0 x.1 ^ 2` along `Λ₀⁺`. -/
lemma deSitterR_sq_pos_of_mem_alpha_zero {n : ℕ} {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ deSitterLightConeAlpha n 0) : 0 < deSitterR 0 x.1 ^ 2 :=
  sq_pos_of_ne_zero (deSitterR_ne_zero_of_mem_alpha_zero hx)

/-- Sign of `deSitterR` along `Λ₁⁺`: `0 < deSitterR 1 x.1`. -/
lemma deSitterR_pos_of_mem_alpha_one {n : ℕ} {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ deSitterLightConeAlpha n 1) : 0 < deSitterR 1 x.1 := by
  rw [deSitterR_one]; exact (mem_deSitterLightConeAlpha.mp hx).2.2

/-- Nonvanishing of `deSitterR` along `Λ₁⁺`. -/
lemma deSitterR_ne_zero_of_mem_alpha_one {n : ℕ} {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ deSitterLightConeAlpha n 1) : deSitterR 1 x.1 ≠ 0 :=
  (deSitterR_pos_of_mem_alpha_one hx).ne'

/-- Strict positivity of `deSitterR 1 x.1 ^ 2` along `Λ₁⁺`. -/
lemma deSitterR_sq_pos_of_mem_alpha_one {n : ℕ} {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ deSitterLightConeAlpha n 1) : 0 < deSitterR 1 x.1 ^ 2 :=
  sq_pos_of_ne_zero (deSitterR_ne_zero_of_mem_alpha_one hx)

/-- Sign of `deSitterR` along `Λ_{α,-}⁺` (`0 < α`): `deSitterR α x.1 < 0`. -/
lemma deSitterR_neg_of_mem_alphaNeg {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ deSitterLightConeAlphaNeg n α) :
    deSitterR α x.1 < 0 := by
  rw [deSitterR_def, sub_lt_zero]
  exact (lt_div_iff₀' hα).mp (mem_deSitterLightConeAlphaNeg.mp hx).2

/-- Nonvanishing of `deSitterR` along `Λ_{α,-}⁺` (`0 < α`). -/
lemma deSitterR_ne_zero_of_mem_alphaNeg {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ deSitterLightConeAlphaNeg n α) :
    deSitterR α x.1 ≠ 0 := (deSitterR_neg_of_mem_alphaNeg hα hx).ne

/-- Strict positivity of `deSitterR α x.1 ^ 2` along `Λ_{α,-}⁺` (`0 < α`). -/
lemma deSitterR_sq_pos_of_mem_alphaNeg {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ deSitterLightConeAlphaNeg n α) :
    0 < deSitterR α x.1 ^ 2 := sq_pos_of_ne_zero (deSitterR_ne_zero_of_mem_alphaNeg hα hx)

/-- Sign of `deSitterR` along `Λ_{α,+}⁺` (`0 < α`): `0 < deSitterR α x.1`. -/
lemma deSitterR_pos_of_mem_alphaPos {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ deSitterLightConeAlphaPos n α) :
    0 < deSitterR α x.1 := by
  rw [deSitterR_def, sub_pos]
  exact (div_lt_iff₀' hα).mp (mem_deSitterLightConeAlphaPos.mp hx).2

/-- Nonvanishing of `deSitterR` along `Λ_{α,+}⁺` (`0 < α`). -/
lemma deSitterR_ne_zero_of_mem_alphaPos {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ deSitterLightConeAlphaPos n α) :
    deSitterR α x.1 ≠ 0 := (deSitterR_pos_of_mem_alphaPos hα hx).ne'

/-- Strict positivity of `deSitterR α x.1 ^ 2` along `Λ_{α,+}⁺` (`0 < α`). -/
lemma deSitterR_sq_pos_of_mem_alphaPos {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ deSitterLightConeAlphaPos n α) :
    0 < deSitterR α x.1 ^ 2 := sq_pos_of_ne_zero (deSitterR_ne_zero_of_mem_alphaPos hα hx)

/-- Linear projection dropping the last spatial coordinate `x_{n+3}`. -/
def dropLastCoord (n : ℕ) (x : ℝ × EuclideanSpace ℝ (Fin (n + 2))) :
    ℝ × EuclideanSpace ℝ (Fin (n + 1)) :=
  (x.1, ((snocCLE (n + 1)).symm x.2).1)

/-- Unfolding lemma for `dropLastCoord`. -/
lemma dropLastCoord_def (n : ℕ) (x : ℝ × EuclideanSpace ℝ (Fin (n + 2))) :
    dropLastCoord n x = (x.1, ((snocCLE (n + 1)).symm x.2).1) := by rfl

/-- First coordinate of `dropLastCoord`. -/
@[simp, grind =]
lemma dropLastCoord_fst (n : ℕ) (x : ℝ × EuclideanSpace ℝ (Fin (n + 2))) :
    (dropLastCoord n x).1 = x.1 := by rfl

/-- Second coordinate of `dropLastCoord`. -/
@[simp, grind =]
lemma dropLastCoord_snd (n : ℕ) (x : ℝ × EuclideanSpace ℝ (Fin (n + 2))) :
    (dropLastCoord n x).2 = ((snocCLE (n + 1)).symm x.2).1 := by rfl

private def dropLastCoordCLM (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin (n + 2))) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n + 1))) :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n + 2)))).prod
    (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).comp
      (snocCLE (n + 1)).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n + 2)))))

/-- `dropLastCoord n` maps `Λ⁺ = deSitterLightConeStd n` into the future light cone in
`L^{n+2}`. -/
theorem dropLastCoord_mem_futureLightCone {n : ℕ} {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ deSitterLightConeStd n) :
    dropLastCoord n x ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1))) := by
  rcases mem_deSitterLightConeStd.mp hx with ⟨hds, hlast, hpos⟩
  rw [mem_futureLightCone, dropLastCoord_fst]
  refine ⟨?_, hpos⟩
  rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq,
    dropLastCoord_fst, dropLastCoord_snd, ← sq]
  have hnorm := PaperLib.Geometry.Hyperboloid.norm_snd_sq_eq_one_add_fst_sq hds
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, hlast, one_pow] at hnorm
  simp only [snocCLE_symm_apply_fst]
  linarith

/-- If `ψ : S → Λ⁺ ⊂ 𝕊_1^{n+2}` is a spacelike isometric immersion, then
`dropLastCoord n ∘ ψ : S → Λ⁺ ⊂ L^{n+2}` is a spacelike isometric immersion into the future
light cone of `L^{n+2}`. -/
theorem isSpacelikeIsometricImmersion_dropLastCoord {n : ℕ}
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeStd n) :
    (∀ p : S, dropLastCoord n (ψ p) ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      IsSpacelikeIsometricImmersion I_S
        (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1)))) (dropLastCoord n ∘ ψ) := by
  refine ⟨fun p ↦ dropLastCoord_mem_futureLightCone (hcone p), ?_⟩
  rw [isSpacelikeIsometricImmersion_iff]
  have heq : dropLastCoord n ∘ ψ = dropLastCoordCLM n ∘ ψ := funext fun _ ↦ rfl
  refine ⟨heq ▸ (dropLastCoordCLM n).contDiff.contMDiff.comp hψ.contMDiff, fun p v w ↦ ?_⟩
  have hψ_d := hψ.mdifferentiableAt p
  have hd_drop (u : TangentSpace I_S p) :
      mvfderiv I_S (dropLastCoord n ∘ ψ) p u = dropLastCoordCLM n (mvfderiv I_S ψ p u) := by
    rw [heq]; exact (dropLastCoordCLM n).mvfderiv_comp_apply hψ_d u
  let L : (ℝ × EuclideanSpace ℝ (Fin (n + 2))) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).comp
      (snocCLE (n + 1)).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n + 2))))
  have hlast_const : L ∘ ψ = fun _ ↦ (1 : ℝ) := funext fun q ↦ by
    change ((snocCLE (n + 1)).symm (ψ q).2).2 = 1
    rw [snocCLE_symm_apply_snd]
    exact (mem_deSitterLightConeStd.mp (hcone q)).2.1
  have hd_last (u : TangentSpace I_S p) :
      ((snocCLE (n + 1)).symm (mvfderiv I_S ψ p u).2).2 = 0 := by
    have hcL := L.mvfderiv_comp_apply hψ_d u
    rw [hlast_const, mvfderiv_const, zero_apply] at hcL
    exact hcL.symm
  rw [minkowskiMetric_apply]
  change minkowskiBilinCLM (EuclideanSpace ℝ (Fin (n + 1)))
    (mvfderiv I_S (dropLastCoord n ∘ ψ) p v) (mvfderiv I_S (dropLastCoord n ∘ ψ) p w) = _
  rw [hd_drop v, hd_drop w, minkowskiBilinCLM_apply]
  have h_amb := hψ.inner_mfderiv p v w
  rw [minkowskiMetric_apply] at h_amb
  change minkowskiBilinCLM (EuclideanSpace ℝ (Fin (n + 2)))
    (mvfderiv I_S ψ p v) (mvfderiv I_S ψ p w) = _ at h_amb
  rw [minkowskiBilinCLM_apply, inner_snocCLE_symm (n + 1), hd_last v, hd_last w,
    mul_zero, add_zero] at h_amb
  exact h_amb

end DeSitterNullcones

section DeSitterWarpedProduct

/-- Lorentzian warped-product metric `-dt² + cosh²(t) g_{𝕊^{n+1}}` on
`(⊤ : Opens ℝ) × 𝕊^{n+1}`. -/
def deSitterWarpedMetric (n : ℕ) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod (𝓡 (n + 1)))
      (M := ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
  grwWarpedMetric (⊤ : Opens ℝ) (fun t : (⊤ : Opens ℝ) ↦ Real.cosh t.1)
    (Real.contDiff_cosh.contMDiff.comp contMDiff_subtype_val) (fun t ↦ Real.cosh_pos t.1)
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 2))) (n := n + 1)).ofLE
      (n := ω) le_top)

/-- Unfolding lemma for `deSitterWarpedMetric`. -/
lemma deSitterWarpedMetric_def (n : ℕ) :
    deSitterWarpedMetric n =
      grwWarpedMetric (⊤ : Opens ℝ) (fun t : (⊤ : Opens ℝ) ↦ Real.cosh t.1)
        (Real.contDiff_cosh.contMDiff.comp contMDiff_subtype_val) (fun t ↦ Real.cosh_pos t.1)
        ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 2))) (n := n + 1)).ofLE
          (n := ω) le_top) := by rfl

/-- Pointwise evaluation of `deSitterWarpedMetric`. -/
@[simp, grind =]
lemma deSitterWarpedMetric_apply (n : ℕ)
    (p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) p) :
    deSitterWarpedMetric n p v w =
      -(NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1) *
        NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p w).1)) +
        Real.cosh p.1.1 ^ 2 *
          inner ℝ
            (mvfderiv (𝓡 (n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
              EuclideanSpace ℝ (Fin (n + 2))) p.2 (tangentSpaceProdEquiv p v).2)
            (mvfderiv (𝓡 (n + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
              EuclideanSpace ℝ (Fin (n + 2))) p.2 (tangentSpaceProdEquiv p w).2) := by
  rw [deSitterWarpedMetric_def, grwWarpedMetric_apply,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner]

/-- `deSitterWarpedMetric n` is a smooth Lorentzian metric of spatial dimension `n + 1`. -/
theorem isLorentzianMetric_deSitterWarpedMetric (n : ℕ) :
    IsLorentzianMetric (n + 1) (deSitterWarpedMetric n) := by
  have hL := isLorentzianMetric_grwWarpedMetric (⊤ : Opens ℝ)
    (fun t : (⊤ : Opens ℝ) ↦ Real.cosh t.1)
    (Real.contDiff_cosh.contMDiff.comp contMDiff_subtype_val) (fun t ↦ Real.cosh_pos t.1)
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 2))) (n := n + 1)).ofLE
      (n := ω) le_top)
  rwa [finrank_euclideanSpace_fin] at hL

/-- Warped-product isometry `𝔉(t, q) = (sinh t, (cosh t) q)` from `-ℝ ×_{cosh} 𝕊^{n+1}` onto
`𝕊_1^{n+2}`. -/
def deSitterWarpedIso (n : ℕ)
    (p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    ℝ × EuclideanSpace ℝ (Fin (n + 2)) :=
  (Real.sinh p.1.1, Real.cosh p.1.1 • (p.2 : EuclideanSpace ℝ (Fin (n + 2))))

/-- Unfolding lemma for `deSitterWarpedIso`. -/
lemma deSitterWarpedIso_def (n : ℕ)
    (p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    deSitterWarpedIso n p =
      (Real.sinh p.1.1, Real.cosh p.1.1 • (p.2 : EuclideanSpace ℝ (Fin (n + 2)))) := by rfl

/-- Evaluation of `deSitterWarpedIso` on a pair `(t, q)`. -/
@[simp, grind =]
lemma deSitterWarpedIso_apply (n : ℕ)
    (t : ↥(⊤ : Opens ℝ)) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    deSitterWarpedIso n (t, q) =
      (Real.sinh t.1, Real.cosh t.1 • (q : EuclideanSpace ℝ (Fin (n + 2)))) := by rfl

/-- `deSitterWarpedIso n` lands in `deSitterSpace (EuclideanSpace ℝ (Fin (n + 2)))`. -/
theorem deSitterWarpedIso_mem_deSitterSpace (n : ℕ)
    (p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    deSitterWarpedIso n p ∈
      PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) := by
  rw [PaperLib.Geometry.Hyperboloid.mem_deSitterSpace_iff, TauCeti.lorentzForm_apply,
    deSitterWarpedIso_def, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← dist_zero_right, Metric.mem_sphere.mp p.2.2]
  have h := Real.cosh_sq_sub_sinh_sq p.1.1
  linarith

/-- Smoothness of `deSitterWarpedIso n`. -/
theorem deSitterWarpedIso_contMDiff (n : ℕ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) ∞
      (deSitterWarpedIso n) := by
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ) ∞
      (fun p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ p.1.1) :=
    contMDiff_subtype_val.comp contMDiff_fst
  exact ((Real.contDiff_sinh (n := ∞)).contMDiff.comp ht).prodMk_space
    (((Real.contDiff_cosh (n := ∞)).contMDiff.comp ht).smul
      (contMDiff_coe_sphere.comp contMDiff_snd))

/-- `deSitterWarpedIso n` is a bijection onto `deSitterSpace (EuclideanSpace ℝ (Fin (n + 2)))`. -/
theorem deSitterWarpedIso_bijOn (n : ℕ) :
    Set.BijOn (deSitterWarpedIso n) Set.univ
      (PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2)))) := by
  refine ⟨fun p _ ↦ deSitterWarpedIso_mem_deSitterSpace n p, ?_, ?_⟩
  · intro p _ p' _ hpp'
    rw [deSitterWarpedIso_def, deSitterWarpedIso_def] at hpp'
    have ht : p.1.1 = p'.1.1 := Real.sinh_strictMono.injective (congrArg Prod.fst hpp')
    have hsnd : Real.cosh p.1.1 • (p.2 : EuclideanSpace ℝ (Fin (n + 2))) =
        Real.cosh p'.1.1 • (p'.2 : EuclideanSpace ℝ (Fin (n + 2))) := congrArg Prod.snd hpp'
    rw [ht] at hsnd
    have hq := smul_right_injective (EuclideanSpace ℝ (Fin (n + 2)))
      (Real.cosh_pos p'.1.1).ne' hsnd
    exact Prod.ext (Subtype.ext ht) (Subtype.ext hq)
  · intro x hx
    let t : ℝ := Real.arsinh x.1
    have hcosh : Real.cosh t = ‖x.2‖ := by
      rw [Real.cosh_arsinh, ← PaperLib.Geometry.Hyperboloid.norm_snd_sq_eq_one_add_fst_sq hx,
        Real.sqrt_sq (norm_nonneg _)]
    have hcpos : 0 < Real.cosh t := Real.cosh_pos t
    let qv : EuclideanSpace ℝ (Fin (n + 2)) := (Real.cosh t)⁻¹ • x.2
    have hqmem : qv ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [qv]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hcpos, ← hcosh,
        inv_mul_cancel₀ hcpos.ne']
    refine ⟨(⟨t, trivial⟩, ⟨qv, hqmem⟩), Set.mem_univ _, ?_⟩
    rw [deSitterWarpedIso_apply]
    ext1
    · exact Real.sinh_arsinh x.1
    · dsimp only [qv]; rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]

/-- Metric pullback identity: `𝔉` is an isometric immersion (hence an isometry onto `𝕊_1^{n+2}`)
from `-ℝ ×_{cosh} 𝕊^{n+1}` to `(L^{n+3}, minkowskiMetric)`. -/
theorem deSitterWarpedIso_pullback_minkowskiMetric (n : ℕ)
    (p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) p) :
    minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2))) (deSitterWarpedIso n p)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
          (deSitterWarpedIso n) p v)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2)))
          (deSitterWarpedIso n) p w) =
      deSitterWarpedMetric n p v w := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let I := 𝓘(ℝ, ℝ).prod (𝓡 (n + 1))
  let coord : TangentSpace I p → ℝ := fun u ↦
    NormedSpace.fromTangentSpace p.1.1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1)
  let dq : TangentSpace I p → E := fun u ↦
    mvfderiv (𝓡 (n + 1)) ((↑) : Metric.sphere (0 : E) 1 → E) p.2 (tangentSpaceProdEquiv p u).2
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ × E) (deSitterWarpedIso n) p :=
    ((deSitterWarpedIso_contMDiff n) p).mdifferentiableAt (by simp)
  have h2_d : MDifferentiableAt I 𝓘(ℝ)
      (fun y : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : E) 1 ↦ Real.cosh y.1.1) p :=
    (((Real.contDiff_cosh (n := ∞)).contMDiff.comp
      (contMDiff_subtype_val.comp contMDiff_fst)) p).mdifferentiableAt (by simp)
  have hq_d : MDifferentiableAt I 𝓘(ℝ, E)
      (fun y : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : E) 1 ↦ (y.2 : E)) p :=
    ((contMDiff_coe_sphere (m := ∞).comp contMDiff_snd) p).mdifferentiableAt (by simp)
  have h_open : ∀ (h : ℝ → ℝ) (hh : DifferentiableAt ℝ h p.1.1) (u : TangentSpace I p),
      mvfderiv I (fun y : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : E) 1 ↦ h y.1.1) p u =
        coord u * deriv h p.1.1 := fun h hh u ↦ by
    have hv1 (w₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) :
        mvfderiv 𝓘(ℝ, ℝ) (h ∘ Subtype.val) p.1 w₁ =
          NormedSpace.fromTangentSpace p.1.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 w₁) *
            deriv h p.1.1 := by
      rw [mvfderiv_openReal_eq_mul_timeDeriv, timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hh]
    have hv1_u := hv1 (tangentSpaceProdEquiv p u).1
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply (I := 𝓘(ℝ, ℝ)) (J := 𝓡 (n + 1)) p u] at hv1_u
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) ((h ∘ Subtype.val) ∘ Prod.fst) p u = _
    rw [TauCeti.mvfderiv_comp_fst_apply (I := 𝓘(ℝ, ℝ)) (J := 𝓡 (n + 1)) (h ∘ Subtype.val) p u]
    exact hv1_u.trans (by
      dsimp only [coord]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply (I := 𝓘(ℝ, ℝ)) (J := 𝓡 (n + 1)) p u])
  have h_q (u : TangentSpace I p) :
      mvfderiv I (fun y : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : E) 1 ↦ (y.2 : E)) p u = dq u := by
    change mvfderiv I (((↑) : Metric.sphere (0 : E) 1 → E) ∘ Prod.snd) p u = _
    rw [TauCeti.mvfderiv_comp_snd_apply]
    dsimp only [dq]; rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  have h_eval (u : TangentSpace I p) :
      (mfderiv I 𝓘(ℝ, ℝ × E) (deSitterWarpedIso n) p u).1 = coord u * Real.cosh p.1.1 ∧
      (mfderiv I 𝓘(ℝ, ℝ × E) (deSitterWarpedIso n) p u).2 =
        (coord u * Real.sinh p.1.1) • (p.2 : E) + Real.cosh p.1.1 • dq u := by
    have hfst := (ContinuousLinearMap.fst ℝ ℝ E).mvfderiv_comp_apply hd u
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ E).mvfderiv_comp_apply hd u
    have hc := Real.hasDerivAt_cosh p.1.1
    have hs := Real.hasDerivAt_sinh p.1.1
    refine ⟨?_, ?_⟩
    · change ContinuousLinearMap.fst ℝ ℝ E (mvfderiv I (deSitterWarpedIso n) p u) = _
      change mvfderiv I
        (fun y : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : E) 1 ↦ Real.sinh y.1.1) p u =
        ContinuousLinearMap.fst ℝ ℝ E (mvfderiv I (deSitterWarpedIso n) p u) at hfst
      rw [← hfst, h_open Real.sinh hs.differentiableAt u, hs.deriv]
    · change ContinuousLinearMap.snd ℝ ℝ E (mvfderiv I (deSitterWarpedIso n) p u) = _
      change mvfderiv I
        ((fun y : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : E) 1 ↦ Real.cosh y.1.1) •
          (fun y : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : E) 1 ↦ (y.2 : E))) p u =
        ContinuousLinearMap.snd ℝ ℝ E (mvfderiv I (deSitterWarpedIso n) p u) at hsnd
      rw [← hsnd, mvfderiv_smul h2_d hq_d, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, h_open Real.cosh hc.differentiableAt u, hc.deriv,
        h_q u, add_comm]
  have hmb := minkowskiBilinCLM_apply E
    (mfderiv I 𝓘(ℝ, ℝ × E) (deSitterWarpedIso n) p v)
    (mfderiv I 𝓘(ℝ, ℝ × E) (deSitterWarpedIso n) p w)
  rw [minkowskiMetric_apply, hmb]
  rw [(h_eval v).1, (h_eval v).2, (h_eval w).1, (h_eval w).2, deSitterWarpedMetric_apply]
  have hqq : inner ℝ (p.2 : E) (p.2 : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_zero_right, Metric.mem_sphere.mp p.2.2, one_pow]
  have hqdqv : inner ℝ (p.2 : E) (dq v) = 0 := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p.2 _
  have hqdqw : inner ℝ (p.2 : E) (dq w) = 0 := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p.2 _
  have hdqvq : inner ℝ (dq v) (p.2 : E) = 0 := (real_inner_comm _ _).trans hqdqv
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hqq, hqdqw, hdqvq, mul_zero, add_zero, zero_add]
  have hch := Real.cosh_sq_sub_sinh_sq p.1.1
  linear_combination -(coord v * coord w) * hch

end DeSitterWarpedProduct

section DeSitterParallelAndRuling

/-- The parallel hypersurface `S = {q ∈ 𝕊^{n+1} | ⟨e_{n+3}, q⟩ = cos θ₀}` in `𝕊^{n+1}`. -/
def deSitterParallel (n : ℕ) (θ₀ : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
  {q | inner ℝ (snocCLE (n + 1) (0, 1)) (q : EuclideanSpace ℝ (Fin (n + 2))) = Real.cos θ₀}

/-- Unfolding lemma for `deSitterParallel`. -/
lemma deSitterParallel_def (n : ℕ) (θ₀ : ℝ) :
    deSitterParallel n θ₀ =
      {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 |
        inner ℝ (snocCLE (n + 1) (0, 1)) (q : EuclideanSpace ℝ (Fin (n + 2))) =
          Real.cos θ₀} := by rfl

/-- Membership characterization for `deSitterParallel`. -/
@[simp, grind =]
lemma mem_deSitterParallel {n : ℕ} {θ₀ : ℝ}
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1} :
    q ∈ deSitterParallel n θ₀ ↔
      inner ℝ (snocCLE (n + 1) (0, 1)) (q : EuclideanSpace ℝ (Fin (n + 2))) =
        Real.cos θ₀ := Iff.rfl

private lemma inner_pole_sphere_eq_last (n : ℕ) (q : EuclideanSpace ℝ (Fin (n + 2))) :
    inner ℝ (snocCLE (n + 1) (0, 1)) q = q (Fin.last (n + 1)) := by
  rw [inner_snocCLE_symm (n + 1)]; simp

/-- Coordinate characterization of `deSitterParallel` in terms of the last coordinate of `q`. -/
lemma mem_deSitterParallel_iff_last {n : ℕ} {θ₀ : ℝ}
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1} :
    q ∈ deSitterParallel n θ₀ ↔
      (q : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) = Real.cos θ₀ := by
  rw [mem_deSitterParallel, inner_pole_sphere_eq_last]

/-- Signed distance function `r(q) = θ₀ - arccos ⟨e_{n+3}, q⟩` to the parallel `S ⊂ 𝕊^{n+1}`. -/
def deSitterSignedDist (n : ℕ) (θ₀ : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) : ℝ :=
  θ₀ - Real.arccos (inner ℝ (snocCLE (n + 1) (0, 1)) (q : EuclideanSpace ℝ (Fin (n + 2))))

/-- Unfolding lemma for `deSitterSignedDist`. -/
lemma deSitterSignedDist_def (n : ℕ) (θ₀ : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    deSitterSignedDist n θ₀ q =
      θ₀ - Real.arccos
        (inner ℝ (snocCLE (n + 1) (0, 1)) (q : EuclideanSpace ℝ (Fin (n + 2)))) := by rfl

/-- Coordinate expression `θ₀ - arccos (q_{n+3})` for `deSitterSignedDist`. -/
lemma deSitterSignedDist_eq (n : ℕ) (θ₀ : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    deSitterSignedDist n θ₀ q =
      θ₀ - Real.arccos ((q : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) := by
  rw [deSitterSignedDist_def, inner_pole_sphere_eq_last]

private lemma abs_last_le_one_of_mem_sphere {n : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    |(q : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))| ≤ 1 := by
  have hnorm : ‖(q : EuclideanSpace ℝ (Fin (n + 2)))‖ = 1 := by
    rw [← dist_zero_right, Metric.mem_sphere.mp q.2]
  have hsq : ((q : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have h1 := congrArg (· ^ 2) hnorm
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc] at h1
    have hnn : 0 ≤ ∑ i : Fin (n + 1), ((q : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)

/-- For `θ₀ ∈ [0, π]`, `q` lies on the parallel `S` iff `deSitterSignedDist n θ₀ q = 0`. -/
theorem mem_deSitterParallel_iff_signedDist_eq_zero {n : ℕ} {θ₀ : ℝ}
    (hθ : θ₀ ∈ Set.Icc 0 Real.pi)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    q ∈ deSitterParallel n θ₀ ↔ deSitterSignedDist n θ₀ q = 0 := by
  rw [mem_deSitterParallel_iff_last, deSitterSignedDist_eq, sub_eq_zero]
  constructor
  · intro hq; rw [hq, Real.arccos_cos hθ.1 hθ.2]
  · intro hq
    have habs := abs_last_le_one_of_mem_sphere q
    rw [abs_le] at habs
    have hcos := congrArg Real.cos hq
    rw [Real.cos_arccos habs.1 habs.2] at hcos
    exact hcos.symm

/-- The Gudermannian function `g(s) = ∫₀ˢ (cosh τ)⁻¹ dτ`. -/
def gudermannian (s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..s, (Real.cosh τ)⁻¹

/-- Unfolding lemma for `gudermannian`. -/
lemma gudermannian_def (s : ℝ) : gudermannian s = ∫ τ in (0 : ℝ)..s, (Real.cosh τ)⁻¹ := by rfl

/-- `gudermannian 0 = 0`. -/
@[simp] lemma gudermannian_zero : gudermannian 0 = 0 := by
  rw [gudermannian_def, intervalIntegral.integral_same]

/-- Explicit closed form `gudermannian s = arctan (sinh s)`. -/
theorem gudermannian_eq_arctan_sinh (s : ℝ) :
    gudermannian s = Real.arctan (Real.sinh s) := by
  rw [gudermannian_def]
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun x ↦ Real.arctan (Real.sinh x)) (Real.cosh τ)⁻¹ τ := fun τ _ ↦ by
    have hcomp := (Real.hasDerivAt_arctan' (Real.sinh τ)).comp τ (Real.hasDerivAt_sinh τ)
    have hch : 1 + Real.sinh τ ^ 2 = Real.cosh τ ^ 2 := by
      have h := Real.cosh_sq_sub_sinh_sq τ; linarith
    have hcpos : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
    have hval : (1 + Real.sinh τ ^ 2)⁻¹ * Real.cosh τ = (Real.cosh τ)⁻¹ := by
      rw [hch]; field_simp [hcpos]
    exact hval ▸ hcomp
  have hint : IntervalIntegrable (fun τ : ℝ ↦ (Real.cosh τ)⁻¹) volume 0 s :=
    (Real.continuous_cosh.inv₀ fun τ ↦ (Real.cosh_pos τ).ne').intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Right-inverse identity `gudermannian (arsinh (tan y)) = y` for `|y| < π / 2`. -/
theorem gudermannian_arsinh_tan {y : ℝ} (hy : |y| < Real.pi / 2) :
    gudermannian (Real.arsinh (Real.tan y)) = y := by
  rw [gudermannian_eq_arctan_sinh, Real.sinh_arsinh]
  exact Real.arctan_tan (abs_lt.mp hy).1 (abs_lt.mp hy).2

/-- Null graph function `f(q) = arsinh (tan (r(q))) = (g⁻¹ ∘ r)(q)` on `𝕊^{n+1}`. -/
def deSitterNullGraph (n : ℕ) (θ₀ : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) : ℝ :=
  Real.arsinh (Real.tan (deSitterSignedDist n θ₀ q))

/-- Unfolding lemma for `deSitterNullGraph`. -/
lemma deSitterNullGraph_def (n : ℕ) (θ₀ : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    deSitterNullGraph n θ₀ q = Real.arsinh (Real.tan (deSitterSignedDist n θ₀ q)) := by rfl

/-- `gudermannian (deSitterNullGraph n θ₀ q) = deSitterSignedDist n θ₀ q` whenever
`|deSitterSignedDist n θ₀ q| < π / 2`. -/
theorem gudermannian_deSitterNullGraph {n : ℕ} {θ₀ : ℝ}
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1}
    (hr : |deSitterSignedDist n θ₀ q| < Real.pi / 2) :
    gudermannian (deSitterNullGraph n θ₀ q) = deSitterSignedDist n θ₀ q :=
  gudermannian_arsinh_tan hr

/-- **Hyperplane intersection identity**: for `θ₀ ∈ [0, π]` and `|r(q)| < π / 2`, the image
`𝔉(f(q), q) ∈ 𝕊_1^{n+2}` satisfies `x_{n+3} = cos θ₀ + √(1 - cos² θ₀) * x₁`. -/
theorem deSitterNullGraph_hyperplane_eq {n : ℕ} {θ₀ : ℝ}
    (hθ : θ₀ ∈ Set.Icc 0 Real.pi)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1}
    (hr : |deSitterSignedDist n θ₀ q| < Real.pi / 2) :
    (deSitterWarpedIso n (⟨deSitterNullGraph n θ₀ q, trivial⟩, q)).2 (Fin.last (n + 1)) =
      Real.cos θ₀ + Real.sqrt (1 - Real.cos θ₀ ^ 2) *
        (deSitterWarpedIso n (⟨deSitterNullGraph n θ₀ q, trivial⟩, q)).1 := by
  rw [deSitterWarpedIso_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, deSitterNullGraph_def, Real.sinh_arsinh,
    Real.cosh_arsinh]
  set r : ℝ := deSitterSignedDist n θ₀ q
  have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo (abs_lt.mp hr)
  have hcos_ne : Real.cos r ≠ 0 := hcos_pos.ne'
  have hsqrt_tan : Real.sqrt (1 + Real.tan r ^ 2) = (Real.cos r)⁻¹ := by
    have h1 : 1 + Real.tan r ^ 2 = (Real.cos r)⁻¹ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_ne),
        Real.cos_sq_add_sin_sq, one_div, inv_pow]
    rw [h1, Real.sqrt_sq (inv_pos.mpr hcos_pos).le]
  have hsqrt_sin : Real.sqrt (1 - Real.cos θ₀ ^ 2) = Real.sin θ₀ := by
    have h := Real.sin_sq_add_cos_sq θ₀
    rw [show 1 - Real.cos θ₀ ^ 2 = Real.sin θ₀ ^ 2 by linarith,
      Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
  have habs := abs_last_le_one_of_mem_sphere q
  rw [abs_le] at habs
  have hlast : (q : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) =
      Real.cos (θ₀ - r) := by
    have hr_def := deSitterSignedDist_eq n θ₀ q
    have harc : θ₀ - r =
        Real.arccos ((q : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) := by linarith
    rw [harc, Real.cos_arccos habs.1 habs.2]
  rw [hsqrt_tan, hsqrt_sin, hlast, Real.cos_sub, Real.tan_eq_sin_div_cos]
  field_simp [hcos_ne]

/-- Ruling parametrization `(s, φ) ↦ (s, R(s) φ, α + √(1 - α²) s)` into `𝕊_1^{n+2}`. -/
def deSitterRulingMap (n : ℕ) (α : ℝ) (φ : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin (n + 2)) :=
  (s, snocCLE (n + 1) (deSitterR α s • φ, α + Real.sqrt (1 - α ^ 2) * s))

/-- Unfolding lemma for `deSitterRulingMap`. -/
lemma deSitterRulingMap_def (n : ℕ) (α : ℝ) (φ : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) :
    deSitterRulingMap n α φ s =
      (s, snocCLE (n + 1) (deSitterR α s • φ, α + Real.sqrt (1 - α ^ 2) * s)) := by rfl

/-- First coordinate of `deSitterRulingMap`. -/
@[simp, grind =]
lemma deSitterRulingMap_fst (n : ℕ) (α : ℝ) (φ : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) :
    (deSitterRulingMap n α φ s).1 = s := by rfl

/-- Second coordinate of `deSitterRulingMap`. -/
@[simp, grind =]
lemma deSitterRulingMap_snd (n : ℕ) (α : ℝ) (φ : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) :
    (deSitterRulingMap n α φ s).2 =
      snocCLE (n + 1) (deSitterR α s • φ, α + Real.sqrt (1 - α ^ 2) * s) := by rfl

/-- Velocity vector `∂/∂s = (1, α φ, √(1 - α²))` along the ruling parametrization. -/
def deSitterRulingDeriv (n : ℕ) (α : ℝ) (φ : EuclideanSpace ℝ (Fin (n + 1))) :
    ℝ × EuclideanSpace ℝ (Fin (n + 2)) :=
  (1, snocCLE (n + 1) (α • φ, Real.sqrt (1 - α ^ 2)))

/-- Unfolding lemma for `deSitterRulingDeriv`. -/
lemma deSitterRulingDeriv_def (n : ℕ) (α : ℝ) (φ : EuclideanSpace ℝ (Fin (n + 1))) :
    deSitterRulingDeriv n α φ = (1, snocCLE (n + 1) (α • φ, Real.sqrt (1 - α ^ 2))) := by rfl

/-- First coordinate of `deSitterRulingDeriv`. -/
@[simp, grind =]
lemma deSitterRulingDeriv_fst (n : ℕ) (α : ℝ) (φ : EuclideanSpace ℝ (Fin (n + 1))) :
    (deSitterRulingDeriv n α φ).1 = 1 := by rfl

/-- Second coordinate of `deSitterRulingDeriv`. -/
@[simp, grind =]
lemma deSitterRulingDeriv_snd (n : ℕ) (α : ℝ) (φ : EuclideanSpace ℝ (Fin (n + 1))) :
    (deSitterRulingDeriv n α φ).2 = snocCLE (n + 1) (α • φ, Real.sqrt (1 - α ^ 2)) := by rfl

/-- For `α ∈ [0, 1]` and unit `φ : ℝ^{n+1}`, `deSitterRulingMap n α φ s` lies in `𝕊_1^{n+2}`. -/
theorem mem_deSitterSpace_rulingMap {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {φ : EuclideanSpace ℝ (Fin (n + 1))} (hφ : ‖φ‖ = 1) (s : ℝ) :
    deSitterRulingMap n α φ s ∈
      PaperLib.Geometry.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin (n + 2))) := by
  rw [PaperLib.Geometry.Hyperboloid.mem_deSitterSpace_iff, TauCeti.lorentzForm_apply,
    deSitterRulingMap_fst, deSitterRulingMap_snd, inner_snocCLE, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hφ, one_pow, mul_one, deSitterR_def]
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 :=
    Real.sq_sqrt (by nlinarith [hα.1, hα.2])
  have h1 : (α * s - Real.sqrt (1 - α ^ 2)) * (α * s - Real.sqrt (1 - α ^ 2)) +
      (α + Real.sqrt (1 - α ^ 2) * s) * (α + Real.sqrt (1 - α ^ 2) * s) - s * s =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2 - 1) * s ^ 2 +
        (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) := by ring
  rw [h1, hsq]; ring

/-- For `α ∈ [0, 1]`, unit `φ : ℝ^{n+1}`, and `s > 0`, `deSitterRulingMap n α φ s ∈ Λ_α⁺`. -/
theorem mem_deSitterLightConeAlpha_rulingMap {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {φ : EuclideanSpace ℝ (Fin (n + 1))} (hφ : ‖φ‖ = 1) {s : ℝ} (hs : 0 < s) :
    deSitterRulingMap n α φ s ∈ deSitterLightConeAlpha n α := by
  refine ⟨mem_deSitterSpace_rulingMap hα hφ s, ?_, hs⟩
  rw [deSitterRulingMap_fst, deSitterRulingMap_snd, snocCLE_apply_last]

/-- Derivative of the ruling curve `s ↦ deSitterRulingMap n α φ s`. -/
theorem hasDerivAt_deSitterRulingMap (n : ℕ) (α : ℝ)
    (φ : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) :
    HasDerivAt (deSitterRulingMap n α φ) (deSitterRulingDeriv n α φ) s := by
  have hR : HasDerivAt (deSitterR α) α s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ α * x - Real.sqrt (1 - α ^ 2)) (α * 1 - 0) s :=
      ((hasDerivAt_id s).const_mul α).sub (hasDerivAt_const s _)
    rw [mul_one, sub_zero] at h1
    have heq : deSitterR α = fun x : ℝ ↦ α * x - Real.sqrt (1 - α ^ 2) :=
      funext fun x ↦ deSitterR_def α x
    rwa [heq]
  have hvec : HasDerivAt (fun x : ℝ ↦ deSitterR α x • φ) (α • φ) s := hR.smul_const φ
  have hlast : HasDerivAt (fun x : ℝ ↦ α + Real.sqrt (1 - α ^ 2) * x)
      (Real.sqrt (1 - α ^ 2)) s := by
    have h1 := (hasDerivAt_const s α).add ((hasDerivAt_id s).const_mul (Real.sqrt (1 - α ^ 2)))
    rwa [zero_add, mul_one] at h1
  have hsnd : HasDerivAt
      (fun x : ℝ ↦ snocCLE (n + 1) (deSitterR α x • φ, α + Real.sqrt (1 - α ^ 2) * x))
      (snocCLE (n + 1) (α • φ, Real.sqrt (1 - α ^ 2))) s :=
    (snocCLE (n + 1)).hasFDerivAt.comp_hasDerivAt s (hvec.prodMk hlast)
  exact (hasDerivAt_id s).prodMk hsnd

/-- For `α ∈ [0, 1]` and unit `φ : ℝ^{n+1}`, `deSitterRulingDeriv n α φ` is a null vector in
`L^{n+3}`. -/
theorem lorentzForm_deSitterRulingDeriv_self {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {φ : EuclideanSpace ℝ (Fin (n + 1))} (hφ : ‖φ‖ = 1) :
    TauCeti.lorentzForm (deSitterRulingDeriv n α φ) (deSitterRulingDeriv n α φ) = 0 := by
  rw [TauCeti.lorentzForm_apply, deSitterRulingDeriv_fst, deSitterRulingDeriv_snd,
    inner_snocCLE, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ,
    one_pow, mul_one]
  have hsq : Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - α ^ 2) = 1 - α ^ 2 :=
    Real.mul_self_sqrt (by nlinarith [hα.1, hα.2])
  rw [hsq]; ring

end DeSitterParallelAndRuling

end Papers.arxiv_2508_13852

end
