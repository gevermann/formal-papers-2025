module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. McGinnis, Xinbo Li, Toshiyuki
   Ogawa, Yoichiro Mori, "Isochronal Phase Reduction and Speed Correction of a Pulse in a
   Stochastic Kinematic Model", arXiv:2508.09455 (v1), https://arxiv.org/abs/2508.09455v1, DOI:
   https://doi.org/10.1137/25m1787720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.OrderClosed

/-!
# Torus Boundary-Fixing and Midpoint-Width Coordinates

Modulo-`L` coordinates on `AddCircle L = ℝ / (L ℤ)`, open connected excited/relaxation arcs
`E_{(x_-, x_+)}` and `R_{(x_-, x_+)}`, the piecewise-affine boundary-fixing homeomorphism and its
spatial/time derivatives, midpoint-half-width coordinates `(θ, ρ)`, transformed Fourier modes, and
the shifted inverse coordinate `x(ξ, ρ)`.

## Main declarations

* **Modulo-`L` representative and arcs**: `modL`, `excitedRegion`, `relaxRegion`,
  `mem_relaxRegion_iff_modL_gt`, `disjoint_excitedRegion_relaxRegion`,
  `excitedRegion_union_relaxRegion`, `isOpen_excitedRegion`, `isOpen_relaxRegion`,
  `isConnected_excitedRegion`, `isConnected_relaxRegion`.
* **Boundary-fixing homeomorphism & derivatives**: `boundaryFixMap`, `boundaryFixInv`,
  `boundaryFixHomeomorph`, `bijOn_boundaryFixMap_excited`, `bijOn_boundaryFixMap_relax`,
  `invCoordExcitedReal`, `invCoordRelaxReal`, `hasDerivAt_invCoordExcited_xi`,
  `hasDerivAt_invCoordRelax_xi`, `hasDerivAt_invCoordExcited_time`,
  `hasDerivAt_invCoordRelax_time`.
* **Midpoint-width coordinates, Fourier modes & Erratum 1**: `midpointCoord`, `halfWidthCoord`,
  `midpointWidthEquiv`, `hasDerivAt_halfWidth`, `hasDerivAt_midpoint`, `shiftedInvCoord`,
  `sin_fourierMode_boundaryFixInv_*`, `cos_fourierMode_boundaryFixInv_*`,
  `sin_fourierMode_shiftedInvCoord_*`, and `line660_printed_shifted_coord_false`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2508.09455v1`), Sections 2–2.2
(lines 376–394, 459, 463–506, 592–605, 625–627, 637–665).

## Formalization Notes
Line 660 of `main.tex` (`arXiv:2508.09455v1`) prints an extraneous `2 π n` factor in the
`R`-branch of `x(ξ, ρ)`; see `shiftedInvCoord` and `line660_printed_shifted_coord_false`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_09455

open Set Filter Topology

/-! ### 1. Modulo-`L` representative on `AddCircle L` -/
section ModL
variable {L : ℝ} (hL : 0 < L)

/-- Canonical modulo-`L` representative in `[0, L)` of a point on `AddCircle L`. -/
def modL (x : AddCircle L) : ℝ := (QuotientAddGroup.equivIcoMod hL 0 x : ℝ)
theorem modL_def (x : AddCircle L) : modL hL x = (QuotientAddGroup.equivIcoMod hL 0 x : ℝ) := rfl
theorem modL_nonneg (x : AddCircle L) : 0 ≤ modL hL x := (QuotientAddGroup.equivIcoMod hL 0 x).2.1
theorem modL_lt (x : AddCircle L) : modL hL x < L := by
  rw [modL_def]; simpa only [zero_add] using (QuotientAddGroup.equivIcoMod hL 0 x).2.2
@[simp] theorem coe_modL (x : AddCircle L) : ((modL hL x : ℝ) : AddCircle L) = x := by
  have : Fact (0 < L) := ⟨hL⟩; exact AddCircle.coe_equivIco (p := L) (a := 0)
theorem modL_coe_of_mem {r : ℝ} (hr : r ∈ Ico 0 L) : modL hL (r : AddCircle L) = r := by
  have : Fact (0 < L) := ⟨hL⟩
  exact AddCircle.equivIco_coe_of_mem (p := L) (a := 0) (by rwa [zero_add])

private lemma modL_eq_of_mem {x : AddCircle L} {r : ℝ} (hr : r ∈ Ico 0 L)
    (hx : (r : AddCircle L) = x) : modL hL x = r := hx ▸ modL_coe_of_mem hL hr
private lemma modL_injective : Function.Injective (modL hL) := fun x y h ↦ by
  rw [← coe_modL hL x, ← coe_modL hL y, h]

@[simp] theorem modL_zero : modL hL (0 : AddCircle L) = 0 := by
  simpa using modL_coe_of_mem hL (left_mem_Ico.mpr hL)
@[simp] theorem modL_eq_zero_iff {x : AddCircle L} : modL hL x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by rw [← coe_modL hL x, h]; rfl, fun h ↦ h ▸ modL_zero hL⟩
theorem modL_pos_iff {x : AddCircle L} : 0 < modL hL x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (modL_nonneg hL x), ne_comm, ne_eq, modL_eq_zero_iff]
theorem modL_neg_of_ne_zero {x : AddCircle L} (hx : x ≠ 0) : modL hL (-x) = L - modL hL x :=
  modL_eq_of_mem hL ⟨by linarith [modL_lt hL x], by linarith [(modL_pos_iff hL).mpr hx]⟩ <| by
    rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, coe_modL, zero_sub]
theorem modL_sub_add_modL_sub_symm {x₁ x₂ : AddCircle L} (hne : x₁ ≠ x₂) :
    modL hL (x₁ - x₂) + modL hL (x₂ - x₁) = L := by
  rw [show x₂ - x₁ = -(x₁ - x₂) by abel, modL_neg_of_ne_zero hL (sub_ne_zero.mpr hne)]; ring

private lemma modL_sub_eq_sub_of_le {x y z : AddCircle L}
    (hle : modL hL (y - z) ≤ modL hL (x - z)) :
    modL hL (x - y) = modL hL (x - z) - modL hL (y - z) :=
  modL_eq_of_mem hL ⟨by linarith, by linarith [modL_lt hL (x - z), modL_nonneg hL (y - z)]⟩ <| by
    rw [QuotientAddGroup.mk_sub, coe_modL, coe_modL]; abel
private lemma modL_sub_eq_add_sub_of_lt {x y z : AddCircle L}
    (hlt : modL hL (x - z) < modL hL (y - z)) :
    modL hL (x - y) = L + modL hL (x - z) - modL hL (y - z) :=
  modL_eq_of_mem hL ⟨by linarith [modL_nonneg hL (x - z), modL_lt hL (y - z)], by linarith⟩ <| by
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, AddCircle.coe_period, coe_modL, coe_modL,
      zero_add]; abel

/-- `modL hL` is continuous at every nonzero point of `AddCircle L`. -/
theorem continuousAt_modL {x : AddCircle L} (hx : x ≠ 0) : ContinuousAt (modL hL) x := by
  have : Fact (0 < L) := ⟨hL⟩
  exact continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco L 0 (by simpa using hx))

/-- Differentiability of `modL hL` along a lifted real path away from `0 : AddCircle L`. -/
theorem hasDerivAt_modL_coe {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t)
    (h0 : (f t : AddCircle L) ≠ 0) : HasDerivAt (fun s ↦ modL hL (f s : AddCircle L)) f' t := by
  set c : ℝ := modL hL (f t : AddCircle L) - f t
  have hc : (c : AddCircle L) = 0 := by dsimp [c]; rw [coe_modL, sub_self]
  have hev : ∀ᶠ s in 𝓝 t, f s + c ∈ Ioo 0 L :=
    (hf.continuousAt.add continuousAt_const).preimage_mem_nhds <| isOpen_Ioo.mem_nhds <| by
      simpa [c] using And.intro ((modL_pos_iff hL).mpr h0) (modL_lt hL (f t : AddCircle L))
  refine (hf.add_const c).congr_of_eventuallyEq (hev.mono fun s hs ↦ ?_)
  dsimp only; rw [← show ((f s + c : ℝ) : AddCircle L) = (f s : AddCircle L) by
    rw [QuotientAddGroup.mk_add, hc, add_zero], modL_coe_of_mem hL (Ioo_subset_Ico_self hs)]
private lemma hasDerivAt_modL_sub {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hne : (f t : AddCircle L) ≠ (g t : AddCircle L)) :
    HasDerivAt (fun s ↦ modL hL ((f s : AddCircle L) - (g s : AddCircle L))) (f' - g') t := by
  simpa only [Pi.sub_apply, QuotientAddGroup.mk_sub] using hasDerivAt_modL_coe hL (hf.sub hg)
    (by rw [Pi.sub_apply, QuotientAddGroup.mk_sub]; exact sub_ne_zero.mpr hne)
end ModL

private lemma trig_fourier_eq_of_coe_eq {L : ℝ} (hL : 0 < L) (n : ℕ) {x y : ℝ}
    (hxy : (x : AddCircle L) = (y : AddCircle L)) {trig : ℝ → ℝ}
    (hper : ∀ u (m : ℤ), trig (u + m * (2 * Real.pi)) = trig u) :
    trig (2 * Real.pi * n * x / L) = trig (2 * Real.pi * n * y / L) := by
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff (x - y)).mp
    (show ((x - y : ℝ) : AddCircle L) = 0 by rw [QuotientAddGroup.mk_sub, hxy, sub_self])
  have hx : x = y + (k : ℝ) * L := by
    linarith [show (k : ℝ) * L = x - y by simpa [zsmul_eq_mul] using hk]
  rw [show 2 * Real.pi * n * x / L = 2 * Real.pi * n * y / L + ((n : ℤ) * k : ℤ) * (2 * Real.pi)
    by rw [hx]; push_cast; have := hL.ne'; field_simp, hper]

/-! ### 2. Excited and relaxation open arcs on `AddCircle L` -/
section Regions
variable {L : ℝ} (hL : 0 < L)

/-- Excited open arc `E_{(x_-, x_+)} ⊆ AddCircle L` (points strictly from `x_-` to `x_+`). -/
def excitedRegion (xMinus xPlus : AddCircle L) : Set (AddCircle L) :=
  {x | 0 < modL hL (x - xMinus) ∧ modL hL (x - xMinus) < modL hL (xPlus - xMinus)}
theorem excitedRegion_def (xMinus xPlus : AddCircle L) : excitedRegion hL xMinus xPlus =
    {x | 0 < modL hL (x - xMinus) ∧ modL hL (x - xMinus) < modL hL (xPlus - xMinus)} := rfl
/-- Relaxation open arc `R_{(x_-, x_+)} ⊆ AddCircle L` (points strictly from `x_+` to `x_-`). -/
def relaxRegion (xMinus xPlus : AddCircle L) : Set (AddCircle L) :=
  {x | 0 < modL hL (x - xPlus) ∧ modL hL (x - xPlus) < modL hL (xMinus - xPlus)}
theorem relaxRegion_def (xMinus xPlus : AddCircle L) : relaxRegion hL xMinus xPlus =
    {x | 0 < modL hL (x - xPlus) ∧ modL hL (x - xPlus) < modL hL (xMinus - xPlus)} := rfl
@[simp] theorem excitedRegion_mem_iff_modL_sub (xMinus xPlus x : AddCircle L) :
    x ∈ excitedRegion hL xMinus xPlus ↔
      0 < modL hL (x - xMinus) ∧ modL hL (x - xMinus) < modL hL (xPlus - xMinus) := Iff.rfl
@[simp] theorem relaxRegion_mem_iff_modL_sub (xMinus xPlus x : AddCircle L) :
    x ∈ relaxRegion hL xMinus xPlus ↔
      0 < modL hL (x - xPlus) ∧ modL hL (x - xPlus) < modL hL (xMinus - xPlus) := Iff.rfl
theorem relaxRegion_eq_excitedRegion_swap (xMinus xPlus : AddCircle L) :
    relaxRegion hL xMinus xPlus = excitedRegion hL xPlus xMinus := rfl

variable {xMinus xPlus : AddCircle L}

/-- Characterization of `R_{(x_-, x_+)}` in terms of cyclic distance from `x_-`. -/
theorem mem_relaxRegion_iff_modL_gt (hne : xPlus ≠ xMinus) (x : AddCircle L) :
    x ∈ relaxRegion hL xMinus xPlus ↔ modL hL (xPlus - xMinus) < modL hL (x - xMinus) := by
  have hsum := modL_sub_add_modL_sub_symm hL hne
  refine ⟨fun ⟨hpos, hlt⟩ ↦ lt_of_not_ge fun hle ↦ (lt_or_eq_of_le hle).elim
    (fun hlt' ↦ by linarith [modL_sub_eq_add_sub_of_lt hL hlt', modL_nonneg hL (x - xMinus)])
    (fun heq' ↦ by simp [sub_left_inj.mp (modL_injective hL heq')] at hpos), fun hgt ↦
    ⟨by linarith [modL_sub_eq_sub_of_le hL hgt.le],
     by linarith [modL_sub_eq_sub_of_le hL hgt.le, modL_lt hL (x - xMinus)]⟩⟩

/-- Disjointness of `E_{(x_-, x_+)}` and `R_{(x_-, x_+)}` when `x_+ ≠ x_-`. -/
theorem disjoint_excitedRegion_relaxRegion (hne : xPlus ≠ xMinus) :
    Disjoint (excitedRegion hL xMinus xPlus) (relaxRegion hL xMinus xPlus) :=
  Set.disjoint_left.mpr fun x hxE hxR ↦ by
    linarith [hxE.2, (mem_relaxRegion_iff_modL_gt hL hne x).mp hxR]

/-- The union of `E_{(x_-, x_+)}` and `R_{(x_-, x_+)}` is `{x_-, x_+}ᶜ` when `x_+ ≠ x_-`. -/
theorem excitedRegion_union_relaxRegion (hne : xPlus ≠ xMinus) :
    excitedRegion hL xMinus xPlus ∪ relaxRegion hL xMinus xPlus =
      ({xMinus, xPlus} : Set (AddCircle L))ᶜ := by
  ext x; simp only [mem_union, excitedRegion_mem_iff_modL_sub, mem_relaxRegion_iff_modL_gt hL hne,
    mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  have hdpos := (modL_pos_iff hL).mpr (sub_ne_zero.mpr hne)
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨fun e ↦ by simp [e] at h1, fun e ↦ by simp [e] at h2⟩)
    (fun h ↦ ⟨fun e ↦ by simp [e] at h; linarith, fun e ↦ by simp [e] at h⟩), fun ⟨hM, hP⟩ ↦
    (lt_or_gt_of_ne fun h ↦ hP (sub_left_inj.mp (modL_injective hL h))).imp
      (fun hlt ↦ ⟨(modL_pos_iff hL).mpr (sub_ne_zero.mpr hM), hlt⟩) id⟩

/-- The excited arc `E_{(x_-, x_+)}` is open in `AddCircle L`. -/
theorem isOpen_excitedRegion (xMinus xPlus : AddCircle L) :
    IsOpen (excitedRegion hL xMinus xPlus) := isOpen_iff_mem_nhds.mpr fun _ hx ↦
  (ContinuousAt.comp (g := modL hL) (f := fun y ↦ y - xMinus)
    (continuousAt_modL hL ((modL_pos_iff hL).mp hx.1))
    (continuousAt_id.sub continuousAt_const)).preimage_mem_nhds (isOpen_Ioo.mem_nhds hx)

/-- The relaxation arc `R_{(x_-, x_+)}` is open in `AddCircle L`. -/
theorem isOpen_relaxRegion (xMinus xPlus : AddCircle L) : IsOpen (relaxRegion hL xMinus xPlus) :=
  isOpen_excitedRegion hL xPlus xMinus

/-- The excited arc `E_{(x_-, x_+)}` is connected in `AddCircle L` when `x_+ ≠ x_-`. -/
theorem isConnected_excitedRegion (hne : xPlus ≠ xMinus) :
    IsConnected (excitedRegion hL xMinus xPlus) := by
  have himg : excitedRegion hL xMinus xPlus =
      (fun t : ℝ ↦ xMinus + (t : AddCircle L)) '' Ioo 0 (modL hL (xPlus - xMinus)) := by
    ext x; exact ⟨fun hx ↦ ⟨modL hL (x - xMinus), hx, by dsimp only; rw [coe_modL, add_sub_cancel]⟩,
      fun ⟨t, ht, htx⟩ ↦ htx ▸ by rw [excitedRegion_mem_iff_modL_sub, add_sub_cancel_left,
        modL_coe_of_mem hL ⟨ht.1.le, ht.2.trans (modL_lt hL _)⟩]; exact ht⟩
  rw [himg]; exact (isConnected_Ioo ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hne))).image _
    (continuous_const.add (AddCircle.continuous_mk' L)).continuousOn

/-- The relaxation arc `R_{(x_-, x_+)}` is connected in `AddCircle L` when `x_+ ≠ x_-`. -/
theorem isConnected_relaxRegion (hne : xPlus ≠ xMinus) :
    IsConnected (relaxRegion hL xMinus xPlus) := isConnected_excitedRegion hL hne.symm
end Regions

/-! ### 3. Boundary-fixing coordinate transformation, inverse, and derivatives -/
section BoundaryFix
variable {L : ℝ} (hL : 0 < L)

/-- Piecewise-affine boundary-fixing map `ξ(x, x_+, x_-)` sending `(x_-, x_+)` to reference
interfaces `(x_{-,*}, x_{+,*})` on `AddCircle L`. -/
def boundaryFixMap (xMinusStar xPlusStar xMinus xPlus x : AddCircle L) : AddCircle L :=
  if modL hL (x - xMinus) ≤ modL hL (xPlus - xMinus) then
    ((modL hL (x - xMinus) * modL hL (xPlusStar - xMinusStar) / modL hL (xPlus - xMinus) +
      modL hL xMinusStar : ℝ) : AddCircle L)
  else ((modL hL (x - xPlus) * modL hL (xMinusStar - xPlusStar) / modL hL (xMinus - xPlus) +
    modL hL xPlusStar : ℝ) : AddCircle L)
theorem boundaryFixMap_def (xMinusStar xPlusStar xMinus xPlus x : AddCircle L) :
    boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus x =
      if modL hL (x - xMinus) ≤ modL hL (xPlus - xMinus) then
        ((modL hL (x - xMinus) * modL hL (xPlusStar - xMinusStar) / modL hL (xPlus - xMinus) +
          modL hL xMinusStar : ℝ) : AddCircle L)
      else ((modL hL (x - xPlus) * modL hL (xMinusStar - xPlusStar) / modL hL (xMinus - xPlus) +
        modL hL xPlusStar : ℝ) : AddCircle L) := rfl
/-- Inverse boundary-fixing map `x(ξ, x_+, x_-)`, swapping reference and moving interfaces. -/
def boundaryFixInv (xMinusStar xPlusStar xMinus xPlus ξ : AddCircle L) : AddCircle L :=
  boundaryFixMap hL xMinus xPlus xMinusStar xPlusStar ξ
theorem boundaryFixInv_def (xMinusStar xPlusStar xMinus xPlus ξ : AddCircle L) :
    boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus ξ =
      boundaryFixMap hL xMinus xPlus xMinusStar xPlusStar ξ := rfl

variable {xMinusStar xPlusStar xMinus xPlus : AddCircle L}

@[simp] theorem boundaryFixMap_xMinus :
    boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus xMinus = xMinusStar := by
  simp [boundaryFixMap_def, modL_nonneg]
theorem boundaryFixMap_xPlus (hMov : xPlus ≠ xMinus) :
    boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus xPlus = xPlusStar := by
  simp only [boundaryFixMap_def, le_refl, ↓reduceIte]
  rw [mul_div_cancel_left₀ _ ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hMov)).ne',
    QuotientAddGroup.mk_add, coe_modL, coe_modL, sub_add_cancel]
theorem boundaryFixMap_self (hStar : xPlusStar ≠ xMinusStar) (x : AddCircle L) :
    boundaryFixMap hL xMinusStar xPlusStar xMinusStar xPlusStar x = x := by
  rw [boundaryFixMap_def]; split_ifs
  · rw [mul_div_cancel_right₀ _ ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hStar)).ne',
      QuotientAddGroup.mk_add, coe_modL, coe_modL, sub_add_cancel]
  · rw [mul_div_cancel_right₀ _ ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hStar.symm)).ne',
      QuotientAddGroup.mk_add, coe_modL, coe_modL, sub_add_cancel]

theorem boundaryFixMap_eq_on_excited {x : AddCircle L} (hx : x ∈ excitedRegion hL xMinus xPlus) :
    boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus x =
      ((modL hL (x - xMinus) * modL hL (xPlusStar - xMinusStar) / modL hL (xPlus - xMinus) +
        modL hL xMinusStar : ℝ) : AddCircle L) := by
  simp only [boundaryFixMap_def, hx.2.le, ↓reduceIte]
theorem boundaryFixMap_eq_on_relax (hMov : xPlus ≠ xMinus) {x : AddCircle L}
    (hx : x ∈ relaxRegion hL xMinus xPlus) :
    boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus x =
      ((modL hL (x - xPlus) * modL hL (xMinusStar - xPlusStar) / modL hL (xMinus - xPlus) +
        modL hL xPlusStar : ℝ) : AddCircle L) := by
  simp only [boundaryFixMap_def, not_le_of_gt ((mem_relaxRegion_iff_modL_gt hL hMov x).mp hx),
    ↓reduceIte]
theorem boundaryFixInv_eq_on_excited {ξ : AddCircle L}
    (hξ : ξ ∈ excitedRegion hL xMinusStar xPlusStar) :
    boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus ξ =
      ((modL hL (ξ - xMinusStar) * modL hL (xPlus - xMinus) / modL hL (xPlusStar - xMinusStar) +
        modL hL xMinus : ℝ) : AddCircle L) := boundaryFixMap_eq_on_excited hL hξ
theorem boundaryFixInv_eq_on_relax (hStar : xPlusStar ≠ xMinusStar) {ξ : AddCircle L}
    (hξ : ξ ∈ relaxRegion hL xMinusStar xPlusStar) :
    boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus ξ =
      ((modL hL (ξ - xPlusStar) * modL hL (xMinus - xPlus) / modL hL (xMinusStar - xPlusStar) +
        modL hL xPlus : ℝ) : AddCircle L) := boundaryFixMap_eq_on_relax hL hStar hξ

private lemma modL_affine_sub {c : AddCircle L} {t d dStar : ℝ}
    (ht : 0 < t ∧ t < d) (hdStar : 0 < dStar) (hdStarLt : dStar < L) :
    modL hL (((t * dStar / d + modL hL c : ℝ) : AddCircle L) - c) = t * dStar / d ∧
      0 < t * dStar / d ∧ t * dStar / d < dStar := by
  have hpos : 0 < t * dStar / d := div_pos (mul_pos ht.1 hdStar) (ht.1.trans ht.2)
  have hlt : t * dStar / d < dStar := by
    rw [div_lt_iff₀ (ht.1.trans ht.2), mul_comm]; exact mul_lt_mul_of_pos_left ht.2 hdStar
  exact ⟨by rw [QuotientAddGroup.mk_add, coe_modL, add_sub_cancel_right,
    modL_coe_of_mem hL ⟨hpos.le, hlt.trans hdStarLt⟩], hpos, hlt⟩
private lemma modL_affine_cancel {a b c d x : AddCircle L} (hcd : c ≠ d) (hab : a ≠ b)
    (hx : x ∈ excitedRegion hL b a) :
    ((modL hL (((modL hL (x - b) * modL hL (c - d) / modL hL (a - b) + modL hL d : ℝ) :
        AddCircle L) - d) * modL hL (a - b) / modL hL (c - d) + modL hL b : ℝ) : AddCircle L) =
      x := by
  have ⟨heq, _⟩ := modL_affine_sub hL (c := d) hx ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hcd))
    (modL_lt hL _)
  rw [heq, div_mul_cancel₀ _ ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hab)).ne',
    mul_div_cancel_right₀ _ ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hcd)).ne',
    QuotientAddGroup.mk_add, coe_modL, coe_modL, sub_add_cancel]

/-- `boundaryFixMap` maps `E_{(x_-, x_+)}` into `E_{(x_{-,*}, x_{+,*})}`. -/
theorem mapsTo_boundaryFixMap_excited (hStar : xPlusStar ≠ xMinusStar) :
    MapsTo (boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus)
      (excitedRegion hL xMinus xPlus) (excitedRegion hL xMinusStar xPlusStar) := fun _ hx ↦ by
  have ⟨heq, hioo⟩ := modL_affine_sub hL (c := xMinusStar) hx
    ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hStar)) (modL_lt hL _)
  rw [excitedRegion_mem_iff_modL_sub, boundaryFixMap_eq_on_excited hL hx, heq]; exact hioo

/-- `boundaryFixMap` maps `R_{(x_-, x_+)}` into `R_{(x_{-,*}, x_{+,*})}`. -/
theorem mapsTo_boundaryFixMap_relax (hStar : xPlusStar ≠ xMinusStar) (hMov : xPlus ≠ xMinus) :
    MapsTo (boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus)
      (relaxRegion hL xMinus xPlus) (relaxRegion hL xMinusStar xPlusStar) := fun _ hx ↦ by
  have ⟨heq, hioo⟩ := modL_affine_sub hL (c := xPlusStar) hx
    ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hStar.symm)) (modL_lt hL _)
  rw [relaxRegion_mem_iff_modL_sub, boundaryFixMap_eq_on_relax hL hMov hx, heq]; exact hioo

/-- Left-inverse identity `x(ξ(x, x_+, x_-), x_+, x_-) = x` on `AddCircle L`. -/
theorem boundaryFixInv_comp_boundaryFixMap (hStar : xPlusStar ≠ xMinusStar) (hMov : xPlus ≠ xMinus)
    (x : AddCircle L) : boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus
      (boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus x) = x := by
  by_cases hxM : x = xMinus; · subst hxM; simp [boundaryFixInv_def]
  by_cases hxP : x = xPlus
  · subst hxP; rw [boundaryFixMap_xPlus hL hMov, boundaryFixInv_def, boundaryFixMap_xPlus hL hStar]
  · rcases (excitedRegion_union_relaxRegion hL hMov ▸ by simp [hxM, hxP] :
      x ∈ excitedRegion hL xMinus xPlus ∪ relaxRegion hL xMinus xPlus) with hxE | hxR
    · rw [boundaryFixInv_eq_on_excited hL (mapsTo_boundaryFixMap_excited hL hStar hxE),
        boundaryFixMap_eq_on_excited hL hxE]; exact modL_affine_cancel hL hStar hMov hxE
    · rw [boundaryFixInv_eq_on_relax hL hStar (mapsTo_boundaryFixMap_relax hL hStar hMov hxR),
        boundaryFixMap_eq_on_relax hL hMov hxR]
      exact modL_affine_cancel hL hStar.symm hMov.symm hxR

/-- Right-inverse identity `ξ(x(ξ, x_+, x_-), x_+, x_-) = ξ` on `AddCircle L`. -/
theorem boundaryFixMap_comp_boundaryFixInv (hStar : xPlusStar ≠ xMinusStar) (hMov : xPlus ≠ xMinus)
    (ξ : AddCircle L) : boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus
      (boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus ξ) = ξ :=
  boundaryFixInv_comp_boundaryFixMap hL hMov hStar ξ

/-- `boundaryFixMap` restricts to a bijection from `E_{(x_-, x_+)}` to `E_{(x_{-,*}, x_{+,*})}`
(line 476). -/
theorem bijOn_boundaryFixMap_excited (hStar : xPlusStar ≠ xMinusStar) (hMov : xPlus ≠ xMinus) :
    BijOn (boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus)
      (excitedRegion hL xMinus xPlus) (excitedRegion hL xMinusStar xPlusStar) :=
  ⟨mapsTo_boundaryFixMap_excited hL hStar,
    fun _ _ _ _ h ↦ by
      have := congrArg (boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus) h
      rwa [boundaryFixInv_comp_boundaryFixMap hL hStar hMov,
        boundaryFixInv_comp_boundaryFixMap hL hStar hMov] at this,
    fun ξ hξ ↦ ⟨boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus ξ,
      mapsTo_boundaryFixMap_excited hL hMov hξ,
      boundaryFixMap_comp_boundaryFixInv hL hStar hMov ξ⟩⟩

/-- `boundaryFixMap` restricts to a bijection from `R_{(x_-, x_+)}` to `R_{(x_{-,*}, x_{+,*})}`
(line 476). -/
theorem bijOn_boundaryFixMap_relax (hStar : xPlusStar ≠ xMinusStar) (hMov : xPlus ≠ xMinus) :
    BijOn (boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus)
      (relaxRegion hL xMinus xPlus) (relaxRegion hL xMinusStar xPlusStar) :=
  ⟨mapsTo_boundaryFixMap_relax hL hStar hMov,
    fun _ _ _ _ h ↦ by
      have := congrArg (boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus) h
      rwa [boundaryFixInv_comp_boundaryFixMap hL hStar hMov,
        boundaryFixInv_comp_boundaryFixMap hL hStar hMov] at this,
    fun ξ hξ ↦ ⟨boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus ξ,
      mapsTo_boundaryFixMap_relax hL hMov hStar hξ,
      boundaryFixMap_comp_boundaryFixInv hL hStar hMov ξ⟩⟩

/-- Global continuity of the piecewise-affine boundary-fixing map on `AddCircle L`. -/
theorem continuous_boundaryFixMap (hMov : xPlus ≠ xMinus) :
    Continuous (boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus) := by
  have : Fact (0 < L) := ⟨hL⟩
  set d := modL hL (xPlus - xMinus); have hd_lt : d < L := modL_lt hL _
  have hd_pos : 0 < d := (modL_pos_iff hL).mpr (sub_ne_zero.mpr hMov)
  have hmk := AddCircle.continuous_mk' L
  let f : ℝ → AddCircle L := fun t ↦ if t ≤ d then
      ((t * modL hL (xPlusStar - xMinusStar) / d + modL hL xMinusStar : ℝ) : AddCircle L)
    else (((t - d) * modL hL (xMinusStar - xPlusStar) / (L - d) + modL hL xPlusStar : ℝ) :
      AddCircle L)
  have hf_ends : f 0 = f L := by
    simp only [f, hd_pos.le, ↓reduceIte, not_le_of_gt hd_lt, zero_mul, zero_div, zero_add]
    rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hd_lt.ne'), QuotientAddGroup.mk_add,
      coe_modL, coe_modL, coe_modL, sub_add_cancel]
  have hf_cont : Continuous f := Continuous.if_le
    (hmk.comp (((continuous_id.mul continuous_const).div_const d).add continuous_const))
    (hmk.comp ((((continuous_id.sub continuous_const).mul continuous_const).div_const
      (L - d)).add continuous_const)) continuous_id continuous_const fun t ht ↦ by
    subst ht; rw [mul_div_cancel_left₀ _ hd_pos.ne', sub_self, zero_mul, zero_div, zero_add,
      QuotientAddGroup.mk_add, coe_modL, coe_modL, coe_modL, sub_add_cancel]
  convert (AddCircle.liftIco_zero_continuous hf_ends hf_cont.continuousOn).comp
    (continuous_id.sub (continuous_const (y := xMinus))) using 1
  ext x; dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
  rw [← coe_modL hL (x - xMinus), AddCircle.liftIco_zero_coe_apply
    ⟨modL_nonneg hL _, modL_lt hL _⟩, boundaryFixMap_def]; simp only [f, d]; split_ifs with hle
  · rfl
  · rw [modL_sub_eq_sub_of_le hL (le_of_not_ge hle), show modL hL (xMinus - xPlus) = L - d by
      linarith [modL_sub_add_modL_sub_symm hL hMov]]

/-- Bundled homeomorphism `AddCircle L ≃ₜ AddCircle L` for `ξ(·, x_+, x_-)` and `x(·, x_+, x_-)`. -/
def boundaryFixHomeomorph (hStar : xPlusStar ≠ xMinusStar) (hMov : xPlus ≠ xMinus) :
    AddCircle L ≃ₜ AddCircle L where
  toFun := boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus
  invFun := boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus
  left_inv := boundaryFixInv_comp_boundaryFixMap hL hStar hMov
  right_inv := boundaryFixMap_comp_boundaryFixInv hL hStar hMov
  continuous_toFun := continuous_boundaryFixMap hL hMov
  continuous_invFun := continuous_boundaryFixMap hL hStar
@[simp] theorem boundaryFixHomeomorph_apply (hStar : xPlusStar ≠ xMinusStar) (hMov : xPlus ≠ xMinus)
    (x : AddCircle L) : boundaryFixHomeomorph hL hStar hMov x =
      boundaryFixMap hL xMinusStar xPlusStar xMinus xPlus x := rfl
@[simp] theorem boundaryFixHomeomorph_symm_apply (hStar : xPlusStar ≠ xMinusStar)
    (hMov : xPlus ≠ xMinus) (ξ : AddCircle L) : (boundaryFixHomeomorph hL hStar hMov).symm ξ =
      boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus ξ := rfl
end BoundaryFix

/-- Real-valued affine branch of `x(ξ, x_+, x_-)` on `E_{(x_{-,*}, x_{+,*})}`. -/
def invCoordExcitedReal (dStar dMov xMinus xMinusStar ξ : ℝ) : ℝ :=
  (ξ - xMinusStar) * dMov / dStar + xMinus
theorem invCoordExcitedReal_def (dStar dMov xMinus xMinusStar ξ : ℝ) :
    invCoordExcitedReal dStar dMov xMinus xMinusStar ξ =
      (ξ - xMinusStar) * dMov / dStar + xMinus := rfl
/-- Real-valued affine branch of `x(ξ, x_+, x_-)` on `R_{(x_{-,*}, x_{+,*})}`. -/
def invCoordRelaxReal (dStarR dMovR xPlus xPlusStar ξ : ℝ) : ℝ :=
  (ξ - xPlusStar) * dMovR / dStarR + xPlus
theorem invCoordRelaxReal_def (dStarR dMovR xPlus xPlusStar ξ : ℝ) :
    invCoordRelaxReal dStarR dMovR xPlus xPlusStar ξ =
      (ξ - xPlusStar) * dMovR / dStarR + xPlus := rfl

section InvCoordReal
variable {L : ℝ} (hL : 0 < L) {xMinusStar xPlusStar xMinus xPlus : AddCircle L}

/-- Agreement of the real excited branch `invCoordExcitedReal` with `boundaryFixInv`. -/
theorem coe_invCoordExcitedReal_eq_boundaryFixInv {xMinusReal xMinusStarReal ξ : ℝ}
    (hxM : (xMinusReal : AddCircle L) = xMinus) (hxMS : (xMinusStarReal : AddCircle L) = xMinusStar)
    (hξ : ξ - xMinusStarReal ∈ Ioo 0 (modL hL (xPlusStar - xMinusStar))) :
    ((invCoordExcitedReal (modL hL (xPlusStar - xMinusStar)) (modL hL (xPlus - xMinus))
        xMinusReal xMinusStarReal ξ : ℝ) : AddCircle L) =
      boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus (ξ : AddCircle L) := by
  have hmod : modL hL ((ξ : AddCircle L) - xMinusStar) = ξ - xMinusStarReal := by
    rw [← hxMS, ← QuotientAddGroup.mk_sub, modL_coe_of_mem hL ⟨hξ.1.le, hξ.2.trans (modL_lt hL _)⟩]
  rw [boundaryFixInv_eq_on_excited hL (by rwa [excitedRegion_mem_iff_modL_sub, hmod]), hmod,
    invCoordExcitedReal_def, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, coe_modL, hxM]

/-- Agreement of the real relaxation branch `invCoordRelaxReal` with `boundaryFixInv`. -/
theorem coe_invCoordRelaxReal_eq_boundaryFixInv (hStar : xPlusStar ≠ xMinusStar)
    {xPlusReal xPlusStarReal ξ : ℝ} (hxP : (xPlusReal : AddCircle L) = xPlus)
    (hxPS : (xPlusStarReal : AddCircle L) = xPlusStar)
    (hξ : ξ - xPlusStarReal ∈ Ioo 0 (modL hL (xMinusStar - xPlusStar))) :
    ((invCoordRelaxReal (modL hL (xMinusStar - xPlusStar)) (modL hL (xMinus - xPlus))
        xPlusReal xPlusStarReal ξ : ℝ) : AddCircle L) =
      boundaryFixInv hL xMinusStar xPlusStar xMinus xPlus (ξ : AddCircle L) := by
  have hmod : modL hL ((ξ : AddCircle L) - xPlusStar) = ξ - xPlusStarReal := by
    rw [← hxPS, ← QuotientAddGroup.mk_sub, modL_coe_of_mem hL ⟨hξ.1.le, hξ.2.trans (modL_lt hL _)⟩]
  rw [boundaryFixInv_eq_on_relax hL hStar (by rwa [relaxRegion_mem_iff_modL_sub, hmod]), hmod,
    invCoordRelaxReal_def, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, coe_modL, hxP]
end InvCoordReal

/-- Spatial derivative `∂_ξ x` on `E`. -/
theorem hasDerivAt_invCoordExcited_xi (dStar dMov xMinus xMinusStar ξ : ℝ) :
    HasDerivAt (fun s ↦ invCoordExcitedReal dStar dMov xMinus xMinusStar s) (dMov / dStar) ξ := by
  simpa only [invCoordExcitedReal_def, id_eq, one_mul] using
    ((((hasDerivAt_id ξ).sub_const xMinusStar).mul_const dMov).div_const dStar).add_const xMinus

/-- Spatial derivative `∂_ξ x` on `R`. -/
theorem hasDerivAt_invCoordRelax_xi (dStarR dMovR xPlus xPlusStar ξ : ℝ) :
    HasDerivAt (fun s ↦ invCoordRelaxReal dStarR dMovR xPlus xPlusStar s) (dMovR / dStarR) ξ := by
  simpa only [invCoordRelaxReal_def, id_eq, one_mul] using
    ((((hasDerivAt_id ξ).sub_const xPlusStar).mul_const dMovR).div_const dStarR).add_const xPlus

section TimeDeriv
variable {L : ℝ} (hL : 0 < L) {xPlus xMinus : ℝ → ℝ} {cPlus cMinus c₀ t : ℝ}

/-- Temporal derivative of `x(ξ, x_+, x_-)` on `E`. -/
theorem hasDerivAt_invCoordExcited_time (hxPlus : HasDerivAt xPlus (cPlus - c₀) t)
    (hxMinus : HasDerivAt xMinus (-cMinus - c₀) t)
    (hne : (xPlus t : AddCircle L) ≠ (xMinus t : AddCircle L)) (dStar xMinusStar ξ : ℝ) :
    HasDerivAt (fun s ↦ invCoordExcitedReal dStar
        (modL hL ((xPlus s : AddCircle L) - (xMinus s : AddCircle L))) (xMinus s) xMinusStar ξ)
      ((ξ - xMinusStar) * (cPlus + cMinus) / dStar - cMinus - c₀) t := by
  have h := ((((hasDerivAt_modL_sub hL hxPlus hxMinus hne).const_mul
    (ξ - xMinusStar)).div_const dStar).add hxMinus)
  rwa [show (ξ - xMinusStar) * (cPlus - c₀ - (-cMinus - c₀)) / dStar + (-cMinus - c₀) =
    (ξ - xMinusStar) * (cPlus + cMinus) / dStar - cMinus - c₀ by ring] at h

/-- Temporal derivative of `x(ξ, x_+, x_-)` on `R`. -/
theorem hasDerivAt_invCoordRelax_time (hxPlus : HasDerivAt xPlus (cPlus - c₀) t)
    (hxMinus : HasDerivAt xMinus (-cMinus - c₀) t)
    (hne : (xPlus t : AddCircle L) ≠ (xMinus t : AddCircle L)) (dStarR xPlusStar ξ : ℝ) :
    HasDerivAt (fun s ↦ invCoordRelaxReal dStarR
        (modL hL ((xMinus s : AddCircle L) - (xPlus s : AddCircle L))) (xPlus s) xPlusStar ξ)
      ((ξ - xPlusStar) * (-cMinus - cPlus) / dStarR + cPlus - c₀) t := by
  have h := ((((hasDerivAt_modL_sub hL hxMinus hxPlus hne.symm).const_mul
    (ξ - xPlusStar)).div_const dStarR).add hxPlus)
  rwa [show (ξ - xPlusStar) * (-cMinus - c₀ - (cPlus - c₀)) / dStarR + (cPlus - c₀) =
    (ξ - xPlusStar) * (-cMinus - cPlus) / dStarR + cPlus - c₀ by ring] at h
end TimeDeriv

/-! ### 4. Midpoint and half-width coordinates `(θ, ρ)` -/
section MidpointWidth
variable {L : ℝ}

/-- Right interface `x_+ = (θ + ρ)_L` from midpoint `θ` and half-width `ρ`. -/
def xPlusOfMidpointWidth (θ : AddCircle L) (ρ : ℝ) : AddCircle L := θ + (ρ : AddCircle L)
theorem xPlusOfMidpointWidth_def (θ : AddCircle L) (ρ : ℝ) :
    xPlusOfMidpointWidth θ ρ = θ + (ρ : AddCircle L) := rfl
/-- Left interface `x_- = (θ - ρ)_L` from midpoint `θ` and half-width `ρ`. -/
def xMinusOfMidpointWidth (θ : AddCircle L) (ρ : ℝ) : AddCircle L := θ - (ρ : AddCircle L)
theorem xMinusOfMidpointWidth_def (θ : AddCircle L) (ρ : ℝ) :
    xMinusOfMidpointWidth θ ρ = θ - (ρ : AddCircle L) := rfl
/-- Midpoint coordinate `θ = (x_- + (x_+ - x_-)_L / 2)_L` on `AddCircle L`. -/
def midpointCoord (hL : 0 < L) (xMinus xPlus : AddCircle L) : AddCircle L :=
  xMinus + ((modL hL (xPlus - xMinus) / 2 : ℝ) : AddCircle L)
theorem midpointCoord_def (hL : 0 < L) (xMinus xPlus : AddCircle L) :
    midpointCoord hL xMinus xPlus = xMinus + ((modL hL (xPlus - xMinus) / 2 : ℝ) : AddCircle L) :=
  rfl
/-- Half-width coordinate `ρ = (x_+ - x_-)_L / 2` of the excited region. -/
def halfWidthCoord (hL : 0 < L) (xMinus xPlus : AddCircle L) : ℝ := modL hL (xPlus - xMinus) / 2
theorem halfWidthCoord_def (hL : 0 < L) (xMinus xPlus : AddCircle L) :
    halfWidthCoord hL xMinus xPlus = modL hL (xPlus - xMinus) / 2 := rfl

theorem halfWidthCoord_mem_Ioo (hL : 0 < L) {xMinus xPlus : AddCircle L} (hne : xPlus ≠ xMinus) :
    halfWidthCoord hL xMinus xPlus ∈ Ioo 0 (L / 2) := by
  rw [halfWidthCoord_def]; exact ⟨by linarith [(modL_pos_iff hL).mpr (sub_ne_zero.mpr hne)],
    by linarith [modL_lt hL (xPlus - xMinus)]⟩
theorem modL_xPlus_sub_xMinus_eq_two_mul (hL : 0 < L) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (L / 2))
    (θ : AddCircle L) : modL hL (xPlusOfMidpointWidth θ ρ - xMinusOfMidpointWidth θ ρ) = 2 * ρ :=
  modL_eq_of_mem hL ⟨by linarith [hρ.1], by linarith [hρ.2]⟩ <| by
    rw [xPlusOfMidpointWidth_def, xMinusOfMidpointWidth_def, show (2 * ρ : ℝ) = ρ + ρ by ring,
      QuotientAddGroup.mk_add]; abel
theorem xPlusOfMidpointWidth_ne_xMinusOfMidpointWidth {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (L / 2))
    (θ : AddCircle L) : xPlusOfMidpointWidth θ ρ ≠ xMinusOfMidpointWidth θ ρ := by
  have hL : 0 < L := by linarith [hρ.1, hρ.2]
  exact sub_ne_zero.mp <| (modL_pos_iff hL).mp <|
    by rw [modL_xPlus_sub_xMinus_eq_two_mul hL hρ θ]; linarith [hρ.1]
theorem modL_xMinus_sub_xPlus_eq_sub_two_mul (hL : 0 < L) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (L / 2))
    (θ : AddCircle L) :
    modL hL (xMinusOfMidpointWidth θ ρ - xPlusOfMidpointWidth θ ρ) = L - 2 * ρ := by
  linarith [modL_sub_add_modL_sub_symm hL (xPlusOfMidpointWidth_ne_xMinusOfMidpointWidth hρ θ),
    modL_xPlus_sub_xMinus_eq_two_mul hL hρ θ]
theorem midpointCoord_add_shift (hL : 0 < L) (xMinus xPlus s : AddCircle L) :
    midpointCoord hL (xMinus + s) (xPlus + s) = midpointCoord hL xMinus xPlus + s := by
  rw [midpointCoord_def, midpointCoord_def, add_sub_add_right_eq_sub]; abel
theorem halfWidthCoord_add_shift (hL : 0 < L) (xMinus xPlus s : AddCircle L) :
    halfWidthCoord hL (xMinus + s) (xPlus + s) = halfWidthCoord hL xMinus xPlus := by
  rw [halfWidthCoord_def, halfWidthCoord_def, add_sub_add_right_eq_sub]

/-- Bundled bijection between distinct interface pairs `(x_+, x_-)` on `AddCircle L` and
midpoint-half-width coordinates `(θ, ρ) ∈ AddCircle L × (0, L / 2)`. -/
def midpointWidthEquiv (hL : 0 < L) :
    {p : AddCircle L × AddCircle L // p.1 ≠ p.2} ≃ AddCircle L × Ioo (0 : ℝ) (L / 2) where
  toFun p := (midpointCoord hL p.1.2 p.1.1,
    ⟨halfWidthCoord hL p.1.2 p.1.1, halfWidthCoord_mem_Ioo hL p.2⟩)
  invFun q := ⟨(xPlusOfMidpointWidth q.1 q.2.1, xMinusOfMidpointWidth q.1 q.2.1),
    xPlusOfMidpointWidth_ne_xMinusOfMidpointWidth q.2.2 q.1⟩
  left_inv p := Subtype.ext <| Prod.ext
    (by simp only [xPlusOfMidpointWidth_def, midpointCoord_def, halfWidthCoord_def, add_assoc,
        ← QuotientAddGroup.mk_add, add_halves, coe_modL, add_sub_cancel])
    (by simp only [xMinusOfMidpointWidth_def, midpointCoord_def, halfWidthCoord_def,
        add_sub_cancel_right])
  right_inv q := Prod.ext
    (by dsimp only; rw [midpointCoord_def, modL_xPlus_sub_xMinus_eq_two_mul hL q.2.2 q.1,
        mul_div_cancel_left₀ _ two_ne_zero, xMinusOfMidpointWidth_def, sub_add_cancel])
    (Subtype.ext <| by change modL hL _ / 2 = q.2.1
                       rw [modL_xPlus_sub_xMinus_eq_two_mul hL q.2.2 q.1]; ring)
@[simp] theorem midpointWidthEquiv_apply (hL : 0 < L)
    (p : {p : AddCircle L × AddCircle L // p.1 ≠ p.2}) :
    midpointWidthEquiv hL p = (midpointCoord hL p.1.2 p.1.1,
      ⟨halfWidthCoord hL p.1.2 p.1.1, halfWidthCoord_mem_Ioo hL p.2⟩) := rfl
@[simp] theorem midpointWidthEquiv_symm_apply (hL : 0 < L)
    (q : AddCircle L × Ioo (0 : ℝ) (L / 2)) : (midpointWidthEquiv hL).symm q =
      ⟨(xPlusOfMidpointWidth q.1 q.2.1, xMinusOfMidpointWidth q.1 q.2.1),
        xPlusOfMidpointWidth_ne_xMinusOfMidpointWidth q.2.2 q.1⟩ := rfl

variable (hL : 0 < L) {xPlus xMinus : ℝ → ℝ} {cPlus cMinus c₀ t : ℝ}
/-- Time derivative `dρ / dt = (c_+ + c_-) / 2` of the half-width coordinate (line 625). -/
theorem hasDerivAt_halfWidth (hxPlus : HasDerivAt xPlus (cPlus - c₀) t)
    (hxMinus : HasDerivAt xMinus (-cMinus - c₀) t)
    (hne : (xPlus t : AddCircle L) ≠ (xMinus t : AddCircle L)) :
    HasDerivAt (fun s ↦ halfWidthCoord hL (xMinus s : AddCircle L) (xPlus s : AddCircle L))
      ((cPlus + cMinus) / 2) t := by
  have h := (hasDerivAt_modL_sub hL hxPlus hxMinus hne).div_const 2
  rwa [show (cPlus - c₀ - (-cMinus - c₀)) / 2 = (cPlus + cMinus) / 2 by ring] at h

/-- Time derivative `dθ / dt = (c_+ - c_-) / 2 - c_0` of the midpoint coordinate (line 626). -/
theorem hasDerivAt_midpoint (hxPlus : HasDerivAt xPlus (cPlus - c₀) t)
    (hxMinus : HasDerivAt xMinus (-cMinus - c₀) t)
    (hne : (xPlus t : AddCircle L) ≠ (xMinus t : AddCircle L)) :
    HasDerivAt (fun s ↦ xMinus s + halfWidthCoord hL (xMinus s : AddCircle L)
      (xPlus s : AddCircle L)) ((cPlus - cMinus) / 2 - c₀) t := by
  convert hxMinus.add (hasDerivAt_halfWidth hL hxPlus hxMinus hne) using 1; ring
end MidpointWidth

/-! ### 5. Transformed Fourier modes, shifted coordinate `x(ξ, ρ)`, and Erratum 1 -/
section FourierModes
variable {L : ℝ} (hL : 0 < L)

/-- Shifted inverse coordinate `x(ξ, ρ)` in `ℝ` after translating out `θ` (repaired from the
printed `R`-branch typo on line 660 of `main.tex`). -/
def shiftedInvCoord (xMinusStar xPlusStar : AddCircle L) (ρ : ℝ) (ξ : AddCircle L) : ℝ :=
  if modL hL (ξ - xMinusStar) ≤ modL hL (xPlusStar - xMinusStar) then
    modL hL (ξ - xMinusStar) * ρ / halfWidthCoord hL xMinusStar xPlusStar - ρ
  else modL hL (ξ - xPlusStar) * (L - 2 * ρ) /
    (L - 2 * halfWidthCoord hL xMinusStar xPlusStar) + ρ
theorem shiftedInvCoord_def (xMinusStar xPlusStar : AddCircle L) (ρ : ℝ) (ξ : AddCircle L) :
    shiftedInvCoord hL xMinusStar xPlusStar ρ ξ =
      if modL hL (ξ - xMinusStar) ≤ modL hL (xPlusStar - xMinusStar) then
        modL hL (ξ - xMinusStar) * ρ / halfWidthCoord hL xMinusStar xPlusStar - ρ
      else modL hL (ξ - xPlusStar) * (L - 2 * ρ) /
        (L - 2 * halfWidthCoord hL xMinusStar xPlusStar) + ρ := rfl

variable {xMinusStar xPlusStar : AddCircle L}
/-- Exact identity `(x(ξ, ρ) : AddCircle L) + θ = x(ξ, θ + ρ, θ - ρ)` for all `ξ`. -/
theorem coe_shiftedInvCoord_add_eq_boundaryFixInv (hStar : xPlusStar ≠ xMinusStar)
    (θ : AddCircle L) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (L / 2)) (ξ : AddCircle L) :
    ((shiftedInvCoord hL xMinusStar xPlusStar ρ ξ : ℝ) : AddCircle L) + θ =
      boundaryFixInv hL xMinusStar xPlusStar (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ := by
  rw [shiftedInvCoord_def, boundaryFixInv_def, boundaryFixMap_def]; split_ifs
  · have hdne := ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hStar)).ne'
    rw [show modL hL (ξ - xMinusStar) * ρ / halfWidthCoord hL xMinusStar xPlusStar =
        modL hL (ξ - xMinusStar) * modL hL ((θ + (ρ : AddCircle L)) - (θ - (ρ : AddCircle L))) /
          modL hL (xPlusStar - xMinusStar) by
        rw [show modL hL ((θ + (ρ : AddCircle L)) - (θ - (ρ : AddCircle L))) = 2 * ρ from
          modL_xPlus_sub_xMinus_eq_two_mul hL hρ θ, halfWidthCoord_def]; field_simp,
      QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, coe_modL]; abel
  · rw [show L - 2 * halfWidthCoord hL xMinusStar xPlusStar = modL hL (xMinusStar - xPlusStar) by
        rw [halfWidthCoord_def]; linarith [modL_sub_add_modL_sub_symm hL hStar],
      show L - 2 * ρ = modL hL ((θ - (ρ : AddCircle L)) - (θ + (ρ : AddCircle L))) from
        (modL_xMinus_sub_xPlus_eq_sub_two_mul hL hρ θ).symm,
      QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, coe_modL]; abel
/-- At `ρ = ρ_*`, `(x(ξ, ρ_*) : AddCircle L) = ξ - θ_*` for all `ξ : AddCircle L`. -/
theorem shiftedInvCoord_at_ref_coe (hStar : xPlusStar ≠ xMinusStar) (ξ : AddCircle L) :
    ((shiftedInvCoord hL xMinusStar xPlusStar (halfWidthCoord hL xMinusStar xPlusStar) ξ : ℝ) :
      AddCircle L) = ξ - midpointCoord hL xMinusStar xPlusStar := by
  set θs := midpointCoord hL xMinusStar xPlusStar; set ρs := halfWidthCoord hL xMinusStar xPlusStar
  have hadd := coe_shiftedInvCoord_add_eq_boundaryFixInv hL hStar θs
    (halfWidthCoord_mem_Ioo hL hStar) ξ
  have hinv := congrArg Subtype.val
    ((midpointWidthEquiv hL).left_inv ⟨(xPlusStar, xMinusStar), hStar⟩)
  rw [show θs - (ρs : AddCircle L) = xMinusStar from congrArg Prod.snd hinv,
      show θs + (ρs : AddCircle L) = xPlusStar from congrArg Prod.fst hinv,
      boundaryFixInv_def, boundaryFixMap_self hL hStar] at hadd
  exact eq_sub_of_add_eq hadd

private lemma fourierArg_shifted_add_excited (hStar : xPlusStar ≠ xMinusStar) (θVal ρ : ℝ)
    {ξ : AddCircle L} (hξ : ξ ∈ excitedRegion hL xMinusStar xPlusStar) (n : ℕ) :
    2 * Real.pi * n * (shiftedInvCoord hL xMinusStar xPlusStar ρ ξ + θVal) / L =
      2 * Real.pi * n * modL hL (ξ - xMinusStar) * ρ /
        (L * halfWidthCoord hL xMinusStar xPlusStar) + 2 * Real.pi * n * (θVal - ρ) / L := by
  simp only [shiftedInvCoord_def, hξ.2.le, ↓reduceIte]
  have := hL.ne'; have := (halfWidthCoord_mem_Ioo hL hStar).1.ne'; field_simp; ring
private lemma fourierArg_shifted_add_relax (hStar : xPlusStar ≠ xMinusStar) (θVal ρ : ℝ)
    {ξ : AddCircle L} (hξ : ξ ∈ relaxRegion hL xMinusStar xPlusStar) (n : ℕ) :
    2 * Real.pi * n * (shiftedInvCoord hL xMinusStar xPlusStar ρ ξ + θVal) / L =
      2 * Real.pi * n * modL hL (ξ - xPlusStar) * (L - 2 * ρ) /
        (L * (L - 2 * halfWidthCoord hL xMinusStar xPlusStar)) +
          2 * Real.pi * n * (θVal + ρ) / L := by
  simp only [shiftedInvCoord_def, not_le_of_gt ((mem_relaxRegion_iff_modL_gt hL hStar ξ).mp hξ),
    ↓reduceIte]
  have := hL.ne'; have : L - 2 * halfWidthCoord hL xMinusStar xPlusStar ≠ 0 := by
    linarith [(halfWidthCoord_mem_Ioo hL hStar).2]
  field_simp; ring

section BoundaryFixFourier
variable (θ : AddCircle L) {ρ : ℝ} (n : ℕ)

/-- Sine Fourier mode under `boundaryFixInv` expressed via `shiftedInvCoord` and `θ`. -/
theorem sin_fourierMode_boundaryFixInv_eq_shifted (hStar : xPlusStar ≠ xMinusStar)
    (hρ : ρ ∈ Ioo 0 (L / 2)) (ξ : AddCircle L) :
    Real.sin (2 * Real.pi * n * modL hL (boundaryFixInv hL xMinusStar xPlusStar
        (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ) / L) =
      Real.sin (2 * Real.pi * n * (shiftedInvCoord hL xMinusStar xPlusStar ρ ξ + modL hL θ) / L) :=
  trig_fourier_eq_of_coe_eq hL n (by rw [coe_modL, QuotientAddGroup.mk_add, coe_modL,
    coe_shiftedInvCoord_add_eq_boundaryFixInv hL hStar θ hρ ξ]) Real.sin_add_int_mul_two_pi

/-- Cosine Fourier mode under `boundaryFixInv` expressed via `shiftedInvCoord` and `θ`. -/
theorem cos_fourierMode_boundaryFixInv_eq_shifted (hStar : xPlusStar ≠ xMinusStar)
    (hρ : ρ ∈ Ioo 0 (L / 2)) (ξ : AddCircle L) :
    Real.cos (2 * Real.pi * n * modL hL (boundaryFixInv hL xMinusStar xPlusStar
        (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ) / L) =
      Real.cos (2 * Real.pi * n * (shiftedInvCoord hL xMinusStar xPlusStar ρ ξ + modL hL θ) / L) :=
  trig_fourier_eq_of_coe_eq hL n (by rw [coe_modL, QuotientAddGroup.mk_add, coe_modL,
    coe_shiftedInvCoord_add_eq_boundaryFixInv hL hStar θ hρ ξ]) Real.cos_add_int_mul_two_pi

/-- Explicit `E`-branch sine Fourier mode in `(θ, ρ)` coordinates (line 642). -/
theorem sin_fourierMode_boundaryFixInv_excited (hStar : xPlusStar ≠ xMinusStar)
    (hρ : ρ ∈ Ioo 0 (L / 2)) {ξ : AddCircle L} (hξ : ξ ∈ excitedRegion hL xMinusStar xPlusStar) :
    Real.sin (2 * Real.pi * n * modL hL (boundaryFixInv hL xMinusStar xPlusStar
        (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ) / L) =
      Real.sin (2 * Real.pi * n * modL hL (ξ - xMinusStar) * ρ /
        (L * halfWidthCoord hL xMinusStar xPlusStar) + 2 * Real.pi * n * (modL hL θ - ρ) / L) :=
  (sin_fourierMode_boundaryFixInv_eq_shifted hL θ n hStar hρ ξ).trans <|
    congrArg Real.sin (fourierArg_shifted_add_excited hL hStar (modL hL θ) ρ hξ n)

/-- Explicit `E`-branch cosine Fourier mode in `(θ, ρ)` coordinates (line 642). -/
theorem cos_fourierMode_boundaryFixInv_excited (hStar : xPlusStar ≠ xMinusStar)
    (hρ : ρ ∈ Ioo 0 (L / 2)) {ξ : AddCircle L} (hξ : ξ ∈ excitedRegion hL xMinusStar xPlusStar) :
    Real.cos (2 * Real.pi * n * modL hL (boundaryFixInv hL xMinusStar xPlusStar
        (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ) / L) =
      Real.cos (2 * Real.pi * n * modL hL (ξ - xMinusStar) * ρ /
        (L * halfWidthCoord hL xMinusStar xPlusStar) + 2 * Real.pi * n * (modL hL θ - ρ) / L) :=
  (cos_fourierMode_boundaryFixInv_eq_shifted hL θ n hStar hρ ξ).trans <|
    congrArg Real.cos (fourierArg_shifted_add_excited hL hStar (modL hL θ) ρ hξ n)

/-- Explicit `R`-branch sine Fourier mode in `(θ, ρ)` coordinates (line 643). -/
theorem sin_fourierMode_boundaryFixInv_relax (hStar : xPlusStar ≠ xMinusStar)
    (hρ : ρ ∈ Ioo 0 (L / 2)) {ξ : AddCircle L} (hξ : ξ ∈ relaxRegion hL xMinusStar xPlusStar) :
    Real.sin (2 * Real.pi * n * modL hL (boundaryFixInv hL xMinusStar xPlusStar
        (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ) / L) =
      Real.sin (2 * Real.pi * n * modL hL (ξ - xPlusStar) * (L - 2 * ρ) /
        (L * (L - 2 * halfWidthCoord hL xMinusStar xPlusStar)) +
          2 * Real.pi * n * (modL hL θ + ρ) / L) :=
  (sin_fourierMode_boundaryFixInv_eq_shifted hL θ n hStar hρ ξ).trans <|
    congrArg Real.sin (fourierArg_shifted_add_relax hL hStar (modL hL θ) ρ hξ n)

/-- Explicit `R`-branch cosine Fourier mode in `(θ, ρ)` coordinates (line 643). -/
theorem cos_fourierMode_boundaryFixInv_relax (hStar : xPlusStar ≠ xMinusStar)
    (hρ : ρ ∈ Ioo 0 (L / 2)) {ξ : AddCircle L} (hξ : ξ ∈ relaxRegion hL xMinusStar xPlusStar) :
    Real.cos (2 * Real.pi * n * modL hL (boundaryFixInv hL xMinusStar xPlusStar
        (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ) / L) =
      Real.cos (2 * Real.pi * n * modL hL (ξ - xPlusStar) * (L - 2 * ρ) /
        (L * (L - 2 * halfWidthCoord hL xMinusStar xPlusStar)) +
          2 * Real.pi * n * (modL hL θ + ρ) / L) :=
  (cos_fourierMode_boundaryFixInv_eq_shifted hL θ n hStar hρ ξ).trans <|
    congrArg Real.cos (fourierArg_shifted_add_relax hL hStar (modL hL θ) ρ hξ n)
end BoundaryFixFourier

/-- Shifted `E`-branch sine Fourier mode formula after translating out `θ` (line 653). -/
theorem sin_fourierMode_shiftedInvCoord_excited (hStar : xPlusStar ≠ xMinusStar) (ρ : ℝ)
    {ξ : AddCircle L} (hξ : ξ ∈ excitedRegion hL xMinusStar xPlusStar) (n : ℕ) :
    Real.sin (2 * Real.pi * n * shiftedInvCoord hL xMinusStar xPlusStar ρ ξ / L) =
      Real.sin (2 * Real.pi * n * modL hL (ξ - xMinusStar) * ρ /
        (L * halfWidthCoord hL xMinusStar xPlusStar) - 2 * Real.pi * n * ρ / L) := by
  have h := fourierArg_shifted_add_excited hL hStar 0 ρ hξ n
  rw [add_zero, zero_sub, mul_neg, neg_div, ← sub_eq_add_neg] at h; rw [h]

/-- Shifted `R`-branch sine Fourier mode formula after translating out `θ` (line 654). -/
theorem sin_fourierMode_shiftedInvCoord_relax (hStar : xPlusStar ≠ xMinusStar) (ρ : ℝ)
    {ξ : AddCircle L} (hξ : ξ ∈ relaxRegion hL xMinusStar xPlusStar) (n : ℕ) :
    Real.sin (2 * Real.pi * n * shiftedInvCoord hL xMinusStar xPlusStar ρ ξ / L) =
      Real.sin (2 * Real.pi * n * modL hL (ξ - xPlusStar) * (L - 2 * ρ) /
        (L * (L - 2 * halfWidthCoord hL xMinusStar xPlusStar)) + 2 * Real.pi * n * ρ / L) := by
  have h := fourierArg_shifted_add_relax hL hStar 0 ρ hξ n; rw [add_zero, zero_add] at h; rw [h]
end FourierModes

/-- Counterexample to the printed `R`-branch `x(ξ, ρ)` on line 660 of `main.tex`
(`arXiv:2508.09455v1`), which has an extraneous `2 π n` factor: at `L = 10`, `x_{+,*} = 0`,
`x_{-,*} = 6`, `ρ = ρ_* = 2`, `ξ = 2 ∈ R`, `n = 1`, `sin(2 π n · / L)` disagrees with line 654. -/
theorem line660_printed_shifted_coord_false :
    ∃ (L : ℝ) (hL : 0 < L) (xMinusStar xPlusStar ξ : AddCircle L) (ρ : ℝ) (n : ℕ),
      xPlusStar ≠ xMinusStar ∧ ρ ∈ Ioo 0 (L / 2) ∧ ξ ∈ relaxRegion hL xMinusStar xPlusStar ∧
      0 < n ∧ let ρStar := halfWidthCoord hL xMinusStar xPlusStar
      let xPrinted :=
        2 * Real.pi * n * modL hL (ξ - xPlusStar) * (L - 2 * ρ) / (L - 2 * ρStar) + ρ
      Real.sin (2 * Real.pi * n * xPrinted / L) ≠
        Real.sin (2 * Real.pi * n * modL hL (ξ - xPlusStar) * (L - 2 * ρ) /
          (L * (L - 2 * ρStar)) + 2 * Real.pi * n * ρ / L) := by
  have hL : (0 : ℝ) < 10 := by norm_num
  have h6 : modL hL ((6 : ℝ) : AddCircle (10 : ℝ)) = 6 := modL_coe_of_mem hL (by norm_num)
  have h2 : modL hL ((2 : ℝ) : AddCircle (10 : ℝ)) = 2 := modL_coe_of_mem hL (by norm_num)
  have hne6 : ((6 : ℝ) : AddCircle (10 : ℝ)) ≠ 0 :=
    fun h ↦ by linarith [h6, (modL_eq_zero_iff hL).mpr h]
  have h4 : modL hL ((0 : AddCircle (10 : ℝ)) - ((6 : ℝ) : AddCircle (10 : ℝ))) = 4 := by
    rw [zero_sub, modL_neg_of_ne_zero hL hne6, h6]; norm_num
  refine ⟨10, hL, ((6 : ℝ) : AddCircle (10 : ℝ)), 0, ((2 : ℝ) : AddCircle (10 : ℝ)), 2, 1,
    hne6.symm, by norm_num, by rw [relaxRegion_mem_iff_modL_sub, sub_zero, sub_zero, h2, h6]
                               norm_num, Nat.one_pos, ?_⟩
  dsimp only; rw [sub_zero, h2, show halfWidthCoord hL ((6 : ℝ) : AddCircle (10 : ℝ)) 0 = 2 by
      rw [halfWidthCoord_def, h4]; norm_num,
    show 2 * Real.pi * (1 : ℕ) * (2 * Real.pi * (1 : ℕ) * 2 * (10 - 2 * 2) / (10 - 2 * 2) + 2) /
      10 = (4 * Real.pi ^ 2 - 8 * Real.pi) / 5 + 2 * Real.pi by push_cast; ring,
    show 2 * Real.pi * (1 : ℕ) * 2 * (10 - 2 * 2) / (10 * (10 - 2 * 2)) +
      2 * Real.pi * (1 : ℕ) * 2 / 10 = 4 * Real.pi / 5 by push_cast; ring,
    Real.sin_add_two_pi, ← Real.sin_pi_sub ((4 * Real.pi ^ 2 - 8 * Real.pi) / 5),
    ← Real.sin_pi_sub (4 * Real.pi / 5)]
  have h1 := Real.pi_gt_three; have h2 := Real.pi_lt_d2
  exact (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) (by linarith) (by nlinarith)).ne
end Papers.arxiv_2508_09455
