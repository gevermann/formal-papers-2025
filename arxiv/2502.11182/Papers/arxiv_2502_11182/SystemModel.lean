module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Chao Xu,
   Jiancheng An, Chau Yuen, Lajos Hanzo, "Stacked Intelligent Metasurface-Based Transceiver
   Design for Near-Field Wideband Systems", arXiv:2502.11182 (v1),
   https://arxiv.org/abs/2502.11182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stacked Intelligent Metasurface System and Near-Field Wideband Channel Model

Formalization of Section II and the RF-chain mutual coupling model of Section III of
Qingchao Li, Mohammed El-Hajjar, Chao Xu, Jiancheng An, Chau Yuen, and Lajos Hanzo,
*"Stacked Intelligent Metasurface-Based Transceiver Design for Near-Field Wideband Systems"*
(`arXiv:2502.11182v1`).

## Main declarations

* `Papers.arxiv_2502_11182.subcarrierFreq`, `Papers.arxiv_2502_11182.wavelength`:
  OFDM subcarrier carrier frequencies $f_k$ and wavelengths $\lambda_k = c / f_k$.
* `Papers.arxiv_2502_11182.SimGeometry`: 3D Euclidean geometry of the SIM feeds
  $\mathbf{q}_m$, element centers $\mathbf{p}_n^{(l)}$, inter-layer spacings $d_l$, and element
  dimensions $\delta_x \times \delta_y$, together with `SimGeometry.aligned` and
  `SimGeometry.withSpacing`.
* `Papers.arxiv_2502_11182.rectSolidAngle`, `Papers.arxiv_2502_11182.interLayerPowerGain`,
  `Papers.arxiv_2502_11182.interLayerPowerGainHalfSpace`: 2D rectangular aperture power-gain
  integrals $\beta_{n_2,n_1}^{(l)}$ (under both $4\pi$ and $2\pi$ normalizations), exact closed-form
  $\arctan$ evaluation (`rectSolidAngle_eq`), and rigorous $d_l \to 0^+$ limit theorems
  (`tendsto_interLayerPowerGain_nhdsGT_zero` giving $\frac{1}{2}\delta_{n_2,n_1}$ and
  `tendsto_interLayerPowerGainHalfSpace_nhdsGT_zero` giving $\delta_{n_2,n_1}$).
* `Papers.arxiv_2502_11182.inputLayerChannel`, `Papers.arxiv_2502_11182.interLayerChannel`,
  `Papers.arxiv_2502_11182.phaseShiftMatrix`, `Papers.arxiv_2502_11182.holographicBeamformer`,
  `Papers.arxiv_2502_11182.ueChannelVec`: SIM layer channels $\mathbf{F}_k^{(0)},
  \mathbf{F}_k^{(l)}$, diagonal phase-shift matrices $\mathbf{\Theta}^{(l)} =
  \overline{\mathbf{\Theta}}^{(l)} \odot \widetilde{\mathbf{\Theta}}^{(l)}$, equivalent
  holographic beamformer $\mathbf{A}^{(k)}$, and near-field NUSW user channel vector
  $\mathbf{g}_u^{(k)}$.
* `Papers.arxiv_2502_11182.mutualImpedanceMatrix`,
  `Papers.arxiv_2502_11182.mutualCouplingMatrix`: Z-parameter RF-chain mutual coupling matrix
  $\mathbf{S}^{(k)}$ defined via `Real.cosineIntegral` and `Real.sineIntegral`, together with
  `mutualCouplingMatrix_diag` showing $\mathbf{S}^{(k)} = \mathbf{I}_M$ when mutual coupling is
  absent.
-/

@[expose] public section

open Filter MeasureTheory Real Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2502_11182

/-! ### Wideband OFDM Subcarrier Frequencies and Wavelengths -/

section Subcarriers

/-- Carrier frequency $f_k = f_{\mathrm{c}} + \frac{B}{K}\left(k - \frac{K+1}{2}\right)$
(with 0-indexed `k : Fin K` corresponding to $k + 1 \in \{1, \dots, K\}$) of the $k$th OFDM
subcarrier for center frequency `fc` and bandwidth `B`. -/
noncomputable def subcarrierFreq (fc B : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  fc + (B / K) * (((k : ℕ) + 1 : ℝ) - ((K : ℝ) + 1) / 2)

lemma subcarrierFreq_def (fc B : ℝ) (K : ℕ) (k : Fin K) :
    subcarrierFreq fc B K k = fc + (B / K) * (((k : ℕ) + 1 : ℝ) - ((K : ℝ) + 1) / 2) := rfl

@[simp]
lemma subcarrierFreq_apply (fc B : ℝ) (K : ℕ) (k : Fin K) :
    subcarrierFreq fc B K k = fc + (B / K) * (((k : ℕ) + 1 : ℝ) - ((K : ℝ) + 1) / 2) := rfl

/-- When `K = 1`, the unique subcarrier frequency equals the center carrier frequency `fc`. -/
lemma subcarrierFreq_one (fc B : ℝ) (k : Fin 1) :
    subcarrierFreq fc B 1 k = fc := by
  fin_cases k
  simp [subcarrierFreq]

/-- Under the physical passband condition `0 < fc`, `0 ≤ B`, and `B ≤ 2 * fc`, every subcarrier
frequency `subcarrierFreq fc B K k` is strictly positive. -/
theorem subcarrierFreq_pos {fc B : ℝ} {K : ℕ} (hfc : 0 < fc) (hB : 0 ≤ B)
    (hBW : B ≤ 2 * fc) (k : Fin K) : 0 < subcarrierFreq fc B K k := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr k.pos
  have hk_ge : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hdiff_ge : -((K : ℝ) - 1) / 2 ≤ ((k : ℕ) + 1 : ℝ) - ((K : ℝ) + 1) / 2 := by linarith
  have hmul_ge : (B / K) * (-((K : ℝ) - 1) / 2) ≤
      (B / K) * (((k : ℕ) + 1 : ℝ) - ((K : ℝ) + 1) / 2) :=
    mul_le_mul_of_nonneg_left hdiff_ge (div_nonneg hB hK_pos.le)
  have hK_ge_one : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr k.pos
    linarith
  have hB_bound : B * ((K : ℝ) - 1) ≤ (2 * fc) * ((K : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hBW hK_ge_one
  have hlow : fc / K ≤ fc + (B / K) * (-((K : ℝ) - 1) / 2) := by
    rw [div_le_iff₀ hK_pos]
    have h1 : (fc + (B / K) * (-((K : ℝ) - 1) / 2)) * K =
        fc * K - B * ((K : ℝ) - 1) / 2 := by
      field_simp [hK_pos.ne']
      ring
    linarith
  have hpos_div : 0 < fc / K := div_pos hfc hK_pos
  linarith [subcarrierFreq_def fc B K k]

/-- Signal wavelength $\lambda = c / f$ for propagation speed `c` and carrier frequency `f`. -/
noncomputable def wavelength (c f : ℝ) : ℝ := c / f

lemma wavelength_def (c f : ℝ) : wavelength c f = c / f := rfl

@[simp]
lemma wavelength_apply (c f : ℝ) : wavelength c f = c / f := rfl

/-- Wavelength is strictly positive when speed `c > 0` and frequency `f > 0`. -/
theorem wavelength_pos {c f : ℝ} (hc : 0 < c) (hf : 0 < f) : 0 < wavelength c f :=
  div_pos hc hf

end Subcarriers

/-! ### 3D Stacked Intelligent Metasurface Geometry -/

section Geometry

/-- Three-dimensional Euclidean geometry of a Stacked Intelligent Metasurface (SIM) with `M` RF
feeds, an input metasurface layer (layer `0`), and `L` intermediate metasurface layers (layers
`1` through `L`), each containing `N` reconfigurable elements of physical size
`elemWidthX × elemWidthY`. -/
@[ext]
structure SimGeometry (L N M : ℕ) where
  /-- Coordinates $\mathbf{q}_m \in \mathbb{R}^3$ of the $M$ feeds in the input layer. -/
  feedPos : Fin M → EuclideanSpace ℝ (Fin 3)
  /-- Coordinates $\mathbf{p}_n^{(l)} \in \mathbb{R}^3$ of element $n$ in layer $l$. -/
  elemPos : Fin (L + 1) → Fin N → EuclideanSpace ℝ (Fin 3)
  /-- Inter-layer vertical spacing $d_{l+1} > 0$ between layer $l$ and layer $l + 1$. -/
  layerSpacing : Fin L → ℝ
  /-- Physical width $\delta_x > 0$ of each reconfigurable element along the $x$-axis. -/
  elemWidthX : ℝ
  /-- Physical height $\delta_y > 0$ of each reconfigurable element along the $y$-axis. -/
  elemWidthY : ℝ
  /-- Positivity of all inter-layer spacings. -/
  layerSpacing_pos : ∀ l, 0 < layerSpacing l
  /-- Positivity of element $x$-dimension. -/
  elemWidthX_pos : 0 < elemWidthX
  /-- Positivity of element $y$-dimension. -/
  elemWidthY_pos : 0 < elemWidthY
  /-- Layer `0` elements lie in the plane $z = 0$. -/
  elemPos_z_zero : ∀ n, elemPos 0 n 2 = 0
  /-- Layer `l + 1` elements lie at vertical height $z_{l+1} = z_l + d_{l+1}$. -/
  elemPos_z_succ : ∀ (l : Fin L) (n : Fin N),
    elemPos l.succ n 2 = elemPos l.castSucc n 2 + layerSpacing l

/-- Predicate asserting that all intermediate layers share the same $(x, y)$ element centers as
layer `0`, i.e., elements with the same index $n$ are vertically aligned across layers. -/
def SimGeometry.IsAligned {L N M : ℕ} (g : SimGeometry L N M) : Prop :=
  ∀ (l : Fin (L + 1)) (n : Fin N),
    g.elemPos l n 0 = g.elemPos 0 n 0 ∧ g.elemPos l n 1 = g.elemPos 0 n 1

/-- Predicate asserting that distinct elements within each layer have horizontally separated
rectangles (so no element center of one element lies inside another element's aperture). -/
def SimGeometry.HasSeparatedElements {L N M : ℕ} (g : SimGeometry L N M) : Prop :=
  ∀ (l₁ l₂ : Fin (L + 1)) (n₁ n₂ : Fin N), n₁ ≠ n₂ →
    g.elemWidthX / 2 < |g.elemPos l₂ n₂ 0 - g.elemPos l₁ n₁ 0| ∨
      g.elemWidthY / 2 < |g.elemPos l₂ n₂ 1 - g.elemPos l₁ n₁ 1|

/-- Vertical height $z_l = \sum_{l' < l} d_{l'}$ of layer `l` above the $z = 0$ plane. -/
def cumulativeLayerHeight {L : ℕ} (d : Fin L → ℝ) (l : Fin (L + 1)) : ℝ :=
  ∑ l' : Fin L, if (l' : ℕ) < (l : ℕ) then d l' else 0

@[simp]
lemma cumulativeLayerHeight_zero {L : ℕ} (d : Fin L → ℝ) :
    cumulativeLayerHeight d 0 = 0 := by
  simp [cumulativeLayerHeight]

lemma cumulativeLayerHeight_succ {L : ℕ} (d : Fin L → ℝ) (l : Fin L) :
    cumulativeLayerHeight d l.succ = cumulativeLayerHeight d l.castSucc + d l := by
  simp only [cumulativeLayerHeight, Fin.val_succ, Fin.val_castSucc]
  have hsplit : ∀ l' : Fin L,
      (if (l' : ℕ) < (l : ℕ) + 1 then d l' else 0) =
        (if (l' : ℕ) < (l : ℕ) then d l' else 0) + (if l' = l then d l' else 0) := by
    intro l'
    rcases lt_trichotomy (l' : ℕ) (l : ℕ) with hlt | heq | hgt
    · have hne : l' ≠ l := Fin.ne_of_val_ne hlt.ne
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · have hll : l' = l := Fin.ext heq
      subst hll
      simp
    · have hne : l' ≠ l := Fin.ne_of_val_ne hgt.ne'
      have hn1 : ¬ ((l' : ℕ) < (l : ℕ)) := not_lt.mpr hgt.le
      have hn2 : ¬ ((l' : ℕ) < (l : ℕ) + 1) := not_lt.mpr (Nat.succ_le_of_lt hgt)
      simp [hn1, hn2, hne]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

/-- Canonical aligned SIM geometry constructed from feed coordinates, planar $(x, y)$ element
coordinates, positive inter-layer spacings `d`, and positive element dimensions `δx`, `δy`. -/
def SimGeometry.aligned {L N M : ℕ} (feeds : Fin M → EuclideanSpace ℝ (Fin 3))
    (xy : Fin N → ℝ × ℝ) (d : Fin L → ℝ) (hd : ∀ l, 0 < d l)
    (δx δy : ℝ) (hδx : 0 < δx) (hδy : 0 < δy) : SimGeometry L N M where
  feedPos := feeds
  elemPos l n := WithLp.toLp 2 ![(xy n).1, (xy n).2, cumulativeLayerHeight d l]
  layerSpacing := d
  elemWidthX := δx
  elemWidthY := δy
  layerSpacing_pos := hd
  elemWidthX_pos := hδx
  elemWidthY_pos := hδy
  elemPos_z_zero _ := cumulativeLayerHeight_zero d
  elemPos_z_succ l _ := cumulativeLayerHeight_succ d l

/-- The canonical aligned SIM geometry satisfies `SimGeometry.IsAligned`. -/
theorem SimGeometry.isAligned_aligned {L N M : ℕ}
    (feeds : Fin M → EuclideanSpace ℝ (Fin 3))
    (xy : Fin N → ℝ × ℝ) (d : Fin L → ℝ) (hd : ∀ l, 0 < d l)
    (δx δy : ℝ) (hδx : 0 < δx) (hδy : 0 < δy) :
    (SimGeometry.aligned feeds xy d hd δx δy hδx hδy).IsAligned := by
  intro _ _
  exact ⟨rfl, rfl⟩

/-- Replaces the inter-layer spacings of a `SimGeometry` with `d` while preserving all horizontal
$(x, y)$ element coordinates and feed coordinates. -/
def SimGeometry.withSpacing {L N M : ℕ} (g : SimGeometry L N M)
    (d : Fin L → ℝ) (hd : ∀ l, 0 < d l) : SimGeometry L N M where
  feedPos := g.feedPos
  elemPos l n := WithLp.toLp 2 ![g.elemPos l n 0, g.elemPos l n 1, cumulativeLayerHeight d l]
  layerSpacing := d
  elemWidthX := g.elemWidthX
  elemWidthY := g.elemWidthY
  layerSpacing_pos := hd
  elemWidthX_pos := g.elemWidthX_pos
  elemWidthY_pos := g.elemWidthY_pos
  elemPos_z_zero _ := cumulativeLayerHeight_zero d
  elemPos_z_succ l _ := cumulativeLayerHeight_succ d l

lemma SimGeometry.withSpacing_isAligned {L N M : ℕ} {g : SimGeometry L N M}
    (hg : g.IsAligned) (d : Fin L → ℝ) (hd : ∀ l, 0 < d l) :
    (g.withSpacing d hd).IsAligned := by
  intro l n
  exact hg l n

lemma SimGeometry.withSpacing_hasSeparatedElements {L N M : ℕ} {g : SimGeometry L N M}
    (hg : g.HasSeparatedElements) (d : Fin L → ℝ) (hd : ∀ l, 0 < d l) :
    (g.withSpacing d hd).HasSeparatedElements := by
  intro l₁ l₂ n₁ n₂ hn
  exact hg l₁ l₂ n₁ n₂ hn

@[simp]
lemma SimGeometry.withSpacing_layerSpacing {L N M : ℕ} (g : SimGeometry L N M)
    (d : Fin L → ℝ) (hd : ∀ l, 0 < d l) :
    (g.withSpacing d hd).layerSpacing = d := rfl

/-- In an aligned SIM geometry, the Euclidean distance between element `n` in layer `l` and
element `n` in layer `l + 1` equals the inter-layer spacing `g.layerSpacing l`. -/
theorem SimGeometry.dist_same_elem_eq_spacing {L N M : ℕ} {g : SimGeometry L N M}
    (hg : g.IsAligned) (l : Fin L) (n : Fin N) :
    ‖g.elemPos l.succ n - g.elemPos l.castSucc n‖ = g.layerSpacing l := by
  have hxy0 : (g.elemPos l.succ n - g.elemPos l.castSucc n) 0 = 0 := by
    simp [(hg l.succ n).1, (hg l.castSucc n).1]
  have hxy1 : (g.elemPos l.succ n - g.elemPos l.castSucc n) 1 = 0 := by
    simp [(hg l.succ n).2, (hg l.castSucc n).2]
  have hz : (g.elemPos l.succ n - g.elemPos l.castSucc n) 2 = g.layerSpacing l := by
    simp [g.elemPos_z_succ l n]
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, hxy0, hxy1, hz, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq (g.layerSpacing_pos l).le

end Geometry

/-! ### Rectangular Aperture Solid-Angle Integral and Small-Spacing Limit -/

section ApertureIntegral

/-- Two-dimensional rectangular aperture solid-angle integral
$\int_{a_1}^{a_2} \int_{b_1}^{b_2} \frac{d}{(x^2 + y^2 + d^2)^{3/2}} \, dy \, dx$. -/
noncomputable def rectSolidAngle (a₁ a₂ b₁ b₂ d : ℝ) : ℝ :=
  ∫ x in a₁..a₂, ∫ y in b₁..b₂, d / (x ^ 2 + y ^ 2 + d ^ 2) ^ ((3 : ℝ) / 2)

lemma rectSolidAngle_def (a₁ a₂ b₁ b₂ d : ℝ) :
    rectSolidAngle a₁ a₂ b₁ b₂ d =
      ∫ x in a₁..a₂, ∫ y in b₁..b₂, d / (x ^ 2 + y ^ 2 + d ^ 2) ^ ((3 : ℝ) / 2) := rfl

/-- Corner primitive $\arctan\left(\frac{a b}{d \sqrt{a^2 + b^2 + d^2}}\right)$ for the rectangular
aperture solid-angle integral. -/
noncomputable def rectSolidAngleCorner (a b d : ℝ) : ℝ :=
  Real.arctan ((a * b) / (d * Real.sqrt (a ^ 2 + b ^ 2 + d ^ 2)))

private lemma rpow_three_halves_eq {u : ℝ} (hu : 0 < u) :
    u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma hasDerivAt_inner_aperture (x d : ℝ) (hd : 0 < d) :
    ∀ y : ℝ, HasDerivAt
      (fun t : ℝ ↦ (d * t) / ((x ^ 2 + d ^ 2) * Real.sqrt (x ^ 2 + t ^ 2 + d ^ 2)))
      (d / (x ^ 2 + y ^ 2 + d ^ 2) ^ ((3 : ℝ) / 2)) y := by
  intro y
  have hxd_pos : 0 < x ^ 2 + d ^ 2 := by positivity
  have hu_pos : 0 < x ^ 2 + y ^ 2 + d ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2 + d ^ 2) := Real.sqrt_pos.mpr hu_pos
  have hu_deriv : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2 + d ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_const y (x ^ 2)).fun_add ((hasDerivAt_id' y).pow 2)).fun_add
      (hasDerivAt_const y (d ^ 2))
  have hsqrt_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (x ^ 2 + t ^ 2 + d ^ 2))
      (2 * y / (2 * Real.sqrt (x ^ 2 + y ^ 2 + d ^ 2))) y :=
    hu_deriv.sqrt hu_pos.ne'
  have hden_deriv : HasDerivAt
      (fun t : ℝ ↦ (x ^ 2 + d ^ 2) * Real.sqrt (x ^ 2 + t ^ 2 + d ^ 2))
      ((x ^ 2 + d ^ 2) * (2 * y / (2 * Real.sqrt (x ^ 2 + y ^ 2 + d ^ 2)))) y :=
    hsqrt_deriv.const_mul (x ^ 2 + d ^ 2)
  have hnum_deriv : HasDerivAt (fun t : ℝ ↦ d * t) d y := by
    simpa using (hasDerivAt_id' y).const_mul d
  have hden_ne : (x ^ 2 + d ^ 2) * Real.sqrt (x ^ 2 + y ^ 2 + d ^ 2) ≠ 0 := by positivity
  have hquot := hnum_deriv.fun_div hden_deriv hden_ne
  refine hquot.congr_deriv ?_
  rw [rpow_three_halves_eq hu_pos]
  have hsq : Real.sqrt (x ^ 2 + y ^ 2 + d ^ 2) ^ 2 = x ^ 2 + y ^ 2 + d ^ 2 :=
    Real.sq_sqrt hu_pos.le
  field_simp [hxd_pos.ne', hsqrt_pos.ne', hu_pos.ne']
  rw [hsq]
  ring

private lemma hasDerivAt_outer_aperture (b d : ℝ) (hd : 0 < d) :
    ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ rectSolidAngleCorner t b d)
      ((d * b) / ((x ^ 2 + d ^ 2) * Real.sqrt (x ^ 2 + b ^ 2 + d ^ 2))) x := by
  intro x
  have hxd_pos : 0 < x ^ 2 + d ^ 2 := by positivity
  have hbd_pos : 0 < b ^ 2 + d ^ 2 := by positivity
  have hu_pos : 0 < x ^ 2 + b ^ 2 + d ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + b ^ 2 + d ^ 2) := Real.sqrt_pos.mpr hu_pos
  have hu_deriv : HasDerivAt (fun t : ℝ ↦ t ^ 2 + b ^ 2 + d ^ 2) (2 * x) x := by
    simpa using (((hasDerivAt_id' x).pow 2).fun_add (hasDerivAt_const x (b ^ 2))).fun_add
      (hasDerivAt_const x (d ^ 2))
  have hsqrt_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + b ^ 2 + d ^ 2))
      (2 * x / (2 * Real.sqrt (x ^ 2 + b ^ 2 + d ^ 2))) x :=
    hu_deriv.sqrt hu_pos.ne'
  have hden_deriv : HasDerivAt
      (fun t : ℝ ↦ d * Real.sqrt (t ^ 2 + b ^ 2 + d ^ 2))
      (d * (2 * x / (2 * Real.sqrt (x ^ 2 + b ^ 2 + d ^ 2)))) x :=
    hsqrt_deriv.const_mul d
  have hnum_deriv : HasDerivAt (fun t : ℝ ↦ t * b) b x := by
    simpa using (hasDerivAt_id' x).mul_const b
  have hden_ne : d * Real.sqrt (x ^ 2 + b ^ 2 + d ^ 2) ≠ 0 := by positivity
  have harg_deriv := hnum_deriv.fun_div hden_deriv hden_ne
  have harctan := harg_deriv.arctan
  refine harctan.congr_deriv ?_
  have hsq : Real.sqrt (x ^ 2 + b ^ 2 + d ^ 2) ^ 2 = x ^ 2 + b ^ 2 + d ^ 2 :=
    Real.sq_sqrt hu_pos.le
  have h1_pos : (1 : ℝ) + ((x * b) / (d * Real.sqrt (x ^ 2 + b ^ 2 + d ^ 2))) ^ 2 ≠ 0 := by
    positivity
  field_simp [hd.ne', hxd_pos.ne', hbd_pos.ne', hsqrt_pos.ne', hu_pos.ne', h1_pos]
  rw [hsq]
  ring

/-- Closed-form evaluation of the 2D rectangular aperture solid-angle integral `rectSolidAngle`
for `d > 0`. -/
theorem rectSolidAngle_eq (a₁ a₂ b₁ b₂ : ℝ) {d : ℝ} (hd : 0 < d) :
    rectSolidAngle a₁ a₂ b₁ b₂ d =
      rectSolidAngleCorner a₂ b₂ d - rectSolidAngleCorner a₁ b₂ d -
        rectSolidAngleCorner a₂ b₁ d + rectSolidAngleCorner a₁ b₁ d := by
  rw [rectSolidAngle_def]
  have hinner : ∀ x : ℝ,
      (∫ y in b₁..b₂, d / (x ^ 2 + y ^ 2 + d ^ 2) ^ ((3 : ℝ) / 2)) =
        (d * b₂) / ((x ^ 2 + d ^ 2) * Real.sqrt (x ^ 2 + b₂ ^ 2 + d ^ 2)) -
        (d * b₁) / ((x ^ 2 + d ^ 2) * Real.sqrt (x ^ 2 + b₁ ^ 2 + d ^ 2)) := by
    intro x
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_inner_aperture x d hd y) ?_
    refine Continuous.intervalIntegrable ?_ b₁ b₂
    refine continuous_const.div ?_ fun y ↦ ?_
    · exact Continuous.rpow (by fun_prop) continuous_const
        (fun y ↦ Or.inl (by positivity))
    · positivity
  simp_rw [hinner]
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ (d * b₂) / ((x ^ 2 + d ^ 2) * Real.sqrt (x ^ 2 + b₂ ^ 2 + d ^ 2)))
      volume a₁ a₂ := by
    refine Continuous.intervalIntegrable ?_ a₁ a₂
    refine continuous_const.div ?_ fun x ↦ ?_
    · exact (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 + d ^ 2).mul
        (Continuous.sqrt (by fun_prop))
    · positivity
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ (d * b₁) / ((x ^ 2 + d ^ 2) * Real.sqrt (x ^ 2 + b₁ ^ 2 + d ^ 2)))
      volume a₁ a₂ := by
    refine Continuous.intervalIntegrable ?_ a₁ a₂
    refine continuous_const.div ?_ fun x ↦ ?_
    · exact (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 + d ^ 2).mul
        (Continuous.sqrt (by fun_prop))
    · positivity
  rw [intervalIntegral.integral_sub hint2 hint1]
  have hout2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_outer_aperture b₂ d hd x) hint2
  have hout1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_outer_aperture b₁ d hd x) hint1
  rw [hout2, hout1]
  ring

/-- Nonnegativity of `rectSolidAngle a₁ a₂ b₁ b₂ d` when `a₁ ≤ a₂`, `b₁ ≤ b₂`, and `0 ≤ d`. -/
theorem rectSolidAngle_nonneg {a₁ a₂ b₁ b₂ d : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hd : 0 ≤ d) :
    0 ≤ rectSolidAngle a₁ a₂ b₁ b₂ d := by
  rw [rectSolidAngle_def]
  refine intervalIntegral.integral_nonneg ha fun x _ ↦ ?_
  refine intervalIntegral.integral_nonneg hb fun y _ ↦ ?_
  positivity

private lemma tendsto_rectSolidAngleCorner_of_mul_pos {a b : ℝ} (hab : 0 < a * b) :
    Tendsto (fun d : ℝ ↦ rectSolidAngleCorner a b d) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
  rw [Filter.tendsto_atTop]
  intro M
  have hden_tendsto : Tendsto (fun d : ℝ ↦ d * Real.sqrt (a ^ 2 + b ^ 2 + d ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun d : ℝ ↦ d * Real.sqrt (a ^ 2 + b ^ 2 + d ^ 2)) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have hbound : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      0 < d * Real.sqrt (a ^ 2 + b ^ 2 + d ^ 2) ∧
      d * Real.sqrt (a ^ 2 + b ^ 2 + d ^ 2) < (a * b) / max M 1 := by
    have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d * Real.sqrt (a ^ 2 + b ^ 2 + d ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab.ne'
      exact mul_pos hd (Real.sqrt_pos.mpr (by positivity))
    have hlt : ∀ᶠ d in 𝓝[>] (0 : ℝ),
        d * Real.sqrt (a ^ 2 + b ^ 2 + d ^ 2) < (a * b) / max M 1 :=
      hden_tendsto.eventually (gt_mem_nhds (div_pos hab (by positivity)))
    exact hpos.and hlt
  filter_upwards [hbound] with d ⟨hd_pos, hd_lt⟩
  have hM_le : M ≤ max M 1 := le_max_left M 1
  have hdiv_le : max M 1 ≤ (a * b) / (d * Real.sqrt (a ^ 2 + b ^ 2 + d ^ 2)) := by
    rw [le_div_iff₀ hd_pos]
    rw [lt_div_iff₀ (by positivity)] at hd_lt
    linarith
  exact hM_le.trans hdiv_le

private lemma tendsto_rectSolidAngleCorner_of_mul_neg {a b : ℝ} (hab : a * b < 0) :
    Tendsto (fun d : ℝ ↦ rectSolidAngleCorner a b d) (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := by
  have hneg : ∀ d : ℝ, rectSolidAngleCorner a b d = -rectSolidAngleCorner (-a) b d := by
    intro d
    rw [rectSolidAngleCorner, rectSolidAngleCorner, neg_mul, neg_div, Real.arctan_neg, neg_sq,
      neg_neg]
  simp_rw [hneg]
  exact (tendsto_rectSolidAngleCorner_of_mul_pos (a := -a) (b := b) (by linarith)).neg

private lemma tendsto_rectSolidAngleCorner_of_mul_zero {a b : ℝ} (hab : a * b = 0) :
    Tendsto (fun d : ℝ ↦ rectSolidAngleCorner a b d) (𝓝[>] 0) (𝓝 0) := by
  have hzero : ∀ d : ℝ, rectSolidAngleCorner a b d = 0 := by
    intro d
    simp [rectSolidAngleCorner, hab]
  simp_rw [hzero]
  exact tendsto_const_nhds

private lemma tendsto_rectSolidAngleCorner_sub_of_strict_same_sign {a₁ a₂ b : ℝ}
    (h1 : (a₁ < 0 ∧ a₂ < 0) ∨ (0 < a₁ ∧ 0 < a₂)) :
    Tendsto (fun d : ℝ ↦ rectSolidAngleCorner a₂ b d - rectSolidAngleCorner a₁ b d)
      (𝓝[>] 0) (𝓝 0) := by
  have hdiff : ∀ L : ℝ,
      Tendsto (fun d : ℝ ↦ rectSolidAngleCorner a₂ b d) (𝓝[>] 0) (𝓝 L) →
      Tendsto (fun d : ℝ ↦ rectSolidAngleCorner a₁ b d) (𝓝[>] 0) (𝓝 L) →
      Tendsto (fun d : ℝ ↦ rectSolidAngleCorner a₂ b d - rectSolidAngleCorner a₁ b d)
        (𝓝[>] 0) (𝓝 0) := by
    intro L h2 h1'
    simpa using h2.sub h1'
  rcases h1 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · exact hdiff (Real.pi / 2)
      (tendsto_rectSolidAngleCorner_of_mul_pos (mul_pos_of_neg_of_neg ha2 hb))
      (tendsto_rectSolidAngleCorner_of_mul_pos (mul_pos_of_neg_of_neg ha1 hb))
  · exact hdiff 0
      (tendsto_rectSolidAngleCorner_of_mul_zero (mul_zero a₂))
      (tendsto_rectSolidAngleCorner_of_mul_zero (mul_zero a₁))
  · exact hdiff (-(Real.pi / 2))
      (tendsto_rectSolidAngleCorner_of_mul_neg (mul_neg_of_neg_of_pos ha2 hb))
      (tendsto_rectSolidAngleCorner_of_mul_neg (mul_neg_of_neg_of_pos ha1 hb))
  · exact hdiff (-(Real.pi / 2))
      (tendsto_rectSolidAngleCorner_of_mul_neg (mul_neg_of_pos_of_neg ha2 hb))
      (tendsto_rectSolidAngleCorner_of_mul_neg (mul_neg_of_pos_of_neg ha1 hb))
  · exact hdiff 0
      (tendsto_rectSolidAngleCorner_of_mul_zero (mul_zero a₂))
      (tendsto_rectSolidAngleCorner_of_mul_zero (mul_zero a₁))
  · exact hdiff (Real.pi / 2)
      (tendsto_rectSolidAngleCorner_of_mul_pos (mul_pos ha2 hb))
      (tendsto_rectSolidAngleCorner_of_mul_pos (mul_pos ha1 hb))

private lemma rectSolidAngleCorner_symm (a b d : ℝ) :
    rectSolidAngleCorner a b d = rectSolidAngleCorner b a d := by
  simp only [rectSolidAngleCorner, mul_comm a b, add_comm (a ^ 2) (b ^ 2)]

/-- As `d → 0⁺`, `rectSolidAngle a₁ a₂ b₁ b₂ d` converges to `2 * π` when `(0, 0)` lies strictly
inside `[a₁, a₂] × [b₁, b₂]`. -/
theorem tendsto_rectSolidAngle_interior {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ < 0) (ha₂ : 0 < a₂) (hb₁ : b₁ < 0) (hb₂ : 0 < b₂) :
    Tendsto (fun d : ℝ ↦ rectSolidAngle a₁ a₂ b₁ b₂ d) (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
  have hev : (fun d : ℝ ↦ rectSolidAngle a₁ a₂ b₁ b₂ d) =ᶠ[𝓝[>] 0]
      (fun d : ℝ ↦ rectSolidAngleCorner a₂ b₂ d - rectSolidAngleCorner a₁ b₂ d -
        rectSolidAngleCorner a₂ b₁ d + rectSolidAngleCorner a₁ b₁ d) := by
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    exact rectSolidAngle_eq a₁ a₂ b₁ b₂ hd
  rw [tendsto_congr' hev]
  have h22 := tendsto_rectSolidAngleCorner_of_mul_pos (mul_pos ha₂ hb₂)
  have h12 := tendsto_rectSolidAngleCorner_of_mul_neg (mul_neg_of_neg_of_pos ha₁ hb₂)
  have h21 := tendsto_rectSolidAngleCorner_of_mul_neg (mul_neg_of_pos_of_neg ha₂ hb₁)
  have h11 := tendsto_rectSolidAngleCorner_of_mul_pos (mul_pos_of_neg_of_neg ha₁ hb₁)
  convert ((h22.sub h12).sub h21).add h11 using 1
  ring_nf

/-- As `d → 0⁺`, `rectSolidAngle a₁ a₂ b₁ b₂ d` converges to `0` when `(0, 0)` lies strictly
outside `[a₁, a₂] × [b₁, b₂]`. -/
theorem tendsto_rectSolidAngle_exterior {a₁ a₂ b₁ b₂ : ℝ}
    (hout : (a₁ < 0 ∧ a₂ < 0) ∨ (0 < a₁ ∧ 0 < a₂) ∨ (b₁ < 0 ∧ b₂ < 0) ∨ (0 < b₁ ∧ 0 < b₂)) :
    Tendsto (fun d : ℝ ↦ rectSolidAngle a₁ a₂ b₁ b₂ d) (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun d : ℝ ↦ rectSolidAngle a₁ a₂ b₁ b₂ d) =ᶠ[𝓝[>] 0]
      (fun d : ℝ ↦ rectSolidAngleCorner a₂ b₂ d - rectSolidAngleCorner a₁ b₂ d -
        rectSolidAngleCorner a₂ b₁ d + rectSolidAngleCorner a₁ b₁ d) := by
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    exact rectSolidAngle_eq a₁ a₂ b₁ b₂ hd
  rw [tendsto_congr' hev]
  rcases hout with ha_neg | ha_pos | hb_neg | hb_pos
  · have hb2 := tendsto_rectSolidAngleCorner_sub_of_strict_same_sign (b := b₂) (Or.inl ha_neg)
    have hb1 := tendsto_rectSolidAngleCorner_sub_of_strict_same_sign (b := b₁) (Or.inl ha_neg)
    have hrew : ∀ d : ℝ,
        rectSolidAngleCorner a₂ b₂ d - rectSolidAngleCorner a₁ b₂ d -
          rectSolidAngleCorner a₂ b₁ d + rectSolidAngleCorner a₁ b₁ d =
        (rectSolidAngleCorner a₂ b₂ d - rectSolidAngleCorner a₁ b₂ d) -
          (rectSolidAngleCorner a₂ b₁ d - rectSolidAngleCorner a₁ b₁ d) := fun d ↦ by ring
    simp_rw [hrew]
    simpa using hb2.sub hb1
  · have hb2 := tendsto_rectSolidAngleCorner_sub_of_strict_same_sign (b := b₂) (Or.inr ha_pos)
    have hb1 := tendsto_rectSolidAngleCorner_sub_of_strict_same_sign (b := b₁) (Or.inr ha_pos)
    have hrew : ∀ d : ℝ,
        rectSolidAngleCorner a₂ b₂ d - rectSolidAngleCorner a₁ b₂ d -
          rectSolidAngleCorner a₂ b₁ d + rectSolidAngleCorner a₁ b₁ d =
        (rectSolidAngleCorner a₂ b₂ d - rectSolidAngleCorner a₁ b₂ d) -
          (rectSolidAngleCorner a₂ b₁ d - rectSolidAngleCorner a₁ b₁ d) := fun d ↦ by ring
    simp_rw [hrew]
    simpa using hb2.sub hb1
  · have ha2 := tendsto_rectSolidAngleCorner_sub_of_strict_same_sign (b := a₂) (Or.inl hb_neg)
    have ha1 := tendsto_rectSolidAngleCorner_sub_of_strict_same_sign (b := a₁) (Or.inl hb_neg)
    have hrew : ∀ d : ℝ,
        rectSolidAngleCorner a₂ b₂ d - rectSolidAngleCorner a₁ b₂ d -
          rectSolidAngleCorner a₂ b₁ d + rectSolidAngleCorner a₁ b₁ d =
        (rectSolidAngleCorner b₂ a₂ d - rectSolidAngleCorner b₁ a₂ d) -
          (rectSolidAngleCorner b₂ a₁ d - rectSolidAngleCorner b₁ a₁ d) := by
      intro d
      simp only [rectSolidAngleCorner_symm]
      ring
    simp_rw [hrew]
    simpa using ha2.sub ha1
  · have ha2 := tendsto_rectSolidAngleCorner_sub_of_strict_same_sign (b := a₂) (Or.inr hb_pos)
    have ha1 := tendsto_rectSolidAngleCorner_sub_of_strict_same_sign (b := a₁) (Or.inr hb_pos)
    have hrew : ∀ d : ℝ,
        rectSolidAngleCorner a₂ b₂ d - rectSolidAngleCorner a₁ b₂ d -
          rectSolidAngleCorner a₂ b₁ d + rectSolidAngleCorner a₁ b₁ d =
        (rectSolidAngleCorner b₂ a₂ d - rectSolidAngleCorner b₁ a₂ d) -
          (rectSolidAngleCorner b₂ a₁ d - rectSolidAngleCorner b₁ a₁ d) := by
      intro d
      simp only [rectSolidAngleCorner_symm]
      ring
    simp_rw [hrew]
    simpa using ha2.sub ha1

/-- Inter-layer channel power gain $\beta_{n_2, n_1}^{(l+1)}$ from element `n₁` in layer `l` to
element `n₂` in layer `l + 1` under the $4\pi$ spherical denominator written in eq. (4) of
`arXiv:2502.11182v1`. -/
noncomputable def interLayerPowerGain {L N M : ℕ} (g : SimGeometry L N M)
    (l : Fin L) (n₂ n₁ : Fin N) : ℝ :=
  let dx := g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0
  let dy := g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1
  rectSolidAngle (dx - g.elemWidthX / 2) (dx + g.elemWidthX / 2)
    (dy - g.elemWidthY / 2) (dy + g.elemWidthY / 2) (g.layerSpacing l) / (4 * Real.pi)

/-- Half-space normalized inter-layer channel power gain $\beta_{n_2, n_1}^{(l+1), \mathrm{hs}}$
with $2\pi$ half-space solid-angle normalization, which converges to $\delta_{n_2, n_1}$ as
$d_{l+1} \to 0^+$. -/
noncomputable def interLayerPowerGainHalfSpace {L N M : ℕ} (g : SimGeometry L N M)
    (l : Fin L) (n₂ n₁ : Fin N) : ℝ :=
  let dx := g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0
  let dy := g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1
  rectSolidAngle (dx - g.elemWidthX / 2) (dx + g.elemWidthX / 2)
    (dy - g.elemWidthY / 2) (dy + g.elemWidthY / 2) (g.layerSpacing l) / (2 * Real.pi)

lemma interLayerPowerGain_def {L N M : ℕ} (g : SimGeometry L N M) (l : Fin L) (n₂ n₁ : Fin N) :
    interLayerPowerGain g l n₂ n₁ =
      rectSolidAngle
        ((g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0) - g.elemWidthX / 2)
        ((g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0) + g.elemWidthX / 2)
        ((g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1) - g.elemWidthY / 2)
        ((g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1) + g.elemWidthY / 2)
        (g.layerSpacing l) / (4 * Real.pi) := rfl

lemma interLayerPowerGainHalfSpace_def {L N M : ℕ} (g : SimGeometry L N M)
    (l : Fin L) (n₂ n₁ : Fin N) :
    interLayerPowerGainHalfSpace g l n₂ n₁ =
      rectSolidAngle
        ((g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0) - g.elemWidthX / 2)
        ((g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0) + g.elemWidthX / 2)
        ((g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1) - g.elemWidthY / 2)
        ((g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1) + g.elemWidthY / 2)
        (g.layerSpacing l) / (2 * Real.pi) := rfl

/-- Nonnegativity of `interLayerPowerGain`. -/
theorem interLayerPowerGain_nonneg {L N M : ℕ} (g : SimGeometry L N M)
    (l : Fin L) (n₂ n₁ : Fin N) : 0 ≤ interLayerPowerGain g l n₂ n₁ := by
  rw [interLayerPowerGain_def]
  refine div_nonneg (rectSolidAngle_nonneg ?_ ?_ (g.layerSpacing_pos l).le) (by positivity)
  · linarith [g.elemWidthX_pos]
  · linarith [g.elemWidthY_pos]

/-- Nonnegativity of `interLayerPowerGainHalfSpace`. -/
theorem interLayerPowerGainHalfSpace_nonneg {L N M : ℕ} (g : SimGeometry L N M)
    (l : Fin L) (n₂ n₁ : Fin N) : 0 ≤ interLayerPowerGainHalfSpace g l n₂ n₁ := by
  rw [interLayerPowerGainHalfSpace_def]
  refine div_nonneg (rectSolidAngle_nonneg ?_ ?_ (g.layerSpacing_pos l).le) (by positivity)
  · linarith [g.elemWidthX_pos]
  · linarith [g.elemWidthY_pos]

private lemma exterior_of_abs_gt {dx w : ℝ} (hw : 0 ≤ w) (h : w / 2 < |dx|) :
    ((dx - w / 2 < 0 ∧ dx + w / 2 < 0) ∨ (0 < dx - w / 2 ∧ 0 < dx + w / 2)) := by
  rcases le_total 0 dx with hdx | hdx
  · rw [abs_of_nonneg hdx] at h
    exact Or.inr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos hdx] at h
    exact Or.inl ⟨by linarith, by linarith⟩

/-- In an aligned SIM geometry with separated elements, as the inter-layer spacing $d \to 0^+$,
the $4\pi$-normalized aperture power gain `interLayerPowerGain` converges to $\frac{1}{2}$ on the
diagonal (`n₁ = n₂`) and to `0` off the diagonal (`n₁ ≠ n₂`). -/
theorem tendsto_interLayerPowerGain_nhdsGT_zero {L N M : ℕ} {g : SimGeometry L N M}
    (hg_align : g.IsAligned) (hg_sep : g.HasSeparatedElements)
    (l : Fin L) (n₂ n₁ : Fin N) :
    Tendsto
      (fun d : ℝ ↦
        if hd : 0 < d then
          interLayerPowerGain (g.withSpacing (fun _ ↦ d) (fun _ ↦ hd)) l n₂ n₁
        else 0)
      (𝓝[>] 0)
      (𝓝 (if n₂ = n₁ then (1 / 2 : ℝ) else 0)) := by
  have hev : (fun d : ℝ ↦
      if hd : 0 < d then
        interLayerPowerGain (g.withSpacing (fun _ ↦ d) (fun _ ↦ hd)) l n₂ n₁
      else 0) =ᶠ[𝓝[>] 0]
      (fun d : ℝ ↦
        rectSolidAngle
          ((g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0) - g.elemWidthX / 2)
          ((g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0) + g.elemWidthX / 2)
          ((g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1) - g.elemWidthY / 2)
          ((g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1) + g.elemWidthY / 2)
          d / (4 * Real.pi)) := by
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    split_ifs
    rfl
  rw [tendsto_congr' hev]
  split_ifs with hne
  · subst hne
    have hdx : g.elemPos l.castSucc n₂ 0 - g.elemPos l.succ n₂ 0 = 0 := by
      rw [(hg_align l.castSucc n₂).1, (hg_align l.succ n₂).1, sub_self]
    have hdy : g.elemPos l.castSucc n₂ 1 - g.elemPos l.succ n₂ 1 = 0 := by
      rw [(hg_align l.castSucc n₂).2, (hg_align l.succ n₂).2, sub_self]
    rw [hdx, hdy]
    have hint := tendsto_rectSolidAngle_interior
      (a₁ := 0 - g.elemWidthX / 2) (a₂ := 0 + g.elemWidthX / 2)
      (b₁ := 0 - g.elemWidthY / 2) (b₂ := 0 + g.elemWidthY / 2)
      (by linarith [g.elemWidthX_pos]) (by linarith [g.elemWidthX_pos])
      (by linarith [g.elemWidthY_pos]) (by linarith [g.elemWidthY_pos])
    convert hint.div_const (4 * Real.pi) using 1
    field_simp [Real.pi_ne_zero]
    ring_nf
  · have hsep := hg_sep l.succ l.castSucc n₂ n₁ hne
    have hout :
        ((g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0) - g.elemWidthX / 2 < 0 ∧
          (g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0) + g.elemWidthX / 2 < 0) ∨
        (0 < (g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0) - g.elemWidthX / 2 ∧
          0 < (g.elemPos l.castSucc n₁ 0 - g.elemPos l.succ n₂ 0) + g.elemWidthX / 2) ∨
        ((g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1) - g.elemWidthY / 2 < 0 ∧
          (g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1) + g.elemWidthY / 2 < 0) ∨
        (0 < (g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1) - g.elemWidthY / 2 ∧
          0 < (g.elemPos l.castSucc n₁ 1 - g.elemPos l.succ n₂ 1) + g.elemWidthY / 2) := by
      rcases hsep with hx | hy
      · rcases exterior_of_abs_gt g.elemWidthX_pos.le hx with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · rcases exterior_of_abs_gt g.elemWidthY_pos.le hy with h1 | h2
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h2))
    have hext := tendsto_rectSolidAngle_exterior hout
    simpa using hext.div_const (4 * Real.pi)

/-- In an aligned SIM geometry with separated elements, as the inter-layer spacing $d \to 0^+$,
the half-space $2\pi$-normalized aperture power gain `interLayerPowerGainHalfSpace` converges to
`1` on the diagonal (`n₁ = n₂`) and to `0` off the diagonal (`n₁ ≠ n₂`). -/
theorem tendsto_interLayerPowerGainHalfSpace_nhdsGT_zero {L N M : ℕ} {g : SimGeometry L N M}
    (hg_align : g.IsAligned) (hg_sep : g.HasSeparatedElements)
    (l : Fin L) (n₂ n₁ : Fin N) :
    Tendsto
      (fun d : ℝ ↦
        if hd : 0 < d then
          interLayerPowerGainHalfSpace (g.withSpacing (fun _ ↦ d) (fun _ ↦ hd)) l n₂ n₁
        else 0)
      (𝓝[>] 0)
      (𝓝 (if n₂ = n₁ then (1 : ℝ) else 0)) := by
  have hev : (fun d : ℝ ↦
      if hd : 0 < d then
        interLayerPowerGainHalfSpace (g.withSpacing (fun _ ↦ d) (fun _ ↦ hd)) l n₂ n₁
      else 0) =ᶠ[𝓝[>] 0]
      (fun d : ℝ ↦
        2 * (if hd : 0 < d then
          interLayerPowerGain (g.withSpacing (fun _ ↦ d) (fun _ ↦ hd)) l n₂ n₁
        else 0)) := by
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    split_ifs
    rw [interLayerPowerGainHalfSpace_def, interLayerPowerGain_def]
    ring
  rw [tendsto_congr' hev]
  have ht := (tendsto_interLayerPowerGain_nhdsGT_zero hg_align hg_sep l n₂ n₁).const_mul 2
  convert ht using 1
  split_ifs <;> norm_num

end ApertureIntegral

/-! ### SIM Channel Matrices, Phase Shifts, and Holographic Beamformer -/

section SimChannels

/-- Waveguide channel matrix $\mathbf{F}_k^{(0)} \in \mathbb{C}^{N \times M}$ between the $M$ feeds
and the $N$ reconfigurable elements in layer `0` at wavelength `lam` (eq. (2)):
$[\mathbf{F}_k^{(0)}]_{n, m} = \frac{1}{\sqrt{N}} \exp\left(-\jmath \frac{2\pi}{\lambda_k}
\|\mathbf{p}_n^{(0)} - \mathbf{q}_m\|\right)$. -/
noncomputable def inputLayerChannel {L N M : ℕ} (g : SimGeometry L N M) (lam : ℝ) :
    Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun n m ↦
    ((1 / Real.sqrt N : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (2 * Real.pi / lam * ‖g.elemPos 0 n - g.feedPos m‖))

lemma inputLayerChannel_def {L N M : ℕ} (g : SimGeometry L N M) (lam : ℝ) :
    inputLayerChannel g lam = Matrix.of fun n m ↦
      ((1 / Real.sqrt N : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi / lam * ‖g.elemPos 0 n - g.feedPos m‖)) := rfl

@[simp]
lemma inputLayerChannel_apply {L N M : ℕ} (g : SimGeometry L N M) (lam : ℝ)
    (n : Fin N) (m : Fin M) :
    inputLayerChannel g lam n m =
      ((1 / Real.sqrt N : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi / lam * ‖g.elemPos 0 n - g.feedPos m‖)) := rfl

/-- Inter-layer propagation channel matrix $\mathbf{F}_k^{(l+1)} \in \mathbb{C}^{N \times N}$
from layer `l` to layer `l + 1` at wavelength `lam` given power-gain matrix `β` (eq. (3)):
$[\mathbf{F}_k^{(l+1)}]_{n_2, n_1} = \sqrt{\beta_{n_2, n_1}^{(l+1)}}
\exp\left(-\jmath \frac{2\pi}{\lambda_k} \|\mathbf{p}_{n_2}^{(l+1)} - \mathbf{p}_{n_1}^{(l)}\|
\right)$. -/
noncomputable def interLayerChannel {L N M : ℕ} (g : SimGeometry L N M)
    (β : Fin L → Fin N → Fin N → ℝ) (lam : ℝ) (l : Fin L) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n₂ n₁ ↦
    ((Real.sqrt (β l n₂ n₁) : ℝ) : ℂ) *
      Complex.exp (-Complex.I *
        (2 * Real.pi / lam * ‖g.elemPos l.succ n₂ - g.elemPos l.castSucc n₁‖))

lemma interLayerChannel_def {L N M : ℕ} (g : SimGeometry L N M)
    (β : Fin L → Fin N → Fin N → ℝ) (lam : ℝ) (l : Fin L) :
    interLayerChannel g β lam l = Matrix.of fun n₂ n₁ ↦
      ((Real.sqrt (β l n₂ n₁) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          (2 * Real.pi / lam * ‖g.elemPos l.succ n₂ - g.elemPos l.castSucc n₁‖)) := rfl

@[simp]
lemma interLayerChannel_apply {L N M : ℕ} (g : SimGeometry L N M)
    (β : Fin L → Fin N → Fin N → ℝ) (lam : ℝ) (l : Fin L) (n₂ n₁ : Fin N) :
    interLayerChannel g β lam l n₂ n₁ =
      ((Real.sqrt (β l n₂ n₁) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          (2 * Real.pi / lam * ‖g.elemPos l.succ n₂ - g.elemPos l.castSucc n₁‖)) := rfl

/-- When the inter-layer power gain is the Kronecker delta `β l n₂ n₁ = if n₂ = n₁ then 1 else 0`,
`interLayerChannel` reduces to the diagonal propagation matrix in Appendix B (eq. (38)). -/
theorem interLayerChannel_eq_diagonal_of_kronecker {L N M : ℕ} (g : SimGeometry L N M)
    (lam : ℝ) (l : Fin L) :
    interLayerChannel g (fun _ n₂ n₁ ↦ if n₂ = n₁ then (1 : ℝ) else 0) lam l =
      Matrix.diagonal (fun n ↦ Complex.exp (-Complex.I *
        (2 * Real.pi / lam * ‖g.elemPos l.succ n - g.elemPos l.castSucc n‖))) := by
  ext n₂ n₁
  by_cases h : n₂ = n₁
  · subst h
    simp [interLayerChannel_apply]
  · simp [interLayerChannel_apply, h]

/-- Diagonal phase-shift response matrix $\mathbf{\Theta}(\boldsymbol{\theta}) =
\mathbf{Diag}(\mathrm{e}^{\jmath \theta_1}, \dots, \mathrm{e}^{\jmath \theta_N})$ (eq. (5)). -/
noncomputable def phaseShiftMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (θ n : ℂ))

lemma phaseShiftMatrix_def {N : ℕ} (θ : Fin N → ℝ) :
    phaseShiftMatrix θ = Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (θ n : ℂ)) := rfl

@[simp]
lemma phaseShiftMatrix_apply_same {N : ℕ} (θ : Fin N → ℝ) (n : Fin N) :
    phaseShiftMatrix θ n n = Complex.exp (Complex.I * (θ n : ℂ)) := by
  simp [phaseShiftMatrix]

@[simp]
lemma phaseShiftMatrix_apply_ne {N : ℕ} (θ : Fin N → ℝ) {n₁ n₂ : Fin N} (h : n₁ ≠ n₂) :
    phaseShiftMatrix θ n₁ n₂ = 0 := by
  simp [phaseShiftMatrix, h]

/-- Conjugate transpose of `phaseShiftMatrix θ` has diagonal entries
$\mathrm{e}^{-\jmath \theta_n}$. -/
theorem phaseShiftMatrix_conjTranspose {N : ℕ} (θ : Fin N → ℝ) :
    (phaseShiftMatrix θ)ᴴ = Matrix.diagonal fun n ↦ Complex.exp (-Complex.I * (θ n : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [phaseShiftMatrix, ← Complex.exp_conj, mul_comm]
  · simp [phaseShiftMatrix, h, Ne.symm h]

/-- Decomposition $\mathbf{\Theta}^{(l)} = \overline{\mathbf{\Theta}}^{(l)} \odot
\widetilde{\mathbf{\Theta}}^{(l)}$ of the phase-shift matrix under additive phase tuning errors
$\theta_n^{(l)} = \overline{\theta}_n^{(l)} + \widetilde{\theta}_n^{(l)}$ (eq. (6)). -/
theorem phaseShiftMatrix_add_eq_hadamard {N : ℕ} (θBar θTilde : Fin N → ℝ) :
    phaseShiftMatrix (fun n ↦ θBar n + θTilde n) =
      phaseShiftMatrix θBar ⊙ phaseShiftMatrix θTilde := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [phaseShiftMatrix, Matrix.hadamard_apply, mul_add, Complex.exp_add]
  · simp [phaseShiftMatrix, Matrix.hadamard_apply, h]

/-- Matrix-product identity $\mathbf{\Theta}(\overline{\boldsymbol{\theta}} +
\widetilde{\boldsymbol{\theta}}) = \mathbf{\Theta}(\overline{\boldsymbol{\theta}})
\mathbf{\Theta}(\widetilde{\boldsymbol{\theta}})$ for diagonal phase-shift matrices. -/
theorem phaseShiftMatrix_add_eq_mul {N : ℕ} (θBar θTilde : Fin N → ℝ) :
    phaseShiftMatrix (fun n ↦ θBar n + θTilde n) =
      phaseShiftMatrix θBar * phaseShiftMatrix θTilde := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [phaseShiftMatrix, mul_add, Complex.exp_add]
  · simp [phaseShiftMatrix, h]

/-- Unitarity
$\mathbf{\Theta}(\boldsymbol{\theta}) \mathbf{\Theta}(\boldsymbol{\theta})^{\mathrm{H}}
= \mathbf{I}_N$ of any real diagonal phase-shift matrix. -/
@[simp]
theorem phaseShiftMatrix_mul_conjTranspose {N : ℕ} (θ : Fin N → ℝ) :
    phaseShiftMatrix θ * (phaseShiftMatrix θ)ᴴ = 1 := by
  rw [phaseShiftMatrix_conjTranspose, phaseShiftMatrix_def]
  ext i j
  by_cases h : i = j
  · subst h
    simp [← Complex.exp_add]
  · simp [h]

/-- Unitarity
$\mathbf{\Theta}(\boldsymbol{\theta})^{\mathrm{H}} \mathbf{\Theta}(\boldsymbol{\theta})
= \mathbf{I}_N$ of any real diagonal phase-shift matrix. -/
@[simp]
theorem phaseShiftMatrix_conjTranspose_mul {N : ℕ} (θ : Fin N → ℝ) :
    (phaseShiftMatrix θ)ᴴ * phaseShiftMatrix θ = 1 := by
  rw [phaseShiftMatrix_conjTranspose, phaseShiftMatrix_def]
  ext i j
  by_cases h : i = j
  · subst h
    simp [← Complex.exp_add]
  · simp [h]

/-- Partial SIM cascade product $\mathbf{\Theta}^{(l)} \mathbf{F}^{(l)} \cdots
\mathbf{\Theta}^{(0)} \mathbf{F}^{(0)} \in \mathbb{C}^{N \times M}$ up to layer `l : ℕ`
(for `l ≤ L`), defined recursively by $\mathbf{A}_0 = \mathbf{\Theta}^{(0)} \mathbf{F}^{(0)}$
and $\mathbf{A}_{l+1} = \mathbf{\Theta}^{(l+1)} \mathbf{F}^{(l+1)} \mathbf{A}_l$. -/
noncomputable def simCascadePrefix {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    (l : ℕ) → l ≤ L → Matrix (Fin N) (Fin M) ℂ
  | 0, _ => Θ 0 * F0
  | l + 1, hl =>
      Θ ⟨l + 1, Nat.lt_succ_of_le hl⟩ *
        F ⟨l, hl⟩ *
        simCascadePrefix F0 F Θ l (Nat.le_of_lt hl)

@[simp]
lemma simCascadePrefix_zero {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) (h0 : 0 ≤ L) :
    simCascadePrefix F0 F Θ 0 h0 = Θ 0 * F0 := rfl

@[simp]
lemma simCascadePrefix_succ {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) (l : ℕ) (hl : l + 1 ≤ L) :
    simCascadePrefix F0 F Θ (l + 1) hl =
      Θ ⟨l + 1, Nat.lt_succ_of_le hl⟩ * F ⟨l, hl⟩ *
        simCascadePrefix F0 F Θ l (Nat.le_of_lt hl) := rfl

/-- Equivalent SIM-based holographic beamformer
$\mathbf{A}^{(k)} = \mathbf{\Theta}^{(L)} \mathbf{F}_k^{(L)} \cdots
\mathbf{\Theta}^{(1)} \mathbf{F}_k^{(1)} \mathbf{\Theta}^{(0)} \mathbf{F}_k^{(0)}
\in \mathbb{C}^{N \times M}$ (eq. (7)). -/
noncomputable def holographicBeamformer {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin M) ℂ :=
  simCascadePrefix F0 F Θ L le_rfl

lemma holographicBeamformer_def {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    holographicBeamformer F0 F Θ = simCascadePrefix F0 F Θ L le_rfl := rfl

/-- Near-field non-uniform spherical wave (NUSW) channel vector $\mathbf{g}_u^{(k)} \in
\mathbb{C}^N$ between layer `L` of the SIM and user at position `r` at wavelength `lam` (eq. (8)),
so that `star (ueChannelVec g r lam ζ)` equals $\mathbf{g}_u^{(k)\mathrm{H}}$ with $n$th entry
$\sqrt{\zeta_n} \exp\left(-\jmath \frac{2\pi}{\lambda_k} \|\mathbf{r} - \mathbf{p}_n^{(L)}\|
\right)$. -/
noncomputable def ueChannelVec {L N M : ℕ} (g : SimGeometry L N M)
    (r : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (ζ : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ ((Real.sqrt (ζ n) : ℝ) : ℂ) *
    Complex.exp (Complex.I *
      (2 * Real.pi / lam * ‖r - g.elemPos ⟨L, Nat.lt_succ_self L⟩ n‖))

lemma ueChannelVec_def {L N M : ℕ} (g : SimGeometry L N M)
    (r : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (ζ : Fin N → ℝ) :
    ueChannelVec g r lam ζ = fun n ↦ ((Real.sqrt (ζ n) : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        (2 * Real.pi / lam * ‖r - g.elemPos ⟨L, Nat.lt_succ_self L⟩ n‖)) := rfl

@[simp]
lemma ueChannelVec_apply {L N M : ℕ} (g : SimGeometry L N M)
    (r : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (ζ : Fin N → ℝ) (n : Fin N) :
    ueChannelVec g r lam ζ n = ((Real.sqrt (ζ n) : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        (2 * Real.pi / lam * ‖r - g.elemPos ⟨L, Nat.lt_succ_self L⟩ n‖)) := rfl

lemma star_ueChannelVec_apply {L N M : ℕ} (g : SimGeometry L N M)
    (r : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (ζ : Fin N → ℝ) (n : Fin N) :
    star (ueChannelVec g r lam ζ) n = ((Real.sqrt (ζ n) : ℝ) : ℂ) *
      Complex.exp (-Complex.I *
        (2 * Real.pi / lam * ‖r - g.elemPos ⟨L, Nat.lt_succ_self L⟩ n‖)) := by
  rw [Pi.star_apply, ueChannelVec_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  simp [Complex.conj_ofNat, mul_comm]

/-- Single-point aperture approximation $\zeta_n \approx
\frac{\delta \|\mathbf{r}\| \sin \psi_{\mathbf{r}}}{4\pi \|\mathbf{r} - \mathbf{p}_n^{(L)}\|^3}$
for the user channel power gain, where $\|\mathbf{r}\| \sin \psi_{\mathbf{r}} = r_2$ is the
$z$-coordinate of $\mathbf{r}$. -/
noncomputable def ueApproxGain {L N M : ℕ} (g : SimGeometry L N M)
    (r : EuclideanSpace ℝ (Fin 3)) (n : Fin N) : ℝ :=
  (g.elemWidthX * g.elemWidthY * r 2) /
    (4 * Real.pi * ‖r - g.elemPos ⟨L, Nat.lt_succ_self L⟩ n‖ ^ 3)

lemma ueApproxGain_def {L N M : ℕ} (g : SimGeometry L N M)
    (r : EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    ueApproxGain g r n = (g.elemWidthX * g.elemWidthY * r 2) /
      (4 * Real.pi * ‖r - g.elemPos ⟨L, Nat.lt_succ_self L⟩ n‖ ^ 3) := rfl

end SimChannels

/-! ### RF-Chain Mutual Coupling Matrix -/

section MutualCoupling

/-- Off-diagonal Z-parameter mutual impedance entry (eq. (13)) for inter-port distance `d` and
dipole length `δ₀` at wavelength `lam`, expressed via `Real.cosineIntegral`
($\mathcal{C}_{\mathrm{I}}$) and `Real.sineIntegral` ($\mathcal{S}_{\mathrm{I}}$). -/
noncomputable def offDiagMutualImpedance (lam δ₀ d : ℝ) : ℝ :=
  let d' := Real.sqrt (d ^ 2 + δ₀ ^ 2) + δ₀
  let d'' := Real.sqrt (d ^ 2 + δ₀ ^ 2) - δ₀
  60 * Real.cosineIntegral (2 * Real.pi * d / lam) -
    60 * Real.sineIntegral (2 * Real.pi * d / lam) -
    30 * Real.cosineIntegral (2 * Real.pi * d' / lam) +
    30 * Real.sineIntegral (2 * Real.pi * d' / lam) -
    30 * Real.cosineIntegral (2 * Real.pi * d'' / lam) +
    30 * Real.sineIntegral (2 * Real.pi * d'' / lam)

/-- Mutual impedance matrix $\mathbf{Z}^{(k)} \in \mathbb{C}^{M \times M}$ of the RF-chain ports
with self-impedance `ZA`, dipole length `δ₀`, and port coordinates `feedPos` at wavelength `lam`
(Section III, eq. (13)). -/
noncomputable def mutualImpedanceMatrix {M : ℕ}
    (feedPos : Fin M → EuclideanSpace ℝ (Fin 3)) (ZA lam δ₀ : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun m₁ m₂ ↦
    if m₁ = m₂ then (ZA : ℂ)
    else (offDiagMutualImpedance lam δ₀ ‖feedPos m₁ - feedPos m₂‖ : ℂ)

lemma mutualImpedanceMatrix_def {M : ℕ}
    (feedPos : Fin M → EuclideanSpace ℝ (Fin 3)) (ZA lam δ₀ : ℝ) :
    mutualImpedanceMatrix feedPos ZA lam δ₀ = Matrix.of fun m₁ m₂ ↦
      if m₁ = m₂ then (ZA : ℂ)
      else (offDiagMutualImpedance lam δ₀ ‖feedPos m₁ - feedPos m₂‖ : ℂ) := rfl

@[simp]
lemma mutualImpedanceMatrix_apply_same {M : ℕ}
    (feedPos : Fin M → EuclideanSpace ℝ (Fin 3)) (ZA lam δ₀ : ℝ) (m : Fin M) :
    mutualImpedanceMatrix feedPos ZA lam δ₀ m m = (ZA : ℂ) := by
  simp [mutualImpedanceMatrix]

/-- Mutual coupling matrix
$\mathbf{S}^{(k)} = (Z_A + Z_L)(\mathbf{Z}^{(k)} + Z_L \mathbf{I}_M)^{-1}$
of the RF-chain ports (eq. (13)). -/
noncomputable def mutualCouplingMatrix {M : ℕ}
    (Z : Matrix (Fin M) (Fin M) ℂ) (ZA ZL : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (ZA + ZL) • (Z + ZL • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹

lemma mutualCouplingMatrix_def {M : ℕ}
    (Z : Matrix (Fin M) (Fin M) ℂ) (ZA ZL : ℂ) :
    mutualCouplingMatrix Z ZA ZL =
      (ZA + ZL) • (Z + ZL • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ := rfl

/-- When mutual coupling between RF-chain ports is neglected ($\mathbf{Z}^{(k)} = Z_A \mathbf{I}_M$)
and $Z_A + Z_L \neq 0$, the mutual coupling matrix reduces to the identity $\mathbf{S}^{(k)} =
\mathbf{I}_M$ (Section V). -/
@[simp]
theorem mutualCouplingMatrix_diag {M : ℕ} {ZA ZL : ℂ} (hZ : ZA + ZL ≠ 0) :
    mutualCouplingMatrix (ZA • (1 : Matrix (Fin M) (Fin M) ℂ)) ZA ZL = 1 := by
  rw [mutualCouplingMatrix_def, ← add_smul]
  have hinv : ((ZA + ZL) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ = (ZA + ZL)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hZ, one_smul, mul_one]
  rw [hinv, smul_smul, mul_inv_cancel₀ hZ, one_smul]

end MutualCoupling

end Papers.arxiv_2502_11182
