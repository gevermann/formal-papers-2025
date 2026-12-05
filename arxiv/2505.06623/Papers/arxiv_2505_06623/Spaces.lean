module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ouattara Kouma, Gossrin Jean-Marc
   Bomisso, Bérenger Akon Kpata, Kidjégbo Augustin Touré, "Analysis of the weak formulation
   of a coupled nonlinear parabolic system modeling a heat exchanger", arXiv:2505.06623,
   https://arxiv.org/abs/2505.06623. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Interval
import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Function spaces and thermophysical coefficients for the coaxial heat exchanger

This file formalizes Section 1 (coefficients and boundary conditions) and Section 2 (function
spaces $\mathbb{H}_2$, $\mathcal{V}_\alpha$, $\mathcal{V}$, and $\mathcal{V}'$) of Kouma et al.,
*Analysis of the weak formulation of a coupled nonlinear parabolic system modeling a heat
exchanger* (`arXiv:2505.06623v1`).

## Main declarations

* `Papers.«arxiv-2505.06623».Region`: the four concentric heat-exchanger regions
  $\mathcal{I} = \{f, s, g, p\}$ (fluid, separating wall, gas, insulating wall).
* `Papers.«arxiv-2505.06623».L2Space` and `Papers.«arxiv-2505.06623».H2Space`: the scalar space
  $L^2(0,1)$ and product Hilbert space $\mathbb{H}_2 = (L^2(0,1))^4$.
* `Papers.«arxiv-2505.06623».H1Space` and `Papers.«arxiv-2505.06623».H2SobolevSpace`: the Sobolev
  spaces $H^1(0,1)$ and $H^2(0,1)$ built on `TauCeti.W1p` and `TauCeti.Wkp`.
* `Papers.«arxiv-2505.06623».HeatExchangerCoeff`: spatially varying diffusion coefficients
  $E_\alpha$ continuous, differentiable, and strictly positive on $[0,1]$, convection speeds
  $f_f, f_g > 0$, bounded positive continuous interfacial heat-exchange rates $K_1, \dots, K_6$ on
  $(0,1)$, and positive inlet temperatures $f_0, g_0 > 0$.
* `Papers.«arxiv-2505.06623».RegionSpace`, `Papers.«arxiv-2505.06623».RegionProd`, and
  `Papers.«arxiv-2505.06623».DualRegionProd`: the weighted Hilbert spaces $\mathcal{V}_\alpha$,
  the global product Hilbert space
  $\mathcal{V} = \prod_{\alpha \in \mathcal{I}} \mathcal{V}_\alpha$, its strong dual
  $\mathcal{V}'$, and the canonical continuous dense injective embedding
  `Papers.«arxiv-2505.06623».embedV` into $\mathbb{H}_2$.
* `Papers.«arxiv-2505.06623».unbounded_exchange_inv_counterexample`: counterexample showing that
  the unbounded positive continuous rate $K_j(x) = x^{-1}$ on $(0,1)$ fails finite
  $\mathcal{V}_s$-energy on $u \equiv 1 \in H^1(0,1)$ and fails $L^2(0,1)$ integrability of the
  shifted source.

## Source correspondence

* Section 1 (`kouma_projet2.tex`, lines 150–175): index set $\mathcal{I}$, coefficient matrices
  $\mathbb{E}(x)$, $\mathbb{F}$, $\mathbb{K}(x)$, and boundary data $f_0, g_0$.
* Section 2 (`kouma_projet2.tex`, lines 188–224): Hilbert spaces $\mathbb{H}_2$,
  $\mathcal{V}_f, \mathcal{V}_s, \mathcal{V}_g, \mathcal{V}_p$, $\mathcal{V}$, and $\mathcal{V}'$.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal ContDiff

namespace Papers.arxiv_2505_06623

/-! ### Concentric regions and ambient Sobolev/Lebesgue spaces -/

/-- The four concentric regions $\mathcal{I} = \{f, s, g, p\}$ of the coaxial heat exchanger:
fluid (`f`), separating wall (`s`), gas (`g`), and insulating wall (`p`). -/
inductive Region : Type
  | f
  | s
  | g
  | p
  deriving DecidableEq, Repr, Inhabited

namespace Region

/-- Equivalence between `Region` and `Fin 4`. -/
def equivFin : Region ≃ Fin 4 where
  toFun
    | f => 0
    | s => 1
    | g => 2
    | p => 3
  invFun i := match i.1 with
    | 0 => f
    | 1 => s
    | 2 => g
    | _ => p
  left_inv r := by cases r <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

instance instFintype : Fintype Region := Fintype.ofEquiv (Fin 4) equivFin.symm

@[simp]
theorem card_eq : Fintype.card Region = 4 := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

end Region

/-- The open spatial interval $(0,1) \subset \mathbb{R}$. -/
abbrev omega01 : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

/-- Lebesgue measure restricted to $(0,1)$. -/
abbrev mu01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

/-- The scalar Lebesgue space $L^2(0,1)$. -/
abbrev L2Space : Type := Lp ℝ 2 mu01

/-- The four-component product Hilbert space $\mathbb{H}_2 = (L^2(0,1))^4$. -/
abbrev H2Space : Type := PiLp 2 (fun _ : Region => L2Space)

/-- The first-order Sobolev space $H^1(0,1) = W^{1,2}(0,1)$. -/
abbrev H1Space : Type := TauCeti.W1p volume omega01 2

/-- The second-order Sobolev space $H^2(0,1) = W^{2,2}(0,1)$. -/
abbrev H2SobolevSpace : Type := TauCeti.Wkp volume omega01 2 2

/-- The four-component second-order Sobolev space $(H^2(0,1))^4$. -/
abbrev H2SobolevVec : Type := PiLp 2 (fun _ : Region => H2SobolevSpace)

/-- The first-order Sobolev space with zero boundary trace $H^1_0(0,1) = W^{1,2}_0(0,1)$. -/
abbrev H10Submodule : ClosedSubmodule ℝ H1Space :=
  TauCeti.w1p0Submodule volume omega01 2

/-! ### Thermophysical coefficients and positive bounds -/

/-- Thermophysical parameters of the coaxial heat exchanger: spatially varying diffusion
coefficients $E_\alpha$ continuous, differentiable, and strictly positive on $[0,1]$, positive
convection coefficients $f_f, f_g > 0$, bounded positive continuous interfacial heat-exchange
rates $K_1, \dots, K_6$ on $(0,1)$, and positive inlet temperatures $f_0, g_0 > 0$. -/
@[ext]
structure HeatExchangerCoeff where
  /-- Diffusion coefficient $E_\alpha(x)$ for each region $\alpha \in \mathcal{I}$. -/
  diff : Region → ℝ → ℝ
  /-- Continuity of $E_\alpha$ on $[0,1]$. -/
  diff_continuousOn : ∀ α, ContinuousOn (diff α) (Icc 0 1)
  /-- Differentiability of $E_\alpha$ on $[0,1]$. -/
  diff_differentiableOn : ∀ α, DifferentiableOn ℝ (diff α) (Icc 0 1)
  /-- Strict positivity of $E_\alpha$ on $[0,1]$. -/
  diff_pos : ∀ α, ∀ x ∈ Icc (0 : ℝ) 1, 0 < diff α x
  /-- Fluid convection speed $f_f > 0$. -/
  convFluid : ℝ
  /-- Strict positivity of $f_f$. -/
  convFluid_pos : 0 < convFluid
  /-- Gas convection speed $f_g > 0$. -/
  convGas : ℝ
  /-- Strict positivity of $f_g$. -/
  convGas_pos : 0 < convGas
  /-- Interfacial heat-exchange rates $K_1, \dots, K_6$ (indexed by `Fin 6`). -/
  exchange : Fin 6 → ℝ → ℝ
  /-- Continuity of each $K_j$ on $(0,1)$. -/
  exchange_continuousOn : ∀ j, ContinuousOn (exchange j) (Ioo 0 1)
  /-- Strict positivity of each $K_j$ on $(0,1)$. -/
  exchange_pos : ∀ j, ∀ x ∈ Ioo (0 : ℝ) 1, 0 < exchange j x
  /-- Uniform upper bound on each $K_j$ over $(0,1)$. -/
  exchange_bddAbove : ∀ j, ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, exchange j x ≤ M
  /-- Fluid inlet temperature $f_0 > 0$ at $x = 0$. -/
  inletFluid : ℝ
  /-- Strict positivity of $f_0$. -/
  inletFluid_pos : 0 < inletFluid
  /-- Gas inlet temperature $g_0 > 0$ at $x = 1$. -/
  inletGas : ℝ
  /-- Strict positivity of $g_0$. -/
  inletGas_pos : 0 < inletGas

namespace HeatExchangerCoeff

variable (C : HeatExchangerCoeff)

private theorem exists_pos_bounds_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < g x) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x ∈ Icc a b, m ≤ g x ∧ g x ≤ M := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.2 hab⟩
  obtain ⟨xmin, hxmin, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg
  obtain ⟨xmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg
  exact ⟨g xmin, g xmax, hpos xmin hxmin, fun x hx => ⟨hmin hx, hmax hx⟩⟩

private theorem diff_bounds_each (α : Region) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x ∈ Icc (0 : ℝ) 1, m ≤ C.diff α x ∧ C.diff α x ≤ M :=
  exists_pos_bounds_Icc zero_le_one (C.diff_continuousOn α) (C.diff_pos α)

private noncomputable def diffMinEach (α : Region) : ℝ :=
  (C.diff_bounds_each α).choose

private noncomputable def diffMaxEach (α : Region) : ℝ :=
  (C.diff_bounds_each α).choose_spec.choose

/-- Uniform positive lower bound for the diffusion coefficients $E_\alpha$ on $[0,1]$. -/
def diffMin : ℝ :=
  min (min (C.diffMinEach .f) (C.diffMinEach .s)) (min (C.diffMinEach .g) (C.diffMinEach .p))

/-- Uniform upper bound for the diffusion coefficients $E_\alpha$ on $[0,1]$. -/
def diffMax : ℝ :=
  max (max (C.diffMaxEach .f) (C.diffMaxEach .s)) (max (C.diffMaxEach .g) (C.diffMaxEach .p))

/-- Positive lower bound property for `diffMin`. -/
theorem diffMin_pos : 0 < C.diffMin := by
  have hf := (C.diff_bounds_each .f).choose_spec.choose_spec.1
  have hs := (C.diff_bounds_each .s).choose_spec.choose_spec.1
  have hg := (C.diff_bounds_each .g).choose_spec.choose_spec.1
  have hp := (C.diff_bounds_each .p).choose_spec.choose_spec.1
  exact lt_min (lt_min hf hs) (lt_min hg hp)

/-- Pointwise lower bound `C.diffMin ≤ C.diff α x` on $[0,1]$. -/
theorem diffMin_le (α : Region) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    C.diffMin ≤ C.diff α x := by
  have hα := ((C.diff_bounds_each α).choose_spec.choose_spec.2 x hx).1
  cases α with
  | f => exact (min_le_left _ _).trans ((min_le_left _ _).trans hα)
  | s => exact (min_le_left _ _).trans ((min_le_right _ _).trans hα)
  | g => exact (min_le_right _ _).trans ((min_le_left _ _).trans hα)
  | p => exact (min_le_right _ _).trans ((min_le_right _ _).trans hα)

/-- Pointwise upper bound `C.diff α x ≤ C.diffMax` on $[0,1]$. -/
theorem le_diffMax (α : Region) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    C.diff α x ≤ C.diffMax := by
  have hα := ((C.diff_bounds_each α).choose_spec.choose_spec.2 x hx).2
  cases α with
  | f => exact hα.trans ((le_max_left _ _).trans (le_max_left _ _))
  | s => exact hα.trans ((le_max_right _ _).trans (le_max_left _ _))
  | g => exact hα.trans ((le_max_left _ _).trans (le_max_right _ _))
  | p => exact hα.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Differentiability of `C.diff α` at every interior point $x \in (0,1)$. -/
theorem diff_differentiableAt (α : Region) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (C.diff α) x :=
  (C.diff_differentiableOn α x (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)

private theorem midIcc_subset_Ioo : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Ioo (0 : ℝ) 1 :=
  fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem exchange_mid_bounds_each (j : Fin 6) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), m ≤ C.exchange j x ∧ C.exchange j x ≤ M :=
  exists_pos_bounds_Icc (by norm_num) ((C.exchange_continuousOn j).mono midIcc_subset_Ioo)
    (fun x hx => C.exchange_pos j x (midIcc_subset_Ioo hx))

private noncomputable def exchangeMidMinEach (j : Fin 6) : ℝ :=
  (C.exchange_mid_bounds_each j).choose

private noncomputable def exchangeMaxEach (j : Fin 6) : ℝ :=
  (C.exchange_bddAbove j).choose

/-- Uniform positive lower bound for the exchange rates $K_j$ on $[1/4, 3/4] \subset (0,1)$. -/
def exchangeMidMin : ℝ :=
  min (min (min (C.exchangeMidMinEach 0) (C.exchangeMidMinEach 1))
    (min (C.exchangeMidMinEach 2) (C.exchangeMidMinEach 3)))
    (min (C.exchangeMidMinEach 4) (C.exchangeMidMinEach 5))

/-- Uniform upper bound for the exchange rates $K_j$ on $(0,1)$. -/
def exchangeMax : ℝ :=
  max (max (max (C.exchangeMaxEach 0) (C.exchangeMaxEach 1))
    (max (C.exchangeMaxEach 2) (C.exchangeMaxEach 3)))
    (max (C.exchangeMaxEach 4) (C.exchangeMaxEach 5))

/-- Positive lower bound property for `exchangeMidMin`. -/
theorem exchangeMidMin_pos : 0 < C.exchangeMidMin := by
  have h0 := (C.exchange_mid_bounds_each 0).choose_spec.choose_spec.1
  have h1 := (C.exchange_mid_bounds_each 1).choose_spec.choose_spec.1
  have h2 := (C.exchange_mid_bounds_each 2).choose_spec.choose_spec.1
  have h3 := (C.exchange_mid_bounds_each 3).choose_spec.choose_spec.1
  have h4 := (C.exchange_mid_bounds_each 4).choose_spec.choose_spec.1
  have h5 := (C.exchange_mid_bounds_each 5).choose_spec.choose_spec.1
  exact lt_min (lt_min (lt_min h0 h1) (lt_min h2 h3)) (lt_min h4 h5)

/-- Pointwise lower bound `C.exchangeMidMin ≤ C.exchange j x` on $[1/4, 3/4]$. -/
theorem exchangeMidMin_le (j : Fin 6) {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    C.exchangeMidMin ≤ C.exchange j x := by
  have hj := ((C.exchange_mid_bounds_each j).choose_spec.choose_spec.2 x hx).1
  fin_cases j
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans hj))
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans hj))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans hj))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans hj))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans hj)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans hj)

/-- Pointwise upper bound `C.exchange j x ≤ C.exchangeMax` on $(0,1)$. -/
theorem le_exchangeMax (j : Fin 6) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    C.exchange j x ≤ C.exchangeMax := by
  have hj := (C.exchange_bddAbove j).choose_spec x hx
  fin_cases j
  · exact hj.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact hj.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact hj.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · exact hj.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · exact hj.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact hj.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Strict positivity of `C.exchangeMax`. -/
theorem exchangeMax_pos : 0 < C.exchangeMax :=
  lt_of_lt_of_le (C.exchange_pos 0 (1 / 2) (by norm_num))
    (C.le_exchangeMax 0 (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1))

/-- Positive norm-equivalence constant `min (C.exchangeMidMin / 4) (C.diffMin / 3)` comparing the
weighted $\mathcal{V}_\alpha$ norm from below with the $H^1(0,1)$ norm. -/
def vNormMin : ℝ :=
  min (C.exchangeMidMin / 4) (C.diffMin / 3)

/-- Strict positivity of `C.vNormMin`. -/
theorem vNormMin_pos : 0 < C.vNormMin :=
  lt_min (div_pos C.exchangeMidMin_pos (by norm_num)) (div_pos C.diffMin_pos (by norm_num))

/-- Zero-order reaction weight $k_\alpha(x)$ appearing in the $\mathcal{V}_\alpha$ inner product:
$K_1$ for $f$, $K_2 + K_3$ for $s$, $K_4 + K_5$ for $g$, and $K_6$ for $p$. -/
def regionWeight (α : Region) (x : ℝ) : ℝ :=
  match α with
  | .f => C.exchange 0 x
  | .s => C.exchange 1 x + C.exchange 2 x
  | .g => C.exchange 3 x + C.exchange 4 x
  | .p => C.exchange 5 x

/-- Strict positivity of `C.regionWeight α` on $(0,1)$. -/
theorem regionWeight_pos (α : Region) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < C.regionWeight α x := by
  cases α with
  | f => exact C.exchange_pos 0 x hx
  | s => exact add_pos (C.exchange_pos 1 x hx) (C.exchange_pos 2 x hx)
  | g => exact add_pos (C.exchange_pos 3 x hx) (C.exchange_pos 4 x hx)
  | p => exact C.exchange_pos 5 x hx

/-- Pointwise lower bound `C.exchangeMidMin ≤ C.regionWeight α x` on $[1/4, 3/4]$. -/
theorem exchangeMidMin_le_regionWeight (α : Region) {x : ℝ}
    (hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    C.exchangeMidMin ≤ C.regionWeight α x := by
  have hpos := C.exchangeMidMin_pos
  cases α with
  | f => exact C.exchangeMidMin_le 0 hx
  | s => dsimp [regionWeight]; linarith [C.exchangeMidMin_le 1 hx, C.exchangeMidMin_le 2 hx]
  | g => dsimp [regionWeight]; linarith [C.exchangeMidMin_le 3 hx, C.exchangeMidMin_le 4 hx]
  | p => exact C.exchangeMidMin_le 5 hx

/-- Pointwise upper bound `C.regionWeight α x ≤ 2 * C.exchangeMax` on $(0,1)$. -/
theorem regionWeight_le_two_mul_exchangeMax (α : Region) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    C.regionWeight α x ≤ 2 * C.exchangeMax := by
  have hmax_pos := C.exchangeMax_pos
  cases α with
  | f => dsimp [regionWeight]; linarith [C.le_exchangeMax 0 hx]
  | s => dsimp [regionWeight]; linarith [C.le_exchangeMax 1 hx, C.le_exchangeMax 2 hx]
  | g => dsimp [regionWeight]; linarith [C.le_exchangeMax 3 hx, C.le_exchangeMax 4 hx]
  | p => dsimp [regionWeight]; linarith [C.le_exchangeMax 5 hx]

/-- Continuity of `C.regionWeight α` on $(0,1)$. -/
theorem regionWeight_continuousOn (α : Region) : ContinuousOn (C.regionWeight α) (Ioo 0 1) := by
  cases α with
  | f => exact C.exchange_continuousOn 0
  | s => exact (C.exchange_continuousOn 1).add (C.exchange_continuousOn 2)
  | g => exact (C.exchange_continuousOn 3).add (C.exchange_continuousOn 4)
  | p => exact C.exchange_continuousOn 5

/-- Concrete physical parameter instance with spatially varying diffusion $E_\alpha(x) = 1 + x/2$,
convection speeds $f_f = 2, f_g = 3$, exchange rates $K_j(x) = 1 + (j+1) x / 10$, and inlet
temperatures $f_0 = 80, g_0 = 20$. -/
def exampleCoeff : HeatExchangerCoeff where
  diff _ x := 1 + x / 2
  diff_continuousOn _ := continuousOn_const.add (continuousOn_id.div_const 2)
  diff_differentiableOn _ := differentiableOn_const _ |>.add (differentiableOn_id.div_const 2)
  diff_pos _ _ hx := by linarith [hx.1]
  convFluid := 2
  convFluid_pos := by norm_num
  convGas := 3
  convGas_pos := by norm_num
  exchange j x := 1 + ((j : ℝ) + 1) * x / 10
  exchange_continuousOn _ :=
    continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div_const 10)
  exchange_pos j x hx := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hmul : 0 ≤ ((j : ℝ) + 1) * x := mul_nonneg (by linarith) hx.1.le
    linarith
  exchange_bddAbove j := ⟨1 + ((j : ℝ) + 1) / 10, fun x hx => by
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    nlinarith [hx.2]⟩
  inletFluid := 80
  inletFluid_pos := by norm_num
  inletGas := 20
  inletGas_pos := by norm_num

/-- Smoothness of the diffusion coefficients in `exampleCoeff`. -/
theorem exampleCoeff_diff_contDiffOn (α : Region) :
    ContDiffOn ℝ 1 (exampleCoeff.diff α) (Icc 0 1) :=
  contDiffOn_const.add (contDiffOn_id.div_const 2)

/-- Boundary-degenerate parameter instance with $K_j(x) = (j + 1) x (1 - x)$ strictly positive
and bounded on $(0,1)$ while vanishing at both endpoints $x = 0$ and $x = 1$. -/
def degenerateBoundaryCoeff : HeatExchangerCoeff where
  diff _ x := 1 + x / 2
  diff_continuousOn _ := continuousOn_const.add (continuousOn_id.div_const 2)
  diff_differentiableOn _ := differentiableOn_const _ |>.add (differentiableOn_id.div_const 2)
  diff_pos _ _ hx := by linarith [hx.1]
  convFluid := 2
  convFluid_pos := by norm_num
  convGas := 3
  convGas_pos := by norm_num
  exchange j x := ((j : ℝ) + 1) * x * (1 - x)
  exchange_continuousOn _ :=
    (continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)
  exchange_pos j x hx :=
    mul_pos (mul_pos (by positivity) hx.1) (sub_pos.2 hx.2)
  exchange_bddAbove j := ⟨(j : ℝ) + 1, fun x hx => by
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have hx1 : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith⟩
  inletFluid := 80
  inletFluid_pos := by norm_num
  inletGas := 20
  inletGas_pos := by norm_num

/-- Endpoint vanishing of `degenerateBoundaryCoeff.exchange` at $x = 0$ and $x = 1$. -/
theorem degenerateBoundaryCoeff_endpoints (j : Fin 6) :
    degenerateBoundaryCoeff.exchange j 0 = 0 ∧ degenerateBoundaryCoeff.exchange j 1 = 0 := by
  simp [degenerateBoundaryCoeff]

end HeatExchangerCoeff

/-! ### Closed subspaces $\mathcal{V}_\alpha \subseteq H^1(0,1)$ and weighted inner products -/

/-- Endpoint trace at $x = 0$ on $H^1(0,1)$. -/
def leftTraceL : H1Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL zero_lt_one)

/-- Endpoint trace at $x = 1$ on $H^1(0,1)$. -/
def rightTraceL : H1Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL zero_lt_one)

/-- The closed subspace $\mathcal{V}_\alpha \subseteq H^1(0,1)$ for each region $\alpha$:
$\mathcal{V}_f = \{u \in H^1(0,1) : u(0) = 0\}$, $\mathcal{V}_g = \{w \in H^1(0,1) : w(1) = 0\}$,
and $\mathcal{V}_s = \mathcal{V}_p = H^1(0,1)$. -/
def regionSubmodule : Region → Submodule ℝ H1Space
  | .f => LinearMap.ker leftTraceL.toLinearMap
  | .s => ⊤
  | .g => LinearMap.ker rightTraceL.toLinearMap
  | .p => ⊤

theorem mem_regionSubmodule_f_iff (u : H1Space) :
    u ∈ regionSubmodule .f ↔ (TauCeti.W1p.intervalTraceL zero_lt_one u).1 = 0 := Iff.rfl

theorem mem_regionSubmodule_s (u : H1Space) :
    u ∈ regionSubmodule .s := Submodule.mem_top

theorem mem_regionSubmodule_g_iff (u : H1Space) :
    u ∈ regionSubmodule .g ↔ (TauCeti.W1p.intervalTraceL zero_lt_one u).2 = 0 := Iff.rfl

theorem mem_regionSubmodule_p (u : H1Space) :
    u ∈ regionSubmodule .p := Submodule.mem_top

/-- Each $\mathcal{V}_\alpha$ is closed in $H^1(0,1)$. -/
theorem isClosed_regionSubmodule (α : Region) : IsClosed (regionSubmodule α : Set H1Space) := by
  cases α with
  | f => exact leftTraceL.isClosed_ker
  | s => exact isClosed_univ
  | g => exact rightTraceL.isClosed_ker
  | p => exact isClosed_univ

instance instCompleteSpaceRegionSubmodule (α : Region) : CompleteSpace (regionSubmodule α) :=
  (isClosed_regionSubmodule α).completeSpace_coe

instance instSeparableSpaceRegionSubmodule (α : Region) : SeparableSpace (regionSubmodule α) := by
  have : SeparableSpace H1Space := TauCeti.W1p.separableSpace (by norm_num)
  have : SecondCountableTopology H1Space := UniformSpace.secondCountable_of_separable H1Space
  exact inferInstance

/-- Every zero-boundary function $u \in H^1_0(0,1)$ belongs to $\mathcal{V}_\alpha$. -/
theorem h10_le_regionSubmodule (α : Region) :
    (H10Submodule : Submodule ℝ H1Space) ≤ regionSubmodule α := by
  intro u hu
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hu
  cases α with
  | f =>
    change leftTraceL u = 0
    rw [leftTraceL, ContinuousLinearMap.comp_apply, htr, map_zero]
  | s => exact Submodule.mem_top
  | g =>
    change rightTraceL u = 0
    rw [rightTraceL, ContinuousLinearMap.comp_apply, htr, map_zero]
  | p => exact Submodule.mem_top

private theorem h1_value_injective :
    Function.Injective (TauCeti.W1p.value (mu := volume) (Omega := omega01) (p := 2)) := by
  intro u v huv
  apply TauCeti.W1p.ext huv
  have hweak : TauCeti.HasWeakFDerivOn volume omega01 (TauCeti.W1p.value u)
      (fun x => innerSL ℝ (TauCeti.W1p.gradient v x)) := by
    refine (TauCeti.W1p.hasWeakFDerivOn v).congr_ae ?_
    exact (Lp.ext_iff.mp huv).symm
  have hae := (TauCeti.W1p.hasWeakFDerivOn u).ae_eq hweak
  apply Lp.ext
  filter_upwards [hae] with x hx
  have h1 : innerSL ℝ (TauCeti.W1p.gradient u x) (1 : ℝ) =
      innerSL ℝ (TauCeti.W1p.gradient v x) (1 : ℝ) := congrArg (fun L => L (1 : ℝ)) hx
  simpa using h1

/-- Weighted inner product $\langle u_1, u_2 \rangle_{\mathcal{V}_\alpha}$ on $H^1(0,1)$:
$\int_0^1 E_\alpha(x) u_1'(x) u_2'(x)\,dx + \int_0^1 k_\alpha(x) u_1(x) u_2(x)\,dx$. -/
def weightedInner (C : HeatExchangerCoeff) (α : Region) (u₁ u₂ : H1Space) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1,
    C.diff α x * (TauCeti.W1p.gradient u₁ x * TauCeti.W1p.gradient u₂ x) +
      C.regionWeight α x * (TauCeti.W1p.value u₁ x * TauCeti.W1p.value u₂ x)

private theorem integrable_diff_mul_gradient (C : HeatExchangerCoeff) (α : Region)
    (u₁ u₂ : H1Space) :
    Integrable
      (fun x => C.diff α x * (TauCeti.W1p.gradient u₁ x * TauCeti.W1p.gradient u₂ x)) mu01 := by
  refine Integrable.bdd_mul (c := C.diffMax)
    ((Lp.memLp _).integrable_mul (Lp.memLp _))
    (((C.diff_continuousOn α).aestronglyMeasurable_of_isCompact isCompact_Icc
      measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (C.diff_pos α x (Ioo_subset_Icc_self hx))]
  exact C.le_diffMax α (Ioo_subset_Icc_self hx)

private theorem integrable_regionWeight_mul_value (C : HeatExchangerCoeff) (α : Region)
    (u₁ u₂ : H1Space) :
    Integrable
      (fun x => C.regionWeight α x * (TauCeti.W1p.value u₁ x * TauCeti.W1p.value u₂ x)) mu01 := by
  refine Integrable.bdd_mul (c := 2 * C.exchangeMax)
    ((Lp.memLp _).integrable_mul (Lp.memLp _))
    ((C.regionWeight_continuousOn α).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (C.regionWeight_pos α hx)]
  exact C.regionWeight_le_two_mul_exchangeMax α hx

/-- Integrability of the weighted inner-product integrand for $u_1, u_2 \in H^1(0,1)$. -/
theorem integrable_weightedInner (C : HeatExchangerCoeff) (α : Region) (u₁ u₂ : H1Space) :
    Integrable
      (fun x => C.diff α x * (TauCeti.W1p.gradient u₁ x * TauCeti.W1p.gradient u₂ x) +
        C.regionWeight α x * (TauCeti.W1p.value u₁ x * TauCeti.W1p.value u₂ x)) mu01 :=
  (integrable_diff_mul_gradient C α u₁ u₂).add (integrable_regionWeight_mul_value C α u₁ u₂)

/-- Definitional unfolding lemma for `weightedInner`. -/
theorem weightedInner_def (C : HeatExchangerCoeff) (α : Region) (u₁ u₂ : H1Space) :
    weightedInner C α u₁ u₂ =
      ∫ x in Ioo (0 : ℝ) 1,
        C.diff α x * (TauCeti.W1p.gradient u₁ x * TauCeti.W1p.gradient u₂ x) +
          C.regionWeight α x * (TauCeti.W1p.value u₁ x * TauCeti.W1p.value u₂ x) := by
  dsimp only [weightedInner]

/-- Split `weightedInner` into its diffusion and reaction integrals. -/
theorem weightedInner_eq_add (C : HeatExchangerCoeff) (α : Region) (u₁ u₂ : H1Space) :
    weightedInner C α u₁ u₂ =
      (∫ x in Ioo (0 : ℝ) 1,
        C.diff α x * (TauCeti.W1p.gradient u₁ x * TauCeti.W1p.gradient u₂ x)) +
        ∫ x in Ioo (0 : ℝ) 1,
          C.regionWeight α x * (TauCeti.W1p.value u₁ x * TauCeti.W1p.value u₂ x) := by
  rw [weightedInner_def]
  exact integral_add (integrable_diff_mul_gradient C α u₁ u₂)
    (integrable_regionWeight_mul_value C α u₁ u₂)

private theorem h1_norm_sq_eq_integral (u : H1Space) :
    ‖u‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1,
      (TauCeti.W1p.value u x ^ 2 + TauCeti.W1p.gradient u x ^ 2) := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value u),
    ← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient u),
    ← integral_add (Lp.memLp (TauCeti.W1p.value u)).norm.integrable_sq
      (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private theorem h1_value_norm_sq_le_mid_integral_add_grad (u : H1Space) :
    ‖TauCeti.W1p.value u‖ ^ 2 ≤
      4 * (∫ y in Icc (1 / 4 : ℝ) (3 / 4), TauCeti.W1p.value u y ^ 2) +
        2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  have : IsFiniteMeasure mu01 := ⟨by simp⟩
  let w : C(Icc (0 : ℝ) 1, ℝ) := TauCeti.W1p.intervalRepresentativeL zero_lt_one u
  let g : L2Space := TauCeti.W1p.gradient u
  have hg_int1 : ∫ r in Ioo (0 : ℝ) 1, ‖g r‖ ≤ ‖g‖ := by
    have h1 := Lp.integral_norm_le_mul_norm g
    have hmu : (mu01 Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = 1 := by simp [mu01]
    simpa [mu01, hmu] using h1
  have hdiff_le : ∀ s t : Icc (0 : ℝ) 1, |w t - w s| ≤ ‖g‖ := by
    have hle_case : ∀ {s t : Icc (0 : ℝ) 1}, s.1 ≤ t.1 → |w t - w s| ≤ ‖g‖ := by
      intro s t hst
      have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u s t
      rw [← hftc, intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
      have hsub : Ioo s.1 t.1 ⊆ Ioo (0 : ℝ) 1 :=
        fun r hr => ⟨lt_of_le_of_lt s.2.1 hr.1, lt_of_lt_of_le hr.2 t.2.2⟩
      calc |∫ r in Ioo s.1 t.1, g r|
          ≤ ∫ r in Ioo s.1 t.1, ‖g r‖ := abs_integral_le_integral_abs
        _ ≤ ∫ r in Ioo (0 : ℝ) 1, ‖g r‖ :=
            setIntegral_mono_set ((Lp.memLp g).integrable one_le_two).norm
              (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ hsub)
        _ ≤ ‖g‖ := hg_int1
    intro s t
    rcases le_total s.1 t.1 with hst | hts
    · exact hle_case hst
    · rw [abs_sub_comm]
      exact hle_case hts
  have hpt_sq : ∀ s t : Icc (0 : ℝ) 1, w t ^ 2 ≤ 2 * w s ^ 2 + 2 * ‖g‖ ^ 2 := by
    intro s t
    have habs : |w t| ≤ |w s| + ‖g‖ := by
      calc |w t| = |(w t - w s) + w s| := by ring_nf
        _ ≤ |w t - w s| + |w s| := abs_add_le _ _
        _ ≤ ‖g‖ + |w s| := add_le_add_left (hdiff_le s t) _
        _ = |w s| + ‖g‖ := add_comm _ _
    have hsq1 : w t ^ 2 ≤ (|w s| + ‖g‖) ^ 2 := by
      rw [← sq_abs (w t)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq2 : (|w s| + ‖g‖) ^ 2 ≤ 2 * w s ^ 2 + 2 * ‖g‖ ^ 2 := by
      nlinarith [sq_nonneg (|w s| - ‖g‖), sq_abs (w s)]
    exact hsq1.trans hsq2
  let wExt : ℝ → ℝ := fun r => w (projIcc 0 1 zero_le_one r)
  have hwExt_cont : Continuous wExt := w.continuous.comp continuous_projIcc
  let mid : Set ℝ := Icc (1 / 4 : ℝ) (3 / 4)
  have hmid_sub_Ioo : mid ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmid_meas : (volume : Measure ℝ).real mid = 1 / 2 := by
    dsimp [mid]
    rw [Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hw_mid_eq : ∫ y in mid, wExt y ^ 2 = ∫ y in mid, TauCeti.W1p.value u y ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hmid_sub_Ioo
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u)] with y hy
    dsimp [wExt, w]
    rw [hy]
  have hwExt_le : ∀ x ∈ Icc (0 : ℝ) 1,
      wExt x ^ 2 ≤ 4 * (∫ y in mid, TauCeti.W1p.value u y ^ 2) + 2 * ‖g‖ ^ 2 := by
    intro x hx
    have hint_w2 : IntegrableOn (fun y => 2 * wExt y ^ 2) mid volume :=
      (by fun_prop : Continuous fun y => 2 * wExt y ^ 2).continuousOn.integrableOn_Icc
    have hint_g2 : IntegrableOn (fun _ : ℝ => 2 * ‖g‖ ^ 2) mid volume :=
      integrableOn_const measure_Icc_lt_top.ne
    have hmono : ∫ _ in mid, wExt x ^ 2 ≤ ∫ y in mid, (2 * wExt y ^ 2 + 2 * ‖g‖ ^ 2) := by
      refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        (hint_w2.add hint_g2) measurableSet_Icc fun y hy => ?_
      have hyIcc : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hmid_sub_Ioo hy)
      simpa [wExt, projIcc_of_mem zero_le_one hx, projIcc_of_mem zero_le_one hyIcc] using
        hpt_sq ⟨y, hyIcc⟩ ⟨x, hx⟩
    have hmul2 : ∫ y in mid, 2 * wExt y ^ 2 = 2 * ∫ y in mid, wExt y ^ 2 :=
      integral_const_mul 2 _
    rw [setIntegral_const, hmid_meas, smul_eq_mul, integral_add hint_w2 hint_g2,
      hmul2, setIntegral_const, hmid_meas, smul_eq_mul, hw_mid_eq] at hmono
    linarith
  have hv_sq : ‖TauCeti.W1p.value u‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, wExt x ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value u)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u] with x hx
    simp only [Real.norm_eq_abs, sq_abs]
    exact congrArg (· ^ 2) hx
  rw [hv_sq]
  have hint_wIoo : IntegrableOn (fun x => wExt x ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (by fun_prop : Continuous fun x => wExt x ^ 2).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hint_bound : ∫ x in Ioo (0 : ℝ) 1, wExt x ^ 2 ≤
      ∫ _ in Ioo (0 : ℝ) 1,
        (4 * (∫ y in mid, TauCeti.W1p.value u y ^ 2) + 2 * ‖g‖ ^ 2) :=
    setIntegral_mono_on hint_wIoo (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
      fun x hx => hwExt_le x (Ioo_subset_Icc_self hx)
  rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, smul_eq_mul] at hint_bound
  dsimp only [mid, g] at hint_bound
  linarith

/-- The weighted diagonal form dominates `C.vNormMin * ‖u‖_{H^1}^2`. -/
theorem lower_bound_weightedInner_self (C : HeatExchangerCoeff) (α : Region) (u : H1Space) :
    C.vNormMin * ‖u‖ ^ 2 ≤ weightedInner C α u u := by
  let c := C.vNormMin
  have hc_pos : 0 < c := C.vNormMin_pos
  have hcK : 4 * c ≤ C.exchangeMidMin := by
    have : c ≤ C.exchangeMidMin / 4 := min_le_left _ _
    linarith
  have hcE : 3 * c ≤ C.diffMin := by
    have : c ≤ C.diffMin / 3 := min_le_right _ _
    linarith
  have hv_mid := h1_value_norm_sq_le_mid_integral_add_grad u
  let mid : Set ℝ := Icc (1 / 4 : ℝ) (3 / 4)
  have hmid_sub : mid ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmid_nn : 0 ≤ ∫ y in mid, TauCeti.W1p.value u y ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hreact_int := integrable_regionWeight_mul_value C α u u
  have hreact_low : C.exchangeMidMin * (∫ y in mid, TauCeti.W1p.value u y ^ 2) ≤
      ∫ x in Ioo (0 : ℝ) 1,
        C.regionWeight α x * (TauCeti.W1p.value u x * TauCeti.W1p.value u x) := by
    have h1 : C.exchangeMidMin * (∫ y in mid, TauCeti.W1p.value u y ^ 2) ≤
        ∫ y in mid, C.regionWeight α y * (TauCeti.W1p.value u y * TauCeti.W1p.value u y) := by
      rw [← integral_const_mul]
      have hv_mid_int : IntegrableOn (fun y => TauCeti.W1p.value u y ^ 2) mid volume :=
        (Lp.memLp (TauCeti.W1p.value u)).integrable_sq.mono_measure
          (Measure.restrict_mono hmid_sub le_rfl)
      refine integral_mono_ae (hv_mid_int.const_mul C.exchangeMidMin)
        (hreact_int.mono_measure (Measure.restrict_mono hmid_sub le_rfl)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hw := C.exchangeMidMin_le_regionWeight α hy
      nlinarith [sq_nonneg (TauCeti.W1p.value u y)]
    have h2 : ∫ y in mid, C.regionWeight α y * (TauCeti.W1p.value u y * TauCeti.W1p.value u y) ≤
        ∫ x in Ioo (0 : ℝ) 1,
          C.regionWeight α x * (TauCeti.W1p.value u x * TauCeti.W1p.value u x) := by
      refine setIntegral_mono_set hreact_int ?_ (ae_of_all _ hmid_sub)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (C.regionWeight_pos α hx).le (mul_self_nonneg _)
    exact h1.trans h2
  have hdiff_int := integrable_diff_mul_gradient C α u u
  have hdiff_low : C.diffMin * ‖TauCeti.W1p.gradient u‖ ^ 2 ≤
      ∫ x in Ioo (0 : ℝ) 1,
        C.diff α x * (TauCeti.W1p.gradient u x * TauCeti.W1p.gradient u x) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient u), ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq.const_mul _)
      hdiff_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [Real.norm_eq_abs, sq_abs]
    have hE := C.diffMin_le α (Ioo_subset_Icc_self hx)
    nlinarith [sq_nonneg (TauCeti.W1p.gradient u x)]
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, weightedInner_eq_add]
  nlinarith [sq_nonneg ‖TauCeti.W1p.gradient u‖]

/-- The weighted diagonal form is bounded above by `max C.diffMax (2 * C.exchangeMax) * ‖u‖^2`. -/
theorem upper_bound_weightedInner_self (C : HeatExchangerCoeff) (α : Region) (u : H1Space) :
    weightedInner C α u u ≤ max C.diffMax (2 * C.exchangeMax) * ‖u‖ ^ 2 := by
  set M := max C.diffMax (2 * C.exchangeMax)
  rw [h1_norm_sq_eq_integral u, ← integral_const_mul, weightedInner]
  refine integral_mono_ae (integrable_weightedInner C α u u)
    (((Lp.memLp (TauCeti.W1p.value u)).integrable_sq.add
      (Lp.memLp (TauCeti.W1p.gradient u)).integrable_sq).const_mul M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hEM : C.diff α x ≤ M := (C.le_diffMax α hxc).trans (le_max_left _ _)
  have hKM : C.regionWeight α x ≤ M :=
    (C.regionWeight_le_two_mul_exchangeMax α hx).trans (le_max_right _ _)
  have hv2 : 0 ≤ TauCeti.W1p.value u x ^ 2 := sq_nonneg _
  have hg2 : 0 ≤ TauCeti.W1p.gradient u x ^ 2 := sq_nonneg _
  nlinarith [sq (TauCeti.W1p.value u x), sq (TauCeti.W1p.gradient u x)]

/-- The weighted Hilbert space $\mathcal{V}_\alpha$ for region $\alpha \in \mathcal{I}$, carrying
the inner product $\langle u_1, u_2 \rangle_{\mathcal{V}_\alpha}$ induced by `C`. -/
@[ext]
structure RegionSpace (C : HeatExchangerCoeff) (α : Region) where
  /-- Underlying element of the closed subspace $\mathcal{V}_\alpha \subseteq H^1(0,1)$. -/
  val : regionSubmodule α

namespace RegionSpace

variable {C : HeatExchangerCoeff} {α : Region}

instance instZero : Zero (RegionSpace C α) := ⟨⟨0⟩⟩
instance instAdd : Add (RegionSpace C α) := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance instNeg : Neg (RegionSpace C α) := ⟨fun u => ⟨-u.val⟩⟩
instance instSub : Sub (RegionSpace C α) := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance instSMulNat : SMul ℕ (RegionSpace C α) := ⟨fun n u => ⟨n • u.val⟩⟩
instance instSMulInt : SMul ℤ (RegionSpace C α) := ⟨fun n u => ⟨n • u.val⟩⟩
instance instSMulReal : SMul ℝ (RegionSpace C α) := ⟨fun c u => ⟨c • u.val⟩⟩

instance instAddCommGroup : AddCommGroup (RegionSpace C α) :=
  Function.Injective.addCommGroup RegionSpace.val (fun _ _ h => RegionSpace.ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModule : Module ℝ (RegionSpace C α) :=
  Function.Injective.module ℝ
    { toFun := RegionSpace.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => RegionSpace.ext h) (fun _ _ => rfl)

@[simp]
theorem val_add (u v : RegionSpace C α) : (u + v).val = u.val + v.val := rfl

@[simp]
theorem val_zero : (0 : RegionSpace C α).val = 0 := rfl

@[simp]
theorem val_smul (c : ℝ) (u : RegionSpace C α) : (c • u).val = c • u.val := rfl

/-- `InnerProductSpace.Core` defining the weighted inner product on `RegionSpace C α`. -/
@[instance_reducible]
def innerCore (C : HeatExchangerCoeff) (α : Region) :
    InnerProductSpace.Core ℝ (RegionSpace C α) where
  inner u v := weightedInner C α u.val.1 v.val.1
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial, weightedInner]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  re_inner_nonneg u := by
    have hlow := lower_bound_weightedInner_self C α u.val.1
    exact le_trans (mul_nonneg C.vNormMin_pos.le (sq_nonneg _)) hlow
  definite u hu := by
    have hlow := lower_bound_weightedInner_self C α u.val.1
    have hc : 0 < C.vNormMin := C.vNormMin_pos
    have hsq : ‖u.val.1‖ ^ 2 ≤ 0 := by nlinarith
    have h0 : ‖u.val.1‖ = 0 := by nlinarith [norm_nonneg u.val.1]
    ext1
    exact Subtype.ext (norm_eq_zero.mp h0)
  add_left u v w := by
    simp only [weightedInner, val_add, Submodule.coe_add]
    have h1 := integrable_weightedInner C α u.val.1 w.val.1
    have h2 := integrable_weightedInner C α v.val.1 w.val.1
    have hv : ⇑(TauCeti.W1p.value (u.val.1 + v.val.1)) =ᵐ[mu01]
        ⇑(TauCeti.W1p.value u.val.1) + ⇑(TauCeti.W1p.value v.val.1) :=
      TauCeti.W1p.value_add_ae u.val.1 v.val.1
    have hg : ⇑(TauCeti.W1p.gradient (u.val.1 + v.val.1)) =ᵐ[mu01]
        ⇑(TauCeti.W1p.gradient u.val.1) + ⇑(TauCeti.W1p.gradient v.val.1) := by
      have hlin : TauCeti.W1p.gradient (u.val.1 + v.val.1) =
          TauCeti.W1p.gradient u.val.1 + TauCeti.W1p.gradient v.val.1 := by
        rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
          ← TauCeti.W1p.gradientL_apply]
        exact map_add TauCeti.W1p.gradientL u.val.1 v.val.1
      rw [hlin]
      exact Lp.coeFn_add (TauCeti.W1p.gradient u.val.1) (TauCeti.W1p.gradient v.val.1)
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [hv, hg] with x hv' hg'
    rw [hv', hg']
    simp only [Pi.add_apply]
    ring
  smul_left u v c := by
    simp only [weightedInner, starRingEnd_apply, star_trivial, val_smul, Submodule.coe_smul]
    have hv : ⇑(TauCeti.W1p.value (c • u.val.1)) =ᵐ[mu01]
        c • ⇑(TauCeti.W1p.value u.val.1) :=
      TauCeti.W1p.value_smul_ae c u.val.1
    have hg : ⇑(TauCeti.W1p.gradient (c • u.val.1)) =ᵐ[mu01]
        c • ⇑(TauCeti.W1p.gradient u.val.1) := by
      have hlin : TauCeti.W1p.gradient (c • u.val.1) =
          c • TauCeti.W1p.gradient u.val.1 := by
        rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply]
        exact map_smul TauCeti.W1p.gradientL c u.val.1
      rw [hlin]
      exact Lp.coeFn_smul c (TauCeti.W1p.gradient u.val.1)
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hv, hg] with x hv' hg'
    rw [hv', hg']
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

instance instNormedAddCommGroup : NormedAddCommGroup (RegionSpace C α) :=
  (innerCore C α).toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℝ (RegionSpace C α) :=
  InnerProductSpace.ofCore (innerCore C α).toCore

@[simp]
theorem inner_def (u v : RegionSpace C α) :
    ⟪u, v⟫_ℝ = weightedInner C α u.val.1 v.val.1 := by
  change (innerCore C α).inner u v = _
  rfl

theorem norm_sq_eq (u : RegionSpace C α) :
    ‖u‖ ^ 2 = weightedInner C α u.val.1 u.val.1 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]

/-- Lower norm-equivalence bound `C.vNormMin * ‖u.val‖^2 ≤ ‖u‖^2`. -/
theorem lower_norm_sq (u : RegionSpace C α) :
    C.vNormMin * ‖u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq]
  exact lower_bound_weightedInner_self C α u.val.1

/-- Upper norm-equivalence bound `‖u‖^2 ≤ max C.diffMax (2 * C.exchangeMax) * ‖u.val‖^2`. -/
theorem upper_norm_sq (u : RegionSpace C α) :
    ‖u‖ ^ 2 ≤ max C.diffMax (2 * C.exchangeMax) * ‖u.val‖ ^ 2 := by
  rw [norm_sq_eq]
  exact upper_bound_weightedInner_self C α u.val.1

/-- Bounded linear map forgetting the weighted inner product on `RegionSpace C α`. -/
def toSubspaceL : RegionSpace C α →L[ℝ] regionSubmodule α :=
  LinearMap.mkContinuous
    { toFun := RegionSpace.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (Real.sqrt C.vNormMin⁻¹)
    (fun u => by
      let c := C.vNormMin
      have hc : 0 < c := C.vNormMin_pos
      have h1 := lower_norm_sq u
      have h2 : ‖u.val‖ ^ 2 ≤ c⁻¹ * ‖u‖ ^ 2 := by
        rw [inv_mul_eq_div, le_div_iff₀ hc]
        simpa [mul_comm] using h1
      calc ‖u.val‖ = Real.sqrt (‖u.val‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (c⁻¹ * ‖u‖ ^ 2) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt c⁻¹ * ‖u‖ := by
          rw [Real.sqrt_mul (inv_nonneg.2 hc.le), Real.sqrt_sq (norm_nonneg _)])

/-- Bounded linear inverse equipping `regionSubmodule α` with the weighted norm. -/
def ofSubspaceL : regionSubmodule α →L[ℝ] RegionSpace C α :=
  LinearMap.mkContinuous
    { toFun := RegionSpace.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (Real.sqrt (max C.diffMax (2 * C.exchangeMax)))
    (fun u => by
      let M := max C.diffMax (2 * C.exchangeMax)
      have hM : 0 ≤ M := le_trans
        (le_trans C.diffMin_pos.le (C.diffMin_le .f (left_mem_Icc.2 zero_le_one)))
        ((C.le_diffMax .f (left_mem_Icc.2 zero_le_one)).trans (le_max_left _ _))
      have h1 := upper_norm_sq (C := C) (α := α) ⟨u⟩
      calc ‖(⟨u⟩ : RegionSpace C α)‖ = Real.sqrt (‖(⟨u⟩ : RegionSpace C α)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (M * ‖u‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt M * ‖u‖ := by
          rw [Real.sqrt_mul hM, Real.sqrt_sq (norm_nonneg _)])

/-- Equivalence between the weighted Hilbert space `RegionSpace C α` and the closed subspace
`regionSubmodule α` of $H^1(0,1)$. -/
def toSubspaceEquiv : RegionSpace C α ≃L[ℝ] regionSubmodule α :=
  ContinuousLinearEquiv.equivOfInverse toSubspaceL ofSubspaceL
    (fun _ => by simp [toSubspaceL, ofSubspaceL])
    (fun _ => by simp [toSubspaceL, ofSubspaceL])

instance instCompleteSpace : CompleteSpace (RegionSpace C α) := by
  let ue : RegionSpace C α ≃ᵤ regionSubmodule α :=
    { toEquiv := (toSubspaceEquiv (C := C) (α := α)).toEquiv
      uniformContinuous_toFun :=
        (toSubspaceEquiv (C := C)
          (α := α)).toContinuousLinearMap.lipschitzWith.uniformContinuous
      uniformContinuous_invFun :=
        (toSubspaceEquiv (C := C)
          (α := α)).symm.toContinuousLinearMap.lipschitzWith.uniformContinuous }
  exact ue.completeSpace_iff.2 inferInstance

instance instSeparableSpace : SeparableSpace (RegionSpace C α) :=
  ((toSubspaceEquiv (C := C) (α := α)).symm.surjective.denseRange).separableSpace
    (toSubspaceEquiv (C := C) (α := α)).symm.continuous

/-- Canonical bounded linear inclusion $\iota_\alpha : \mathcal{V}_\alpha \to_L L^2(0,1)$. -/
def toL2 : RegionSpace C α →L[ℝ] L2Space :=
  (TauCeti.W1p.valueL.comp (regionSubmodule α).subtypeL).comp toSubspaceL

theorem toL2_apply (u : RegionSpace C α) :
    toL2 u = TauCeti.W1p.value u.val.1 := by
  simp only [toL2, toSubspaceL, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_subtypeL, Submodule.coe_subtype]
  exact TauCeti.W1p.valueL_apply u.val.1

theorem toL2_injective : Function.Injective (toL2 (C := C) (α := α)) := by
  intro u v huv
  rw [toL2_apply, toL2_apply] at huv
  ext1
  exact Subtype.ext (h1_value_injective huv)

theorem toL2_denseRange : DenseRange (toL2 (C := C) (α := α)) := by
  rw [denseRange_iff_closure_range]
  apply eq_top_iff.2
  intro f _
  have hdense := TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := omega01)
  have hf : f ∈ closure (Set.range (TauCeti.W1p0.valueL (mu := volume)
      (Omega := omega01) (p := 2))) := by
    rw [hdense.closure_range]
    trivial
  refine closure_mono ?_ hf
  rintro _ ⟨w, rfl⟩
  refine ⟨⟨⟨w.1, h10_le_regionSubmodule α w.2⟩⟩, ?_⟩
  rw [toL2_apply]
  exact (TauCeti.W1p0.valueL_apply w).symm

end RegionSpace

/-! ### Global product Hilbert space $\mathcal{V}$, dual $\mathcal{V}'$, and Gelfand embedding -/

/-- The global product Hilbert space
$\mathcal{V} = \prod_{\alpha \in \mathcal{I}} \mathcal{V}_\alpha$. -/
abbrev RegionProd (C : HeatExchangerCoeff) : Type :=
  PiLp 2 (fun α : Region => RegionSpace C α)

/-- The strong dual space $\mathcal{V}'$ of $\mathcal{V}$. -/
abbrev DualRegionProd (C : HeatExchangerCoeff) : Type :=
  StrongDual ℝ (RegionProd C)

/-- Canonical coordinate injection $e_\alpha : \mathcal{V}_\alpha \to_L \mathcal{V}$ placing an
element in the $\alpha$-th slot and zero elsewhere. -/
def singleV (C : HeatExchangerCoeff) (α : Region) : RegionSpace C α →L[ℝ] RegionProd C :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (Pi.single α u)
      map_add' := fun u v => by ext β; simp [Pi.single_add]
      map_smul' := fun c u => by ext β; simp [Pi.single_smul] }
    1
    (fun u => by
      classical
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
      have hsum : ∑ β : Region, ‖(WithLp.toLp 2 (Pi.single α u) : RegionProd C) β‖ ^ 2 =
          ‖u‖ ^ 2 := by
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβα
          simp [hβα]
        · intro hmem
          exact (hmem (Finset.mem_univ α)).elim
      exact hsum.le)

@[simp]
theorem singleV_apply_same (C : HeatExchangerCoeff) (α : Region) (u : RegionSpace C α) :
    singleV C α u α = u := by
  simp [singleV]

@[simp]
theorem singleV_apply_ne (C : HeatExchangerCoeff) {α β : Region} (h : β ≠ α)
    (u : RegionSpace C α) : singleV C α u β = 0 := by
  simp [singleV, h]

/-- Canonical bounded linear embedding $\iota : \mathcal{V} \to_L \mathbb{H}_2$ sending
$(u_\alpha)_{\alpha \in \mathcal{I}}$ to $(\iota_\alpha u_\alpha)_{\alpha \in \mathcal{I}}$. -/
def embedV (C : HeatExchangerCoeff) : RegionProd C →L[ℝ] H2Space :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (fun α => RegionSpace.toL2 (u α))
      map_add' := fun u v => by ext α; simp [map_add]
      map_smul' := fun c u => by ext α; simp [map_smul] }
    (⨆ α : Region, ‖RegionSpace.toL2 (C := C) (α := α)‖)
    (fun u => by
      let B := ⨆ α : Region, ‖RegionSpace.toL2 (C := C) (α := α)‖
      have hnn : 0 ≤ B := le_ciSup_of_le (Set.toFinite _).bddAbove .f (norm_nonneg _)
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnn (norm_nonneg _)),
        PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun α _ => ?_
      have hα : ‖RegionSpace.toL2 (u α)‖ ≤ B * ‖u α‖ :=
        ((RegionSpace.toL2 (C := C) (α := α)).le_opNorm (u α)).trans
          (mul_le_mul_of_nonneg_right
            (le_ciSup (f := fun β : Region => ‖RegionSpace.toL2 (C := C) (α := β)‖)
              (Set.toFinite _).bddAbove α) (norm_nonneg _))
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hα 2)

@[simp]
theorem embedV_apply (C : HeatExchangerCoeff) (u : RegionProd C) (α : Region) :
    embedV C u α = RegionSpace.toL2 (u α) := by
  simp [embedV]

/-- The embedding $\iota : \mathcal{V} \to_L \mathbb{H}_2$ is injective. -/
theorem embedV_injective (C : HeatExchangerCoeff) : Function.Injective (embedV C) := by
  intro u v huv
  have hof : WithLp.ofLp u = WithLp.ofLp v := by
    funext α
    have hα : embedV C u α = embedV C v α := congrFun (congrArg WithLp.ofLp huv) α
    simp only [embedV_apply] at hα
    exact RegionSpace.toL2_injective hα
  exact congrArg (WithLp.toLp 2) hof

/-- The embedding $\iota : \mathcal{V} \to_L \mathbb{H}_2$ has dense range. -/
theorem embedV_denseRange (C : HeatExchangerCoeff) : DenseRange (embedV C) := by
  rw [denseRange_iff_closure_range]
  apply eq_top_iff.2
  intro f _
  rw [@Metric.mem_closure_iff H2Space]
  intro ε hε
  have hε2 : 0 < ε / 4 := by positivity
  have hcomp : ∀ α : Region, ∃ uα : RegionSpace C α, dist (f α) (RegionSpace.toL2 uα) < ε / 4 := by
    intro α
    obtain ⟨_, ⟨uα, rfl⟩, huα⟩ := (Metric.mem_closure_iff (α := L2Space)).1
      (by rw [(RegionSpace.toL2_denseRange (C := C) (α := α)).closure_range]; trivial) (ε / 4) hε2
    exact ⟨uα, huα⟩
  choose u hu using hcomp
  refine ⟨embedV C (WithLp.toLp 2 u), ⟨WithLp.toLp 2 u, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ α : Region, ‖f α - RegionSpace.toL2 (u α)‖ ^ 2 < ∑ _ : Region, (ε / 4) ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun α _ => ?_
    exact sq_lt_sq₀ (norm_nonneg _) hε2.le |>.2 (by simpa [dist_eq_norm] using hu α)
  have heq : ∑ x : Region, ‖(f - embedV C (WithLp.toLp 2 u)) x‖ ^ 2 =
      ∑ x : Region, ‖f x - RegionSpace.toL2 (u x)‖ ^ 2 :=
    Finset.sum_congr rfl fun x _ => rfl
  simp only [Finset.sum_const, Finset.card_univ, Region.card_eq, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  rw [heq]
  nlinarith

/-! ### Counterexample to unbounded positive continuous exchange rates $K_j$ on $(0,1)$ -/

private theorem not_integrable_inv_mu01 : ¬ Integrable (fun x : ℝ => x⁻¹) mu01 := by
  intro hint
  let Ik : ℕ → Set ℝ := fun k => Ioc ((1 / 2 : ℝ) ^ (k + 2)) ((1 / 2 : ℝ) ^ (k + 1))
  have hpow_pos : ∀ m : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ m := fun m => pow_pos (by norm_num) m
  have hpow_anti : StrictAnti fun m : ℕ => (1 / 2 : ℝ) ^ m :=
    pow_right_strictAnti₀ (by norm_num) (by norm_num)
  have hsub : ∀ k : ℕ, Ik k ⊆ Ioo (0 : ℝ) 1 := by
    intro k x hx
    refine ⟨lt_of_lt_of_le (hpow_pos (k + 2)) hx.1.le, ?_⟩
    have h1 : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ 0 := hpow_anti (Nat.succ_pos k)
    simpa using lt_of_le_of_lt hx.2 h1
  have hdisj : Pairwise (Function.onFun Disjoint Ik) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    dsimp only [Function.onFun]
    rw [Set.disjoint_iff]
    rintro x ⟨hxi, hxj⟩
    have hle : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (i + 2) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
      · subst heq
        rfl
      · exact (hpow_anti (Nat.add_lt_add_right hlt' 1)).le
    linarith [hxi.1, hxj.2]
  have hlower : ∀ k : ℕ, (1 / 2 : ℝ) ≤ ∫ x in Ik k, x⁻¹ := by
    intro k
    have ha : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := hpow_pos (k + 2)
    have hab : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      (hpow_anti (Nat.lt_succ_self (k + 1))).le
    have hmono : ∫ _ in Ik k, ((1 / 2 : ℝ) ^ (k + 1))⁻¹ ≤ ∫ x in Ik k, x⁻¹ := by
      refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
        (hint.mono_measure (Measure.restrict_mono (hsub k) le_rfl)) measurableSet_Ioc
        fun x hx => inv_anti₀ (lt_trans ha hx.1) hx.2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul] at hmono
    have hval : ((1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ (k + 2)) *
        ((1 / 2 : ℝ) ^ (k + 1))⁻¹ = 1 / 2 := by
      have hne : (1 / 2 : ℝ) ^ (k + 1) ≠ 0 := (hpow_pos (k + 1)).ne'
      have hstep : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by ring
      rw [hstep]
      field_simp [hne]
      ring
    linarith
  let M := ∫ x in Ioo (0 : ℝ) 1, x⁻¹
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M + 1)
  have hsum_le : (N : ℝ) * (1 / 2) ≤ M := by
    calc (N : ℝ) * (1 / 2)
        = ∑ _ ∈ Finset.range N, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫ x in Ik k, x⁻¹ :=
          Finset.sum_le_sum fun k _ => hlower k
      _ = ∫ x in ⋃ k ∈ Finset.range N, Ik k, x⁻¹ :=
          (integral_biUnion_finset (Finset.range N) (fun _ _ => measurableSet_Ioc)
            (hdisj.set_pairwise _)
            (fun k _ => hint.mono_measure (Measure.restrict_mono (hsub k) le_rfl))).symm
      _ ≤ M := by
          refine setIntegral_mono_set hint ?_ ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            exact inv_nonneg.2 hx.1.le
          · exact Filter.Eventually.of_forall fun x hx => by
              rcases mem_iUnion₂.1 hx with ⟨k, _, hxk⟩
              exact hsub k hxk
  linarith

/-- Constant unit temperature profile $u \equiv 1$ in $\mathcal{V}_s = H^1(0,1)$. -/
def constOneSubmoduleS : regionSubmodule .s :=
  have : IsFiniteMeasure (volume.restrict (omega01 : Set ℝ)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  ⟨TauCeti.W1p.const 1, mem_regionSubmodule_s _⟩

/-- Counterexample showing why uniform boundedness of $K_1, \dots, K_6$ on $(0,1)$ is required:
the unbounded function $K(x) = x^{-1}$ is continuous and strictly positive on $(0,1)$, yet for the
constant profile $u \equiv 1 \in \mathcal{V}_s = H^1(0,1)$ (`constOneSubmoduleS`) the
$\mathcal{V}_s$ reaction-energy integrand $(K(x) + K(x)) u(x)^2$ fails to be integrable on $(0,1)$,
and for every positive inlet temperature $f_0 > 0$ and scalar source value $s \in \mathbb{R}$ the
shifted source profile $-f_0 K(x) + s$ fails to belong to $L^2(0,1)$. -/
theorem unbounded_exchange_inv_counterexample :
    let K : ℝ → ℝ := fun x => x⁻¹
    let u : regionSubmodule .s := constOneSubmoduleS
    ContinuousOn K (Ioo 0 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 < K x) ∧
    ¬ Integrable (fun x => (K x + K x) * (TauCeti.W1p.value u.1 x * TauCeti.W1p.value u.1 x))
        mu01 ∧
    (∀ (f₀ : ℝ), 0 < f₀ → ∀ s : ℝ, ¬ MemLp (fun x => -f₀ * K x + s) 2 mu01) := by
  have : IsFiniteMeasure mu01 := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (omega01 : Set ℝ)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  refine ⟨continuousOn_inv₀.mono fun x hx => hx.1.ne', fun x hx => inv_pos.2 hx.1, ?_, ?_⟩
  · intro hint
    have hv1 : (TauCeti.W1p.value constOneSubmoduleS.1 : ℝ → ℝ) =ᵐ[mu01] fun _ => (1 : ℝ) := by
      change (TauCeti.W1p.value (TauCeti.W1p.const 1) : ℝ → ℝ) =ᵐ[mu01] _
      rw [TauCeti.W1p.value_const]
      exact Lp.coeFn_const 2 (volume.restrict (omega01 : Set ℝ)) 1
    have h2 : Integrable (fun x : ℝ => (2 : ℝ) * x⁻¹) mu01 := by
      refine hint.congr ?_
      filter_upwards [hv1] with x hx
      rw [hx]
      ring
    exact not_integrable_inv_mu01 (by simpa using h2.const_mul (1 / 2 : ℝ))
  · intro f₀ hf₀ s hmem
    have hint1 : Integrable (fun x : ℝ => -f₀ * x⁻¹ + s) mu01 := hmem.integrable one_le_two
    have hint2 : Integrable (fun x : ℝ => -f₀ * x⁻¹) mu01 :=
      (hint1.sub (integrable_const s)).congr (ae_of_all _ fun x => by simp)
    have hint3 : Integrable (fun x : ℝ => x⁻¹) mu01 := by
      have h := hint2.const_mul (-f₀)⁻¹
      refine h.congr (ae_of_all _ fun x => ?_)
      have hne : -f₀ ≠ 0 := neg_ne_zero.2 hf₀.ne'
      dsimp only
      field_simp [hne]
    exact not_integrable_inv_mu01 hint3

end Papers.arxiv_2505_06623
