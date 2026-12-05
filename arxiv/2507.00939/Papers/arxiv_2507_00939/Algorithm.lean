module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang, Juan Peypouquet, "Convergence
   Rate Analysis for Monotone Accelerated Proximal Gradient Method", arXiv:2507.00939 (v3),
   https://arxiv.org/abs/2507.00939. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.Smoothness

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Monotone Accelerated Proximal Gradient Method: Standing Hypotheses and Basic Identities

Foundational definitions, structural properties of the standing composite objective, Nesterov
weight estimates, proximal-gradient descent inequality, and the inertial update identity for the
Monotone Accelerated Proximal-gradient Method (`M-APM`) of Wang and Peypouquet
(`arXiv:2507.00939v3`).

## Main declarations

* `Papers.arxiv_2507_00939.IsCompositeObjective`,
  `Papers.arxiv_2507_00939.isCompositeObjective_def`,
  `Papers.arxiv_2507_00939.isCompositeObjective_iff`,
  `Papers.arxiv_2507_00939.isCompositeObjective_zero_iff`:
  standing composite assumption (`μ`-strongly convex `L`-smooth `f : H → ℝ` with `0 ≤ μ ≤ L`,
  proper lower-semicontinuous convex `g : H → EReal`), together with lower semicontinuity and
  epigraph convexity of `erealCompositeObj f g`.
* `Papers.arxiv_2507_00939.half_lt_nesterovWeight_succ_sub`,
  `Papers.arxiv_2507_00939.nesterovWeight_succ_sub_lt_one`,
  `Papers.arxiv_2507_00939.nesterovWeight_le_add_one`,
  `Papers.arxiv_2507_00939.two_le_nesterovWeight_two`,
  `Papers.arxiv_2507_00939.two_le_nesterovWeight_succ`,
  `Papers.arxiv_2507_00939.one_lt_nesterovWeight_succ`:
  sharp increment and threshold bounds on `TauCeti.nesterovWeight`.
* `Papers.arxiv_2507_00939.compositeObj_sub_smul_gradMapping_le`: strongly convex
  proximal-gradient descent inequality in terms of the gradient mapping `TauCeti.gradMapping`.
* `Papers.arxiv_2507_00939.IsMAPMSeq`, `Papers.arxiv_2507_00939.isMAPMSeq_one_eq_mfista`,
  `Papers.arxiv_2507_00939.mapmStep`, `Papers.arxiv_2507_00939.mapmState`,
  `Papers.arxiv_2507_00939.mapmX`, `Papers.arxiv_2507_00939.mapmY`,
  `Papers.arxiv_2507_00939.mapmZ`, `Papers.arxiv_2507_00939.isMAPMSeq_mapm`:
  relational predicate, `γ = 1` M-FISTA specialization, canonical recursive construction for
  `M-APM`, domain preservation (`z_ne_top`, `y_succ_ne_top`), monotonicity of objective values, and
  the inertial iterate identity (`IsMAPMSeq.inertial_identity`).

## Source correspondence

* `main.tex` (`arXiv:2507.00939v3`):
  * Section 1:
    `Papers.arxiv_2507_00939.IsMAPMSeq`, `Papers.arxiv_2507_00939.isMAPMSeq_one_eq_mfista`,
    `Papers.arxiv_2507_00939.mapmState`, `Papers.arxiv_2507_00939.mapmX`,
    `Papers.arxiv_2507_00939.mapmY`, `Papers.arxiv_2507_00939.mapmZ`,
    `TauCeti.nesterovWeight`.
  * Section 2.1: `TauCeti.gradMapping`,
    `Papers.arxiv_2507_00939.compositeObj_sub_smul_gradMapping_le`,
    `Papers.arxiv_2507_00939.IsMAPMSeq.inertial_identity`,
    `Papers.arxiv_2507_00939.IsCompositeObjective`.

## References

* Z. Wang and J. Peypouquet, *Convergence Rate Analysis for Monotone Accelerated Proximal Gradient
  Method*, `arXiv:2507.00939v3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00939

open Filter Set Topology TauCeti
open scoped NNReal RealInnerProductSpace

/-! ### Standing composite objective hypothesis -/

section CompositeObjective

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Standing composite-optimization assumption: `f : H → ℝ` is `μ`-strongly convex on `Set.univ`
and `L`-smooth with gradient field `grad_f` (`0 ≤ μ ≤ L`), and `g : H → EReal` is proper,
lower-semicontinuous, and has convex real epigraph. -/
def IsCompositeObjective (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (L μ : ℝ) : Prop :=
  0 ≤ μ ∧ μ ≤ L ∧ StrongConvexOn univ μ f ∧ HasLipschitzGrad L f grad_f ∧
    IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}

/-- Defining formula for `Papers.arxiv_2507_00939.IsCompositeObjective`. -/
theorem isCompositeObjective_def (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (L μ : ℝ) :
    IsCompositeObjective f grad_f g L μ =
      (0 ≤ μ ∧ μ ≤ L ∧ StrongConvexOn univ μ f ∧ HasLipschitzGrad L f grad_f ∧
        IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) := by
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2507_00939.IsCompositeObjective`. -/
@[grind =]
theorem isCompositeObjective_iff {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ} :
    IsCompositeObjective f grad_f g L μ ↔
      0 ≤ μ ∧ μ ≤ L ∧ StrongConvexOn univ μ f ∧ HasLipschitzGrad L f grad_f ∧
        IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} :=
  Iff.rfl

namespace IsCompositeObjective

/-- Nonnegativity `0 ≤ μ` extracted from `IsCompositeObjective`. -/
theorem nonneg_mu {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ}
    (h : IsCompositeObjective f grad_f g L μ) : 0 ≤ μ := h.1

/-- Ordering `μ ≤ L` extracted from `IsCompositeObjective`. -/
theorem mu_le_L {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ}
    (h : IsCompositeObjective f grad_f g L μ) : μ ≤ L := h.2.1

/-- Nonnegativity `0 ≤ L` extracted from `IsCompositeObjective`. -/
theorem nonneg_L {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ}
    (h : IsCompositeObjective f grad_f g L μ) : 0 ≤ L := h.nonneg_mu.trans h.mu_le_L

/-- Strong convexity of `f` on `Set.univ` extracted from `IsCompositeObjective`. -/
theorem strongConvexOn {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ}
    (h : IsCompositeObjective f grad_f g L μ) : StrongConvexOn univ μ f := h.2.2.1

/-- Global convexity of `f` on `Set.univ` extracted from `IsCompositeObjective` (using `0 ≤ μ`). -/
theorem convexOn_f {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ}
    (h : IsCompositeObjective f grad_f g L μ) : ConvexOn ℝ univ f :=
  strongConvexOn_zero.1 (h.strongConvexOn.mono h.nonneg_mu)

/-- Coordinate-free `L`-smoothness of `(f, grad_f)` extracted from `IsCompositeObjective`. -/
theorem hasLipschitzGrad {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ}
    (h : IsCompositeObjective f grad_f g L μ) : HasLipschitzGrad L f grad_f := h.2.2.2.1

/-- Continuity of `f` extracted from `IsCompositeObjective`. -/
theorem continuous_f {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ}
    (h : IsCompositeObjective f grad_f g L μ) : Continuous f :=
  h.hasLipschitzGrad.continuous

/-- Properness of `g` extracted from `IsCompositeObjective`. -/
theorem isProper {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ}
    (h : IsCompositeObjective f grad_f g L μ) : IsProper g := h.2.2.2.2.1

/-- Lower semicontinuity of `g` extracted from `IsCompositeObjective`. -/
theorem lowerSemicontinuous {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ}
    (h : IsCompositeObjective f grad_f g L μ) : LowerSemicontinuous g := h.2.2.2.2.2.1

/-- Epigraph convexity of `g` extracted from `IsCompositeObjective`. -/
theorem convex_epigraph {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ}
    (h : IsCompositeObjective f grad_f g L μ) : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} :=
  h.2.2.2.2.2.2

/-- The extended-real composite objective `erealCompositeObj f g` is proper under
`IsCompositeObjective`. -/
theorem isProper_erealCompositeObj {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ : ℝ}
    (h : IsCompositeObjective f grad_f g L μ) : IsProper (erealCompositeObj f g) :=
  isProper_iff.2 ⟨erealCompositeObj_ne_bot h.isProper.ne_bot,
    h.isProper.exists_ne_top.elim fun x₀ hx₀ ↦ ⟨x₀, by rwa [ne_eq, erealCompositeObj_eq_top_iff]⟩⟩

/-- Under `IsCompositeObjective`, the extended-real composite objective `erealCompositeObj f g`
is lower semicontinuous on `H`. -/
theorem lowerSemicontinuous_erealCompositeObj {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ : ℝ} (h : IsCompositeObjective f grad_f g L μ) :
    LowerSemicontinuous (erealCompositeObj f g) := by
  intro x r hr
  rcases eq_or_ne r ⊥ with rfl | hr_bot
  · exact Eventually.of_forall fun y ↦
      bot_lt_iff_ne_bot.2 (erealCompositeObj_ne_bot h.isProper.ne_bot y)
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · exact absurd hr not_top_lt
  set a : ℝ := r.toReal
  rw [← EReal.coe_toReal hr_top hr_bot] at hr ⊢
  have hstep (c : ℝ) (hc : c < f x) (hgc : ((a - c : ℝ) : EReal) < g x) :
      ∀ᶠ y in 𝓝 x, (a : EReal) < erealCompositeObj f g y := by
    filter_upwards [(h.continuous_f.continuousAt.eventually (Ioi_mem_nhds hc)),
      h.lowerSemicontinuous x _ hgc] with y hyf hyg
    rcases eq_or_ne (g y) ⊤ with hyt | hyt
    · rw [erealCompositeObj_def, hyt, EReal.coe_add_top]
      exact EReal.coe_lt_top a
    · rw [erealCompositeObj_def, show (a : EReal) = (c : EReal) + ((a - c : ℝ) : EReal) by
        rw [← EReal.coe_add]; congr 1; ring]
      exact EReal.add_lt_add_of_lt_of_le (EReal.coe_lt_coe_iff.2 hyf) hyg.le
        (EReal.coe_ne_bot _) hyt
  rcases eq_or_ne (g x) ⊤ with hxtop | hxtop
  · exact hstep (f x - 1) (by linarith) (hxtop ▸ EReal.coe_lt_top _)
  · set b := (g x).toReal
    have hxb : (b : EReal) = g x := EReal.coe_toReal hxtop (h.isProper.ne_bot x)
    rw [erealCompositeObj_def, ← hxb, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hr
    exact hstep (f x - (f x + b - a) / 2) (by linarith)
      (by rw [← hxb, EReal.coe_lt_coe_iff]; linarith)

/-- Under `IsCompositeObjective`, the extended-real composite objective `erealCompositeObj f g`
has convex real epigraph. -/
theorem convex_epigraph_erealCompositeObj {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ : ℝ} (h : IsCompositeObjective f grad_f g L μ) :
    Convex ℝ {p : H × ℝ | erealCompositeObj f g p.1 ≤ p.2} := by
  classical
  rw [show erealCompositeObj f g =
      fun x ↦ if x ∈ {z | g z ≠ ⊤} then (compositeObj f g x : EReal) else ⊤ by
    ext x
    by_cases hx : g x ≠ ⊤
    · simp [hx, erealCompositeObj_eq_coe_compositeObj (h.isProper.ne_bot x) hx]
    · simp [not_not.1 hx, erealCompositeObj_def]]
  exact convexOn_iff_convex_epigraph_ite.1
    (convexOn_compositeObj h.convexOn_f h.convex_epigraph h.isProper.ne_bot)

end IsCompositeObjective

/-- For `μ = 0`, `IsCompositeObjective f grad_f g L 0` reduces to convexity and `L`-smoothness
of `f` together with properness, lower semicontinuity, and convexity of `g`. -/
theorem isCompositeObjective_zero_iff {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L : ℝ} :
    IsCompositeObjective f grad_f g L 0 ↔
      0 ≤ L ∧ ConvexOn ℝ univ f ∧ HasLipschitzGrad L f grad_f ∧
        IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} := by
  simp [IsCompositeObjective, strongConvexOn_zero]

end CompositeObjective

section MinimizerBasics

/-- Any global minimizer `xStar` of `erealCompositeObj f g` with proper `g` lies in `dom(g)`. -/
theorem ne_top_of_isMinOn_erealCompositeObj {H : Type*} {f : H → ℝ} {g : H → EReal}
    (hg : IsProper g) {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    g xStar ≠ ⊤ := by
  intro htop
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top
  have hle : erealCompositeObj f g xStar ≤ erealCompositeObj f g x₀ := hmin (mem_univ x₀)
  rw [erealCompositeObj_eq_top_iff.2 htop, top_le_iff, erealCompositeObj_eq_top_iff] at hle
  exact hx₀ hle

/-- If `xStar` globally minimizes `erealCompositeObj f g` for proper `g`, then
`compositeObj f g xStar ≤ compositeObj f g y` for every `y ∈ dom(g)`. -/
theorem compositeObj_le_of_isMinOn_erealCompositeObj {H : Type*} {f : H → ℝ} {g : H → EReal}
    (hg : IsProper g) {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar)
    {y : H} (hy : g y ≠ ⊤) :
    compositeObj f g xStar ≤ compositeObj f g y := by
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hle : erealCompositeObj f g xStar ≤ erealCompositeObj f g y := hmin (mem_univ y)
  simpa only [erealCompositeObj_eq_coe_compositeObj (hg.ne_bot xStar) hxStar,
    erealCompositeObj_eq_coe_compositeObj (hg.ne_bot y) hy, EReal.coe_le_coe_iff] using hle

end MinimizerBasics

/-! ### Auxiliary bounds on Nesterov momentum weights -/

section NesterovWeights

/-- Consecutive increments of `nesterovWeight` exceed `1 / 2` for every `k : ℕ`. -/
theorem half_lt_nesterovWeight_succ_sub (k : ℕ) :
    (1 / 2 : ℝ) < nesterovWeight (k + 1) - nesterovWeight k := by
  have htk : 0 < nesterovWeight k := nesterovWeight_pos k
  have htk1 : 0 < nesterovWeight (k + 1) := nesterovWeight_pos (k + 1)
  have hlt : nesterovWeight k < nesterovWeight (k + 1) := nesterovWeight_strictMono k.lt_succ_self
  have hsq : (nesterovWeight (k + 1) - nesterovWeight k) *
      (nesterovWeight (k + 1) + nesterovWeight k) = nesterovWeight (k + 1) := by
    have h := nesterovWeight_sq_sub k
    linarith [show (nesterovWeight (k + 1) - nesterovWeight k) *
      (nesterovWeight (k + 1) + nesterovWeight k) =
      nesterovWeight (k + 1) ^ 2 - nesterovWeight k ^ 2 by ring]
  have hsum_pos : 0 < nesterovWeight (k + 1) + nesterovWeight k := by linarith
  have h2 : nesterovWeight (k + 1) + nesterovWeight k < 2 * nesterovWeight (k + 1) := by linarith
  nlinarith

/-- Consecutive increments of `nesterovWeight` are strictly less than `1` for every `k : ℕ`. -/
theorem nesterovWeight_succ_sub_lt_one (k : ℕ) :
    nesterovWeight (k + 1) - nesterovWeight k < 1 := by
  rw [nesterovWeight_succ]
  have htk : 0 < nesterovWeight k := nesterovWeight_pos k
  have hrad : 1 + 4 * nesterovWeight k ^ 2 < (1 + 2 * nesterovWeight k) ^ 2 := by
    nlinarith
  have hsqrt : Real.sqrt (1 + 4 * nesterovWeight k ^ 2) < 1 + 2 * nesterovWeight k :=
    (Real.sqrt_lt' (by linarith)).2 hrad
  linarith

/-- Linear upper bound `nesterovWeight k ≤ k + 1` for every `k : ℕ`. -/
theorem nesterovWeight_le_add_one (k : ℕ) : nesterovWeight k ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep := nesterovWeight_succ_sub_lt_one m
    push_cast
    linarith

/-- At index `2`, `2 ≤ nesterovWeight 2`. -/
theorem two_le_nesterovWeight_two : (2 : ℝ) ≤ nesterovWeight 2 := by
  simpa using half_add_two_le_nesterovWeight 2

/-- For every `k ≥ 1`, `2 ≤ nesterovWeight (k + 1)`. -/
theorem two_le_nesterovWeight_succ {k : ℕ} (hk : 1 ≤ k) : (2 : ℝ) ≤ nesterovWeight (k + 1) :=
  two_le_nesterovWeight_two.trans (nesterovWeight_strictMono.monotone (Nat.succ_le_succ hk))

/-- For every `k : ℕ`, `1 < nesterovWeight (k + 1)`. -/
theorem one_lt_nesterovWeight_succ (k : ℕ) : (1 : ℝ) < nesterovWeight (k + 1) :=
  nesterovWeight_zero ▸ nesterovWeight_strictMono (Nat.succ_pos k)

end NesterovWeights

/-! ### Proximal-gradient descent inequality -/

section ProxBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Strongly convex proximal-gradient descent inequality**: under `IsCompositeObjective`,
for any `s > 0`, `x : H`, and `y ∈ dom(g)`,
`F (x - s • G_s x) ≤ F y + ⟪G_s x, x - y⟫ - s * (2 - s * L) / 2 * ‖G_s x‖ ^ 2 -`
`μ / 2 * ‖x - y‖ ^ 2`. -/
theorem compositeObj_sub_smul_gradMapping_le {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s : ℝ} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (x : H) {y : H} (hy : g y ≠ ⊤) :
    compositeObj f g (x - s • gradMapping grad_f g (Real.toNNReal s) x) ≤
      compositeObj f g y + ⟪gradMapping grad_f g (Real.toNNReal s) x, x - y⟫ -
        s * (2 - s * L) / 2 * ‖gradMapping grad_f g (Real.toNNReal s) x‖ ^ 2 -
        μ / 2 * ‖x - y‖ ^ 2 := by
  set γ : ℝ≥0 := Real.toNNReal s
  have hγ : 0 < γ := Real.toNNReal_pos.2 hs
  have hγ_coe : (γ : ℝ) = s := Real.coe_toNNReal s hs.le
  set Gx : H := gradMapping grad_f g γ x
  set xPlus : H := proxGradStep grad_f g γ x
  have hxPlus : xPlus = x - s • Gx := by
    rw [← hγ_coe]
    exact proxGradStep_eq_sub_smul_gradMapping grad_f g hγ x
  have h3 := compositeObj_proxGradStep_sub_le hF.isProper hF.lowerSemicontinuous hF.convex_epigraph
    hγ (fun u v ↦ hF.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq u v)
    (fun u z ↦ hF.strongConvexOn.add_inner_add_half_le_of_hasFDerivAt
      (hF.hasLipschitzGrad.hasFDerivAt u) z) x hy
  change compositeObj f g xPlus - compositeObj f g y ≤
    (1 / (2 * (γ : ℝ))) * ((1 - (γ : ℝ) * μ) * ‖x - y‖ ^ 2 - ‖xPlus - y‖ ^ 2 -
      (1 - (γ : ℝ) * L) * ‖xPlus - x‖ ^ 2) at h3
  rw [hxPlus, hγ_coe] at h3
  have hxPlus_y : ‖(x - s • Gx) - y‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * s * ⟪Gx, x - y⟫ + s ^ 2 * ‖Gx‖ ^ 2 := by
    rw [show (x - s • Gx) - y = (x - y) - s • Gx by abel, norm_sub_sq_real,
      norm_smul, Real.norm_of_nonneg hs.le, real_inner_smul_right,
      real_inner_comm (x - y) Gx, mul_pow]
    ring
  have hxPlus_x : ‖(x - s • Gx) - x‖ ^ 2 = s ^ 2 * ‖Gx‖ ^ 2 := by
    rw [show (x - s • Gx) - x = -(s • Gx) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hs.le, mul_pow]
  rw [hxPlus_y, hxPlus_x] at h3
  have hrhs : (1 / (2 * s)) * ((1 - s * μ) * ‖x - y‖ ^ 2 -
      (‖x - y‖ ^ 2 - 2 * s * ⟪Gx, x - y⟫ + s ^ 2 * ‖Gx‖ ^ 2) -
      (1 - s * L) * (s ^ 2 * ‖Gx‖ ^ 2)) =
      ⟪Gx, x - y⟫ - s * (2 - s * L) / 2 * ‖Gx‖ ^ 2 - μ / 2 * ‖x - y‖ ^ 2 := by
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp
    ring
  rw [hrhs] at h3
  linarith

/-- Formulation of `compositeObj_sub_smul_gradMapping_le` directly for `proxGradStep`. -/
theorem compositeObj_proxGradStep_le_of_isCompositeObjective {f : H → ℝ} {grad_f : H → H}
    {g : H → EReal} {L μ s : ℝ} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (x : H) {y : H} (hy : g y ≠ ⊤) :
    compositeObj f g (proxGradStep grad_f g (Real.toNNReal s) x) ≤
      compositeObj f g y + ⟪gradMapping grad_f g (Real.toNNReal s) x, x - y⟫ -
        s * (2 - s * L) / 2 * ‖gradMapping grad_f g (Real.toNNReal s) x‖ ^ 2 -
        μ / 2 * ‖x - y‖ ^ 2 := by
  have hγ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hx := proxGradStep_eq_sub_smul_gradMapping grad_f g hγ x
  rw [Real.coe_toNNReal s hs.le] at hx
  rw [hx]
  exact compositeObj_sub_smul_gradMapping_le hF hs x hy

end ProxBound

/-! ### Monotone Accelerated Proximal-gradient Method (`M-APM`) -/

section MAPM

section Defs

variable {H : Type*}

/-- Monotone acceptance selection `argmin {F(zk), F(yk)}` in `EReal` (prefers `zk` on ties or
when `yk ∉ dom(g)`). -/
def mapmNextY (f : H → ℝ) (g : H → EReal) (zk yk : H) : H := by
  classical
  exact if erealCompositeObj f g zk ≤ erealCompositeObj f g yk then zk else yk

/-- Defining formula for `Papers.arxiv_2507_00939.mapmNextY`. -/
theorem mapmNextY_def (f : H → ℝ) (g : H → EReal) (zk yk : H) :
    mapmNextY f g zk yk =
      (by classical exact
        if erealCompositeObj f g zk ≤ erealCompositeObj f g yk then zk else yk) := by
  rfl

/-- `erealCompositeObj f g (mapmNextY f g zk yk) ≤ erealCompositeObj f g zk`. -/
theorem erealCompositeObj_mapmNextY_le_left (f : H → ℝ) (g : H → EReal) (zk yk : H) :
    erealCompositeObj f g (mapmNextY f g zk yk) ≤ erealCompositeObj f g zk := by
  classical
  rw [mapmNextY_def]
  split_ifs with hle
  · exact le_rfl
  · exact (not_le.1 hle).le

/-- `erealCompositeObj f g (mapmNextY f g zk yk) ≤ erealCompositeObj f g yk`. -/
theorem erealCompositeObj_mapmNextY_le_right (f : H → ℝ) (g : H → EReal) (zk yk : H) :
    erealCompositeObj f g (mapmNextY f g zk yk) ≤ erealCompositeObj f g yk := by
  classical
  rw [mapmNextY_def]
  split_ifs with hle
  · exact hle
  · exact le_rfl

/-- `mapmNextY f g zk yk` equals either `zk` or `yk`. -/
theorem mapmNextY_eq_or (f : H → ℝ) (g : H → EReal) (zk yk : H) :
    mapmNextY f g zk yk = zk ∨ mapmNextY f g zk yk = yk := by
  classical
  rw [mapmNextY_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end Defs

section NormedDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Trajectory predicate for the Monotone Accelerated Proximal-gradient Method (`M-APM`) with
stepsize `s` and correction parameter `γ`: for every `k : ℕ`,
`z k = prox_{s g}(x k - s • grad_f (x k))`,
`y (k + 1) = mapmNextY f g (z k) (y k)`, and
`x (k + 1) = y (k + 1) + ((t k - 1) / t (k + 1)) • (y (k + 1) - y k) +`
`(t k / t (k + 1)) • (z k - y (k + 1)) + (t k * (γ - 1) / t (k + 1)) • (z k - x k)`. -/
def IsMAPMSeq (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ)
    (x y z : ℕ → H) : Prop :=
  ∀ k : ℕ,
    z k = proxGradStep grad_f g (Real.toNNReal s) (x k) ∧
    y (k + 1) = mapmNextY f g (z k) (y k) ∧
    x (k + 1) = y (k + 1) +
      ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) +
      (nesterovWeight k / nesterovWeight (k + 1)) • (z k - y (k + 1)) +
      (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (z k - x k)

/-- Defining formula for `Papers.arxiv_2507_00939.IsMAPMSeq`. -/
theorem isMAPMSeq_def (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ)
    (x y z : ℕ → H) :
    IsMAPMSeq f grad_f g s γ x y z =
      (∀ k : ℕ,
        z k = proxGradStep grad_f g (Real.toNNReal s) (x k) ∧
        y (k + 1) = mapmNextY f g (z k) (y k) ∧
        x (k + 1) = y (k + 1) +
          ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) +
          (nesterovWeight k / nesterovWeight (k + 1)) • (z k - y (k + 1)) +
          (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (z k - x k)) := by
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2507_00939.IsMAPMSeq`. -/
@[grind =]
theorem isMAPMSeq_iff {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s γ : ℝ}
    {x y z : ℕ → H} :
    IsMAPMSeq f grad_f g s γ x y z ↔
      ∀ k : ℕ,
        z k = proxGradStep grad_f g (Real.toNNReal s) (x k) ∧
        y (k + 1) = mapmNextY f g (z k) (y k) ∧
        x (k + 1) = y (k + 1) +
          ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) +
          (nesterovWeight k / nesterovWeight (k + 1)) • (z k - y (k + 1)) +
          (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (z k - x k) :=
  Iff.rfl

/-- Specialization of `IsMAPMSeq` at `γ = 1`, where the correction term vanishes and the
scheme reduces to Monotone FISTA (`M-FISTA`). -/
theorem isMAPMSeq_one_eq_mfista {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s : ℝ}
    {x y z : ℕ → H} :
    IsMAPMSeq f grad_f g s 1 x y z ↔
      ∀ k : ℕ,
        z k = proxGradStep grad_f g (Real.toNNReal s) (x k) ∧
        y (k + 1) = mapmNextY f g (z k) (y k) ∧
        x (k + 1) = y (k + 1) +
          ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) +
          (nesterovWeight k / nesterovWeight (k + 1)) • (z k - y (k + 1)) := by
  simp only [isMAPMSeq_iff, sub_self, mul_zero, zero_div, zero_smul, add_zero]

/-- Single step of the canonical `M-APM` state transition `(x_k, y_k) ↦ (x_{k+1}, y_{k+1})`. -/
def mapmStep (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (k : ℕ) (p : H × H) :
    H × H :=
  let zk := proxGradStep grad_f g (Real.toNNReal s) p.1
  let yNext := mapmNextY f g zk p.2
  let xNext := yNext +
    ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (yNext - p.2) +
    (nesterovWeight k / nesterovWeight (k + 1)) • (zk - yNext) +
    (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (zk - p.1)
  (xNext, yNext)

/-- Defining formula for `Papers.arxiv_2507_00939.mapmStep`. -/
theorem mapmStep_def (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (k : ℕ)
    (p : H × H) :
    mapmStep f grad_f g s γ k p =
      (let zk := proxGradStep grad_f g (Real.toNNReal s) p.1
       let yNext := mapmNextY f g zk p.2
       let xNext := yNext +
         ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (yNext - p.2) +
         (nesterovWeight k / nesterovWeight (k + 1)) • (zk - yNext) +
         (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (zk - p.1)
       (xNext, yNext)) := by
  rfl

/-- Canonical coupled state recursion `(x_k, y_k)` for `M-APM` starting from `(x₀, y₀)`. -/
def mapmState (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) :
    ℕ → H × H
  | 0 => (x₀, y₀)
  | k + 1 => mapmStep f grad_f g s γ k (mapmState f grad_f g s γ x₀ y₀ k)

/-- Initial `M-APM` state `mapmState ... 0 = (x₀, y₀)`. -/
@[simp, grind =]
theorem mapmState_zero (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) :
    mapmState f grad_f g s γ x₀ y₀ 0 = (x₀, y₀) := by
  rfl

/-- Successor `M-APM` state `mapmState ... (k + 1) = mapmStep ... k (mapmState ... k)`. -/
@[simp, grind =]
theorem mapmState_succ (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H)
    (k : ℕ) :
    mapmState f grad_f g s γ x₀ y₀ (k + 1) =
      mapmStep f grad_f g s γ k (mapmState f grad_f g s γ x₀ y₀ k) := by
  rfl

/-- Recursive characterization of `Papers.arxiv_2507_00939.mapmState`. -/
theorem mapmState_def (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H)
    (k : ℕ) :
    mapmState f grad_f g s γ x₀ y₀ k =
      Nat.casesOn k (x₀, y₀) fun m ↦
        mapmStep f grad_f g s γ m (mapmState f grad_f g s γ x₀ y₀ m) := by
  cases k <;> rfl

/-- Primal sequence `x_k` of the canonical `M-APM` trajectory from `(x₀, y₀)`. -/
def mapmX (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) (k : ℕ) : H :=
  (mapmState f grad_f g s γ x₀ y₀ k).1

/-- Defining formula for `Papers.arxiv_2507_00939.mapmX`. -/
theorem mapmX_def (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H)
    (k : ℕ) :
    mapmX f grad_f g s γ x₀ y₀ k = (mapmState f grad_f g s γ x₀ y₀ k).1 := by
  rfl

/-- Monotone anchor sequence `y_k` of the canonical `M-APM` trajectory from `(x₀, y₀)`. -/
def mapmY (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) (k : ℕ) : H :=
  (mapmState f grad_f g s γ x₀ y₀ k).2

/-- Defining formula for `Papers.arxiv_2507_00939.mapmY`. -/
theorem mapmY_def (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H)
    (k : ℕ) :
    mapmY f grad_f g s γ x₀ y₀ k = (mapmState f grad_f g s γ x₀ y₀ k).2 := by
  rfl

/-- Proximal-gradient sequence `z_k` of the canonical `M-APM` trajectory from `(x₀, y₀)`. -/
def mapmZ (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) (k : ℕ) : H :=
  proxGradStep grad_f g (Real.toNNReal s) (mapmX f grad_f g s γ x₀ y₀ k)

/-- Defining formula for `Papers.arxiv_2507_00939.mapmZ`. -/
theorem mapmZ_def (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H)
    (k : ℕ) :
    mapmZ f grad_f g s γ x₀ y₀ k =
      proxGradStep grad_f g (Real.toNNReal s) (mapmX f grad_f g s γ x₀ y₀ k) := by
  rfl

/-- Initial primal iterate `mapmX ... 0 = x₀`. -/
@[simp, grind =]
theorem mapmX_zero (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) :
    mapmX f grad_f g s γ x₀ y₀ 0 = x₀ := by
  rfl

/-- Initial monotone iterate `mapmY ... 0 = y₀`. -/
@[simp, grind =]
theorem mapmY_zero (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) :
    mapmY f grad_f g s γ x₀ y₀ 0 = y₀ := by
  rfl

/-- Successor `mapmY ... (k + 1)`. -/
@[simp, grind =]
theorem mapmY_succ (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H)
    (k : ℕ) :
    mapmY f grad_f g s γ x₀ y₀ (k + 1) =
      mapmNextY f g (mapmZ f grad_f g s γ x₀ y₀ k) (mapmY f grad_f g s γ x₀ y₀ k) := by
  rfl

/-- Successor `mapmX ... (k + 1)`. -/
@[simp, grind =]
theorem mapmX_succ (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H)
    (k : ℕ) :
    mapmX f grad_f g s γ x₀ y₀ (k + 1) = mapmY f grad_f g s γ x₀ y₀ (k + 1) +
      ((nesterovWeight k - 1) / nesterovWeight (k + 1)) •
        (mapmY f grad_f g s γ x₀ y₀ (k + 1) - mapmY f grad_f g s γ x₀ y₀ k) +
      (nesterovWeight k / nesterovWeight (k + 1)) •
        (mapmZ f grad_f g s γ x₀ y₀ k - mapmY f grad_f g s γ x₀ y₀ (k + 1)) +
      (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) •
        (mapmZ f grad_f g s γ x₀ y₀ k - mapmX f grad_f g s γ x₀ y₀ k) := by
  rfl

/-- The canonical `(mapmX, mapmY, mapmZ)` triple satisfies `IsMAPMSeq`. -/
theorem isMAPMSeq_mapm (f : H → ℝ) (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) :
    IsMAPMSeq f grad_f g s γ (mapmX f grad_f g s γ x₀ y₀) (mapmY f grad_f g s γ x₀ y₀)
      (mapmZ f grad_f g s γ x₀ y₀) :=
  fun _ ↦ ⟨rfl, rfl, rfl⟩

namespace IsMAPMSeq

/-- Proximal-gradient update formula for `z k`. -/
theorem z_eq {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s γ : ℝ} {x y z : ℕ → H}
    (h : IsMAPMSeq f grad_f g s γ x y z) (k : ℕ) :
    z k = proxGradStep grad_f g (Real.toNNReal s) (x k) :=
  (h k).1

/-- Monotone acceptance update formula for `y (k + 1)`. -/
theorem y_succ_eq {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s γ : ℝ} {x y z : ℕ → H}
    (h : IsMAPMSeq f grad_f g s γ x y z) (k : ℕ) :
    y (k + 1) = mapmNextY f g (z k) (y k) :=
  (h k).2.1

/-- Inertial extrapolation update formula for `x (k + 1)`. -/
theorem x_succ_eq {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s γ : ℝ} {x y z : ℕ → H}
    (h : IsMAPMSeq f grad_f g s γ x y z) (k : ℕ) :
    x (k + 1) = y (k + 1) +
      ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) +
      (nesterovWeight k / nesterovWeight (k + 1)) • (z k - y (k + 1)) +
      (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (z k - x k) :=
  (h k).2.2

/-- Relation `z k = x k - s • gradMapping grad_f g (Real.toNNReal s) (x k)` for `s > 0`. -/
theorem z_eq_sub_smul_gradMapping {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s γ : ℝ}
    {x y z : ℕ → H} (h : IsMAPMSeq f grad_f g s γ x y z) (hs : 0 < s) (k : ℕ) :
    z k = x k - s • gradMapping grad_f g (Real.toNNReal s) (x k) := by
  rw [h.z_eq k, proxGradStep_eq_sub_smul_gradMapping grad_f g (Real.toNNReal_pos.2 hs) (x k),
    Real.coe_toNNReal s hs.le]

/-- Extended-real monotone acceptance inequality `erealCompositeObj f g (y (k + 1)) ≤
erealCompositeObj f g (z k)`. -/
theorem erealCompositeObj_y_succ_le_z {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s γ : ℝ}
    {x y z : ℕ → H} (h : IsMAPMSeq f grad_f g s γ x y z) (k : ℕ) :
    erealCompositeObj f g (y (k + 1)) ≤ erealCompositeObj f g (z k) := by
  rw [h.y_succ_eq k]
  exact erealCompositeObj_mapmNextY_le_left f g (z k) (y k)

/-- Extended-real monotone descent inequality `erealCompositeObj f g (y (k + 1)) ≤
erealCompositeObj f g (y k)`. -/
theorem erealCompositeObj_y_succ_le_y {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s γ : ℝ}
    {x y z : ℕ → H} (h : IsMAPMSeq f grad_f g s γ x y z) (k : ℕ) :
    erealCompositeObj f g (y (k + 1)) ≤ erealCompositeObj f g (y k) := by
  rw [h.y_succ_eq k]
  exact erealCompositeObj_mapmNextY_le_right f g (z k) (y k)

/-- **Inertial iterate identity**:
`(t_{k+1} - 1) • (x_{k+1} - y_{k+1}) - (t_k - 1) • (x_k - y_k) + (x_{k+1} - x_k) =
  -(γ * s * t_k) • G_s(x_k)`. -/
theorem inertial_identity {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s γ : ℝ}
    {x y z : ℕ → H} (h : IsMAPMSeq f grad_f g s γ x y z) (hs : 0 < s) (k : ℕ) :
    (nesterovWeight (k + 1) - 1) • (x (k + 1) - y (k + 1)) -
        (nesterovWeight k - 1) • (x k - y k) + (x (k + 1) - x k) =
      -(γ * s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k) := by
  have htk1 : nesterovWeight (k + 1) ≠ 0 := (nesterovWeight_pos (k + 1)).ne'
  have hz : z k - x k = -s • gradMapping grad_f g (Real.toNNReal s) (x k) := by
    rw [h.z_eq_sub_smul_gradMapping hs k]
    module
  have hx1 : nesterovWeight (k + 1) • (x (k + 1) - y (k + 1)) =
      (nesterovWeight k - 1) • (y (k + 1) - y k) +
      nesterovWeight k • (z k - y (k + 1)) +
      (nesterovWeight k * (γ - 1)) • (z k - x k) := by
    have h1 : x (k + 1) - y (k + 1) =
        ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) +
        (nesterovWeight k / nesterovWeight (k + 1)) • (z k - y (k + 1)) +
        (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (z k - x k) := by
      rw [h.x_succ_eq k]
      abel
    rw [h1, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ htk1, mul_div_cancel₀ _ htk1, mul_div_cancel₀ _ htk1]
  calc (nesterovWeight (k + 1) - 1) • (x (k + 1) - y (k + 1)) -
        (nesterovWeight k - 1) • (x k - y k) + (x (k + 1) - x k)
      = nesterovWeight (k + 1) • (x (k + 1) - y (k + 1)) + (y (k + 1) - x k) -
          (nesterovWeight k - 1) • (x k - y k) := by
          module
    _ = ((nesterovWeight k - 1) • (y (k + 1) - y k) +
          nesterovWeight k • (z k - y (k + 1)) +
          (nesterovWeight k * (γ - 1)) • (z k - x k)) +
          (y (k + 1) - x k) - (nesterovWeight k - 1) • (x k - y k) := by
          rw [hx1]
    _ = (γ * nesterovWeight k) • (z k - x k) := by
          module
    _ = -(γ * s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k) := by
          rw [hz]
          module

end IsMAPMSeq

end NormedDefs

section HilbertInvariants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsMAPMSeq

/-- Every proximal iterate `z k` belongs to the effective domain `{w | g w ≠ ⊤}`. -/
theorem z_ne_top {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (h : IsMAPMSeq f grad_f g s γ x y z) (k : ℕ) : g (z k) ≠ ⊤ := by
  rw [h.z_eq k]
  exact apply_proxGradStep_ne_top grad_f hF.isProper hF.lowerSemicontinuous hF.convex_epigraph
    (Real.toNNReal_pos.2 hs) (x k)

/-- Every iterate `y (k + 1)` belongs to the effective domain `{w | g w ≠ ⊤}` (even when
`g (y 0) = ⊤`). -/
theorem y_succ_ne_top {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (h : IsMAPMSeq f grad_f g s γ x y z) (k : ℕ) : g (y (k + 1)) ≠ ⊤ := by
  have hz := h.z_ne_top hF hs k
  have hle := h.erealCompositeObj_y_succ_le_z k
  intro htop
  rw [erealCompositeObj_eq_top_iff.2 htop, top_le_iff, erealCompositeObj_eq_top_iff] at hle
  exact hz hle

/-- Real composite acceptance inequality `compositeObj f g (y (k + 1)) ≤ compositeObj f g (z k)`
for every `k : ℕ`. -/
theorem compositeObj_y_succ_le_z {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (h : IsMAPMSeq f grad_f g s γ x y z) (k : ℕ) :
    compositeObj f g (y (k + 1)) ≤ compositeObj f g (z k) := by
  have hy := h.y_succ_ne_top hF hs k
  have hz := h.z_ne_top hF hs k
  have hle := h.erealCompositeObj_y_succ_le_z k
  simpa only [erealCompositeObj_eq_coe_compositeObj (hF.isProper.ne_bot _) hy,
    erealCompositeObj_eq_coe_compositeObj (hF.isProper.ne_bot _) hz, EReal.coe_le_coe_iff] using
    hle

/-- Real monotone descent inequality `compositeObj f g (y (k + 2)) ≤ compositeObj f g (y (k + 1))`
for every `k : ℕ`. -/
theorem compositeObj_y_succ_succ_le_y_succ {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (h : IsMAPMSeq f grad_f g s γ x y z) (k : ℕ) :
    compositeObj f g (y (k + 2)) ≤ compositeObj f g (y (k + 1)) := by
  have hy2 := h.y_succ_ne_top hF hs (k + 1)
  have hy1 := h.y_succ_ne_top hF hs k
  have hle := h.erealCompositeObj_y_succ_le_y (k + 1)
  simpa only [erealCompositeObj_eq_coe_compositeObj (hF.isProper.ne_bot _) hy2,
    erealCompositeObj_eq_coe_compositeObj (hF.isProper.ne_bot _) hy1, EReal.coe_le_coe_iff] using
    hle

end IsMAPMSeq

end HilbertInvariants

end MAPM

end Papers.arxiv_2507_00939

end
