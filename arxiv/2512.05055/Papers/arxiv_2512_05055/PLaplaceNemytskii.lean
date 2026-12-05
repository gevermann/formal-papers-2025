module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "A Nehari
   manifold method for nonvariational problems", arXiv:2512.05055,
   https://arxiv.org/abs/2512.05055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05055.PLaplaceCone
public import Papers.arxiv_2512_05055.VitaliConvergence

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 3.1: Nemytskii Operator, Cone Invariance, and Complete Continuity

This module formalizes the structural hypothesis `(H1)`, the Nemytskii operator
$N_f : K \times L^p(0, 1) \to L^q(0, 1)$, its well-definedness, boundedness, and continuity via
Vitali's convergence theorem, as well as the cone invariance $T(K) \subseteq K$ and complete
continuity of $T = J_p^{-1} \circ I \circ N_f(\cdot, (\cdot)')$ in Section 3.1 of Radu Precup and
Andrei Stan, *A Nehari manifold method for nonvariational problems* (`arXiv:2512.05055`), proved
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source correspondence

- `sn-article.tex`, lines 891–892 and 953–958 (`(H1)`):
  `HasNemytskiiH1`, `HasNemytskiiH1.nonneg`, `HasNemytskiiH1.even`, `HasNemytskiiH1.le_zero`,
  `HasNemytskiiH1.mono_fst`, `HasNemytskiiH1.anti_snd_nonneg`.
- `sn-article.tex`, lines 989–997 (`\eqref{T}`, `\eqref{N_f}`):
  `nemytskiiIntegrand`, `nemytskiiOp`, `pLaplaceNehariOp`.
- `sn-article.tex`, lines 1115–1164 (`\eqref{marginire f}`,
  Lemma `\ref{bine definire nemitski}`): `memLp_nemytskiiIntegrand`, `norm_nemytskiiOp_le`,
  `isBounded_nemytskiiOp_image`, `continuousOn_nemytskiiOp`.
- `sn-article.tex`, lines 1165–1183 (Lemma `\ref{invarianta T K}`):
  `ae_symm_contRepr`, `ae_deriv_antisymm_of_mem_pLaplaceCone`,
  `ae_deriv_nonneg_half_of_mem_pLaplaceCone`, `ae_deriv_antitone_half_of_mem_pLaplaceCone`,
  `mapsTo_pLaplaceNehariOp_pLaplaceCone`.
- `sn-article.tex`, lines 1184–1214 (Lemma `\ref{T compact}`):
  `isCompletelyContinuousOn_pLaplaceNehariOp`.

-/

public section
noncomputable section

namespace Papers.arxiv_2512_05055

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

private instance instIsFiniteMeasureNemytskiiIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### 1. Hypothesis `(H1)` and Pointwise Bounds (`\eqref{marginire f}`) -/

/-- Structural assumption `(H1)` on the nonlinearity $f : \mathbb{R}_+ \times \mathbb{R} \to
\mathbb{R}_+$: $f$ is continuous and nonnegative on $[0, \infty) \times \mathbb{R}$, antitone in
its second variable on $[0, \infty)$, monotone in its first variable on $[0, \infty)$, and even in
its second variable. -/
def HasNemytskiiH1 (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ x ≥ (0 : ℝ), ∀ y : ℝ, 0 ≤ f x y) ∧
    (∀ x ≥ (0 : ℝ), AntitoneOn (f x) (Set.Ici 0)) ∧
    (∀ y : ℝ, MonotoneOn (fun x ↦ f x y) (Set.Ici 0)) ∧
    (∀ x ≥ (0 : ℝ), ∀ y : ℝ, f x (-y) = f x y)

/-- Definitional unfolding of `HasNemytskiiH1`. -/
lemma hasNemytskiiH1_def (f : ℝ → ℝ → ℝ) :
    HasNemytskiiH1 f =
      (ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
        (∀ x ≥ (0 : ℝ), ∀ y : ℝ, 0 ≤ f x y) ∧
        (∀ x ≥ (0 : ℝ), AntitoneOn (f x) (Set.Ici 0)) ∧
        (∀ y : ℝ, MonotoneOn (fun x ↦ f x y) (Set.Ici 0)) ∧
        (∀ x ≥ (0 : ℝ), ∀ y : ℝ, f x (-y) = f x y)) := by
  rfl

/-- Characterization of `HasNemytskiiH1`. -/
@[simp, grind =]
lemma hasNemytskiiH1_iff {f : ℝ → ℝ → ℝ} :
    HasNemytskiiH1 f ↔
      ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
        (∀ x ≥ (0 : ℝ), ∀ y : ℝ, 0 ≤ f x y) ∧
        (∀ x ≥ (0 : ℝ), AntitoneOn (f x) (Set.Ici 0)) ∧
        (∀ y : ℝ, MonotoneOn (fun x ↦ f x y) (Set.Ici 0)) ∧
        (∀ x ≥ (0 : ℝ), ∀ y : ℝ, f x (-y) = f x y) :=
  Iff.rfl

/-- Continuity component of `HasNemytskiiH1`. -/
lemma HasNemytskiiH1.continuousOn {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) :
    ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) :=
  hf.1

/-- Nonnegativity of $f(x, y)$ for $x \ge 0$ (`(H1)`). -/
lemma HasNemytskiiH1.nonneg {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {x : ℝ} (hx : 0 ≤ x)
    (y : ℝ) : 0 ≤ f x y :=
  hf.2.1 x hx y

/-- Antitonicity of $y \mapsto f(x, y)$ on $[0, \infty)$ for $x \ge 0$ (`(H1)`). -/
lemma HasNemytskiiH1.anti_snd_nonneg {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {x : ℝ}
    (hx : 0 ≤ x) : AntitoneOn (f x) (Set.Ici 0) :=
  hf.2.2.1 x hx

/-- Monotonicity of $x \mapsto f(x, y)$ on $[0, \infty)$ (`(H1)`). -/
lemma HasNemytskiiH1.mono_fst {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) (y : ℝ) :
    MonotoneOn (fun x ↦ f x y) (Set.Ici 0) :=
  hf.2.2.2.1 y

/-- Evenness of $y \mapsto f(x, y)$ for $x \ge 0$ (`(H1)`). -/
lemma HasNemytskiiH1.even {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {x : ℝ} (hx : 0 ≤ x)
    (y : ℝ) : f x (-y) = f x y :=
  hf.2.2.2.2 x hx y

/-- Reduction $f(x, |y|) = f(x, y)$ for $x \ge 0$ by evenness in the second argument. -/
lemma HasNemytskiiH1.apply_abs {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {x : ℝ} (hx : 0 ≤ x)
    (y : ℝ) : f x |y| = f x y := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, hf.even hx y]

/-- Upper bound $f(x, y) \le f(x, 0)$ for all $x \ge 0$ and $y \in \mathbb{R}$
(`\eqref{marginire f}`). -/
lemma HasNemytskiiH1.le_zero {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {x : ℝ} (hx : 0 ≤ x)
    (y : ℝ) : f x y ≤ f x 0 := by
  rw [← hf.apply_abs hx y]
  exact hf.anti_snd_nonneg hx (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (abs_nonneg y) (abs_nonneg y)

/-! ### 2. The Nemytskii Operator $N_f : K \times L^p(0, 1) \to L^q(0, 1)$ (Lemma 6) -/

/-- Pointwise Nemytskii integrand $t \mapsto f(u(t), w(t))$ on $(0, 1)$. -/
@[expose] def nemytskiiIntegrand (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : ℝ → ℝ → ℝ) (u : W1p0UnitInterval p)
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) (t : ℝ) : ℝ :=
  f (contRepr p hp u (projIcc 0 1 zero_le_one t)) (w t)

/-- Definitional unfolding of `nemytskiiIntegrand`. -/
lemma nemytskiiIntegrand_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : ℝ → ℝ → ℝ) (u : W1p0UnitInterval p)
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) (t : ℝ) :
    nemytskiiIntegrand p hp f u w t = f (contRepr p hp u (projIcc 0 1 zero_le_one t)) (w t) :=
  rfl

/-- Evaluation of `nemytskiiIntegrand`. -/
@[simp, grind =]
lemma nemytskiiIntegrand_apply (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : ℝ → ℝ → ℝ) (u : W1p0UnitInterval p)
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) (t : ℝ) :
    nemytskiiIntegrand p hp f u w t = f (contRepr p hp u (projIcc 0 1 zero_le_one t)) (w t) :=
  rfl

private lemma continuous_contRepr_projIcc {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) :
    Continuous (fun t : ℝ ↦ contRepr p hp u (projIcc 0 1 zero_le_one t)) :=
  (contRepr p hp u).continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))

private lemma aestronglyMeasurable_nemytskiiIntegrand {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {u : W1p0UnitInterval p}
    (hu : u ∈ pLaplaceCone p hp) (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    AEStronglyMeasurable (nemytskiiIntegrand p hp f u w) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hu_nn := ((mem_pLaplaceCone_iff p hp).mp hu).1
  have hcont_ext : Continuous (fun z : ℝ × ℝ ↦ f (max z.1 0) z.2) :=
    hf.continuousOn.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
      fun z ↦ ⟨le_max_right z.1 0, trivial⟩
  have hpair : AEStronglyMeasurable
      (fun t : ℝ ↦ (contRepr p hp u (projIcc 0 1 zero_le_one t), (w : ℝ → ℝ) t))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (continuous_contRepr_projIcc hp u).measurable.aestronglyMeasurable.prodMk
      (Lp.aestronglyMeasurable w)
  refine (hcont_ext.comp_aestronglyMeasurable hpair).congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_def]
  rw [nemytskiiIntegrand_apply, max_eq_left (hu_nn _)]

private lemma norm_nemytskiiIntegrand_le_zero {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {u : W1p0UnitInterval p}
    (hu : u ∈ pLaplaceCone p hp) (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)))
    (t : ℝ) :
    ‖nemytskiiIntegrand p hp f u w t‖ ≤ f (contRepr p hp u (projIcc 0 1 zero_le_one t)) 0 := by
  have hx : 0 ≤ contRepr p hp u (projIcc 0 1 zero_le_one t) :=
    ((mem_pLaplaceCone_iff p hp).mp hu).1 _
  rw [nemytskiiIntegrand_apply, Real.norm_eq_abs, abs_of_nonneg (hf.nonneg hx _)]
  exact hf.le_zero hx _

private lemma norm_nemytskiiIntegrand_le_norm_rpow_zero {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {u : W1p0UnitInterval p}
    (hu : u ∈ pLaplaceCone p hp) (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)))
    {R : ℝ} (hR_nn : 0 ≤ R) (huR : ‖u‖ ≤ R) (t : ℝ) :
    ‖nemytskiiIntegrand p hp f u w t‖ ≤ f R 0 := by
  have hx0 : 0 ≤ contRepr p hp u (projIcc 0 1 zero_le_one t) :=
    ((mem_pLaplaceCone_iff p hp).mp hu).1 _
  have hxR : contRepr p hp u (projIcc 0 1 zero_le_one t) ≤ R :=
    (le_abs_self _).trans ((abs_contRepr_le_norm p hp u _).trans huR)
  exact (norm_nemytskiiIntegrand_le_zero hp hf hu w t).trans
    (hf.mono_fst 0 hx0 hR_nn hxR)

/-- **Well-definedness (`MemLp` part of Lemma 6)**: for $u \in K$ and $w \in L^p(0, 1)$, the
Nemytskii integrand $t \mapsto f(u(t), w(t))$ belongs to $L^q(0, 1)$. -/
theorem memLp_nemytskiiIntegrand (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hq : 1 < q) {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f)
    {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp)
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (nemytskiiIntegrand p hp f u w) (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  refine (memLp_top_of_bound (aestronglyMeasurable_nemytskiiIntegrand hp hf hu w) (f ‖u‖ 0)
    (Eventually.of_forall fun t ↦ ?_)).mono_exponent le_top
  exact norm_nemytskiiIntegrand_le_norm_rpow_zero hp hf hu w (norm_nonneg u) le_rfl t

/-- The Nemytskii operator $N_f : K \times L^p(0, 1) \to L^q(0, 1)$ (`\eqref{N_f}`), extended by
$0$ outside the cone $K$. -/
def nemytskiiOp (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hq : 1 < q) (_hpq : 1 / p + 1 / q = 1) (f : ℝ → ℝ → ℝ)
    (hf : HasNemytskiiH1 f) (u : W1p0UnitInterval p)
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  classical
  exact if hu : u ∈ pLaplaceCone p hp then
    (memLp_nemytskiiIntegrand p q hp hq hf hu w).toLp (nemytskiiIntegrand p hp f u w)
  else 0

/-- Evaluation of `nemytskiiOp` on $u \in K$. -/
lemma nemytskiiOp_of_mem_pLaplaceCone (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp)
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    nemytskiiOp p q hp hq hpq f hf u w =
      (memLp_nemytskiiIntegrand p q hp hq hf hu w).toLp (nemytskiiIntegrand p hp f u w) := by
  classical
  simp [nemytskiiOp, hu]

/-- Almost-everywhere pointwise representation of `nemytskiiOp` on $(0, 1)$ for $u \in K$. -/
theorem nemytskiiOp_ae_eq (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f)
    {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp)
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    (nemytskiiOp p q hp hq hpq f hf u w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      nemytskiiIntegrand p hp f u w := by
  rw [nemytskiiOp_of_mem_pLaplaceCone p q hp hq hpq hf hu w]
  exact MemLp.coeFn_toLp _

/-- Almost-everywhere nonnegativity of `nemytskiiOp p q hp hq hpq f hf u w` on $(0, 1)$ for
$u \in K$. -/
theorem nemytskiiOp_nonneg_ae (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp)
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ (nemytskiiOp p q hp hq hpq f hf u w : ℝ → ℝ) t := by
  filter_upwards [nemytskiiOp_ae_eq p q hp hq hpq hf hu w] with t ht
  rw [ht]
  exact hf.nonneg (((mem_pLaplaceCone_iff p hp).mp hu).1 _) _

/-- Quantitative norm bound $\|N_f(u, w)\|_{L^q(0, 1)} \le f(R, 0)$ whenever $u \in K$ and
$\|u\|_{1,p} \le R$. -/
theorem norm_nemytskiiOp_le (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f)
    {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp)
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) {R : ℝ} (hR_nn : 0 ≤ R)
    (huR : ‖u‖ ≤ R) :
    ‖nemytskiiOp p q hp hq hpq f hf u w‖ ≤ f R 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  have hvol : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
  have hae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖(nemytskiiOp p q hp hq hpq f hf u w : ℝ → ℝ) t‖ ≤ f R 0 := by
    filter_upwards [nemytskiiOp_ae_eq p q hp hq hpq hf hu w] with t ht
    rw [ht]
    exact norm_nemytskiiIntegrand_le_norm_rpow_zero hp hf hu w hR_nn huR t
  have hle := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal q)
    (Lp.aestronglyMeasurable (nemytskiiOp p q hp hq hpq f hf u w)) hae
  rw [Lp.norm_def]
  calc (eLpNorm (nemytskiiOp p q hp hq hpq f hf u w) (ENNReal.ofReal q)
          (volume.restrict (Ioo (0 : ℝ) 1))).toReal
      ≤ (ENNReal.ofReal (f R 0) *
          (volume.restrict (Ioo (0 : ℝ) 1)) univ ^ (1 / q)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_
        · rw [hvol]; simp
        · simpa [ENNReal.toReal_ofReal hq0.le, mul_comm] using hle
    _ = f R 0 := by
        rw [hvol, ENNReal.one_rpow, mul_one, ENNReal.toReal_ofReal (hf.nonneg hR_nn 0)]

/-- **Boundedness (Lemma 6)**: $N_f$ maps bounded subsets of $K \times L^p(0, 1)$ into bounded
subsets of $L^q(0, 1)$. -/
theorem isBounded_nemytskiiOp_image (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f)
    {B : Set (W1p0UnitInterval p × Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)))}
    (hB_sub : B ⊆ pLaplaceCone p hp ×ˢ Set.univ) (hB : Bornology.IsBounded B) :
    Bornology.IsBounded
      ((fun z : W1p0UnitInterval p × Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) ↦
        nemytskiiOp p q hp hq hpq f hf z.1 z.2) '' B) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hB
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  refine isBounded_iff_forall_norm_le.mpr ⟨f R 0, ?_⟩
  rintro _ ⟨z, hzB, rfl⟩
  have hz_cone : z.1 ∈ pLaplaceCone p hp := (hB_sub hzB).1
  have hz_norm : ‖z.1‖ ≤ R :=
    (le_max_left ‖z.1‖ ‖z.2‖).trans ((hR₀ z hzB).trans (le_max_left _ _))
  exact norm_nemytskiiOp_le p q hp hq hpq hf hz_cone z.2 hR_nn hz_norm

private def eucOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 ↦ ℝ).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

private lemma measurePreserving_eucOneEquivReal :
    MeasurePreserving eucOneEquivReal volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 1))

private def eucUnitOpenInterval : Set (EuclideanSpace ℝ (Fin 1)) :=
  eucOneEquivReal ⁻¹' Ioo (0 : ℝ) 1

private lemma isOpen_eucUnitOpenInterval : IsOpen eucUnitOpenInterval :=
  isOpen_Ioo.preimage eucOneEquivReal.continuous

private lemma isBounded_eucUnitOpenInterval : Bornology.IsBounded eucUnitOpenInterval := by
  have heq : eucUnitOpenInterval = eucOneEquivReal.symm '' Ioo (0 : ℝ) 1 := by
    ext x
    refine ⟨fun hx ↦ ⟨eucOneEquivReal x, hx, eucOneEquivReal.symm_apply_apply x⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    change eucOneEquivReal (eucOneEquivReal.symm t) ∈ Ioo (0 : ℝ) 1
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using ht
  rw [heq]
  exact eucOneEquivReal.symm.toContinuousLinearMap.lipschitzWith.isBounded_image
    (Metric.isBounded_Ioo 0 1)

private lemma measurePreserving_eucOneEquivReal_restrict :
    MeasurePreserving eucOneEquivReal (volume.restrict eucUnitOpenInterval)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  measurePreserving_eucOneEquivReal.restrict_preimage measurableSet_Ioo

private def realLinearIsometryEucOne : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toLinearMap := eucOneEquivReal.symm.toLinearMap
  norm_map' t := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs]
    exact Real.sqrt_sq_eq_abs t

private def lpUnitIooToEucOne (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 1)) (ENNReal.ofReal q) (volume.restrict eucUnitOpenInterval) :=
  (realLinearIsometryEucOne.toContinuousLinearMap.compLpL (ENNReal.ofReal q)
    (volume.restrict eucUnitOpenInterval)).comp
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := ENNReal.ofReal q) (𝕜 := ℝ)
      eucOneEquivReal measurePreserving_eucOneEquivReal_restrict).toContinuousLinearMap

private lemma lpUnitIooToEucOne_ae {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (g : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1))) :
    (lpUnitIooToEucOne q g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      =ᵐ[volume.restrict eucUnitOpenInterval]
      fun x ↦ realLinearIsometryEucOne ((g : ℝ → ℝ) (eucOneEquivReal x)) := by
  let g' : Lp ℝ (ENNReal.ofReal q) (volume.restrict eucUnitOpenInterval) :=
    Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := ENNReal.ofReal q) (𝕜 := ℝ)
      eucOneEquivReal measurePreserving_eucOneEquivReal_restrict g
  have h1 := realLinearIsometryEucOne.toContinuousLinearMap.coeFn_compLp g'
  have h2 := Lp.coeFn_compMeasurePreserving g measurePreserving_eucOneEquivReal_restrict
  filter_upwards [h1, h2] with x hx1 hx2
  change (realLinearIsometryEucOne.toContinuousLinearMap.compLp g') x = _
  rw [hx1]
  exact congrArg realLinearIsometryEucOne hx2

private lemma norm_lpUnitIooToEucOne {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (g : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖lpUnitIooToEucOne q g‖ = ‖g‖ := by
  let g' : Lp ℝ (ENNReal.ofReal q) (volume.restrict eucUnitOpenInterval) :=
    Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := ENNReal.ofReal q) (𝕜 := ℝ)
      eucOneEquivReal measurePreserving_eucOneEquivReal_restrict g
  have h1 := realLinearIsometryEucOne.toContinuousLinearMap.coeFn_compLp g'
  rw [Lp.norm_def,
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (lpUnitIooToEucOne q g))
      (Lp.aestronglyMeasurable g') (h1.mono fun x hx ↦ by
        change ‖(realLinearIsometryEucOne.toContinuousLinearMap.compLp g') x‖ = ‖g' x‖
        rw [hx]
        exact realLinearIsometryEucOne.norm_map (g' x)),
    ← Lp.norm_def]
  exact (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := ENNReal.ofReal q) (𝕜 := ℝ)
    eucOneEquivReal measurePreserving_eucOneEquivReal_restrict).norm_map g

/-- **Lemma 6 (`\label{bine definire nemitski}`)**: under `(H1)`, the Nemytskii operator $N_f$ is
continuous from $K \times L^p(0, 1)$ into $L^q(0, 1)$, proved via Vitali's convergence theorem
(`vitali_lp_tendsto_iff`). -/
theorem continuousOn_nemytskiiOp (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (f : ℝ → ℝ → ℝ) (hf : HasNemytskiiH1 f) :
    ContinuousOn
      (fun z : W1p0UnitInterval p × Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) ↦
        nemytskiiOp p q hp hq hpq f hf z.1 z.2)
      (pLaplaceCone p hp ×ˢ Set.univ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro z z₀ hz_tend
  let u : ℕ → W1p0UnitInterval p := fun k ↦ (z k).1.1
  let w : ℕ → Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) := fun k ↦ (z k).1.2
  let u₀ : W1p0UnitInterval p := z₀.1.1
  let w₀ : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) := z₀.1.2
  have hu_mem : ∀ k, u k ∈ pLaplaceCone p hp := fun k ↦ (z k).2.1
  have hu₀_mem : u₀ ∈ pLaplaceCone p hp := z₀.2.1
  have hu_tend : Tendsto u atTop (𝓝 u₀) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_subtype_val.tendsto z₀ |>.comp hz_tend)
  have hw_tend : Tendsto w atTop (𝓝 w₀) :=
    continuous_snd.continuousAt.tendsto.comp (continuous_subtype_val.tendsto z₀ |>.comp hz_tend)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms, hw_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp (hw_tend.comp hns)).exists_seq_tendsto_ae
  let φ : ℕ → ℕ := ns ∘ ms
  let g : ℕ → Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun k ↦ nemytskiiOp p q hp hq hpq f hf (u (φ k)) (w (φ k))
  let g₀ : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    nemytskiiOp p q hp hq hpq f hf u₀ w₀
  refine ⟨ms, ?_⟩
  change Tendsto g atTop (𝓝 g₀)
  have hu_sub : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 u₀) :=
    (hu_tend.comp hns).comp hms.tendsto_atTop
  have hg_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun k ↦ (g k : ℝ → ℝ) t) atTop (𝓝 ((g₀ : ℝ → ℝ) t)) := by
    have hall_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ k : ℕ,
        (g k : ℝ → ℝ) t = nemytskiiIntegrand p hp f (u (φ k)) (w (φ k)) t :=
      ae_all_iff.mpr fun k ↦ nemytskiiOp_ae_eq p q hp hq hpq hf (hu_mem (φ k)) (w (φ k))
    filter_upwards [hall_ae, nemytskiiOp_ae_eq p q hp hq hpq hf hu₀_mem w₀, hw_ae] with
      t hgk hg₀ hwt
    have hxt : Tendsto (fun k ↦ contRepr p hp (u (φ k)) (projIcc 0 1 zero_le_one t)) atTop
        (𝓝 (contRepr p hp u₀ (projIcc 0 1 zero_le_one t))) :=
      (((Continuous.eval_const continuous_id' (projIcc 0 1 zero_le_one t)).tendsto _).comp
        (((contRepr p hp).continuous.tendsto u₀).comp hu_sub))
    have hpair_tend : Tendsto
        (fun k ↦ (contRepr p hp (u (φ k)) (projIcc 0 1 zero_le_one t), (w (φ k) : ℝ → ℝ) t)) atTop
        (𝓝 (contRepr p hp u₀ (projIcc 0 1 zero_le_one t), (w₀ : ℝ → ℝ) t)) :=
      hxt.prodMk_nhds hwt
    have hu₀_nn := ((mem_pLaplaceCone_iff p hp).mp hu₀_mem).1
    have hcont_at : ContinuousWithinAt (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Ici 0 ×ˢ Set.univ)
        (contRepr p hp u₀ (projIcc 0 1 zero_le_one t), (w₀ : ℝ → ℝ) t) :=
      hf.continuousOn _ ⟨hu₀_nn _, trivial⟩
    have hlim := hcont_at.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_tend
        (Eventually.of_forall fun k ↦
          ⟨((mem_pLaplaceCone_iff p hp).mp (hu_mem (φ k))).1 _, trivial⟩))
    have heq0 : f (contRepr p hp u₀ (projIcc 0 1 zero_le_one t)) ((w₀ : ℝ → ℝ) t) =
        (g₀ : ℝ → ℝ) t := hg₀.symm
    rw [← heq0]
    refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_def]
    rw [hgk k]; rfl
  let Φ := lpUnitIooToEucOne q
  let U : ℕ → Lp (EuclideanSpace ℝ (Fin 1)) (ENNReal.ofReal q)
      (volume.restrict eucUnitOpenInterval) := fun k ↦ Φ (g k)
  let U₀ : Lp (EuclideanSpace ℝ (Fin 1)) (ENNReal.ofReal q)
      (volume.restrict eucUnitOpenInterval) := Φ g₀
  let uLim : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ realLinearIsometryEucOne ((g₀ : ℝ → ℝ) (eucOneEquivReal x))
  have hU_ae : ∀ᵐ x ∂volume.restrict eucUnitOpenInterval,
      Tendsto (fun k ↦ (U k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x) atTop
        (𝓝 (uLim x)) := by
    have hpull := measurePreserving_eucOneEquivReal_restrict.quasiMeasurePreserving.ae hg_ae
    have hall_U : ∀ᵐ x ∂volume.restrict eucUnitOpenInterval, ∀ k : ℕ,
        (U k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x =
          realLinearIsometryEucOne ((g k : ℝ → ℝ) (eucOneEquivReal x)) :=
      ae_all_iff.mpr fun k ↦ lpUnitIooToEucOne_ae (g k)
    filter_upwards [hpull, hall_U] with x hx hUx
    have hlim := (realLinearIsometryEucOne.continuous.tendsto _).comp hx
    refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_def]; rw [hUx k]
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hu_sub)
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hu_bound : ∀ k, ‖u (φ k)‖ ≤ R := fun k ↦
    (hR₀ (u (φ k)) (mem_range_self k)).trans (le_max_left R₀ 0)
  let M₁ : ℝ := f R 0 + 1
  have hM₁_pos : 0 < M₁ := by linarith [hf.nonneg hR_nn 0]
  have hM₁q_pos : 0 < M₁ ^ q := Real.rpow_pos_of_pos hM₁_pos q
  have hsmall : ∀ ε > 0, ∃ δ > 0, ∀ (k : ℕ) (D : Set (EuclideanSpace ℝ (Fin 1))),
      D ⊆ eucUnitOpenInterval → (volume D).toReal < δ →
      ∫ x in D, ‖(U k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ ^ q < ε := by
    intro ε hε
    refine ⟨ε / M₁ ^ q, div_pos hε hM₁q_pos, fun k D hDΩ hDδ ↦ ?_⟩
    have hD_lt_top : volume D < ∞ :=
      lt_of_le_of_lt (measure_mono hDΩ) isBounded_eucUnitOpenInterval.measure_lt_top
    have hint_D : IntegrableOn
        (fun x ↦ ‖(U k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ ^ q) D volume := by
      have hmem := (Lp.memLp (U k)).norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hq0.le, memLp_one_iff_integrable] at hmem
      exact hmem.mono_measure (Measure.restrict_mono hDΩ le_rfl)
    have hae_le : ∀ᵐ x ∂volume.restrict D,
        ‖(U k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ ^ q ≤ M₁ ^ q := by
      have hU_rest := ae_mono (Measure.restrict_mono hDΩ le_rfl) (lpUnitIooToEucOne_ae (g k))
      have hg_rest := ae_mono (Measure.restrict_mono hDΩ le_rfl)
        (measurePreserving_eucOneEquivReal_restrict.quasiMeasurePreserving.ae
          (nemytskiiOp_ae_eq p q hp hq hpq hf (hu_mem (φ k)) (w (φ k))))
      filter_upwards [hU_rest, hg_rest] with x hxU hxg
      rw [hxU, realLinearIsometryEucOne.norm_map, hxg]
      have hle1 : ‖nemytskiiIntegrand p hp f (u (φ k)) (w (φ k)) (eucOneEquivReal x)‖ ≤ M₁ :=
        (norm_nemytskiiIntegrand_le_norm_rpow_zero hp hf (hu_mem (φ k)) (w (φ k))
          hR_nn (hu_bound k) _).trans (by dsimp [M₁]; linarith)
      exact Real.rpow_le_rpow (norm_nonneg _) hle1 hq0.le
    have hmono_int := integral_mono_ae hint_D (integrableOn_const (hs := hD_lt_top.ne)) hae_le
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hmono_int
    exact hmono_int.trans_lt ((mul_lt_mul_of_pos_right hDδ hM₁q_pos).trans_eq
      (div_mul_cancel₀ ε hM₁q_pos.ne'))
  obtain ⟨V, hV_ae, hV_tend⟩ :=
    (vitali_lp_tendsto_iff isOpen_eucUnitOpenInterval isBounded_eucUnitOpenInterval U hU_ae).mpr
      hsmall
  have hV_eq : V = U₀ :=
    Lp.ext (hV_ae.trans (lpUnitIooToEucOne_ae g₀).symm)
  rw [hV_eq] at hV_tend
  rw [Metric.tendsto_nhds] at hV_tend ⊢
  intro ε hε
  filter_upwards [hV_tend ε hε] with k hk
  rw [dist_eq_norm, ← norm_lpUnitIooToEucOne (g k - g₀)]
  simpa only [dist_eq_norm, map_sub] using hk

/-! ### 3. The Nehari Operator $T(u) = J_p^{-1}(I(N_f(u, u')))$, Cone Invariance, and Compactness -/

/-- The fixed-point operator $T : W_0^{1,p}(0, 1) \to W_0^{1,p}(0, 1)$ defined by
$T(u) = J_p^{-1}(I(N_f(u, u')))$ (`\eqref{T}`). -/
@[expose] def pLaplaceNehariOp (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) (f : ℝ → ℝ → ℝ)
    (hf : HasNemytskiiH1 f) (u : W1p0UnitInterval p) : W1p0UnitInterval p :=
  (pLaplaceHomeomorph p hp).symm
    (lpDualEmbedding p q hp hq hpq (nemytskiiOp p q hp hq hpq f hf u u.1))

/-- Definitional unfolding of `pLaplaceNehariOp`. -/
lemma pLaplaceNehariOp_def (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) (f : ℝ → ℝ → ℝ)
    (hf : HasNemytskiiH1 f) (u : W1p0UnitInterval p) :
    pLaplaceNehariOp p q hp hq hpq f hf u =
      (pLaplaceHomeomorph p hp).symm
        (lpDualEmbedding p q hp hq hpq (nemytskiiOp p q hp hq hpq f hf u u.1)) :=
  rfl

/-- Weak pairing identity $\langle J_p(T u), v \rangle = \int_0^1 f(u(t), u'(t)) v(t)\,dt$ for
$u \in K$. -/
theorem pLaplaceHomeomorph_pLaplaceNehariOp_apply (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp)
    (v : W1p0UnitInterval p) :
    pLaplaceHomeomorph p hp (pLaplaceNehariOp p q hp hq hpq f hf u) v =
      ∫ t in Ioo (0 : ℝ) 1,
        f (contRepr p hp u (projIcc 0 1 zero_le_one t)) (u.1 t) *
          contRepr p hp v (projIcc 0 1 zero_le_one t) := by
  rw [pLaplaceNehariOp_def, (pLaplaceHomeomorph p hp).apply_symm_apply, lpDualEmbedding_apply]
  refine integral_congr_ae ?_
  filter_upwards [nemytskiiOp_ae_eq p q hp hq hpq hf hu u.1] with t ht
  rw [ht]; rfl

/-- Interval-integral form of `pLaplaceHomeomorph_pLaplaceNehariOp_apply` on $0..1$. -/
theorem pLaplaceHomeomorph_pLaplaceNehariOp_apply_intervalIntegral (p q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f)
    {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp) (v : W1p0UnitInterval p) :
    pLaplaceHomeomorph p hp (pLaplaceNehariOp p q hp hq hpq f hf u) v =
      ∫ t in (0 : ℝ)..1,
        f (contRepr p hp u (projIcc 0 1 zero_le_one t)) (u.1 t) *
          contRepr p hp v (projIcc 0 1 zero_le_one t) := by
  rw [pLaplaceHomeomorph_pLaplaceNehariOp_apply p q hp hq hpq hf hu v,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Pointwise reflection symmetry $u(1 - t) = u(t)$ of the extended continuous representative for
any $u \in K$. -/
theorem symm_contRepr_projIcc_of_mem_pLaplaceCone (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp) (t : ℝ) :
    contRepr p hp u (projIcc 0 1 zero_le_one (1 - t)) =
      contRepr p hp u (projIcc 0 1 zero_le_one t) := by
  let s : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one t
  have hs1 : projIcc 0 1 zero_le_one (1 - t) =
      ⟨1 - s.1, sub_nonneg.mpr s.2.2, sub_le_self 1 s.2.1⟩ := by
    ext
    simp only [s, projIcc, max_def, min_def]
    split_ifs <;> linarith
  rw [hs1]
  exact ((mem_pLaplaceCone_iff p hp).mp hu).2.2.1 s

/-- Almost-everywhere symmetry $u(1 - t) = u(t)$ on $(0, 1)$ for $u \in K$. -/
theorem ae_symm_contRepr (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      contRepr p hp u (projIcc 0 1 zero_le_one (1 - t)) =
        contRepr p hp u (projIcc 0 1 zero_le_one t) :=
  Eventually.of_forall (symm_contRepr_projIcc_of_mem_pLaplaceCone p hp hu)

/-- Almost-everywhere antisymmetry $u'(1 - t) = -u'(t)$ on $(0, 1)$ for $u \in K$. -/
theorem ae_deriv_antisymm_of_mem_pLaplaceCone (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) (1 - t) =
        -(u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t := by
  let U : ℝ → ℝ := fun s ↦ contRepr p hp u (projIcc 0 1 zero_le_one s)
  have hU_symm : (fun s ↦ U (1 - s)) = U :=
    funext (symm_contRepr_projIcc_of_mem_pLaplaceCone p hp hu)
  have hd1 := ae_hasDerivAt_contRepr p hp u
  have hd2 : ∀ᵐ t, 1 - t ∈ Ioo (0 : ℝ) 1 → HasDerivAt U (u.1 (1 - t)) (1 - t) :=
    (volume.measurePreserving_sub_left 1).quasiMeasurePreserving.ae hd1
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [hd1, hd2] with t ht1 ht2 htIoo
  have h1tIoo : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [htIoo.2], by linarith [htIoo.1]⟩
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    convert (hasDerivAt_id t).const_sub (1 : ℝ) using 1
    norm_num
  have hcomp : HasDerivAt (fun s ↦ U (1 - s)) (u.1 (1 - t) * (-1)) t :=
    (ht2 h1tIoo).comp t hsub
  rw [hU_symm, mul_neg_one] at hcomp
  have heq := (ht1 htIoo).unique hcomp
  linarith

/-- Almost-everywhere nonnegativity $u'(t) \ge 0$ on $(0, 1/2)$ for $u \in K$. -/
theorem ae_deriv_nonneg_half_of_mem_pLaplaceCone (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      0 ≤ (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t := by
  have hmono := monotoneOn_contRepr_half_of_mem_pLaplaceCone p hp hu
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [ae_hasDerivAt_contRepr p hp u] with t ht htIoo
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨htIoo.1, htIoo.2.trans (by norm_num)⟩
  have hslope := (ht ht1).tendsto_slope_zero_right
  refine ge_of_tendsto hslope ?_
  have hnhds : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝 t := isOpen_Ioo.mem_nhds htIoo
  have hadd : Tendsto (fun h : ℝ ↦ t + h) (𝓝 (0 : ℝ)) (𝓝 t) := by
    have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := tendsto_id
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add h0
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝 t) :=
    tendsto_nhdsWithin_of_tendsto_nhds hadd
  filter_upwards [self_mem_nhdsWithin, hshift hnhds] with h hh_pos hth
  have hle : contRepr p hp u (projIcc 0 1 zero_le_one t) ≤
      contRepr p hp u (projIcc 0 1 zero_le_one (t + h)) :=
    hmono (Ioo_subset_Icc_self htIoo) (Ioo_subset_Icc_self hth) (by linarith [mem_Ioi.mp hh_pos])
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp hh_pos).le) (sub_nonneg.mpr hle)

/-- Almost-everywhere antitonicity of $u'$ on $(0, 1/2)$ for $u \in K$. -/
theorem ae_deriv_antitone_half_of_mem_pLaplaceCone (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp) :
    ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
        s ≤ t →
          (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t ≤
            (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) s := by
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun x ↦ contRepr p hp u (projIcc 0 1 zero_le_one x)) :=
    ((mem_pLaplaceCone_iff p hp).mp hu).2.1
  have hd : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      x ∈ Ioo (0 : ℝ) (1 / 2) ∧
        HasDerivAt (fun z ↦ contRepr p hp u (projIcc 0 1 zero_le_one z)) (u.1 x) x := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
    filter_upwards [ae_hasDerivAt_contRepr p hp u] with x hx hxIoo
    exact ⟨hxIoo, hx ⟨hxIoo.1, hxIoo.2.trans (by norm_num)⟩⟩
  filter_upwards [hd] with s ⟨hsIoo, hds⟩
  filter_upwards [hd] with t ⟨htIoo, hdt⟩ hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hsIoo.1.le, hsIoo.2.le.trans (by norm_num)⟩
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨htIoo.1.le, htIoo.2.le.trans (by norm_num)⟩
    exact (hconc.le_slope_of_hasDerivAt hs1 ht1 hlt hdt).trans
      (hconc.slope_le_of_hasDerivAt hs1 ht1 hlt hds)

/-- **Lemma 7 (`\label{invarianta T K}`)**: under `(H1)`, the operator $T$ maps the cone $K$ into
itself ($T(K) \subseteq K$). -/
theorem mapsTo_pLaplaceNehariOp_pLaplaceCone (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) :
    MapsTo (pLaplaceNehariOp p q hp hq hpq f hf) (pLaplaceCone p hp) (pLaplaceCone p hp) := by
  intro u hu
  have hu_nn := ((mem_pLaplaceCone_iff p hp).mp hu).1
  let h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    nemytskiiOp p q hp hq hpq f hf u u.1
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ (h : ℝ → ℝ) t :=
    nemytskiiOp_nonneg_ae p q hp hq hpq hf hu u.1
  have hsymm : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (h : ℝ → ℝ) (1 - t) = (h : ℝ → ℝ) t := by
    have hae1 := nemytskiiOp_ae_eq p q hp hq hpq hf hu u.1
    have hae2 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        (h : ℝ → ℝ) (1 - t) = nemytskiiIntegrand p hp f u u.1 (1 - t) := by
      refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
      have hpull := (volume.measurePreserving_sub_left 1).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_Ioo).mp hae1)
      filter_upwards [hpull] with t ht htIoo
      exact ht ⟨by linarith [htIoo.2], by linarith [htIoo.1]⟩
    filter_upwards [hae1, hae2, ae_deriv_antisymm_of_mem_pLaplaceCone p hp hu] with t ht1 ht2 hd
    rw [ht2, ht1, nemytskiiIntegrand_apply, nemytskiiIntegrand_apply,
      symm_contRepr_projIcc_of_mem_pLaplaceCone p hp hu t, hd]
    exact hf.even (hu_nn _) _
  have hmono : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)), s ≤ t → (h : ℝ → ℝ) s ≤ (h : ℝ → ℝ) t := by
    have hae_half : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
        x ∈ Ioo (0 : ℝ) (1 / 2) ∧
          (h : ℝ → ℝ) x = nemytskiiIntegrand p hp f u u.1 x := by
      refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (nemytskiiOp_ae_eq p q hp hq hpq hf hu u.1)] with x hx hxIoo
      exact ⟨hxIoo, hx ⟨hxIoo.1, hxIoo.2.trans (by norm_num)⟩⟩
    have hmonoU := monotoneOn_contRepr_half_of_mem_pLaplaceCone p hp hu
    filter_upwards [hae_half, ae_deriv_antitone_half_of_mem_pLaplaceCone p hp hu] with
      s ⟨hsIoo, hhs⟩ hd_anti
    filter_upwards [hae_half, ae_deriv_nonneg_half_of_mem_pLaplaceCone p hp hu, hd_anti] with
      t ⟨htIoo, hht⟩ hdt_nn hst_deriv hst
    rw [hhs, hht, nemytskiiIntegrand_apply, nemytskiiIntegrand_apply]
    have hUs : 0 ≤ contRepr p hp u (projIcc 0 1 zero_le_one s) := hu_nn _
    have hUt : 0 ≤ contRepr p hp u (projIcc 0 1 zero_le_one t) := hu_nn _
    have hUst : contRepr p hp u (projIcc 0 1 zero_le_one s) ≤
        contRepr p hp u (projIcc 0 1 zero_le_one t) :=
      hmonoU (Ioo_subset_Icc_self hsIoo) (Ioo_subset_Icc_self htIoo) hst
    have hds_nn : 0 ≤ u.1 s := hdt_nn.trans (hst_deriv hst)
    exact (hf.mono_fst (u.1 s) hUs hUt hUst).trans
      (hf.anti_snd_nonneg hUt hdt_nn hds_nn (hst_deriv hst))
  exact pLaplaceInv_mem_pLaplaceCone p q hp hq hpq h hnonneg hsymm hmono

private lemma isCompletelyContinuousOn_of_isCompactOperator {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F}
    (hT : IsCompactOperator T) : IsCompletelyContinuousOn T Set.univ := by
  refine ⟨T.continuous.continuousOn, fun B _ hB ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := hB.subset_closedBall (0 : E)
  let r : ℝ := max R₀ 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hBr : B ⊆ Metric.closedBall (0 : E) r :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  exact (hT.isCompact_closure_image_closedBall r).of_isClosed_subset isClosed_closure
    (closure_mono (image_mono hBr))

/-- **Lemma 8 (`\label{T compact}`)**: under `(H1)`, the operator $T = J_p^{-1} \circ I \circ
N_f(\cdot, (\cdot)')$ is completely continuous on the cone $K$. -/
theorem isCompletelyContinuousOn_pLaplaceNehariOp (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f : ℝ → ℝ → ℝ} (hf : HasNemytskiiH1 f) :
    IsCompletelyContinuousOn (pLaplaceNehariOp p q hp hq hpq f hf) (pLaplaceCone p hp) := by
  let P : W1p0UnitInterval p →
      W1p0UnitInterval p × Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun u ↦ (u, u.1)
  let N : W1p0UnitInterval p × Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) →
      Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun z ↦ nemytskiiOp p q hp hq hpq f hf z.1 z.2
  have hP_cont : ContinuousOn P (pLaplaceCone p hp) :=
    (continuous_id.prodMk continuous_subtype_val).continuousOn
  have hP_maps : MapsTo P (pLaplaceCone p hp) (pLaplaceCone p hp ×ˢ Set.univ) :=
    fun _ hu ↦ ⟨hu, trivial⟩
  have hP_bdd : ∀ B, B ⊆ pLaplaceCone p hp → Bornology.IsBounded B →
      Bornology.IsBounded (P '' B) := by
    intro B _ hB
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB
    refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
    rintro _ ⟨u, huB, rfl⟩
    change max ‖u‖ ‖u.1‖ ≤ R
    rw [Submodule.norm_coe u, max_self]
    exact hR u huB
  have hNP : IsCompletelyContinuousOn ((lpDualEmbedding p q hp hq hpq) ∘ (N ∘ P))
      (pLaplaceCone p hp) :=
    ((isCompletelyContinuousOn_of_isCompactOperator
      (isCompactOperator_lpDualEmbedding p q hp hq hpq)).comp_continuousOn
      ((continuousOn_nemytskiiOp p q hp hq hpq f hf).comp hP_cont hP_maps)
      (fun _ _ ↦ trivial)
      (fun B hBS hB ↦ by
        rw [image_comp]
        exact isBounded_nemytskiiOp_image p q hp hq hpq hf (hP_maps.mono_left hBS).image_subset
          (hP_bdd B hBS hB)))
  have hcomp : pLaplaceNehariOp p q hp hq hpq f hf =
      (pLaplaceHomeomorph p hp).symm ∘ ((lpDualEmbedding p q hp hq hpq) ∘ (N ∘ P)) := by
    ext u; rfl
  rw [hcomp]
  exact ContinuousOn.comp_isCompletelyContinuousOn
    ((pLaplaceHomeomorph p hp).continuous_symm.continuousOn) hNP (subset_univ _)

end Papers.arxiv_2512_05055
