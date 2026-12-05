module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki, "Classification of Lipschitz derivatives in terms
of semicontinuity and the Baire limit functions", arXiv:2509.20849 (v1),
https://arxiv.org/abs/2509.20849v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Topology.EMetricSpace.LipschitzDerivative
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Instances.Int
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Global Lipschitz Constant, Radius Approximations, and Little Lipschitz Derivative

This module formalizes Section 2 ("Lipschitz derivatives") and the finiteness and infinity loci
from Section 5 of Maslyuchenko and Wójcicki, *Classification of Lipschitz derivatives in terms of
semicontinuity and the Baire limit functions* (`arXiv:2509.20849v1`).

Extending `TauCeti.localLipschitzConstant` ($\mathrm{Lip}\, f(x)$) and `TauCeti.localLipschitzDeriv`
($\mathbb{L}\mathrm{ip}\, f(x)$) from `PaperLib.Topology.EMetricSpace.LipschitzDerivative`, we
introduce the global Lipschitz constant $\|f\|_{\mathrm{lip}}$, the open- and closed-ball radius
functionals $\mathbb{L}\mathrm{ip}^r f(x)$, $\mathrm{Lip}^r f(x)$, $\mathrm{Lip}_+^r f(x)$,
$\mathrm{Lip}_r f(x)$, and $\mathrm{lip}_r f(x)$, the little Lipschitz derivative
$\mathrm{lip}\, f(x)$, the pointwise and weakly pointwise Lipschitz predicates, and the six
finiteness and infinity loci $\mathbb{L}(f)$, $\mathbb{L}^\infty(f)$, $L(f)$, $L^\infty(f)$,
$\ell(f)$, and $\ell^\infty(f)$.

## Main declarations

- `Papers.arxiv_2509_20849.lipschitzConst`,
  `Papers.arxiv_2509_20849.lipschitzConst_le_iff`,
  `Papers.arxiv_2509_20849.lipschitzConst_lt_top_iff`,
  `Papers.arxiv_2509_20849.lipschitzConst_add_le`,
  `Papers.arxiv_2509_20849.lipschitzConst_const_smul`,
  `Papers.arxiv_2509_20849.lipschitzConst_eq_zero_iff_eq_const`,
  `Papers.arxiv_2509_20849.eq_zero_of_lipschitzConst_eq_zero_of_apply_eq_zero`: the global
  Lipschitz constant $\|f\|_{\mathrm{lip}}$ and its extended seminorm and pointed norm properties.
- `Papers.arxiv_2509_20849.localLipschitzDerivRadius`,
  `Papers.arxiv_2509_20849.bigLipRadius`,
  `Papers.arxiv_2509_20849.bigLipClosedRadius`,
  `Papers.arxiv_2509_20849.bigLipInfRadius`,
  `Papers.arxiv_2509_20849.littleLipSupRadius`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv`: auxiliary radius functionals and the little
  Lipschitz derivative $\mathrm{lip}\, f(x)$.
- `Papers.arxiv_2509_20849.localLipschitzDeriv_eq_zero_of_nhdsWithin_eq_bot`,
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_zero_of_nhdsWithin_eq_bot`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_eq_zero_of_nhdsWithin_eq_bot`,
  `Papers.arxiv_2509_20849.bigLipRadius_eq_bigLipClosedRadius_of_continuous`,
  `Papers.arxiv_2509_20849.exists_bigLipRadius_ne_bigLipClosedRadius_discrete`: isolated-point
  vanishing, normed open/closed ball agreement for continuous maps, and a discrete-metric
  counterexample.
- `Papers.arxiv_2509_20849.bigLipInfRadius_eq_iSup_bigLipClosedRadius`,
  `Papers.arxiv_2509_20849.bigLipInfRadius_eq_iSup_ball_edist_div`,
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_limsup_bigLipRadius`,
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_limsup_bigLipClosedRadius`,
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_iInf_bigLipInfRadius`,
  `Papers.arxiv_2509_20849.tendsto_bigLipInfRadius_localLipschitzConstant`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_eq_iSup_littleLipSupRadius`,
  `Papers.arxiv_2509_20849.tendsto_littleLipSupRadius_littleLipschitzDeriv`,
  `Papers.arxiv_2509_20849.littleLipSupRadius_le_bigLipInfRadius`,
  `Papers.arxiv_2509_20849.bigLipInfRadius_le_localLipschitzDerivRadius`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_le_localLipschitzConstant`: radius limit
  characterizations and comparison inequalities among the Lipschitz derivatives.
- `Papers.arxiv_2509_20849.IsPointwiseLipschitz`,
  `Papers.arxiv_2509_20849.IsWeaklyPointwiseLipschitz`,
  `Papers.arxiv_2509_20849.localLipschitzSet`,
  `Papers.arxiv_2509_20849.localLipschitzInfSet`,
  `Papers.arxiv_2509_20849.bigLipschitzSet`,
  `Papers.arxiv_2509_20849.bigLipschitzInfSet`,
  `Papers.arxiv_2509_20849.littleLipschitzSet`,
  `Papers.arxiv_2509_20849.littleLipschitzInfSet`,
  `Papers.arxiv_2509_20849.localLipschitzSet_subset_bigLipschitzSet`,
  `Papers.arxiv_2509_20849.bigLipschitzSet_subset_littleLipschitzSet`,
  `Papers.arxiv_2509_20849.littleLipschitzInfSet_subset_bigLipschitzInfSet`,
  `Papers.arxiv_2509_20849.bigLipschitzInfSet_subset_localLipschitzInfSet`: pointwise Lipschitz
  classes, finiteness and infinity loci, and their inclusion hierarchy.

## Source correspondence

- Paper: `arXiv:2509.20849v1`, Section 2 ("Lipschitz derivatives", lines 343--506) and Section 5
  (finiteness/infinity loci, lines 842--850).
- Equations and propositions: `\label{eqn:ILip_definition}`, `\label{prop:properties_Lip_lip}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_20849

open Filter Set Topology TauCeti
open scoped ENNReal NNReal

/-! ### Global Lipschitz constant -/

section LipschitzConstPseudoEMetric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The global *Lipschitz constant* $\|f\|_{\mathrm{lip}}$ of a map $f : X \to Y$, defined as the
supremum over all distinct pairs $u \neq v$ in $X$ of `edist (f u) (f v) / edist u v`. -/
def lipschitzConst (f : X → Y) : ℝ≥0∞ :=
  ⨆ (u : X) (v : X) (_ : u ≠ v), edist (f u) (f v) / edist u v

/-- The defining supremum formula for `Papers.arxiv_2509_20849.lipschitzConst`. -/
theorem lipschitzConst_def (f : X → Y) :
    lipschitzConst f = ⨆ (u : X) (v : X) (_ : u ≠ v), edist (f u) (f v) / edist u v := (rfl)

/-- The global Lipschitz constant of a `K`-Lipschitz map is at most `K`. -/
theorem lipschitzConst_le_of_lipschitzWith {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) :
    lipschitzConst f ≤ K := by
  rw [lipschitzConst_def]
  exact iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun _ ↦ ENNReal.div_le_of_le_mul (hf u v)

/-- A constant map has global Lipschitz constant `0`. -/
@[simp]
theorem lipschitzConst_const (c : Y) : lipschitzConst (fun _ : X ↦ c) = 0 :=
  nonpos_iff_eq_zero.1 (lipschitzConst_le_of_lipschitzWith (LipschitzWith.const c))

/-- The local Lipschitz derivative at any point is bounded above by the global Lipschitz
constant. -/
theorem localLipschitzDeriv_le_lipschitzConst (f : X → Y) (x : X) :
    localLipschitzDeriv f x ≤ lipschitzConst f := by
  rw [localLipschitzDeriv_def, lipschitzConst_def]
  exact (iInf₂_le 1 zero_lt_one).trans <| iSup₂_le fun u _ ↦ iSup₂_le fun v _ ↦ iSup_le fun huv ↦
    le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv le_rfl))

end LipschitzConstPseudoEMetric

section LipschitzConstMetric

variable {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]

/-- On a metric domain, the global Lipschitz constant of `f` is at most `K : ℝ≥0` if and only if
`f` is `K`-Lipschitz. -/
theorem lipschitzConst_le_iff {f : X → Y} {K : ℝ≥0} :
    lipschitzConst f ≤ K ↔ LipschitzWith K f := by
  refine ⟨fun h u v ↦ ?_, lipschitzConst_le_of_lipschitzWith⟩
  by_cases huv : u = v
  · subst huv; simp
  · have hq : edist (f u) (f v) / edist u v ≤ K :=
      (le_iSup_of_le u (le_iSup_of_le v
        (le_iSup (fun _ : u ≠ v ↦ edist (f u) (f v) / edist u v) huv))).trans h
    exact (ENNReal.div_le_iff_le_mul (Or.inl (edist_pos.2 huv).ne')
      (Or.inl (edist_ne_top u v))).1 hq

/-- On a metric domain, `Papers.arxiv_2509_20849.lipschitzConst f < ⊤` if and only if `f` is
globally `K`-Lipschitz for some `K : ℝ≥0`. -/
theorem lipschitzConst_lt_top_iff {f : X → Y} :
    lipschitzConst f < ⊤ ↔ ∃ K : ℝ≥0, LipschitzWith K f := by
  refine ⟨fun h ↦ ⟨(lipschitzConst f).toNNReal, lipschitzConst_le_iff.1 ?_⟩,
    fun ⟨_, hf⟩ ↦ (lipschitzConst_le_of_lipschitzWith hf).trans_lt ENNReal.coe_lt_top⟩
  rw [ENNReal.coe_toNNReal h.ne]

end LipschitzConstMetric

section LipschitzConstSeminormed

variable {X E : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup E]

@[simp, grind =]
theorem lipschitzConst_zero : lipschitzConst (0 : X → E) = 0 := lipschitzConst_const 0

/-- Subadditivity of `Papers.arxiv_2509_20849.lipschitzConst` on maps into a seminormed group. -/
theorem lipschitzConst_add_le (f g : X → E) :
    lipschitzConst (f + g) ≤ lipschitzConst f + lipschitzConst g := by
  rw [lipschitzConst_def]
  refine iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦ ?_
  calc
    edist ((f + g) u) ((f + g) v) / edist u v
      ≤ (edist (f u) (f v) + edist (g u) (g v)) / edist u v :=
        ENNReal.div_le_div_right (edist_add_add_le _ _ _ _) _
    _ = edist (f u) (f v) / edist u v + edist (g u) (g v) / edist u v := ENNReal.add_div
    _ ≤ lipschitzConst f + lipschitzConst g := by
        rw [lipschitzConst_def, lipschitzConst_def]
        exact add_le_add
          (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv le_rfl)))
          (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv le_rfl)))

@[simp, grind =]
theorem lipschitzConst_neg (f : X → E) : lipschitzConst (-f) = lipschitzConst f := by
  simp only [lipschitzConst_def, Pi.neg_apply, edist_neg_neg]

/-- Positive homogeneity of `Papers.arxiv_2509_20849.lipschitzConst`: scaling a map by `c` scales
its global Lipschitz constant by `‖c‖ₑ`. -/
@[simp, grind =]
theorem lipschitzConst_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : X → E) :
    lipschitzConst (c • f) = ‖c‖ₑ * lipschitzConst f := by
  simp only [lipschitzConst_def, Pi.smul_apply, edist_smul₀, ENNReal.smul_def, smul_eq_mul,
    mul_div_assoc, ENNReal.mul_iSup, eNorm_eq_nnNorm]

end LipschitzConstSeminormed

section LipschitzConstNormed

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]

/-- For a map from a metric space to a normed group, `Papers.arxiv_2509_20849.lipschitzConst f =
0` if and only if every pair of points takes the same value under `f`. -/
theorem lipschitzConst_eq_zero_iff_eq_const {f : X → E} :
    lipschitzConst f = 0 ↔ ∀ u v, f u = f v := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.coe_zero, lipschitzConst_le_iff]
  refine ⟨fun hf u v ↦ ?_, fun hf u v ↦ by simp [hf u v]⟩
  simpa only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero] using hf u v

/-- Norm definiteness of `Papers.arxiv_2509_20849.lipschitzConst` on the pointed Lipschitz space:
if `lipschitzConst f = 0` and `f a = 0` at some basepoint `a`, then `f = 0`. -/
theorem eq_zero_of_lipschitzConst_eq_zero_of_apply_eq_zero {f : X → E} {a : X}
    (hlip : lipschitzConst f = 0) (ha : f a = 0) : f = 0 := by
  ext x; rw [Pi.zero_apply, ← ha]; exact lipschitzConst_eq_zero_iff_eq_const.1 hlip x a

end LipschitzConstNormed

/-! ### Auxiliary radius functionals and the little Lipschitz derivative -/

section RadiusDefs

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

/-- The local Lipschitz radius functional $\mathbb{L}\mathrm{ip}^r f(x)$, defined as the supremum
of difference quotients `edist (f u) (f v) / edist u v` over distinct points `u, v` in the open
ball `Metric.ball x r`. -/
def localLipschitzDerivRadius (f : X → Y) (r : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ (u ∈ Metric.ball x r) (v ∈ Metric.ball x r) (_ : u ≠ v), edist (f u) (f v) / edist u v

theorem localLipschitzDerivRadius_def (f : X → Y) (r : ℝ) (x : X) :
    localLipschitzDerivRadius f r x =
      ⨆ (u ∈ Metric.ball x r) (v ∈ Metric.ball x r) (_ : u ≠ v), edist (f u) (f v) / edist u v :=
  (rfl)

/-- `Papers.arxiv_2509_20849.localLipschitzDerivRadius f r x` equals the global Lipschitz
constant of the restriction `(Metric.ball x r).domRestrict f`. -/
theorem localLipschitzDerivRadius_eq_lipschitzConst_restrict (f : X → Y) (r : ℝ) (x : X) :
    localLipschitzDerivRadius f r x = lipschitzConst ((Metric.ball x r).domRestrict f) := by
  rw [localLipschitzDerivRadius_def, lipschitzConst_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_
    have huv' : (⟨u, hu⟩ : Metric.ball x r) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
    exact le_iSup_of_le ⟨u, hu⟩ (le_iSup_of_le ⟨v, hv⟩ (le_iSup_of_le huv' le_rfl))
  · refine iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦ ?_
    exact le_iSup₂_of_le u.1 u.2
      (le_iSup₂_of_le v.1 v.2 (le_iSup_of_le (fun h ↦ huv (Subtype.ext h)) le_rfl))

@[simp]
theorem localLipschitzDerivRadius_const (c : Y) (r : ℝ) (x : X) :
    localLipschitzDerivRadius (fun _ : X ↦ c) r x = 0 := by
  rw [localLipschitzDerivRadius_eq_lipschitzConst_restrict]; exact lipschitzConst_const c

/-- The local Lipschitz derivative is the infimum of
`Papers.arxiv_2509_20849.localLipschitzDerivRadius f r x` over all positive radii `r > 0`. -/
theorem localLipschitzDeriv_eq_iInf_localLipschitzDerivRadius (f : X → Y) (x : X) :
    localLipschitzDeriv f x = ⨅ (r : ℝ) (_ : 0 < r), localLipschitzDerivRadius f r x :=
  localLipschitzDeriv_eq_iInf_ball f x

/-- The open-ball radius functional $\mathrm{Lip}^r f(x) = \sup_{u \in B(x, r)} d(f(u), f(x)) / r$.
For $r \le 0$, the ball `Metric.ball x r` is empty so this supremum equals `0`. -/
def bigLipRadius (f : X → Y) (r : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ (u ∈ Metric.ball x r), edist (f u) (f x) / ENNReal.ofReal r

theorem bigLipRadius_def (f : X → Y) (r : ℝ) (x : X) :
    bigLipRadius f r x = ⨆ (u ∈ Metric.ball x r), edist (f u) (f x) / ENNReal.ofReal r := (rfl)

@[simp]
theorem bigLipRadius_const (c : Y) (r : ℝ) (x : X) : bigLipRadius (fun _ : X ↦ c) r x = 0 := by
  simp [bigLipRadius_def]

/-- For nonpositive radii `r ≤ 0`, `Papers.arxiv_2509_20849.bigLipRadius f r x = 0`. -/
theorem bigLipRadius_of_nonpos {r : ℝ} (hr : r ≤ 0) (f : X → Y) (x : X) :
    bigLipRadius f r x = 0 := by
  simp [bigLipRadius_def, Metric.ball_eq_empty.2 hr]

/-- The closed-ball radius functional
$\mathrm{Lip}_+^r f(x) = \sup_{u \in B[x, r]} d(f(u), f(x)) / r$. -/
def bigLipClosedRadius (f : X → Y) (r : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ (u ∈ Metric.closedBall x r), edist (f u) (f x) / ENNReal.ofReal r

theorem bigLipClosedRadius_def (f : X → Y) (r : ℝ) (x : X) :
    bigLipClosedRadius f r x =
      ⨆ (u ∈ Metric.closedBall x r), edist (f u) (f x) / ENNReal.ofReal r := (rfl)

@[simp]
theorem bigLipClosedRadius_const (c : Y) (r : ℝ) (x : X) :
    bigLipClosedRadius (fun _ : X ↦ c) r x = 0 := by simp [bigLipClosedRadius_def]

/-- Since `Metric.ball x r ⊆ Metric.closedBall x r`, the open-ball radius functional is at most the
closed-ball radius functional. -/
theorem bigLipRadius_le_bigLipClosedRadius (f : X → Y) (r : ℝ) (x : X) :
    bigLipRadius f r x ≤ bigLipClosedRadius f r x := by
  rw [bigLipRadius_def, bigLipClosedRadius_def]; exact biSup_mono Metric.ball_subset_closedBall

/-- The upper-envelope radius functional
$\mathrm{Lip}_r f(x) = \sup_{0 < \rho < r} \mathrm{Lip}^\rho f(x)$. -/
def bigLipInfRadius (f : X → Y) (r : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), bigLipRadius f ρ x

theorem bigLipInfRadius_def (f : X → Y) (r : ℝ) (x : X) :
    bigLipInfRadius f r x = ⨆ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), bigLipRadius f ρ x := (rfl)

@[simp]
theorem bigLipInfRadius_const (c : Y) (r : ℝ) (x : X) :
    bigLipInfRadius (fun _ : X ↦ c) r x = 0 := by simp [bigLipInfRadius_def]

/-- The lower-envelope radius functional
$\mathrm{lip}_r f(x) = \inf_{0 < \rho < r} \mathrm{Lip}^\rho f(x)$. -/
def littleLipSupRadius (f : X → Y) (r : ℝ) (x : X) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), bigLipRadius f ρ x

theorem littleLipSupRadius_def (f : X → Y) (r : ℝ) (x : X) :
    littleLipSupRadius f r x = ⨅ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), bigLipRadius f ρ x := (rfl)

/-- For `r > 0`, a constant map has lower-envelope radius functional `0`. -/
theorem littleLipSupRadius_const {r : ℝ} (hr : 0 < r) (c : Y) (x : X) :
    littleLipSupRadius (fun _ : X ↦ c) r x = 0 := by
  rw [littleLipSupRadius_def, ← nonpos_iff_eq_zero]
  exact (iInf₂_le (r / 2) (half_pos hr)).trans ((iInf_le _ (half_lt_self hr)).trans (by simp))

@[simp]
theorem littleLipSupRadius_const_one (c : Y) (x : X) :
    littleLipSupRadius (fun _ : X ↦ c) 1 x = 0 := littleLipSupRadius_const zero_lt_one c x

/-- The *little Lipschitz derivative* $\mathrm{lip}\, f(x)$, defined as the lower limit as
$r \to 0^+$ of $\mathrm{Lip}^r f(x)$. -/
def littleLipschitzDeriv (f : X → Y) (x : X) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ bigLipRadius f r x) (𝓝[>] 0)

/-- The defining lower-limit formula for `Papers.arxiv_2509_20849.littleLipschitzDeriv`. -/
theorem littleLipschitzDeriv_def (f : X → Y) (x : X) :
    littleLipschitzDeriv f x = liminf (fun r : ℝ ↦ bigLipRadius f r x) (𝓝[>] 0) := (rfl)

@[simp]
theorem littleLipschitzDeriv_const (c : Y) (x : X) :
    littleLipschitzDeriv (fun _ : X ↦ c) x = 0 := by
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  simp [littleLipschitzDeriv_def]

end RadiusDefs

/-! ### Isolated points -/

section IsolatedPointsPseudoEMetric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- At an isolated point (`𝓝[≠] x = ⊥`) of an extended pseudometric domain, the big Lipschitz
derivative is `0`. -/
theorem localLipschitzConstant_eq_zero_of_nhdsWithin_eq_bot {x : X} (hx : 𝓝[≠] x = ⊥)
    (f : X → Y) : localLipschitzConstant f x = 0 := by simp [localLipschitzConstant_def, hx]

/-- At an isolated point (`IsOpen {x}`) of an extended pseudometric domain, the big Lipschitz
derivative is `0`. -/
theorem localLipschitzConstant_eq_zero_of_isOpen_singleton {x : X} (hx : IsOpen ({x} : Set X))
    (f : X → Y) : localLipschitzConstant f x = 0 :=
  localLipschitzConstant_eq_zero_of_nhdsWithin_eq_bot
    ((isOpen_singleton_iff_punctured_nhds x).1 hx) f

end IsolatedPointsPseudoEMetric

section IsolatedPointsMetric

variable {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]

/-- At an isolated point (`𝓝[≠] x = ⊥`) of a metric domain, the local Lipschitz derivative is
`0`. -/
theorem localLipschitzDeriv_eq_zero_of_nhdsWithin_eq_bot {x : X} (hx : 𝓝[≠] x = ⊥) (f : X → Y) :
    localLipschitzDeriv f x = 0 := by
  rcases Metric.isOpen_iff.1 ((isOpen_singleton_iff_punctured_nhds x).2 hx) x rfl with ⟨r, hr, hs⟩
  rw [localLipschitzDeriv_eq_iInf_localLipschitzDerivRadius, ← nonpos_iff_eq_zero]
  refine (iInf₂_le r hr).trans ?_
  rw [localLipschitzDerivRadius_def]
  exact iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦
    False.elim (huv ((mem_singleton_iff.1 (hs hu)).trans (mem_singleton_iff.1 (hs hv)).symm))

/-- At an isolated point (`IsOpen {x}`) of a metric domain, the local Lipschitz derivative is
`0`. -/
theorem localLipschitzDeriv_eq_zero_of_isOpen_singleton {x : X} (hx : IsOpen ({x} : Set X))
    (f : X → Y) : localLipschitzDeriv f x = 0 :=
  localLipschitzDeriv_eq_zero_of_nhdsWithin_eq_bot ((isOpen_singleton_iff_punctured_nhds x).1 hx) f

/-- At an isolated point (`𝓝[≠] x = ⊥`) of a metric domain, the little Lipschitz derivative is
`0`. -/
theorem littleLipschitzDeriv_eq_zero_of_nhdsWithin_eq_bot {x : X} (hx : 𝓝[≠] x = ⊥) (f : X → Y) :
    littleLipschitzDeriv f x = 0 := by
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  rcases Metric.isOpen_iff.1 ((isOpen_singleton_iff_punctured_nhds x).2 hx) x rfl with ⟨ε, hε, hs⟩
  rw [littleLipschitzDeriv_def]
  have hev : (fun r : ℝ ↦ bigLipRadius f r x) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r ⟨_, hrε⟩
    rw [bigLipRadius_def, ← nonpos_iff_eq_zero]
    refine iSup₂_le fun u hu ↦ ?_
    rw [mem_singleton_iff.1 (hs (Metric.ball_subset_ball hrε.le hu))]; simp
  rw [liminf_congr hev, liminf_const]

/-- At an isolated point (`IsOpen {x}`) of a metric domain, the little Lipschitz derivative is
`0`. -/
theorem littleLipschitzDeriv_eq_zero_of_isOpen_singleton {x : X} (hx : IsOpen ({x} : Set X))
    (f : X → Y) : littleLipschitzDeriv f x = 0 :=
  littleLipschitzDeriv_eq_zero_of_nhdsWithin_eq_bot ((isOpen_singleton_iff_punctured_nhds x).1 hx) f

end IsolatedPointsMetric

/-! ### Open-ball vs. closed-ball radius functionals -/

section OpenVsClosedBall

/-- On a real normed space,
`Papers.arxiv_2509_20849.bigLipRadius f r x = Papers.arxiv_2509_20849.bigLipClosedRadius f r x`
for every continuous map `f` and every positive radius `r > 0`. -/
theorem bigLipRadius_eq_bigLipClosedRadius_of_continuous {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoEMetricSpace Y] {f : E → Y}
    (hf : Continuous f) {r : ℝ} (hr : 0 < r) (x : E) :
    bigLipRadius f r x = bigLipClosedRadius f r x := by
  refine le_antisymm (bigLipRadius_le_bigLipClosedRadius f r x) ?_
  rw [bigLipClosedRadius_def]
  refine iSup₂_le fun u hu ↦ ?_
  have hcl : u ∈ closure (Metric.ball x r) := by rwa [closure_ball x hr.ne']
  have hcont : Continuous fun z : E ↦ edist (f z) (f x) / ENNReal.ofReal r :=
    (ENNReal.continuous_div_const (ENNReal.ofReal r) (ENNReal.ofReal_pos.2 hr).ne').comp
      (hf.edist continuous_const)
  refine (isClosed_le hcont continuous_const).closure_subset_iff.2 (fun z hz ↦ ?_) hcl
  rw [mem_ofPred_eq, bigLipRadius_def]
  exact le_iSup₂_of_le z hz le_rfl

/-- On the discrete metric space `ℤ`, there exists a nonconstant function `f : ℤ → ℝ` such that
`Papers.arxiv_2509_20849.bigLipRadius f 1 0 = 0 ≠ 1 =
Papers.arxiv_2509_20849.bigLipClosedRadius f 1 0`. -/
theorem exists_bigLipRadius_ne_bigLipClosedRadius_discrete :
    ∃ f : ℤ → ℝ, Function.Injective f ∧
      bigLipRadius f 1 0 = 0 ∧ bigLipClosedRadius f 1 0 = 1 ∧
      bigLipRadius f 1 0 ≠ bigLipClosedRadius f 1 0 := by
  have h0 : bigLipRadius (fun n : ℤ ↦ (n : ℝ)) 1 0 = 0 := by
    rw [bigLipRadius_def, ← nonpos_iff_eq_zero]
    refine iSup₂_le fun n hn ↦ ?_
    have hn0 : n = 0 := by
      rw [Metric.mem_ball, Int.dist_eq] at hn
      have h2 : |n| < 1 := by exact_mod_cast (by simpa using hn : |(n : ℝ)| < 1)
      have h3 := abs_lt.1 h2
      omega
    simp [hn0]
  have h1 : bigLipClosedRadius (fun n : ℤ ↦ (n : ℝ)) 1 0 = 1 := by
    rw [bigLipClosedRadius_def]
    refine le_antisymm (iSup₂_le fun n hn ↦ ?_) ?_
    · rw [Metric.mem_closedBall, Int.dist_eq, Int.cast_zero, sub_zero] at hn
      rw [ENNReal.ofReal_one, div_one, edist_dist, Real.dist_eq, Int.cast_zero, sub_zero]
      simpa using ENNReal.ofReal_le_ofReal hn
    · have hmem : (1 : ℤ) ∈ Metric.closedBall (0 : ℤ) 1 := by simp [Metric.mem_closedBall]
      exact (by simp [edist_dist] : (1 : ℝ≥0∞) ≤ _).trans (le_iSup₂_of_le (1 : ℤ) hmem le_rfl)
  exact ⟨fun n : ℤ ↦ (n : ℝ), Int.cast_injective, h0, h1, by simp [h0, h1]⟩

end OpenVsClosedBall

/-! ### Equivalence of open-ball, closed-ball, and quotient suprema -/

section Proposition21PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

private theorem iSup_Ioo_eq {g : ℝ → ℝ≥0∞} {r : ℝ} :
    (⨆ ρ ∈ Ioo 0 r, g ρ) = ⨆ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), g ρ :=
  le_antisymm
    (iSup₂_le fun ρ ⟨h0, hlt⟩ ↦ le_iSup_of_le ρ (le_iSup_of_le h0 (le_iSup_of_le hlt le_rfl)))
    (iSup_le fun ρ ↦ iSup_le fun h0 ↦ iSup_le fun hlt ↦ le_iSup₂_of_le ρ ⟨h0, hlt⟩ le_rfl)

private theorem ofReal_mul_bigLipClosedRadius_le {f : X → Y} {x : X} {ρ r : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r) :
    ENNReal.ofReal ρ * bigLipClosedRadius f ρ x ≤ ENNReal.ofReal r * bigLipRadius f r x := by
  have hr : 0 < r := hρ.trans hρr
  have hρ0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ).ne'
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  rw [bigLipClosedRadius_def, bigLipRadius_def, ENNReal.mul_iSup, ENNReal.mul_iSup]
  refine iSup_le fun u ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hu ↦ le_iSup_of_le u ?_
  rw [ENNReal.mul_iSup]
  refine le_iSup_of_le (Metric.closedBall_subset_ball hρr hu) ?_
  rw [ENNReal.mul_div_cancel hρ0 ENNReal.ofReal_ne_top,
    ENNReal.mul_div_cancel hr0 ENNReal.ofReal_ne_top]

/-- On a pseudometric domain, the upper-envelope radius functional
`Papers.arxiv_2509_20849.bigLipInfRadius f r x` equals the supremum over `0 < ρ < r` of
`Papers.arxiv_2509_20849.bigLipClosedRadius f ρ x`. -/
theorem bigLipInfRadius_eq_iSup_bigLipClosedRadius (f : X → Y) (r : ℝ) (x : X) :
    bigLipInfRadius f r x = ⨆ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), bigLipClosedRadius f ρ x := by
  refine le_antisymm ?_ ?_
  · rw [bigLipInfRadius_def]
    exact iSup_mono fun ρ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
      bigLipRadius_le_bigLipClosedRadius f ρ x
  · refine iSup_le fun ρ₁ ↦ iSup_le fun hρ₁ ↦ iSup_le fun hρ₁r ↦ ?_
    by_contra! hlt
    by_cases htop : bigLipInfRadius f r x = ⊤
    · rw [htop] at hlt; exact not_top_lt hlt
    obtain ⟨c, hαc, hcψ⟩ := exists_between hlt
    have hc_ne_top : c ≠ ⊤ := ne_top_of_lt hcψ
    let a : ℝ := (bigLipInfRadius f r x).toReal
    have ha_nonneg : 0 ≤ a := ENNReal.toReal_nonneg
    have hgap : 0 < ρ₁ * (c.toReal - a) :=
      mul_pos hρ₁ (sub_pos.2 (ENNReal.toReal_strict_mono hc_ne_top hαc))
    let δ : ℝ := min ((r - ρ₁) / 2) (ρ₁ * (c.toReal - a) / (a + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.2 hρ₁r)) (div_pos hgap (by positivity))
    let ρ' : ℝ := ρ₁ + δ
    have hρ₁_lt_ρ' : ρ₁ < ρ' := lt_add_of_pos_right ρ₁ hδ_pos
    have hρ'_lt_r : ρ' < r := by
      have hle : δ ≤ (r - ρ₁) / 2 := min_le_left _ _
      linarith
    have hρ'_pos : 0 < ρ' := hρ₁.trans hρ₁_lt_ρ'
    have hφ_le_α : bigLipRadius f ρ' x ≤ bigLipInfRadius f r x := by
      rw [bigLipInfRadius_def]
      exact le_iSup_of_le ρ' (le_iSup_of_le hρ'_pos (le_iSup_of_le hρ'_lt_r le_rfl))
    have hscale : ENNReal.ofReal ρ₁ * c ≤ ENNReal.ofReal ρ' * bigLipInfRadius f r x :=
      (mul_le_mul_right hcψ.le _).trans
        ((ofReal_mul_bigLipClosedRadius_le hρ₁ hρ₁_lt_ρ').trans (mul_le_mul_right hφ_le_α _))
    have hscale_real : ρ₁ * c.toReal ≤ ρ' * a := by
      have h1 : ENNReal.ofReal (ρ₁ * c.toReal) ≤ ENNReal.ofReal (ρ' * a) := by
        rw [ENNReal.ofReal_mul hρ₁.le, ENNReal.ofReal_mul hρ'_pos.le,
          ENNReal.ofReal_toReal hc_ne_top, ENNReal.ofReal_toReal htop]
        exact hscale
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hρ'_pos.le ha_nonneg)).1 h1
    have hδ_mul : δ * (a + 1) ≤ ρ₁ * (c.toReal - a) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < a + 1)).1 (min_le_right _ _)
    have hδa : δ * a < δ * (a + 1) := by nlinarith
    linarith

end Proposition21PseudoMetric

section Proposition21Metric

variable {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]

/-- On a metric domain, `Papers.arxiv_2509_20849.bigLipInfRadius f r x` equals the supremum of
difference quotients `edist (f u) (f x) / edist u x` over the punctured ball
`Metric.ball x r \ {x}`. -/
theorem bigLipInfRadius_eq_iSup_ball_edist_div (f : X → Y) (r : ℝ) (x : X) :
    bigLipInfRadius f r x =
      ⨆ u ∈ Metric.ball x r \ {x}, edist (f u) (f x) / edist u x := by
  rw [bigLipInfRadius_eq_iSup_bigLipClosedRadius f r x]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ρ ↦ iSup_le fun hρ ↦ iSup_le fun hρr ↦ ?_
    rw [bigLipClosedRadius_def]
    refine iSup₂_le fun u hu ↦ ?_
    by_cases hux : u = x
    · subst hux; simp
    · have hed_le : edist u x ≤ ENNReal.ofReal ρ := by
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.1 hu)
      exact (ENNReal.div_le_div_left hed_le _).trans
        (le_iSup₂_of_le u ⟨Metric.closedBall_subset_ball hρr hu, hux⟩ le_rfl)
  · refine iSup₂_le fun u ⟨hu_ball, hux⟩ ↦ ?_
    refine le_iSup_of_le (dist u x) (le_iSup_of_le (dist_pos.2 hux)
      (le_iSup_of_le (Metric.mem_ball.1 hu_ball) ?_))
    rw [bigLipClosedRadius_def, ← edist_dist]
    exact le_iSup₂_of_le u (Metric.mem_closedBall.2 le_rfl) le_rfl

/-- On a metric domain, the big Lipschitz derivative `TauCeti.localLipschitzConstant f x` equals
`limsup_{r → 0⁺} Papers.arxiv_2509_20849.bigLipRadius f r x` at every point `x` (including both
non-isolated and isolated points). -/
theorem localLipschitzConstant_eq_limsup_bigLipRadius (f : X → Y) (x : X) :
    localLipschitzConstant f x = limsup (fun r : ℝ ↦ bigLipRadius f r x) (𝓝[>] 0) := by
  have hb_ball := Metric.nhdsWithin_basis_ball (x := x) (s := ({x} : Set X)ᶜ)
  have hb_gt := nhdsGT_basis (0 : ℝ)
  rw [localLipschitzConstant_def, hb_ball.limsup_eq_iInf_iSup, hb_gt.limsup_eq_iInf_iSup]
  refine iInf_congr fun r ↦ iInf_congr fun _ ↦ ?_
  rw [iSup_Ioo_eq, ← bigLipInfRadius_def, bigLipInfRadius_eq_iSup_ball_edist_div f r x]
  rfl

/-- On a metric domain, the big Lipschitz derivative `TauCeti.localLipschitzConstant f x` equals
`limsup_{r → 0⁺} Papers.arxiv_2509_20849.bigLipClosedRadius f r x` at every point `x`. -/
theorem localLipschitzConstant_eq_limsup_bigLipClosedRadius (f : X → Y) (x : X) :
    localLipschitzConstant f x = limsup (fun r : ℝ ↦ bigLipClosedRadius f r x) (𝓝[>] 0) := by
  rw [localLipschitzConstant_eq_limsup_bigLipRadius]
  have hb_gt := nhdsGT_basis (0 : ℝ)
  rw [hb_gt.limsup_eq_iInf_iSup, hb_gt.limsup_eq_iInf_iSup]
  refine iInf_congr fun r ↦ iInf_congr fun _ ↦ ?_
  rw [iSup_Ioo_eq, iSup_Ioo_eq, ← bigLipInfRadius_def,
    bigLipInfRadius_eq_iSup_bigLipClosedRadius f r x]

end Proposition21Metric

/-! ### Monotonicity, limit characterizations, and comparison inequalities -/

section MonotonicityAndLimits

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

/-- `Papers.arxiv_2509_20849.bigLipInfRadius f r x` is monotone in the radius `r`. -/
theorem bigLipInfRadius_mono {r r' : ℝ} (hrr' : r ≤ r') (f : X → Y) (x : X) :
    bigLipInfRadius f r x ≤ bigLipInfRadius f r' x := by
  rw [bigLipInfRadius_def, bigLipInfRadius_def]
  exact iSup_mono fun ρ ↦ iSup_mono fun _ ↦ iSup_le fun hρr ↦
    le_iSup_of_le (lt_of_lt_of_le hρr hrr') le_rfl

/-- `Papers.arxiv_2509_20849.littleLipSupRadius f r x` is antitone in the radius `r`. -/
theorem littleLipSupRadius_anti {r r' : ℝ} (hrr' : r ≤ r') (f : X → Y) (x : X) :
    littleLipSupRadius f r' x ≤ littleLipSupRadius f r x := by
  rw [littleLipSupRadius_def, littleLipSupRadius_def]
  exact iInf_mono fun ρ ↦ iInf_mono fun _ ↦ le_iInf fun hρr ↦
    iInf_le _ (lt_of_lt_of_le hρr hrr')

/-- `Papers.arxiv_2509_20849.littleLipschitzDeriv f x` is the supremum over `r > 0` of
`Papers.arxiv_2509_20849.littleLipSupRadius f r x`. -/
theorem littleLipschitzDeriv_eq_iSup_littleLipSupRadius (f : X → Y) (x : X) :
    littleLipschitzDeriv f x = ⨆ (r : ℝ) (_ : 0 < r), littleLipSupRadius f r x := by
  have hb_gt := nhdsGT_basis (0 : ℝ)
  rw [littleLipschitzDeriv_def, hb_gt.liminf_eq_iSup_iInf]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  rw [littleLipSupRadius_def]
  exact le_antisymm
    (le_iInf fun ρ ↦ le_iInf fun h0 ↦ le_iInf fun hlt ↦ iInf₂_le ρ ⟨h0, hlt⟩)
    (le_iInf₂ fun ρ ⟨h0, hlt⟩ ↦ iInf_le_of_le ρ (iInf_le_of_le h0 (iInf_le _ hlt)))

/-- As `r → 0⁺`, `Papers.arxiv_2509_20849.littleLipSupRadius f r x` converges monotonically to
`Papers.arxiv_2509_20849.littleLipschitzDeriv f x`. -/
theorem tendsto_littleLipSupRadius_littleLipschitzDeriv (f : X → Y) (x : X) :
    Tendsto (fun r : ℝ ↦ littleLipSupRadius f r x) (𝓝[>] 0) (𝓝 (littleLipschitzDeriv f x)) := by
  rw [littleLipschitzDeriv_eq_iSup_littleLipSupRadius]
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_iSup_iff.1 hb with ⟨r₀, hr₀⟩
    rcases lt_iSup_iff.1 hr₀ with ⟨hr₀_pos, hlt⟩
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r ⟨_, hrr₀⟩
    exact hlt.trans_le (littleLipSupRadius_anti hrr₀.le f x)
  · filter_upwards [self_mem_nhdsWithin] with r (hr_pos : 0 < r)
    exact (le_iSup₂_of_le r hr_pos le_rfl).trans_lt hb

/-- `Papers.arxiv_2509_20849.littleLipschitzDeriv f x` equals the countable supremum over `n : ℕ`
of `Papers.arxiv_2509_20849.littleLipSupRadius f (1 / (n + 1 : ℝ)) x`. -/
theorem littleLipschitzDeriv_eq_iSup_nat_littleLipSupRadius (f : X → Y) (x : X) :
    littleLipschitzDeriv f x = ⨆ n : ℕ, littleLipSupRadius f (1 / (n + 1 : ℝ)) x := by
  rw [littleLipschitzDeriv_eq_iSup_littleLipSupRadius]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_)
    (iSup_le fun n ↦ le_iSup₂_of_le (1 / (n + 1 : ℝ)) (by positivity) le_rfl)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  have h1 : 1 < (n : ℝ) * r := (div_lt_iff₀ hr).1 hn
  have hinv : 1 / (n + 1 : ℝ) ≤ r := (div_le_iff₀ (by positivity)).2 (by linarith)
  exact (littleLipSupRadius_anti hinv f x).trans
    (le_iSup (fun n : ℕ ↦ littleLipSupRadius f (1 / (n + 1 : ℝ)) x) n)

/-- For every positive radius `r > 0`, `Papers.arxiv_2509_20849.littleLipSupRadius f r x ≤
Papers.arxiv_2509_20849.bigLipInfRadius f r x`. -/
theorem littleLipSupRadius_le_bigLipInfRadius {r : ℝ} (hr : 0 < r) (f : X → Y) (x : X) :
    littleLipSupRadius f r x ≤ bigLipInfRadius f r x := by
  rw [littleLipSupRadius_def, bigLipInfRadius_def]
  exact (iInf₂_le (r / 2) (half_pos hr)).trans ((iInf_le _ (half_lt_self hr)).trans
    (le_iSup_of_le (r / 2) (le_iSup_of_le (half_pos hr) (le_iSup_of_le (half_lt_self hr) le_rfl))))

end MonotonicityAndLimits

section MetricLimitsAndComparisons

variable {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]

/-- On a metric domain, `TauCeti.localLipschitzConstant f x` is the infimum over `r > 0` of
`Papers.arxiv_2509_20849.bigLipInfRadius f r x`. -/
theorem localLipschitzConstant_eq_iInf_bigLipInfRadius (f : X → Y) (x : X) :
    localLipschitzConstant f x = ⨅ (r : ℝ) (_ : 0 < r), bigLipInfRadius f r x := by
  rw [localLipschitzConstant_eq_limsup_bigLipRadius, (nhdsGT_basis (0 : ℝ)).limsup_eq_iInf_iSup]
  refine iInf_congr fun r ↦ iInf_congr fun _ ↦ ?_
  rw [iSup_Ioo_eq, ← bigLipInfRadius_def]

/-- On a metric domain, as `r → 0⁺`, `Papers.arxiv_2509_20849.bigLipInfRadius f r x` converges
monotonically to `TauCeti.localLipschitzConstant f x`. -/
theorem tendsto_bigLipInfRadius_localLipschitzConstant (f : X → Y) (x : X) :
    Tendsto (fun r : ℝ ↦ bigLipInfRadius f r x) (𝓝[>] 0) (𝓝 (localLipschitzConstant f x)) := by
  rw [localLipschitzConstant_eq_iInf_bigLipInfRadius]
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using hb.trans_le (iInf₂_le r hr)
  · rcases iInf_lt_iff.1 hb with ⟨r₀, hr₀⟩
    rcases iInf_lt_iff.1 hr₀ with ⟨hr₀_pos, hlt⟩
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r ⟨_, hrr₀⟩
    exact (bigLipInfRadius_mono hrr₀.le f x).trans_lt hlt

/-- On a metric domain, `TauCeti.localLipschitzConstant f x` equals the countable infimum over
`n : ℕ` of `Papers.arxiv_2509_20849.bigLipInfRadius f (1 / (n + 1 : ℝ)) x`. -/
theorem localLipschitzConstant_eq_iInf_nat_bigLipInfRadius (f : X → Y) (x : X) :
    localLipschitzConstant f x = ⨅ n : ℕ, bigLipInfRadius f (1 / (n + 1 : ℝ)) x := by
  rw [localLipschitzConstant_eq_iInf_bigLipInfRadius]
  refine le_antisymm (le_iInf fun n ↦ iInf₂_le (1 / (n + 1 : ℝ)) (by positivity))
    (le_iInf₂ fun r hr ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  have h1 : 1 < (n : ℝ) * r := (div_lt_iff₀ hr).1 hn
  have hinv : 1 / (n + 1 : ℝ) ≤ r := (div_le_iff₀ (by positivity)).2 (by linarith)
  exact (iInf_le (fun n : ℕ ↦ bigLipInfRadius f (1 / (n + 1 : ℝ)) x) n).trans
    (bigLipInfRadius_mono hinv f x)

/-- On a metric domain, for every `r > 0`, `Papers.arxiv_2509_20849.bigLipInfRadius f r x ≤
Papers.arxiv_2509_20849.localLipschitzDerivRadius f r x`. -/
theorem bigLipInfRadius_le_localLipschitzDerivRadius {r : ℝ} (hr : 0 < r) (f : X → Y) (x : X) :
    bigLipInfRadius f r x ≤ localLipschitzDerivRadius f r x := by
  rw [bigLipInfRadius_eq_iSup_ball_edist_div f r x, localLipschitzDerivRadius_def]
  exact iSup₂_le fun u ⟨hu_ball, hux⟩ ↦ le_iSup₂_of_le u hu_ball
    (le_iSup₂_of_le x (Metric.mem_ball_self hr) (le_iSup_of_le hux le_rfl))

/-- On a metric domain, `Papers.arxiv_2509_20849.littleLipschitzDeriv f x ≤
TauCeti.localLipschitzConstant f x` at every point `x`. -/
theorem littleLipschitzDeriv_le_localLipschitzConstant (f : X → Y) (x : X) :
    littleLipschitzDeriv f x ≤ localLipschitzConstant f x := by
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  rw [littleLipschitzDeriv_def, localLipschitzConstant_eq_limsup_bigLipRadius]
  exact liminf_le_limsup

end MetricLimitsAndComparisons

/-! ### Pointwise Lipschitz classes and finiteness/infinity loci -/

section PointwiseClassesPseudoEMetric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- A map `f : X → Y` is *pointwise Lipschitz* if `TauCeti.localLipschitzConstant f x < ⊤` at every
point `x`. -/
def IsPointwiseLipschitz (f : X → Y) : Prop := ∀ x, localLipschitzConstant f x < ⊤

theorem isPointwiseLipschitz_def (f : X → Y) :
    IsPointwiseLipschitz f = ∀ x, localLipschitzConstant f x < ⊤ := (rfl)

@[simp, grind =]
theorem isPointwiseLipschitz_iff {f : X → Y} :
    IsPointwiseLipschitz f ↔ ∀ x, localLipschitzConstant f x < ⊤ := by
  rw [isPointwiseLipschitz_def]

/-- Every locally Lipschitz map is pointwise Lipschitz. -/
theorem isPointwiseLipschitz_of_locallyLipschitz {f : X → Y} (hf : LocallyLipschitz f) :
    IsPointwiseLipschitz f := fun x ↦
  (localLipschitzConstant_le_localLipschitzDeriv f x).trans_lt
    (locallyLipschitz_iff_forall_localLipschitzDeriv_lt_top.1 hf x)

/-- The finiteness locus $\mathbb{L}(f) = \{x \in X \mid \mathbb{L}\mathrm{ip}\, f(x) < \infty\}$
of the local Lipschitz derivative. -/
def localLipschitzSet (f : X → Y) : Set X := {x | localLipschitzDeriv f x < ⊤}

theorem localLipschitzSet_def (f : X → Y) :
    localLipschitzSet f = {x | localLipschitzDeriv f x < ⊤} := (rfl)

@[simp, grind =]
theorem mem_localLipschitzSet {f : X → Y} {x : X} :
    x ∈ localLipschitzSet f ↔ localLipschitzDeriv f x < ⊤ := by
  rw [localLipschitzSet_def, mem_ofPred_eq]

/-- The infinity locus $\mathbb{L}^\infty(f) = \{x \in X \mid \mathbb{L}\mathrm{ip}\, f(x) =
\infty\}$ of the local Lipschitz derivative. -/
def localLipschitzInfSet (f : X → Y) : Set X := {x | localLipschitzDeriv f x = ⊤}

theorem localLipschitzInfSet_def (f : X → Y) :
    localLipschitzInfSet f = {x | localLipschitzDeriv f x = ⊤} := (rfl)

@[simp, grind =]
theorem mem_localLipschitzInfSet {f : X → Y} {x : X} :
    x ∈ localLipschitzInfSet f ↔ localLipschitzDeriv f x = ⊤ := by
  rw [localLipschitzInfSet_def, mem_ofPred_eq]

/-- `Papers.arxiv_2509_20849.localLipschitzInfSet f` is the set complement of
`Papers.arxiv_2509_20849.localLipschitzSet f`. -/
theorem localLipschitzInfSet_eq_compl (f : X → Y) :
    localLipschitzInfSet f = (localLipschitzSet f)ᶜ := by ext x; simp [lt_top_iff_ne_top]

/-- The finiteness locus $L(f) = \{x \in X \mid \mathrm{Lip}\, f(x) < \infty\}$ of the big
Lipschitz derivative. -/
def bigLipschitzSet (f : X → Y) : Set X := {x | localLipschitzConstant f x < ⊤}

theorem bigLipschitzSet_def (f : X → Y) :
    bigLipschitzSet f = {x | localLipschitzConstant f x < ⊤} := (rfl)

@[simp, grind =]
theorem mem_bigLipschitzSet {f : X → Y} {x : X} :
    x ∈ bigLipschitzSet f ↔ localLipschitzConstant f x < ⊤ := by
  rw [bigLipschitzSet_def, mem_ofPred_eq]

/-- The infinity locus $L^\infty(f) = \{x \in X \mid \mathrm{Lip}\, f(x) = \infty\}$ of the big
Lipschitz derivative. -/
def bigLipschitzInfSet (f : X → Y) : Set X := {x | localLipschitzConstant f x = ⊤}

theorem bigLipschitzInfSet_def (f : X → Y) :
    bigLipschitzInfSet f = {x | localLipschitzConstant f x = ⊤} := (rfl)

@[simp, grind =]
theorem mem_bigLipschitzInfSet {f : X → Y} {x : X} :
    x ∈ bigLipschitzInfSet f ↔ localLipschitzConstant f x = ⊤ := by
  rw [bigLipschitzInfSet_def, mem_ofPred_eq]

/-- `Papers.arxiv_2509_20849.bigLipschitzInfSet f` is the set complement of
`Papers.arxiv_2509_20849.bigLipschitzSet f`. -/
theorem bigLipschitzInfSet_eq_compl (f : X → Y) :
    bigLipschitzInfSet f = (bigLipschitzSet f)ᶜ := by ext x; simp [lt_top_iff_ne_top]

/-- Inclusion $\mathbb{L}(f) \subseteq L(f)$ between the local and big Lipschitz finiteness
loci. -/
theorem localLipschitzSet_subset_bigLipschitzSet (f : X → Y) :
    localLipschitzSet f ⊆ bigLipschitzSet f := fun x hx ↦
  (localLipschitzConstant_le_localLipschitzDeriv f x).trans_lt hx

/-- Inclusion $L^\infty(f) \subseteq \mathbb{L}^\infty(f)$ between the big and local Lipschitz
infinity loci. -/
theorem bigLipschitzInfSet_subset_localLipschitzInfSet (f : X → Y) :
    bigLipschitzInfSet f ⊆ localLipschitzInfSet f := by
  rw [bigLipschitzInfSet_eq_compl, localLipschitzInfSet_eq_compl]
  exact compl_subset_compl.2 (localLipschitzSet_subset_bigLipschitzSet f)

end PointwiseClassesPseudoEMetric

section PointwiseClassesPseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

/-- A map `f : X → Y` is *weakly pointwise Lipschitz* if
`Papers.arxiv_2509_20849.littleLipschitzDeriv f x < ⊤` at every point `x`. -/
def IsWeaklyPointwiseLipschitz (f : X → Y) : Prop := ∀ x, littleLipschitzDeriv f x < ⊤

theorem isWeaklyPointwiseLipschitz_def (f : X → Y) :
    IsWeaklyPointwiseLipschitz f = ∀ x, littleLipschitzDeriv f x < ⊤ := (rfl)

@[simp, grind =]
theorem isWeaklyPointwiseLipschitz_iff {f : X → Y} :
    IsWeaklyPointwiseLipschitz f ↔ ∀ x, littleLipschitzDeriv f x < ⊤ := by
  rw [isWeaklyPointwiseLipschitz_def]

/-- The finiteness locus $\ell(f) = \{x \in X \mid \mathrm{lip}\, f(x) < \infty\}$ of the little
Lipschitz derivative. -/
def littleLipschitzSet (f : X → Y) : Set X := {x | littleLipschitzDeriv f x < ⊤}

theorem littleLipschitzSet_def (f : X → Y) :
    littleLipschitzSet f = {x | littleLipschitzDeriv f x < ⊤} := (rfl)

@[simp, grind =]
theorem mem_littleLipschitzSet {f : X → Y} {x : X} :
    x ∈ littleLipschitzSet f ↔ littleLipschitzDeriv f x < ⊤ := by
  rw [littleLipschitzSet_def, mem_ofPred_eq]

/-- The infinity locus $\ell^\infty(f) = \{x \in X \mid \mathrm{lip}\, f(x) = \infty\}$ of the
little Lipschitz derivative. -/
def littleLipschitzInfSet (f : X → Y) : Set X := {x | littleLipschitzDeriv f x = ⊤}

theorem littleLipschitzInfSet_def (f : X → Y) :
    littleLipschitzInfSet f = {x | littleLipschitzDeriv f x = ⊤} := (rfl)

@[simp, grind =]
theorem mem_littleLipschitzInfSet {f : X → Y} {x : X} :
    x ∈ littleLipschitzInfSet f ↔ littleLipschitzDeriv f x = ⊤ := by
  rw [littleLipschitzInfSet_def, mem_ofPred_eq]

/-- `Papers.arxiv_2509_20849.littleLipschitzInfSet f` is the set complement of
`Papers.arxiv_2509_20849.littleLipschitzSet f`. -/
theorem littleLipschitzInfSet_eq_compl (f : X → Y) :
    littleLipschitzInfSet f = (littleLipschitzSet f)ᶜ := by ext x; simp [lt_top_iff_ne_top]

end PointwiseClassesPseudoMetric

section PointwiseClassesMetric

variable {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]

/-- On a metric domain, every pointwise Lipschitz map is weakly pointwise Lipschitz. -/
theorem IsPointwiseLipschitz.isWeaklyPointwiseLipschitz {f : X → Y} (hf : IsPointwiseLipschitz f) :
    IsWeaklyPointwiseLipschitz f := fun x ↦
  (littleLipschitzDeriv_le_localLipschitzConstant f x).trans_lt (hf x)

/-- Inclusion $L(f) \subseteq \ell(f)$ between the big and little Lipschitz finiteness loci. -/
theorem bigLipschitzSet_subset_littleLipschitzSet (f : X → Y) :
    bigLipschitzSet f ⊆ littleLipschitzSet f := fun x hx ↦
  (littleLipschitzDeriv_le_localLipschitzConstant f x).trans_lt hx

/-- Inclusion $\ell^\infty(f) \subseteq L^\infty(f)$ between the little and big Lipschitz infinity
loci. -/
theorem littleLipschitzInfSet_subset_bigLipschitzInfSet (f : X → Y) :
    littleLipschitzInfSet f ⊆ bigLipschitzInfSet f := by
  rw [littleLipschitzInfSet_eq_compl, bigLipschitzInfSet_eq_compl]
  exact compl_subset_compl.2 (bigLipschitzSet_subset_littleLipschitzSet f)

/-- On a metric domain, `Papers.arxiv_2509_20849.littleLipschitzDeriv f x` is bounded above by
the global Lipschitz constant `Papers.arxiv_2509_20849.lipschitzConst f`. -/
theorem littleLipschitzDeriv_le_lipschitzConst (f : X → Y) (x : X) :
    littleLipschitzDeriv f x ≤ lipschitzConst f :=
  (littleLipschitzDeriv_le_localLipschitzConstant f x).trans
    ((localLipschitzConstant_le_localLipschitzDeriv f x).trans
      (localLipschitzDeriv_le_lipschitzConst f x))

end PointwiseClassesMetric

/-! ### Calculus and restriction helpers for `littleLipschitzDeriv` -/

section LittleLipschitzCalculus

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

/-- Two functions that agree on a neighbourhood of `x` have the same little Lipschitz derivative at
`x`. -/
theorem littleLipschitzDeriv_congr {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g) :
    littleLipschitzDeriv f x = littleLipschitzDeriv g x := by
  have hfx : f x = g x := h.self_of_nhds
  rcases Metric.mem_nhds_iff.1 h with ⟨ε, hε, hball⟩
  rw [littleLipschitzDeriv_def, littleLipschitzDeriv_def]
  refine liminf_congr ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r ⟨_, hrε⟩
  rw [bigLipRadius_def, bigLipRadius_def]
  refine iSup_congr fun u ↦ iSup_congr fun hu ↦ ?_
  rw [hball (Metric.ball_subset_ball hrε.le hu), hfx]

/-- If `f` is `K`-Lipschitz on a neighbourhood `s` of `x`, then
`Papers.arxiv_2509_20849.littleLipschitzDeriv f x ≤ K`. -/
theorem littleLipschitzDeriv_le_of_lipschitzOnWith {K : ℝ≥0} {s : Set X} {f : X → Y} {x : X}
    (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) : littleLipschitzDeriv f x ≤ K := by
  rcases Metric.mem_nhds_iff.1 hs with ⟨ε, hε, hsub⟩
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, bigLipRadius f r x ≤ K := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r ⟨_, hrε⟩
    rw [bigLipRadius_def]
    refine iSup₂_le fun u hu ↦ ?_
    have hed_le : edist u x ≤ ENNReal.ofReal r := by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.1 hu).le
    exact ENNReal.div_le_of_le_mul ((hf (hsub (Metric.ball_subset_ball hrε.le hu))
      (hsub (Metric.mem_ball_self hε))).trans (mul_le_mul_right hed_le _))
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  rw [littleLipschitzDeriv_def]
  exact liminf_le_of_frequently_le hev.frequently

/-- The little Lipschitz derivative of a globally `K`-Lipschitz map is at most `K` everywhere. -/
theorem littleLipschitzDeriv_le_of_lipschitzWith {K : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith K f) (x : X) : littleLipschitzDeriv f x ≤ K :=
  littleLipschitzDeriv_le_of_lipschitzOnWith hf.lipschitzOnWith univ_mem

/-- Restricting a map to any subset `s : Set X` can only decrease
`Papers.arxiv_2509_20849.bigLipRadius`. -/
theorem bigLipRadius_comp_subtype_le (f : X → Y) (s : Set X) (r : ℝ) (y : s) :
    bigLipRadius (f ∘ Subtype.val) r y ≤ bigLipRadius f r y.1 := by
  rw [bigLipRadius_def, bigLipRadius_def]
  exact iSup₂_le fun u hu ↦ le_iSup₂_of_le u.1 (Metric.mem_ball.2 (Metric.mem_ball.1 hu)) le_rfl

/-- Restricting a map to any subset `s : Set X` can only decrease
`Papers.arxiv_2509_20849.littleLipschitzDeriv`. -/
theorem littleLipschitzDeriv_comp_subtype_le (f : X → Y) (s : Set X) (y : s) :
    littleLipschitzDeriv (f ∘ Subtype.val) y ≤ littleLipschitzDeriv f y.1 := by
  rw [littleLipschitzDeriv_def, littleLipschitzDeriv_def]
  exact liminf_le_liminf (Eventually.of_forall fun r ↦ bigLipRadius_comp_subtype_le f s r y)

end LittleLipschitzCalculus

section LittleLipschitzSeminormed

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

@[simp, grind =]
theorem bigLipRadius_neg (f : X → E) (r : ℝ) (x : X) :
    bigLipRadius (-f) r x = bigLipRadius f r x := by
  simp only [bigLipRadius_def, Pi.neg_apply, edist_neg_neg]

/-- Positive homogeneity of `Papers.arxiv_2509_20849.bigLipRadius`. -/
@[simp, grind =]
theorem bigLipRadius_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : X → E) (r : ℝ) (x : X) :
    bigLipRadius (c • f) r x = ‖c‖ₑ * bigLipRadius f r x := by
  simp only [bigLipRadius_def, Pi.smul_apply, edist_smul₀, ENNReal.smul_def, smul_eq_mul,
    mul_div_assoc, ENNReal.mul_iSup, eNorm_eq_nnNorm]

@[simp, grind =]
theorem littleLipschitzDeriv_neg (f : X → E) (x : X) :
    littleLipschitzDeriv (-f) x = littleLipschitzDeriv f x := by
  simp only [littleLipschitzDeriv_def, bigLipRadius_neg]

/-- Positive homogeneity of `Papers.arxiv_2509_20849.littleLipschitzDeriv`: scaling a map by `c`
scales its little Lipschitz derivative by `‖c‖ₑ`. -/
@[simp, grind =]
theorem littleLipschitzDeriv_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : X → E) (x : X) :
    littleLipschitzDeriv (c • f) x = ‖c‖ₑ * littleLipschitzDeriv f x := by
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  simp only [littleLipschitzDeriv_def, bigLipRadius_const_smul]
  rw [eNorm_eq_nnNorm, ENNReal.liminf_const_mul_of_ne_top ENNReal.coe_ne_top]

end LittleLipschitzSeminormed

section LittleLipschitzReal

/-- For every `r > 0` and `x : ℝ`,
`Papers.arxiv_2509_20849.bigLipRadius (id : ℝ → ℝ) r x = 1`. -/
theorem bigLipRadius_id_real {r : ℝ} (hr : 0 < r) (x : ℝ) :
    bigLipRadius (id : ℝ → ℝ) r x = 1 := by
  refine le_antisymm ?_ ?_
  · rw [bigLipRadius_def]
    refine iSup₂_le fun u hu ↦ ?_
    have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
    rw [id_eq, edist_dist]
    exact (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (Metric.mem_ball.1 hu).le) _).trans_eq
      (ENNReal.div_self hr0 ENNReal.ofReal_ne_top)
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    by_cases hb0 : b ≤ 0
    · simp [nonpos_iff_eq_zero.1 hb0]
    have hb_pos : 0 < b := not_le.1 hb0
    have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hb
    have hb_real_lt : b.toReal < 1 := by
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hb
    have hb_real_pos : 0 < b.toReal := ENNReal.toReal_pos hb_pos.ne' hb_ne_top
    let u : ℝ := x + b.toReal * r
    have hdist : dist u x = b.toReal * r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (mul_pos hb_real_pos hr)]
    have hu_ball : u ∈ Metric.ball x r := by
      rw [Metric.mem_ball, hdist]; exact mul_lt_of_lt_one_left hr hb_real_lt
    rw [bigLipRadius_def]
    refine le_iSup₂_of_le u hu_ball ?_
    simp only [id_eq]
    rw [edist_dist, hdist, ENNReal.ofReal_mul hb_real_pos.le, ENNReal.ofReal_toReal hb_ne_top,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top]

/-- The identity map on `ℝ` has little Lipschitz derivative `1` at every point. -/
theorem littleLipschitzDeriv_id_real (x : ℝ) : littleLipschitzDeriv (id : ℝ → ℝ) x = 1 := by
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  rw [littleLipschitzDeriv_def]
  have hev : (fun r : ℝ ↦ bigLipRadius (id : ℝ → ℝ) r x) =ᶠ[𝓝[>] 0] fun _ ↦ 1 := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using bigLipRadius_id_real hr x
  rw [liminf_congr hev, liminf_const]

end LittleLipschitzReal

end Papers.arxiv_2509_20849
