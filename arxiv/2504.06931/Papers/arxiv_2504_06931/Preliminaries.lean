module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr V. Maslyuchenko, Ziemowit M.
   Wójcicki, "Centered Takagi--van der Waerden functions and their Lipschitz derivatives",
   arXiv:2504.06931 (v1), https://arxiv.org/abs/2504.06931v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Preliminary Notions and Descriptive Complexity of Lipschitz Infinity Sets

This module formalizes under standard Lean axioms the foundational Lipschitz-derivative operators,
their infinity sets, metric-equivalence sensitivity, and descriptive Borel classifications for
real-valued functions on metric spaces.

For a metric space $X$ and a function $f \colon X \to \mathbb{R}$, we define:
- the scale-$r$ Lipschitz slope $\mathrm{Lip}^r f(x) = \sup_{u \in B(x, r)} |f(x) - f(u)| / r$
  (`lipAtScale`) and the global and restricted Lipschitz seminorms $\|f\|_{\mathrm{lip}}$
  (`lipNorm`, `lipNormOn`) valued in $\mathbb{R}_{\ge 0}^\infty$ (where $\sup \varnothing = 0$);
- the big Lipschitz derivative $\mathrm{Lip}\, f(x) = \limsup_{r \to 0^+} \mathrm{Lip}^r f(x)$
  (`bigLipDeriv`), the little Lipschitz derivative
  $\mathrm{lip}\, f(x) = \liminf_{r \to 0^+} \mathrm{Lip}^r f(x)$ (`littleLipDeriv`), and the local
  Lipschitz derivative $\mathbb{L}\mathrm{ip}\, f(x)$ (`localLipDeriv`);
- the equivalence of $\mathrm{Lip}\, f(x)$ with the punctured upper limit
  $\limsup_{u \to x} |f(u) - f(x)| / d(u, x)$ (`bigLipDeriv_eq_limsup_punctured`,
  `bigLipDeriv_eq_localLipschitzConstant`), the ball-restriction infimum formula for
  $\mathbb{L}\mathrm{ip}\, f(x)$ (`localLipDeriv_eq_iInf_lipNormOn`), vanishing at isolated points,
  and the comparison chain
  $\mathrm{lip}\, f(x) \le \mathrm{Lip}\, f(x) \le \mathbb{L}\mathrm{ip}\, f(x)$;
- the infinity sets $L^\infty(f)$, $\ell^\infty(f)$, and $\mathbb{L}^\infty(f)$ (`bigLipInfSet`,
  `littleLipInfSet`, `localLipInfSet`), their inclusions, and the cubic metric example on
  $\mathbb{R}$ (`CubicReal`, `cubicRealHomeomorph`) witnessing that passing to a topologically
  equivalent metric can move a point into $\ell^\infty(f)$;
- the descriptive classification showing that $\mathbb{L}^\infty(f)$ is closed and, for continuous
  $f$, $L^\infty(f)$ is $G_\delta$ while $\ell^\infty(f)$ is $F_{\sigma\delta}$
  (`Descriptive.IsBoldfacePi0 3`).

## Main declarations

- `Papers.arxiv_2504_06931.lipAtScale`, `Papers.arxiv_2504_06931.lipNorm`,
  `Papers.arxiv_2504_06931.lipNormOn`: scale slope and Lipschitz seminorms in `ℝ≥0∞`.
- `Papers.arxiv_2504_06931.bigLipDeriv`, `Papers.arxiv_2504_06931.littleLipDeriv`,
  `Papers.arxiv_2504_06931.localLipDeriv`: big, little, and local Lipschitz derivatives.
- `Papers.arxiv_2504_06931.localLipDeriv_eq_iInf_lipNormOn`,
  `Papers.arxiv_2504_06931.bigLipDeriv_eq_limsup_punctured`,
  `Papers.arxiv_2504_06931.bigLipDeriv_eq_localLipschitzConstant`: equivalent characterizations
  of the local and big Lipschitz derivatives.
- `Papers.arxiv_2504_06931.bigLipInfSet`, `Papers.arxiv_2504_06931.littleLipInfSet`,
  `Papers.arxiv_2504_06931.localLipInfSet`: infinity sets $L^\infty(f)$, $\ell^\infty(f)$, and
  $\mathbb{L}^\infty(f)$.
- `Papers.arxiv_2504_06931.CubicReal`, `Papers.arxiv_2504_06931.cubicRealHomeomorph`,
  `Papers.arxiv_2504_06931.littleLipDeriv_id_zero`,
  `Papers.arxiv_2504_06931.littleLipDeriv_cubicReal_val_zero`: sensitivity of $\ell^\infty(f)$
  under passage to the topologically equivalent metric $|x^3 - y^3|$ on $\mathbb{R}$.
- `Papers.arxiv_2504_06931.isClosed_localLipInfSet`,
  `Papers.arxiv_2504_06931.isGδ_bigLipInfSet`,
  `Papers.arxiv_2504_06931.isBoldfacePi0_three_littleLipInfSet`,
  `Papers.arxiv_2504_06931.isClosed_localLipInfSet_and_isGδ_and_isFσδ`: topological and Borel
  complexity of the three infinity sets.

## Source correspondence

Formalizes Section 2 ("Preliminary notions") of `arXiv:2504.06931v1`:
- `\label{eq:bigLipDef}`: `bigLipDeriv`, `bigLipDeriv_def`.
- `\label{eq:smallLipDef}`: `littleLipDeriv`, `littleLipDeriv_def`.
- `\label{eq:localLipDef}`: `localLipDeriv`, `localLipDeriv_def`,
  `localLipDeriv_eq_iInf_lipNormOn`, `localLipDeriv_eq_iInf_lipNorm_domRestrict`.
- Isolated-point vanishing: `littleLipDeriv_eq_zero_of_notMem_derivedSet`,
  `bigLipDeriv_eq_zero_of_notMem_derivedSet`, `localLipDeriv_eq_zero_of_notMem_derivedSet`.
- `\label{eq:bigLipEasierDef}`: `bigLipDeriv_eq_limsup_punctured`,
  `bigLipDeriv_eq_localLipschitzConstant`.
- Infinity sets $L^\infty(f), \ell^\infty(f), \mathbb{L}^\infty(f)$ and metric sensitivity example:
  `bigLipInfSet`, `littleLipInfSet`, `localLipInfSet`, `littleLipDeriv_id_zero`,
  `zero_notMem_littleLipInfSet_id`, `CubicReal`, `cubicRealHomeomorph`,
  `littleLipDeriv_cubicReal_val_zero`, `mem_littleLipInfSet_cubicReal_val_zero`.
- `\label{prop:Linfty_sets_closed}`: `isClosed_localLipInfSet`, `isGδ_bigLipInfSet`,
  `isBoldfacePi0_three_littleLipInfSet`, `isClosed_localLipInfSet_and_isGδ_and_isFσδ`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology PaperLib
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_06931

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-! ### Scale Slope and Lipschitz Seminorm -/

/-- The scale-`r` Lipschitz slope $\mathrm{Lip}^r f(x) = \sup_{u \in B(x, r)} |f(x) - f(u)| / r$
of `f : X → ℝ` at `x : X`, valued in `ℝ≥0∞` so that the supremum over an empty ball is `0`. -/
noncomputable def lipAtScale (f : X → ℝ) (r : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ u ∈ Metric.ball x r, ENNReal.ofReal (|f x - f u| / r)

/-- Definitional unfolding of `lipAtScale`. -/
theorem lipAtScale_def (f : X → ℝ) (r : ℝ) (x : X) :
    lipAtScale f r x = ⨆ u ∈ Metric.ball x r, ENNReal.ofReal (|f x - f u| / r) := by
  rfl

/-- For nonpositive radius `r ≤ 0`, the open ball `Metric.ball x r` is empty and `lipAtScale` is
`0`. -/
theorem lipAtScale_of_nonpos (f : X → ℝ) {r : ℝ} (hr : r ≤ 0) (x : X) :
    lipAtScale f r x = 0 := by
  simp [lipAtScale, Metric.ball_eq_empty.mpr hr]

/-- Any point `u` in `Metric.ball x r` (with `0 < r`) bounds `lipAtScale f r x` from below by the
scale-`r` difference quotient. -/
theorem le_lipAtScale_of_mem_ball {f : X → ℝ} {r : ℝ} {x u : X} (hr : 0 < r)
    (hu : u ∈ Metric.ball x r) :
    ENNReal.ofReal (|f x - f u| / r) ≤ lipAtScale f r x := by
  rw [ENNReal.ofReal_div_of_pos hr]
  refine (le_biSup (fun y ↦ ENNReal.ofReal (|f x - f y| / r)) hu).trans' ?_
  rw [ENNReal.ofReal_div_of_pos hr]

/-- If `0 < r`, `u ∈ Metric.ball x r`, and `c * r ≤ |f x - f u|`, then `ENNReal.ofReal c` is at
most `lipAtScale f r x`. -/
theorem ofReal_le_lipAtScale_of_mem_ball {f : X → ℝ} {r c : ℝ} {x u : X} (hr : 0 < r)
    (hu : u ∈ Metric.ball x r) (hc : c * r ≤ |f x - f u|) :
    ENNReal.ofReal c ≤ lipAtScale f r x :=
  (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hr).mpr hc)).trans
    (le_lipAtScale_of_mem_ball hr hu)

/-- Upper-bound characterization of `lipAtScale f r x` in terms of all points in
`Metric.ball x r`. -/
theorem lipAtScale_le_iff {f : X → ℝ} {r : ℝ} {x : X} {c : ℝ≥0∞} :
    lipAtScale f r x ≤ c ↔ ∀ u ∈ Metric.ball x r, ENNReal.ofReal (|f x - f u| / r) ≤ c :=
  iSup₂_le_iff

@[simp]
theorem lipAtScale_const (c : ℝ) (r : ℝ) (x : X) :
    lipAtScale (fun _ : X ↦ c) r x = 0 := by
  simp [lipAtScale]

/-- When `Metric.ball (x : X) r` is contained in a subset `s`, the scale-`r` slope of
`s.domRestrict f` at `x : s` coincides with that of `f` at `(x : X)`. -/
theorem lipAtScale_subtype_eq {s : Set X} (f : X → ℝ) {r : ℝ} (x : s)
    (hs : Metric.ball (x : X) r ⊆ s) :
    lipAtScale (s.domRestrict f) r x = lipAtScale f r x := by
  refine le_antisymm (lipAtScale_le_iff.mpr fun u hu ↦ ?_) (lipAtScale_le_iff.mpr fun u hu ↦ ?_)
  · have hu' : (u : X) ∈ Metric.ball (x : X) r := hu
    exact le_biSup (fun y ↦ ENNReal.ofReal (|f x - f y| / r)) hu'
  · have hus : u ∈ s := hs hu
    have hu' : (⟨u, hus⟩ : s) ∈ Metric.ball x r := hu
    exact le_biSup (fun y : s ↦ ENNReal.ofReal (|s.domRestrict f x - s.domRestrict f y| / r)) hu'

/-- The global Lipschitz seminorm $\|f\|_{\mathrm{lip}} = \sup_{u \neq v} |f(u) - f(v)| / d(u, v)$
of `f : X → ℝ`, valued in `ℝ≥0∞`. -/
noncomputable def lipNorm (f : X → ℝ) : ℝ≥0∞ :=
  ⨆ (u : X) (v : X) (_ : u ≠ v), ENNReal.ofReal (|f u - f v| / dist u v)

/-- Definitional unfolding of `lipNorm`. -/
theorem lipNorm_def (f : X → ℝ) :
    lipNorm f = ⨆ (u : X) (v : X) (_ : u ≠ v), ENNReal.ofReal (|f u - f v| / dist u v) := by
  rfl

/-- The Lipschitz seminorm $\|f|_s\|_{\mathrm{lip}}$ of the restriction of `f : X → ℝ` to a subset
`s : Set X`. -/
noncomputable def lipNormOn (f : X → ℝ) (s : Set X) : ℝ≥0∞ :=
  lipNorm (s.domRestrict f)

/-- Definitional unfolding of `lipNormOn`. -/
theorem lipNormOn_def (f : X → ℝ) (s : Set X) :
    lipNormOn f s = lipNorm (s.domRestrict f) := by
  rfl

/-- Explicit double bounded supremum representation of `lipNormOn f s` over distinct points in
`s`. -/
theorem lipNormOn_eq_biSup (f : X → ℝ) (s : Set X) :
    lipNormOn f s =
      ⨆ (u ∈ s) (v ∈ s) (_ : u ≠ v), ENNReal.ofReal (|f u - f v| / dist u v) := by
  rw [lipNormOn, lipNorm]
  refine le_antisymm
    (iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦ ?_)
    (iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_)
  · have hne : (u : X) ≠ (v : X) := fun h ↦ huv (Subtype.ext h)
    exact le_iSup₂_of_le (u : X) u.2 <|
      le_iSup₂_of_le (v : X) v.2 <|
        le_iSup_of_le hne le_rfl
  · have hne : (⟨u, hu⟩ : s) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
    exact le_iSup_of_le (⟨u, hu⟩ : s) <|
      le_iSup_of_le (⟨v, hv⟩ : s) <|
        le_iSup_of_le hne le_rfl

/-- Monotonicity of `lipNormOn` with respect to set inclusion. -/
theorem lipNormOn_mono (f : X → ℝ) {s t : Set X} (hst : s ⊆ t) :
    lipNormOn f s ≤ lipNormOn f t := by
  rw [lipNormOn_eq_biSup, lipNormOn_eq_biSup]
  exact iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦
    le_iSup₂_of_le u (hst hu) <| le_iSup₂_of_le v (hst hv) <| le_iSup_of_le huv le_rfl

/-! ### Big, Little, and Local Lipschitz Derivatives -/

/-- The big Lipschitz derivative $\mathrm{Lip}\, f(x) = \limsup_{r \to 0^+} \mathrm{Lip}^r f(x)$ of
`f : X → ℝ` at `x : X`. -/
noncomputable def bigLipDeriv (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  Filter.limsup (fun r : ℝ ↦ lipAtScale f r x) (𝓝[>] 0)

/-- The little Lipschitz derivative $\mathrm{lip}\, f(x) = \liminf_{r \to 0^+} \mathrm{Lip}^r f(x)$
of `f : X → ℝ` at `x : X`. -/
noncomputable def littleLipDeriv (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  Filter.liminf (fun r : ℝ ↦ lipAtScale f r x) (𝓝[>] 0)

/-- The local Lipschitz derivative
$\mathbb{L}\mathrm{ip}\, f(x) = \limsup_{(u, v) \to (x, x),\, u \neq v} |f(u) - f(v)| / d(u, v)$ of
`f : X → ℝ` at `x : X`. -/
noncomputable def localLipDeriv (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  Filter.limsup (fun p : X × X ↦ ENNReal.ofReal (|f p.1 - f p.2| / dist p.1 p.2))
    (𝓝 (x, x) ⊓ 𝓟 {p : X × X | p.1 ≠ p.2})

/-- Definitional unfolding of `bigLipDeriv`. -/
theorem bigLipDeriv_def (f : X → ℝ) (x : X) :
    bigLipDeriv f x = Filter.limsup (fun r : ℝ ↦ lipAtScale f r x) (𝓝[>] 0) := by
  rfl

/-- Definitional unfolding of `littleLipDeriv`. -/
theorem littleLipDeriv_def (f : X → ℝ) (x : X) :
    littleLipDeriv f x = Filter.liminf (fun r : ℝ ↦ lipAtScale f r x) (𝓝[>] 0) := by
  rfl

/-- Definitional unfolding of `localLipDeriv`. -/
theorem localLipDeriv_def (f : X → ℝ) (x : X) :
    localLipDeriv f x =
      Filter.limsup (fun p : X × X ↦ ENNReal.ofReal (|f p.1 - f p.2| / dist p.1 p.2))
        (𝓝 (x, x) ⊓ 𝓟 {p : X × X | p.1 ≠ p.2}) := by
  rfl

/-- The local Lipschitz derivative equals the infimum over radii `r > 0` of the Lipschitz seminorm
of `f` on `Metric.ball x r`. -/
theorem localLipDeriv_eq_iInf_lipNormOn (f : X → ℝ) (x : X) :
    localLipDeriv f x = ⨅ (r : ℝ) (_ : 0 < r), lipNormOn f (Metric.ball x r) := by
  have hb : (𝓝 (x, x) ⊓ 𝓟 {p : X × X | p.1 ≠ p.2}).HasBasis (fun r : ℝ ↦ 0 < r)
      (fun r ↦ Metric.ball (x, x) r ∩ {p : X × X | p.1 ≠ p.2}) :=
    Metric.nhdsWithin_basis_ball
  rw [localLipDeriv_def, hb.limsup_eq_iInf_iSup]
  refine iInf_congr fun r ↦ iInf_congr fun _ ↦ ?_
  rw [← ball_prod_same, lipNormOn_eq_biSup]
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_)
    (iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_)
  · exact le_iSup₂_of_le p.1 hp.1.1 <| le_iSup₂_of_le p.2 hp.1.2 <| le_iSup_of_le hp.2 le_rfl
  · exact le_biSup (fun p : X × X ↦ ENNReal.ofReal (|f p.1 - f p.2| / dist p.1 p.2))
      (i := (u, v)) ⟨⟨hu, hv⟩, huv⟩

/-- Infimum representation of `localLipDeriv f x` directly in terms of `lipNorm` of restrictions to
open balls `Metric.ball x r`. -/
theorem localLipDeriv_eq_iInf_lipNorm_domRestrict (f : X → ℝ) (x : X) :
    localLipDeriv f x = ⨅ (r : ℝ) (_ : 0 < r), lipNorm ((Metric.ball x r).domRestrict f) :=
  localLipDeriv_eq_iInf_lipNormOn f x

private lemma exists_ball_subset_singleton_of_notMem_derivedSet {x : X}
    (hx : x ∉ derivedSet (Set.univ : Set X)) :
    ∃ r₀ > 0, Metric.ball x r₀ ⊆ {x} := by
  rw [mem_derivedSet, AccPt, principal_univ, inf_top_eq, not_neBot, nhdsWithin,
    inf_principal_eq_bot, compl_compl] at hx
  exact Metric.mem_nhds_iff.mp hx

private lemma eventually_lipAtScale_eq_zero_of_notMem_derivedSet (f : X → ℝ) {x : X}
    (hx : x ∉ derivedSet (Set.univ : Set X)) :
    (fun r : ℝ ↦ lipAtScale f r x) =ᶠ[𝓝[>] 0] 0 := by
  obtain ⟨r₀, hr₀, hball⟩ := exists_ball_subset_singleton_of_notMem_derivedSet hx
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  refine le_antisymm (lipAtScale_le_iff.mpr fun u hu ↦ ?_) zero_le
  have hux : u = x := mem_singleton_iff.mp (hball (Metric.ball_subset_ball hr.2.le hu))
  simp [hux]

/-- At an isolated point `x ∉ derivedSet Set.univ`, the little Lipschitz derivative vanishes. -/
theorem littleLipDeriv_eq_zero_of_notMem_derivedSet (f : X → ℝ) {x : X}
    (hx : x ∉ derivedSet (Set.univ : Set X)) :
    littleLipDeriv f x = 0 := by
  rw [littleLipDeriv_def,
    Filter.liminf_congr (eventually_lipAtScale_eq_zero_of_notMem_derivedSet f hx)]
  exact Filter.liminf_const (0 : ℝ≥0∞)

/-- At an isolated point `x ∉ derivedSet Set.univ`, the big Lipschitz derivative vanishes. -/
theorem bigLipDeriv_eq_zero_of_notMem_derivedSet (f : X → ℝ) {x : X}
    (hx : x ∉ derivedSet (Set.univ : Set X)) :
    bigLipDeriv f x = 0 := by
  rw [bigLipDeriv_def,
    Filter.limsup_congr (eventually_lipAtScale_eq_zero_of_notMem_derivedSet f hx)]
  exact Filter.limsup_const (0 : ℝ≥0∞)

/-- At an isolated point `x ∉ derivedSet Set.univ`, the local Lipschitz derivative vanishes. -/
theorem localLipDeriv_eq_zero_of_notMem_derivedSet (f : X → ℝ) {x : X}
    (hx : x ∉ derivedSet (Set.univ : Set X)) :
    localLipDeriv f x = 0 := by
  obtain ⟨r₀, hr₀, hball⟩ := exists_ball_subset_singleton_of_notMem_derivedSet hx
  rw [localLipDeriv_eq_iInf_lipNormOn]
  refine le_antisymm ((iInf₂_le r₀ hr₀).trans ?_) zero_le
  rw [lipNormOn_eq_biSup]
  refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_
  have hux : u = x := mem_singleton_iff.mp (hball hu)
  have hvx : v = x := mem_singleton_iff.mp (hball hv)
  exact False.elim (huv (hux.trans hvx.symm))

/-- The big Lipschitz derivative $\mathrm{Lip}\, f(x)$ coincides with the punctured upper limit
$\limsup_{u \to x,\, u \neq x} |f(u) - f(x)| / d(u, x)$. -/
theorem bigLipDeriv_eq_limsup_punctured (f : X → ℝ) (x : X) :
    bigLipDeriv f x =
      Filter.limsup (fun u : X ↦ ENNReal.ofReal (|f u - f x| / dist u x)) (𝓝[≠] x) := by
  set L₁ := bigLipDeriv f x
  set L₂ := Filter.limsup (fun u : X ↦ ENNReal.ofReal (|f u - f x| / dist u x)) (𝓝[≠] x)
  refine le_antisymm ?_ ?_
  · have hb : (𝓝[≠] x).HasBasis (fun δ : ℝ ↦ 0 < δ) (fun δ ↦ Metric.ball x δ ∩ {x}ᶜ) :=
      Metric.nhdsWithin_basis_ball
    rw [show L₂ = _ from hb.limsup_eq_iInf_iSup]
    refine le_iInf₂ fun δ hδ ↦ ?_
    refine Filter.limsup_le_of_le (h := ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    refine lipAtScale_le_iff.mpr fun u hu ↦ ?_
    by_cases hux : u = x
    · simp [hux]
    · have hu_mem : u ∈ Metric.ball x δ ∩ {x}ᶜ :=
        ⟨Metric.ball_subset_ball hr.2.le hu, hux⟩
      have hdiv : |f x - f u| / r ≤ |f u - f x| / dist u x := by
        rw [abs_sub_comm]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (dist_pos.mpr hux)
          (Metric.mem_ball.mp hu).le
      exact (ENNReal.ofReal_le_ofReal hdiv).trans
        (le_biSup (fun y ↦ ENNReal.ofReal (|f y - f x| / dist y x)) hu_mem)
  · by_contra! hlt
    have hL₁_top : L₁ ≠ ⊤ := hlt.ne_top
    obtain ⟨y, hy₁, hy₂⟩ := exists_between hlt
    have hy_top : y ≠ ⊤ := hy₂.ne_top
    set b : ℝ≥0 := L₁.toNNReal
    set c : ℝ≥0 := y.toNNReal
    have hb_eq : (b : ℝ≥0∞) = L₁ := ENNReal.coe_toNNReal hL₁_top
    have hc_eq : (c : ℝ≥0∞) = y := ENNReal.coe_toNNReal hy_top
    have hbc_enn : (b : ℝ≥0∞) < (c : ℝ≥0∞) := by rwa [hb_eq, hc_eq]
    have hbc : (b : ℝ) < (c : ℝ) := by exact_mod_cast hbc_enn
    have hc_pos : (0 : ℝ) < (c : ℝ) := (NNReal.coe_nonneg b).trans_lt hbc
    set θ : ℝ := ((b : ℝ) + (c : ℝ)) / (2 * (c : ℝ))
    have hθ₀ : 0 < θ := div_pos (by linarith [NNReal.coe_nonneg b]) (by linarith)
    have hθ₁ : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hθc : (b : ℝ) < θ * (c : ℝ) := by
      have hmul : θ * (c : ℝ) = ((b : ℝ) + (c : ℝ)) / 2 := by
        dsimp [θ]
        field_simp [hc_pos.ne']
      linarith
    have hle : ENNReal.ofReal (θ * (c : ℝ)) ≤ L₁ := by
      rw [show L₁ = _ from Filter.limsup_eq_iInf_iSup]
      refine le_iInf₂ fun s hs ↦ ?_
      obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
      have hball_mem : Metric.ball x (θ * δ) ∩ {x}ᶜ ∈ 𝓝[≠] x :=
        inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (mul_pos hθ₀ hδ)))
          self_mem_nhdsWithin
      have hcL₂ : (c : ℝ≥0∞) <
          ⨆ u ∈ Metric.ball x (θ * δ) ∩ {x}ᶜ, ENNReal.ofReal (|f u - f x| / dist u x) := by
        refine (hc_eq ▸ hy₂).trans_le ?_
        rw [show L₂ = _ from Filter.limsup_eq_iInf_iSup]
        exact iInf₂_le _ hball_mem
      obtain ⟨u, ⟨hu_ball, hu_ne⟩, hu_gt⟩ := lt_biSup_iff.mp hcL₂
      have hux_ne : u ≠ x := hu_ne
      have hux_pos : 0 < dist u x := dist_pos.mpr hux_ne
      have hc_lt_div : (c : ℝ) < |f u - f x| / dist u x := by
        by_contra! hle'
        exact not_le_of_gt hu_gt
          ((ENNReal.ofReal_le_ofReal hle').trans (by simp [ENNReal.ofReal_coe_nnreal]))
      set r : ℝ := dist u x / θ
      have hr₀ : 0 < r := div_pos hux_pos hθ₀
      have hrδ : r < δ := (div_lt_iff₀ hθ₀).mpr (by linarith [Metric.mem_ball.mp hu_ball])
      have hu_in_r : u ∈ Metric.ball x r := by
        rw [Metric.mem_ball]
        have h_eq : dist u x = r * θ := (div_mul_cancel₀ (dist u x) hθ₀.ne').symm
        nlinarith
      have hquot : θ * (c : ℝ) ≤ |f x - f u| / r := by
        have h_eq : |f x - f u| / r = θ * (|f u - f x| / dist u x) := by
          dsimp [r]
          rw [abs_sub_comm]
          field_simp [hθ₀.ne', hux_pos.ne']
        rw [h_eq]
        nlinarith
      exact (ENNReal.ofReal_le_ofReal hquot).trans <|
        (le_biSup (fun y ↦ ENNReal.ofReal (|f x - f y| / r)) hu_in_r).trans <|
          le_biSup (fun r' ↦ lipAtScale f r' x) (hδs ⟨hr₀, hrδ⟩)
    have hlt' : L₁ < ENNReal.ofReal (θ * (c : ℝ)) := by
      rw [← hb_eq, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hθ₀ hc_pos)).mpr hθc
    exact lt_irrefl _ (hlt'.trans_le hle)

/-- `bigLipDeriv f x` agrees with `TauCeti.localLipschitzConstant f x`. -/
theorem bigLipDeriv_eq_localLipschitzConstant (f : X → ℝ) (x : X) :
    bigLipDeriv f x = TauCeti.localLipschitzConstant f x := by
  rw [bigLipDeriv_eq_limsup_punctured, TauCeti.localLipschitzConstant_def]
  refine Filter.limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hux : 0 < dist u x := dist_pos.mpr hu
  rw [edist_dist, edist_dist, Real.dist_eq, ENNReal.ofReal_div_of_pos hux]

/-! ### Ordering, Local Congruence, Lipschitz Bounds, and Divergence Criteria -/

/-- The little Lipschitz derivative is bounded above by the big Lipschitz derivative. -/
theorem littleLipDeriv_le_bigLipDeriv (f : X → ℝ) (x : X) :
    littleLipDeriv f x ≤ bigLipDeriv f x :=
  Filter.liminf_le_limsup

/-- The big Lipschitz derivative is bounded above by the local Lipschitz derivative. -/
theorem bigLipDeriv_le_localLipDeriv (f : X → ℝ) (x : X) :
    bigLipDeriv f x ≤ localLipDeriv f x := by
  rw [bigLipDeriv_eq_limsup_punctured, localLipDeriv_eq_iInf_lipNormOn]
  refine le_iInf₂ fun r hr ↦ ?_
  have hmem : Metric.ball x r ∩ {x}ᶜ ∈ 𝓝[≠] x :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr)) self_mem_nhdsWithin
  rw [Filter.limsup_eq_iInf_iSup]
  refine (iInf₂_le (Metric.ball x r ∩ {x}ᶜ) hmem).trans ?_
  rw [lipNormOn_eq_biSup]
  refine iSup₂_le fun u hu ↦ ?_
  exact le_iSup₂_of_le u hu.1 <| le_iSup₂_of_le x (Metric.mem_ball_self hr) <|
    le_iSup_of_le hu.2 le_rfl

/-- The little Lipschitz derivative is bounded above by the local Lipschitz derivative. -/
theorem littleLipDeriv_le_localLipDeriv (f : X → ℝ) (x : X) :
    littleLipDeriv f x ≤ localLipDeriv f x :=
  (littleLipDeriv_le_bigLipDeriv f x).trans (bigLipDeriv_le_localLipDeriv f x)

/-- Functions agreeing on a neighborhood of `x` have the same little Lipschitz derivative at `x`. -/
theorem littleLipDeriv_congr_nhds {f g : X → ℝ} {x : X} (h : f =ᶠ[𝓝 x] g) :
    littleLipDeriv f x = littleLipDeriv g x := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp h
  have hx : f x = g x := hball (Metric.mem_ball_self hr₀)
  refine Filter.liminf_congr ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  refine iSup_congr fun u ↦ iSup_congr fun hu ↦ ?_
  have hu_eq : f u = g u := hball (Metric.ball_subset_ball hr.2.le hu)
  rw [hx, hu_eq]

/-- Functions agreeing on a neighborhood of `x` have the same big Lipschitz derivative at `x`. -/
theorem bigLipDeriv_congr_nhds {f g : X → ℝ} {x : X} (h : f =ᶠ[𝓝 x] g) :
    bigLipDeriv f x = bigLipDeriv g x := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp h
  have hx : f x = g x := hball (Metric.mem_ball_self hr₀)
  refine Filter.limsup_congr ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  refine iSup_congr fun u ↦ iSup_congr fun hu ↦ ?_
  have hu_eq : f u = g u := hball (Metric.ball_subset_ball hr.2.le hu)
  rw [hx, hu_eq]

/-- Functions agreeing on a neighborhood of `x` have the same local Lipschitz derivative at `x`. -/
theorem localLipDeriv_congr_nhds {f g : X → ℝ} {x : X} (h : f =ᶠ[𝓝 x] g) :
    localLipDeriv f x = localLipDeriv g x := by
  rw [localLipDeriv_def, localLipDeriv_def]
  refine Filter.limsup_congr ?_
  have hprod : {p : X × X | f p.1 = g p.1 ∧ f p.2 = g p.2} ∈ 𝓝 (x, x) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod h h
  filter_upwards [mem_inf_of_left hprod] with p hp
  rw [hp.1, hp.2]

/-- On an open subset `s : Set X`, the little Lipschitz derivative of `s.domRestrict f` at `x : s`
coincides with that of `f` at `(x : X)`. -/
theorem littleLipDeriv_subtype_eq_of_isOpen {s : Set X} (hs : IsOpen s) (f : X → ℝ) (x : s) :
    littleLipDeriv (s.domRestrict f) x = littleLipDeriv f x := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hs x.1 x.2
  rw [littleLipDeriv_def, littleLipDeriv_def]
  refine Filter.liminf_congr ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  exact lipAtScale_subtype_eq f x ((Metric.ball_subset_ball hr.2.le).trans hball)

/-- A globally `K`-Lipschitz real-valued function has local Lipschitz derivative at most `K` at
every point. -/
theorem localLipDeriv_le_of_lipschitzWith {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (x : X) :
    localLipDeriv f x ≤ K := by
  rw [localLipDeriv_def]
  refine Filter.limsup_le_of_le (h := ?_)
  filter_upwards [mem_inf_of_right (mem_principal_self {p : X × X | p.1 ≠ p.2})] with p hp
  have hdist : 0 < dist p.1 p.2 := dist_pos.mpr hp
  have hlip : |f p.1 - f p.2| ≤ (K : ℝ) * dist p.1 p.2 := by
    simpa [Real.dist_eq] using hf.dist_le_mul p.1 p.2
  have hdiv : |f p.1 - f p.2| / dist p.1 p.2 ≤ (K : ℝ) := (div_le_iff₀ hdist).mpr hlip
  exact (ENNReal.ofReal_le_ofReal hdiv).trans (by simp [ENNReal.ofReal_coe_nnreal])

/-- If `f` agrees on a neighborhood of `x` with a `K`-Lipschitz function `g`, then
`localLipDeriv f x ≤ K`. -/
theorem localLipDeriv_le_of_eventuallyEq_lipschitzWith {f g : X → ℝ} {x : X} {K : ℝ≥0}
    (hfg : f =ᶠ[𝓝 x] g) (hg : LipschitzWith K g) :
    localLipDeriv f x ≤ K := by
  rw [localLipDeriv_congr_nhds hfg]
  exact localLipDeriv_le_of_lipschitzWith hg x

/-- Sequential divergence criterion for `bigLipDeriv f x = ⊤`: if a sequence `u n → x` eventually
distinct from `x` has difference quotients `|f (u n) - f x| / dist (u n) x → +∞`, then
`bigLipDeriv f x = ⊤`. -/
theorem bigLipDeriv_eq_top_of_tendsto {f : X → ℝ} {x : X} {u : ℕ → X}
    (hu_ne : ∀ᶠ n in atTop, u n ≠ x) (hu_lim : Tendsto u atTop (𝓝 x))
    (hquot : Tendsto (fun n ↦ |f (u n) - f x| / dist (u n) x) atTop atTop) :
    bigLipDeriv f x = ⊤ := by
  rw [bigLipDeriv_eq_limsup_punctured]
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  rw [Filter.limsup_eq_iInf_iSup]
  refine le_iInf₂ fun s hs ↦ ?_
  have hu_nhds : Tendsto u atTop (𝓝[≠] x) := tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu_ne⟩
  have h_ev : ∀ᶠ n in atTop, u n ∈ s ∧ (M : ℝ) ≤ |f (u n) - f x| / dist (u n) x :=
    (hu_nhds.eventually hs).and (hquot.eventually_ge_atTop (M : ℝ))
  obtain ⟨n, hns, hnM⟩ := h_ev.exists
  calc
    (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (|f (u n) - f x| / dist (u n) x) := ENNReal.ofReal_le_ofReal hnM
    _ ≤ ⨆ y ∈ s, ENNReal.ofReal (|f y - f x| / dist y x) :=
      le_biSup (fun y ↦ ENNReal.ofReal (|f y - f x| / dist y x)) hns

/-- Scale-interval divergence criterion for `littleLipDeriv f x = ⊤`: if for every `M : ℝ` there
exists `δ > 0` such that `ENNReal.ofReal M ≤ lipAtScale f r x` for all `r ∈ (0, δ)`, then
`littleLipDeriv f x = ⊤`. -/
theorem littleLipDeriv_eq_top_of_forall_Ioo {f : X → ℝ} {x : X}
    (h : ∀ M : ℝ, ∃ δ > 0, ∀ r ∈ Set.Ioo 0 δ, ENNReal.ofReal M ≤ lipAtScale f r x) :
    littleLipDeriv f x = ⊤ := by
  rw [littleLipDeriv_def]
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  obtain ⟨δ, hδ, hM⟩ := h (M : ℝ)
  rw [Filter.liminf_eq_iSup_iInf]
  refine le_iSup₂_of_le (Set.Ioo 0 δ) (Ioo_mem_nhdsGT hδ) ?_
  refine le_iInf₂ fun r hr ↦ ?_
  simpa [ENNReal.ofReal_coe_nnreal] using hM r hr

/-! ### Special Infinity Sets $L^\infty(f)$, $\ell^\infty(f)$, and $\mathbb{L}^\infty(f)$ -/

/-- The infinity set $L^\infty(f) = \{x \in X \mid \mathrm{Lip}\, f(x) = \infty\}$ of the big
Lipschitz derivative. -/
def bigLipInfSet (f : X → ℝ) : Set X :=
  {x : X | bigLipDeriv f x = ⊤}

/-- The infinity set $\ell^\infty(f) = \{x \in X \mid \mathrm{lip}\, f(x) = \infty\}$ of the little
Lipschitz derivative. -/
def littleLipInfSet (f : X → ℝ) : Set X :=
  {x : X | littleLipDeriv f x = ⊤}

/-- The infinity set $\mathbb{L}^\infty(f) = \{x \in X \mid \mathbb{L}\mathrm{ip}\, f(x) = \infty\}$
of the local Lipschitz derivative. -/
def localLipInfSet (f : X → ℝ) : Set X :=
  {x : X | localLipDeriv f x = ⊤}

/-- Definitional unfolding of `bigLipInfSet`. -/
theorem bigLipInfSet_def (f : X → ℝ) :
    bigLipInfSet f = {x : X | bigLipDeriv f x = ⊤} := by
  rfl

/-- Definitional unfolding of `littleLipInfSet`. -/
theorem littleLipInfSet_def (f : X → ℝ) :
    littleLipInfSet f = {x : X | littleLipDeriv f x = ⊤} := by
  rfl

/-- Definitional unfolding of `localLipInfSet`. -/
theorem localLipInfSet_def (f : X → ℝ) :
    localLipInfSet f = {x : X | localLipDeriv f x = ⊤} := by
  rfl

@[simp, grind =]
theorem mem_bigLipInfSet_iff {f : X → ℝ} {x : X} :
    x ∈ bigLipInfSet f ↔ bigLipDeriv f x = ⊤ :=
  Iff.rfl

@[simp, grind =]
theorem mem_littleLipInfSet_iff {f : X → ℝ} {x : X} :
    x ∈ littleLipInfSet f ↔ littleLipDeriv f x = ⊤ :=
  Iff.rfl

@[simp, grind =]
theorem mem_localLipInfSet_iff {f : X → ℝ} {x : X} :
    x ∈ localLipInfSet f ↔ localLipDeriv f x = ⊤ :=
  Iff.rfl

/-- Inclusion $\ell^\infty(f) \subseteq L^\infty(f)$. -/
theorem littleLipInfSet_subset_bigLipInfSet (f : X → ℝ) :
    littleLipInfSet f ⊆ bigLipInfSet f :=
  fun x hx ↦ eq_top_mono (littleLipDeriv_le_bigLipDeriv f x) hx

/-- Inclusion $L^\infty(f) \subseteq \mathbb{L}^\infty(f)$. -/
theorem bigLipInfSet_subset_localLipInfSet (f : X → ℝ) :
    bigLipInfSet f ⊆ localLipInfSet f :=
  fun x hx ↦ eq_top_mono (bigLipDeriv_le_localLipDeriv f x) hx

/-- Inclusion $\ell^\infty(f) \subseteq \mathbb{L}^\infty(f)$. -/
theorem littleLipInfSet_subset_localLipInfSet (f : X → ℝ) :
    littleLipInfSet f ⊆ localLipInfSet f :=
  (littleLipInfSet_subset_bigLipInfSet f).trans (bigLipInfSet_subset_localLipInfSet f)

/-- Every point of $\mathbb{L}^\infty(f)$ is a non-isolated point of $X$ (`x ∈ derivedSet univ`). -/
theorem localLipInfSet_subset_derivedSet (f : X → ℝ) :
    localLipInfSet f ⊆ derivedSet (Set.univ : Set X) := by
  intro x hx
  by_contra hnot
  have hzero := localLipDeriv_eq_zero_of_notMem_derivedSet f hnot
  rw [mem_localLipInfSet_iff, hzero] at hx
  exact ENNReal.zero_ne_top hx

/-- Every point of $L^\infty(f)$ is a non-isolated point of $X$. -/
theorem bigLipInfSet_subset_derivedSet (f : X → ℝ) :
    bigLipInfSet f ⊆ derivedSet (Set.univ : Set X) :=
  (bigLipInfSet_subset_localLipInfSet f).trans (localLipInfSet_subset_derivedSet f)

/-- Every point of $\ell^\infty(f)$ is a non-isolated point of $X$. -/
theorem littleLipInfSet_subset_derivedSet (f : X → ℝ) :
    littleLipInfSet f ⊆ derivedSet (Set.univ : Set X) :=
  (littleLipInfSet_subset_localLipInfSet f).trans (localLipInfSet_subset_derivedSet f)

/-! ### Descriptive Complexity of the Infinity Sets -/

/-- For any function `f : X → ℝ`, the local Lipschitz infinity set $\mathbb{L}^\infty(f)$ is closed
in `X`. -/
theorem isClosed_localLipInfSet (f : X → ℝ) : IsClosed (localLipInfSet f) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hlt : localLipDeriv f x < ⊤ := lt_top_iff_ne_top.mpr hx
  rw [localLipDeriv_eq_iInf_lipNormOn] at hlt
  obtain ⟨r, hlt'⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hr, hr_top⟩ := iInf_lt_iff.mp hlt'
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  change localLipDeriv f y ≠ ⊤
  rw [← lt_top_iff_ne_top, localLipDeriv_eq_iInf_lipNormOn]
  have hsub : Metric.ball y (r - dist y x) ⊆ Metric.ball x r :=
    Metric.ball_subset_ball' (by linarith)
  have hpos : 0 < r - dist y x := sub_pos.mpr (Metric.mem_ball.mp hy)
  exact (iInf₂_le (r - dist y x) hpos).trans_lt ((lipNormOn_mono f hsub).trans_lt hr_top)

/-- For any continuous function `f : X → ℝ`, the big Lipschitz infinity set $L^\infty(f)$ is a
$G_\delta$ subset of `X`. -/
theorem isGδ_bigLipInfSet {f : X → ℝ} (hf : Continuous f) : IsGδ (bigLipInfSet f) := by
  let g : ℕ → X → ℝ≥0∞ := fun n x ↦
    ⨆ (y : X) (_ : edist y x < ((n : ℝ≥0∞) + 1)⁻¹), edist (f y) (f x) / edist y x
  have hg_lsc : ∀ n : ℕ, LowerSemicontinuous (g n) := fun n ↦
    hf.lowerSemicontinuous_iSup_edist_div (((n : ℝ≥0∞) + 1)⁻¹)
  have heq : bigLipInfSet f = ⋂ n : ℕ, ⋂ m : ℕ, {x : X | (m : ℝ≥0∞) < g n x} := by
    ext x
    simp only [mem_bigLipInfSet_iff, bigLipDeriv_eq_localLipschitzConstant, mem_iInter,
      Set.mem_ofPred_eq]
    rw [TauCeti.localLipschitzConstant_eq_iInf_iSup (fun y hy ↦ by
      rw [edist_eq_zero.mp hy, edist_self])]
    rw [iInf_eq_top]
    refine forall_congr' fun n ↦ ⟨fun htop m ↦ ?_, fun hall ↦ ?_⟩
    · change (m : ℝ≥0∞) < ⨆ (y : X) (_ : edist y x < ((n : ℝ≥0∞) + 1)⁻¹),
        edist (f y) (f x) / edist y x
      rw [htop]
      exact ENNReal.natCast_lt_top m
    · by_contra hne
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hne
      exact lt_irrefl _ (hm.trans (hall m))
  rw [heq]
  exact IsGδ.iInter fun n ↦ IsGδ.iInter fun m ↦ ((hg_lsc n).isOpen_preimage (m : ℝ≥0∞)).isGδ

private lemma isClosed_forall_Ioo_le_lipAtScale {f : X → ℝ} (hf : Continuous f) (m k : ℕ) :
    IsClosed {x : X | ∀ r ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)),
      ((m : ℝ≥0∞) + 1) ≤ lipAtScale f r x} := by
  set F := {x : X | ∀ r ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)),
    ((m : ℝ≥0∞) + 1) ≤ lipAtScale f r x}
  rw [← closure_subset_iff_isClosed]
  intro x hx r ⟨hr₀, hr₁⟩
  set M : ℝ := (m : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hM_enn : ((m : ℝ≥0∞) + 1) = ENNReal.ofReal M := by
    dsimp [M]
    rw [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  rw [hM_enn]
  by_contra! hlt
  have hne_top : lipAtScale f r x ≠ ⊤ := hlt.ne_top
  set b : ℝ := (lipAtScale f r x).toReal
  have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
  have hb_enn : ENNReal.ofReal b = lipAtScale f r x := ENNReal.ofReal_toReal hne_top
  have hbM : b < M := (ENNReal.ofReal_lt_ofReal_iff hM_pos).mp (hb_enn ▸ hlt)
  set ε : ℝ := M - b
  have hε_pos : 0 < ε := sub_pos.mpr hbM
  have hε_le : ε ≤ M := by linarith
  set θ : ℝ := max (1 / 2) (1 - ε / (4 * M))
  have hθ₀ : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ₁ : θ < 1 := max_lt (by norm_num) (by
    have hdiv : 0 < ε / (4 * M) := by positivity
    linarith)
  have hθ_ge : 1 - ε / (4 * M) ≤ θ := le_max_right _ _
  set r' : ℝ := θ * r
  have hr'₀ : 0 < r' := mul_pos hθ₀ hr₀
  have hr'r : r' < r := mul_lt_of_lt_one_left hr₀ hθ₁
  have hr'₁ : r' < 1 / ((k : ℝ) + 1) := hr'r.trans hr₁
  set η : ℝ := ε * r / 4
  have hη : 0 < η := by positivity
  have hnhds : Metric.ball x (r - r') ∩ (f ⁻¹' Metric.ball (f x) η) ∈ 𝓝 x :=
    inter_mem (Metric.ball_mem_nhds x (sub_pos.mpr hr'r))
      (hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f x) hη))
  obtain ⟨y, ⟨hy_ball, hy_f⟩, hyF⟩ := (mem_closure_iff_nhds.mp hx) _ hnhds
  have hy_scale : ENNReal.ofReal M ≤ lipAtScale f r' y :=
    hM_enn ▸ hyF r' ⟨hr'₀, hr'₁⟩
  have hMε_pos : 0 < M - ε / 4 := by linarith
  have hlt_scale : ENNReal.ofReal (M - ε / 4) < lipAtScale f r' y := by
    refine lt_of_lt_of_le ?_ hy_scale
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by linarith)
  obtain ⟨u, hu_ball, hu_gt⟩ := lt_biSup_iff.mp hlt_scale
  have hu_quot : M - ε / 4 < |f y - f u| / r' := by
    by_contra! hle
    exact not_le_of_gt hu_gt (ENNReal.ofReal_le_ofReal hle)
  have hu_diff : (M - ε / 4) * r' < |f y - f u| := (lt_div_iff₀ hr'₀).mp hu_quot
  have hu_in_x : u ∈ Metric.ball x r := by
    rw [Metric.mem_ball] at hu_ball hy_ball ⊢
    linarith [dist_triangle u y x]
  have hfyx : |f y - f x| < η := by simpa [Real.dist_eq] using hy_f
  have htri : |f y - f u| ≤ |f y - f x| + |f x - f u| := abs_sub_le (f y) (f x) (f u)
  have hprod : M - ε / 2 ≤ (M - ε / 4) * θ := by
    have hmul : (M - ε / 4) * (1 - ε / (4 * M)) ≤ (M - ε / 4) * θ :=
      mul_le_mul_of_nonneg_left hθ_ge hMε_pos.le
    have hid : (M - ε / 4) * (1 - ε / (4 * M)) = M - ε / 2 + ε ^ 2 / (16 * M) := by
      field_simp [hM_pos.ne']
      ring
    have hsq : 0 ≤ ε ^ 2 / (16 * M) := by positivity
    linarith
  have hmul_r : (M - ε / 2) * r ≤ (M - ε / 4) * r' := by
    dsimp [r']
    nlinarith
  have hfxu : b * r < |f x - f u| := by
    dsimp [η, ε] at hfyx hmul_r ⊢
    nlinarith
  have hb_lt_quot : b < |f x - f u| / r := (lt_div_iff₀ hr₀).mpr hfxu
  have hcontr : lipAtScale f r x < lipAtScale f r x := by
    calc
      lipAtScale f r x = ENNReal.ofReal b := hb_enn.symm
      _ < ENNReal.ofReal (|f x - f u| / r) :=
        (ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith [mul_nonneg hb_nonneg hr₀.le]) hr₀)).mpr
          hb_lt_quot
      _ ≤ lipAtScale f r x := le_biSup (fun z ↦ ENNReal.ofReal (|f x - f z| / r)) hu_in_x
  exact lt_irrefl _ hcontr

/-- For any continuous function `f : X → ℝ`, the little Lipschitz infinity set $\ell^\infty(f)$ is
an $F_{\sigma\delta}$ subset (`Descriptive.IsBoldfacePi0 3`) of `X`. -/
theorem isBoldfacePi0_three_littleLipInfSet {f : X → ℝ} (hf : Continuous f) :
    Descriptive.IsBoldfacePi0 3 (littleLipInfSet f) := by
  let F : ℕ → ℕ → Set X := fun m k ↦
    {x : X | ∀ r ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)), ((m : ℝ≥0∞) + 1) ≤ lipAtScale f r x}
  have heq : littleLipInfSet f = ⋂ m : ℕ, ⋃ k : ℕ, F m k := by
    ext x
    simp only [mem_littleLipInfSet_iff, mem_iInter, mem_iUnion]
    constructor
    · intro htop m
      rw [littleLipDeriv_def, Filter.liminf_eq_iSup_iInf] at htop
      have hlt_top : ((m : ℝ≥0∞) + 1) < ⨆ s ∈ 𝓝[>] (0 : ℝ), ⨅ r ∈ s, lipAtScale f r x := by
        rw [htop]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top m, ENNReal.one_lt_top⟩
      obtain ⟨s, hs, hms⟩ := lt_biSup_iff.mp hlt_top
      obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      refine ⟨k, fun r hr ↦ ?_⟩
      have hrs : r ∈ s := hδs ⟨hr.1, hr.2.trans hk⟩
      exact hms.le.trans (biInf_le (fun r' ↦ lipAtScale f r' x) hrs)
    · intro hall
      refine littleLipDeriv_eq_top_of_forall_Ioo fun M ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_ge M
      obtain ⟨k, hxk⟩ := hall m
      refine ⟨1 / ((k : ℝ) + 1), by positivity, fun r hr ↦ ?_⟩
      have hle : ENNReal.ofReal M ≤ ((m : ℝ≥0∞) + 1) := by
        have hM1 : M ≤ (m : ℝ) + 1 := by linarith
        calc
          ENNReal.ofReal M ≤ ENNReal.ofReal ((m : ℝ) + 1) := ENNReal.ofReal_le_ofReal hM1
          _ = ((m : ℝ≥0∞) + 1) := by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one]
      exact hle.trans (hxk r hr)
  rw [Descriptive.isBoldfacePi0_add_two_iff]
  refine ⟨fun m ↦ ⋃ k : ℕ, F m k, fun m ↦ ?_, heq⟩
  rw [Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed]
  exact ⟨fun k ↦ F m k, fun k ↦ isClosed_forall_Ioo_le_lipAtScale hf m k, rfl⟩

/-- Combined Borel classification of the three Lipschitz infinity sets for a continuous function
`f : X → ℝ`: $\mathbb{L}^\infty(f)$ is closed, $L^\infty(f)$ is $G_\delta$, and $\ell^\infty(f)$ is
$F_{\sigma\delta}$ (`Descriptive.IsBoldfacePi0 3`). -/
theorem isClosed_localLipInfSet_and_isGδ_and_isFσδ {f : X → ℝ} (hf : Continuous f) :
    IsClosed (localLipInfSet f) ∧ IsGδ (bigLipInfSet f) ∧
      Descriptive.IsBoldfacePi0 3 (littleLipInfSet f) :=
  ⟨isClosed_localLipInfSet f, isGδ_bigLipInfSet hf, isBoldfacePi0_three_littleLipInfSet hf⟩

end MetricSpace

/-! ### Sensitivity of $\ell^\infty(f)$ Under Topologically Equivalent Metrics -/

section CubicExample

/-- For the identity function on Euclidean `ℝ`, every positive scale `r > 0` has
`lipAtScale id r 0 = 1`. -/
theorem lipAtScale_id_zero {r : ℝ} (hr : 0 < r) :
    lipAtScale (id : ℝ → ℝ) r 0 = 1 := by
  refine le_antisymm (lipAtScale_le_iff.mpr fun u hu ↦ ?_) ?_
  · have hu' : |u| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp hu
    have hdiv : |(0 : ℝ) - u| / r ≤ 1 := by
      rw [zero_sub, abs_neg]
      exact (div_le_one hr).mpr hu'.le
    exact (ENNReal.ofReal_le_ofReal hdiv).trans (by simp)
  · by_contra! hlt
    set b : ℝ := (lipAtScale (id : ℝ → ℝ) r 0).toReal
    have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
    have hb_enn : ENNReal.ofReal b = lipAtScale (id : ℝ → ℝ) r 0 :=
      ENNReal.ofReal_toReal hlt.ne_top
    have hb1 : b < 1 := by
      have h1 : ENNReal.ofReal b < ENNReal.ofReal 1 := by simpa [hb_enn] using hlt
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h1
    set u : ℝ := (b + 1) / 2 * r
    have hu_pos : 0 < u := mul_pos (by linarith) hr
    have hu_lt : u < r := by
      dsimp [u]
      nlinarith
    have hu_ball : u ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu_pos]
      exact hu_lt
    have hquot : |(0 : ℝ) - u| / r = (b + 1) / 2 := by
      rw [zero_sub, abs_neg, abs_of_pos hu_pos]
      dsimp [u]
      field_simp [hr.ne']
    have hle := le_lipAtScale_of_mem_ball (f := (id : ℝ → ℝ)) hr hu_ball
    simp only [id_eq, hquot, ← hb_enn] at hle
    have hge : (b + 1) / 2 ≤ b :=
      (ENNReal.ofReal_le_ofReal_iff hb_nonneg).mp hle
    linarith

/-- In the Euclidean metric on `ℝ`, the identity function satisfies `littleLipDeriv id 0 = 1`. -/
theorem littleLipDeriv_id_zero :
    littleLipDeriv (id : ℝ → ℝ) 0 = 1 := by
  rw [littleLipDeriv_def]
  have hev : (fun r : ℝ ↦ lipAtScale (id : ℝ → ℝ) r 0) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact lipAtScale_id_zero hr
  rw [Filter.liminf_congr hev]
  exact Filter.liminf_const (1 : ℝ≥0∞)

/-- In the Euclidean metric on `ℝ`, `0` does not belong to `littleLipInfSet id`. -/
theorem zero_notMem_littleLipInfSet_id :
    (0 : ℝ) ∉ littleLipInfSet (id : ℝ → ℝ) := by
  simp [littleLipDeriv_id_zero]

/-- Copy of `ℝ` equipped with the topologically equivalent metric
`dist x y = |x.val ^ 3 - y.val ^ 3|`. -/
@[ext]
structure CubicReal where
  /-- Underlying real coordinate of a point in `CubicReal`. -/
  val : ℝ

private lemma strictMono_cube : StrictMono (fun t : ℝ ↦ t ^ 3) := by
  intro a b hab
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hfac : b ^ 3 - a ^ 3 = (b - a) * ((a + b / 2) ^ 2 + 3 * b ^ 2 / 4) := by ring
  have hq : 0 < (a + b / 2) ^ 2 + 3 * b ^ 2 / 4 := by
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := hab.ne
      have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      linarith
    · have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      have hnonneg : 0 ≤ (a + b / 2) ^ 2 := sq_nonneg _
      linarith
  have hpos : 0 < b ^ 3 - a ^ 3 := by
    rw [hfac]
    exact mul_pos hsub hq
  linarith

private lemma surjective_cube : Function.Surjective (fun t : ℝ ↦ t ^ 3) := by
  intro y
  set M : ℝ := |y| + 1
  have hM_ge : 1 ≤ M := by
    dsimp [M]
    linarith [abs_nonneg y]
  have h_le : -M ≤ M := by linarith
  have h_neg_y : -M ≤ y := by
    dsimp [M]
    linarith [neg_abs_le y]
  have h_y_pos : y ≤ M := by
    dsimp [M]
    linarith [le_abs_self y]
  have hM_pow : M ≤ M ^ 3 := by
    have h1 : 1 ≤ M ^ 2 := by nlinarith
    nlinarith
  have h_low : (-M) ^ 3 ≤ y := by
    have h1 : (-M) ^ 3 = -(M ^ 3) := by ring
    linarith
  have h_high : y ≤ M ^ 3 := h_y_pos.trans hM_pow
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 3) (Set.Icc (-M) M) :=
    (continuous_pow 3).continuousOn
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc h_le hcont ⟨h_low, h_high⟩
  exact ⟨t, ht⟩

private noncomputable def cubeOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun t : ℝ ↦ t ^ 3) strictMono_cube surjective_cube

/-- Metric space structure on `CubicReal` with distance `|x.val ^ 3 - y.val ^ 3|`. -/
noncomputable instance instMetricSpaceCubicReal : MetricSpace CubicReal :=
  MetricSpace.induced (fun x : CubicReal ↦ x.val ^ 3)
    (by intro _ _ hxy; exact CubicReal.ext (strictMono_cube.injective hxy)) inferInstance

@[simp, grind =]
theorem CubicReal.dist_eq (x y : CubicReal) :
    dist x y = |x.val ^ 3 - y.val ^ 3| :=
  Real.dist_eq (x.val ^ 3) (y.val ^ 3)

/-- Coordinate homeomorphism `CubicReal ≃ₜ ℝ` witnessing that the cubic metric `|x^3 - y^3|` is
topologically equivalent to the standard Euclidean metric on `ℝ`. -/
def cubicRealHomeomorph : CubicReal ≃ₜ ℝ where
  toFun x := x.val
  invFun t := ⟨t⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have heq : (fun x : CubicReal ↦ x.val) =
        fun x : CubicReal ↦ cubeOrderIso.symm (x.val ^ 3) := by
      ext x
      exact (cubeOrderIso.symm_apply_apply x.val).symm
    rw [heq]
    exact cubeOrderIso.symm.continuous.comp continuous_induced_dom
  continuous_invFun :=
    continuous_induced_rng.mpr (continuous_pow 3)

@[simp, grind =]
theorem cubicRealHomeomorph_apply (x : CubicReal) :
    cubicRealHomeomorph x = x.val := by
  rfl

@[simp, grind =]
theorem cubicRealHomeomorph_symm_apply (t : ℝ) :
    cubicRealHomeomorph.symm t = ⟨t⟩ := by
  rfl

/-- Under the topologically equivalent cubic metric on `CubicReal`, the coordinate map
`CubicReal.val` has infinite little Lipschitz derivative at `⟨0⟩`. -/
theorem littleLipDeriv_cubicReal_val_zero :
    littleLipDeriv CubicReal.val ⟨0⟩ = ⊤ := by
  refine littleLipDeriv_eq_top_of_forall_Ioo fun M ↦ ?_
  set M' : ℝ := max M 1
  have hM'_ge : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := zero_lt_one.trans_le hM'_ge
  set δ : ℝ := min 1 (1 / (2 * M' ^ 3))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ, fun r ⟨hr₀, hrδ⟩ ↦ ?_⟩
  have hr1 : r < 1 := hrδ.trans_le (min_le_left _ _)
  have hrM : r < 1 / (2 * M' ^ 3) := hrδ.trans_le (min_le_right _ _)
  set w : ℝ := cubeOrderIso.symm (r / 2)
  have hw_cube : w ^ 3 = r / 2 := cubeOrderIso.apply_symm_apply (r / 2)
  have hw_pos : 0 < w := by
    have h0 : cubeOrderIso 0 < cubeOrderIso w := by
      change (0 : ℝ) ^ 3 < w ^ 3
      linarith
    exact cubeOrderIso.lt_iff_lt.mp h0
  set u : CubicReal := ⟨w⟩
  have hu_ball : u ∈ Metric.ball (⟨0⟩ : CubicReal) r := by
    rw [Metric.mem_ball, CubicReal.dist_eq]
    have hdiff : u.val ^ 3 - (0 : ℝ) ^ 3 = r / 2 := by
      dsimp [u]
      linarith
    rw [hdiff, abs_of_pos (by linarith)]
    linarith
  have hMr_cube : (M' * r) ^ 3 ≤ w ^ 3 := by
    have hr_mul : r * (2 * M' ^ 3) < 1 := (lt_div_iff₀ (by positivity)).mp hrM
    have hr_sq : r ^ 2 ≤ r := by nlinarith
    have h_alg : (M' * r) ^ 3 = r * (r ^ 2 * M' ^ 3) := by ring
    rw [hw_cube, h_alg]
    nlinarith [pow_pos hM'_pos 3]
  have hMr_le : M' * r ≤ w := by
    change cubeOrderIso (M' * r) ≤ cubeOrderIso w at hMr_cube
    exact cubeOrderIso.le_iff_le.mp hMr_cube
  have hM_le : M * r ≤ |CubicReal.val ⟨0⟩ - CubicReal.val u| := by
    dsimp [u]
    rw [zero_sub, abs_neg, abs_of_pos hw_pos]
    exact (mul_le_mul_of_nonneg_right (le_max_left M 1) hr₀.le).trans hMr_le
  exact ofReal_le_lipAtScale_of_mem_ball hr₀ hu_ball hM_le

/-- Under the cubic metric on `CubicReal`, `⟨0⟩` belongs to `littleLipInfSet CubicReal.val`. -/
theorem mem_littleLipInfSet_cubicReal_val_zero :
    (⟨0⟩ : CubicReal) ∈ littleLipInfSet CubicReal.val :=
  littleLipDeriv_cubicReal_val_zero

end CubicExample

end Papers.arxiv_2504_06931
