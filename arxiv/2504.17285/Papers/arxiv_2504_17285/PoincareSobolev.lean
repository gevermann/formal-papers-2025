module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.StokesOseenExterior.BoundaryHierarchy
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-!
# Poincaré–Sobolev Inequality and Scale-Invariant Spherical Shell Estimates

In Lean with standard axioms, this module formalizes the $n$-dimensional Poincaré–Sobolev
inequality on bounded connected Lipschitz domains together with its exact positive-dilation
invariance and spherical-shell specialization for the stationary tropical climate system:

1. **General $n$-dimensional Poincaré–Sobolev inequality**: for $1 \le p < n$ and any bounded
   connected Lipschitz domain $\Omega \subset \mathbb{R}^n$, every $f \in W^{1,p}(\Omega)$ satisfies
   $\|f - f_\Omega\|_{L^{np/(n-p)}(\Omega)} \le C(n, p, \Omega) \|\nabla f\|_{L^p(\Omega)}$.
2. **Canonical scale-invariant constant `poincareSobolevConst`**: unconditionally positive and
   strictly invariant under positive dilations $R \cdot \Omega$ ($R > 0$).
3. **$n$-dimensional open spherical shells `TauCeti.PDE.sphericalShell`**: connectedness and
   uniform Lipschitz boundary regularity of $B(0, r_2) \setminus \overline{B}(0, r_1)$ ($n \ge 2$,
   $0 < r_1 < r_2$), yielding $R$-independence on $B(0, 2R) \setminus \overline{B}(0, R)$.
4. **Three-dimensional $C^1$ shell corollaries and sharpness**: estimates on
   $B(0, 2R) \setminus B(0, R) \subset \mathbb{R}^3$ (for $1 \le p < 3$ and $p = 2$, $p^\star = 6$)
   and counterexamples showing that subtracting the domain mean cannot be omitted.

## Main declarations

* `Papers.«arxiv-2504.17285».exists_poincareSobolev_w1p`: existence of a positive
  Poincaré–Sobolev constant on any bounded connected Lipschitz domain $\Omega \subset \mathbb{R}^n$
  for $1 \le p < n$.
* `Papers.«arxiv-2504.17285».poincareSobolevConst`,
  `Papers.«arxiv-2504.17285».poincareSobolevConst_pos`,
  `Papers.«arxiv-2504.17285».eLpNorm_sub_setAverage_le_poincareSobolevConst`,
  `Papers.«arxiv-2504.17285».memLp_sub_setAverage_of_isBoundedLipschitzDomain`,
  `Papers.«arxiv-2504.17285».lpNorm_sub_setAverage_le_poincareSobolevConst`,
  `Papers.«arxiv-2504.17285».poincareSobolevConst_smul_eq`: canonical positive Poincaré–Sobolev
  constant, its $W^{1,p}$ bound, and exact positive-dilation invariance.
* `Papers.«arxiv-2504.17285».smul_sphericalShell`,
  `Papers.«arxiv-2504.17285».isConnected_sphericalShell`,
  `Papers.«arxiv-2504.17285».isBoundedLipschitzDomain_sphericalShell`,
  `Papers.«arxiv-2504.17285».poincareSobolevConst_sphericalShell_two_mul`,
  `Papers.«arxiv-2504.17285».lpNorm_sub_setAverage_sphericalShell_le`: connectedness, bounded
  Lipschitz domain regularity, and $R$-independent Poincaré–Sobolev bound on concentric spherical
  shells `TauCeti.PDE.sphericalShell`.
* `Papers.«arxiv-2504.17285».poincareSobolevShell3Const`,
  `Papers.«arxiv-2504.17285».poincareSobolevShell3Const_pos`,
  `Papers.«arxiv-2504.17285».lpNorm_sub_setAverage_le_poincareSobolevShell3Const`,
  `Papers.«arxiv-2504.17285».lpNorm_sub_setAverage_le_poincareSobolevShell3Const_two`:
  smooth-function 3D shell inequalities on $B_{2R} \setminus B_R$.
* `Papers.«arxiv-2504.17285».not_exists_lpNorm_value_le_mul_norm_gradient`,
  `Papers.«arxiv-2504.17285».not_exists_shell3_lpNorm_le_mul_lpNorm_gradient`: sharpness witnesses
  showing that subtracting the mean value over the domain is indispensable.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.17285v1`):
* `\label{Lem2.2}` (lines 369–374) — `exists_poincareSobolev_w1p`, `poincareSobolevConst`,
  `poincareSobolevConst_pos`, `lpNorm_sub_setAverage_le_poincareSobolevConst`,
  `poincareSobolevConst_smul_eq`, `isConnected_sphericalShell`,
  `isBoundedLipschitzDomain_sphericalShell`, `poincareSobolevConst_sphericalShell_two_mul`,
  `poincareSobolevShell3Const`, `lpNorm_sub_setAverage_le_poincareSobolevShell3Const`,
  `lpNorm_sub_setAverage_le_poincareSobolevShell3Const_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter Function MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open scoped ContDiff ENNReal Gradient NNReal Pointwise

/-! ### 1. General $n$-Dimensional Poincaré–Sobolev Inequality on Bounded Lipschitz Domains -/

section GeneralPoincareSobolev

private lemma inv_sobolevConjugate_add_inv_dim {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < (n : ℝ)) :
    (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))⁻¹ + (n : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ := by
  have hp_pos : 0 < p := by linarith
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hnp_pos : 0 < (n : ℝ) - p := by linarith
  have hq_pos : 0 < (n : ℝ) * p / ((n : ℝ) - p) := div_pos (mul_pos hn_pos hp_pos) hnp_pos
  have hreal : ((n : ℝ) * p / ((n : ℝ) - p))⁻¹ + (n : ℝ)⁻¹ = p⁻¹ := by
    field_simp [hp_pos.ne', hn_pos.ne', hnp_pos.ne']; ring
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos hq_pos,
    ← ENNReal.ofReal_inv_of_pos hn_pos, ← ENNReal.ofReal_inv_of_pos hp_pos,
    ← ENNReal.ofReal_add (by positivity) (by positivity), hreal]

private lemma enorm_w1p_le_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : TauCeti.W1p μ Ω p) :
    ‖u‖ₑ ≤ ‖TauCeti.W1p.value u‖ₑ + ‖TauCeti.W1p.gradient u‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (TauCeti.W1p.norm_le_norm_value_add_norm_gradient u)

private lemma exists_poincareSobolev_model {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hq : q ≠ ⊤) (hexp : q⁻¹ + (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = p⁻¹)
    (hLD : (V : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hbdd : Bornology.IsBounded (V : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (V : Set (WithLp 2 (ℝ × E))))
    (hvol0 : volume (V : Set (WithLp 2 (ℝ × E))) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : TauCeti.W1p volume V p,
      eLpNorm (fun z ↦ TauCeti.W1p.value v z - ⨍ y in (V : Set (WithLp 2 (ℝ × E))),
          TauCeti.W1p.value v y) q (volume.restrict V) ≤
        ENNReal.ofReal C * ‖TauCeti.W1p.gradient v‖ₑ := by
  have : IsFiniteMeasure (volume.restrict (V : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.mpr hbdd.measure_lt_top.ne
  obtain ⟨C_PW, hC_PW_nn, hPW⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith
      (Ω := V) (p := p) hLD hbdd hconn subset_rfl hvol0
  obtain ⟨C_S, hSob⟩ := TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
    (Ω := V) (p := p) (pstar := q) hq hexp hLD hbdd le_rfl
  refine ⟨(C_S : ℝ) * (C_PW + 1) + 1, by positivity, fun v ↦ ?_⟩
  set m : ℝ := ⨍ y in (V : Set (WithLp 2 (ℝ × E))), TauCeti.W1p.value v y
  let w : TauCeti.W1p volume V p := v - TauCeti.W1p.const m
  have hw_val : TauCeti.W1p.value w =ᵐ[volume.restrict (V : Set (WithLp 2 (ℝ × E)))]
      fun z ↦ TauCeti.W1p.value v z - m := by
    filter_upwards [TauCeti.W1p.value_sub_ae v (TauCeti.W1p.const m),
      Lp.coeFn_const p (volume.restrict (V : Set (WithLp 2 (ℝ × E)))) m] with z hz1 hz2
    rw [hz1, Pi.sub_apply, TauCeti.W1p.value_const, hz2, Function.const_apply]
  have hw_grad : TauCeti.W1p.gradient w = TauCeti.W1p.gradient v := by
    rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const, sub_zero]
  have hw_enorm : ‖w‖ₑ ≤ ENNReal.ofReal (C_PW + 1) * ‖TauCeti.W1p.gradient v‖ₑ := by
    have hval_le : ‖TauCeti.W1p.value w‖ₑ ≤ ENNReal.ofReal C_PW * ‖TauCeti.W1p.gradient v‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae hw_val]; exact hPW v
    calc ‖w‖ₑ ≤ ‖TauCeti.W1p.value w‖ₑ + ‖TauCeti.W1p.gradient v‖ₑ := by
          simpa only [hw_grad] using enorm_w1p_le_add w
      _ ≤ ENNReal.ofReal C_PW * ‖TauCeti.W1p.gradient v‖ₑ + ‖TauCeti.W1p.gradient v‖ₑ :=
          add_le_add_left hval_le _
      _ = ENNReal.ofReal (C_PW + 1) * ‖TauCeti.W1p.gradient v‖ₑ := by
          rw [ENNReal.ofReal_add hC_PW_nn zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
  rw [eLpNorm_congr_ae hw_val.symm]
  calc eLpNorm (TauCeti.W1p.value w) q (volume.restrict V)
      ≤ (C_S : ℝ≥0∞) * ‖w‖ₑ := hSob w
    _ ≤ (C_S : ℝ≥0∞) * (ENNReal.ofReal (C_PW + 1) * ‖TauCeti.W1p.gradient v‖ₑ) :=
        mul_le_mul_right hw_enorm _
    _ = ENNReal.ofReal ((C_S : ℝ) * (C_PW + 1)) * ‖TauCeti.W1p.gradient v‖ₑ := by
        rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C_S.coe_nonneg]
    _ ≤ ENNReal.ofReal ((C_S : ℝ) * (C_PW + 1) + 1) * ‖TauCeti.W1p.gradient v‖ₑ :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

private lemma exists_eLpNorm_poincareSobolev_w1p {n : ℕ} {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hp1 : 1 ≤ p) (hpn : p < (n : ℝ))
    (hΩ : IsBoundedLipschitzDomain Ω) (hconn : IsConnected Ω) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ∃ C : ℝ, 0 < C ∧ ∀ f : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ (ENNReal.ofReal p),
      eLpNorm (fun x ↦ TauCeti.W1p.value f x - ⨍ y in Ω, TauCeti.W1p.value f y)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict Ω) ≤
        ENNReal.ofReal C * ‖TauCeti.W1p.gradient f‖ₑ := by
  dsimp only
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hn1 : 1 < n := by exact_mod_cast lt_of_le_of_lt hp1 hpn
  have hn_pos : 0 < n := by omega
  set p_enn : ℝ≥0∞ := ENNReal.ofReal p
  set q_enn : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))
  obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hn_pos
  let e := TauCeti.PDE.euclideanSplitEquiv hn_pos
  let g := e.symm.toAffineIsometryEquiv
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  let V : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
    ⟨e '' Ω, e.toHomeomorph.isOpenMap Ω hΩ.isOpen⟩
  let Vset : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := (V : Set _)
  have hVU : Vset = g ⁻¹' (U : Set _) := by
    ext y
    simp only [Vset, V, U, Opens.coe_mk, mem_preimage, g,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, e.symm_apply_apply]; exact hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have hVU' : Vset = e.symm ⁻¹' Ω := by simpa [g, U] using hVU
  have hconnV : IsPreconnected Vset := hconn.isPreconnected.image e e.continuous.continuousOn
  have hvolV0 : volume Vset ≠ 0 := (V.isOpen.measure_pos volume (hconn.nonempty.image e)).ne'
  have hexp : q_enn⁻¹ +
      (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0∞)⁻¹ = p_enn⁻¹ := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    exact inv_sobolevConjugate_add_inv_dim hp1 hpn
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_poincareSobolev_model ENNReal.ofReal_ne_top hexp hLD hbdd hconnV hvolV0
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  let v : TauCeti.W1p volume V p_enn := TauCeti.W1p.compAffineIsometryEquivL g hVU f
  have hv_val := TauCeti.W1p.value_compAffineIsometryEquivL_ae g hVU f
  have hv_grad := TauCeti.W1p.gradient_compAffineIsometryEquivL_ae g hVU f
  have hmp : MeasurePreserving e.symm (volume.restrict Vset) (volume.restrict Ω) := by
    simpa only [← hVU'] using e.symm.measurePreserving.restrict_preimage hΩ.isOpen.measurableSet
  have havg : (⨍ y in Vset, TauCeti.W1p.value v y) = ⨍ x in Ω, TauCeti.W1p.value f x := by
    have hvol : volume Vset = volume Ω := by
      simpa only [preimage_univ, Measure.restrict_apply_univ] using
        hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
    rw [average_congr hv_val, setAverage_eq, setAverage_eq, measureReal_def, measureReal_def, hvol]
    congr 1
    exact hmp.integral_comp e.symm.toHomeomorph.measurableEmbedding (fun x ↦ TauCeti.W1p.value f x)
  have hlhs : eLpNorm (fun x ↦ TauCeti.W1p.value f x - ⨍ y in Ω, TauCeti.W1p.value f y) q_enn
      (volume.restrict Ω) =
      eLpNorm (fun z ↦ TauCeti.W1p.value v z - ⨍ y in Vset, TauCeti.W1p.value v y)
        q_enn (volume.restrict Vset) := by
    rw [havg]
    have hcomp := eLpNorm_comp_measurePreserving (p := q_enn)
      (g := fun x ↦ TauCeti.W1p.value f x - ⨍ y in Ω, TauCeti.W1p.value f y)
      ((Lp.memLp (TauCeti.W1p.value f)).aestronglyMeasurable.sub aestronglyMeasurable_const) hmp
    dsimp only [Opens.coe_mk] at hcomp
    rw [← hcomp]
    exact eLpNorm_congr_ae (hv_val.symm.mono fun z hz ↦ by
      dsimp only [Function.comp_apply, v]
      dsimp only at hz
      rw [← hz]
      rfl)
  have hrhs : ‖TauCeti.W1p.gradient v‖ₑ = ‖TauCeti.W1p.gradient f‖ₑ := by
    rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hv_grad]
    have hfg := Lp.memLp (TauCeti.W1p.gradient f)
    have hmeas : AEStronglyMeasurable (fun z ↦ TauCeti.W1p.gradient f (e.symm z))
        (volume.restrict Vset) := hfg.aestronglyMeasurable.comp_measurePreserving hmp
    have hnorm : eLpNorm (fun z ↦ g.linearIsometryEquiv.symm (TauCeti.W1p.gradient f (g z))) p_enn
        (volume.restrict Vset) =
        eLpNorm (fun z ↦ TauCeti.W1p.gradient f (e.symm z)) p_enn (volume.restrict Vset) :=
      eLpNorm_congr_norm_ae
        (g.linearIsometryEquiv.symm.continuous.comp_aestronglyMeasurable hmeas) hmeas
        (Eventually.of_forall fun z ↦ g.linearIsometryEquiv.symm.norm_map _)
    rw [hnorm]
    exact eLpNorm_comp_measurePreserving (p := p_enn) hfg.aestronglyMeasurable hmp
  rw [hlhs, ← hrhs]
  exact hC v

/-- **Poincaré–Sobolev inequality on bounded connected Lipschitz domains in $\mathbb{R}^n$.**
For $1 \le p < n$ and any bounded connected Lipschitz domain $\Omega \subset \mathbb{R}^n$, there
exists a constant $C > 0$ such that every $f \in W^{1,p}(\Omega)$ satisfies
$\|f - f_\Omega\|_{L^{np/(n-p)}(\Omega)} \le C \|\nabla f\|_{L^p(\Omega)}$. -/
theorem exists_poincareSobolev_w1p {n : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hp1 : 1 ≤ p) (hpn : p < (n : ℝ))
    (hΩ : IsBoundedLipschitzDomain Ω) (hconn : IsConnected Ω) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ∃ C : ℝ, 0 < C ∧ ∀ f : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ (ENNReal.ofReal p),
      lpNorm (fun x ↦ TauCeti.W1p.value f x - ⨍ y in Ω, TauCeti.W1p.value f y)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict Ω) ≤
        C * ‖TauCeti.W1p.gradient f‖ := by
  dsimp only
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_poincareSobolev_w1p hp1 hpn hΩ hconn
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) (hC f)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le, toReal_eNorm] at htr

end GeneralPoincareSobolev

/-! ### 2. Canonical Positive Scale-Invariant Constant `poincareSobolevConst` -/

section CanonicalConstant

private def poincareSobolevSet (n : ℕ) (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {C : ℝ | 0 ≤ C ∧ ∀ (hp1 : 1 ≤ p), p < (n : ℝ) → ∀ (hopen : IsOpen Ω),
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ∀ f : TauCeti.W1p volume ⟨Ω, hopen⟩ (ENNReal.ofReal p),
      eLpNorm (fun x ↦ TauCeti.W1p.value f x - ⨍ y in Ω, TauCeti.W1p.value f y)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict Ω) ≤
        ENNReal.ofReal C * ‖TauCeti.W1p.gradient f‖ₑ}

/-- Canonical strictly positive Poincaré–Sobolev constant $C(n, p, \Omega)$ defined as $1$ plus the
infimum of all nonnegative constants $C$ controlling the $L^{np/(n-p)}(\Omega)$ seminorm of
$f - f_\Omega$ by $C \|\nabla f\|_{L^p(\Omega)}$ on $W^{1,p}(\Omega)$. -/
def poincareSobolevConst (n : ℕ) (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ (hp1 : 1 ≤ p), p < (n : ℝ) → ∀ (hopen : IsOpen Ω),
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ∀ f : TauCeti.W1p volume ⟨Ω, hopen⟩ (ENNReal.ofReal p),
      eLpNorm (fun x ↦ TauCeti.W1p.value f x - ⨍ y in Ω, TauCeti.W1p.value f y)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict Ω) ≤
        ENNReal.ofReal C * ‖TauCeti.W1p.gradient f‖ₑ} + 1

/-- Definitional unfolding of `poincareSobolevConst`. -/
theorem poincareSobolevConst_def (n : ℕ) (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    poincareSobolevConst n p Ω =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ (hp1 : 1 ≤ p), p < (n : ℝ) → ∀ (hopen : IsOpen Ω),
        let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
        ∀ f : TauCeti.W1p volume ⟨Ω, hopen⟩ (ENNReal.ofReal p),
          eLpNorm (fun x ↦ TauCeti.W1p.value f x - ⨍ y in Ω, TauCeti.W1p.value f y)
            (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict Ω) ≤
            ENNReal.ofReal C * ‖TauCeti.W1p.gradient f‖ₑ} + 1 := by rfl

private lemma poincareSobolevConst_eq_sInf_add_one (n : ℕ) (p : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    poincareSobolevConst n p Ω = sInf (poincareSobolevSet n p Ω) + 1 := by rfl

/-- Unconditional strict positivity of `poincareSobolevConst n p Ω`. -/
theorem poincareSobolevConst_pos (n : ℕ) (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    0 < poincareSobolevConst n p Ω := by
  rw [poincareSobolevConst_eq_sInf_add_one]
  linarith [Real.sInf_nonneg (s := poincareSobolevSet n p Ω) fun _ hC ↦ hC.1]

/-- Extended-norm Poincaré–Sobolev bound on bounded connected Lipschitz domains with constant
`poincareSobolevConst n p Ω`. -/
theorem eLpNorm_sub_setAverage_le_poincareSobolevConst {n : ℕ} {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hp1 : 1 ≤ p) (hpn : p < (n : ℝ))
    (hΩ : IsBoundedLipschitzDomain Ω) (hconn : IsConnected Ω) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ∀ f : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ (ENNReal.ofReal p),
      eLpNorm (fun x ↦ TauCeti.W1p.value f x - ⨍ y in Ω, TauCeti.W1p.value f y)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict Ω) ≤
        ENNReal.ofReal (poincareSobolevConst n p Ω) * ‖TauCeti.W1p.gradient f‖ₑ := by
  dsimp only
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_eLpNorm_poincareSobolev_w1p hp1 hpn hΩ hconn
  have hne : (poincareSobolevSet n p Ω).Nonempty := ⟨C₀, hC₀_pos.le, fun _ _ _ ↦ hC₀⟩
  have hlt : sInf (poincareSobolevSet n p Ω) < poincareSobolevConst n p Ω := by
    rw [poincareSobolevConst_eq_sInf_add_one]; linarith
  obtain ⟨C₁, hC₁_mem, hC₁_lt⟩ := exists_lt_of_csInf_lt hne hlt
  exact fun f ↦ (hC₁_mem.2 hp1 hpn hΩ.isOpen f).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₁_lt.le) _)

/-- Every $f \in W^{1,p}(\Omega)$ ($1 \le p < n$) on a bounded connected Lipschitz domain satisfies
$f - f_\Omega \in L^{np/(n-p)}(\Omega)$. -/
theorem memLp_sub_setAverage_of_isBoundedLipschitzDomain {n : ℕ} {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hp1 : 1 ≤ p) (hpn : p < (n : ℝ))
    (hΩ : IsBoundedLipschitzDomain Ω) (hconn : IsConnected Ω) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ∀ f : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ (ENNReal.ofReal p),
      MemLp (fun x ↦ TauCeti.W1p.value f x - ⨍ y in Ω, TauCeti.W1p.value f y)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict Ω) := by
  dsimp only
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  exact fun f ↦ memLp_iff.mpr
    ((eLpNorm_sub_setAverage_le_poincareSobolevConst hp1 hpn hΩ hconn f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top))

/-- **Poincaré–Sobolev inequality with `poincareSobolevConst`:** on any bounded connected Lipschitz
domain $\Omega \subset \mathbb{R}^n$ with $1 \le p < n$, every $f \in W^{1,p}(\Omega)$ satisfies
$\|f - f_\Omega\|_{L^{np/(n-p)}(\Omega)} \le C(n, p, \Omega) \|\nabla f\|_{L^p(\Omega)}$. -/
theorem lpNorm_sub_setAverage_le_poincareSobolevConst {n : ℕ} {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hp1 : 1 ≤ p) (hpn : p < (n : ℝ))
    (hΩ : IsBoundedLipschitzDomain Ω) (hconn : IsConnected Ω) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ∀ f : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ (ENNReal.ofReal p),
      lpNorm (fun x ↦ TauCeti.W1p.value f x - ⨍ y in Ω, TauCeti.W1p.value f y)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict Ω) ≤
        poincareSobolevConst n p Ω * ‖TauCeti.W1p.gradient f‖ := by
  dsimp only
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  intro f
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
    (eLpNorm_sub_setAverage_le_poincareSobolevConst hp1 hpn hΩ hconn f)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (poincareSobolevConst_pos n p Ω).le,
    toReal_eNorm] at htr

private lemma poincareSobolevSet_subset_smul {n : ℕ} {p R : ℝ} (hR : 0 < R)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    poincareSobolevSet n p Ω ⊆ poincareSobolevSet n p (R • Ω) := by
  rintro C ⟨hC_nn, hC⟩
  refine ⟨hC_nn, fun hp1 hpn hopenR ↦ ?_⟩
  dsimp only
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  intro g
  have hp_pos : 0 < p := by linarith
  have hn_pos_r : 0 < (n : ℝ) := by linarith
  have hnp_pos : 0 < (n : ℝ) - p := by linarith
  set q_real : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
  have hq_pos : 0 < q_real := div_pos (mul_pos hn_pos_r hp_pos) hnp_pos
  set p_enn : ℝ≥0∞ := ENNReal.ofReal p
  set q_enn : ℝ≥0∞ := ENNReal.ofReal q_real
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ R • x
  have hpre : Φ ⁻¹' (R • Ω) = Ω := Set.ext fun x ↦
    ⟨fun ⟨y, hy, hyx⟩ ↦ smul_right_injective (EuclideanSpace ℝ (Fin n)) hR.ne' hyx ▸ hy,
      fun hx ↦ Set.smul_mem_smul_set hx⟩
  have hopen : IsOpen Ω := hpre ▸ hopenR.preimage (continuous_const_smul R)
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hopen⟩
  let V : Opens (EuclideanSpace ℝ (Fin n)) := ⟨R • Ω, hopenR⟩
  have hΦ_fderiv : ∀ x : EuclideanSpace ℝ (Fin n),
      fderiv ℝ Φ x = R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ ((hasFDerivAt_id x).const_smul R).fderiv
  have hΦ_diff : DifferentiableOn ℝ Φ U := (differentiable_id.const_smul R).differentiableOn
  have hΦ_inj : InjOn Φ U := (smul_right_injective (EuclideanSpace ℝ (Fin n)) hR.ne').injOn
  have hΦ_maps : MapsTo Φ U V := fun _ hx ↦ Set.smul_mem_smul_set hx
  have hΦ_norm : ∀ x ∈ (U : Set _), ‖fderiv ℝ Φ x‖ ≤ R := fun x _ ↦ by
    rw [hΦ_fderiv x, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le ContinuousLinearMap.norm_id_le
  have hc_pos : 0 < R ^ n := pow_pos hR n
  have hΦ_det : ∀ x ∈ (U : Set _), R ^ n ≤ |(fderiv ℝ Φ x).det| := fun x _ ↦ by
    have hdet : (fderiv ℝ Φ x).det = R ^ n := by
      rw [hΦ_fderiv x]
      change LinearMap.det (R • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) = R ^ n
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    rw [hdet, abs_of_pos hc_pos]
  obtain ⟨f, hf_val, hf_grad0⟩ : ∃ f : TauCeti.W1p volume U p_enn,
      TauCeti.W1p.value f =ᵐ[volume.restrict Ω] (fun x ↦ TauCeti.W1p.value g (Φ x)) ∧
      TauCeti.W1p.gradient f =ᵐ[volume.restrict Ω]
        fun x ↦ (fderiv ℝ Φ x).adjoint (TauCeti.W1p.gradient g (Φ x)) :=
    ⟨TauCeti.W1p.compL Φ ENNReal.ofReal_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm hc_pos hΦ_det g,
      TauCeti.W1p.value_compL_ae Φ ENNReal.ofReal_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm hc_pos
        hΦ_det g,
      TauCeti.W1p.gradient_compL_ae Φ ENNReal.ofReal_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm hc_pos
        hΦ_det g⟩
  have hf_grad : TauCeti.W1p.gradient f =ᵐ[volume.restrict Ω]
      fun x ↦ R • TauCeti.W1p.gradient g (Φ x) := by
    filter_upwards [hf_grad0] with x hx
    rw [hx, hΦ_fderiv x, map_smul, ContinuousLinearMap.adjoint_id, smul_apply,
      ContinuousLinearMap.id_apply]
  have he : MeasurableEmbedding Φ := measurableEmbedding_const_smul₀ hR.ne'
  have hmap_rest : (volume.restrict Ω).map Φ =
      ENNReal.ofReal ((R ^ n)⁻¹) • volume.restrict (R • Ω) := by
    nth_rw 1 [← hpre]
    rw [← he.restrict_map, Measure.map_addHaar_smul volume hR.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr hc_pos), Measure.restrict_smul]
  have havg : (⨍ x in Ω, TauCeti.W1p.value f x) = ⨍ z in R • Ω, TauCeti.W1p.value g z := by
    rw [average_congr hf_val, setAverage_eq, setAverage_eq, ← he.integral_map, hmap_rest,
      integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le),
      measureReal_def, measureReal_def, Measure.addHaar_smul_of_nonneg volume hR.le,
      finrank_euclideanSpace_fin, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
    simp only [smul_eq_mul, mul_inv_rev]; ring
  set a : ℝ := R ^ (1 - (n : ℝ) / p)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hR _
  set α : ℝ≥0∞ := ENNReal.ofReal a
  have hscale_q : ENNReal.ofReal ((R ^ n)⁻¹) ^ (1 / q_enn).toReal = α := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq_pos.le,
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc_pos), Real.inv_rpow hc_pos.le,
      ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le, ← Real.rpow_neg hR.le]
    dsimp only [α, a, q_real]; congr 2; field_simp [hn_pos_r.ne', hp_pos.ne', hnp_pos.ne']; ring
  have hscale_p : ENNReal.ofReal R * ENNReal.ofReal ((R ^ n)⁻¹) ^ (1 / p_enn).toReal = α := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp_pos.le,
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc_pos), ← ENNReal.ofReal_mul hR.le,
      Real.inv_rpow hc_pos.le, ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le,
      ← Real.rpow_neg hR.le]
    dsimp only [α, a]; congr 1; nth_rw 1 [← Real.rpow_one R]; rw [← Real.rpow_add hR]; congr 1
  have hlhs : eLpNorm (fun x ↦ TauCeti.W1p.value f x - ⨍ y in Ω, TauCeti.W1p.value f y) q_enn
      (volume.restrict Ω) =
      α * eLpNorm (fun z ↦ TauCeti.W1p.value g z - ⨍ y in R • Ω, TauCeti.W1p.value g y) q_enn
        (volume.restrict (R • Ω)) := by
    rw [havg, eLpNorm_congr_ae (hf_val.mono fun x hx ↦
      show TauCeti.W1p.value f x - _ =
        ((fun z ↦ TauCeti.W1p.value g z - ⨍ y in R • Ω, TauCeti.W1p.value g y) ∘ Φ) x by
        dsimp only [Function.comp_apply]; rw [hx]),
      ← he.eLpNorm_map_measure, hmap_rest,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc_pos)).ne',
      smul_eq_mul, hscale_q]
  have hrhs : ‖TauCeti.W1p.gradient f‖ₑ = α * ‖TauCeti.W1p.gradient g‖ₑ := by
    have hmap_grad : eLpNorm (fun x ↦ TauCeti.W1p.gradient g (Φ x)) p_enn (volume.restrict Ω) =
        eLpNorm (TauCeti.W1p.gradient g) p_enn ((volume.restrict Ω).map Φ) :=
      (he.eLpNorm_map_measure (g := TauCeti.W1p.gradient g)
        (p := p_enn) (μ := volume.restrict Ω)).symm
    rw [Lp.eNorm_def, Lp.eNorm_def]
    dsimp only [U, Opens.coe_mk]
    rw [eLpNorm_congr_ae hf_grad, ← Pi.smul_def,
      eLpNorm_const_smul R (fun x ↦ TauCeti.W1p.gradient g (Φ x)) p_enn (volume.restrict Ω),
      Real.eNorm_of_nonneg hR.le, hmap_grad, hmap_rest,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc_pos)).ne',
      smul_eq_mul, ← mul_assoc, hscale_p]
  have hbd := hC hp1 hpn hopen f
  rw [hlhs, hrhs, ← mul_assoc, mul_comm (ENNReal.ofReal C) α, mul_assoc] at hbd
  have hinv_mul : ENNReal.ofReal a⁻¹ * α = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne',
      ENNReal.ofReal_one]
  calc eLpNorm (fun z ↦ TauCeti.W1p.value g z - ⨍ y in R • Ω, TauCeti.W1p.value g y) q_enn
          (volume.restrict (R • Ω))
      = ENNReal.ofReal a⁻¹ * (α * _) := by rw [← mul_assoc, hinv_mul, one_mul]
    _ ≤ ENNReal.ofReal a⁻¹ * (α * (ENNReal.ofReal C * ‖TauCeti.W1p.gradient g‖ₑ)) :=
        mul_le_mul_right hbd _
    _ = ENNReal.ofReal C * ‖TauCeti.W1p.gradient g‖ₑ := by rw [← mul_assoc, hinv_mul, one_mul]

/-- **Exact dilation invariance of `poincareSobolevConst`:** for every $R > 0$ and every subset
$\Omega \subseteq \mathbb{R}^n$, $C(n, p, R \cdot \Omega) = C(n, p, \Omega)$. -/
theorem poincareSobolevConst_smul_eq {n : ℕ} {p R : ℝ} (hR : 0 < R)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    poincareSobolevConst n p (R • Ω) = poincareSobolevConst n p Ω := by
  have hrev : poincareSobolevSet n p (R • Ω) ⊆ poincareSobolevSet n p Ω :=
    calc poincareSobolevSet n p (R • Ω)
        ⊆ poincareSobolevSet n p (R⁻¹ • (R • Ω)) :=
          poincareSobolevSet_subset_smul (inv_pos.mpr hR) (R • Ω)
      _ = poincareSobolevSet n p Ω := by rw [inv_smul_smul₀ hR.ne' Ω]
  simp only [poincareSobolevConst_eq_sInf_add_one,
    Subset.antisymm hrev (poincareSobolevSet_subset_smul hR Ω)]

end CanonicalConstant

/-! ### 3. $n$-Dimensional Concentric Spherical Shells `sphericalShell` -/

section SphericalShells

/-- Positive dilation of `sphericalShell` rescales both inner and outer radii. -/
theorem smul_sphericalShell {n : ℕ} {R : ℝ} (hR : 0 < R) (r₁ r₂ : ℝ) :
    R • sphericalShell n r₁ r₂ = sphericalShell n (R * r₁) (R * r₂) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', mem_sphericalShell, mem_sphericalShell,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), lt_inv_mul_iff₀ hR, inv_mul_lt_iff₀ hR]

/-- Connectedness of the $n$-dimensional open spherical shell $B(0, r_2) \setminus
\overline{B}(0, r_1)$ whenever $n \ge 2$ and $0 < r_1 < r_2$. -/
theorem isConnected_sphericalShell {n : ℕ} {r₁ r₂ : ℝ}
    (hn : 2 ≤ n) (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsConnected (sphericalShell n r₁ r₂) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hn
  have hs := isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin n)) zero_le_one
  have himg : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 • p.1) ''
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioo r₁ r₂) = sphericalShell n r₁ r₂ := by
    ext x
    simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ioo, mem_sphericalShell]
    refine ⟨fun ⟨⟨u, t⟩, ⟨hu, ht1, ht2⟩, hxt⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    · rw [← hxt, norm_smul, Real.norm_of_nonneg (hr₁.trans ht1).le, hu, mul_one]; exact ⟨ht1, ht2⟩
    · have hxpos : 0 < ‖x‖ := hr₁.trans hx1
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx1, hx2⟩, smul_inv_smul₀ hxpos.ne' x⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
  rw [← himg]
  exact (hs.prod (isConnected_Ioo hr)).image _ (continuous_snd.smul continuous_fst).continuousOn

private lemma mem_boundaryCylinder_norm_lt {n : ℕ} (hn : 0 < n) {r₀ M : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ boundaryCylinder n r₀ M) :
    ‖y‖ < (2 * M + 3) * r₀ := by
  have hsq := norm_sq_euclideanSplitJoin hn (tangentialCoord y) (verticalCoord y)
  rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
  obtain ⟨ht, hv⟩ := mem_boundaryCylinder.mp hy
  have h1 : ‖tangentialCoord y‖ ^ 2 < r₀ ^ 2 := pow_lt_pow_left₀ ht (norm_nonneg _) (by norm_num)
  have h2 : verticalCoord y ^ 2 < ((2 * M + 2) * r₀) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hv (abs_nonneg _) (by norm_num)
  nlinarith [norm_nonneg y, hsq, h1, h2, (norm_nonneg _).trans_lt ht, (abs_nonneg _).trans_lt hv]

private lemma matchesCylinder_transfer {n : ℕ} {r₀ M r₀' M' : ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} {C : BoundaryGraphChart n}
    (hmatch : C.MatchesCylinder r₀ M Ω₁)
    (hr : r₀' ≤ r₀) (hMr : (2 * M' + 2) * r₀' ≤ (2 * M + 2) * r₀)
    (hΩ : ∀ y ∈ boundaryCylinder n r₀' M', C.fromCoord y ∈ Ω₁ ↔ C.fromCoord y ∈ Ω₂)
    (hfr : ∀ y ∈ boundaryCylinder n r₀' M',
      C.fromCoord y ∈ frontier Ω₁ ↔ C.fromCoord y ∈ frontier Ω₂) :
    C.MatchesCylinder r₀' M' Ω₂ := by
  have hsub : boundaryCylinder n r₀' M' ⊆ boundaryCylinder n r₀ M := fun _ hy ↦
    mem_boundaryCylinder.mpr
      ⟨(mem_boundaryCylinder.mp hy).1.trans_le hr, (mem_boundaryCylinder.mp hy).2.trans_le hMr⟩
  rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨h1, h2⟩
  refine BoundaryGraphChart.matchesCylinder_iff.mpr ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩
  · have hy1 := Set.ext_iff.mp h1 y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at hy1 ⊢
    exact ⟨fun ⟨h, hy⟩ ↦ ⟨hy, (hy1.mp ⟨(hΩ y hy).mpr h, hsub hy⟩).2⟩,
      fun ⟨hy, hp⟩ ↦ ⟨(hΩ y hy).mp (hy1.mpr ⟨hsub hy, hp⟩).1, hy⟩⟩
  · have hy2 := Set.ext_iff.mp h2 y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at hy2 ⊢
    exact ⟨fun ⟨h, hy⟩ ↦ ⟨hy, (hy2.mp ⟨(hfr y hy).mpr h, hsub hy⟩).2⟩,
      fun ⟨hy, hp⟩ ↦ ⟨(hfr y hy).mp (hy2.mpr ⟨hsub hy, hp⟩).1, hy⟩⟩

private lemma frontier_inter_eq_of_disjoint_open_dim {E : Type*} [TopologicalSpace E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hfrUV : frontier U ⊆ V) (hfrVU : frontier V ⊆ U) :
    frontier (U ∩ V) = frontier U ∪ frontier V := by
  ext x
  refine ⟨fun hx ↦ (frontier_inter_subset U V hx).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2),
    ?_⟩
  rintro (hx | hx)
  · refine ⟨mem_closure_iff_nhds.mpr fun t ht ↦ ?_,
      fun h ↦ hx.2 (by rw [hU.interior_eq]; exact (interior_subset h).1)⟩
    obtain ⟨y, hy⟩ :=
      (mem_closure_iff_nhds.mp hx.1) (t ∩ V) (Filter.inter_mem ht (hV.mem_nhds (hfrUV hx)))
    exact ⟨y, hy.1.1, hy.2, hy.1.2⟩
  · refine ⟨mem_closure_iff_nhds.mpr fun t ht ↦ ?_,
      fun h ↦ hx.2 (by rw [hV.interior_eq]; exact (interior_subset h).2)⟩
    obtain ⟨y, hy⟩ :=
      (mem_closure_iff_nhds.mp hx.1) (t ∩ U) (Filter.inter_mem ht (hU.mem_nhds (hfrVU hx)))
    exact ⟨y, hy.1.1, hy.1.2, hy.2⟩

private lemma exists_hasLipschitzBoundary_compl_closedBall {n : ℕ} {r₁ : ℝ}
    (hn : 2 ≤ n) (hr₁ : 0 < r₁) :
    ∃ r₀ M : ℝ, HasLipschitzBoundary r₀ M (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁)ᶜ := by
  have hn_pos : 0 < n := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hn_pos)
  obtain ⟨r₀, M, hck⟩ :=
    TauCeti.PDE.exists_hasCkHolderBoundary_ball hn le_rfl le_rfl zero_le_one hr₁ 0
  rcases hasLipschitzBoundary_iff.mp hck.hasLipschitzBoundary with ⟨_, hr₀, hM, _, hcharts⟩
  have hfront_eq : frontier (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁)ᶜ =
      frontier (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) := by
    rw [frontier_compl, frontier_closedBall 0 hr₁.ne', frontier_ball 0 hr₁.ne']
  refine ⟨r₀, M, hasLipschitzBoundary_iff.mpr
    ⟨hn_pos, hr₀, hM, isClosed_closedBall.isOpen_compl, fun z hz ↦ ?_⟩⟩
  obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts z (hfront_eq ▸ hz)
  let C' : BoundaryGraphChart n :=
    { center := C.center, rotation := C.rotation.trans (LinearIsometryEquiv.neg ℝ)
      profile := fun y' ↦ -C.profile (-y') }
  have hfrom : ∀ y, C'.fromCoord y = C.fromCoord (-y) := fun y ↦ by
    simp [C', BoundaryGraphChart.fromCoord_apply]
  have hneg_t : ∀ y : EuclideanSpace ℝ (Fin n), tangentialCoord (-y) = -tangentialCoord y :=
    fun y ↦ by ext i; simp
  have hneg_v : ∀ y : EuclideanSpace ℝ (Fin n), verticalCoord (-y) = -verticalCoord y :=
    fun y ↦ by simp [hn_pos]
  have hneg_cyl : ∀ y : EuclideanSpace ℝ (Fin n),
      -y ∈ boundaryCylinder n r₀ M ↔ y ∈ boundaryCylinder n r₀ M := fun y ↦ by
    simp [hneg_t, hneg_v]
  refine ⟨C', hcent, by simp [C', h0], fun a b ↦ ?_, ?_⟩
  · change |-C.profile (-a) - -C.profile (-b)| ≤ M * ‖a - b‖
    rw [show -C.profile (-a) - -C.profile (-b) = C.profile (-b) - C.profile (-a) by ring]
    exact (hlip (-b) (-a)).trans_eq (by rw [neg_sub_neg])
  · rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨hm1, hm2⟩
    have hmb : ∀ y ∈ boundaryCylinder n r₀ M,
        C.fromCoord y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ↔
          C.profile (tangentialCoord y) < verticalCoord y := fun y hy ↦ by
      simpa only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hy, and_true, true_and] using
        Set.ext_iff.mp hm1 y
    have hmf : ∀ y ∈ boundaryCylinder n r₀ M,
        C.fromCoord y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ↔
          verticalCoord y = C.profile (tangentialCoord y) := fun y hy ↦ by
      simpa only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hy, and_true, true_and] using
        Set.ext_iff.mp hm2 y
    rw [BoundaryGraphChart.matchesCylinder_iff, hfront_eq]
    refine ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩
    · simp only [mem_inter_iff, C'.mem_image_toCoord, mem_ofPred_eq, hfrom]
      refine ⟨fun ⟨hcompl, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hlt⟩ ↦ ⟨?_, hy⟩⟩
      · have hny := (hneg_cyl y).mpr hy
        have hle := not_lt.mp ((hmb (-y) hny).not.mp fun hb ↦ hcompl (ball_subset_closedBall hb))
        have hne := (hmf (-y) hny).not.mp fun hs ↦
          hcompl (sphere_subset_closedBall ((frontier_ball (0 : EuclideanSpace ℝ (Fin n))
            hr₁.ne') ▸ hs))
        have hlt_neg := lt_of_le_of_ne hle hne
        rw [hneg_v, hneg_t] at hlt_neg
        change -C.profile (-tangentialCoord y) < verticalCoord y; linarith
      · have hny := (hneg_cyl y).mpr hy
        change -C.profile (-tangentialCoord y) < verticalCoord y at hlt
        have hlt_neg : verticalCoord (-y) < C.profile (tangentialCoord (-y)) := by
          rw [hneg_v, hneg_t]; linarith
        intro hcb
        rcases lt_or_eq_of_le (mem_closedBall.mp hcb) with hd_lt | hd_eq
        · exact hlt_neg.not_gt ((hmb (-y) hny).mp hd_lt)
        · have hsf : C.fromCoord (-y) ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) := by
            rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) hr₁.ne']; exact hd_eq
          exact hlt_neg.ne ((hmf (-y) hny).mp hsf)
    · simp only [mem_inter_iff, C'.mem_image_toCoord, mem_ofPred_eq, hfrom]
      refine ⟨fun ⟨hf, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, heq⟩ ↦ ⟨?_, hy⟩⟩
      · have h := (hmf (-y) ((hneg_cyl y).mpr hy)).mp hf
        rw [hneg_v, hneg_t] at h
        change verticalCoord y = -C.profile (-tangentialCoord y); linarith
      · change verticalCoord y = -C.profile (-tangentialCoord y) at heq
        refine (hmf (-y) ((hneg_cyl y).mpr hy)).mpr (by rw [hneg_v, hneg_t]; linarith)

/-- Every $n$-dimensional open spherical shell $B(0, r_2) \setminus \overline{B}(0, r_1)$ with
$n \ge 2$ and $0 < r_1 < r_2$ is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_sphericalShell {n : ℕ} {r₁ r₂ : ℝ}
    (hn : 2 ≤ n) (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsBoundedLipschitzDomain (sphericalShell n r₁ r₂) := by
  have hn_pos : 0 < n := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hn_pos)
  obtain ⟨r_in, M_in, hin⟩ := exists_hasLipschitzBoundary_compl_closedBall hn hr₁
  obtain ⟨r_out, M_out, hout_ck⟩ :=
    TauCeti.PDE.exists_hasCkHolderBoundary_ball hn le_rfl le_rfl zero_le_one (hr₁.trans hr) 0
  rcases hasLipschitzBoundary_iff.mp hin with ⟨_, hr_in, hM_in, _, hcharts_in⟩
  rcases hasLipschitzBoundary_iff.mp hout_ck.hasLipschitzBoundary with
    ⟨_, hr_out, hM_out, _, hcharts_out⟩
  have hshell_eq : sphericalShell n r₁ r₂ =
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁)ᶜ ∩ ball 0 r₂ := by
    ext x; simp [mem_sphericalShell]
  have hfr_in : frontier (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁)ᶜ = sphere 0 r₁ := by
    rw [frontier_compl, frontier_closedBall 0 hr₁.ne']
  have hfr_out : frontier (ball (0 : EuclideanSpace ℝ (Fin n)) r₂) = sphere 0 r₂ :=
    frontier_ball 0 (hr₁.trans hr).ne'
  have hfr_eq : frontier (sphericalShell n r₁ r₂) = sphere 0 r₁ ∪ sphere 0 r₂ := by
    rw [hshell_eq,
      frontier_inter_eq_of_disjoint_open_dim isClosed_closedBall.isOpen_compl isOpen_ball,
      hfr_in, hfr_out]
    · intro x hx; rw [hfr_in, mem_sphere_zero_iff_norm] at hx; rw [mem_ball_zero_iff]; linarith
    · intro x hx; rw [hfr_out, mem_sphere_zero_iff_norm] at hx
      rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith
  let M : ℝ := max M_in M_out
  have hM_pos : 0 < M := lt_of_lt_of_le hM_in (le_max_left _ _)
  let s₁ : ℝ := min r_in ((2 * M_in + 2) * r_in / (2 * M + 2))
  let s₂ : ℝ := min r_out ((2 * M_out + 2) * r_out / (2 * M + 2))
  let r₀ : ℝ := min (min s₁ s₂) ((r₂ - r₁) / (4 * M + 6))
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min (lt_min hr_in (by positivity)) (lt_min hr_out (by positivity)))
      (div_pos (sub_pos.mpr hr) (by positivity))
  have hrad_lt : (2 * M + 3) * r₀ < r₂ - r₁ := by
    have hden : (0 : ℝ) < 4 * M + 6 := by positivity
    calc (2 * M + 3) * r₀ ≤ (2 * M + 3) * ((r₂ - r₁) / (4 * M + 6)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (r₂ - r₁) / 2 := by field_simp [hden.ne']; ring
      _ < r₂ - r₁ := half_lt_self (sub_pos.mpr hr)
  refine isBoundedLipschitzDomain_iff.mpr
    ⟨isBounded_ball.subset (sphericalShell_subset_ball n r₁ r₂), r₀, M,
      hasLipschitzBoundary_iff.mpr
        ⟨hn_pos, hr₀_pos, hM_pos, isOpen_sphericalShell n r₁ r₂, fun z hz ↦ ?_⟩⟩
  rcases hfr_eq ▸ hz with hz1 | hz2
  · obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts_in z (hfr_in.symm ▸ hz1)
    have hclose : ∀ y ∈ boundaryCylinder n r₀ M, ‖C.fromCoord y‖ < r₂ := fun y hy ↦ by
      have hz_norm : ‖C.center‖ = r₁ := hcent ▸ mem_sphere_zero_iff_norm.mp hz1
      calc ‖C.fromCoord y‖ ≤ ‖C.center‖ + ‖C.rotation.symm y‖ := by
            rw [BoundaryGraphChart.fromCoord_apply]; exact norm_add_le _ _
        _ = r₁ + ‖y‖ := by rw [hz_norm, C.rotation.symm.norm_map]
        _ < r₂ := by linarith [mem_boundaryCylinder_norm_lt hn_pos hy, hrad_lt]
    refine ⟨C, hcent, h0, fun a b ↦
      (hlip a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      matchesCylinder_transfer hmatch
        (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
        ((le_div_iff₀' (by positivity)).mp
          (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
        (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
    · rw [hshell_eq, mem_inter_iff, mem_ball_zero_iff]
      exact ⟨fun h1 ↦ ⟨h1, hclose y hy⟩, fun h1 ↦ h1.1⟩
    · rw [hfr_in, hfr_eq, mem_union]
      exact ⟨Or.inl, fun h1 ↦
        h1.resolve_right (by rw [mem_sphere_zero_iff_norm]; exact (hclose y hy).ne)⟩
  · obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts_out z (hfr_out.symm ▸ hz2)
    have hfar : ∀ y ∈ boundaryCylinder n r₀ M, r₁ < ‖C.fromCoord y‖ := fun y hy ↦ by
      have hz_norm : ‖C.center‖ = r₂ := hcent ▸ mem_sphere_zero_iff_norm.mp hz2
      have htri : r₂ ≤ ‖C.fromCoord y‖ + ‖y‖ := by
        calc r₂ = ‖C.fromCoord y - C.rotation.symm y‖ := by
              rw [← hz_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_right]
          _ ≤ ‖C.fromCoord y‖ + ‖C.rotation.symm y‖ := norm_sub_le _ _
          _ = ‖C.fromCoord y‖ + ‖y‖ := by rw [C.rotation.symm.norm_map]
      linarith [mem_boundaryCylinder_norm_lt hn_pos hy, hrad_lt]
    refine ⟨C, hcent, h0, fun a b ↦
      (hlip a b).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
      matchesCylinder_transfer hmatch
        (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
        ((le_div_iff₀' (by positivity)).mp
          (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)))
        (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
    · rw [hshell_eq, mem_inter_iff, mem_compl_iff, mem_closedBall_zero_iff, not_le]
      exact ⟨fun h1 ↦ ⟨hfar y hy, h1⟩, fun h1 ↦ h1.2⟩
    · rw [hfr_out, hfr_eq, mem_union]
      exact ⟨Or.inr, fun h1 ↦
        h1.resolve_left (by rw [mem_sphere_zero_iff_norm]; exact (hfar y hy).ne')⟩

/-- **$R$-independence of the Poincaré–Sobolev constant on dyadic spherical shells:**
for every $R > 0$, $C(n, p, B_{2R} \setminus \overline{B}_R) =
C(n, p, B_2 \setminus \overline{B}_1)$. -/
theorem poincareSobolevConst_sphericalShell_two_mul {n : ℕ} {p R : ℝ} (hR : 0 < R) :
    poincareSobolevConst n p (sphericalShell n R (2 * R)) =
      poincareSobolevConst n p (sphericalShell n 1 2) := by
  have heq : R • sphericalShell n 1 2 = sphericalShell n R (2 * R) := by
    rw [smul_sphericalShell hR 1 2, mul_one, mul_comm R 2]
  rw [← heq, poincareSobolevConst_smul_eq hR]

/-- Scale-invariant $W^{1,p}$ Poincaré–Sobolev inequality on the $n$-dimensional spherical shell
`sphericalShell n R (2 * R)` ($1 \le p < n$, $R > 0$) with constant independent of $R$. -/
theorem lpNorm_sub_setAverage_sphericalShell_le {n : ℕ} {p R : ℝ}
    (hp1 : 1 ≤ p) (hpn : p < (n : ℝ)) (hR : 0 < R) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ∀ f : TauCeti.W1p volume ⟨sphericalShell n R (2 * R), isOpen_sphericalShell n R (2 * R)⟩
        (ENNReal.ofReal p),
      lpNorm (fun x ↦ TauCeti.W1p.value f x - ⨍ y in sphericalShell n R (2 * R),
          TauCeti.W1p.value f y)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict (sphericalShell n R (2 * R))) ≤
        poincareSobolevConst n p (sphericalShell n 1 2) * ‖TauCeti.W1p.gradient f‖ := by
  dsimp only
  have hn : 2 ≤ n := by
    have hn1 : 1 < n := by exact_mod_cast lt_of_le_of_lt hp1 hpn
    omega
  intro f
  rw [← poincareSobolevConst_sphericalShell_two_mul hR]
  exact lpNorm_sub_setAverage_le_poincareSobolevConst hp1 hpn
    (isBoundedLipschitzDomain_sphericalShell hn hR (by linarith))
    (isConnected_sphericalShell hn hR (by linarith)) f

end SphericalShells

/-! ### 4. Smooth 3D Shell Corollaries and Mean-Subtraction Sharpness -/

section SmoothShell3D

/-- Scale-independent 3D Poincaré–Sobolev constant on concentric dyadic shells
$B(0, 2R) \setminus B(0, R) \subset \mathbb{R}^3$. -/
def poincareSobolevShell3Const (p : ℝ) : ℝ :=
  poincareSobolevConst 3 p (sphericalShell 3 1 2)

/-- Definitional unfolding of `poincareSobolevShell3Const`. -/
theorem poincareSobolevShell3Const_def (p : ℝ) :
    poincareSobolevShell3Const p = poincareSobolevConst 3 p (sphericalShell 3 1 2) := by rfl

/-- Unconditional strict positivity of `poincareSobolevShell3Const p`. -/
theorem poincareSobolevShell3Const_pos (p : ℝ) : 0 < poincareSobolevShell3Const p :=
  poincareSobolevConst_pos 3 p (sphericalShell 3 1 2)

/-- Removing the inner sphere $\partial B(0, r_1)$ does not change restricted Lebesgue measure on
$B(0, r_2) \setminus B(0, r_1)$ in dimension $n \ge 1$. -/
theorem volume_restrict_ball_diff_eq_sphericalShell {n : ℕ} (hn : 0 < n) (r₁ r₂ : ℝ) :
    volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁) =
      volume.restrict (sphericalShell n r₁ r₂) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hn)
  refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_sphere volume 0 r₁)
    rcases hx with ⟨⟨hx_ball, hx_not_in⟩, hx_not_ann⟩
    rw [mem_sphericalShell, not_and] at hx_not_ann
    rw [mem_ball_zero_iff, not_lt] at hx_not_in
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm (not_lt.mp fun hgt ↦ hx_not_ann hgt (mem_ball_zero_iff.mp hx_ball)) hx_not_in
  · refine measure_mono_null (fun x ⟨hx_ann, hx_not⟩ ↦ ?_) measure_empty
    rw [mem_sphericalShell] at hx_ann
    exact (hx_not ⟨mem_ball_zero_iff.mpr hx_ann.2,
      fun hb ↦ hx_ann.1.not_gt (mem_ball_zero_iff.mp hb)⟩).elim

/-- **Smooth 3D shell Poincaré–Sobolev inequality:** for $1 \le p < 3$, $R > 0$, and any $C^1$
scalar field $\theta : \mathbb{R}^3 \to \mathbb{R}$,
$\|\theta - \overline{\theta}_R\|_{L^{3p/(3-p)}(B_{2R} \setminus B_R)} \le
C(p) \|\nabla \theta\|_{L^p(B_{2R} \setminus B_R)}$ with $C(p)$ independent of $R$. -/
theorem lpNorm_sub_setAverage_le_poincareSobolevShell3Const {p R : ℝ}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp1 : 1 ≤ p) (hp3 : p < 3) (hR : 0 < R) (hθ : ContDiff ℝ 1 θ) :
    lpNorm (fun x ↦ θ x - ⨍ y in (ball 0 (2 * R) \ ball 0 R), θ y)
      (ENNReal.ofReal (3 * p / (3 - p))) (volume.restrict (ball 0 (2 * R) \ ball 0 R)) ≤
      poincareSobolevShell3Const p *
        lpNorm (∇ θ) (ENNReal.ofReal p) (volume.restrict (ball 0 (2 * R) \ ball 0 R)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hrest := volume_restrict_ball_diff_eq_sphericalShell (by omega : 0 < 3) R (2 * R)
  change lpNorm (fun x ↦ θ x - average (volume.restrict (ball 0 (2 * R) \ ball 0 R)) θ)
      (ENNReal.ofReal (3 * p / (3 - p))) (volume.restrict (ball 0 (2 * R) \ ball 0 R)) ≤ _
  rw [hrest]
  let A : Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨sphericalShell 3 R (2 * R), isOpen_sphericalShell 3 R (2 * R)⟩
  obtain ⟨f, hf_val, hf_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := A) (p := ENNReal.ofReal p) isOpen_univ hθ.contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (2 * R))
      ((sphericalShell_subset_ball 3 R (2 * R)).trans ball_subset_closedBall) (subset_univ _)
  have hlhs : lpNorm (fun x ↦ θ x - average (volume.restrict (sphericalShell 3 R (2 * R))) θ)
      (ENNReal.ofReal (3 * p / (3 - p))) (volume.restrict (sphericalShell 3 R (2 * R))) =
      lpNorm (fun x ↦ TauCeti.W1p.value f x -
          ⨍ y in sphericalShell 3 R (2 * R), TauCeti.W1p.value f y)
        (ENNReal.ofReal (((3 : ℕ) : ℝ) * p / (((3 : ℕ) : ℝ) - p)))
        (volume.restrict (sphericalShell 3 R (2 * R))) := by
    have havg : average (volume.restrict (sphericalShell 3 R (2 * R))) θ =
        ⨍ y in sphericalShell 3 R (2 * R), TauCeti.W1p.value f y := average_congr hf_val.symm
    rw [havg, Nat.cast_ofNat, lpNorm, lpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hf_val.symm.mono fun x hx ↦ by simp [hx]))
  have hrhs : ‖TauCeti.W1p.gradient f‖ =
      lpNorm (∇ θ) (ENNReal.ofReal p) (volume.restrict (sphericalShell 3 R (2 * R))) := by
    rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae hf_grad]; rfl
  rw [hlhs, ← hrhs, poincareSobolevShell3Const_def]
  exact lpNorm_sub_setAverage_sphericalShell_le hp1 (by norm_num; exact hp3) hR f

/-- **Smooth 3D shell $L^6$–$L^2$ Poincaré–Sobolev inequality ($p = 2$, $p^\star = 6$):** for every
$R > 0$ and every $C^1$ scalar field $\theta : \mathbb{R}^3 \to \mathbb{R}$,
$\|\theta - \overline{\theta}_R\|_{L^6(B_{2R} \setminus B_R)} \le
C(2) \|\nabla \theta\|_{L^2(B_{2R} \setminus B_R)}$. -/
theorem lpNorm_sub_setAverage_le_poincareSobolevShell3Const_two {R : ℝ}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R) (hθ : ContDiff ℝ 1 θ) :
    lpNorm (fun x ↦ θ x - ⨍ y in (ball 0 (2 * R) \ ball 0 R), θ y) 6
      (volume.restrict (ball 0 (2 * R) \ ball 0 R)) ≤
      poincareSobolevShell3Const 2 *
        lpNorm (∇ θ) 2 (volume.restrict (ball 0 (2 * R) \ ball 0 R)) := by
  have h := lpNorm_sub_setAverage_le_poincareSobolevShell3Const
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3) hR hθ
  have h6 : ENNReal.ofReal (3 * (2 : ℝ) / (3 - 2)) = (6 : ℝ≥0∞) := by norm_num
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  rwa [h6, h2] at h

/-- **Sharpness of mean subtraction in $W^{1,p}(\Omega)$:** on any nonempty bounded Lipschitz domain
$\Omega \subset \mathbb{R}^n$ with $1 \le p < n$, there is no constant $C$ satisfying
$\|f\|_{L^{np/(n-p)}(\Omega)} \le C \|\nabla f\|_{L^p(\Omega)}$ for all $f \in W^{1,p}(\Omega)$. -/
theorem not_exists_lpNorm_value_le_mul_norm_gradient {n : ℕ} {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hp1 : 1 ≤ p) (hpn : p < (n : ℝ))
    (hΩ : IsBoundedLipschitzDomain Ω) (hne : Ω.Nonempty) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    ¬ ∃ C : ℝ, ∀ f : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ (ENNReal.ofReal p),
      lpNorm (TauCeti.W1p.value f)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict Ω) ≤
        C * ‖TauCeti.W1p.gradient f‖ := by
  dsimp only
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  rintro ⟨C, hC⟩
  have hvol_lt : volume Ω < ⊤ := (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hvol_pos : 0 < volume Ω := hΩ.isOpen.measure_pos volume hne
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hvol_lt.ne
  have hbd := hC (TauCeti.W1p.const 1)
  rw [TauCeti.W1p.gradient_const, norm_zero, mul_zero] at hbd
  have hq_pos : 0 < (n : ℝ) * p / ((n : ℝ) - p) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  set q : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hval_eq : lpNorm (TauCeti.W1p.value (TauCeti.W1p.const 1 :
      TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ (ENNReal.ofReal p))) q (volume.restrict Ω) =
      lpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) q (volume.restrict Ω) := by
    rw [lpNorm, lpNorm, TauCeti.W1p.value_const]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_const _ _ 1))
  rw [hval_eq, lpNorm, eLpNorm_const' 1 hq0 ENNReal.ofReal_ne_top, eNorm_one, one_mul,
    Measure.restrict_apply_univ, ← ENNReal.toReal_rpow] at hbd
  linarith [Real.rpow_pos_of_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne) (1 / q.toReal)]

/-- **Sharpness of mean subtraction on the 3D shell $B_{2R} \setminus B_R$:** for $1 \le p < 3$ and
$R > 0$, the uncentered inequality $\|\theta\|_{L^{3p/(3-p)}(B_{2R} \setminus B_R)} \le
C \|\nabla \theta\|_{L^p(B_{2R} \setminus B_R)}$ fails for the constant function $\theta = 1$. -/
theorem not_exists_shell3_lpNorm_le_mul_lpNorm_gradient {p R : ℝ}
    (hp1 : 1 ≤ p) (hp3 : p < 3) (hR : 0 < R) :
    ¬ ∃ C : ℝ, ∀ θ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 θ →
      lpNorm θ (ENNReal.ofReal (3 * p / (3 - p)))
        (volume.restrict (ball 0 (2 * R) \ ball 0 R)) ≤
        C * lpNorm (∇ θ) (ENNReal.ofReal p)
          (volume.restrict (ball 0 (2 * R) \ ball 0 R)) := by
  rintro ⟨C, hC⟩
  have hbd := hC (fun _ ↦ (1 : ℝ)) contDiff_const
  have hgrad0 : ∇ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) = 0 := by ext x i; simp [gradient]
  have hrest := volume_restrict_ball_diff_eq_sphericalShell (by omega : 0 < 3) R (2 * R)
  have hlp0 : lpNorm (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (ENNReal.ofReal p) (volume.restrict (ball 0 (2 * R) \ ball 0 R)) = 0 := by simp [lpNorm]
  rw [hgrad0, hlp0, mul_zero, hrest] at hbd
  have hq_pos : 0 < 3 * p / (3 - p) :=
    div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  set q : ℝ≥0∞ := ENNReal.ofReal (3 * p / (3 - p))
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  rw [lpNorm, eLpNorm_const' 1 hq0 ENNReal.ofReal_ne_top, eNorm_one, one_mul,
    Measure.restrict_apply_univ, ← ENNReal.toReal_rpow] at hbd
  have hconn := isConnected_sphericalShell (by omega : 2 ≤ 3) hR (by linarith : R < 2 * R)
  have hvol_pos : 0 < volume (sphericalShell 3 R (2 * R)) :=
    (isOpen_sphericalShell 3 R (2 * R)).measure_pos volume hconn.nonempty
  have hvol_lt : volume (sphericalShell 3 R (2 * R)) < ⊤ := volume_sphericalShell_lt_top 3 R (2 * R)
  linarith [Real.rpow_pos_of_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne) (1 / q.toReal)]

end SmoothShell3D

end Papers.arxiv_2504_17285

end
