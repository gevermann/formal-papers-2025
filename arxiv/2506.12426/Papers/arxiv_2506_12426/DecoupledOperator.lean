module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Ghergu, Nikos I. Kavallaris,
   Yasuhito Miyamoto, "The Gierer-Meinhardt system in the entire space with non-local
   proliferation rates", arXiv:2506.12426, https://arxiv.org/abs/2506.12426, DOI:
   https://doi.org/10.1016/j.jde.2025.113559. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2506_12426.Defs
public import Papers.arxiv_2506_12426.ParameterThresholds
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import PaperLib.Analysis.EllipticPDE.SemilinearDirichlet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2506_12426.KernelHolder
import Papers.arxiv_2506_12426.SingularComparison
import Papers.arxiv_2506_12426.SingularExistence
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Decoupled Elliptic Operator, Invariant Profile Box, and Ball Schauder Solver

This module formalizes the decoupled non-local Gierer-Meinhardt operator $\mathscr{F}(u, v) =
(Tu, Tv)$, its profile-box invariance, the canonical profile-preserving radial ball extension, and
the truncated-ball Schauder fixed-point solver from Section 4 of `arXiv:2506.12426v1`
(`GM_Nonlocal.tex`), proved under standard Lean axioms.

The entire engine is parameterized by arbitrary decay exponents $(a, b)$, $(a_p, b_p)$, and
$(a_m, b_m)$ satisfying the compatibility inequalities $a \le a_p - \frac{a_m}{1 + s} q$ and
$b \le b_p - \frac{b_m}{1 + s} q$, so that the exponential-decay regime (Section 4), the
polynomial-decay regime with $b = 0$ (Section 5), and the singular Riesz-kernel regime with shifted
exponents $a_p = a p - \theta$ and $a_m = a m - \theta$ (Section 6) all instantiate the same fixed
point theorems directly.

## Main declarations

* `Papers.«arxiv-2506.12426».InProfileBox`: membership in the whole-space local Hölder profile box
  $\mathscr{X}$ bounded between positive multiples $(d_1, D_1)$ of $\Psi_{a,b}$ and $(d_2, D_2)$
  of $\Psi_{A,B}$.
* `Papers.«arxiv-2506.12426».memLp_and_kernelConv_bounds_of_profile_bounds`: $L^r(\mathbb{R}^N)$
  integrability, pointwise convolution bounds, and local Hölder regularity of $J * u^\kappa$ for
  positive continuous functions trapped between multiples of $\Psi_{a,b}$.
* `Papers.«arxiv-2506.12426».existsUnique_decoupled_and_inProfileBox`: well-definedness and
  uniqueness of $(Tu, Tv)$ solving the decoupled elliptic system, together with invariance
  $\mathscr{F}(\mathscr{X}) \subseteq \mathscr{X}$ under `IsInvariantBoxConstants`.
* `Papers.«arxiv-2506.12426».extProfile`: canonical profile-preserving radial extension of
  $w \in C(\overline{B_R(0)}, \mathbb{R})$ to $\mathbb{R}^N$, preserving two-sided $\Psi_{a,b}$
  bounds, local Hölder regularity, and supremum-norm differences weighted by $\Psi_{a,b}$.
* `Papers.«arxiv-2506.12426».exists_ball_fixedPoint_decoupled`: Schauder fixed-point existence on
  every closed ball $\overline{B_R(0)}$ ($R > 0$) for the truncated decoupled operator.

## Source correspondence

* Section 4, `\eqref{eqset}`, `\eqref{eqw}`, `\eqref{fx}`, `\eqref{wa0s}`–`\eqref{wa2s}`:
  `InProfileBox`, `memLp_and_kernelConv_bounds_of_profile_bounds`,
  `existsUnique_decoupled_and_inProfileBox`.
* Section 4, Lemma 4.1 (`\label{lconst1}`, `\eqref{d1}`–`\eqref{d4}`, `\eqref{dd}`):
  `existsUnique_decoupled_and_inProfileBox`.
* Section 4, `\eqref{eqsetn}`–`\eqref{eqwnn}` (lines 872–912):
  `extProfile`, `exists_ball_fixedPoint_decoupled`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12426

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti TauCeti.PDE
open scoped ContDiff NNReal ENNReal Topology

/-! ### 1. Whole-space profile box and local Hölder regularity bridges -/

/-- Membership of a pair $(u, v)$ in the whole-space local Hölder profile box $\mathscr{X}$:
$u, v \in C^{0,\nu}_{\mathrm{loc}}(\mathbb{R}^N)$ with $d_1 \Psi_{a,b} \le u \le D_1 \Psi_{a,b}$
and $d_2 \Psi_{A,B} \le v \le D_2 \Psi_{A,B}$ throughout $\mathbb{R}^N$. -/
def InProfileBox {N : ℕ} (ν : ℝ≥0) (a b A B d₁ D₁ d₂ D₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsLocHolder ν u ∧ IsLocHolder ν v ∧
    (∀ x, d₁ * psiProfile a b x ≤ u x ∧ u x ≤ D₁ * psiProfile a b x) ∧
    (∀ x, d₂ * psiProfile A B x ≤ v x ∧ v x ≤ D₂ * psiProfile A B x)

/-- Function-level unfolding of `InProfileBox`. -/
theorem inProfileBox_def {N : ℕ} :
    InProfileBox (N := N) =
      fun ν a b A B d₁ D₁ d₂ D₂ u v ↦
        IsLocHolder ν u ∧ IsLocHolder ν v ∧
          (∀ x, d₁ * psiProfile a b x ≤ u x ∧ u x ≤ D₁ * psiProfile a b x) ∧
          (∀ x, d₂ * psiProfile A B x ≤ v x ∧ v x ≤ D₂ * psiProfile A B x) := by rfl

@[simp, grind =]
theorem inProfileBox_iff {N : ℕ} {ν : ℝ≥0} {a b A B d₁ D₁ d₂ D₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} :
    InProfileBox ν a b A B d₁ D₁ d₂ D₂ u v ↔
      IsLocHolder ν u ∧ IsLocHolder ν v ∧
        (∀ x, d₁ * psiProfile a b x ≤ u x ∧ u x ≤ D₁ * psiProfile a b x) ∧
        (∀ x, d₂ * psiProfile A B x ≤ v x ∧ v x ≤ D₂ * psiProfile A B x) := by rfl

namespace InProfileBox

/-- Local Hölder regularity of the activator component $u$. -/
theorem locHolder_u {N : ℕ} {ν : ℝ≥0} {a b A B d₁ D₁ d₂ D₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (h : InProfileBox ν a b A B d₁ D₁ d₂ D₂ u v) :
    IsLocHolder ν u := h.1

/-- Local Hölder regularity of the inhibitor component $v$. -/
theorem locHolder_v {N : ℕ} {ν : ℝ≥0} {a b A B d₁ D₁ d₂ D₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (h : InProfileBox ν a b A B d₁ D₁ d₂ D₂ u v) :
    IsLocHolder ν v := h.2.1

/-- Two-sided global $\Psi_{a,b}$ bounds on $u$. -/
theorem bounds_u {N : ℕ} {ν : ℝ≥0} {a b A B d₁ D₁ d₂ D₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (h : InProfileBox ν a b A B d₁ D₁ d₂ D₂ u v)
    (x : EuclideanSpace ℝ (Fin N)) :
    d₁ * psiProfile a b x ≤ u x ∧ u x ≤ D₁ * psiProfile a b x := h.2.2.1 x

/-- Two-sided global $\Psi_{A,B}$ bounds on $v$. -/
theorem bounds_v {N : ℕ} {ν : ℝ≥0} {a b A B d₁ D₁ d₂ D₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (h : InProfileBox ν a b A B d₁ D₁ d₂ D₂ u v)
    (x : EuclideanSpace ℝ (Fin N)) :
    d₂ * psiProfile A B x ≤ v x ∧ v x ≤ D₂ * psiProfile A B x := h.2.2.2 x

/-- Strict positivity of $u$ when $d_1 > 0$. -/
theorem pos_u {N : ℕ} {ν : ℝ≥0} {a b A B d₁ D₁ d₂ D₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (h : InProfileBox ν a b A B d₁ D₁ d₂ D₂ u v)
    (hd₁ : 0 < d₁) (x : EuclideanSpace ℝ (Fin N)) : 0 < u x :=
  lt_of_lt_of_le (mul_pos hd₁ (psiProfile_pos a b x)) (h.bounds_u x).1

/-- Strict positivity of $v$ when $d_2 > 0$. -/
theorem pos_v {N : ℕ} {ν : ℝ≥0} {a b A B d₁ D₁ d₂ D₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (h : InProfileBox ν a b A B d₁ D₁ d₂ D₂ u v)
    (hd₂ : 0 < d₂) (x : EuclideanSpace ℝ (Fin N)) : 0 < v x :=
  lt_of_lt_of_le (mul_pos hd₂ (psiProfile_pos A B x)) (h.bounds_v x).1

end InProfileBox

/-- Every $C^1(\mathbb{R}^N)$ function is Lipschitz on every closed ball $\overline{B_R(0)}$
($R > 0$). -/
private theorem exists_lipschitzOnWith_closedBall_of_contDiff_one {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiff ℝ 1 f) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall 0 R) := by
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :=
    isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R).Nonempty :=
    ⟨0, mem_closedBall_self hR.le⟩
  obtain ⟨x_max, _, hmax⟩ :=
    hcomp.exists_isMaxOn hne (hf.continuous_fderiv one_ne_zero).nnNorm.continuousOn
  exact ⟨‖fderiv ℝ f x_max‖₊, (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ hf.differentiable one_ne_zero x) fun x hx ↦ isMaxOn_iff.mp hmax x hx⟩

/-- Every $C^1(\mathbb{R}^N)$ function belongs to $C^{0,\nu}_{\mathrm{loc}}(\mathbb{R}^N)$ for
every $\nu \le 1$. -/
theorem IsLocHolder.of_contDiff_one {N : ℕ} {ν : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hν1 : ν ≤ 1) (hf : ContDiff ℝ 1 f) : IsLocHolder ν f := by
  refine IsLocHolder.mono_exponent hν1 (isLocHolder_iff.mpr fun R hR ↦ ?_)
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall_of_contDiff_one hf hR
  exact ⟨K, hK.holderOnWith⟩

/-! ### 2. Non-local power convolutions and Lemma 4.1 (`existsUnique_decoupled_and_inProfileBox`) -/

/-- For a continuous function $u$ satisfying $d \Psi_{a,b} \le u \le D \Psi_{a,b}$ ($0 < d \le D$)
and any positive exponent $\kappa > 0$, $u^\kappa$ belongs to $L^r(\mathbb{R}^N)$, $J * u^\kappa$
is finite everywhere with two-sided $\Psi_{a_\kappa, b_\kappa}$ bounds, and $J * u^\kappa$ belongs
to $C^{0,\nu}_{\mathrm{loc}}(\mathbb{R}^N)$. -/
theorem memLp_and_kernelConv_bounds_of_profile_bounds {N : ℕ}
    {θ κ a b a_κ b_κ r d D c_κ C_κ : ℝ} {ν : ℝ≥0} {J u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsAdmissibleKernel θ J) (hκ : 0 < κ) (hd : 0 < d)
    (hr1 : 1 < r) (hr_low : θ - 1 < (N : ℝ) / r) (hr_high : (N : ℝ) / r < θ)
    (hLp : MeasureTheory.MemLp (psiProfile (N := N) (a * κ) (b * κ))
      (ENNReal.ofReal r) MeasureTheory.volume)
    (hν_le_r : (ν : ℝ) ≤ θ - (N : ℝ) / r)
    (hconv_int : ∀ x,
      MeasureTheory.Integrable (fun z ↦ J (x - z) * psiProfile (a * κ) (b * κ) z)
        MeasureTheory.volume)
    (hconv_bounds : ∀ x,
      c_κ * psiProfile a_κ b_κ x ≤ kernelConv J (psiProfile (a * κ) (b * κ)) x ∧
        kernelConv J (psiProfile (a * κ) (b * κ)) x ≤ C_κ * psiProfile a_κ b_κ x)
    (hu_cont : Continuous u)
    (hu_bounds : ∀ z, d * psiProfile a b z ≤ u z ∧ u z ≤ D * psiProfile a b z) :
    MeasureTheory.MemLp (fun z ↦ (u z) ^ κ) (ENNReal.ofReal r) MeasureTheory.volume ∧
      (∀ x, MeasureTheory.Integrable (fun z ↦ J (x - z) * (u z) ^ κ) MeasureTheory.volume) ∧
      (∀ x, c_κ * d ^ κ * psiProfile a_κ b_κ x ≤ kernelConv J (fun z ↦ (u z) ^ κ) x ∧
        kernelConv J (fun z ↦ (u z) ^ κ) x ≤ C_κ * D ^ κ * psiProfile a_κ b_κ x) ∧
      IsLocHolder ν (kernelConv J (fun z ↦ (u z) ^ κ)) := by
  have hN : 1 ≤ N := hJ.one_le_dim
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hD_pos : 0 < D :=
    hd.trans_le (le_of_mul_le_mul_right
      ((hu_bounds 0).1.trans (hu_bounds 0).2) (psiProfile_pos a b 0))
  have hu_pos : ∀ z, 0 < u z :=
    fun z ↦ lt_of_lt_of_le (mul_pos hd (psiProfile_pos a b z)) (hu_bounds z).1
  have huκ_bounds : ∀ z, d ^ κ * psiProfile (a * κ) (b * κ) z ≤ (u z) ^ κ ∧
      (u z) ^ κ ≤ D ^ κ * psiProfile (a * κ) (b * κ) z := fun z ↦ by
    have hψ_nn : 0 ≤ psiProfile a b z := (psiProfile_pos a b z).le
    refine ⟨?_, ?_⟩
    · calc d ^ κ * psiProfile (a * κ) (b * κ) z
          = (d * psiProfile a b z) ^ κ := by rw [Real.mul_rpow hd.le hψ_nn, psiProfile_rpow]
        _ ≤ (u z) ^ κ := Real.rpow_le_rpow (mul_nonneg hd.le hψ_nn) (hu_bounds z).1 hκ.le
    · calc (u z) ^ κ ≤ (D * psiProfile a b z) ^ κ :=
            Real.rpow_le_rpow (hu_pos z).le (hu_bounds z).2 hκ.le
        _ = D ^ κ * psiProfile (a * κ) (b * κ) z := by
            rw [Real.mul_rpow hD_pos.le hψ_nn, psiProfile_rpow]
  have huκ_meas : AEStronglyMeasurable (fun z ↦ (u z) ^ κ) volume :=
    (hu_cont.rpow_const fun z ↦ Or.inl (hu_pos z).ne').aestronglyMeasurable
  have huκ_Lp : MemLp (fun z ↦ (u z) ^ κ) (ENNReal.ofReal r) volume := by
    refine (hLp.const_mul (D ^ κ)).mono' huκ_meas (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_pos z).le _)]
    exact (huκ_bounds z).2
  have hJ_nn : ∀ z ≠ 0, 0 ≤ J z := fun z hz ↦ ((isAdmissibleKernel_iff.mp hJ).2.2.2.1 z hz).le
  have huκ_int : ∀ x, Integrable (fun z ↦ J (x - z) * (u z) ^ κ) volume := fun x ↦ by
    have hJ_shift_meas : AEStronglyMeasurable (fun z ↦ J (x - z)) volume :=
      hJ.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
    refine ((hconv_int x).const_mul (D ^ κ)).mono' (hJ_shift_meas.mul huκ_meas) ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with z hzx
    have hJxz_nn : 0 ≤ J (x - z) := hJ_nn (x - z) (sub_ne_zero.mpr (Ne.symm hzx))
    rw [Real.norm_of_nonneg (mul_nonneg hJxz_nn (Real.rpow_nonneg (hu_pos z).le _))]
    exact (mul_le_mul_of_nonneg_left (huκ_bounds z).2 hJxz_nn).trans_eq (by ring)
  have hconv_uκ : ∀ x,
      c_κ * d ^ κ * psiProfile a_κ b_κ x ≤ kernelConv J (fun z ↦ (u z) ^ κ) x ∧
        kernelConv J (fun z ↦ (u z) ^ κ) x ≤ C_κ * D ^ κ * psiProfile a_κ b_κ x := fun x ↦ by
    have hint_lo : Integrable (fun z ↦ J (x - z) * (d ^ κ * psiProfile (a * κ) (b * κ) z))
        volume := ((hconv_int x).const_mul (d ^ κ)).congr
          (Filter.Eventually.of_forall fun z ↦ by dsimp only; ring)
    have hint_hi : Integrable (fun z ↦ J (x - z) * (D ^ κ * psiProfile (a * κ) (b * κ) z))
        volume := ((hconv_int x).const_mul (D ^ κ)).congr
          (Filter.Eventually.of_forall fun z ↦ by dsimp only; ring)
    refine ⟨?_, ?_⟩
    · calc c_κ * d ^ κ * psiProfile a_κ b_κ x = d ^ κ * (c_κ * psiProfile a_κ b_κ x) := by ring
        _ ≤ d ^ κ * kernelConv J (psiProfile (a * κ) (b * κ)) x :=
          mul_le_mul_of_nonneg_left (hconv_bounds x).1 (Real.rpow_nonneg hd.le _)
        _ = kernelConv J (fun z ↦ d ^ κ * psiProfile (a * κ) (b * κ) z) x :=
          (kernelConv_const_mul J (d ^ κ) _ x).symm
        _ ≤ kernelConv J (fun z ↦ (u z) ^ κ) x :=
          kernelConv_mono hN hJ_nn hint_lo (huκ_int x) fun z ↦ (huκ_bounds z).1
    · calc kernelConv J (fun z ↦ (u z) ^ κ) x
          ≤ kernelConv J (fun z ↦ D ^ κ * psiProfile (a * κ) (b * κ) z) x :=
          kernelConv_mono hN hJ_nn (huκ_int x) hint_hi fun z ↦ (huκ_bounds z).2
        _ = D ^ κ * kernelConv J (psiProfile (a * κ) (b * κ)) x :=
          kernelConv_const_mul J (D ^ κ) _ x
        _ ≤ D ^ κ * (C_κ * psiProfile a_κ b_κ x) :=
          mul_le_mul_of_nonneg_left (hconv_bounds x).2 (Real.rpow_nonneg hD_pos.le _)
        _ = C_κ * D ^ κ * psiProfile a_κ b_κ x := by ring
  have hmem_hol : MemHolder (θ - (N : ℝ) / r).toNNReal (kernelConv J (fun z ↦ (u z) ^ κ)) :=
    memHolder_kernelConv hJ hr1 hr_low hr_high huκ_Lp ⟨0, huκ_int 0⟩
  have hν_le_nn : ν ≤ (θ - (N : ℝ) / r).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]; exact hν_le_r
  exact ⟨huκ_Lp, huκ_int, hconv_uκ, (IsLocHolder.of_memHolder hmem_hol).mono_exponent hν_le_nn⟩

/-- Well-definedness, uniqueness, and Lemma 4.1 invariance (`\label{lconst1}`) for the decoupled
non-local Gierer-Meinhardt operator $\mathscr{F}(u, v) = (Tu, Tv)$ on the profile box
$\mathscr{X}$. -/
theorem existsUnique_decoupled_and_inProfileBox {N : ℕ}
    {θ p q m s a b a_p b_p a_m b_m r α β c₁ C₁ c₂ C₂ lam μ d₁ D₁ d₂ D₂ : ℝ}
    {ν : ℝ≥0} {J ρ u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsAdmissibleKernel θ J)
    (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (ha_m : 0 ≤ a_m) (hb_m : 0 ≤ b_m) (hab_m : 0 < a_m + b_m)
    (h_compat_a : a ≤ a_p - (a_m / (1 + s)) * q)
    (h_compat_b : b ≤ b_p - (b_m / (1 + s)) * q)
    (hr1 : 1 < r) (hr_low : θ - 1 < (N : ℝ) / r) (hr_high : (N : ℝ) / r < θ)
    (hLp_p : MeasureTheory.MemLp (psiProfile (N := N) (a * p) (b * p))
      (ENNReal.ofReal r) MeasureTheory.volume)
    (hLp_m : MeasureTheory.MemLp (psiProfile (N := N) (a * m) (b * m))
      (ENNReal.ofReal r) MeasureTheory.volume)
    (hν0 : 0 < ν) (hν_le_r : (ν : ℝ) ≤ θ - (N : ℝ) / r) (hν1 : ν < 1)
    (hρ_hol : IsLocHolder ν ρ)
    (hρ_bounds : ∀ x, α * psiProfile a b x ≤ ρ x ∧ ρ x ≤ β * psiProfile a b x)
    (hconv_p_int : ∀ x,
      MeasureTheory.Integrable (fun z ↦ J (x - z) * psiProfile (a * p) (b * p) z)
        MeasureTheory.volume)
    (hconv_p_bounds : ∀ x,
      c₁ * psiProfile a_p b_p x ≤ kernelConv J (psiProfile (a * p) (b * p)) x ∧
        kernelConv J (psiProfile (a * p) (b * p)) x ≤ C₁ * psiProfile a_p b_p x)
    (hconv_m_int : ∀ x,
      MeasureTheory.Integrable (fun z ↦ J (x - z) * psiProfile (a * m) (b * m) z)
        MeasureTheory.volume)
    (hconv_m_bounds : ∀ x,
      c₂ * psiProfile a_m b_m x ≤ kernelConv J (psiProfile (a * m) (b * m)) x ∧
        kernelConv J (psiProfile (a * m) (b * m)) x ≤ C₂ * psiProfile a_m b_m x)
    (hlam_bar : max (2 * a + 2 * (a + b) ^ 2) ((N : ℝ) * (a + b)) < lam)
    (hμ_bar : max (2 * a_m / (1 + s) + 2 * ((a_m + b_m) / (1 + s)) ^ 2)
      ((N : ℝ) * ((a_m + b_m) / (1 + s))) < μ)
    (hbox : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂)
    (huv : InProfileBox ν a b (a_m / (1 + s)) (b_m / (1 + s)) d₁ D₁ d₂ D₂ u v) :
    (MeasureTheory.MemLp (fun z ↦ (u z) ^ p) (ENNReal.ofReal r) MeasureTheory.volume ∧
      MeasureTheory.MemLp (fun z ↦ (u z) ^ m) (ENNReal.ofReal r) MeasureTheory.volume) ∧
      (∀ x,
        MeasureTheory.Integrable (fun z ↦ J (x - z) * (u z) ^ p) MeasureTheory.volume ∧
          c₁ * d₁ ^ p * psiProfile a_p b_p x ≤ kernelConv J (fun z ↦ (u z) ^ p) x ∧
          kernelConv J (fun z ↦ (u z) ^ p) x ≤ C₁ * D₁ ^ p * psiProfile a_p b_p x) ∧
      (∀ x,
        MeasureTheory.Integrable (fun z ↦ J (x - z) * (u z) ^ m) MeasureTheory.volume ∧
          c₂ * d₁ ^ m * psiProfile a_m b_m x ≤ kernelConv J (fun z ↦ (u z) ^ m) x ∧
          kernelConv J (fun z ↦ (u z) ^ m) x ≤ C₂ * D₁ ^ m * psiProfile a_m b_m x) ∧
      (IsLocHolder ν (fun x ↦ kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x) ∧
        AsympEquiv (fun x ↦ kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x)
          (expPowerWeight a b)) ∧
      (IsLocHolder ν (kernelConv J (fun z ↦ (u z) ^ m)) ∧
        AsympEquiv (kernelConv J (fun z ↦ (u z) ^ m)) (expPowerWeight a_m b_m)) ∧
      ∃ Tu Tv : EuclideanSpace ℝ (Fin N) → ℝ,
        IsSingularEllipticSolution lam 0
          (fun x ↦ kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x) Tu ∧
        IsSingularEllipticSolution μ s (kernelConv J (fun z ↦ (u z) ^ m)) Tv ∧
        (∀ w', IsSingularEllipticSolution lam 0
          (fun x ↦ kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x) w' → w' = Tu) ∧
        (∀ w', IsSingularEllipticSolution μ s
          (kernelConv J (fun z ↦ (u z) ^ m)) w' → w' = Tv) ∧
        InProfileBox ν a b (a_m / (1 + s)) (b_m / (1 + s)) d₁ D₁ d₂ D₂ Tu Tv := by
  have hN : 1 ≤ N := hJ.one_le_dim
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hs1_pos : 0 < 1 + s := by linarith
  set A : ℝ := a_m / (1 + s)
  set B : ℝ := b_m / (1 + s)
  have hA_nn : 0 ≤ A := div_nonneg ha_m hs1_pos.le
  have hB_nn : 0 ≤ B := div_nonneg hb_m hs1_pos.le
  have hAB_pos : 0 < A + B := by
    rw [show A + B = (a_m + b_m) / (1 + s) from (add_div a_m b_m (1 + s)).symm]
    exact div_pos hab_m hs1_pos
  have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam_bar
  have hμ_pos : 0 < μ := lt_of_le_of_lt (by positivity) hμ_bar
  have htwo_lam_d₁ : 2 * lam * d₁ = α := by rw [hbox.d₁_eq]; field_simp [hlam_pos.ne']
  have hα_pos : 0 < α := htwo_lam_d₁ ▸ mul_pos (by positivity) hbox.d₁_pos
  have hα_le_β : α ≤ β :=
    le_of_mul_le_mul_right ((hρ_bounds 0).1.trans (hρ_bounds 0).2) (psiProfile_pos a b 0)
  have hu_cont : Continuous u := huv.locHolder_u.continuous hν0
  obtain ⟨hup_Lp, hup_int, hup_conv, hup_hol⟩ :=
    memLp_and_kernelConv_bounds_of_profile_bounds hJ hp_pos hbox.d₁_pos hr1 hr_low hr_high
      hLp_p hν_le_r hconv_p_int hconv_p_bounds hu_cont huv.bounds_u
  obtain ⟨hum_Lp, hum_int, hum_conv, hum_hol⟩ :=
    memLp_and_kernelConv_bounds_of_profile_bounds hJ hm hbox.d₁_pos hr1 hr_low hr_high
      hLp_m hν_le_r hconv_m_int hconv_m_bounds hu_cont huv.bounds_u
  set K_u : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x
  set K_v : EuclideanSpace ℝ (Fin N) → ℝ := kernelConv J (fun z ↦ (u z) ^ m)
  have hv_pos : ∀ x, 0 < v x := huv.pos_v hbox.d₂_pos
  have hvq_pos : ∀ x, 0 < (v x) ^ q := fun x ↦ Real.rpow_pos_of_pos (hv_pos x) q
  have hKu_hol : IsLocHolder ν K_u :=
    (hup_hol.div_of_pos hν0 (huv.locHolder_v.rpow_of_pos hν0 hv_pos q) hvq_pos).add hρ_hol
  have hKu_bounds : ∀ x, α * psiProfile a b x ≤ K_u x ∧
      K_u x ≤ (C₁ * D₁ ^ p / d₂ ^ q + β) * psiProfile a b x := fun x ↦ by
    have hquot_pos : 0 < kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q :=
      div_pos (lt_of_lt_of_le (mul_pos (mul_pos hbox.c₁_pos (Real.rpow_pos_of_pos hbox.d₁_pos p))
        (psiProfile_pos a_p b_p x)) (hup_conv x).1) (hvq_pos x)
    have hvq_lo : d₂ ^ q * psiProfile (A * q) (B * q) x ≤ (v x) ^ q := by
      calc d₂ ^ q * psiProfile (A * q) (B * q) x = (d₂ * psiProfile A B x) ^ q := by
            rw [Real.mul_rpow hbox.d₂_pos.le (psiProfile_pos A B x).le, psiProfile_rpow]
        _ ≤ (v x) ^ q := Real.rpow_le_rpow (mul_nonneg hbox.d₂_pos.le (psiProfile_pos A B x).le)
            (huv.bounds_v x).1 hq.le
    have hquot_hi : kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q ≤
        (C₁ * D₁ ^ p / d₂ ^ q) * psiProfile a b x := by
      calc kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q
          ≤ (C₁ * D₁ ^ p * psiProfile a_p b_p x) / (d₂ ^ q * psiProfile (A * q) (B * q) x) :=
            div_le_div₀
              (mul_nonneg (mul_nonneg hbox.C₁_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _))
                (psiProfile_pos a_p b_p x).le)
              (hup_conv x).2
              (mul_pos (Real.rpow_pos_of_pos hbox.d₂_pos q) (psiProfile_pos (A * q) (B * q) x))
              hvq_lo
        _ = (C₁ * D₁ ^ p / d₂ ^ q) * psiProfile (a_p - A * q) (b_p - B * q) x := by
            rw [← div_mul_div_comm, psiProfile_div]
        _ ≤ (C₁ * D₁ ^ p / d₂ ^ q) * psiProfile a b x :=
            mul_le_mul_of_nonneg_left (psiProfile_anti h_compat_a h_compat_b x)
              (div_nonneg (mul_nonneg hbox.C₁_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _))
                (Real.rpow_nonneg hbox.d₂_pos.le _))
    exact ⟨by dsimp only [K_u]; linarith [(hρ_bounds x).1], by
      dsimp only [K_u]; linarith [hquot_hi, (hρ_bounds x).2]⟩
  have hKu_asymp : AsympEquiv K_u (expPowerWeight a b) := by
    refine AsympEquiv.trans ?_ (asympEquiv_psiProfile_expPowerWeight ha hb)
    rw [asympEquiv_iff_mul_bounds (psiProfile_pos a b)]
    have hcoeff_nn : 0 ≤ C₁ * D₁ ^ p / d₂ ^ q :=
      div_nonneg (mul_nonneg hbox.C₁_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _))
        (Real.rpow_nonneg hbox.d₂_pos.le _)
    exact ⟨α, C₁ * D₁ ^ p / d₂ ^ q + β, hα_pos, by linarith, hKu_bounds⟩
  have hKv_asymp : AsympEquiv K_v (expPowerWeight a_m b_m) := by
    refine AsympEquiv.trans ?_ (asympEquiv_psiProfile_expPowerWeight ha_m hb_m)
    rw [asympEquiv_iff_mul_bounds (psiProfile_pos a_m b_m)]
    exact ⟨c₂ * d₁ ^ m, C₂ * D₁ ^ m,
      mul_pos hbox.c₂_pos (Real.rpow_pos_of_pos hbox.d₁_pos m),
      mul_le_mul hbox.c₂_lt_C₂.le (Real.rpow_le_rpow hbox.d₁_pos.le hbox.d₁_lt_D₁.le hm.le)
        (Real.rpow_nonneg hbox.d₁_pos.le _) hbox.C₂_pos.le,
      fun x ↦ ⟨(hum_conv x).1, (hum_conv x).2⟩⟩
  have hlam_bar_zero : max (2 * a / (1 + (0 : ℝ)) + 2 * ((a + b) / (1 + (0 : ℝ))) ^ 2)
      ((N : ℝ) * ((a + b) / (1 + (0 : ℝ)))) < lam := by simpa using hlam_bar
  obtain ⟨Tu, hTu_sol, _, hTu_uniq⟩ :=
    existsUnique_isSingularEllipticSolution hN hν0 hν1 (le_rfl : (0 : ℝ) ≤ 0) ha hb hab
      hKu_hol hKu_asymp hlam_bar_zero
  obtain ⟨Tv, hTv_sol, _, hTv_uniq⟩ :=
    existsUnique_isSingularEllipticSolution hN hν0 hν1 hs ha_m hb_m hab_m
      hum_hol hKv_asymp hμ_bar
  obtain ⟨hTu_cd, hTu_pos, hTu_pde, hTu_zero⟩ := isSingularEllipticSolution_iff.mp hTu_sol
  obtain ⟨hTv_cd, hTv_pos, hTv_pde, hTv_zero⟩ := isSingularEllipticSolution_iff.mp hTv_sol
  have hTu_lo : ∀ x, d₁ * psiProfile a b x ≤ Tu x := by
    refine le_of_singularElliptic_sub_super_tendsto_zero (s := 0) (μ := lam)
      (K := fun x ↦ α * psiProfile a b x) le_rfl hlam_pos
      (fun x ↦ mul_pos hα_pos (psiProfile_pos a b x))
      hTu_cd (contDiff_const.mul ((contDiff_psiProfile a b).of_le (by simp)))
      hTu_pos (fun x ↦ mul_pos hbox.d₁_pos (psiProfile_pos a b x))
      (fun x ↦ ?_) (fun x ↦ ?_) hTu_zero
      (by simpa using (tendsto_psiProfile_cocompact_zero ha hb hab).const_mul d₁)
    · have hpde := hTu_pde x; rw [Real.rpow_zero, div_one] at hpde ⊢; linarith [(hKu_bounds x).1]
    · rw [Real.rpow_zero, div_one]
      change -Δ (d₁ • psiProfile a b) x + lam * (d₁ * psiProfile a b x) ≤ _
      rw [laplacian_smul d₁ ((contDiff_psiProfile a b).of_le (by simp)).contDiffAt, smul_eq_mul,
        ← htwo_lam_d₁]
      nlinarith [(psiProfile_operator_bounds hN ha hb hlam_bar x).2, hbox.d₁_pos]
  have hTu_hi : ∀ x, Tu x ≤ D₁ * psiProfile a b x := by
    refine le_of_singularElliptic_sub_super_tendsto_zero (s := 0) (μ := lam)
      (K := fun x ↦ (lam / 2) * D₁ * psiProfile a b x) le_rfl hlam_pos
      (fun x ↦ mul_pos (mul_pos (half_pos hlam_pos) hbox.D₁_pos) (psiProfile_pos a b x))
      (contDiff_const.mul ((contDiff_psiProfile a b).of_le (by simp))) hTu_cd
      (fun x ↦ mul_pos hbox.D₁_pos (psiProfile_pos a b x)) hTu_pos
      (fun x ↦ ?_) (fun x ↦ ?_)
      (by simpa using (tendsto_psiProfile_cocompact_zero ha hb hab).const_mul D₁) hTu_zero
    · rw [Real.rpow_zero, div_one]
      change -Δ (D₁ • psiProfile a b) x + lam * (D₁ * psiProfile a b x) ≥ _
      rw [laplacian_smul D₁ ((contDiff_psiProfile a b).of_le (by simp)).contDiffAt, smul_eq_mul]
      nlinarith [(psiProfile_operator_bounds hN ha hb hlam_bar x).1, hbox.D₁_pos]
    · have hpde := hTu_pde x; rw [Real.rpow_zero, div_one] at hpde ⊢
      have hdd := mul_le_mul_of_nonneg_right hbox.upper_u_reaction_add_le (psiProfile_pos a b x).le
      linarith [(hKu_bounds x).2]
  have hμ_AB : max (2 * A + 2 * (A + B) ^ 2) ((N : ℝ) * (A + B)) < μ := by
    have h1 : 2 * A + 2 * (A + B) ^ 2 =
        2 * a_m / (1 + s) + 2 * ((a_m + b_m) / (1 + s)) ^ 2 := by dsimp only [A, B]; ring
    have h2 : (N : ℝ) * (A + B) = (N : ℝ) * ((a_m + b_m) / (1 + s)) := by dsimp only [A, B]; ring
    rwa [h1, h2]
  have hpsi_AB_s : ∀ x : EuclideanSpace ℝ (Fin N),
      psiProfile A B x * (psiProfile A B x) ^ s = psiProfile a_m b_m x := fun x ↦ by
    have h1 : A + A * s = a_m := by dsimp only [A]; field_simp [hs1_pos.ne']
    have h2 : B + B * s = b_m := by dsimp only [B]; field_simp [hs1_pos.ne']
    rw [psiProfile_rpow, psiProfile_mul, h1, h2]
  have hTv_lo : ∀ x, d₂ * psiProfile A B x ≤ Tv x := by
    refine le_of_singularElliptic_sub_super_tendsto_zero (s := s) (μ := μ)
      (K := fun x ↦ c₂ * d₁ ^ m * psiProfile a_m b_m x) hs hμ_pos
      (fun x ↦ mul_pos (mul_pos hbox.c₂_pos (Real.rpow_pos_of_pos hbox.d₁_pos m))
        (psiProfile_pos a_m b_m x))
      hTv_cd (contDiff_const.mul ((contDiff_psiProfile A B).of_le (by simp)))
      hTv_pos (fun x ↦ mul_pos hbox.d₂_pos (psiProfile_pos A B x))
      (fun x ↦ (hTv_pde x).symm ▸ div_le_div_of_nonneg_right (hum_conv x).1
        (Real.rpow_nonneg (hTv_pos x).le _))
      (fun x ↦ ?_) hTv_zero
      (by simpa using (tendsto_psiProfile_cocompact_zero hA_nn hB_nn hAB_pos).const_mul d₂)
    change -Δ (d₂ • psiProfile A B) x + μ * (d₂ * psiProfile A B x) ≤ _
    rw [laplacian_smul d₂ ((contDiff_psiProfile A B).of_le (by simp)).contDiffAt, smul_eq_mul]
    have h1 : -(d₂ * Δ (psiProfile A B) x) + μ * (d₂ * psiProfile A B x) ≤
        (2 * μ * d₂) * psiProfile A B x := by
      nlinarith [(psiProfile_operator_bounds hN hA_nn hB_nn hμ_AB x).2, hbox.d₂_pos]
    refine h1.trans_eq ?_
    have hds_pos : 0 < (d₂ * psiProfile A B x) ^ s :=
      Real.rpow_pos_of_pos (mul_pos hbox.d₂_pos (psiProfile_pos A B x)) s
    rw [eq_div_iff hds_pos.ne', Real.mul_rpow hbox.d₂_pos.le (psiProfile_pos A B x).le]
    have hd₂_pow : d₂ * d₂ ^ s = d₂ ^ (s + 1) := by
      rw [add_comm, Real.rpow_add hbox.d₂_pos, Real.rpow_one]
    calc 2 * μ * d₂ * psiProfile A B x * (d₂ ^ s * (psiProfile A B x) ^ s)
        = (2 * μ * (d₂ * d₂ ^ s)) * (psiProfile A B x * (psiProfile A B x) ^ s) := by ring
      _ = c₂ * d₁ ^ m * psiProfile a_m b_m x := by
          rw [hd₂_pow, hpsi_AB_s x, hbox.two_μ_d₂_rpow]
  have hTv_hi : ∀ x, Tv x ≤ D₂ * psiProfile A B x := by
    refine le_of_singularElliptic_sub_super_tendsto_zero (s := s) (μ := μ)
      (K := fun x ↦ C₂ * D₁ ^ m * psiProfile a_m b_m x) hs hμ_pos
      (fun x ↦ mul_pos (mul_pos hbox.C₂_pos (Real.rpow_pos_of_pos hbox.D₁_pos m))
        (psiProfile_pos a_m b_m x))
      (contDiff_const.mul ((contDiff_psiProfile A B).of_le (by simp))) hTv_cd
      (fun x ↦ mul_pos hbox.D₂_pos (psiProfile_pos A B x)) hTv_pos
      (fun x ↦ ?_) (fun x ↦ (hTv_pde x).symm ▸ div_le_div_of_nonneg_right (hum_conv x).2
        (Real.rpow_nonneg (hTv_pos x).le _))
      (by simpa using (tendsto_psiProfile_cocompact_zero hA_nn hB_nn hAB_pos).const_mul D₂) hTv_zero
    change _ ≤ -Δ (D₂ • psiProfile A B) x + μ * (D₂ * psiProfile A B x)
    rw [laplacian_smul D₂ ((contDiff_psiProfile A B).of_le (by simp)).contDiffAt, smul_eq_mul]
    have h1 : ((μ / 2) * D₂) * psiProfile A B x ≤
        -(D₂ * Δ (psiProfile A B) x) + μ * (D₂ * psiProfile A B x) := by
      nlinarith [(psiProfile_operator_bounds hN hA_nn hB_nn hμ_AB x).1, hbox.D₂_pos]
    refine (?_ : _ = ((μ / 2) * D₂) * psiProfile A B x).trans_le h1
    have hDs_pos : 0 < (D₂ * psiProfile A B x) ^ s :=
      Real.rpow_pos_of_pos (mul_pos hbox.D₂_pos (psiProfile_pos A B x)) s
    rw [div_eq_iff hDs_pos.ne', Real.mul_rpow hbox.D₂_pos.le (psiProfile_pos A B x).le]
    have hD₂_pow : D₂ * D₂ ^ s = D₂ ^ (s + 1) := by
      rw [add_comm, Real.rpow_add hbox.D₂_pos, Real.rpow_one]
    calc C₂ * D₁ ^ m * psiProfile a_m b_m x
        = ((μ / 2) * (D₂ * D₂ ^ s)) * (psiProfile A B x * (psiProfile A B x) ^ s) := by
          rw [hD₂_pow, hpsi_AB_s x, hbox.μ_half_D₂_rpow]
      _ = (μ / 2) * D₂ * psiProfile A B x * (D₂ ^ s * (psiProfile A B x) ^ s) := by ring
  exact ⟨⟨hup_Lp, hum_Lp⟩, fun x ↦ ⟨hup_int x, (hup_conv x).1, (hup_conv x).2⟩,
    fun x ↦ ⟨hum_int x, (hum_conv x).1, (hum_conv x).2⟩, ⟨hKu_hol, hKu_asymp⟩,
    ⟨hum_hol, hKv_asymp⟩, Tu, Tv, hTu_sol, hTv_sol, hTu_uniq, hTv_uniq,
    inProfileBox_iff.mpr ⟨IsLocHolder.of_contDiff_one hν1.le (hTu_cd.of_le one_le_two),
      IsLocHolder.of_contDiff_one hν1.le (hTv_cd.of_le one_le_two),
      fun x ↦ ⟨hTu_lo x, hTu_hi x⟩, fun x ↦ ⟨hTv_lo x, hTv_hi x⟩⟩⟩

/-! ### 3. Canonical profile-preserving radial ball extension `extProfile` -/

/-- Canonical profile-preserving radial extension of $w \in C(\overline{B_R(0)}, \mathbb{R})$
($R > 0$) to all of $\mathbb{R}^N$:
$\widetilde{w}(x) := \frac{w(\pi_R(x))}{\Psi_{a,b}(\pi_R(x))} \Psi_{a,b}(x)$, where $\pi_R$ is the
radial retraction onto $\overline{B_R(0)}$. -/
def extProfile {N : ℕ} {R : ℝ} (hR : 0 < R) (a b : ℝ)
    (w : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ℝ))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (w (TauCeti.radialRetractionToClosedBall hR.le x) /
    psiProfile a b (TauCeti.radialRetraction R x)) * psiProfile a b x

/-- Function-level unfolding of `extProfile`. -/
theorem extProfile_def {N : ℕ} {R : ℝ} (hR : 0 < R) :
    extProfile (N := N) hR =
      fun a b w x ↦
        (w (TauCeti.radialRetractionToClosedBall hR.le x) /
          psiProfile a b (TauCeti.radialRetraction R x)) * psiProfile a b x := by rfl

@[simp, grind =]
theorem extProfile_apply {N : ℕ} {R : ℝ} (hR : 0 < R) (a b : ℝ)
    (w : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ℝ))
    (x : EuclideanSpace ℝ (Fin N)) :
    extProfile hR a b w x =
      (w (TauCeti.radialRetractionToClosedBall hR.le x) /
        psiProfile a b (TauCeti.radialRetraction R x)) * psiProfile a b x := by rfl

/-- On $\overline{B_R(0)}$, `extProfile` agrees pointwise with $w$. -/
theorem extProfile_eq_of_mem_closedBall {N : ℕ} {R : ℝ} (hR : 0 < R) (a b : ℝ)
    (w : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ℝ))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 R) :
    extProfile hR a b w x = w ⟨x, hx⟩ := by
  have hnorm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
  rw [extProfile_apply, TauCeti.radialRetractionToClosedBall_of_norm_le hR.le hnorm,
    TauCeti.radialRetraction_of_norm_le hnorm, div_mul_cancel₀ _ (psiProfile_pos a b x).ne']

/-- Two-sided $\Psi_{a,b}$ bounds on $\overline{B_R(0)}$ extend unchanged to $\mathbb{R}^N$ under
`extProfile`. -/
theorem extProfile_bounds {N : ℕ} {R : ℝ} (hR : 0 < R) {a b d D : ℝ}
    {w : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ℝ)}
    (hw : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
      d * psiProfile a b x.1 ≤ w x ∧ w x ≤ D * psiProfile a b x.1)
    (x : EuclideanSpace ℝ (Fin N)) :
    d * psiProfile a b x ≤ extProfile hR a b w x ∧
      extProfile hR a b w x ≤ D * psiProfile a b x := by
  rw [extProfile_apply]
  set rx : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R :=
    TauCeti.radialRetractionToClosedBall hR.le x
  have hrx_coe : rx.1 = TauCeti.radialRetraction R x :=
    TauCeti.coe_radialRetractionToClosedBall hR.le x
  have hψ_rx : 0 < psiProfile a b (TauCeti.radialRetraction R x) := psiProfile_pos a b _
  have hψ_x : 0 < psiProfile a b x := psiProfile_pos a b x
  obtain ⟨hlo, hhi⟩ := hw rx
  rw [hrx_coe] at hlo hhi
  exact ⟨mul_le_mul_of_nonneg_right ((le_div_iff₀ hψ_rx).mpr hlo) hψ_x.le,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hψ_rx).mpr hhi) hψ_x.le⟩

/-- If $w \in C(\overline{B_R(0)}, \mathbb{R})$ is Lipschitz, then `extProfile hR a b w` belongs to
$C^{0,\nu}_{\mathrm{loc}}(\mathbb{R}^N)$ for every $\nu \le 1$. -/
theorem isLocHolder_extProfile {N : ℕ} {R : ℝ} (hR : 0 < R) (a b : ℝ) {M ν : ℝ≥0}
    (hν1 : ν ≤ 1) {w : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ℝ)}
    (hw : LipschitzWith M w) :
    IsLocHolder ν (extProfile hR a b w) := by
  have hlip₁ : LipschitzWith (M * 2)
      (fun x : EuclideanSpace ℝ (Fin N) ↦ w (TauCeti.radialRetractionToClosedBall hR.le x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    calc
      dist (w (TauCeti.radialRetractionToClosedBall hR.le x))
          (w (TauCeti.radialRetractionToClosedBall hR.le y))
        ≤ (M : ℝ) * dist (TauCeti.radialRetractionToClosedBall hR.le x)
            (TauCeti.radialRetractionToClosedBall hR.le y) := hw.dist_le_mul _ _
      _ = (M : ℝ) * dist (TauCeti.radialRetraction R x) (TauCeti.radialRetraction R y) := by
          rw [Subtype.dist_eq, TauCeti.coe_radialRetractionToClosedBall hR.le x,
            TauCeti.coe_radialRetractionToClosedBall hR.le y]
      _ ≤ (M : ℝ) * ((2 : ℝ≥0) * dist x y) :=
          mul_le_mul_of_nonneg_left
            ((TauCeti.lipschitzWith_radialRetraction hR.le).dist_le_mul x y) M.coe_nonneg
      _ = ↑(M * 2) * dist x y := by push_cast; ring
  obtain ⟨K_inv, hK_inv⟩ := exists_lipschitzOnWith_closedBall_of_contDiff_one
    ((contDiff_psiProfile (N := N) (-a) (-b)).of_le (by simp)) hR
  have hlip₂ : LipschitzWith (K_inv * 2)
      (psiProfile (-a) (-b) ∘ TauCeti.radialRetraction (E := EuclideanSpace ℝ (Fin N)) R) :=
    hK_inv.comp_radialRetraction hR.le
  have hf₁ : IsLocHolder 1
      (fun x : EuclideanSpace ℝ (Fin N) ↦ w (TauCeti.radialRetractionToClosedBall hR.le x)) :=
    IsLocHolder.of_holderWith hlip₁.holderWith
  have hf₂ : IsLocHolder 1
      (psiProfile (-a) (-b) ∘ TauCeti.radialRetraction (E := EuclideanSpace ℝ (Fin N)) R) :=
    IsLocHolder.of_holderWith hlip₂.holderWith
  have hf₃ : IsLocHolder 1 (psiProfile (N := N) a b) :=
    IsLocHolder.of_contDiff_one le_rfl ((contDiff_psiProfile a b).of_le (by simp))
  have heq : extProfile hR a b w = fun x ↦
      (w (TauCeti.radialRetractionToClosedBall hR.le x) *
        (psiProfile (-a) (-b) ∘ TauCeti.radialRetraction R) x) * psiProfile a b x := by
    ext x
    rw [extProfile_apply, Function.comp_apply, div_eq_mul_inv]
    have hinv : (psiProfile a b (TauCeti.radialRetraction R x))⁻¹ =
        psiProfile (-a) (-b) (TauCeti.radialRetraction R x) := by
      have hmul := psiProfile_mul a b (-a) (-b) (TauCeti.radialRetraction R x)
      rw [add_neg_cancel, add_neg_cancel] at hmul
      have hzero : psiProfile (N := N) 0 0 (TauCeti.radialRetraction R x) = 1 := by
        simp [psiProfile_apply]
      rw [hzero] at hmul
      exact inv_eq_of_mul_eq_one_right hmul
    rw [hinv]
  rw [heq]
  exact ((hf₁.mul hf₂).mul hf₃).mono_exponent hν1

/-- Supremum-norm stability of `extProfile`: if $m_\psi > 0$ bounds $\Psi_{a,b}$ below on
$\overline{B_R(0)}$, then $|\widetilde{w}_1(x) - \widetilde{w}_2(x)| \le
(\mathrm{dist}(w_1, w_2) / m_\psi) \Psi_{a,b}(x)$ for all $x \in \mathbb{R}^N$. -/
theorem abs_extProfile_sub_le {N : ℕ} {R m_psi : ℝ} (hR : 0 < R) (a b : ℝ)
    (hm_pos : 0 < m_psi)
    (hm_le : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, m_psi ≤ psiProfile a b z)
    (w₁ w₂ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ℝ))
    (x : EuclideanSpace ℝ (Fin N)) :
    |extProfile hR a b w₁ x - extProfile hR a b w₂ x| ≤
      (dist w₁ w₂ / m_psi) * psiProfile a b x := by
  set y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R :=
    TauCeti.radialRetractionToClosedBall hR.le x
  set rx : EuclideanSpace ℝ (Fin N) := TauCeti.radialRetraction R x
  have hrx_mem : rx ∈ Metric.closedBall 0 R := TauCeti.radialRetraction_mem_closedBall hR.le x
  have hψ_rx_lo : m_psi ≤ psiProfile a b rx := hm_le rx hrx_mem
  have hψ_rx_pos : 0 < psiProfile a b rx := lt_of_lt_of_le hm_pos hψ_rx_lo
  have hψ_x_pos : 0 < psiProfile a b x := psiProfile_pos a b x
  have hsub : extProfile hR a b w₁ x - extProfile hR a b w₂ x =
      ((w₁ y - w₂ y) / psiProfile a b rx) * psiProfile a b x := by
    rw [extProfile_apply, extProfile_apply]
    dsimp only [y, rx]
    ring
  have hw_dist : |w₁ y - w₂ y| ≤ dist w₁ w₂ := by
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist y
  rw [hsub, abs_mul, abs_div, abs_of_pos hψ_rx_pos, abs_of_pos hψ_x_pos]
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ dist_nonneg hw_dist hm_pos hψ_rx_lo) hψ_x_pos.le

/-! ### 4. Stability of non-local convolutions and decoupled elliptic solutions -/

private theorem abs_kernelConv_rpow_sub_le {N : ℕ}
    {θ κ a b a_κ b_κ d D C_κ δ : ℝ} {J u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsAdmissibleKernel θ J) (hκ : 0 < κ) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hconv_int : ∀ x,
      Integrable (fun z ↦ J (x - z) * psiProfile (a * κ) (b * κ) z) volume)
    (hconv_hi : ∀ x,
      kernelConv J (psiProfile (a * κ) (b * κ)) x ≤ C_κ * psiProfile a_κ b_κ x)
    (hu₁_int : ∀ x, Integrable (fun z ↦ J (x - z) * (u₁ z) ^ κ) volume)
    (hu₂_int : ∀ x, Integrable (fun z ↦ J (x - z) * (u₂ z) ^ κ) volume)
    (hu₁_bounds : ∀ z, d * psiProfile a b z ≤ u₁ z ∧ u₁ z ≤ D * psiProfile a b z)
    (hu₂_bounds : ∀ z, d * psiProfile a b z ≤ u₂ z ∧ u₂ z ≤ D * psiProfile a b z)
    (hu_diff : ∀ z, |u₁ z - u₂ z| ≤ δ * psiProfile a b z)
    (x : EuclideanSpace ℝ (Fin N)) :
    |kernelConv J (fun z ↦ (u₁ z) ^ κ) x - kernelConv J (fun z ↦ (u₂ z) ^ κ) x| ≤
      C_κ * (κ * max (d ^ (κ - 1)) (D ^ (κ - 1))) * δ * psiProfile a_κ b_κ x := by
  have hN : 1 ≤ N := hJ.one_le_dim
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hD_pos : 0 < D :=
    hd.trans_le (le_of_mul_le_mul_right
      ((hu₁_bounds 0).1.trans (hu₁_bounds 0).2) (psiProfile_pos a b 0))
  set L_pow : ℝ := κ * max (d ^ (κ - 1)) (D ^ (κ - 1))
  have hL_pow_pos : 0 < L_pow :=
    mul_pos hκ (lt_of_lt_of_le (Real.rpow_pos_of_pos hd _) (le_max_left _ _))
  have hrpow_diff : ∀ z,
      |(u₁ z) ^ κ - (u₂ z) ^ κ| ≤ L_pow * δ * psiProfile (a * κ) (b * κ) z := fun z ↦ by
    set ψ : ℝ := psiProfile a b z
    have hψ_pos : 0 < ψ := psiProfile_pos a b z
    have hdψ_pos : 0 < d * ψ := mul_pos hd hψ_pos
    set M_z : ℝ := L_pow * ψ ^ (κ - 1)
    have hMz_nn : 0 ≤ M_z := by positivity
    have hlip : LipschitzOnWith M_z.toNNReal (fun t : ℝ ↦ t ^ κ) (Icc (d * ψ) (D * ψ)) := by
      refine (convex_Icc (d * ψ) (D * ψ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t ht ↦ (Real.hasDerivAt_rpow_const (p := κ)
          (Or.inl (lt_of_lt_of_le hdψ_pos ht.1).ne')).hasDerivWithinAt) fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le hdψ_pos ht.1
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg
        (mul_nonneg hκ.le (Real.rpow_nonneg ht_pos.le _)), Real.coe_toNNReal M_z hMz_nn]
      dsimp only [M_z, L_pow]; rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      rcases le_total 0 (κ - 1) with hκ1 | hκ1
      · calc t ^ (κ - 1) ≤ (D * ψ) ^ (κ - 1) := Real.rpow_le_rpow ht_pos.le ht.2 hκ1
          _ = D ^ (κ - 1) * ψ ^ (κ - 1) := Real.mul_rpow hD_pos.le hψ_pos.le
          _ ≤ max (d ^ (κ - 1)) (D ^ (κ - 1)) * ψ ^ (κ - 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hψ_pos.le _)
      · calc t ^ (κ - 1) ≤ (d * ψ) ^ (κ - 1) := Real.rpow_le_rpow_of_nonpos hdψ_pos ht.1 hκ1
          _ = d ^ (κ - 1) * ψ ^ (κ - 1) := Real.mul_rpow hd.le hψ_pos.le
          _ ≤ max (d ^ (κ - 1)) (D ^ (κ - 1)) * ψ ^ (κ - 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hψ_pos.le _)
    have h1 := hlip.dist_le_mul (u₁ z) (hu₁_bounds z) (u₂ z) (hu₂_bounds z)
    rw [Real.coe_toNNReal M_z hMz_nn, Real.dist_eq, Real.dist_eq] at h1
    have hψ_pow : ψ ^ (κ - 1) * ψ = psiProfile (a * κ) (b * κ) z := by
      calc ψ ^ (κ - 1) * ψ = ψ ^ (κ - 1) * ψ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = psiProfile (a * κ) (b * κ) z := by
          rw [← Real.rpow_add hψ_pos, sub_add_cancel, psiProfile_rpow]
    calc |(u₁ z) ^ κ - (u₂ z) ^ κ| ≤ M_z * |u₁ z - u₂ z| := h1
      _ ≤ M_z * (δ * ψ) := mul_le_mul_of_nonneg_left (hu_diff z) hMz_nn
      _ = L_pow * δ * (ψ ^ (κ - 1) * ψ) := by dsimp only [M_z]; ring
      _ = L_pow * δ * psiProfile (a * κ) (b * κ) z := by rw [hψ_pow]
  have hJ_nn : ∀ z ≠ 0, 0 ≤ J z := fun z hz ↦ ((isAdmissibleKernel_iff.mp hJ).2.2.2.1 z hz).le
  rw [kernelConv_apply, kernelConv_apply, ← integral_sub (hu₁_int x) (hu₂_int x),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    ((hu₁_int x).sub (hu₂_int x)).norm ((hconv_int x).const_mul (L_pow * δ)) ?_).trans ?_)
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with z hzx
    have hJxz_nn : 0 ≤ J (x - z) := hJ_nn (x - z) (sub_ne_zero.mpr (Ne.symm hzx))
    rw [Pi.sub_apply, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hJxz_nn]
    exact (mul_le_mul_of_nonneg_left (hrpow_diff z) hJxz_nn).trans_eq (by ring)
  · rw [integral_const_mul, ← kernelConv_apply]
    exact (mul_le_mul_of_nonneg_left (hconv_hi x) (mul_nonneg hL_pow_pos.le hδ)).trans_eq (by ring)

private theorem abs_rpow_neg_sub_le_of_profile_bounds {N : ℕ}
    {q A B d₂ D₂ δ_v : ℝ} {v₁ v₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hq : 0 < q) (hd₂ : 0 < d₂)
    (hv₁ : ∀ x, d₂ * psiProfile A B x ≤ v₁ x ∧ v₁ x ≤ D₂ * psiProfile A B x)
    (hv₂ : ∀ x, d₂ * psiProfile A B x ≤ v₂ x ∧ v₂ x ≤ D₂ * psiProfile A B x)
    (hv_diff : ∀ x, |v₁ x - v₂ x| ≤ δ_v * psiProfile A B x)
    (x : EuclideanSpace ℝ (Fin N)) :
    |(v₁ x) ^ (-q) - (v₂ x) ^ (-q)| ≤
      (q * d₂ ^ (-q - 1) * δ_v) / psiProfile (A * q) (B * q) x := by
  set ψ : ℝ := psiProfile A B x
  have hψ_pos : 0 < ψ := psiProfile_pos A B x
  have hd₂ψ_pos : 0 < d₂ * ψ := mul_pos hd₂ hψ_pos
  set M_x : ℝ := q * d₂ ^ (-q - 1) * ψ ^ (-q - 1)
  have hMx_nn : 0 ≤ M_x := by positivity
  have hlip : LipschitzOnWith M_x.toNNReal (fun t : ℝ ↦ t ^ (-q)) (Icc (d₂ * ψ) (D₂ * ψ)) := by
    refine (convex_Icc (d₂ * ψ) (D₂ * ψ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (p := -q)
        (Or.inl (lt_of_lt_of_le hd₂ψ_pos ht.1).ne')).hasDerivWithinAt) fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hd₂ψ_pos ht.1
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos hq, abs_of_pos (Real.rpow_pos_of_pos ht_pos _), Real.coe_toNNReal M_x hMx_nn]
    calc q * t ^ (-q - 1) ≤ q * (d₂ * ψ) ^ (-q - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd₂ψ_pos ht.1 (by linarith)) hq.le
      _ = M_x := by rw [Real.mul_rpow hd₂.le hψ_pos.le]; dsimp only [M_x]; ring
  have h1 := hlip.dist_le_mul (v₁ x) (hv₁ x) (v₂ x) (hv₂ x)
  rw [Real.coe_toNNReal M_x hMx_nn, Real.dist_eq, Real.dist_eq] at h1
  have hψ_pow : ψ ^ (-q - 1) * ψ = (psiProfile (A * q) (B * q) x)⁻¹ := by
    calc ψ ^ (-q - 1) * ψ = ψ ^ (-q - 1) * ψ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ψ ^ (-q) := by rw [← Real.rpow_add hψ_pos]; ring_nf
      _ = (psiProfile (A * q) (B * q) x)⁻¹ := by rw [Real.rpow_neg hψ_pos.le q, psiProfile_rpow]
  calc |(v₁ x) ^ (-q) - (v₂ x) ^ (-q)| ≤ M_x * |v₁ x - v₂ x| := h1
    _ ≤ M_x * (δ_v * ψ) := mul_le_mul_of_nonneg_left (hv_diff x) hMx_nn
    _ = (q * d₂ ^ (-q - 1) * δ_v) * (ψ ^ (-q - 1) * ψ) := by dsimp only [M_x]; ring
    _ = (q * d₂ ^ (-q - 1) * δ_v) / psiProfile (A * q) (B * q) x := by
      rw [hψ_pow, div_eq_mul_inv]

private theorem le_add_div_of_singularElliptic_zero_diff {N : ℕ}
    {lam E_u : ℝ} {K₁ K₂ w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hlam : 0 < lam) (hEu : 0 ≤ E_u) (hK₁_pos : ∀ x, 0 < K₁ x)
    (hw₁ : IsSingularEllipticSolution lam 0 K₁ w₁)
    (hw₂ : IsSingularEllipticSolution lam 0 K₂ w₂)
    (hK_diff : ∀ x, K₁ x - K₂ x ≤ E_u) :
    ∀ x, w₁ x ≤ w₂ x + E_u / lam := by
  obtain ⟨hw₁_cd, hw₁_pos, hw₁_pde, hw₁_zero⟩ := isSingularEllipticSolution_iff.mp hw₁
  obtain ⟨hw₂_cd, hw₂_pos, hw₂_pde, hw₂_zero⟩ := isSingularEllipticSolution_iff.mp hw₂
  set c : ℝ := E_u / lam
  have hc_nn : 0 ≤ c := div_nonneg hEu hlam.le
  let c_fun : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ c
  let w₂_shift : EuclideanSpace ℝ (Fin N) → ℝ := w₂ + c_fun
  have h_ereal : Tendsto (fun x ↦ ((w₂_shift x - w₁ x : ℝ) : EReal))
      (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds (c : EReal)) :=
    EReal.tendsto_coe.mpr (by
      simpa [w₂_shift, c_fun] using (hw₂_zero.add (tendsto_const_nhds (x := c))).sub hw₁_zero)
  have h_liminf : (0 : EReal) ≤
      Filter.liminf (fun x ↦ ((w₂_shift x - w₁ x : ℝ) : EReal))
        (Filter.cocompact (EuclideanSpace ℝ (Fin N))) := by
    rcases Filter.eq_or_neBot (Filter.cocompact (EuclideanSpace ℝ (Fin N))) with hbot | hne
    · simp [hbot, Filter.liminf, Filter.limsInf]
    · exact (EReal.coe_nonneg.mpr hc_nn).trans h_ereal.liminf_eq.symm.le
  refine le_of_singularElliptic_sub_super_liminf (s := 0) (μ := lam) (K := K₁) (w₁ := w₂_shift)
    le_rfl hlam hK₁_pos (hw₂_cd.add contDiff_const) hw₁_cd
    (fun x ↦ add_pos_of_pos_of_nonneg (hw₂_pos x) hc_nn) hw₁_pos
    (fun x ↦ ?_) (fun x ↦ ?_) h_liminf
  · have hΔ_eq : Δ w₂_shift x = Δ w₂ x := by
      rw [(hw₂_cd.contDiffAt (x := x)).laplacian_add (contDiffAt_const (c := c)),
        laplacian_const, Pi.zero_apply, add_zero]
    have hpde₂ := hw₂_pde x; rw [Real.rpow_zero, div_one] at hpde₂
    rw [hΔ_eq, neg_zero, Real.rpow_zero, mul_one]
    have hlam_c : lam * w₂_shift x = lam * w₂ x + E_u := by
      change lam * (w₂ x + E_u / lam) = lam * w₂ x + E_u
      rw [mul_add, mul_div_cancel₀ E_u hlam.ne']
    linarith [hK_diff x]
  · have hpde₁ := hw₁_pde x; rw [Real.rpow_zero, div_one] at hpde₁
    rw [neg_zero, Real.rpow_zero, mul_one]; linarith

private theorem le_one_add_mul_of_singularElliptic_rel_diff {N : ℕ}
    {μ s η : ℝ} {K₁ K₂ w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hs : 0 ≤ s) (hμ : 0 < μ) (hη : 0 ≤ η) (hK₁_pos : ∀ x, 0 < K₁ x)
    (hw₁ : IsSingularEllipticSolution μ s K₁ w₁)
    (hw₂ : IsSingularEllipticSolution μ s K₂ w₂)
    (hK_rel : ∀ x, K₁ x ≤ (1 + η) * K₂ x) :
    ∀ x, w₁ x ≤ (1 + η) * w₂ x := by
  obtain ⟨hw₁_cd, hw₁_pos, hw₁_pde, hw₁_zero⟩ := isSingularEllipticSolution_iff.mp hw₁
  obtain ⟨hw₂_cd, hw₂_pos, hw₂_pde, hw₂_zero⟩ := isSingularEllipticSolution_iff.mp hw₂
  have h1η_pos : 0 < 1 + η := by linarith
  refine le_of_singularElliptic_sub_super_tendsto_zero hs hμ hK₁_pos
    (contDiff_const.mul hw₂_cd) hw₁_cd (fun x ↦ mul_pos h1η_pos (hw₂_pos x)) hw₁_pos
    (fun x ↦ ?_) (fun x ↦ (hw₁_pde x).le) (by simpa using hw₂_zero.const_mul (1 + η)) hw₁_zero
  change _ ≤ -Δ ((1 + η) • w₂) x + μ * ((1 + η) * w₂ x)
  rw [laplacian_smul (1 + η) hw₂_cd.contDiffAt, smul_eq_mul]
  have h_op : -((1 + η) * Δ w₂ x) + μ * ((1 + η) * w₂ x) = ((1 + η) * K₂ x) / (w₂ x) ^ s := by
    calc -((1 + η) * Δ w₂ x) + μ * ((1 + η) * w₂ x) = (1 + η) * (-Δ w₂ x + μ * w₂ x) := by ring
      _ = ((1 + η) * K₂ x) / (w₂ x) ^ s := by rw [hw₂_pde x, mul_div_assoc]
  rw [h_op, Real.mul_rpow h1η_pos.le (hw₂_pos x).le, ← div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_self (hK₁_pos x).le (Real.one_le_rpow (by linarith) hs)).trans (hK_rel x))
    (Real.rpow_nonneg (hw₂_pos x).le _)

/-! ### 5. Compact convex truncated-ball box and Schauder fixed-point theorem -/

private def ballProfileComponentSet {N : ℕ} (R a₀ b₀ d D : ℝ) (M : ℝ≥0) :
    Set C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ℝ) :=
  {w | (∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
      d * psiProfile a₀ b₀ x.1 ≤ w x ∧ w x ≤ D * psiProfile a₀ b₀ x.1) ∧ LipschitzWith M w}

private theorem isClosed_ballProfileComponentSet {N : ℕ} (R a₀ b₀ d D : ℝ) (M : ℝ≥0) :
    IsClosed (ballProfileComponentSet (N := N) R a₀ b₀ d D M) := by
  let cB := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R
  have hcl_b : IsClosed
      {w : C(cB, ℝ) | ∀ x : cB, d * psiProfile a₀ b₀ x.1 ≤ w x ∧
        w x ≤ D * psiProfile a₀ b₀ x.1} := by
    rw [show {w : C(cB, ℝ) | ∀ x : cB, d * psiProfile a₀ b₀ x.1 ≤ w x ∧
        w x ≤ D * psiProfile a₀ b₀ x.1} =
      ⋂ x : cB, ({w : C(cB, ℝ) | d * psiProfile a₀ b₀ x.1 ≤ w x} ∩
        {w : C(cB, ℝ) | w x ≤ D * psiProfile a₀ b₀ x.1}) by ext w; simp]
    exact isClosed_iInter fun x ↦
      (isClosed_le continuous_const (continuous_eval_const x)).inter
        (isClosed_le (continuous_eval_const x) continuous_const)
  have hcl_lip : IsClosed {w : C(cB, ℝ) | LipschitzWith M w} := by
    rw [show {w : C(cB, ℝ) | LipschitzWith M w} =
      ⋂ (x : cB) (y : cB), {w : C(cB, ℝ) | dist (w x) (w y) ≤ (M : ℝ) * dist x y} by
      ext w; simp only [mem_ofPred_eq, mem_iInter, lipschitzWith_iff_dist_le_mul]]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
  exact hcl_b.inter hcl_lip

private theorem isCompact_ballProfileComponentSet {N : ℕ} (R a₀ b₀ d D : ℝ) (M : ℝ≥0) :
    IsCompact (ballProfileComponentSet (N := N) R a₀ b₀ d D M) := by
  let cB := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R
  let S := ballProfileComponentSet (N := N) R a₀ b₀ d D M
  have hclosed : IsClosed S := isClosed_ballProfileComponentSet R a₀ b₀ d D M
  have hequi : Equicontinuous (fun i : S ↦ ⇑(i.1 : C(cB, ℝ))) := fun x₀ ↦ by
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    rw [Filter.Eventually, Metric.mem_nhds_iff]
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    refine ⟨ε / ((M : ℝ) + 1), div_pos hε hM1, fun x hx i ↦ ?_⟩
    rw [Metric.mem_ball] at hx
    calc dist (i.1 x₀) (i.1 x) ≤ (M : ℝ) * dist x₀ x := i.2.2.dist_le_mul x₀ x
      _ = (M : ℝ) * dist x x₀ := by rw [dist_comm]
      _ ≤ ((M : ℝ) + 1) * dist x x₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ((M : ℝ) + 1) * (ε / ((M : ℝ) + 1)) := mul_lt_mul_of_pos_left hx hM1
      _ = ε := mul_div_cancel₀ ε hM1.ne'
  have hcomp_cl := ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (f := (Subtype.val : S → C(cB, ℝ))) hequi
    fun x ↦ ⟨Icc (d * psiProfile a₀ b₀ x.1) (D * psiProfile a₀ b₀ x.1), isCompact_Icc,
      fun i ↦ i.2.1 x⟩
  rwa [Subtype.range_coe, hclosed.closure_eq] at hcomp_cl

private theorem convex_ballProfileComponentSet {N : ℕ} (R a₀ b₀ d D : ℝ) (M : ℝ≥0) :
    Convex ℝ (ballProfileComponentSet (N := N) R a₀ b₀ d D M) := by
  rintro w₁ ⟨hw₁_b, hw₁_lip⟩ w₂ ⟨hw₂_b, hw₂_lip⟩ t₁ t₂ ht₁ ht₂ ht12
  refine ⟨fun x ↦ ?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    obtain ⟨h1lo, h1hi⟩ := hw₁_b x; obtain ⟨h2lo, h2hi⟩ := hw₂_b x
    refine ⟨?_, ?_⟩
    · calc d * psiProfile a₀ b₀ x.1
          = t₁ * (d * psiProfile a₀ b₀ x.1) + t₂ * (d * psiProfile a₀ b₀ x.1) := by
            rw [← add_mul, ht12, one_mul]
        _ ≤ t₁ * w₁ x + t₂ * w₂ x :=
            add_le_add (mul_le_mul_of_nonneg_left h1lo ht₁) (mul_le_mul_of_nonneg_left h2lo ht₂)
    · calc t₁ * w₁ x + t₂ * w₂ x
          ≤ t₁ * (D * psiProfile a₀ b₀ x.1) + t₂ * (D * psiProfile a₀ b₀ x.1) :=
            add_le_add (mul_le_mul_of_nonneg_left h1hi ht₁) (mul_le_mul_of_nonneg_left h2hi ht₂)
        _ = D * psiProfile a₀ b₀ x.1 := by rw [← add_mul, ht12, one_mul]
  · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, Real.dist_eq]
    have hd1 : |w₁ x - w₁ y| ≤ (M : ℝ) * dist x y := by
      simpa [Real.dist_eq] using hw₁_lip.dist_le_mul x y
    have hd2 : |w₂ x - w₂ y| ≤ (M : ℝ) * dist x y := by
      simpa [Real.dist_eq] using hw₂_lip.dist_le_mul x y
    rw [show (t₁ * w₁ x + t₂ * w₂ x) - (t₁ * w₁ y + t₂ * w₂ y) =
      t₁ * (w₁ x - w₁ y) + t₂ * (w₂ x - w₂ y) by ring]
    calc |t₁ * (w₁ x - w₁ y) + t₂ * (w₂ x - w₂ y)|
        ≤ t₁ * |w₁ x - w₁ y| + t₂ * |w₂ x - w₂ y| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂]
      _ ≤ t₁ * ((M : ℝ) * dist x y) + t₂ * ((M : ℝ) * dist x y) :=
          add_le_add (mul_le_mul_of_nonneg_left hd1 ht₁) (mul_le_mul_of_nonneg_left hd2 ht₂)
      _ = (M : ℝ) * dist x y := by rw [← add_mul, ht12, one_mul]

private theorem InProfileBox.le_D₂_of_nonneg {N : ℕ} {ν : ℝ≥0} {a b a_m b_m s d₁ D₁ d₂ D₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (hs : 0 ≤ s) (ha_m : 0 ≤ a_m) (hb_m : 0 ≤ b_m)
    (hD₂ : 0 ≤ D₂) (h : InProfileBox ν a b (a_m / (1 + s)) (b_m / (1 + s)) d₁ D₁ d₂ D₂ u v)
    (x : EuclideanSpace ℝ (Fin N)) : v x ≤ D₂ :=
  (h.bounds_v x).2.trans ((mul_le_mul_of_nonneg_left
    (psiProfile_le_one (div_nonneg ha_m (by linarith)) (div_nonneg hb_m (by linarith)) x)
    hD₂).trans_eq (mul_one D₂))

private theorem IsInvariantBoxConstants.α_pos
    {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ} (hlam : 0 < lam)
    (hbox : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : 0 < α := by
  have htwo : 2 * lam * d₁ = α := by rw [hbox.d₁_eq]; field_simp [hlam.ne']
  exact htwo ▸ mul_pos (by positivity) hbox.d₁_pos

private theorem decoupled_laplacian_abs_bounds {N : ℕ}
    {p q m s a b a_p b_p a_m b_m α β c₁ C₁ c₂ C₂ lam μ d₁ D₁ d₂ D₂ : ℝ}
    {ν : ℝ≥0} {J ρ u v Tu Tv : EuclideanSpace ℝ (Fin N) → ℝ}
    (hq : 0 < q) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha_m : 0 ≤ a_m) (hb_m : 0 ≤ b_m)
    (h_compat_a : a ≤ a_p - (a_m / (1 + s)) * q)
    (h_compat_b : b ≤ b_p - (b_m / (1 + s)) * q)
    (hlam : 0 < lam) (hμ : 0 < μ)
    (hρ_bounds : ∀ x, α * psiProfile a b x ≤ ρ x ∧ ρ x ≤ β * psiProfile a b x)
    (hbox : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂)
    (huv : InProfileBox ν a b (a_m / (1 + s)) (b_m / (1 + s)) d₁ D₁ d₂ D₂ u v)
    (hT_box : InProfileBox ν a b (a_m / (1 + s)) (b_m / (1 + s)) d₁ D₁ d₂ D₂ Tu Tv)
    (hup_conv : ∀ x, c₁ * d₁ ^ p * psiProfile a_p b_p x ≤ kernelConv J (fun z ↦ (u z) ^ p) x ∧
      kernelConv J (fun z ↦ (u z) ^ p) x ≤ C₁ * D₁ ^ p * psiProfile a_p b_p x)
    (hum_conv : ∀ x, c₂ * d₁ ^ m * psiProfile a_m b_m x ≤ kernelConv J (fun z ↦ (u z) ^ m) x ∧
      kernelConv J (fun z ↦ (u z) ^ m) x ≤ C₂ * D₁ ^ m * psiProfile a_m b_m x)
    (hTu_sol : IsSingularEllipticSolution lam 0
      (fun x ↦ kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x) Tu)
    (hTv_sol : IsSingularEllipticSolution μ s (kernelConv J (fun z ↦ (u z) ^ m)) Tv)
    (x : EuclideanSpace ℝ (Fin N)) :
    (|Tu x| ≤ D₁ ∧ |Δ Tu x| ≤ lam * D₁ + (lam / 2) * D₁) ∧
      (|Tv x| ≤ D₂ ∧ |Δ Tv x| ≤ μ * D₂ + C₂ * D₁ ^ m / d₂ ^ s) := by
  set A : ℝ := a_m / (1 + s)
  set B : ℝ := b_m / (1 + s)
  have hα_pos : 0 < α := hbox.α_pos hlam
  obtain ⟨_, hTu_pos, hTu_pde, _⟩ := isSingularEllipticSolution_iff.mp hTu_sol
  obtain ⟨_, hTv_pos, hTv_pde, _⟩ := isSingularEllipticSolution_iff.mp hTv_sol
  have hTu_hi : Tu x ≤ D₁ :=
    (hT_box.bounds_u x).2.trans
      ((mul_le_mul_of_nonneg_left (psiProfile_le_one ha hb x) hbox.D₁_pos.le).trans_eq (mul_one D₁))
  have hTv_hi : Tv x ≤ D₂ := hT_box.le_D₂_of_nonneg hs ha_m hb_m hbox.D₂_pos.le x
  refine ⟨⟨by rwa [abs_of_pos (hTu_pos x)], ?_⟩, ⟨by rwa [abs_of_pos (hTv_pos x)], ?_⟩⟩
  · have hpde := hTu_pde x; rw [Real.rpow_zero, div_one] at hpde
    rw [show Δ Tu x = lam * Tu x - (kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x)
      by linarith]
    have h1 : |lam * Tu x| ≤ lam * D₁ := by
      rw [abs_of_pos (mul_pos hlam (hTu_pos x))]; exact mul_le_mul_of_nonneg_left hTu_hi hlam.le
    have hvq_lo : d₂ ^ q * psiProfile (A * q) (B * q) x ≤ (v x) ^ q := by
      calc d₂ ^ q * psiProfile (A * q) (B * q) x = (d₂ * psiProfile A B x) ^ q := by
            rw [Real.mul_rpow hbox.d₂_pos.le (psiProfile_pos A B x).le, psiProfile_rpow]
        _ ≤ (v x) ^ q := Real.rpow_le_rpow (mul_nonneg hbox.d₂_pos.le (psiProfile_pos A B x).le)
            (huv.bounds_v x).1 hq.le
    have hKu_pos : 0 < kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x :=
      add_pos (div_pos (lt_of_lt_of_le (mul_pos (mul_pos hbox.c₁_pos
        (Real.rpow_pos_of_pos hbox.d₁_pos p)) (psiProfile_pos a_p b_p x)) (hup_conv x).1)
        (Real.rpow_pos_of_pos (huv.pos_v hbox.d₂_pos x) q))
        (lt_of_lt_of_le (mul_pos hα_pos (psiProfile_pos a b x)) (hρ_bounds x).1)
    have hq_hi : kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q ≤
        (C₁ * D₁ ^ p / d₂ ^ q) * psiProfile a b x := by
      calc kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q
          ≤ (C₁ * D₁ ^ p * psiProfile a_p b_p x) / (d₂ ^ q * psiProfile (A * q) (B * q) x) :=
            div_le_div₀
              (mul_nonneg (mul_nonneg hbox.C₁_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _))
                (psiProfile_pos a_p b_p x).le)
              (hup_conv x).2
              (mul_pos (Real.rpow_pos_of_pos hbox.d₂_pos q) (psiProfile_pos (A * q) (B * q) x))
              hvq_lo
        _ = (C₁ * D₁ ^ p / d₂ ^ q) * psiProfile (a_p - A * q) (b_p - B * q) x := by
            rw [← div_mul_div_comm, psiProfile_div]
        _ ≤ (C₁ * D₁ ^ p / d₂ ^ q) * psiProfile a b x :=
            mul_le_mul_of_nonneg_left (psiProfile_anti h_compat_a h_compat_b x)
              (div_nonneg (mul_nonneg hbox.C₁_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _))
                (Real.rpow_nonneg hbox.d₂_pos.le _))
    have h2 : |kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x| ≤ (lam / 2) * D₁ := by
      rw [abs_of_pos hKu_pos]
      calc kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x
          ≤ (C₁ * D₁ ^ p / d₂ ^ q + β) * psiProfile a b x := by linarith [hq_hi, (hρ_bounds x).2]
        _ ≤ (lam / 2) * D₁ :=
            (mul_le_mul hbox.upper_u_reaction_add_le (psiProfile_le_one ha hb x)
              (psiProfile_pos a b x).le (mul_nonneg (half_pos hlam).le hbox.D₁_pos.le)).trans_eq
              (mul_one _)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  · have hs1_ne : 1 + s ≠ 0 := by linarith
    rw [show Δ Tv x = μ * Tv x - kernelConv J (fun z ↦ (u z) ^ m) x / (Tv x) ^ s
      by linarith [hTv_pde x]]
    have h1 : |μ * Tv x| ≤ μ * D₂ := by
      rw [abs_of_pos (mul_pos hμ (hTv_pos x))]; exact mul_le_mul_of_nonneg_left hTv_hi hμ.le
    have hTvs_lo : d₂ ^ s * psiProfile (A * s) (B * s) x ≤ (Tv x) ^ s := by
      calc d₂ ^ s * psiProfile (A * s) (B * s) x = (d₂ * psiProfile A B x) ^ s := by
            rw [Real.mul_rpow hbox.d₂_pos.le (psiProfile_pos A B x).le, psiProfile_rpow]
        _ ≤ (Tv x) ^ s := Real.rpow_le_rpow (mul_nonneg hbox.d₂_pos.le (psiProfile_pos A B x).le)
            (hT_box.bounds_v x).1 hs
    have hKv_pos : 0 < kernelConv J (fun z ↦ (u z) ^ m) x / (Tv x) ^ s :=
      div_pos (lt_of_lt_of_le (mul_pos (mul_pos hbox.c₂_pos (Real.rpow_pos_of_pos hbox.d₁_pos m))
        (psiProfile_pos a_m b_m x)) (hum_conv x).1) (Real.rpow_pos_of_pos (hTv_pos x) s)
    have hexp_a : a_m - A * s = A := by dsimp only [A]; field_simp [hs1_ne]; ring
    have hexp_b : b_m - B * s = B := by dsimp only [B]; field_simp [hs1_ne]; ring
    have hψ_le_one : psiProfile A B x ≤ 1 :=
      psiProfile_le_one (div_nonneg ha_m (by linarith)) (div_nonneg hb_m (by linarith)) x
    have h2 : |kernelConv J (fun z ↦ (u z) ^ m) x / (Tv x) ^ s| ≤ C₂ * D₁ ^ m / d₂ ^ s := by
      rw [abs_of_pos hKv_pos]
      calc kernelConv J (fun z ↦ (u z) ^ m) x / (Tv x) ^ s
          ≤ (C₂ * D₁ ^ m * psiProfile a_m b_m x) / (d₂ ^ s * psiProfile (A * s) (B * s) x) :=
            div_le_div₀
              (mul_nonneg (mul_nonneg hbox.C₂_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _))
                (psiProfile_pos a_m b_m x).le)
              (hum_conv x).2
              (mul_pos (Real.rpow_pos_of_pos hbox.d₂_pos s) (psiProfile_pos (A * s) (B * s) x))
              hTvs_lo
        _ = (C₂ * D₁ ^ m / d₂ ^ s) * psiProfile A B x := by
            rw [← div_mul_div_comm, psiProfile_div, hexp_a, hexp_b]
        _ ≤ C₂ * D₁ ^ m / d₂ ^ s :=
            (mul_le_mul_of_nonneg_left hψ_le_one
              (div_nonneg (mul_nonneg hbox.C₂_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _))
                (Real.rpow_nonneg hbox.d₂_pos.le _))).trans_eq (mul_one _)
    exact (abs_sub _ _).trans (add_le_add h1 h2)

private theorem exists_decoupled_sup_stability_const {N : ℕ}
    {θ p q m s a b a_p b_p a_m b_m α β c₁ C₁ c₂ C₂ lam μ d₁ D₁ d₂ D₂ m_ab m_AB : ℝ}
    {ν : ℝ≥0} {J ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsAdmissibleKernel θ J)
    (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha_m : 0 ≤ a_m) (hb_m : 0 ≤ b_m)
    (h_compat_a : a ≤ a_p - (a_m / (1 + s)) * q)
    (h_compat_b : b ≤ b_p - (b_m / (1 + s)) * q)
    (hlam : 0 < lam) (hμ : 0 < μ) (hm_ab : 0 < m_ab) (hm_AB : 0 < m_AB)
    (hρ_bounds : ∀ x, α * psiProfile a b x ≤ ρ x ∧ ρ x ≤ β * psiProfile a b x)
    (hbox : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂)
    (hconv_p_int : ∀ x, Integrable (fun z ↦ J (x - z) * psiProfile (a * p) (b * p) z) volume)
    (hconv_p_hi : ∀ x, kernelConv J (psiProfile (a * p) (b * p)) x ≤ C₁ * psiProfile a_p b_p x)
    (hconv_m_int : ∀ x, Integrable (fun z ↦ J (x - z) * psiProfile (a * m) (b * m) z) volume)
    (hconv_m_hi : ∀ x, kernelConv J (psiProfile (a * m) (b * m)) x ≤ C₂ * psiProfile a_m b_m x) :
    ∃ K_T : ℝ≥0, ∀ {δ : ℝ} {u₁ v₁ u₂ v₂ Tu₁ Tv₁ Tu₂ Tv₂ : EuclideanSpace ℝ (Fin N) → ℝ},
      0 ≤ δ →
      InProfileBox ν a b (a_m / (1 + s)) (b_m / (1 + s)) d₁ D₁ d₂ D₂ u₁ v₁ →
      InProfileBox ν a b (a_m / (1 + s)) (b_m / (1 + s)) d₁ D₁ d₂ D₂ u₂ v₂ →
      InProfileBox ν a b (a_m / (1 + s)) (b_m / (1 + s)) d₁ D₁ d₂ D₂ Tu₁ Tv₁ →
      InProfileBox ν a b (a_m / (1 + s)) (b_m / (1 + s)) d₁ D₁ d₂ D₂ Tu₂ Tv₂ →
      (∀ x, Integrable (fun z ↦ J (x - z) * (u₁ z) ^ p) volume ∧
        c₁ * d₁ ^ p * psiProfile a_p b_p x ≤ kernelConv J (fun z ↦ (u₁ z) ^ p) x ∧
        kernelConv J (fun z ↦ (u₁ z) ^ p) x ≤ C₁ * D₁ ^ p * psiProfile a_p b_p x) →
      (∀ x, Integrable (fun z ↦ J (x - z) * (u₂ z) ^ p) volume ∧
        c₁ * d₁ ^ p * psiProfile a_p b_p x ≤ kernelConv J (fun z ↦ (u₂ z) ^ p) x ∧
        kernelConv J (fun z ↦ (u₂ z) ^ p) x ≤ C₁ * D₁ ^ p * psiProfile a_p b_p x) →
      (∀ x, Integrable (fun z ↦ J (x - z) * (u₁ z) ^ m) volume ∧
        c₂ * d₁ ^ m * psiProfile a_m b_m x ≤ kernelConv J (fun z ↦ (u₁ z) ^ m) x ∧
        kernelConv J (fun z ↦ (u₁ z) ^ m) x ≤ C₂ * D₁ ^ m * psiProfile a_m b_m x) →
      (∀ x, Integrable (fun z ↦ J (x - z) * (u₂ z) ^ m) volume ∧
        c₂ * d₁ ^ m * psiProfile a_m b_m x ≤ kernelConv J (fun z ↦ (u₂ z) ^ m) x ∧
        kernelConv J (fun z ↦ (u₂ z) ^ m) x ≤ C₂ * D₁ ^ m * psiProfile a_m b_m x) →
      IsSingularEllipticSolution lam 0
        (fun x ↦ kernelConv J (fun z ↦ (u₁ z) ^ p) x / (v₁ x) ^ q + ρ x) Tu₁ →
      IsSingularEllipticSolution μ s (kernelConv J (fun z ↦ (u₁ z) ^ m)) Tv₁ →
      IsSingularEllipticSolution lam 0
        (fun x ↦ kernelConv J (fun z ↦ (u₂ z) ^ p) x / (v₂ x) ^ q + ρ x) Tu₂ →
      IsSingularEllipticSolution μ s (kernelConv J (fun z ↦ (u₂ z) ^ m)) Tv₂ →
      (∀ z, |u₁ z - u₂ z| ≤ (δ / m_ab) * psiProfile a b z) →
      (∀ z, |v₁ z - v₂ z| ≤ (δ / m_AB) * psiProfile (a_m / (1 + s)) (b_m / (1 + s)) z) →
      ∀ x, |Tu₁ x - Tu₂ x| ≤ (K_T : ℝ) * δ ∧ |Tv₁ x - Tv₂ x| ≤ (K_T : ℝ) * δ := by
  set A : ℝ := a_m / (1 + s)
  set B : ℝ := b_m / (1 + s)
  have hα_pos : 0 < α := hbox.α_pos hlam
  have hmax_p : 0 < max (d₁ ^ (p - 1)) (D₁ ^ (p - 1)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hbox.d₁_pos _) (le_max_left _ _)
  have hmax_m : 0 < max (d₁ ^ (m - 1)) (D₁ ^ (m - 1)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hbox.d₁_pos _) (le_max_left _ _)
  have hd₂_q : 0 < d₂ ^ q := Real.rpow_pos_of_pos hbox.d₂_pos q
  have hd₂_nq : 0 < d₂ ^ (-q - 1) := Real.rpow_pos_of_pos hbox.d₂_pos (-q - 1)
  have hD₁_p : 0 < D₁ ^ p := Real.rpow_pos_of_pos hbox.D₁_pos p
  have hd₁_m : 0 < d₁ ^ m := Real.rpow_pos_of_pos hbox.d₁_pos m
  set L_p : ℝ := C₁ * (p * max (d₁ ^ (p - 1)) (D₁ ^ (p - 1))) / (m_ab * d₂ ^ q)
  set L_q : ℝ := C₁ * D₁ ^ p * (q * d₂ ^ (-q - 1)) / m_AB
  set L_u : ℝ := L_p + L_q
  set L_v : ℝ := C₂ * (m * max (d₁ ^ (m - 1)) (D₁ ^ (m - 1))) / m_ab
  set K_real : ℝ := max (L_u / lam) (L_v * D₂ / (c₂ * d₁ ^ m))
  have hLp_pos : 0 < L_p := div_pos (mul_pos hbox.C₁_pos (mul_pos hp hmax_p)) (mul_pos hm_ab hd₂_q)
  have hLq_pos : 0 < L_q :=
    div_pos (mul_pos (mul_pos hbox.C₁_pos hD₁_p) (mul_pos hq hd₂_nq)) hm_AB
  have hLu_pos : 0 < L_u := add_pos hLp_pos hLq_pos
  have hLv_pos : 0 < L_v := div_pos (mul_pos hbox.C₂_pos (mul_pos hm hmax_m)) hm_ab
  have hK_nn : 0 ≤ K_real := le_trans (div_nonneg hLu_pos.le hlam.le) (le_max_left _ _)
  refine ⟨K_real.toNNReal, fun {δ u₁ v₁ u₂ v₂ Tu₁ Tv₁ Tu₂ Tv₂} hδ huv₁ huv₂ hT₁ hT₂
    hu₁_p hu₂_p hu₁_m hu₂_m hTu₁ hTv₁ hTu₂ hTv₂ hu_diff hv_diff x ↦ ?_⟩
  rw [Real.coe_toNNReal K_real hK_nn]
  constructor
  · have hKu_pos₁ : ∀ y, 0 < kernelConv J (fun z ↦ (u₁ z) ^ p) y / (v₁ y) ^ q + ρ y := fun y ↦
      add_pos (div_pos (lt_of_lt_of_le (mul_pos (mul_pos hbox.c₁_pos
        (Real.rpow_pos_of_pos hbox.d₁_pos p)) (psiProfile_pos a_p b_p y)) (hu₁_p y).2.1)
        (Real.rpow_pos_of_pos (huv₁.pos_v hbox.d₂_pos y) q))
        (lt_of_lt_of_le (mul_pos hα_pos (psiProfile_pos a b y)) (hρ_bounds y).1)
    have hKu_pos₂ : ∀ y, 0 < kernelConv J (fun z ↦ (u₂ z) ^ p) y / (v₂ y) ^ q + ρ y := fun y ↦
      add_pos (div_pos (lt_of_lt_of_le (mul_pos (mul_pos hbox.c₁_pos
        (Real.rpow_pos_of_pos hbox.d₁_pos p)) (psiProfile_pos a_p b_p y)) (hu₂_p y).2.1)
        (Real.rpow_pos_of_pos (huv₂.pos_v hbox.d₂_pos y) q))
        (lt_of_lt_of_le (mul_pos hα_pos (psiProfile_pos a b y)) (hρ_bounds y).1)
    have hKu_abs : ∀ y,
        |(kernelConv J (fun z ↦ (u₁ z) ^ p) y / (v₁ y) ^ q + ρ y) -
          (kernelConv J (fun z ↦ (u₂ z) ^ p) y / (v₂ y) ^ q + ρ y)| ≤ L_u * δ := fun y ↦ by
      have hsplit :
          (kernelConv J (fun z ↦ (u₁ z) ^ p) y / (v₁ y) ^ q + ρ y) -
            (kernelConv J (fun z ↦ (u₂ z) ^ p) y / (v₂ y) ^ q + ρ y) =
            (kernelConv J (fun z ↦ (u₁ z) ^ p) y - kernelConv J (fun z ↦ (u₂ z) ^ p) y) /
              (v₁ y) ^ q +
            kernelConv J (fun z ↦ (u₂ z) ^ p) y * ((v₁ y) ^ (-q) - (v₂ y) ^ (-q)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          ← Real.rpow_neg (huv₁.pos_v hbox.d₂_pos y).le q,
          ← Real.rpow_neg (huv₂.pos_v hbox.d₂_pos y).le q]; ring
      have hI_diff := abs_kernelConv_rpow_sub_le hJ hp hbox.d₁_pos
        (div_nonneg hδ hm_ab.le) hconv_p_int hconv_p_hi (fun w ↦ (hu₁_p w).1)
        (fun w ↦ (hu₂_p w).1) huv₁.bounds_u huv₂.bounds_u hu_diff y
      have hv₁_q_lo : d₂ ^ q * psiProfile (A * q) (B * q) y ≤ (v₁ y) ^ q := by
        calc d₂ ^ q * psiProfile (A * q) (B * q) y = (d₂ * psiProfile A B y) ^ q := by
              rw [Real.mul_rpow hbox.d₂_pos.le (psiProfile_pos A B y).le, psiProfile_rpow]
          _ ≤ (v₁ y) ^ q := Real.rpow_le_rpow (mul_nonneg hbox.d₂_pos.le (psiProfile_pos A B y).le)
              (huv₁.bounds_v y).1 hq.le
      have hterm1 :
          |(kernelConv J (fun z ↦ (u₁ z) ^ p) y - kernelConv J (fun z ↦ (u₂ z) ^ p) y) /
            (v₁ y) ^ q| ≤ L_p * δ := by
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos (huv₁.pos_v hbox.d₂_pos y) q)]
        calc |kernelConv J (fun z ↦ (u₁ z) ^ p) y - kernelConv J (fun z ↦ (u₂ z) ^ p) y| /
              (v₁ y) ^ q
            ≤ (C₁ * (p * max (d₁ ^ (p - 1)) (D₁ ^ (p - 1))) * (δ / m_ab) *
                psiProfile a_p b_p y) / (d₂ ^ q * psiProfile (A * q) (B * q) y) :=
              div_le_div₀
                (mul_nonneg (mul_nonneg (mul_nonneg hbox.C₁_pos.le (mul_nonneg hp.le hmax_p.le))
                  (div_nonneg hδ hm_ab.le)) (psiProfile_pos a_p b_p y).le)
                hI_diff (mul_pos hd₂_q (psiProfile_pos (A * q) (B * q) y)) hv₁_q_lo
          _ = (L_p * δ) * psiProfile (a_p - A * q) (b_p - B * q) y := by
              rw [← psiProfile_div]; dsimp only [L_p]
              field_simp [hm_ab.ne', hd₂_q.ne', (psiProfile_pos (A * q) (B * q) y).ne']
          _ ≤ L_p * δ :=
              (mul_le_mul_of_nonneg_left
                ((psiProfile_anti h_compat_a h_compat_b y).trans (psiProfile_le_one ha hb y))
                (mul_nonneg hLp_pos.le hδ)).trans_eq (mul_one _)
      have hterm2 :
          |kernelConv J (fun z ↦ (u₂ z) ^ p) y * ((v₁ y) ^ (-q) - (v₂ y) ^ (-q))| ≤
            L_q * δ := by
        have hI₂_nn : 0 ≤ kernelConv J (fun z ↦ (u₂ z) ^ p) y :=
          (lt_of_lt_of_le (mul_pos (mul_pos hbox.c₁_pos (Real.rpow_pos_of_pos hbox.d₁_pos p))
            (psiProfile_pos a_p b_p y)) (hu₂_p y).2.1).le
        have hv_sub := abs_rpow_neg_sub_le_of_profile_bounds hq hbox.d₂_pos
          huv₁.bounds_v huv₂.bounds_v hv_diff y
        rw [abs_mul, abs_of_nonneg hI₂_nn]
        calc kernelConv J (fun z ↦ (u₂ z) ^ p) y * |(v₁ y) ^ (-q) - (v₂ y) ^ (-q)|
            ≤ (C₁ * D₁ ^ p * psiProfile a_p b_p y) *
                ((q * d₂ ^ (-q - 1) * (δ / m_AB)) / psiProfile (A * q) (B * q) y) :=
              mul_le_mul (hu₂_p y).2.2 hv_sub (abs_nonneg _)
                (mul_nonneg (mul_nonneg hbox.C₁_pos.le hD₁_p.le) (psiProfile_pos a_p b_p y).le)
          _ = (L_q * δ) * psiProfile (a_p - A * q) (b_p - B * q) y := by
              rw [← psiProfile_div]; dsimp only [L_q]
              field_simp [hm_AB.ne', (psiProfile_pos (A * q) (B * q) y).ne']
          _ ≤ L_q * δ :=
              (mul_le_mul_of_nonneg_left
                ((psiProfile_anti h_compat_a h_compat_b y).trans (psiProfile_le_one ha hb y))
                (mul_nonneg hLq_pos.le hδ)).trans_eq (mul_one _)
      rw [hsplit]
      exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq
        (by dsimp only [L_u]; ring)
    have h12 := le_add_div_of_singularElliptic_zero_diff hlam (mul_nonneg hLu_pos.le hδ)
      hKu_pos₁ hTu₁ hTu₂ (fun y ↦ (le_abs_self _).trans (hKu_abs y)) x
    have h21 := le_add_div_of_singularElliptic_zero_diff hlam (mul_nonneg hLu_pos.le hδ)
      hKu_pos₂ hTu₂ hTu₁ (fun y ↦ (le_abs_self _).trans (by rw [abs_sub_comm]; exact hKu_abs y)) x
    have habs_le : |Tu₁ x - Tu₂ x| ≤ (L_u / lam) * δ := by
      rw [div_mul_eq_mul_div, abs_le]; exact ⟨by linarith, by linarith⟩
    exact habs_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
  · set η : ℝ := L_v * δ / (c₂ * d₁ ^ m)
    have hη_nn : 0 ≤ η := div_nonneg (mul_nonneg hLv_pos.le hδ) (mul_pos hbox.c₂_pos hd₁_m).le
    have hKv_pos₁ : ∀ y, 0 < kernelConv J (fun z ↦ (u₁ z) ^ m) y := fun y ↦
      lt_of_lt_of_le (mul_pos (mul_pos hbox.c₂_pos hd₁_m) (psiProfile_pos a_m b_m y)) (hu₁_m y).2.1
    have hKv_pos₂ : ∀ y, 0 < kernelConv J (fun z ↦ (u₂ z) ^ m) y := fun y ↦
      lt_of_lt_of_le (mul_pos (mul_pos hbox.c₂_pos hd₁_m) (psiProfile_pos a_m b_m y)) (hu₂_m y).2.1
    have hKv_abs : ∀ y,
        |kernelConv J (fun z ↦ (u₁ z) ^ m) y - kernelConv J (fun z ↦ (u₂ z) ^ m) y| ≤
          η * (c₂ * d₁ ^ m * psiProfile a_m b_m y) := fun y ↦ by
      refine (abs_kernelConv_rpow_sub_le hJ hm hbox.d₁_pos
        (div_nonneg hδ hm_ab.le) hconv_m_int hconv_m_hi (fun w ↦ (hu₁_m w).1)
        (fun w ↦ (hu₂_m w).1) huv₁.bounds_u huv₂.bounds_u hu_diff y).trans_eq ?_
      dsimp only [η, L_v]; field_simp [hm_ab.ne', hbox.c₂_pos.ne', hd₁_m.ne']
    have hrel12 : ∀ y, kernelConv J (fun z ↦ (u₁ z) ^ m) y ≤
        (1 + η) * kernelConv J (fun z ↦ (u₂ z) ^ m) y := fun y ↦ by
      have h1 := ((le_abs_self _).trans (hKv_abs y)).trans
        (mul_le_mul_of_nonneg_left (hu₂_m y).2.1 hη_nn)
      linarith
    have hrel21 : ∀ y, kernelConv J (fun z ↦ (u₂ z) ^ m) y ≤
        (1 + η) * kernelConv J (fun z ↦ (u₁ z) ^ m) y := fun y ↦ by
      have h1 := ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hKv_abs y)).trans
        (mul_le_mul_of_nonneg_left (hu₁_m y).2.1 hη_nn)
      linarith
    have hTv12 := le_one_add_mul_of_singularElliptic_rel_diff hs hμ hη_nn hKv_pos₁
      hTv₁ hTv₂ hrel12 x
    have hTv21 := le_one_add_mul_of_singularElliptic_rel_diff hs hμ hη_nn hKv_pos₂
      hTv₂ hTv₁ hrel21 x
    have hTv₁_hi : Tv₁ x ≤ D₂ := hT₁.le_D₂_of_nonneg hs ha_m hb_m hbox.D₂_pos.le x
    have hTv₂_hi : Tv₂ x ≤ D₂ := hT₂.le_D₂_of_nonneg hs ha_m hb_m hbox.D₂_pos.le x
    have hsub12 : Tv₁ x - Tv₂ x ≤ η * D₂ :=
      (sub_le_sub_right hTv12 _).trans
        ((by ring : (1 + η) * Tv₂ x - Tv₂ x = η * Tv₂ x).trans_le
          (mul_le_mul_of_nonneg_left hTv₂_hi hη_nn))
    have hsub21 : Tv₂ x - Tv₁ x ≤ η * D₂ :=
      (sub_le_sub_right hTv21 _).trans
        ((by ring : (1 + η) * Tv₁ x - Tv₁ x = η * Tv₁ x).trans_le
          (mul_le_mul_of_nonneg_left hTv₁_hi hη_nn))
    have habs_le : |Tv₁ x - Tv₂ x| ≤ (L_v * D₂ / (c₂ * d₁ ^ m)) * δ := by
      rw [show (L_v * D₂ / (c₂ * d₁ ^ m)) * δ = η * D₂ by dsimp only [η]; ring, abs_le]
      exact ⟨by linarith, hsub12⟩
    exact habs_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)

/-- Truncated-ball Schauder fixed-point theorem (`\eqref{eqsetn}`–`\eqref{eqwnn}`): for every ball
radius $R > 0$, there exist $U_R, V_R \in C^2(\mathbb{R}^N)$ and profile-preserving extensions
$\widetilde{u}, \widetilde{v}$ agreeing with $(U_R, V_R)$ on $\overline{B_R(0)}$, both trapped in
`InProfileBox`, solving the decoupled non-local Gierer-Meinhardt system on $\mathbb{R}^N$ (and in
particular the coupled inhibitor denominator on $\overline{B_R(0)}$). -/
theorem exists_ball_fixedPoint_decoupled {N : ℕ}
    {θ p q m s a b a_p b_p a_m b_m r α β c₁ C₁ c₂ C₂ lam μ d₁ D₁ d₂ D₂ R : ℝ}
    {ν : ℝ≥0} {J ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hR : 0 < R) (hJ : IsAdmissibleKernel θ J)
    (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (ha_m : 0 ≤ a_m) (hb_m : 0 ≤ b_m) (hab_m : 0 < a_m + b_m)
    (h_compat_a : a ≤ a_p - (a_m / (1 + s)) * q)
    (h_compat_b : b ≤ b_p - (b_m / (1 + s)) * q)
    (hr1 : 1 < r) (hr_low : θ - 1 < (N : ℝ) / r) (hr_high : (N : ℝ) / r < θ)
    (hLp_p : MeasureTheory.MemLp (psiProfile (N := N) (a * p) (b * p))
      (ENNReal.ofReal r) MeasureTheory.volume)
    (hLp_m : MeasureTheory.MemLp (psiProfile (N := N) (a * m) (b * m))
      (ENNReal.ofReal r) MeasureTheory.volume)
    (hν0 : 0 < ν) (hν_le_r : (ν : ℝ) ≤ θ - (N : ℝ) / r) (hν1 : ν < 1)
    (hρ_hol : IsLocHolder ν ρ)
    (hρ_bounds : ∀ x, α * psiProfile a b x ≤ ρ x ∧ ρ x ≤ β * psiProfile a b x)
    (hconv_p_int : ∀ x,
      MeasureTheory.Integrable (fun z ↦ J (x - z) * psiProfile (a * p) (b * p) z)
        MeasureTheory.volume)
    (hconv_p_bounds : ∀ x,
      c₁ * psiProfile a_p b_p x ≤ kernelConv J (psiProfile (a * p) (b * p)) x ∧
        kernelConv J (psiProfile (a * p) (b * p)) x ≤ C₁ * psiProfile a_p b_p x)
    (hconv_m_int : ∀ x,
      MeasureTheory.Integrable (fun z ↦ J (x - z) * psiProfile (a * m) (b * m) z)
        MeasureTheory.volume)
    (hconv_m_bounds : ∀ x,
      c₂ * psiProfile a_m b_m x ≤ kernelConv J (psiProfile (a * m) (b * m)) x ∧
        kernelConv J (psiProfile (a * m) (b * m)) x ≤ C₂ * psiProfile a_m b_m x)
    (hlam_bar : max (2 * a + 2 * (a + b) ^ 2) ((N : ℝ) * (a + b)) < lam)
    (hμ_bar : max (2 * a_m / (1 + s) + 2 * ((a_m + b_m) / (1 + s)) ^ 2)
      ((N : ℝ) * ((a_m + b_m) / (1 + s))) < μ)
    (hbox : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) :
    ∃ U_R V_R u_tilde v_tilde : EuclideanSpace ℝ (Fin N) → ℝ,
      (ContDiff ℝ 2 U_R ∧ ContDiff ℝ 2 V_R) ∧
      (InProfileBox ν a b (a_m / (1 + s)) (b_m / (1 + s)) d₁ D₁ d₂ D₂ U_R V_R ∧
        InProfileBox ν a b (a_m / (1 + s)) (b_m / (1 + s)) d₁ D₁ d₂ D₂ u_tilde v_tilde) ∧
      (∀ x ∈ Metric.closedBall 0 R, u_tilde x = U_R x ∧ v_tilde x = V_R x) ∧
      (∀ x,
        MeasureTheory.Integrable (fun z ↦ J (x - z) * (u_tilde z) ^ p) MeasureTheory.volume ∧
          MeasureTheory.Integrable (fun z ↦ J (x - z) * (u_tilde z) ^ m) MeasureTheory.volume) ∧
      (∀ x, |U_R x| ≤ D₁ ∧ |Δ U_R x| ≤ lam * D₁ + (lam / 2) * D₁ ∧
        |V_R x| ≤ D₂ ∧ |Δ V_R x| ≤ μ * D₂ + C₂ * D₁ ^ m / d₂ ^ s) ∧
      (∀ x, -Δ U_R x + lam * U_R x =
        kernelConv J (fun z ↦ (u_tilde z) ^ p) x / (v_tilde x) ^ q + ρ x) ∧
      (∀ x ∈ Metric.closedBall 0 R, -Δ U_R x + lam * U_R x =
        kernelConv J (fun z ↦ (u_tilde z) ^ p) x / (V_R x) ^ q + ρ x) ∧
      (∀ x, -Δ V_R x + μ * V_R x =
        kernelConv J (fun z ↦ (u_tilde z) ^ m) x / (V_R x) ^ s) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, N = d + 1 := ⟨N - 1, by have := hJ.one_le_dim; omega⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam_bar
  have hμ_pos : 0 < μ := lt_of_le_of_lt (by positivity) hμ_bar
  set A : ℝ := a_m / (1 + s)
  set B : ℝ := b_m / (1 + s)
  let cB := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R
  have hcB_comp : IsCompact cB := isCompact_closedBall 0 R
  have hcB_ne : cB.Nonempty := ⟨0, mem_closedBall_self hR.le⟩
  obtain ⟨z_ab, _, hz_ab⟩ :=
    hcB_comp.exists_isMinOn hcB_ne (contDiff_psiProfile a b).continuous.continuousOn
  set m_ab : ℝ := psiProfile a b z_ab
  have hm_ab_pos : 0 < m_ab := psiProfile_pos a b z_ab
  have hm_ab_le : ∀ z ∈ cB, m_ab ≤ psiProfile a b z := fun z hz ↦ isMinOn_iff.mp hz_ab z hz
  obtain ⟨z_AB, _, hz_AB⟩ :=
    hcB_comp.exists_isMinOn hcB_ne (contDiff_psiProfile A B).continuous.continuousOn
  set m_AB : ℝ := psiProfile A B z_AB
  have hm_AB_pos : 0 < m_AB := psiProfile_pos A B z_AB
  have hm_AB_le : ∀ z ∈ cB, m_AB ≤ psiProfile A B z := fun z hz ↦ isMinOn_iff.mp hz_AB z hz
  obtain ⟨K_init_u, hK_init_u⟩ := exists_lipschitzOnWith_closedBall_of_contDiff_one
    (contDiff_const.mul ((contDiff_psiProfile (N := d + 1) a b).of_le (by simp)) :
      ContDiff ℝ 1 fun x ↦ d₁ * psiProfile a b x) hR
  obtain ⟨K_init_v, hK_init_v⟩ := exists_lipschitzOnWith_closedBall_of_contDiff_one
    (contDiff_const.mul ((contDiff_psiProfile (N := d + 1) A B).of_le (by simp)) :
      ContDiff ℝ 1 fun x ↦ d₂ * psiProfile A B x) hR
  obtain ⟨C_grad, hC_grad_pos, hC_grad⟩ := TauCeti.PDE.exists_norm_fderiv_le_closedBall_sub_one d
  set M_Fu : ℝ := lam * D₁ + (lam / 2) * D₁
  set M_Fv : ℝ := μ * D₂ + C₂ * D₁ ^ m / d₂ ^ s
  have hMFu_nn : 0 ≤ M_Fu := add_nonneg (mul_nonneg hlam_pos.le hbox.D₁_pos.le)
    (mul_nonneg (half_pos hlam_pos).le hbox.D₁_pos.le)
  have hMFv_nn : 0 ≤ M_Fv := add_nonneg (mul_nonneg hμ_pos.le hbox.D₂_pos.le)
    (div_nonneg (mul_nonneg hbox.C₂_pos.le (Real.rpow_nonneg hbox.D₁_pos.le _))
      (Real.rpow_nonneg hbox.d₂_pos.le _))
  set M_grad_u : ℝ≥0 := (C_grad * (D₁ + M_Fu)).toNNReal
  set M_grad_v : ℝ≥0 := (C_grad * (D₂ + M_Fv)).toNNReal
  set M_R : ℝ≥0 := max (max K_init_u K_init_v) (max M_grad_u M_grad_v)
  let C_R : Set (C(cB, ℝ) × C(cB, ℝ)) :=
    ballProfileComponentSet R a b d₁ D₁ M_R ×ˢ ballProfileComponentSet R A B d₂ D₂ M_R
  have hCR_comp : IsCompact C_R :=
    (isCompact_ballProfileComponentSet R a b d₁ D₁ M_R).prod
      (isCompact_ballProfileComponentSet R A B d₂ D₂ M_R)
  have hCR_conv : Convex ℝ C_R :=
    (convex_ballProfileComponentSet R a b d₁ D₁ M_R).prod
      (convex_ballProfileComponentSet R A B d₂ D₂ M_R)
  have hCR_ne : C_R.Nonempty := by
    let w₀_u : C(cB, ℝ) := ⟨fun x ↦ d₁ * psiProfile a b x.1,
      continuous_const.mul ((contDiff_psiProfile a b).continuous.comp continuous_subtype_val)⟩
    let w₀_v : C(cB, ℝ) := ⟨fun x ↦ d₂ * psiProfile A B x.1,
      continuous_const.mul ((contDiff_psiProfile A B).continuous.comp continuous_subtype_val)⟩
    refine ⟨(w₀_u, w₀_v),
      ⟨fun x ↦ ⟨le_rfl, mul_le_mul_of_nonneg_right hbox.d₁_lt_D₁.le (psiProfile_pos a b x.1).le⟩,
        (LipschitzWith.of_dist_le_mul fun x y ↦
          hK_init_u.dist_le_mul x.1 x.2 y.1 y.2).weaken
          ((le_max_left _ _).trans (le_max_left _ _))⟩,
      ⟨fun x ↦ ⟨le_rfl, mul_le_mul_of_nonneg_right hbox.d₂_lt_D₂.le (psiProfile_pos A B x.1).le⟩,
        (LipschitzWith.of_dist_le_mul fun x y ↦
          hK_init_v.dist_le_mul x.1 x.2 y.1 y.2).weaken
          ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  let u_ext : C_R → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun q ↦ extProfile hR a b q.1.1
  let v_ext : C_R → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun q ↦ extProfile hR A B q.1.2
  have huv_ext : ∀ q_pair : C_R,
      InProfileBox ν a b A B d₁ D₁ d₂ D₂ (u_ext q_pair) (v_ext q_pair) := fun q_pair ↦
    inProfileBox_iff.mpr ⟨isLocHolder_extProfile hR a b hν1.le q_pair.2.1.2,
      isLocHolder_extProfile hR A B hν1.le q_pair.2.2.2,
      extProfile_bounds hR q_pair.2.1.1, extProfile_bounds hR q_pair.2.2.1⟩
  have hdec := fun q_pair : C_R ↦
    existsUnique_decoupled_and_inProfileBox hJ hp hq hm hs ha hb hab ha_m hb_m hab_m
      h_compat_a h_compat_b hr1 hr_low hr_high hLp_p hLp_m hν0 hν_le_r hν1 hρ_hol hρ_bounds
      hconv_p_int hconv_p_bounds hconv_m_int hconv_m_bounds hlam_bar hμ_bar hbox (huv_ext q_pair)
  let Tu : C_R → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun q ↦ (hdec q).2.2.2.2.2.choose
  let Tv : C_R → EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun q ↦ (hdec q).2.2.2.2.2.choose_spec.choose
  have hT_spec : ∀ q_pair : C_R,
      IsSingularEllipticSolution lam 0
        (fun x ↦ kernelConv J (fun z ↦ (u_ext q_pair z) ^ p) x / (v_ext q_pair x) ^ q + ρ x)
        (Tu q_pair) ∧
      IsSingularEllipticSolution μ s (kernelConv J (fun z ↦ (u_ext q_pair z) ^ m)) (Tv q_pair) ∧
      InProfileBox ν a b A B d₁ D₁ d₂ D₂ (Tu q_pair) (Tv q_pair) := fun q_pair ↦ by
    obtain ⟨h1, h2, _, _, h5⟩ := (hdec q_pair).2.2.2.2.2.choose_spec.choose_spec
    exact ⟨h1, h2, h5⟩
  have hT_lap : ∀ (q_pair : C_R) (x : EuclideanSpace ℝ (Fin (d + 1))),
      (|Tu q_pair x| ≤ D₁ ∧ |Δ (Tu q_pair) x| ≤ M_Fu) ∧
        (|Tv q_pair x| ≤ D₂ ∧ |Δ (Tv q_pair) x| ≤ M_Fv) := fun q_pair x ↦
    decoupled_laplacian_abs_bounds hq hs ha hb ha_m hb_m h_compat_a h_compat_b hlam_pos hμ_pos
      hρ_bounds hbox (huv_ext q_pair) (hT_spec q_pair).2.2
      (fun y ↦ ⟨(hdec q_pair).2.1 y |>.2.1, (hdec q_pair).2.1 y |>.2.2⟩)
      (fun y ↦ ⟨(hdec q_pair).2.2.1 y |>.2.1, (hdec q_pair).2.2.1 y |>.2.2⟩)
      (hT_spec q_pair).1 (hT_spec q_pair).2.1 x
  let resU : C_R → C(cB, ℝ) := fun q_pair ↦ ⟨fun x ↦ Tu q_pair x.1,
    (isSingularEllipticSolution_iff.mp (hT_spec q_pair).1).1.continuous.comp
      continuous_subtype_val⟩
  let resV : C_R → C(cB, ℝ) := fun q_pair ↦ ⟨fun x ↦ Tv q_pair x.1,
    (isSingularEllipticSolution_iff.mp (hT_spec q_pair).2.1).1.continuous.comp
      continuous_subtype_val⟩
  have hres_mem : ∀ q_pair : C_R, (resU q_pair, resV q_pair) ∈ C_R := fun q_pair ↦ by
    have hTu_cd := (isSingularEllipticSolution_iff.mp (hT_spec q_pair).1).1
    have hTv_cd := (isSingularEllipticSolution_iff.mp (hT_spec q_pair).2.1).1
    have hL1 : 1 < R + 1 := by linarith
    have hsub_R : (R + 1) - 1 = R := add_sub_cancel_right R 1
    have hlip_u : LipschitzOnWith M_R (Tu q_pair) cB := by
      refine (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ ↦ (hTu_cd.of_le one_le_two).differentiable one_ne_zero x) fun x hx ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      have hx' : x ∈ closedBall 0 ((R + 1) - 1) := by rwa [hsub_R]
      have hbd := hC_grad hL1 hbox.D₁_pos.le hMFu_nn hTu_cd.contDiffOn
        (fun y _ ↦ (hT_lap q_pair y).1.1) (fun y _ ↦ (hT_lap q_pair y).1.2) x hx'
      exact (hbd.trans_eq (Real.coe_toNNReal _ (mul_nonneg hC_grad_pos.le
        (add_nonneg hbox.D₁_pos.le hMFu_nn))).symm).trans
        (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    have hlip_v : LipschitzOnWith M_R (Tv q_pair) cB := by
      refine (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ ↦ (hTv_cd.of_le one_le_two).differentiable one_ne_zero x) fun x hx ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      have hx' : x ∈ closedBall 0 ((R + 1) - 1) := by rwa [hsub_R]
      have hbd := hC_grad hL1 hbox.D₂_pos.le hMFv_nn hTv_cd.contDiffOn
        (fun y _ ↦ (hT_lap q_pair y).2.1) (fun y _ ↦ (hT_lap q_pair y).2.2) x hx'
      exact (hbd.trans_eq (Real.coe_toNNReal _ (mul_nonneg hC_grad_pos.le
        (add_nonneg hbox.D₂_pos.le hMFv_nn))).symm).trans
        (NNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    exact ⟨⟨fun x ↦ (hT_spec q_pair).2.2.bounds_u x.1,
        LipschitzWith.of_dist_le_mul fun x y ↦ hlip_u.dist_le_mul x.1 x.2 y.1 y.2⟩,
      ⟨fun x ↦ (hT_spec q_pair).2.2.bounds_v x.1,
        LipschitzWith.of_dist_le_mul fun x y ↦ hlip_v.dist_le_mul x.1 x.2 y.1 y.2⟩⟩
  obtain ⟨K_T, hK_T⟩ := exists_decoupled_sup_stability_const (ν := ν) hJ hp_pos hq hm hs
    ha hb ha_m hb_m h_compat_a h_compat_b hlam_pos hμ_pos hm_ab_pos hm_AB_pos hρ_bounds hbox
    hconv_p_int (fun x ↦ (hconv_p_bounds x).2) hconv_m_int (fun x ↦ (hconv_m_bounds x).2)
  let F_map : C_R → C_R := fun q_pair ↦ ⟨(resU q_pair, resV q_pair), hres_mem q_pair⟩
  have hF_lip : LipschitzWith K_T F_map := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    set δ : ℝ := dist p₁ p₂
    have hδ_nn : 0 ≤ δ := dist_nonneg
    have hd1 : dist p₁.1.1 p₂.1.1 ≤ δ := by
      dsimp only [δ]; rw [Subtype.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hd2 : dist p₁.1.2 p₂.1.2 ≤ δ := by
      dsimp only [δ]; rw [Subtype.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have hdu : ∀ z, |u_ext p₁ z - u_ext p₂ z| ≤ (δ / m_ab) * psiProfile a b z := fun z ↦
      (abs_extProfile_sub_le hR a b hm_ab_pos hm_ab_le p₁.1.1 p₂.1.1 z).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd1 hm_ab_pos.le)
          (psiProfile_pos a b z).le)
    have hdv : ∀ z, |v_ext p₁ z - v_ext p₂ z| ≤ (δ / m_AB) * psiProfile A B z := fun z ↦
      (abs_extProfile_sub_le hR A B hm_AB_pos hm_AB_le p₁.1.2 p₂.1.2 z).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd2 hm_AB_pos.le)
          (psiProfile_pos A B z).le)
    have hstab := hK_T hδ_nn (huv_ext p₁) (huv_ext p₂) (hT_spec p₁).2.2 (hT_spec p₂).2.2
      (hdec p₁).2.1 (hdec p₂).2.1 (hdec p₁).2.2.1 (hdec p₂).2.2.1
      (hT_spec p₁).1 (hT_spec p₁).2.1 (hT_spec p₂).1 (hT_spec p₂).2.1 hdu hdv
    have hKδ_nn : 0 ≤ (K_T : ℝ) * δ := mul_nonneg K_T.coe_nonneg hδ_nn
    rw [Subtype.dist_eq, Prod.dist_eq]
    exact max_le
      (ContinuousMap.dist_le hKδ_nn |>.mpr fun x ↦ Real.dist_eq _ _ ▸ (hstab x.1).1)
      (ContinuousMap.dist_le hKδ_nn |>.mpr fun x ↦ Real.dist_eq _ _ ▸ (hstab x.1).2)
  obtain ⟨p_fix, hp_fix⟩ :=
    TauCeti.schauderFixedPoint_compactConvex hCR_comp hCR_conv hCR_ne ⟨F_map, hF_lip.continuous⟩
  have hfix_val : (resU p_fix, resV p_fix) = p_fix.1 := congr_arg Subtype.val hp_fix
  have hfix_u : resU p_fix = p_fix.1.1 := congr_arg Prod.fst hfix_val
  have hfix_v : resV p_fix = p_fix.1.2 := congr_arg Prod.snd hfix_val
  obtain ⟨hU_cd, _, hU_pde, _⟩ := isSingularEllipticSolution_iff.mp (hT_spec p_fix).1
  obtain ⟨hV_cd, _, hV_pde, _⟩ := isSingularEllipticSolution_iff.mp (hT_spec p_fix).2.1
  have heq_ball : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R,
      u_ext p_fix x = Tu p_fix x ∧ v_ext p_fix x = Tv p_fix x := fun x hx ↦
    ⟨(extProfile_eq_of_mem_closedBall hR a b p_fix.1.1 hx).trans
        (congr_arg (fun f : C(cB, ℝ) ↦ f ⟨x, hx⟩) hfix_u.symm),
      (extProfile_eq_of_mem_closedBall hR A B p_fix.1.2 hx).trans
        (congr_arg (fun f : C(cB, ℝ) ↦ f ⟨x, hx⟩) hfix_v.symm)⟩
  have hU_pde_clean : ∀ x, -Δ (Tu p_fix) x + lam * Tu p_fix x =
      kernelConv J (fun z ↦ (u_ext p_fix z) ^ p) x / (v_ext p_fix x) ^ q + ρ x := fun x ↦ by
    have h := hU_pde x; rwa [Real.rpow_zero, div_one] at h
  exact ⟨Tu p_fix, Tv p_fix, u_ext p_fix, v_ext p_fix, ⟨hU_cd, hV_cd⟩,
    ⟨(hT_spec p_fix).2.2, huv_ext p_fix⟩, heq_ball,
    fun x ↦ ⟨((hdec p_fix).2.1 x).1, ((hdec p_fix).2.2.1 x).1⟩,
    fun x ↦ ⟨(hT_lap p_fix x).1.1, (hT_lap p_fix x).1.2,
      (hT_lap p_fix x).2.1, (hT_lap p_fix x).2.2⟩,
    hU_pde_clean, fun x hx ↦ by rw [hU_pde_clean x, (heq_ball x hx).2], hV_pde⟩

end Papers.arxiv_2506_12426
