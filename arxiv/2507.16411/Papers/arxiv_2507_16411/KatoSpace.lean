module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.MildSolution
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Analysis.HeisenbergHeat.WeightConvolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Kato Banach Spaces, Decay Embedding, and Weighted Duhamel Contraction

Formalizes Remark 1.1(b) and the weighted Kato fixed-point framework (`\eqref{estiA}`–`\eqref{513}`)
of `arXiv:2507.16411` (Zineb Sabbagh, Ahmad Z. Fino, and Mokhtar Kirane) on the balanced line
$p_2 = \tilde{p}_2(\gamma, p_1)$, for general power-Lipschitz nonlinearities $f, g$
(Remark 1.1(c)).

## Main declarations

* `Papers.arxiv_2507_16411.memLp_qScaled_of_koranyi_decay`: Remark 1.1(b) showing that polynomial
  Korányi decay $|u_0(\eta)| \le C (1 + |\eta|_{\mathbf{H}_n})^{-\kappa}$ with
  $\kappa > 2(2 - \gamma) / (p_1 - 1)$ implies $u_0 \in L^{q_{\mathrm{sc}}}(\mathbf{H}_n)$ when
  $p_2 \ge \tilde{p}_2$.
* `Papers.arxiv_2507_16411.KatoFiber`, `Papers.arxiv_2507_16411.KatoSpaceOn`,
  `Papers.arxiv_2507_16411.katoBallOn`: complete Kato fixed-point spaces $\Xi$
  (`\eqref{estiF}`–`\eqref{estiG}`) and $\Xi_T$ (`\eqref{513}`).
* `Papers.arxiv_2507_16411.KatoParams`, `Papers.arxiv_2507_16411.exists_katoParams`,
  `Papers.arxiv_2507_16411.katoDuhamelMapGeneral`, `Papers.arxiv_2507_16411.katoDuhamelMap`,
  `Papers.arxiv_2507_16411.contractingWith_katoDuhamelMapGeneral`,
  `Papers.arxiv_2507_16411.mapsTo_katoDuhamelMapGeneral`: Kato exponent selection and strict
  contraction of the weighted Duhamel operator on $\Xi(\delta, \eta)$ and $\Xi_T(\delta)$.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Remark 1.1(b) (lines 226–227): `memLp_qScaled_of_koranyi_decay`.
* Section 3 (`\label{sec3}`, lines 426–515) & Remark 1.1(c) (line 228): `KatoFiber`,
  `KatoSpaceOn`, `katoBallOn`, `KatoParams`, `katoDuhamelMapGeneral`, `katoDuhamelMap`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

/-! ### 1. Korányi Polynomial Decay Implies $L^{q_{\mathrm{sc}}}$ Integrability (Remark 1.1(b)) -/

section KoranyiDecay

/-- **Remark 1.1(b)**: When $p_2 \ge \tilde{p}_2(\gamma, p_1)$, $p_1 > 1$, $\gamma < 2$, and
$|u_0(\eta)| \le C (1 + |\eta|_{\mathbf{H}_n})^{-\kappa}$ with
$\kappa > 2(2 - \gamma) / (p_1 - 1)$, the initial datum belongs to
$L^{q_{\mathrm{sc}}}(\mathbf{H}_n)$ (`FK22072025.tex`, lines 226–227). -/
theorem memLp_qScaled_of_koranyi_decay {n : ℕ} {γ p₁ p₂ C κ : ℝ}
    (hγ : γ < 2) (hp₁ : 1 < p₁) (hp₂ : p2Tilde γ p₁ ≤ p₂)
    (hC : 0 ≤ C) (hκ : 2 * (2 - γ) / (p₁ - 1) < κ)
    {u₀ : HeisenbergGroupN n → ℝ} (hu₀ : AEStronglyMeasurable u₀ volume)
    (hdecay : ∀ η : HeisenbergGroupN n, |u₀ η| ≤ C * (1 + koranyiNorm η) ^ (-κ)) :
    MemLp u₀ (ENNReal.ofReal (qScaled n γ p₁ p₂)) volume := by
  let Q : ℝ := (2 * n + 2 : ℝ); have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQ_eq : (HeisenbergGroupN.homDimNat n : ℝ) = Q := by
    change ((2 * n + 2 : ℕ) : ℝ) = 2 * n + 2; push_cast; ring
  let q : ℝ := qScaled n γ p₁ p₂
  have hq_eq : q = Q * (p₁ - 1) / (2 * (2 - γ)) := by dsimp [q]; rw [qScaled_of_ge hp₂, hQ_eq]
  have h2γ : 0 < 2 - γ := sub_pos.mpr hγ; have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr hp₁
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have hκ_pos : 0 < κ := (by positivity : (0 : ℝ) < 2 * (2 - γ) / (p₁ - 1)).trans hκ
  have hκq : Q < κ * q := by
    have h1 := mul_lt_mul_of_pos_right hκ hq_pos
    have h2 : 2 * (2 - γ) / (p₁ - 1) * q = Q := by rw [hq_eq]; field_simp [hp₁_sub.ne', h2γ.ne']
    linarith
  let w : HeisenbergGroupN n → ℝ :=
    fun η ↦ (1 + dist (1 : HeisenbergGroupN n) η ^ 2) ^ (-(κ * q) / 2)
  have hw_int : Integrable w volume :=
    integrable_one_add_dist_sq_rpow (isUpperAhlforsRegularWith_volume n) hQ hκq 1
  have hpt : ∀ η : HeisenbergGroupN n, ‖u₀ η‖ₑ ^ q ≤ ENNReal.ofReal (C ^ q * w η) := by
    intro η; have h1k_pos : 0 < 1 + koranyiNorm η := by linarith [koranyiNorm_nonneg η]
    have hsq : 1 + dist (1 : HeisenbergGroupN n) η ^ 2 ≤ (1 + koranyiNorm η) ^ 2 := by
      rw [dist_one_left]; nlinarith [koranyiNorm_nonneg η]
    have hw_ge : ((1 + koranyiNorm η) ^ (-κ)) ^ q ≤ w η := by
      dsimp [w]
      rw [← Real.rpow_mul h1k_pos.le, show -κ * q = 2 * (-(κ * q) / 2) by ring,
        Real.rpow_mul h1k_pos.le, Real.rpow_two (1 + koranyiNorm η)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith [mul_pos hκ_pos hq_pos])
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (u₀ η)) hq_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |u₀ η| ^ q ≤ (C * (1 + koranyiNorm η) ^ (-κ)) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) (hdecay η) hq_pos.le
      _ = C ^ q * ((1 + koranyiNorm η) ^ (-κ)) ^ q :=
          Real.mul_rpow hC (Real.rpow_nonneg h1k_pos.le _)
      _ ≤ C ^ q * w η := mul_le_mul_of_nonneg_left hw_ge (Real.rpow_nonneg hC q)
  have heLp : eLpNorm u₀ (ENNReal.ofReal q) volume < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hu₀, ENNReal.toReal_ofReal hq_pos.le]
    have hfin : ∫⁻ η, ENNReal.ofReal (C ^ q * w η) ∂volume < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
        mul_nonneg (Real.rpow_nonneg hC q) (Real.rpow_nonneg (by positivity) _))).mp
        (hw_int.const_mul (C ^ q)).hasFiniteIntegral
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ((lintegral_mono hpt).trans_lt hfin).ne
  exact heLp

end KoranyiDecay

/-! ### 2. Kato Banach Space $\Xi$ (`\eqref{estiF}`–`\eqref{estiG}`) -/

section KatoSpace

/-- Subspace of compatible pairs $(\varphi, \psi) \in L^q(\mathbf{H}_n) \times
L^{q_{\mathrm{sc}}}(\mathbf{H}_n)$ representing the same function almost everywhere. -/
@[expose] noncomputable def katoFiberSubmodule (n : ℕ) (q qsc : ℝ) :
    Submodule ℝ (Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n)) ×
      Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n))) where
  carrier := { p | (p.1 : HeisenbergGroupN n → ℝ) =ᵐ[volume] (p.2 : HeisenbergGroupN n → ℝ) }
  zero_mem' := (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  add_mem' {x y} hx hy := by
    dsimp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Prod.fst_add, Prod.snd_add]
    filter_upwards [Lp.coeFn_add x.1 y.1, Lp.coeFn_add x.2 y.2, hx, hy] with η h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
  smul_mem' c {x} hx := by
    dsimp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Prod.smul_fst, Prod.smul_snd]
    filter_upwards [Lp.coeFn_smul c x.1, Lp.coeFn_smul c x.2, hx] with η h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]

/-- Banach fiber $L^q(\mathbf{H}_n) \cap L^{q_{\mathrm{sc}}}(\mathbf{H}_n)$ of compatible
pairs. -/
abbrev KatoFiber (n : ℕ) (q qsc : ℝ) : Type _ := katoFiberSubmodule n q qsc

namespace KatoFiber

variable {n : ℕ} {q qsc : ℝ}

/-- Component in $L^q(\mathbf{H}_n)$. -/
noncomputable abbrev toLpQ (x : KatoFiber n q qsc) :
    Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n)) := x.1.1

/-- Component in $L^{q_{\mathrm{sc}}}(\mathbf{H}_n)$. -/
noncomputable abbrev toLpQsc (x : KatoFiber n q qsc) :
    Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)) := x.1.2

theorem ae_eq (x : KatoFiber n q qsc) :
    (x.toLpQ : HeisenbergGroupN n → ℝ) =ᵐ[volume] (x.toLpQsc : HeisenbergGroupN n → ℝ) := x.2

/-- Construct a `KatoFiber` element from compatible $L^q$ and $L^{q_{\mathrm{sc}}}$
representatives. -/
@[expose] def mk (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n)))
    (ψ : Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)))
    (h : (φ : HeisenbergGroupN n → ℝ) =ᵐ[volume] (ψ : HeisenbergGroupN n → ℝ)) :
    KatoFiber n q qsc := ⟨(φ, ψ), h⟩

@[simp, grind =] theorem toLpQ_mk
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n)))
    (ψ : Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)))
    (h : (φ : HeisenbergGroupN n → ℝ) =ᵐ[volume] (ψ : HeisenbergGroupN n → ℝ)) :
    (mk φ ψ h).toLpQ = φ := rfl

@[simp, grind =] theorem toLpQsc_mk
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n)))
    (ψ : Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)))
    (h : (φ : HeisenbergGroupN n → ℝ) =ᵐ[volume] (ψ : HeisenbergGroupN n → ℝ)) :
    (mk φ ψ h).toLpQsc = ψ := rfl

@[ext]
theorem ext {x y : KatoFiber n q qsc} (h1 : x.toLpQ = y.toLpQ) (h2 : x.toLpQsc = y.toLpQsc) :
    x = y := Subtype.ext (Prod.ext h1 h2)

section Normed

variable [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal qsc)]

instance instCompleteSpace : CompleteSpace (KatoFiber n q qsc) := by
  have hcl : IsClosed (SetLike.coe (katoFiberSubmodule n q qsc)) := by
    refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
    obtain ⟨ns1, hns1_m, hns1_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto x).comp hx)).exists_seq_tendsto_ae
    obtain ⟨ns2, hns2_m, hns2_ae⟩ :=
      ((tendstoInMeasure_of_tendsto_Lp ((continuous_snd.tendsto x).comp hx)).comp
        hns1_m.tendsto_atTop).exists_seq_tendsto_ae
    have hall_ae : ∀ᵐ η ∂volume, ∀ i : ℕ, ((u (ns1 (ns2 i))).1 : HeisenbergGroupN n → ℝ) η =
        ((u (ns1 (ns2 i))).2 : HeisenbergGroupN n → ℝ) η :=
      ae_all_iff.mpr fun i ↦ hu (ns1 (ns2 i))
    filter_upwards [hns1_ae, hns2_ae, hall_ae] with η h1 h2 h3
    exact tendsto_nhds_unique ((h1.comp hns2_m.tendsto_atTop).congr fun i ↦ h3 i) h2
  exact hcl.completeSpace_coe

end Normed

/-- Continuous linear projection from `KatoFiber n q qsc` to $L^q(\mathbf{H}_n)$. -/
@[expose] noncomputable def projQ (n : ℕ) (q qsc : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal qsc)] :
    KatoFiber n q qsc →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n)) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (katoFiberSubmodule n q qsc).subtypeL

/-- Continuous linear projection from `KatoFiber n q qsc` to $L^{q_{\mathrm{sc}}}(\mathbf{H}_n)$. -/
@[expose] noncomputable def projQsc (n : ℕ) (q qsc : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal qsc)] :
    KatoFiber n q qsc →L[ℝ] Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (katoFiberSubmodule n q qsc).subtypeL

@[simp, grind =] theorem projQ_apply (n : ℕ) (q qsc : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal qsc)] (x : KatoFiber n q qsc) :
    projQ n q qsc x = x.toLpQ := rfl
@[simp, grind =] theorem projQsc_apply (n : ℕ) (q qsc : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal qsc)] (x : KatoFiber n q qsc) :
    projQsc n q qsc x = x.toLpQsc := rfl

end KatoFiber

/-- Measurable, time-weighted bounded paths
$u : S \to L^q(\mathbf{H}_n) \cap L^{q_{\mathrm{sc}}}(\mathbf{H}_n)$ on a time domain
$S \subseteq (0, \infty)$ with metric
$d_\Xi(u, v) = \sup_{t \in S} t^\beta \|u(t) - v(t)\|_{L^q} +
\sup_{t \in S} \|u(t) - v(t)\|_{L^{q_{\mathrm{sc}}}}$
(`FK22072025.tex`, `\eqref{estiF}`–`\eqref{estiG}` and `\eqref{513}`). -/
structure KatoSpaceOn (S : Set ℝ) (n : ℕ) (q qsc β : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal qsc)] where
  /-- Underlying path valued in compatible $L^q \cap L^{q_{\mathrm{sc}}}$ pairs. -/
  toFun : S → KatoFiber n q qsc
  /-- Strong Bochner measurability on $S$. -/
  aestronglyMeasurable' : by
    classical
    exact AEStronglyMeasurable (fun t : ℝ ↦ if ht : t ∈ S then toFun ⟨t, ht⟩ else 0)
      (volume.restrict S)
  /-- Uniform bound on $t^\beta \|u(t)\|_{L^q}$ over $t \in S$. -/
  bdd_q : ∃ M ≥ 0, ∀ t : S, (t : ℝ) ^ β * ‖(toFun t).toLpQ‖ ≤ M
  /-- Uniform bound on $\|u(t)\|_{L^{q_{\mathrm{sc}}}}$ over $t \in S$. -/
  bdd_qsc : ∃ M ≥ 0, ∀ t : S, ‖(toFun t).toLpQsc‖ ≤ M

namespace KatoSpaceOn

variable {S : Set ℝ} {n : ℕ} {q qsc β : ℝ}
  [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal qsc)]

@[ext]
theorem ext (u v : KatoSpaceOn S n q qsc β) (h : ∀ t : S, u.toFun t = v.toFun t) : u = v := by
  cases u; cases v; congr; exact funext h

noncomputable instance instZero : Zero (KatoSpaceOn S n q qsc β) where
  zero :=
    { toFun := fun _ ↦ 0
      aestronglyMeasurable' := by
        classical
        have hfn : (fun t : ℝ ↦ if ht : t ∈ S then (0 : KatoFiber n q qsc) else 0) =
            fun _ : ℝ ↦ (0 : KatoFiber n q qsc) := by
          funext t; split_ifs <;> rfl
        rw [hfn]
        exact aestronglyMeasurable_const
      bdd_q := ⟨0, le_rfl, fun _ ↦ by simp [KatoFiber.toLpQ]⟩
      bdd_qsc := ⟨0, le_rfl, fun _ ↦ by simp [KatoFiber.toLpQsc]⟩ }

@[simp, grind =] theorem zero_toFun (t : S) : (0 : KatoSpaceOn S n q qsc β).toFun t = 0 := rfl

section Operations

variable [Fact (S ⊆ Ioi (0 : ℝ))]

lemma sub_pos (t : S) : (0 : ℝ) < (t : ℝ) := (Fact.out : S ⊆ Ioi 0) t.2

lemma bddAbove_dist_q (u v : KatoSpaceOn S n q qsc β) :
    BddAbove (range fun t : S ↦ (t : ℝ) ^ β * dist (u.toFun t).toLpQ (v.toFun t).toLpQ) := by
  obtain ⟨Mu, _, hbu⟩ := u.bdd_q; obtain ⟨Mv, _, hbv⟩ := v.bdd_q
  refine ⟨Mu + Mv, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [dist_eq_norm]
  have h1 := mul_le_mul_of_nonneg_left
    (norm_sub_le (u.toFun t).toLpQ (v.toFun t).toLpQ) (Real.rpow_nonneg (sub_pos t).le β)
  linarith [mul_add ((t : ℝ) ^ β) ‖(u.toFun t).toLpQ‖ ‖(v.toFun t).toLpQ‖, hbu t, hbv t]

omit [Fact (S ⊆ Ioi 0)] in
lemma bddAbove_dist_qsc (u v : KatoSpaceOn S n q qsc β) :
    BddAbove (range fun t : S ↦ dist (u.toFun t).toLpQsc (v.toFun t).toLpQsc) := by
  obtain ⟨Mu, _, hbu⟩ := u.bdd_qsc; obtain ⟨Mv, _, hbv⟩ := v.bdd_qsc
  refine ⟨Mu + Mv, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hbu t) (hbv t))

/-- Weighted supremum-in-time metric on the Kato space `KatoSpaceOn S n q qsc β`
(`FK22072025.tex`, `\eqref{estiG}`). -/
@[expose] noncomputable def katoDist (u v : KatoSpaceOn S n q qsc β) : ℝ :=
  (⨆ t : S, (t : ℝ) ^ β * dist (u.toFun t).toLpQ (v.toFun t).toLpQ) +
    (⨆ t : S, dist (u.toFun t).toLpQsc (v.toFun t).toLpQsc)

noncomputable instance instMetricSpace : MetricSpace (KatoSpaceOn S n q qsc β) where
  dist := katoDist
  dist_self u := by simp [katoDist]
  dist_comm u v := by simp [katoDist, dist_comm]
  dist_triangle u v w := by
    dsimp only [katoDist]
    have hq_tri : (⨆ t : S, (t : ℝ) ^ β * dist (u.toFun t).toLpQ (w.toFun t).toLpQ) ≤
        (⨆ t : S, (t : ℝ) ^ β * dist (u.toFun t).toLpQ (v.toFun t).toLpQ) +
          (⨆ t : S, (t : ℝ) ^ β * dist (v.toFun t).toLpQ (w.toFun t).toLpQ) := by
      refine Real.iSup_le (fun t ↦ ?_)
        (add_nonneg
          (Real.iSup_nonneg fun s ↦ mul_nonneg (Real.rpow_nonneg (sub_pos s).le β) dist_nonneg)
          (Real.iSup_nonneg fun s ↦ mul_nonneg (Real.rpow_nonneg (sub_pos s).le β) dist_nonneg))
      have h1 := mul_le_mul_of_nonneg_left
        (dist_triangle (u.toFun t).toLpQ (v.toFun t).toLpQ (w.toFun t).toLpQ)
        (Real.rpow_nonneg (sub_pos t).le β)
      linarith [mul_add ((t : ℝ) ^ β) (dist (u.toFun t).toLpQ (v.toFun t).toLpQ)
        (dist (v.toFun t).toLpQ (w.toFun t).toLpQ),
        le_ciSup (bddAbove_dist_q u v) t, le_ciSup (bddAbove_dist_q v w) t]
    have hqsc_tri : (⨆ t : S, dist (u.toFun t).toLpQsc (w.toFun t).toLpQsc) ≤
        (⨆ t : S, dist (u.toFun t).toLpQsc (v.toFun t).toLpQsc) +
          (⨆ t : S, dist (v.toFun t).toLpQsc (w.toFun t).toLpQsc) :=
      Real.iSup_le (fun t ↦ (dist_triangle _ _ _).trans
        (add_le_add (le_ciSup (bddAbove_dist_qsc u v) t) (le_ciSup (bddAbove_dist_qsc v w) t)))
        (add_nonneg (Real.iSup_nonneg fun _ ↦ dist_nonneg) (Real.iSup_nonneg fun _ ↦ dist_nonneg))
    linarith
  eq_of_dist_eq_zero {u v} h := by
    have hd : katoDist u v = 0 := h
    dsimp only [katoDist] at hd
    have hs1 := Real.iSup_nonneg fun s : S ↦ mul_nonneg (Real.rpow_nonneg (sub_pos s).le β)
      (dist_nonneg (x := (u.toFun s).toLpQ) (y := (v.toFun s).toLpQ))
    have hs2 := Real.iSup_nonneg fun s : S ↦ dist_nonneg (x := (u.toFun s).toLpQsc)
      (y := (v.toFun s).toLpQsc)
    refine KatoSpaceOn.ext _ _ fun t ↦ KatoFiber.ext ?_ ?_
    · exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right
        ((by linarith :
          (⨆ s : S, (s : ℝ) ^ β * dist (u.toFun s).toLpQ (v.toFun s).toLpQ) = 0) ▸
          le_ciSup (bddAbove_dist_q u v) t) (Real.rpow_pos_of_pos (sub_pos t) β)) dist_nonneg)
    · exact dist_eq_zero.mp (le_antisymm
        ((by linarith :
          (⨆ s : S, dist (u.toFun s).toLpQsc (v.toFun s).toLpQsc) = 0) ▸
          le_ciSup (bddAbove_dist_qsc u v) t) dist_nonneg)

theorem dist_def (u v : KatoSpaceOn S n q qsc β) :
    dist u v =
      (⨆ t : S, (t : ℝ) ^ β * dist (u.toFun t).toLpQ (v.toFun t).toLpQ) +
        (⨆ t : S, dist (u.toFun t).toLpQsc (v.toFun t).toLpQsc) := rfl

theorem dist_le_of_bounds {u v : KatoSpaceOn S n q qsc β} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h1 : ∀ t : S, (t : ℝ) ^ β * dist (u.toFun t).toLpQ (v.toFun t).toLpQ ≤ M₁)
    (h2 : ∀ t : S, dist (u.toFun t).toLpQsc (v.toFun t).toLpQsc ≤ M₂) : dist u v ≤ M₁ + M₂ :=
  add_le_add (Real.iSup_le h1 hM₁) (Real.iSup_le h2 hM₂)

theorem weighted_q_dist_le (u v : KatoSpaceOn S n q qsc β) (t : S) :
    (t : ℝ) ^ β * dist (u.toFun t).toLpQ (v.toFun t).toLpQ ≤ dist u v :=
  le_add_of_le_of_nonneg (le_ciSup (bddAbove_dist_q u v) t) (Real.iSup_nonneg fun _ ↦ dist_nonneg)

theorem qsc_dist_le (u v : KatoSpaceOn S n q qsc β) (t : S) :
    dist (u.toFun t).toLpQsc (v.toFun t).toLpQsc ≤ dist u v :=
  le_add_of_nonneg_of_le
    (Real.iSup_nonneg fun s ↦ mul_nonneg (Real.rpow_nonneg (sub_pos s).le β) dist_nonneg)
    (le_ciSup (bddAbove_dist_qsc u v) t)

private lemma continuous_eval (t : S) :
    Continuous (fun u : KatoSpaceOn S n q qsc β ↦ u.toFun t) := by
  rw [Metric.continuous_iff]; intro u ε hε
  refine ⟨min ((t : ℝ) ^ β) 1 * ε,
    mul_pos (lt_min (Real.rpow_pos_of_pos (sub_pos t) β) zero_lt_one) hε, fun v hv ↦ ?_⟩
  rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
  refine ⟨lt_of_mul_lt_mul_left ((weighted_q_dist_le v u t).trans_lt
    (hv.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le)))
    (Real.rpow_nonneg (sub_pos t).le β), ?_⟩
  have h2 := (qsc_dist_le v u t).trans_lt
    (hv.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le))
  simpa only [one_mul] using h2

private lemma cauchySeq_eval {u : ℕ → KatoSpaceOn S n q qsc β} (hu : CauchySeq u) (t : S) :
    CauchySeq (fun k ↦ (u k).toFun t) := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (min ((t : ℝ) ^ β) 1 * ε)
    (mul_pos (lt_min (Real.rpow_pos_of_pos (sub_pos t) β) zero_lt_one) hε)
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  have hmk := hN m hm k hk
  rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
  refine ⟨lt_of_mul_lt_mul_left ((weighted_q_dist_le (u m) (u k) t).trans_lt
    (hmk.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le)))
    (Real.rpow_nonneg (sub_pos t).le β), ?_⟩
  have h2 := (qsc_dist_le (u m) (u k) t).trans_lt
    (hmk.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le))
  simpa only [one_mul] using h2

instance instCompleteSpace : CompleteSpace (KatoSpaceOn S n q qsc β) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  choose f_lim hf_lim using fun t : S ↦ cauchySeq_tendsto_of_complete (cauchySeq_eval hu t)
  rw [Metric.cauchySeq_iff] at hu; obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
  obtain ⟨Mq₀, _, hbq₀⟩ := (u N₀).bdd_q; obtain ⟨Ms₀, _, hbs₀⟩ := (u N₀).bdd_qsc
  let u_lim : KatoSpaceOn S n q qsc β :=
    { toFun := f_lim
      aestronglyMeasurable' :=
        aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (u k).aestronglyMeasurable')
          (Eventually.of_forall fun r ↦ by
            split_ifs with hr
            · exact hf_lim ⟨r, hr⟩
            · exact tendsto_const_nhds)
      bdd_q := ⟨Mq₀ + 1, by positivity, fun t ↦
        le_of_tendsto (tendsto_const_nhds.mul
          (((KatoFiber.projQ n q qsc).continuous.tendsto _).comp (hf_lim t)).norm)
          (eventually_atTop.mpr ⟨N₀, fun k hk ↦ by
            have htri : ‖((u k).toFun t).toLpQ‖ ≤
                ‖((u k).toFun t).toLpQ - ((u N₀).toFun t).toLpQ‖ + ‖((u N₀).toFun t).toLpQ‖ := by
              simpa using norm_add_le
                (((u k).toFun t).toLpQ - ((u N₀).toFun t).toLpQ) ((u N₀).toFun t).toLpQ
            have hmul := mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (sub_pos t).le β)
            have hd := (weighted_q_dist_le (u k) (u N₀) t).trans (hN₀ k hk N₀ le_rfl).le
            rw [dist_eq_norm] at hd
            dsimp only [Function.comp_apply, KatoFiber.projQ_apply]
            linarith [mul_add ((t : ℝ) ^ β) ‖((u k).toFun t).toLpQ - ((u N₀).toFun t).toLpQ‖
              ‖((u N₀).toFun t).toLpQ‖, hbq₀ t]⟩)⟩
      bdd_qsc := ⟨Ms₀ + 1, by positivity, fun t ↦
        le_of_tendsto (((KatoFiber.projQsc n q qsc).continuous.tendsto _).comp (hf_lim t)).norm
          (eventually_atTop.mpr ⟨N₀, fun k hk ↦ by
            have htri : ‖((u k).toFun t).toLpQsc‖ ≤
                ‖((u k).toFun t).toLpQsc - ((u N₀).toFun t).toLpQsc‖ +
                  ‖((u N₀).toFun t).toLpQsc‖ := by
              simpa using norm_add_le
                (((u k).toFun t).toLpQsc - ((u N₀).toFun t).toLpQsc) ((u N₀).toFun t).toLpQsc
            have hd := (qsc_dist_le (u k) (u N₀) t).trans (hN₀ k hk N₀ le_rfl).le
            rw [dist_eq_norm] at hd
            dsimp only [Function.comp_apply, KatoFiber.projQsc_apply]
            linarith [hbs₀ t]⟩)⟩ }
  refine ⟨u_lim, ?_⟩; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 3) (by positivity)
  refine ⟨N, fun m hm ↦ (dist_le_of_bounds (show 0 ≤ ε / 3 by positivity)
    (show 0 ≤ ε / 3 by positivity) (fun t ↦ ?_) (fun t ↦ ?_)).trans_lt (by linarith)⟩
  · exact le_of_tendsto (tendsto_const_nhds.mul
      (tendsto_const_nhds.dist (((KatoFiber.projQ n q qsc).continuous.tendsto _).comp (hf_lim t))))
      (eventually_atTop.mpr ⟨N, fun k hk ↦
        (weighted_q_dist_le (u m) (u k) t).trans (hN m hm k hk).le⟩)
  · exact le_of_tendsto
      (tendsto_const_nhds.dist (((KatoFiber.projQsc n q qsc).continuous.tendsto _).comp (hf_lim t)))
      (eventually_atTop.mpr ⟨N, fun k hk ↦ (qsc_dist_le (u m) (u k) t).trans (hN m hm k hk).le⟩)

omit [Fact (S ⊆ Ioi 0)] in
/-- Closed Kato ball $\Xi(\delta, \eta)$ on $S \subseteq (0, \infty)$
(`FK22072025.tex`, `\eqref{estiF}` and `\eqref{513}`). -/
@[expose] def katoBallOn (δ η : ℝ) : Set (KatoSpaceOn S n q qsc β) :=
  { u | (∀ t : S, (t : ℝ) ^ β * ‖(u.toFun t).toLpQ‖ ≤ δ) ∧
        (∀ t : S, ‖(u.toFun t).toLpQsc‖ ≤ η + 1) }

omit [Fact (S ⊆ Ioi 0)] in
@[simp, grind =] theorem mem_katoBallOn_iff {δ η : ℝ} {u : KatoSpaceOn S n q qsc β} :
    u ∈ katoBallOn (S := S) (n := n) (q := q) (qsc := qsc) (β := β) δ η ↔
      (∀ t : S, (t : ℝ) ^ β * ‖(u.toFun t).toLpQ‖ ≤ δ) ∧
        (∀ t : S, ‖(u.toFun t).toLpQsc‖ ≤ η + 1) := Iff.rfl

omit [Fact (S ⊆ Ioi 0)] in
theorem zero_mem_katoBallOn {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η + 1) :
    (0 : KatoSpaceOn S n q qsc β) ∈
      katoBallOn (S := S) (n := n) (q := q) (qsc := qsc) (β := β) δ η :=
  ⟨fun _ ↦ by simpa [KatoFiber.toLpQ] using hδ, fun _ ↦ by simpa [KatoFiber.toLpQsc] using hη⟩

theorem isClosed_katoBallOn (δ η : ℝ) :
    IsClosed (katoBallOn (S := S) (n := n) (q := q) (qsc := qsc) (β := β) δ η) := by
  have heq : katoBallOn (S := S) (n := n) (q := q) (qsc := qsc) (β := β) δ η =
      (⋂ t : S, { u : KatoSpaceOn S n q qsc β |
        (t : ℝ) ^ β * ‖(KatoFiber.projQ n q qsc) (u.toFun t)‖ ≤ δ }) ∩
      (⋂ t : S, { u : KatoSpaceOn S n q qsc β |
        ‖(KatoFiber.projQsc n q qsc) (u.toFun t)‖ ≤ η + 1 }) := by
    ext u
    simp [katoBallOn]
  rw [heq]
  exact (isClosed_iInter fun t : S ↦ isClosed_le
    (Continuous.mul (continuous_const (y := (t : ℝ) ^ β))
      ((KatoFiber.projQ n q qsc).continuous.comp (continuous_eval t)).norm)
    (continuous_const (y := δ))).inter
    (isClosed_iInter fun t : S ↦ isClosed_le
      (((KatoFiber.projQsc n q qsc).continuous.comp (continuous_eval t)).norm)
      (continuous_const (y := η + 1)))

theorem isComplete_katoBallOn (δ η : ℝ) :
    IsComplete (katoBallOn (S := S) (n := n) (q := q) (qsc := qsc) (β := β) δ η) :=
  (isClosed_katoBallOn δ η).isComplete

end Operations

end KatoSpaceOn

end KatoSpace

end Papers.arxiv_2507_16411
