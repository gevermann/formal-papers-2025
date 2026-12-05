module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part A", arXiv:2501.14236, https://arxiv.org/abs/2501.14236. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.MelasRoot
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Function
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Supplementary Calculus and Exponent Comparison for `Real.melasFunc`, `Real.melasOmega`, and
`Real.melasAlpha`

Building directly on the canonical definitions `Real.melasFunc` ($H_p$), `Real.melasOmega`
($\omega_p = H_p^{-1}$), and `Real.melasAlpha` ($\alpha_q(s) = \omega_q(s)^q / s - 1$) from
`PaperLib.Analysis.Real.MelasRoot`, this module supplies strict derivatives, bijectivity
characterizations, the derivative formula for $\alpha_q(s)$, and the exponent comparison
$s_1^{(q-1)/(p-1)} < H_q(\omega_p(s_1))$ for $1 < q < p$.

## Main declarations

- `Papers.arxiv_2501_14236.one_lt_div_sub_one`: $1 < p / (p - 1)$ for $1 < p$.
- `Papers.arxiv_2501_14236.melasFunc_eq_rpow_mul`,
  `Papers.arxiv_2501_14236.melasFunc_pos_of_mem_Ico`,
  `Papers.arxiv_2501_14236.hasStrictDerivAt_melasFunc`,
  `Papers.arxiv_2501_14236.bijOn_melasFunc_Icc`,
  `Papers.arxiv_2501_14236.bijOn_melasFunc_Ioo`: positivity, strict derivative, and
  bijectivity properties of `Real.melasFunc`.
- `Papers.arxiv_2501_14236.hasStrictDerivAt_melasOmega`,
  `Papers.arxiv_2501_14236.hasDerivAt_melasOmega_eq_div`,
  `Papers.arxiv_2501_14236.differentiableAt_melasOmega`,
  `Papers.arxiv_2501_14236.continuousOn_melasOmega_Ioo`,
  `Papers.arxiv_2501_14236.deriv_melasOmega_neg`: strict derivative and open-interval
  regularity of `Real.melasOmega`.
- `Papers.arxiv_2501_14236.hasStrictDerivAt_melasAlpha`,
  `Papers.arxiv_2501_14236.hasDerivAt_melasAlpha`,
  `Papers.arxiv_2501_14236.continuousOn_melasAlpha_Ioc`: derivative formula and continuity for
  `Real.melasAlpha`.
- `Papers.arxiv_2501_14236.rpow_lt_melasFunc_melasOmega`,
  `Papers.arxiv_2501_14236.melasOmega_lt_melasOmega_rpow`: for $1 < q < p$ and
  $s_1 \in (0, 1)$, $s_1^{(q-1)/(p-1)} < H_q(\omega_p(s_1))$ and
  $\omega_p(s_1) < \omega_q(s_1^{(q-1)/(p-1)})$.

## Source correspondence

- `main.tex` (`arXiv:2501.14236`): definition of $H_p$ and
  $\omega_p$ in Section 1 (`\label{sec:0}`, line 107), comparison
  $s'_2 = H_q(\omega_p(s_1)) > s_1^{(q-1)/(p-1)}$ (line 176), derivative formula for
  $\alpha(s_2)$ (line 201), and chain-rule derivative of $\omega_q(\tau)$ in `\eqref{eq:2p7}`
  (line 225).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14236

open Set Filter Topology Real

/-- For `1 < p`, the conjugate ratio satisfies `1 < p / (p - 1)`. -/
theorem one_lt_div_sub_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (sub_pos.mpr hp)]
  linarith

/-- Factored algebraic form of `Real.melasFunc` for `0 < z`:
`H_p(z) = z ^ (p - 1) * (p - (p - 1) * z)`. -/
theorem melasFunc_eq_rpow_mul {p z : ℝ} (hz : 0 < z) :
    Real.melasFunc p z = z ^ (p - 1) * (p - (p - 1) * z) := by
  have hpow : z ^ p = z ^ (p - 1) * z := by
    calc
      z ^ p = z ^ ((p - 1) + 1) := by congr 1; ring
      _ = z ^ (p - 1) * z ^ (1 : ℝ) := Real.rpow_add hz _ _
      _ = z ^ (p - 1) * z := by rw [Real.rpow_one]
  rw [Real.melasFunc_def, hpow]
  ring

/-- Strict positivity of `Real.melasFunc p z` on `[1, p / (p - 1))` for `1 < p`. -/
theorem melasFunc_pos_of_mem_Ico {p z : ℝ} (hp : 1 < p) (hz : z ∈ Ico 1 (p / (p - 1))) :
    0 < Real.melasFunc p z := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hz0 : 0 < z := zero_lt_one.trans_le hz.1
  rw [melasFunc_eq_rpow_mul hz0]
  refine mul_pos (Real.rpow_pos_of_pos hz0 _) ?_
  have hlt : (p - 1) * z < p := (lt_div_iff₀' hp1).mp hz.2
  linarith

/-- Nonnegativity of `Real.melasFunc p z` on `[1, p / (p - 1)]` for `1 < p`. -/
theorem melasFunc_nonneg_of_mem_Icc {p z : ℝ} (hp : 1 < p) (hz : z ∈ Icc 1 (p / (p - 1))) :
    0 ≤ Real.melasFunc p z := by
  rcases eq_or_lt_of_le hz.2 with rfl | hlt
  · rw [Real.melasFunc_conj hp]
  · exact (melasFunc_pos_of_mem_Ico hp ⟨hz.1, hlt⟩).le

/-- Strict derivative of `Real.melasFunc p` at any `z > 0`. -/
theorem hasStrictDerivAt_melasFunc {p z : ℝ} (hz : 0 < z) :
    HasStrictDerivAt (Real.melasFunc p) (p * (p - 1) * z ^ (p - 2) * (1 - z)) z := by
  have h1 : HasStrictDerivAt (fun x : ℝ ↦ p * x ^ (p - 1))
      (p * ((p - 1) * z ^ (p - 1 - 1))) z :=
    (Real.hasStrictDerivAt_rpow_const (Or.inl hz.ne')).const_mul p
  have h2 : HasStrictDerivAt (fun x : ℝ ↦ (p - 1) * x ^ p) ((p - 1) * (p * z ^ (p - 1))) z :=
    (Real.hasStrictDerivAt_rpow_const (Or.inl hz.ne')).const_mul (p - 1)
  have hsub := h1.sub h2
  have hfun : ((fun x : ℝ ↦ p * x ^ (p - 1)) - fun x : ℝ ↦ (p - 1) * x ^ p) =
      Real.melasFunc p := by
    ext x
    exact (Real.melasFunc_def p x).symm
  have hrpow : z ^ (p - 1) = z ^ (p - 2) * z := by
    calc
      z ^ (p - 1) = z ^ ((p - 2) + 1) := by congr 1; ring
      _ = z ^ (p - 2) * z ^ (1 : ℝ) := Real.rpow_add hz _ _
      _ = z ^ (p - 2) * z := by rw [Real.rpow_one]
  have hsub2 : p - 1 - 1 = p - 2 := by ring
  rw [hfun, hsub2, hrpow] at hsub
  convert hsub using 1
  ring

/-- Bijectivity of `Real.melasFunc p` from `[1, p / (p - 1)]` onto `[0, 1]` for `1 < p`. -/
theorem bijOn_melasFunc_Icc {p : ℝ} (hp : 1 < p) :
    BijOn (Real.melasFunc p) (Icc 1 (p / (p - 1))) (Icc 0 1) := by
  have hanti := Real.strictAntiOn_melasFunc_Ici hp
  refine ⟨fun _ hz ↦ Real.melasFunc_mem_Icc hp hz, hanti.injOn.mono Icc_subset_Ici_self,
    fun s hs ↦ ?_⟩
  exact ⟨Real.melasOmega p s, Real.melasOmega_mem_Icc hp hs, Real.melasFunc_melasOmega hp hs⟩

/-- Bijectivity of `Real.melasFunc p` from `(1, p / (p - 1))` onto `(0, 1)` for `1 < p`. -/
theorem bijOn_melasFunc_Ioo {p : ℝ} (hp : 1 < p) :
    BijOn (Real.melasFunc p) (Ioo 1 (p / (p - 1))) (Ioo 0 1) := by
  have hanti : StrictAntiOn (Real.melasFunc p) (Icc 1 (p / (p - 1))) :=
    (Real.strictAntiOn_melasFunc_Ici hp).mono Icc_subset_Ici_self
  have h1p : 1 ≤ p / (p - 1) := (one_lt_div_sub_one hp).le
  refine ⟨fun z hz ↦ ?_, hanti.injOn.mono Ioo_subset_Icc_self, fun s hs ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [← Real.melasFunc_conj hp]
      exact hanti (Ioo_subset_Icc_self hz) ⟨h1p, le_rfl⟩ hz.2
    · rw [← Real.melasFunc_one p]
      exact hanti ⟨le_rfl, h1p⟩ (Ioo_subset_Icc_self hz) hz.1
  · exact ⟨Real.melasOmega p s, Real.melasOmega_mem_Ioo hp hs,
      Real.melasFunc_melasOmega hp (Ioo_subset_Icc_self hs)⟩

/-- Strict derivative of `Real.melasOmega p` on `(0, 1)` for `1 < p`, written in the positive
inverse-derivative form `1 / (p * (p - 1) * ω_p(s) ^ (p - 2) * (1 - ω_p(s)))`. -/
theorem hasStrictDerivAt_melasOmega {p s : ℝ} (hp : 1 < p) (hs : s ∈ Ioo 0 1) :
    HasStrictDerivAt (Real.melasOmega p)
      (1 / (p * (p - 1) * Real.melasOmega p s ^ (p - 2) * (1 - Real.melasOmega p s))) s := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set z := Real.melasOmega p s
  have hz : z ∈ Ioo 1 (p / (p - 1)) := Real.melasOmega_mem_Ioo hp hs
  have hz0 : 0 < z := zero_lt_one.trans hz.1
  have hderivH := hasStrictDerivAt_melasFunc (p := p) hz0
  set d := p * (p - 1) * z ^ (p - 2) * (1 - z)
  have hne : d ≠ 0 := by
    have h1 : 0 < p * (p - 1) * z ^ (p - 2) :=
      mul_pos (mul_pos hp0 hp1) (Real.rpow_pos_of_pos hz0 _)
    have h2 : 1 - z < 0 := sub_neg.mpr hz.1
    exact (mul_neg_of_pos_of_neg h1 h2).ne
  have hinv := hderivH.to_localInverse hne
  have hHs : Real.melasFunc p z = s := Real.melasFunc_melasOmega hp (Ioo_subset_Icc_self hs)
  rw [hHs] at hinv
  have hcont_loc : ContinuousAt (hderivH.localInverse (Real.melasFunc p) d z hne) s :=
    hinv.hasDerivAt.continuousAt
  have hval_loc : hderivH.localInverse (Real.melasFunc p) d z hne s = z := by
    have hlinv := (hderivH.eventually_left_inverse hne).self_of_nhds
    rwa [hHs] at hlinv
  have hloc_mem : ∀ᶠ t in 𝓝 s,
      hderivH.localInverse (Real.melasFunc p) d z hne t ∈ Ioo 1 (p / (p - 1)) := by
    refine hcont_loc.eventually (IsOpen.mem_nhds isOpen_Ioo ?_)
    rwa [hval_loc]
  have hrt_s : ∀ᶠ t in 𝓝 s,
      Real.melasFunc p (hderivH.localInverse (Real.melasFunc p) d z hne t) = t := by
    have hrt := hderivH.eventually_right_inverse hne
    rwa [hHs] at hrt
  have hev : hderivH.localInverse (Real.melasFunc p) d z hne =ᶠ[𝓝 s] Real.melasOmega p := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2, hrt_s, hloc_mem] with t ht hrt hmem
    exact ((bijOn_melasFunc_Icc hp).injOn
      (Real.melasOmega_mem_Icc hp (Ioo_subset_Icc_self ht))
      (Ioo_subset_Icc_self hmem)
      ((Real.melasFunc_melasOmega hp (Ioo_subset_Icc_self ht)).trans hrt.symm)).symm
  rw [one_div]
  exact hinv.congr_of_eventuallyEq hev

/-- Derivative of `Real.melasOmega p` on `(0, 1)` written with `(1 - ω_p(s))` in the denominator. -/
theorem hasDerivAt_melasOmega_eq_div {p s : ℝ} (hp : 1 < p) (hs : s ∈ Ioo 0 1) :
    HasDerivAt (Real.melasOmega p)
      (1 / (p * (p - 1) * Real.melasOmega p s ^ (p - 2) * (1 - Real.melasOmega p s))) s :=
  (hasStrictDerivAt_melasOmega hp hs).hasDerivAt

/-- Differentiability of `Real.melasOmega p` at any `s ∈ (0, 1)` for `1 < p`. -/
theorem differentiableAt_melasOmega {p s : ℝ} (hp : 1 < p) (hs : s ∈ Ioo 0 1) :
    DifferentiableAt ℝ (Real.melasOmega p) s :=
  (hasDerivAt_melasOmega_eq_div hp hs).differentiableAt

/-- Continuity of `Real.melasOmega p` on `(0, 1)` for `1 < p`. -/
theorem continuousOn_melasOmega_Ioo {p : ℝ} (hp : 1 < p) :
    ContinuousOn (Real.melasOmega p) (Ioo 0 1) :=
  (Real.continuousOn_melasOmega hp).mono Ioo_subset_Icc_self

/-- Negativity of `deriv (Real.melasOmega p) s` on `(0, 1)` for `1 < p`. -/
theorem deriv_melasOmega_neg {p s : ℝ} (hp : 1 < p) (hs : s ∈ Ioo 0 1) :
    deriv (Real.melasOmega p) s < 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw := Real.melasOmega_mem_Ioo hp hs
  have hw0 : 0 < Real.melasOmega p s := zero_lt_one.trans hw.1
  rw [(hasDerivAt_melasOmega_eq_div hp hs).deriv]
  refine div_neg_of_pos_of_neg zero_lt_one ?_
  have h1 : 0 < p * (p - 1) * Real.melasOmega p s ^ (p - 2) :=
    mul_pos (mul_pos hp0 hp1) (Real.rpow_pos_of_pos hw0 _)
  have h2 : 1 - Real.melasOmega p s < 0 := sub_neg.mpr hw.1
  exact mul_neg_of_pos_of_neg h1 h2

/-- Strict derivative formula for `Real.melasAlpha q` on `(0, 1)` for `1 < q`. -/
theorem hasStrictDerivAt_melasAlpha {q s₂ : ℝ} (hq : 1 < q) (hs₂ : s₂ ∈ Ioo 0 1) :
    HasStrictDerivAt (Real.melasAlpha q)
      ((1 / s₂) * (-(Real.melasOmega q s₂ / ((q - 1) * (Real.melasOmega q s₂ - 1))) -
        Real.melasOmega q s₂ ^ q / s₂)) s₂ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  set w := Real.melasOmega q s₂
  have hw : w ∈ Ioo 1 (q / (q - 1)) := Real.melasOmega_mem_Ioo hq hs₂
  have hw0 : 0 < w := zero_lt_one.trans hw.1
  have hw_sub : w - 1 ≠ 0 := (sub_pos.mpr hw.1).ne'
  have hw_rpow_ne : (w ^ (q - 2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hw0 _).ne'
  have hd_w := hasStrictDerivAt_melasOmega hq hs₂
  have hrp : HasStrictDerivAt (fun x : ℝ ↦ x ^ q) (q * w ^ (q - 1)) w :=
    Real.hasStrictDerivAt_rpow_const (Or.inl hw0.ne')
  have hd_wq := HasStrictDerivAt.comp s₂ hrp hd_w
  have hd_div := (hd_wq.div (hasStrictDerivAt_id s₂) hs₂.1.ne').sub
    (hasStrictDerivAt_const s₂ (1 : ℝ))
  have hfun : ((fun x : ℝ ↦ x ^ q) ∘ Real.melasOmega q / id - fun _ ↦ (1 : ℝ)) =
      Real.melasAlpha q := by
    ext x
    exact (Real.melasAlpha_def q x).symm
  rw [hfun] at hd_div
  refine hd_div.congr_deriv ?_
  have hpow : w ^ (q - 1) = w ^ (q - 2) * w := by
    calc
      w ^ (q - 1) = w ^ ((q - 2) + 1) := by congr 1; ring
      _ = w ^ (q - 2) * w ^ (1 : ℝ) := Real.rpow_add hw0 _ _
      _ = w ^ (q - 2) * w := by rw [Real.rpow_one]
  have hval : q * w ^ (q - 1) * (1 / (q * (q - 1) * w ^ (q - 2) * (1 - w))) =
      w / ((q - 1) * (1 - w)) := by
    rw [hpow]
    field_simp [hq0.ne', hq1.ne', hw_rpow_ne, (sub_neg.mpr hw.1).ne']
  dsimp only [Function.comp_apply, id_eq]
  change (q * w ^ (q - 1) * (1 / (q * (q - 1) * w ^ (q - 2) * (1 - w))) * s₂ - w ^ q * 1) /
        s₂ ^ 2 - 0 =
      (1 / s₂) * (-(w / ((q - 1) * (w - 1))) - w ^ q / s₂)
  rw [hval]
  have hneg : 1 - w = -(w - 1) := by ring
  rw [hneg]
  field_simp [hs₂.1.ne', hq1.ne', hw_sub]
  ring

/-- Derivative formula for `Real.melasAlpha q` on `(0, 1)` for `1 < q`. -/
theorem hasDerivAt_melasAlpha {q s₂ : ℝ} (hq : 1 < q) (hs₂ : s₂ ∈ Ioo 0 1) :
    HasDerivAt (Real.melasAlpha q)
      ((1 / s₂) * (-(Real.melasOmega q s₂ / ((q - 1) * (Real.melasOmega q s₂ - 1))) -
        Real.melasOmega q s₂ ^ q / s₂)) s₂ :=
  (hasStrictDerivAt_melasAlpha hq hs₂).hasDerivAt

/-- Continuity of `Real.melasAlpha q` on `(0, 1]` for `1 < q`. -/
theorem continuousOn_melasAlpha_Ioc {q : ℝ} (hq : 1 < q) :
    ContinuousOn (Real.melasAlpha q) (Ioc 0 1) := by
  have hfn : Real.melasAlpha q = fun s ↦ Real.melasOmega q s ^ q / s - 1 := by
    ext s
    exact Real.melasAlpha_def q s
  rw [hfn]
  have hcont_w : ContinuousOn (Real.melasOmega q) (Ioc 0 1) :=
    (Real.continuousOn_melasOmega hq).mono Ioc_subset_Icc_self
  refine ((ContinuousOn.rpow_const hcont_w fun s hs ↦ ?_).div continuousOn_id
    fun s hs ↦ hs.1.ne').sub continuousOn_const
  exact Or.inl (zero_lt_one.trans_le (Real.one_le_melasOmega hq (Ioc_subset_Icc_self hs))).ne'

/-- Exponent comparison between `q` and `p` (`1 < q < p`): for all `z ∈ (1, p / (p - 1))`,
`H_p(z) ^ (q - 1) < H_q(z) ^ (p - 1)`. -/
theorem melasFunc_rpow_lt_melasFunc_rpow {p q z : ℝ} (hq : 1 < q) (hqp : q < p)
    (hz : z ∈ Ioo 1 (p / (p - 1))) :
    Real.melasFunc p z ^ (q - 1) < Real.melasFunc q z ^ (p - 1) := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hdiv_lt : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ hp1 hq1]
    nlinarith
  have hz_sub : Icc 1 z ⊆ Ico 1 (p / (p - 1)) :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_lt hz.2⟩
  have hz_sub_q : Icc 1 z ⊆ Ico 1 (q / (q - 1)) :=
    fun x hx ↦ ⟨hx.1, (hx.2.trans_lt hz.2).trans hdiv_lt⟩
  let φ : ℝ → ℝ := fun x ↦
    (p - 1) * Real.log (Real.melasFunc q x) - (q - 1) * Real.log (Real.melasFunc p x)
  have hφ_cont : ContinuousOn φ (Icc 1 z) := by
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · exact (Real.continuousOn_melasFunc_Ici hq).mono
          fun x hx ↦ zero_le_one.trans hx.1
      · exact fun x hx ↦ (melasFunc_pos_of_mem_Ico hq (hz_sub_q hx)).ne'
    · refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · exact (Real.continuousOn_melasFunc_Ici hp).mono
          fun x hx ↦ zero_le_one.trans hx.1
      · exact fun x hx ↦ (melasFunc_pos_of_mem_Ico hp (hz_sub hx)).ne'
  have hφ_mono : StrictMonoOn φ (Icc 1 z) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 z) hφ_cont ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    have hx_mem : x ∈ Icc 1 z := Ioo_subset_Icc_self hx
    have hHq_pos : 0 < Real.melasFunc q x := melasFunc_pos_of_mem_Ico hq (hz_sub_q hx_mem)
    have hHp_pos : 0 < Real.melasFunc p x := melasFunc_pos_of_mem_Ico hp (hz_sub hx_mem)
    have dHq : HasDerivAt (fun t ↦ (p - 1) * Real.log (Real.melasFunc q t))
        ((p - 1) * (q * (q - 1) * x ^ (q - 2) * (1 - x) / Real.melasFunc q x)) x :=
      ((Real.hasDerivAt_melasFunc q hx0).log hHq_pos.ne').const_mul (p - 1)
    have dHp : HasDerivAt (fun t ↦ (q - 1) * Real.log (Real.melasFunc p t))
        ((q - 1) * (p * (p - 1) * x ^ (p - 2) * (1 - x) / Real.melasFunc p x)) x :=
      ((Real.hasDerivAt_melasFunc p hx0).log hHp_pos.ne').const_mul (q - 1)
    have dφ : HasDerivAt φ
        ((p - 1) * (q * (q - 1) * x ^ (q - 2) * (1 - x) / Real.melasFunc q x) -
          (q - 1) * (p * (p - 1) * x ^ (p - 2) * (1 - x) / Real.melasFunc p x)) x :=
      dHq.sub dHp
    rw [dφ.deriv]
    have hHq_eq : Real.melasFunc q x = x ^ (q - 2) * x * (q - (q - 1) * x) := by
      rw [melasFunc_eq_rpow_mul hx0]
      have hpow : x ^ (q - 1) = x ^ (q - 2) * x := by
        calc
          x ^ (q - 1) = x ^ ((q - 2) + 1) := by congr 1; ring
          _ = x ^ (q - 2) * x ^ (1 : ℝ) := Real.rpow_add hx0 _ _
          _ = x ^ (q - 2) * x := by rw [Real.rpow_one]
      rw [hpow]
    have hHp_eq : Real.melasFunc p x = x ^ (p - 2) * x * (p - (p - 1) * x) := by
      rw [melasFunc_eq_rpow_mul hx0]
      have hpow : x ^ (p - 1) = x ^ (p - 2) * x := by
        calc
          x ^ (p - 1) = x ^ ((p - 2) + 1) := by congr 1; ring
          _ = x ^ (p - 2) * x ^ (1 : ℝ) := Real.rpow_add hx0 _ _
          _ = x ^ (p - 2) * x := by rw [Real.rpow_one]
      rw [hpow]
    have hq_den : 0 < q - (q - 1) * x := by
      have hlt : (q - 1) * x < q := (lt_div_iff₀' hq1).mp (hz_sub_q hx_mem).2
      linarith
    have hp_den : 0 < p - (p - 1) * x := by
      have hlt : (p - 1) * x < p := (lt_div_iff₀' hp1).mp (hz_sub hx_mem).2
      linarith
    have hq_rpow_ne : (x ^ (q - 2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have hp_rpow_ne : (x ^ (p - 2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have hsimp :
        (p - 1) * (q * (q - 1) * x ^ (q - 2) * (1 - x) / Real.melasFunc q x) -
          (q - 1) * (p * (p - 1) * x ^ (p - 2) * (1 - x) / Real.melasFunc p x) =
        (p - 1) * (q - 1) * (p - q) * (x - 1) /
          ((p - (p - 1) * x) * (q - (q - 1) * x)) := by
      rw [hHq_eq, hHp_eq]
      field_simp [hx0.ne', hq_rpow_ne, hp_rpow_ne, hq_den.ne', hp_den.ne']
      ring
    rw [hsimp]
    exact div_pos
      (mul_pos (mul_pos (mul_pos hp1 hq1) hpq) (sub_pos.mpr hx.1))
      (mul_pos hp_den hq_den)
  have hφ_pos : 0 < φ z := by
    have h0 : φ 1 = 0 := by simp [φ]
    rw [← h0]
    exact hφ_mono ⟨le_rfl, hz.1.le⟩ ⟨hz.1.le, le_rfl⟩ hz.1
  have hHp_pos : 0 < Real.melasFunc p z := melasFunc_pos_of_mem_Ico hp ⟨hz.1.le, hz.2⟩
  have hHq_pos : 0 < Real.melasFunc q z :=
    melasFunc_pos_of_mem_Ico hq ⟨hz.1.le, hz.2.trans hdiv_lt⟩
  have hlog : (q - 1) * Real.log (Real.melasFunc p z) <
      (p - 1) * Real.log (Real.melasFunc q z) :=
    sub_pos.mp hφ_pos
  rw [← Real.log_rpow hHp_pos, ← Real.log_rpow hHq_pos] at hlog
  exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hHp_pos _)
    (Real.rpow_pos_of_pos hHq_pos _)).mp hlog

/-- For `1 < q < p` and `s₁ ∈ (0, 1)`, `s₁ ^ ((q - 1) / (p - 1)) < H_q(ω_p(s₁))`. -/
theorem rpow_lt_melasFunc_melasOmega {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    s₁ ^ ((q - 1) / (p - 1)) < Real.melasFunc q (Real.melasOmega p s₁) := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw := Real.melasOmega_mem_Ioo hp hs₁
  have hcomp := melasFunc_rpow_lt_melasFunc_rpow hq hqp hw
  rw [Real.melasFunc_melasOmega hp (Ioo_subset_Icc_self hs₁)] at hcomp
  have hdiv_lt : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ hp1 (sub_pos.mpr hq)]
    nlinarith
  have hHq_pos : 0 < Real.melasFunc q (Real.melasOmega p s₁) :=
    melasFunc_pos_of_mem_Ico hq ⟨hw.1.le, hw.2.trans hdiv_lt⟩
  have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg hs₁.1.le _) hcomp (inv_pos.mpr hp1)
  rw [← Real.rpow_mul hs₁.1.le, ← Real.rpow_mul hHq_pos.le,
    mul_inv_cancel₀ hp1.ne', Real.rpow_one, ← div_eq_mul_inv] at hrpow
  exact hrpow

/-- Dual exponent comparison for `1 < q < p` and `s₁ ∈ (0, 1)`:
`ω_p(s₁) < ω_q(s₁ ^ ((q - 1) / (p - 1)))`. -/
theorem melasOmega_lt_melasOmega_rpow {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    Real.melasOmega p s₁ < Real.melasOmega q (s₁ ^ ((q - 1) / (p - 1))) := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hw := Real.melasOmega_mem_Ioo hp hs₁
  have hdiv_lt : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ hp1 hq1]
    nlinarith
  have hrpow_mem : s₁ ^ ((q - 1) / (p - 1)) ∈ Icc 0 1 :=
    ⟨Real.rpow_nonneg hs₁.1.le _, Real.rpow_le_one hs₁.1.le hs₁.2.le (div_nonneg hq1.le hp1.le)⟩
  have hHq_mem : Real.melasFunc q (Real.melasOmega p s₁) ∈ Icc 0 1 :=
    (bijOn_melasFunc_Icc hq).mapsTo ⟨hw.1.le, (hw.2.trans hdiv_lt).le⟩
  have hanti := Real.strictAntiOn_melasOmega hq hrpow_mem hHq_mem
    (rpow_lt_melasFunc_melasOmega hq hqp hs₁)
  rwa [Real.melasOmega_melasFunc hq ⟨hw.1.le, (hw.2.trans hdiv_lt).le⟩] at hanti

end Papers.arxiv_2501_14236
