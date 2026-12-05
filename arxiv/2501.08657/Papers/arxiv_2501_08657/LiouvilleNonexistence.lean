module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.ExistenceSupersolutions
public import Papers.arxiv_2501_08657.StrongMinimumPrinciple
public import Papers.arxiv_2501_08657.Subsolutions

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2501_08657.HalfSpacePowBarrier

/-!
# Liouville Nonexistence Theorems, Non-Global Counterexample, and Errata

Formalizes the Liouville-type nonexistence results, global zero extension, the non-global
counterexample for $\mathcal{I}^-_N$, and the verified source discrepancies from Galise–Ishii
(`arXiv:2501.08657`):

* `thmsingular_little_o_wellDef`, `thmsingular_little_o`, `thmsingular_of_nonneg_exp`,
  `thmsingular`: nonexistence of positive half-space supersolutions for $p \le 0$ with
  $u(x) = o(|x|^{2s/(1-p)})$ or $u(x) \le C (1 + |x|)^\alpha$.
* `prop_1novprop1_core`, `prop_1novprop1`, `prop_1novprop1_remark`,
  `prop_1novprop1_wellDef_eq_one`, `prop_1novprop1_remark_eq_one`: nonexistence in the sublinear
  range $0 < p \le 1$ (including the growth-free remark for well-defined operators).
* `IsHalfSpacePowSupersol.translate_eLast`, `contradict_of_halfSpace_decay`, `th_INsublinear`,
  `th3`, `th4`: half-space Liouville theorems for $\mathcal{I}^-_N$ ($0 < p \le 1$) and
  $\mathcal{I}^+_k$ ($0 < p < 1 + 2s / (\bar\gamma + 1)$ or $0 < p < 1 / (1 - s)$).
* `th3_th4_global_zero_of_eq_zero`, `th3_global_zero`, `th4_global_zero`: global $u \equiv 0$
  extension on $\mathbb{R}^N$ when $u \in LSC(\mathbb{R}^N)$.
* `example_311224eq3`: bounded nonnegative lower semicontinuous supersolutions of
  $\mathcal{I}^-_N u + u^p \le 0$ in $\mathbb{R}^N_+$ vanishing in $\mathbb{R}^N_+$ yet nontrivial
  in $\mathbb{R}^N \setminus \mathbb{R}^N_+$.
* `erratum_0701peq2_witness`, `erratum_0701peq2_disproof`, `erratum_0701peq2_repair_mul`,
  `erratum_0701peq2_repair_le_gammaTilde`, `erratum_0701peq2_repair_le_gammaPlus`,
  `erratum_311224eq3_step_disproof`, `erratum_311224eq3_step_repair`: formal disproofs and
  sharp repairs of the two confirmed errata in the source paper.

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2501.08657` (`main.tex`): Theorems `\ref{th3}`, `\ref{th4}`,
`\ref{INsublinear}`, `\ref{thmsingular}` (`\eqref{2810eq1}`, `\eqref{2810eq1p}`), Proposition
`\ref{1novprop1}` and its following remark, the global extension remark in Section
`\ref{secLiouville}`, Example 3.9 (`311224eq3`), and Lemma `\ref{T49-1}` (`\eqref{0701peq2}`).
See `README.md` (`Formalization Notes`) for details on the disproofs and repairs.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Shared ball-minimum and asymptotic helpers -/

section Helpers

private lemma four_smul_eLast_mem_halfSpacePos {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    (4 * R) • eLast N ∈ halfSpacePos N := by
  rw [mem_halfSpacePos_iff, lastCoord_smul, lastCoord_eLast hN, mul_one]
  linarith

private lemma four_smul_eLast_mem_closedBall {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    (4 * R) • eLast N ∈ Metric.closedBall ((5 * R) • eLast N) R := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← sub_smul,
    show 4 * R - 5 * R = -R by ring, norm_smul, norm_neg, Real.norm_of_nonneg hR.le,
    norm_eLast hN, mul_one]

private lemma norm_four_smul_eLast {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 ≤ R) :
    ‖(4 * R) • eLast N‖ = 4 * R := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_eLast hN, mul_one]

private lemma ballMinOne_le_at_four_smul_eLast {N : ℕ} (hN : 1 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_nn : ∀ x ∈ halfSpacePos N, 0 ≤ u x)
    {R : ℝ} (hR : 0 < R) :
    ballMinOne u R ≤ u ((4 * R) • eLast N) := by
  rw [ballMinOne_def]
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem u (four_smul_eLast_mem_closedBall hN hR))
  rintro _ ⟨x, hx, rfl⟩
  exact hu_nn x (closedBall_subset_halfSpacePos (by
    rw [lastCoord_smul, lastCoord_eLast hN, mul_one]; linarith) hx)

private lemma rpow_neg_two_s_mul_contradiction {C q : ℝ} (hq : 0 < q)
    (hle : ∀ᶠ R : ℝ in atTop, 1 ≤ C * R ^ (-q)) : False := by
  have hlim : Tendsto (fun R : ℝ ↦ C * R ^ (-q)) atTop (𝓝 0) := by
    simpa using (_root_.tendsto_rpow_neg_atTop hq).const_mul C
  have h1 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle
  linarith

end Helpers

/-! ### Singular case $p \le 0$ -/

section SingularCase

/-- Growth-free nonexistence of positive half-space viscosity supersolutions for $p \le 0$
under the little-$o$ condition $u(x) = o(|x|^{2s/(1-p)})$ as $|x| \to \infty$ in
$\mathbb{R}^N_+$. -/
theorem thmsingular_little_o_wellDef {N : ℕ} (hN : 1 ≤ N) (op : TruncLapKind)
    (hk₁ : 1 ≤ op.rank) (hkN : op.rank ≤ N) {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : p ≤ 0) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWellDefViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ p) u)
    (hu_out : ∀ x ∉ halfSpacePos N, 0 ≤ u x)
    (hu_pos : ∀ x ∈ halfSpacePos N, 0 < u x)
    (ho : Tendsto (fun x ↦ |u x| / ‖x‖ ^ (2 * s / (1 - p)))
      (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) (𝓝 0)) : False := by
  obtain ⟨Cη, hCη_pos, hlb⟩ := cutoff_lower_bound_nonpos_wellDef hN op hk₁ hkN hs₀ hs₁ hp
  let xR : ℝ → EuclideanSpace ℝ (Fin N) := fun R ↦ (4 * R) • eLast N
  have h1mp_pos : 0 < 1 - p := by linarith
  have hxR_tend : Tendsto xR atTop (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · refine ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).congr' ?_)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact (norm_four_smul_eLast hN hR).symm
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact four_smul_eLast_mem_halfSpacePos hN hR
  have hcomp : Tendsto (fun R : ℝ ↦ |u (xR R)| / R ^ (2 * s / (1 - p))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun R : ℝ ↦ |u (xR R)| / (4 * R) ^ (2 * s / (1 - p))) atTop (𝓝 0) :=
      (ho.comp hxR_tend).congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        dsimp only [Function.comp_def]
        rw [norm_four_smul_eLast hN hR])
    have hmul : Tendsto (fun R : ℝ ↦
        (4 : ℝ) ^ (2 * s / (1 - p)) * (|u (xR R)| / (4 * R) ^ (2 * s / (1 - p))))
        atTop (𝓝 ((4 : ℝ) ^ (2 * s / (1 - p)) * 0)) := h4.const_mul _
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.mul_rpow (by norm_num) hR.le]
    have h4p : (4 : ℝ) ^ (2 * s / (1 - p)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [h4p]
  have hball_lim : Tendsto (fun R : ℝ ↦ ballMinOne u R / R ^ (2 * s / (1 - p)))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hcomp
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hM1 := (hlb u hu hu_out hu_pos R hR).1
      exact div_nonneg hM1.le (Real.rpow_nonneg hR.le _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hle := ballMinOne_le_at_four_smul_eLast hN (fun x hx ↦ (hu_pos x hx).le) hR
      have hle_abs : ballMinOne u R ≤ |u (xR R)| := hle.trans (le_abs_self _)
      exact div_le_div_of_nonneg_right hle_abs (Real.rpow_nonneg hR.le _)
  have hpow_lim : Tendsto (fun R : ℝ ↦
      Cη * (ballMinOne u R / R ^ (2 * s / (1 - p))) ^ (1 - p)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 - p)) 0 :=
      (Real.continuous_rpow_const h1mp_pos.le).continuousAt
    have hpow := (hcont.tendsto.comp hball_lim).const_mul Cη
    simpa [Real.zero_rpow h1mp_pos.ne'] using hpow
  have h1 : (1 : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hpow_lim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    obtain ⟨hM1_pos, hineq⟩ := hlb u hu hu_out hu_pos R hR
    have heq : (ballMinOne u R / R ^ (2 * s / (1 - p))) ^ (1 - p) =
        R ^ (-2 * s) * (ballMinOne u R) ^ (1 - p) := by
      rw [Real.div_rpow hM1_pos.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
        div_mul_cancel₀ _ h1mp_pos.ne', div_eq_mul_inv, ← Real.rpow_neg hR.le, mul_comm,
        show -(2 * s) = -2 * s by ring]
    rw [heq, ← mul_assoc]
    exact hineq
  linarith

/-- Nonexistence of positive half-space viscosity supersolutions in $\mathcal{S}$ for
$p \le 0$ under the condition $u(x) = o(|x|^{2s/(1-p)})$ as $|x| \to \infty$ in
$\mathbb{R}^N_+$. -/
theorem thmsingular_little_o {N : ℕ} (hN : 1 ≤ N) (op : TruncLapKind)
    (hk₁ : 1 ≤ op.rank) (hkN : op.rank ≤ N) {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : p ≤ 0) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsHalfSpacePowSupersol op s p u)
    (hu_pos : ∀ x ∈ halfSpacePos N, 0 < u x)
    (ho : Tendsto (fun x ↦ |u x| / ‖x‖ ^ (2 * s / (1 - p)))
      (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) (𝓝 0)) : False :=
  thmsingular_little_o_wellDef hN op hk₁ hkN hs₀ hs₁ hp (hu.1.toWellDef hs₀ hs₁) hu.2 hu_pos ho

/-- Nonexistence of positive half-space viscosity supersolutions in $\mathcal{S}$ for
$p \le 0$ bounded by $C (1 + |x|)^\alpha$ with $0 \le \alpha < 2s / (1 - p)$. -/
theorem thmsingular_of_nonneg_exp {N : ℕ} (hN : 1 ≤ N) (op : TruncLapKind)
    (hk₁ : 1 ≤ op.rank) (hkN : op.rank ≤ N) {s p α C : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : p ≤ 0) (hα₀ : 0 ≤ α) (hα₁ : α < 2 * s / (1 - p)) (hC : 0 < C)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsHalfSpacePowSupersol op s p u)
    (hu_bd : ∀ x ∈ halfSpacePos N, 0 < u x ∧ u x ≤ C * (1 + ‖x‖) ^ α) : False := by
  set β : ℝ := 2 * s / (1 - p)
  have hβα : 0 < β - α := sub_pos.2 hα₁
  have hlim_rhs : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦
      (C * (2 : ℝ) ^ α) * ‖x‖ ^ (-(β - α)))
      (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) (𝓝 0) := by
    have hnorm : Tendsto (norm : EuclideanSpace ℝ (Fin N) → ℝ)
        (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) atTop := tendsto_comap.mono_left inf_le_left
    simpa using ((_root_.tendsto_rpow_neg_atTop hβα).comp hnorm).const_mul (C * (2 : ℝ) ^ α)
  have ho : Tendsto (fun x ↦ |u x| / ‖x‖ ^ β)
      (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun x ↦ div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _)) ?_ hlim_rhs
    filter_upwards
      [(tendsto_comap.mono_left inf_le_left).eventually (eventually_ge_atTop (1 : ℝ)),
        mem_inf_of_right (mem_principal_self _)] with x (hx1 : 1 ≤ ‖x‖)
      (hx_pos : x ∈ halfSpacePos N)
    have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le hx1
    obtain ⟨hux_pos, hux_le⟩ := hu_bd x hx_pos
    have hpow : (1 + ‖x‖) ^ α ≤ (2 : ℝ) ^ α * ‖x‖ ^ α := by
      rw [← Real.mul_rpow (by norm_num) hx0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hα₀
    calc |u x| / ‖x‖ ^ β = u x / ‖x‖ ^ β := by rw [abs_of_pos hux_pos]
      _ ≤ (C * (1 + ‖x‖) ^ α) / ‖x‖ ^ β :=
          div_le_div_of_nonneg_right hux_le (Real.rpow_nonneg hx0.le _)
      _ ≤ (C * ((2 : ℝ) ^ α * ‖x‖ ^ α)) / ‖x‖ ^ β := by gcongr
      _ = (C * (2 : ℝ) ^ α) * (‖x‖ ^ α * (‖x‖ ^ β)⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = (C * (2 : ℝ) ^ α) * ‖x‖ ^ (-(β - α)) := by
          rw [← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; congr 2; ring
  exact thmsingular_little_o hN op hk₁ hkN hs₀ hs₁ hp hu (fun x hx ↦ (hu_bd x hx).1) ho

/-- Nonexistence of positive half-space viscosity supersolutions in $\mathcal{S}$ for
$p \le 0$ satisfying $0 < u(x) \le C (1 + |x|)^\alpha$ with $0 < \alpha < 2s / (1 - p)$. -/
theorem thmsingular {N : ℕ} (hN : 1 ≤ N) (op : TruncLapKind)
    (hk₁ : 1 ≤ op.rank) (hkN : op.rank ≤ N) {s p α C : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : p ≤ 0) (hα₀ : 0 < α) (hα₁ : α < 2 * s / (1 - p)) (hC : 0 < C)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsHalfSpacePowSupersol op s p u)
    (hu_bd : ∀ x ∈ halfSpacePos N, 0 < u x ∧ u x ≤ C * (1 + ‖x‖) ^ α) : False :=
  thmsingular_of_nonneg_exp hN op hk₁ hkN hs₀ hs₁ hp hα₀.le hα₁ hC hu hu_bd

end SingularCase

/-! ### Sublinear case $0 < p \le 1$ -/

section SublinearCase

/-- Core growth-free sublinear Liouville lemma for $0 < p \le 1$ and admissible operators
$\mathcal{I} \in \{\mathcal{I}^-_N, \mathcal{I}^+_1, \dots, \mathcal{I}^+_N\}$ under a bound
$u(x) \le C (1 + |x|)^\alpha$ with $\alpha (1 - p) < 2s$. -/
theorem prop_1novprop1_core {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {s p α C : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hα₀ : 0 ≤ α) (hαp : α * (1 - p) < 2 * s) (hC : 0 < C)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWellDefViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ p) u)
    (hu_out : ∀ x ∉ halfSpacePos N, 0 ≤ u x)
    (hu_in : ∀ x ∈ halfSpacePos N, 0 ≤ u x)
    (hbd : ∀ x ∈ halfSpacePos N, u x ≤ C * (1 + ‖x‖) ^ α) :
    ∀ x ∈ halfSpacePos N, u x = 0 := by
  have hN1 : 1 ≤ N := by omega
  have hu_all_nn : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · exact hu_in x hx
    · exact hu_out x hx
  rcases strongMinimumPrinciple_wellDef hN hs₀ hs₁ op hop (isOpen_halfSpacePos N)
      (isConnected_halfSpacePos hN1).isPreconnected
      (isWellDefViscositySupersol_zero_of_nonneg_pow hu hu_in) hu_all_nn with
    hzero | hpos
  · exact hzero
  · exfalso
    obtain ⟨Cη, hCη_pos, hlb⟩ := cutoff_lower_bound_pos_wellDef hN op hop hs₀ hs₁ hp₀
    have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.2 hp₁
    have hq_pos : 0 < 2 * s - α * (1 - p) := sub_pos.2 hαp
    refine rpow_neg_two_s_mul_contradiction (C := Cη * (C * (5 : ℝ) ^ α) ^ (1 - p)) hq_pos ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R (hR : 1 ≤ R)
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    obtain ⟨hM1_pos, hineq⟩ := hlb u hu hu_out hpos R hR0
    have hxR_mem := four_smul_eLast_mem_halfSpacePos hN1 hR0
    have hxR_bd : u ((4 * R) • eLast N) ≤ (C * (5 : ℝ) ^ α) * R ^ α := by
      have h1 := hbd ((4 * R) • eLast N) hxR_mem
      rw [norm_four_smul_eLast hN1 hR0.le] at h1
      have h2 : (1 + 4 * R) ^ α ≤ (5 * R) ^ α :=
        Real.rpow_le_rpow (by linarith) (by linarith) hα₀
      rw [Real.mul_rpow (by norm_num) hR0.le] at h2
      calc u ((4 * R) • eLast N) ≤ C * (1 + 4 * R) ^ α := h1
        _ ≤ C * ((5 : ℝ) ^ α * R ^ α) := mul_le_mul_of_nonneg_left h2 hC.le
        _ = (C * (5 : ℝ) ^ α) * R ^ α := by ring
    have hM1_le : ballMinOne u R ≤ (C * (5 : ℝ) ^ α) * R ^ α :=
      (ballMinOne_le_at_four_smul_eLast hN1 hu_in hR0).trans hxR_bd
    have hM1_pow : (ballMinOne u R) ^ (1 - p) ≤
        (C * (5 : ℝ) ^ α) ^ (1 - p) * R ^ (α * (1 - p)) := by
      have hpow := Real.rpow_le_rpow hM1_pos.le hM1_le h1mp_nn
      rwa [Real.mul_rpow (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg hR0.le _), ← Real.rpow_mul hR0.le] at hpow
    calc (1 : ℝ) ≤ Cη * R ^ (-2 * s) * (ballMinOne u R) ^ (1 - p) := hineq
      _ ≤ Cη * R ^ (-2 * s) * ((C * (5 : ℝ) ^ α) ^ (1 - p) * R ^ (α * (1 - p))) := by gcongr
      _ = Cη * (C * (5 : ℝ) ^ α) ^ (1 - p) * (R ^ (-2 * s) * R ^ (α * (1 - p))) := by ring
      _ = Cη * (C * (5 : ℝ) ^ α) ^ (1 - p) * R ^ (-(2 * s - α * (1 - p))) := by
          rw [← Real.rpow_add hR0]; congr 2; ring

/-- Nonexistence of nontrivial nonnegative half-space supersolutions in $\mathcal{S}$ for
$0 < p \le 1$ and $\mathcal{I} \in \{\mathcal{I}^-_N, \mathcal{I}^+_1, \dots,
\mathcal{I}^+_N\}$. -/
theorem prop_1novprop1 {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsHalfSpacePowSupersol op s p u) (hu_nn : ∀ x ∈ halfSpacePos N, 0 ≤ u x) :
    ∀ x ∈ halfSpacePos N, u x = 0 := by
  rcases hu.1.1.2 with ⟨α, hα, C, hC, hbd⟩
  have hαp : α * (1 - p) < 2 * s := by
    calc α * (1 - p) ≤ α * 1 := mul_le_mul_of_nonneg_left (by linarith) hα.1
      _ = α := mul_one α
      _ < 2 * s := hα.2
  exact prop_1novprop1_core hN op hop hs₀ hs₁ hp₀ hp₁ hα.1 hαp hC
    (hu.1.toWellDef hs₀ hs₁) hu.2 hu_nn fun x _ ↦ (le_abs_self _).trans (hbd x)

/-- Growth-free generalization of the sublinear Liouville proposition for $0 < p < 1$ under
$|u(x)| \le C (1 + |x|)^\alpha$ with $0 \le \alpha < 2s / (1 - p)$. -/
theorem prop_1novprop1_remark {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {s p α C : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hα₀ : 0 ≤ α) (hα₁ : α < 2 * s / (1 - p)) (hC : 0 < C)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWellDefViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ p) u)
    (hu_nn : ∀ x, 0 ≤ u x) (hbd : ∀ x, |u x| ≤ C * (1 + ‖x‖) ^ α) :
    ∀ x ∈ halfSpacePos N, u x = 0 :=
  prop_1novprop1_core hN op hop hs₀ hs₁ hp₀ hp₁.le hα₀
    ((lt_div_iff₀ (sub_pos.2 hp₁)).1 hα₁) hC hu (fun x _ ↦ hu_nn x) (fun x _ ↦ hu_nn x)
    fun x _ ↦ (le_abs_self _).trans (hbd x)

/-- Growth-free sublinear Liouville property at $p = 1$ without any growth assumption at
infinity. -/
theorem prop_1novprop1_wellDef_eq_one {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWellDefViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ (1 : ℝ)) u)
    (hu_nn : ∀ x, 0 ≤ u x) :
    ∀ x ∈ halfSpacePos N, u x = 0 := by
  have hN1 : 1 ≤ N := by omega
  rcases strongMinimumPrinciple_wellDef hN hs₀ hs₁ op hop (isOpen_halfSpacePos N)
      (isConnected_halfSpacePos hN1).isPreconnected
      (isWellDefViscositySupersol_zero_of_nonneg_pow hu fun x _ ↦ hu_nn x) hu_nn with
    hzero | hpos
  · exact hzero
  · exfalso
    obtain ⟨C, hC_pos, hlb⟩ := cutoff_lower_bound_pos_wellDef hN op hop hs₀ hs₁ zero_lt_one
    refine rpow_neg_two_s_mul_contradiction (C := C) (q := 2 * s) (by linarith) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h := (hlb u hu (fun x _ ↦ hu_nn x) hpos R hR).2
    rw [sub_self, Real.rpow_zero, mul_one, show -2 * s = -(2 * s) by ring] at h
    exact h

/-- Growth-free sublinear Liouville remark at $p = 1$ for any polynomial growth exponent
$\alpha \ge 0$. -/
theorem prop_1novprop1_remark_eq_one {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {s α C : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 ≤ α) (hC : 0 < C)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWellDefViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ (1 : ℝ)) u)
    (hu_nn : ∀ x, 0 ≤ u x) (hbd : ∀ x, |u x| ≤ C * (1 + ‖x‖) ^ α) :
    ∀ x ∈ halfSpacePos N, u x = 0 :=
  prop_1novprop1_core hN op hop hs₀ hs₁ zero_lt_one le_rfl hα₀
    (by rw [sub_self, mul_zero]; linarith) hC hu (fun x _ ↦ hu_nn x) (fun x _ ↦ hu_nn x)
    fun x _ ↦ (le_abs_self _).trans (hbd x)

end SublinearCase

/-! ### Superlinear Liouville theorems -/

section SuperlinearCase

/-- Upward vertical translation $x \mapsto u(x + c e_N)$ ($c \ge 0$) preserves half-space power
viscosity supersolutions when $u \ge 0$ in $\mathbb{R}^N_+$. -/
theorem IsHalfSpacePowSupersol.translate_eLast {N : ℕ} (hN : 0 < N) {op : TruncLapKind}
    {s p c : ℝ} (hc : 0 ≤ c) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsHalfSpacePowSupersol op s p u) (hu_nn : ∀ x ∈ halfSpacePos N, 0 ≤ u x) :
    IsHalfSpacePowSupersol op s p (fun x ↦ u (x + c • eLast N)) := by
  let z : EuclideanSpace ℝ (Fin N) := c • eLast N
  have hmap : ∀ x ∈ halfSpacePos N, x + z ∈ halfSpacePos N := fun x hx ↦
    add_smul_eLast_mem_halfSpacePos hN hx hc
  have hu_all_nn : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · exact hu_nn x hx
    · exact hu.2 x hx
  rw [isHalfSpacePowSupersol_iff]
  refine ⟨?_, fun x _ ↦ hu_all_nn (x + z)⟩
  rw [isViscositySupersol_iff]
  refine ⟨hu.1.1.translate hmap,
    hu.1.2.1.comp (continuous_id.add continuous_const).continuousOn hmap, ?_⟩
  intro x₀ hx₀ r hr hball φ hφ hφ0 hφle
  have hsub : ∀ y ∈ Metric.ball (x₀ + z) r, y - z ∈ Metric.ball x₀ r := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    simpa [sub_sub, add_comm z x₀] using hy
  have hball' : Metric.ball (x₀ + z) r ⊆ halfSpacePos N := fun y hy ↦ by
    simpa only [sub_add_cancel] using hmap (y - z) (hball (hsub y hy))
  let φ' : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ φ (y - z)
  have hφ'_cd : ContDiffOn ℝ 2 φ' (Metric.closedBall (x₀ + z) r) := by
    have hmaps : MapsTo (fun y : EuclideanSpace ℝ (Fin N) ↦ y - z)
        (Metric.closedBall (x₀ + z) r) (Metric.closedBall x₀ r) := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      simpa [sub_sub, add_comm z x₀] using hy
    exact hφ.comp ((contDiff_id.sub contDiff_const).contDiffOn) hmaps
  have hφ'0 : φ' (x₀ + z) = u (x₀ + z) := by
    dsimp only [φ']
    rw [add_sub_cancel_right, hφ0]
  have hφ'le : ∀ y ∈ Metric.ball (x₀ + z) r, φ' y ≤ u y := fun y hy ↦ by
    have h := hφle (y - z) (hsub y hy)
    dsimp only [z] at h
    dsimp only [φ']
    rwa [sub_add_cancel] at h
  have hpatch : patchOnBall (fun x ↦ u (x + z)) φ x₀ r =
      fun x ↦ patchOnBall u φ' (x₀ + z) r (x + z) := by
    ext x
    by_cases hx : x ∈ Metric.ball x₀ r
    · have hxz : x + z ∈ Metric.ball (x₀ + z) r := by
        simpa [Metric.mem_ball, dist_add_right] using hx
      rw [patchOnBall_of_mem _ _ hx, patchOnBall_of_mem _ _ hxz]
      simp [φ']
    · have hxz : x + z ∉ Metric.ball (x₀ + z) r := by
        simpa [Metric.mem_ball, dist_add_right] using hx
      rw [patchOnBall_of_notMem _ _ hx, patchOnBall_of_notMem _ _ hxz]
  rw [hpatch, truncFracOp_translate]
  exact hu.1.2.2 (x₀ + z) (hmap x₀ hx₀) r hr hball' φ' hφ'_cd hφ'0 hφ'le

/-- Shared contradiction step combining a half-space decay estimate
$u(x) \ge c x_N / |x|^{q + 1}$ with the cutoff lower bound for $M_1(R)$ when $p > 1$ and
$q (p - 1) < 2s$. -/
theorem contradict_of_halfSpace_decay {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {s p q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p)
    (hq : 0 ≤ q) (hq_lt : q * (p - 1) < 2 * s)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpacePowSupersol op s p u)
    (hu_nn : ∀ x ∈ halfSpacePos N, 0 ≤ u x) {c : ℝ} (hc : 0 < c)
    (hdec : ∀ x ∈ halfSpacePos N, 1 < ‖x‖ → c * (lastCoord x / ‖x‖ ^ (q + 1)) ≤ u x) :
    False := by
  have hN1 : 1 ≤ N := by omega
  have hu_all_nn : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · exact hu_nn x hx
    · exact hu.2 x hx
  have hu_pos : ∀ x ∈ halfSpacePos N, 0 < u x := by
    rcases strongMinimumPrinciple hN hs₀ hs₁ op hop (isOpen_halfSpacePos N)
        (isConnected_halfSpacePos hN1).isPreconnected
        (isViscositySupersol_zero_of_nonneg_pow hu.1 hu_nn) hu_all_nn with
      hzero | hpos
    · exfalso
      let x₂ : EuclideanSpace ℝ (Fin N) := (2 : ℝ) • eLast N
      have hx₂_mem : x₂ ∈ halfSpacePos N := by
        rw [mem_halfSpacePos_iff, lastCoord_smul, lastCoord_eLast hN1, mul_one]; norm_num
      have hx₂_norm : 1 < ‖x₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_eLast hN1, mul_one]; norm_num
      have h0 := hzero x₂ hx₂_mem
      have hge := hdec x₂ hx₂_mem hx₂_norm
      have hpos_rhs : 0 < c * (lastCoord x₂ / ‖x₂‖ ^ (q + 1)) :=
        mul_pos hc (div_pos hx₂_mem (Real.rpow_pos_of_pos (zero_lt_one.trans hx₂_norm) _))
      linarith
    · exact hpos
  obtain ⟨C, hC_pos, hlb⟩ := cutoff_lower_bound_pos hN op hop hs₀ hs₁ (zero_lt_one.trans hp)
  let c' : ℝ := c * 4 / (6 : ℝ) ^ (q + 1)
  have hc'_pos : 0 < c' := by positivity
  refine rpow_neg_two_s_mul_contradiction (C := C * c' ^ (1 - p)) (sub_pos.2 hq_lt) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R (hR : 1 ≤ R)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨hM1_pos, hineq⟩ := hlb u hu hu_pos R hR0
  have hM1_lb : c' * R ^ (-q) ≤ ballMinOne u R := by
    rw [ballMinOne_def]
    refine le_csInf ⟨u ((5 * R) • eLast N),
        mem_image_of_mem u (mem_closedBall_self hR0.le)⟩ ?_
    rintro _ ⟨x, hx_cb, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hx_cb
    have hdiff : |lastCoord x - 5 * R| ≤ R := by
      have := abs_lastCoord_le_norm (x - (5 * R) • eLast N)
      rw [lastCoord_sub, lastCoord_smul, lastCoord_eLast hN1, mul_one] at this
      exact this.trans hx_cb
    have hx_lc : 4 * R ≤ lastCoord x := by linarith [(abs_le.1 hdiff).1]
    have hx_hp : x ∈ halfSpacePos N := by rw [mem_halfSpacePos_iff]; linarith
    have hx_gt1 : 1 < ‖x‖ := by
      have := (le_abs_self _).trans (abs_lastCoord_le_norm x)
      linarith
    have hx_norm_pos : 0 < ‖x‖ := zero_lt_one.trans hx_gt1
    have hx_le_6R : ‖x‖ ≤ 6 * R := by
      have htri := norm_le_norm_sub_add x ((5 * R) • eLast N)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_eLast hN1, mul_one] at htri
      linarith
    have hpow_le : ‖x‖ ^ (q + 1) ≤ (6 * R) ^ (q + 1) :=
      Real.rpow_le_rpow hx_norm_pos.le hx_le_6R (by linarith)
    have hquot : c' * R ^ (-q) ≤ c * (lastCoord x / ‖x‖ ^ (q + 1)) := by
      have h1 : (4 * R) / (6 * R) ^ (q + 1) ≤ lastCoord x / ‖x‖ ^ (q + 1) :=
        div_le_div₀ (by linarith) hx_lc (Real.rpow_pos_of_pos hx_norm_pos _) hpow_le
      have h2 : c' * R ^ (-q) = c * ((4 * R) / (6 * R) ^ (q + 1)) := by
        dsimp only [c']
        rw [Real.mul_rpow (by norm_num) hR0.le, Real.rpow_add hR0, Real.rpow_one,
          Real.rpow_neg hR0.le]
        have h6p : (6 : ℝ) ^ (q + 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hR0.ne', h6p]
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 hc.le
    exact hquot.trans (hdec x hx_hp hx_gt1)
  have h1mp_neg : 1 - p ≤ 0 := by linarith
  have hM1_pow : (ballMinOne u R) ^ (1 - p) ≤ c' ^ (1 - p) * R ^ (q * (p - 1)) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hc'_pos (Real.rpow_pos_of_pos hR0 _))
      hM1_lb h1mp_neg
    rwa [Real.mul_rpow hc'_pos.le (Real.rpow_nonneg hR0.le _), ← Real.rpow_mul hR0.le,
      show (-q) * (1 - p) = q * (p - 1) by ring] at hpow
  calc (1 : ℝ) ≤ C * R ^ (-2 * s) * (ballMinOne u R) ^ (1 - p) := hineq
    _ ≤ C * R ^ (-2 * s) * (c' ^ (1 - p) * R ^ (q * (p - 1))) := by gcongr
    _ = C * c' ^ (1 - p) * (R ^ (-2 * s) * R ^ (q * (p - 1))) := by ring
    _ = C * c' ^ (1 - p) * R ^ (-(2 * s - q * (p - 1))) := by
        rw [← Real.rpow_add hR0]; congr 2; ring

/-- Liouville theorem for $\mathcal{I}^-_N$ in the sublinear range $0 < p \le 1$. -/
theorem th_INsublinear {N : ℕ} (hN : 2 ≤ N) {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsHalfSpacePowSupersol (.min N) s p u) (hu_nn : ∀ x ∈ halfSpacePos N, 0 ≤ u x) :
    ∀ x ∈ halfSpacePos N, u x = 0 :=
  prop_1novprop1 hN (.min N) (Or.inl rfl) hs₀ hs₁ hp₀ hp₁ hu hu_nn

private lemma translated_halfSpace_props {k N : ℕ} (hN : 2 ≤ N)
    {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsHalfSpacePowSupersol (.max k) s p u) (hu_nn : ∀ x ∈ halfSpacePos N, 0 ≤ u x)
    (hpos : ∀ x ∈ halfSpacePos N, 0 < u x) :
    let u₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u (x + eLast N)
    IsHalfSpacePowSupersol (.max k) s p u₁ ∧
    IsViscositySupersol (.max k) s (halfSpacePos N) (fun _ _ ↦ 0) u₁ ∧
    LowerSemicontinuousOn u₁ (closure (halfSpacePos N)) ∧
    (∀ x ∈ closure (halfSpacePos N), 0 < u₁ x) ∧
    (∀ x, 0 ≤ u₁ x) := by
  have hN0 : 0 < N := by omega
  have hu₁ : IsHalfSpacePowSupersol (.max k) s p (fun x ↦ u (x + eLast N)) := by
    simpa only [one_smul] using hu.translate_eLast hN0 zero_le_one hu_nn
  have hmap : ∀ x ∈ closure (halfSpacePos N), x + eLast N ∈ halfSpacePos N := fun x hx ↦ by
    rw [closure_halfSpacePos hN0, Set.mem_ofPred_eq] at hx
    rw [mem_halfSpacePos_iff, lastCoord_add, lastCoord_eLast hN0]
    linarith
  have hu_all_nn : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · exact hu_nn x hx
    · exact hu.2 x hx
  refine ⟨hu₁, isViscositySupersol_zero_of_nonneg_pow hu₁.1
      (fun x hx ↦ (hpos (x + eLast N) (hmap x (subset_closure hx))).le),
    hu.1.2.1.comp (continuous_id.add continuous_const).continuousOn hmap,
    fun x hx ↦ hpos (x + eLast N) (hmap x hx),
    fun x ↦ hu_all_nn (x + eLast N)⟩

/-- Liouville theorem for $\mathcal{I}^+_k$: every nonnegative viscosity supersolution in
$\mathcal{S}$ vanishes identically in $\mathbb{R}^N_+$ when $0 < p < 1 + 2s / (\bar\gamma + 1)$
(with $s \in (0, 1/2)$ if $k = 1$, $s \in (0, 1)$ otherwise). -/
theorem th3 {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) (hN : 2 ≤ N)
    {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hk1 : k = 1 → s < 1 / 2)
    (hp₀ : 0 < p) (hp_lt : p < 1 + 2 * s / (gammaBar k s + 1))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpacePowSupersol (.max k) s p u)
    (hu_nn : ∀ x ∈ halfSpacePos N, 0 ≤ u x) :
    ∀ x ∈ halfSpacePos N, u x = 0 := by
  by_cases hp₁ : p ≤ 1
  · exact prop_1novprop1 hN (.max k) (Or.inr ⟨k, rfl, hk₀, hkN⟩) hs₀ hs₁ hp₀ hp₁ hu hu_nn
  · rw [not_le] at hp₁
    have hN1 : 1 ≤ N := by omega
    have hop : (.max k : TruncLapKind) = .min N ∨
        ∃ j, (.max k : TruncLapKind) = .max j ∧ 1 ≤ j ∧ j ≤ N :=
      Or.inr ⟨k, rfl, hk₀, hkN⟩
    have hu_all_nn : ∀ x, 0 ≤ u x := fun x ↦ by
      by_cases hx : x ∈ halfSpacePos N
      · exact hu_nn x hx
      · exact hu.2 x hx
    rcases strongMinimumPrinciple hN hs₀ hs₁ (.max k) hop (isOpen_halfSpacePos N)
        (isConnected_halfSpacePos hN1).isPreconnected
        (isViscositySupersol_zero_of_nonneg_pow hu.1 hu_nn) hu_all_nn with
      hzero | hpos
    · exact hzero
    · exfalso
      obtain ⟨hu₁, hu₁_zero, hu₁_lsc, hu₁_pos, hu₁_nn⟩ :=
        translated_halfSpace_props hN hs₀ hs₁ hu hu_nn hpos
      obtain ⟨c, hc, hdec⟩ := decayestimate hk₀ hkN hs₀ hs₁ hk1 hu₁_zero hu₁_lsc hu₁_pos hu₁_nn
      have hgb_pos : 0 < gammaBar k s := (gammaBar_spec hk₀ hs₀ hs₁ hk1).1.1
      have hq_nn : 0 ≤ gammaBar k s + 1 := by linarith
      have hq_lt : (gammaBar k s + 1) * (p - 1) < 2 * s := by
        rw [← lt_div_iff₀' (by linarith : 0 < gammaBar k s + 1)]
        linarith
      exact contradict_of_halfSpace_decay hN (.max k) hop hs₀ hs₁ hp₁ hq_nn hq_lt hu₁
        (fun x hx ↦ (hu₁_pos x (subset_closure hx)).le) hc
        fun x hx hx1 ↦ by
          rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
          exact hdec x hx hx1

/-- Liouville theorem for $\mathcal{I}^+_1$ when $1/2 \le s < 1$: every nonnegative viscosity
supersolution in $\mathcal{S}$ vanishes identically in $\mathbb{R}^N_+$ for
$0 < p < 1 / (1 - s)$. -/
theorem th4 {N : ℕ} (hN : 2 ≤ N) {s p : ℝ} (hs₀ : 1 / 2 ≤ s) (hs₁ : s < 1)
    (hp₀ : 0 < p) (hp_lt : p < 1 / (1 - s))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpacePowSupersol (.max 1) s p u)
    (hu_nn : ∀ x ∈ halfSpacePos N, 0 ≤ u x) :
    ∀ x ∈ halfSpacePos N, u x = 0 := by
  have hs_pos : 0 < s := by linarith
  by_cases hp₁ : p ≤ 1
  · exact prop_1novprop1 hN (.max 1) (Or.inr ⟨1, rfl, le_rfl, by omega⟩)
      hs_pos hs₁ hp₀ hp₁ hu hu_nn
  · rw [not_le] at hp₁
    have hN1 : 1 ≤ N := by omega
    have hop : (.max 1 : TruncLapKind) = .min N ∨
        ∃ j, (.max 1 : TruncLapKind) = .max j ∧ 1 ≤ j ∧ j ≤ N :=
      Or.inr ⟨1, rfl, le_rfl, hN1⟩
    have hu_all_nn : ∀ x, 0 ≤ u x := fun x ↦ by
      by_cases hx : x ∈ halfSpacePos N
      · exact hu_nn x hx
      · exact hu.2 x hx
    rcases strongMinimumPrinciple hN hs_pos hs₁ (.max 1) hop (isOpen_halfSpacePos N)
        (isConnected_halfSpacePos hN1).isPreconnected
        (isViscositySupersol_zero_of_nonneg_pow hu.1 hu_nn) hu_all_nn with
      hzero | hpos
    · exact hzero
    · exfalso
      obtain ⟨hu₁, hu₁_zero, hu₁_lsc, hu₁_pos, hu₁_nn⟩ :=
        translated_halfSpace_props hN hs_pos hs₁ hu hu_nn hpos
      rcases eq_or_lt_of_le hs₀ with rfl | hs_gt
      · have hp2 : p < 2 := by norm_num at hp_lt; exact hp_lt
        have hinv_gt : 1 < 1 / (p - 1) := (one_lt_div (sub_pos.2 hp₁)).2 (by linarith)
        let γ : ℝ := min (1 / 2) ((1 / (p - 1) - 1) / 2)
        have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num)⟩
        have hγ_lt : (γ + 1) * (p - 1) < 2 * (1 / 2 : ℝ) := by
          have h1 : γ + 1 < 1 / (p - 1) := by
            have := min_le_right (1 / 2 : ℝ) ((1 / (p - 1) - 1) / 2)
            dsimp only [γ]; linarith
          calc (γ + 1) * (p - 1) < (1 / (p - 1)) * (p - 1) :=
                mul_lt_mul_of_pos_right h1 (sub_pos.2 hp₁)
            _ = 2 * (1 / 2 : ℝ) := by rw [one_div_mul_cancel (sub_pos.2 hp₁).ne']; norm_num
        obtain ⟨c, hc, hdec⟩ :=
          decayestimate2 hN1 hs₀ hs₁ hu₁_zero hu₁_lsc hu₁_pos hu₁_nn γ hγ_mem
        exact contradict_of_halfSpace_decay hN (.max 1) hop hs_pos hs₁ hp₁
          (by linarith [hγ_mem.1]) hγ_lt hu₁
          (fun x hx ↦ (hu₁_pos x (subset_closure hx)).le) hc
          fun x hx hx1 ↦ by
            rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
            exact hdec x hx hx1
      · obtain ⟨c, hc, hdec⟩ :=
          decayestimate3 hN1 hs_gt hs₁ hu₁_zero hu₁_lsc hu₁_pos hu₁_nn
        have h2s_nn : 0 ≤ 2 - 2 * s := by linarith
        have h2s_lt : (2 - 2 * s) * (p - 1) < 2 * s := by
          have h1 : (1 - s) * p < 1 := (lt_div_iff₀' (sub_pos.2 hs₁)).1 hp_lt
          linarith
        exact contradict_of_halfSpace_decay hN (.max 1) hop hs_pos hs₁ hp₁ h2s_nn h2s_lt hu₁
          (fun x hx ↦ (hu₁_pos x (subset_closure hx)).le) hc
          fun x hx hx1 ↦ by
            simpa [show (2 - 2 * s) + 1 = 3 - 2 * s by ring] using hdec x hx hx1

end SuperlinearCase

/-! ### Global zero extension under $u \in LSC(\mathbb{R}^N)$ -/

section GlobalZeroExtension

/-- If a nonnegative lower semicontinuous function $u \in LSC(\mathbb{R}^N) \cap \mathcal{S}$
satisfies $\mathcal{I}^+_k u + u^p \le 0$ in $\mathbb{R}^N_+$ and vanishes identically in
$\mathbb{R}^N_+$, then $u \equiv 0$ on all of $\mathbb{R}^N$. -/
theorem th3_th4_global_zero_of_eq_zero {k N : ℕ} (hN : 2 ≤ N) (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp₀ : 0 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_nn : ∀ x, 0 ≤ u x) (hu : IsHalfSpacePowSupersol (.max k) s p u)
    (hu_eq0 : ∀ x ∈ halfSpacePos N, u x = 0) :
    ∀ x, u x = 0 := by
  have hN0 : 0 < N := by omega
  by_contra hnot
  push Not at hnot
  obtain ⟨y₀, hy₀_ne⟩ := hnot
  have hy₀_pos : 0 < u y₀ := lt_of_le_of_ne (hu_nn y₀) hy₀_ne.symm
  have hy₀_out : y₀ ∉ halfSpacePos N := fun h ↦ hy₀_ne (hu_eq0 y₀ h)
  have hy₀_lc : lastCoord y₀ ≤ 0 := not_lt.1 (mem_halfSpacePos_iff.not.1 hy₀_out)
  let x₀ : EuclideanSpace ℝ (Fin N) := eLast N
  have hx₀_mem : x₀ ∈ halfSpacePos N := eLast_mem_halfSpacePos hN0
  have hx₀_eq : u x₀ = 0 := hu_eq0 x₀ hx₀_mem
  have hd_ge : 1 ≤ ‖y₀ - x₀‖ := by
    have hlc : 1 ≤ lastCoord (x₀ - y₀) := by
      rw [lastCoord_sub, show lastCoord x₀ = 1 from lastCoord_eLast hN0]; linarith
    have habs := abs_lastCoord_le_norm (x₀ - y₀)
    rw [norm_sub_rev] at habs
    exact hlc.trans ((le_abs_self _).trans habs)
  set d : ℝ := ‖y₀ - x₀‖
  have hd_pos : 0 < d := zero_lt_one.trans_le hd_ge
  let v : EuclideanSpace ℝ (Fin N) := d⁻¹ • (y₀ - x₀)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  obtain ⟨ξ, hξ0⟩ := exists_frame_first_eq_unit hk₀ hkN hv_norm
  have hball_sub : Metric.ball x₀ (1 / 2) ⊆ halfSpacePos N :=
    ball_subset_halfSpacePos (by rw [show lastCoord x₀ = 1 from lastCoord_eLast hN0]; norm_num)
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := patchOnBall u 0 x₀ (1 / 2)
  have hvisc : truncFracOp (.max k) s ψ x₀ + (u x₀) ^ p ≤ 0 :=
    hu.1.2.2 x₀ hx₀_mem (1 / 2) (by norm_num) hball_sub 0 contDiffOn_const hx₀_eq.symm
      fun x _ ↦ hu_nn x
  rw [hx₀_eq, Real.zero_rpow hp₀.ne', add_zero, truncFracOp_max] at hvisc
  have hψ_mem : MemGrowthSpace s ψ := hu.1.1.patchOnBall (by norm_num) continuousOn_const
  have hψ_x0 : ψ x₀ = 0 := patchOnBall_of_mem u 0 (mem_ball_self (by norm_num))
  have hψ_nn : ∀ z, 0 ≤ ψ z := fun z ↦ by
    dsimp only [ψ]
    by_cases hz : z ∈ Metric.ball x₀ (1 / 2)
    · rw [patchOnBall_of_mem u 0 hz]
      simp
    · rw [patchOnBall_of_notMem u 0 hz]; exact hu_nn z
  have hqψ : HasQuadDiffAt ψ x₀ (1 / 2) 0 := by
    refine ⟨by norm_num, le_rfl, fun h hh ↦ ?_⟩
    have hp_mem : x₀ + h ∈ Metric.ball x₀ (1 / 2) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hh
    have hm_mem : x₀ - h ∈ Metric.ball x₀ (1 / 2) := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hh
    dsimp only [ψ]
    rw [patchOnBall_of_mem u 0 hp_mem, patchOnBall_of_mem u 0 hm_mem,
      patchOnBall_of_mem u 0 (mem_ball_self (by norm_num))]
    simp
  have hsum_le : frameSumOp s ξ ψ x₀ ≤ 0 :=
    (frameSumOp_le_truncFracOpMax hs₀ hs₁ hψ_mem hx₀_mem hqψ ξ).trans hvisc
  have hdir_nn : ∀ {w : EuclideanSpace ℝ (Fin N)}, ‖w‖ = 1 → 0 ≤ dirFracOp s w ψ x₀ :=
    fun hw ↦ by
      rw [dirFracOp_def]
      refine mul_nonneg (fracConst_pos hs₀ hs₁).le ?_
      refine setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦ ?_
      rw [secondDiffIntegrand_def, hψ_x0, mul_zero, sub_zero]
      exact div_nonneg (add_nonneg (hψ_nn _) (hψ_nn _)) (Real.rpow_nonneg (le_of_lt hτ) _)
  have hdir_le_sum : dirFracOp s v ψ x₀ ≤ frameSumOp s ξ ψ x₀ := by
    rw [frameSumOp_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hk₀⟩), hξ0]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ ↦ hdir_nn (norm_frameVec ξ i))
  obtain ⟨ρ₁, hρ₁, hball_ρ₁⟩ :=
    Metric.mem_nhds_iff.1 (hu_lsc y₀ (u y₀ / 2) (half_lt_self hy₀_pos))
  set ρ : ℝ := min ρ₁ (1 / 4)
  have hρ_pos : 0 < ρ := lt_min hρ₁ (by norm_num)
  have hρ_le : ρ ≤ 1 / 4 := min_le_right _ _
  have hint_pos : 0 < ∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand s v ψ x₀ τ := by
    have hint_v := integrableOn_secondDiffIntegrand hs₀ hs₁ hψ_mem hx₀_mem hqψ hv_norm
    have hnn_ae : ∀ᵐ τ ∂volume.restrict (Set.Ioi (0 : ℝ)),
        0 ≤ secondDiffIntegrand s v ψ x₀ τ :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by
        rw [secondDiffIntegrand_def, hψ_x0, mul_zero, sub_zero]
        exact div_nonneg (add_nonneg (hψ_nn _) (hψ_nn _)) (Real.rpow_nonneg hτ.le _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_ae hint_v]
    have hsub_supp : Set.Ioo (d - ρ) (d + ρ) ⊆
        Function.support (secondDiffIntegrand s v ψ x₀) ∩ Set.Ioi 0 := fun τ hτ ↦ by
      have hτ_gt_half : 1 / 2 < τ := by linarith [hτ.1, hd_ge, hρ_le]
      have hτ_pos : 0 < τ := lt_trans (by norm_num) hτ_gt_half
      have hxτ_out : x₀ + τ • v ∉ Metric.ball x₀ (1 / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hτ_pos.le, hv_norm, mul_one]
        linarith
      have hxτ_near : x₀ + τ • v ∈ Metric.ball y₀ ρ₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have heq : x₀ + τ • v - y₀ = (τ - d) • v := by
          have hdv : d • v = y₀ - x₀ := smul_inv_smul₀ hd_pos.ne' (y₀ - x₀)
          rw [sub_smul, hdv]; abel
        rw [heq, norm_smul, hv_norm, mul_one, Real.norm_eq_abs]
        exact (abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).trans_le (min_le_left _ _)
      have hval : 0 < secondDiffIntegrand s v ψ x₀ τ := by
        rw [secondDiffIntegrand_def, hψ_x0, mul_zero, sub_zero]
        refine div_pos ?_ (Real.rpow_pos_of_pos hτ_pos _)
        have h1 : 0 < ψ (x₀ + τ • v) := by
          dsimp only [ψ]
          rw [patchOnBall_of_notMem u 0 hxτ_out]
          exact (half_pos hy₀_pos).trans (hball_ρ₁ hxτ_near)
        linarith [hψ_nn (x₀ - τ • v)]
      exact ⟨hval.ne', hτ_pos⟩
    have hIoo_pos : 0 < volume (Set.Ioo (d - ρ) (d + ρ)) :=
      isOpen_Ioo.measure_pos volume ⟨d, by linarith, by linarith⟩
    exact lt_of_lt_of_le hIoo_pos (measure_mono hsub_supp)
  have hdir_pos : 0 < dirFracOp s v ψ x₀ := by
    rw [dirFracOp_def]
    exact mul_pos (fracConst_pos hs₀ hs₁) hint_pos
  linarith

/-- Global Liouville theorem for $\mathcal{I}^+_k$: every nonnegative lower semicontinuous
supersolution on $\mathbb{R}^N$ in $\mathcal{S}$ vanishes everywhere on $\mathbb{R}^N$ when
$0 < p < 1 + 2s / (\bar\gamma + 1)$. -/
theorem th3_global_zero {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) (hN : 2 ≤ N)
    {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hk1 : k = 1 → s < 1 / 2)
    (hp₀ : 0 < p) (hp_lt : p < 1 + 2 * s / (gammaBar k s + 1))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_nn : ∀ x, 0 ≤ u x) (hu : IsHalfSpacePowSupersol (.max k) s p u) :
    ∀ x, u x = 0 :=
  th3_th4_global_zero_of_eq_zero hN hk₀ hkN hs₀ hs₁ hp₀ hu_lsc hu_nn hu
    (th3 hk₀ hkN hN hs₀ hs₁ hk1 hp₀ hp_lt hu fun x _ ↦ hu_nn x)

/-- Global Liouville theorem for $\mathcal{I}^+_1$ when $1/2 \le s < 1$: every nonnegative
lower semicontinuous supersolution on $\mathbb{R}^N$ in $\mathcal{S}$ vanishes everywhere on
$\mathbb{R}^N$ for $0 < p < 1 / (1 - s)$. -/
theorem th4_global_zero {N : ℕ} (hN : 2 ≤ N) {s p : ℝ} (hs₀ : 1 / 2 ≤ s) (hs₁ : s < 1)
    (hp₀ : 0 < p) (hp_lt : p < 1 / (1 - s))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_nn : ∀ x, 0 ≤ u x) (hu : IsHalfSpacePowSupersol (.max 1) s p u) :
    ∀ x, u x = 0 :=
  th3_th4_global_zero_of_eq_zero hN le_rfl (by omega) (by linarith) hs₁ hp₀ hu_lsc hu_nn hu
    (th4 hN hs₀ hs₁ hp₀ hp_lt hu fun x _ ↦ hu_nn x)

end GlobalZeroExtension

/-! ### Non-global counterexample for $\mathcal{I}^-_N$ -/

section NonGlobalCounterexample

private lemma norm_sub_gt_sqrt_two_mul_of_mem_halfSpacePos {N : ℕ} {r : ℝ}
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ halfSpacePos N)
    (hy : lastCoord y ≤ -Real.sqrt 2 * r) :
    Real.sqrt 2 * r < ‖x - y‖ := by
  have hx_lc : 0 < lastCoord x := mem_halfSpacePos_iff.1 hx
  have h1 : Real.sqrt 2 * r < lastCoord (x - y) := by
    rw [lastCoord_sub]
    linarith
  exact h1.trans_le ((le_abs_self _).trans (abs_lastCoord_le_norm (x - y)))

/-- Non-global counterexample for $\mathcal{I}^-_N$: for every $p > 0$, bounded nonnegative
lower semicontinuous functions supported in a ball $B_r(y)$ with $y_N \le -\sqrt{2} r$ are
viscosity supersolutions of $\mathcal{I}^-_N u + u^p \le 0$ in $\mathbb{R}^N_+$ that vanish
in $\mathbb{R}^N_+$ while remaining nontrivial in $\mathbb{R}^N \setminus \mathbb{R}^N_+$. -/
theorem example_311224eq3 {N : ℕ} (hN : 2 ≤ N) {s p r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp₀ : 0 < p) (hr : 0 < r) {y : EuclideanSpace ℝ (Fin N)}
    (hy : lastCoord y ≤ -Real.sqrt 2 * r) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_lsc : LowerSemicontinuousOn f (Metric.ball y r))
    (hf_bd : ∃ M, ∀ x ∈ Metric.ball y r, |f x| ≤ M)
    (hf_nn : ∀ x ∈ Metric.ball y r, 0 ≤ f x)
    (hf_pos : ∃ w ∈ Metric.ball y r, 0 < f w) :
    let u : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ by classical exact if x ∈ Metric.ball y r then f x else 0
    LowerSemicontinuous u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧ (∀ x, 0 ≤ u x) ∧
    (∀ x ∈ halfSpacePos N, u x = 0) ∧ (∃ x ∉ halfSpacePos N, 0 < u x) ∧
    IsHalfSpacePowSupersol (.min N) s p u := by
  intro u
  have hN1 : 1 ≤ N := by omega
  have hsqrt2 : 1 < Real.sqrt 2 := (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_eq rfl
  have hlsc : LowerSemicontinuous u := by
    intro x a hax
    by_cases hx : x ∈ Metric.ball y r
    · have hfx : a < f x := by
        dsimp only [u] at hax
        split_ifs at hax
        exact hax
      have hev : ∀ᶠ z in 𝓝[Metric.ball y r] x, a < f z := hf_lsc x hx a hfx
      rw [Metric.isOpen_ball.nhdsWithin_eq hx] at hev
      filter_upwards [hev, Metric.isOpen_ball.mem_nhds hx] with z hfz hz
      dsimp only [u]
      split_ifs
      exact hfz
    · have ha0 : a < 0 := by
        dsimp only [u] at hax
        split_ifs at hax
        exact hax
      filter_upwards with z
      dsimp only [u]
      split_ifs with hz
      · exact ha0.trans_le (hf_nn z hz)
      · exact ha0
  obtain ⟨M₀, hM₀⟩ := hf_bd
  have hbd : ∃ M, ∀ x, |u x| ≤ M := ⟨max M₀ 0, fun x ↦ by
    dsimp only [u]
    split_ifs with hx
    · exact (hM₀ x hx).trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _⟩
  have hnn : ∀ x, 0 ≤ u x := fun x ↦ by
    dsimp only [u]
    split_ifs with hx
    · exact hf_nn x hx
    · exact le_rfl
  have heq0 : ∀ x ∈ halfSpacePos N, u x = 0 := fun x hx ↦ by
    have hgt := norm_sub_gt_sqrt_two_mul_of_mem_halfSpacePos hx hy
    have hnot : x ∉ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt]
      nlinarith
    dsimp only [u]
    split_ifs
    rfl
  have hpos_out : ∃ x ∉ halfSpacePos N, 0 < u x := by
    obtain ⟨w, hw_ball, hw_pos⟩ := hf_pos
    refine ⟨w, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hw_ball
      have hdiff : lastCoord w - lastCoord y < r := by
        rw [← lastCoord_sub]
        exact (le_abs_self _).trans_lt ((abs_lastCoord_le_norm (w - y)).trans_lt hw_ball)
      have hneg : lastCoord w < 0 := by nlinarith
      rw [mem_halfSpacePos_iff, not_lt]
      exact hneg.le
    · dsimp only [u]
      split_ifs
      exact hw_pos
  refine ⟨hlsc, hbd, hnn, heq0, hpos_out, ⟨?_, hlsc.lowerSemicontinuousOn _, ?_⟩,
    fun x _ ↦ hnn x⟩
  · obtain ⟨M, hM⟩ := hbd
    have hmeas : Measurable u := measurable_of_Ioi fun a ↦ (hlsc.isOpen_preimage a).measurableSet
    exact MemGrowthSpaceOn.of_bounded hs₀ (halfSpacePos N) hmeas hM
  · intro x₀ hx₀ r₀ hr₀ _ φ hφ hφ0 hφle
    have hx₀_eq : u x₀ = 0 := heq0 x₀ hx₀
    have hd_gt : Real.sqrt 2 * r < ‖x₀ - y‖ :=
      norm_sub_gt_sqrt_two_mul_of_mem_halfSpacePos hx₀ hy
    have hd_pos : 0 < ‖x₀ - y‖ := lt_trans (by positivity) hd_gt
    set d : ℝ := ‖x₀ - y‖
    let v : EuclideanSpace ℝ (Fin N) := d⁻¹ • (x₀ - y)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
    obtain ⟨ξ, hξ_inner⟩ := exists_frame_inner_eq_inv_sqrt hN1 hv_norm
    have hnot_ball : ∀ (i : Fin N) (τ : ℝ), x₀ + τ • frameVec ξ i ∉ Metric.ball y r := by
      intro i τ
      set w : EuclideanSpace ℝ (Fin N) := frameVec ξ i
      have hsq_gt : r ^ 2 < ‖x₀ + τ • w - y‖ ^ 2 := by
        have hrew : x₀ + τ • w - y = (x₀ - y) + τ • w := by abel
        rw [hrew, norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_frameVec, mul_one, sq_abs]
        have hin : ⟪x₀ - y, τ • w⟫_ℝ = τ * (d / Real.sqrt N) := by
          have hdv : x₀ - y = d • v := (smul_inv_smul₀ hd_pos.ne' (x₀ - y)).symm
          rw [real_inner_smul_right, hdv, real_inner_smul_left, hξ_inner i]
          ring
        rw [hin]
        have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
        have hNpos : (0 : ℝ) < N := by linarith
        have hsqN : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
        have hinv : (d / Real.sqrt N) ^ 2 = d ^ 2 / (N : ℝ) := by rw [div_pow, hsqN]
        have hcomp : d ^ 2 + 2 * (τ * (d / Real.sqrt N)) + τ ^ 2 =
            (τ + d / Real.sqrt N) ^ 2 + (1 - 1 / (N : ℝ)) * d ^ 2 := by
          calc d ^ 2 + 2 * (τ * (d / Real.sqrt N)) + τ ^ 2
              = (τ + d / Real.sqrt N) ^ 2 + (d ^ 2 - (d / Real.sqrt N) ^ 2) := by ring
            _ = (τ + d / Real.sqrt N) ^ 2 + (1 - 1 / (N : ℝ)) * d ^ 2 := by
                rw [hinv]; ring
        rw [hcomp]
        have hhalf : (1 / 2 : ℝ) * d ^ 2 ≤ (1 - 1 / (N : ℝ)) * d ^ 2 := by
          have : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN2
          nlinarith [sq_nonneg d]
        have hr_sq : r ^ 2 < (1 / 2 : ℝ) * d ^ 2 := by
          have h2 : (Real.sqrt 2 * r) ^ 2 < d ^ 2 :=
            sq_lt_sq' (by nlinarith [Real.sqrt_nonneg 2, hr]) hd_gt
          rw [mul_pow, Real.sq_sqrt (by norm_num)] at h2
          linarith
        linarith [sq_nonneg (τ + d / Real.sqrt N)]
      rw [Metric.mem_ball, dist_eq_norm, not_lt]
      by_contra hlt
      nlinarith [norm_nonneg (x₀ + τ • w - y), hr]
    let ψ : EuclideanSpace ℝ (Fin N) → ℝ := patchOnBall u φ x₀ r₀
    have hψ_mem : MemGrowthSpace s ψ := by
      obtain ⟨M, hM⟩ := hbd
      have hmeas : Measurable u := measurable_of_Ioi fun a ↦ (hlsc.isOpen_preimage a).measurableSet
      exact (MemGrowthSpaceOn.of_bounded hs₀ (halfSpacePos N) hmeas hM).patchOnBall hr₀
        hφ.continuousOn
    have hψ_at : ContDiffAt ℝ 2 ψ x₀ :=
      ((hφ.contDiffWithinAt (mem_closedBall_self hr₀.le)).contDiffAt
        (mem_nhds_iff.2 ⟨r₀, hr₀, ball_subset_closedBall⟩)).congr_of_eventuallyEq
        (Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hr₀))
          fun _ hz ↦ patchOnBall_of_mem u φ hz)
    obtain ⟨_, _, hqψ⟩ := hasQuadDiffAt_of_contDiffAt hψ_at
    have hψ_le_u : ∀ z, ψ z ≤ u z := fun z ↦ by
      dsimp only [ψ]
      by_cases hz : z ∈ Metric.ball x₀ r₀
      · rw [patchOnBall_of_mem u φ hz]; exact hφle z hz
      · rw [patchOnBall_of_notMem u φ hz]
    have hψ_x0 : ψ x₀ = 0 := by
      dsimp only [ψ]
      rw [patchOnBall_of_mem u φ (mem_ball_self hr₀), hφ0, hx₀_eq]
    have hdir_nonpos : ∀ i : Fin N, dirFracOp s (frameVec ξ i) ψ x₀ ≤ 0 := fun i ↦ by
      rw [dirFracOp_def]
      refine mul_nonpos_of_nonneg_of_nonpos (fracConst_pos hs₀ hs₁).le ?_
      rw [← neg_nonneg, ← integral_neg]
      refine setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
      rw [neg_nonneg, secondDiffIntegrand_def, hψ_x0, mul_zero, sub_zero]
      have hu_p : u (x₀ + τ • frameVec ξ i) = 0 := by
        dsimp only [u]
        split_ifs with hm
        · exact absurd hm (hnot_ball i τ)
        · rfl
      have hu_m : u (x₀ - τ • frameVec ξ i) = 0 := by
        have hm' : x₀ - τ • frameVec ξ i ∉ Metric.ball y r := by
          simpa [sub_eq_add_neg, neg_smul] using hnot_ball i (-τ)
        dsimp only [u]
        split_ifs
        rfl
      have hp_le : ψ (x₀ + τ • frameVec ξ i) ≤ 0 := (hψ_le_u _).trans hu_p.le
      have hm_le : ψ (x₀ - τ • frameVec ξ i) ≤ 0 := (hψ_le_u _).trans hu_m.le
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hτ.le _)
    have hsum_nonpos : frameSumOp s ξ ψ x₀ ≤ 0 := by
      rw [frameSumOp_def]
      exact Finset.sum_nonpos fun i _ ↦ hdir_nonpos i
    have hmin_le : truncFracOp (.min N) s ψ x₀ ≤ 0 := by
      rw [truncFracOp_min]
      exact (truncFracOpMin_le_frameSumOp hs₀ hs₁ hψ_mem hx₀ hqψ ξ).trans hsum_nonpos
    dsimp only
    rw [hx₀_eq, Real.zero_rpow hp₀.ne', add_zero]
    exact hmin_le

end NonGlobalCounterexample

/-! ### Confirmed source discrepancy disproofs and sharp repairs -/

section ConfirmedErrata

private lemma cNPlusTail_bounds {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < ∫ τ in Set.Ioi (Real.sqrt N),
      (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) / τ ^ (1 + 2 * s) ∧
    ∫ τ in Set.Ioi (Real.sqrt N),
      (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) / τ ^ (1 + 2 * s) ≤
      (Real.sqrt N) ^ (-2 * s) / (2 * s) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  let f : ℝ → ℝ := fun τ ↦
    (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) / τ ^ (1 + 2 * s)
  have hq_gt : ∀ τ ∈ Set.Ioi (Real.sqrt N), 1 < 1 + τ ^ 2 - (2 / Real.sqrt N) * τ :=
    fun τ (hτ : Real.sqrt N < τ) ↦ by
      have hmul : 2 < τ * Real.sqrt N := by
        nlinarith [mul_lt_mul_of_pos_right hτ hsqN, Real.mul_self_sqrt hNpos.le]
      have hpos : 0 < τ * (τ * Real.sqrt N - 2) / Real.sqrt N :=
        div_pos (mul_pos (hsqN.trans hτ) (sub_pos.2 hmul)) hsqN
      have hsub : 0 < τ ^ 2 - (2 / Real.sqrt N) * τ := by
        rwa [show τ ^ 2 - (2 / Real.sqrt N) * τ =
            τ * (τ * Real.sqrt N - 2) / Real.sqrt N by field_simp [hsqN.ne']]
      linarith
  have hint_dom : IntegrableOn (fun τ : ℝ ↦ τ ^ (-1 - 2 * s)) (Set.Ioi (Real.sqrt N)) :=
    integrableOn_Ioi_rpow_of_lt (a := -1 - 2 * s) (by linarith) hsqN
  have hle_dom : ∀ τ ∈ Set.Ioi (Real.sqrt N), f τ ≤ τ ^ (-1 - 2 * s) := fun τ hτ ↦ by
    have hτ0 : 0 < τ := hsqN.trans hτ
    have hpow_le : (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hq_gt τ hτ).le (by linarith)
    rw [show f τ = (1 + τ ^ 2 - (2 / Real.sqrt N) * τ) ^ (-γ / 2) * τ ^ (-1 - 2 * s) by
      dsimp only [f]; rw [div_eq_mul_inv, ← Real.rpow_neg hτ0.le]; congr 2; ring]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hτ0.le _) hpow_le
  have hpos_ae : ∀ τ ∈ Set.Ioi (Real.sqrt N), 0 < f τ := fun τ hτ ↦
    div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans (hq_gt τ hτ)) _)
      (Real.rpow_pos_of_pos (hsqN.trans hτ) _)
  have hint_f : IntegrableOn f (Set.Ioi (Real.sqrt N)) := by
    refine hint_dom.mono' (by fun_prop : Measurable f).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_
    rw [Real.norm_of_nonneg (hpos_ae τ hτ).le]
    exact hle_dom τ hτ
  refine ⟨?_, ?_⟩
  · rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ (hpos_ae τ hτ).le) hint_f,
      inter_eq_right.2 fun τ hτ ↦ (hpos_ae τ hτ).ne']
    exact isOpen_Ioi.measure_pos volume nonempty_Ioi
  · calc ∫ τ in Set.Ioi (Real.sqrt N), f τ
        ≤ ∫ τ in Set.Ioi (Real.sqrt N), τ ^ (-1 - 2 * s) :=
          setIntegral_mono_on hint_f hint_dom measurableSet_Ioi hle_dom
      _ = (Real.sqrt N) ^ (-2 * s) / (2 * s) := by
          rw [integral_Ioi_rpow_neg_sub_one hsqN (by linarith : 0 < 2 * s)]
          ring_nf

/-- Witness showing that $c(\gamma) < c_N^+(\gamma)$ for sufficiently large $\gamma > 0$. -/
theorem erratum_0701peq2_witness {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ γ > 0, cRadial N s γ < cNPlus N s γ := by
  let B : ℝ := (Real.sqrt N) ^ (-2 * s) / (2 * s)
  obtain ⟨R, hR⟩ := tendsto_atTop_atTop.1 (tendsto_cRadial_atTop hN hs₀ hs₁) (B + 1)
  set γ : ℝ := max R 1
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hc_gt : B + 1 ≤ cRadial N s γ := hR γ (le_max_left R 1)
  have hB_nn : 0 ≤ B := by
    have hsqN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
    positivity
  have hc_pos : 0 < cRadial N s γ := by linarith
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hmul : cRadial N s γ ≤ ((N : ℝ) - 1) * cRadial N s γ :=
    le_mul_of_one_le_left hc_pos.le (by linarith)
  have htail := (cNPlusTail_bounds hN hs₀ hs₁ hγ_pos.le).2
  refine ⟨γ, hγ_pos, ?_⟩
  rw [cNPlus_def]
  linarith

/-- Disproof of the unrestricted source inequality $c_N^+(\gamma) < c(\gamma)$ for all
$\gamma > 0$. -/
theorem erratum_0701peq2_disproof {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ¬ ∀ γ > 0, cNPlus N s γ < cRadial N s γ := by
  intro h
  obtain ⟨γ, hγ, hlt⟩ := erratum_0701peq2_witness hN hs₀ hs₁
  exact (hlt.trans (h γ hγ)).false

/-- Valid replacement inequality for all $\gamma > 0$: $c_N^+(\gamma) < N c(\gamma)$. -/
theorem erratum_0701peq2_repair_mul {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∀ γ > 0, cNPlus N s γ < (N : ℝ) * cRadial N s γ := fun γ hγ ↦ by
  rw [cNPlus_def]
  linarith [(cNPlusTail_bounds hN hs₀ hs₁ hγ.le).1]

/-- Valid replacement inequality on $(0, \tilde{\gamma}(N, s)]$: $c_N^+(\gamma) < c(\gamma)$. -/
theorem erratum_0701peq2_repair_le_gammaTilde {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) :
    ∀ γ, 0 < γ → γ ≤ gammaTilde N s → cNPlus N s γ < cRadial N s γ := fun γ hγ₀ hγ_le ↦ by
  obtain ⟨_, hroot, hneg, _⟩ := gammaTilde_spec hN hs₀ hs₁
  have hc_nonpos : cRadial N s γ ≤ 0 := by
    rcases eq_or_lt_of_le hγ_le with rfl | hlt
    · exact hroot.le
    · exact (hneg γ ⟨hγ₀, hlt⟩).le
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hle : (N : ℝ) * cRadial N s γ ≤ cRadial N s γ := by nlinarith
  exact (erratum_0701peq2_repair_mul hN hs₀ hs₁ γ hγ₀).trans_le hle

/-- Sharp replacement inequality on $(0, \gamma^+(N, s)]$: $c_N^+(\gamma) < c(\gamma)$. -/
theorem erratum_0701peq2_repair_le_gammaPlus {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) :
    ∀ γ, 0 < γ → γ ≤ gammaPlus N s → cNPlus N s γ < cRadial N s γ := fun γ hγ₀ hγ_le ↦ by
  by_cases hle : γ ≤ gammaTilde N s
  · exact erratum_0701peq2_repair_le_gammaTilde hN hs₀ hs₁ γ hγ₀ hle
  · rw [not_le] at hle
    have hc_pos : 0 < cRadial N s γ := (gammaTilde_spec hN hs₀ hs₁).2.2.2 γ hle
    obtain ⟨_, hroot, hneg, _⟩ := lemma_T49_1 hN hs₀ hs₁
    have hcN_nonpos : cNPlus N s γ ≤ 0 := by
      rcases eq_or_lt_of_le hγ_le with rfl | hlt
      · exact hroot.le
      · exact (hneg γ ⟨hγ₀, hlt⟩).le
    exact hcN_nonpos.trans_lt hc_pos

/-- Disproof of the strict inequality step $-y_N > \sqrt{2} r$ at the boundary case
$y_N = -\sqrt{2} r$. -/
theorem erratum_311224eq3_step_disproof {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    let y : EuclideanSpace ℝ (Fin N) := (-Real.sqrt 2 * r) • eLast N
    y ∉ closure (halfSpacePos N) ∧ lastCoord y ≤ -Real.sqrt 2 * r ∧
      ¬ (-lastCoord y > Real.sqrt 2 * r) := by
  intro y
  have hN0 : 0 < N := by omega
  have hlc : lastCoord y = -Real.sqrt 2 * r := by
    dsimp only [y]
    rw [lastCoord_smul, lastCoord_eLast hN0, mul_one]
  refine ⟨?_, hlc.le, ?_⟩
  · rw [closure_halfSpacePos hN0, mem_ofPred_eq, hlc, not_le]
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    nlinarith
  · rw [hlc]
    linarith

/-- Sharp repair of the boundary distance step: for every $x \in \mathbb{R}^N_+$ and
$y \in \mathbb{R}^N$ with $y_N \le -\sqrt{2} r$, $|x - y| > \sqrt{2} r$. -/
theorem erratum_311224eq3_step_repair {N : ℕ} {r : ℝ} {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) (hy : lastCoord y ≤ -Real.sqrt 2 * r) :
    Real.sqrt 2 * r < ‖x - y‖ :=
  norm_sub_gt_sqrt_two_mul_of_mem_halfSpacePos hx hy

end ConfirmedErrata

end Papers.arxiv_2501_08657

end
