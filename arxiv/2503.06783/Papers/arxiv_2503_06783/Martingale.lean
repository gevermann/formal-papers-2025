module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Stefano Favaro, "A new look
   on large deviations and concentration inequalities for the Ewens-Pitman model",
   arXiv:2503.06783, https://arxiv.org/abs/2503.06783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2503_06783.Model

import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Pitman Martingale, MGF Change-of-Measure, and CRP Recurrences

Formalizes Pitman's positive $\mathbb{P}_{\alpha,0}$-martingale $M_n(\alpha, \theta)$, the
change-of-measure factorization $m_n(t) = c_n(\alpha, \theta) I_n(t)$ for the moment-generating
function of $K_n$, global differentiability of $m_n$, the Chinese restaurant process
differential-difference recurrences for $m_n(t)$, and the exact expectation
$\mathbb{E}_{\alpha,0}[K_n]$.

## Main declarations

- `Papers.arxiv_2503_06783.epAn`, `Papers.arxiv_2503_06783.epCn`,
  `Papers.arxiv_2503_06783.epMartingale`, `Papers.arxiv_2503_06783.epMGF`,
  `Papers.arxiv_2503_06783.epCGF`: normalizing constants, Pitman's martingale
  $M_n(\alpha,\theta)$, moment-generating function $m_n(t)$, and cumulant-generating function.
- `Papers.arxiv_2503_06783.epAn_eq_prod`, `Papers.arxiv_2503_06783.epCn_pos`,
  `Papers.arxiv_2503_06783.epCn_zero_right`, `Papers.arxiv_2503_06783.epMartingale_pos`,
  `Papers.arxiv_2503_06783.martingale_epMartingale`,
  `Papers.arxiv_2503_06783.integral_epMartingale_eq_one`,
  `Papers.arxiv_2503_06783.epMGF_eq_epCn_mul_integral`: martingale property and change-of-measure
  factorization of $m_n(t)$.
- `Papers.arxiv_2503_06783.integrable_exp_mul_numBlocks`,
  `Papers.arxiv_2503_06783.hasDerivAt_epMGF`, `Papers.arxiv_2503_06783.differentiable_epMGF`,
  `Papers.arxiv_2503_06783.deriv_epMGF`, `Papers.arxiv_2503_06783.epMGF_succ_eq_theta_zero`,
  `Papers.arxiv_2503_06783.epMGF_succ_eq`,
  `Papers.arxiv_2503_06783.integral_numBlocks_theta_zero`: analyticity, CRP recurrences, and
  mean block count under $\mathbb{P}_{\alpha,0}$.

## Source correspondence

Corresponds to `main.tex` (arXiv:2503.06783):
- Section 1 (Equation `\eqref{DEFCN}`, line 335): `epCn`.
- Section 2 (lines 352–373): `epMGF`, `epCGF`, `epAn`, `epMartingale` (`\eqref{MARTPITMAN}`),
  `epAn_eq_prod`, `martingale_epMartingale`, `integral_epMartingale_eq_one`,
  `epMGF_eq_epCn_mul_integral` (`\eqref{mgf_general}`).
- Section 2.1 (lines 400–412): `epMGF_succ_eq_theta_zero` (`\eqref{LAPLACE1}`), `epMGF_succ_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_06783

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Nat Topology

/-! ### Pitman Martingale and MGF Change-of-Measure Factorization -/

/-- Normalizing sequence $a_n(\theta) = \frac{\Gamma(n)\Gamma(\theta + 1)}{\Gamma(n + \theta)}$. -/
noncomputable def epAn (θ : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma n * Real.Gamma (θ + 1) / Real.Gamma (n + θ)

/-- Normalizing constant
$c_n(\alpha, \theta) = \Gamma(n)\Gamma(\theta + 1) / (\Gamma(\theta/\alpha + 1)\Gamma(n + \theta))$
(`\eqref{DEFCN}`). -/
noncomputable def epCn (α θ : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma n * Real.Gamma (θ + 1) / (Real.Gamma (θ / α + 1) * Real.Gamma (n + θ))

/-- Definitional unfolding of `epCn`. -/
theorem epCn_def (α θ : ℝ) (n : ℕ) :
    epCn α θ n = Real.Gamma n * Real.Gamma (θ + 1) /
      (Real.Gamma (θ / α + 1) * Real.Gamma (n + θ)) :=
  rfl

/-- Pitman's positive $\mathbb{P}_{\alpha,0}$-martingale
$M_n(\alpha, \theta) = a_n(\theta)\Gamma(\theta/\alpha + K_n) /
(\Gamma(\theta/\alpha + 1)\Gamma(K_n))$ (`MARTPITMAN`). -/
noncomputable def epMartingale (α θ : ℝ) (n : ℕ) (ω : EPΩ) : ℝ :=
  epAn θ n * Real.Gamma (θ / α + (numBlocks n ω : ℝ)) /
    (Real.Gamma (θ / α + 1) * Real.Gamma (numBlocks n ω : ℝ))

/-- Product representation $a_n(\theta) = \prod_{k=1}^{n-1} \frac{k}{k + \theta}$ for $1 \le n$
and $\theta > -1$. -/
theorem epAn_eq_prod {θ : ℝ} (hθ : -1 < θ) {n : ℕ} (hn : 1 ≤ n) :
    epAn θ n = ∏ k ∈ Finset.Icc 1 (n - 1), ((k : ℝ) / ((k : ℝ) + θ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [epAn, Nat.cast_one, Real.Gamma_one, one_mul, Nat.sub_self]
    have hθ1 : 0 < θ + 1 := by linarith
    have hIcc : Finset.Icc 1 0 = ∅ := by ext x; simp
    rw [hIcc, Finset.prod_empty, add_comm 1 θ, div_self (Real.Gamma_pos_of_pos hθ1).ne']
  | succ n hn ih =>
    have hn_sub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hn_sub]
    have h_icc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_icc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), ← ih, mul_comm]
    simp only [epAn, Nat.cast_add, Nat.cast_one]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnθ_pos : 0 < (n : ℝ) + θ := by linarith
    have hGn : Real.Gamma ((n : ℝ) + 1) = (n : ℝ) * Real.Gamma n :=
      Real.Gamma_add_one hn_pos.ne'
    have hGnθ : Real.Gamma ((n : ℝ) + 1 + θ) = ((n : ℝ) + θ) * Real.Gamma ((n : ℝ) + θ) := by
      rw [show (n : ℝ) + 1 + θ = ((n : ℝ) + θ) + 1 by ring, Real.Gamma_add_one hnθ_pos.ne']
    rw [hGn, hGnθ]
    have hG_ne : Real.Gamma ((n : ℝ) + θ) ≠ 0 := (Real.Gamma_pos_of_pos hnθ_pos).ne'
    field_simp [hnθ_pos.ne', hG_ne]

/-- Positivity of $c_n(\alpha, \theta)$ for $\alpha \in (0, 1)$, $\theta > -\alpha$,
and $1 \le n$. -/
theorem epCn_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) {n : ℕ} (hn : 1 ≤ n) :
    0 < epCn α θ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < θ + 1 := by linarith
  have h2 : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).2 (by linarith)
    linarith
  have h3 : 0 < (n : ℝ) + θ := by linarith
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hn_pos) (Real.Gamma_pos_of_pos h1))
    (mul_pos (Real.Gamma_pos_of_pos h2) (Real.Gamma_pos_of_pos h3))

/-- At $\theta = 0$, the normalizing constant equals $1$ for all $1 \le n$. -/
theorem epCn_zero_right (α : ℝ) {n : ℕ} (hn : 1 ≤ n) : epCn α 0 n = 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hGn : Real.Gamma n ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  simp [epCn, hGn]

/-- Positivity of Pitman's martingale $M_n(\alpha, \theta)(\omega) > 0$ for $\alpha \in (0, 1)$,
$\theta > -\alpha$, and $1 \le n$. -/
theorem epMartingale_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    {n : ℕ} (hn : 1 ≤ n) (ω : EPΩ) :
    0 < epMartingale α θ n ω := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk_pos : (1 : ℝ) ≤ numBlocks n ω := by exact_mod_cast one_le_numBlocks hn ω
  have h1 : 0 < θ + 1 := by linarith
  have h2 : 0 < (n : ℝ) + θ := by linarith
  have h3 : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).2 (by linarith)
    linarith
  have h4 : 0 < θ / α + (numBlocks n ω : ℝ) := by linarith
  have ha : 0 < epAn θ n :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos hn_pos) (Real.Gamma_pos_of_pos h1))
      (Real.Gamma_pos_of_pos h2)
  exact div_pos (mul_pos ha (Real.Gamma_pos_of_pos h4))
    (mul_pos (Real.Gamma_pos_of_pos h3) (Real.Gamma_pos_of_pos (by linarith)))

private noncomputable def epMartingaleOfPartition (α θ : ℝ) (n : ℕ)
    (Q : Finpartition (Finset.Icc 1 n)) : ℝ :=
  epAn θ n * Real.Gamma (θ / α + (Q.parts.card : ℝ)) /
    (Real.Gamma (θ / α + 1) * Real.Gamma (Q.parts.card : ℝ))

private lemma epMartingale_eq_ofPartition (α θ : ℝ) (n : ℕ) (ω : EPΩ) :
    epMartingale α θ n ω = epMartingaleOfPartition α θ n (partitionAt n ω) := rfl

private lemma integral_crpStepPMF_epMartingale {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) (n : ℕ) (P : PartitionN n) :
    ∫ Q, epMartingaleOfPartition α θ (n + 2) Q ∂(crpStepPMF α 0 n P).toMeasure =
      epMartingaleOfPartition α θ (n + 1) P := by
  have h0 : -α < (0 : ℝ) := by linarith
  rw [integral_crpStepPMF hα0 hα1 h0 n P]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hnθ_pos : 0 < (n + 1 : ℝ) + θ := by linarith
  have hk_pos : (1 : ℝ) ≤ P.parts.card := by exact_mod_cast card_parts_pos P
  have hθα_pos : 0 < θ / α + (P.parts.card : ℝ) := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).2 (by linarith)
    linarith
  have hAn_succ : epAn θ (n + 2) = epAn θ (n + 1) * ((n + 1 : ℝ) / ((n + 1 : ℝ) + θ)) := by
    simp only [epAn]
    have hGn : Real.Gamma (((n + 2 : ℕ) : ℝ)) = ((n : ℝ) + 1) * Real.Gamma (((n + 1 : ℕ) : ℝ)) := by
      rw [show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
      push_cast; ring
    have hGnθ : Real.Gamma (((n + 2 : ℕ) : ℝ) + θ) =
        ((n : ℝ) + 1 + θ) * Real.Gamma (((n + 1 : ℕ) : ℝ) + θ) := by
      rw [show ((n + 2 : ℕ) : ℝ) + θ = (((n + 1 : ℕ) : ℝ) + θ) + 1 by push_cast; ring,
        Real.Gamma_add_one (by push_cast; linarith)]
      push_cast; ring
    rw [hGn, hGnθ]
    have hGne : Real.Gamma (((n + 1 : ℕ) : ℝ) + θ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by push_cast; linarith)).ne'
    have hden : (n : ℝ) + 1 + θ ≠ 0 := by linarith
    field_simp [hGne, hden]
  have hnew : epMartingaleOfPartition α θ (n + 2) (newBlockPartition n P) =
      epMartingaleOfPartition α θ (n + 1) P *
        (((n + 1 : ℝ) / ((n + 1 : ℝ) + θ)) *
          ((θ / α + (P.parts.card : ℝ)) / (P.parts.card : ℝ))) := by
    simp only [epMartingaleOfPartition, card_newBlockPartition, Nat.cast_add, Nat.cast_one,
      hAn_succ]
    have hG1 : Real.Gamma (θ / α + ((P.parts.card : ℝ) + 1)) =
        (θ / α + (P.parts.card : ℝ)) * Real.Gamma (θ / α + (P.parts.card : ℝ)) := by
      rw [show θ / α + ((P.parts.card : ℝ) + 1) = (θ / α + (P.parts.card : ℝ)) + 1 by ring]
      exact Real.Gamma_add_one hθα_pos.ne'
    have hG2 : Real.Gamma ((P.parts.card : ℝ) + 1) =
        (P.parts.card : ℝ) * Real.Gamma (P.parts.card : ℝ) :=
      Real.Gamma_add_one (by linarith)
    rw [hG1, hG2]
    ring
  have hjoin : ∀ C ∈ P.parts.attach,
      epMartingaleOfPartition α θ (n + 2) (joinBlockPartition n P C.1 C.2) =
        epMartingaleOfPartition α θ (n + 1) P * ((n + 1 : ℝ) / ((n + 1 : ℝ) + θ)) := by
    intro C _
    simp only [epMartingaleOfPartition, card_joinBlockPartition, hAn_succ]
    ring
  have hjoin_sum : ∑ C ∈ P.parts.attach, crpJoinWeight α 0 n C.1.card =
      ((n + 1 : ℝ) - α * (P.parts.card : ℝ)) / (n + 1 : ℝ) := by
    rw [Finset.sum_attach P.parts (fun C ↦ crpJoinWeight α 0 n C.card)]
    simp only [crpJoinWeight_def, add_zero, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hp : ∑ C ∈ P.parts, C.card = n + 1 := by simpa using P.sum_card_parts
    have hpR : ∑ C ∈ P.parts, (C.card : ℝ) = (n + 1 : ℝ) := by exact_mod_cast hp
    rw [hpR]
  have hjoin' : ∑ C ∈ P.parts.attach,
      crpJoinWeight α 0 n C.1.card *
        epMartingaleOfPartition α θ (n + 2) (joinBlockPartition n P C.1 C.2) =
      (∑ C ∈ P.parts.attach, crpJoinWeight α 0 n C.1.card) *
        (epMartingaleOfPartition α θ (n + 1) P * ((n + 1 : ℝ) / ((n + 1 : ℝ) + θ))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun C hC ↦ by rw [hjoin C hC]
  rw [hnew, hjoin', hjoin_sum]
  simp only [crpNewWeight_def, zero_add, add_zero]
  set M := epMartingaleOfPartition α θ (n + 1) P
  have hα_ne : α ≠ 0 := hα0.ne'
  have hk_ne : (P.parts.card : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hnθ_ne : (n + 1 : ℝ) + θ ≠ 0 := hnθ_pos.ne'
  field_simp [hα_ne, hk_ne, hn1_ne, hnθ_ne]
  ring

/-- Pitman's sequence $(M_{n+1}(\alpha, \theta))_{n \ge 0}$ is a martingale with respect to
the canonical filtration `MeasureTheory.Filtration.piLE` under $\mathbb{P}_{\alpha,0}$. -/
theorem martingale_epMartingale {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    MeasureTheory.Martingale (fun n ω ↦ epMartingale α θ (n + 1) ω)
      MeasureTheory.Filtration.piLE (epMeasure α 0) := by
  refine martingale_of_setIntegral_eq_succ (fun n ↦ ?_) (fun n ↦ ?_) (fun n s hs ↦ ?_)
  · rw [Filtration.piLE_eq_comap_frestrictLe]
    let proj : (Π i : Finset.Iic n, PartitionN i.1) → PartitionN n :=
      fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩
    have hproj : Measurable (fun x : Π i : Finset.Iic n, PartitionN i.1 ↦
        epMartingaleOfPartition α θ (n + 1) (proj x)) :=
      (Measurable.of_discrete (α := PartitionN n) (β := ℝ)
        (f := epMartingaleOfPartition α θ (n + 1))).comp
        (@measurable_pi_apply (Finset.Iic n) (fun i ↦ PartitionN i.1)
          (fun _ ↦ instMeasurableSpaceFinpartition) ⟨n, Finset.mem_Iic.2 le_rfl⟩)
    have hfun : (fun ω : EPΩ ↦ epMartingale α θ (n + 1) ω) =
        (fun x : Π i : Finset.Iic n, PartitionN i.1 ↦
          epMartingaleOfPartition α θ (n + 1) (proj x)) ∘ frestrictLe n := by
      ext ω
      simp [proj, epMartingale_eq_ofPartition]
    rw [hfun]
    exact hproj.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.2 le_rfl)
  · exact integrable_comp_eval (epMeasure α 0) n (epMartingaleOfPartition α θ (n + 1))
  · rw [Filtration.piLE_eq_comap_frestrictLe] at hs
    obtain ⟨A, hA, rfl⟩ := hs
    have h1 : ∫ ω in frestrictLe n ⁻¹' A, epMartingale α θ (n + 1) ω ∂epMeasure α 0 =
        ∫ ω, Set.indicator A 1 (frestrictLe n ω) *
          epMartingaleOfPartition α θ (n + 1) (ω n) ∂epMeasure α 0 := by
      rw [← integral_indicator (measurable_frestrictLe n hA)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : frestrictLe n ω ∈ A <;> simp [hω, epMartingale_eq_ofPartition]
    have h2 : ∫ ω in frestrictLe n ⁻¹' A, epMartingale α θ (n + 2) ω ∂epMeasure α 0 =
        ∫ ω, Set.indicator A 1 (frestrictLe n ω) *
          epMartingaleOfPartition α θ (n + 2) (ω (n + 1)) ∂epMeasure α 0 := by
      rw [← integral_indicator (measurable_frestrictLe n hA)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : frestrictLe n ω ∈ A <;> simp [hω, epMartingale_eq_ofPartition]
    rw [h1, h2]
    refine ((integral_eval_succ_of_le α 0 n (Set.indicator A 1) (measurable_const.indicator hA)
      (epMartingaleOfPartition α θ (n + 2))).trans
      (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))).symm
    dsimp only
    rw [integral_crpStepPMF_epMartingale hα0 hα1 hθ n (ω n)]

private lemma measureReal_eval_eq_martingale_mul {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) (m : ℕ) (Q : PartitionN m) :
    (epMeasure α θ).real {ω | ω m = Q} =
      epMartingaleOfPartition α θ (m + 1) Q * (epMeasure α 0).real {ω | ω m = Q} := by
  have h0 : -α < (0 : ℝ) := by linarith
  rw [measureReal_eval_eq hα0 hα1 hθ m Q, measureReal_eval_eq hα0 hα1 h0 m Q]
  have hk_pos : (1 : ℝ) ≤ Q.parts.card := by exact_mod_cast card_parts_pos Q
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hθ1 : 0 < θ + 1 := by linarith
  have hθα1 : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).2 (by linarith)
    linarith
  have hmθ : 0 < (m + 1 : ℝ) + θ := by
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    linarith
  have hpoch1 : (ascPochhammer ℝ (Q.parts.card - 1)).eval (θ / α + 1) =
      Real.Gamma (θ / α + (Q.parts.card : ℝ)) / Real.Gamma (θ / α + 1) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (θ / α + 1)
      (fun j h ↦ by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)]
    congr 2
    have hsub : ((Q.parts.card - 1 : ℕ) : ℝ) = (Q.parts.card : ℝ) - 1 := by
      rw [Nat.cast_sub (card_parts_pos Q), Nat.cast_one]
    rw [hsub]; ring
  have hpoch2 : (ascPochhammer ℝ m).eval (θ + 1) =
      Real.Gamma ((m + 1 : ℝ) + θ) / Real.Gamma (θ + 1) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (θ + 1)
      (fun j h ↦ by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)]
    congr 2; ring
  have hpoch3 : (ascPochhammer ℝ (Q.parts.card - 1)).eval (0 / α + 1) =
      Real.Gamma (Q.parts.card : ℝ) := by
    rw [zero_div, zero_add, ← Real.Gamma_add_nat_div_Gamma_eq 1
      (fun j h ↦ by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith), Real.Gamma_one, div_one]
    congr 1
    have hsub : ((Q.parts.card - 1 : ℕ) : ℝ) = (Q.parts.card : ℝ) - 1 := by
      rw [Nat.cast_sub (card_parts_pos Q), Nat.cast_one]
    rw [hsub]; ring
  have hpoch4 : (ascPochhammer ℝ m).eval (0 + 1) = Real.Gamma ((m + 1 : ℕ) : ℝ) := by
    rw [zero_add, ← Real.Gamma_add_nat_div_Gamma_eq 1
      (fun j h ↦ by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith), Real.Gamma_one, div_one]
    congr 1; push_cast; ring
  rw [hpoch1, hpoch2, hpoch3, hpoch4]
  simp only [epMartingaleOfPartition, epAn, Nat.cast_add, Nat.cast_one]
  set P_α := α ^ (Q.parts.card - 1) * ∏ C ∈ Q.parts, (ascPochhammer ℝ (C.card - 1)).eval (1 - α)
  have hG1 : Real.Gamma (θ / α + 1) ≠ 0 := (Real.Gamma_pos_of_pos hθα1).ne'
  have hG2 : Real.Gamma (θ + 1) ≠ 0 := (Real.Gamma_pos_of_pos hθ1).ne'
  have hG3 : Real.Gamma ((m : ℝ) + 1 + θ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG4 : Real.Gamma (Q.parts.card : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG5 : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hG1, hG2, hG3, hG4, hG5]

/-- For every $1 \le n$, $\mathbb{E}_{\alpha,0}[M_n(\alpha, \theta)] = 1$. -/
theorem integral_epMartingale_eq_one {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, epMartingale α θ n ω ∂epMeasure α 0 = 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have h1 : ∫ ω, epMartingale α θ (m + 1) ω ∂epMeasure α 0 =
        ∑ Q : PartitionN m,
          (epMeasure α 0).real {ω | ω m = Q} * epMartingaleOfPartition α θ (m + 1) Q :=
      integral_comp_eval_eq_sum α 0 m (epMartingaleOfPartition α θ (m + 1))
    have h2 : ∑ Q : PartitionN m, (epMeasure α θ).real {ω | ω m = Q} =
        ∫ ω, (1 : ℝ) ∂epMeasure α θ := by
      simpa only [mul_one] using (integral_comp_eval_eq_sum α θ m (fun _ ↦ 1)).symm
    rw [h1]
    simp_rw [mul_comm ((epMeasure α 0).real _), ← measureReal_eval_eq_martingale_mul hα0 hα1 hθ m]
    rw [h2, integral_const, smul_eq_mul, mul_one]
    simp [Measure.real]

/-- Moment-generating function $m_n(t) = \mathbb{E}_{\alpha,\theta}[\exp(t K_n)]$ of $K_n$. -/
noncomputable def epMGF (α θ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ProbabilityTheory.mgf (fun ω ↦ (numBlocks n ω : ℝ)) (epMeasure α θ) t

/-- Definitional unfolding of `epMGF`. -/
theorem epMGF_def (α θ : ℝ) (n : ℕ) (t : ℝ) :
    epMGF α θ n t = ProbabilityTheory.mgf (fun ω ↦ (numBlocks n ω : ℝ)) (epMeasure α θ) t := rfl

/-- Cumulant-generating function $\log m_n(t)$ of $K_n$. -/
noncomputable def epCGF (α θ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ProbabilityTheory.cgf (fun ω ↦ (numBlocks n ω : ℝ)) (epMeasure α θ) t

/-- Definitional unfolding of `epCGF`. -/
theorem epCGF_def (α θ : ℝ) (n : ℕ) (t : ℝ) :
    epCGF α θ n t = ProbabilityTheory.cgf (fun ω ↦ (numBlocks n ω : ℝ)) (epMeasure α θ) t := rfl

/-- Change-of-measure factorization (`\eqref{mgf_general}`) expressing the moment-generating
function $m_n(t)$ under $\mathbb{P}_{\alpha,\theta}$ in terms of $c_n(\alpha, \theta)$ and an
expectation under $\mathbb{P}_{\alpha,0}$. -/
theorem epMGF_eq_epCn_mul_integral {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    epMGF α θ n t =
      epCn α θ n *
        ∫ ω, Real.exp (t * (numBlocks n ω : ℝ)) *
          (Real.Gamma (θ / α + (numBlocks n ω : ℝ)) / Real.Gamma (numBlocks n ω : ℝ))
          ∂epMeasure α 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have h_lhs : epMGF α θ (m + 1) t =
        ∑ Q : PartitionN m,
          (epMeasure α θ).real {ω | ω m = Q} * Real.exp (t * (Q.parts.card : ℝ)) :=
      integral_comp_eval_eq_sum α θ m (fun Q ↦ Real.exp (t * (Q.parts.card : ℝ)))
    have h_rhs : ∫ ω, Real.exp (t * (numBlocks (m + 1) ω : ℝ)) *
          (Real.Gamma (θ / α + (numBlocks (m + 1) ω : ℝ)) / Real.Gamma (numBlocks (m + 1) ω : ℝ))
          ∂epMeasure α 0 =
        ∑ Q : PartitionN m, (epMeasure α 0).real {ω | ω m = Q} *
          (Real.exp (t * (Q.parts.card : ℝ)) *
            (Real.Gamma (θ / α + (Q.parts.card : ℝ)) / Real.Gamma (Q.parts.card : ℝ))) :=
      integral_comp_eval_eq_sum α 0 m (fun Q ↦ Real.exp (t * (Q.parts.card : ℝ)) *
        (Real.Gamma (θ / α + (Q.parts.card : ℝ)) / Real.Gamma (Q.parts.card : ℝ)))
    rw [h_lhs, h_rhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [measureReal_eval_eq_martingale_mul hα0 hα1 hθ m Q]
    simp only [epMartingaleOfPartition, epAn, epCn]
    ring

/-! ### Differentiability, CRP Recurrences, and Mean Block Count -/

/-- Exponential integrability of $t K_n$ under $\mathbb{P}_{\alpha,\theta}$ for all
$t \in \mathbb{R}$. -/
theorem integrable_exp_mul_numBlocks (α θ : ℝ) (n : ℕ) (t : ℝ) :
    MeasureTheory.Integrable (fun ω ↦ Real.exp (t * (numBlocks n ω : ℝ))) (epMeasure α θ) := by
  have hm : AEMeasurable (fun ω : EPΩ ↦ (numBlocks n ω : ℝ)) (epMeasure α θ) := by
    cases n with
    | zero =>
      simp only [numBlocks_zero, Nat.cast_zero]
      exact aemeasurable_const
    | succ m =>
      exact ((Measurable.of_discrete (α := PartitionN m)
        (f := fun Q : PartitionN m ↦ (Q.parts.card : ℝ))).comp
        (measurable_pi_apply m)).aemeasurable
  refine ProbabilityTheory.integrable_exp_mul_of_mem_Icc (a := 0) (b := (n : ℝ)) hm
    (ae_of_all _ fun ω ↦ ?_)
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast numBlocks_le n ω⟩

/-- Derivative of $m_n(t)$ at any $t \in \mathbb{R}$:
$m_n'(t) = \mathbb{E}_{\alpha,\theta}[K_n \exp(t K_n)]$. -/
theorem hasDerivAt_epMGF (α θ : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (epMGF α θ n)
      (∫ ω, (numBlocks n ω : ℝ) * Real.exp (t * (numBlocks n ω : ℝ)) ∂epMeasure α θ) t := by
  have huniv : ProbabilityTheory.integrableExpSet
      (fun ω : EPΩ ↦ (numBlocks n ω : ℝ)) (epMeasure α θ) = Set.univ := by
    ext u
    simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact integrable_exp_mul_numBlocks α θ n u
  exact ProbabilityTheory.hasDerivAt_mgf (by simp [huniv])

/-- Global differentiability of $t \mapsto m_n(t)$ on $\mathbb{R}$. -/
theorem differentiable_epMGF (α θ : ℝ) (n : ℕ) : Differentiable ℝ (epMGF α θ n) :=
  fun t ↦ (hasDerivAt_epMGF α θ n t).differentiableAt

/-- Explicit formula for `deriv (epMGF α θ n) t`. -/
theorem deriv_epMGF (α θ : ℝ) (n : ℕ) (t : ℝ) :
    deriv (epMGF α θ n) t =
      ∫ ω, (numBlocks n ω : ℝ) * Real.exp (t * (numBlocks n ω : ℝ)) ∂epMeasure α θ :=
  (hasDerivAt_epMGF α θ n t).deriv

/-- General-$\theta$ differential-difference recurrence for the moment-generating function $m_n(t)$
from the Chinese restaurant process transition rule. -/
theorem epMGF_succ_eq {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (n : ℕ) (t : ℝ) :
    ((n : ℝ) + θ) * epMGF α θ (n + 1) t =
      ((n : ℝ) + θ * Real.exp t) * epMGF α θ n t +
        α * (Real.exp t - 1) * deriv (epMGF α θ n) t := by
  cases n with
  | zero =>
    have h0 : epMGF α θ 0 t = 1 := by
      have hfn : (fun ω : EPΩ ↦ (numBlocks 0 ω : ℝ)) = 0 := by ext ω; simp
      rw [epMGF, hfn, ProbabilityTheory.mgf_zero_fun]
      simp [Measure.real]
    have h1 : epMGF α θ 1 t = Real.exp t := by
      have hfn : (fun ω : EPΩ ↦ (numBlocks 1 ω : ℝ)) = fun _ ↦ 1 := by
        ext ω; simp [numBlocks_one ω]
      rw [epMGF, hfn, ProbabilityTheory.mgf_const]
      simp
    have hd0 : deriv (epMGF α θ 0) t = 0 := by
      rw [deriv_epMGF]
      simp
    rw [h0, h1, hd0]
    simp only [Nat.cast_zero, zero_add]
    ring
  | succ m =>
    let f : PartitionN (m + 1) → ℝ := fun Q ↦ Real.exp (t * (Q.parts.card : ℝ))
    have h_step : ∀ P : PartitionN m,
        ((m + 1 : ℝ) + θ) * ∫ Q, f Q ∂(crpStepPMF α θ m P).toMeasure =
          ((m + 1 : ℝ) + θ * Real.exp t) * Real.exp (t * (P.parts.card : ℝ)) +
            α * (Real.exp t - 1) * ((P.parts.card : ℝ) * Real.exp (t * (P.parts.card : ℝ))) := by
      intro P
      rw [integral_crpStepPMF hα0 hα1 hθ m P f]
      have hnew : f (newBlockPartition m P) =
          Real.exp t * Real.exp (t * (P.parts.card : ℝ)) := by
        simp only [f, card_newBlockPartition, Nat.cast_add, Nat.cast_one]
        rw [mul_add, mul_one, Real.exp_add, mul_comm]
      have hjoin : ∀ C ∈ P.parts.attach,
          f (joinBlockPartition m P C.1 C.2) = Real.exp (t * (P.parts.card : ℝ)) := by
        intro C _; simp only [f, card_joinBlockPartition]
      have hjoin_sum : ∑ C ∈ P.parts.attach, crpJoinWeight α θ m C.1.card =
          ((m + 1 : ℝ) - α * (P.parts.card : ℝ)) / ((m + 1 : ℝ) + θ) := by
        rw [Finset.sum_attach P.parts (fun C ↦ crpJoinWeight α θ m C.card)]
        simp only [crpJoinWeight_def, ← Finset.sum_div]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hp : ∑ C ∈ P.parts, C.card = m + 1 := by simpa using P.sum_card_parts
        have hpR : ∑ C ∈ P.parts, (C.card : ℝ) = (m + 1 : ℝ) := by exact_mod_cast hp
        rw [hpR]
      have hjoin' : ∑ C ∈ P.parts.attach,
          crpJoinWeight α θ m C.1.card * f (joinBlockPartition m P C.1 C.2) =
          (∑ C ∈ P.parts.attach, crpJoinWeight α θ m C.1.card) *
            Real.exp (t * (P.parts.card : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun C hC ↦ by rw [hjoin C hC]
      rw [hnew, hjoin', hjoin_sum]
      simp only [crpNewWeight_def]
      have hm_ne : (m + 1 : ℝ) + θ ≠ 0 := (crp_denom_pos hα1 hθ m).ne'
      field_simp [hm_ne]
      ring
    have h_mgf_succ : epMGF α θ (m + 2) t =
        ∫ ω, (∫ Q, f Q ∂(crpStepPMF α θ m (ω m)).toMeasure) ∂epMeasure α θ :=
      integral_eval_succ α θ m f
    have hint1 : Integrable (fun ω : EPΩ ↦ Real.exp (t * ((ω m).parts.card : ℝ)))
        (epMeasure α θ) :=
      integrable_comp_eval (epMeasure α θ) m (fun P ↦ Real.exp (t * (P.parts.card : ℝ)))
    have hint2 : Integrable
        (fun ω : EPΩ ↦ ((ω m).parts.card : ℝ) * Real.exp (t * ((ω m).parts.card : ℝ)))
        (epMeasure α θ) :=
      integrable_comp_eval (epMeasure α θ) m
        (fun P ↦ (P.parts.card : ℝ) * Real.exp (t * (P.parts.card : ℝ)))
    have h_lhs_eq : ((m + 1 : ℝ) + θ) * epMGF α θ (m + 2) t =
        ∫ ω, (((m + 1 : ℝ) + θ * Real.exp t) * Real.exp (t * ((ω m).parts.card : ℝ)) +
          α * (Real.exp t - 1) * (((ω m).parts.card : ℝ) * Real.exp (t * ((ω m).parts.card : ℝ))))
          ∂epMeasure α θ := by
      rw [h_mgf_succ, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ h_step (ω m))
    simp only [Nat.cast_add, Nat.cast_one]
    rw [h_lhs_eq, integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, deriv_epMGF]
    unfold epMGF ProbabilityTheory.mgf
    simp only [numBlocks_def, partitionAt_succ]

/-- Differential-difference recurrence (`\eqref{LAPLACE1}`) for $m_n(t)$ at $\theta = 0$:
$m_{n+1}(t) = m_n(t) + \frac{\alpha}{n} (e^t - 1) m_n'(t)$ for $1 \le n$. -/
theorem epMGF_succ_eq_theta_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n)
    (t : ℝ) :
    epMGF α 0 (n + 1) t =
      epMGF α 0 n t + (α / (n : ℝ)) * (Real.exp t - 1) * deriv (epMGF α 0 n) t := by
  have h := epMGF_succ_eq hα0 hα1 (by linarith : -α < 0) n t
  simp only [add_zero, zero_mul] at h
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn_ne]
  linarith

/-- Exact expected number of blocks
$\mathbb{E}_{\alpha,0}[K_n] = \frac{\Gamma(n + \alpha)}{\alpha \Gamma(\alpha) \Gamma(n)}$
for $1 \le n$ and $\alpha \in (0, 1)$. -/
theorem integral_numBlocks_theta_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (numBlocks n ω : ℝ) ∂epMeasure α 0 =
      Real.Gamma ((n : ℝ) + α) / (α * Real.Gamma α * Real.Gamma n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : (fun ω : EPΩ ↦ (numBlocks 1 ω : ℝ)) = fun _ ↦ 1 := by
      ext ω; simp [numBlocks_one ω]
    rw [h1, integral_const, smul_eq_mul, mul_one]
    have huniv : (epMeasure α 0).real Set.univ = 1 := by simp [Measure.real]
    rw [huniv, Nat.cast_one, Real.Gamma_one, mul_one, add_comm 1 α,
      Real.Gamma_add_one hα0.ne', div_self (mul_pos hα0 (Real.Gamma_pos_of_pos hα0)).ne']
  | succ n hn ih =>
    cases n with
    | zero => omega
    | succ m =>
      have h0 : -α < (0 : ℝ) := by linarith
      have h_step : ∀ P : PartitionN m,
          ∫ Q, (Q.parts.card : ℝ) ∂(crpStepPMF α 0 m P).toMeasure =
            (((m + 1 : ℝ) + α) / (m + 1 : ℝ)) * (P.parts.card : ℝ) := by
        intro P
        rw [integral_crpStepPMF hα0 hα1 h0 m P (fun Q ↦ (Q.parts.card : ℝ))]
        have hjoin_sum : ∑ C ∈ P.parts.attach, crpJoinWeight α 0 m C.1.card =
            ((m + 1 : ℝ) - α * (P.parts.card : ℝ)) / (m + 1 : ℝ) := by
          rw [Finset.sum_attach P.parts (fun C ↦ crpJoinWeight α 0 m C.card)]
          simp only [crpJoinWeight_def, add_zero, ← Finset.sum_div]
          congr 1
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hp : ∑ C ∈ P.parts, C.card = m + 1 := by simpa using P.sum_card_parts
          have hpR : ∑ C ∈ P.parts, (C.card : ℝ) = (m + 1 : ℝ) := by exact_mod_cast hp
          rw [hpR]
        simp_rw [card_joinBlockPartition, ← Finset.sum_mul, hjoin_sum]
        simp only [crpNewWeight_def, zero_add, add_zero, card_newBlockPartition, Nat.cast_add,
          Nat.cast_one]
        have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hm_ne]
        ring
      have h_int : ∫ ω, (numBlocks (m + 2) ω : ℝ) ∂epMeasure α 0 =
          ∫ ω, (∫ Q, (Q.parts.card : ℝ) ∂(crpStepPMF α 0 m (ω m)).toMeasure) ∂epMeasure α 0 :=
        integral_eval_succ α 0 m (fun Q ↦ (Q.parts.card : ℝ))
      rw [h_int]
      simp_rw [h_step]
      rw [integral_const_mul]
      change (((m + 1 : ℝ) + α) / (m + 1 : ℝ)) * ∫ ω, (numBlocks (m + 1) ω : ℝ) ∂epMeasure α 0 = _
      rw [ih]
      simp only [Nat.cast_add, Nat.cast_one]
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hmα_pos : 0 < (m : ℝ) + 1 + α := by linarith
      have hGm : Real.Gamma ((m : ℝ) + 1 + 1) = ((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1) :=
        Real.Gamma_add_one hm_pos.ne'
      have hGmα : Real.Gamma ((m : ℝ) + 1 + 1 + α) =
          ((m : ℝ) + 1 + α) * Real.Gamma ((m : ℝ) + 1 + α) := by
        rw [show (m : ℝ) + 1 + 1 + α = ((m : ℝ) + 1 + α) + 1 by ring]
        exact Real.Gamma_add_one hmα_pos.ne'
      rw [hGm, hGmα]
      have hα_ne : α ≠ 0 := hα0.ne'
      have hGα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
      have hGm_ne : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
      field_simp [hm_pos.ne', hα_ne, hGα_ne, hGm_ne]

end Papers.arxiv_2503_06783
