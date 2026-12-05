module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dyachenko, Dmitry E. Pelinovsky,
   "Bifurcations of unstable eigenvalues for Stokes waves derived from conserved energy",
   arXiv:2503.15713 (v1), https://arxiv.org/abs/2503.15713. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15713.ConformalHardy

/-!
# Normal Form Coefficient $\mathcal{B}$, Remark 7, and Bordered Lyapunov--Schmidt Operator

This module formalizes the normal form coefficient $\mathcal{B}$, the 6-dimensional Jordan basis
linear independence and length-4 Jordan chain obstruction of Remark 7, and the fixed-space
bordered Lyapunov--Schmidt operator at $\sigma = 0$ and $\sigma \in \mathbb{R}$ for Section 4 of
`arXiv:2503.15713v1`:

* Normal form coefficient $\mathcal{B} = \langle \eta', \tilde{w}_3 \rangle -
  2c\langle K\eta, \tilde{v}_3 \rangle$ (`normalFormB`), linear independence
  of the six generalized eigenvectors $(\eta', 0)$, $(-\partial_c\eta, \mathcal{H}\eta)$,
  $(\tilde{v}_2, \tilde{w}_2)$, $(\tilde{v}_3, \tilde{w}_3)$, $(0, 1)$, $(-1, 0)$
  (`jordan_six_indep`, Remark 7), and absence of length-4 Jordan chains when $\mathcal{B} \ne 0$
  (`no_jordan_chain4_of_normalFormB_ne_zero`, giving exact $J_4(0) \oplus J_2(0)$ structure).
* Fixed-space domain `BifurcationDom` and codomain `BifurcationCod`, coordinate projections
  `domVOdd`, `domBeta`, `domVEven`, `domWEven`, unperturbed operator `bifurcationOp0`,
  perturbation `bifurcationPerturb`, full operator `bifurcationOp c η σ`, and right-hand side
  `bifurcationRhs η`.
* Bounded invertibility `isInvertible_bifurcationOp0` of `bifurcationOp0 c η` under Assumptions 1
  and 2 via an explicit four-step triangular solver using `lInv0` and `kInv0`.

## Main declarations

* `Papers.arxiv_2503_15713.normalFormB`, `Papers.arxiv_2503_15713.jordan_six_indep`,
  `Papers.arxiv_2503_15713.no_jordan_chain4_of_normalFormB_ne_zero`:
  normal form coefficient and Remark 7 exact $J_4(0) \oplus J_2(0)$ Jordan
  block structure.
* `Papers.arxiv_2503_15713.BifurcationDom`, `Papers.arxiv_2503_15713.BifurcationCod`,
  `Papers.arxiv_2503_15713.domVOdd`, `Papers.arxiv_2503_15713.domBeta`,
  `Papers.arxiv_2503_15713.domVEven`, `Papers.arxiv_2503_15713.domWEven`: fixed-space
  Lyapunov--Schmidt domain, codomain, and component projections.
* `Papers.arxiv_2503_15713.bifurcationOp0`, `Papers.arxiv_2503_15713.bifurcationPerturb`,
  `Papers.arxiv_2503_15713.bifurcationOp`, `Papers.arxiv_2503_15713.bifurcationRhs`:
  fixed-space bordered Lyapunov--Schmidt operator and normalization right-hand side.
* `Papers.arxiv_2503_15713.isInvertible_bifurcationOp0`: bounded invertibility at $\sigma = 0$.

## Source correspondence

* `main.tex`:
  * Remark 7 (lines 602–622): six-dimensional Jordan basis linear independence and absence of
    length-4 Jordan chains ($J_4(0) \oplus J_2(0)$) when $\mathcal{P}'(c) = 0$ and
    $\mathcal{B} \ne 0$.
  * Theorem 2 (`\label{theorem-bif}`, lines 631–713): Puiseux-scaled
    Lyapunov--Schmidt system and normal form coefficient $\mathcal{B}$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace

namespace Papers.arxiv_2503_15713

/-- Normal form coefficient $\mathcal{B} := \langle \eta', \tilde{w}_3 \rangle -
2c \langle K\eta, \tilde{v}_3 \rangle$ (`\label{def-D}`, line 638). -/
def normalFormB {c : ℝ} {η : Hper 3} (hη : IsBabenkoSolution c η)
    (hns : NonStagnation c η) (hd : derivOp 2 η ≠ 0)
    (hker : IsSimpleTranslationalKernel c η) (dη : Hper 3) : ℝ :=
  inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) (reducedChain3W hη hns hd hker dη)) -
    2 * c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) (reducedChain3V hη hns hd hker dη))

/-- Definitional unfolding of `normalFormB`. -/
theorem normalFormB_def {c : ℝ} {η : Hper 3} (hη : IsBabenkoSolution c η)
    (hns : NonStagnation c η) (hd : derivOp 2 η ≠ 0)
    (hker : IsSimpleTranslationalKernel c η) (dη : Hper 3) :
    normalFormB hη hns hd hker dη =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) (reducedChain3W hη hns hd hker dη)) -
        2 * c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) (reducedChain3V hη hns hd hker dη)) := by
  unfold normalFormB
  rfl

private lemma kOp_toLower_hilbertOp3_bif (η : Hper 3) :
    kOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 η)) =
      PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [PeriodicSobolev.val_toLower, torusCosCoeff_kOp, torusCosCoeff_hilbertOp,
      torusCosCoeff_derivOp]
    have hsq := intSgn_sq (k 0)
    by_cases hk0 : k 0 = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte] at hsq
      rw [← intSgn_mul_cast (k 0)]
      linear_combination -(k 0 : ℝ) * torusSinCoeff η.val k * hsq
  · simp only [PeriodicSobolev.val_toLower, torusSinCoeff_kOp, torusSinCoeff_hilbertOp,
      torusSinCoeff_derivOp]
    have hsq := intSgn_sq (k 0)
    by_cases hk0 : k 0 = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte] at hsq
      rw [← intSgn_mul_cast (k 0)]
      linear_combination (k 0 : ℝ) * torusCosCoeff η.val k * hsq

private lemma inner0_derivOp_hilbertOp_self_bif (η : Hper 3) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 η)) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 3) η) := by
  have hd : PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) =
      derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) η) := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
      simp [PeriodicSobolev.val_toLower]
  rw [toLower_hilbertOp (Nat.zero_le 3), inner0_hilbertOp_skew, hd, ← inner0_neg_left,
    neg_hilbertOp_derivOp, ← toLower_kOp (Nat.zero_le 2) η]

private lemma inner0_zero_right_bif (f : Hper 0) : inner0 f 0 = 0 := by
  rw [inner0_def, inner_zero_right, mul_zero]

/-- Coefficient-vanishing form of Remark 7 (`main.tex:613–621`): when $\mathcal{D}(c) = 0$ and
$\mathcal{B} \ne 0$, the 6 Jordan basis vectors $(\eta', 0)$, $(-\partial_c\eta, \mathcal{H}\eta)$,
$(\tilde{v}_2, \tilde{w}_2)$, $(\tilde{v}_3, \tilde{w}_3)$, $(0, 1)$, $(-1, 0)$ are linearly
independent in `Hper 1 × Hper 1`. -/
theorem jordan_six_indep_eq_zero {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I)
    (hker : IsSimpleTranslationalKernel c (η c))
    (hdet : criticalDeterminant c (η c) (dη c) = 0)
    (hB : normalFormB (hbr.babenko c hc) (hbr.nonStagnation c hc)
      (hbr.deriv_ne_zero c hc) hker (dη c) ≠ 0) :
    ∀ a₀ a₁ a₂ a₃ b₀ b₁ : ℝ,
      a₀ • PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c)) +
        a₁ • (-(PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c))) +
        a₂ • reducedChain2V (hbr.babenko c hc) (hbr.nonStagnation c hc)
          (hbr.deriv_ne_zero c hc) hker (dη c) +
        a₃ • reducedChain3V (hbr.babenko c hc) (hbr.nonStagnation c hc)
          (hbr.deriv_ne_zero c hc) hker (dη c) +
        b₁ • (-constOne 1) = 0 →
      a₁ • PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c)) +
        a₂ • reducedChain2W (η c) (dη c) +
        a₃ • reducedChain3W (hbr.babenko c hc) (hbr.nonStagnation c hc)
          (hbr.deriv_ne_zero c hc) hker (dη c) +
        b₀ • constOne 1 = 0 →
      a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₀ = 0 ∧ b₁ = 0 := by
  intro a₀ a₁ a₂ a₃ b₀ b₁ hv hw
  set v2 := reducedChain2V (hbr.babenko c hc) (hbr.nonStagnation c hc)
    (hbr.deriv_ne_zero c hc) hker (dη c)
  set w2 := reducedChain2W (η c) (dη c)
  set v3 := reducedChain3V (hbr.babenko c hc) (hbr.nonStagnation c hc)
    (hbr.deriv_ne_zero c hc) hker (dη c)
  set w3 := reducedChain3W (hbr.babenko c hc) (hbr.nonStagnation c hc)
    (hbr.deriv_ne_zero c hc) hker (dη c)
  set dη1 : Hper 1 := PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c))
  set dη0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))
  set kη0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c))
  have hev_η := hbr.even c hc
  have hodd_dη : IsOddPeriodic dη0 := hev_η.derivOp
  have hev_kη : IsEvenPeriodic kη0 := hev_η.kOp (m := 2)
  obtain ⟨hkw2, _, hw2_zm, hv2_orth, hw2_even, hv2_odd⟩ := reducedChain2_spec hbr hc hker
  have ha₃ : a₃ = 0 := by
    have hphi_v := congrArg (fun v : Hper 1 ↦
      inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 1) v)) hv
    have hphi_w := congrArg (fun w : Hper 1 ↦
      inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 1) w)) hw
    simp only [map_add, map_smul, map_neg, map_zero, toLower_constOne, dη1,
      PeriodicSobolev.toLower_toLower, inner0_add_right, inner0_smul_right, inner0_neg_right,
      inner0_zero_right_bif] at hphi_v hphi_w
    have h1 : inner0 kη0 dη0 = 0 := inner0_eq_zero_of_even_odd hev_kη hodd_dη
    have h2 : inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 1) v2) = 0 :=
      inner0_eq_zero_of_even_odd hev_kη hv2_odd
    have h3 : inner0 kη0 (constOne 0) = 0 := by
      rw [inner0_comm]; exact inner0_constOne_kOp 2 (η c)
    have h4 : inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 1) w2) = 0 := by
      rw [inner0_comm]; exact inner0_eq_zero_of_even_odd hw2_even hodd_dη
    have h5 : inner0 dη0 (constOne 0) = 0 := by
      rw [inner0_comm]; exact inner0_eq_zero_of_even_odd isEvenPeriodic_constOne hodd_dη
    have h6 : inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c))) =
        inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 3) (η c)) :=
      inner0_derivOp_hilbertOp_self_bif (η c)
    rw [h1, h2, h3] at hphi_v
    rw [h4, h5, h6] at hphi_w
    have hcomb : a₁ * criticalDeterminant c (η c) (dη c) +
        a₃ * normalFormB (hbr.babenko c hc) (hbr.nonStagnation c hc)
          (hbr.deriv_ne_zero c hc) hker (dη c) = 0 := by
      rw [criticalDeterminant_def, normalFormB_def]
      change a₁ * (inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 3) (η c)) +
          2 * c * inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) +
        a₃ * (inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 1) w3) -
          2 * c * inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 1) v3)) = 0
      linear_combination -(2 * c) * hphi_v + hphi_w
    rw [hdet, mul_zero, zero_add] at hcomb
    exact (mul_eq_zero.1 hcomb).resolve_right hB
  rw [ha₃, zero_smul, add_zero] at hv hw
  have hodd_w2_b0 : IsEvenPeriodic
      (PeriodicSobolev.toLower (Nat.zero_le 1) (a₂ • w2 + b₀ • constOne 1)) := by
    rw [map_add, map_smul, map_smul, toLower_constOne]
    exact (hw2_even.smul a₂).add (isEvenPeriodic_constOne.smul b₀)
  have ha₁ : a₁ = 0 := by
    have hH_odd : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1)
        (a₁ • PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c)))) := by
      rw [map_smul, PeriodicSobolev.toLower_toLower]
      exact IsOddPeriodic.smul a₁ hev_η.hilbertOp
    have heq_neg : PeriodicSobolev.toLower (Nat.zero_le 1)
        (a₁ • PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c))) =
        -(PeriodicSobolev.toLower (Nat.zero_le 1) (a₂ • w2 + b₀ • constOne 1)) := by
      rw [← map_neg]
      exact congrArg (PeriodicSobolev.toLower (Nat.zero_le 1))
        (eq_neg_of_add_eq_zero_left (by rwa [add_assoc] at hw))
    have hH_even : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1)
        (a₁ • PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c)))) := by
      rw [heq_neg]; exact hodd_w2_b0.neg
    have hzero : a₁ • PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c)) = 0 :=
      PeriodicSobolev.toLower_injective (Nat.zero_le 1)
        ((inner0_self_eq_zero.1 (inner0_eq_zero_of_even_odd hH_even hH_odd)).trans
          (map_zero _).symm)
    have hk := congrArg (kOp 0) hzero
    rw [map_smul, map_zero, kOp_toLower_hilbertOp3_bif (η c)] at hk
    have hd0 : dη0 ≠ 0 := fun h ↦
      hbr.deriv_ne_zero c hc
        (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
    exact (smul_eq_zero.1 hk).resolve_right hd0
  rw [ha₁, zero_smul, zero_add] at hw
  have hv' : a₀ • dη1 + a₂ • v2 + b₁ • (-constOne 1) = 0 := by
    rw [ha₁, zero_smul, add_zero] at hv
    exact hv
  have hb₀ : b₀ = 0 := by
    have h0 := congrArg (fun w : Hper 1 ↦
      inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 1) w)) hw
    rw [map_add, map_smul, map_smul, toLower_constOne, inner0_add_right, inner0_smul_right,
      inner0_smul_right, hw2_zm, mul_zero, zero_add, inner0_constOne_self, mul_one, map_zero,
      inner0_zero_right_bif] at h0
    exact h0
  rw [hb₀, zero_smul, add_zero] at hw
  have hb₁ : b₁ = 0 := by
    have h0 := congrArg (fun v : Hper 1 ↦
      inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 1) v)) hv'
    have hdη1_odd : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) dη1) := by
      dsimp only [dη1]; rw [PeriodicSobolev.toLower_toLower]; exact hodd_dη
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_neg, toLower_constOne,
      inner0_add_right, inner0_add_right, inner0_smul_right, inner0_smul_right,
      inner0_smul_right, inner0_neg_right, inner0_constOne_self,
      inner0_eq_zero_of_even_odd isEvenPeriodic_constOne hdη1_odd,
      inner0_eq_zero_of_even_odd isEvenPeriodic_constOne hv2_odd,
      map_zero, inner0_zero_right_bif] at h0
    linarith
  rw [hb₁, zero_smul, add_zero] at hv'
  have ha₀ : a₀ = 0 := by
    have h0 := congrArg (fun v : Hper 1 ↦
      inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 1) v)) hv'
    rw [map_add, map_smul, map_smul, show PeriodicSobolev.toLower (Nat.zero_le 1) dη1 = dη0 from
        PeriodicSobolev.toLower_toLower _ _ _,
      inner0_add_right, inner0_smul_right, inner0_smul_right, hv2_orth, mul_zero, add_zero,
      map_zero, inner0_zero_right_bif] at h0
    have hd0 : dη0 ≠ 0 := fun h ↦
      hbr.deriv_ne_zero c hc
        (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
    exact (mul_eq_zero.1 h0).resolve_right (by simpa [inner0_self_eq_zero])
  have ha₂ : a₂ = 0 := by
    by_contra ha₂0
    have hw2_0 : w2 = 0 := (smul_eq_zero.1 hw).resolve_left ha₂0
    have hm_zero : mOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c)) = 0 := by
      have hkw := hkw2
      change kOp 0 w2 = mOp (η c) (-(PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) at hkw
      rw [hw2_0, map_zero, map_neg] at hkw
      exact neg_eq_zero.1 hkw.symm
    have hdη_zero : dη c = 0 :=
      PeriodicSobolev.toLower_injective (Nat.zero_le 3)
        ((mOp_injective_of_babenko (by linarith [hbr.speed_gt_one c hc]) (hbr.babenko c hc)
          (hbr.nonStagnation c hc) (by rw [hm_zero, map_zero])).trans (map_zero _).symm)
    have hspeed := lOp_deriv_speed_add hbr hc
    rw [hdη_zero, map_zero, map_zero, zero_add] at hspeed
    have hk_zero : kOp 2 (η c) = 0 :=
      PeriodicSobolev.toLower_injective (Nat.zero_le 2)
        (((smul_eq_zero.1 hspeed).resolve_left
          (by linarith [hbr.speed_gt_one c hc])).trans (map_zero _).symm)
    obtain ⟨m, hm⟩ := (ker_kOp_iff (η c)).1 hk_zero
    exact hbr.deriv_ne_zero c hc (by rw [hm, map_smul, derivOp_constOne, smul_zero])
  exact ⟨ha₀, ha₁, ha₂, ha₃, hb₀, hb₁⟩

/-- Remark 7 (`main.tex:613–621`): when $\mathcal{P}'(c) = 0$ and $\mathcal{B} \ne 0$, the 6
Jordan basis vectors $(\eta', 0)$, $(-\partial_c\eta, \mathcal{H}\eta)$,
$(\tilde{v}_2, \tilde{w}_2)$, $(\tilde{v}_3, \tilde{w}_3)$, $(0, 1)$, and $(-1, 0)$ are linearly
independent in $H^1_{\mathrm{per}}(\mathbb{T}) \times H^1_{\mathrm{per}}(\mathbb{T})$. -/
theorem jordan_six_indep {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I)
    (hker : IsSimpleTranslationalKernel c (η c))
    (hdet : criticalDeterminant c (η c) (dη c) = 0)
    (hB : normalFormB (hbr.babenko c hc) (hbr.nonStagnation c hc)
      (hbr.deriv_ne_zero c hc) hker (dη c) ≠ 0) :
    LinearIndependent ℝ
      ![(PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c)), (0 : Hper 1)),
        (-(PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)),
          PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c))),
        (reducedChain2V (hbr.babenko c hc) (hbr.nonStagnation c hc)
          (hbr.deriv_ne_zero c hc) hker (dη c),
          reducedChain2W (η c) (dη c)),
        (reducedChain3V (hbr.babenko c hc) (hbr.nonStagnation c hc)
          (hbr.deriv_ne_zero c hc) hker (dη c),
          reducedChain3W (hbr.babenko c hc) (hbr.nonStagnation c hc)
            (hbr.deriv_ne_zero c hc) hker (dη c)),
        ((0 : Hper 1), constOne 1),
        (-constOne 1, (0 : Hper 1))] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_six] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.smul_mk,
    Prod.mk_add_mk, smul_zero, add_zero, zero_add] at hg
  have h1 : g 0 • PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c)) +
      g 1 • -(PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)) +
      g 2 • reducedChain2V (hbr.babenko c hc) (hbr.nonStagnation c hc)
        (hbr.deriv_ne_zero c hc) hker (dη c) +
      g 3 • reducedChain3V (hbr.babenko c hc) (hbr.nonStagnation c hc)
        (hbr.deriv_ne_zero c hc) hker (dη c) +
      g 5 • -constOne 1 = 0 := by
    have hfst := congrArg Prod.fst hg
    simp only [Prod.fst_zero] at hfst
    rw [← hfst]
  have h2 : g 1 • PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c)) +
      g 2 • reducedChain2W (η c) (dη c) +
      g 3 • reducedChain3W (hbr.babenko c hc) (hbr.nonStagnation c hc)
        (hbr.deriv_ne_zero c hc) hker (dη c) +
      g 4 • constOne 1 = 0 := by
    have hsnd := congrArg Prod.snd hg
    simp only [Prod.snd_zero] at hsnd
    rw [← hsnd]
  obtain ⟨h0, h1', h2', h3, h4, h5⟩ :=
    jordan_six_indep_eq_zero hbr hc hker hdet hB (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) h1 h2
  intro i
  fin_cases i <;> assumption

/-- Remark 7 (`main.tex:613–621`): when $\mathcal{B} \ne 0$, no nontrivial Jordan chain of
length $4$ can exist in the generalized null space of `\eqref{spec-Bab-eq}`, so together with
`theorem_crit` and `jordan_six_indep` the Jordan canonical form at $\lambda = 0$ when
$\mathcal{P}'(c) = 0$ and $\mathcal{B} \ne 0$ is exact $J_4(0) \oplus J_2(0)$ (algebraic
multiplicity $6$). -/
theorem no_jordan_chain4_of_normalFormB_ne_zero {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I)
    (hker : IsSimpleTranslationalKernel c (η c))
    (hB : normalFormB (hbr.babenko c hc) (hbr.nonStagnation c hc)
      (hbr.deriv_ne_zero c hc) hker (dη c) ≠ 0) :
    ¬ ∃ v₀ w₀ v₁ w₁ v₂ w₂ v₃ w₃ v₄ w₄ : Hper 1,
      (v₀ ≠ 0 ∨ w₀ ≠ 0) ∧
      KernelElement c (η c) v₀ w₀ ∧
      JordanStep c (η c) v₀ w₀ v₁ w₁ ∧
      JordanStep c (η c) v₁ w₁ v₂ w₂ ∧
      JordanStep c (η c) v₂ w₂ v₃ w₃ ∧
      JordanStep c (η c) v₃ w₃ v₄ w₄ := by
  rintro ⟨v₀, w₀, v₁, w₁, v₂, w₂, v₃, w₃, v₄, w₄, hne, hk0, hs1, hs2, hs3, hs4⟩
  have hdet : criticalDeterminant c (η c) (dη c) = 0 :=
    (theorem_crit_threshold hbr hc hker).1 ⟨v₀, w₀, v₁, w₁, v₂, w₂, hne, hk0, hs1, hs2⟩
  rw [kernelElement_iff] at hk0
  rw [jordanStep_iff] at hs1 hs2 hs3 hs4
  rcases hk0 with ⟨hkw0, hlv0⟩
  rcases hs1 with ⟨hkw1, hlv1⟩
  rcases hs2 with ⟨hkw2, hlv2⟩
  rcases hs3 with ⟨hkw3, hlv3⟩
  rcases hs4 with ⟨_, hlv4⟩
  set dη1 : Hper 1 := PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c))
  set dη0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))
  set kη0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c))
  set dηc1 : Hper 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)
  set Hη1 : Hper 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c))
  set v2t := reducedChain2V (hbr.babenko c hc) (hbr.nonStagnation c hc)
    (hbr.deriv_ne_zero c hc) hker (dη c)
  set w2t := reducedChain2W (η c) (dη c)
  set v3t := reducedChain3V (hbr.babenko c hc) (hbr.nonStagnation c hc)
    (hbr.deriv_ne_zero c hc) hker (dη c)
  set w3t := reducedChain3W (hbr.babenko c hc) (hbr.nonStagnation c hc)
    (hbr.deriv_ne_zero c hc) hker (dη c)
  have hev_η := hbr.even c hc
  have hodd_dη : IsOddPeriodic dη0 := hev_η.derivOp
  have hev_kη : IsEvenPeriodic kη0 := hev_η.kOp (m := 2)
  have hlow_d : PeriodicSobolev.toLower (Nat.zero_le 1) dη1 = dη0 :=
    PeriodicSobolev.toLower_toLower (Nat.zero_le 1) (Nat.le_succ 1) (derivOp 2 (η c))
  have hlow_dc : PeriodicSobolev.toLower (Nat.zero_le 1) dηc1 =
      PeriodicSobolev.toLower (Nat.zero_le 3) (dη c) :=
    PeriodicSobolev.toLower_toLower (Nat.zero_le 1) (by omega : 1 ≤ 3) (dη c)
  have hlow_H : PeriodicSobolev.toLower (Nat.zero_le 1) Hη1 =
      PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c)) :=
    PeriodicSobolev.toLower_toLower (Nat.zero_le 1) (by omega : 1 ≤ 3) (hilbertOp 3 (η c))
  have hl_neg_dc : lOp c (η c) (-dηc1) = -(2 * c) • hilbertOp 0 dη0 := by
    have hspeed := eq_neg_of_add_eq_zero_left (lOp_deriv_speed_add hbr hc)
    have hd_eq : dη0 = derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (η c)) := by
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
        simp [dη0, PeriodicSobolev.val_toLower]
    have hhd : hilbertOp 0 dη0 = -kη0 := by
      rw [hd_eq, neg_eq_iff_eq_neg.1 (neg_hilbertOp_derivOp 0 _), ← toLower_kOp (Nat.zero_le 2)]
    rw [map_neg, show lOp c (η c) dηc1 = -((2 * c) • kη0) from hspeed, neg_neg, hhd]
    module
  have hl_neg_c1 : lOp c (η c) (-constOne 1) = mAdjOp (η c) (constOne 0) := by
    rw [map_neg, lOp_constOne, neg_neg, mAdjOp_constOne]
  have hk_H : kOp 0 Hη1 = mOp (η c) dη0 := by
    rw [kOp_toLower_hilbertOp3_bif (η c), mOp_derivOp]
  have h_one_m : ∀ u : Hper 1,
      inner0 (constOne 0) (mOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) u)) =
        inner0 (constOne 0 + (2 : ℝ) • kη0) (PeriodicSobolev.toLower (Nat.zero_le 1) u) :=
    fun u ↦ by
      rw [inner0_comm (constOne 0), inner0_mOp_left, mAdjOp_constOne, inner0_comm]
  have h_hilbert : ∀ u : Hper 1,
      inner0 dη0 (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) u)) =
        inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 1) u) := fun u ↦ by
    have hd_eq : dη0 = derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (η c)) := by
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
        simp [dη0, PeriodicSobolev.val_toLower]
    rw [inner0_hilbertOp_skew, hd_eq, ← inner0_neg_left, neg_hilbertOp_derivOp,
      ← toLower_kOp (Nat.zero_le 2) (η c)]
  have h_madj : ∀ u : Hper 1,
      inner0 dη0 (mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) u)) =
        inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 1) u) := fun u ↦ by
    rw [← inner0_mOp_left, mOp_derivOp]
  obtain ⟨a₁, ha₁_eq⟩ := (isSimpleTranslationalKernel_iff c (η c)).1 hker v₀ hlv0
  obtain ⟨a₂, ha₂_eq⟩ := (ker_kOp_iff w₀).1 hkw0
  subst ha₁_eq ha₂_eq
  have hw₁_diff : kOp 0 (w₁ - a₁ • Hη1) = 0 := by
    simp only [map_sub, hkw1, map_smul, PeriodicSobolev.toLower_toLower, hk_H]
    exact sub_self _
  obtain ⟨b₂, hb₂_eq⟩ := (ker_kOp_iff _).1 hw₁_diff
  have hw₁_eq : w₁ = a₁ • Hη1 + b₂ • constOne 1 := (eq_add_of_sub_eq hb₂_eq).trans (add_comm _ _)
  have hv₁_diff : lOp c (η c) (v₁ - (a₁ • (-dηc1) + a₂ • (-constOne 1))) = 0 := by
    simp only [map_sub, hlv1, map_add, map_smul, PeriodicSobolev.toLower_toLower,
      toLower_constOne, hl_neg_dc, hl_neg_c1]
    module
  obtain ⟨b₁, hb₁_eq⟩ := (isSimpleTranslationalKernel_iff c (η c)).1 hker _ hv₁_diff
  have hv₁_eq : v₁ = a₁ • (-dηc1) + a₂ • (-constOne 1) + b₁ • dη1 :=
    (eq_add_of_sub_eq hb₁_eq).trans (add_comm _ _)
  have ha₂ : a₂ = 0 := by
    have h0 := congrArg (inner0 (constOne 0)) hkw2
    have hk0 : inner0 (constOne 0) (kOp 0 w₂) = 0 := by
      rw [inner0_constOne_left, torusCosCoeff_kOp]; simp
    rw [hk0, h_one_m, hv₁_eq, map_add, map_add, map_smul, map_smul, map_smul, map_neg, map_neg,
      toLower_constOne, hlow_dc, hlow_d, inner0_add_right, inner0_add_right, inner0_smul_right,
      inner0_smul_right, inner0_smul_right, inner0_neg_right, inner0_neg_right,
      inner0_one_plus_two_kOp_deriv_speed hbr hc,
      show inner0 (constOne 0 + (2 : ℝ) • kη0) (constOne 0) = 1 by
        rw [inner0_add_left, inner0_constOne_self, inner0_smul_left, inner0_comm,
          inner0_constOne_kOp, mul_zero, add_zero],
      inner0_eq_zero_of_even_odd (isEvenPeriodic_constOne.add (hev_kη.smul 2)) hodd_dη] at h0
    linarith
  have ha₁ : a₁ ≠ 0 := fun ha₁0 ↦ by
    rcases hne with h1 | h2
    · exact h1 (by simp [ha₁0])
    · exact h2 (by simp [ha₂])
  rw [ha₂, zero_smul, add_zero] at hv₁_eq
  obtain ⟨hkw2t, hlv2t, _, _, hw2_even, hv2_odd⟩ := reducedChain2_spec hbr hc hker
  change kOp 0 w2t = mOp (η c) (-(PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) at hkw2t
  rw [hdet, zero_div, zero_smul, sub_zero] at hlv2t
  have hw₂_diff : kOp 0 (w₂ - (a₁ • w2t + b₁ • Hη1)) = 0 := by
    simp only [map_sub, hkw2, hv₁_eq, map_add, map_smul, map_neg, hlow_dc, hlow_d, hkw2t, hk_H]
    module
  obtain ⟨c₂, hc₂_eq⟩ := (ker_kOp_iff _).1 hw₂_diff
  have hw₂_eq : w₂ = a₁ • w2t + b₁ • Hη1 + c₂ • constOne 1 :=
    (eq_add_of_sub_eq hc₂_eq).trans (add_comm _ _)
  have h_v2t : lOp c (η c) v2t = -(2 * c) • hilbertOp 0 (-PeriodicSobolev.toLower
      (Nat.zero_le 3) (dη c)) + mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) Hη1) := by
    change lOp c (η c) v2t = _ at hlv2t
    rw [hlv2t, map_neg, hlow_H]; module
  have hv₂_diff : lOp c (η c) (v₂ - (a₁ • v2t + b₁ • (-dηc1) + b₂ • (-constOne 1))) = 0 := by
    simp only [map_sub, hlv2, hv₁_eq, hw₁_eq, map_add, map_smul, map_neg, hlow_dc, hlow_d,
      toLower_constOne, h_v2t, hl_neg_dc, hl_neg_c1]
    module
  obtain ⟨c₁, hc₁_eq⟩ := (isSimpleTranslationalKernel_iff c (η c)).1 hker _ hv₂_diff
  have hv₂_eq : v₂ = a₁ • v2t + b₁ • (-dηc1) + b₂ • (-constOne 1) + c₁ • dη1 :=
    (eq_add_of_sub_eq hc₁_eq).trans (add_comm _ _)
  have hb₂ : b₂ = 0 := by
    have h0 := congrArg (inner0 (constOne 0)) hkw3
    have hk0 : inner0 (constOne 0) (kOp 0 w₃) = 0 := by
      rw [inner0_constOne_left, torusCosCoeff_kOp]; simp
    have hev_12k : IsEvenPeriodic (constOne 0 + (2 : ℝ) • kη0) :=
      isEvenPeriodic_constOne.add (hev_kη.smul 2)
    rw [hk0, h_one_m, hv₂_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      map_neg, map_neg, toLower_constOne, hlow_dc, hlow_d, inner0_add_right, inner0_add_right,
      inner0_add_right, inner0_smul_right, inner0_smul_right, inner0_smul_right,
      inner0_smul_right, inner0_neg_right, inner0_neg_right,
      inner0_eq_zero_of_even_odd hev_12k hv2_odd,
      inner0_one_plus_two_kOp_deriv_speed hbr hc,
      show inner0 (constOne 0 + (2 : ℝ) • kη0) (constOne 0) = 1 by
        rw [inner0_add_left, inner0_constOne_self, inner0_smul_left, inner0_comm,
          inner0_constOne_kOp, mul_zero, add_zero],
      inner0_eq_zero_of_even_odd hev_12k hodd_dη] at h0
    linarith
  rw [hb₂, zero_smul, add_zero] at hv₂_eq
  obtain ⟨hkw3t, hlv3t, _, _, _, _⟩ := reducedChain3_spec hbr hc hker
  change kOp 0 w3t = mOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) v2t) at hkw3t
  change lOp c (η c) v3t =
    -(2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v2t) +
      mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) w2t) at hlv3t
  have hw₃_diff : kOp 0 (w₃ - (a₁ • w3t + b₁ • w2t + c₁ • Hη1)) = 0 := by
    simp only [map_sub, hkw3, hv₂_eq, map_add, map_smul, map_neg, hlow_dc, hlow_d, hkw3t, hkw2t,
      hk_H]
    module
  obtain ⟨d₂, hd₂_eq⟩ := (ker_kOp_iff _).1 hw₃_diff
  have hw₃_eq : w₃ = a₁ • w3t + b₁ • w2t + c₁ • Hη1 + d₂ • constOne 1 :=
    (eq_add_of_sub_eq hd₂_eq).trans (add_comm _ _)
  have hv₃_diff :
      lOp c (η c) (v₃ - (a₁ • v3t + b₁ • v2t + c₁ • (-dηc1) + c₂ • (-constOne 1))) = 0 := by
    simp only [map_sub, hlv3, hv₂_eq, hw₂_eq, map_add, map_smul, map_neg, hlow_dc, hlow_d,
      toLower_constOne, hlv3t, h_v2t, hl_neg_dc, hl_neg_c1]
    module
  obtain ⟨d₁, hd₁_eq⟩ := (isSimpleTranslationalKernel_iff c (η c)).1 hker _ hv₃_diff
  have hv₃_eq : v₃ = a₁ • v3t + b₁ • v2t + c₁ • (-dηc1) + c₂ • (-constOne 1) + d₁ • dη1 :=
    (eq_add_of_sub_eq hd₁_eq).trans (add_comm _ _)
  have hobs4 := congrArg (inner0 dη0) hlv4
  have hl_v4 : inner0 dη0 (lOp c (η c) v₄) = 0 := by
    rw [← hlow_d, ← inner0_lOp_symm, lOp_derivOp c (η c) (hbr.babenko c hc), inner0_def,
      inner_zero_left, mul_zero]
  rw [hl_v4, inner0_add_right, inner0_smul_right, h_hilbert, h_madj, hw₃_eq, hv₃_eq] at hobs4
  simp only [map_add, map_smul, map_neg, toLower_constOne, hlow_d, hlow_dc, hlow_H,
    inner0_add_right, inner0_smul_right, inner0_neg_right] at hobs4
  have hw2_orth : inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 1) w2t) = 0 := by
    rw [inner0_comm]; exact inner0_eq_zero_of_even_odd hw2_even hodd_dη
  have hc1_orth : inner0 dη0 (constOne 0) = 0 := by
    rw [inner0_comm]; exact inner0_eq_zero_of_even_odd isEvenPeriodic_constOne hodd_dη
  have hv2_orth : inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 1) v2t) = 0 :=
    inner0_eq_zero_of_even_odd hev_kη hv2_odd
  have kc1_orth : inner0 kη0 (constOne 0) = 0 := by
    rw [inner0_comm]; exact inner0_constOne_kOp 2 (η c)
  have kdη_orth : inner0 kη0 dη0 = 0 := inner0_eq_zero_of_even_odd hev_kη hodd_dη
  have hH_orth : inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c))) =
      inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 3) (η c)) :=
    inner0_derivOp_hilbertOp_self_bif (η c)
  rw [hw2_orth, hc1_orth, hv2_orth, kc1_orth, kdη_orth, hH_orth] at hobs4
  have hcomb : a₁ * normalFormB (hbr.babenko c hc) (hbr.nonStagnation c hc)
      (hbr.deriv_ne_zero c hc) hker (dη c) +
      c₁ * criticalDeterminant c (η c) (dη c) = 0 := by
    rw [normalFormB_def, criticalDeterminant_def]
    change a₁ * (inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 1) w3t) -
        2 * c * inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 1) v3t)) +
      c₁ * (inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 3) (η c)) +
        2 * c * inner0 kη0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) = 0
    linear_combination -hobs4
  rw [hdet, mul_zero, add_zero] at hcomb
  exact ha₁ ((mul_eq_zero.1 hcomb).resolve_right hB)

/-! ### Fixed-Space Bordered Lyapunov--Schmidt Operator -/

/-- Domain space `(oddSubmodule 1 × ℝ) × (evenSubmodule 1 × evenSubmodule 1)` for the fixed-space
Lyapunov--Schmidt reduction. -/
abbrev BifurcationDom : Type :=
  (oddSubmodule 1 × ℝ) × (evenSubmodule 1 × evenSubmodule 1)

/-- Codomain space `(oddSubmodule 0 × ℝ) × (evenSubmodule 0 × evenSubmodule 0)` for the fixed-space
Lyapunov--Schmidt reduction. -/
abbrev BifurcationCod : Type :=
  (oddSubmodule 0 × ℝ) × (evenSubmodule 0 × evenSubmodule 0)

/-- Normalized $L^2(\mathbb{T})$ inner product functional `g ↦ inner0 f g` as a continuous linear
functional. -/
def inner0CLM (f : Hper 0) : Hper 0 →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • innerSL ℝ f

/-- Evaluation of `inner0CLM f g`. -/
@[simp]
theorem inner0CLM_apply (f g : Hper 0) : inner0CLM f g = inner0 f g := by
  unfold inner0CLM
  rfl

/-- Projection onto the odd `v`-component in `Hper 1` of `BifurcationDom`. -/
def domVOdd : BifurcationDom →L[ℝ] Hper 1 :=
  (oddSubmodule 1).subtypeL.comp
    ((ContinuousLinearMap.fst ℝ (oddSubmodule 1) ℝ).comp
      (ContinuousLinearMap.fst ℝ (oddSubmodule 1 × ℝ) (evenSubmodule 1 × evenSubmodule 1)))

/-- Projection onto the scalar Lyapunov--Schmidt parameter `β : ℝ` of `BifurcationDom`. -/
def domBeta : BifurcationDom →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (oddSubmodule 1) ℝ).comp
    (ContinuousLinearMap.fst ℝ (oddSubmodule 1 × ℝ) (evenSubmodule 1 × evenSubmodule 1))

/-- Projection onto the even `v`-component in `Hper 1` of `BifurcationDom`. -/
def domVEven : BifurcationDom →L[ℝ] Hper 1 :=
  (evenSubmodule 1).subtypeL.comp
    ((ContinuousLinearMap.fst ℝ (evenSubmodule 1) (evenSubmodule 1)).comp
      (ContinuousLinearMap.snd ℝ (oddSubmodule 1 × ℝ) (evenSubmodule 1 × evenSubmodule 1)))

/-- Projection onto the even `w`-component in `Hper 1` of `BifurcationDom`. -/
def domWEven : BifurcationDom →L[ℝ] Hper 1 :=
  (evenSubmodule 1).subtypeL.comp
    ((ContinuousLinearMap.snd ℝ (evenSubmodule 1) (evenSubmodule 1)).comp
      (ContinuousLinearMap.snd ℝ (oddSubmodule 1 × ℝ) (evenSubmodule 1 × evenSubmodule 1)))

/-- Evaluation of `domVOdd`. -/
@[simp]
theorem domVOdd_apply (vOdd : oddSubmodule 1) (β : ℝ) (vEven wEven : evenSubmodule 1) :
    domVOdd ((vOdd, β), (vEven, wEven)) = (vOdd : Hper 1) := by
  unfold domVOdd
  rfl

/-- Evaluation of `domBeta`. -/
@[simp]
theorem domBeta_apply (vOdd : oddSubmodule 1) (β : ℝ) (vEven wEven : evenSubmodule 1) :
    domBeta ((vOdd, β), (vEven, wEven)) = β := by
  unfold domBeta
  rfl

/-- Evaluation of `domVEven`. -/
@[simp]
theorem domVEven_apply (vOdd : oddSubmodule 1) (β : ℝ) (vEven wEven : evenSubmodule 1) :
    domVEven ((vOdd, β), (vEven, wEven)) = (vEven : Hper 1) := by
  unfold domVEven
  rfl

/-- Evaluation of `domWEven`. -/
@[simp]
theorem domWEven_apply (vOdd : oddSubmodule 1) (β : ℝ) (vEven wEven : evenSubmodule 1) :
    domWEven ((vOdd, β), (vEven, wEven)) = (wEven : Hper 1) := by
  unfold domWEven
  rfl

/-- Unperturbed ($\sigma = 0$) bordered Lyapunov--Schmidt operator `BifurcationDom →L[ℝ]
BifurcationCod`. -/
def bifurcationOp0 (c : ℝ) (η : Hper 3) : BifurcationDom →L[ℝ] BifurcationCod :=
  let dη₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
  let c₁₁ : BifurcationDom →L[ℝ] oddSubmodule 0 :=
    (oddProj 0).comp ((lOp c η).comp domVOdd + domBeta.smulRight dη₀)
  let c₁₂ : BifurcationDom →L[ℝ] ℝ :=
    (inner0CLM dη₀).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd)
  let c₂₁ : BifurcationDom →L[ℝ] evenSubmodule 0 :=
    (evenProj 0).comp
      ((lOp c η).comp domVEven -
        (mAdjOp η).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domWEven) +
        (2 * c) • ((hilbertOp 0).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd)))
  let c₂₂ : BifurcationDom →L[ℝ] evenSubmodule 0 :=
    (evenProj 0).comp
      ((kOp 0).comp domWEven +
        ((inner0CLM (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))).comp
          ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven)).smulRight (constOne 0))
  (c₁₁.prod c₁₂).prod (c₂₁.prod c₂₂)

/-- Definitional unfolding of `bifurcationOp0`. -/
theorem bifurcationOp0_def (c : ℝ) (η : Hper 3) :
    bifurcationOp0 c η =
      let dη₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
      let c₁₁ : BifurcationDom →L[ℝ] oddSubmodule 0 :=
        (oddProj 0).comp ((lOp c η).comp domVOdd + domBeta.smulRight dη₀)
      let c₁₂ : BifurcationDom →L[ℝ] ℝ :=
        (inner0CLM dη₀).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd)
      let c₂₁ : BifurcationDom →L[ℝ] evenSubmodule 0 :=
        (evenProj 0).comp
          ((lOp c η).comp domVEven -
            (mAdjOp η).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domWEven) +
            (2 * c) • ((hilbertOp 0).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd)))
      let c₂₂ : BifurcationDom →L[ℝ] evenSubmodule 0 :=
        (evenProj 0).comp
          ((kOp 0).comp domWEven +
            ((inner0CLM (constOne 0 + (2 : ℝ) •
              PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))).comp
              ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven)).smulRight
              (constOne 0))
      (c₁₁.prod c₁₂).prod (c₂₁.prod c₂₂) := by
  unfold bifurcationOp0
  rfl

/-- Evaluation of `bifurcationOp0 c η` on `((vOdd, β), (vEven, wEven))`. -/
@[simp]
theorem bifurcationOp0_apply (c : ℝ) (η : Hper 3) (vOdd : oddSubmodule 1) (β : ℝ)
    (vEven wEven : evenSubmodule 1) :
    bifurcationOp0 c η ((vOdd, β), (vEven, wEven)) =
      ((oddProj 0 (lOp c η vOdd + β • PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)),
        inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 1) (vOdd : Hper 1))),
       (evenProj 0 (lOp c η vEven -
          mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) (wEven : Hper 1)) +
          (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) (vOdd : Hper 1))),
        evenProj 0 (kOp 0 wEven +
          (inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
            (PeriodicSobolev.toLower (Nat.zero_le 1) (vEven : Hper 1))) • constOne 0))) := by
  unfold bifurcationOp0
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    domVOdd_apply, domBeta_apply, domVEven_apply, domWEven_apply, inner0CLM_apply]
  rw [domWEven_apply]

/-- $\sigma$-perturbation operator `bifurcationPerturb c η : BifurcationDom →L[ℝ] BifurcationCod`
encoding the $\lambda^2$-terms of `\eqref{spec-Bab-eq}`. -/
def bifurcationPerturb (c : ℝ) (η : Hper 3) : BifurcationDom →L[ℝ] BifurcationCod :=
  let p₁₁ : BifurcationDom →L[ℝ] oddSubmodule 0 :=
    (oddProj 0).comp
      ((mAdjOp η).comp
        ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp
          ((kInv0 0).comp
            ((mOp η).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd)))) -
        (2 * c) • ((hilbertOp 0).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven)))
  let p₂₂ : BifurcationDom →L[ℝ] evenSubmodule 0 :=
    (evenProj 0).comp
      ((mOp η).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven))
  (p₁₁.prod (0 : BifurcationDom →L[ℝ] ℝ)).prod
    ((0 : BifurcationDom →L[ℝ] evenSubmodule 0).prod p₂₂)

/-- Definitional unfolding of `bifurcationPerturb`. -/
theorem bifurcationPerturb_def (c : ℝ) (η : Hper 3) :
    bifurcationPerturb c η =
      let p₁₁ : BifurcationDom →L[ℝ] oddSubmodule 0 :=
        (oddProj 0).comp
          ((mAdjOp η).comp
            ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp
              ((kInv0 0).comp
                ((mOp η).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVOdd)))) -
            (2 * c) •
              ((hilbertOp 0).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven)))
      let p₂₂ : BifurcationDom →L[ℝ] evenSubmodule 0 :=
        (evenProj 0).comp
          ((mOp η).comp ((PeriodicSobolev.toLower (Nat.zero_le 1)).comp domVEven))
      (p₁₁.prod (0 : BifurcationDom →L[ℝ] ℝ)).prod
        ((0 : BifurcationDom →L[ℝ] evenSubmodule 0).prod p₂₂) := by
  unfold bifurcationPerturb
  rfl

/-- Evaluation of `bifurcationPerturb c η` on `((vOdd, β), (vEven, wEven))`. -/
@[simp]
theorem bifurcationPerturb_apply (c : ℝ) (η : Hper 3) (vOdd : oddSubmodule 1) (β : ℝ)
    (vEven wEven : evenSubmodule 1) :
    bifurcationPerturb c η ((vOdd, β), (vEven, wEven)) =
      ((oddProj 0 (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
          (kInv0 0 (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) (vOdd : Hper 1))))) -
          (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) (vEven : Hper 1))),
        (0 : ℝ)),
       ((0 : evenSubmodule 0),
        evenProj 0 (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) (vEven : Hper 1))))) := by
  unfold bifurcationPerturb
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    sub_apply, smul_apply, zero_apply, domVOdd_apply, domVEven_apply]

/-- Full $\sigma$-dependent bordered Lyapunov--Schmidt operator
`bifurcationOp c η σ := bifurcationOp0 c η - σ • bifurcationPerturb c η`. -/
def bifurcationOp (c : ℝ) (η : Hper 3) (σ : ℝ) : BifurcationDom →L[ℝ] BifurcationCod :=
  bifurcationOp0 c η - σ • bifurcationPerturb c η

/-- Definitional unfolding of `bifurcationOp`. -/
theorem bifurcationOp_def (c : ℝ) (η : Hper 3) (σ : ℝ) :
    bifurcationOp c η σ = bifurcationOp0 c η - σ • bifurcationPerturb c η := by
  unfold bifurcationOp
  rfl

/-- Evaluation of `bifurcationOp c η σ`. -/
@[simp]
theorem bifurcationOp_apply (c : ℝ) (η : Hper 3) (σ : ℝ) (x : BifurcationDom) :
    bifurcationOp c η σ x = bifurcationOp0 c η x - σ • bifurcationPerturb c η x := by
  unfold bifurcationOp
  rfl

/-- Right-hand side `((0, inner0 dη₀ dη₀), (0, 0))` normalizing the odd translational mode
along $\eta'$. -/
def bifurcationRhs (η : Hper 3) : BifurcationCod :=
  let dη₀ := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
  ((0, inner0 dη₀ dη₀), (0, 0))

/-- Definitional unfolding of `bifurcationRhs`. -/
theorem bifurcationRhs_def (η : Hper 3) :
    bifurcationRhs η =
      ((0, inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))), (0, 0)) := by
  unfold bifurcationRhs
  rfl

/-- Under `IsBabenkoSolution c η`, `NonStagnation c η`, even parity of `η`, `derivOp 2 η ≠ 0`,
and `IsSimpleTranslationalKernel c η`, `bifurcationOp0 c η` is continuously invertible. -/
theorem isInvertible_bifurcationOp0 {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (heven : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) :
    (bifurcationOp0 c η).IsInvertible := by
  let dη₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
  let dη₁ : Hper 1 := PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)
  have hd0 : dη₀ ≠ 0 := fun h ↦
    hd (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
  have hinner_d : inner0 dη₀ dη₀ ≠ 0 := by
    rw [inner0_def, real_inner_self_eq_norm_sq]
    exact mul_ne_zero (inv_pos.2 Real.two_pi_pos).ne'
      (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hd0)).ne'
  have hlow_d : PeriodicSobolev.toLower (Nat.zero_le 1) dη₁ = dη₀ :=
    PeriodicSobolev.toLower_toLower (Nat.zero_le 1) (Nat.le_succ 1) (derivOp 2 η)
  have hodd_dη : IsOddPeriodic dη₀ := heven.derivOp
  have hodd_dη₁ : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) dη₁) := by
    rwa [hlow_d]
  refine ⟨ContinuousLinearEquiv.ofBijective (bifurcationOp0 c η) ?_ ?_, rfl⟩
  · rw [LinearMap.ker_eq_bot]
    rintro ⟨⟨vOdd1, β1⟩, ⟨vEven1, wEven1⟩⟩ ⟨⟨vOdd2, β2⟩, ⟨vEven2, wEven2⟩⟩ heq
    have hdiff : bifurcationOp0 c η
        ((vOdd1 - vOdd2, β1 - β2), (vEven1 - vEven2, wEven1 - wEven2)) = 0 := by
      have hsub : ((vOdd1 - vOdd2, β1 - β2), (vEven1 - vEven2, wEven1 - wEven2)) =
          ((vOdd1, β1), (vEven1, wEven1)) - ((vOdd2, β2), (vEven2, wEven2)) := rfl
      change bifurcationOp0 c η _ = 0
      change bifurcationOp0 c η ((vOdd1, β1), (vEven1, wEven1)) =
        bifurcationOp0 c η ((vOdd2, β2), (vEven2, wEven2)) at heq
      rw [hsub, map_sub, sub_eq_zero.2 heq]
    set vOdd := vOdd1 - vOdd2
    set β := β1 - β2
    set vEven := vEven1 - vEven2
    set wEven := wEven1 - wEven2
    have hvOdd_prop : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (vOdd : Hper 1)) :=
      (mem_oddSubmodule_iff 1 _).1 vOdd.2
    have hvEven_prop : IsEvenPeriodic
        (PeriodicSobolev.toLower (Nat.zero_le 1) (vEven : Hper 1)) :=
      (mem_evenSubmodule_iff 1 _).1 vEven.2
    have hwEven_prop : IsEvenPeriodic
        (PeriodicSobolev.toLower (Nat.zero_le 1) (wEven : Hper 1)) :=
      (mem_evenSubmodule_iff 1 _).1 wEven.2
    rw [bifurcationOp0_apply] at hdiff
    simp only [Prod.mk_eq_zero] at hdiff
    rcases hdiff with ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩
    have h11' : lOp c η vOdd + β • dη₀ = 0 := by
      have := congrArg Subtype.val h11
      rwa [oddProj0_eq_self ((heven.lOp_odd c hvOdd_prop).add (IsOddPeriodic.smul β hodd_dη)),
        ZeroMemClass.coe_zero] at this
    have hβ : β = 0 := by
      have h0 := congrArg (inner0 dη₀) h11'
      have horth : inner0 dη₀ (lOp c η vOdd) = 0 := by
        rw [← hlow_d, ← inner0_lOp_symm, lOp_derivOp c η hη, inner0_def, inner_zero_left,
          mul_zero]
      rw [inner0_add_right, inner0_smul_right, horth, zero_add, inner0_zero_right_bif] at h0
      exact (mul_eq_zero.1 h0).resolve_right hinner_d
    rw [hβ, zero_smul, add_zero] at h11'
    obtain ⟨a, ha⟩ := (isSimpleTranslationalKernel_iff c η).1 hker vOdd h11'
    have ha0 : a = 0 := by
      rw [ha, map_smul, hlow_d, inner0_smul_right] at h12
      exact (mul_eq_zero.1 h12).resolve_right hinner_d
    have hvOdd0 : (vOdd : Hper 1) = 0 := by rw [ha, ha0, zero_smul]
    have hvOdd_sub : vOdd = 0 := Subtype.ext hvOdd0
    have h22' : kOp 0 wEven + (inner0 (constOne 0 + (2 : ℝ) •
        PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) (vEven : Hper 1))) • constOne 0 = 0 := by
      have := congrArg Subtype.val h22
      have hk_even : IsEvenPeriodic (kOp 0 wEven) := by
        simpa only [toLower_self_zero_pub] using hwEven_prop.kOp
      rwa [evenProj0_eq_self (hk_even.add (IsEvenPeriodic.smul _ isEvenPeriodic_constOne)),
        ZeroMemClass.coe_zero] at this
    have hγ : inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) (vEven : Hper 1)) = 0 := by
      have h0 := congrArg (inner0 (constOne 0)) h22'
      have hk0 := inner0_constOne_kOp 0 wEven
      rw [toLower_self_zero_pub] at hk0
      rw [inner0_add_right, inner0_smul_right, hk0, zero_add, inner0_constOne_self, mul_one,
        inner0_zero_right_bif] at h0
      exact h0
    rw [hγ, zero_smul, add_zero] at h22'
    obtain ⟨μ, hμ⟩ := (ker_kOp_iff (wEven : Hper 1)).1 h22'
    have h21' : lOp c η vEven - mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
        (wEven : Hper 1)) +
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) (vOdd : Hper 1)) = 0 := by
      have := congrArg Subtype.val h21
      have hH : IsEvenPeriodic (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1)
          (vOdd : Hper 1))) := by
        rw [← toLower_hilbertOp (Nat.zero_le 1)]
        exact hvOdd_prop.hilbertOp
      rwa [evenProj0_eq_self
          (((heven.lOp_even c hvEven_prop).sub (heven.mAdjOp_even hwEven_prop)).add
            (IsEvenPeriodic.smul _ hH)),
        ZeroMemClass.coe_zero] at this
    rw [hvOdd0, map_zero, map_zero, smul_zero, add_zero, hμ, map_smul, toLower_constOne,
      map_smul, mAdjOp_constOne] at h21'
    have hμ0 : μ = 0 := by
      have h0 := congrArg (inner0 (constOne 0)) h21'
      have hl1 : inner0 (constOne 0) (lOp c η vEven) = 0 := by
        rw [← toLower_constOne (Nat.zero_le 1), ← inner0_lOp_symm, lOp_constOne,
          inner0_neg_left, hγ, neg_zero]
      have hm1 : inner0 (constOne 0) (constOne 0 + (2 : ℝ) •
          PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) = 1 := by
        rw [inner0_add_right, inner0_constOne_self, inner0_smul_right,
          inner0_constOne_kOp 2 η, mul_zero, add_zero]
      rw [inner0_sub_right, inner0_smul_right, hl1, hm1, mul_one, zero_sub,
        inner0_zero_right_bif] at h0
      linarith
    rw [hμ0, zero_smul, sub_zero] at h21'
    have hwEven_sub : wEven = 0 := Subtype.ext (by simp [hμ, hμ0])
    obtain ⟨b, hb⟩ := (isSimpleTranslationalKernel_iff c η).1 hker vEven h21'
    have hb0 : b = 0 := by
      have h0 : inner0 dη₀ (PeriodicSobolev.toLower (Nat.zero_le 1) (vEven : Hper 1)) = 0 := by
        rw [inner0_comm]; exact inner0_eq_zero_of_even_odd hvEven_prop hodd_dη
      rw [hb, map_smul, hlow_d, inner0_smul_right] at h0
      exact (mul_eq_zero.1 h0).resolve_right hinner_d
    have hvEven_sub : vEven = 0 := Subtype.ext (by simp [hb, hb0])
    exact Prod.ext (Prod.ext (sub_eq_zero.1 hvOdd_sub) (sub_eq_zero.1 hβ))
      (Prod.ext (sub_eq_zero.1 hvEven_sub) (sub_eq_zero.1 hwEven_sub))
  · rw [LinearMap.range_eq_top]
    rintro ⟨⟨g₁, r⟩, ⟨g₂, g₃⟩⟩
    have hg1_odd : IsOddPeriodic g₁.1 := by
      have hg := (mem_oddSubmodule_iff 0 _).1 g₁.2
      rwa [toLower_self_zero_pub] at hg
    have hg2_even : IsEvenPeriodic g₂.1 := by
      have hg := (mem_evenSubmodule_iff 0 _).1 g₂.2
      rwa [toLower_self_zero_pub] at hg
    have hg3_even : IsEvenPeriodic g₃.1 := by
      have hg := (mem_evenSubmodule_iff 0 _).1 g₃.2
      rwa [toLower_self_zero_pub] at hg
    let β : ℝ := inner0 dη₀ g₁.1 / inner0 dη₀ dη₀
    have hg1_orth : inner0 dη₀ (g₁.1 - β • dη₀) = 0 := by
      rw [inner0_sub_right, inner0_smul_right]
      dsimp only [β]
      rw [div_mul_cancel₀ _ hinner_d, sub_self]
    let vOddVal : Hper 1 := lInv0 hη hns hd hker (g₁.1 - β • dη₀) + (r / inner0 dη₀ dη₀) • dη₁
    have hvOdd_mem : vOddVal ∈ oddSubmodule 1 := by
      rw [mem_oddSubmodule_iff]
      dsimp only [vOddVal]
      rw [map_add, map_smul]
      exact (isOddPeriodic_lInv0_pub hη hns hd hker heven
          (hg1_odd.sub (IsOddPeriodic.smul β hodd_dη))).add
        (IsOddPeriodic.smul _ hodd_dη₁)
    let vOdd : oddSubmodule 1 := ⟨vOddVal, hvOdd_mem⟩
    have hvOdd_prop : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (vOdd : Hper 1)) :=
      (mem_oddSubmodule_iff 1 _).1 vOdd.2
    let α : ℝ := inner0 (constOne 0) g₃.1
    have hg3_zm : inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 0)
        (g₃.1 - α • constOne 0)) = 0 := by
      rw [toLower_self_zero_pub, inner0_sub_right, inner0_smul_right, inner0_constOne_self,
        mul_one]
      dsimp only [α]
      ring
    let w₀ : Hper 1 := kInv0 0 (g₃.1 - α • constOne 0)
    have hw0_even : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) w₀) :=
      isEvenPeriodic_kInv0_pub (hg3_even.sub (IsEvenPeriodic.smul α isEvenPeriodic_constOne))
    let μ : ℝ := -α - inner0 (constOne 0)
      (g₂.1 + mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) w₀) -
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) (vOdd : Hper 1)))
    let wEvenVal : Hper 1 := w₀ + μ • constOne 1
    have hwEven_mem : wEvenVal ∈ evenSubmodule 1 := by
      rw [mem_evenSubmodule_iff]
      dsimp only [wEvenVal]
      rw [map_add, map_smul, toLower_constOne]
      exact hw0_even.add (IsEvenPeriodic.smul μ isEvenPeriodic_constOne)
    let wEven : evenSubmodule 1 := ⟨wEvenVal, hwEven_mem⟩
    have hwEven_prop : IsEvenPeriodic
        (PeriodicSobolev.toLower (Nat.zero_le 1) (wEven : Hper 1)) :=
      (mem_evenSubmodule_iff 1 _).1 wEven.2
    let rhsEven : Hper 0 := g₂.1 + mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
        (wEven : Hper 1)) -
      (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) (vOdd : Hper 1))
    have hrhsEven_even : IsEvenPeriodic rhsEven := by
      have hH : IsEvenPeriodic (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1)
          (vOdd : Hper 1))) := by
        rw [← toLower_hilbertOp (Nat.zero_le 1)]
        exact hvOdd_prop.hilbertOp
      exact (hg2_even.add (heven.mAdjOp_even hwEven_prop)).sub (IsEvenPeriodic.smul _ hH)
    have hrhsEven_orth : inner0 dη₀ rhsEven = 0 := by
      rw [inner0_comm]; exact inner0_eq_zero_of_even_odd hrhsEven_even hodd_dη
    let vEvenVal : Hper 1 := lInv0 hη hns hd hker rhsEven
    have hvEven_mem : vEvenVal ∈ evenSubmodule 1 := by
      rw [mem_evenSubmodule_iff]
      exact isEvenPeriodic_lInv0_pub hη hns hd hker heven hrhsEven_even
    let vEven : evenSubmodule 1 := ⟨vEvenVal, hvEven_mem⟩
    refine ⟨((vOdd, β), (vEven, wEven)), ?_⟩
    change bifurcationOp0 c η ((vOdd, β), (vEven, wEven)) = ((g₁, r), (g₂, g₃))
    rw [bifurcationOp0_apply]
    have h11 : lOp c η vOdd + β • PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) =
        g₁.1 := by
      change lOp c η vOddVal + β • dη₀ = g₁.1
      dsimp only [vOddVal]
      rw [map_add, map_smul, lOp_derivOp c η hη, smul_zero, add_zero,
        lOp_lInv0 hη hns hd hker hg1_orth, sub_add_cancel]
    have h12 : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) (vOdd : Hper 1)) = r := by
      change inner0 dη₀ (PeriodicSobolev.toLower (Nat.zero_le 1) vOddVal) = r
      dsimp only [vOddVal]
      rw [map_add, map_smul, hlow_d, inner0_add_right, inner0_smul_right,
        inner0_derivOp_lInv0 hη hns hd hker _, zero_add, div_mul_cancel₀ _ hinner_d]
    have h21 : lOp c η vEven - mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
        (wEven : Hper 1)) +
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) (vOdd : Hper 1)) = g₂.1 := by
      change lOp c η vEvenVal - _ + _ = g₂.1
      rw [lOp_lInv0 hη hns hd hker hrhsEven_orth]
      dsimp only [rhsEven]
      abel
    have hγ : inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) (vEven : Hper 1)) = α := by
      have hc1 : constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) =
          -(lOp c η (constOne 1)) := by
        rw [lOp_constOne, neg_neg]
      rw [hc1, inner0_neg_left, inner0_lOp_symm, toLower_constOne]
      have hlv : lOp c η vEven = rhsEven := lOp_lInv0 hη hns hd hker hrhsEven_orth
      rw [hlv]
      have h_rhs_split : rhsEven = (g₂.1 + mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) w₀) -
          (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) (vOdd : Hper 1))) +
          μ • (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) := by
        dsimp only [rhsEven, wEven, wEvenVal]
        rw [map_add, map_smul, toLower_constOne, map_add, map_smul, mAdjOp_constOne]
        abel
      have hm1 : inner0 (constOne 0) (constOne 0 + (2 : ℝ) •
          PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) = 1 := by
        rw [inner0_add_right, inner0_constOne_self, inner0_smul_right,
          inner0_constOne_kOp 2 η, mul_zero, add_zero]
      rw [h_rhs_split, inner0_add_right, inner0_smul_right, hm1, mul_one]
      dsimp only [μ]
      ring
    have h22 : kOp 0 wEven + (inner0 (constOne 0 + (2 : ℝ) •
        PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) (vEven : Hper 1))) • constOne 0 = g₃.1 := by
      rw [hγ]
      change kOp 0 wEvenVal + α • constOne 0 = g₃.1
      dsimp only [wEvenVal]
      rw [map_add, map_smul, kOp_constOne, smul_zero, add_zero]
      dsimp only [w₀]
      rw [kOp_kInv0_of_zeroMean hg3_zm, sub_add_cancel]
    simp only [h11, oddProj_coe, h12, h21, evenProj_coe, h22]

end Papers.arxiv_2503_15713
