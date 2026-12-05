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

public import Papers.arxiv_2503_15713.BabenkoFredholm
import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stability Threshold and Critical-Point Criterion for Stokes Waves

This module formalizes Section 3 of `arXiv:2503.15713v1`:

* Smooth one-parameter branch of even zero-mean Babenko solutions `StokesWaveBranch I η dη`
  (Assumption 1).
* Differentiation of Babenko's equation and the zero-mean constraint
  with respect to wave speed $c$: $\mathcal{L}\partial_c\eta + 2c K\eta = 0$ and
  $\langle 1 + 2K\eta, \partial_c\eta \rangle = 0$.
* Critical determinant $\mathcal{D}(c) := \langle K\eta, \eta \rangle + 2c\langle K\eta,
  \partial_c\eta \rangle$, proof that $\mathcal{P}'(c) = \mathcal{D}(c)$,
  $\mathcal{E}'(c) = \mathcal{P}(c)$, and $\mathcal{H}'(c) =
  c\mathcal{P}'(c)$.
* Jordan chain equations, stability
  threshold (Definition 1), **Theorem 1**,
  and the $4 \oplus 2$ Jordan chain structure of Remark 6.

## Main declarations

* `Papers.arxiv_2503_15713.StokesWaveBranch`: smooth branch of even zero-mean Stokes waves.
* `Papers.arxiv_2503_15713.lOp_deriv_speed_add`,
  `Papers.arxiv_2503_15713.inner0_one_plus_two_kOp_deriv_speed`: speed-derivative identities.
* `Papers.arxiv_2503_15713.criticalDeterminant`,
  `Papers.arxiv_2503_15713.hasDerivAt_waveMomentum`,
  `Papers.arxiv_2503_15713.hasDerivAt_waveAction`,
  `Papers.arxiv_2503_15713.hasDerivAt_waveEnergy`: critical determinant and invariant derivatives.
* `Papers.arxiv_2503_15713.reducedChain2W`, `Papers.arxiv_2503_15713.reducedChain2V`,
  `Papers.arxiv_2503_15713.reducedChain3W`, `Papers.arxiv_2503_15713.reducedChain3V`:
  reduced Jordan chain elements.
* `Papers.arxiv_2503_15713.theorem_crit`: Theorem 1, characterizing
  when the generalized null space of `\eqref{spec-Bab-eq}` has algebraic multiplicity $\ge 6$.

## Source correspondence

* `main.tex` (`\label{sec-3}`, lines 390–622):
  * Definition 1, Assumption 2,
    `\eqref{der-speed}`, `\eqref{wave-momentum}`, `\eqref{wave-energy}`, `\eqref{det-eq}`,
    `\eqref{aug-energy-der}`, Theorem 1, and Remark 6.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology UnitAddTorus

namespace Papers.arxiv_2503_15713

private lemma toLower_toLower_crit {m₁ m₂ m₃ : ℕ} (h12 : m₁ ≤ m₂) (h23 : m₂ ≤ m₃) (u : Hper m₃) :
    PeriodicSobolev.toLower h12 (PeriodicSobolev.toLower h23 u) =
      PeriodicSobolev.toLower (h12.trans h23) u :=
  PeriodicSobolev.ext (by simp [PeriodicSobolev.val_toLower])

private lemma toLower_self_zero_crit (u : Hper 0) :
    PeriodicSobolev.toLower (Nat.zero_le 0) u = u :=
  PeriodicSobolev.ext (by simp)

private lemma inner0_constOne_kOp0_crit (w : Hper 1) :
    inner0 (constOne 0) (kOp 0 w) = 0 := by
  have h := inner0_constOne_kOp 0 w
  rwa [toLower_self_zero_crit] at h

private lemma inner0_kOp_symm_three_crit (u v : Hper 3) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 u))
      (PeriodicSobolev.toLower (Nat.zero_le 3) v) =
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 v))
      (PeriodicSobolev.toLower (Nat.zero_le 3) u) := by
  rw [toLower_kOp (Nat.zero_le 2) u, toLower_kOp (Nat.zero_le 2) v,
    ← toLower_toLower_crit (Nat.zero_le 1) (by omega : 1 ≤ 3) v,
    ← toLower_toLower_crit (Nat.zero_le 1) (by omega : 1 ≤ 3) u,
    ← inner0_kOp_symm, inner0_comm]

private lemma inner0_kOp_mulOp1_symm_crit (u v : Hper 3) :
    inner0 (kOp 0 (mulOp1 u (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)))
      (PeriodicSobolev.toLower (Nat.zero_le 3) u) =
    inner0 (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) u)
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 u)))
      (PeriodicSobolev.toLower (Nat.zero_le 3) v) := by
  rw [← toLower_toLower_crit (Nat.zero_le 1) (by omega : 1 ≤ 3) u,
    ← inner0_kOp_symm, toLower_mulOp1, toLower_toLower_crit, inner0_mulOp0_left,
    toLower_kOp (Nat.zero_le 2) u, inner0_comm]

private lemma toLower_derivOp2_eq_derivOp0_crit (u : Hper 3) :
    PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 u) =
      derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower]

private lemma toLower_hilbertOp3_eq_hilbertOp0_crit (u : Hper 3) :
    PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 u) =
      hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower]

private lemma inner0_derivOp_hilbertOp_crit (u v : Hper 3) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 u))
      (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) v)) =
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 u))
      (PeriodicSobolev.toLower (Nat.zero_le 3) v) := by
  rw [inner0_hilbertOp_skew, toLower_derivOp2_eq_derivOp0_crit u, ← inner0_neg_left,
    neg_hilbertOp_derivOp, ← toLower_kOp (Nat.zero_le 2) u]

private lemma inner0_derivOp_mAdj_hilbertOp_crit (u : Hper 3) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 u))
      (mAdjOp u (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 u))) =
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 u))
      (PeriodicSobolev.toLower (Nat.zero_le 3) u) := by
  have hlow_d : PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 u) =
      PeriodicSobolev.toLower (Nat.zero_le 1)
        (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 u)) :=
    (toLower_toLower_crit _ _ _).symm
  rw [hlow_d, ← inner0_mOp_left, toLower_toLower_crit, mOp_derivOp,
    toLower_hilbertOp3_eq_hilbertOp0_crit, inner0_derivOp_hilbertOp_crit]

/-! ### Smooth Stokes Wave Branch (Assumption 1) and Speed Derivatives -/

/-- Assumption 1 (`\label{ass-existence}`, lines 250–265 & 419–424): a differentiable branch
$c \mapsto \eta(c) \in H^3_{\mathrm{per}}(\mathbb{T})$ on an open interval $I \subseteq (1, \infty)$
of even, zero-mean, non-stagnant, non-flat solutions of Babenko's equation.
-/
structure StokesWaveBranch (I : Set ℝ) (η dη : ℝ → Hper 3) : Prop where
  isOpen : IsOpen I
  speed_gt_one : ∀ c ∈ I, 1 < c
  babenko : ∀ c ∈ I, IsBabenkoSolution c (η c)
  even : ∀ c ∈ I, IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) (η c))
  zeroMean : ∀ c ∈ I, ZeroMeanConstraint (η c)
  nonStagnation : ∀ c ∈ I, NonStagnation c (η c)
  deriv_ne_zero : ∀ c ∈ I, derivOp 2 (η c) ≠ 0
  hasDerivAt : ∀ c ∈ I, HasDerivAt η (dη c) c

private lemma sqHper1_add_crit (u v : Hper 3) :
    sqHper1 (u + v) =
      sqHper1 u + (2 : ℝ) • mulOp1 u (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v) +
        mulOp1 v (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v) := by
  apply PeriodicSobolev.toLower_injective (Nat.zero_le 1)
  simp only [sqHper1_def, map_add, map_smul, toLower_mulOp1, toLower_toLower_crit]
  have hc : mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) v)
        (PeriodicSobolev.toLower (Nat.zero_le 3) u) =
      mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) u)
        (PeriodicSobolev.toLower (Nat.zero_le 3) v) := by
    have hu3 : PeriodicSobolev.toLower (Nat.zero_le 3) u =
        PeriodicSobolev.toLower (Nat.zero_le 2) (PeriodicSobolev.toLower (Nat.le_succ 2) u) :=
      (toLower_toLower_crit (Nat.zero_le 2) (Nat.le_succ 2) u).symm
    have hv3 : PeriodicSobolev.toLower (Nat.zero_le 3) v =
        PeriodicSobolev.toLower (Nat.zero_le 2) (PeriodicSobolev.toLower (Nat.le_succ 2) v) :=
      (toLower_toLower_crit (Nat.zero_le 2) (Nat.le_succ 2) v).symm
    rw [hu3, hv3, mulOp0_comm_toLower]
  rw [mulOp0_add_left, mulOp0_add_left, hc]
  module

private lemma norm_hper1_sq_split_crit (u : Hper 1) :
    ‖u‖ ^ 2 = ‖PeriodicSobolev.toLower (Nat.zero_le 1) u‖ ^ 2 + ‖derivOp 0 u‖ ^ 2 := by
  rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum,
    PeriodicSobolev.norm_sq_eq_tsum, ← mul_add, ← Summable.tsum_add]
  · congr 1
    refine tsum_congr fun k ↦ ?_
    simp only [PeriodicSobolev.val_toLower, torusCosCoeff_derivOp, torusSinCoeff_derivOp,
      periodicFreqSq_two_pi, pow_one, pow_zero, one_mul]
    ring
  · exact ((memPeriodicSobolev_iff (2 * Real.pi) 0 _).1
      (PeriodicSobolev.toLower (Nat.zero_le 1) u).mem).congr fun k ↦ by simp [pow_zero]
  · exact ((memPeriodicSobolev_iff (2 * Real.pi) 0 _).1 (derivOp 0 u).mem).congr fun k ↦ by
      simp [pow_zero]

private lemma hasDerivAt_sqHper1_comp {η dη : ℝ → Hper 3} {c : ℝ}
    (hη : HasDerivAt η (dη c) c) :
    HasDerivAt (fun t ↦ kOp 0 (sqHper1 (η t)))
      ((2 : ℝ) • kOp 0 (mulOp1 (η c) (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)))) c := by
  let DF1 : Hper 3 →L[ℝ] Hper 0 :=
    ((2 : ℝ) • (kOp 0).comp (mulOp1 (η c))).comp
      (PeriodicSobolev.toLower (by omega : 1 ≤ 3))
  have hF : HasFDerivAt (fun u : Hper 3 ↦ kOp 0 (sqHper1 u)) DF1 (η c) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    let L₁ : Hper 3 →L[ℝ] Hper 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 3)
    let L₂ : Hper 3 →L[ℝ] Hper 2 := PeriodicSobolev.toLower (Nat.le_succ 2)
    let C : ℝ := ‖kOp 0‖ * (2 * agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖L₁‖)
    have hC0 : 0 ≤ C :=
      mul_nonneg (norm_nonneg _)
        (mul_nonneg
          (mul_nonneg (mul_nonneg zero_le_two agmonConstTwoPi_pos.le)
            (add_nonneg (norm_nonneg _) (norm_nonneg _)))
          (norm_nonneg _))
    let C' : ℝ := max C 1
    have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨ε / C', div_pos hε hC', fun v hv ↦ ?_⟩
    rw [mem_ball_zero_iff] at hv
    have hsub : kOp 0 (sqHper1 (η c + v)) - kOp 0 (sqHper1 (η c)) - DF1 v =
        kOp 0 (mulOp1 v (L₁ v)) := by
      rw [sqHper1_add_crit, map_add, map_add, map_smul]
      simp only [DF1, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply]
      abel
    rw [hsub]
    let w : Hper 1 := mulOp1 v (L₁ v)
    have hw_sq : ‖w‖ ^ 2 =
        ‖PeriodicSobolev.toLower (Nat.zero_le 1) w‖ ^ 2 + ‖derivOp 0 w‖ ^ 2 :=
      norm_hper1_sq_split_crit w
    have hl1_sq : ‖L₁ v‖ ^ 2 =
        ‖PeriodicSobolev.toLower (Nat.zero_le 1) (L₁ v)‖ ^ 2 + ‖derivOp 0 (L₁ v)‖ ^ 2 :=
      norm_hper1_sq_split_crit (L₁ v)
    have hm0 : ∀ f : Hper 2, ‖mulOp0 f‖ ≤ agmonConstTwoPi * ‖f‖ := fun f ↦
      LinearMap.mkContinuous_norm_le _ (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg f)) _
    have hL₁0 : ‖PeriodicSobolev.toLower (Nat.zero_le 1) (L₁ v)‖ ≤ ‖L₁ v‖ :=
      PeriodicSobolev.norm_toLower_le _ _
    have hL₁d : ‖derivOp 0 (L₁ v)‖ ≤ ‖L₁ v‖ := by
      have : ‖derivOp 0 (L₁ v)‖ ^ 2 ≤ ‖L₁ v‖ ^ 2 := by
        rw [hl1_sq]; linarith [sq_nonneg ‖PeriodicSobolev.toLower (Nat.zero_le 1) (L₁ v)‖]
      nlinarith [norm_nonneg (derivOp 0 (L₁ v)), norm_nonneg (L₁ v)]
    have hnonneg0 : 0 ≤ agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ :=
      mul_nonneg
        (mul_nonneg agmonConstTwoPi_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        (norm_nonneg _)
    have hA : ‖PeriodicSobolev.toLower (Nat.zero_le 1) w‖ ≤
        agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ * ‖L₁ v‖ := by
      have h1 : ‖PeriodicSobolev.toLower (Nat.zero_le 1) w‖ ≤
          ‖mulOp0 (L₂ v)‖ * ‖PeriodicSobolev.toLower (Nat.zero_le 1) (L₁ v)‖ := by
        dsimp only [w]
        rw [toLower_mulOp1]
        exact ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖mulOp0 (L₂ v)‖ ≤ agmonConstTwoPi * ‖L₂‖ * ‖v‖ :=
        (hm0 (L₂ v)).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (L₂.le_opNorm v) agmonConstTwoPi_pos.le)
      have h3 : agmonConstTwoPi * ‖L₂‖ * ‖v‖ ≤
          agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
            agmonConstTwoPi_pos.le)
          (norm_nonneg _)
      exact h1.trans (mul_le_mul (h2.trans h3) hL₁0 (norm_nonneg _) hnonneg0)
    have hB : ‖derivOp 0 w‖ ≤
        agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ * ‖L₁ v‖ := by
      have h1 : ‖derivOp 0 w‖ ≤
          ‖mulOp0 (derivOp 2 v)‖ * ‖PeriodicSobolev.toLower (Nat.zero_le 1) (L₁ v)‖ +
            ‖mulOp0 (L₂ v)‖ * ‖derivOp 0 (L₁ v)‖ := by
        dsimp only [w]
        rw [derivOp_mulOp1]
        exact (norm_add_le _ _).trans
          (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))
      have hd : ‖mulOp0 (derivOp 2 v)‖ ≤ agmonConstTwoPi * ‖derivOp 2‖ * ‖v‖ :=
        (hm0 (derivOp 2 v)).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((derivOp 2).le_opNorm v) agmonConstTwoPi_pos.le)
      have hl : ‖mulOp0 (L₂ v)‖ ≤ agmonConstTwoPi * ‖L₂‖ * ‖v‖ :=
        (hm0 (L₂ v)).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (L₂.le_opNorm v) agmonConstTwoPi_pos.le)
      calc
        ‖derivOp 0 w‖ ≤ ‖mulOp0 (derivOp 2 v)‖ * ‖L₁ v‖ + ‖mulOp0 (L₂ v)‖ * ‖L₁ v‖ :=
          h1.trans (add_le_add
            (mul_le_mul_of_nonneg_left hL₁0 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hL₁d (norm_nonneg _)))
        _ ≤ (agmonConstTwoPi * ‖derivOp 2‖ * ‖v‖) * ‖L₁ v‖ +
              (agmonConstTwoPi * ‖L₂‖ * ‖v‖) * ‖L₁ v‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
        _ = agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ * ‖L₁ v‖ := by ring
    have hw_le : ‖w‖ ≤ 2 * agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ * ‖L₁ v‖ := by
      have hA2 : ‖PeriodicSobolev.toLower (Nat.zero_le 1) w‖ ^ 2 ≤
          (agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ * ‖L₁ v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hA 2
      have hB2 : ‖derivOp 0 w‖ ^ 2 ≤
          (agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ * ‖L₁ v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hB 2
      have hsq : ‖w‖ ^ 2 ≤ (2 * agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ * ‖L₁ v‖) ^ 2 := by
        rw [hw_sq]; nlinarith [sq_nonneg (‖w‖)]
      nlinarith [norm_nonneg w, mul_nonneg (mul_nonneg zero_le_two hnonneg0) (norm_nonneg (L₁ v))]
    have hquad : ‖kOp 0 w‖ ≤ C * ‖v‖ ^ 2 := by
      have hnonneg1 : 0 ≤ 2 * agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ :=
        mul_nonneg
          (mul_nonneg (mul_nonneg zero_le_two agmonConstTwoPi_pos.le)
            (add_nonneg (norm_nonneg _) (norm_nonneg _)))
          (norm_nonneg _)
      calc
        ‖kOp 0 w‖ ≤ ‖kOp 0‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖kOp 0‖ * (2 * agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ * ‖L₁ v‖) :=
            mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)
        _ ≤ ‖kOp 0‖ * (2 * agmonConstTwoPi * (‖L₂‖ + ‖derivOp 2‖) * ‖v‖ * (‖L₁‖ * ‖v‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (L₁.le_opNorm v) hnonneg1)
              (norm_nonneg _)
        _ = C * ‖v‖ ^ 2 := by dsimp only [C]; ring
    have hCv : C' * ‖v‖ ≤ ε := (le_div_iff₀' hC').1 hv.le
    calc
      ‖kOp 0 w‖ ≤ C * ‖v‖ ^ 2 := hquad
      _ ≤ C' * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg _)
      _ = (C' * ‖v‖) * ‖v‖ := by ring
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hCv (norm_nonneg _)
  convert hF.comp_hasDerivAt c hη using 1
  · funext t; rfl
  · simp [DF1]

private lemma hasDerivAt_quadTerm_comp {η dη : ℝ → Hper 3} {c : ℝ}
    (hη : HasDerivAt η (dη c) c) :
    HasDerivAt (fun t ↦ mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (η t))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η t))))
      (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (dη c))
          (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c))) +
        mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (η c))
          (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (dη c)))) c := by
  let L₁ : Hper 3 →L[ℝ] Hper 2 := PeriodicSobolev.toLower (Nat.le_succ 2)
  let L₂ : Hper 3 →L[ℝ] Hper 0 := (PeriodicSobolev.toLower (Nat.zero_le 2)).comp (kOp 2)
  let B : ℝ := agmonConstTwoPi * (‖L₁ (η c)‖ * ‖L₂‖ + ‖L₁‖ * ‖L₂ (η c)‖)
  let DF : Hper 3 →L[ℝ] Hper 0 :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ mulOp0 (L₁ (η c)) (L₂ v) + mulOp0 (L₁ v) (L₂ (η c))
        map_add' := fun u v ↦ by rw [map_add, map_add, map_add, mulOp0_add_left]; abel
        map_smul' := fun r v ↦ by
          rw [map_smul, map_smul, map_smul, mulOp0_smul_left, smul_add]; rfl }
      B fun v ↦ by
      have hn1 : ‖mulOp0 (L₁ (η c)) (L₂ v)‖ ≤ agmonConstTwoPi * ‖L₁ (η c)‖ * (‖L₂‖ * ‖v‖) := by
        have h1 : ‖mulOp0 (L₁ (η c))‖ ≤ agmonConstTwoPi * ‖L₁ (η c)‖ :=
          LinearMap.mkContinuous_norm_le _ (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _)) _
        calc
          ‖mulOp0 (L₁ (η c)) (L₂ v)‖ ≤ ‖mulOp0 (L₁ (η c))‖ * ‖L₂ v‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ (agmonConstTwoPi * ‖L₁ (η c)‖) * (‖L₂‖ * ‖v‖) :=
            mul_le_mul h1 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _))
      have hn2 : ‖mulOp0 (L₁ v) (L₂ (η c))‖ ≤ agmonConstTwoPi * (‖L₁‖ * ‖v‖) * ‖L₂ (η c)‖ := by
        have h1a : ‖mulOp0 (L₁ v)‖ ≤ agmonConstTwoPi * ‖L₁ v‖ :=
          LinearMap.mkContinuous_norm_le _ (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _)) _
        have h1 : ‖mulOp0 (L₁ v)‖ ≤ agmonConstTwoPi * (‖L₁‖ * ‖v‖) :=
          h1a.trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L₁ v)
            agmonConstTwoPi_pos.le)
        calc
          ‖mulOp0 (L₁ v) (L₂ (η c))‖ ≤ ‖mulOp0 (L₁ v)‖ * ‖L₂ (η c)‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ (agmonConstTwoPi * (‖L₁‖ * ‖v‖)) * ‖L₂ (η c)‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      calc
        ‖mulOp0 (L₁ (η c)) (L₂ v) + mulOp0 (L₁ v) (L₂ (η c))‖
            ≤ ‖mulOp0 (L₁ (η c)) (L₂ v)‖ + ‖mulOp0 (L₁ v) (L₂ (η c))‖ := norm_add_le _ _
        _ ≤ agmonConstTwoPi * ‖L₁ (η c)‖ * (‖L₂‖ * ‖v‖) +
              agmonConstTwoPi * (‖L₁‖ * ‖v‖) * ‖L₂ (η c)‖ := add_le_add hn1 hn2
        _ = B * ‖v‖ := by dsimp only [B]; ring
  have hF : HasFDerivAt (fun u : Hper 3 ↦ mulOp0 (L₁ u) (L₂ u)) DF (η c) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    let C : ℝ := agmonConstTwoPi * ‖L₁‖ * ‖L₂‖
    have hC0 : 0 ≤ C :=
      mul_nonneg (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _)) (norm_nonneg _)
    let C' : ℝ := max C 1
    have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨ε / C', div_pos hε hC', fun v hv ↦ ?_⟩
    rw [mem_ball_zero_iff] at hv
    have hsub : mulOp0 (L₁ (η c + v)) (L₂ (η c + v)) - mulOp0 (L₁ (η c)) (L₂ (η c)) - DF v =
        mulOp0 (L₁ v) (L₂ v) := by
      have hdf : DF v = mulOp0 (L₁ (η c)) (L₂ v) + mulOp0 (L₁ v) (L₂ (η c)) := rfl
      rw [hdf, map_add, map_add, mulOp0_add_left, map_add, map_add]
      abel
    rw [hsub]
    have hn1 : ‖mulOp0 (L₁ v)‖ ≤ agmonConstTwoPi * ‖L₁ v‖ :=
      LinearMap.mkContinuous_norm_le _ (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg _)) _
    have hn2 : ‖L₁ v‖ ≤ ‖L₁‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    have hn3 : ‖L₂ v‖ ≤ ‖L₂‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    have hquad : ‖mulOp0 (L₁ v) (L₂ v)‖ ≤ C * ‖v‖ ^ 2 := by
      calc
        ‖mulOp0 (L₁ v) (L₂ v)‖ ≤ ‖mulOp0 (L₁ v)‖ * ‖L₂ v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (agmonConstTwoPi * (‖L₁‖ * ‖v‖)) * (‖L₂‖ * ‖v‖) :=
            mul_le_mul (hn1.trans (mul_le_mul_of_nonneg_left hn2 agmonConstTwoPi_pos.le))
              hn3 (norm_nonneg _) (mul_nonneg agmonConstTwoPi_pos.le
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ = C * ‖v‖ ^ 2 := by dsimp only [C]; ring
    have hCv : C' * ‖v‖ ≤ ε := (le_div_iff₀' hC').1 hv.le
    calc
      ‖mulOp0 (L₁ v) (L₂ v)‖ ≤ C * ‖v‖ ^ 2 := hquad
      _ ≤ C' * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg _)
      _ = (C' * ‖v‖) * ‖v‖ := by ring
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hCv (norm_nonneg _)
  have hcomp : HasDerivAt (fun t ↦ mulOp0 (L₁ (η t)) (L₂ (η t))) (DF (dη c)) c :=
    hF.comp_hasDerivAt c hη
  convert hcomp using 1
  · funext t; rfl
  · change _ = mulOp0 (L₁ (η c)) (L₂ (dη c)) + mulOp0 (L₁ (dη c)) (L₂ (η c))
    dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply]
    rw [add_comm]

/-- Differentiating Babenko's traveling-wave equation with respect to $c$
gives $\mathcal{L}\partial_c\eta + 2c K\eta = 0$ (`\label{der-speed}`, line 422). -/
theorem lOp_deriv_speed_add {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I) :
    lOp c (η c) (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)) +
      (2 * c) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c)) = 0 := by
  let L₂ : Hper 3 →L[ℝ] Hper 0 := (PeriodicSobolev.toLower (Nat.zero_le 2)).comp (kOp 2)
  let L₃ : Hper 3 →L[ℝ] Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3)
  have hη : HasDerivAt η (dη c) c := hbr.hasDerivAt c hc
  have ht1 : HasDerivAt (fun t ↦ (t ^ 2) • L₂ (η t))
      ((2 * c) • L₂ (η c) + (c ^ 2) • L₂ (dη c)) c := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * c) c := by
      simpa using hasDerivAt_pow 2 c
    convert hp.smul (L₂.hasFDerivAt.comp_hasDerivAt c hη) using 1
    · funext t; rfl
    · simp only [Function.comp_apply]; module
  have ht2 : HasDerivAt (fun t ↦ L₃ (η t)) (L₃ (dη c)) c := L₃.hasFDerivAt.comp_hasDerivAt c hη
  have ht3 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) • kOp 0 (sqHper1 (η t)))
      ((1 / 2 : ℝ) • ((2 : ℝ) • kOp 0
        (mulOp1 (η c) (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c))))) c :=
    (hasDerivAt_sqHper1_comp hη).const_smul (1 / 2 : ℝ)
  have ht4 := hasDerivAt_quadTerm_comp hη
  have hres : HasDerivAt (fun t ↦ babenkoResidual t (η t))
      (((2 * c) • L₂ (η c) + (c ^ 2) • L₂ (dη c)) - L₃ (dη c) -
        (1 / 2 : ℝ) • ((2 : ℝ) • kOp 0
          (mulOp1 (η c) (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)))) -
        (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (dη c))
            (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c))) +
          mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (η c))
            (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (dη c))))) c :=
    ((ht1.sub ht2).sub ht3).sub ht4
  have hev : (fun t ↦ babenkoResidual t (η t)) =ᶠ[nhds c] fun _ ↦ (0 : Hper 0) :=
    Filter.eventuallyEq_of_mem (hbr.isOpen.mem_nhds hc) fun t ht ↦ hbr.babenko t ht
  have hzero := (hres.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const c (0 : Hper 0))
  set d1 : Hper 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)
  have hlow3 : PeriodicSobolev.toLower (Nat.zero_le 3) (dη c) =
      PeriodicSobolev.toLower (Nat.zero_le 1) d1 :=
    (toLower_toLower_crit (Nat.zero_le 1) (by omega : 1 ≤ 3) (dη c)).symm
  have hk2 : PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (dη c)) = kOp 0 d1 :=
    toLower_kOp (Nat.zero_le 2) (dη c)
  have hmul : mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (dη c))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c))) =
      mulOp0 (kOp 2 (η c)) (PeriodicSobolev.toLower (Nat.zero_le 1) d1) := by
    rw [mulOp0_comm_toLower, toLower_toLower_crit,
      ← toLower_toLower_crit (Nat.zero_le 1) (by omega : 1 ≤ 3)]
  rw [lOp_apply, mulOp0_add_left, mulOp0_constOne_left]
  have hsmul : (1 / 2 : ℝ) • ((2 : ℝ) • kOp 0 (mulOp1 (η c) d1)) =
      kOp 0 (mulOp1 (η c) d1) := by
    rw [smul_smul]; norm_num
  dsimp only [L₂, L₃, ContinuousLinearMap.comp_apply] at hzero
  rw [hsmul, hlow3, hk2, hmul] at hzero
  rw [← hzero]
  module

private lemma hasDerivAt_inner0 {f g : ℝ → Hper 0} {f' g' : Hper 0} {c : ℝ}
    (hf : HasDerivAt f f' c) (hg : HasDerivAt g g' c) :
    HasDerivAt (fun t ↦ inner0 (f t) (g t)) (inner0 f' (g c) + inner0 (f c) g') c := by
  have h := (HasDerivAt.inner (𝕜 := ℝ) hf hg).const_mul (2 * Real.pi)⁻¹
  simpa [inner0_def, mul_add, add_comm] using h

/-- Differentiating the zero-mean constraint `\eqref{zero-mean}` with respect to $c$ yields
$\langle 1 + 2K\eta, \partial_c\eta \rangle = 0$ (line 499). -/
theorem inner0_one_plus_two_kOp_deriv_speed {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I) :
    inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c)))
      (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c)) = 0 := by
  let L₂ : Hper 3 →L[ℝ] Hper 0 := (PeriodicSobolev.toLower (Nat.zero_le 2)).comp (kOp 2)
  let L₃ : Hper 3 →L[ℝ] Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3)
  have hη : HasDerivAt η (dη c) c := hbr.hasDerivAt c hc
  have h1 : HasDerivAt (fun t ↦ inner0 (constOne 0) (L₃ (η t)))
      (inner0 (constOne 0) (L₃ (dη c))) c := by
    have h1' := hasDerivAt_inner0 (hasDerivAt_const c (constOne 0))
      (L₃.hasFDerivAt.comp_hasDerivAt c hη)
    convert h1' using 1
    · funext t; rfl
    · simp only [Function.comp_apply, inner0_def, inner_zero_left, mul_zero, zero_add]
  have h2 : HasDerivAt (fun t ↦ inner0 (L₂ (η t)) (L₃ (η t)))
      (inner0 (L₂ (dη c)) (L₃ (η c)) + inner0 (L₂ (η c)) (L₃ (dη c))) c :=
    hasDerivAt_inner0 (L₂.hasFDerivAt.comp_hasDerivAt c hη) (L₃.hasFDerivAt.comp_hasDerivAt c hη)
  have hev : (fun t ↦ massFunctional (η t)) =ᶠ[nhds c] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (hbr.isOpen.mem_nhds hc) fun t ht ↦ hbr.zeroMean t ht
  have hm : (fun t ↦ inner0 (constOne 0) (L₃ (η t)) + inner0 (L₂ (η t)) (L₃ (η t))) =
      fun t ↦ massFunctional (η t) := by
    funext t
    simp only [massFunctional_def, L₂, L₃, ContinuousLinearMap.comp_apply]
    rw [inner0_add_right, inner0_comm (constOne 0),
      inner0_comm (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η t)))
        (PeriodicSobolev.toLower (Nat.zero_le 3) (η t))]
  have hzero := ((h1.add h2).congr_of_eventuallyEq
    (hev.symm.trans (Filter.EventuallyEq.of_eq hm.symm))).unique (hasDerivAt_const c (0 : ℝ))
  have hsym : inner0 (L₂ (dη c)) (L₃ (η c)) = inner0 (L₂ (η c)) (L₃ (dη c)) :=
    inner0_kOp_symm_three_crit (dη c) (η c)
  rw [inner0_add_left, inner0_smul_left]
  dsimp only [L₂, L₃, ContinuousLinearMap.comp_apply] at hzero hsym
  linarith

/-! ### Critical Determinant $\mathcal{D}(c)$ and Derivatives of Wave Invariants -/

/-- Critical determinant $\mathcal{D}(c) := \langle K\eta, \eta \rangle + 2c \langle K\eta,
\partial_c\eta \rangle$ (`\label{det-eq}`, line 516). -/
def criticalDeterminant (c : ℝ) (η dη : Hper 3) : ℝ :=
  inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 3) η) +
    2 * c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 3) dη)

/-- Definitional unfolding of `criticalDeterminant`. -/
theorem criticalDeterminant_def (c : ℝ) (η dη : Hper 3) :
    criticalDeterminant c η dη =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 3) η) +
        2 * c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
          (PeriodicSobolev.toLower (Nat.zero_le 3) dη) := by
  unfold criticalDeterminant
  rfl

/-- Derivative of wave momentum: $\mathcal{P}'(c) = \mathcal{D}(c)$ (`\label{det-eq}`, line 517). -/
theorem hasDerivAt_waveMomentum {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I) :
    HasDerivAt (fun t ↦ waveMomentum t (η t)) (criticalDeterminant c (η c) (dη c)) c := by
  let L₂ : Hper 3 →L[ℝ] Hper 0 := (PeriodicSobolev.toLower (Nat.zero_le 2)).comp (kOp 2)
  let L₃ : Hper 3 →L[ℝ] Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3)
  have hη : HasDerivAt η (dη c) c := hbr.hasDerivAt c hc
  have hq : HasDerivAt (fun t ↦ inner0 (L₂ (η t)) (L₃ (η t)))
      (inner0 (L₂ (dη c)) (L₃ (η c)) + inner0 (L₂ (η c)) (L₃ (dη c))) c :=
    hasDerivAt_inner0 (L₂.hasFDerivAt.comp_hasDerivAt c hη) (L₃.hasFDerivAt.comp_hasDerivAt c hη)
  have hrew : (fun t ↦ waveMomentum t (η t)) =
      fun t ↦ t * inner0 (L₂ (η t)) (L₃ (η t)) := by
    funext t; rw [waveMomentum_def]; rfl
  rw [hrew]
  convert (hasDerivAt_id c).mul hq using 1
  · funext t; rfl
  · have hsym : inner0 (L₂ (dη c)) (L₃ (η c)) = inner0 (L₂ (η c)) (L₃ (dη c)) :=
      inner0_kOp_symm_three_crit (dη c) (η c)
    simp only [L₂, L₃, ContinuousLinearMap.comp_apply, id_eq] at hsym ⊢
    rw [criticalDeterminant, hsym]
    ring

/-- Derivative of wave action: $\mathcal{E}'(c) = \mathcal{P}(c)$ (`\label{aug-energy-der}`,
line 568). -/
theorem hasDerivAt_waveAction {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I) :
    HasDerivAt (fun t ↦ waveAction t (η t)) (waveMomentum c (η c)) c := by
  let L₂ : Hper 3 →L[ℝ] Hper 0 := (PeriodicSobolev.toLower (Nat.zero_le 2)).comp (kOp 2)
  let L₃ : Hper 3 →L[ℝ] Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3)
  have hη : HasDerivAt η (dη c) c := hbr.hasDerivAt c hc
  have hq : HasDerivAt (fun t ↦ inner0 (L₂ (η t)) (L₃ (η t)))
      (2 * inner0 (L₂ (η c)) (L₃ (dη c))) c := by
    have hq' := hasDerivAt_inner0
      (L₂.hasFDerivAt.comp_hasDerivAt c hη) (L₃.hasFDerivAt.comp_hasDerivAt c hη)
    dsimp only [Function.comp] at hq'
    have hsym := inner0_kOp_symm_three_crit (dη c) (η c)
    convert hq' using 1
    dsimp only [L₂, L₃, ContinuousLinearMap.comp_apply] at hsym ⊢
    linarith
  have ht1 : HasDerivAt (fun t ↦ (t ^ 2) * inner0 (L₂ (η t)) (L₃ (η t)))
      ((2 * c) * inner0 (L₂ (η c)) (L₃ (η c)) +
        (c ^ 2) * (2 * inner0 (L₂ (η c)) (L₃ (dη c)))) c := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * c) c := by
      simpa using hasDerivAt_pow 2 c
    convert hp.mul hq using 1
  have ht2 : HasDerivAt (fun t ↦ inner0 (L₃ (η t)) (L₃ (η t)))
      (2 * inner0 (L₃ (η c)) (L₃ (dη c))) c := by
    have ht2' := hasDerivAt_inner0
      (L₃.hasFDerivAt.comp_hasDerivAt c hη) (L₃.hasFDerivAt.comp_hasDerivAt c hη)
    dsimp only [Function.comp] at ht2'
    convert ht2' using 1
    rw [inner0_comm (L₃ (dη c)) (L₃ (η c))]
    ring
  have ht3 : HasDerivAt (fun t ↦ inner0 (kOp 0 (sqHper1 (η t))) (L₃ (η t)))
      (inner0 ((2 : ℝ) • kOp 0
          (mulOp1 (η c) (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)))) (L₃ (η c)) +
        inner0 (kOp 0 (sqHper1 (η c))) (L₃ (dη c))) c :=
    hasDerivAt_inner0 (hasDerivAt_sqHper1_comp hη) (L₃.hasFDerivAt.comp_hasDerivAt c hη)
  have hact : HasDerivAt (fun t ↦ waveAction t (η t))
      ((1 / 2 : ℝ) * (((2 * c) * inner0 (L₂ (η c)) (L₃ (η c)) +
          (c ^ 2) * (2 * inner0 (L₂ (η c)) (L₃ (dη c)))) -
          2 * inner0 (L₃ (η c)) (L₃ (dη c))) -
        (1 / 2 : ℝ) * (inner0 ((2 : ℝ) • kOp 0
            (mulOp1 (η c) (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)))) (L₃ (η c)) +
          inner0 (kOp 0 (sqHper1 (η c))) (L₃ (dη c)))) c := by
    have hrew : (fun t ↦ waveAction t (η t)) = fun t ↦
        (1 / 2 : ℝ) * ((t ^ 2) * inner0 (L₂ (η t)) (L₃ (η t)) -
          inner0 (L₃ (η t)) (L₃ (η t))) -
        (1 / 2 : ℝ) * inner0 (kOp 0 (sqHper1 (η t))) (L₃ (η t)) := by
      funext t
      simp only [waveAction_def, actionFunctional_def, inner0_sub_left, inner0_smul_left]
      rfl
    rw [hrew]
    exact ((ht1.sub ht2).const_mul (1 / 2 : ℝ)).sub (ht3.const_mul (1 / 2 : ℝ))
  have hres0 := inner0_babenkoResidual_eq_zero_of_isBabenkoSolution (hbr.babenko c hc) (L₃ (dη c))
  rw [babenkoResidual_def] at hres0
  simp only [inner0_sub_left, inner0_smul_left] at hres0
  have hsym_quad := inner0_kOp_mulOp1_symm_crit (η c) (dη c)
  rw [inner0_smul_left] at hact
  convert hact using 1
  dsimp only [L₂, L₃, ContinuousLinearMap.comp_apply] at hsym_quad hres0 ⊢
  rw [waveMomentum_def, hsym_quad]
  linarith

/-- Derivative of wave energy: $\mathcal{H}'(c) = c \mathcal{P}'(c)$ (line 575). -/
theorem hasDerivAt_waveEnergy {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I) :
    HasDerivAt (fun t ↦ waveEnergy t (η t)) (c * criticalDeterminant c (η c) (dη c)) c := by
  have hrew : (fun t ↦ waveEnergy t (η t)) =
      fun t ↦ t * waveMomentum t (η t) - waveAction t (η t) := by
    funext t; rw [waveAction_eq]; ring
  rw [hrew]
  convert ((hasDerivAt_id c).mul (hasDerivAt_waveMomentum hbr hc)).sub
    (hasDerivAt_waveAction hbr hc) using 1
  · funext t; rfl
  · simp only [id_eq]; ring

/-! ### Jordan Chains, Stability Threshold, and Theorem 1 -/

/-- Zero-eigenvalue kernel condition $A\vec{x}_0 = 0$ for $(v_0, w_0) \in H^1_{\mathrm{per}} \times
H^1_{\mathrm{per}}$. -/
def KernelElement (c : ℝ) (η : Hper 3) (v₀ w₀ : Hper 1) : Prop :=
  kOp 0 w₀ = 0 ∧ lOp c η v₀ = 0

/-- One step of the Jordan chain $A\vec{x}_{\mathrm{next}} = B\vec{x}_{\mathrm{prev}}$ for
`\eqref{spec-Bab-eq}` (lines 377–379). -/
def JordanStep (c : ℝ) (η : Hper 3) (vPrev wPrev vNext wNext : Hper 1) : Prop :=
  kOp 0 wNext = mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vPrev) ∧
    lOp c η vNext =
      -(2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vPrev) +
        mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wPrev)

/-- Stability threshold criterion (Definition 1): under Assumption 2,
the generalized null space of `\eqref{spec-Bab-eq}` has algebraic multiplicity exceeding $4$
(at least $6$) iff a nonzero kernel element $(v_0, w_0)$ extends to a length-3 Jordan chain
$(v_0, w_0) \mapsto (v_1, w_1) \mapsto (v_2, w_2) \mapsto (v_3, w_3)$. -/
def HasJordanChain3 (c : ℝ) (η : Hper 3) : Prop :=
  ∃ v₀ w₀ v₁ w₁ v₂ w₂ v₃ w₃ : Hper 1,
    (v₀ ≠ 0 ∨ w₀ ≠ 0) ∧
    KernelElement c η v₀ w₀ ∧
    JordanStep c η v₀ w₀ v₁ w₁ ∧
    JordanStep c η v₁ w₁ v₂ w₂ ∧
    JordanStep c η v₂ w₂ v₃ w₃

/-- Unfolding lemma for `KernelElement`. -/
@[simp]
theorem kernelElement_iff (c : ℝ) (η : Hper 3) (v₀ w₀ : Hper 1) :
    KernelElement c η v₀ w₀ ↔ kOp 0 w₀ = 0 ∧ lOp c η v₀ = 0 := Iff.rfl

/-- Unfolding lemma for `JordanStep`. -/
@[simp]
theorem jordanStep_iff (c : ℝ) (η : Hper 3) (vPrev wPrev vNext wNext : Hper 1) :
    JordanStep c η vPrev wPrev vNext wNext ↔
      kOp 0 wNext = mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vPrev) ∧
        lOp c η vNext =
          -(2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vPrev) +
            mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wPrev) :=
  Iff.rfl

/-- Unfolding lemma for `HasJordanChain3`. -/
theorem hasJordanChain3_iff (c : ℝ) (η : Hper 3) :
    HasJordanChain3 c η ↔
      ∃ v₀ w₀ v₁ w₁ v₂ w₂ v₃ w₃ : Hper 1,
        (v₀ ≠ 0 ∨ w₀ ≠ 0) ∧
        KernelElement c η v₀ w₀ ∧
        JordanStep c η v₀ w₀ v₁ w₁ ∧
        JordanStep c η v₁ w₁ v₂ w₂ ∧
        JordanStep c η v₂ w₂ v₃ w₃ :=
  Iff.rfl

private lemma eq_smul_constOne_of_kOp_eq_zero {w : Hper 1} (hw : kOp 0 w = 0) :
    ∃ a : ℝ, w = a • constOne 1 := by
  let a : ℝ := inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 1) w)
  refine ⟨a, ?_⟩
  have hzm : inner0 (constOne 0)
      (PeriodicSobolev.toLower (Nat.zero_le 1) (w - a • constOne 1)) = 0 := by
    rw [map_sub, map_smul, toLower_constOne, inner0_sub_right, inner0_smul_right,
      inner0_constOne_self, mul_one, sub_self]
  have hk : kOp 0 (w - a • constOne 1) = 0 := by
    rw [map_sub, map_smul, kOp_constOne, smul_zero, sub_zero, hw]
  have heq := eq_kInv0_of_kOp_eq hk hzm
  rw [map_zero] at heq
  exact sub_eq_zero.1 heq

private lemma isEvenPeriodic_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {u : Hper m₂}
    (hu : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le m₂) u)) :
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le m₁) (PeriodicSobolev.toLower h u)) := by
  rw [toLower_toLower_crit]; exact hu

private lemma isOddPeriodic_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {u : Hper m₂}
    (hu : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le m₂) u)) :
    IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le m₁) (PeriodicSobolev.toLower h u)) := by
  rw [toLower_toLower_crit]; exact hu

private lemma isEvenPeriodic_kInv0 {f : Hper 0} (hf : IsEvenPeriodic f) :
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (kInv0 0 f)) := fun k ↦ by
  simp only [PeriodicSobolev.val_toLower, torusSinCoeff_kInv0, hf k, mul_zero, ite_self]

private lemma isOddPeriodic_kInv0 {f : Hper 0} (hf : IsOddPeriodic f) :
    IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (kInv0 0 f)) := fun k ↦ by
  simp only [PeriodicSobolev.val_toLower, torusCosCoeff_kInv0, hf k, mul_zero, ite_self]

private lemma isEvenPeriodic_lInv0 {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η)
    (heven : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    {g : Hper 0} (hg : IsEvenPeriodic g) :
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (lInv0 hη hns hd hker g)) := by
  let v := lInv0 hη hns hd hker g
  have hodd_dη : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) :=
    heven.derivOp
  have horth_g : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) g = 0 := by
    rw [inner0_comm]
    exact inner0_eq_zero_of_even_odd hg hodd_dη
  have hlv : lOp c η v = g := lOp_lInv0 hη hns hd hker horth_g
  let vEven : Hper 1 := PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ torusCosCoeff v.val k) (fun _ ↦ 0)
    (fun k ↦ torusCosCoeff_neg v.val k) (fun _ ↦ by simp)
    (by
      have hts := PeriodicSobolev.hasSum_norm_sq v
      have hpi : (2 * Real.pi) ^ (1 : ℕ) ≠ 0 := by positivity
      have hsum1 : Summable fun k : Fin 1 → ℤ ↦
          (1 + periodicFreqSq (2 * Real.pi) k) ^ 1 *
            (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2) :=
        (hts.summable.mul_left ((2 * Real.pi) ^ (1 : ℕ))⁻¹).congr fun k ↦ by
          field_simp [hpi]
      refine hsum1.of_nonneg_of_le
        (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos (2 * Real.pi) 1 k).le
          (by positivity))
        (fun k ↦ mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (torusSinCoeff v.val k)])
          (one_add_periodicFreqSq_pow_pos (2 * Real.pi) 1 k).le))
  have hvEven_even : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) vEven) := fun k ↦ by
    simp only [PeriodicSobolev.val_toLower]
    exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k
  let vOdd : Hper 1 := v - vEven
  have hvOdd_odd : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) vOdd) := fun k ↦ by
    simp only [PeriodicSobolev.val_toLower, vOdd, PeriodicSobolev.val_sub,
      torusCosCoeff_sub_periodic Real.two_pi_pos]
    rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, sub_self]
  have hl_odd : IsOddPeriodic (lOp c η vOdd) := IsEvenPeriodic.lOp_odd c heven hvOdd_odd
  have hl_even : IsEvenPeriodic (lOp c η vEven) := IsEvenPeriodic.lOp_even c heven hvEven_even
  have hsum : lOp c η vOdd = g - lOp c η vEven := by
    have : vOdd = v - vEven := rfl
    rw [this, map_sub, hlv]
  have hl_odd_even : IsEvenPeriodic (lOp c η vOdd) := fun k ↦ by
    rw [hsum, PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic Real.two_pi_pos,
      hg k, hl_even k, sub_zero]
  have hlvOdd_zero : lOp c η vOdd = 0 :=
    inner0_self_eq_zero.1 (inner0_eq_zero_of_even_odd hl_odd_even hl_odd)
  obtain ⟨a, ha⟩ := (isSimpleTranslationalKernel_iff c η).1 hker vOdd hlvOdd_zero
  have horth_v : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) v) = 0 :=
    inner0_derivOp_lInv0 hη hns hd hker g
  have horth_vEven : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) vEven) = 0 := by
    rw [inner0_comm]
    exact inner0_eq_zero_of_even_odd hvEven_even hodd_dη
  have horth_vOdd : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) vOdd) = 0 := by
    change inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) (v - vEven)) = 0
    rw [map_sub, inner0_sub_right, horth_v, horth_vEven, sub_zero]
  have hlow_d : PeriodicSobolev.toLower (Nat.zero_le 1)
      (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)) =
      PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) := toLower_toLower_crit _ _ _
  rw [ha, map_smul, hlow_d, inner0_smul_right] at horth_vOdd
  have hd0 : PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) ≠ 0 := fun h ↦
    hd (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
  have hinner_d : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) ≠ 0 := by
    rw [inner0_def, real_inner_self_eq_norm_sq]
    exact mul_ne_zero (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hd0)).ne'
  have ha0 : a = 0 := (mul_eq_zero.1 horth_vOdd).resolve_right hinner_d
  have hvOdd_zero : vOdd = 0 := by rw [ha, ha0, zero_smul]
  have hv_eq : v = vEven := sub_eq_zero.1 hvOdd_zero
  change IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v)
  rw [hv_eq]
  exact hvEven_even

private lemma lOp_lInv0_proj {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) (g : Hper 0) :
    let dη0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
    lOp c η (lInv0 hη hns hd hker g) = g - (inner0 dη0 g / inner0 dη0 dη0) • dη0 := by
  intro dη0
  have hd0 : dη0 ≠ 0 := fun h ↦
    hd (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
  have hinner_d : inner0 dη0 dη0 ≠ 0 := by
    rw [inner0_def, real_inner_self_eq_norm_sq]
    exact mul_ne_zero (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hd0)).ne'
  let a : ℝ := inner0 dη0 g / inner0 dη0 dη0
  have hg_orth : inner0 dη0 (g - a • dη0) = 0 := by
    rw [inner0_sub_right, inner0_smul_right]
    dsimp only [a]
    rw [div_mul_cancel₀ _ hinner_d, sub_self]
  let u := lInv0 hη hns hd hker (g - a • dη0)
  have hu_eq : lOp c η u = g - a • dη0 := lOp_lInv0 hη hns hd hker hg_orth
  have hu_orth : inner0 dη0 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u) = 0 :=
    inner0_derivOp_lInv0 hη hns hd hker (g - a • dη0)
  have hu_inv : lInv0 hη hns hd hker (lOp c η u) = u := lInv0_lOp hη hns hd hker hu_orth
  rw [hu_eq, map_sub, map_smul] at hu_inv
  have hlin : lOp c η (lInv0 hη hns hd hker g - a • lInv0 hη hns hd hker dη0) = g - a • dη0 := by
    rw [hu_inv]; exact hu_eq
  rw [map_sub, map_smul] at hlin
  rw [lInv0_derivOp, map_zero, smul_zero, sub_zero] at hlin
  exact hlin

private lemma isOddPeriodic_lInv0 {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η)
    (heven : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    {g : Hper 0} (hg : IsOddPeriodic g) :
    IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (lInv0 hη hns hd hker g)) := by
  let v := lInv0 hη hns hd hker g
  let dη0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
  have hodd_dη : IsOddPeriodic dη0 := heven.derivOp
  let g' := g - (inner0 dη0 g / inner0 dη0 dη0) • dη0
  have hg'_odd : IsOddPeriodic g' := fun k ↦ by
    dsimp only [g', dη0]
    rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic Real.two_pi_pos,
      PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
      hg k, hodd_dη k, mul_zero, sub_zero]
  have hlv : lOp c η v = g' := lOp_lInv0_proj hη hns hd hker g
  let vOdd : Hper 1 := PeriodicSobolev.ofRealFourierCoeffs
    (fun _ ↦ 0) (fun k ↦ torusSinCoeff v.val k)
    (fun _ ↦ by simp) (fun k ↦ torusSinCoeff_neg v.val k)
    (by
      have hts := PeriodicSobolev.hasSum_norm_sq v
      have hpi : (2 * Real.pi) ^ (1 : ℕ) ≠ 0 := by positivity
      have hsum1 : Summable fun k : Fin 1 → ℤ ↦
          (1 + periodicFreqSq (2 * Real.pi) k) ^ 1 *
            (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2) :=
        (hts.summable.mul_left ((2 * Real.pi) ^ (1 : ℕ))⁻¹).congr fun k ↦ by
          field_simp [hpi]
      refine hsum1.of_nonneg_of_le
        (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos (2 * Real.pi) 1 k).le
          (by positivity))
        (fun k ↦ mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (torusCosCoeff v.val k)])
          (one_add_periodicFreqSq_pow_pos (2 * Real.pi) 1 k).le))
  have hvOdd_odd : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) vOdd) := fun k ↦ by
    simp only [PeriodicSobolev.val_toLower]
    exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k
  let vEven : Hper 1 := v - vOdd
  have hvEven_even : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) vEven) := fun k ↦ by
    simp only [PeriodicSobolev.val_toLower, vEven, PeriodicSobolev.val_sub,
      torusSinCoeff_sub_periodic Real.two_pi_pos]
    rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, sub_self]
  have hl_even : IsEvenPeriodic (lOp c η vEven) := IsEvenPeriodic.lOp_even c heven hvEven_even
  have hl_odd : IsOddPeriodic (lOp c η vOdd) := IsEvenPeriodic.lOp_odd c heven hvOdd_odd
  have hsum : lOp c η vEven = g' - lOp c η vOdd := by
    have : vEven = v - vOdd := rfl
    rw [this, map_sub, hlv]
  have hl_even_odd : IsOddPeriodic (lOp c η vEven) := fun k ↦ by
    rw [hsum, PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic Real.two_pi_pos,
      hg'_odd k, hl_odd k, sub_zero]
  have hlvEven_zero : lOp c η vEven = 0 :=
    inner0_self_eq_zero.1 (inner0_eq_zero_of_even_odd hl_even hl_even_odd)
  obtain ⟨a, ha⟩ := (isSimpleTranslationalKernel_iff c η).1 hker vEven hlvEven_zero
  have ha_odd : IsOddPeriodic
      (PeriodicSobolev.toLower (Nat.zero_le 1)
        (a • PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η))) := fun k ↦ by
    simp only [PeriodicSobolev.val_toLower, PeriodicSobolev.val_smul,
      torusCosCoeff_smul_periodic Real.two_pi_pos]
    have h0 := heven.derivOp k
    simp only [PeriodicSobolev.val_toLower] at h0
    rw [h0, mul_zero]
  rw [← ha] at ha_odd
  have hvEven_zero : vEven = 0 :=
    PeriodicSobolev.toLower_injective (Nat.zero_le 1)
      ((inner0_self_eq_zero.1 (inner0_eq_zero_of_even_odd hvEven_even ha_odd)).trans
        (map_zero _).symm)
  have hv_eq : v = vOdd := sub_eq_zero.1 hvEven_zero
  change IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v)
  rw [hv_eq]
  exact hvOdd_odd

/-- Under `StokesWaveBranch`, the speed derivative $\partial_c\eta$ is even periodic (line 460).
-/
theorem isEvenPeriodic_deriv_speed {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I) :
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c)) := by
  intro k
  let hlin : Hper 3 →L[ℝ] ℝ := (innerSL ℝ (sinMode 0 k)).comp
    (PeriodicSobolev.toLower (Nat.zero_le 3))
  have hd : HasDerivAt (fun t ↦ torusSinCoeff (PeriodicSobolev.toLower (Nat.zero_le 3) (η t)).val k)
      (torusSinCoeff (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c)).val k) c := by
    have h1 := (hlin.hasFDerivAt.comp_hasDerivAt c (hbr.hasDerivAt c hc)).neg
    have heq : ∀ u : Hper 3,
        -hlin u = (2 * Real.pi) * torusSinCoeff (PeriodicSobolev.toLower (Nat.zero_le 3) u).val k :=
      fun u ↦ by
        dsimp only [hlin, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        have h0 := inner0_sinMode_left k (PeriodicSobolev.toLower (Nat.zero_le 3) u)
        rw [inner0_def] at h0
        have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
        have hmul : inner ℝ (sinMode 0 k) (PeriodicSobolev.toLower (Nat.zero_le 3) u) =
            (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
              inner ℝ (sinMode 0 k) (PeriodicSobolev.toLower (Nat.zero_le 3) u)) := by
          field_simp [hpi]
        rw [hmul, h0]
        ring
    have h2 : HasDerivAt
        (fun t ↦ (2 * Real.pi) *
          torusSinCoeff (PeriodicSobolev.toLower (Nat.zero_le 3) (η t)).val k)
        ((2 * Real.pi) *
          torusSinCoeff (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c)).val k) c := by
      convert h1 using 1
      · funext t; exact (heq (η t)).symm
      · exact (heq (dη c)).symm
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    convert h2.const_mul (2 * Real.pi)⁻¹ using 1
    · funext t; field_simp [hpi]
    · field_simp [hpi]
  have hev :
      (fun t ↦ torusSinCoeff (PeriodicSobolev.toLower (Nat.zero_le 3) (η t)).val k) =ᶠ[nhds c]
        fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (hbr.isOpen.mem_nhds hc) fun t ht ↦ hbr.even t ht k
  exact (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const c (0 : ℝ))

/-- Reduced second Jordan chain element $\tilde{w}_2$ solving
$K\tilde{w}_2 = -\mathcal{M}\partial_c\eta$ with $\langle 1, \tilde{w}_2 \rangle = 0$. -/
def reducedChain2W (η dη : Hper 3) : Hper 1 :=
  kInv0 0 (mOp η (-(PeriodicSobolev.toLower (Nat.zero_le 3) dη)))

/-- Reduced second Jordan chain element $\tilde{v}_2$ solving
$\mathcal{L}\tilde{v}_2 = 2c\mathcal{H}\partial_c\eta + \mathcal{M}^*\mathcal{H}\eta -
\frac{\mathcal{P}'(c)}{\|\eta'\|^2}\eta'$ with $\langle \eta', \tilde{v}_2 \rangle = 0$. -/
def reducedChain2V {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η)
    (dη : Hper 3) : Hper 1 :=
  let dη0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
  let rhs := (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) dη) +
    mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 η)) -
    (criticalDeterminant c η dη / inner0 dη0 dη0) • dη0
  lInv0 hη hns hd hker rhs

/-- Reduced third Jordan chain element $\tilde{w}_3$ solving $K\tilde{w}_3 = \mathcal{M}\tilde{v}_2$
with $\langle 1, \tilde{w}_3 \rangle = 0$. -/
def reducedChain3W {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η)
    (dη : Hper 3) : Hper 1 :=
  kInv0 0 (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
    (reducedChain2V hη hns hd hker dη)))

/-- Reduced third Jordan chain element $\tilde{v}_3$ solving
$\mathcal{L}\tilde{v}_3 = -2c\mathcal{H}\tilde{v}_2 + \mathcal{M}^*\tilde{w}_2$ with
$\langle \eta', \tilde{v}_3 \rangle = 0$. -/
def reducedChain3V {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η)
    (dη : Hper 3) : Hper 1 :=
  let v2 := reducedChain2V hη hns hd hker dη
  let w2 := reducedChain2W η dη
  lInv0 hη hns hd hker
    (-(2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v2) +
      mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) w2))

/-- Definitional unfolding of `reducedChain2W`. -/
theorem reducedChain2W_def (η dη : Hper 3) :
    reducedChain2W η dη = kInv0 0 (mOp η (-(PeriodicSobolev.toLower (Nat.zero_le 3) dη))) := by
  unfold reducedChain2W
  rfl

/-- Definitional unfolding of `reducedChain2V`. -/
theorem reducedChain2V_def {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) (dη : Hper 3) :
    reducedChain2V hη hns hd hker dη =
      let dη0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
      lInv0 hη hns hd hker
        ((2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) dη) +
          mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 η)) -
          (criticalDeterminant c η dη / inner0 dη0 dη0) • dη0) := by
  unfold reducedChain2V
  rfl

/-- Definitional unfolding of `reducedChain3W`. -/
theorem reducedChain3W_def {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) (dη : Hper 3) :
    reducedChain3W hη hns hd hker dη =
      kInv0 0 (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1)
        (reducedChain2V hη hns hd hker dη))) := by
  unfold reducedChain3W
  rfl

/-- Definitional unfolding of `reducedChain3V`. -/
theorem reducedChain3V_def {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) (dη : Hper 3) :
    reducedChain3V hη hns hd hker dη =
      lInv0 hη hns hd hker
        (-(2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1)
          (reducedChain2V hη hns hd hker dη)) +
          mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) (reducedChain2W η dη))) := by
  unfold reducedChain3V
  rfl

/-- Properties of `(reducedChain2V, reducedChain2W)` (`\label{gen-Bab-eq-2-red}`, line 548):
equations, orthogonality, and parity (`w̃₂` even, `ṽ₂` odd). -/
theorem reducedChain2_spec {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I)
    (hker : IsSimpleTranslationalKernel c (η c)) :
    let w2 := reducedChain2W (η c) (dη c)
    let v2 := reducedChain2V (hbr.babenko c hc) (hbr.nonStagnation c hc)
      (hbr.deriv_ne_zero c hc) hker (dη c)
    let dη0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))
    kOp 0 w2 = mOp (η c) (-(PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) ∧
    lOp c (η c) v2 =
      (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c)) +
        mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c))) -
        (criticalDeterminant c (η c) (dη c) / inner0 dη0 dη0) • dη0 ∧
    inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 1) w2) = 0 ∧
    inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 1) v2) = 0 ∧
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) w2) ∧
    IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v2) := by
  intro w2 v2 dη0
  have hev_η := hbr.even c hc
  have hev_dη := isEvenPeriodic_deriv_speed hbr hc
  have hzm_w : inner0 (constOne 0)
      (PeriodicSobolev.toLower (Nat.zero_le 0)
        (mOp (η c) (-(PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))))) = 0 := by
    rw [toLower_self_zero_crit, inner0_comm (constOne 0), inner0_mOp_left, mAdjOp_constOne,
      inner0_comm, inner0_neg_right, inner0_one_plus_two_kOp_deriv_speed hbr hc, neg_zero]
  have hkw : kOp 0 w2 = mOp (η c) (-(PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) :=
    kOp_kInv0_of_zeroMean hzm_w
  have horth_w : inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 1) w2) = 0 :=
    inner0_constOne_kInv0 0 _
  have hw2_even : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) w2) := by
    refine isEvenPeriodic_kInv0 (hev_η.mOp_even fun k ↦ ?_)
    rw [PeriodicSobolev.val_neg, torusSinCoeff_neg_periodic Real.two_pi_pos,
      hev_dη k, neg_zero]
  let rhs := (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c)) +
    mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c))) -
    (criticalDeterminant c (η c) (dη c) / inner0 dη0 dη0) • dη0
  have hd0 : dη0 ≠ 0 := fun h ↦
    hbr.deriv_ne_zero c hc
      (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
  have hinner_d : inner0 dη0 dη0 ≠ 0 := by
    rw [inner0_def, real_inner_self_eq_norm_sq]
    exact mul_ne_zero (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hd0)).ne'
  have ht1 : inner0 dη0 (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c)))
        (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c)) :=
    inner0_derivOp_hilbertOp_crit (η c) (dη c)
  have ht2 : inner0 dη0
      (mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c)))) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c)))
        (PeriodicSobolev.toLower (Nat.zero_le 3) (η c)) :=
    inner0_derivOp_mAdj_hilbertOp_crit (η c)
  have horth_rhs : inner0 dη0 rhs = 0 := by
    dsimp only [rhs]
    rw [inner0_sub_right, inner0_add_right, inner0_smul_right, inner0_smul_right,
      ht1, ht2, div_mul_cancel₀ _ hinner_d, criticalDeterminant]
    ring
  have hlv : lOp c (η c) v2 = rhs := lOp_lInv0 _ _ _ _ horth_rhs
  have horth_v : inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 1) v2) = 0 :=
    inner0_derivOp_lInv0 _ _ _ _ rhs
  have hv2_odd : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v2) := by
    refine isOddPeriodic_lInv0 (hbr.babenko c hc) (hbr.nonStagnation c hc)
      (hbr.deriv_ne_zero c hc) hker hev_η ?_
    have h1 : IsOddPeriodic
        ((2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) :=
      fun k ↦ by
        rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
          torusCosCoeff_hilbertOp, hev_dη k, mul_zero, mul_zero]
    have h2 : IsOddPeriodic
        (mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c)))) :=
      hev_η.mAdjOp_odd hev_η.hilbertOp
    have h3 : IsOddPeriodic ((criticalDeterminant c (η c) (dη c) / inner0 dη0 dη0) • dη0) :=
      fun k ↦ by
        rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
          hev_η.derivOp k, mul_zero]
    intro k
    rw [PeriodicSobolev.val_sub, PeriodicSobolev.val_add,
      torusCosCoeff_sub_periodic Real.two_pi_pos, torusCosCoeff_add_periodic Real.two_pi_pos,
      h1 k, h2 k, h3 k, add_zero, sub_zero]
  exact ⟨hkw, hlv, horth_w, horth_v, hw2_even, hv2_odd⟩

/-- Third-order Fredholm inner product
$\langle \eta', -2c\mathcal{H}\tilde{v}_2 + \mathcal{M}^*\tilde{w}_2 \rangle$
for step 3 of the Jordan chain (`\label{gen-Bab-eq-3}`, line 548). -/
def thirdStepFredholmObstruction {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η)
    (dη : Hper 3) : ℝ :=
  let v2 := reducedChain2V hη hns hd hker dη
  let w2 := reducedChain2W η dη
  inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
    (-(2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v2) +
      mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) w2))

/-- Under Assumptions 1 and 2, $\tilde{v}_2$ is odd and $\tilde{w}_2$ is even, so the step-3
Fredholm inner product vanishes identically (`main.tex:548`). -/
theorem thirdStepFredholmObstruction_eq_zero {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I)
    (hker : IsSimpleTranslationalKernel c (η c)) :
    thirdStepFredholmObstruction (hbr.babenko c hc) (hbr.nonStagnation c hc)
        (hbr.deriv_ne_zero c hc) hker (dη c) = 0 := by
  obtain ⟨_, _, _, _, hw2_even, hv2_odd⟩ := reducedChain2_spec hbr hc hker
  have hdη_odd := (hbr.even c hc).derivOp
  have h1_even : IsEvenPeriodic
      (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1)
        (reducedChain2V (hbr.babenko c hc) (hbr.nonStagnation c hc)
          (hbr.deriv_ne_zero c hc) hker (dη c)))) := by
    rw [← toLower_hilbertOp (Nat.zero_le 1)]
    exact hv2_odd.hilbertOp
  unfold thirdStepFredholmObstruction
  dsimp only
  rw [inner0_add_right, inner0_smul_right, inner0_comm _ (hilbertOp 0 _),
    inner0_comm _ (mAdjOp _ _), inner0_eq_zero_of_even_odd h1_even hdη_odd,
    inner0_eq_zero_of_even_odd ((hbr.even c hc).mAdjOp_even hw2_even) hdη_odd]
  ring

/-- Properties of `(reducedChain3V, reducedChain3W)` (`\label{gen-Bab-eq-3-red}`, lines
551–564): equations, orthogonality, and parity (`w̃₃` odd,
`ṽ₃` even). -/
theorem reducedChain3_spec {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I)
    (hker : IsSimpleTranslationalKernel c (η c)) :
    let v2 := reducedChain2V (hbr.babenko c hc) (hbr.nonStagnation c hc)
      (hbr.deriv_ne_zero c hc) hker (dη c)
    let w2 := reducedChain2W (η c) (dη c)
    let w3 := reducedChain3W (hbr.babenko c hc) (hbr.nonStagnation c hc)
      (hbr.deriv_ne_zero c hc) hker (dη c)
    let v3 := reducedChain3V (hbr.babenko c hc) (hbr.nonStagnation c hc)
      (hbr.deriv_ne_zero c hc) hker (dη c)
    let dη0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))
    kOp 0 w3 = mOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) v2) ∧
    lOp c (η c) v3 =
      -(2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v2) +
        mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) w2) ∧
    inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 1) w3) = 0 ∧
    inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 1) v3) = 0 ∧
    IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) w3) ∧
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v3) := by
  intro v2 w2 w3 v3 dη0
  have hev_η := hbr.even c hc
  obtain ⟨_, _, _, _, hw2_even, hv2_odd⟩ := reducedChain2_spec hbr hc hker
  have hm_v2_odd : IsOddPeriodic (mOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) v2)) :=
    hev_η.mOp_odd hv2_odd
  have hzm3 : inner0 (constOne 0)
      (PeriodicSobolev.toLower (Nat.zero_le 0)
        (mOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) v2))) = 0 := by
    rw [toLower_self_zero_crit]
    exact inner0_eq_zero_of_even_odd isEvenPeriodic_constOne hm_v2_odd
  have hkw3 : kOp 0 w3 = mOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) v2) :=
    kOp_kInv0_of_zeroMean hzm3
  have hobs := thirdStepFredholmObstruction_eq_zero hbr hc hker
  have hlv3 : lOp c (η c) v3 =
      -(2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v2) +
        mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) w2) :=
    lOp_lInv0 _ _ _ _ hobs
  have horth_w3 : inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 1) w3) = 0 :=
    inner0_constOne_kInv0 0 _
  have horth_v3 : inner0 dη0 (PeriodicSobolev.toLower (Nat.zero_le 1) v3) = 0 :=
    inner0_derivOp_lInv0 _ _ _ _ _
  have hw3_odd : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) w3) :=
    isOddPeriodic_kInv0 hm_v2_odd
  have hv3_even : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v3) := by
    refine isEvenPeriodic_lInv0 (hbr.babenko c hc) (hbr.nonStagnation c hc)
      (hbr.deriv_ne_zero c hc) hker hev_η ?_
    have h1_even : IsEvenPeriodic
        (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v2)) := by
      rw [← toLower_hilbertOp (Nat.zero_le 1)]
      exact hv2_odd.hilbertOp
    have h1 : IsEvenPeriodic
        (-(2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v2)) := fun k ↦ by
      rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos, h1_even k,
        mul_zero]
    have h2 : IsEvenPeriodic (mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) w2)) :=
      hev_η.mAdjOp_even hw2_even
    intro k
    rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos, h1 k, h2 k, add_zero]
  exact ⟨hkw3, hlv3, horth_w3, horth_v3, hw3_odd, hv3_even⟩

private lemma kOp_toLower_hilbertOp3 (η : Hper 3) :
    kOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 η)) =
      PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [PeriodicSobolev.val_toLower, torusCosCoeff_kOp, torusCosCoeff_hilbertOp,
      torusCosCoeff_derivOp]
    have hsq : intSgn (k 0) * intSgn (k 0) = if k 0 = 0 then 0 else 1 := intSgn_sq (k 0)
    by_cases hk0 : k 0 = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte] at hsq
      calc
        |(k 0 : ℝ)| * (-intSgn (k 0) * torusSinCoeff η.val k)
            = -(intSgn (k 0) * (k 0 : ℝ)) * (intSgn (k 0) * torusSinCoeff η.val k) := by
              rw [← intSgn_mul_cast]; ring
        _ = -(intSgn (k 0) * intSgn (k 0) * (k 0 : ℝ)) * torusSinCoeff η.val k := by ring
        _ = -↑(k 0) * torusSinCoeff η.val k := by rw [hsq]; ring
  · simp only [PeriodicSobolev.val_toLower, torusSinCoeff_kOp, torusSinCoeff_hilbertOp,
      torusSinCoeff_derivOp]
    have hsq : intSgn (k 0) * intSgn (k 0) = if k 0 = 0 then 0 else 1 := intSgn_sq (k 0)
    by_cases hk0 : k 0 = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte] at hsq
      calc
        |(k 0 : ℝ)| * (intSgn (k 0) * torusCosCoeff η.val k)
            = intSgn (k 0) * (k 0 : ℝ) * (intSgn (k 0) * torusCosCoeff η.val k) := by
              rw [← intSgn_mul_cast]
        _ = intSgn (k 0) * intSgn (k 0) * (k 0 : ℝ) * torusCosCoeff η.val k := by ring
        _ = ↑(k 0) * torusCosCoeff η.val k := by rw [hsq]; ring

/-- Sharp stability-threshold characterization (Definition 1 `\label{def-bifurcation}`):
under Assumptions 1 and 2, a nonzero kernel element $(v_0, w_0)$ extends to a length-2 Jordan
chain $(v_0, w_0) \mapsto (v_1, w_1) \mapsto (v_2, w_2)$ (algebraic multiplicity $\ge 5 > 4$)
if and only if $\mathcal{P}'(c) = \mathcal{D}(c) = 0$ (equivalently $\mathcal{H}'(c) = 0$). -/
theorem theorem_crit_threshold {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I)
    (hker : IsSimpleTranslationalKernel c (η c)) :
    (∃ v₀ w₀ v₁ w₁ v₂ w₂ : Hper 1,
      (v₀ ≠ 0 ∨ w₀ ≠ 0) ∧
      KernelElement c (η c) v₀ w₀ ∧
      JordanStep c (η c) v₀ w₀ v₁ w₁ ∧
      JordanStep c (η c) v₁ w₁ v₂ w₂) ↔
      criticalDeterminant c (η c) (dη c) = 0 := by
  let dη1 : Hper 1 := PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c))
  let dη0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))
  have hd1 : dη1 ≠ 0 := fun h ↦
    hbr.deriv_ne_zero c hc
      (PeriodicSobolev.toLower_injective (Nat.le_succ 1) (h.trans (map_zero _).symm))
  have hd0 : dη0 ≠ 0 := fun h ↦
    hbr.deriv_ne_zero c hc
      (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
  have hlow_d : PeriodicSobolev.toLower (Nat.zero_le 1) dη1 = dη0 :=
    toLower_toLower_crit _ _ _
  constructor
  · rintro ⟨v₀, w₀, v₁, w₁, v₂, w₂, hne, ⟨hkw0, hlv0⟩, ⟨hkw1, hlv1⟩, ⟨hkw2, hlv2⟩⟩
    obtain ⟨a₁, rfl⟩ := (isSimpleTranslationalKernel_iff c (η c)).1 hker v₀ hlv0
    obtain ⟨a₂, rfl⟩ := eq_smul_constOne_of_kOp_eq_zero hkw0
    let v₁Part : Hper 1 :=
      (-a₁) • PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c) - a₂ • constOne 1
    have hlv₁Part : lOp c (η c) v₁Part =
        -(2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) (a₁ • dη1)) +
          mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) (a₂ • constOne 1)) := by
      dsimp only [v₁Part]
      rw [map_sub, map_smul, map_smul, lOp_constOne, map_smul, map_smul, map_smul,
        toLower_constOne, hlow_d, map_smul, mAdjOp_constOne]
      have hd_eq : dη0 = derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (η c)) := by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
          simp [dη0, PeriodicSobolev.val_toLower]
      have hk_eq : PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c)) =
          kOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (η c)) :=
        toLower_kOp (Nat.zero_le 2) (η c)
      have hspeed : lOp c (η c) (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)) =
          -((2 * c) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c))) :=
        eq_neg_of_add_eq_zero_left (lOp_deriv_speed_add hbr hc)
      have hhd : hilbertOp 0 (derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (η c))) =
          -(kOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (η c))) :=
        neg_eq_iff_eq_neg.1
          (neg_hilbertOp_derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (η c)))
      rw [hspeed, hd_eq, hhd, hk_eq]
      module
    have hdiff_v : lOp c (η c) (v₁ - v₁Part) = 0 := by rw [map_sub, hlv1, hlv₁Part, sub_self]
    obtain ⟨b₁, hb₁⟩ := (isSimpleTranslationalKernel_iff c (η c)).1 hker (v₁ - v₁Part) hdiff_v
    have hv₁_eq : v₁ = v₁Part + b₁ • dη1 := (eq_add_of_sub_eq hb₁).trans (add_comm _ _)
    let w₁Part : Hper 1 := a₁ • PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c))
    have hkw₁Part : kOp 0 w₁Part =
        mOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) (a₁ • dη1)) := by
      dsimp only [w₁Part]
      rw [map_smul, map_smul, map_smul, hlow_d, mOp_derivOp, kOp_toLower_hilbertOp3 (η c)]
    have hdiff_w : kOp 0 (w₁ - w₁Part) = 0 := by rw [map_sub, hkw1, hkw₁Part, sub_self]
    obtain ⟨b₂, hb₂⟩ := eq_smul_constOne_of_kOp_eq_zero hdiff_w
    have hw₁_eq : w₁ = w₁Part + b₂ • constOne 1 := (eq_add_of_sub_eq hb₂).trans (add_comm _ _)
    have ha₂ : a₂ = 0 := by
      have h0 := congrArg (inner0 (constOne 0)) hkw2
      rw [inner0_constOne_kOp0_crit, hv₁_eq] at h0
      dsimp only [v₁Part] at h0
      rw [map_add, map_sub, map_smul, map_smul, map_smul, map_add, map_sub, map_smul, map_smul,
        map_smul, toLower_constOne, hlow_d, mOp_constOne, mOp_derivOp,
        inner0_add_right, inner0_sub_right, inner0_smul_right, inner0_smul_right,
        inner0_smul_right, toLower_toLower_crit] at h0
      have hc1 : inner0 (constOne 0)
          (mOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) = 0 := by
        rw [inner0_comm (constOne 0), inner0_mOp_left, mAdjOp_constOne, inner0_comm]
        exact inner0_one_plus_two_kOp_deriv_speed hbr hc
      have hc2 : inner0 (constOne 0)
          (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c))) = 1 := by
        rw [inner0_add_right, inner0_constOne_self, toLower_kOp (Nat.zero_le 2) (η c),
          inner0_constOne_kOp0_crit, add_zero]
      have hc3 : inner0 (constOne 0) dη0 = 0 :=
        inner0_eq_zero_of_even_odd isEvenPeriodic_constOne (hbr.even c hc).derivOp
      rw [hc1, hc2, hc3] at h0
      linarith
    have ha₁ : a₁ ≠ 0 := by
      intro ha₁0
      rcases hne with h1 | h2
      · exact h1 (by simp [ha₁0])
      · exact h2 (by simp [ha₂])
    have h0 := congrArg (inner0 dη0) hlv2
    have horth_l : inner0 dη0 (lOp c (η c) v₂) = 0 := by
      rw [← hlow_d, ← inner0_lOp_symm, lOp_derivOp c (η c) (hbr.babenko c hc),
        inner0_def, inner_zero_left, mul_zero]
    rw [horth_l, hv₁_eq, hw₁_eq] at h0
    dsimp only [v₁Part, w₁Part] at h0
    rw [ha₂] at h0
    simp only [zero_smul, sub_zero, map_add, map_smul, toLower_constOne, hlow_d,
      mAdjOp_constOne, toLower_toLower_crit] at h0
    rw [inner0_add_right, inner0_add_right, inner0_smul_right, inner0_add_right, inner0_smul_right,
      inner0_smul_right, inner0_smul_right, inner0_smul_right] at h0
    have ht_dη : inner0 dη0 (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) =
        inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c)))
          (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c)) :=
      inner0_derivOp_hilbertOp_crit (η c) (dη c)
    have ht_H : inner0 dη0
        (mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c)))) =
        inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c)))
          (PeriodicSobolev.toLower (Nat.zero_le 3) (η c)) :=
      inner0_derivOp_mAdj_hilbertOp_crit (η c)
    have ht_orth1 : inner0 dη0 (hilbertOp 0 dη0) = 0 := by
      have h := inner0_hilbertOp_skew dη0 dη0
      rw [inner0_comm] at h ⊢
      linarith
    have ht_orth2 : inner0 dη0
        (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c))) = 0 := by
      rw [← hlow_d, ← mAdjOp_constOne, ← inner0_mOp_left, toLower_toLower_crit, mOp_derivOp,
        inner0_comm]
      exact inner0_eq_zero_of_even_odd isEvenPeriodic_constOne (hbr.even c hc).derivOp
    rw [ht_dη, ht_H, ht_orth1, ht_orth2] at h0
    have hdet : a₁ * criticalDeterminant c (η c) (dη c) = 0 := by
      rw [criticalDeterminant]; linarith
    exact (mul_eq_zero.1 hdet).resolve_left ha₁
  · intro hdet
    obtain ⟨hkw2, hlv2, _, _, _, _⟩ := reducedChain2_spec hbr hc hker
    refine ⟨dη1, 0,
      -(PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)),
      PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c)),
      reducedChain2V (hbr.babenko c hc) (hbr.nonStagnation c hc)
        (hbr.deriv_ne_zero c hc) hker (dη c),
      reducedChain2W (η c) (dη c),
      Or.inl hd1,
      ⟨map_zero _, lOp_derivOp c (η c) (hbr.babenko c hc)⟩,
      ⟨?_, ?_⟩,
      ⟨?_, ?_⟩⟩
    · rw [kOp_toLower_hilbertOp3 (η c), hlow_d, mOp_derivOp]
    · rw [map_neg, map_zero, map_zero (mAdjOp (η c)), add_zero]
      have hspeed : lOp c (η c) (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)) =
          -((2 * c) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c))) :=
        eq_neg_of_add_eq_zero_left (lOp_deriv_speed_add hbr hc)
      rw [hspeed, neg_neg, hlow_d]
      dsimp only [dη0]
      rw [toLower_derivOp2_eq_derivOp0_crit (η c),
        toLower_kOp (Nat.zero_le 2) (η c), ← neg_hilbertOp_derivOp]
      module
    · rw [hkw2]
      conv_rhs => rw [map_neg, map_neg, toLower_toLower_crit]
      exact map_neg (mOp (η c)) _
    · rw [hlv2, hdet, zero_div, zero_smul, sub_zero, map_neg, map_neg, toLower_toLower_crit,
        toLower_toLower_crit]
      simp [smul_neg, neg_smul]

/-- Theorem 1 (`\label{theorem-crit}`, line 439) and Remark 6 (`main.tex:613–621`): under
Assumptions 1 and 2, the generalized null space of `\eqref{spec-Bab-eq}` admits a length-3 Jordan
chain (`HasJordanChain3 c (η c)`, algebraic multiplicity $\ge 6$ with $4 \oplus 2$ block structure)
if and only if $\mathcal{P}'(c) = 0$ (equivalently $\mathcal{H}'(c) = 0$). -/
theorem theorem_crit {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I)
    (hker : IsSimpleTranslationalKernel c (η c)) :
    HasJordanChain3 c (η c) ↔ criticalDeterminant c (η c) (dη c) = 0 := by
  let dη1 : Hper 1 := PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c))
  let dη0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))
  have hd1 : dη1 ≠ 0 := fun h ↦
    hbr.deriv_ne_zero c hc
      (PeriodicSobolev.toLower_injective (Nat.le_succ 1) (h.trans (map_zero _).symm))
  have hlow_d : PeriodicSobolev.toLower (Nat.zero_le 1) dη1 = dη0 :=
    toLower_toLower_crit _ _ _
  constructor
  · rintro ⟨v₀, w₀, v₁, w₁, v₂, w₂, _, _, hne, hk0, hs1, hs2, _⟩
    exact (theorem_crit_threshold hbr hc hker).1 ⟨v₀, w₀, v₁, w₁, v₂, w₂, hne, hk0, hs1, hs2⟩
  · intro hdet
    obtain ⟨hkw2, hlv2, _, _, _, hv2_odd⟩ := reducedChain2_spec hbr hc hker
    have hobs := thirdStepFredholmObstruction_eq_zero hbr hc hker
    set v2 := reducedChain2V (hbr.babenko c hc) (hbr.nonStagnation c hc)
      (hbr.deriv_ne_zero c hc) hker (dη c)
    set w2 := reducedChain2W (η c) (dη c)
    have hzm3 : inner0 (constOne 0)
        (PeriodicSobolev.toLower (Nat.zero_le 0)
          (mOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 1) v2))) = 0 := by
      rw [toLower_self_zero_crit]
      exact inner0_eq_zero_of_even_odd isEvenPeriodic_constOne ((hbr.even c hc).mOp_odd hv2_odd)
    refine ⟨dη1, 0,
      -(PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)),
      PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c)),
      v2, w2,
      reducedChain3V (hbr.babenko c hc) (hbr.nonStagnation c hc)
        (hbr.deriv_ne_zero c hc) hker (dη c),
      reducedChain3W (hbr.babenko c hc) (hbr.nonStagnation c hc)
        (hbr.deriv_ne_zero c hc) hker (dη c),
      Or.inl hd1,
      ⟨map_zero _, lOp_derivOp c (η c) (hbr.babenko c hc)⟩,
      ⟨?_, ?_⟩,
      ⟨?_, ?_⟩,
      ⟨kOp_kInv0_of_zeroMean hzm3, lOp_lInv0 _ _ _ _ hobs⟩⟩
    · rw [kOp_toLower_hilbertOp3 (η c), hlow_d, mOp_derivOp]
    · rw [map_neg, map_zero, map_zero (mAdjOp (η c)), add_zero]
      have hspeed : lOp c (η c) (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)) =
          -((2 * c) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c))) :=
        eq_neg_of_add_eq_zero_left (lOp_deriv_speed_add hbr hc)
      rw [hspeed, neg_neg, hlow_d]
      dsimp only [dη0]
      rw [toLower_derivOp2_eq_derivOp0_crit (η c),
        toLower_kOp (Nat.zero_le 2) (η c), ← neg_hilbertOp_derivOp]
      module
    · rw [hkw2]
      conv_rhs => rw [map_neg, map_neg, toLower_toLower_crit]
      exact map_neg (mOp (η c)) _
    · rw [hlv2, hdet, zero_div, zero_smul, sub_zero, map_neg, map_neg, toLower_toLower_crit,
        toLower_toLower_crit]
      simp [smul_neg, neg_smul]

/-- Remark 6 (`main.tex:602–622`): the canonical 4-vector symmetry Jordan basis
$(v_0, 0) = (\eta', 0)$, $(v_1, w_1) = (-\partial_c\eta, \mathcal{H}\eta)$,
$(y_0, z_0) = (0, 1)$, and $(y_1, z_1) = (-1, 0)$ is always linearly independent in
$H^1_{\mathrm{per}}(\mathbb{T}) \times H^1_{\mathrm{per}}(\mathbb{T})$ under Assumptions 1 and 2. -/
theorem symmetry_jordan_four_indep {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I) :
    ∀ a₀ a₁ b₀ b₁ : ℝ,
      a₀ • PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c)) +
        a₁ • (-(PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c))) +
        b₁ • (-constOne 1) = 0 →
      a₁ • PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c)) +
        b₀ • constOne 1 = 0 →
      a₀ = 0 ∧ a₁ = 0 ∧ b₀ = 0 ∧ b₁ = 0 := by
  intro a₀ a₁ b₀ b₁ hv hw
  have hev_η := hbr.even c hc
  have hodd_H : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c))) :=
    hev_η.hilbertOp
  have hb₀ : b₀ = 0 := by
    have h0 := congrArg (fun w : Hper 1 ↦
      inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 1) w)) hw
    rw [map_add, map_smul, map_smul, toLower_constOne, inner0_add_right, inner0_smul_right,
      inner0_smul_right, inner0_constOne_self, mul_one, map_zero] at h0
    have horth : inner0 (constOne 0)
        (PeriodicSobolev.toLower (Nat.zero_le 1)
          (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (hilbertOp 3 (η c)))) = 0 := by
      rw [toLower_toLower_crit]
      exact inner0_eq_zero_of_even_odd isEvenPeriodic_constOne hodd_H
    erw [horth] at h0
    rw [inner0_def, inner_zero_right, mul_zero] at h0
    linarith
  have ha₁ : a₁ = 0 := by
    rw [hb₀, zero_smul, add_zero] at hw
    have h0 := congrArg (kOp 0) hw
    rw [map_smul, map_zero, kOp_toLower_hilbertOp3 (η c)] at h0
    have hd0 : PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c)) ≠ 0 := fun h ↦
      hbr.deriv_ne_zero c hc
        (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
    exact (smul_eq_zero.1 h0).resolve_right hd0
  rw [ha₁, zero_smul, add_zero] at hv
  have ha₀ : a₀ = 0 := by
    have h0 := congrArg (fun v : Hper 1 ↦
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c)))
        (PeriodicSobolev.toLower (Nat.zero_le 1) v)) hv
    rw [map_add, map_smul, map_smul, map_neg, toLower_constOne, toLower_toLower_crit,
      inner0_add_right, inner0_smul_right, inner0_smul_right, map_zero] at h0
    have horth1 : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c)))
        (-constOne 0) = 0 := by
      rw [inner0_neg_right, neg_eq_zero, inner0_comm]
      exact inner0_eq_zero_of_even_odd isEvenPeriodic_constOne hev_η.derivOp
    have hd0 : PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c)) ≠ 0 := fun h ↦
      hbr.deriv_ne_zero c hc
        (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
    rw [horth1, mul_zero, add_zero] at h0
    simp only [inner0_def, inner_zero_right, mul_zero, real_inner_self_eq_norm_sq] at h0
    exact (mul_eq_zero.1 h0).resolve_right
      (mul_ne_zero (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hd0)).ne')
  rw [ha₀, zero_smul, zero_add] at hv
  have hb₁ : b₁ = 0 := by
    have h0 := congrArg (fun v : Hper 1 ↦
      inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le 1) v)) hv
    rw [map_smul, map_neg, toLower_constOne, inner0_smul_right, inner0_neg_right,
      inner0_constOne_self, map_zero, inner0_def, inner_zero_right, mul_zero] at h0
    linarith
  exact ⟨ha₀, ha₁, hb₀, hb₁⟩

end Papers.arxiv_2503_15713

