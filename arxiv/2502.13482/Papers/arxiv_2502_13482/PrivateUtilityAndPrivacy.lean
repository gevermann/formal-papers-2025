/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sarit Khirirat, Peter
   Richtárik, "Smoothed Normalization for Efficient Distributed Private Optimization",
   arXiv:2502.13482 (v1), https://arxiv.org/abs/2502.13482. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13482.PrivateConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Differential Privacy and Utility Guarantees for `DP-α-NormEC` (Corollary 2)

Formalizes Corollary 2 (`\label{corr:dp_n_norm21}`, `main.tex:489-496`, Appendix H
`main.tex:915-930`) of `arXiv:2502.13482v1`, Section 5, proving both:
1. $(\varepsilon, \delta)$-seed differential privacy of the $(K + 1)$-round adaptive noisy message
   transcript and post-processed output iterate of `DP-α-NormEC` (`normEcIter`), and
2. the non-asymptotic utility bound
   $\mathcal{O}\bigl(\Delta (d \log(1/\delta) / (n\varepsilon^2))^{1/4}\bigr) + 2 R +
   \mathcal{O}(1 / (K + 1))$ under $\beta = \beta_0 / (K + 1)$ and
   $\sigma_{\mathrm{coord}} = \mathcal{O}(\sqrt{(K + 1)\log(1/\delta)}/\varepsilon)$,
   together with a counterexample refuting strict $\beta_0 < \Delta (n\varepsilon^2 /
   (d\log(1/\delta)))^{1/4}$ and a joint non-vacuity witness strictly improving upon
   $\|\nabla f(x^0)\|$.

## Main declarations

* `Papers.arxiv_2502_13482.dpNormEcServerFromTranscript`,
  `Papers.arxiv_2502_13482.dpNormEcClientMemory`,
  `Papers.arxiv_2502_13482.dpNormEcClientQuery`,
  `Papers.arxiv_2502_13482.seedClientNoise`,
  `Papers.arxiv_2502_13482.dpNormEcServerFromTranscript_eq_normEcIter`,
  `Papers.arxiv_2502_13482.norm_dpNormEcClientQuery_sub_le_two`: adaptive server-client view of
  Algorithm 1, deterministic equivalence with `normEcIter`, and uniform $L_2$-sensitivity bound
  $\Delta_2 \le 2$ across adjacent datasets.
* `Papers.arxiv_2502_13482.dpNormEc_isSeedDifferentiallyPrivate`,
  `Papers.arxiv_2502_13482.dpNormEc_isSeedDifferentiallyPrivate_of_le_two_log`,
  `Papers.arxiv_2502_13482.dpNormEc_output_isSeedDifferentiallyPrivate`: $(K + 1)$-round
  $(\varepsilon, \delta)$-seed differential privacy of the adaptive transcript and output iterate
  `x^{K+1}` of `DP-α-NormEC` (`main.tex:485-491`).
* `Papers.arxiv_2502_13482.corollary_dpNormEc_utility_general`,
  `Papers.arxiv_2502_13482.corollary_dpNormEc_utility`,
  `Papers.arxiv_2502_13482.corollary_dpNormEc_dp_and_utility`: Corollary 2
  (`\label{corr:dp_n_norm21}`, Appendix H `main.tex:915-930`) utility bounds and combined
  $(\varepsilon, \delta)$-DP + utility theorem.
* `Papers.arxiv_2502_13482.not_corollary_dpNormEc_of_lt_beta0`,
  `Papers.arxiv_2502_13482.corollary_dpNormEc_witness`: counterexample to replacing $\beta_0 =$
  by $\beta_0 \le$ in `main.tex:490` across all Big-O constants $C_{\mathrm{util}} \ge 0$, and
  joint privacy-and-utility witness strictly beating $\|\nabla f(x^0)\|$.

## Source correspondence

* Corollary 2 (`\label{corr:dp_n_norm21}`, `main.tex:489-496`, Appendix H `main.tex:915-930`):
  `dpNormEc_isSeedDifferentiallyPrivate`, `dpNormEc_isSeedDifferentiallyPrivate_of_le_two_log`,
  `dpNormEc_output_isSeedDifferentiallyPrivate`, `corollary_dpNormEc_utility_general`,
  `corollary_dpNormEc_utility`, `corollary_dpNormEc_dp_and_utility`.

## Formalization Notes

* Corollary 2 (`main.tex:490`, `918`, `925`) states
  $\beta_0 \le \Delta (n\varepsilon^2 / (d\log(1/\delta)))^{1/4}$ and
  $\gamma \le \frac{\beta_0 R}{\alpha + R}\frac{1}{L_{\max}}\frac{1}{K+1}$ as upper inequalities
  and omits $+\mathcal{O}(1/(K+1))$ in `main.tex:493` while retaining it in `main.tex:928`.
  `not_corollary_dpNormEc_of_lt_beta0` refutes the upper-inequality formulation for every
  $C_{\mathrm{util}} \ge 0$, and `corollary_dpNormEc_utility` uses equality for $\beta_0$ and
  $\gamma$ while including the explicit $\mathcal{O}(1/(K+1))$ remainder from `main.tex:928`.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2502_13482

/-! ### Adaptive transcript sensitivity and $(\varepsilon, \delta)$-differential privacy -/

section DifferentialPrivacy

/-- Server state $(\hat{g}^t, x^t)$ reconstructed deterministically from the first $t$ noisy
client message vectors $h : \mathrm{Fin}\,t \to \mathbb{R}^{\mathrm{Fin}\,n \times \mathrm{Fin}\,d}$
and public initialization $(x^0, g^0)$. -/
noncomputable def dpNormEcServerFromTranscript {n d : ℕ} (β γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin n × Fin d)) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, _ => ((n : ℝ)⁻¹ • ∑ i : Fin n, g₀ i, x₀)
  | t + 1, h =>
      let prev := dpNormEcServerFromTranscript β γ x₀ g₀ t (fun j : Fin t ↦ h (Fin.castSucc j))
      let msg : EuclideanSpace ℝ (Fin n × Fin d) := h (Fin.last t)
      let avgMsg : EuclideanSpace ℝ (Fin d) :=
        (n : ℝ)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 fun j : Fin d ↦ msg (i, j)
      let gHatNext : EuclideanSpace ℝ (Fin d) := prev.1 + β • avgMsg
      let xNext : EuclideanSpace ℝ (Fin d) := prev.2 - γ • serverNormalize gHatNext
      (gHatNext, xNext)

@[simp]
lemma dpNormEcServerFromTranscript_zero {n d : ℕ} (β γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (h : Fin 0 → EuclideanSpace ℝ (Fin n × Fin d)) :
    dpNormEcServerFromTranscript β γ x₀ g₀ 0 h = ((n : ℝ)⁻¹ • ∑ i : Fin n, g₀ i, x₀) := rfl

/-- Recursive step evaluation of `dpNormEcServerFromTranscript`. -/
lemma dpNormEcServerFromTranscript_succ {n d : ℕ} (β γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d)) :
    dpNormEcServerFromTranscript β γ x₀ g₀ (t + 1) h =
      let prev := dpNormEcServerFromTranscript β γ x₀ g₀ t (fun j : Fin t ↦ h (Fin.castSucc j))
      let msg : EuclideanSpace ℝ (Fin n × Fin d) := h (Fin.last t)
      let avgMsg : EuclideanSpace ℝ (Fin d) :=
        (n : ℝ)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 fun j : Fin d ↦ msg (i, j)
      let gHatNext : EuclideanSpace ℝ (Fin d) := prev.1 + β • avgMsg
      let xNext : EuclideanSpace ℝ (Fin d) := prev.2 - γ • serverNormalize gHatNext
      (gHatNext, xNext) := rfl

/-- Local client memory $g_i^t$ reconstructed from client $i$'s own loss function $f_i$, initial
memory $g_{0,i}$, and the public server transcript $h$. -/
noncomputable def dpNormEcClientMemory {n d : ℕ} (α β γ : ℝ)
    (f_loc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin n × Fin d)) → EuclideanSpace ℝ (Fin d)
  | 0, _ => g₀ i
  | t + 1, h =>
      let prevH : Fin t → EuclideanSpace ℝ (Fin n × Fin d) := fun j ↦ h (Fin.castSucc j)
      let xPrev := (dpNormEcServerFromTranscript β γ x₀ g₀ t prevH).2
      let gPrev := dpNormEcClientMemory α β γ f_loc x₀ g₀ i t prevH
      gPrev + β • smoothedNorm α (gradient f_loc xPrev - gPrev)

@[simp]
lemma dpNormEcClientMemory_zero {n d : ℕ} (α β γ : ℝ)
    (f_loc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (h : Fin 0 → EuclideanSpace ℝ (Fin n × Fin d)) :
    dpNormEcClientMemory α β γ f_loc x₀ g₀ i 0 h = g₀ i := rfl

/-- Recursive step evaluation of `dpNormEcClientMemory`. -/
lemma dpNormEcClientMemory_succ {n d : ℕ} (α β γ : ℝ)
    (f_loc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (t : ℕ) (h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d)) :
    dpNormEcClientMemory α β γ f_loc x₀ g₀ i (t + 1) h =
      let prevH : Fin t → EuclideanSpace ℝ (Fin n × Fin d) := fun j ↦ h (Fin.castSucc j)
      let xPrev := (dpNormEcServerFromTranscript β γ x₀ g₀ t prevH).2
      let gPrev := dpNormEcClientMemory α β γ f_loc x₀ g₀ i t prevH
      gPrev + β • smoothedNorm α (gradient f_loc xPrev - gPrev) := rfl

/-- Clean normalized client update vector
$q(S, t, h)_{(i, j)} = \mathrm{Norm}_\alpha(\nabla f_{S(i)}(x^t(h)) - g_i^t(S(i), h))_j$
transmitted at round $t$ before adding isotropic Gaussian noise. -/
noncomputable def dpNormEcClientQuery {Z : Type*} {n d : ℕ} (α β γ : ℝ)
    (loss : Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Fin n → Z) (t : ℕ) (h : Fin t → EuclideanSpace ℝ (Fin n × Fin d)) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  WithLp.toLp 2 fun p : Fin n × Fin d ↦
    let xCur := (dpNormEcServerFromTranscript β γ x₀ g₀ t h).2
    let gCur := dpNormEcClientMemory α β γ (loss (S p.1)) x₀ g₀ p.1 t h
    smoothedNorm α (gradient (loss (S p.1)) xCur - gCur) p.2

/-- Unfolding formula for `dpNormEcClientQuery`. -/
lemma dpNormEcClientQuery_def {Z : Type*} {n d : ℕ} (α β γ : ℝ)
    (loss : Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Fin n → Z) (t : ℕ) (h : Fin t → EuclideanSpace ℝ (Fin n × Fin d)) :
    dpNormEcClientQuery α β γ loss x₀ g₀ S t h =
      WithLp.toLp 2 fun p : Fin n × Fin d ↦
        let xCur := (dpNormEcServerFromTranscript β γ x₀ g₀ t h).2
        let gCur := dpNormEcClientMemory α β γ (loss (S p.1)) x₀ g₀ p.1 t h
        smoothedNorm α (gradient (loss (S p.1)) xCur - gCur) p.2 := rfl

/-- Per-client vector noise trajectory $z_i^k \in \mathbb{R}^d$ extracted from a $(K + 1)$-round
seed $\omega : \mathrm{Fin}\,(K + 1) \to \Omega$ via `noise : Ω → EuclideanSpace ℝ (Fin n × Fin d)`
(padded with $0$ for rounds $k > K$). -/
noncomputable def seedClientNoise {Ω : Type*} {n d K : ℕ}
    (noise : Ω → EuclideanSpace ℝ (Fin n × Fin d)) (ω : Fin (K + 1) → Ω)
    (k : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  if hk : k < K + 1 then WithLp.toLp 2 fun j : Fin d ↦ noise (ω ⟨k, hk⟩) (i, j) else 0

/-- Unfolding formula for `seedClientNoise`. -/
lemma seedClientNoise_def {Ω : Type*} {n d K : ℕ}
    (noise : Ω → EuclideanSpace ℝ (Fin n × Fin d)) (ω : Fin (K + 1) → Ω)
    (k : ℕ) (i : Fin n) :
    seedClientNoise noise ω k i =
      if hk : k < K + 1 then WithLp.toLp 2 fun j : Fin d ↦ noise (ω ⟨k, hk⟩) (i, j) else 0 := rfl

/-- **Deterministic equivalence of the adaptive transcript view and `normEcIter`**:
for every dataset $S : \mathrm{Fin}\,n \to Z$, round $t \in \mathbb{N}$, seed prefix
$\omega : \mathrm{Fin}\,t \to \Omega$, and client noise sequence $z$ agreeing with `noise ∘ ω` on
rounds $s < t$, `dpNormEcServerFromTranscript` and `dpNormEcClientMemory` evaluated on
`adaptiveSeedTranscript` match `normEcIter` identically. -/
theorem dpNormEcServerFromTranscript_eq_normEcIter {Z Ω : Type*} {n d : ℕ}
    (α β γ : ℝ) (loss : Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (noise : Ω → EuclideanSpace ℝ (Fin n × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Fin n → Z) (z : ℕ → Fin n → EuclideanSpace ℝ (Fin d)) :
    ∀ (t : ℕ) (ω : Fin t → Ω),
      (∀ (s : Fin t) (i : Fin n),
        z s.val i = WithLp.toLp 2 fun j : Fin d ↦ noise (ω s) (i, j)) →
      let tr := adaptiveSeedTranscript
        (fun r h w ↦ dpNormEcClientQuery α β γ loss x₀ g₀ S r h + noise w) t ω
      let st := normEcIter α β γ (fun i ↦ loss (S i)) z x₀ g₀ t
      dpNormEcServerFromTranscript β γ x₀ g₀ t tr = (st.gHat, st.x) ∧
        ∀ i : Fin n, dpNormEcClientMemory α β γ (loss (S i)) x₀ g₀ i t tr = st.g_i i := by
  intro t
  induction t with
  | zero =>
    intro ω _
    simp [dpNormEcServerFromTranscript, dpNormEcClientMemory]
  | succ t ih =>
    intro ω hz
    let stepFn := fun (r : ℕ) (h : Fin r → EuclideanSpace ℝ (Fin n × Fin d)) (w : Ω) ↦
      dpNormEcClientQuery α β γ loss x₀ g₀ S r h + noise w
    let ωPrev : Fin t → Ω := fun j ↦ ω (Fin.castSucc j)
    have hzPrev : ∀ (s : Fin t) (i : Fin n),
        z s.val i = WithLp.toLp 2 fun j : Fin d ↦ noise (ωPrev s) (i, j) :=
      fun s i ↦ hz (Fin.castSucc s) i
    rcases ih ωPrev hzPrev with ⟨hServ, hMem⟩
    let trPrev := adaptiveSeedTranscript stepFn t ωPrev
    let stPrev := normEcIter α β γ (fun i ↦ loss (S i)) z x₀ g₀ t
    have hServ' : dpNormEcServerFromTranscript β γ x₀ g₀ t trPrev = (stPrev.gHat, stPrev.x) :=
      hServ
    have hMem' : ∀ i : Fin n,
        dpNormEcClientMemory α β γ (loss (S i)) x₀ g₀ i t trPrev = stPrev.g_i i := hMem
    let tr := adaptiveSeedTranscript stepFn (t + 1) ω
    have hcast : (fun j : Fin t ↦ tr (Fin.castSucc j)) = trPrev := by
      ext j
      simp [tr, trPrev, ωPrev]
    have hlast : tr (Fin.last t) =
        dpNormEcClientQuery α β γ loss x₀ g₀ S t trPrev + noise (ω (Fin.last t)) := by
      simp [tr, trPrev, ωPrev, stepFn]
    have hmsg_i : ∀ i : Fin n,
        (WithLp.toLp 2 fun j : Fin d ↦
          (adaptiveSeedTranscript stepFn (t + 1) ω) (Fin.last t) (i, j) :
            EuclideanSpace ℝ (Fin d)) =
          smoothedNorm α (gradient (loss (S i)) stPrev.x - stPrev.g_i i) + z t i := by
      intro i
      ext j
      have hz_last := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (hz (Fin.last t) i)
      simp only [Fin.val_last] at hz_last
      change (tr (Fin.last t)) (i, j) = _
      simp [hlast, dpNormEcClientQuery, hServ', hMem' i, hz_last]
    have hprev_serv :
        dpNormEcServerFromTranscript β γ x₀ g₀ t (fun j : Fin t ↦ tr (Fin.castSucc j)) =
          (stPrev.gHat, stPrev.x) := by
      rw [hcast, hServ']
    have hprev_mem : ∀ i : Fin n,
        dpNormEcClientMemory α β γ (loss (S i)) x₀ g₀ i t (fun j : Fin t ↦ tr (Fin.castSucc j)) =
          stPrev.g_i i := fun i ↦ by
      rw [hcast, hMem' i]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [dpNormEcServerFromTranscript.eq_2, hprev_serv]
      dsimp only [stepFn] at hmsg_i
      simp only [hmsg_i, normEcIter_succ, normEcStep_gHat, normEcStep_x, stPrev]
      rw [← mul_smul]
    · rw [dpNormEcClientMemory.eq_2, hprev_serv, hprev_mem i]
      simp only [normEcIter_succ, normEcStep_g_i, stPrev]

private lemma measurable_dpNormEcServerFromTranscript {n d : ℕ} (β γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (dpNormEcServerFromTranscript β γ x₀ g₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hprev : Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
        dpNormEcServerFromTranscript β γ x₀ g₀ t (fun j : Fin t ↦ h (Fin.castSucc j)) :=
      ih.comp (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Fin.castSucc j))
    have hmsg : Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
        h (Fin.last t) := measurable_pi_apply (Fin.last t)
    have hcoord : ∀ (i : Fin n) (j : Fin d),
        Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
          h (Fin.last t) (i, j) := fun i j ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, j)).measurable).comp hmsg
    have hvec : ∀ i : Fin n,
        Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
          (WithLp.toLp 2 fun j : Fin d ↦ h (Fin.last t) (i, j) : EuclideanSpace ℝ (Fin d)) :=
      fun i ↦
        (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
          (measurable_pi_iff.2 fun j ↦ hcoord i j)
    have havg : Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
        ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (WithLp.toLp 2 fun j : Fin d ↦ h (Fin.last t) (i, j) : EuclideanSpace ℝ (Fin d))) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ hvec i).const_smul (n : ℝ)⁻¹
    have hgHat : Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
        (dpNormEcServerFromTranscript β γ x₀ g₀ t (fun j : Fin t ↦ h (Fin.castSucc j))).1 +
          β • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            (WithLp.toLp 2 fun j : Fin d ↦ h (Fin.last t) (i, j) : EuclideanSpace ℝ (Fin d))) :=
      (measurable_fst.comp hprev).add (havg.const_smul β)
    have hnormInv : Measurable fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖⁻¹ • g :=
      measurable_norm.inv.smul measurable_id
    have hx : Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
        (dpNormEcServerFromTranscript β γ x₀ g₀ t (fun j : Fin t ↦ h (Fin.castSucc j))).2 -
          γ • serverNormalize
            ((dpNormEcServerFromTranscript β γ x₀ g₀ t
              (fun j : Fin t ↦ h (Fin.castSucc j))).1 +
              β • ((n : ℝ)⁻¹ • ∑ i : Fin n,
                (WithLp.toLp 2 fun j : Fin d ↦
                  h (Fin.last t) (i, j) : EuclideanSpace ℝ (Fin d)))) :=
      (measurable_snd.comp hprev).sub ((hnormInv.comp hgHat).const_smul γ)
    exact hgHat.prodMk hx

private lemma measurable_dpNormEcClientMemory {n d : ℕ} (α β γ : ℝ)
    {f_loc : EuclideanSpace ℝ (Fin d) → ℝ} {L_loc : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_loc f_loc (gradient f_loc))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (t : ℕ) :
    Measurable (dpNormEcClientMemory α β γ f_loc x₀ g₀ i t) := by
  have hgrad_cont : Continuous (gradient f_loc) :=
    (LipschitzWith.of_dist_le' fun x y ↦ by
      simpa [dist_eq_norm] using hf.lipschitz x y).continuous
  have hsm_meas :
      Measurable (smoothedNorm α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    ((measurable_const.add measurable_norm).inv).smul measurable_id
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hprevH : Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
        (fun j : Fin t ↦ h (Fin.castSucc j)) :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Fin.castSucc j)
    have hx : Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
        (dpNormEcServerFromTranscript β γ x₀ g₀ t (fun j : Fin t ↦ h (Fin.castSucc j))).2 :=
      (measurable_snd.comp (measurable_dpNormEcServerFromTranscript β γ x₀ g₀ t)).comp hprevH
    have hg : Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
        dpNormEcClientMemory α β γ f_loc x₀ g₀ i t (fun j : Fin t ↦ h (Fin.castSucc j)) :=
      ih.comp hprevH
    have hdiff : Measurable fun h : Fin (t + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
        gradient f_loc
            (dpNormEcServerFromTranscript β γ x₀ g₀ t (fun j : Fin t ↦ h (Fin.castSucc j))).2 -
          dpNormEcClientMemory α β γ f_loc x₀ g₀ i t (fun j : Fin t ↦ h (Fin.castSucc j)) :=
      (hgrad_cont.measurable.comp hx).sub hg
    exact hg.add ((hsm_meas.comp hdiff).const_smul β)

private lemma measurable_dpNormEcClientQuery {Z : Type*} {n d : ℕ} (α β γ : ℝ)
    {loss : Z → EuclideanSpace ℝ (Fin d) → ℝ} {L_bound : Z → ℝ}
    (hloss : ∀ z : Z, TauCeti.HasLipschitzGrad (L_bound z) (loss z) (gradient (loss z)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Fin n → Z) (t : ℕ) :
    Measurable (dpNormEcClientQuery α β γ loss x₀ g₀ S t) := by
  have hsm_meas :
      Measurable (smoothedNorm α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    ((measurable_const.add measurable_norm).inv).smul measurable_id
  refine (EuclideanSpace.equiv (Fin n × Fin d) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.2 fun p ↦ ?_)
  have hgrad_cont : Continuous (gradient (loss (S p.1))) :=
    (LipschitzWith.of_dist_le' fun x y ↦ by
      simpa [dist_eq_norm] using (hloss (S p.1)).lipschitz x y).continuous
  have hx : Measurable fun h : Fin t → EuclideanSpace ℝ (Fin n × Fin d) ↦
      (dpNormEcServerFromTranscript β γ x₀ g₀ t h).2 :=
    measurable_snd.comp (measurable_dpNormEcServerFromTranscript β γ x₀ g₀ t)
  have hg : Measurable fun h : Fin t → EuclideanSpace ℝ (Fin n × Fin d) ↦
      dpNormEcClientMemory α β γ (loss (S p.1)) x₀ g₀ p.1 t h :=
    measurable_dpNormEcClientMemory α β γ (hloss (S p.1)) x₀ g₀ p.1 t
  have hvec : Measurable fun h : Fin t → EuclideanSpace ℝ (Fin n × Fin d) ↦
      smoothedNorm α
        (gradient (loss (S p.1)) (dpNormEcServerFromTranscript β γ x₀ g₀ t h).2 -
          dpNormEcClientMemory α β γ (loss (S p.1)) x₀ g₀ p.1 t h) :=
    hsm_meas.comp ((hgrad_cont.measurable.comp hx).sub hg)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) p.2).measurable).comp hvec

/-- **$L_2$-sensitivity bound for `DP-α-NormEC` (`main.tex:486`, Lemma 1)**:
for $\alpha \ge 0$ and any two adjacent client datasets $S, S' : \mathrm{Fin}\,n \to Z$
differing on at most one client, $\|q(S, t, h) - q(S', t, h)\|_2 \le 2$ at every round $t$ and
transcript history $h$. -/
theorem norm_dpNormEcClientQuery_sub_le_two {Z : Type*} {n d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (β γ : ℝ) (loss : Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} (hAdj : AdjacentDatasets S S') (t : ℕ)
    (h : Fin t → EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖dpNormEcClientQuery α β γ loss x₀ g₀ S t h -
      dpNormEcClientQuery α β γ loss x₀ g₀ S' t h‖ ≤ 2 := by
  rw [adjacentDatasets_iff] at hAdj
  obtain ⟨i₀, hi₀⟩ := hAdj
  let xCur := (dpNormEcServerFromTranscript β γ x₀ g₀ t h).2
  let v₁ : EuclideanSpace ℝ (Fin d) :=
    smoothedNorm α
      (gradient (loss (S i₀)) xCur - dpNormEcClientMemory α β γ (loss (S i₀)) x₀ g₀ i₀ t h)
  let v₂ : EuclideanSpace ℝ (Fin d) :=
    smoothedNorm α
      (gradient (loss (S' i₀)) xCur - dpNormEcClientMemory α β γ (loss (S' i₀)) x₀ g₀ i₀ t h)
  have hsq_eq :
      ‖dpNormEcClientQuery α β γ loss x₀ g₀ S t h -
        dpNormEcClientQuery α β γ loss x₀ g₀ S' t h‖ ^ 2 =
      ‖v₁ - v₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have houter : ∀ i : Fin n,
        ∑ j : Fin d,
            ‖(dpNormEcClientQuery α β γ loss x₀ g₀ S t h -
              dpNormEcClientQuery α β γ loss x₀ g₀ S' t h) (i, j)‖ ^ 2 =
          if i = i₀ then ∑ j : Fin d, ‖(v₁ - v₂) j‖ ^ 2 else 0 := by
      intro i
      split_ifs with hi
      · subst hi
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [dpNormEcClientQuery, v₁, v₂, xCur]
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hSi : S i = S' i := hi₀ i hi
        simp [dpNormEcClientQuery, hSi]
    simp_rw [houter, Finset.sum_ite_eq']
    simp [Finset.mem_univ]
  have hnorm_eq :
      ‖dpNormEcClientQuery α β γ loss x₀ g₀ S t h -
        dpNormEcClientQuery α β γ loss x₀ g₀ S' t h‖ =
      ‖v₁ - v₂‖ := by
    have h0 : 0 ≤ ‖dpNormEcClientQuery α β γ loss x₀ g₀ S t h -
        dpNormEcClientQuery α β γ loss x₀ g₀ S' t h‖ := norm_nonneg _
    have h1 : 0 ≤ ‖v₁ - v₂‖ := norm_nonneg _
    nlinarith
  have hv₁ : ‖v₁‖ ≤ 1 := norm_smoothedNorm_le_one hα _
  have hv₂ : ‖v₂‖ ≤ 1 := norm_smoothedNorm_le_one hα _
  have htri : ‖v₁ - v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_sub_le v₁ v₂
  linarith

/-- **$(K + 1)$-round $(\varepsilon, \delta)$-differential privacy of `DP-α-NormEC`**
(`main.tex:485-491`, Corollary 2): for $\alpha \ge 0$, $\varepsilon > 0$, $\delta \in (0, 1)$, and
per-coordinate isotropic Gaussian noise
$z^t \sim \mathcal{N}(0, \sigma_{\mathrm{coord}}^2 I_{n \times d})$ with
$\sigma_{\mathrm{coord}} \ge 2 \sqrt{\frac{(K + 1)(1 + 2\log(1/\delta)/\varepsilon)}{\varepsilon}}$,
the $(K + 1)$-round adaptive noisy message transcript is $(\varepsilon, \delta)$-seed
differentially private (`InformationTheory.IsSeedDifferentiallyPrivate`). -/
theorem dpNormEc_isSeedDifferentiallyPrivate {Z Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noise : Ω → EuclideanSpace ℝ (Fin n × Fin d)) (hnoise_meas : Measurable noise)
    {σ_coord : ℝ} (hnoise_law : μ.map noise =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)))
    {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ)
    (loss : Z → EuclideanSpace ℝ (Fin d) → ℝ) (L_bound : Z → ℝ)
    (hloss : ∀ z : Z, TauCeti.HasLipschitzGrad (L_bound z) (loss z) (gradient (loss z)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (K : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hσ : 2 * Real.sqrt (((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε) ≤ σ_coord) :
    IsSeedDifferentiallyPrivate
      (fun (S : Fin n → Z) (ω : Fin (K + 1) → Ω) ↦
        adaptiveSeedTranscript
          (fun t h w ↦ dpNormEcClientQuery α β γ loss x₀ g₀ S t h + noise w)
          (K + 1) ω)
      (Measure.pi fun _ : Fin (K + 1) ↦ μ) ε δ := by
  have hcast : (((K + 1 : ℕ) : ℝ)) = (K : ℝ) + 1 := by push_cast; ring
  have hσ' : 2 * Real.sqrt ((((K + 1 : ℕ) : ℝ) * (1 + 2 * Real.log (1 / δ) / ε) / ε)) ≤
      σ_coord := by
    rwa [hcast]
  exact isSeedDifferentiallyPrivate_adaptiveGaussian μ noise hnoise_meas hnoise_law
    (dpNormEcClientQuery α β γ loss x₀ g₀)
    (measurable_dpNormEcClientQuery α β γ hloss x₀ g₀)
    (K + 1) hε hδ0 hδ1
    (fun S S' hAdj t _ h ↦ norm_dpNormEcClientQuery_sub_le_two hα β γ loss x₀ g₀ hAdj t h)
    hσ'

/-- **Standard-regime $(K + 1)$-round $(\varepsilon, \delta)$-differential privacy of
`DP-α-NormEC`**: when $0 < \varepsilon \le 2\log(1/\delta)$, setting
$\sigma_{\mathrm{coord}} \ge \frac{4\sqrt{(K + 1)\log(1/\delta)}}{\varepsilon}$ guarantees
$(\varepsilon, \delta)$-seed differential privacy. -/
theorem dpNormEc_isSeedDifferentiallyPrivate_of_le_two_log {Z Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noise : Ω → EuclideanSpace ℝ (Fin n × Fin d)) (hnoise_meas : Measurable noise)
    {σ_coord : ℝ} (hnoise_law : μ.map noise =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)))
    {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ)
    (loss : Z → EuclideanSpace ℝ (Fin d) → ℝ) (L_bound : Z → ℝ)
    (hloss : ∀ z : Z, TauCeti.HasLipschitzGrad (L_bound z) (loss z) (gradient (loss z)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (K : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε_log : ε ≤ 2 * Real.log (1 / δ))
    (hσ : 4 * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε ≤ σ_coord) :
    IsSeedDifferentiallyPrivate
      (fun (S : Fin n → Z) (ω : Fin (K + 1) → Ω) ↦
        adaptiveSeedTranscript
          (fun t h w ↦ dpNormEcClientQuery α β γ loss x₀ g₀ S t h + noise w)
          (K + 1) ω)
      (Measure.pi fun _ : Fin (K + 1) ↦ μ) ε δ := by
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hrad_le : ((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε ≤
      4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε ^ 2 := by
    have h1 : 1 ≤ 2 * Real.log (1 / δ) / ε := (one_le_div hε).2 hε_log
    have hnum : 1 + 2 * Real.log (1 / δ) / ε ≤ 4 * Real.log (1 / δ) / ε := by
      have h4 : 4 * Real.log (1 / δ) / ε = 2 * (2 * Real.log (1 / δ) / ε) := by ring
      linarith
    have hmul : ((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) ≤
        4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε := by
      have h1' := mul_le_mul_of_nonneg_left hnum hK1_pos.le
      have h2' : ((K : ℝ) + 1) * (4 * Real.log (1 / δ) / ε) =
          4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε := by ring
      linarith
    calc
      ((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε
          ≤ (4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε) / ε :=
            div_le_div_of_nonneg_right hmul hε.le
      _ = 4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε ^ 2 := by ring
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt_le : Real.sqrt (((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε) ≤
      2 * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε := by
    calc
      Real.sqrt (((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε)
          ≤ Real.sqrt (4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε ^ 2) :=
            Real.sqrt_le_sqrt hrad_le
      _ = Real.sqrt (4 * (((K : ℝ) + 1) * Real.log (1 / δ))) / Real.sqrt (ε ^ 2) :=
            Real.sqrt_div (by positivity) _
      _ = (2 * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ))) / ε := by
            rw [Real.sqrt_mul (by norm_num), h4, Real.sqrt_sq hε.le]
  have hσ' : 2 * Real.sqrt (((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε) ≤ σ_coord := by
    calc
      2 * Real.sqrt (((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε)
          ≤ 2 * (2 * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε) :=
            mul_le_mul_of_nonneg_left hsqrt_le zero_le_two
      _ = 4 * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε := by ring
      _ ≤ σ_coord := hσ
  exact dpNormEc_isSeedDifferentiallyPrivate μ noise hnoise_meas hnoise_law hα β γ loss L_bound
    hloss x₀ g₀ K hε hδ0 hδ1 hσ'

/-- **Post-processing $(\varepsilon, \delta)$-differential privacy of `normEcIter` output**:
under the noise calibration of `dpNormEc_isSeedDifferentiallyPrivate`, Algorithm 1's output iterate
`x^{K+1}` (`(normEcIter α β γ (fun i ↦ loss (S i)) (seedClientNoise noise ω) x₀ g₀ (K + 1)).x`)
is $(\varepsilon, \delta)$-seed differentially private. -/
theorem dpNormEc_output_isSeedDifferentiallyPrivate {Z Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noise : Ω → EuclideanSpace ℝ (Fin n × Fin d)) (hnoise_meas : Measurable noise)
    {σ_coord : ℝ} (hnoise_law : μ.map noise =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)))
    {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ)
    (loss : Z → EuclideanSpace ℝ (Fin d) → ℝ) (L_bound : Z → ℝ)
    (hloss : ∀ z : Z, TauCeti.HasLipschitzGrad (L_bound z) (loss z) (gradient (loss z)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (K : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hσ : 2 * Real.sqrt (((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε) ≤ σ_coord) :
    IsSeedDifferentiallyPrivate
      (fun (S : Fin n → Z) (ω : Fin (K + 1) → Ω) ↦
        (normEcIter α β γ (fun i ↦ loss (S i)) (seedClientNoise noise ω) x₀ g₀ (K + 1)).x)
      (Measure.pi fun _ : Fin (K + 1) ↦ μ) ε δ := by
  have htr_dp := dpNormEc_isSeedDifferentiallyPrivate μ noise hnoise_meas hnoise_law hα β γ loss
    L_bound hloss x₀ g₀ K hε hδ0 hδ1 hσ
  have htr_meas : ∀ S : Fin n → Z,
      Measurable fun ω : Fin (K + 1) → Ω ↦
        adaptiveSeedTranscript
          (fun t h w ↦ dpNormEcClientQuery α β γ loss x₀ g₀ S t h + noise w)
          (K + 1) ω := fun S ↦
    measurable_adaptiveSeedTranscript
      (fun t ↦ ((measurable_dpNormEcClientQuery α β γ hloss x₀ g₀ S t).comp measurable_fst).add
        (hnoise_meas.comp measurable_snd))
      (K + 1)
  have hpost_meas :
      Measurable fun tr : Fin (K + 1) → EuclideanSpace ℝ (Fin n × Fin d) ↦
        (dpNormEcServerFromTranscript β γ x₀ g₀ (K + 1) tr).2 :=
    measurable_snd.comp (measurable_dpNormEcServerFromTranscript β γ x₀ g₀ (K + 1))
  have hmap_dp := htr_dp.map htr_meas hpost_meas
  have hfun_eq :
      (fun (S : Fin n → Z) (ω : Fin (K + 1) → Ω) ↦
        (dpNormEcServerFromTranscript β γ x₀ g₀ (K + 1)
          (adaptiveSeedTranscript
            (fun t h w ↦ dpNormEcClientQuery α β γ loss x₀ g₀ S t h + noise w)
            (K + 1) ω)).2) =
      fun (S : Fin n → Z) (ω : Fin (K + 1) → Ω) ↦
        (normEcIter α β γ (fun i ↦ loss (S i)) (seedClientNoise noise ω) x₀ g₀ (K + 1)).x := by
    ext S ω j
    have heq := (dpNormEcServerFromTranscript_eq_normEcIter α β γ loss noise x₀ g₀ S
      (seedClientNoise noise ω) (K + 1) ω (fun s i ↦ by simp [seedClientNoise, s.isLt])).1
    exact congrArg (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 j) heq
  rwa [hfun_eq] at hmap_dp

end DifferentialPrivacy

/-! ### Corollary 2: utility bounds, counterexample, and witness -/

section UtilityAndWitness

private lemma gradient_eq_zero_of_isMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f_inf L : ℝ}
    (hmin : ∀ x : E, f_inf ≤ f x) (hlip : TauCeti.HasLipschitzGrad L f (gradient f))
    {x₀ : E} (hx₀ : f x₀ ≤ f_inf) :
    gradient f x₀ = 0 := by
  by_contra hne
  have hpos : 0 < ‖gradient f x₀‖ := norm_pos_iff.2 hne
  have hpos_sq : 0 < ‖gradient f x₀‖ ^ 2 := sq_pos_of_pos hpos
  by_cases hL : L ≤ 0
  · have hL0 : L = 0 := le_antisymm hL hlip.nonneg
    have hdesc := hlip.apply_le_add_inner_add_div_norm_sq x₀ (x₀ - gradient f x₀)
    have hlow := hmin (x₀ - gradient f x₀)
    have hsub : (x₀ - gradient f x₀) - x₀ = -gradient f x₀ := by abel
    rw [hsub, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, hL0] at hdesc
    linarith
  · have hL_pos : 0 < L := lt_of_not_ge hL
    have hdesc := hlip.apply_le_add_inner_add_div_norm_sq x₀ (x₀ - L⁻¹ • gradient f x₀)
    have hlow := hmin (x₀ - L⁻¹ • gradient f x₀)
    have hsub : (x₀ - L⁻¹ • gradient f x₀) - x₀ = -(L⁻¹ • gradient f x₀) := by abel
    rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL_pos.le), mul_pow] at hdesc
    have halg : -(L⁻¹ * ‖gradient f x₀‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖gradient f x₀‖ ^ 2) =
        -(‖gradient f x₀‖ ^ 2 / (2 * L)) := by
      field_simp [hL_pos.ne']
      ring
    have hstrict : 0 < ‖gradient f x₀‖ ^ 2 / (2 * L) := by positivity
    linarith

/-- **General Corollary 2 utility bound (Appendix H `main.tex:915-930`)**:
under Assumption 1, with $L_{\max} = \max_{i \in [1,n]} L_i > 0$,
$R = \max_{i \in [1,n]} \|\nabla f_i(x^0) - g_i^0\| > 0$,
$\Delta = \sqrt{\frac{L_{\max}(\alpha + R)(f(x^0) - f^{\inf})}{R}}$,
$\beta_0 = \Delta \left(\frac{n\varepsilon^2}{d\log(1/\delta)}\right)^{1/4}$,
$\beta = \frac{\beta_0}{K + 1}$, $\alpha > 0$, Theorem 2's contraction condition
$\beta_0 < (K + 1)(\alpha + R)$,
$\gamma = \frac{\beta_0 R}{(\alpha + R) L_{\max} (K + 1)}$, and
$0 \le \sigma_{\mathrm{coord}} \le C_\sigma \frac{\sqrt{(K + 1)\log(1/\delta)}}{\varepsilon}$,
`DP-α-NormEC` achieves
$\min_{k \in [0,K]} \mathbb{E}[\|\nabla f(x^k)\|] \le
(1 + 2 C_\sigma)\,\Delta \left(\frac{d\log(1/\delta)}{n\varepsilon^2}\right)^{1/4} + 2 R +
\frac{L \beta_0 R}{2 (\alpha + R) L_{\max}}\frac{1}{K + 1}$. -/
theorem corollary_dpNormEc_utility_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} (hd : 0 < d)
    {σ_coord : ℝ} {z : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsIidGaussianClientNoise P σ_coord z)
    {f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {f_inf L α β γ ε δ C_σ : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hα_pos : 0 < α) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hC_σ : 0 ≤ C_σ) (hσ_nonneg : 0 ≤ σ_coord)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (hσ_upper : σ_coord ≤ C_σ * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (isFiniteSumSmoothLowerBounded_iff.1 hf).1)
    let L_max : ℝ := Finset.univ.sup' hne L_i
    let R : ℝ := Finset.univ.sup' hne fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖
    let Δ : ℝ := Real.sqrt (L_max * (α + R) * (finiteSumObj f_i x₀ - f_inf) / R)
    let β₀ : ℝ := Δ * Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ))))
    0 < L_max →
    0 < R →
    β₀ < ((K : ℝ) + 1) * (α + R) →
    β = β₀ / ((K : ℝ) + 1) →
    γ = (β₀ * R / ((α + R) * L_max)) / ((K : ℝ) + 1) →
    (Finset.Iic K).inf' Finset.nonempty_Iic
        (fun k ↦ ∫ ω : Ω,
          ‖gradient (finiteSumObj f_i)
            (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ ∂P) ≤
      (1 + 2 * C_σ) * Δ *
          Real.sqrt (Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2))) +
        2 * R + (L * β₀ * R / (2 * (α + R) * L_max)) / ((K : ℝ) + 1) := by
  intro hne L_max R Δ β₀ hL_max0 hR_pos hβ₀_cond hβ_eq hγ_eq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hf.1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hK1_ge_one : (1 : ℝ) ≤ (K : ℝ) + 1 := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := zero_lt_one.trans_le hK1_ge_one
  have hden : 0 < α + R := by positivity
  by_cases hgap : 0 < finiteSumObj f_i x₀ - f_inf
  · have hratio_pos : 0 < (n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ)) := by positivity
    have hq4_pos : 0 < Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ)))) :=
      Real.sqrt_pos.2 (Real.sqrt_pos.2 hratio_pos)
    have hΔ_rad_pos : 0 < L_max * (α + R) * (finiteSumObj f_i x₀ - f_inf) / R := by positivity
    have hΔ_pos : 0 < Δ := Real.sqrt_pos.2 hΔ_rad_pos
    have hΔ_sq : Δ ^ 2 = L_max * (α + R) * (finiteSumObj f_i x₀ - f_inf) / R :=
      Real.sq_sqrt hΔ_rad_pos.le
    have hβ₀_pos : 0 < β₀ := mul_pos hΔ_pos hq4_pos
    have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
    have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
    have hβR : β / (α + R) < 1 := by
      rw [hβ_eq, div_lt_one hden, div_lt_iff₀ hK1_pos]
      linarith
    have hγ_le : γ ≤ (β * R / (α + R)) / L_max := by
      rw [hγ_eq, hβ_eq]
      have heq : (β₀ * R / ((α + R) * L_max)) / ((K : ℝ) + 1) =
          ((β₀ / ((K : ℝ) + 1)) * R / (α + R)) / L_max := by
        field_simp [hden.ne', hL_max0.ne', hK1_pos.ne']
      exact heq.le
    have hthm := theorem_dpNormEc_sharp hz hf hα_pos hβ_pos hγ_pos x₀ g₀ K hL_max0 hβR hγ_le
    let q_inv : ℝ := Real.sqrt (Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)))
    have hq_prod : Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ)))) *
        q_inv = 1 := by
      dsimp [q_inv]
      rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hratio_pos.le]
      have h1 : (n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ)) *
          ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)) = 1 := by
        field_simp [hn_pos.ne', hε.ne', hd_pos.ne', hlog_pos.ne']
      rw [h1, Real.sqrt_one, Real.sqrt_one]
    have hq4_sq : Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ)))) ^ 2 =
        Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ))) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hterm1 : (finiteSumObj f_i x₀ - f_inf) / (γ * ((K : ℝ) + 1)) = Δ * q_inv := by
      have h1 : (finiteSumObj f_i x₀ - f_inf) / (γ * ((K : ℝ) + 1)) = Δ ^ 2 / β₀ := by
        rw [hγ_eq, hΔ_sq]
        field_simp [hden.ne', hL_max0.ne', hK1_pos.ne', hβ₀_pos.ne', hR_pos.ne']
      rw [h1]
      dsimp [β₀]
      calc
        Δ ^ 2 / (Δ * Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ)))))
            = Δ / Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ)))) := by
              field_simp [hΔ_pos.ne', hq4_pos.ne']
        _ = Δ * q_inv := by
              rw [div_eq_iff hq4_pos.ne']
              exact (calc
                Δ * q_inv *
                    Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ))))
                    = Δ * (Real.sqrt
                        (Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ)))) * q_inv) := by
                      ring
                _ = Δ * 1 := by rw [hq_prod]
                _ = Δ := mul_one Δ).symm
    have hterm3 : (L / 2) * γ = (L * β₀ * R / (2 * (α + R) * L_max)) / ((K : ℝ) + 1) := by
      rw [hγ_eq]
      field_simp [hden.ne', hL_max0.ne', hK1_pos.ne']
    have hnoise_rad_le :
        β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ) ≤
          (C_σ * Δ * q_inv) ^ 2 := by
      have hσ_sq : σ_coord ^ 2 ≤ (C_σ * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε) ^ 2 :=
        pow_le_pow_left₀ hσ_nonneg hσ_upper 2
      have hsq_rhs : (C_σ * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε) ^ 2 =
          C_σ ^ 2 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hmul_le : β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ) ≤
          β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) *
            (C_σ ^ 2 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε ^ 2) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        exact mul_le_mul_of_nonneg_left (hσ_sq.trans_eq hsq_rhs) (by positivity)
      have hsimp : β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) *
          (C_σ ^ 2 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε ^ 2) / (n : ℝ) =
          (C_σ * Δ * q_inv) ^ 2 := by
        have hrhs_sq : (C_σ * Δ * q_inv) ^ 2 =
            C_σ ^ 2 * Δ ^ 2 * Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)) := by
          dsimp [q_inv]
          rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
        rw [hβ_eq, hrhs_sq]
        have hsqrt_prod :
            Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ))) *
              ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)) =
            Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)) := by
          have hpos2 : 0 < (d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2) := by positivity
          have hinv : (n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ)) =
              ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2))⁻¹ := by
            field_simp [hn_pos.ne', hε.ne', hd_pos.ne', hlog_pos.ne']
          rw [hinv, Real.sqrt_inv]
          have hsq2 : Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)) ^ 2 =
              (d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2) := Real.sq_sqrt hpos2.le
          have hs2_pos : 0 < Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)) :=
            Real.sqrt_pos.2 hpos2
          calc
            (Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)))⁻¹ *
                ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2))
                = (Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)))⁻¹ *
                    (Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)) ^ 2) := by
                  rw [hsq2]
            _ = Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)) := by
                  field_simp [hs2_pos.ne']
        calc
          (β₀ / ((K : ℝ) + 1)) ^ 2 * ((K : ℝ) + 1) * (d : ℝ) *
              (C_σ ^ 2 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε ^ 2) / (n : ℝ)
              = C_σ ^ 2 * Δ ^ 2 *
                  (Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ))) *
                    ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2))) := by
                dsimp [β₀]
                rw [div_pow, mul_pow, hq4_sq]
                field_simp [hK1_pos.ne', hε.ne', hn_pos.ne', hd_pos.ne', hlog_pos.ne']
          _ = C_σ ^ 2 * Δ ^ 2 *
                Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2)) := by
              rw [hsqrt_prod]
      exact hmul_le.trans_eq hsimp
    have hterm4 : 2 * Real.sqrt (β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ)) ≤
        2 * C_σ * Δ * q_inv := by
      have h1 := Real.sqrt_le_sqrt hnoise_rad_le
      rw [Real.sqrt_sq (by positivity)] at h1
      linarith
    have hcomb : Δ * q_inv + 2 * R +
        (L * β₀ * R / (2 * (α + R) * L_max)) / ((K : ℝ) + 1) + 2 * C_σ * Δ * q_inv =
        (1 + 2 * C_σ) * Δ * q_inv + 2 * R +
          (L * β₀ * R / (2 * (α + R) * L_max)) / ((K : ℝ) + 1) := by ring
    dsimp only [q_inv] at hterm1 hterm4 hcomb
    linarith
  · have hle_inf : finiteSumObj f_i x₀ ≤ f_inf := by linarith
    have hgrad0 : gradient (finiteSumObj f_i) x₀ = 0 :=
      gradient_eq_zero_of_isMin hf.2.1 hf.2.2.1 hle_inf
    have hinf_le_zero :
        (Finset.Iic K).inf' Finset.nonempty_Iic
          (fun k ↦ ∫ ω : Ω,
            ‖gradient (finiteSumObj f_i)
              (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ ∂P) ≤ 0 := by
      have hmem0 : (0 : ℕ) ∈ Finset.Iic K := Finset.mem_Iic.2 (Nat.zero_le K)
      refine (Finset.inf'_le
        (fun k ↦ ∫ ω : Ω,
          ‖gradient (finiteSumObj f_i)
            (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ ∂P) hmem0).trans ?_
      simp [hgrad0]
    have hL_nonneg : 0 ≤ L := hf.2.2.1.nonneg
    have hΔ_nonneg : 0 ≤ Δ := Real.sqrt_nonneg _
    have hβ₀_nonneg : 0 ≤ β₀ := mul_nonneg hΔ_nonneg (Real.sqrt_nonneg _)
    have hrhs_nonneg : 0 ≤
        (1 + 2 * C_σ) * Δ *
            Real.sqrt (Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2))) +
          2 * R + (L * β₀ * R / (2 * (α + R) * L_max)) / ((K : ℝ) + 1) := by
      positivity
    exact hinf_le_zero.trans hrhs_nonneg

/-- **Corollary 2 utility bound (`\label{corr:dp_n_norm21}`, `main.tex:490-496`, Appendix H
`main.tex:915-930`)**: specialization of `corollary_dpNormEc_utility_general` under the paper's
condition $\beta_0 < \alpha$. -/
theorem corollary_dpNormEc_utility {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} (hd : 0 < d)
    {σ_coord : ℝ} {z : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsIidGaussianClientNoise P σ_coord z)
    {f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {f_inf L α β γ ε δ C_σ : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hC_σ : 0 ≤ C_σ) (hσ_nonneg : 0 ≤ σ_coord)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (hσ_upper : σ_coord ≤ C_σ * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (isFiniteSumSmoothLowerBounded_iff.1 hf).1)
    let L_max : ℝ := Finset.univ.sup' hne L_i
    let R : ℝ := Finset.univ.sup' hne fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖
    let Δ : ℝ := Real.sqrt (L_max * (α + R) * (finiteSumObj f_i x₀ - f_inf) / R)
    let β₀ : ℝ := Δ * Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ))))
    0 < L_max →
    0 < R →
    β₀ < α →
    β = β₀ / ((K : ℝ) + 1) →
    γ = (β₀ * R / ((α + R) * L_max)) / ((K : ℝ) + 1) →
    (Finset.Iic K).inf' Finset.nonempty_Iic
        (fun k ↦ ∫ ω : Ω,
          ‖gradient (finiteSumObj f_i)
            (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ ∂P) ≤
      (1 + 2 * C_σ) * Δ *
          Real.sqrt (Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2))) +
        2 * R + (L * β₀ * R / (2 * (α + R) * L_max)) / ((K : ℝ) + 1) := by
  intro hne L_max R Δ β₀ hL_max0 hR_pos hβ₀_α hβ_eq hγ_eq
  have hβ₀_nonneg : 0 ≤ β₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hα_pos : 0 < α := hβ₀_nonneg.trans_lt hβ₀_α
  have hK1_ge_one : (1 : ℝ) ≤ (K : ℝ) + 1 := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have hβ₀_cond : β₀ < ((K : ℝ) + 1) * (α + R) := by
    have h1 : α + R ≤ ((K : ℝ) + 1) * (α + R) := le_mul_of_one_le_left (by positivity) hK1_ge_one
    linarith
  exact corollary_dpNormEc_utility_general hd hz hf hα_pos hε hδ0 hδ1 hC_σ hσ_nonneg x₀ g₀ K
    hσ_upper hL_max0 hR_pos hβ₀_cond hβ_eq hγ_eq

/-- **Combined Corollary 2 (`\label{corr:dp_n_norm21}`, `main.tex:489-496`)**:
with standard-regime noise scale
$\sigma_{\mathrm{coord}} = \frac{4\sqrt{(K + 1)\log(1/\delta)}}{\varepsilon}$
($0 < \varepsilon \le 2\log(1/\delta)$), `DP-α-NormEC` simultaneously satisfies $(K + 1)$-round
$(\varepsilon, \delta)$-seed differential privacy on its output iterate across all adjacent
datasets and achieves the explicit non-asymptotic utility bound with leading constant
$1 + 2 C_\sigma = 9$. -/
theorem corollary_dpNormEc_dp_and_utility {Z : Type*} {n d : ℕ} (hd : 0 < d)
    (loss : Z → EuclideanSpace ℝ (Fin d) → ℝ) (L_bound : Z → ℝ)
    (hloss : ∀ z : Z, TauCeti.HasLipschitzGrad (L_bound z) (loss z) (gradient (loss z)))
    (S : Fin n → Z) {f_inf L α β γ ε δ : ℝ}
    (hf : IsFiniteSumSmoothLowerBounded (fun i ↦ loss (S i)) f_inf L (fun i ↦ L_bound (S i)))
    (hα_pos : 0 < α) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε_log : ε ≤ 2 * Real.log (1 / δ))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    let σ_coord : ℝ := 4 * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε
    let μ_step : Measure (EuclideanSpace ℝ (Fin n × Fin d)) :=
      multivariateGaussian 0 ((σ_coord ^ 2) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ))
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (isFiniteSumSmoothLowerBounded_iff.1 hf).1)
    let L_max : ℝ := Finset.univ.sup' hne fun i ↦ L_bound (S i)
    let R : ℝ := Finset.univ.sup' hne fun i ↦ ‖gradient (loss (S i)) x₀ - g₀ i‖
    let Δ : ℝ := Real.sqrt (L_max * (α + R) * (finiteSumObj (fun i ↦ loss (S i)) x₀ - f_inf) / R)
    let β₀ : ℝ := Δ * Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((d : ℝ) * Real.log (1 / δ))))
    0 < L_max →
    0 < R →
    β₀ < ((K : ℝ) + 1) * (α + R) →
    β = β₀ / ((K : ℝ) + 1) →
    γ = (β₀ * R / ((α + R) * L_max)) / ((K : ℝ) + 1) →
    IsSeedDifferentiallyPrivate
        (fun (S' : Fin n → Z)
            (ω : Fin (K + 1) → EuclideanSpace ℝ (Fin n × Fin d)) ↦
          (normEcIter α β γ (fun i ↦ loss (S' i)) (seedClientNoise id ω) x₀ g₀ (K + 1)).x)
        (Measure.pi fun _ : Fin (K + 1) ↦ μ_step) ε δ ∧
      (Finset.Iic K).inf' Finset.nonempty_Iic
          (fun k ↦ ∫ ω,
            ‖gradient (finiteSumObj (fun i ↦ loss (S i)))
              (normEcIter α β γ (fun i ↦ loss (S i))
                (fun l i ↦ canonicalDpNoise n d l i ω) x₀ g₀ k).x‖
              ∂canonicalDpNoiseMeasure n d σ_coord) ≤
        9 * Δ *
            Real.sqrt (Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2))) +
          2 * R + (L * β₀ * R / (2 * (α + R) * L_max)) / ((K : ℝ) + 1) := by
  intro σ_coord μ_step hne L_max R Δ β₀ hL_max0 hR_pos hβ₀_cond hβ_eq hγ_eq
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hσ_nonneg : 0 ≤ σ_coord := by dsimp [σ_coord]; positivity
  have hrad_le : ((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε ≤
      4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε ^ 2 := by
    have h1 : 1 ≤ 2 * Real.log (1 / δ) / ε := (one_le_div hε).2 hε_log
    have hnum : 1 + 2 * Real.log (1 / δ) / ε ≤ 4 * Real.log (1 / δ) / ε := by
      have h4 : 4 * Real.log (1 / δ) / ε = 2 * (2 * Real.log (1 / δ) / ε) := by ring
      linarith
    have hmul : ((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) ≤
        4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε := by
      have h1' := mul_le_mul_of_nonneg_left hnum hK1_pos.le
      have h2' : ((K : ℝ) + 1) * (4 * Real.log (1 / δ) / ε) =
          4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε := by ring
      linarith
    calc
      ((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε
          ≤ (4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε) / ε :=
            div_le_div_of_nonneg_right hmul hε.le
      _ = 4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε ^ 2 := by ring
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hσ_lb : 2 * Real.sqrt (((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε) ≤ σ_coord := by
    have hsqrt_le : Real.sqrt (((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε) ≤
        2 * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε := by
      calc
        Real.sqrt (((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε)
            ≤ Real.sqrt (4 * (((K : ℝ) + 1) * Real.log (1 / δ)) / ε ^ 2) :=
              Real.sqrt_le_sqrt hrad_le
        _ = Real.sqrt (4 * (((K : ℝ) + 1) * Real.log (1 / δ))) / Real.sqrt (ε ^ 2) :=
              Real.sqrt_div (by positivity) _
        _ = (2 * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ))) / ε := by
              rw [Real.sqrt_mul (by norm_num), h4, Real.sqrt_sq hε.le]
    calc
      2 * Real.sqrt (((K : ℝ) + 1) * (1 + 2 * Real.log (1 / δ) / ε) / ε)
          ≤ 2 * (2 * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε) :=
            mul_le_mul_of_nonneg_left hsqrt_le zero_le_two
      _ = σ_coord := by dsimp [σ_coord]; ring
  refine ⟨?_, ?_⟩
  · exact dpNormEc_output_isSeedDifferentiallyPrivate μ_step id measurable_id (Measure.map_id)
      hα_pos.le β γ loss L_bound hloss x₀ g₀ K hε hδ0 hδ1 hσ_lb
  · have hutil := corollary_dpNormEc_utility_general hd
      (isIidGaussianClientNoise_canonical n d σ_coord) hf hα_pos hε hδ0 hδ1 (C_σ := 4)
      (by norm_num) hσ_nonneg x₀ g₀ K le_rfl hL_max0 hR_pos hβ₀_cond hβ_eq hγ_eq
    have h9 : (1 + 2 * (4 : ℝ)) = 9 := by norm_num
    rw [h9] at hutil
    exact hutil

private lemma half_sub_norm_sq_hasFDerivAt {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2)
      (innerSL ℝ (x - c)) x := by
  have hnorm2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - c‖ ^ 2)
      (2 • (innerSL ℝ (x - c)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).norm_sq
  refine (hnorm2.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_id, smul_eq_mul]
  ring

private lemma half_sub_norm_sq_gradient {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) x = x - c :=
  (hasGradientAt_iff_hasFDerivAt.2 (half_sub_norm_sq_hasFDerivAt c x)).gradient

private lemma half_sub_norm_sq_hasLipschitzGrad {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad 1
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2)
      (gradient fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [half_sub_norm_sq_gradient]
    exact half_sub_norm_sq_hasFDerivAt c x
  · rw [half_sub_norm_sq_gradient, half_sub_norm_sq_gradient, sub_sub_sub_cancel_right, one_mul]

private lemma half_norm_sq_finiteSum_smooth (n d : ℕ) (hn : 0 < n) :
    IsFiniteSumSmoothLowerBounded
      (fun _ : Fin n ↦ fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2)
      0 1 (fun _ ↦ 1) := by
  have hobj : finiteSumObj
      (fun _ : Fin n ↦ fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2 := by
    ext y
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [finiteSumObj_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_pos.ne']
  refine ⟨hn, fun y ↦ ?_, ?_, fun _ ↦ half_sub_norm_sq_hasLipschitzGrad 0⟩
  · rw [hobj]; positivity
  · rw [hobj]; exact half_sub_norm_sq_hasLipschitzGrad 0

private lemma norm_euclid_fin1_const (c : ℝ) :
    ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ c : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- **Counterexample to allowing $\beta_0 < \Delta \sqrt[4]{n\varepsilon^2 / (d\log(1/\delta))}$
in Corollary 2 (`main.tex:490`, `493`, `925`)**:
for every putative universal Big-O constant $C_{\mathrm{util}} \ge 0$, there exist $n \ge 1$ and
an $n$-client $1$-dimensional smooth quadratic problem on `EuclideanSpace ℝ (Fin 1)` with
$\varepsilon = 1$, $\delta = e^{-1} \in (0, 1)$ ($\varepsilon \le 2\log(1/\delta)$), $K = 1$,
$\sigma_{\mathrm{coord}} = \frac{4\sqrt{(K + 1)\log(1/\delta)}}{\varepsilon}$, canonical Gaussian
noise $z_i^k \sim \mathcal{N}(0, \sigma_{\mathrm{coord}}^2 I_1)$, $x^0 = 10$, $g_i^0 = 9$
($R = 1$), $\alpha = 1$, and $\beta_0 = \frac{1}{100} \le \Delta
\sqrt[4]{\frac{n\varepsilon^2}{d\log(1/\delta)}}$ with $\beta_0 < \alpha$,
$\beta = \frac{\beta_0}{K + 1}$, and $\gamma = \frac{\beta_0 R}{(\alpha + R) L_{\max}(K + 1)}$
for which $\min_{k \in [0, K]} \mathbb{E}[\|\nabla f(x^k)\|]$ strictly exceeds
$C_{\mathrm{util}}\,\Delta \sqrt[4]{\frac{d\log(1/\delta)}{n\varepsilon^2}} + 2 R +
\frac{L \beta_0 R}{2(\alpha + R) L_{\max}(K + 1)}$. -/
theorem not_corollary_dpNormEc_of_lt_beta0 (C_util : ℝ) :
    ∃ (n : ℕ) (hn : 0 < n),
      let f_i : Fin n → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2
      let ε : ℝ := 1
      let δ : ℝ := (Real.exp 1)⁻¹
      let K : ℕ := 1
      let σ_coord : ℝ := 4 * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε
      let P := canonicalDpNoiseMeasure n 1 σ_coord
      let z := canonicalDpNoise n 1
      let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (10 : ℝ)
      let g₀ : Fin n → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (9 : ℝ)
      let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hn)
      let L_max : ℝ := Finset.univ.sup' hne fun _ : Fin n ↦ (1 : ℝ)
      let R : ℝ := Finset.univ.sup' hne fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖
      let α : ℝ := 1
      let Δ : ℝ := Real.sqrt (L_max * (α + R) * (finiteSumObj f_i x₀ - 0) / R)
      let β₀ : ℝ := 1 / 100
      let β : ℝ := β₀ / ((K : ℝ) + 1)
      let γ : ℝ := (β₀ * R / ((α + R) * L_max)) / ((K : ℝ) + 1)
      IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) ∧
        IsIidGaussianClientNoise P σ_coord z ∧
        0 < δ ∧ δ < 1 ∧ ε ≤ 2 * Real.log (1 / δ) ∧
        0 < β₀ ∧
        β₀ ≤ Δ * Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((1 : ℝ) * Real.log (1 / δ)))) ∧
        β₀ < α ∧
        C_util * Δ * Real.sqrt (Real.sqrt ((1 : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2))) +
            2 * R + (1 * β₀ * R / (2 * (α + R) * L_max)) / ((K : ℝ) + 1) <
          (Finset.Iic K).inf' Finset.nonempty_Iic
            (fun k ↦ ∫ ω,
              ‖gradient (finiteSumObj f_i)
                (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ ∂P) := by
  let m : ℕ := Nat.ceil (2 * C_util) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hm_gt : 2 * C_util ≤ (m : ℝ) := by
    have hceil : 2 * C_util ≤ (Nat.ceil (2 * C_util) : ℝ) := Nat.le_ceil _
    have hm_cast : (m : ℝ) = (Nat.ceil (2 * C_util) : ℝ) + 1 := by
      dsimp [m]; push_cast; ring
    linarith
  let n : ℕ := m ^ 4
  have hn : 0 < n := pow_pos hm_pos 4
  refine ⟨n, hn, ?_⟩
  intro f_i ε δ K σ_coord P z x₀ g₀ hne L_max R α Δ β₀ β γ
  have hf_assm : IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) :=
    half_norm_sq_finiteSum_smooth n 1 hn
  have hz : IsIidGaussianClientNoise P σ_coord z :=
    isIidGaussianClientNoise_canonical n 1 σ_coord
  have hδ0 : 0 < δ := inv_pos.2 (Real.exp_pos 1)
  have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.2 zero_lt_one)
  have hlog : Real.log (1 / δ) = 1 := by
    dsimp [δ]
    rw [one_div, inv_inv, Real.log_exp]
  have hε_log : ε ≤ 2 * Real.log (1 / δ) := by
    rw [hlog]; dsimp [ε]; norm_num
  have hL_max_val : L_max = 1 := Finset.sup'_const hne 1
  have hR_val : R = 1 := by
    have hgrad_i : ∀ i : Fin n, ‖gradient (f_i i) x₀ - g₀ i‖ = 1 := fun i ↦ by
      dsimp [f_i, x₀, g₀]
      rw [half_sub_norm_sq_gradient]
      have hdiff : (WithLp.toLp 2 fun _ : Fin 1 ↦ (10 : ℝ)) - 0 -
          (WithLp.toLp 2 fun _ : Fin 1 ↦ (9 : ℝ)) =
          WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ) := by
        ext j; simp; ring
      rw [hdiff, norm_euclid_fin1_const]
      norm_num
    dsimp [R]
    simp_rw [hgrad_i]
    exact Finset.sup'_const hne 1
  have hf_x0 : finiteSumObj f_i x₀ = 50 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [finiteSumObj_def]
    have hconst : ∀ i : Fin n, f_i i x₀ = 50 := fun _ ↦ by
      dsimp [f_i, x₀]
      rw [sub_zero, norm_euclid_fin1_const]
      norm_num
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_pos.ne']
  have hΔ_val : Δ = 10 := by
    dsimp [Δ, α]
    rw [hL_max_val, hR_val, hf_x0]
    have h100 : (1 * (1 + 1) * (50 - (0 : ℝ)) / 1) = 10 ^ 2 := by norm_num
    rw [h100, Real.sqrt_sq (by norm_num)]
  have hn_cast : (n : ℝ) = ((m : ℝ) ^ 2) ^ 2 := by
    dsimp [n]; push_cast; ring
  have hq_val : Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((1 : ℝ) * Real.log (1 / δ)))) =
      (m : ℝ) := by
    rw [hlog]
    dsimp [ε]
    have h1 : (n : ℝ) * 1 ^ 2 / (1 * 1) = ((m : ℝ) ^ 2) ^ 2 := by rw [hn_cast]; ring
    rw [h1, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hq_inv_val : Real.sqrt (Real.sqrt ((1 : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2))) =
      (m : ℝ)⁻¹ := by
    rw [hlog]
    dsimp [ε]
    have hm_ne : (m : ℝ) ≠ 0 := (zero_lt_one.trans_le hm_ge_one).ne'
    have h1 : (1 : ℝ) * 1 / ((n : ℝ) * 1 ^ 2) = (((m : ℝ)⁻¹) ^ 2) ^ 2 := by
      rw [hn_cast]
      field_simp [hm_ne]
    rw [h1, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hβ₀_le :
      β₀ ≤ Δ * Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / ((1 : ℝ) * Real.log (1 / δ)))) := by
    rw [hΔ_val, hq_val]
    dsimp [β₀]
    linarith
  have hγ_val : γ = 1 / 400 := by
    dsimp [γ, β₀, α, K]
    rw [hR_val, hL_max_val]
    norm_num
  have hγ_nonneg : 0 ≤ γ := by rw [hγ_val]; norm_num
  have hgrad_obj : ∀ y : EuclideanSpace ℝ (Fin 1), gradient (finiteSumObj f_i) y = y := by
    intro y
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [hf_assm.gradient_finiteSumObj y]
    have hgi : ∀ i : Fin n, gradient (f_i i) y = y := fun i ↦ by
      dsimp [f_i]
      rw [half_sub_norm_sq_gradient, sub_zero]
    simp_rw [hgi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      ← mul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hx0_norm : ‖x₀‖ = 10 := by
    dsimp [x₀]; rw [norm_euclid_fin1_const]; norm_num
  have hinf_ge : (9 : ℝ) ≤ (Finset.Iic K).inf' Finset.nonempty_Iic
      (fun k ↦ ∫ ω,
        ‖gradient (finiteSumObj f_i)
          (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ ∂P) := by
    rw [Finset.le_inf'_iff]
    intro k hk
    have hk_le : k ≤ 1 := Finset.mem_Iic.1 hk
    have hdist_k : ∀ ω,
        ‖(normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x - x₀‖ ≤ 1 / 400 := by
      intro ω
      interval_cases k
      · simp
      · have hstep := norm_normEcStep_x_sub_le α β hγ_nonneg
          f_i (fun i ↦ z 0 i ω) (initNormEcState x₀ g₀)
        simpa [hγ_val] using hstep
    have hlb_pt : ∀ ω,
        (9 : ℝ) ≤ ‖gradient (finiteSumObj f_i)
          (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ := fun ω ↦ by
      rw [hgrad_obj]
      have hrev := norm_sub_norm_le x₀
        (x₀ - (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x)
      rw [sub_sub_cancel, norm_sub_rev, hx0_norm] at hrev
      exact (by norm_num : (9 : ℝ) ≤ 10 - 1 / 400).trans
        ((sub_le_sub_left (hdist_k ω) 10).trans hrev)
    have hub_pt : ∀ ω,
        |‖gradient (finiteSumObj f_i)
          (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖| ≤ 11 := fun ω ↦ by
      rw [abs_of_nonneg (norm_nonneg _), hgrad_obj]
      have htri : ‖(normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ ≤
          ‖(normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x - x₀‖ + ‖x₀‖ := by
        simpa [add_comm] using
          norm_le_insert' (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x x₀
      rw [hx0_norm] at htri
      exact htri.trans ((add_le_add (hdist_k ω) le_rfl).trans
        (by norm_num : (1 / 400 : ℝ) + 10 ≤ 11))
    have hmeas_xk :
        Measurable (fun ω ↦ (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x) := by
      interval_cases k
      · exact measurable_const
      · simp only [normEcIter_succ, normEcIter_zero]
        have hsum : Measurable fun ω ↦
            ∑ i : Fin n,
              (smoothedNorm α (gradient (f_i i) x₀ - g₀ i) + z 0 i ω) :=
          Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.add (hz.1 0 i)
        have hsmul1 : Measurable fun ω ↦
            (β * (n : ℝ)⁻¹) • ∑ i : Fin n,
              (smoothedNorm α (gradient (f_i i) x₀ - g₀ i) + z 0 i ω) :=
          hsum.const_smul (β * (n : ℝ)⁻¹)
        have hgHat : Measurable fun ω ↦
            (initNormEcState x₀ g₀).gHat + (β * (n : ℝ)⁻¹) • ∑ i : Fin n,
              (smoothedNorm α (gradient (f_i i) x₀ - g₀ i) + z 0 i ω) :=
          measurable_const.add hsmul1
        have hsn : Measurable (serverNormalize :
            EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :=
          measurable_norm.inv.smul measurable_id
        have hsmul2 : Measurable fun ω ↦
            γ • serverNormalize
              ((initNormEcState x₀ g₀).gHat + (β * (n : ℝ)⁻¹) • ∑ i : Fin n,
                (smoothedNorm α (gradient (f_i i) x₀ - g₀ i) + z 0 i ω)) :=
          (hsn.comp hgHat).const_smul γ
        exact measurable_const.sub hsmul2
    have hint : Integrable
        (fun ω ↦ ‖gradient (finiteSumObj f_i)
          (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖) P := by
      refine Integrable.of_bound ?_ 11
        (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hub_pt ω)
      simp_rw [hgrad_obj]
      exact (measurable_norm.comp hmeas_xk).aestronglyMeasurable
    have hmon := integral_mono (integrable_const (9 : ℝ)) hint hlb_pt
    simpa [probReal_univ] using hmon
  have hlhs_lt :
      C_util * Δ * Real.sqrt (Real.sqrt ((1 : ℝ) * Real.log (1 / δ) / ((n : ℝ) * ε ^ 2))) +
        2 * R + (1 * β₀ * R / (2 * (α + R) * L_max)) / ((K : ℝ) + 1) < 9 := by
    rw [hΔ_val, hq_inv_val, hR_val, hL_max_val]
    dsimp [β₀, α, K]
    have hm_pos_real : (0 : ℝ) < m := zero_lt_one.trans_le hm_ge_one
    have hterm1_le : C_util * 10 * (m : ℝ)⁻¹ ≤ 5 := by
      rw [mul_comm C_util 10, mul_assoc]
      have hdiv : C_util * (m : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hm_pos_real]
        linarith
      linarith
    linarith
  exact ⟨hf_assm, hz, hδ0, hδ1, hε_log, by dsimp [β₀]; norm_num, hβ₀_le,
    by dsimp [β₀, α]; norm_num, hlhs_lt.trans_le hinf_ge⟩

/-- **Joint privacy-and-utility non-vacuity witness for Corollary 2**:
instantiates `corollary_dpNormEc_dp_and_utility` on $Z = \mathbb{R}$, $n = 2$, $d = 1$,
$K = 100$, $\varepsilon = 80000$, $\delta = e^{-80000}$ ($\varepsilon \le 2\log(1/\delta)$),
smooth shifted quadratic losses $\ell(c, y) = \frac{1}{2}\|y - c\|^2$, $x^0 = 10$,
$g_i^0 = 9$ ($R = 1$), and $\alpha = 1$, simultaneously certifying $(\varepsilon, \delta)$-seed
differential privacy of the output iterate across all adjacent datasets and proving a utility
upper bound ($< 7$) strictly smaller than the initial gradient norm $\|\nabla f(x^0)\| = 10$. -/
theorem corollary_dpNormEc_witness :
    let n : ℕ := 2
    let K : ℕ := 100
    let ε : ℝ := 80000
    let δ : ℝ := (Real.exp 80000)⁻¹
    let σ_coord : ℝ := 4 * Real.sqrt (((K : ℝ) + 1) * Real.log (1 / δ)) / ε
    let μ_step : Measure (EuclideanSpace ℝ (Fin n × Fin 1)) :=
      multivariateGaussian 0 ((σ_coord ^ 2) • (1 : Matrix (Fin n × Fin 1) (Fin n × Fin 1) ℝ))
    let loss : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun c y ↦ (1 / 2 : ℝ) * ‖y - WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖ ^ 2
    let S : Fin n → ℝ := fun _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (10 : ℝ)
    let g₀ : Fin n → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (9 : ℝ)
    let α : ℝ := 1
    let β₀ : ℝ := 200
    let β : ℝ := β₀ / ((K : ℝ) + 1)
    let γ : ℝ := (β₀ * 1 / ((α + 1) * 1)) / ((K : ℝ) + 1)
    0 < σ_coord ∧
      IsSeedDifferentiallyPrivate
        (fun (S' : Fin n → ℝ) (ω : Fin (K + 1) → EuclideanSpace ℝ (Fin n × Fin 1)) ↦
          (normEcIter α β γ (fun i ↦ loss (S' i)) (seedClientNoise id ω) x₀ g₀ (K + 1)).x)
        (Measure.pi fun _ : Fin (K + 1) ↦ μ_step) ε δ ∧
      (Finset.Iic K).inf' Finset.nonempty_Iic
          (fun k ↦ ∫ ω,
            ‖gradient (finiteSumObj (fun i ↦ loss (S i)))
              (normEcIter α β γ (fun i ↦ loss (S i))
                (fun l i ↦ canonicalDpNoise n 1 l i ω) x₀ g₀ k).x‖
              ∂canonicalDpNoiseMeasure n 1 σ_coord) <
        ‖gradient (finiteSumObj (fun i ↦ loss (S i))) x₀‖ := by
  intro n K ε δ σ_coord μ_step loss S x₀ g₀ α β₀ β γ
  have hloss : ∀ c : ℝ, TauCeti.HasLipschitzGrad 1 (loss c) (gradient (loss c)) := fun c ↦
    half_sub_norm_sq_hasLipschitzGrad (WithLp.toLp 2 fun _ : Fin 1 ↦ c)
  have hf_S : (fun i : Fin n ↦ loss (S i)) =
      fun _ : Fin n ↦ fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2 := by
    ext i y
    have h0 : (WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := rfl
    simp [loss, S, h0]
  have hn : 0 < n := by dsimp [n]; norm_num
  have hf_assm : IsFiniteSumSmoothLowerBounded (fun i ↦ loss (S i)) 0 1 (fun _ ↦ 1) := by
    rw [hf_S]
    exact half_norm_sq_finiteSum_smooth n 1 hn
  have hδ0 : 0 < δ := inv_pos.2 (Real.exp_pos _)
  have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.2 (by norm_num))
  have hlog : Real.log (1 / δ) = 80000 := by
    dsimp [δ]; rw [one_div, inv_inv, Real.log_exp]
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hε_log : ε ≤ 2 * Real.log (1 / δ) := by rw [hlog]; dsimp [ε]; norm_num
  have hσ_pos : 0 < σ_coord := by
    dsimp [σ_coord, K, ε]
    rw [hlog]
    positivity
  have hL_max : ∀ hne : (Finset.univ : Finset (Fin n)).Nonempty,
      Finset.univ.sup' hne (fun _ : Fin n ↦ (1 : ℝ)) = 1 :=
    fun hne ↦ Finset.sup'_const hne 1
  have hR : ∀ hne : (Finset.univ : Finset (Fin n)).Nonempty,
      (Finset.univ.sup' hne fun i : Fin n ↦ ‖gradient (loss (S i)) x₀ - g₀ i‖) = 1 := by
    intro hne
    have hgi : ∀ i : Fin n, ‖gradient (loss (S i)) x₀ - g₀ i‖ = 1 := fun i ↦ by
      have hS0 : loss (S i) = fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2 :=
        congrFun hf_S i
      rw [hS0, half_sub_norm_sq_gradient]
      have hdiff : x₀ - 0 - g₀ i = WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ) := by
        ext j; simp [x₀, g₀]; ring
      rw [hdiff, norm_euclid_fin1_const]
      norm_num
    simp_rw [hgi]
    exact Finset.sup'_const hne 1
  have hf_x0 : finiteSumObj (fun i ↦ loss (S i)) x₀ = 50 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [hf_S, finiteSumObj_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne', sub_zero]
    dsimp [x₀]
    rw [norm_euclid_fin1_const]
    norm_num
  have hΔ : ∀ hne : (Finset.univ : Finset (Fin n)).Nonempty,
      Real.sqrt (Finset.univ.sup' hne (fun _ : Fin n ↦ (1 : ℝ)) *
        (α + Finset.univ.sup' hne (fun i : Fin n ↦ ‖gradient (loss (S i)) x₀ - g₀ i‖)) *
        (finiteSumObj (fun i ↦ loss (S i)) x₀ - 0) /
        Finset.univ.sup' hne (fun i : Fin n ↦ ‖gradient (loss (S i)) x₀ - g₀ i‖)) = 10 := by
    intro hne
    rw [hL_max hne, hR hne, hf_x0]
    dsimp [α]
    have h100 : (1 * (1 + 1) * (50 - (0 : ℝ)) / 1) = 10 ^ 2 := by norm_num
    rw [h100, Real.sqrt_sq (by norm_num)]
  have hq : Real.sqrt (Real.sqrt ((n : ℝ) * ε ^ 2 / (((1 : ℕ) : ℝ) * Real.log (1 / δ)))) = 20 := by
    rw [hlog]
    have h1 : (n : ℝ) * ε ^ 2 / (((1 : ℕ) : ℝ) * 80000) = (20 ^ 2 : ℝ) ^ 2 := by
      dsimp [n, ε]; norm_num
    rw [h1, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  have hq_inv :
      Real.sqrt (Real.sqrt ((((1 : ℕ) : ℝ) * Real.log (1 / δ)) / ((n : ℝ) * ε ^ 2))) =
        1 / 20 := by
    rw [hlog]
    have h1 : (((1 : ℕ) : ℝ) * 80000) / ((n : ℝ) * ε ^ 2) = ((1 / 20 : ℝ) ^ 2) ^ 2 := by
      dsimp [n, ε]; norm_num
    rw [h1, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  have hcomb := corollary_dpNormEc_dp_and_utility Nat.zero_lt_one loss (fun _ ↦ 1) hloss S
    (f_inf := 0) (L := 1) (α := α) (β := β) (γ := γ) (ε := ε) (δ := δ)
    hf_assm (by dsimp [α]; norm_num) hε hδ0 hδ1 hε_log x₀ g₀ K
    (by rw [hL_max]; norm_num)
    (by rw [hR]; norm_num)
    (by rw [hΔ, hq, hR]; dsimp [K, α]; norm_num)
    (by rw [hΔ, hq]; dsimp [β, β₀]; norm_num)
    (by rw [hΔ, hq, hR, hL_max]; dsimp [γ, β₀]; norm_num)
  have hgrad_x0 : ‖gradient (finiteSumObj (fun i ↦ loss (S i))) x₀‖ = 10 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [hf_assm.gradient_finiteSumObj x₀]
    have hgi : ∀ i : Fin n, gradient (loss (S i)) x₀ = x₀ := fun i ↦ by
      have hS0 : loss (S i) = fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2 :=
        congrFun hf_S i
      rw [hS0, half_sub_norm_sq_gradient, sub_zero]
    simp_rw [hgi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      ← mul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
    dsimp [x₀]
    rw [norm_euclid_fin1_const]
    norm_num
  have hbound := hcomb.2
  rw [hΔ, hq_inv, hR, hL_max, hq] at hbound
  refine ⟨hσ_pos, hcomb.1, hbound.trans_lt ?_⟩
  rw [hgrad_x0]
  dsimp [K, α]
  norm_num

end UtilityAndWitness

end Papers.arxiv_2502_13482
