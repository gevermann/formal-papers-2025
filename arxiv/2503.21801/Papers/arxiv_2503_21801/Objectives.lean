module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Alex Lamb, John Langford,
   "Efficient Joint Prediction of Multiple Future Tokens", arXiv:2503.21801,
   https://arxiv.org/abs/2503.21801. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Multi-Token Prediction (JTP) Objectives and Chain-Rule Recovery

Formalization of Sections 2.1 and 4.2 of Kwangjun Ahn, Alex Lamb, and John Langford,
*Efficient Joint Prediction of Multiple Future Tokens* (`arXiv:2503.21801`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2503_21801.JTPPredictor`: a JTP head combining a next-token prediction head,
  a lightweight teacher-forced `Fetch` refinement module, and a multi-token prediction head.
* `Papers.arxiv_2503_21801.ntpLoss`, `nextTokenLoss`, `mtpStepLoss`, `mtpLoss`, `trainingLoss`:
  the next-token, multi-token, and combined training objectives (`main.tex:181-225`, Eq. (1)).
* `Papers.arxiv_2503_21801.jointWindowPMF`: the joint distribution over `(D + 1)` future tokens
  induced by a JTP predictor via the probability chain rule.
* `Papers.arxiv_2503_21801.expectedWindowJTPLoss`: expected per-position combined JTP loss under
  a target window distribution.

## Main results

* `Papers.arxiv_2503_21801.card_jointWindow`: naive joint modeling of `D` future tokens over
  vocabulary `V` has support size `|V| ^ D` (`main.tex:205`).
* `Papers.arxiv_2503_21801.jointWindowPMF_apply`: exact chain-rule factorization of
  `jointWindowPMF` into the NTP head and `D` teacher-forced `Fetch` conditional distributions.
* `Papers.arxiv_2503_21801.neg_log_jointWindowPMF_eq_ntp_add_mtp`: the joint negative
  log-likelihood equals `ntpLoss + D * mtpLoss`.
* `Papers.arxiv_2503_21801.expectedWindowJTPLoss_ge_weightedEntropy` and
  `expectedWindowJTPLoss_eq_weightedEntropy_iff`: for any weighting `λ > 0`, expected combined JTP
  loss is bounded below by the weighted chain-rule entropy lower bound, with equality iff the JTP
  predictor recovers the exact conditional joint distribution `P` (short-horizon belief state
  recovery, `main.tex:466-468`).
-/

public section

namespace Papers.arxiv_2503_21801

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-- A joint multi-token prediction (JTP) architecture operating on vocabulary `V` and hidden
representation space `H` (`main.tex:186, 217-225`). -/
@[ext]
structure JTPPredictor (V H : Type*) where
  /-- Standard next-token output head mapping a hidden state to a token distribution. -/
  ntpHead : H → PMF V
  /-- Lightweight `Fetch` module refining hidden state `h` using `i` teacher-forced tokens. -/
  fetch : (i : ℕ) → H → (Fin i → V) → H
  /-- Multi-token output head mapping the refined state produced by `fetch` to a distribution. -/
  mtpHead : H → PMF V

/-- Extract the length-`i + 1` prefix `(w 0, ..., w i)` of a `(D + 1)`-token window `w`. -/
def windowPrefix {V : Type*} {D : ℕ} (w : Fin (D + 1) → V) (i : Fin D) : Fin (i.1 + 1) → V :=
  fun j ↦ w ⟨j.1, by omega⟩

/-- Pointwise evaluation of `windowPrefix`. -/
theorem windowPrefix_apply {V : Type*} {D : ℕ} (w : Fin (D + 1) → V) (i : Fin D)
    (j : Fin (i.1 + 1)) :
    windowPrefix w i j = w ⟨j.1, by omega⟩ := by rfl

/-- Per-position next-token prediction negative log-likelihood (`main.tex:186`):
`L_NTP(x | h) = -log head(h)[x]`. -/
noncomputable def ntpLoss {V H : Type*} (head : H → PMF V) (h : H) (x : V) : ℝ :=
  -Real.log (head h x).toReal

/-- Evaluation identity for `ntpLoss`. -/
theorem ntpLoss_apply {V H : Type*} (head : H → PMF V) (h : H) (x : V) :
    ntpLoss head h x = -Real.log (head h x).toReal := by rfl

/-- Sequence-averaged next-token prediction loss (`main.tex:181-183`). -/
noncomputable def nextTokenLoss {V H : Type*} {T : ℕ}
    (head : H → PMF V) (hs : Fin T → H) (xs : Fin T → V) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, ntpLoss head (hs t) (xs t)

/-- Per-step conditional multi-token prediction loss using `Fetch` (`main.tex:222-224`):
`L^i_MTP(x_{t+i} | h_{t-1}, x_{t:t+i-1}) = -log head_MTP(Fetch_{x_{t:t+i-1}}(h_{t-1}))[x_{t+i}]`. -/
noncomputable def mtpStepLoss {V H : Type*} (pred : JTPPredictor V H)
    (i : ℕ) (h : H) (pref : Fin i → V) (target : V) : ℝ :=
  -Real.log (pred.mtpHead (pred.fetch i h pref) target).toReal

/-- Per-position multi-token prediction loss over depth `D` (`main.tex:209-211`, Eq. (1)).
Here `w 0 = x_t` and `w (i + 1) = x_{t + i + 1}` for `i : Fin D`. -/
noncomputable def mtpLoss {V H : Type*} (pred : JTPPredictor V H) (D : ℕ)
    (h : H) (w : Fin (D + 1) → V) : ℝ :=
  (D : ℝ)⁻¹ * ∑ i : Fin D, mtpStepLoss pred (i.1 + 1) h (windowPrefix w i) (w i.succ)

/-- Combined JTP training objective over a sequence of `T` positions with balancing weight `lam`
(`main.tex:193-195`). -/
noncomputable def trainingLoss {V H : Type*} {T : ℕ} (pred : JTPPredictor V H)
    (D : ℕ) (lam : ℝ) (hs : Fin T → H) (windows : Fin T → Fin (D + 1) → V) : ℝ :=
  nextTokenLoss pred.ntpHead hs (fun t ↦ windows t 0) +
    lam * ((T : ℝ)⁻¹ * ∑ t : Fin T, mtpLoss pred D (hs t) (windows t))

/-- Naive joint modeling of `D` future tokens over vocabulary `V` has support size `|V| ^ D`
(`main.tex:205`). -/
theorem card_jointWindow (V : Type*) [Fintype V] (D : ℕ) :
    Fintype.card (Fin D → V) = Fintype.card V ^ D := by
  simp

/-- Relating natural-log next-token loss to base-2 `Cslib.Probability.PMF.surprisal`. -/
theorem ntpLoss_eq_log_two_mul_surprisal {V H : Type*} (head : H → PMF V) (h : H) (x : V) :
    ntpLoss head h x = Real.log 2 * surprisal (head h) x := by
  rw [ntpLoss, surprisal, Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- Next-token negative log-likelihood is nonnegative. -/
theorem ntpLoss_nonneg {V H : Type*} (head : H → PMF V) (h : H) (x : V) :
    0 ≤ ntpLoss head h x := by
  rw [ntpLoss_eq_log_two_mul_surprisal]
  exact mul_nonneg (Real.log_nonneg (by norm_num)) (surprisal_nonneg (head h) x)

/-- Relating per-step MTP loss to base-2 `Cslib.Probability.PMF.surprisal`. -/
theorem mtpStepLoss_eq_log_two_mul_surprisal {V H : Type*} (pred : JTPPredictor V H)
    (i : ℕ) (h : H) (pref : Fin i → V) (target : V) :
    mtpStepLoss pred i h pref target =
      Real.log 2 * surprisal (pred.mtpHead (pred.fetch i h pref)) target := by
  rw [mtpStepLoss, surprisal, Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- Per-step MTP loss is nonnegative. -/
theorem mtpStepLoss_nonneg {V H : Type*} (pred : JTPPredictor V H)
    (i : ℕ) (h : H) (pref : Fin i → V) (target : V) :
    0 ≤ mtpStepLoss pred i h pref target := by
  rw [mtpStepLoss_eq_log_two_mul_surprisal]
  exact mul_nonneg (Real.log_nonneg (by norm_num)) (surprisal_nonneg _ _)

/-- Per-position MTP loss is nonnegative. -/
theorem mtpLoss_nonneg {V H : Type*} (pred : JTPPredictor V H) (D : ℕ)
    (h : H) (w : Fin (D + 1) → V) :
    0 ≤ mtpLoss pred D h w := by
  unfold mtpLoss
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D)) ?_
  exact Finset.sum_nonneg fun i _ ↦
    mtpStepLoss_nonneg pred (i.1 + 1) h (windowPrefix w i) (w i.succ)

/-- The `(D + 1)`-token joint distribution over `(x_t, x_{t+1}, ..., x_{t+D})` induced by a JTP
predictor from hidden state `h` via the chain rule (`main.tex:155, 207-225, 466-468`). -/
noncomputable def jointWindowPMF {V H : Type*} (pred : JTPPredictor V H) :
    (D : ℕ) → H → PMF (Fin (D + 1) → V)
  | 0, h => (pred.ntpHead h).map (fun x _ ↦ x)
  | D + 1, h =>
    (jointWindowPMF pred D h).bind fun pref ↦
      (pred.mtpHead (pred.fetch (D + 1) h pref)).map (fun x ↦ Fin.snoc pref x)

private theorem snoc_eq_iff {V : Type*} {n : ℕ}
    (pref : Fin (n + 1) → V) (x : V) (w : Fin (n + 2) → V) :
    Fin.snoc pref x = w ↔ pref = Fin.init w ∧ x = w (Fin.last (n + 1)) := by
  constructor
  · intro h
    subst h
    exact ⟨by simp [Fin.init_snoc], by simp [Fin.snoc_last]⟩
  · rintro ⟨rfl, rfl⟩
    exact Fin.snoc_init_self w

/-- One-step recursion for evaluating `jointWindowPMF` at a window `w`. -/
theorem jointWindowPMF_succ_apply {V H : Type*} (pred : JTPPredictor V H) (D : ℕ) (h : H)
    (w : Fin (D + 2) → V) :
    jointWindowPMF pred (D + 1) h w =
      jointWindowPMF pred D h (Fin.init w) *
        pred.mtpHead (pred.fetch (D + 1) h (Fin.init w)) (w (Fin.last (D + 1))) := by
  classical
  change ((jointWindowPMF pred D h).bind fun pref ↦
    (pred.mtpHead (pred.fetch (D + 1) h pref)).map (fun x ↦ Fin.snoc pref x)) w = _
  rw [PMF.bind_apply]
  rw [tsum_eq_single (Fin.init w)]
  · congr 1
    rw [PMF.map_apply]
    rw [tsum_eq_single (w (Fin.last (D + 1)))]
    · simp [Fin.snoc_init_self]
    · intro x hx
      have hne : w ≠ Fin.snoc (Fin.init w) x := by
        intro heq
        exact hx ((snoc_eq_iff (Fin.init w) x w).mp heq.symm).2
      simp [hne]
  · intro pref hpref
    have hzero : ((pred.mtpHead (pred.fetch (D + 1) h pref)).map
        (fun x ↦ Fin.snoc pref x)) w = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro x
      have hne : w ≠ Fin.snoc pref x := by
        intro heq
        exact hpref ((snoc_eq_iff pref x w).mp heq.symm).1
      simp [hne]
    simp [hzero]

/-- Base case (`D = 0`) of `jointWindowPMF`. -/
theorem jointWindowPMF_zero_apply {V H : Type*} (pred : JTPPredictor V H) (h : H)
    (w : Fin 1 → V) :
    jointWindowPMF pred 0 h w = pred.ntpHead h (w 0) := by
  have hconst : (fun _ : Fin 1 ↦ w 0) = w := by
    funext i
    rw [Subsingleton.elim i 0]
  have hinj : Function.Injective (fun x : V ↦ (fun _ : Fin 1 ↦ x)) := by
    intro a b hab
    exact congrFun hab 0
  change ((pred.ntpHead h).map (fun x _ ↦ x)) w = _
  rw [← hconst]
  exact map_apply_of_injective (pred.ntpHead h) hinj (w 0)

/-- Exact chain-rule product factorization of `jointWindowPMF` (`main.tex:155, 207-225`). -/
theorem jointWindowPMF_apply {V H : Type*} (pred : JTPPredictor V H) (D : ℕ) (h : H)
    (w : Fin (D + 1) → V) :
    jointWindowPMF pred D h w =
      pred.ntpHead h (w 0) *
        ∏ i : Fin D, pred.mtpHead (pred.fetch (i.1 + 1) h (windowPrefix w i)) (w i.succ) := by
  induction D with
  | zero =>
    simp [jointWindowPMF_zero_apply]
  | succ D ih =>
    rw [jointWindowPMF_succ_apply, ih (Fin.init w), Fin.prod_univ_castSucc, ← mul_assoc]
    have hprod : (∏ i : Fin D, pred.mtpHead
          (pred.fetch (i.1 + 1) h (windowPrefix (Fin.init w) i)) ((Fin.init w) i.succ)) =
        ∏ i : Fin D, pred.mtpHead
          (pred.fetch (i.1 + 1) h (windowPrefix w i.castSucc)) (w i.castSucc.succ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpref : windowPrefix (Fin.init w) i = windowPrefix w i.castSucc := by
        funext j
        rfl
      rw [hpref]
      rfl
    have hlast : pred.mtpHead (pred.fetch (D + 1) h (Fin.init w)) (w (Fin.last (D + 1))) =
        pred.mtpHead (pred.fetch ((Fin.last D).1 + 1) h (windowPrefix w (Fin.last D)))
          (w (Fin.last D).succ) := by
      have hprefLast : Fin.init w = windowPrefix w (Fin.last D) := by
        funext j
        rfl
      rw [hprefLast]
      rfl
    rw [hprod, hlast]
    rfl

/-- Support characterization of `jointWindowPMF`: a window `w` is supported iff every chain-rule
factor assigns positive probability. -/
theorem mem_support_jointWindowPMF_iff {V H : Type*} (pred : JTPPredictor V H) (D : ℕ) (h : H)
    (w : Fin (D + 1) → V) :
    w ∈ (jointWindowPMF pred D h).support ↔
      w 0 ∈ (pred.ntpHead h).support ∧
        ∀ i : Fin D, w i.succ ∈ (pred.mtpHead (pred.fetch (i.1 + 1) h (windowPrefix w i))).support
    := by
  rw [PMF.mem_support_iff, jointWindowPMF_apply, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp [PMF.mem_support_iff]

/-- Exact identity equating joint negative log-likelihood to `ntpLoss + D * mtpLoss`
(`main.tex:209-225`). -/
theorem neg_log_jointWindowPMF_eq_ntp_add_mtp {V H : Type*} (pred : JTPPredictor V H)
    {D : ℕ} (hD : 0 < D) (h : H) {w : Fin (D + 1) → V}
    (hw : w ∈ (jointWindowPMF pred D h).support) :
    -Real.log (jointWindowPMF pred D h w).toReal =
      ntpLoss pred.ntpHead h (w 0) + (D : ℝ) * mtpLoss pred D h w := by
  obtain ⟨h0, hsteps⟩ := (mem_support_jointWindowPMF_iff pred D h w).mp hw
  have h0_pos : (pred.ntpHead h (w 0)).toReal ≠ 0 :=
    (ENNReal.toReal_pos h0 (PMF.apply_ne_top _ _)).ne'
  have hstep_pos : ∀ i : Fin D,
      (pred.mtpHead (pred.fetch (i.1 + 1) h (windowPrefix w i)) (w i.succ)).toReal ≠ 0 :=
    fun i ↦ (ENNReal.toReal_pos (hsteps i) (PMF.apply_ne_top _ _)).ne'
  have hprod_ne : (∏ i : Fin D,
      (pred.mtpHead (pred.fetch (i.1 + 1) h (windowPrefix w i)) (w i.succ)).toReal) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hstep_pos i
  rw [jointWindowPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_prod,
    Real.log_mul h0_pos hprod_ne, Real.log_prod (fun i _ ↦ hstep_pos i)]
  have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [ntpLoss, mtpLoss, mtpStepLoss, neg_add, Finset.sum_neg_distrib]
  field_simp [hDreal]

/-- Expected per-position combined JTP loss under a target conditional window distribution `P`
over `(D + 1)` future tokens (`main.tex:193-225`). -/
noncomputable def expectedWindowJTPLoss {V H : Type*} [Fintype V] (pred : JTPPredictor V H)
    (D : ℕ) (lam : ℝ) (h : H) (P : PMF (Fin (D + 1) → V)) : ℝ :=
  ∑ w : Fin (D + 1) → V, (P w).toReal * (ntpLoss pred.ntpHead h (w 0) + lam * mtpLoss pred D h w)

/-- Weighted chain-rule entropy lower bound (in nats) for the combined NTP + `λ` MTP objective on
a window distribution `P`. -/
noncomputable def weightedWindowEntropy {V : Type*} [Fintype V] (D : ℕ) (lam : ℝ)
    (P : PMF (Fin (D + 1) → V)) : ℝ :=
  Real.log 2 *
    (entropy (P.map fun w ↦ w 0) +
      (lam / (D : ℝ)) *
        ∑ i : Fin D, conditionalEntropy (P.map fun w ↦ (windowPrefix w i, w i.succ)))

/-- The exact excess expected cross-entropy over entropy for a single step `p` vs `q` (in nats). -/
private theorem expected_neg_log_sub_entropy {α : Type*} [Fintype α] {p q : PMF α}
    (hsupp : p.support ⊆ q.support) :
    (∑ a, (p a).toReal * (-Real.log (q a).toReal)) - Real.log 2 * entropy p =
      ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [entropy_eq_sum, mul_div_cancel₀ _ hlog2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hp : p a = 0
  · simp [hp, Real.negMulLog]
  · have hq : q a ≠ 0 := (PMF.mem_support_iff q a).mp (hsupp ((PMF.mem_support_iff p a).mpr hp))
    have hp' : (p a).toReal ≠ 0 := (ENNReal.toReal_pos hp (PMF.apply_ne_top _ _)).ne'
    have hq' : (q a).toReal ≠ 0 := (ENNReal.toReal_pos hq (PMF.apply_ne_top _ _)).ne'
    rw [Real.negMulLog, Real.log_div hp' hq']
    ring

/-- Decompose the expected NTP loss term as entropy plus KL divergence. -/
private theorem expected_ntpLoss_sub_entropy {V H : Type*} [Fintype V]
    (pred : JTPPredictor V H) (D : ℕ) (h : H) (P : PMF (Fin (D + 1) → V))
    (hsupp : (P.map fun w ↦ w 0).support ⊆ (pred.ntpHead h).support) :
    (∑ w : Fin (D + 1) → V, (P w).toReal * ntpLoss pred.ntpHead h (w 0)) -
      Real.log 2 * entropy (P.map fun w ↦ w 0) =
      ∑ x : V, ((P.map fun w ↦ w 0) x).toReal *
        Real.log (((P.map fun w ↦ w 0) x).toReal / (pred.ntpHead h x).toReal) := by
  have hpush : (∑ w : Fin (D + 1) → V, (P w).toReal * ntpLoss pred.ntpHead h (w 0)) =
      ∑ x : V, ((P.map fun w ↦ w 0) x).toReal * (-Real.log (pred.ntpHead h x).toReal) := by
    exact (sum_map_mul P (fun w ↦ w 0) (fun x ↦ -Real.log (pred.ntpHead h x).toReal)).symm
  rw [hpush]
  exact expected_neg_log_sub_entropy hsupp

/-- Support inclusion for the `i`-th step conditional distribution induced by joint support
inclusion `P.support ⊆ (jointWindowPMF pred D h).support`. -/
private theorem step_support_subset {V H : Type*} (pred : JTPPredictor V H) (D : ℕ) (h : H)
    {P : PMF (Fin (D + 1) → V)} (hsupp : P.support ⊆ (jointWindowPMF pred D h).support)
    (i : Fin D) (pref : Fin (i.1 + 1) → V)
    (hpref : pref ∈ ((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst).support) :
    (conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref).support ⊆
      (pred.mtpHead (pred.fetch (i.1 + 1) h pref)).support := by
  intro x hx
  have hpair : (pref, x) ∈ (P.map fun w ↦ (windowPrefix w i, w i.succ)).support :=
    (mem_support_conditionalSnd_iff _ pref hpref x).mp hx
  rw [PMF.support_map] at hpair
  rcases hpair with ⟨w, hwP, hwEq⟩
  have hprod := Prod.mk.inj hwEq
  have hwJoint := (mem_support_jointWindowPMF_iff pred D h w).mp (hsupp hwP)
  rw [← hprod.1, ← hprod.2]
  exact hwJoint.2 i

/-- Support inclusion for the initial token marginal `w 0`. -/
private theorem init_support_subset {V H : Type*} (pred : JTPPredictor V H) (D : ℕ) (h : H)
    {P : PMF (Fin (D + 1) → V)} (hsupp : P.support ⊆ (jointWindowPMF pred D h).support) :
    (P.map fun w ↦ w 0).support ⊆ (pred.ntpHead h).support := by
  intro x hx
  rw [PMF.support_map] at hx
  rcases hx with ⟨w, hwP, rfl⟩
  exact ((mem_support_jointWindowPMF_iff pred D h w).mp (hsupp hwP)).1

/-- Decompose expected `i`-th step MTP loss as conditional entropy plus expected conditional KL
divergence. -/
private theorem expected_mtpStepLoss_sub_condEntropy {V H : Type*} [Fintype V]
    (pred : JTPPredictor V H) (D : ℕ) (h : H) (P : PMF (Fin (D + 1) → V))
    (hsupp : P.support ⊆ (jointWindowPMF pred D h).support) (i : Fin D) :
    (∑ w : Fin (D + 1) → V,
        (P w).toReal * mtpStepLoss pred (i.1 + 1) h (windowPrefix w i) (w i.succ)) -
      Real.log 2 * conditionalEntropy (P.map fun w ↦ (windowPrefix w i, w i.succ)) =
      ∑ pref : Fin (i.1 + 1) → V,
        (((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref).toReal *
          ∑ x : V,
            (conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal *
              Real.log
                ((conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal /
                  (pred.mtpHead (pred.fetch (i.1 + 1) h pref) x).toReal) := by
  let joint := P.map fun w ↦ (windowPrefix w i, w i.succ)
  have h1 : (∑ w : Fin (D + 1) → V,
      (P w).toReal * mtpStepLoss pred (i.1 + 1) h (windowPrefix w i) (w i.succ)) =
      ∑ pair : (Fin (i.1 + 1) → V) × V,
        (joint pair).toReal *
          (-Real.log (pred.mtpHead (pred.fetch (i.1 + 1) h pair.1) pair.2).toReal) := by
    exact (sum_map_mul P (fun w ↦ (windowPrefix w i, w i.succ))
      (fun pair ↦ -Real.log (pred.mtpHead (pred.fetch (i.1 + 1) h pair.1) pair.2).toReal)).symm
  have h2 : (∑ pair : (Fin (i.1 + 1) → V) × V,
      (joint pair).toReal *
        (-Real.log (pred.mtpHead (pred.fetch (i.1 + 1) h pair.1) pair.2).toReal)) =
      ∑ pref : Fin (i.1 + 1) → V,
          ((joint.map Prod.fst) pref).toReal *
            ∑ x : V, (conditionalSnd joint pref x).toReal *
              (-Real.log (pred.mtpHead (pred.fetch (i.1 + 1) h pref) x).toReal) := by
    have hbind := bind_conditionalSnd joint
    conv_lhs => rw [← hbind]
    rw [sum_bind_mul]
    refine Finset.sum_congr rfl fun pref _ ↦ ?_
    congr 1
    exact sum_map_mul (conditionalSnd joint pref) (pref, ·)
      (fun pair ↦ -Real.log (pred.mtpHead (pred.fetch (i.1 + 1) h pair.1) pair.2).toReal)
  rw [h1, h2, conditionalEntropy_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun pref _ ↦ ?_
  by_cases hpref : ((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref = 0
  · change (((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref).toReal * _ -
      Real.log 2 * ((((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref).toReal * _) =
      (((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref).toReal * _
    rw [hpref]
    simp
  · have hmem : pref ∈ ((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst).support :=
      (PMF.mem_support_iff _ _).mpr hpref
    have hsub := step_support_subset pred D h hsupp i pref hmem
    have hstep := expected_neg_log_sub_entropy hsub
    dsimp only [joint]
    rw [mul_left_comm (Real.log 2), ← mul_sub, hstep]

/-- Exact KL-divergence decomposition of expected JTP loss minus the weighted chain-rule entropy
lower bound. -/
private theorem expectedWindowJTPLoss_sub_weightedEntropy {V H : Type*} [Fintype V]
    (pred : JTPPredictor V H) (D : ℕ) (lam : ℝ) (h : H)
    (P : PMF (Fin (D + 1) → V)) (hsupp : P.support ⊆ (jointWindowPMF pred D h).support) :
    expectedWindowJTPLoss pred D lam h P - weightedWindowEntropy D lam P =
      (∑ x : V, ((P.map fun w ↦ w 0) x).toReal *
          Real.log (((P.map fun w ↦ w 0) x).toReal / (pred.ntpHead h x).toReal)) +
        (lam / (D : ℝ)) *
          ∑ i : Fin D,
            ∑ pref : Fin (i.1 + 1) → V,
              (((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref).toReal *
                ∑ x : V,
                  (conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal *
                    Real.log
                      ((conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal /
                        (pred.mtpHead (pred.fetch (i.1 + 1) h pref) x).toReal) := by
  have hexpand : expectedWindowJTPLoss pred D lam h P =
      (∑ w : Fin (D + 1) → V, (P w).toReal * ntpLoss pred.ntpHead h (w 0)) +
        (lam / (D : ℝ)) *
          ∑ i : Fin D, ∑ w : Fin (D + 1) → V,
            (P w).toReal * mtpStepLoss pred (i.1 + 1) h (windowPrefix w i) (w i.succ) := by
    unfold expectedWindowJTPLoss mtpLoss
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    calc
      ∑ w : Fin (D + 1) → V,
          (P w).toReal *
            (lam * ((D : ℝ)⁻¹ * ∑ i : Fin D,
              mtpStepLoss pred (i.1 + 1) h (windowPrefix w i) (w i.succ)))
          = ∑ w : Fin (D + 1) → V, ∑ i : Fin D,
              (lam / (D : ℝ)) *
                ((P w).toReal * mtpStepLoss pred (i.1 + 1) h (windowPrefix w i) (w i.succ)) := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ i : Fin D, ∑ w : Fin (D + 1) → V,
            (lam / (D : ℝ)) *
              ((P w).toReal * mtpStepLoss pred (i.1 + 1) h (windowPrefix w i) (w i.succ)) :=
            Finset.sum_comm
      _ = (lam / (D : ℝ)) * ∑ i : Fin D, ∑ w : Fin (D + 1) → V,
            (P w).toReal * mtpStepLoss pred (i.1 + 1) h (windowPrefix w i) (w i.succ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hexpand, weightedWindowEntropy, mul_add]
  have hntp := expected_ntpLoss_sub_entropy pred D h P (init_support_subset pred D h hsupp)
  have hmtp : (lam / (D : ℝ)) *
      (∑ i : Fin D, ∑ w : Fin (D + 1) → V,
          (P w).toReal * mtpStepLoss pred (i.1 + 1) h (windowPrefix w i) (w i.succ)) -
      Real.log 2 * ((lam / (D : ℝ)) *
        ∑ i : Fin D, conditionalEntropy (P.map fun w ↦ (windowPrefix w i, w i.succ))) =
      (lam / (D : ℝ)) *
        ∑ i : Fin D,
          ∑ pref : Fin (i.1 + 1) → V,
            (((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref).toReal *
              ∑ x : V,
                (conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal *
                  Real.log
                    ((conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal /
                      (pred.mtpHead (pred.fetch (i.1 + 1) h pref) x).toReal) := by
    rw [mul_left_comm (Real.log 2), ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact expected_mtpStepLoss_sub_condEntropy pred D h P hsupp i
  linarith

/-- **Gibbs Lower Bound for Expected JTP Loss** (Sections 2.1 & 4.2, `main.tex:193-225, 466-468`):
for any balancing weight `λ ≥ 0` and horizon `D`, expected combined JTP loss is bounded below by
the weighted chain-rule entropy of the target window distribution `P`. -/
theorem expectedWindowJTPLoss_ge_weightedEntropy {V H : Type*} [Fintype V]
    (pred : JTPPredictor V H) (D : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (h : H)
    (P : PMF (Fin (D + 1) → V)) (hsupp : P.support ⊆ (jointWindowPMF pred D h).support) :
    weightedWindowEntropy D lam P ≤ expectedWindowJTPLoss pred D lam h P := by
  rw [← sub_nonneg, expectedWindowJTPLoss_sub_weightedEntropy pred D lam h P hsupp]
  refine add_nonneg (sum_mul_log_div_nonneg (init_support_subset pred D h hsupp)) ?_
  refine mul_nonneg (div_nonneg hlam (Nat.cast_nonneg D)) ?_
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun pref _ ↦ ?_
  by_cases hpref : ((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref = 0
  · simp [hpref]
  · refine mul_nonneg ENNReal.toReal_nonneg ?_
    exact sum_mul_log_div_nonneg
      (step_support_subset pred D h hsupp i pref ((PMF.mem_support_iff _ _).mpr hpref))

/-- Helper: matching initial marginal and every step conditional recovers the full joint
distribution `P` via `jointWindowPMF`. -/
private theorem jointWindowPMF_eq_of_conditionals {V H : Type*} (pred : JTPPredictor V H) :
    ∀ (D : ℕ) (h : H) (P : PMF (Fin (D + 1) → V)),
      pred.ntpHead h = (P.map fun w ↦ w 0) →
      (∀ (i : Fin D) (pref : Fin (i.1 + 1) → V),
        pref ∈ ((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst).support →
        pred.mtpHead (pred.fetch (i.1 + 1) h pref) =
          conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref) →
      jointWindowPMF pred D h = P
  | 0, h, P, h0, _ => by
    ext w
    rw [jointWindowPMF_zero_apply, h0]
    have hconst : (fun x : V ↦ (fun _ : Fin 1 ↦ x)) (w 0) = w := by
      funext i
      rw [Subsingleton.elim i 0]
    have hinj : Function.Injective (fun w' : Fin 1 → V ↦ w' 0) := by
      intro a b hab
      funext i
      rw [Subsingleton.elim i 0]
      exact hab
    exact map_apply_of_injective P hinj w
  | D + 1, h, P, h0, hsteps => by
    let Pinit : PMF (Fin (D + 1) → V) := P.map Fin.init
    have h0init : pred.ntpHead h = (Pinit.map fun w ↦ w 0) := by
      rw [h0, PMF.map_comp]
      rfl
    have hstepsInit : ∀ (i : Fin D) (pref : Fin (i.1 + 1) → V),
        pref ∈ ((Pinit.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst).support →
        pred.mtpHead (pred.fetch (i.1 + 1) h pref) =
          conditionalSnd (Pinit.map fun w ↦ (windowPrefix w i, w i.succ)) pref := by
      intro i pref hpref
      have hmap : (Pinit.map fun w ↦ (windowPrefix w i, w i.succ)) =
          (P.map fun w ↦ (windowPrefix w i.castSucc, w i.castSucc.succ)) := by
        rw [PMF.map_comp]
        rfl
      rw [hmap] at hpref ⊢
      exact hsteps i.castSucc pref hpref
    have ih := jointWindowPMF_eq_of_conditionals pred D h Pinit h0init hstepsInit
    let jointLast := P.map fun w ↦ (Fin.init w, w (Fin.last (D + 1)))
    have hlastMap : jointLast = P.map fun w ↦
        (windowPrefix w (Fin.last D), w (Fin.last D).succ) := by
      congr 1
    have hfst : jointLast.map Prod.fst = Pinit := by
      rw [PMF.map_comp]
      rfl
    have hstepLast : ∀ pref ∈ Pinit.support,
        pred.mtpHead (pred.fetch (D + 1) h pref) = conditionalSnd jointLast pref := by
      intro pref hpref
      rw [hlastMap]
      have hmem : pref ∈ ((P.map fun w ↦
          (windowPrefix w (Fin.last D), w (Fin.last D).succ)).map Prod.fst).support := by
        rw [← hlastMap]
        exact hfst.symm ▸ hpref
      exact hsteps (Fin.last D) pref hmem
    have hrecon : Pinit.bind (fun pref ↦
        (conditionalSnd jointLast pref).map (fun x ↦ Fin.snoc (α := fun _ ↦ V) pref x)) = P := by
      have hbc := bind_conditionalSnd jointLast
      have hsnoc : jointLast.map (fun pair ↦ Fin.snoc (α := fun _ ↦ V) pair.1 pair.2) = P := by
        rw [PMF.map_comp]
        have hfn : (fun pair : (Fin (D + 1) → V) × V ↦ Fin.snoc (α := fun _ ↦ V) pair.1 pair.2) ∘
            (fun w : Fin (D + 2) → V ↦ (Fin.init w, w (Fin.last (D + 1)))) = id := by
          funext w
          exact Fin.snoc_init_self w
        rw [hfn, PMF.map_id]
      conv_rhs => rw [← hsnoc, ← hbc, hfst, PMF.map_bind]
      congr 1
      funext pref
      rw [PMF.map_comp]
      rfl
    change (jointWindowPMF pred D h).bind (fun pref ↦
      (pred.mtpHead (pred.fetch (D + 1) h pref)).map
        (fun x ↦ Fin.snoc (α := fun _ ↦ V) pref x)) = P
    rw [ih, ← hrecon]
    exact bind_congr_on_support Pinit _ _ fun pref hpref ↦ by rw [hstepLast pref hpref]

/-- Marginalizing out the last token of `jointWindowPMF pred (D + 1) h` yields
`jointWindowPMF pred D h`. -/
private theorem jointWindowPMF_map_init {V H : Type*} (pred : JTPPredictor V H) (D : ℕ) (h : H) :
    (jointWindowPMF pred (D + 1) h).map Fin.init = jointWindowPMF pred D h := by
  change ((jointWindowPMF pred D h).bind fun pref ↦
    (pred.mtpHead (pred.fetch (D + 1) h pref)).map
      (fun x ↦ Fin.snoc (α := fun _ ↦ V) pref x)).map Fin.init = _
  rw [PMF.map_bind]
  have hconst : ∀ pref : Fin (D + 1) → V,
      ((pred.mtpHead (pred.fetch (D + 1) h pref)).map
        (fun x ↦ Fin.snoc (α := fun _ ↦ V) pref x)).map Fin.init = PMF.pure pref := by
    intro pref
    rw [PMF.map_comp]
    have hfn : Fin.init ∘ (fun x : V ↦ Fin.snoc (α := fun _ ↦ V) pref x) = Function.const V pref
        := by
      funext x
      simp [Fin.init_snoc]
    rw [hfn, PMF.map_const]
  simp_rw [hconst]
  exact PMF.bind_pure _

/-- The initial-token marginal of `jointWindowPMF pred D h` is `pred.ntpHead h`. -/
private theorem jointWindowPMF_map_zero {V H : Type*} (pred : JTPPredictor V H) (D : ℕ) (h : H) :
    (jointWindowPMF pred D h).map (fun w ↦ w 0) = pred.ntpHead h := by
  induction D with
  | zero =>
    change ((pred.ntpHead h).map (fun x (_ : Fin 1) ↦ x)).map (fun w : Fin 1 → V ↦ w 0) =
      pred.ntpHead h
    rw [PMF.map_comp]
    exact PMF.map_id (pred.ntpHead h)
  | succ D ih =>
    have hcomp : (jointWindowPMF pred (D + 1) h).map (fun w ↦ w 0) =
        ((jointWindowPMF pred (D + 1) h).map Fin.init).map (fun w ↦ w 0) := by
      rw [PMF.map_comp]
      rfl
    rw [hcomp, jointWindowPMF_map_init, ih]

/-- The joint distribution of prefix `windowPrefix w i` and next token `w i.succ` under
`jointWindowPMF pred D h` equals sampling `pref ~ jointWindowPMF pred i h` followed by
`pred.mtpHead (pred.fetch (i + 1) h pref)`. -/
private theorem jointWindowPMF_map_step {V H : Type*} (pred : JTPPredictor V H)
    (D : ℕ) (h : H) (i : Fin D) :
    (jointWindowPMF pred D h).map (fun w ↦ (windowPrefix w i, w i.succ)) =
      (jointWindowPMF pred i.1 h).bind fun pref ↦
        (pred.mtpHead (pred.fetch (i.1 + 1) h pref)).map (pref, ·) := by
  induction D with
  | zero =>
    exact Fin.elim0 i
  | succ D ih =>
    refine Fin.lastCases ?_ ?_ i
    · change ((jointWindowPMF pred D h).bind fun pref ↦
          (pred.mtpHead (pred.fetch (D + 1) h pref)).map
            (fun x ↦ Fin.snoc (α := fun _ ↦ V) pref x)).map
              (fun w ↦ (windowPrefix w (Fin.last D), w (Fin.last D).succ)) = _
      rw [PMF.map_bind]
      congr 1
      funext pref
      rw [PMF.map_comp]
      congr 1
      funext x
      apply Prod.ext
      · funext j
        change Fin.snoc (α := fun _ ↦ V) pref x j.castSucc = pref j
        simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last]
    · intro j
      have hcomp : (jointWindowPMF pred (D + 1) h).map
          (fun w ↦ (windowPrefix w j.castSucc, w j.castSucc.succ)) =
          ((jointWindowPMF pred (D + 1) h).map Fin.init).map
            (fun w ↦ (windowPrefix w j, w j.succ)) := by
        rw [PMF.map_comp]
        rfl
      rw [hcomp, jointWindowPMF_map_init]
      exact ih j

/-- **Short-Horizon Belief State Recovery Theorem** (Sections 2.1 & 4.2,
`main.tex:207-225, 466-468`): for any positive balancing weight `λ > 0` and horizon `D > 0`, a JTP
predictor achieves the exact entropy lower bound on expected combined JTP loss for a target window
distribution `P` **if and only if** its chain-rule joint distribution `jointWindowPMF pred D h`
equals `P`.

In particular, any hidden representation `h` minimizing the JTP objective carries full sufficient
information to sample from the exact `(D + 1)`-token conditional joint distribution `P`. -/
theorem expectedWindowJTPLoss_eq_weightedEntropy_iff {V H : Type*} [Fintype V]
    (pred : JTPPredictor V H) {D : ℕ} (hD : 0 < D) {lam : ℝ} (hlam : 0 < lam) (h : H)
    (P : PMF (Fin (D + 1) → V)) (hsupp : P.support ⊆ (jointWindowPMF pred D h).support) :
    expectedWindowJTPLoss pred D lam h P = weightedWindowEntropy D lam P ↔
      jointWindowPMF pred D h = P := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hcoefPos : 0 < lam / (D : ℝ) := div_pos hlam hDpos
  constructor
  · intro heq
    have hdiff := expectedWindowJTPLoss_sub_weightedEntropy pred D lam h P hsupp
    rw [heq, sub_self] at hdiff
    have hntpNonneg : 0 ≤ ∑ x : V, ((P.map fun w ↦ w 0) x).toReal *
        Real.log (((P.map fun w ↦ w 0) x).toReal / (pred.ntpHead h x).toReal) :=
      sum_mul_log_div_nonneg (init_support_subset pred D h hsupp)
    have hstepNonneg : ∀ i : Fin D, 0 ≤ ∑ pref : Fin (i.1 + 1) → V,
        (((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref).toReal *
          ∑ x : V,
            (conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal *
              Real.log
                ((conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal /
                  (pred.mtpHead (pred.fetch (i.1 + 1) h pref) x).toReal) := by
      intro i
      refine Finset.sum_nonneg fun pref _ ↦ ?_
      by_cases hpref : ((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref = 0
      · simp [hpref]
      · exact mul_nonneg ENNReal.toReal_nonneg (sum_mul_log_div_nonneg
          (step_support_subset pred D h hsupp i pref ((PMF.mem_support_iff _ _).mpr hpref)))
    have hmtpSumNonneg : 0 ≤ (lam / (D : ℝ)) * ∑ i : Fin D, _ :=
      mul_nonneg hcoefPos.le (Finset.sum_nonneg fun i _ ↦ hstepNonneg i)
    have hntpZero : ∑ x : V, ((P.map fun w ↦ w 0) x).toReal *
        Real.log (((P.map fun w ↦ w 0) x).toReal / (pred.ntpHead h x).toReal) = 0 := by
      linarith
    have hmtpZero : (lam / (D : ℝ)) * ∑ i : Fin D,
        ∑ pref : Fin (i.1 + 1) → V,
          (((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref).toReal *
            ∑ x : V,
              (conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal *
                Real.log
                  ((conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal /
                    (pred.mtpHead (pred.fetch (i.1 + 1) h pref) x).toReal) = 0 := by
      linarith
    have h0eq : pred.ntpHead h = P.map fun w ↦ w 0 :=
      ((sum_mul_log_div_eq_zero_iff (init_support_subset pred D h hsupp)).mp hntpZero).symm
    have hsumZero : ∑ i : Fin D,
        ∑ pref : Fin (i.1 + 1) → V,
          (((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref).toReal *
            ∑ x : V,
              (conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal *
                Real.log
                  ((conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal /
                    (pred.mtpHead (pred.fetch (i.1 + 1) h pref) x).toReal) = 0 :=
      (mul_eq_zero.mp hmtpZero).resolve_left hcoefPos.ne'
    have hstepsEq : ∀ (i : Fin D) (pref : Fin (i.1 + 1) → V),
        pref ∈ ((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst).support →
        pred.mtpHead (pred.fetch (i.1 + 1) h pref) =
          conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) pref := by
      intro i pref hpref
      have hiZero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hstepNonneg j)).mp
        hsumZero i (Finset.mem_univ i)
      have htermNonneg : ∀ p : Fin (i.1 + 1) → V,
          0 ≤ (((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) p).toReal *
            ∑ x : V,
              (conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) p x).toReal *
                Real.log
                  ((conditionalSnd (P.map fun w ↦ (windowPrefix w i, w i.succ)) p x).toReal /
                    (pred.mtpHead (pred.fetch (i.1 + 1) h p) x).toReal) := by
        intro p
        by_cases hp : ((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) p = 0
        · simp [hp]
        · exact mul_nonneg ENNReal.toReal_nonneg (sum_mul_log_div_nonneg
            (step_support_subset pred D h hsupp i p ((PMF.mem_support_iff _ _).mpr hp)))
      have hpZero := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ htermNonneg p)).mp
        hiZero pref (Finset.mem_univ pref)
      have hprefPos : (((P.map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst) pref).toReal ≠ 0
          := (ENNReal.toReal_pos hpref (PMF.apply_ne_top _ _)).ne'
      have hklZero := (mul_eq_zero.mp hpZero).resolve_left hprefPos
      exact ((sum_mul_log_div_eq_zero_iff
        (step_support_subset pred D h hsupp i pref hpref)).mp hklZero).symm
    exact jointWindowPMF_eq_of_conditionals pred D h P h0eq hstepsEq
  · intro hjoint
    rw [← sub_eq_zero, expectedWindowJTPLoss_sub_weightedEntropy pred D lam h P hsupp]
    subst hjoint
    have hfirstZero : ∑ x : V, (((jointWindowPMF pred D h).map fun w ↦ w 0) x).toReal *
        Real.log ((((jointWindowPMF pred D h).map fun w ↦ w 0) x).toReal /
          (pred.ntpHead h x).toReal) = 0 :=
      (sum_mul_log_div_eq_zero_iff (init_support_subset pred D h hsupp)).mpr
        (jointWindowPMF_map_zero pred D h)
    have hsecondZero : ∑ i : Fin D,
        ∑ pref : Fin (i.1 + 1) → V,
          ((((jointWindowPMF pred D h).map fun w ↦ (windowPrefix w i, w i.succ)).map Prod.fst)
            pref).toReal *
            ∑ x : V,
              (conditionalSnd ((jointWindowPMF pred D h).map
                fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal *
                Real.log
                  ((conditionalSnd ((jointWindowPMF pred D h).map
                    fun w ↦ (windowPrefix w i, w i.succ)) pref x).toReal /
                    (pred.mtpHead (pred.fetch (i.1 + 1) h pref) x).toReal) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun pref _ ↦ ?_
      rw [jointWindowPMF_map_step pred D h i, map_fst_bind_pair]
      by_cases hpref : jointWindowPMF pred i.1 h pref = 0
      · simp [hpref]
      · have hmem : pref ∈ (jointWindowPMF pred i.1 h).support :=
          (PMF.mem_support_iff _ _).mpr hpref
        rw [conditionalSnd_bind_pair _ _ pref hmem]
        have hself : ∑ x : V, (pred.mtpHead (pred.fetch (i.1 + 1) h pref) x).toReal *
            Real.log ((pred.mtpHead (pred.fetch (i.1 + 1) h pref) x).toReal /
              (pred.mtpHead (pred.fetch (i.1 + 1) h pref) x).toReal) = 0 :=
          (sum_mul_log_div_eq_zero_iff (subset_refl _)).mpr rfl
        rw [hself, mul_zero]
    rw [hfirstZero, hsecondZero, mul_zero, add_zero]

/-- Non-vacuity witness for `JTPPredictor` and `expectedWindowJTPLoss_eq_weightedEntropy_iff`
on a concrete binary alphabet `Fin 2` with nontrivial state space `Fin 2` and horizon `D = 2`. -/
theorem jtpPredictor_nonvacuity_witness :
    ∃ (pred : JTPPredictor (Fin 2) (Fin 2)) (h : Fin 2) (P : PMF (Fin 3 → Fin 2)),
      P = jointWindowPMF pred 2 h ∧
      P.support ⊆ (jointWindowPMF pred 2 h).support ∧
      expectedWindowJTPLoss pred 2 1 h P = weightedWindowEntropy 2 1 P ∧
      ∃ w₁ w₂ : Fin 3 → Fin 2, w₁ ≠ w₂ ∧ w₁ ∈ P.support ∧ w₂ ∈ P.support := by
  let pred : JTPPredictor (Fin 2) (Fin 2) :=
    { ntpHead := fun _ ↦ uniformOfFintype (Fin 2)
      fetch := fun _ h _ ↦ h
      mtpHead := fun _ ↦ uniformOfFintype (Fin 2) }
  let P := jointWindowPMF pred 2 0
  refine ⟨pred, 0, P, rfl, subset_refl _, ?_, fun _ ↦ 0, fun _ ↦ 1, ?_, ?_, ?_⟩
  · exact (expectedWindowJTPLoss_eq_weightedEntropy_iff pred (by norm_num) (by norm_num) 0 P
      (subset_refl _)).mpr rfl
  · intro heq
    have := congrFun heq 0
    exact absurd this (by decide)
  · rw [mem_support_jointWindowPMF_iff]
    exact ⟨by simp [pred], fun _ ↦ by simp [pred]⟩
  · rw [mem_support_jointWindowPMF_iff]
    exact ⟨by simp [pred], fun _ ↦ by simp [pred]⟩

end Papers.arxiv_2503_21801
