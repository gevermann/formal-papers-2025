module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09388.Concentration
public import Papers.arxiv_2507_09388.Likelihood

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact

/-! # Edge-DP Leave-One-Out Objective, Positive Link Derivative, and Gradient Difference
Leave-one-out negative log-likelihood, iterates, positive link derivative minimum,
Fubini split `edgeDatasetSplitEquiv`, and conditional LOO gradient difference. Errata: none. -/
public section
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal Matrix
namespace Papers.arxiv_2507_09388

/-- Under regular link assumptions, `deriv F x` is strictly positive everywhere. -/
lemma IsRegularLink.deriv_pos {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (x : ℝ) :
    0 < deriv F x := by
  refine lt_of_le_of_ne (hF.deriv_nonneg x) fun hz ↦ ?_
  have hmin : IsLocalMin (deriv F) x := Filter.Eventually.of_forall fun y ↦ hz ▸ hF.deriv_nonneg y
  have hdF := hF.contDiff.differentiable (by norm_num); have hpos (t) := (hF.range_open t).1.ne'
  have hd1 : deriv (fun t ↦ -Real.log (F t)) = -(deriv F / F) :=
    funext fun t ↦ ((hdF t).hasDerivAt.log (hpos t)).neg.deriv
  have hd2 := ((hF.contDiff.differentiable_deriv_two x).hasDerivAt.div (hdF x).hasDerivAt
    (hpos x)).neg.deriv; rw [← hd1, ← hz, hmin.deriv_eq_zero] at hd2
  simp only [zero_mul, sub_zero, zero_div, neg_zero] at hd2; linarith [hF.negLog_hess_pos x]
/-- For any regular link `F` and `R`, `deriv F` has a strictly positive minimum on `[-R, R]`. -/
theorem exists_pos_deriv_le_on_Icc {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (R : ℝ) :
    ∃ cF : ℝ, 0 < cF ∧ ∀ x : ℝ, |x| ≤ R → cF ≤ deriv F x := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by
    linarith [le_max_right R 0] : -max R 0 ≤ max R 0)) (hF.contDiff.continuous_deriv
    (by norm_num)).continuousOn
  exact ⟨deriv F x₀, hF.deriv_pos x₀, fun x hx ↦ hx₀ (abs_le.mp (hx.trans (le_max_left R 0)))⟩
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev IncPair (n : ℕ) (m : Fin n) := { e : Pair n // e.fst = m ∨ e.snd = m }
private lemma le_sq_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)
private lemma sq_le_abs {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 :=
  (sq_abs a).symm ▸ sq_le_sq' (by linarith [abs_nonneg a]) h
private lemma dite_zero_l {P : Prop} [Decidable P] {f : ¬ P → ℝ} (hp : ¬ P) :
    (if h : P then (0 : ℝ) else f h) = f hp := by split_ifs; rfl
private lemma eq_mkPair_mem {n : ℕ} {i m : Fin n} (him : i ≠ m) {e : Pair n}
    (hi : e.fst = i ∨ e.snd = i) (hm : e.fst = m ∨ e.snd = m) : e = mkPair him := by
  have hlt := e.lt; simp only [Pair.fst_def, Pair.snd_def] at hi hm hlt; rw [mkPair_def]
  split_ifs with h' <;> rcases hi with h1 | h1 <;> rcases hm with h2 | h2 <;> first
    | exact (him (h1.symm.trans h2)).elim | exact Subtype.ext (Prod.ext h1 h2)
    | exact Subtype.ext (Prod.ext h2 h1) | exact absurd (h2 ▸ h1 ▸ hlt) (not_lt.mpr h'.le)
    | exact absurd (h1 ▸ h2 ▸ hlt) h'
private lemma mkPair_mem {n : ℕ} {i j : Fin n} (h : i ≠ j) : ((mkPair h).fst = i ∨
    (mkPair h).snd = i) ∧ ((mkPair h).fst = j ∨ (mkPair h).snd = j) := by
  rw [mkPair_def]; split_ifs <;> simp
private lemma mkPair_lt {n : ℕ} {i j : Fin n} (h : i ≠ j) (l : i < j) :
    (mkPair h).1 = (i, j) := by rw [mkPair_def]; split_ifs; rfl
private lemma mkPair_gt {n : ℕ} {i j : Fin n} (h : i ≠ j) (l : j < i) :
    (mkPair h).1 = (j, i) := by
  rw [mkPair_def]; split_ifs with h' <;> [exact absurd l h'.asymm; rfl]
private lemma sum_incident_erase {n : ℕ} (m : Fin n) (g : Pair n → ℝ) : ∑ e ∈ univ.filter
    (fun e : Pair n ↦ e.fst = m ∨ e.snd = m), g e = ∑ j ∈ univ.erase m, if h : j = m then 0 else
    g (mkPair h) := by
  have hne (e : Pair n) : (if e.fst = m then e.snd else e.fst) ≠ m := by
    have := e.ne; split_ifs with h <;> [exact h ▸ this.symm; exact h]
  have hmem (e : Pair n) (hm : e.fst = m ∨ e.snd = m) :=
    eq_mkPair_mem (hne e) (by split_ifs <;> [exact .inr rfl; exact .inl rfl]) hm
  refine sum_bij' (fun e _ ↦ if e.fst = m then e.snd else e.fst) (fun j h ↦ mkPair
    (ne_of_mem_erase h)) (fun e _ ↦ mem_erase.mpr ⟨hne e, Finset.mem_univ _⟩) (fun j _ ↦
    mem_filter.mpr ⟨Finset.mem_univ _, (mkPair_mem _).2⟩) (fun e he ↦ (hmem e
    (mem_filter.mp he).2).symm) (fun j h ↦ ?_) fun e he ↦ (congrArg g (hmem e
    (mem_filter.mp he).2)).trans (dite_zero_l (f := fun h ↦ g (mkPair h)) (hne e)).symm
  rcases lt_or_gt_of_ne (ne_of_mem_erase h) with l | l <;>
    [simp [mkPair_lt _ l, l.ne]; simp [mkPair_gt _ l]]
private lemma sum_incident_one {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : ∑ e : Pair n,
    (if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0) = (n : ℝ) - 1 := by
  rw [← sum_filter, sum_incident_erase i, sum_congr rfl fun j h ↦ dite_zero_l (ne_of_mem_erase h)]
  simp [card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hn]
private lemma sum_subtype_inc {α : Type*} [AddCommMonoid α] {n : ℕ} (m : Fin n) (f : Pair n → α) :
    ∑ e : IncPair n m, f e.1 = ∑ e : Pair n, if e.fst = m ∨ e.snd = m then f e else 0 := by
  rw [← sum_filter]; exact (sum_subtype (univ.filter _) (fun _ ↦ by simp) f).symm
private lemma comp_inner_calc {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (u : Euc n) :
    ContDiff ℝ 2 (fun θ ↦ g (inner ℝ u θ)) ∧ ∀ θ, HasGradientAt (fun v ↦ g (inner ℝ u v))
      (deriv g (inner ℝ u θ) • u) θ ∧ TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
      (fun v ↦ g (inner ℝ u v)) θ = deriv (deriv g) (inner ℝ u θ) •
      Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp u) := by
  let L := innerSL ℝ u; have hc (k : ℝ → ℝ) {x} (hk : DifferentiableAt ℝ k (L x)) : HasFDerivAt
      (fun z ↦ k (L z)) (deriv k (L x) • L) x :=
    (hk.hasDerivAt.hasFDerivAt.comp x L.hasFDerivAt).congr_fderiv (by ext z; simp [mul_comm])
  have hfd (v) := hc g (hg.differentiable (by norm_num) (L v))
  refine ⟨hg.comp L.contDiff, fun θ ↦ ⟨hasGradientAt_iff_hasFDerivAt.mpr ((hfd θ).congr_fderiv
    (by ext z; simp [L])), ?_⟩⟩
  have hf2 := (hc (deriv g) (hg.differentiable_deriv_two (L θ))).smul_const L
  rw [show (fun v ↦ deriv g (L v) • L) = fderiv ℝ (fun v ↦ g (L v)) from funext fun v ↦
    (hfd v).fderiv.symm] at hf2
  ext i j; rw [TauCeti.hessianMatrix_apply]; change (fderiv ℝ (fderiv ℝ fun v ↦ g (L v)) θ
    (EuclideanSpace.basisFun (Fin n) ℝ j)) (EuclideanSpace.basisFun (Fin n) ℝ i) = _
  rw [hf2.fderiv]; simp only [Matrix.smul_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    L, innerSL_apply_apply, smul_eq_mul, Matrix.vecMulVec_apply, show ∀ k, inner ℝ u
    (EuclideanSpace.basisFun (Fin n) ℝ k) = u k from fun k ↦ by
    rw [real_inner_comm, EuclideanSpace.basisFun_inner]]; ring
/-- Leave-one-out negative log-likelihood $\mathcal{L}^{(m)}(v; Y)$. -/
noncomputable def edgeLOONegLogLik {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ
    (Fin n)) (Y : EdgeDataset n) (v : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ e : Pair n,
  if e.fst = m ∨ e.snd = m then p * (F (θs e.fst - θs e.snd) * pairLoss F true (inner ℝ
  (pairDiffVec e) v) + (1 - F (θs e.fst - θs e.snd)) * pairLoss F false (inner ℝ (pairDiffVec e)
  v)) else edgeTermLoss F (Y e) e v
lemma edgeLOONegLogLik_def {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs Y v) : edgeLOONegLogLik F
    p m θs Y v = ∑ e : Pair n, if e.fst = m ∨ e.snd = m then p * (F (θs e.fst - θs e.snd) *
    pairLoss F true (inner ℝ (pairDiffVec e) v) + (1 - F (θs e.fst - θs e.snd)) * pairLoss F
    false (inner ℝ (pairDiffVec e) v)) else edgeTermLoss F (Y e) e v := by rfl
/-- Scalar gradient coefficient of pair `e` in `edgeLOONegLogLik F p m θs Y` at `v`. -/
noncomputable def edgeLOOTermScore {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ
    (Fin n)) (Y : EdgeDataset n) (e : Pair n) (v : EuclideanSpace ℝ (Fin n)) : ℝ := if e.fst = m
  ∨ e.snd = m then p * (F (v e.fst - v e.snd) - F (θs e.fst - θs e.snd)) * (deriv F (v e.fst -
  v e.snd) / (F (v e.fst - v e.snd) * (1 - F (v e.fst - v e.snd)))) else edgeTermScore F (Y e) e v
lemma edgeLOOTermScore_def {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs Y e v) : edgeLOOTermScore F
    p m θs Y e v = if e.fst = m ∨ e.snd = m then p * (F (v e.fst - v e.snd) - F (θs e.fst -
    θs e.snd)) * (deriv F (v e.fst - v e.snd) / (F (v e.fst - v e.snd) * (1 - F (v e.fst -
    v e.snd)))) else edgeTermScore F (Y e) e v := by rfl
/-- Scalar Hessian weight of pair `e` in `edgeLOONegLogLik F p m θs Y` at `v`. -/
noncomputable def edgeLOOTermCurv {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ
    (Fin n)) (Y : EdgeDataset n) (e : Pair n) (v : EuclideanSpace ℝ (Fin n)) : ℝ := if e.fst = m
  ∨ e.snd = m then p * (F (θs e.fst - θs e.snd) * deriv (deriv (pairLoss F true)) (v e.fst -
  v e.snd) + (1 - F (θs e.fst - θs e.snd)) * deriv (deriv (pairLoss F false)) (v e.fst - v e.snd))
  else edgeTermCurv F (Y e) e v
lemma edgeLOOTermCurv_def {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs Y e v) : edgeLOOTermCurv F p
    m θs Y e v = if e.fst = m ∨ e.snd = m then p * (F (θs e.fst - θs e.snd) * deriv (deriv
    (pairLoss F true)) (v e.fst - v e.snd) + (1 - F (θs e.fst - θs e.snd)) * deriv (deriv
    (pairLoss F false)) (v e.fst - v e.snd)) else edgeTermCurv F (Y e) e v := by rfl
private noncomputable def looTerm {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs : Euc n)
    (Y : EdgeDataset n) (e : Pair n) (v : Euc n) : ℝ := if e.fst = m ∨ e.snd = m then p *
  (F (θs e.fst - θs e.snd) * pairLoss F true (inner ℝ (pairDiffVec e) v) + (1 - F (θs e.fst -
  θs e.snd)) * pairLoss F false (inner ℝ (pairDiffVec e) v)) else edgeTermLoss F (Y e) e v
private lemma looTerm_calc {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (p : ℝ)
    (m : Fin n) (θs : Euc n) (Y : EdgeDataset n) (e : Pair n) : ContDiff ℝ 2 (looTerm F p m θs Y
      e) ∧ ∀ v, HasGradientAt (looTerm F p m θs Y e) (edgeLOOTermScore F p m θs Y e v •
      pairDiffVec e) v ∧ TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
      (looTerm F p m θs Y e) v = edgeLOOTermCurv F p m θs Y e v •
      Matrix.vecMulVec (WithLp.ofLp (pairDiffVec e)) (WithLp.ofLp (pairDiffVec e)) := by
  by_cases hm : e.fst = m ∨ e.snd = m
  · let q := F (θs e.fst - θs e.snd); let ht := contDiff_pairLoss hF true; let hf :=
      contDiff_pairLoss hF false; let g (t) := p * (q * pairLoss F true t + (1 - q) * pairLoss F
      false t); obtain ⟨hc, hgc⟩ := comp_inner_calc (g := g) (contDiff_const.mul
      ((contDiff_const.mul ht).add (contDiff_const.mul hf))) (pairDiffVec e)
    rw [show looTerm F p m θs Y e = fun v ↦ g (inner ℝ (pairDiffVec e) v) from funext fun _ ↦
      ite_eq_left hm]; refine ⟨hc, fun v ↦ ?_⟩
    have hd1 : deriv g = fun x ↦ p * (q * deriv (pairLoss F true) x + (1 - q) * deriv (pairLoss
        F false) x) := funext fun x ↦ (((ht.differentiable (by norm_num) x).hasDerivAt.const_mul
      q).add ((hf.differentiable (by norm_num) x).hasDerivAt.const_mul (1 - q))).const_mul p
      |>.deriv
    have hsc : deriv g (v e.fst - v e.snd) = edgeLOOTermScore F p m θs Y e v := by
      rw [hd1]; dsimp only; rw [edgeLOOTermScore_def, ite_eq_left hm, deriv_pairLoss hF true,
        deriv_pairLoss hF false]; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, q]; ring
    have hcv : deriv (deriv g) (v e.fst - v e.snd) = edgeLOOTermCurv F p m θs Y e v := by
      rw [hd1, edgeLOOTermCurv_def, ite_eq_left hm]
      exact (((ht.differentiable_deriv_two _).hasDerivAt.const_mul q).add
        ((hf.differentiable_deriv_two _).hasDerivAt.const_mul (1 - q))).const_mul p |>.deriv
    simpa only [inner_pairDiffVec, hsc, hcv] using hgc v
  · rw [show looTerm F p m θs Y e = edgeTermLoss F (Y e) e from funext fun _ ↦ ite_eq_right hm]
    refine ⟨contDiff_edgeTermLoss hF (Y e) e, fun v ↦ ?_⟩
    rw [edgeLOOTermScore_def, ite_eq_right hm, edgeLOOTermCurv_def, ite_eq_right hm,
      show edgeTermLoss F (Y e) e = _ from funext (edgeTermLoss_def F (Y e) e)]
    have hp (b) := (comp_inner_calc (contDiff_pairLoss hF b) (pairDiffVec e)).2 v
    rw [inner_pairDiffVec] at hp; cases Y e <;> simp only [edgeTermScore_def, edgeTermCurv_def]
    · exact ⟨by simpa [hasGradientAt_iff_hasFDerivAt] using hasFDerivAt_const (0 : ℝ) v,
        by ext i j; simp [TauCeti.hessianMatrix_apply]⟩
    all_goals exact hp _
/-- `edgeLOONegLogLik F p m θs Y` is $C^2$. -/
theorem contDiff_edgeLOONegLogLik {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ (Fin n)) (Y : EdgeDataset n) :
    ContDiff ℝ 2 (edgeLOONegLogLik F p m θs Y) :=
  ContDiff.sum fun e _ ↦ (looTerm_calc hF p m θs Y e).1
/-- `edgeLOONegLogLik F p m θs Y` is convex on `Set.univ` for `0 ≤ p`. -/
theorem convexOn_edgeLOONegLogLik {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    {p : ℝ} (hp0 : 0 ≤ p) (m : Fin n) (θs : EuclideanSpace ℝ (Fin n)) (Y : EdgeDataset n) :
    ConvexOn ℝ Set.univ (edgeLOONegLogLik F p m θs Y) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [edgeLOONegLogLik_def,
    smul_eq_mul, mul_sum, ← sum_add_distrib]; refine sum_le_sum fun e _ ↦ ?_
  by_cases hm : e.fst = m ∨ e.snd = m
  · have hq := hF.range_open (θs e.fst - θs e.snd); have hc (c) := (convexOn_pairLoss hF c).2
      (Set.mem_univ (inner ℝ (pairDiffVec e) x)) (Set.mem_univ (inner ℝ (pairDiffVec e) y)) ha
      hb hab; simp only [hm, ↓reduceIte, smul_eq_mul, inner_add_right, inner_smul_right] at hc ⊢
    nlinarith only [mul_nonneg hp0 hq.1.le, mul_nonneg hp0 (sub_nonneg.mpr hq.2.le), hc true,
      hc false]
  · simp only [hm, ↓reduceIte]; exact (convexOn_edgeTermLoss hF (Y e) e).2 (Set.mem_univ x)
      (Set.mem_univ y) ha hb hab
/-- Exact gradient of `edgeLOONegLogLik F p m θs Y`. -/
theorem gradient_edgeLOONegLogLik {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ (Fin n)) (Y : EdgeDataset n)
    (v : EuclideanSpace ℝ (Fin n)) : gradient (edgeLOONegLogLik F p m θs Y) v =
      ∑ e : Pair n, edgeLOOTermScore F p m θs Y e v • pairDiffVec e := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_); rw [show edgeLOONegLogLik
    F p m θs Y = fun w ↦ ∑ e, looTerm F p m θs Y e w from rfl, map_sum]
  exact HasFDerivAt.fun_sum fun e _ ↦
    hasGradientAt_iff_hasFDerivAt.mp ((looTerm_calc hF p m θs Y e).2 v).1
/-- Coordinate `m` of `gradient (edgeLOONegLogLik F p m θs Y) v` equals the `j ≠ m` score sum. -/
theorem gradient_edgeLOONegLogLik_apply_self {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (v : EuclideanSpace ℝ (Fin n)) : gradient (edgeLOONegLogLik F p m θs Y)
    v m = p * ∑ j ∈ univ.erase m, (F (v m - v j) - F (θs m - θs j)) * (deriv F (v m - v j) /
      (F (v m - v j) * (1 - F (v m - v j)))) := by
  let S := edgeLOOTermScore F p m θs Y; have hfilt : ∑ e : Pair n, S e v * pairDiffVec e m =
      ∑ e ∈ univ.filter (fun e : Pair n ↦ e.fst = m ∨ e.snd = m), S e v * pairDiffVec e m := by
    refine (sum_filter_of_ne fun e _ hne ↦ ?_).symm; by_contra hm; apply hne
    rw [pairDiffVec_apply]; push Not at hm; simp only [Pair.fst_def, Pair.snd_def] at hm
    simp [hm.1.symm, hm.2.symm]
  rw [gradient_edgeLOONegLogLik hF p m θs Y v, show (∑ e : Pair n, S e v • pairDiffVec e) m =
    ∑ e : Pair n, S e v * pairDiffVec e m by simp, hfilt, sum_incident_erase, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_; have hjm := ne_of_mem_erase hj; dsimp [S]
  rw [dite_zero_l hjm, edgeLOOTermScore_def, ite_eq_left (mkPair_mem hjm).2, pairDiffVec_apply]
  rcases lt_or_gt_of_ne hjm with hlt | hlt
  · have h1 := hF.symm (v j - v m); have h2 := hF.symm (θs j - θs m)
    have hd := hF.deriv_neg (v m - v j); rw [neg_sub] at h1 h2 hd
    simp [mkPair_lt hjm hlt, hjm.symm, h1, h2, hd]; ring
  · simp [mkPair_gt hjm hlt, hjm.symm]; ring
/-- Coordinate sum of the leave-one-out gradient vanishes identically. -/
theorem sum_gradient_edgeLOONegLogLik_eq_zero {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, gradient (edgeLOONegLogLik F p m θs Y) v i = 0 := by
  rw [gradient_edgeLOONegLogLik hF p m θs Y v, show ∑ i : Fin n, (∑ e : Pair n,
    edgeLOOTermScore F p m θs Y e v • pairDiffVec e) i = ∑ i : Fin n, ∑ e : Pair n,
    edgeLOOTermScore F p m θs Y e v * pairDiffVec e i by simp, sum_comm]
  exact sum_eq_zero fun e _ ↦ by rw [← mul_sum, sum_pairDiffVec, mul_zero]
/-- Exact Hessian matrix of `edgeLOONegLogLik F p m θs Y` as a sum of rank-one terms. -/
theorem hessianMatrix_edgeLOONegLogLik {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (v : EuclideanSpace ℝ (Fin n)) : TauCeti.hessianMatrix
    (EuclideanSpace.basisFun (Fin n) ℝ) (edgeLOONegLogLik F p m θs Y) v = ∑ e : Pair n,
    edgeLOOTermCurv F p m θs Y e v • Matrix.vecMulVec (WithLp.ofLp (pairDiffVec e))
    (WithLp.ofLp (pairDiffVec e)) := by
  have hc (e) := (looTerm_calc hF p m θs Y e).1
  have h1 : fderiv ℝ (edgeLOONegLogLik F p m θs Y) = fun w ↦ ∑ e, fderiv ℝ (looTerm F p m θs Y e)
      w := funext fun w ↦ (HasFDerivAt.fun_sum fun e _ ↦
    ((hc e).differentiable (by norm_num) w).hasFDerivAt).fderiv
  have h2 := (HasFDerivAt.fun_sum (u := univ) fun e _ ↦ (((hc e).fderiv_right (m := (1 : ℕ))
    (by norm_num)).differentiable (by norm_num) v).hasFDerivAt).fderiv; rw [← h1] at h2
  rw [show TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (edgeLOONegLogLik F p m θs Y)
    v = ∑ e, TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (looTerm F p m θs Y e) v
    from by ext i j; simp [TauCeti.hessianMatrix_apply, h2, Matrix.sum_apply]]
  exact sum_congr rfl fun e _ ↦ ((looTerm_calc hF p m θs Y e).2 v).2
/-- Under `EdgeDegreeEvent`, Hessian of `edgeLOONegLogLik` is `≤ 4 * κ₂ * n * p * ‖u‖^2`. -/
theorem hessianMatrix_edgeLOONegLogLik_upper_of_edgeDegreeEvent {n : ℕ} {F : ℝ → ℝ}
    {κ₁ κ₂ p : ℝ} (hF : IsRegularLink F κ₁ κ₂) (hn : 2 ≤ n) (hp0 : 0 ≤ p) (m : Fin n)
    (θs : EuclideanSpace ℝ (Fin n)) {Y : EdgeDataset n} (hdeg : EdgeDegreeEvent p Y)
    (v u : EuclideanSpace ℝ (Fin n)) : inner ℝ u (Matrix.toEuclideanLin (TauCeti.hessianMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ) (edgeLOONegLogLik F p m θs Y) v) u) ≤
      4 * κ₂ * (n : ℝ) * p * ‖u‖ ^ 2 := by
  let c := edgeLOOTermCurv F p m θs Y; have hrank (x : Euc n) : inner ℝ u (Matrix.toEuclideanLin
      (Matrix.vecMulVec (WithLp.ofLp x) (WithLp.ofLp x)) u) = (inner ℝ x u) ^ 2 := by
    have h := congr_arg (Matrix.toEuclideanLin · u) (InnerProductSpace.symm_toEuclideanLin_rankOne
      x x); simp only [LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, star_trivial] at h
    rw [← h, real_inner_smul_right, real_inner_comm u x, sq]
  rw [hessianMatrix_edgeLOONegLogLik hF p m θs Y v, map_sum, LinearMap.sum_apply, inner_sum]
  simp_rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, hrank, inner_pairDiffVec]
  have hcurv (e : Pair n) : 0 ≤ c e v ∧ c e v ≤ if e.fst = m ∨ e.snd = m then p * κ₂ else if
      Y e ≠ .unobserved then κ₂ else 0 := by
    dsimp [c]; rw [edgeLOOTermCurv_def]; by_cases hm : e.fst = m ∨ e.snd = m
    · have hq := hF.range_open (θs e.fst - θs e.snd); have ht := deriv2_pairLoss_bounds hF true
        (v e.fst - v e.snd); have hf := deriv2_pairLoss_bounds hF false (v e.fst - v e.snd)
      rw [ite_eq_left hm, ite_eq_left hm]; exact ⟨mul_nonneg hp0 (by nlinarith only [hq.1, hq.2,
        ht.1, hf.1]), mul_le_mul_of_nonneg_left (by nlinarith only [hq.1, hq.2, ht.2, hf.2]) hp0⟩
    · rw [ite_eq_right hm, ite_eq_right hm]; by_cases ho : Y e = .unobserved
      · simp [edgeTermCurv_def, ho]
      · rw [ite_eq_left ho]; exact edgeTermCurv_bounds hF _ e v
  have hsplit : ∑ e : Pair n, c e v * (u e.fst - u e.snd) ^ 2 ≤ 2 * ∑ i : Fin n, u i ^ 2 *
      ∑ e : Pair n, (if e.fst = i ∨ e.snd = i then c e v else 0) := by
    refine (sum_le_sum (g := fun e ↦ 2 * c e v * (u e.fst ^ 2 + u e.snd ^ 2)) fun e _ ↦ by
      nlinarith only [(hcurv e).1, sq_nonneg (u e.fst + u e.snd)]).trans_eq ?_
    have hi (e : Pair n) : ∑ i : Fin n, (if e.fst = i ∨ e.snd = i then u i ^ 2 else 0) =
        u e.fst ^ 2 + u e.snd ^ 2 := by
      simp_rw [show ∀ i : Fin n, (if e.fst = i ∨ e.snd = i then u i ^ 2 else 0) = (if e.fst = i
        then u i ^ 2 else 0) + (if e.snd = i then u i ^ 2 else 0) from fun i ↦ by
        have := e.ne; split_ifs <;> simp_all]; simp [sum_add_distrib]
    simp_rw [← hi, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ ↦ sum_congr rfl
      fun e _ ↦ by split_ifs <;> ring
  have hrow (i : Fin n) : ∑ e : Pair n, (if e.fst = i ∨ e.snd = i then c e v else 0) ≤
      2 * κ₂ * (n : ℝ) * p := by
    have hκ₂ := hF.κ₂_pos.le; have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpn : p ≤ (n : ℝ) * p / 2 := by nlinarith only [hp0, hn2]
    by_cases him : i = m
    · subst him; refine (sum_le_sum (g := fun e ↦ p * κ₂ * (if e.fst = i ∨ e.snd = i then (1 : ℝ)
        else 0)) fun e _ ↦ ?_).trans (by
        rw [← mul_sum, sum_incident_one (by omega) i]; nlinarith only [mul_nonneg hp0 hκ₂, hn2])
      by_cases he : e.fst = i ∨ e.snd = i <;> [simpa only [he, ↓reduceIte, mul_one] using
        (hcurv e).2; rw [ite_eq_right he, ite_eq_right he, mul_zero]]
    · have hdi := (edgeDegreeEvent_iff.mp hdeg i).2
      refine (sum_le_sum (g := fun e ↦ κ₂ * (if (e.fst = i ∨ e.snd = i) ∧ Y e ≠ .unobserved then
          (1 : ℝ) else 0) + (if e = mkPair him then p * κ₂ else 0)) fun e _ ↦ ?_).trans (by
        rw [sum_add_distrib, ← mul_sum, ← edgeDegree_def, sum_ite_eq' univ (mkPair him),
          ite_eq_left (Finset.mem_univ _)]; nlinarith only [hp0, hκ₂, hpn, hdi])
      by_cases hi : e.fst = i ∨ e.snd = i
      · have h2 := (hcurv e).2; rw [ite_eq_left hi]; by_cases hm : e.fst = m ∨ e.snd = m
        · rw [ite_eq_left hm] at h2; rw [ite_eq_left (eq_mkPair_mem him hi hm)]
          exact h2.trans (le_add_of_nonneg_left (by positivity))
        · rw [ite_eq_right hm] at h2; by_cases ho : Y e = .unobserved
          · rw [ite_eq_right (not_not.mpr ho)] at h2; exact h2.trans (by positivity)
          · rw [ite_eq_left ho] at h2; rw [ite_eq_left ⟨hi, ho⟩, mul_one]
            exact h2.trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hi]; positivity
  refine hsplit.trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (hrow i) (sq_nonneg _)) (by norm_num)).trans_eq ?_)
  rw [← sum_mul, ← EuclideanSpace.real_norm_sq_eq]; ring
/-- `t`-th iterate of perturbed regularized GD on `edgeLOONegLogLik F p m θs Y` from `θs`. -/
noncomputable def edgeLOOGDIter {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ
    (Fin n)) (Y : EdgeDataset n) (γ η : ℝ) (w : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) := perturbedGDIter (edgeLOONegLogLik F p m θs Y) γ η w θs t
lemma edgeLOOGDIter_def {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs Y γ η w t) : edgeLOOGDIter F
    p m θs Y γ η w t = perturbedGDIter (edgeLOONegLogLik F p m θs Y) γ η w θs t := by rfl
@[simp] lemma edgeLOOGDIter_zero {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs Y γ η w) :
    edgeLOOGDIter F p m θs Y γ η w 0 = θs := by rw [edgeLOOGDIter_def, perturbedGDIter_zero]
lemma edgeLOOGDIter_succ {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs Y γ η w t) : edgeLOOGDIter F
    p m θs Y γ η w (t + 1) = perturbedGDStep (edgeLOONegLogLik F p m θs Y) γ η w
    (edgeLOOGDIter F p m θs Y γ η w t) := by simp only [edgeLOOGDIter_def, perturbedGDIter_succ]
/-- Coordinate sum bound `|∑ i, θ^{(m), t}_i| ≤ |∑ i, w_i| / γ` for `edgeLOOGDIter`. -/
theorem abs_sum_edgeLOOGDIter_le {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (p : ℝ) (m : Fin n) {θs : EuclideanSpace ℝ (Fin n)} (hθs : ∑ i : Fin n, θs i = 0)
    (Y : EdgeDataset n) {γ η : ℝ} (hγ : 0 < γ) (hη0 : 0 ≤ η) (hηγ : η * γ ≤ 1)
    (w : EuclideanSpace ℝ (Fin n)) (t : ℕ) : |∑ i : Fin n, edgeLOOGDIter F p m θs Y γ η w t i| ≤
      |∑ i : Fin n, w i| / γ := edgeLOOGDIter_def F p m θs Y γ η w t ▸
  abs_sum_perturbedGDIter_le (fun v ↦ sum_gradient_edgeLOONegLogLik_eq_zero hF p m θs Y v)
    hγ hη0 hηγ hθs t
/-- For fixed dataset `Y`, `w ↦ edgeLOOGDIter F p m θs Y γ η w t` is continuous. -/
theorem continuous_edgeLOOGDIter_noise {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (γ η : ℝ) (t : ℕ) : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
      edgeLOOGDIter F p m θs Y γ η w t) := by
  have hg := (contDiff_edgeLOONegLogLik hF p m θs Y).continuous_gradient (by norm_num)
  induction t with | zero => simpa using continuous_const | succ t ih =>
    simp_rw [edgeLOOGDIter_succ, perturbedGDStep_def]
    exact ih.sub (((hg.comp ih).add (ih.const_smul γ)).add continuous_id |>.const_smul η)
/-- Edge observations on pairs incident to item `m`. -/
abbrev EdgeIn (n : ℕ) (m : Fin n) : Type := { e : Pair n // e.fst = m ∨ e.snd = m } → EdgeObs
/-- Edge observations on pairs not incident to item `m`. -/
abbrev EdgeOut (n : ℕ) (m : Fin n) : Type := { e : Pair n // ¬ (e.fst = m ∨ e.snd = m) } → EdgeObs
/-- Measurable equivalence splitting `EdgeDataset n` into incident and non-incident edges. -/
def edgeDatasetSplitEquiv {n : ℕ} (m : Fin n) : EdgeDataset n ≃ᵐ EdgeIn n m × EdgeOut n m :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ EdgeObs) (fun e : Pair n ↦ e.fst = m ∨ e.snd = m)
lemma edgeDatasetSplitEquiv_def {n : ℕ} (m : Fin n) : edgeDatasetSplitEquiv m =
    MeasurableEquiv.piEquivPiSubtypeProd _ (fun e : Pair n ↦ e.fst = m ∨ e.snd = m) := by rfl
/-- Product distribution on pairs incident to `m`. -/
noncomputable def edgeInMeasure {n : ℕ} (p : ℝ) (ρ : Fin n → Fin n → ℝ) (m : Fin n) :
    Measure (EdgeIn n m) := Measure.pi fun e ↦ edgePairLaw p (ρ e.1.fst e.1.snd)
lemma edgeInMeasure_def {n : ℕ} (p : ℝ) (ρ : Fin n → Fin n → ℝ) (m : Fin n) : edgeInMeasure p ρ m
    = Measure.pi fun e : { e : Pair n // e.fst = m ∨ e.snd = m } ↦
    edgePairLaw p (ρ e.1.fst e.1.snd) := by rfl
/-- Product distribution on pairs not incident to `m`. -/
noncomputable def edgeOutMeasure {n : ℕ} (p : ℝ) (ρ : Fin n → Fin n → ℝ) (m : Fin n) :
    Measure (EdgeOut n m) := Measure.pi fun e ↦ edgePairLaw p (ρ e.1.fst e.1.snd)
lemma edgeOutMeasure_def {n : ℕ} (p : ℝ) (ρ : Fin n → Fin n → ℝ) (m : Fin n) : edgeOutMeasure p
    ρ m = Measure.pi fun e : { e : Pair n // ¬ (e.fst = m ∨ e.snd = m) } ↦
    edgePairLaw p (ρ e.1.fst e.1.snd) := by rfl
/-- Factorization of `edgeDataMeasure p ρ` across `EdgeIn n m` and `EdgeOut n m`. -/
theorem measurePreserving_edgeDatasetSplitEquiv {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ) (m : Fin n) : MeasurePreserving
    (edgeDatasetSplitEquiv m) (edgeDataMeasure p ρ)
    ((edgeInMeasure p ρ m).prod (edgeOutMeasure p ρ m)) := by
  have _ : ∀ e : Pair n, IsProbabilityMeasure (edgePairLaw p (ρ e.fst e.snd)) := fun e ↦
    isProbabilityMeasure_edgePairLaw hp0 hp1 (hρ.nonneg _ _) (hρ.le_one _ _)
  rw [edgeDatasetSplitEquiv_def, edgeDataMeasure_def, edgeInMeasure_def, edgeOutMeasure_def]
  exact measurePreserving_piEquivPiSubtypeProd (fun e : Pair n ↦ edgePairLaw p (ρ e.fst e.snd))
    (fun e : Pair n ↦ e.fst = m ∨ e.snd = m)
/-- Lift a non-incident observation profile `yOut : EdgeOut n m` to `EdgeDataset n`. -/
def edgeOutLift {n : ℕ} (m : Fin n) (yOut : EdgeOut n m) : EdgeDataset n :=
  (edgeDatasetSplitEquiv m).symm (fun _ ↦ .unobserved, yOut)
lemma edgeOutLift_def {n : ℕ} (m : Fin n) (yOut : EdgeOut n m) :
    edgeOutLift m yOut = (edgeDatasetSplitEquiv m).symm (fun _ ↦ .unobserved, yOut) := by rfl
/-- `edgeLOONegLogLik F p m θs Y` depends only on pairs not incident to `m`. -/
theorem edgeLOONegLogLik_indep_incident {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs :
    EuclideanSpace ℝ (Fin n)) {Y₁ Y₂ : EdgeDataset n} (hY : ∀ e : Pair n, ¬ (e.fst = m ∨
    e.snd = m) → Y₁ e = Y₂ e) : edgeLOONegLogLik F p m θs Y₁ = edgeLOONegLogLik F p m θs Y₂ := by
  ext v; simp only [edgeLOONegLogLik_def]; exact sum_congr rfl fun e _ ↦ by
    split_ifs with hm <;> [rfl; rw [hY e hm]]
/-- `edgeLOONegLogLik F p m θs Y` coincides with `edgeLOONegLogLik` on `edgeOutLift`. -/
theorem edgeLOONegLogLik_eq_outLift {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n)
    (θs : EuclideanSpace ℝ (Fin n)) (Y : EdgeDataset n) : edgeLOONegLogLik F p m θs Y =
      edgeLOONegLogLik F p m θs (edgeOutLift m (edgeDatasetSplitEquiv m Y).2) :=
  edgeLOONegLogLik_indep_incident F p m θs fun e hm ↦ by
    rw [edgeOutLift_def, edgeDatasetSplitEquiv_def]; change Y e = (Equiv.piEquivPiSubtypeProd
      (fun e : Pair n ↦ e.fst = m ∨ e.snd = m) (fun _ ↦ EdgeObs)).symm (fun _ ↦ .unobserved,
      (Equiv.piEquivPiSubtypeProd _ _ Y).2) e; rw [Equiv.piEquivPiSubtypeProd_symm_apply,
      Equiv.piEquivPiSubtypeProd_apply]; exact (dite_eq_right_iff.mpr fun hp ↦ (hm hp).elim).symm
/-- `edgeLOOGDIter` depends only on `(edgeDatasetSplitEquiv m Y).2`. -/
theorem edgeLOOGDIter_eq_outLift {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ
    (Fin n)) (Y : EdgeDataset n) (γ η : ℝ) (w : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    edgeLOOGDIter F p m θs Y γ η w t = edgeLOOGDIter F p m θs (edgeOutLift m
    (edgeDatasetSplitEquiv m Y).2) γ η w t := by
  simp only [edgeLOOGDIter_def, edgeLOONegLogLik_eq_outLift F p m θs Y]
private lemma measurableSet_pi_prod {ι α β : Type*} [Finite ι] [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (S : (ι → α) → Set β) (hS : ∀ x,
    MeasurableSet (S x)) : MeasurableSet { q : (ι → α) × β | q.2 ∈ S q.1 } := by
  rw [show { q : (ι → α) × β | q.2 ∈ S q.1 } = ⋃ x, ({x} : Set (ι → α)) ×ˢ S x by ext; simp]
  exact MeasurableSet.iUnion fun x ↦ (measurableSet_singleton x).prod (hS x)
/-- Joint measurability of `(yOut, w) ↦ edgeLOOGDIter F p m θs (edgeOutLift m yOut) γ η w t`. -/
theorem measurable_edgeLOOGDIter_outLift {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ (Fin n))
    (γ η : ℝ) (t : ℕ) : Measurable fun q : EdgeOut n m × EuclideanSpace ℝ (Fin n) ↦
      edgeLOOGDIter F p m θs (edgeOutLift m q.1) γ η q.2 t := fun s hs ↦ measurableSet_pi_prod
  (fun yOut ↦ { w | edgeLOOGDIter F p m θs (edgeOutLift m yOut) γ η w t ∈ s }) fun yOut ↦
    hs.preimage (continuous_edgeLOOGDIter_noise hF p m θs (edgeOutLift m yOut) γ η t).measurable
/-- Event that `‖∇L(v) - ∇L^{(m)}(v)‖₂` satisfies the LOO gradient difference bound. -/
def EdgeLOOGradDiffEvent {n : ℕ} (F : ℝ → ℝ) (κ₁ p : ℝ) (m : Fin n) (θs : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (v : EuclideanSpace ℝ (Fin n)) : Prop := ‖gradient (edgeNegLogLik F Y) v -
  gradient (edgeLOONegLogLik F p m θs Y) v‖ ≤ (7 * κ₁ + 7 * κ₁ ^ 2) * (1 + ‖WithLp.ofLp (v -
  θs)‖) * Real.sqrt ((n : ℝ) * p * Real.log n)
@[simp] lemma edgeLOOGradDiffEvent_iff {n : ℕ} {F : ℝ → ℝ} {κ₁ p : ℝ} {m : Fin n} {θs Y v} :
    EdgeLOOGradDiffEvent F κ₁ p m θs Y v ↔ ‖gradient (edgeNegLogLik F Y) v - gradient
      (edgeLOONegLogLik F p m θs Y) v‖ ≤ (7 * κ₁ + 7 * κ₁ ^ 2) * (1 + ‖WithLp.ofLp (v - θs)‖) *
      Real.sqrt ((n : ℝ) * p * Real.log n) := Iff.rfl
private noncomputable def linkScore (F : ℝ → ℝ) (x : ℝ) : ℝ := deriv F x / (F x * (1 - F x))
private lemma abs_linkScore_le {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (x : ℝ) :
    |linkScore F x| ≤ κ₁ := (abs_of_nonneg (div_nonneg (hF.deriv_nonneg x) (mul_nonneg
  (hF.range_open x).1.le (sub_nonneg.mpr (hF.range_open x).2.le)))).symm ▸ (hF.score_lt x).le
private noncomputable def looTermA {n : ℕ} (F : ℝ → ℝ) (θs : Euc n) (e : Pair n) (v : Euc n)
    (o : EdgeObs) : ℝ := if o = .unobserved then 0 else (F (θs e.fst - θs e.snd) - (if o =
  .firstWins then 1 else 0)) * linkScore F (v e.fst - v e.snd)
private noncomputable def looTermB {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (θs : Euc n) (e : Pair n)
    (v : Euc n) (o : EdgeObs) : ℝ := ((if o ≠ .unobserved then (1 : ℝ) else 0) - p) * (F (v e.fst
  - v e.snd) - F (θs e.fst - θs e.snd)) * linkScore F (v e.fst - v e.snd)
private lemma abs_looTermA_le {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (θs : Euc n) (e : Pair n) (v : Euc n) (o : EdgeObs) : |looTermA F θs e v o| ≤ κ₁ := by
  have hq := hF.range_open (θs e.fst - θs e.snd); cases o <;> simp only [looTermA, ↓reduceIte,
    reduceCtorEq]; · simp [hF.κ₁_pos.le]
  all_goals exact (abs_mul _ _).trans_le ((mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_linkScore_le hF _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
private lemma abs_looTermB_core {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (θs v : Euc n) (e : Pair n) : |(F (v e.fst - v e.snd) - F (θs e.fst - θs e.snd)) *
      linkScore F (v e.fst - v e.snd)| ≤ κ₁ ^ 2 / 2 * ‖WithLp.ofLp (v - θs)‖ := by
  have h (k : Fin n) : |v k - θs k| ≤ ‖WithLp.ofLp (v - θs)‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using norm_le_pi_norm (WithLp.ofLp (v - θs)) k
  have h2 : |(v e.fst - v e.snd) - (θs e.fst - θs e.snd)| ≤ 2 * ‖WithLp.ofLp (v - θs)‖ := by
    rw [show (v e.fst - v e.snd) - (θs e.fst - θs e.snd) = (v e.fst - θs e.fst) -
      (v e.snd - θs e.snd) by ring]; exact (abs_sub _ _).trans (by linarith [h e.fst, h e.snd])
  have hd : |F (v e.fst - v e.snd) - F (θs e.fst - θs e.snd)| ≤
      κ₁ / 2 * ‖WithLp.ofLp (v - θs)‖ := (hF.abs_sub_le _ _).trans ((mul_le_mul_of_nonneg_left h2
    (by linarith [hF.κ₁_pos])).trans_eq (by ring))
  exact (abs_mul _ _).trans_le ((mul_le_mul hd (abs_linkScore_le hF _) (abs_nonneg _)
    (mul_nonneg (by linarith [hF.κ₁_pos]) (norm_nonneg _))).trans_eq (by ring))
private lemma pairDiffVec_sq_ite {n : ℕ} (e : Pair n) (i : Fin n) :
    (pairDiffVec e i) ^ 2 = if e.fst = i ∨ e.snd = i then 1 else 0 := by
  rw [pairDiffVec_apply]; have := e.ne; simp only [Pair.fst_def, Pair.snd_def] at this ⊢
  by_cases h1 : i = e.1.1 <;> by_cases h2 : i = e.1.2 <;> simp_all [Ne.symm]
private lemma grad_sub_loo_apply {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (p : ℝ) (m : Fin n) (θs : Euc n) (Y : EdgeDataset n) (v : Euc n) (j : Fin n) :
    gradient (edgeNegLogLik F Y) v j - gradient (edgeLOONegLogLik F p m θs Y) v j = ∑ e : IncPair
      n m, (looTermA F θs e.1 v (Y e.1) + looTermB F p θs e.1 v (Y e.1)) * pairDiffVec e.1 j := by
  rw [gradient_edgeNegLogLik hF Y v, gradient_edgeLOONegLogLik hF p m θs Y v]
  simp_rw [show ∀ g : Pair n → Euc n, (∑ e, g e) j = ∑ e, g e j from fun _ ↦ by simp,
    PiLp.smul_apply, smul_eq_mul, ← sum_sub_distrib, ← sub_mul]
  rw [sum_subtype_inc m fun e ↦ (looTermA F θs e v (Y e) + looTermB F p θs e v (Y e)) *
    pairDiffVec e j]; refine sum_congr rfl fun e _ ↦ ?_; by_cases hm : e.fst = m ∨ e.snd = m
  · rw [ite_eq_left hm, edgeTermScore_def, edgeLOOTermScore_def, ite_eq_left hm]; cases Y e <;>
      simp only [looTermA, looTermB, linkScore, deriv_pairLoss hF, ↓reduceIte, Bool.false_eq_true,
        ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, sub_zero] <;> ring
  · rw [ite_eq_right hm, edgeLOOTermScore_def, ite_eq_right hm, sub_self, zero_mul]
/-- $\ell_2$ bound on `j ≠ m` of `∇L(v; Y) - ∇L^{(m)}(v; Y)` under `EdgeDegreeEvent p Y`. -/
theorem sum_erase_gradient_edgeNegLogLik_sub_edgeLOONegLogLik_sq_le {n : ℕ} {F : ℝ → ℝ}
    {κ₁ κ₂ p : ℝ} (hF : IsRegularLink F κ₁ κ₂) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : Fin n)
    (θs : EuclideanSpace ℝ (Fin n)) {Y : EdgeDataset n} (hdeg : EdgeDegreeEvent p Y)
    (v : EuclideanSpace ℝ (Fin n)) : ∑ j ∈ univ.erase m, (gradient (edgeNegLogLik F Y) v j -
      gradient (edgeLOONegLogLik F p m θs Y) v j) ^ 2 ≤
      3 * (n : ℝ) * p * κ₁ ^ 2 + (n : ℝ) * p * κ₁ ^ 4 * ‖WithLp.ofLp (v - θs)‖ ^ 2 := by
  have hκ₁ := hF.κ₁_pos.le; let D := ‖WithLp.ofLp (v - θs)‖; let B := (κ₁ ^ 2 / 2 * D) ^ 2
  let A (e) := looTermA F θs e v (Y e); let B₀ (e) := looTermB F p θs e v (Y e)
  have hc : ∀ j ∈ univ.erase m, (gradient (edgeNegLogLik F Y) v j - gradient (edgeLOONegLogLik F p
      m θs Y) v j) ^ 2 ≤ if h : j = m then 0 else 2 * A (mkPair h) ^ 2 + 2 * B₀ (mkPair h) ^ 2 :=
    fun j hj ↦ by
      have hjm := ne_of_mem_erase hj; rw [dite_zero_l hjm, grad_sub_loo_apply hF,
        sum_eq_single ⟨mkPair hjm, (mkPair_mem hjm).2⟩]
      · rw [mul_pow, pairDiffVec_sq_ite, ite_eq_left (mkPair_mem hjm).1, mul_one]
        change (A (mkPair hjm) + B₀ (mkPair hjm)) ^ 2 ≤ _
        nlinarith only [sq_nonneg (A (mkPair hjm) - B₀ (mkPair hjm))]
      · intro e _ hne; by_cases hj' : e.1.fst = j ∨ e.1.snd = j
        · exact (hne (Subtype.ext (eq_mkPair_mem hjm hj' e.2))).elim
        · rw [pairDiffVec_apply]; push Not at hj'
          rw [ite_eq_right hj'.1.symm, ite_eq_right hj'.2.symm, sub_self, mul_zero]
      · simp
  refine (sum_le_sum hc).trans ?_; rw [← sum_incident_erase m fun e ↦ 2 * A e ^ 2 + 2 * B₀ e ^ 2,
    sum_filter]; refine (sum_le_sum (g := fun e ↦ (2 * κ₁ ^ 2 + 2 * (1 - p) ^ 2 * B) * (if
      (e.fst = m ∨ e.snd = m) ∧ Y e ≠ .unobserved then (1 : ℝ) else 0) + (2 * p ^ 2 * B) * (if
      e.fst = m ∨ e.snd = m then (1 : ℝ) else 0)) fun e _ ↦ ?_).trans ?_
  · by_cases hm : e.fst = m ∨ e.snd = m
    · rw [ite_eq_left hm, ite_eq_left hm, mul_one]
      have hB : B₀ e ^ 2 ≤ ((if Y e ≠ .unobserved then (1 : ℝ) else 0) - p) ^ 2 * B := by
        dsimp [B₀]; rw [looTermB, mul_assoc, mul_pow]
        exact mul_le_mul_of_nonneg_left (sq_le_abs (abs_looTermB_core hF θs v e)) (sq_nonneg _)
      by_cases ho : Y e = .unobserved
      · simp [ho] at hB; rw [ite_eq_right (by simp [ho]), show A e = 0 by simp [A, looTermA, ho]]
        linarith
      · rw [ite_eq_left ⟨hm, ho⟩, mul_one]; have hA := sq_le_abs (abs_looTermA_le hF θs e v (Y e))
        simp [ho] at hB; nlinarith [show 0 ≤ p ^ 2 * B by positivity]
    · rw [ite_eq_right hm, ite_eq_right (fun h ↦ hm h.1), ite_eq_right hm]; norm_num
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← edgeDegree_def, sum_incident_one (Fin.pos m) m]
    have hdm := (edgeDegreeEvent_iff.mp hdeg m).2; have hB0 : 0 ≤ B := sq_nonneg _
    have h12 : (1 - p) ^ 2 * edgeDegree Y m + p ^ 2 * ((n : ℝ) - 1) ≤ 2 * (n : ℝ) * p := by
      nlinarith only [mul_le_mul_of_nonneg_left hdm (sq_nonneg (1 - p)), (mul_le_mul_of_nonneg_left
        (by linarith : (n : ℝ) - 1 ≤ n) (sq_nonneg p)).trans_eq (by ring : p ^ 2 * (n : ℝ) = p *
        ((n : ℝ) * p)), mul_le_mul_of_nonneg_right (by nlinarith only [hp0, hp1] : 3 / 2 * (1 -
        p) ^ 2 + p ≤ 2) (mul_nonneg (Nat.cast_nonneg n) hp0)]
    exact (by nlinarith only [hdm, h12, hB0, sq_nonneg κ₁] : (2 * κ₁ ^ 2 + 2 * (1 - p) ^ 2 * B) *
      edgeDegree Y m + 2 * p ^ 2 * B * ((n : ℝ) - 1) ≤ 3 * (n : ℝ) * p * κ₁ ^ 2 + 4 * (n : ℝ) *
      p * B).trans_eq (by dsimp [B, D]; ring)
private lemma integral_edgePairLaw {p ρij : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ0 : 0 ≤ ρij)
    (hρ1 : ρij ≤ 1) (h : EdgeObs → ℝ) : ∫ o, h o ∂(edgePairLaw p ρij) = (1 - p) * h .unobserved +
      p * ρij * h .firstWins + p * (1 - ρij) * h .secondWins := by
  have _ (c : ℝ) (x : EdgeObs) : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) :=
    ⟨by simp [Measure.dirac_apply' _ MeasurableSet.univ, ENNReal.ofReal_lt_top]⟩
  rw [edgePairLaw_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite]; simp [ENNReal.toReal_ofReal
    (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal (mul_nonneg hp0 hρ0), ENNReal.toReal_ofReal
    (mul_nonneg hp0 (sub_nonneg.mpr hρ1))]
private noncomputable def looSumDiff {n : ℕ} (F : ℝ → ℝ) (p : ℝ) (θs : Euc n) (m : Fin n)
    (v : Euc n) (yIn : EdgeIn n m) : ℝ := ∑ e : IncPair n m, (looTermA F θs e.1 v (yIn e) +
  looTermB F p θs e.1 v (yIn e)) * pairDiffVec e.1 m
private def looBadFiber {n : ℕ} (F : ℝ → ℝ) (κ₁ p : ℝ) (θs : Euc n) (m : Fin n) (v : Euc n)
    (yIn : EdgeIn n m) : Prop := 3 * (κ₁ + κ₁ ^ 2 * ‖WithLp.ofLp (v - θs)‖) * Real.sqrt ((n : ℝ) *
  p * Real.log n) ≤ |looSumDiff F p θs m v yIn|
private lemma edgeLOOGradDiff_fiber_bound {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hnp : 100 * Real.log n
    / n ≤ p) (θs : Euc n) (m : Fin n) (v : Euc n) : (edgeInMeasure p (parametricProbMatrix F θs)
    m).real { yIn : EdgeIn n m | looBadFiber F κ₁ p θs m v yIn } ≤ 4 * (n : ℝ) ^ (-10 : ℤ) := by
  have hρ := isPairwiseProbMatrix_parametric hF θs; have hκ₁ := hF.κ₁_pos.le
  let μ (e : IncPair n m) := edgePairLaw p (parametricProbMatrix F θs e.1.fst e.1.snd)
  have _ : ∀ e, IsProbabilityMeasure (μ e) := fun e ↦
    isProbabilityMeasure_edgePairLaw hp0.le hp1 (hρ.nonneg _ _) (hρ.le_one _ _)
  let P := Measure.pi μ; let D := ‖WithLp.ofLp (v - θs)‖; let b := κ₁ + κ₁ ^ 2 * D
  let f (e : IncPair n m) (o) := (looTermA F θs e.1 v o + looTermB F p θs e.1 v o) *
    pairDiffVec e.1 m; let q (e : IncPair n m) := F (θs e.1.fst - θs e.1.snd)
  let s (e : IncPair n m) := linkScore F (v e.1.fst - v e.1.snd)
  let c (e : IncPair n m) := (F (v e.1.fst - v e.1.snd) - q e) * s e
  have hb : 0 < b := add_pos_of_pos_of_nonneg hF.κ₁_pos (by positivity)
  have hint (e : IncPair n m) (h : EdgeObs → ℝ) : ∫ ω, h (ω e) ∂P = (1 - p) * h .unobserved +
      p * q e * h .firstWins + p * (1 - q e) * h .secondWins := by
    have hmp := (measurePreserving_eval μ e).map_eq
    change ∫ ω, h (Function.eval e ω) ∂(Measure.pi μ) = _
    rw [← integral_map (measurable_pi_apply e).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hmp]
    simpa [μ, parametricProbMatrix_def, q] using
      integral_edgePairLaw hp0.le hp1 (hρ.nonneg _ _) (hρ.le_one _ _) h
  have hpv_sq (e : IncPair n m) : (pairDiffVec e.1 m) ^ 2 = 1 :=
    (pairDiffVec_sq_ite e.1 m).trans (ite_eq_left e.2)
  have hbd (e : IncPair n m) (o) : |f e o| ≤ b := by
    have h1 : |(if o ≠ .unobserved then (1 : ℝ) else 0) - p| ≤ 1 :=
      abs_le.mpr ⟨by split_ifs <;> linarith, by split_ifs <;> linarith⟩
    have h2 : |looTermB F p θs e.1 v o| ≤ κ₁ ^ 2 / 2 * D := by
      rw [looTermB, mul_assoc, abs_mul]; exact ((mul_le_mul_of_nonneg_right h1
        (abs_nonneg _)).trans_eq (one_mul _)).trans (abs_looTermB_core hF θs v e.1)
    rw [abs_mul, show |pairDiffVec e.1 m| = 1 by simp [← Real.sqrt_sq_eq_abs, hpv_sq e], mul_one]
    have : 0 ≤ κ₁ ^ 2 * D := by positivity
    linarith [abs_add_le (looTermA F θs e.1 v o) (looTermB F p θs e.1 v o),
      abs_looTermA_le hF θs e.1 v o, h2]
  have hvar_eq (e : IncPair n m) : ∫ ω, f e (ω e) ^ 2 ∂P = p * (q e * (1 - q e) * s e ^ 2 +
      (1 - p) * c e ^ 2) := by
    rw [hint e (fun x ↦ f e x ^ 2)]; simp only [f, looTermA, looTermB, q, s, c, ↓reduceIte, ne_eq,
      reduceCtorEq, not_true_eq_false, not_false_eq_true]
    linear_combination p * (q e * (1 - q e) * s e ^ 2 + (1 - p) * c e ^ 2) * hpv_sq e
  have hvar₁ (e : IncPair n m) : ∫ ω, f e (ω e) ^ 2 ∂P ≤ 1 / 4 * p * b ^ 2 := by
    have h1 : q e * (1 - q e) * s e ^ 2 ≤ 1 / 4 * κ₁ ^ 2 := mul_le_mul
      (by nlinarith only [sq_nonneg (q e - 1 / 2)]) (sq_le_abs (abs_linkScore_le hF _))
      (sq_nonneg _) (by norm_num)
    have h2 : (1 - p) * c e ^ 2 ≤ 1 / 4 * (κ₁ ^ 2 * D) ^ 2 := by
      nlinarith only [sq_le_abs (abs_looTermB_core hF θs v e.1), hp0, hp1, sq_nonneg (c e)]
    rw [hvar_eq e]; have : 0 ≤ κ₁ * (κ₁ ^ 2 * D) := by positivity
    exact (mul_le_mul_of_nonneg_left (by nlinarith only [h1, h2, this, show b ^ 2 = κ₁ ^ 2 +
      (κ₁ ^ 2 * D) ^ 2 + 2 * κ₁ * (κ₁ ^ 2 * D) by dsimp [b]; ring] :
      _ ≤ 1 / 4 * b ^ 2) hp0.le).trans_eq (by ring)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let R := Real.sqrt ((n : ℝ) * p * Real.log n); let t := 3 * b * R
  have ht_pos : 0 < t := mul_pos (mul_pos (by norm_num) hb) (Real.sqrt_pos.mpr (by positivity))
  let vsum := ∑ e, ∫ ω : EdgeIn n m, f e (ω e) ^ 2 ∂P
  have hc : (Fintype.card (IncPair n m) : ℝ) ≤ n := by
    have h := sum_incident_one (by omega : 1 ≤ n) m
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype] at h; linarith
  have hv_le : vsum ≤ 1 / 4 * (n : ℝ) * p * b ^ 2 := by
    calc vsum ≤ ∑ _e : IncPair n m, (1 / 4 * p * b ^ 2) := sum_le_sum fun e _ ↦ hvar₁ e
      _ = (Fintype.card (IncPair n m) : ℝ) * (1 / 4 * p * b ^ 2) := by
          simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (1 / 4 * p * b ^ 2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 / 4 * (n : ℝ) * p * b ^ 2 := by ring
  have hv_pos : 0 < vsum := by
    let j₀ : Fin n := ⟨if m.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hjm : j₀ ≠ m := Fin.ne_of_val_ne (by dsimp [j₀]; split_ifs <;> omega)
    let e₀ : IncPair n m := ⟨mkPair hjm, (mkPair_mem hjm).2⟩
    refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.mem_univ e₀)); rw [hvar_eq e₀]
    have hq₀ := hF.range_open (θs e₀.1.fst - θs e₀.1.snd)
    have hv₀ := hF.range_open (v e₀.1.fst - v e₀.1.snd)
    exact mul_pos hp0 (add_pos_of_pos_of_nonneg (mul_pos (mul_pos hq₀.1 (sub_pos.mpr hq₀.2))
      (sq_pos_of_pos (div_pos (hF.deriv_pos _) (mul_pos hv₀.1 (sub_pos.mpr hv₀.2)))))
      (mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg _)))
  have h1 : -t ^ 2 / (2 * (vsum + b * t / 3)) ≤ -(10 : ℝ) * Real.log n := by
    have hsq : R ≤ (n : ℝ) * p / 10 := le_sq_nonneg (by
      nlinarith only [(div_le_iff₀' hn_pos).mp hnp, show 0 ≤ (n : ℝ) * p by positivity,
        show R ^ 2 = (n : ℝ) * p * Real.log n from Real.sq_sqrt (by positivity)]) (by positivity)
    rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by linarith [mul_pos hb ht_pos])]
    nlinarith only [hv_le, mul_le_mul_of_nonneg_left hsq (sq_nonneg b), mul_pos hn_pos hp0,
      hlog_pos, sq_nonneg b, show b * t / 3 = b ^ 2 * R by dsimp [t]; ring,
      show t ^ 2 = 9 * (n : ℝ) * p * Real.log n * b ^ 2 by
        dsimp [t, R]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring]
  rw [edgeInMeasure_def]; refine ((iIndepFun_pi fun _ ↦
    Measurable.of_discrete.aemeasurable).measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
    (s := univ) (fun e _ ↦ ((Measurable.of_discrete : Measurable (f e)).comp
    (measurable_pi_apply e)).aemeasurable) (fun e _ ↦ by
      rw [hint e (f e)]; simp [f, looTermA, looTermB, q]; ring)
    (fun e _ ↦ ae_of_all _ fun ω ↦ hbd e (ω e)) hb hv_pos ht_pos.le).trans
    ((mul_le_mul_of_nonneg_left ((exp_neg_bennettRate_le_exp_neg_bernstein hb hv_pos
    ht_pos.le).trans (Real.exp_le_exp.mpr h1)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_) |>.trans
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (by positivity))
  rw [show -(10 : ℝ) * Real.log n = -((10 : ℕ) * Real.log n) by ring, Real.exp_neg,
    Real.exp_nat_mul, Real.exp_log hn_pos, zpow_neg]; norm_num
private lemma measurableSet_looBadFibers {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F
    κ₁ κ₂) (p : ℝ) (θs : Euc n) (m : Fin n) {Ω : Type*} [MeasurableSpace Ω] (vFun : EdgeOut n m
    × Ω → Euc n) (hv : Measurable vFun) : MeasurableSet { q : EdgeIn n m × (EdgeOut n m × Ω) |
      looBadFiber F κ₁ p θs m (vFun q.2) q.1 } := by
  have hcF := hF.contDiff.continuous; have hd (e : IncPair n m) : Continuous fun v : Euc n ↦
    v e.1.fst - v e.1.snd := (EuclideanSpace.proj _).continuous.sub
    (EuclideanSpace.proj _).continuous
  have hcs : Continuous (linkScore F) := (hF.contDiff.continuous_deriv (by norm_num)).div
    (hcF.mul (continuous_const.sub hcF)) fun x ↦ mul_ne_zero (hF.range_open x).1.ne'
      (sub_pos.mpr (hF.range_open x).2).ne'
  refine measurableSet_pi_prod (fun yIn ↦ { q : EdgeOut n m × Ω | looBadFiber F κ₁ p θs m (vFun q)
    yIn }) fun yIn ↦ ?_
  have hA (e : IncPair n m) : Continuous fun v : Euc n ↦ looTermA F θs e.1 v (yIn e) := by
    cases yIn e <;> simp only [looTermA, ↓reduceIte, reduceCtorEq] <;>
      first | exact continuous_const | exact continuous_const.mul (hcs.comp (hd e))
  exact (isClosed_le ((continuous_const.mul (continuous_const.add (continuous_const.mul
    (((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_id.sub
    continuous_const)).norm)))).mul continuous_const) (Continuous.abs <| continuous_finsetSum _
    fun e _ ↦ ((hA e).add ((continuous_const.mul ((hcF.comp (hd e)).sub continuous_const)).mul
    (hcs.comp (hd e)))).mul continuous_const)).measurableSet.preimage hv
/-- Conditional LOO gradient diff concentration with probability `≤ 4 * n^(-10)`. -/
theorem edgeLOOGradDiff_concentration {Ω : Type*} [MeasurableSpace Ω] {μ_w : Measure Ω}
    [IsProbabilityMeasure μ_w] {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hnp : 100 * Real.log n / n ≤ p)
    (θs : EuclideanSpace ℝ (Fin n)) (m : Fin n)
    (vFun : EdgeOut n m × Ω → EuclideanSpace ℝ (Fin n)) (hv_meas : Measurable vFun) :
    ((edgeDataMeasure p (parametricProbMatrix F θs)).prod μ_w).real { q : EdgeDataset n × Ω |
      EdgeDegreeEvent p q.1 ∧ ¬ EdgeLOOGradDiffEvent F κ₁ p m θs q.1
        (vFun ((edgeDatasetSplitEquiv m q.1).2, q.2)) } ≤ 4 * (n : ℝ) ^ (-10 : ℤ) := by
  let ρ := parametricProbMatrix F θs; have hρ := isPairwiseProbMatrix_parametric hF θs
  let sp := edgeDatasetSplitEquiv m; have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hρ
  have _ : ∀ e : Pair n, IsProbabilityMeasure (edgePairLaw p (ρ e.fst e.snd)) := fun e ↦
    isProbabilityMeasure_edgePairLaw hp0.le hp1 (hρ.nonneg _ _) (hρ.le_one _ _)
  have _ : IsProbabilityMeasure (edgeInMeasure p ρ m) := by rw [edgeInMeasure_def]; infer_instance
  have _ : IsProbabilityMeasure (edgeOutMeasure p ρ m) := by
    rw [edgeOutMeasure_def]; infer_instance
  let ψ : EdgeDataset n × Ω → EdgeIn n m × (EdgeOut n m × Ω) :=
    fun q ↦ ((sp q.1).1, ((sp q.1).2, q.2))
  have hmp := (measurePreserving_prodAssoc (edgeInMeasure p ρ m) (edgeOutMeasure p ρ m) μ_w).comp
    ((measurePreserving_edgeDatasetSplitEquiv hp0.le hp1 hρ m).prod (MeasurePreserving.id μ_w))
  let E := { q : EdgeIn n m × (EdgeOut n m × Ω) | looBadFiber F κ₁ p θs m (vFun q.2) q.1 }
  have hE_meas : MeasurableSet E := measurableSet_looBadFibers hF p θs m vFun hv_meas
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2 : (0.69 : ℝ) < Real.log n := (lt_trans (by norm_num) Real.log_two_gt_d9).trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog1 : 1 ≤ Real.log n := (Real.log_lt_log (Real.exp_pos 1) (lt_trans (lt_trans
    Real.exp_one_lt_d9 (by norm_num)) (by nlinarith only [hlog2, (div_le_iff₀' hn_pos).mp hnp,
    hp1, hn_pos] : (50 : ℝ) < n))).le.trans_eq' (by simp)
  let L := (n : ℝ) * p * Real.log n; let R := Real.sqrt L; have hL : 0 ≤ L := by positivity
  have hsub : { q : EdgeDataset n × Ω | EdgeDegreeEvent p q.1 ∧ ¬ EdgeLOOGradDiffEvent F κ₁ p m θs
      q.1 (vFun ((sp q.1).2, q.2)) } ⊆ ψ ⁻¹' E := by
    rintro ⟨Y, w⟩ ⟨hdeg, hbad⟩; dsimp only at hdeg hbad; by_contra hnot; apply hbad
    rw [edgeLOOGradDiffEvent_iff]; let v := vFun ((sp Y).2, w); let D := ‖WithLp.ofLp (v - θs)‖
    let Δ := gradient (edgeNegLogLik F Y) v - gradient (edgeLOONegLogLik F p m θs Y) v
    have hD_nn : 0 ≤ D := norm_nonneg _; have hκ_nn : 0 ≤ κ₁ := hF.κ₁_pos.le
    have habs : |Δ m| ≤ 3 * (κ₁ + κ₁ ^ 2 * D) * R := (show Δ m = looSumDiff F p θs m v (sp Y).1 by
      dsimp [Δ]; rw [grad_sub_loo_apply hF]; rfl) ▸ le_of_lt (not_le.mp hnot)
    have hsq_m : Δ m ^ 2 ≤ (18 * κ₁ ^ 2 + 18 * κ₁ ^ 4 * D ^ 2) * L := by
      refine (sq_le_abs habs).trans ?_; rw [mul_pow, mul_pow, Real.sq_sqrt hL]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (κ₁ - κ₁ ^ 2 * D)]) hL
    have hne : ∑ j ∈ univ.erase m, Δ j ^ 2 ≤ 3 * (n : ℝ) * p * κ₁ ^ 2 + (n : ℝ) * p * κ₁ ^ 4 *
        D ^ 2 := by simpa only [Δ, D, PiLp.sub_apply] using
      sum_erase_gradient_edgeNegLogLik_sub_edgeLOONegLogLik_sq_le hF hp0.le hp1 m θs hdeg v
    have hnorm_sq : ‖Δ‖ ^ 2 ≤ ((7 * κ₁ + 7 * κ₁ ^ 2) * (1 + D) * R) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← add_sum_erase _ _ (Finset.mem_univ m), mul_pow,
        mul_pow, Real.sq_sqrt hL]
      have h1 := (mul_le_mul_of_nonneg_left hlog1 (show 0 ≤ 3 * (n : ℝ) * p * κ₁ ^ 2 + (n : ℝ) * p
        * κ₁ ^ 4 * D ^ 2 by positivity)).trans_eq (by dsimp [L]; ring : _ =
        (3 * κ₁ ^ 2 + κ₁ ^ 4 * D ^ 2) * L)
      have h2 := mul_le_mul_of_nonneg_right (by rw [← sub_nonneg]; ring_nf; positivity :
        21 * κ₁ ^ 2 + 19 * κ₁ ^ 4 * D ^ 2 ≤ (7 * κ₁ + 7 * κ₁ ^ 2) ^ 2 * (1 + D) ^ 2) hL
      linarith
    exact le_sq_nonneg hnorm_sq (mul_nonneg (mul_nonneg (by positivity) (by linarith [hD_nn]))
      (Real.sqrt_nonneg _))
  refine (measureReal_mono hsub).trans ?_
  rw [show ψ = ⇑(MeasurableEquiv.prodAssoc : (EdgeIn n m × EdgeOut n m) × Ω ≃ᵐ _) ∘
    Prod.map (⇑sp) id from rfl, hmp.measureReal_preimage hE_meas.nullMeasurableSet,
    measureReal_def, Measure.prod_apply_symm hE_meas]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne <| (lintegral_mono fun z ↦
    (ofReal_measureReal (μ := edgeInMeasure p ρ m) (measure_ne_top _ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (edgeLOOGradDiff_fiber_bound hF hn hp0 hp1 hnp θs m
        (vFun z)))).trans_eq (by simp [measure_univ])).trans_eq (ENNReal.toReal_ofReal
    (by positivity))

end Papers.arxiv_2507_09388
