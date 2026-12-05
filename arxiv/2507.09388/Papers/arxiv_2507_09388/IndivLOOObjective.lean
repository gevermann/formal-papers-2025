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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Individual-DP Leave-One-Out Objective, Concentration, and Off-Coordinate L2 Reduction

Leave-one-out objective `indivLOONegLogLik`, its $C^2$/convexity/gradient/Hessian bounds,
perturbed GD coordinate-sum bound, simultaneous pair-regularity concentration
(`IndivPairRegEvent`), and deterministic off-coordinate $\ell_2$ gradient-difference bound
(`IndivPairLOOL2Event`) for `arXiv:2507.09388` under standard Lean axioms.
Source discrepancies: none in this module.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Set Finset
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_09388

/-- Unique unordered pair incident to both distinct items `i ≠ m`. -/
lemma eq_mkPair_of_mem {n : ℕ} {i m : Fin n} (him : i ≠ m) {e : Pair n}
    (hi : e.fst = i ∨ e.snd = i) (hm : e.fst = m ∨ e.snd = m) : e = mkPair him := by
  have hlt := e.lt; simp only [Pair.fst_def, Pair.snd_def] at hi hm hlt; rw [mkPair_def]
  split_ifs with h <;> rcases hi with h1 | h1 <;> rcases hm with h2 | h2 <;> first
    | exact (him (h1.symm.trans h2)).elim | exact Subtype.ext (Prod.ext h1 h2)
    | exact Subtype.ext (Prod.ext h2 h1) | exact absurd (h2 ▸ h1 ▸ hlt) (not_lt.mpr h.le)
    | exact absurd (h1 ▸ h2 ▸ hlt) h
/-- `mkPair h` is incident to both endpoints `i` and `j`. -/
lemma mkPair_mem_both {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    ((mkPair h).fst = i ∨ (mkPair h).snd = i) ∧ ((mkPair h).fst = j ∨ (mkPair h).snd = j) := by
  rw [mkPair_def]; split_ifs <;> simp
/-- Reindex a sum over pairs incident to `m` to a sum over `j ∈ Finset.univ.erase m`. -/
lemma sum_incident_eq_sum_erase {n : ℕ} (m : Fin n) (g : Pair n → ℝ) :
    ∑ e ∈ Finset.univ.filter (fun e : Pair n ↦ e.fst = m ∨ e.snd = m), g e =
      ∑ j ∈ Finset.univ.erase m, if h : j = m then 0 else g (mkPair h) :=
  Finset.sum_bij' (fun e _ ↦ if e.fst = m then e.snd else e.fst)
    (fun j hj ↦ mkPair (Finset.ne_of_mem_erase hj)) (fun e _ ↦ Finset.mem_erase.mpr ⟨by
      have h := e.ne; split_ifs with h1 <;> [exact h1 ▸ h.symm; exact h1], Finset.mem_univ _⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mkPair_mem_both _).2⟩)
    (fun e he ↦ (eq_mkPair_of_mem _ (by split_ifs <;> simp) (Finset.mem_filter.mp he).2).symm)
    (fun j hj ↦ by have := Finset.ne_of_mem_erase hj; rw [mkPair_def]; split_ifs <;> simp_all)
    (fun e he ↦ by
      split_ifs with h1 h2
      exacts [absurd (h1.trans h2.symm) e.ne, congrArg g (eq_mkPair_of_mem h2 (Or.inr rfl)
        (Or.inl h1)), congrArg g (eq_mkPair_of_mem h1 (Or.inl rfl) (Finset.mem_filter.mp he).2)])
/-- Number of pairs in `Pair n` incident to `i` equals `n - 1`. -/
lemma sum_pair_incident_one {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ∑ e : Pair n, (if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0) = (n : ℝ) - 1 := by
  rw [← Finset.sum_filter, sum_incident_eq_sum_erase i (fun _ ↦ (1 : ℝ)), Finset.sum_congr rfl
    fun j hj ↦ dite_eq_right_iff.mpr fun hm ↦ absurd hm (Finset.ne_of_mem_erase hj)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hn]
/-- `pairDiffVec e j` vanishes when `e` is not incident to `j`. -/
lemma pairDiffVec_eq_zero_of_not_mem {n : ℕ} {e : Pair n} {j : Fin n}
    (h : ¬(e.fst = j ∨ e.snd = j)) : pairDiffVec e j = 0 := by
  rw [pairDiffVec_apply, ite_eq_right_iff.mpr fun he ↦ absurd (Or.inl he.symm) h,
    ite_eq_right_iff.mpr fun he ↦ absurd (Or.inr he.symm) h, sub_self]
/-- Coordinatewise bound `|pairDiffVec e i| ≤ 1`. -/
lemma abs_pairDiffVec_le_one {n : ℕ} (e : Pair n) (i : Fin n) : |pairDiffVec e i| ≤ 1 := by
  rw [pairDiffVec_apply]; split_ifs <;> norm_num
/-- Lipschitz link-difference bound `|F(v_e) - F(θ*_e)| ≤ (κ₁ / 2) * ‖v - θ*‖_∞`. -/
lemma abs_link_diff_le {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (θs v : EuclideanSpace ℝ (Fin n)) (e : Pair n) :
    |F (v e.fst - v e.snd) - F (θs e.fst - θs e.snd)| ≤ (κ₁ / 2) * ‖WithLp.ofLp (v - θs)‖ := by
  have hpt (k) : |v k - θs k| ≤ ‖WithLp.ofLp (v - θs)‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using norm_le_pi_norm (WithLp.ofLp (v - θs)) k
  have h3 : |(v e.fst - v e.snd) - (θs e.fst - θs e.snd)| ≤ 2 * ‖WithLp.ofLp (v - θs)‖ :=
    (show (v e.fst - v e.snd) - (θs e.fst - θs e.snd) = (v e.fst - θs e.fst) -
      (v e.snd - θs e.snd) by ring) ▸ (abs_sub _ _).trans (by linarith [hpt e.fst, hpt e.snd])
  exact (hF.abs_sub_le _ _).trans
    ((mul_le_mul_of_nonneg_left h3 (by linarith [hF.κ₁_pos])).trans_eq (by ring))
private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E] (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ a ∈ s, ConvexOn ℝ Set.univ (f a)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ a ∈ s, f a x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun b hb ↦ hf b (mem_insert_of_mem hb))
private lemma comp_inner_calc {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (u : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ 2 (fun θ ↦ g (inner ℝ u θ)) ∧
      ∀ θ : EuclideanSpace ℝ (Fin n), HasGradientAt (fun v ↦ g (inner ℝ u v))
          (deriv g (inner ℝ u θ) • u) θ ∧
        TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
            (fun v ↦ g (inner ℝ u v)) θ =
          deriv (deriv g) (inner ℝ u θ) • Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp u) := by
  have hfd (v) : HasFDerivAt (fun x ↦ g (inner ℝ u x)) (deriv g (inner ℝ u v) • innerSL ℝ u) v :=
    (((hg.differentiable (by norm_num) (inner ℝ u v)).hasDerivAt.hasFDerivAt).comp v
      (innerSL ℝ u).hasFDerivAt).congr_fderiv (by ext z; simp [mul_comm])
  refine ⟨hg.comp (innerSL ℝ u).contDiff, fun θ ↦
    ⟨hasGradientAt_iff_hasFDerivAt.mpr ((hfd θ).congr_fderiv (by ext z; simp)), ?_⟩⟩
  have h1 : HasFDerivAt (fun v ↦ deriv g (inner ℝ u v))
      (deriv (deriv g) (inner ℝ u θ) • innerSL ℝ u) θ :=
    (((hg.differentiable_deriv_two (inner ℝ u θ)).hasDerivAt.hasFDerivAt).comp θ
      (innerSL ℝ u).hasFDerivAt).congr_fderiv (by ext z; simp [mul_comm])
  have hf2 : HasFDerivAt (fderiv ℝ (fun v ↦ g (inner ℝ u v)))
      ((innerSL ℝ u).smulRight (deriv (deriv g) (inner ℝ u θ) • innerSL ℝ u)) θ := by
    rw [show fderiv ℝ (fun v ↦ g (inner ℝ u v)) = fun v ↦ deriv g (inner ℝ u v) • innerSL ℝ u
      from funext fun v ↦ (hfd v).fderiv]
    exact (h1.smul_const (innerSL ℝ u)).congr_fderiv (by ext v w; simp [smul_smul, mul_comm])
  have hk (k : Fin n) : inner ℝ u (EuclideanSpace.basisFun (Fin n) ℝ k) = u k := by
    rw [real_inner_comm, EuclideanSpace.basisFun_inner]
  ext i j; rw [TauCeti.hessianMatrix_apply, hf2.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    Matrix.smul_apply, Matrix.vecMulVec_apply, hk i, hk j]; ring
private lemma hasGradientAt_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {g : ι → EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin n)} (h : ∀ a ∈ s, HasGradientAt (f a) (g a) θ) :
    HasGradientAt (fun v ↦ ∑ a ∈ s, f a v) (∑ a ∈ s, g a) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun a ha ↦ hasGradientAt_iff_hasFDerivAt.mp (h a ha)
private lemma hessianMatrix_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ a ∈ s, ContDiff ℝ 2 (f a)) :
    TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (fun v ↦ ∑ a ∈ s, f a v) θ =
      ∑ a ∈ s, TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (f a) θ := by
  classical
  have hf2 : fderiv ℝ (fderiv ℝ (fun v ↦ ∑ a ∈ s, f a v)) θ =
      ∑ a ∈ s, fderiv ℝ (fderiv ℝ (f a)) θ := by
    rw [show fderiv ℝ (fun v ↦ ∑ a ∈ s, f a v) = fun v ↦ ∑ a ∈ s, fderiv ℝ (f a) v from
      funext fun v ↦ (HasFDerivAt.fun_sum fun a ha ↦
        ((hf a ha).differentiable (by norm_num) v).hasFDerivAt).fderiv]
    exact (HasFDerivAt.fun_sum fun a ha ↦ (((hf a ha).fderiv_right (m := (1 : ℕ))
      (by norm_num)).differentiable (by norm_num) θ).hasFDerivAt).fderiv
  ext i j; rw [TauCeti.hessianMatrix_apply, hf2, sum_apply, sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ (TauCeti.hessianMatrix_apply _ _ _ _ _).symm
private lemma inner_toEuclideanLin_vecMulVec {n : ℕ} (x u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin (Matrix.vecMulVec (WithLp.ofLp x) (WithLp.ofLp x)) u) =
      (inner ℝ x u) ^ 2 := by
  have h := congr_arg Matrix.toEuclideanLin (InnerProductSpace.symm_toEuclideanLin_rankOne x x)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [show (Matrix.vecMulVec (WithLp.ofLp x) (WithLp.ofLp x)).toEuclideanLin u =
      inner ℝ x u • x by simpa [star_trivial] using congr_arg (fun f ↦ f u) h.symm,
    real_inner_smul_right, real_inner_comm, sq]
private lemma contDiff_ite_inner {n : ℕ} {P : Prop} [Decidable P] {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (u : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun w ↦ if P then g (inner ℝ u w) else 0) := by
  by_cases h : P <;> simp only [h, ↓reduceIte]; exacts [(comp_inner_calc hg u).1, contDiff_const]
private lemma hessianMatrix_ite_inner {n : ℕ} {P : Prop} [Decidable P] {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (u θ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
      (fun w ↦ if P then g (inner ℝ u w) else 0) θ = (if P then deriv (deriv g) (inner ℝ u θ)
        else 0) • Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp u) := by
  by_cases h : P <;> simp only [h, ↓reduceIte, zero_smul]
  exacts [((comp_inner_calc hg u).2 θ).2, by ext i j; simp [TauCeti.hessianMatrix_apply]]
private noncomputable def looExpectedPairLoss (F : ℝ → ℝ) (q t : ℝ) : ℝ :=
  q * pairLoss F true t + (1 - q) * pairLoss F false t
private lemma contDiff_looExpectedPairLoss {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (q : ℝ) : ContDiff ℝ 2 (looExpectedPairLoss F q) :=
  (contDiff_const.mul (contDiff_pairLoss hF true)).add
    (contDiff_const.mul (contDiff_pairLoss hF false))
private lemma hasDerivAt_looExpectedPairLoss {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (q t : ℝ) : HasDerivAt (looExpectedPairLoss F q)
      ((F t - q) * (deriv F t / (F t * (1 - F t)))) t :=
  ((((contDiff_pairLoss hF true).differentiable (by norm_num) t).hasDerivAt.const_mul q).add
    (((contDiff_pairLoss hF false).differentiable (by norm_num) t).hasDerivAt.const_mul (1 - q)))
    |>.congr_deriv (by rw [deriv_pairLoss hF true t, deriv_pairLoss hF false t]; simp; ring)
private lemma deriv2_looExpectedPairLoss {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (q t : ℝ) : deriv (deriv (looExpectedPairLoss F q)) t =
      q * deriv (deriv (pairLoss F true)) t + (1 - q) * deriv (deriv (pairLoss F false)) t := by
  have hd (b : Bool) (s) := ((contDiff_pairLoss hF b).differentiable (by norm_num) s).hasDerivAt
  rw [show deriv (looExpectedPairLoss F q) = fun s ↦ q * deriv (pairLoss F true) s +
      (1 - q) * deriv (pairLoss F false) s from funext fun s ↦
        ((hd true s).const_mul q |>.add ((hd false s).const_mul (1 - q))).deriv]
  exact ((((contDiff_pairLoss hF true).differentiable_deriv_two t).hasDerivAt.const_mul q).add
    (((contDiff_pairLoss hF false).differentiable_deriv_two t).hasDerivAt.const_mul
      (1 - q))).deriv

/-! ### 1. Individual leave-one-out objective, calculus, and Hessian upper bound -/

/-- Predicate asserting that ordered pair `e` is incident to `item`. -/
def pairIncident {n : ℕ} (item : Fin n) (e : Pair n) : Prop := e.fst = item ∨ e.snd = item
@[simp] lemma pairIncident_iff {n : ℕ} (item : Fin n) (e : Pair n) :
    pairIncident item e ↔ e.fst = item ∨ e.snd = item := Iff.rfl
/-- Leave-one-out individual-DP negative log-likelihood replacing comparisons involving `item`
by their population expectation at `θs`. -/
noncomputable def indivLOONegLogLik {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L)
    (item : Fin n) (θs v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m * L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹ * (∑ e : Pair n,
    if e.fst = item ∨ e.snd = item then F (θs e.fst - θs e.snd) *
      pairLoss F true (inner ℝ (pairDiffVec e) v) + (1 - F (θs e.fst - θs e.snd)) *
      pairLoss F false (inner ℝ (pairDiffVec e) v) else 0) +
  ∑ k : Fin m, ∑ l : Fin L, if ¬((D k l).1.fst = item ∨ (D k l).1.snd = item) then
    pairLoss F (D k l).2 (inner ℝ (pairDiffVec (D k l).1) v) else 0
lemma indivLOONegLogLik_def {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L)
    (item : Fin n) (θs v : EuclideanSpace ℝ (Fin n)) : indivLOONegLogLik F D item θs v =
    (m * L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹ * (∑ e : Pair n, if e.fst = item ∨ e.snd = item
      then F (θs e.fst - θs e.snd) * pairLoss F true (inner ℝ (pairDiffVec e) v) +
        (1 - F (θs e.fst - θs e.snd)) * pairLoss F false (inner ℝ (pairDiffVec e) v) else 0) +
    ∑ k : Fin m, ∑ l : Fin L, if ¬((D k l).1.fst = item ∨ (D k l).1.snd = item) then
      pairLoss F (D k l).2 (inner ℝ (pairDiffVec (D k l).1) v) else 0 := by rfl
private lemma indivLOONegLogLik_eq {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L) (item : Fin n)
    (θs : EuclideanSpace ℝ (Fin n)) : indivLOONegLogLik F D item θs = fun v ↦ (m * L : ℝ) *
    (Fintype.card (Pair n) : ℝ)⁻¹ * (∑ e : Pair n, if e.fst = item ∨ e.snd = item then
      looExpectedPairLoss F (F (θs e.fst - θs e.snd)) (inner ℝ (pairDiffVec e) v) else 0) +
    ∑ k : Fin m, ∑ l : Fin L, if ¬((D k l).1.fst = item ∨ (D k l).1.snd = item) then
      pairLoss F (D k l).2 (inner ℝ (pairDiffVec (D k l).1) v) else 0 := by rfl
/-- `indivLOONegLogLik F D item θs` is $C^2$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_indivLOONegLogLik {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L) (item : Fin n)
    (θs : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ 2 (indivLOONegLogLik F D item θs) :=
  indivLOONegLogLik_eq F D item θs ▸ (contDiff_const.mul (ContDiff.sum fun e _ ↦
    contDiff_ite_inner (contDiff_looExpectedPairLoss hF _) (pairDiffVec e))).add (ContDiff.sum
    fun k _ ↦ ContDiff.sum fun l _ ↦ contDiff_ite_inner (contDiff_pairLoss hF (D k l).2) _)
/-- `indivLOONegLogLik F D item θs` is convex on `Set.univ`. -/
theorem convexOn_indivLOONegLogLik {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L) (item : Fin n)
    (θs : EuclideanSpace ℝ (Fin n)) : ConvexOn ℝ Set.univ (indivLOONegLogLik F D item θs) := by
  rw [indivLOONegLogLik_eq]
  refine ((convexOn_finset_sum Finset.univ fun e _ ↦ ?_).smul (by positivity)).add
    (convexOn_finset_sum Finset.univ fun k _ ↦ convexOn_finset_sum Finset.univ fun l _ ↦ ?_)
  · by_cases h : e.fst = item ∨ e.snd = item <;> simp only [h, ↓reduceIte]
    exacts [(((convexOn_pairLoss hF true).smul (hF.range_open _).1.le).add ((convexOn_pairLoss
        hF false).smul (sub_nonneg.mpr (hF.range_open _).2.le))).comp_linearMap
        (innerSL ℝ (pairDiffVec e)).toLinearMap, convexOn_const 0 convex_univ]
  · by_cases h : (D k l).1.fst = item ∨ (D k l).1.snd = item <;>
      simp only [h, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    exacts [convexOn_const 0 convex_univ,
      (convexOn_pairLoss hF (D k l).2).comp_linearMap (innerSL ℝ (pairDiffVec _)).toLinearMap]
private lemma hasGradientAt_const_mul_add {n : ℕ} (c : ℝ) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {df dg θ : EuclideanSpace ℝ (Fin n)} (hf : HasGradientAt f df θ)
    (hg : HasGradientAt g dg θ) : HasGradientAt (fun v ↦ c * f v + g v) (c • df + dg) θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  exact ((hf.const_smul c).add hg).congr_fderiv (by ext w; simp)
/-- Exact gradient of `indivLOONegLogLik F D item θs`. -/
theorem gradient_indivLOONegLogLik {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L) (item : Fin n)
    (θs v : EuclideanSpace ℝ (Fin n)) : gradient (indivLOONegLogLik F D item θs) v =
      ((m * L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹) • (∑ e : Pair n,
        if e.fst = item ∨ e.snd = item then ((F (v e.fst - v e.snd) - F (θs e.fst - θs e.snd)) *
          (deriv F (v e.fst - v e.snd) /
            (F (v e.fst - v e.snd) * (1 - F (v e.fst - v e.snd))))) • pairDiffVec e else 0) +
      ∑ k : Fin m, ∑ l : Fin L, if ¬((D k l).1.fst = item ∨ (D k l).1.snd = item) then
        deriv (pairLoss F (D k l).2) (v (D k l).1.fst - v (D k l).1.snd) •
          pairDiffVec (D k l).1 else 0 := by
  rw [indivLOONegLogLik_eq]
  refine (hasGradientAt_const_mul_add _ (hasGradientAt_finset_sum Finset.univ fun e _ ↦ ?_)
    (hasGradientAt_finset_sum Finset.univ fun k _ ↦
      hasGradientAt_finset_sum Finset.univ fun l _ ↦ ?_)).gradient
  · by_cases h : e.fst = item ∨ e.snd = item <;> simp only [h, ↓reduceIte]
    · have hg := ((comp_inner_calc (contDiff_looExpectedPairLoss hF (F (θs e.fst - θs e.snd)))
        (pairDiffVec e)).2 v).1
      rwa [(hasDerivAt_looExpectedPairLoss hF _ _).deriv, inner_pairDiffVec] at hg
    · simpa [hasGradientAt_iff_hasFDerivAt] using hasFDerivAt_const (0 : ℝ) v
  · by_cases h : (D k l).1.fst = item ∨ (D k l).1.snd = item <;>
      simp only [h, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    · simpa [hasGradientAt_iff_hasFDerivAt] using hasFDerivAt_const (0 : ℝ) v
    · simpa only [inner_pairDiffVec] using
        ((comp_inner_calc (contDiff_pairLoss hF (D k l).2) (pairDiffVec (D k l).1)).2 v).1
/-- Coordinate sum of the individual-DP LOO likelihood gradient vanishes identically. -/
theorem sum_gradient_indivLOONegLogLik_eq_zero {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L) (item : Fin n)
    (θs v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, gradient (indivLOONegLogLik F D item θs) v i = 0 := by
  have hs (P : Prop) [Decidable P] (c : ℝ) (e : Pair n) :
      ∑ i : Fin n, (if P then c • pairDiffVec e else 0) i = 0 := by
    split_ifs <;> simp [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_pairDiffVec]
  rw [gradient_indivLOONegLogLik hF D item θs v]
  simp_rw [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_eq_zero fun e _ ↦
    hs _ _ e, Finset.sum_comm, Finset.sum_eq_zero fun k _ ↦
      Finset.sum_comm.trans (Finset.sum_eq_zero fun l _ ↦ hs _ _ _), mul_zero, add_zero]
/-- Exact `item`-th coordinate of `gradient (indivLOONegLogLik F D item θs) v` written
symmetrically over `j ∈ Finset.univ.erase item`. -/
theorem gradient_indivLOONegLogLik_item {n m L : ℕ} (hn : 2 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L) (item : Fin n)
    (θs v : EuclideanSpace ℝ (Fin n)) : gradient (indivLOONegLogLik F D item θs) v item =
    (2 * (m * L : ℝ) / n / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase item,
      (F (v item - v j) - F (θs item - θs j)) *
        (deriv F (v item - v j) / (F (v item - v j) * (1 - F (v item - v j)))) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  rw [gradient_indivLOONegLogLik hF D item θs v]
  simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero (fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
      split_ifs with h <;> [simp; simp [pairDiffVec_eq_zero_of_not_mem h]]), add_zero,
    show (m * L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹ = 2 * (m * L : ℝ) / n / ((n : ℝ) - 1) by
      rw [card_pair_real]; field_simp [hn0, hn1]]
  congr 1; simp_rw [apply_ite (fun x : EuclideanSpace ℝ (Fin n) ↦ x item), PiLp.zero_apply]
  rw [← Finset.sum_filter (p := fun e : Pair n ↦ e.fst = item ∨ e.snd = item),
    sum_incident_eq_sum_erase]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; have hjm := Finset.ne_of_mem_erase hj
  split_ifs with h; · exact absurd h hjm
  rw [PiLp.smul_apply, smul_eq_mul, pairDiffVec_apply, mkPair_def]
  rcases lt_or_gt_of_ne hjm with hlt | hlt
  · have hFs := hF.symm (v item - v j); have hFss := hF.symm (θs item - θs j)
    have hFd := hF.deriv_neg (v item - v j); rw [neg_sub] at hFs hFss hFd
    split_ifs with hlt' <;> [simp only [Pair.fst_def, Pair.snd_def, hjm.symm, ↓reduceIte,
      hFs, hFss, hFd]; exact absurd hlt hlt']; ring
  · split_ifs with hlt' <;> [exact absurd hlt (not_lt.mpr hlt'.le);
      simp only [Pair.fst_def, Pair.snd_def, hjm.symm, ↓reduceIte]]; ring

private lemma sum_pairDiff_sq_le {n : ℕ} {ι : Type*} [Fintype ι] (e : ι → Pair n)
    (w bnd : ι → ℝ) (hw : ∀ x, w x ≤ bnd x) (hbn : ∀ x, 0 ≤ bnd x)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∑ x, w x * (u (e x).fst - u (e x).snd) ^ 2 ≤ 2 * ∑ i : Fin n, u i ^ 2 *
      ∑ x, (if (e x).fst = i ∨ (e x).snd = i then bnd x else 0) := by
  have hi_sum (p : Pair n) : ∑ i : Fin n, (if p.fst = i ∨ p.snd = i then u i ^ 2 else 0) =
      u p.fst ^ 2 + u p.snd ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.fst), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨p.ne.symm, Finset.mem_univ p.snd⟩), Finset.sum_eq_zero fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨(Finset.mem_erase.mp
          (Finset.mem_erase.mp hi).2).1.symm, (Finset.mem_erase.mp hi).1.symm⟩), add_zero]; simp
  calc _ ≤ ∑ x, bnd x * (2 * ∑ i : Fin n, if (e x).fst = i ∨ (e x).snd = i then u i ^ 2 else 0) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul (hw x) (by
          rw [hi_sum]; nlinarith [sq_nonneg (u (e x).fst + u (e x).snd)]) (sq_nonneg _) (hbn x)
    _ = _ := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
private lemma hessianMatrix_const_mul_add {n : ℕ} (c : ℝ) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc1 : ContDiff ℝ 2 f₁) (hc2 : ContDiff ℝ 2 f₂) (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (fun w ↦ c * f₁ w + f₂ w) v =
      c • TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f₁ v +
        TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f₂ v := by
  have hf2 : fderiv ℝ (fderiv ℝ (fun w ↦ c * f₁ w + f₂ w)) v =
      c • fderiv ℝ (fderiv ℝ f₁) v + fderiv ℝ (fderiv ℝ f₂) v := by
    rw [show fderiv ℝ (fun w ↦ c * f₁ w + f₂ w) = fun w ↦ c • fderiv ℝ f₁ w + fderiv ℝ f₂ w from
      funext fun w ↦ (((hc1.differentiable (by norm_num) w).hasFDerivAt.const_smul c).add
        (hc2.differentiable (by norm_num) w).hasFDerivAt).fderiv]
    exact ((((hc1.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num)
      v).hasFDerivAt.const_smul c).add ((hc2.fderiv_right (m := (1 : ℕ))
      (by norm_num)).differentiable (by norm_num) v).hasFDerivAt).fderiv
  ext i j; simp [TauCeti.hessianMatrix_apply, hf2]
private lemma hessianMatrix_sum_ite_inner {n : ℕ} {ι : Type*} (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] (g : ι → ℝ → ℝ) (hg : ∀ a ∈ s, ContDiff ℝ 2 (g a))
    (u : ι → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
        (fun w ↦ ∑ a ∈ s, if P a then g a (inner ℝ (u a) w) else 0) v =
      ∑ a ∈ s, (if P a then deriv (deriv (g a)) (inner ℝ (u a) v) else 0) •
        Matrix.vecMulVec (WithLp.ofLp (u a)) (WithLp.ofLp (u a)) :=
  (hessianMatrix_finset_sum s fun a ha ↦ contDiff_ite_inner (hg a ha) (u a)).trans
    (Finset.sum_congr rfl fun a ha ↦ hessianMatrix_ite_inner (hg a ha) (u a) v)

/-- Under `IndivDegreeEvent D` and `3 ≤ n`, the Hessian of `indivLOONegLogLik F D item θs` is
bounded above by `4 * κ₂ * (2 * (m * L : ℝ) / n) * ‖u‖^2`. -/
theorem hessianMatrix_indivLOONegLogLik_upper_of_indivDegreeEvent {n m L : ℕ} (hn3 : 3 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) {D : IndivDataset n m L}
    (hdeg : IndivDegreeEvent D) (item : Fin n) (θs v u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
        (indivLOONegLogLik F D item θs) v) u) ≤ 4 * κ₂ * (2 * (m * L : ℝ) / n) * ‖u‖ ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have hκ₂ := hF.κ₂_pos.le; set c_ml : ℝ := (m * L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹
  have hc_eq : c_ml = (2 * (m * L : ℝ) / n) / (n - 1) := by
    dsimp [c_ml]; rw [card_pair_real]; field_simp [hn0, hn1]
  let eD (kl : Fin m × Fin L) := (D kl.1 kl.2).1
  let w₁ (e : Pair n) := if e.fst = item ∨ e.snd = item then
    deriv (deriv (looExpectedPairLoss F (F (θs e.fst - θs e.snd)))) (v e.fst - v e.snd) else 0
  let w₂ (kl : Fin m × Fin L) := if ¬((eD kl).fst = item ∨ (eD kl).snd = item) then
    deriv (deriv (pairLoss F (D kl.1 kl.2).2)) (v (eD kl).fst - v (eD kl).snd) else 0
  let b₁ (e : Pair n) := if e.fst = item ∨ e.snd = item then κ₂ else 0
  let b₂ (kl : Fin m × Fin L) := if ¬((eD kl).fst = item ∨ (eD kl).snd = item) then κ₂ else 0
  have hup1 := mul_le_mul_of_nonneg_left (sum_pairDiff_sq_le (fun e ↦ e) w₁ b₁ (fun e ↦ by
    dsimp [w₁, b₁]; split_ifs
    · rw [deriv2_looExpectedPairLoss hF]; have hr := hF.range_open (θs e.fst - θs e.snd)
      nlinarith [hr.1, hr.2, (deriv2_pairLoss_bounds hF true (v e.fst - v e.snd)).2,
        (deriv2_pairLoss_bounds hF false (v e.fst - v e.snd)).2]
    · rfl) (fun _ ↦ by dsimp [b₁]; split_ifs <;> positivity) u) (by positivity : 0 ≤ c_ml)
  have hup2 := sum_pairDiff_sq_le eD w₂ b₂ (fun kl ↦ by dsimp [w₂, b₂]; split_ifs <;>
    [rfl; exact (deriv2_pairLoss_bounds hF _ _).2.le]) (fun _ ↦ by dsimp [b₂]; split_ifs <;>
    positivity) u
  have hcoord (i : Fin n) : c_ml * (∑ e : Pair n, if e.fst = i ∨ e.snd = i then b₁ e else 0) +
      ∑ kl, (if (eD kl).fst = i ∨ (eD kl).snd = i then b₂ kl else 0) ≤
        2 * κ₂ * (2 * (m * L : ℝ) / n) := by
    by_cases hi : i = item
    · subst hi; rw [show ∑ e : Pair n, (if e.fst = i ∨ e.snd = i then b₁ e else 0) = κ₂ * (n - 1)
        from by simp_rw [b₁, show ∀ e : Pair n, (if e.fst = i ∨ e.snd = i then if e.fst = i ∨
          e.snd = i then κ₂ else 0 else 0) = κ₂ * if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0
          from fun _ ↦ by split_ifs <;> ring, ← Finset.mul_sum, sum_pair_incident_one (by omega)
          i], Finset.sum_eq_zero fun _ _ ↦ by dsimp [b₂]; split_ifs <;> simp_all, add_zero,
        show c_ml * (κ₂ * ((n : ℝ) - 1)) = κ₂ * (2 * (m * L : ℝ) / n) by
          rw [hc_eq]; field_simp [hn1]]
      linarith [show 0 ≤ κ₂ * (2 * (m * L : ℝ) / n) by positivity]
    · rw [show ∑ e : Pair n, (if e.fst = i ∨ e.snd = i then b₁ e else 0) = κ₂ by
        rw [Finset.sum_eq_single (mkPair hi) (fun e _ hne ↦ by
          dsimp [b₁]; split_ifs with h1 h2 <;> [exact absurd (eq_mkPair_of_mem hi h1 h2) hne;
            rfl; rfl]) fun hm ↦ absurd (Finset.mem_univ _) hm]
        simp only [b₁, (mkPair_mem_both hi).1, (mkPair_mem_both hi).2, ↓reduceIte]]
      have h2 : ∑ kl, (if (eD kl).fst = i ∨ (eD kl).snd = i then b₂ kl else 0) ≤
          (3 / 2) * κ₂ * (2 * (m * L : ℝ) / n) := (Finset.sum_le_sum (g := fun kl ↦ κ₂ *
        if (eD kl).fst = i ∨ (eD kl).snd = i then (1 : ℝ) else 0) fun _ _ ↦ by
          dsimp [b₂]; split_ifs <;> simp [hκ₂]).trans <| by
          rw [← Finset.mul_sum, Fintype.sum_prod_type, ← indivDegree_def]
          exact (mul_le_mul_of_nonneg_left (indivDegreeEvent_iff.mp hdeg i).2 hκ₂).trans_eq
            (by ring)
      linarith [mul_le_mul_of_nonneg_right (hc_eq ▸ div_le_div_of_nonneg_left (by positivity)
        (by norm_num) (by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; linarith) :
        c_ml ≤ (2 * (m * L : ℝ) / n) / 2) hκ₂]
  have hfun : indivLOONegLogLik F D item θs = fun w ↦ c_ml * (∑ e : Pair n, if e.fst = item ∨
      e.snd = item then looExpectedPairLoss F (F (θs e.fst - θs e.snd))
        (inner ℝ (pairDiffVec e) w) else 0) + ∑ kl : Fin m × Fin L, if ¬((eD kl).fst = item ∨
      (eD kl).snd = item) then pairLoss F (D kl.1 kl.2).2 (inner ℝ (pairDiffVec (eD kl)) w)
      else 0 := funext fun w ↦ by simp [indivLOONegLogLik_eq, c_ml, eD, Fintype.sum_prod_type]
  calc
    _ = c_ml * ∑ e : Pair n, w₁ e * (u e.fst - u e.snd) ^ 2 +
          ∑ kl, w₂ kl * (u (eD kl).fst - u (eD kl).snd) ^ 2 := by
      rw [hfun, hessianMatrix_const_mul_add _ (ContDiff.sum fun _ _ ↦ contDiff_ite_inner
          (contDiff_looExpectedPairLoss hF _) _) (ContDiff.sum fun kl _ ↦ contDiff_ite_inner
          (contDiff_pairLoss hF (D kl.1 kl.2).2) _), hessianMatrix_sum_ite_inner Finset.univ _ _
          (fun _ _ ↦ contDiff_looExpectedPairLoss hF _), hessianMatrix_sum_ite_inner Finset.univ
          _ _ (fun _ _ ↦ contDiff_pairLoss hF _)]
      simp only [w₁, w₂, eD, inner_pairDiffVec, map_add, map_smul, map_sum, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.sum_apply, inner_add_right, real_inner_smul_right,
        inner_sum, inner_toEuclideanLin_vecMulVec]
    _ ≤ 2 * ∑ i : Fin n, u i ^ 2 * (c_ml * (∑ e, if e.fst = i ∨ e.snd = i then b₁ e else 0) +
          ∑ kl, if (eD kl).fst = i ∨ (eD kl).snd = i then b₂ kl else 0) :=
      (add_le_add hup1 hup2).trans_eq <| by
        rw [mul_left_comm c_ml 2, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ ≤ 2 * ∑ i : Fin n, u i ^ 2 * (2 * κ₂ * (2 * (m * L : ℝ) / n)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord i) (sq_nonneg _))
        (by norm_num)
    _ = 4 * κ₂ * (2 * (m * L : ℝ) / n) * ‖u‖ ^ 2 := by
      rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]; ring

/-- Coordinate sum of leave-one-out perturbed gradient descent iterates stays bounded by
`(|∑ i, w i|) / γ`. -/
theorem abs_sum_indivLOOGDIter_le {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L) (item : Fin n) {γ η : ℝ} (hγ : 0 < γ)
    (hη0 : 0 ≤ η) (hηγ : η * γ ≤ 1) (w : EuclideanSpace ℝ (Fin n))
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : ∑ i : Fin n, θs i = 0) (t : ℕ) :
    |∑ i : Fin n, perturbedGDIter (indivLOONegLogLik F D item θs) γ η w θs t i| ≤
      |∑ i : Fin n, w i| / γ :=
  abs_sum_perturbedGDIter_le
    (sum_gradient_indivLOONegLogLik_eq_zero hF D item θs) hγ hη0 hηγ hθs t

/-! ### 2. Simultaneous `j ≠ item` L2 LOO gradient-difference concentration -/

/-- Number of comparisons in `D` of unordered pair `e`. -/
def indivPairCount {n m L : ℕ} (D : IndivDataset n m L) (e : Pair n) : ℝ :=
  ∑ k : Fin m, ∑ l : Fin L, if (D k l).1 = e then 1 else 0
lemma indivPairCount_def {n m L : ℕ} (D : IndivDataset n m L) (e : Pair n) :
    indivPairCount D e = ∑ k : Fin m, ∑ l : Fin L, if (D k l).1 = e then 1 else 0 := by rfl
/-- Centered win-count residual sum for unordered pair `e` at parameter `θs`. -/
noncomputable def indivPairWinSum {n m L : ℕ} (F : ℝ → ℝ) (θs : EuclideanSpace ℝ (Fin n))
    (D : IndivDataset n m L) (e : Pair n) : ℝ := ∑ k : Fin m, ∑ l : Fin L,
  if (D k l).1 = e then F (θs e.fst - θs e.snd) - (if (D k l).2 then 1 else 0) else 0
lemma indivPairWinSum_def {n m L : ℕ} (F : ℝ → ℝ) (θs : EuclideanSpace ℝ (Fin n))
    (D : IndivDataset n m L) (e : Pair n) : indivPairWinSum F θs D e = ∑ k : Fin m, ∑ l : Fin L,
    if (D k l).1 = e then F (θs e.fst - θs e.snd) - (if (D k l).2 then 1 else 0) else 0 := by rfl
/-- Simultaneous degree and pair-level concentration event for the individual-DP dataset `D`. -/
def IndivPairRegEvent (n m L : ℕ) (F : ℝ → ℝ) (θs : EuclideanSpace ℝ (Fin n))
    (D : IndivDataset n m L) : Prop :=
  IndivDegreeEvent D ∧ (∀ item : Fin n, |indivDegree D item - 2 * (m * L : ℝ) / n| ≤
    12 * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) ∧
  ∀ e : Pair n, |indivPairCount D e - (m * L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹| ≤
      12 * max (Real.log n) (Real.sqrt ((2 * (m * L : ℝ) / n / n) * Real.log n)) ∧
    |indivPairWinSum F θs D e| ≤
      12 * max (Real.log n) (Real.sqrt ((2 * (m * L : ℝ) / n / n) * Real.log n))
@[simp] lemma indivPairRegEvent_iff (n m L : ℕ) (F : ℝ → ℝ) (θs : EuclideanSpace ℝ (Fin n))
    (D : IndivDataset n m L) : IndivPairRegEvent n m L F θs D ↔ IndivDegreeEvent D ∧
      (∀ item : Fin n, |indivDegree D item - 2 * (m * L : ℝ) / n| ≤
        12 * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) ∧
      ∀ e : Pair n, |indivPairCount D e - (m * L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹| ≤
          12 * max (Real.log n) (Real.sqrt ((2 * (m * L : ℝ) / n / n) * Real.log n)) ∧
        |indivPairWinSum F θs D e| ≤
          12 * max (Real.log n) (Real.sqrt ((2 * (m * L : ℝ) / n / n) * Real.log n)) := Iff.rfl
/-- Simultaneous off-coordinate $\ell_2$ gradient-difference event for the leave-one-out
objectives across all `item : Fin n` and `v : EuclideanSpace ℝ (Fin n)`. -/
def IndivPairLOOL2Event {n m L : ℕ} (F : ℝ → ℝ) (κ₁ : ℝ)
    (θs : EuclideanSpace ℝ (Fin n)) (D : IndivDataset n m L) : Prop :=
  ∀ item : Fin n, ∀ v : EuclideanSpace ℝ (Fin n), ∑ j ∈ Finset.univ.erase item,
    (gradient (indivNegLogLik F D) v j - gradient (indivLOONegLogLik F D item θs) v j) ^ 2 ≤
      300 * (κ₁ ^ 2 + κ₁ ^ 4) * (1 + ‖WithLp.ofLp (v - θs)‖ ^ 2) *
        (2 * (m * L : ℝ) / n) * Real.log n
@[simp] lemma indivPairLOOL2Event_iff {n m L : ℕ} (F : ℝ → ℝ) (κ₁ : ℝ)
    (θs : EuclideanSpace ℝ (Fin n)) (D : IndivDataset n m L) :
    IndivPairLOOL2Event F κ₁ θs D ↔ ∀ item : Fin n, ∀ v : EuclideanSpace ℝ (Fin n),
      ∑ j ∈ Finset.univ.erase item,
        (gradient (indivNegLogLik F D) v j - gradient (indivLOONegLogLik F D item θs) v j) ^ 2 ≤
        300 * (κ₁ ^ 2 + κ₁ ^ 4) * (1 + ‖WithLp.ofLp (v - θs)‖ ^ 2) *
          (2 * (m * L : ℝ) / n) * Real.log n := Iff.rfl
private lemma indivNegLogLik_sub_loo_off_coord {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L) {item j : Fin n} (hji : j ≠ item)
    (θs v : EuclideanSpace ℝ (Fin n)) :
    gradient (indivNegLogLik F D) v j - gradient (indivLOONegLogLik F D item θs) v j =
      ((indivPairCount D (mkPair hji) - (m * L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹) *
        (F (v (mkPair hji).fst - v (mkPair hji).snd) -
          F (θs (mkPair hji).fst - θs (mkPair hji).snd)) + indivPairWinSum F θs D (mkPair hji)) *
        (deriv F (v (mkPair hji).fst - v (mkPair hji).snd) /
          (F (v (mkPair hji).fst - v (mkPair hji).snd) *
            (1 - F (v (mkPair hji).fst - v (mkPair hji).snd)))) * pairDiffVec (mkPair hji) j := by
  set e₀ := mkPair hji; have h2 : e₀.fst = item ∨ e₀.snd = item := (mkPair_mem_both hji).2
  set dF := F (v e₀.fst - v e₀.snd) - F (θs e₀.fst - θs e₀.snd)
  set sc := deriv F (v e₀.fst - v e₀.snd) /
    (F (v e₀.fst - v e₀.snd) * (1 - F (v e₀.fst - v e₀.snd)))
  have hpd0 (e : Pair n) (hinc : e.fst = item ∨ e.snd = item) (hne : e ≠ e₀) :
      pairDiffVec e j = 0 := by_cases (fun hj : e.fst = j ∨ e.snd = j ↦
    absurd (eq_mkPair_of_mem hji hj hinc) hne) pairDiffVec_eq_zero_of_not_mem
  rw [gradient_indivNegLogLik hF D v, gradient_indivLOONegLogLik hF D item θs v]
  simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [sub_add_eq_sub_sub_swap, show (∑ k : Fin m, ∑ l : Fin L, deriv (pairLoss F (D k l).2)
      (v (D k l).1.fst - v (D k l).1.snd) * pairDiffVec (D k l).1 j) - ∑ k : Fin m, ∑ l : Fin L,
      (if ¬((D k l).1.fst = item ∨ (D k l).1.snd = item) then deriv (pairLoss F (D k l).2)
      (v (D k l).1.fst - v (D k l).1.snd) • pairDiffVec (D k l).1 else 0) j = (∑ k : Fin m,
      ∑ l : Fin L, ((if (D k l).1 = e₀ then (1 : ℝ) else 0) * dF + if (D k l).1 = e₀ then
      F (θs e₀.fst - θs e₀.snd) - (if (D k l).2 then 1 else 0) else 0)) * sc * pairDiffVec e₀ j
    by simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
       refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
       by_cases he : (D k l).1 = e₀
       · simp only [Pair.fst_def, Pair.snd_def] at h2; simp [he, h2, deriv_pairLoss hF, dF, sc]
       · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]; split_ifs with hinc
         exacts [by simp [hpd0 _ (by tauto) he], by simp [PiLp.smul_apply, smul_eq_mul]],
    show ∑ e : Pair n, (if e.fst = item ∨ e.snd = item then ((F (v e.fst - v e.snd) -
      F (θs e.fst - θs e.snd)) * (deriv F (v e.fst - v e.snd) / (F (v e.fst - v e.snd) *
      (1 - F (v e.fst - v e.snd))))) • pairDiffVec e else 0) j = dF * sc * pairDiffVec e₀ j by
      rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by split_ifs with hinc <;>
        [simp [hpd0 e hinc hne]; simp]) (fun h ↦ absurd (Finset.mem_univ e₀) h)]
      simp only [Pair.fst_def, Pair.snd_def] at h2; simp [h2, dF, sc],
    indivPairCount_def, indivPairWinSum_def]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
private lemma sum_incident_indivPairCount {n m L : ℕ} (D : IndivDataset n m L) (item : Fin n) :
    ∑ e ∈ Finset.univ.filter (fun e : Pair n ↦ e.fst = item ∨ e.snd = item), indivPairCount D e =
      indivDegree D item := by
  simp_rw [indivPairCount_def]; rw [Finset.sum_comm, indivDegree_def]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans <| Finset.sum_congr rfl fun l _ ↦
    by simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Deterministic implication: `IndivPairRegEvent` implies `IndivPairLOOL2Event` uniformly in
`v` whenever `3 ≤ n`. -/
theorem indivPairLOOL2Event_of_indivPairRegEvent {n m L : ℕ} (hn3 : 3 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    {θs : EuclideanSpace ℝ (Fin n)} {D : IndivDataset n m L}
    (hreg : IndivPairRegEvent n m L F θs D) : IndivPairLOOL2Event F κ₁ θs D := by
  intro item v; have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h3r : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set S : ℝ := 2 * (m * L : ℝ) / n; set μ : ℝ := (m * L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹
  set u : ℝ := ‖WithLp.ofLp (v - θs)‖; have hS : 0 ≤ S := by positivity
  have hμ : μ = S / (n - 1) := by dsimp [μ, S]; rw [card_pair_real]; field_simp [hn0, hn1.ne']
  have hterm {j : Fin n} (hji : j ≠ item) : (gradient (indivNegLogLik F D) v j -
      gradient (indivLOONegLogLik F D item θs) v j) ^ 2 ≤ (κ₁ ^ 4 / 2) * u ^ 2 *
      (indivPairCount D (mkPair hji) - μ) ^ 2 +
      2 * κ₁ ^ 2 * (indivPairWinSum F θs D (mkPair hji)) ^ 2 := by
    rw [indivNegLogLik_sub_loo_off_coord hF D hji θs v]; set e := mkPair hji
    set dF := F (v e.fst - v e.snd) - F (θs e.fst - θs e.snd)
    have hdF2 : dF ^ 2 ≤ ((κ₁ / 2) * u) ^ 2 :=
      sq_le_sq.mpr ((abs_link_diff_le hF θs v e).trans (le_abs_self _))
    have hsc2 : (deriv F (v e.fst - v e.snd) / (F (v e.fst - v e.snd) * (1 - F (v e.fst -
        v e.snd)))) ^ 2 ≤ κ₁ ^ 2 := pow_le_pow_left₀ (div_nonneg (hF.deriv_nonneg _) (mul_nonneg
      (hF.range_open _).1.le (sub_nonneg.mpr (hF.range_open _).2.le))) (hF.score_lt _).le 2
    have hsq2 : ((indivPairCount D e - μ) * dF + indivPairWinSum F θs D e) ^ 2 ≤ 2 *
        ((indivPairCount D e - μ) * dF) ^ 2 + 2 * (indivPairWinSum F θs D e) ^ 2 := by
      nlinarith [sq_nonneg ((indivPairCount D e - μ) * dF - indivPairWinSum F θs D e)]
    have hpv : pairDiffVec e j ^ 2 ≤ 1 :=
      (sq_le_sq.mpr ((abs_pairDiffVec_le_one e j).trans (le_abs_self _))).trans_eq (one_pow 2)
    have h1 := (mul_le_mul_of_nonneg_right (mul_le_mul hsq2 hsc2 (sq_nonneg _) (by positivity))
      (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hpv (by positivity))
    rw [mul_pow] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hdF2 (sq_nonneg (indivPairCount D e - μ)), sq_nonneg κ₁]
  let E_in := Finset.univ.filter (fun e : Pair n ↦ e.fst = item ∨ e.snd = item)
  let q (e : Pair n) := (κ₁ ^ 4 / 2) * u ^ 2 * (indivPairCount D e - μ) ^ 2 +
    2 * κ₁ ^ 2 * (indivPairWinSum F θs D e) ^ 2
  have hsplit : ∑ j ∈ Finset.univ.erase item, (gradient (indivNegLogLik F D) v j -
      gradient (indivLOONegLogLik F D item θs) v j) ^ 2 ≤ (κ₁ ^ 4 / 2) * u ^ 2 * (∑ e ∈ E_in,
      (indivPairCount D e - μ) ^ 2) + 2 * κ₁ ^ 2 * (∑ e ∈ E_in, (indivPairWinSum F θs D e) ^ 2) :=
    (Finset.sum_le_sum (g := fun j ↦ if h : j = item then 0 else q (mkPair h)) fun j hj ↦ by
      split_ifs with h; exacts [absurd h (Finset.ne_of_mem_erase hj), hterm h]).trans <| by
      rw [← sum_incident_eq_sum_erase item q, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
  have hdeg := sum_incident_indivPairCount D item
  have hcard : (E_in.card : ℝ) = n - 1 := by
    dsimp [E_in]; rw [Finset.card_filter, Nat.cast_sum]
    simpa using sum_pair_incident_one (by omega) item
  have hM0 (e : Pair n) : 0 ≤ indivPairCount D e :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hWM (e : Pair n) : |indivPairWinSum F θs D e| ≤ indivPairCount D e := by
    rw [indivPairWinSum_def, indivPairCount_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    by_cases h1 : (D k l).1 = e
    · have := hF.range_open (θs e.fst - θs e.snd); simp only [h1, ↓reduceIte, Pair.fst_def,
        Pair.snd_def] at *; cases (D k l).2 <;> simp [abs_le] <;> constructor <;> linarith
    · simp [h1]
  have hSn_eq : 2 * (m * L : ℝ) / n / n = S / n := rfl
  have hsum_M : ∑ e ∈ E_in, (indivPairCount D e - μ) ^ 2 ≤ 144 * S * Real.log n ∧
      ∑ e ∈ E_in, (indivPairWinSum F θs D e) ^ 2 ≤ 144 * S * Real.log n := by
    by_cases hSn : S / n ≤ Real.log n
    · have hb (e) : |indivPairCount D e - μ| ≤ 12 * Real.log n := by
        simpa only [μ, hSn_eq, max_eq_left (Real.sqrt_le_iff.mpr ⟨hlog,
          show (S / n) * Real.log n ≤ (Real.log n) ^ 2 by nlinarith⟩)] using (hreg.2.2 e).1
      have hdl : indivDegree D item ≤ (3 / 2) * S := by
        simpa [S, show (3 : ℝ) * (m * L : ℝ) / n = (3 / 2) * (2 * (m * L : ℝ) / n) by ring] using
          (indivDegreeEvent_iff.mp hreg.1 item).2
      have hμs : ∑ _e ∈ E_in, μ = S := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard, hμ]; field_simp [hn1.ne']
      have hμ_le : μ ≤ (3 / 2) * Real.log n := by
        rw [hμ, div_le_iff₀ hn1]; nlinarith [div_mul_cancel₀ S hn0]
      refine ⟨(Finset.sum_le_sum (g := fun e ↦ 12 * Real.log n * (indivPairCount D e + μ))
          fun e _ ↦ by
            rw [← sq_abs, sq]; exact mul_le_mul (hb e) ((abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (hM0 e), abs_of_nonneg (by positivity : 0 ≤ μ)]))
              (abs_nonneg _) (by positivity)).trans <| by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hdeg, hμs]
          nlinarith [mul_nonneg hS hlog],
        (Finset.sum_le_sum (g := fun e ↦ 13.5 * Real.log n * indivPairCount D e) fun e _ ↦ by
          rw [← sq_abs, sq]; exact (mul_le_mul (hWM e) (hWM e) (abs_nonneg _) (hM0 e)).trans
            (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hb e)).2]) (hM0 e))).trans <| by
          rw [← Finset.mul_sum, hdeg]; nlinarith [mul_nonneg hS hlog]⟩
    · have hmax : max (Real.log n) (Real.sqrt ((S / n) * Real.log n)) =
          Real.sqrt ((S / n) * Real.log n) := max_eq_right (Real.le_sqrt_of_sq_le
        (by rw [sq]; exact mul_le_mul_of_nonneg_right (lt_of_not_ge hSn).le hlog))
      have hsq_sum (f : Pair n → ℝ) (hf : ∀ e, |f e| ≤ 12 * Real.sqrt ((S / n) * Real.log n)) :
          ∑ e ∈ E_in, (f e) ^ 2 ≤ 144 * S * Real.log n :=
        (Finset.sum_le_sum (g := fun _ ↦ 144 * (S / n) * Real.log n) fun e _ ↦
          (sq_abs (f e)).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _) (hf e) 2).trans_eq
            (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring))).trans <| by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard]
          exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)).trans_eq
            (by field_simp [hn0])
      exact ⟨hsq_sum _ fun e ↦ by simpa only [hSn_eq, hmax] using (hreg.2.2 e).1,
        hsq_sum _ fun e ↦ by simpa only [hSn_eq, hmax] using (hreg.2.2 e).2⟩
  have h1 : 144 * (κ₁ ^ 4 / 2 * u ^ 2 + 2 * κ₁ ^ 2) * (S * Real.log n) ≤ 300 * (κ₁ ^ 2 +
      κ₁ ^ 4) * (1 + u ^ 2) * (S * Real.log n) := mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg κ₁, sq_nonneg (κ₁ * u)]) (mul_nonneg hS hlog)
  linarith [hsplit, mul_le_mul_of_nonneg_left hsum_M.1 (by positivity : 0 ≤ (κ₁ ^ 4 / 2) * u ^ 2),
    mul_le_mul_of_nonneg_left hsum_M.2 (by positivity : 0 ≤ 2 * κ₁ ^ 2), h1]
private lemma measureReal_lt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (f : Ω → ℝ) (c : ℝ) : μ.real { x | c < f x } ≤ μ.real { x | c ≤ f x } :=
  measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)

/-- Expectation of `h` under a weighted sum of Dirac measures on `α × Bool`. -/
lemma integral_pairBoolSum {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {q : α → ℝ} (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (h : α × Bool → ℝ) :
    ∫ c, h c ∂(∑ a : α, (ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹ * q a) •
        Measure.dirac (a, true) + ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹ * (1 - q a)) •
        Measure.dirac (a, false))) =
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (q a * h (a, true) + (1 - q a) * h (a, false)) := by
  let c₀ : ℝ := (Fintype.card α : ℝ)⁻¹; have hc₀ : 0 ≤ c₀ := inv_nonneg.mpr (Nat.cast_nonneg _)
  let ν (a : α) := ENNReal.ofReal (c₀ * q a) • Measure.dirac (a, true) +
    ENNReal.ofReal (c₀ * (1 - q a)) • Measure.dirac (a, false)
  have hsum (s : Finset α) : IsFiniteMeasure (∑ a ∈ s, ν a) ∧ ∫ x, h x ∂(∑ a ∈ s, ν a) =
      c₀ * ∑ a ∈ s, (q a * h (a, true) + (1 - q a) * h (a, false)) := by
    classical induction s using Finset.induction_on with
    | empty => exact ⟨by rw [Finset.sum_empty]; infer_instance, by simp⟩
    | insert a s ha ih =>
      obtain ⟨_, hs⟩ := ih; rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfin (r) (x : α × Bool) : IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac x) :=
        ⟨by simp [Measure.dirac_apply' _ MeasurableSet.univ, ENNReal.ofReal_lt_top]⟩
      have _ := hfin (c₀ * q a) (a, true); have _ := hfin (c₀ * (1 - q a)) (a, false)
      refine ⟨inferInstance, ?_⟩
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite, hs,
        show ν a = _ from rfl, integral_add_measure Integrable.of_finite Integrable.of_finite]
      simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal
        (mul_nonneg hc₀ (hq0 a)), ENNReal.toReal_ofReal (mul_nonneg hc₀ (sub_nonneg.mpr (hq1 a)))]
      ring
  exact (hsum Finset.univ).2

/-- Bernstein exponential tail bound for sums of bounded independent mean-zero random variables
on a finite product probability space `Measure.pi μ`. -/
lemma bernstein_pi_exp_tail {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ e, MeasurableSpace (α e)] [∀ e, DiscreteMeasurableSpace (α e)]
    (μ : ∀ e, Measure (α e)) [∀ e, IsProbabilityMeasure (μ e)] (f : ∀ e, α e → ℝ) (n k : ℕ)
    (b V t : ℝ) (hn : 1 ≤ n) (hb : 0 < b) (ht : 0 < t) (hmean : ∀ e, ∫ x, f e x ∂(μ e) = 0)
    (hbd : ∀ e x, |f e x| ≤ b) (hvar : ∑ e, ∫ x, (f e x) ^ 2 ∂(μ e) ≤ V)
    (hexp : (k : ℝ) * Real.log n * (2 * (V + b * t / 3)) ≤ t ^ 2) :
    (Measure.pi μ).real { ω | t ≤ |∑ e, f e (ω e)| } ≤ 2 * (n : ℝ) ^ (-(k : ℤ)) := by
  let P := Measure.pi μ; let Z : ι → (∀ e, α e) → ℝ := fun e ↦ f e ∘ Function.eval e
  have hpi (e) (g : α e → ℝ) : ∫ ω, g (ω e) ∂P = ∫ x, g x ∂(μ e) := by
    rw [← (measurePreserving_eval μ e).map_eq, integral_map (measurable_pi_apply e).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  have hZi : iIndepFun Z P := iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hZm (e) : AEMeasurable (Z e) P :=
    (Measurable.of_discrete.comp (measurable_pi_apply e)).aemeasurable
  have hZb (e) : ∀ᵐ ω ∂P, |Z e ω| ≤ b := ae_of_all _ fun ω ↦ hbd e (ω e)
  have hZL (e) (_ : e ∈ Finset.univ) : MemLp (Z e) 2 P :=
    MemLp.of_bound (hZm e).aestronglyMeasurable b (by simpa using hZb e)
  set v : ℝ := ∑ e, ∫ ω, Z e ω ^ 2 ∂P
  have hv_le : v ≤ V := (Finset.sum_congr rfl fun e _ ↦ hpi e (fun x ↦ (f e x) ^ 2)).trans_le hvar
  rcases (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ v).eq_or_lt
    with hv0 | hv_pos
  · have h1 := hZi.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hZL hv0.symm ht
    have h2 := (hZi.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
      |>.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero (fun e he ↦ (hZL e he).neg)
      (by simpa only [Function.comp_apply, neg_sq] using hv0.symm) ht
    simp only [Function.comp_apply, Finset.sum_neg_distrib] at h2
    exact (TauCeti.measureReal_le_abs_le_add.trans (by linarith) : P.real { ω | t ≤ |∑ e, Z e ω| }
      ≤ 0).trans (by positivity)
  · have h1 : -t ^ 2 / (2 * (v + b * t / 3)) ≤ -(k : ℝ) * Real.log n := by
      rw [neg_div, neg_mul, neg_le_neg_iff]
      exact ((le_div_iff₀ (by linarith [mul_pos hb ht])).mpr hexp).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith))
    exact (hZi.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (s := Finset.univ)
      (fun e _ ↦ hZm e) (fun e _ ↦ (hpi e (f e)).trans (hmean e)) (fun e _ ↦ hZb e) hb hv_pos
      ht.le).trans <| (mul_le_mul_of_nonneg_left (exp_neg_bennettRate_le_exp_neg_bernstein hb
      hv_pos ht.le) (by norm_num)).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1)
      (by norm_num)).trans_eq (by
        rw [show -(k : ℝ) * Real.log n = -((k : ℕ) * Real.log n) by ring, Real.exp_neg,
          Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (by omega : 0 < n)), zpow_neg,
          zpow_natCast])
private lemma integral_indivSingleLaw {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hρ : IsPairwiseProbMatrix ρ) (h : Pair n × Bool → ℝ) :
    ∫ c, h c ∂(indivSingleLaw ρ) = (Fintype.card (Pair n) : ℝ)⁻¹ * ∑ e : Pair n,
      (ρ e.fst e.snd * h (e, true) + (1 - ρ e.fst e.snd) * h (e, false)) :=
  indivSingleLaw_def ρ ▸ integral_pairBoolSum (α := Pair n)
    (fun e ↦ hρ.nonneg e.fst e.snd) (fun e ↦ hρ.le_one e.fst e.snd) h
private lemma indiv_bernstein_exp_tail {n m L : ℕ} (k : ℕ) {ρ : Fin n → Fin n → ℝ} (hn : 2 ≤ n)
    (hρ : IsPairwiseProbMatrix ρ) (g : Pair n × Bool → ℝ) (b v₁ t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (hmean : ∫ c, g c ∂(indivSingleLaw ρ) = 0) (hbd : ∀ c, |g c| ≤ b)
    (hvar₁ : ∫ c, (g c) ^ 2 ∂(indivSingleLaw ρ) ≤ v₁)
    (hexp : (k : ℝ) * Real.log n * (2 * ((m : ℝ) * (L : ℝ) * v₁ + b * t / 3)) ≤ t ^ 2) :
    (indivDataMeasure m L ρ).real { D | t ≤ |∑ j : Fin m, ∑ l : Fin L, g (D j l)| } ≤
      2 * (n : ℝ) ^ (-(k : ℤ)) := by
  have _ := isProbabilityMeasure_indivSingleLaw hn hρ
  let eC := MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin L) ↦ Pair n × Bool
  have hmp : MeasurePreserving eC (Measure.pi fun _ : (_ : Fin m) × Fin L ↦ indivSingleLaw ρ)
      (indivDataMeasure m L ρ) := by
    rw [indivDataMeasure_def]; simp_rw [indivUserLaw_def]
    exact TauCeti.measurePreserving_piCurry fun _ _ ↦ indivSingleLaw ρ
  rw [← hmp.map_eq, measureReal_def, eC.map_apply, ← measureReal_def]
  simpa only [Set.preimage_ofPred_eq, show ∀ ω : ((_ : Fin m) × Fin L) → Pair n × Bool,
    ∑ p, g (ω p) = ∑ j : Fin m, ∑ l : Fin L, g (eC ω j l) from fun _ ↦ Fintype.sum_sigma _]
    using bernstein_pi_exp_tail (fun _ : (_ : Fin m) × Fin L ↦ indivSingleLaw ρ) (fun _ ↦ g) n k b
      ((m : ℝ) * (L : ℝ) * v₁) t (by omega) hb ht (fun _ ↦ hmean) (fun _ ↦ hbd)
      ((Finset.sum_le_sum fun _ _ ↦ hvar₁).trans_eq
        (by simp [Fintype.card_sigma, Nat.cast_mul])) hexp
private lemma indiv_count_tail {n m L k : ℕ} {ρ : Fin n → Fin n → ℝ} (hn : 2 ≤ n)
    (hρ : IsPairwiseProbMatrix ρ) (P : Pair n → Prop) [DecidablePred P] {p t : ℝ}
    (hp : (Fintype.card (Pair n) : ℝ)⁻¹ * ∑ e : Pair n, (if P e then (1 : ℝ) else 0) = p)
    (ht : 0 < t) (hexp : (k : ℝ) * Real.log n * (2 * ((m : ℝ) * (L : ℝ) * p + t / 3)) ≤ t ^ 2) :
    (indivDataMeasure m L ρ).real { D | t ≤ |∑ j : Fin m, ∑ l : Fin L,
      ((if P (D j l).1 then (1 : ℝ) else 0) - p)| } ≤ 2 * (n : ℝ) ^ (-(k : ℤ)) := by
  let g (c : Pair n × Bool) := (if P c.1 then (1 : ℝ) else 0) - p
  have hc : (Fintype.card (Pair n) : ℝ) ≠ 0 := by
    rw [card_pair_real]; have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; exact ne_of_gt (by nlinarith)
  have hp0 : 0 ≤ p := by rw [← hp]; positivity
  have hp1 : p ≤ 1 := by
    rw [← hp]; exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
      fun _ _ ↦ by split_ifs <;> norm_num) (by positivity)).trans_eq (by simp [hc])
  refine indiv_bernstein_exp_tail k hn hρ g 1 p t zero_lt_one ht (by
      rw [integral_indivSingleLaw hρ, show (∑ e : Pair n, (ρ e.fst e.snd * g (e, true) +
        (1 - ρ e.fst e.snd) * g (e, false))) = ∑ e : Pair n, ((if P e then (1 : ℝ) else 0) - p)
        from Finset.sum_congr rfl fun _ _ ↦ by dsimp [g]; ring, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub, hp, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul, sub_self])
    (fun c ↦ by dsimp [g]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith) (by
      rw [integral_indivSingleLaw hρ, show (∑ e : Pair n, (ρ e.fst e.snd * g (e, true) ^ 2 +
        (1 - ρ e.fst e.snd) * g (e, false) ^ 2)) = ∑ e : Pair n, ((1 - 2 * p) * (if P e then
        (1 : ℝ) else 0) + p ^ 2) from Finset.sum_congr rfl fun _ _ ↦ by dsimp [g]; split_ifs <;>
        ring, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_add, mul_left_comm (Fintype.card (Pair n) : ℝ)⁻¹, hp, ← mul_assoc
        (Fintype.card (Pair n) : ℝ)⁻¹, inv_mul_cancel₀ hc, one_mul]; nlinarith [sq_nonneg p])
    (by simpa using hexp)

/-- High-probability concentration for `IndivPairRegEvent` (`1 - 8 n^{-10}`) under
`100 * n * log n ≤ m * L` and `3 ≤ n`. -/
theorem indivPairRegEvent_concentration {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hmL : 100 * (n : ℝ) * Real.log n ≤ (m * L : ℝ)) (θs : EuclideanSpace ℝ (Fin n)) :
    (indivDataMeasure m L (parametricProbMatrix F θs)).real
      { D | ¬ IndivPairRegEvent n m L F θs D } ≤ 8 * (n : ℝ) ^ (-10 : ℤ) := by
  have hρ := isPairwiseProbMatrix_parametric hF θs
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) (by omega) hρ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; linarith
  set S : ℝ := 2 * (m * L : ℝ) / n; set invC : ℝ := (Fintype.card (Pair n) : ℝ)⁻¹
  let P := indivDataMeasure m L (parametricProbMatrix F θs)
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  have hS_ge : 200 * Real.log n ≤ S := (le_div_iff₀ hn_pos).mpr (by linarith)
  have hdeg_tail (i : Fin n) {t : ℝ} (ht : 0 < t)
      (hx : (11 : ℝ) * Real.log n * (2 * (S + t / 3)) ≤ t ^ 2) :
      P.real { D | t ≤ |indivDegree D i - S| } ≤ 2 * (n : ℝ) ^ (-11 : ℤ) := by
    have hsum (D : IndivDataset n m L) : ∑ k : Fin m, ∑ l : Fin L, ((if (D k l).1.fst = i ∨
        (D k l).1.snd = i then (1 : ℝ) else 0) - 2 / n) = indivDegree D i - S := by
      simp [indivDegree_def, S]; ring
    have hp : invC * ∑ e : Pair n, (if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0) = 2 / n := by
      dsimp [invC]; rw [sum_pair_incident_one (by omega) i, card_pair_real]
      field_simp [hn_pos.ne', hn1.ne']
    have ht' := indiv_count_tail (m := m) (L := L) (k := 11) (by omega) hρ
      (fun e : Pair n ↦ e.fst = i ∨ e.snd = i) hp ht
      (by rwa [show (m : ℝ) * L * (2 / n) = S by dsimp [S]; ring])
    simp only [hsum] at ht'; exact ht'.trans_eq (by norm_num)
  have hsum_n {Q : Fin n → IndivDataset n m L → Prop} (hQ : ∀ i, P.real { D | Q i D } ≤ 2 *
      (n : ℝ) ^ (-11 : ℤ)) : P.real (⋃ i : Fin n, { D | Q i D }) ≤ 2 * (n : ℝ) ^ (-10 : ℤ) :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ ↦ hQ i).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
        ← zpow_one_add₀ hn_pos.ne']; norm_num)
  have hE1 : P.real { D | ¬ IndivDegreeEvent D } ≤ 2 * (n : ℝ) ^ (-10 : ℤ) :=
    (measureReal_mono fun D hD ↦ by
      simp only [indivDegreeEvent_iff, not_forall, not_and_or, not_le, Set.mem_iUnion,
        Set.mem_ofPred_eq] at hD ⊢
      have : (m * L : ℝ) / n = S / 2 := by dsimp [S]; ring
      have : 3 * (m * L : ℝ) / n = 3 * S / 2 := by dsimp [S]; ring
      rcases hD with ⟨i, h | h⟩
      · exact ⟨i, by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)⟩
      · exact ⟨i, le_trans (by linarith) (le_abs_self _)⟩).trans (hsum_n fun i ↦
      hdeg_tail i (t := S / 2) (by positivity) (by nlinarith [mul_pos hS_pos hlog]))
  have hE2 : P.real { D | ∃ item : Fin n, 12 * Real.sqrt (S * Real.log n) <
      |indivDegree D item - S| } ≤ 2 * (n : ℝ) ^ (-10 : ℤ) := by
    rw [Set.ofPred_exists]; exact hsum_n fun item ↦ (measureReal_lt_le _ _).trans (hdeg_tail item
      (t := 12 * Real.sqrt (S * Real.log n)) (by positivity) <| by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [mul_pos hS_pos hlog, Real.sqrt_le_iff.mpr ⟨by positivity,
          show S * Real.log n ≤ (S / 14) ^ 2 by rw [div_pow]; nlinarith⟩])
  set μ : ℝ := (m * L : ℝ) * invC
  set t_e : ℝ := 12 * max (Real.log n) (Real.sqrt ((S / n) * Real.log n))
  have hμ_le : μ ≤ (3 / 2) * (S / n) := by
    rw [show μ = S / (n - 1) by dsimp [μ, S, invC]; rw [card_pair_real]; field_simp [hn_pos.ne',
      hn1.ne'], show (3 / 2 : ℝ) * (S / n) = (3 * S) / (2 * n) by ring, div_le_div_iff₀ hn1
      (by positivity)]; have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; nlinarith
  have hexp_e : (12 : ℝ) * Real.log n * (2 * ((3 / 2) * (S / n) + 1 * t_e / 3)) ≤ t_e ^ 2 := by
    by_cases hS : S / n ≤ Real.log n
    · rw [show t_e = 12 * Real.log n from congrArg (12 * ·) (max_eq_left (Real.sqrt_le_iff.mpr
        ⟨hlog.le, by nlinarith⟩))]; nlinarith [sq_nonneg (Real.log n)]
    · rw [show t_e = 12 * Real.sqrt ((S / n) * Real.log n) from congrArg (12 * ·) (max_eq_right
        (Real.le_sqrt_of_sq_le (by rw [sq]; nlinarith [lt_of_not_ge hS]))), mul_pow, Real.sq_sqrt
        (by positivity)]; have hrt := Real.sqrt_le_iff.mpr ⟨by positivity, show (S / n) *
        Real.log n ≤ (S / n) ^ 2 by nlinarith [lt_of_not_ge hS]⟩
      nlinarith [mul_pos (div_pos hS_pos hn_pos) hlog, mul_le_mul_of_nonneg_left hrt hlog.le]
  have hE3 : P.real { D | ∃ e : Pair n, t_e < |indivPairCount D e - μ| ∨
      t_e < |indivPairWinSum F θs D e| } ≤ 2 * (n : ℝ) ^ (-10 : ℤ) := by
    rw [Set.ofPred_exists]; simp_rw [Set.ofPred_or]
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 4 * (n : ℝ) ^ (-12 : ℤ)) fun e _ ↦ ?_).trans ?_)
    · have hexp' : (12 : ℝ) * Real.log n * (2 * ((m : ℝ) * (L : ℝ) * invC + 1 * t_e / 3)) ≤
          t_e ^ 2 := (by gcongr : _ ≤ (12 : ℝ) * Real.log n * (2 * ((3 / 2) * (S / n) +
        1 * t_e / 3))).trans hexp_e
      have hM_tail : P.real { D | t_e < |indivPairCount D e - μ| } ≤ 2 * (n : ℝ) ^ (-12 : ℤ) :=
        (measureReal_lt_le _ _).trans <| by
          have hsum (D : IndivDataset n m L) : ∑ k : Fin m, ∑ l : Fin L, ((if (D k l).1 = e then
              (1 : ℝ) else 0) - invC) = indivPairCount D e - μ := by
            simp [indivPairCount_def, μ]; ring
          have ht := indiv_count_tail (m := m) (L := L) (k := 12) (by omega) hρ (fun e' ↦ e' = e)
            (p := invC) (t := t_e) (by simp [invC]) (by positivity) (by simpa using hexp')
          simp only [hsum] at ht; exact ht.trans_eq (by norm_num)
      have hρ0 := hρ.nonneg e.fst e.snd; have hρ1 := hρ.le_one e.fst e.snd
      let gW (c : Pair n × Bool) := if c.1 = e then
        parametricProbMatrix F θs e.fst e.snd - (if c.2 then 1 else 0) else 0
      have hW_tail : P.real { D | t_e < |indivPairWinSum F θs D e| } ≤ 2 * (n : ℝ) ^ (-12 : ℤ) :=
        (measureReal_lt_le _ _).trans <| by
          have hsum (D) : ∑ k : Fin m, ∑ l : Fin L, gW (D k l) = indivPairWinSum F θs D e := by
            simp only [gW, indivPairWinSum_def, parametricProbMatrix_def]
          have ht := indiv_bernstein_exp_tail (m := m) (L := L) 12 (by omega) hρ gW 1 invC t_e
            zero_lt_one (by positivity) (by rw [integral_indivSingleLaw hρ, Finset.sum_eq_zero
              fun e' _ ↦ by by_cases he' : e' = e <;> simp [gW, he']; ring, mul_zero])
            (fun c ↦ by
              by_cases hc : c.1 = e
              · cases hc2 : c.2 <;> simp only [gW, hc, hc2, Bool.false_eq_true, ↓reduceIte,
                  sub_zero, abs_le] <;> constructor <;> linarith
              · simp [gW, hc]) (by
              rw [integral_indivSingleLaw hρ, Finset.sum_eq_single e (fun _ _ hne ↦ by
                simp [gW, hne]) (fun hm ↦ absurd (Finset.mem_univ e) hm)]
              dsimp [gW]; simp only [↓reduceIte, sub_zero]
              have hsq := sq_nonneg (parametricProbMatrix F θs e.fst e.snd - 1 / 2)
              exact (mul_le_mul_of_nonneg_left (by nlinarith)
                (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (mul_one _)) (by simpa using hexp')
          simp only [hsum] at ht; exact ht.trans_eq (by norm_num)
      exact (measureReal_union_le _ _).trans ((add_le_add hM_tail hW_tail).trans_eq (by ring))
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by rw [card_pair_real]; nlinarith :
          (Fintype.card (Pair n) : ℝ) ≤ (n : ℝ) ^ 2 / 2) (by positivity)).trans_eq <| by
        rw [show ((n : ℝ) ^ 2 / 2) * (4 * (n : ℝ) ^ (-12 : ℤ)) = 2 * ((n : ℝ) ^ (2 : ℤ) *
          (n : ℝ) ^ (-12 : ℤ)) by rw [show (n : ℝ) ^ (2 : ℤ) = (n : ℝ) ^ 2 by norm_cast]; ring,
          ← zpow_add₀ hn_pos.ne']; norm_num
  exact (measureReal_mono fun D hD ↦ by
      simp only [indivPairRegEvent_iff, not_and_or, not_forall, not_le, Set.mem_union,
        Set.mem_ofPred_eq] at hD ⊢; rcases hD with h1 | h2 | ⟨e, h3 | h4⟩
      exacts [Or.inl (Or.inl h1), Or.inl (Or.inr h2), Or.inr ⟨e, Or.inl h3⟩,
        Or.inr ⟨e, Or.inr h4⟩]).trans ((measureReal_union_le _ _).trans <| (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE1 hE2)) hE3).trans <| by
    linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (-10 : ℤ) by positivity])
end Papers.arxiv_2507_09388
