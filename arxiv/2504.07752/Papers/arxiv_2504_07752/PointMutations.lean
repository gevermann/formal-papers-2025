module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2504_07752.PointMutationCells

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
# Point-Crossing Mutations (`obs:point-mutation`)

Formalization of labeled point-set regions $R_\sigma(Q)$, affine hyperplane functionals, and
crossing mutations (`obs:point-mutation`) from Section 4 (`sec:g-space`) of Streltsova–Wagner
(`arXiv:2504.07752v1`), proved under standard Lean axioms.

## Main declarations

- `regionOfLabeledPoints`, `hyperplaneFun`, `hyperplaneFun_self`,
  `hyperplaneFun_eq_zero_of_mem_affineSpan`: open regions $R_\sigma(Q)$ on $\mathrm{aff}(Q)$ and
  canonical determinant hyperplane functional.
- `obs_point_mutation`, `obs_point_mutation_path`: neighborhood and continuous-path forms of
  Observation `obs:point-mutation`.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 4 (`sec:g-space`, L756–767): `regionOfLabeledPoints`, `hyperplaneFun`,
  `obs_point_mutation`, `obs_point_mutation_path`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

section PointMutations

/-- Open region $R_\sigma(Q)$ in $\mathrm{aff}(Q) \subset \mathbb{R}^d$ associated with a labeled
$d$-tuple $Q : \mathrm{Fin}\, d \to \mathrm{Fin}\, d \to \mathbb{R}$ and subset
$\sigma \subseteq \mathrm{Fin}\, d$: affine combinations $\sum_i \alpha_i Q_i$
($\sum_i \alpha_i = 1$) with $\alpha_i > 0$ for $i \in \sigma$ and $\alpha_i < 0$ for
$i \notin \sigma$. -/
def regionOfLabeledPoints {d : ℕ} (Q : Fin d → Fin d → ℝ) (σ : Finset (Fin d)) :
    Set (Fin d → ℝ) :=
  {x | ∃ α : Fin d → ℝ, (∑ i : Fin d, α i = 1) ∧
    (∀ i ∈ σ, 0 < α i) ∧ (∀ i ∉ σ, α i < 0) ∧ x = ∑ i : Fin d, α i • Q i}

lemma regionOfLabeledPoints_def {d : ℕ} (Q : Fin d → Fin d → ℝ) (σ : Finset (Fin d)) :
    regionOfLabeledPoints Q σ =
      {x | ∃ α : Fin d → ℝ, (∑ i : Fin d, α i = 1) ∧
        (∀ i ∈ σ, 0 < α i) ∧ (∀ i ∉ σ, α i < 0) ∧ x = ∑ i : Fin d, α i • Q i} := by
  rfl

@[simp, grind =]
lemma mem_regionOfLabeledPoints_iff {d : ℕ} (Q : Fin d → Fin d → ℝ) (σ : Finset (Fin d))
    (x : Fin d → ℝ) :
    x ∈ regionOfLabeledPoints Q σ ↔
      ∃ α : Fin d → ℝ, (∑ i : Fin d, α i = 1) ∧
        (∀ i ∈ σ, 0 < α i) ∧ (∀ i ∉ σ, α i < 0) ∧ x = ∑ i : Fin d, α i • Q i := by
  rfl

/-- Canonical determinant-based affine hyperplane functional associated with a labeled `d`-tuple
`Q : Fin d → Fin d → ℝ`: `hyperplaneFun Q x` is the determinant of the `(d + 1) × (d + 1)` matrix
whose first `d` rows are `pointLift Q a` (`a : Fin d`) and whose last row is `Fin.cons 1 x`. -/
def hyperplaneFun {d : ℕ} (Q : Fin d → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  (Matrix.of (Fin.snoc (pointLift Q) (Fin.cons 1 x))).det

lemma hyperplaneFun_def {d : ℕ} (Q : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    hyperplaneFun Q x = (Matrix.of (Fin.snoc (pointLift Q) (Fin.cons 1 x))).det := by rfl

private lemma pointLift_apply {n d : ℕ} (p : Fin n → Fin d → ℝ) (i : Fin n) :
    pointLift p i = Fin.cons 1 (p i) := by
  rw [pointLift_def]

private lemma snoc_eq_updateRow {d : ℕ} (M : Fin d → Fin (d + 1) → ℝ) (v : Fin (d + 1) → ℝ) :
    Matrix.of (Fin.snoc M v) = (Matrix.of (Fin.snoc M 0)).updateRow (Fin.last d) v := by
  ext i j
  induction i using Fin.lastCases with
  | cast a =>
    rw [Matrix.updateRow_ne (Fin.castSucc_ne_last a)]
    simp [Matrix.of_apply]
  | last => rw [Matrix.of_apply, Fin.snoc_last, Matrix.updateRow_self]

private def detLastRowLinear {d : ℕ} (M : Fin d → Fin (d + 1) → ℝ) :
    (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := (Matrix.of (Fin.snoc M v)).det
  map_add' u v := by
    rw [snoc_eq_updateRow M (u + v), snoc_eq_updateRow M u, snoc_eq_updateRow M v,
      Matrix.det_updateRow_add]
  map_smul' c v := by
    rw [snoc_eq_updateRow M (c • v), snoc_eq_updateRow M v, Matrix.det_updateRow_smul]
    rfl

private lemma detLastRowLinear_apply {d : ℕ} (M : Fin d → Fin (d + 1) → ℝ)
    (v : Fin (d + 1) → ℝ) :
    detLastRowLinear M v = (Matrix.of (Fin.snoc M v)).det := by rfl

private lemma detLastRowLinear_row_eq_zero {d : ℕ} (M : Fin d → Fin (d + 1) → ℝ) (a : Fin d) :
    detLastRowLinear M (M a) = 0 := by
  rw [detLastRowLinear_apply]
  refine Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last a) ?_
  ext j
  simp

/-- `hyperplaneFun Q` vanishes on every labeled point `Q a`. -/
lemma hyperplaneFun_self {d : ℕ} (Q : Fin d → Fin d → ℝ) (a : Fin d) :
    hyperplaneFun Q (Q a) = 0 := by
  rw [hyperplaneFun_def, ← pointLift_apply]
  exact detLastRowLinear_row_eq_zero (pointLift Q) a

/-- `hyperplaneFun Q` vanishes on the entire affine span `affineSpan ℝ (Set.range Q)`. -/
lemma hyperplaneFun_eq_zero_of_mem_affineSpan {d : ℕ} (Q : Fin d → Fin d → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ affineSpan ℝ (Set.range Q)) :
    hyperplaneFun Q x = 0 := by
  rw [mem_affineSpan_iff_eq_affineCombination] at hx
  obtain ⟨s, w, hw, rfl⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
  have hcons : Fin.cons (1 : ℝ) (∑ i ∈ s, w i • Q i) =
      ∑ i ∈ s, w i • pointLift Q i := by
    ext j
    refine Fin.cases ?_ (fun a ↦ ?_) j
    · simp [hw]
    · simp [Finset.sum_apply, smul_eq_mul]
  change detLastRowLinear (pointLift Q) (Fin.cons 1 _) = 0
  rw [hcons, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [map_smul, detLastRowLinear_row_eq_zero, smul_zero]

private lemma exists_normal_dir {d : ℕ} (hd : 1 ≤ d) (Q : Fin d → Fin d → ℝ)
    (hQ : LinearIndependent ℝ (pointLift Q)) :
    ∃ nQ : Fin d → ℝ, 0 < detLastRowLinear (pointLift Q) (Fin.cons 0 nQ) := by
  obtain ⟨y, hy⟩ := exists_cons_one_notMem_span hQ
  have hli : LinearIndependent ℝ (Fin.snoc (pointLift Q) (Fin.cons (1 : ℝ) y)) :=
    linearIndependent_snoc hQ hy
  have hdet : detLastRowLinear (pointLift Q) (Fin.cons 1 y) ≠ 0 :=
    det_ne_zero_of_linearIndependent _ hli
  let i0 : Fin d := ⟨0, hd⟩
  let n0 : Fin d → ℝ := fun a ↦ y a - Q i0 a
  have hcons : Fin.cons (1 : ℝ) y = pointLift Q i0 + Fin.cons (0 : ℝ) n0 := by
    ext j
    refine Fin.cases ?_ (fun a ↦ ?_) j <;> simp [n0, pointLift_apply]
  have hn0 : detLastRowLinear (pointLift Q) (Fin.cons (0 : ℝ) n0) ≠ 0 := by
    rw [hcons, map_add, detLastRowLinear_row_eq_zero, zero_add] at hdet
    exact hdet
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · refine ⟨-n0, ?_⟩
    have hneg_cons :
        Fin.cons (0 : ℝ) (-n0 : Fin d → ℝ) = -(Fin.cons (0 : ℝ) n0 : Fin (d + 1) → ℝ) := by
      ext j
      refine Fin.cases (by simp) (fun a ↦ by simp) j
    rw [hneg_cons, map_neg]
    linarith
  · exact ⟨n0, hpos⟩

private lemma sign_eq_of_abs_sub_lt_pm {a b : ℝ} (hb : b ≠ 0) (hab : |a - b| < |b|) :
    SignType.sign a = SignType.sign b ∧ a ≠ 0 := by
  rcases lt_or_gt_of_ne hb with hbn | hbp
  · rw [abs_of_neg hbn] at hab
    have ha : a < 0 := by linarith [(abs_lt.mp hab).2]
    exact ⟨by rw [sign_neg ha, sign_neg hbn], ne_of_lt ha⟩
  · rw [abs_of_pos hbp] at hab
    have ha : 0 < a := by linarith [(abs_lt.mp hab).1]
    exact ⟨by rw [sign_pos ha, sign_pos hbp], ne_of_gt ha⟩

private lemma continuous_minorDet_pm {n r : ℕ} (R : Finset (Fin n)) (hR : R.card = r) :
    Continuous (fun W : Fin n → Fin r → ℝ ↦ minorDet W R hR) := by
  have hM : Continuous (fun W : Fin n → Fin r → ℝ ↦
      (Matrix.of fun a b ↦ W (R.orderEmbOfFin hR a) b : Matrix (Fin r) (Fin r) ℝ)) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦
      (continuous_apply b).comp (continuous_apply (R.orderEmbOfFin hR a))
  simp_rw [minorDet_def]
  exact (continuous_id.matrix_det (n := Fin r) (R := ℝ)).comp hM

private lemma continuous_pointLift_update {n d : ℕ} (S : Fin n → Fin d → ℝ) (p0 : Fin n) :
    Continuous (fun x : Fin d → ℝ ↦ pointLift (Function.update S p0 x)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hi : i = p0
  · subst hi
    refine Fin.cases ?_ (fun a ↦ ?_) j
    · simp [pointLift_zero, continuous_const]
    · simp only [pointLift_succ, Function.update_self]
      exact continuous_apply a
  · simp [pointLift_def, hi, continuous_const]

private structure HyperplaneFrame (d : ℕ) (Q : Fin d → Fin d → ℝ) where
  nQ : Fin d → ℝ
  κ0 : ℝ
  hκ0_pos : 0 < κ0
  A0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  hA0_det : A0.det ≠ 0
  tf : (Fin d → ℝ) → ℝ
  yf : (Fin d → ℝ) → Fin d → ℝ
  hA0_cons : ∀ x : Fin d → ℝ, A0 *ᵥ Fin.cons 1 x = Fin.cons (tf x) (yf x)
  hA0_q : ∀ m : Fin d, A0 *ᵥ pointLift Q m = Pi.single m.succ 1
  hhyp_eq : ∀ x : Fin d → ℝ, hyperplaneFun Q x = tf x * κ0
  hcons_decomp : ∀ x : Fin d → ℝ,
    Fin.cons (1 : ℝ) x = tf x • Fin.cons 0 nQ + ∑ m : Fin d, yf x m • pointLift Q m
  htf_cont : Continuous tf
  hyf_cont : ∀ a : Fin d, Continuous (fun x ↦ yf x a)

private noncomputable def buildHyperplaneFrame {d : ℕ} (hd : 1 ≤ d) (Q : Fin d → Fin d → ℝ)
    (hQ : LinearIndependent ℝ (pointLift Q)) : HyperplaneFrame d Q := by
  classical
  let nQ : Fin d → ℝ := (exists_normal_dir hd Q hQ).choose
  have hnQ_pos : 0 < detLastRowLinear (pointLift Q) (Fin.cons 0 nQ) :=
    (exists_normal_dir hd Q hQ).choose_spec
  let κ0 : ℝ := detLastRowLinear (pointLift Q) (Fin.cons 0 nQ)
  let B0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    (Matrix.of (Fin.cons (Fin.cons 0 nQ) (pointLift Q)))ᵀ
  have hB0_mul_e0 : B0 *ᵥ Pi.single 0 1 = Fin.cons 0 nQ := by
    ext j
    simp only [B0, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hB0_mul_succ : ∀ m : Fin d, B0 *ᵥ Pi.single m.succ 1 = pointLift Q m := fun m ↦ by
    ext j
    simp only [B0, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hB0_det : B0.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hv_sum : v 0 • Fin.cons 0 nQ + ∑ m : Fin d, v m.succ • pointLift Q m = 0 := by
      have hv_eq : v = v 0 • Pi.single 0 1 + ∑ m : Fin d, v m.succ • Pi.single m.succ 1 := by
        ext j
        refine Fin.cases ?_ (fun m ↦ ?_) j <;> simp [Finset.sum_apply, Pi.single_apply,
          Fin.succ_inj]
      calc v 0 • Fin.cons 0 nQ + ∑ m : Fin d, v m.succ • pointLift Q m
          = v 0 • (B0 *ᵥ Pi.single 0 1) + ∑ m : Fin d, v m.succ • (B0 *ᵥ Pi.single m.succ 1) := by
              rw [hB0_mul_e0]
              congr 1
              exact Finset.sum_congr rfl fun m _ ↦ by rw [hB0_mul_succ m]
        _ = B0 *ᵥ (v 0 • Pi.single 0 1 + ∑ m : Fin d, v m.succ • Pi.single m.succ 1) := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum]
              congr 1
              exact Finset.sum_congr rfl fun m _ ↦ (Matrix.mulVec_smul B0 _ _).symm
        _ = B0 *ᵥ v := by rw [← hv_eq]
        _ = 0 := hv_mul
    have hv0 : v 0 = 0 := by
      have hL := congrArg (detLastRowLinear (pointLift Q)) hv_sum
      rw [map_add, map_smul, map_sum, map_zero] at hL
      have hsum0 : ∑ m : Fin d, detLastRowLinear (pointLift Q) (v m.succ • pointLift Q m) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [map_smul, detLastRowLinear_row_eq_zero, smul_zero]
      rw [hsum0, add_zero] at hL
      exact (mul_eq_zero.mp hL).resolve_right (ne_of_gt hnQ_pos)
    rw [hv0, zero_smul, zero_add] at hv_sum
    have hvm := (Fintype.linearIndependent_iff.mp hQ) (fun m ↦ v m.succ) hv_sum
    apply hv_ne
    ext j
    refine Fin.cases hv0 hvm j
  let A0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := B0⁻¹
  have hA0_det : A0.det ≠ 0 := by simp [A0, hB0_det]
  have hA0_B0 : ∀ v : Fin (d + 1) → ℝ, A0 *ᵥ (B0 *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB0_det),
      Matrix.one_mulVec]
  have hB0_A0 : ∀ v : Fin (d + 1) → ℝ, B0 *ᵥ (A0 *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB0_det),
      Matrix.one_mulVec]
  let tf : (Fin d → ℝ) → ℝ := fun x ↦ (A0 *ᵥ Fin.cons 1 x) 0
  let yf : (Fin d → ℝ) → Fin d → ℝ := fun x m ↦ (A0 *ᵥ Fin.cons 1 x) m.succ
  have hcons_decomp : ∀ x : Fin d → ℝ,
      Fin.cons (1 : ℝ) x = tf x • Fin.cons 0 nQ + ∑ m : Fin d, yf x m • pointLift Q m := fun x ↦ by
    have hv_eq : A0 *ᵥ Fin.cons 1 x =
        tf x • Pi.single 0 1 + ∑ m : Fin d, yf x m • Pi.single m.succ 1 := by
      ext j
      refine Fin.cases ?_ (fun m ↦ ?_) j <;>
        simp [tf, yf, Finset.sum_apply, Pi.single_apply, Fin.succ_inj]
    calc Fin.cons (1 : ℝ) x = B0 *ᵥ (A0 *ᵥ Fin.cons 1 x) := (hB0_A0 _).symm
      _ = B0 *ᵥ (tf x • Pi.single 0 1 + ∑ m : Fin d, yf x m • Pi.single m.succ 1) := by rw [hv_eq]
      _ = tf x • (B0 *ᵥ Pi.single 0 1) + ∑ m : Fin d, yf x m • (B0 *ᵥ Pi.single m.succ 1) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum]
            congr 1
            exact Finset.sum_congr rfl fun m _ ↦ Matrix.mulVec_smul B0 _ _
      _ = tf x • Fin.cons 0 nQ + ∑ m : Fin d, yf x m • pointLift Q m := by
            rw [hB0_mul_e0]
            congr 1
            exact Finset.sum_congr rfl fun m _ ↦ by rw [hB0_mul_succ m]
  have htf_cont : Continuous tf := by
    have hfun : tf = fun x ↦ A0 0 0 + ∑ a : Fin d, A0 0 a.succ * x a :=
      funext fun x ↦ by simp [tf, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [hfun]
    have hsum : Continuous (fun x : Fin d → ℝ ↦ ∑ a : Fin d, A0 0 a.succ * x a) := by
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (continuous_apply a)).add ih
    exact continuous_const.add hsum
  have hyf_cont : ∀ i : Fin d, Continuous (fun x ↦ yf x i) := fun i ↦ by
    have hfun : (fun x ↦ yf x i) = fun x ↦ A0 i.succ 0 + ∑ a : Fin d, A0 i.succ a.succ * x a :=
      funext fun x ↦ by simp [yf, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [hfun]
    have hsum : Continuous (fun x : Fin d → ℝ ↦ ∑ a : Fin d, A0 i.succ a.succ * x a) := by
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (continuous_apply a)).add ih
    exact continuous_const.add hsum
  exact
    { nQ := nQ
      κ0 := κ0
      hκ0_pos := hnQ_pos
      A0 := A0
      hA0_det := hA0_det
      tf := tf
      yf := yf
      hA0_cons := fun x ↦ by ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
      hA0_q := fun m ↦ by rw [← hB0_mul_succ m, hA0_B0]
      hhyp_eq := fun x ↦ by
        rw [hyperplaneFun_def, ← detLastRowLinear_apply, hcons_decomp x, map_add, map_smul, map_sum]
        have hsum0 : ∑ m : Fin d, detLastRowLinear (pointLift Q) (yf x m • pointLift Q m) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by rw [map_smul, detLastRowLinear_row_eq_zero, smul_zero]
        rw [hsum0, add_zero, smul_eq_mul]
      hcons_decomp := hcons_decomp
      htf_cont := htf_cont
      hyf_cont := hyf_cont }

private lemma obs_point_mutation_oriented {n d : ℕ} (S : Fin n → Fin d → ℝ) (q : Fin d ↪ Fin n)
    (p0 : Fin n) (hp0 : p0 ∉ Set.range q)
    (σ : Finset (Fin d)) (α : Fin d → ℝ)
    (hα_pos : ∀ a ∈ σ, 0 < α a) (hα_neg : ∀ a ∉ σ, α a < 0)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hA_det : A.det ≠ 0)
    (t : (Fin d → ℝ) → ℝ) (y : (Fin d → ℝ) → Fin d → ℝ)
    (hA_cons : ∀ x : Fin d → ℝ, A *ᵥ Fin.cons 1 x = Fin.cons (t x) (y x))
    (hA_q : ∀ m : Fin d, A *ᵥ pointLift (S ∘ q) m = Pi.single m.succ 1)
    (hβ0_ne : ∀ b ∉ insert p0 (Finset.univ.image q), t (S b) ≠ 0)
    (p_neg p_pos : Fin d → ℝ) (ht_neg : t p_neg < 0) (ht_pos : 0 < t p_pos)
    (hother_V : ∀ (R' : Finset (Fin n)) (hR' : R'.card = d + 1),
      R' ≠ insert p0 (Finset.univ.image q) →
      SignType.sign (minorDet (pointLift (Function.update S p0 p_pos)) R' hR') =
        SignType.sign (minorDet (pointLift (Function.update S p0 p_neg)) R' hR') ∧
      minorDet (pointLift (Function.update S p0 p_neg)) R' hR' ≠ 0 ∧
      minorDet (pointLift (Function.update S p0 p_pos)) R' hR' ≠ 0)
    (hsign_neg : ∀ b ∉ insert p0 (Finset.univ.image q), ∀ a : Fin d,
      SignType.sign (y (S b) a * t p_neg - t (S b) * y p_neg a) = -SignType.sign (t (S b) * α a))
    (hsign_pos : ∀ b ∉ insert p0 (Finset.univ.image q), ∀ a : Fin d,
      SignType.sign (y (S b) a * t p_pos - t (S b) * y p_pos a) = -SignType.sign (t (S b) * α a)) :
    let R : Finset (Fin n) := insert p0 (Finset.univ.image q)
    ∃ hR : R.card = d + 1,
      let V := pointLift (Function.update S p0 p_neg)
      let W := pointLift (Function.update S p0 p_pos)
      IsSingleMutation V W R hR ∧ IsPointed V ∧ IsPointed W ∧
        IsMutationOfType V W (d - σ.card + 1)
          ((Finset.univ \ R).filter fun b ↦ 0 < t (S b)).card := by
  classical
  intro R
  have hp0_mem : p0 ∉ Finset.univ.image q := by simpa using hp0
  have hR : R.card = d + 1 := by
    rw [Finset.card_insert_of_notMem hp0_mem, Finset.card_image_of_injective _ q.injective,
      Finset.card_fin]
  let V := pointLift (Function.update S p0 p_neg)
  let W := pointLift (Function.update S p0 p_pos)
  let U₁ := fun i ↦ A *ᵥ V i
  let U₂ := fun i ↦ A *ᵥ W i
  have hU1_p0 : U₁ p0 = Fin.cons (t p_neg) (y p_neg) := by
    simp [U₁, V, pointLift_apply, hA_cons]
  have hU2_p0 : U₂ p0 = Fin.cons (t p_pos) (y p_pos) := by
    simp [U₂, W, pointLift_apply, hA_cons]
  have hU1_q : ∀ m : Fin d, U₁ (q m) = Pi.single m.succ 1 := fun m ↦ by
    have hne : q m ≠ p0 := fun h ↦ hp0 ⟨m, h⟩
    have hVqm : V (q m) = pointLift (S ∘ q) m := by
      have hupd : Function.update S p0 p_neg (q m) = S (q m) := Function.update_of_ne hne _ _
      simp [V, pointLift_def, hupd]
    dsimp only [U₁]
    rw [hVqm, hA_q m]
  have hU2_q : ∀ m : Fin d, U₂ (q m) = Pi.single m.succ 1 := fun m ↦ by
    have hne : q m ≠ p0 := fun h ↦ hp0 ⟨m, h⟩
    have hWqm : W (q m) = pointLift (S ∘ q) m := by
      have hupd : Function.update S p0 p_pos (q m) = S (q m) := Function.update_of_ne hne _ _
      simp [W, pointLift_def, hupd]
    dsimp only [U₂]
    rw [hWqm, hA_q m]
  have hU_out : ∀ b, b ≠ p0 → b ∉ Set.range q →
      U₁ b = Fin.cons (t (S b)) (y (S b)) ∧
      U₂ b = Fin.cons (t (S b)) (y (S b)) ∧
      t (S b) ≠ 0 ∧
      ∀ a : Fin d,
        SignType.sign (y (S b) a * t p_neg - t (S b) * y p_neg a) = -SignType.sign (t (S b) * α a) ∧
        SignType.sign (y (S b) a * t p_pos - t (S b) * y p_pos a) =
          -SignType.sign (t (S b) * α a) :=
    fun b hbp0 hbq ↦ by
      have hbR : b ∉ R := by
        simp only [R, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
        exact ⟨hbp0, fun ⟨m, hm⟩ ↦ hbq ⟨m, hm⟩⟩
      refine ⟨?_, ?_, hβ0_ne b hbR, fun a ↦ ⟨hsign_neg b hbR a, hsign_pos b hbR a⟩⟩
      · simp [U₁, V, pointLift_def, hbp0, hA_cons]
      · simp [U₂, W, pointLift_def, hbp0, hA_cons]
  have hgpV : TauCeti.InGeneralPosition V := by
    rw [inGeneralPosition_iff_minorDet_ne_zero]
    intro R' hR'
    by_cases hne : R' = R
    · subst hne
      have h1 : minorDet U₁ R hR = A.det * minorDet V R hR := minorDet_mulVec V A R hR
      have h2 := minorDet_canonical_pivot_ne_zero U₁ q p0 hp0 (ne_of_lt ht_neg) (y p_neg)
        hU1_p0 hU1_q R hR rfl
      intro h0
      rw [h0, mul_zero] at h1
      exact h2 h1
    · exact (hother_V R' hR' hne).2.1
  have hgpW : TauCeti.InGeneralPosition W := by
    rw [inGeneralPosition_iff_minorDet_ne_zero]
    intro R' hR'
    by_cases hne : R' = R
    · subst hne
      have h1 : minorDet U₂ R hR = A.det * minorDet W R hR := minorDet_mulVec W A R hR
      have h2 := minorDet_canonical_pivot_ne_zero U₂ q p0 hp0 (ne_of_gt ht_pos) (y p_pos)
        hU2_p0 hU2_q R hR rfl
      intro h0
      rw [h0, mul_zero] at h1
      exact h2 h1
    · exact (hother_V R' hR' hne).2.2
  have hother_U : ∀ R' hR', R' ≠ R →
      SignType.sign (minorDet U₂ R' hR') = SignType.sign (minorDet U₁ R' hR') := fun R' hR' hne ↦ by
    dsimp only [U₁, U₂]
    rw [minorDet_mulVec, minorDet_mulVec, sign_mul, sign_mul, (hother_V R' hR' hne).1]
  obtain ⟨hR', hsmU, htypeU⟩ := canonical_point_mutation U₁ U₂ q p0 hp0 σ α hα_pos hα_neg
    (t p_neg) (t p_pos) ht_neg ht_pos (y p_neg) (y p_pos) hU1_p0 hU2_p0 hU1_q hU2_q
    (fun b ↦ t (S b)) (fun b ↦ y (S b)) hU_out
    (inGeneralPosition_mulVec hgpV A hA_det) (inGeneralPosition_mulVec hgpW A hA_det) hother_U
  exact ⟨hR', (isSingleMutation_mulVec A hA_det).mp (by simpa using hsmU),
    isPointed_pointLift _, isPointed_pointLift _, (isMutationOfType_mulVec A hA_det).mp htypeU⟩

/-- **Observation `obs:point-mutation` (neighborhood form)**:
Let `S : Fin n → Fin d → ℝ` be a point configuration, `q : Fin d ↪ Fin n` a labeled `d`-tuple in
general position (`LinearIndependent ℝ (pointLift (S ∘ q))`), `p0 ∉ Set.range q`, and
`x0 ∈ regionOfLabeledPoints (S ∘ q) σ` with `σ.Nonempty`. Assume `x0` is generic with respect to
all other `(d + 1)`-subsets `R' ≠ insert p0 (univ.image q)` of `S`. Then there exists `δ > 0` such
that for any `p_neg, p_pos : Fin d → ℝ` in the `δ`-box around `x0` lying on opposite sides of
`aff(S ∘ q)` (`hyperplaneFun (S ∘ q) p_neg * hyperplaneFun (S ∘ q) p_pos < 0`), the lifted
configurations `V = pointLift (Function.update S p0 p_neg)` and
`W = pointLift (Function.update S p0 p_pos)` satisfy `IsSingleMutation V W R hR`,
`IsPointed V ∧ IsPointed W`, and `IsMutationOfType V W (d - σ.card + 1) k`, where `k` is the
number of points in `S \ (Q ⊔ {p0})` lying in the same open halfspace as `p_pos`. -/
theorem obs_point_mutation {n d : ℕ} (S : Fin n → Fin d → ℝ) (q : Fin d ↪ Fin n)
    (p0 : Fin n) (hp0 : p0 ∉ Set.range q)
    (hQ : LinearIndependent ℝ (pointLift (S ∘ q)))
    (σ : Finset (Fin d)) (hσ : σ.Nonempty)
    {x0 : Fin d → ℝ} (hx0 : x0 ∈ regionOfLabeledPoints (S ∘ q) σ)
    (hgen : ∀ (R' : Finset (Fin n)) (hR' : R'.card = d + 1),
      R' ≠ insert p0 (Finset.univ.image q) →
      minorDet (pointLift (Function.update S p0 x0)) R' hR' ≠ 0) :
    let Q := S ∘ q
    let R : Finset (Fin n) := insert p0 (Finset.univ.image q)
    ∃ δ > 0, ∀ p_neg p_pos : Fin d → ℝ,
      (∀ a : Fin d, |p_neg a - x0 a| < δ) →
      (∀ a : Fin d, |p_pos a - x0 a| < δ) →
      hyperplaneFun Q p_neg * hyperplaneFun Q p_pos < 0 →
      ∃ hR : R.card = d + 1,
        let V := pointLift (Function.update S p0 p_neg)
        let W := pointLift (Function.update S p0 p_pos)
        let k := ((Finset.univ \ R).filter fun b ↦
          0 < hyperplaneFun Q p_pos * hyperplaneFun Q (S b)).card
        IsSingleMutation V W R hR ∧ IsPointed V ∧ IsPointed W ∧
          IsMutationOfType V W (d - σ.card + 1) k := by
  classical
  intro Q R
  have hd : 1 ≤ d := Finset.card_pos.mpr hσ |>.trans_le (by simpa using Finset.card_le_univ σ)
  obtain ⟨α, hα_sum, hα_pos, hα_neg, hx0_eq⟩ :=
    (mem_regionOfLabeledPoints_iff Q σ x0).mp hx0
  have hα_ne : ∀ a : Fin d, α a ≠ 0 := fun a ↦ by
    by_cases ha : a ∈ σ
    · exact ne_of_gt (hα_pos a ha)
    · exact ne_of_lt (hα_neg a ha)
  let F := buildHyperplaneFrame hd Q hQ
  have hx0_coord : F.A0 *ᵥ Fin.cons 1 x0 = Fin.cons 0 α := by
    have hcons0 : Fin.cons (1 : ℝ) x0 = ∑ m : Fin d, α m • pointLift Q m := by
      ext j
      refine Fin.cases (by simp [hα_sum]) (fun m ↦ by simp [hx0_eq, Finset.sum_apply,
        smul_eq_mul]) j
    rw [hcons0, Matrix.mulVec_sum]
    have hterm : ∀ m : Fin d, F.A0 *ᵥ (α m • pointLift Q m) = α m • Pi.single m.succ 1 :=
      fun m ↦ by rw [Matrix.mulVec_smul, F.hA0_q m]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
    ext j
    refine Fin.cases ?_ (fun m ↦ ?_) j <;> simp [Finset.sum_apply, Pi.single_apply, Fin.succ_inj]
  have ht0_x0 : F.tf x0 = 0 := by
    have h0 := congrFun (F.hA0_cons x0) 0
    rw [hx0_coord] at h0
    simpa using h0.symm
  have hy0_x0 : ∀ m : Fin d, F.yf x0 m = α m := fun m ↦ by
    have hm := congrFun (F.hA0_cons x0) m.succ
    rw [hx0_coord] at hm
    simpa using hm.symm
  have hp0_mem : p0 ∉ Finset.univ.image q := by simpa using hp0
  have hR : R.card = d + 1 := by
    rw [Finset.card_insert_of_notMem hp0_mem, Finset.card_image_of_injective _ q.injective,
      Finset.card_fin]
  have hβ0_ne : ∀ b ∉ R, F.tf (S b) ≠ 0 := fun b hb ht0b ↦ by
    let Rb : Finset (Fin n) := insert b (Finset.univ.image q)
    have hb_img : b ∉ Finset.univ.image q := fun h ↦ hb (Finset.mem_insert_of_mem h)
    have hRb : Rb.card = d + 1 := by
      rw [Finset.card_insert_of_notMem hb_img, Finset.card_image_of_injective _ q.injective,
        Finset.card_fin]
    have hRb_ne : Rb ≠ R := fun h ↦ hb (h ▸ Finset.mem_insert_self b _)
    have hdet_ne := hgen Rb hRb hRb_ne
    have hdet_b : minorDet (pointLift (Function.update S p0 x0)) Rb hRb = 0 := by
      have hp0_Rb : p0 ∉ Rb := by
        simp only [Rb, Finset.mem_insert, not_or]
        exact ⟨fun h ↦ hb (h.symm ▸ Finset.mem_insert_self p0 _), hp0_mem⟩
      have hsame : minorDet (pointLift (Function.update S p0 x0)) Rb hRb =
          minorDet (pointLift S) Rb hRb := by
        rw [minorDet_def, minorDet_def]
        congr 1; ext a j
        have ha_ne : Rb.orderEmbOfFin hRb a ≠ p0 :=
          fun h ↦ hp0_Rb (h ▸ Finset.orderEmbOfFin_mem Rb hRb a)
        simp [pointLift_def, ha_ne]
      rw [hsame]
      have hmul := minorDet_mulVec (pointLift S) F.A0 Rb hRb
      have hA0_zero : minorDet (fun i ↦ F.A0 *ᵥ pointLift S i) Rb hRb = 0 := by
        have hUb : F.A0 *ᵥ pointLift S b = Fin.cons 0 (F.yf (S b)) := by
          rw [pointLift_apply, F.hA0_cons, ht0b]
        have hUq : ∀ m : Fin d, F.A0 *ᵥ pointLift S (q m) = Pi.single m.succ 1 := fun m ↦ by
          have hqm : pointLift S (q m) = pointLift Q m := by
            rw [pointLift_def, pointLift_def]; rfl
          rw [hqm, F.hA0_q m]
        exact minorDet_canonical_pivot_eq_zero (fun i ↦ F.A0 *ᵥ pointLift S i) q b
          (fun ⟨m, hm⟩ ↦ hb_img (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩))
          (F.yf (S b)) hUb hUq Rb hRb rfl
      rw [hA0_zero] at hmul
      exact (mul_eq_zero.mp hmul.symm).resolve_left F.hA0_det
    exact hdet_ne hdet_b
  let S0 : Fin n → Fin d → ℝ := Function.update S p0 x0
  have hδ_minor_ex : ∀ R' : Finset (Fin n), ∃ δ > 0, ∀ x : Fin d → ℝ,
      dist x x0 < δ → ∀ hR' : R'.card = d + 1, R' ≠ R →
      SignType.sign (minorDet (pointLift (Function.update S p0 x)) R' hR') =
        SignType.sign (minorDet (pointLift S0) R' hR') ∧
      minorDet (pointLift (Function.update S p0 x)) R' hR' ≠ 0 := fun R' ↦ by
    by_cases hR' : R'.card = d + 1
    · by_cases hne : R' ≠ R
      · have hne0 : minorDet (pointLift S0) R' hR' ≠ 0 := hgen R' hR' hne
        have hcont : Continuous (fun x : Fin d → ℝ ↦
            minorDet (pointLift (Function.update S p0 x)) R' hR') :=
          (continuous_minorDet_pm R' hR').comp (continuous_pointLift_update S p0)
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
          |minorDet (pointLift S0) R' hR'| (abs_pos.mpr hne0)
        refine ⟨δ, hδ_pos, fun x hx _ _ ↦ ?_⟩
        exact sign_eq_of_abs_sub_lt_pm hne0 (hball hx)
      · exact ⟨1, one_pos, fun _ _ _ hne' ↦ (hne hne').elim⟩
    · exact ⟨1, one_pos, fun _ _ hR'' _ ↦ (hR' hR'').elim⟩
  choose δ_minor hδ_minor_pos hδ_minor using hδ_minor_ex
  have hδ_sign_ex : ∀ (b : Fin n) (a : Fin d), ∃ δ > 0, ∀ x : Fin d → ℝ,
      dist x x0 < δ → b ∉ R →
      SignType.sign (F.yf (S b) a * F.tf x - F.tf (S b) * F.yf x a) =
        -SignType.sign (F.tf (S b) * α a) ∧
      SignType.sign (F.yf (S b) a * (-F.tf x) - (-F.tf (S b)) * F.yf x a) =
        -SignType.sign ((-F.tf (S b)) * α a) := fun b a ↦ by
    by_cases hbR : b ∉ R
    · have hne0 : -(F.tf (S b) * α a) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (hβ0_ne b hbR) (hα_ne a))
      let f : (Fin d → ℝ) → ℝ := fun x ↦ F.yf (S b) a * F.tf x - F.tf (S b) * F.yf x a
      have hf_cont : Continuous f :=
        (continuous_const.mul F.htf_cont).sub (continuous_const.mul (F.hyf_cont a))
      have hfx0 : f x0 = -(F.tf (S b) * α a) := by
        simp [f, ht0_x0, hy0_x0 a]
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt
        |-(F.tf (S b) * α a)| (abs_pos.mpr hne0)
      refine ⟨δ, hδ_pos, fun x hx _ ↦ ?_⟩
      have hlt : |f x - (-(F.tf (S b) * α a))| < |-(F.tf (S b) * α a)| := by
        simpa [Real.dist_eq, hfx0] using hball hx
      have h1 := (sign_eq_of_abs_sub_lt_pm hne0 hlt).1
      rw [sign_neg_real_pm] at h1
      refine ⟨h1, ?_⟩
      have heq2 : F.yf (S b) a * (-F.tf x) - (-F.tf (S b)) * F.yf x a = -f x := by
        dsimp only [f]; ring
      have heq2_rhs : (-F.tf (S b)) * α a = -(F.tf (S b) * α a) := by ring
      rw [heq2, heq2_rhs, sign_neg_real_pm, sign_neg_real_pm, h1]
    · exact ⟨1, one_pos, fun _ _ hbR' ↦ (hbR hbR').elim⟩
  choose δ_sign hδ_sign_pos hδ_sign using hδ_sign_ex
  let d1 : ℝ := (Finset.univ : Finset (Finset (Fin n))).inf' Finset.univ_nonempty δ_minor
  have hd1 : 0 < d1 := (Finset.lt_inf'_iff _).mpr fun R' _ ↦ hδ_minor_pos R'
  let prodSet : Finset (Fin n × Fin d) := Finset.univ.product Finset.univ
  have hprod_ne : prodSet.Nonempty := ⟨(p0, ⟨0, hd⟩), Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  let d2 : ℝ := prodSet.inf' hprod_ne fun p ↦ δ_sign p.1 p.2
  have hd2 : 0 < d2 := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_sign_pos p.1 p.2
  let δ : ℝ := min d1 d2
  have hδ : 0 < δ := lt_min hd1 hd2
  refine ⟨δ, hδ, fun p_neg p_pos hp_neg hp_pos hcross ↦ ?_⟩
  have hdist_neg : ∀ R' : Finset (Fin n), dist p_neg x0 < δ_minor R' := fun R' ↦ by
    have hle : δ ≤ δ_minor R' := le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ R'))
    rw [dist_pi_lt_iff (lt_of_lt_of_le hδ hle)]
    exact fun a ↦ lt_of_lt_of_le (hp_neg a) hle
  have hdist_pos : ∀ R' : Finset (Fin n), dist p_pos x0 < δ_minor R' := fun R' ↦ by
    have hle : δ ≤ δ_minor R' := le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ R'))
    rw [dist_pi_lt_iff (lt_of_lt_of_le hδ hle)]
    exact fun a ↦ lt_of_lt_of_le (hp_pos a) hle
  have hdist_neg_s : ∀ b a, dist p_neg x0 < δ_sign b a := fun b a ↦ by
    have hmem : (b, a) ∈ prodSet := Finset.mem_product.mpr ⟨Finset.mem_univ b, Finset.mem_univ a⟩
    have hle : δ ≤ δ_sign b a := le_trans (min_le_right _ _) (Finset.inf'_le _ hmem)
    rw [dist_pi_lt_iff (lt_of_lt_of_le hδ hle)]
    exact fun m ↦ lt_of_lt_of_le (hp_neg m) hle
  have hdist_pos_s : ∀ b a, dist p_pos x0 < δ_sign b a := fun b a ↦ by
    have hmem : (b, a) ∈ prodSet := Finset.mem_product.mpr ⟨Finset.mem_univ b, Finset.mem_univ a⟩
    have hle : δ ≤ δ_sign b a := le_trans (min_le_right _ _) (Finset.inf'_le _ hmem)
    rw [dist_pi_lt_iff (lt_of_lt_of_le hδ hle)]
    exact fun m ↦ lt_of_lt_of_le (hp_pos m) hle
  have hother_V : ∀ (R' : Finset (Fin n)) (hR' : R'.card = d + 1), R' ≠ R →
      SignType.sign (minorDet (pointLift (Function.update S p0 p_pos)) R' hR') =
        SignType.sign (minorDet (pointLift (Function.update S p0 p_neg)) R' hR') ∧
      minorDet (pointLift (Function.update S p0 p_neg)) R' hR' ≠ 0 ∧
      minorDet (pointLift (Function.update S p0 p_pos)) R' hR' ≠ 0 := fun R' hR' hne ↦ by
    have h1 := hδ_minor R' p_neg (hdist_neg R') hR' hne
    have h2 := hδ_minor R' p_pos (hdist_pos R') hR' hne
    exact ⟨h2.1.trans h1.1.symm, h1.2, h2.2⟩
  have hhyp_pos_ne : hyperplaneFun Q p_pos ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hcross
    exact lt_irrefl 0 hcross
  have hκ_sq : 0 < F.κ0 * F.κ0 := mul_pos F.hκ0_pos F.hκ0_pos
  rcases lt_or_gt_of_ne hhyp_pos_ne with hhyp_neg | hhyp_pos
  · let Dflip : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.diagonal (Fin.cons (-1 : ℝ) (fun _ ↦ 1))
    have hDflip_det : Dflip.det = -1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_succ]
      simp
    let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Dflip * F.A0
    have hA_det : A.det ≠ 0 := by
      rw [Matrix.det_mul, hDflip_det]
      exact mul_ne_zero (by norm_num) F.hA0_det
    have hA_cons : ∀ x : Fin d → ℝ, A *ᵥ Fin.cons 1 x = Fin.cons (-F.tf x) (F.yf x) := fun x ↦ by
      rw [← Matrix.mulVec_mulVec, F.hA0_cons]
      ext j
      refine Fin.cases ?_ (fun m ↦ ?_) j <;> simp [Dflip, Matrix.mulVec_diagonal]
    have hA_q : ∀ m : Fin d, A *ᵥ pointLift (S ∘ q) m = Pi.single m.succ 1 := fun m ↦ by
      rw [← Matrix.mulVec_mulVec, F.hA0_q m]
      ext j
      refine Fin.cases ?_ (fun a ↦ ?_) j <;>
        simp [Dflip, Matrix.mulVec_diagonal, Pi.single_apply, Fin.succ_inj]
    have ht_pos : 0 < -F.tf p_pos := by
      have h1 := F.hhyp_eq p_pos
      nlinarith [F.hκ0_pos]
    have ht_neg : -F.tf p_neg < 0 := by
      have h1 := hcross
      rw [F.hhyp_eq p_neg, F.hhyp_eq p_pos] at h1
      have ht0_pos_neg : F.tf p_pos < 0 := by nlinarith [F.hκ0_pos]
      have h2 : (F.tf p_neg * F.tf p_pos) * (F.κ0 * F.κ0) < 0 := by linarith
      have ht_prod : F.tf p_neg * F.tf p_pos < 0 := by
        by_contra hge
        push Not at hge
        have h3 := mul_nonneg hge (le_of_lt hκ_sq)
        linarith
      nlinarith
    obtain ⟨hR', hsm, hVp, hWp, htype⟩ := obs_point_mutation_oriented S q p0 hp0 σ α
      hα_pos hα_neg A hA_det (fun x ↦ -F.tf x) F.yf hA_cons hA_q
      (fun b hb ↦ neg_ne_zero.mpr (hβ0_ne b hb)) p_neg p_pos ht_neg ht_pos hother_V
      (fun b hb a ↦ (hδ_sign b a p_neg (hdist_neg_s b a) hb).2)
      (fun b hb a ↦ (hδ_sign b a p_pos (hdist_pos_s b a) hb).2)
    refine ⟨hR', hsm, hVp, hWp, ?_⟩
    have hk_eq : ((Finset.univ \ R).filter fun b ↦ 0 < -F.tf (S b)) =
        ((Finset.univ \ R).filter fun b ↦ 0 < hyperplaneFun Q p_pos * hyperplaneFun Q (S b)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        and_congr_right_iff]
      intro _
      rw [F.hhyp_eq p_pos, F.hhyp_eq (S b)]
      have h1 : (F.tf p_pos * F.κ0) * (F.tf (S b) * F.κ0) =
          (F.tf p_pos * F.tf (S b)) * (F.κ0 * F.κ0) := by ring
      rw [h1]
      have ht0_pos_neg : F.tf p_pos < 0 := by nlinarith [F.hκ0_pos]
      constructor
      · intro htb
        exact mul_pos (mul_pos_of_neg_of_neg ht0_pos_neg (by linarith)) hκ_sq
      · intro hprod
        by_contra hle
        push Not at hle
        have hmul : F.tf p_pos * F.tf (S b) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht0_pos_neg) (by linarith)
        nlinarith
    rwa [hk_eq] at htype
  · have ht_pos : 0 < F.tf p_pos := by
      have h1 := F.hhyp_eq p_pos
      nlinarith [F.hκ0_pos]
    have ht_neg : F.tf p_neg < 0 := by
      have h1 := hcross
      rw [F.hhyp_eq p_neg, F.hhyp_eq p_pos] at h1
      have h2 : (F.tf p_neg * F.tf p_pos) * (F.κ0 * F.κ0) < 0 := by linarith
      have ht_prod : F.tf p_neg * F.tf p_pos < 0 := by
        by_contra hge
        push Not at hge
        have h3 := mul_nonneg hge (le_of_lt hκ_sq)
        linarith
      nlinarith
    obtain ⟨hR', hsm, hVp, hWp, htype⟩ := obs_point_mutation_oriented S q p0 hp0 σ α
      hα_pos hα_neg F.A0 F.hA0_det F.tf F.yf F.hA0_cons F.hA0_q
      hβ0_ne p_neg p_pos ht_neg ht_pos hother_V
      (fun b hb a ↦ (hδ_sign b a p_neg (hdist_neg_s b a) hb).1)
      (fun b hb a ↦ (hδ_sign b a p_pos (hdist_pos_s b a) hb).1)
    refine ⟨hR', hsm, hVp, hWp, ?_⟩
    have hk_eq : ((Finset.univ \ R).filter fun b ↦ 0 < F.tf (S b)) =
        ((Finset.univ \ R).filter fun b ↦ 0 < hyperplaneFun Q p_pos * hyperplaneFun Q (S b)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        and_congr_right_iff]
      intro _
      rw [F.hhyp_eq p_pos, F.hhyp_eq (S b)]
      have h1 : (F.tf p_pos * F.κ0) * (F.tf (S b) * F.κ0) =
          (F.tf p_pos * F.tf (S b)) * (F.κ0 * F.κ0) := by ring
      rw [h1]
      constructor
      · intro htb
        exact mul_pos (mul_pos ht_pos htb) hκ_sq
      · intro hprod
        by_contra hle
        push Not at hle
        have hmul : F.tf p_pos * F.tf (S b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hle
        nlinarith
    rwa [hk_eq] at htype

/-- **Observation `obs:point-mutation` (continuous-path form)**:
If a continuous path `γ : ℝ → Fin d → ℝ` crosses the affine hyperplane
`{x | u ⬝ᵥ x = c} = affineSpan ℝ (Set.range (S ∘ q))` at `t0` with
`γ t0 = x0 ∈ regionOfLabeledPoints (S ∘ q) σ` (`σ.Nonempty`) from `{x | u ⬝ᵥ x < c}` to
`{x | c < u ⬝ᵥ x}`, and `x0` is generic with respect to all other `(d + 1)`-subsets of `S`,
then for `t_neg < t0 < t_pos` sufficiently close to `t0`, the lifted configurations
`V = pointLift (Function.update S p0 (γ t_neg))` and
`W = pointLift (Function.update S p0 (γ t_pos))` satisfy `IsSingleMutation V W R hR`,
`IsPointed V ∧ IsPointed W`, and `IsMutationOfType V W (d - σ.card + 1) k` where
`k = ((Finset.univ \ R).filter fun b ↦ c < u ⬝ᵥ S b).card`. -/
theorem obs_point_mutation_path {n d : ℕ} (S : Fin n → Fin d → ℝ) (q : Fin d ↪ Fin n)
    (p0 : Fin n) (hp0 : p0 ∉ Set.range q)
    (hQ : LinearIndependent ℝ (pointLift (S ∘ q)))
    (σ : Finset (Fin d)) (hσ : σ.Nonempty)
    (u : Fin d → ℝ) (c : ℝ)
    (hPi : ∀ x : Fin d → ℝ, u ⬝ᵥ x = c ↔ x ∈ affineSpan ℝ (Set.range (S ∘ q)))
    (γ : ℝ → Fin d → ℝ) (t0 : ℝ) (hγ_cont : ContinuousAt γ t0)
    (hγ0 : γ t0 ∈ regionOfLabeledPoints (S ∘ q) σ)
    (δ0 : ℝ) (hδ0 : 0 < δ0)
    (hγ_neg : ∀ t ∈ Set.Ioo (t0 - δ0) t0, u ⬝ᵥ γ t < c)
    (hγ_pos : ∀ t ∈ Set.Ioo t0 (t0 + δ0), c < u ⬝ᵥ γ t)
    (hgen : ∀ (R' : Finset (Fin n)) (hR' : R'.card = d + 1),
      R' ≠ insert p0 (Finset.univ.image q) →
      minorDet (pointLift (Function.update S p0 (γ t0))) R' hR' ≠ 0) :
    let R : Finset (Fin n) := insert p0 (Finset.univ.image q)
    ∃ δ > 0, ∀ t_neg ∈ Set.Ioo (t0 - δ) t0, ∀ t_pos ∈ Set.Ioo t0 (t0 + δ),
      ∃ hR : R.card = d + 1,
        let V := pointLift (Function.update S p0 (γ t_neg))
        let W := pointLift (Function.update S p0 (γ t_pos))
        let k := ((Finset.univ \ R).filter fun b ↦ c < u ⬝ᵥ S b).card
        IsSingleMutation V W R hR ∧ IsPointed V ∧ IsPointed W ∧
          IsMutationOfType V W (d - σ.card + 1) k := by
  classical
  intro R
  let Q := S ∘ q
  have hd : 1 ≤ d := Finset.card_pos.mpr hσ |>.trans_le (by simpa using Finset.card_le_univ σ)
  let F := buildHyperplaneFrame hd Q hQ
  have huQm : ∀ m : Fin d, u ⬝ᵥ Q m = c := fun m ↦
    (hPi (Q m)).mpr (subset_affineSpan ℝ (Set.range Q) ⟨m, rfl⟩)
  have hu_sub_c : ∀ x : Fin d → ℝ, u ⬝ᵥ x - c = F.tf x * (u ⬝ᵥ F.nQ) := fun x ↦ by
    have h0 := congrFun (F.hcons_decomp x) 0
    have hy_sum : ∑ m : Fin d, F.yf x m = 1 := by
      simpa [Finset.sum_apply, smul_eq_mul] using h0.symm
    have hx_eq : x = F.tf x • F.nQ + ∑ m : Fin d, F.yf x m • Q m := by
      ext a
      have ha := congrFun (F.hcons_decomp x) a.succ
      simpa [Finset.sum_apply, smul_eq_mul] using ha
    have hsum_c : (∑ m : Fin d, u ⬝ᵥ (F.yf x m • Q m)) = c := by
      calc ∑ m : Fin d, u ⬝ᵥ (F.yf x m • Q m)
          = ∑ m : Fin d, F.yf x m * c :=
              Finset.sum_congr rfl fun m _ ↦ by rw [dotProduct_smul, smul_eq_mul, huQm m]
        _ = (∑ m : Fin d, F.yf x m) * c := (Finset.sum_mul _ _ _).symm
        _ = c := by rw [hy_sum, one_mul]
    conv_lhs => rw [hx_eq, dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul, hsum_c]
    ring
  obtain ⟨δ1, hδ1_pos, hobs⟩ := obs_point_mutation S q p0 hp0 hQ σ hσ hγ0 hgen
  obtain ⟨δ2, hδ2_pos, hball⟩ := Metric.continuousAt_iff.mp hγ_cont δ1 hδ1_pos
  let δ := min δ0 δ2
  have hδ : 0 < δ := lt_min hδ0 hδ2_pos
  refine ⟨δ, hδ, fun t_neg ht_neg t_pos ht_pos ↦ ?_⟩
  have ht_neg0 : t_neg ∈ Set.Ioo (t0 - δ0) t0 :=
    ⟨by linarith [ht_neg.1, min_le_left δ0 δ2], ht_neg.2⟩
  have ht_pos0 : t_pos ∈ Set.Ioo t0 (t0 + δ0) :=
    ⟨ht_pos.1, by linarith [ht_pos.2, min_le_left δ0 δ2]⟩
  have hneg_lt : ∀ a : Fin d, |γ t_neg a - γ t0 a| < δ1 := fun a ↦ by
    have hdist : dist (γ t_neg) (γ t0) < δ1 :=
      hball (abs_lt.mpr ⟨by linarith [ht_neg.1, min_le_right δ0 δ2], by linarith [ht_neg.2]⟩)
    rw [dist_pi_lt_iff hδ1_pos] at hdist
    exact hdist a
  have hpos_lt : ∀ a : Fin d, |γ t_pos a - γ t0 a| < δ1 := fun a ↦ by
    have hdist : dist (γ t_pos) (γ t0) < δ1 :=
      hball (abs_lt.mpr ⟨by linarith [ht_pos.1], by linarith [ht_pos.2, min_le_right δ0 δ2]⟩)
    rw [dist_pi_lt_iff hδ1_pos] at hdist
    exact hdist a
  have hu_neg : F.tf (γ t_neg) * (u ⬝ᵥ F.nQ) < 0 := by
    rw [← hu_sub_c (γ t_neg)]
    exact sub_neg.mpr (hγ_neg t_neg ht_neg0)
  have hu_pos : 0 < F.tf (γ t_pos) * (u ⬝ᵥ F.nQ) := by
    rw [← hu_sub_c (γ t_pos)]
    exact sub_pos.mpr (hγ_pos t_pos ht_pos0)
  have hκ_sq : 0 < F.κ0 * F.κ0 := mul_pos F.hκ0_pos F.hκ0_pos
  have hcross : hyperplaneFun Q (γ t_neg) * hyperplaneFun Q (γ t_pos) < 0 := by
    rw [F.hhyp_eq (γ t_neg), F.hhyp_eq (γ t_pos)]
    have h1 : (F.tf (γ t_neg) * F.κ0) * (F.tf (γ t_pos) * F.κ0) =
        (F.tf (γ t_neg) * F.tf (γ t_pos)) * (F.κ0 * F.κ0) := by ring
    rw [h1]
    have htf_prod : F.tf (γ t_neg) * F.tf (γ t_pos) < 0 := by
      rcases lt_trichotomy (u ⬝ᵥ F.nQ) 0 with hun | hun | hun
      · have h1' : 0 < F.tf (γ t_neg) := by nlinarith
        have h2' : F.tf (γ t_pos) < 0 := by nlinarith
        exact mul_neg_of_pos_of_neg h1' h2'
      · rw [hun, mul_zero] at hu_pos
        exact (lt_irrefl 0 hu_pos).elim
      · have h1' : F.tf (γ t_neg) < 0 := by nlinarith
        have h2' : 0 < F.tf (γ t_pos) := by nlinarith
        exact mul_neg_of_neg_of_pos h1' h2'
    exact mul_neg_of_neg_of_pos htf_prod hκ_sq
  obtain ⟨hR, hsm, hVp, hWp, htype⟩ := hobs (γ t_neg) (γ t_pos) hneg_lt hpos_lt hcross
  refine ⟨hR, hsm, hVp, hWp, ?_⟩
  have hk_eq : ((Finset.univ \ R).filter fun b ↦
        0 < hyperplaneFun Q (γ t_pos) * hyperplaneFun Q (S b)) =
      ((Finset.univ \ R).filter fun b ↦ c < u ⬝ᵥ S b) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, and_congr_right_iff]
    intro _
    rw [F.hhyp_eq (γ t_pos), F.hhyp_eq (S b)]
    have h1 : (F.tf (γ t_pos) * F.κ0) * (F.tf (S b) * F.κ0) =
        (F.tf (γ t_pos) * F.tf (S b)) * (F.κ0 * F.κ0) := by ring
    rw [h1]
    have hsub : c < u ⬝ᵥ S b ↔ 0 < F.tf (S b) * (u ⬝ᵥ F.nQ) := by
      rw [← hu_sub_c (S b), sub_pos]
    rw [hsub]
    rcases lt_trichotomy (u ⬝ᵥ F.nQ) 0 with hun | hun | hun
    · have htp : F.tf (γ t_pos) < 0 := by nlinarith
      constructor
      · intro hprod
        have htf_prod : 0 < F.tf (γ t_pos) * F.tf (S b) := by nlinarith
        have htb : F.tf (S b) < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg htb hun
      · intro htb_u
        have htb : F.tf (S b) < 0 := by nlinarith
        exact mul_pos (mul_pos_of_neg_of_neg htp htb) hκ_sq
    · rw [hun, mul_zero] at hu_pos
      exact (lt_irrefl 0 hu_pos).elim
    · have htp : 0 < F.tf (γ t_pos) := by nlinarith
      constructor
      · intro hprod
        have htf_prod : 0 < F.tf (γ t_pos) * F.tf (S b) := by nlinarith
        have htb : 0 < F.tf (S b) := by nlinarith
        exact mul_pos htb hun
      · intro htb_u
        have htb : 0 < F.tf (S b) := by nlinarith
        exact mul_pos (mul_pos htp htb) hκ_sq
  rw [hk_eq] at htype
  exact htype

end PointMutations

end Papers.arxiv_2504_07752
