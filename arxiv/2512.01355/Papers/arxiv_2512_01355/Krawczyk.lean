module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kisun Lee, "A priori bounds for certified
   Krawczyk homotopy tracking", arXiv:2512.01355, https://arxiv.org/abs/2512.01355. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01355.BoxNorm
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Krawczyk Operator, $\rho$-Approximate Solutions, and Krawczyk Certification

Formalization of the complex Krawczyk method and adaptive homotopy tracking (`arXiv:2512.01355`,
Sections 2.2–2.3):

- **Jacobian differentiability and interval enclosures**: `HasJacobianOn` (Fréchet differentiability
  with matrix Jacobian on `BoxSpace n`), `EnclosesJacobianOn`, and the convex-set Mean Value
  Theorem `boxNorm_sub_le_of_hasJacobianOn`.
- **Krawczyk operator and $\rho$-approximate solutions**: `krawczykOperator`
  $K(F, x, r, Y) := -Y F(x) + (Id - Y \square JF(x + rB)) rB$, inclusion soundness
  `mem_krawczykOperator`, contraction bound `matrixBoxNorm_sub_mul_le_of_krawczyk`, and the
  certification predicates `IsApproxSol` and `IsApproxSolStrict`.
- **Krawczyk certification theorem (`thm_krawczyk`)**: when $K(F, x, r, Y) \subset r\rho B$ with
  $0 \le \rho < 1$, $r > 0$, and $Y$ invertible, there exists a unique solution $x^\star \in x + rB$
  to $F(x^\star) = 0$, $\|x - x^\star\| \le r\rho$, and the quasi-Newton map $z \mapsto z - Y F(z)$
  is $\rho$-Lipschitz on $x + rB$.
- **Refinement and adaptive tracking specifications**: postcondition specification
  `RefineSolutionSpec` and certification `RefineSolutionSpec.existsUnique_sol` for
  `RefineSolution`, together with execution-trace specification `AdaptiveTrackTrace` and path
  certification `AdaptiveTrackTrace.certifies_solPath` for `Track`.

## Main declarations

- `Papers.arxiv_2512_01355.HasJacobianOn`, `Papers.arxiv_2512_01355.EnclosesJacobianOn`,
  `Papers.arxiv_2512_01355.boxNorm_sub_le_of_hasJacobianOn`.
- `Papers.arxiv_2512_01355.krawczykOperator`, `Papers.arxiv_2512_01355.mem_krawczykOperator`,
  `Papers.arxiv_2512_01355.matrixBoxNorm_sub_mul_le_of_krawczyk`.
- `Papers.arxiv_2512_01355.IsApproxSol`, `Papers.arxiv_2512_01355.IsApproxSolStrict`,
  `Papers.arxiv_2512_01355.quasiNewton`, `Papers.arxiv_2512_01355.thm_krawczyk`.
- `Papers.arxiv_2512_01355.RefineSolutionSpec`,
  `Papers.arxiv_2512_01355.RefineSolutionSpec.existsUnique_sol`,
  `Papers.arxiv_2512_01355.AdaptiveTrackTrace`,
  `Papers.arxiv_2512_01355.AdaptiveTrackTrace.certifies_solPath`.

## Source correspondence

From `main.tex` (`arXiv:2512.01355`, Sections 2.2–2.3):
- Krawczyk operator definition (line 112), `\label{thm:Krawczyk}` (lines 116–118),
  $\rho$-approximate solution with certification radius $r$ (line 119), and
  `\label{eq:krawczyk_condition}` (line 125).
- `RefineSolution` (`\label{algo:meta_refine}`, Algorithm 1, lines 138–159) and
  `Track` (`\label{algo:track}`, Algorithm 2, lines 172–195).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_01355

open NumericalAnalysis MeasureTheory intervalIntegral
open scoped NNReal

noncomputable section

/-! ### 1. Matrix Jacobian Differentiability and Mean Value Bound -/

/-- The map $F : \mathbb{C}^n \to \mathbb{C}^n$ has continuous $\mathbb{R}$-linear Jacobian
matrix $JF(z)$ at every point $z \in S$ with respect to `BoxSpace n`. -/
def HasJacobianOn {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ))
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (S : Set (Fin n → ℂ)) : Prop :=
  (∀ z ∈ S, HasFDerivWithinAt
    (fun x : BoxSpace n ↦ BoxSpace.ofPi (F x.toPi))
    (toBoxCLM (JF z))
    {x : BoxSpace n | x.toPi ∈ S}
    (BoxSpace.ofPi z)) ∧
  ContinuousOn JF S

/-- The interval matrix $J_{\square}$ encloses $JF(z)$ for every $z \in S$. -/
def EnclosesJacobianOn {n : ℕ}
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (S : Set (Fin n → ℂ)) (JBox : IntervalMat n) : Prop :=
  ∀ z ∈ S, memIntervalMat JBox (JF z)

/-- Convex-set Mean Value Theorem under `boxNorm`: if $F$ has Jacobian matrix $JF$ with
`matrixBoxNorm (JF z) ≤ C` on a convex set $S$, then `boxNorm (F z₁ - F z₂) ≤ C * boxNorm (z₁ - z₂)`
for all $z_1, z_2 \in S$. -/
theorem boxNorm_sub_le_of_hasJacobianOn {n : ℕ}
    {F : (Fin n → ℂ) → (Fin n → ℂ)} {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {S : Set (Fin n → ℂ)} {C : ℝ}
    (hS : Convex ℝ S) (hF : HasJacobianOn F JF S)
    (hC : ∀ z ∈ S, matrixBoxNorm (JF z) ≤ C)
    {z₁ z₂ : Fin n → ℂ} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) :
    boxNorm (F z₁ - F z₂) ≤ C * boxNorm (z₁ - z₂) := by
  let S' : Set (BoxSpace n) := {x | x.toPi ∈ S}
  have hS' : Convex ℝ S' := by
    intro x hx y hy a b ha hb hab
    exact hS hx hy ha hb hab
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x : BoxSpace n ↦ BoxSpace.ofPi (F x.toPi))
    (f' := fun x : BoxSpace n ↦ toBoxCLM (JF x.toPi))
    (s := S') (C := C)
    (fun x hx ↦ hF.1 x.toPi hx)
    (fun x hx ↦ hC x.toPi hx)
    hS' hz₂ hz₁
  simpa only [BoxSpace.norm_def, BoxSpace.sub_toPi, BoxSpace.toPi_ofPi, BoxSpace.dist_def] using h

/-! ### 2. Krawczyk Operator and Contraction Bound -/

/-- The complex Krawczyk operator
$K(F, x, r, Y) := -Y F(x) + (Id - Y \square JF(x + rB)) rB$. -/
def krawczykOperator {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ))
    (x : Fin n → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (Y : Matrix (Fin n) (Fin n) ℂ) (JBox : IntervalMat n) : IntervalVec n :=
  intervalVecAdd
    (fun i ↦ ComplexRectInterval.singleton (-(Y.mulVec (F x)) i))
    (intervalMatMulVec
      (intervalMatSub (intervalMatId n) (matIntervalMatMul Y JBox))
      (scaleBox r hr n))

/-- Definitional formula for `krawczykOperator`. -/
theorem krawczykOperator_def {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ))
    (x : Fin n → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (Y : Matrix (Fin n) (Fin n) ℂ) (JBox : IntervalMat n) :
    krawczykOperator F x r hr Y JBox =
      intervalVecAdd
        (fun i ↦ ComplexRectInterval.singleton (-(Y.mulVec (F x)) i))
        (intervalMatMulVec
          (intervalMatSub (intervalMatId n) (matIntervalMatMul Y JBox))
          (scaleBox r hr n)) := rfl

/-- Soundness of `krawczykOperator`: for every $M \in J_{\square}$ and $w$ with `boxNorm w ≤ r`,
the vector $-Y F(x) + (I - Y M) w$ belongs to `krawczykOperator F x r hr Y JBox`. -/
theorem mem_krawczykOperator {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ))
    (x : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (Y : Matrix (Fin n) (Fin n) ℂ) {JBox : IntervalMat n}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : memIntervalMat JBox M)
    {w : Fin n → ℂ} (hw : boxNorm w ≤ r) :
    memIntervalVec (krawczykOperator F x r hr Y JBox)
      (-(Y.mulVec (F x)) + (1 - Y * M).mulVec w) := by
  refine mem_intervalVecAdd ?_ ?_
  · intro i
    exact (ComplexRectInterval.mem_singleton _ _).mpr rfl
  · refine mem_intervalMatMulVec ?_ ((memIntervalVec_scaleBox_iff hr w).mpr hw)
    exact mem_intervalMatSub (mem_intervalMatId n) (mem_matIntervalMatMul Y hM)

/-- Central symmetry of the box $rB$ implies that if $\|K(F, x, r, Y)\| \le r \rho$ and
$M \in J_{\square}$, then $\|I - Y M\| \le \rho$. -/
theorem matrixBoxNorm_sub_mul_le_of_krawczyk {n : ℕ}
    {F : (Fin n → ℂ) → (Fin n → ℂ)} {x : Fin n → ℂ} {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 ≤ ρ) {Y : Matrix (Fin n) (Fin n) ℂ}
    {JBox : IntervalMat n} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : memIntervalMat JBox M)
    (hK : intervalVecNorm (krawczykOperator F x r hr.le Y JBox) ≤ r * ρ) :
    matrixBoxNorm (1 - Y * M) ≤ ρ := by
  have hbox : ∀ w : Fin n → ℂ, boxNorm w ≤ r →
      boxNorm ((1 - Y * M).mulVec w) ≤ r * ρ := by
    intro w hw
    have hu1 := boxNorm_le_intervalVecNorm (mem_krawczykOperator F x hr.le Y hM hw)
    have hu2 := boxNorm_le_intervalVecNorm
      (mem_krawczykOperator F x hr.le Y hM (by rwa [boxNorm_neg]))
    have hdiff : (-(Y.mulVec (F x)) + (1 - Y * M).mulVec w) -
        (-(Y.mulVec (F x)) + (1 - Y * M).mulVec (-w)) =
        (2 : ℝ) • ((1 - Y * M).mulVec w) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Matrix.mulVec_neg,
        Complex.real_smul, Complex.ofReal_ofNat]
      ring
    have h2 : (2 : ℝ) * boxNorm ((1 - Y * M).mulVec w) ≤ 2 * (r * ρ) := by
      calc
        (2 : ℝ) * boxNorm ((1 - Y * M).mulVec w)
          = |(2 : ℝ)| * boxNorm ((1 - Y * M).mulVec w) := by norm_num
        _ = boxNorm ((2 : ℝ) • ((1 - Y * M).mulVec w)) := (boxNorm_real_smul 2 _).symm
        _ = boxNorm ((-(Y.mulVec (F x)) + (1 - Y * M).mulVec w) -
              (-(Y.mulVec (F x)) + (1 - Y * M).mulVec (-w))) := by rw [hdiff]
        _ ≤ boxNorm (-(Y.mulVec (F x)) + (1 - Y * M).mulVec w) +
              boxNorm (-(Y.mulVec (F x)) + (1 - Y * M).mulVec (-w)) := boxNorm_sub_le _ _
        _ ≤ intervalVecNorm (krawczykOperator F x r hr.le Y JBox) +
              intervalVecNorm (krawczykOperator F x r hr.le Y JBox) := add_le_add hu1 hu2
        _ ≤ r * ρ + r * ρ := add_le_add hK hK
        _ = 2 * (r * ρ) := by ring
    linarith
  refine matrixBoxNorm_le_of_mulVec_le hρ (fun v ↦ ?_)
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hvpos : 0 < boxNorm v := lt_of_le_of_ne (boxNorm_nonneg v)
      (Ne.symm (mt (boxNorm_eq_zero_iff v).mp hv))
    let c : ℝ := r / boxNorm v
    have hc : 0 < c := div_pos hr hvpos
    have hcw : boxNorm (c • v) ≤ r := by
      rw [boxNorm_real_smul, abs_of_pos hc, div_mul_cancel₀ _ hvpos.ne']
    have hmul : (1 - Y * M).mulVec (c • v) = c • ((1 - Y * M).mulVec v) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      ring
    have hbound := hbox (c • v) hcw
    rw [hmul, boxNorm_real_smul, abs_of_pos hc] at hbound
    have hdiv : c * boxNorm ((1 - Y * M).mulVec v) ≤ c * (ρ * boxNorm v) := by
      calc
        c * boxNorm ((1 - Y * M).mulVec v) ≤ r * ρ := hbound
        _ = (r / boxNorm v) * (ρ * boxNorm v) := by
            field_simp [hvpos.ne']
        _ = c * (ρ * boxNorm v) := rfl
    exact le_of_mul_le_mul_left hdiv hc

/-! ### 3. $\rho$-Approximate Solutions and Krawczyk Certification Theorem -/

/-- $x \in \mathbb{C}^n$ is a $\rho$-approximate solution to $F = 0$ with certification radius
$r > 0$, preconditioning matrix $Y$, and Jacobian enclosure $J_{\square}$ when
$\|K(F, x, r, Y)\| \le r \rho$. -/
def IsApproxSol {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ))
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) (r : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ)
    (JBox : IntervalMat n) (ρ : ℝ) : Prop :=
  ∃ (hr : 0 < r), 0 ≤ ρ ∧ IsUnit Y.det ∧
    HasJacobianOn F JF (closedBox x r) ∧
    EnclosesJacobianOn JF (closedBox x r) JBox ∧
    intervalVecNorm (krawczykOperator F x r hr.le Y JBox) ≤ r * ρ

/-- Strict Krawczyk test $\|K(F, x, r, Y)\| < r \rho$. -/
def IsApproxSolStrict {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ))
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) (r : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ)
    (JBox : IntervalMat n) (ρ : ℝ) : Prop :=
  ∃ (hr : 0 < r), 0 ≤ ρ ∧ IsUnit Y.det ∧
    HasJacobianOn F JF (closedBox x r) ∧
    EnclosesJacobianOn JF (closedBox x r) JBox ∧
    intervalVecNorm (krawczykOperator F x r hr.le Y JBox) < r * ρ

/-- Strict Krawczyk certification implies non-strict Krawczyk certification. -/
theorem IsApproxSolStrict.toIsApproxSol {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {r : ℝ} {Y : Matrix (Fin n) (Fin n) ℂ}
    {JBox : IntervalMat n} {ρ : ℝ}
    (h : IsApproxSolStrict F JF x r Y JBox ρ) :
    IsApproxSol F JF x r Y JBox ρ := by
  obtain ⟨hr, hρ, hY, hJF, hEnc, hK⟩ := h
  exact ⟨hr, hρ, hY, hJF, hEnc, hK.le⟩

/-- Uniform pointwise Krawczyk condition $\|-Y F(x) + (Id - Y JF(z)) w\| \le r \rho$ for all
$z \in x + rB$ and $w \in rB$. -/
def IsPointwiseApproxSol {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ))
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) (r : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ) (ρ : ℝ) : Prop :=
  0 < r ∧ 0 ≤ ρ ∧ IsUnit Y.det ∧
    HasJacobianOn F JF (closedBox x r) ∧
    ∀ z ∈ closedBox x r, ∀ w : Fin n → ℂ, boxNorm w ≤ r →
      boxNorm (-(Y.mulVec (F x)) + (1 - Y * JF z).mulVec w) ≤ r * ρ

/-- Interval-enclosure Krawczyk certification `IsApproxSol` implies `IsPointwiseApproxSol`. -/
theorem IsApproxSol.toPointwise {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {r : ℝ} {Y : Matrix (Fin n) (Fin n) ℂ}
    {JBox : IntervalMat n} {ρ : ℝ}
    (h : IsApproxSol F JF x r Y JBox ρ) :
    IsPointwiseApproxSol F JF x r Y ρ := by
  obtain ⟨hr, hρ, hY, hJF, hEnc, hK⟩ := h
  refine ⟨hr, hρ, hY, hJF, fun z hz w hw ↦ ?_⟩
  exact le_trans (boxNorm_le_intervalVecNorm (mem_krawczykOperator F x hr.le Y (hEnc z hz) hw)) hK

/-- Central symmetry of `closedBox x r` implies `matrixBoxNorm (1 - Y * JF z) ≤ ρ` from
`IsPointwiseApproxSol`. -/
theorem matrixBoxNorm_sub_mul_le_of_pointwise {n : ℕ}
    {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {r : ℝ} {Y : Matrix (Fin n) (Fin n) ℂ} {ρ : ℝ}
    (h : IsPointwiseApproxSol F JF x r Y ρ)
    {z : Fin n → ℂ} (hz : z ∈ closedBox x r) :
    matrixBoxNorm (1 - Y * JF z) ≤ ρ := by
  obtain ⟨hr, hρ, _, _, hK⟩ := h
  refine matrixBoxNorm_le_of_mulVec_le hρ fun v ↦ ?_
  rcases eq_or_lt_of_le (boxNorm_nonneg v) with hv0 | hv_pos
  · have hv_eq : v = 0 := (boxNorm_eq_zero_iff v).mp hv0.symm
    simp [hv_eq]
  · let c : ℝ := r / boxNorm v
    have hc_pos : 0 < c := div_pos hr hv_pos
    let w : Fin n → ℂ := c • v
    have hw_norm : boxNorm w ≤ r := by
      rw [boxNorm_real_smul, abs_of_pos hc_pos, div_mul_cancel₀ _ hv_pos.ne']
    have hw_neg_norm : boxNorm (-w) ≤ r := by
      rwa [boxNorm_neg]
    have h1 := hK z hz w hw_norm
    have h2 := hK z hz (-w) hw_neg_norm
    have h2' : boxNorm ((Y.mulVec (F x)) + (1 - Y * JF z).mulVec w) ≤ r * ρ := by
      have heq : (Y.mulVec (F x)) + (1 - Y * JF z).mulVec w =
          -(-(Y.mulVec (F x)) + (1 - Y * JF z).mulVec (-w)) := by
        rw [Matrix.mulVec_neg]
        abel
      rw [heq, boxNorm_neg]
      exact h2
    have hdouble : (2 : ℝ) * boxNorm ((1 - Y * JF z).mulVec w) ≤ 2 * (r * ρ) := by
      have hid : (2 : ℝ) • (1 - Y * JF z).mulVec w =
          (-(Y.mulVec (F x)) + (1 - Y * JF z).mulVec w) +
            ((Y.mulVec (F x)) + (1 - Y * JF z).mulVec w) := by
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Complex.real_smul]
        push_cast
        ring
      calc
        (2 : ℝ) * boxNorm ((1 - Y * JF z).mulVec w)
          = boxNorm ((2 : ℝ) • (1 - Y * JF z).mulVec w) := by
              rw [boxNorm_real_smul, abs_of_pos (by norm_num)]
        _ = boxNorm ((-(Y.mulVec (F x)) + (1 - Y * JF z).mulVec w) +
              ((Y.mulVec (F x)) + (1 - Y * JF z).mulVec w)) := by rw [hid]
        _ ≤ boxNorm (-(Y.mulVec (F x)) + (1 - Y * JF z).mulVec w) +
              boxNorm ((Y.mulVec (F x)) + (1 - Y * JF z).mulVec w) := boxNorm_add_le _ _
        _ ≤ r * ρ + r * ρ := add_le_add h1 h2'
        _ = 2 * (r * ρ) := by ring
    have hw_mul : boxNorm ((1 - Y * JF z).mulVec w) = c * boxNorm ((1 - Y * JF z).mulVec v) := by
      rw [Matrix.mulVec_smul, boxNorm_real_smul, abs_of_pos hc_pos]
    rw [hw_mul] at hdouble
    have hcv : c * boxNorm ((1 - Y * JF z).mulVec v) ≤ r * ρ := by linarith
    have hmul_v : (r / boxNorm v) * boxNorm ((1 - Y * JF z).mulVec v) ≤
        (r / boxNorm v) * (ρ * boxNorm v) := by
      calc
        (r / boxNorm v) * boxNorm ((1 - Y * JF z).mulVec v)
          ≤ r * ρ := hcv
        _ = (r / boxNorm v) * (ρ * boxNorm v) := by
            field_simp [hv_pos.ne']
    exact le_of_mul_le_mul_left hmul_v hc_pos

/-- Quasi-Newton operator $z \mapsto z - Y F(z)$. -/
def quasiNewton {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ))
    (Y : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) : Fin n → ℂ :=
  z - Y.mulVec (F z)

/-- The quasi-Newton operator has Jacobian matrix $I - Y \cdot JF(z)$ on $S$. -/
theorem hasJacobianOn_quasiNewton {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {S : Set (Fin n → ℂ)}
    (Y : Matrix (Fin n) (Fin n) ℂ) (hF : HasJacobianOn F JF S) :
    HasJacobianOn (quasiNewton F Y) (fun z ↦ 1 - Y * JF z) S := by
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have hid : HasFDerivWithinAt (fun x : BoxSpace n ↦ x)
        (toBoxCLM (1 : Matrix (Fin n) (Fin n) ℂ))
        {x : BoxSpace n | x.toPi ∈ S} (BoxSpace.ofPi z) := by
      rw [toBoxCLM_one]
      exact hasFDerivWithinAt_id _ _
    have hcomp : HasFDerivWithinAt
        (fun x : BoxSpace n ↦ (toBoxCLM Y) (BoxSpace.ofPi (F x.toPi)))
        ((toBoxCLM Y).comp (toBoxCLM (JF z)))
        {x : BoxSpace n | x.toPi ∈ S} (BoxSpace.ofPi z) :=
      (toBoxCLM Y).hasFDerivAt.comp_hasFDerivWithinAt _ (hF.1 z hz)
    have hsub := hid.sub hcomp
    have hfn : ((fun x : BoxSpace n ↦ x) - fun x ↦ (toBoxCLM Y) (BoxSpace.ofPi (F x.toPi))) =
        (fun x : BoxSpace n ↦ BoxSpace.ofPi (quasiNewton F Y x.toPi)) := by
      ext x i
      rfl
    have hder : toBoxCLM (1 : Matrix (Fin n) (Fin n) ℂ) -
        (toBoxCLM Y).comp (toBoxCLM (JF z)) = toBoxCLM (1 - Y * JF z) := by
      rw [toBoxCLM_sub, toBoxCLM_mul]
    rw [hfn, hder] at hsub
    exact hsub
  · exact continuousOn_const.sub (continuousOn_const.mul hF.2)

/-- Lipschitz continuity of the quasi-Newton operator on `closedBox x r` from
`IsPointwiseApproxSol`. -/
theorem quasiNewton_lipschitzOn_pointwise {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {r : ℝ} {Y : Matrix (Fin n) (Fin n) ℂ} {ρ : ℝ}
    (hApprox : IsPointwiseApproxSol F JF x r Y ρ) :
    ∀ z₁ ∈ closedBox x r, ∀ z₂ ∈ closedBox x r,
      boxNorm (quasiNewton F Y z₁ - quasiNewton F Y z₂) ≤ ρ * boxNorm (z₁ - z₂) := by
  have hJF := hApprox.2.2.2.1
  intro z₁ hz₁ z₂ hz₂
  exact boxNorm_sub_le_of_hasJacobianOn (closedBox_convex x r)
    (hasJacobianOn_quasiNewton Y hJF)
    (fun z hz ↦ matrixBoxNorm_sub_mul_le_of_pointwise hApprox hz)
    hz₁ hz₂

/-- Lipschitz continuity of the quasi-Newton operator on `closedBox x r` with constant $\rho$. -/
theorem quasiNewton_lipschitzOn {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {r : ℝ} {Y : Matrix (Fin n) (Fin n) ℂ}
    {JBox : IntervalMat n} {ρ : ℝ}
    (hApprox : IsApproxSol F JF x r Y JBox ρ) :
    ∀ z₁ ∈ closedBox x r, ∀ z₂ ∈ closedBox x r,
      boxNorm (quasiNewton F Y z₁ - quasiNewton F Y z₂) ≤ ρ * boxNorm (z₁ - z₂) :=
  quasiNewton_lipschitzOn_pointwise hApprox.toPointwise

/-- Image bound `boxNorm (quasiNewton F Y z - x) ≤ r * ρ` for every $z \in x + rB$ from
`IsPointwiseApproxSol`. -/
theorem quasiNewton_image_sub_norm_le_pointwise {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {r : ℝ} {Y : Matrix (Fin n) (Fin n) ℂ} {ρ : ℝ}
    (hApprox : IsPointwiseApproxSol F JF x r Y ρ)
    {z : Fin n → ℂ} (hz : z ∈ closedBox x r) :
    boxNorm (quasiNewton F Y z - x) ≤ r * ρ := by
  obtain ⟨_, _, _, hJF, hK_pt⟩ := hApprox
  let d : Fin n → ℂ := z - x
  have hd : boxNorm d ≤ r := hz
  let path : ℝ → BoxSpace n := fun s ↦ BoxSpace.ofPi (x + s • d)
  have hpath_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, (path s).toPi ∈ closedBox x r := by
    intro s hs
    rw [mem_closedBox_iff, BoxSpace.toPi_ofPi, add_sub_cancel_left, boxNorm_real_smul,
      abs_of_nonneg hs.1]
    calc
      s * boxNorm d ≤ 1 * r := mul_le_mul hs.2 hd (boxNorm_nonneg d) zero_le_one
      _ = r := one_mul r
  let g : BoxSpace n → BoxSpace n := fun w ↦ BoxSpace.ofPi (quasiNewton F Y w.toPi)
  have hg_jac := hasJacobianOn_quasiNewton Y hJF
  have hwithin : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ g (path t))
        (toBoxCLM (1 - Y * JF (path s).toPi) (BoxSpace.ofPi d)) (Set.Icc (0 : ℝ) 1) s := by
    intro s hs
    have hlin : HasDerivAt path (BoxSpace.ofPi d) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ BoxSpace.ofPi x + t • BoxSpace.ofPi d)
          ((0 : BoxSpace n) + (1 : ℝ) • BoxSpace.ofPi d) s :=
        (hasDerivAt_const s (BoxSpace.ofPi x)).add ((hasDerivAt_id s).smul_const _)
      have hpath_eq : (fun t : ℝ ↦ BoxSpace.ofPi x + t • BoxSpace.ofPi d) = path := by
        ext t i
        rfl
      rw [hpath_eq, zero_add, one_smul] at h1
      exact h1
    exact (hg_jac.1 (path s).toPi (hpath_mem s hs)).comp_hasDerivWithinAt s
      hlin.hasDerivWithinAt (fun t ht ↦ hpath_mem t ht)
  have hcont_gpath : ContinuousOn (fun t : ℝ ↦ g (path t)) (Set.Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hwithin s hs).continuousWithinAt
  have hderiv_open : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ g (path t))
        (toBoxCLM (1 - Y * JF (path s).toPi) (BoxSpace.ofPi d)) s :=
    fun s hs ↦ (hwithin s (Set.Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hcont_der : ContinuousOn
      (fun s : ℝ ↦ toBoxCLM (1 - Y * JF (path s).toPi) (BoxSpace.ofPi d))
      (Set.Icc (0 : ℝ) 1) := by
    have hpath_cont : ContinuousOn (fun s : ℝ ↦ (path s).toPi) (Set.Icc (0 : ℝ) 1) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hmat_cont : ContinuousOn (fun s : ℝ ↦ 1 - Y * JF (path s).toPi) (Set.Icc (0 : ℝ) 1) :=
      hg_jac.2.comp hpath_cont hpath_mem
    let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] BoxSpace n :=
      { toFun := fun M ↦ toBoxCLM M (BoxSpace.ofPi d)
        map_add' := fun M N ↦ by rw [toBoxCLM_add, add_apply]
        map_smul' := fun c M ↦ by
          rw [toBoxCLM_real_smul, smul_apply]
          rfl }
    have hclm_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦
        toBoxCLM M (BoxSpace.ofPi d)) := L.continuous_of_finiteDimensional
    exact hclm_cont.comp_continuousOn hmat_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hcont_gpath hderiv_open (hcont_der.intervalIntegrable_of_Icc zero_le_one)
  let v₀ : BoxSpace n := BoxSpace.ofPi (-(Y.mulVec (F x)))
  have hconst_int : ∫ _ in (0 : ℝ)..1, v₀ = v₀ := by
    simp
  have hsum_int :
      (∫ s in (0 : ℝ)..1, (v₀ + toBoxCLM (1 - Y * JF (path s).toPi) (BoxSpace.ofPi d))) =
        BoxSpace.ofPi (quasiNewton F Y z - x) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (hcont_der.intervalIntegrable_of_Icc zero_le_one), hconst_int, hftc]
    ext i
    have h1 : (path 1).toPi = z := by
      simp [path, d]
    have h0 : (path 0).toPi = x := by
      simp [path]
    simp only [v₀, g, h1, h0, quasiNewton, BoxSpace.add_toPi, BoxSpace.sub_toPi,
      BoxSpace.toPi_ofPi, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  have hnorm_bound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖v₀ + toBoxCLM (1 - Y * JF (path s).toPi) (BoxSpace.ofPi d)‖ ≤ r * ρ := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_mem : (path s).toPi ∈ closedBox x r := hpath_mem s ⟨hs.1.le, hs.2⟩
    exact hK_pt (path s).toPi hs_mem d hd
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_bound
  rw [hsum_int, BoxSpace.norm_def, BoxSpace.toPi_ofPi] at hint_norm
  norm_num at hint_norm
  exact hint_norm

/-- Image bound `boxNorm (quasiNewton F Y z - x) ≤ r * ρ` for every $z \in x + rB$, proved via the
integral representation $g(z) - x = \int_0^1 (-Y F(x) + (I - Y JF(x + s(z-x)))(z-x))\,ds$. -/
theorem quasiNewton_image_sub_norm_le {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {r : ℝ} {Y : Matrix (Fin n) (Fin n) ℂ}
    {JBox : IntervalMat n} {ρ : ℝ}
    (hApprox : IsApproxSol F JF x r Y JBox ρ)
    {z : Fin n → ℂ} (hz : z ∈ closedBox x r) :
    boxNorm (quasiNewton F Y z - x) ≤ r * ρ :=
  quasiNewton_image_sub_norm_le_pointwise hApprox.toPointwise hz

/-- **Krawczyk Certification Theorem (pointwise-box form)**:
Suppose $\|-Y F(x) + (Id - Y JF(z)) w\| \le r \rho$ for all $z \in x + rB$ and $w \in rB$
(`IsPointwiseApproxSol F JF x r Y ρ`) with $r > 0$, $0 \le \rho < 1$, and $Y$ invertible. Then:
1. There exists a unique solution $x^\star \in x + rB$ to $F(x^\star) = 0$;
2. $\|x - x^\star\| \le r \rho$;
3. The quasi-Newton map $z \mapsto z - Y F(z)$ is $\rho$-Lipschitz on $x + rB$. -/
theorem thm_krawczyk_pointwise {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {r : ℝ} {Y : Matrix (Fin n) (Fin n) ℂ} {ρ : ℝ}
    (hApprox : IsPointwiseApproxSol F JF x r Y ρ) (hρ1 : ρ < 1) :
    (∃! xStar : Fin n → ℂ, xStar ∈ closedBox x r ∧ F xStar = 0) ∧
    (∀ xStar : Fin n → ℂ, xStar ∈ closedBox x r → F xStar = 0 → boxNorm (x - xStar) ≤ r * ρ) ∧
    (∀ z₁ ∈ closedBox x r, ∀ z₂ ∈ closedBox x r,
      boxNorm (quasiNewton F Y z₁ - quasiNewton F Y z₂) ≤ ρ * boxNorm (z₁ - z₂)) := by
  have hLip := quasiNewton_lipschitzOn_pointwise hApprox
  have hImg : ∀ {z : Fin n → ℂ}, z ∈ closedBox x r →
      boxNorm (quasiNewton F Y z - x) ≤ r * ρ :=
    fun hz ↦ quasiNewton_image_sub_norm_le_pointwise hApprox hz
  obtain ⟨hr, hρ0, hY, _, _⟩ := hApprox
  let S : Set (BoxSpace n) := {w | w.toPi ∈ closedBox x r}
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun w : BoxSpace n ↦ boxNorm (w.toPi - x)) := by
      have h1 : Continuous (fun w : BoxSpace n ↦ w - BoxSpace.ofPi x) :=
        continuous_id.sub continuous_const
      exact h1.norm
    exact isClosed_le hcont continuous_const
  let fBox : BoxSpace n → BoxSpace n := fun w ↦ BoxSpace.ofPi (quasiNewton F Y w.toPi)
  have hMaps : Set.MapsTo fBox S S := by
    intro w hw
    change boxNorm (quasiNewton F Y w.toPi - x) ≤ r
    calc
      boxNorm (quasiNewton F Y w.toPi - x) ≤ r * ρ := hImg hw
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hρ1.le hr.le
      _ = r := mul_one r
  let k : NNReal := ⟨ρ, hρ0⟩
  have hLipR : LipschitzWith k (hMaps.restrict fBox S S) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    simp only [Subtype.dist_eq, BoxSpace.dist_def, Set.MapsTo.val_restrict_apply, fBox, k]
    exact hLip w₁.1.toPi w₁.2 w₂.1.toPi w₂.2
  have hContr : ContractingWith k (hMaps.restrict fBox S S) := ⟨hρ1, hLipR⟩
  let w₀ : BoxSpace n := BoxSpace.ofPi x
  have hw₀ : w₀ ∈ S := self_mem_closedBox x hr.le
  obtain ⟨wStar, hwStarMem, hwFix, _⟩ :=
    hContr.exists_fixedPoint' hS_closed.isComplete hMaps hw₀ (edist_ne_top w₀ (fBox w₀))
  have hFix_iff : ∀ z : Fin n → ℂ, quasiNewton F Y z = z ↔ F z = 0 := by
    intro z
    rw [quasiNewton, sub_eq_self]
    constructor
    · intro hYz
      calc
        F z = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec (F z) := (Matrix.one_mulVec _).symm
        _ = (Y⁻¹ * Y).mulVec (F z) := by rw [Matrix.nonsing_inv_mul Y hY]
        _ = Y⁻¹.mulVec (Y.mulVec (F z)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Y⁻¹.mulVec 0 := by rw [hYz]
        _ = 0 := Matrix.mulVec_zero _
    · intro hFz
      rw [hFz, Matrix.mulVec_zero]
  have hwStarFix : quasiNewton F Y wStar.toPi = wStar.toPi := congrArg BoxSpace.toPi hwFix
  refine ⟨⟨wStar.toPi, ⟨hwStarMem, (hFix_iff _).mp hwStarFix⟩, ?_⟩, ?_, hLip⟩
  · intro z ⟨hzMem, hzZero⟩
    have hzFix : quasiNewton F Y z = z := (hFix_iff z).mpr hzZero
    have hdist : boxNorm (z - wStar.toPi) ≤ ρ * boxNorm (z - wStar.toPi) := by
      calc
        boxNorm (z - wStar.toPi)
          = boxNorm (quasiNewton F Y z - quasiNewton F Y wStar.toPi) := by rw [hzFix, hwStarFix]
        _ ≤ ρ * boxNorm (z - wStar.toPi) := hLip z hzMem wStar.toPi hwStarMem
    have hzero : boxNorm (z - wStar.toPi) = 0 := by
      nlinarith [boxNorm_nonneg (z - wStar.toPi)]
    exact sub_eq_zero.mp ((boxNorm_eq_zero_iff _).mp hzero)
  · intro xStar hxMem hxZero
    rw [boxNorm_sub_comm, ← (hFix_iff xStar).mpr hxZero]
    exact hImg hxMem

/-- **Krawczyk Certification Theorem**:
Suppose $K(F, x, r, Y) \subset r\rho B$ (i.e. `IsApproxSol F JF x r Y JBox ρ`) for some $r > 0$,
$0 \le \rho < 1$, and invertible matrix $Y \in \mathbb{C}^{n \times n}$. Then:
1. There exists a unique solution $x^\star \in x + rB$ to $F(x^\star) = 0$;
2. $\|x - x^\star\| \le r \rho$;
3. The quasi-Newton map $z \mapsto z - Y F(z)$ is $\rho$-Lipschitz on $x + rB$. -/
theorem thm_krawczyk {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {r : ℝ} {Y : Matrix (Fin n) (Fin n) ℂ}
    {JBox : IntervalMat n} {ρ : ℝ}
    (hApprox : IsApproxSol F JF x r Y JBox ρ) (hρ1 : ρ < 1) :
    (∃! xStar : Fin n → ℂ, xStar ∈ closedBox x r ∧ F xStar = 0) ∧
    (∀ xStar : Fin n → ℂ, xStar ∈ closedBox x r → F xStar = 0 → boxNorm (x - xStar) ≤ r * ρ) ∧
    (∀ z₁ ∈ closedBox x r, ∀ z₂ ∈ closedBox x r,
      boxNorm (quasiNewton F Y z₁ - quasiNewton F Y z₂) ≤ ρ * boxNorm (z₁ - z₂)) :=
  thm_krawczyk_pointwise hApprox.toPointwise hρ1

/-! ### 4. Refinement and Adaptive Tracking Specifications (Algorithms 1 & 2, Section 2.3) -/

/-- Postcondition specification for `RefineSolution`: a $\rho$-approximate solution
$(\tilde{x}, \tilde{r}, \tilde{Y})$ with Jacobian enclosure $J_{\square}$ satisfying
$0 < \tilde{r} \le 1$, $\tilde{Y} = JF(\tilde{x})^{-1}$, the strict Krawczyk inequality
$\|K(F, \tilde{x}, \tilde{r}, \tilde{Y})\| < \tilde{r}\rho$, and radius maximality against
doubling $\tilde{r}$ within $(0, 1]$. -/
structure RefineSolutionSpec {n : ℕ}
    (F : (Fin n → ℂ) → (Fin n → ℂ))
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (ρ : ℝ) where
  /-- Refined approximate solution $\tilde{x}$. -/
  xTilde : Fin n → ℂ
  /-- Refined certification radius $\tilde{r}$. -/
  rTilde : ℝ
  /-- Preconditioning inverse Jacobian matrix $\tilde{Y} = JF(\tilde{x})^{-1}$. -/
  YTilde : Matrix (Fin n) (Fin n) ℂ
  /-- Interval enclosure $J_{\square}$ of $JF$ over $\tilde{x} + \tilde{r} B$. -/
  JBox : IntervalMat n
  rTilde_pos : 0 < rTilde
  rTilde_le_one : rTilde ≤ 1
  YTilde_eq : YTilde = (JF xTilde)⁻¹
  approx_strict : IsApproxSolStrict F JF xTilde rTilde YTilde JBox ρ
  radius_maximal :
    ¬ (2 * rTilde ≤ 1 ∧ ∃ JBox₂, IsApproxSolStrict F JF xTilde (2 * rTilde) YTilde JBox₂ ρ)

/-- Every post-refinement state satisfying `RefineSolutionSpec` certifies a unique zero
$x^\star \in \tilde{x} + \tilde{r} B$ with $\|\tilde{x} - x^\star\| \le \tilde{r} \rho$. -/
theorem RefineSolutionSpec.existsUnique_sol {n : ℕ}
    {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {ρ : ℝ} (spec : RefineSolutionSpec F JF ρ) (hρ1 : ρ < 1) :
    (∃! xStar : Fin n → ℂ, xStar ∈ closedBox spec.xTilde spec.rTilde ∧ F xStar = 0) ∧
    (∀ xStar : Fin n → ℂ, xStar ∈ closedBox spec.xTilde spec.rTilde → F xStar = 0 →
      boxNorm (spec.xTilde - xStar) ≤ spec.rTilde * ρ) :=
  ⟨(thm_krawczyk spec.approx_strict.toIsApproxSol hρ1).1,
   (thm_krawczyk spec.approx_strict.toIsApproxSol hρ1).2.1⟩

/-- Execution-trace specification for adaptive Krawczyk homotopy tracking over $[0, 1]$ with
thresholds $0 \le \rho < \tau$: a strictly increasing step grid $0 = t_0 < t_1 < \dots < t_P$
covering $[0, 1]$, refined $\rho$-approximate iterates $(y_i, r_i, Y_i)$ at each grid point $t_i$,
$\tau$-approximate interval certifications over every subinterval $[t_i, t_{i+1}]$, and a final
$\rho$-refined state $(y_{\mathrm{end}}, r_{\mathrm{end}}, Y_{\mathrm{end}})$ at $t = 1$. -/
structure AdaptiveTrackTrace {n : ℕ}
    (F : ℝ → (Fin n → ℂ) → (Fin n → ℂ))
    (JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (ρ τ : ℝ) (P : ℕ) where
  ρ_nonneg : 0 ≤ ρ
  ρ_lt_τ : ρ < τ
  /-- Time grid $t_0, t_1, \dots, t_P$. -/
  t : ℕ → ℝ
  t_zero : t 0 = 0
  t_strictMono : StrictMono t
  t_lt_one : ∀ i < P, t i < 1
  one_le_t_end : 1 ≤ t P
  /-- Refined $\rho$-approximate solutions $y_0, \dots, y_{P-1}$. -/
  y : ℕ → (Fin n → ℂ)
  /-- Certification radii $r_0, \dots, r_{P-1}$. -/
  r : ℕ → ℝ
  /-- Preconditioning matrices $Y_0, \dots, Y_{P-1}$. -/
  Y : ℕ → Matrix (Fin n) (Fin n) ℂ
  /-- Interval Jacobian enclosures $J_{\square, 0}, \dots, J_{\square, P-1}$. -/
  JBox : ℕ → IntervalMat n
  step_refined : ∀ i < P, IsApproxSolStrict (F (t i)) (JF (t i)) (y i) (r i) (Y i) (JBox i) ρ
  step_certified : ∀ i < P, ∀ t' ∈ Set.Icc (t i) (t (i + 1)),
    ∃ JBoxT, IsApproxSol (F t') (JF t') (y i) (r i) (Y i) JBoxT τ
  /-- Final refined approximate solution $y_{\mathrm{end}}$ at $t = 1$. -/
  yEnd : Fin n → ℂ
  /-- Final certification radius $r_{\mathrm{end}}$ at $t = 1$. -/
  rEnd : ℝ
  /-- Final preconditioning matrix $Y_{\mathrm{end}}$ at $t = 1$. -/
  YEnd : Matrix (Fin n) (Fin n) ℂ
  /-- Final interval Jacobian enclosure at $t = 1$. -/
  JBoxEnd : IntervalMat n
  end_refined : IsApproxSolStrict (F 1) (JF 1) yEnd rEnd YEnd JBoxEnd ρ

/-- Certified solution path theorem for an adaptive Krawczyk tracking trace: for every
$s \in [0, 1]$, there is a covering step interval $[t_i, t_{i+1}]$ ($i < P$) inside which
$F_s(x^\star) = 0$ has a unique solution $x^\star \in y_i + r_i B$ with
$\|y_i - x^\star\| \le r_i \tau$, and at $t = 1$ there is a unique solution
$x_{\mathrm{end}}^\star \in y_{\mathrm{end}} + r_{\mathrm{end}} B$ with
$\|y_{\mathrm{end}} - x_{\mathrm{end}}^\star\| \le r_{\mathrm{end}} \rho$. -/
theorem AdaptiveTrackTrace.certifies_solPath {n : ℕ}
    {F : ℝ → (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {ρ τ : ℝ} {P : ℕ}
    (tr : AdaptiveTrackTrace F JF ρ τ P) (hτ1 : τ < 1) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ i < P, s ∈ Set.Icc (tr.t i) (tr.t (i + 1)) ∧
      (∃! xStar : Fin n → ℂ, xStar ∈ closedBox (tr.y i) (tr.r i) ∧ F s xStar = 0) ∧
      (∀ xStar : Fin n → ℂ, xStar ∈ closedBox (tr.y i) (tr.r i) → F s xStar = 0 →
        boxNorm (tr.y i - xStar) ≤ tr.r i * τ)) ∧
    ((∃! xEndStar : Fin n → ℂ, xEndStar ∈ closedBox tr.yEnd tr.rEnd ∧ F 1 xEndStar = 0) ∧
      (∀ xEndStar : Fin n → ℂ, xEndStar ∈ closedBox tr.yEnd tr.rEnd → F 1 xEndStar = 0 →
        boxNorm (tr.yEnd - xEndStar) ≤ tr.rEnd * ρ)) := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hP : 1 ≤ P := by
      cases P with
      | zero =>
        have ht0 := tr.one_le_t_end
        rw [tr.t_zero] at ht0
        linarith
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hcov : ∃ i < P, s ∈ Set.Icc (tr.t i) (tr.t (i + 1)) := by
      rcases lt_or_eq_of_le hs.2 with hs1 | rfl
      · have hsP : s < tr.t P := lt_of_lt_of_le hs1 tr.one_le_t_end
        have hfind : ∀ k : ℕ, s < tr.t k → ∃ i < k, s ∈ Set.Icc (tr.t i) (tr.t (i + 1)) := by
          intro k
          induction k with
          | zero =>
            intro hlt
            rw [tr.t_zero] at hlt
            linarith [hs.1]
          | succ k ih =>
            intro hlt
            rcases le_or_gt (tr.t k) s with hle | hgt
            · exact ⟨k, Nat.lt_succ_self k, hle, hlt.le⟩
            · obtain ⟨i, hik, hmem⟩ := ih hgt
              exact ⟨i, Nat.lt_succ_of_lt hik, hmem⟩
        exact hfind P hsP
      · have hsub : P - 1 < P := Nat.sub_lt hP zero_lt_one
        refine ⟨P - 1, hsub, (tr.t_lt_one (P - 1) hsub).le, ?_⟩
        rw [Nat.sub_add_cancel hP]
        exact tr.one_le_t_end
    obtain ⟨i, hi, hs_mem⟩ := hcov
    obtain ⟨JBoxT, hApprox⟩ := tr.step_certified i hi s hs_mem
    have hK := thm_krawczyk hApprox hτ1
    exact ⟨i, hi, hs_mem, hK.1, hK.2.1⟩
  · have hKend := thm_krawczyk tr.end_refined.toIsApproxSol (lt_trans tr.ρ_lt_τ hτ1)
    exact ⟨hKend.1, hKend.2.1⟩

end

end Papers.arxiv_2512_01355
