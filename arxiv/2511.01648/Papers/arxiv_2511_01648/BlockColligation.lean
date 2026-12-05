module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Keshari, Shubhankar Mandal,
   Avijit Pal, "Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and
   $G_{E(3;2;1,2)}$", arXiv:2511.01648, https://arxiv.org/abs/2511.01648. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.01648/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import «Papers».arxiv_2511_01648.«AnalyticKernels»

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.LinearCombination

/-!
# Contractive Block Colligations and the Lurking Isometry Contraction

This module provides the functional-analytic foundation for Section 4 of Keshari, Mandal, and Pal,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*
(`arXiv:2511.01648`):

1. **Contractive block colligations**: block operators $P, Q, R, S$ on $\mathbb{C}^3 \oplus H$,
   invertibility of $I_H - \lambda S$ on $\mathbb{D}$, Redheffer contractivity and holomorphy of
   `colligationTransfer V hV : MatricialSchur 3`, and state elimination.
2. **Lurking contraction operator**: continuous linear contraction `lurkingContraction X Y`
   extending an equal-Gramian assignment $X_a \mapsto Y_a$ to $\overline{\mathrm{span}}\{X_a\}$
   and vanishing on $(\mathrm{span}\{X_a\})^\perp$.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2511_01648

/-! ### 1. Contractive Block Colligation Transfer Function -/

section BlockColligation

/-- Hilbert $\ell^2$ direct sum $\mathbb{C}^3 \oplus H$ carrying $3 \times 3$ block colligations. -/
abbrev ColligationSpace (H : Type*) := WithLp 2 (EuclideanSpace ℂ (Fin 3) × H)

/-- Canonical isometric embedding $u \mapsto (u, 0)$ into $\mathbb{C}^3 \oplus H$. -/
def colligationInl (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] ColligationSpace H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (u, 0)
      map_add' := by intro u v; apply WithLp.ofLp_injective 2; simp
      map_smul' := by intro c u; apply WithLp.ofLp_injective 2; simp }
    1
    (by
      intro u; rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖WithLp.toLp 2 (u, (0 : H))‖ ^ 2 ≤ ‖u‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp)

/-- Canonical isometric embedding $x \mapsto (0, x)$ into $\mathbb{C}^3 \oplus H$. -/
def colligationInr (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →L[ℂ] ColligationSpace H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (0, x)
      map_add' := by intro x y; apply WithLp.ofLp_injective 2; simp
      map_smul' := by intro c x; apply WithLp.ofLp_injective 2; simp }
    1
    (by
      intro x; rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖WithLp.toLp 2 ((0 : EuclideanSpace ℂ (Fin 3)), x)‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp)

/-- First-component projection $\mathbb{C}^3 \oplus H \to \mathbb{C}^3$. -/
def colligationFst (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ColligationSpace H →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1
    (by
      intro z; rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.snd‖])

/-- Second-component projection $\mathbb{C}^3 \oplus H \to H$. -/
def colligationSnd (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ColligationSpace H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1
    (by
      intro z; rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.fst‖])

private lemma norm_colligationInl_le (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ‖colligationInl H‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_colligationInr_le (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ‖colligationInr H‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_colligationFst_le (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ‖colligationFst H‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_colligationSnd_le (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ‖colligationSnd H‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Upper-left block $P : \mathbb{C}^3 \to \mathbb{C}^3$ of $V$ on $\mathbb{C}^3 \oplus H$. -/
def colligationBlockP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ColligationSpace H →L[ℂ] ColligationSpace H) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  colligationFst H ∘L V ∘L colligationInl H

theorem colligationBlockP_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ColligationSpace H →L[ℂ] ColligationSpace H) (u : EuclideanSpace ℂ (Fin 3)) :
    colligationBlockP V u = (V (WithLp.toLp 2 (u, 0))).fst := rfl

/-- Upper-right block $Q : H \to \mathbb{C}^3$ of $V$ on $\mathbb{C}^3 \oplus H$. -/
def colligationBlockQ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ColligationSpace H →L[ℂ] ColligationSpace H) :
    H →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  colligationFst H ∘L V ∘L colligationInr H

theorem colligationBlockQ_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ColligationSpace H →L[ℂ] ColligationSpace H) (x : H) :
    colligationBlockQ V x = (V (WithLp.toLp 2 (0, x))).fst := rfl

/-- Lower-left block $R : \mathbb{C}^3 \to H$ of $V$ on $\mathbb{C}^3 \oplus H$. -/
def colligationBlockR {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ColligationSpace H →L[ℂ] ColligationSpace H) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] H :=
  colligationSnd H ∘L V ∘L colligationInl H

theorem colligationBlockR_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ColligationSpace H →L[ℂ] ColligationSpace H) (u : EuclideanSpace ℂ (Fin 3)) :
    colligationBlockR V u = (V (WithLp.toLp 2 (u, 0))).snd := rfl

/-- Lower-right state block $S : H \to H$ of $V$ on $\mathbb{C}^3 \oplus H$. -/
def colligationBlockS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ColligationSpace H →L[ℂ] ColligationSpace H) : H →L[ℂ] H :=
  colligationSnd H ∘L V ∘L colligationInr H

theorem colligationBlockS_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ColligationSpace H →L[ℂ] ColligationSpace H) (x : H) :
    colligationBlockS V x = (V (WithLp.toLp 2 (0, x))).snd := rfl

private lemma colligation_apply_toLp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ColligationSpace H →L[ℂ] ColligationSpace H) (u : EuclideanSpace ℂ (Fin 3)) (x : H) :
    V (WithLp.toLp 2 (u, x)) =
      WithLp.toLp 2 (colligationBlockP V u + colligationBlockQ V x,
        colligationBlockR V u + colligationBlockS V x) := by
  have hsplit : WithLp.toLp 2 (u, x) = colligationInl H u + colligationInr H x := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (add_zero u).symm (zero_add x).symm
  rw [hsplit, map_add]; apply WithLp.ofLp_injective 2; rfl

private lemma opNorm_comp3_le_one {A B C D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
    {f : C →L[ℂ] D} {V : B →L[ℂ] C} {g : A →L[ℂ] B}
    (hf : ‖f‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hg : ‖g‖ ≤ 1) : ‖f ∘L V ∘L g‖ ≤ 1 := by
  calc ‖f ∘L V ∘L g‖ ≤ ‖f‖ * ‖V ∘L g‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖V‖ * ‖g‖) :=
      mul_le_mul hf (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (1 * 1) := by gcongr
    _ = 1 := by norm_num

/-- Every block $P, Q, R, S$ of a contraction $V$ (`‖V‖ ≤ 1`) has operator norm at most $1$. -/
theorem norm_colligationBlocks_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : ColligationSpace H →L[ℂ] ColligationSpace H} (hV : ‖V‖ ≤ 1) :
    ‖colligationBlockP V‖ ≤ 1 ∧ ‖colligationBlockQ V‖ ≤ 1 ∧
      ‖colligationBlockR V‖ ≤ 1 ∧ ‖colligationBlockS V‖ ≤ 1 :=
  ⟨opNorm_comp3_le_one (norm_colligationFst_le H) hV (norm_colligationInl_le H),
    opNorm_comp3_le_one (norm_colligationFst_le H) hV (norm_colligationInr_le H),
    opNorm_comp3_le_one (norm_colligationSnd_le H) hV (norm_colligationInl_le H),
    opNorm_comp3_le_one (norm_colligationSnd_le H) hV (norm_colligationInr_le H)⟩

/-- For `‖V‖ ≤ 1` and $w \in \mathbb{D}$, $I_H - w S$ is invertible in `H →L[ℂ] H`. -/
theorem isUnit_one_sub_smul_colligationBlockS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ColligationSpace H →L[ℂ] ColligationSpace H} (hV : ‖V‖ ≤ 1) {w : ℂ} (hw : w ∈ unitDisc) :
    IsUnit (1 - w • colligationBlockS V) := by
  refine isUnit_one_sub_of_norm_lt_one ?_
  rw [norm_smul]
  calc ‖w‖ * ‖colligationBlockS V‖
      ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (norm_colligationBlocks_le_one hV).2.2.2
        (norm_nonneg w)
    _ = ‖w‖ := mul_one _
    _ < 1 := mem_unitDisc_iff.mp hw

/-- Operator-valued transfer function $\mathcal{G}_V(w) = P + w Q (I_H - w S)^{-1} R$. -/
def colligationTransferOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ColligationSpace H →L[ℂ] ColligationSpace H) (w : ℂ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  colligationBlockP V +
    w • (colligationBlockQ V ∘L Ring.inverse (1 - w • colligationBlockS V) ∘L colligationBlockR V)

theorem colligationTransferOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ColligationSpace H →L[ℂ] ColligationSpace H) (w : ℂ) :
    colligationTransferOp V w =
      colligationBlockP V +
        w • (colligationBlockQ V ∘L Ring.inverse (1 - w • colligationBlockS V) ∘L
          colligationBlockR V) := rfl

/-- Standard-basis $3 \times 3$ matrix of an endomorphism of `EuclideanSpace ℂ (Fin 3)`. -/
def clmToMatrix3 (L : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ (L (WithLp.toLp 2 (Pi.single j 1))).ofLp i

private lemma clmToMatrix3_mulVec (L : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
    (u : Fin 3 → ℂ) :
    clmToMatrix3 L *ᵥ u = (L (WithLp.toLp 2 u)).ofLp := by
  have hu : WithLp.toLp 2 u = ∑ j : Fin 3, u j • WithLp.toLp 2 (Pi.single j (1 : ℂ)) := by
    apply WithLp.ofLp_injective 2; ext k; simp [Finset.sum_apply, Pi.single_apply]
  ext i; rw [hu, map_sum]
  simp only [clmToMatrix3, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma norm_clmToMatrix3 (L : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
    ‖clmToMatrix3 L‖ = ‖L‖ := by
  rw [Matrix.cstar_norm_def]; congr 1; ext u i
  change (clmToMatrix3 L *ᵥ u.ofLp) i = (L u).ofLp i; rw [clmToMatrix3_mulVec]

private lemma norm_colligationTransferOp_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ColligationSpace H →L[ℂ] ColligationSpace H} (hV : ‖V‖ ≤ 1) {w : ℂ} (hw : w ∈ unitDisc) :
    ‖colligationTransferOp V w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  let S := colligationBlockS V
  let x : H := Ring.inverse (1 - w • S) (colligationBlockR V u)
  have hunit := isUnit_one_sub_smul_colligationBlockS hV hw
  have hx_eq : ((1 : H →L[ℂ] H) - w • S) x = colligationBlockR V u := by
    change ((1 - w • S) * Ring.inverse (1 - w • S)) (colligationBlockR V u) = _
    rw [Ring.mul_inverse_cancel _ hunit]; rfl
  have hsnd : colligationBlockR V u + S (w • x) = x := by
    have hsub : x - w • S x = colligationBlockR V u := hx_eq
    rw [map_smul, ← hsub]; abel
  have hfst : colligationBlockP V u + colligationBlockQ V (w • x) =
      colligationTransferOp V w u := by
    change colligationBlockP V u + colligationBlockQ V (w • x) =
      colligationBlockP V u + w • colligationBlockQ V x
    rw [map_smul]
  have hV_app : V (WithLp.toLp 2 (u, w • x)) =
      WithLp.toLp 2 (colligationTransferOp V w u, x) := by
    rw [colligation_apply_toLp, hfst, hsnd]
  have hnorm_le : ‖WithLp.toLp 2 (colligationTransferOp V w u, x)‖ ≤
      ‖WithLp.toLp 2 (u, w • x)‖ := by
    rw [← hV_app]
    exact (ContinuousLinearMap.le_opNorm V _).trans
      (by simpa using mul_le_mul_of_nonneg_right hV (norm_nonneg _))
  have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hsq_le
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, mul_pow] at hsq_le
  have hw_le : ‖w‖ ^ 2 ≤ 1 := by
    have hw_lt : ‖w‖ < 1 := mem_unitDisc_iff.mp hw; nlinarith [norm_nonneg w]
  have hwx : ‖w‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private lemma differentiableOn_colligationTransferOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ColligationSpace H →L[ℂ] ColligationSpace H} (hV : ‖V‖ ≤ 1) :
    DifferentiableOn ℂ (colligationTransferOp V) unitDisc := by
  let E3 := EuclideanSpace ℂ (Fin 3)
  let B : (H →L[ℂ] H) →L[ℂ] (E3 →L[ℂ] E3) :=
    (ContinuousLinearMap.compL ℂ E3 H E3 (colligationBlockQ V)).comp
      ((ContinuousLinearMap.compL ℂ E3 H H).flip (colligationBlockR V))
  intro w hw
  have hunit := isUnit_one_sub_smul_colligationBlockS hV hw
  have hinv : DifferentiableAt ℂ (fun ζ : ℂ ↦ Ring.inverse (1 - ζ • colligationBlockS V)) w :=
    (differentiableAt_inverse hunit).comp w
      ((differentiableAt_const (1 : H →L[ℂ] H)).sub
        (differentiableAt_id.smul_const (colligationBlockS V)))
  exact ((differentiableAt_const _).add
    (differentiableAt_id.smul (B.differentiableAt.comp w hinv))).differentiableWithinAt

/-- Matricial Schur transfer function $\mathcal{G}_V \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$
associated to a contractive block operator $V$ (`‖V‖ ≤ 1`) on $\mathbb{C}^3 \oplus H$, realizing
$w \mapsto P + w Q (I_H - w S)^{-1} R$ in the standard basis of $\mathbb{C}^3$. -/
def colligationTransfer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : ColligationSpace H →L[ℂ] ColligationSpace H) (hV : ‖V‖ ≤ 1) :
    MatricialSchur 3 where
  toFun := fun w ↦ clmToMatrix3 (colligationTransferOp V w)
  differentiableOn' := by
    change DifferentiableOn ℂ
      (fun (w : ℂ) (i j : Fin 3) ↦
        (colligationTransferOp V w (WithLp.toLp 2 (Pi.single j 1))).ofLp i) unitDisc
    rw [differentiableOn_pi]; intro i; rw [differentiableOn_pi]; intro j w hw
    let E3 := EuclideanSpace ℂ (Fin 3)
    let evalIJ : (E3 →L[ℂ] E3) →L[ℂ] ℂ :=
      (EuclideanSpace.proj i).comp
        (ContinuousLinearMap.apply ℂ E3 (WithLp.toLp 2 (Pi.single j 1)))
    exact evalIJ.differentiableAt.differentiableWithinAt.comp w
      (differentiableOn_colligationTransferOp hV w hw) (mapsTo_univ _ _)
  norm_le_one' := by
    intro w hw; rw [norm_clmToMatrix3]; exact norm_colligationTransferOp_le_one hV hw

theorem colligationTransfer_mulVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : ColligationSpace H →L[ℂ] ColligationSpace H) (hV : ‖V‖ ≤ 1)
    (w : ℂ) (u : Fin 3 → ℂ) :
    colligationTransfer V hV w *ᵥ u = (colligationTransferOp V w (WithLp.toLp 2 u)).ofLp :=
  clmToMatrix3_mulVec (colligationTransferOp V w) u

/-- State-elimination formula: if $w \in \mathbb{D}$ and $V(u, w v) = (y, v)$, then
`colligationTransfer V hV w *ᵥ u = y`. -/
theorem colligationTransfer_mulVec_of_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ColligationSpace H →L[ℂ] ColligationSpace H} (hV : ‖V‖ ≤ 1)
    {w : ℂ} (hw : w ∈ unitDisc) {u y : Fin 3 → ℂ} {v : H}
    (heq : V (WithLp.toLp 2 (WithLp.toLp 2 u, w • v)) =
      WithLp.toLp 2 (WithLp.toLp 2 y, v)) :
    colligationTransfer V hV w *ᵥ u = y := by
  rw [colligation_apply_toLp] at heq
  have hfst : colligationBlockP V (WithLp.toLp 2 u) + colligationBlockQ V (w • v) =
      WithLp.toLp 2 y := congrArg WithLp.fst heq
  have hsnd : colligationBlockR V (WithLp.toLp 2 u) + colligationBlockS V (w • v) = v :=
    congrArg WithLp.snd heq
  have hsub : ((1 : H →L[ℂ] H) - w • colligationBlockS V) v =
      colligationBlockR V (WithLp.toLp 2 u) := by
    calc ((1 : H →L[ℂ] H) - w • colligationBlockS V) v
        = v - colligationBlockS V (w • v) := by rw [map_smul]; rfl
      _ = (colligationBlockR V (WithLp.toLp 2 u) + colligationBlockS V (w • v)) -
            colligationBlockS V (w • v) := by rw [hsnd]
      _ = colligationBlockR V (WithLp.toLp 2 u) := add_sub_cancel_right _ _
  have hunit := isUnit_one_sub_smul_colligationBlockS hV hw
  have hv_eq : v = Ring.inverse ((1 : H →L[ℂ] H) - w • colligationBlockS V)
      (colligationBlockR V (WithLp.toLp 2 u)) := by
    have h1 := congrArg
      (fun z ↦ Ring.inverse ((1 : H →L[ℂ] H) - w • colligationBlockS V) z) hsub
    have h2 : Ring.inverse ((1 : H →L[ℂ] H) - w • colligationBlockS V)
        (((1 : H →L[ℂ] H) - w • colligationBlockS V) v) = v := by
      change (Ring.inverse ((1 : H →L[ℂ] H) - w • colligationBlockS V) *
        ((1 : H →L[ℂ] H) - w • colligationBlockS V)) v = v
      rw [Ring.inverse_mul_cancel _ hunit]; rfl
    exact h2 ▸ h1
  rw [colligationTransfer_mulVec]
  have hop : colligationTransferOp V w (WithLp.toLp 2 u) = WithLp.toLp 2 y := by
    change colligationBlockP V (WithLp.toLp 2 u) +
      w • colligationBlockQ V (Ring.inverse ((1 : H →L[ℂ] H) - w • colligationBlockS V)
        (colligationBlockR V (WithLp.toLp 2 u))) = WithLp.toLp 2 y
    rw [← hv_eq, ← map_smul, hfst]
  rw [hop]

end BlockColligation

/-! ### 2. Lurking Isometry Contraction and Matrix Contraction Criterion -/

section LurkingContraction

/-- Closed linear span $\overline{\mathrm{span}}\{X_a\}$ of a vector family $X : \iota \to E$. -/
abbrev lurkingSubspace {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : ι → E) : Submodule ℂ E :=
  (Submodule.span ℂ (Set.range X)).topologicalClosure

/-- Linear combination map from finitely supported coefficients into `lurkingSubspace X`. -/
def lurkingEmbedLin {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : ι → E) : (ι →₀ ℂ) →ₗ[ℂ] lurkingSubspace X where
  toFun := fun c ↦
    ⟨Finsupp.linearCombination ℂ X c,
      Submodule.le_topologicalClosure _
        (Finsupp.range_linearCombination ℂ (v := X) ▸ LinearMap.mem_range_self _ c)⟩
  map_add' := fun c₁ c₂ ↦ Subtype.ext (map_add _ c₁ c₂)
  map_smul' := fun r c ↦ Subtype.ext (map_smul _ r c)

private lemma denseRange_lurkingEmbedLin {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (X : ι → E) : DenseRange (lurkingEmbedLin X) := by
  intro ⟨z, hz⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  change z ∈ closure (Submodule.span ℂ (Set.range X) : Set E) at hz
  rw [← Finsupp.range_linearCombination ℂ (v := X), Metric.mem_closure_iff] at hz
  obtain ⟨_, ⟨c, rfl⟩, hdist⟩ := hz ε hε
  exact ⟨lurkingEmbedLin X c, ⟨c, rfl⟩, hdist⟩

/-- Canonical Hilbert-space lurking contraction extending $X_a \mapsto Y_a$ to
$\overline{\mathrm{span}}\{X_a\}$ and vanishing on $(\mathrm{span}\{X_a\})^\perp$. -/
def lurkingContraction {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (X Y : ι → E) : E →L[ℂ] E :=
  ((Finsupp.linearCombination ℂ Y).extendOfNorm (lurkingEmbedLin X)) ∘L
    (lurkingSubspace X).orthogonalProjectionOnto

theorem norm_lurkingContraction_le {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {X Y : ι → E}
    (hgram : ∀ a b : ι, ⟪X a, X b⟫_ℂ = ⟪Y a, Y b⟫_ℂ) :
    ‖lurkingContraction X Y‖ ≤ 1 := by
  have hnorm : ∀ c : ι →₀ ℂ,
      ‖Finsupp.linearCombination ℂ Y c‖ ≤ 1 * ‖lurkingEmbedLin X c‖ := fun c ↦ by
    rw [one_mul]
    exact (Finsupp.norm_linearCombination_eq_of_inner_eq c fun a b ↦ (hgram a b).symm).le
  have hV₀ : ‖(Finsupp.linearCombination ℂ Y).extendOfNorm (lurkingEmbedLin X)‖ ≤ 1 :=
    LinearMap.opNorm_extendOfNorm_le (denseRange_lurkingEmbedLin X) zero_le_one hnorm
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul]
  calc ‖lurkingContraction X Y z‖
      ≤ ‖(Finsupp.linearCombination ℂ Y).extendOfNorm (lurkingEmbedLin X)‖ *
          ‖(lurkingSubspace X).orthogonalProjectionOnto z‖ :=
        ContinuousLinearMap.le_opNorm
          ((Finsupp.linearCombination ℂ Y).extendOfNorm (lurkingEmbedLin X))
          ((lurkingSubspace X).orthogonalProjectionOnto z)
    _ ≤ 1 * ‖(lurkingSubspace X).starProjection z‖ := by
      rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
      exact mul_le_mul_of_nonneg_right hV₀ (norm_nonneg _)
    _ = ‖(lurkingSubspace X).starProjection z‖ := one_mul _
    _ ≤ ‖z‖ := Submodule.norm_starProjection_apply_le _ z

theorem lurkingContraction_apply {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {X Y : ι → E}
    (hgram : ∀ a b : ι, ⟪X a, X b⟫_ℂ = ⟪Y a, Y b⟫_ℂ) (a : ι) :
    lurkingContraction X Y (X a) = Y a := by
  have hmem : X a ∈ lurkingSubspace X :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, rfl⟩)
  have hproj : (lurkingSubspace X).orthogonalProjectionOnto (X a) =
      lurkingEmbedLin X (Finsupp.single a 1) := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr hmem]
    change X a = Finsupp.linearCombination ℂ X (Finsupp.single a 1); simp
  have hbound : ∃ C : ℝ, ∀ c : ι →₀ ℂ,
      ‖Finsupp.linearCombination ℂ Y c‖ ≤ C * ‖lurkingEmbedLin X c‖ :=
    ⟨1, fun c ↦ by
      rw [one_mul]
      exact (Finsupp.norm_linearCombination_eq_of_inner_eq c fun i j ↦ (hgram i j).symm).le⟩
  change ((Finsupp.linearCombination ℂ Y).extendOfNorm (lurkingEmbedLin X))
    ((lurkingSubspace X).orthogonalProjectionOnto (X a)) = Y a
  rw [hproj, LinearMap.extendOfNorm_eq (denseRange_lurkingEmbedLin X) hbound]; simp

theorem lurkingContraction_eq_zero_of_mem_orthogonal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (X Y : ι → E) {z : E}
    (hz : z ∈ (Submodule.span ℂ (Set.range X))ᗮ) :
    lurkingContraction X Y z = 0 := by
  have hz' : z ∈ (lurkingSubspace X)ᗮ := by
    rw [Submodule.mem_orthogonal'] at hz ⊢
    exact fun u hu ↦ closure_minimal (fun x hx ↦ hz x hx)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hu
  have hbot : (lurkingSubspace X).starProjection z ∈
      lurkingSubspace X ⊓ (lurkingSubspace X)ᗮ :=
    ⟨(lurkingSubspace X).starProjection_apply_mem z, by
      simpa using (lurkingSubspace X)ᗮ.sub_mem hz'
        ((lurkingSubspace X).sub_starProjection_mem_orthogonal z)⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
  have hproj : (lurkingSubspace X).orthogonalProjectionOnto z = 0 := by
    apply Subtype.ext; rw [Submodule.coe_orthogonalProjectionOnto_apply, hbot, Submodule.coe_zero]
  change ((Finsupp.linearCombination ℂ Y).extendOfNorm (lurkingEmbedLin X))
    ((lurkingSubspace X).orthogonalProjectionOnto z) = 0
  rw [hproj, map_zero]

/-- Transpose of an analytic positive semidefinite kernel on $\mathbb{D}^d$ is positive
semidefinite (for matching the Kolmogorov inner-product convention). -/
theorem posSemidef_transpose_analyticKernel {d : ℕ} {K : KernelFn d}
    (hK : IsAnalyticKernel d K) :
    Matrix.PosSemidef (fun a b : unitPolydisc d ↦ K b.1 a.1) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext a b; change star (K a.1 b.1) = K b.1 a.1
    simpa only [RCLike.star_def] using hK.conj_symm b.2 a.2
  · let y : unitPolydisc d →₀ ℂ :=
      { support := x.support, toFun := fun a ↦ star (x a), mem_support_toFun := fun a ↦ by simp }
    have hsum : (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * K b.1 a.1 * xb) =
        (y.sum fun b yb ↦ y.sum fun a ya ↦ star yb * K b.1 a.1 * ya) := by
      simp only [Finsupp.sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      change star (x a) * K b.1 a.1 * x b = star (star (x b)) * K b.1 a.1 * star (x a)
      rw [star_star]; ring
    rw [hsum]; exact hK.posSemidef.2 y

/-- Contractive $\ell^2$-operator-norm criterion on $3 \times 3$ complex matrices. -/
theorem matrix3_norm_le_one_of_sum_sq_le (M : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ v : Fin 3 → ℂ,
      ‖(M *ᵥ v) 0‖ ^ 2 + ‖(M *ᵥ v) 1‖ ^ 2 + ‖(M *ᵥ v) 2‖ ^ 2 ≤
        ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) :
    ‖M‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simpa only [Matrix.ofLp_toEuclideanCLM, ← add_assoc] using h v.ofLp

end LurkingContraction

end Papers.arxiv_2511_01648
