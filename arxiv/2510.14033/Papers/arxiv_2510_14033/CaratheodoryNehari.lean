module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Minimax Estimation Problem for Periodically Correlated Stochastic Processes",
   arXiv:2510.14033, https://arxiv.org/abs/2510.14033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14033.FiniteSpectralOperator
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Vector-Valued Carathéodory–Fejér / Nehari Approximation on the Unit Circle

This module establishes the vector-valued finite-degree Carathéodory–Fejér / Nehari approximation
result used in the proof of Theorem 3.1 (lines 218–226 and 258–263 of Dubovets'ka and
Moklyachuk, `arXiv:2510.14033`): for any finite sequence of vectors
$\vec{a}_0, \dots, \vec{a}_N \in \ell_2(\mathbb{N})$ and every $\varepsilon > 0$, there exists a
finite causal negative-frequency trigonometric polynomial
$$C(e^{i\lambda}) = \sum_{m=1}^{M} \vec{c}_m e^{-i m \lambda}$$
such that
$$\sup_{\lambda \in \mathbb{R}} \|A_N(e^{i\lambda}) - C(e^{i\lambda})\|_{\ell_2}^2
  \le \|Q_N\| + \varepsilon = \nu_N^2 + \varepsilon,$$
and conversely $\sup_{\lambda \in \mathbb{R}} \|A_N(e^{i\lambda}) - C(e^{i\lambda})\|_{\ell_2}^2
\ge \|Q_N\|$ for every causal trigonometric polynomial $C$.

The upper bound is proved via iterated Parrott $2 \times 2$ block-matrix dilation of finite
Hankel operators `hankelOp M b` followed by Fejér Cesàro averaging on the unit circle; the
converse lower bound is proved via finite discrete Fourier orthogonality on roots of unity.

## Main declarations

- `Papers.arxiv_2510_14033.circlePhase`: unimodular exponential $e^{i \theta}$.
- `Papers.arxiv_2510_14033.finTrigPoly`, `Papers.arxiv_2510_14033.negTrigPoly`:
  the target polynomial $A_N(e^{i\theta}) = \sum_{j=0}^N \vec{a}_j e^{i j \theta}$ and causal
  polynomial $C(e^{i\theta}) = \sum_{m=1}^M \vec{c}_m e^{-i m \theta}$.
- `Papers.arxiv_2510_14033.hankelOp`: finite Hankel operator parameterized by
  `b : Fin (M + 1) → SeqL2`.
- `Papers.arxiv_2510_14033.exists_parrott_cons`: one-step contractive Hankel extension via
  Parrott's $2 \times 2$ block lemma.
- `Papers.arxiv_2510_14033.exists_iterated_hankel_extension`: multi-step contractive Hankel
  extension.

## Source correspondence

Corresponds to `New-ArXiv-MinimaxEstimation.tex`
(`arXiv:2510.14033`), Section 3, Theorem 3.1 upper bound (lines 209 and 218–226, equation `(8)`).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
open ContinuousLinearMap Filter Topology

namespace Papers.arxiv_2510_14033

/-- Unimodular complex exponential $e^{i\theta}$ on the unit circle. -/
noncomputable def circlePhase (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

lemma circlePhase_def (θ : ℝ) : circlePhase θ = Complex.exp (Complex.I * (θ : ℂ)) := rfl

@[simp]
lemma norm_circlePhase (θ : ℝ) : ‖circlePhase θ‖ = 1 := by
  rw [circlePhase, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

lemma circlePhase_zero : circlePhase 0 = 1 := by
  simp [circlePhase]

lemma circlePhase_add (θ₁ θ₂ : ℝ) :
    circlePhase (θ₁ + θ₂) = circlePhase θ₁ * circlePhase θ₂ := by
  simp [circlePhase, mul_add, Complex.exp_add]

lemma star_circlePhase (θ : ℝ) : star (circlePhase θ) = circlePhase (-θ) := by
  rw [circlePhase, circlePhase, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp [mul_comm]

lemma circlePhase_mul_neg (θ : ℝ) : circlePhase θ * circlePhase (-θ) = 1 := by
  rw [← circlePhase_add, add_neg_cancel, circlePhase_zero]

lemma circlePhase_nat_sub {r q : ℕ} (hqr : q ≤ r) (θ : ℝ) :
    circlePhase (((r - q : ℕ) : ℝ) * θ) =
      circlePhase ((r : ℝ) * θ) * circlePhase (-(q : ℝ) * θ) := by
  rw [← circlePhase_add, Nat.cast_sub hqr]
  congr 1
  ring

/-- Target trigonometric polynomial $A_N(e^{i\theta}) = \sum_{j=0}^N \vec{a}_j e^{i j \theta}$
(line 209). -/
noncomputable def finTrigPoly (N : ℕ) (a : ℕ → SeqL2) (θ : ℝ) : SeqL2 :=
  ∑ j : Fin (N + 1), circlePhase ((j.1 : ℝ) * θ) • a j.1

lemma finTrigPoly_def (N : ℕ) (a : ℕ → SeqL2) (θ : ℝ) :
    finTrigPoly N a θ = ∑ j : Fin (N + 1), circlePhase ((j.1 : ℝ) * θ) • a j.1 := rfl

/-- Causal negative-frequency trigonometric polynomial
$C(e^{i\theta}) = \sum_{m=1}^M \vec{c}_m e^{-i m \theta}$ (line 209). -/
noncomputable def negTrigPoly (M : ℕ) (c : Fin M → SeqL2) (θ : ℝ) : SeqL2 :=
  ∑ m : Fin M, circlePhase (-((m.1 + 1 : ℕ) : ℝ) * θ) • c m

lemma negTrigPoly_def (M : ℕ) (c : Fin M → SeqL2) (θ : ℝ) :
    negTrigPoly M c θ = ∑ m : Fin M, circlePhase (-((m.1 + 1 : ℕ) : ℝ) * θ) • c m := rfl

section ParrottExtension

/-- Underlying linear map for the finite Hankel operator parameterized by
`b : Fin (M + 1) → SeqL2`. -/
noncomputable def hankelLinear (M : ℕ) (b : Fin (M + 1) → SeqL2) :
    FinScalar M →ₗ[ℂ] FinSpace M where
  toFun x := WithLp.toLp 2 fun p : Fin (M + 1) ↦
    ∑ q : Fin (M + 1), if h : p.1 + q.1 ≤ M then
      x.ofLp q • b ⟨p.1 + q.1, Nat.lt_succ_of_le h⟩ else 0
  map_add' x y := by
    apply PiLp.ext
    intro p
    simp only [WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp [add_smul]
  map_smul' c x := by
    apply PiLp.ext
    intro p
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
      RingHom.id_apply, Finset.smul_sum, smul_dite, smul_zero]

/-- Finite Hankel operator $H(b) : \mathrm{FinScalar}\,M \toL[\mathbb{C}] \mathrm{FinSpace}\,M$
sending $x$ to $(p \mapsto \sum_{q : p + q \le M} x_q b_{p + q})$. -/
noncomputable def hankelOp (M : ℕ) (b : Fin (M + 1) → SeqL2) :
    FinScalar M →L[ℂ] FinSpace M :=
  (hankelLinear M b).mkContinuous
    (Real.sqrt (∑ p : Fin (M + 1), ∑ q : Fin (M + 1),
      if h : p.1 + q.1 ≤ M then ‖b ⟨p.1 + q.1, Nat.lt_succ_of_le h⟩‖ ^ 2 else 0))
    fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> positivity),
        PiLp.norm_sq_eq_of_L2]
      simp only [hankelLinear, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      calc
        ∑ p : Fin (M + 1),
            ‖∑ q : Fin (M + 1), if h : p.1 + q.1 ≤ M then
              x.ofLp q • b ⟨p.1 + q.1, Nat.lt_succ_of_le h⟩ else 0‖ ^ 2
          ≤ ∑ p : Fin (M + 1),
              (∑ q : Fin (M + 1),
                ‖if h : p.1 + q.1 ≤ M then
                  x.ofLp q • b ⟨p.1 + q.1, Nat.lt_succ_of_le h⟩ else 0‖) ^ 2 := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _),
                abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
              exact norm_sum_le _ _)
        _ ≤ ∑ p : Fin (M + 1),
              (∑ q : Fin (M + 1),
                if h : p.1 + q.1 ≤ M then ‖b ⟨p.1 + q.1, Nat.lt_succ_of_le h⟩‖ ^ 2 else 0) *
                (∑ q : Fin (M + 1), ‖x.ofLp q‖ ^ 2) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (M + 1)))
              (fun q ↦ if h : p.1 + q.1 ≤ M then ‖b ⟨p.1 + q.1, Nat.lt_succ_of_le h⟩‖ else 0)
              (fun q ↦ ‖x.ofLp q‖)
            refine le_trans ?_ (le_trans hcs ?_)
            · refine sq_le_sq.mpr ?_
              have hnonneg : 0 ≤ ∑ q : Fin (M + 1),
                  (if h : p.1 + q.1 ≤ M then ‖b ⟨p.1 + q.1, Nat.lt_succ_of_le h⟩‖ else 0) *
                    ‖x.ofLp q‖ :=
                Finset.sum_nonneg fun _ _ ↦
                  mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _)
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
                abs_of_nonneg hnonneg]
              refine Finset.sum_le_sum fun q _ ↦ ?_
              split_ifs <;> simp [norm_smul, mul_comm]
            · refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun q _ ↦ ?_)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              split_ifs <;> simp
        _ = (∑ p : Fin (M + 1), ∑ q : Fin (M + 1),
              if h : p.1 + q.1 ≤ M then ‖b ⟨p.1 + q.1, Nat.lt_succ_of_le h⟩‖ ^ 2 else 0) *
              ‖x‖ ^ 2 := by
            rw [← Finset.sum_mul, PiLp.norm_sq_eq_of_L2]

lemma hankelOp_apply (M : ℕ) (b : Fin (M + 1) → SeqL2) (x : FinScalar M) (p : Fin (M + 1)) :
    (hankelOp M b x).ofLp p =
      ∑ q : Fin (M + 1), if h : p.1 + q.1 ≤ M then
        x.ofLp q • b ⟨p.1 + q.1, Nat.lt_succ_of_le h⟩ else 0 :=
  rfl

lemma hankelOp_eq_finShiftOp (N : ℕ) (a : ℕ → SeqL2) :
    hankelOp N (fun j : Fin (N + 1) ↦ a j.1) = finShiftOp N a := by
  ext x p : 2
  simp only [hankelOp_apply, finShiftOp_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> rfl

private lemma hankelOp_smul (M : ℕ) (c : ℂ) (b : Fin (M + 1) → SeqL2) :
    hankelOp M (fun i ↦ c • b i) = c • hankelOp M b := by
  ext x p : 2
  simp only [hankelOp_apply, smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    Finset.smul_sum, smul_dite, smul_zero]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs
  · rw [smul_comm]
  · rfl

/-- Parrott's $2 \times 2$ block contraction lemma for a finite-dimensional domain $E$:
if $\left\|\begin{pmatrix} U \\ D \end{pmatrix}\right\| \le r < 1$ and
$\left\|\begin{pmatrix} V & D \end{pmatrix}\right\| \le r < 1$, then $X = -U (I - D^* D)^{-1} D^* V$
makes $\left\|\begin{pmatrix} X & U \\ V & D \end{pmatrix}\right\| \le 1$. -/
private lemma exists_parrott_block
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (U : E →L[ℂ] G) (V : ℂ →L[ℂ] F) (D : E →L[ℂ] F)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcol : ∀ y : E, ‖U y‖ ^ 2 + ‖D y‖ ^ 2 ≤ r ^ 2 * ‖y‖ ^ 2)
    (hrow : ∀ (α : ℂ) (y : E), ‖V α + D y‖ ^ 2 ≤ r ^ 2 * (‖α‖ ^ 2 + ‖y‖ ^ 2)) :
    ∃ X : ℂ →L[ℂ] G, ∀ (α : ℂ) (y : E),
      ‖X α + U y‖ ^ 2 + ‖V α + D y‖ ^ 2 ≤ ‖α‖ ^ 2 + ‖y‖ ^ 2 := by
  let A : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - D.adjoint.comp D
  have hA_quad (y : E) : (⟪A y, y⟫_ℂ).re = ‖y‖ ^ 2 - ‖D y‖ ^ 2 := by
    simp only [A, sub_apply, id_apply, comp_apply, inner_sub_left, D.adjoint_inner_left,
      Complex.sub_re, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hA_inj : Function.Injective A.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h0 : (⟪A y, y⟫_ℂ).re = 0 := by
      change (⟪A.toLinearMap y, y⟫_ℂ).re = 0
      rw [hy, inner_zero_left, Complex.zero_re]
    rw [hA_quad] at h0
    have hcol_y := hcol y
    have hU0 : 0 ≤ ‖U y‖ ^ 2 := sq_nonneg _
    have hy0 : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
  have hA_bij : Function.Bijective A.toLinearMap :=
    ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩
  let S_equiv : E ≃ₗ[ℂ] E := LinearEquiv.ofBijective A.toLinearMap hA_bij
  let S : E →L[ℂ] E := S_equiv.symm.toLinearMap.toContinuousLinearMap
  have hAS (y : E) : A (S y) = y := S_equiv.apply_symm_apply y
  have hDDS (y : E) : D.adjoint (D (S y)) = S y - y := by
    have h := hAS y
    simp only [A, sub_apply, id_apply, comp_apply] at h
    have h' : S y = y + D.adjoint (D (S y)) := sub_eq_iff_eq_add.mp h
    exact (sub_eq_iff_eq_add'.mpr h').symm
  let X : ℂ →L[ℂ] G := -(U.comp (S.comp (D.adjoint.comp V)))
  refine ⟨X, fun α y ↦ ?_⟩
  let s : E := S (D.adjoint (V α))
  let w : E := y - s
  have hy_eq : y = w + s := (sub_add_cancel y s).symm
  have hXU : X α + U y = U w := by
    have hXα : X α = -(U s) := rfl
    rw [hXα, hy_eq, map_add]
    abel
  let z : F := V α + D s
  have hVD : V α + D y = z + D w := by
    rw [hy_eq, map_add]
    dsimp only [z]
    abel
  have hz_Dw : ⟪z, D w⟫_ℂ = ⟪s, w⟫_ℂ := by
    rw [← D.adjoint_inner_left]
    congr 1
    dsimp only [z]
    rw [map_add, hDDS (D.adjoint (V α))]
    abel
  have hU_D_w : ‖U w‖ ^ 2 + ‖D w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 := hcol w
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖w‖]
  have hz_bound : ‖z‖ ^ 2 - ‖s‖ ^ 2 ≤ ‖α‖ ^ 2 := by
    have hrow_s := hrow α s
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have h1 : ‖z‖ ^ 2 ≤ r ^ 2 * (‖α‖ ^ 2 + ‖s‖ ^ 2) := hrow_s
    nlinarith [sq_nonneg ‖α‖, sq_nonneg ‖s‖]
  have hnorm_zDw : ‖z + D w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (⟪s, w⟫_ℂ).re + ‖D w‖ ^ 2 := by
    have hre := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (z + D w))
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre, inner_add_left z (D w) (z + D w), inner_add_right z z (D w),
      inner_add_right (D w) z (D w), ← inner_conj_symm (D w) z,
      Complex.add_re, Complex.add_re, Complex.add_re, Complex.conj_re, hz_Dw,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  have hnorm_ws : ‖w + s‖ ^ 2 = ‖w‖ ^ 2 + 2 * (⟪s, w⟫_ℂ).re + ‖s‖ ^ 2 := by
    have hre := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (w + s))
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre, inner_add_left w s (w + s), inner_add_right w w s,
      inner_add_right s w s, ← inner_conj_symm s w,
      Complex.add_re, Complex.add_re, Complex.add_re, Complex.conj_re,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  rw [hXU, hVD, hnorm_zDw, hy_eq, hnorm_ws]
  linarith

/-- One-step contractive Hankel extension: given `b : Fin (M + 1) → SeqL2` with
`‖hankelOp M b‖ ≤ r < 1`, there exists `c : SeqL2` such that
`‖hankelOp (M + 1) (Fin.cons c b)‖ ≤ 1`. -/
lemma exists_parrott_cons (M : ℕ) (b : Fin (M + 1) → SeqL2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hb : ‖hankelOp M b‖ ≤ r) :
    ∃ c : SeqL2, ‖hankelOp (M + 1) (Fin.cons c b)‖ ≤ 1 := by
  let U_lin : FinScalar M →ₗ[ℂ] SeqL2 :=
    { toFun := fun y ↦ ∑ q : Fin (M + 1), y.ofLp q • b q
      map_add' := fun x y ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum] }
  let U : FinScalar M →L[ℂ] SeqL2 :=
    U_lin.mkContinuous (Real.sqrt (∑ q : Fin (M + 1), ‖b q‖ ^ 2)) fun y ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), PiLp.norm_sq_eq_of_L2]
      calc
        ‖∑ q : Fin (M + 1), y.ofLp q • b q‖ ^ 2
          ≤ (∑ q : Fin (M + 1), ‖y.ofLp q • b q‖) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _),
                abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
              exact norm_sum_le _ _)
        _ ≤ (∑ q : Fin (M + 1), ‖b q‖ ^ 2) * ‖y‖ ^ 2 := by
            have hy_sq : ‖y‖ ^ 2 = ∑ q : Fin (M + 1), ‖y.ofLp q‖ ^ 2 :=
              PiLp.norm_sq_eq_of_L2 _ y
            rw [hy_sq]
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (M + 1)))
              (fun q ↦ ‖b q‖) (fun q ↦ ‖y.ofLp q‖)
            refine le_trans ?_ hcs
            refine sq_le_sq.mpr ?_
            have hnonneg : 0 ≤ ∑ q : Fin (M + 1), ‖b q‖ * ‖y.ofLp q‖ :=
              Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
            rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
              abs_of_nonneg hnonneg]
            refine Finset.sum_le_sum fun q _ ↦ ?_
            rw [norm_smul, mul_comm]
        _ = (∑ q : Fin (M + 1), ‖b q‖ ^ 2) * ∑ q : Fin (M + 1), ‖y.ofLp q‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2 _ y]
  let V_lin : ℂ →ₗ[ℂ] FinSpace M :=
    { toFun := fun α ↦ WithLp.toLp 2 fun p : Fin (M + 1) ↦ α • b p
      map_add' := fun α β ↦ by apply PiLp.ext; intro p; simp [add_smul]
      map_smul' := fun c α ↦ by apply PiLp.ext; intro p; simp [mul_smul] }
  let V : ℂ →L[ℂ] FinSpace M :=
    V_lin.mkContinuous (Real.sqrt (∑ p : Fin (M + 1), ‖b p‖ ^ 2)) fun α ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), PiLp.norm_sq_eq_of_L2]
      simp only [V_lin, LinearMap.coe_mk, AddHom.coe_mk, norm_smul, mul_pow]
      rw [← Finset.mul_sum, mul_comm]
  let shift_lin : FinScalar M →ₗ[ℂ] FinScalar M :=
    { toFun := fun y ↦ WithLp.toLp 2 (Fin.cons 0 (fun q : Fin M ↦ y.ofLp q.castSucc))
      map_add' := fun x y ↦ by
        apply PiLp.ext; intro q
        cases q using Fin.cases <;> simp
      map_smul' := fun c x ↦ by
        apply PiLp.ext; intro q
        cases q using Fin.cases <;> simp }
  let shiftR : FinScalar M →L[ℂ] FinScalar M :=
    shift_lin.mkContinuous 1 fun y ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [shift_lin, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      have hlast : 0 ≤ ‖y.ofLp (Fin.last M)‖ ^ 2 := sq_nonneg _
      linarith
  let D : FinScalar M →L[ℂ] FinSpace M := (hankelOp M b).comp shiftR
  have hcol (y : FinScalar M) : ‖U y‖ ^ 2 + ‖D y‖ ^ 2 ≤ r ^ 2 * ‖y‖ ^ 2 := by
    have hUD : ‖U y‖ ^ 2 + ‖D y‖ ^ 2 = ‖hankelOp M b y‖ ^ 2 := by
      have hHy : ‖hankelOp M b y‖ ^ 2 = ∑ p : Fin (M + 1), ‖(hankelOp M b y).ofLp p‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 _ (hankelOp M b y)
      rw [hHy, Fin.sum_univ_succ]
      congr 1
      · congr 2
        simp only [U, U_lin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          hankelOp_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hq : (0 : Fin (M + 1)).1 + q.1 ≤ M := by
          simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add]
          exact Nat.le_of_lt_succ q.2
        rw [dite_eq_left hq]
        congr 2
        ext
        simp
      · have hD_norm : ‖D y‖ ^ 2 = ∑ p : Fin (M + 1), ‖(D y).ofLp p‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 _ (D y)
        have hD_last : (D y).ofLp (Fin.last M) = 0 := by
          simp only [D, comp_apply, hankelOp_apply, shiftR, shift_lin,
            LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, zero_smul, dite_eq_ite, ite_self, zero_add, Fin.cons_succ]
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          have hnot : ¬ (Fin.last M).1 + q.succ.1 ≤ M := by
            simp only [Fin.val_last, Fin.val_succ]; omega
          exact dite_eq_right hnot
        rw [hD_norm, Fin.sum_univ_castSucc, hD_last, norm_zero, zero_pow two_ne_zero, add_zero]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 2
        simp only [D, comp_apply, hankelOp_apply, shiftR, shift_lin,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.cons_zero, zero_smul, dite_eq_ite, ite_self, zero_add, Fin.cons_succ]
        have hlast : (if h : p.succ.1 + (Fin.last M).1 ≤ M then
            y.ofLp (Fin.last M) •
              b ⟨p.succ.1 + (Fin.last M).1, Nat.lt_succ_of_le h⟩ else 0) = 0 := by
          have hnot : ¬ p.succ.1 + (Fin.last M).1 ≤ M := by
            simp only [Fin.val_succ, Fin.val_last]; omega
          exact dite_eq_right hnot
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases h : p.castSucc.1 + q.succ.1 ≤ M
        · have h' : p.succ.1 + q.castSucc.1 ≤ M := by
            simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
          rw [dite_eq_left h, dite_eq_left h']
          congr 2
          ext
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        · have h' : ¬ p.succ.1 + q.castSucc.1 ≤ M := by
            simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
          rw [dite_eq_right h, dite_eq_right h']
    rw [hUD]
    calc
      ‖hankelOp M b y‖ ^ 2 ≤ (‖hankelOp M b‖ * ‖y‖) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact le_opNorm _ _)
      _ = ‖hankelOp M b‖ ^ 2 * ‖y‖ ^ 2 := by ring
      _ ≤ r ^ 2 * ‖y‖ ^ 2 := by gcongr
  have hrow (α : ℂ) (y : FinScalar M) : ‖V α + D y‖ ^ 2 ≤ r ^ 2 * (‖α‖ ^ 2 + ‖y‖ ^ 2) := by
    let z : FinScalar M := WithLp.toLp 2 (Fin.cons α (fun q : Fin M ↦ y.ofLp q.castSucc))
    have hVD_eq : V α + D y = hankelOp M b z := by
      have hz_split : z =
          (WithLp.toLp 2 (Fin.cons α (fun _ : Fin M ↦ (0 : ℂ)))) + shiftR y := by
        apply PiLp.ext; intro q
        cases q using Fin.cases with
        | zero =>
            simp [z, shiftR, shift_lin]
        | succ r =>
            simp [z, shiftR, shift_lin]
      have hV_eq : V α = hankelOp M b (WithLp.toLp 2 (Fin.cons α (fun _ : Fin M ↦ (0 : ℂ)))) := by
        apply PiLp.ext; intro p
        simp only [V, V_lin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          hankelOp_apply]
        rw [Fin.sum_univ_succ]
        have hp0 : p.1 + (0 : Fin (M + 1)).1 ≤ M := by simp; omega
        rw [dite_eq_left hp0]
        simp only [Fin.cons_zero, Fin.cons_succ, zero_smul, dite_eq_ite, ite_self,
          Finset.sum_const_zero, add_zero]
        congr 2
      rw [hz_split, map_add, ← hV_eq]
      rfl
    have hz_norm : ‖z‖ ^ 2 ≤ ‖α‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [z, Fin.cons_zero, Fin.cons_succ]
      have hlast : 0 ≤ ‖y.ofLp (Fin.last M)‖ ^ 2 := sq_nonneg _
      linarith
    rw [hVD_eq]
    calc
      ‖hankelOp M b z‖ ^ 2 ≤ (‖hankelOp M b‖ * ‖z‖) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact le_opNorm _ _)
      _ = ‖hankelOp M b‖ ^ 2 * ‖z‖ ^ 2 := by ring
      _ ≤ r ^ 2 * ‖z‖ ^ 2 := by gcongr
      _ ≤ r ^ 2 * (‖α‖ ^ 2 + ‖y‖ ^ 2) := by gcongr
  obtain ⟨X, hX⟩ := exists_parrott_block U V D hr0 hr1 hcol hrow
  refine ⟨X 1, opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  let α : ℂ := x.ofLp 0
  let y : FinScalar M := WithLp.toLp 2 (fun q : Fin (M + 1) ↦ x.ofLp q.succ)
  have hx_norm : ‖x‖ ^ 2 = ‖α‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  have hH_norm :
      ‖hankelOp (M + 1) (Fin.cons (X 1) b) x‖ ^ 2 = ‖X α + U y‖ ^ 2 + ‖V α + D y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    congr 1
    · congr 2
      simp only [hankelOp_apply, U, U_lin, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.sum_univ_succ]
      have h0 : (0 : Fin ((M + 1) + 1)).1 + (0 : Fin ((M + 1) + 1)).1 ≤ M + 1 := by simp
      rw [dite_eq_left h0]
      have hXα : X α = α • X 1 := by
        have h1 : α • (1 : ℂ) = α := (smul_eq_mul α 1).trans (mul_one α)
        calc
          X α = X (α • (1 : ℂ)) := by rw [h1]
          _ = α • X 1 := map_smul X α 1
      rw [hXα]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hq : (0 : Fin ((M + 1) + 1)).1 + q.succ.1 ≤ M + 1 := by
        simp only [Fin.val_zero, zero_add]
        exact Nat.le_of_lt_succ q.succ.2
      rw [dite_eq_left hq]
      have hidx : (⟨(0 : Fin ((M + 1) + 1)).1 + q.succ.1, Nat.lt_succ_of_le hq⟩ :
          Fin ((M + 1) + 1)) = q.succ := by
        ext; simp
      rw [hidx, Fin.cons_succ]
    · have hVD_norm : ‖V α + D y‖ ^ 2 = ∑ p : Fin (M + 1), ‖(V α + D y).ofLp p‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 _ (V α + D y)
      rw [hVD_norm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 2
      simp only [WithLp.ofLp_add, Pi.add_apply, V, V_lin, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, D, comp_apply, hankelOp_apply, shiftR, shift_lin]
      conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      conv_rhs => rw [Fin.sum_univ_succ]
      have hp0 : p.succ.1 + (0 : Fin ((M + 1) + 1)).1 ≤ M + 1 := by
        simp only [Fin.val_zero, add_zero]
        exact Nat.le_of_lt_succ p.succ.2
      rw [dite_eq_left hp0]
      simp only [Fin.cons_zero, zero_smul, dite_eq_ite, ite_self, zero_add, Fin.cons_succ]
      have hlast : (if h : p.succ.1 + (Fin.last M).succ.1 ≤ M + 1 then
          x.ofLp (Fin.last M).succ • (Fin.cons (X 1) b : Fin ((M + 1) + 1) → SeqL2)
            ⟨p.succ.1 + (Fin.last M).succ.1, Nat.lt_succ_of_le h⟩ else 0) = 0 := by
        have hnot : ¬ p.succ.1 + (Fin.last M).succ.1 ≤ M + 1 := by
          simp only [Fin.val_succ, Fin.val_last]; omega
        exact dite_eq_right hnot
      rw [hlast, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : p.1 + q.succ.1 ≤ M
      · have hq' : p.succ.1 + q.castSucc.succ.1 ≤ M + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ] at hq ⊢; omega
        rw [dite_eq_left hq, dite_eq_left hq']
        have hidx : (⟨p.succ.1 + q.castSucc.succ.1, Nat.lt_succ_of_le hq'⟩ :
            Fin ((M + 1) + 1)) = (⟨p.1 + q.succ.1, Nat.lt_succ_of_le hq⟩ : Fin (M + 1)).succ := by
          ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [hidx, Fin.cons_succ]
      · have hq' : ¬ p.succ.1 + q.castSucc.succ.1 ≤ M + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ] at hq ⊢; omega
        rw [dite_eq_right hq, dite_eq_right hq']
  rw [hH_norm, hx_norm]
  exact hX α y

/-- Iterated contractive Hankel extension prepending `K` vectors in front of
`b₀ : Fin (N + 1) → SeqL2` while keeping `‖hankelOp (N + K) b‖ ≤ 1`. -/
lemma exists_iterated_hankel_extension (N K : ℕ) (b₀ : Fin (N + 1) → SeqL2)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb₀ : ‖hankelOp N b₀‖ ≤ ρ ^ (K + 1)) :
    ∃ (b : Fin (N + K + 1) → SeqL2),
      (∀ j : Fin (N + 1), b ⟨K + j.1, by omega⟩ = b₀ j) ∧
      ‖hankelOp (N + K) b‖ ≤ 1 := by
  have hstep : ∀ k : ℕ, k ≤ K →
      ∃ (b : Fin (N + k + 1) → SeqL2),
        (∀ j : Fin (N + 1), b ⟨k + j.1, by omega⟩ = b₀ j) ∧
        ‖hankelOp (N + k) b‖ ≤ ρ ^ (K + 1 - k) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨b₀, fun j ↦ ?_, hb₀⟩
        congr 1; ext; simp
    | succ k ih =>
        intro hk
        obtain ⟨bK, hbK_eq, hbK_norm⟩ := ih (by omega)
        let s : ℝ := ρ ^ (K - k)
        have hs_pos : 0 < s := pow_pos hρ0 (K - k)
        have hscaled : ‖hankelOp (N + k) (fun i ↦ ((s⁻¹ : ℝ) : ℂ) • bK i)‖ ≤ ρ := by
          rw [hankelOp_smul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
          have hpow : ρ ^ (K + 1 - k) = s * ρ := by
            have hidx : K + 1 - k = (K - k) + 1 := by omega
            rw [hidx, pow_succ]
          calc
            s⁻¹ * ‖hankelOp (N + k) bK‖ ≤ s⁻¹ * ρ ^ (K + 1 - k) := by gcongr
            _ = s⁻¹ * (s * ρ) := by rw [hpow]
            _ = ρ := by field_simp [hs_pos.ne']
        obtain ⟨c, hc⟩ := exists_parrott_cons (N + k) (fun i ↦ ((s⁻¹ : ℝ) : ℂ) • bK i)
          hρ0.le hρ1 hscaled
        let bNext : Fin (N + (k + 1) + 1) → SeqL2 := Fin.cons ((s : ℂ) • c) bK
        refine ⟨bNext, fun j ↦ ?_, ?_⟩
        · have hidx : (⟨k + 1 + j.1, by omega⟩ : Fin (N + (k + 1) + 1)) =
              (⟨k + j.1, by omega⟩ : Fin (N + k + 1)).succ := by
            ext; dsimp; omega
          rw [hidx]
          simp only [bNext, Fin.cons_succ]
          exact hbK_eq j
        · have hrel : bNext = fun i ↦ (s : ℂ) •
              (Fin.cons c (fun r ↦ ((s⁻¹ : ℝ) : ℂ) • bK r) i) := by
            ext i
            cases i using Fin.cases with
            | zero => simp [bNext]
            | succ r =>
                simp only [bNext, Fin.cons_succ, smul_smul, ← Complex.ofReal_mul,
                  mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one, one_smul]
          have hsmul : hankelOp (N + (k + 1)) bNext =
              (s : ℂ) • hankelOp (N + (k + 1)) (Fin.cons c (fun r ↦ ((s⁻¹ : ℝ) : ℂ) • bK r)) := by
            rw [hrel]
            exact hankelOp_smul (N + (k + 1)) (s : ℂ) _
          have hnorm_eq : ‖hankelOp (N + (k + 1)) bNext‖ =
              s * ‖hankelOp (N + (k + 1)) (Fin.cons c (fun r ↦ ((s⁻¹ : ℝ) : ℂ) • bK r))‖ := by
            rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          have hidx2 : K + 1 - (k + 1) = K - k := by omega
          rw [hnorm_eq, hidx2]
          calc
            s * ‖hankelOp (N + (k + 1)) (Fin.cons c (fun r ↦ ((s⁻¹ : ℝ) : ℂ) • bK r))‖
              ≤ s * 1 := mul_le_mul_of_nonneg_left hc hs_pos.le
            _ = s := mul_one s
  obtain ⟨b, hb_eq, hb_norm⟩ := hstep K (le_refl K)
  refine ⟨b, hb_eq, hb_norm.trans ?_⟩
  have h1 : K + 1 - K = 1 := by omega
  rw [h1, pow_one]
  exact hρ1.le

end ParrottExtension

end Papers.arxiv_2510_14033
