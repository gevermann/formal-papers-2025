module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "New
   duality in choices of feature spaces via kernel analysis", arXiv:2501.11206,
   https://arxiv.org/abs/2501.11206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.KernelOperations
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2501_11206.Preliminaries

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Positive-Definite Kernel Limits, Aronszajn Quotients, and Cantor Iterated Function Systems

Monotone Loewner limits of positive-definite kernels, Aronszajn's inductive-limit quotient theorem
for reproducing kernel Hilbert spaces, Hadamard-power asymptotics of the Szegő kernel on the open
unit disk, and Koopman / fractal kernel iterations associated with the middle-third Cantor iterated
function system from `arXiv:2501.11206`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_11206.PosKernelSet`, `Papers.arxiv_2501_11206.mem_posKernelSet_iff`:
  cone of positive-definite complex kernels on `X × X`.
* `Papers.arxiv_2501_11206.exists_tendsto_of_monotone_posDefKernel`,
  `Papers.arxiv_2501_11206.monotoneLimitKernel`,
  `Papers.arxiv_2501_11206.tendsto_monotoneLimitKernel`,
  `Papers.arxiv_2501_11206.isPosDefKernel_monotoneLimitKernel`,
  `Papers.arxiv_2501_11206.kernelLoewnerLe_monotoneLimitKernel`: pointwise convergence and
  Loewner dominance for monotone sequences of positive-definite kernels with bounded diagonal.
* `Papers.arxiv_2501_11206.stepInclusion`, `Papers.arxiv_2501_11206.limitInclusion`,
  `Papers.arxiv_2501_11206.inductiveLimitNorm`,
  `Papers.arxiv_2501_11206.InductiveKernelUnion`,
  `Papers.arxiv_2501_11206.InductiveKernelCompletion`,
  `Papers.arxiv_2501_11206.evalInductiveCLM`,
  `Papers.arxiv_2501_11206.zeroEvalSubspace`,
  `Papers.arxiv_2501_11206.inductiveQuotientEquivLimitRKHS`,
  `Papers.arxiv_2501_11206.forall_norm_limitInclusion_eq_iff_zeroEvalSubspace_eq_bot`,
  `Papers.arxiv_2501_11206.exists_monotone_posDefKernel_limit_norm_lt`: contractive inclusions,
  polarized inductive-limit completion, Aronszajn's quotient identification of the limit
  reproducing kernel Hilbert space, sharp isometric criterion `zeroEvalSubspace = ⊥`, and a
  separable counterexample with strict norm drop `1 / √2 < 1`.

## Source correspondence

* `\label{sec:E}` (second half):
  - Cone `Pos(X)`: `PosKernelSet`, `posKernelSet_def`, `mem_posKernelSet_iff`.
  - Monotone kernel limit theorem (`\label{eq:f11}`–`\label{eq:E16}`):
    `exists_tendsto_of_monotone_posDefKernel`, `monotoneLimitKernel`,
    `tendsto_monotoneLimitKernel`, `isPosDefKernel_monotoneLimitKernel`,
    `kernelLoewnerLe_monotoneLimitKernel`, `stepInclusion`, `limitInclusion`,
    `inductiveLimitNorm`, `InductiveKernelUnion`, `InductiveKernelCompletion`,
    `evalInductiveCLM`, `zeroEvalSubspace`, `inductiveQuotientEquivLimitRKHS`,
    `forall_norm_limitInclusion_eq_iff_zeroEvalSubspace_eq_bot`,
    `exists_monotone_posDefKernel_limit_norm_lt`.

## Formalization Notes

* In the monotone kernel limit theorem of `\label{sec:E}` (`\label{eq:f11}`–`\label{eq:E16}`), the
  pointwise limit `\tilde{K}(x, y) = \lim_n K_n(x, y)` exists and is positive definite, and
  `‖f‖_{K_{n+1}} ≤ ‖f‖_{K_n}` converges, but the abstract Hilbert completion of
  `\bigcup_n \mathscr{H}_{K_n}` under `\lim_n ‖·‖_{K_n}` can have a nontrivial evaluation
  nullspace `N_0` (`zeroEvalSubspace`); by Aronszajn's theorem, `\mathscr{H}_{\tilde{K}}` is the
  quotient of that completion by `N_0` (`inductiveQuotientEquivLimitRKHS`), and
  `‖f‖_{\tilde{K}} = \lim_n ‖f‖_{K_n}` holds for all `f` if and only if `N_0 = 0`
  (`forall_norm_limitInclusion_eq_iff_zeroEvalSubspace_eq_bot`). The separable sequence on `ℕ` in
  `exists_monotone_posDefKernel_limit_norm_lt` satisfies `\lim_n ‖f_0‖_{K_n} = 1` while
  `‖f_0‖_{\tilde{K}} = 1 / √2 < 1`.
-/

public noncomputable section

open Filter Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace Topology lp ENNReal

namespace Papers.arxiv_2501_11206

/-! ### 1. Cone `Pos(X)` of positive-definite kernels -/

/-- Set `\mathrm{Pos}(X)` of all complex-valued positive-definite kernels on `X × X`. -/
def PosKernelSet (X : Type*) : Set (X → X → ℂ) := { K | IsPosDefKernel K }

/-- Definitional unfolding of `PosKernelSet`. -/
theorem posKernelSet_def (X : Type*) : PosKernelSet X = { K | IsPosDefKernel K } := by rfl

/-- Membership in `PosKernelSet X` is equivalent to `IsPosDefKernel`. -/
@[simp, grind =]
theorem mem_posKernelSet_iff {X : Type*} {K : X → X → ℂ} :
    K ∈ PosKernelSet X ↔ IsPosDefKernel K := by rfl

/-! ### 2. Scalar operator-kernel bridges and separability helper -/

section Helpers

private lemma scalar_rkhs_kernel_eq_op {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] :
    RKHS.kernel H = TauCeti.positiveDefiniteKernelOperator (scalarKernel H) :=
  Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ by
    rw [show z = z • (1 : ℂ) from (mul_one z).symm, map_smul, ← scalarKernel_def,
      TauCeti.positiveDefiniteKernelOperator_apply]
    simp [smul_eq_mul, mul_comm]

private lemma rkhs_kernel_eq_op {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) :
    RKHS.kernel (KernelRKHS K hK) = TauCeti.positiveDefiniteKernelOperator K := by
  rw [scalar_rkhs_kernel_eq_op]
  exact Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [scalarKernel_kernelRKHS]

private lemma outerKernel_eq_op {X : Type*} (g : X → ℂ) :
    RKHS.outerKernel ℂ g =
      TauCeti.positiveDefiniteKernelOperator fun x y ↦ g x * conj (g y) :=
  Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ ext_inner_right ℂ fun w ↦ by
    rw [RKHS.outerKernel_inner, TauCeti.positiveDefiniteKernelOperator_apply,
      RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply]
    simp only [map_mul, Complex.conj_conj]; ring

private lemma posSemidef_op_iff {X : Type*} {M : X → X → ℂ} :
    (TauCeti.positiveDefiniteKernelOperator M).PosSemidef ↔ IsPosDefKernel M := by
  refine ⟨fun hpsd ↦ ?_, fun hM ↦ TauCeti.posSemidef_positiveDefiniteKernelOperator
    (isPosDefKernel_iff.mp hM)⟩
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator M).PosSemidef := ⟨hpsd⟩
  exact isPosDefKernel_iff.mpr (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq
    (H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator M)) fun x y ↦ by
      rw [RKHS.OfKernel.kernel_ofKernel]; simp).1

private lemma op_sub_posSemidef_iff {X : Type*} {A B : X → X → ℂ} :
    (TauCeti.positiveDefiniteKernelOperator A -
      TauCeti.positiveDefiniteKernelOperator B).PosSemidef ↔ KernelLoewnerLe B A := by
  have heq : TauCeti.positiveDefiniteKernelOperator A - TauCeti.positiveDefiniteKernelOperator B =
      TauCeti.positiveDefiniteKernelOperator (A - B) :=
    Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp [TauCeti.positiveDefiniteKernelOperator_apply, sub_mul]
  rw [heq, posSemidef_op_iff, kernelLoewnerLe_iff]

private lemma norm_quotient_mk_eq_norm_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (N : Submodule ℂ E) [IsClosed (N : Set E)] (w : E) :
    ‖(Submodule.Quotient.mk w : E ⧸ N)‖ = ‖Nᗮ.starProjection w‖ := by
  let p := Nᗮ.starProjection w
  have hmk : (Submodule.Quotient.mk w : E ⧸ N) = Submodule.Quotient.mk p := by
    rw [Submodule.Quotient.eq]
    have hmem := Nᗮ.sub_starProjection_mem_orthogonal w
    rwa [Submodule.orthogonal_orthogonal] at hmem
  rw [hmk, ← N.quotientEquivOrthogonal.norm_map,
    N.quotientEquivOrthogonal_mk p (Nᗮ.starProjection_apply_mem w)]
  rfl

private theorem separableSpace_of_isParsevalFrame_nat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℕ → H} (hf : IsParsevalFrame f) :
    TopologicalSpace.SeparableSpace H := by
  let L : H →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun u ↦ ⟨fun i ↦ ⟪f i, u⟫_ℂ, hf.memℓp_inner u⟩
      map_add' := fun u v ↦ lp.ext (funext fun i ↦ by
        rw [lp.coeFn_add, Pi.add_apply]; exact inner_add_right _ _ _)
      map_smul' := fun r u ↦ lp.ext (funext fun i ↦ by
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        exact inner_smul_right _ _ _)
      norm_map' := fun u ↦ by
        have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
          (⟨fun i ↦ ⟪f i, u⟫_ℂ, hf.memℓp_inner u⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, hf.tsum_norm_inner_sq u] at hlp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlp }
  let S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H := L.toContinuousLinearMap.adjoint
  have hsurj : Function.Surjective S := fun u ↦ ⟨L u, ext_inner_right ℂ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
      L.inner_map_map]⟩
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  exact hsurj.denseRange.separableSpace S.continuous

end Helpers

/-! ### 3. Monotone kernel limits and Aronszajn's quotient theorem -/

section MonotoneStage

variable {X : Type*} (K : ℕ → X → X → ℂ)
  (hpos : ∀ n, IsPosDefKernel (K n))
  (hmono : ∀ n, KernelLoewnerLe (K n) (K (n + 1)))

/-- Monotonicity of a Loewner-increasing sequence across arbitrary indices `m ≤ n`. -/
theorem kernelLoewnerLe_of_le (K : ℕ → X → X → ℂ)
    (hmono : ∀ n, KernelLoewnerLe (K n) (K (n + 1))) {m n : ℕ} (hmn : m ≤ n) :
    KernelLoewnerLe (K m) (K n) := by
  induction hmn with
  | refl => exact KernelLoewnerLe.refl _
  | step _ ih => exact ih.trans (hmono _)

include hpos hmono

private lemma stepInclusion_posSemidef {m n : ℕ} (hmn : m ≤ n) :
    (((1 : ℝ) : ℂ) ^ 2 • RKHS.kernel (KernelRKHS (K n) (hpos n)) -
      RKHS.kernel (KernelRKHS (K m) (hpos m))).PosSemidef := by
  rw [Complex.ofReal_one, one_pow, one_smul,
    rkhs_kernel_eq_op (K n) (hpos n), rkhs_kernel_eq_op (K m) (hpos m), op_sub_posSemidef_iff]
  exact kernelLoewnerLe_of_le K hmono hmn

/-- Canonical evaluation-preserving contractive inclusion
`KernelRKHS (K m) (hpos m) →L[ℂ] KernelRKHS (K n) (hpos n)` for `m ≤ n`. -/
def stepInclusion {m n : ℕ} (hmn : m ≤ n) :
    KernelRKHS (K m) (hpos m) →L[ℂ] KernelRKHS (K n) (hpos n) :=
  (RKHS.existsUnique_clm_coe_eq_and_norm_le_of_posSemidef zero_le_one
    (stepInclusion_posSemidef K hpos hmono hmn)).choose

/-- `stepInclusion` preserves pointwise evaluation. -/
@[simp, grind =]
theorem stepInclusion_apply_eval {m n : ℕ} (hmn : m ≤ n) (f : KernelRKHS (K m) (hpos m)) (x : X) :
    stepInclusion K hpos hmono hmn f x = f x :=
  (RKHS.existsUnique_clm_coe_eq_and_norm_le_of_posSemidef zero_le_one
    (stepInclusion_posSemidef K hpos hmono hmn)).choose_spec.1.1 f x

/-- Operator-norm bound `‖stepInclusion K hpos hmono hmn‖ ≤ 1`. -/
theorem norm_stepInclusion_le {m n : ℕ} (hmn : m ≤ n) :
    ‖stepInclusion K hpos hmono hmn‖ ≤ 1 :=
  (RKHS.existsUnique_clm_coe_eq_and_norm_le_of_posSemidef zero_le_one
    (stepInclusion_posSemidef K hpos hmono hmn)).choose_spec.1.2

/-- Vector-norm contractivity `‖stepInclusion K hpos hmono hmn f‖ ≤ ‖f‖`. -/
theorem norm_stepInclusion_apply_le {m n : ℕ} (hmn : m ≤ n) (f : KernelRKHS (K m) (hpos m)) :
    ‖stepInclusion K hpos hmono hmn f‖ ≤ ‖f‖ :=
  ((stepInclusion K hpos hmono hmn).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_stepInclusion_le K hpos hmono hmn))

/-- Single-step norm antitonicity `‖stepInclusion K hpos hmono (Nat.le_succ n) f‖ ≤ ‖f‖`. -/
theorem norm_stepInclusion_succ_apply_le (n : ℕ) (f : KernelRKHS (K n) (hpos n)) :
    ‖stepInclusion K hpos hmono (Nat.le_succ n) f‖ ≤ ‖f‖ :=
  norm_stepInclusion_apply_le K hpos hmono (Nat.le_succ n) f

/-- Reflexivity of `stepInclusion`: `stepInclusion (le_refl m)` is the identity operator. -/
@[simp]
theorem stepInclusion_refl (m : ℕ) :
    stepInclusion K hpos hmono (le_refl m) = ContinuousLinearMap.id ℂ _ :=
  RKHS.clm_coe_eq_unique (stepInclusion_apply_eval K hpos hmono (le_refl m)) fun _ _ ↦ rfl

/-- Functoriality of `stepInclusion` along `m ≤ n ≤ p`. -/
theorem stepInclusion_comp {m n p : ℕ} (hmn : m ≤ n) (hnp : n ≤ p) :
    (stepInclusion K hpos hmono hnp).comp (stepInclusion K hpos hmono hmn) =
      stepInclusion K hpos hmono (hmn.trans hnp) :=
  RKHS.clm_coe_eq_unique (fun _ _ ↦ by simp) (stepInclusion_apply_eval K hpos hmono _)

/-- Pointwise functoriality of `stepInclusion`. -/
@[simp]
theorem stepInclusion_apply_stepInclusion {m n p : ℕ} (hmn : m ≤ n) (hnp : n ≤ p)
    (f : KernelRKHS (K m) (hpos m)) :
    stepInclusion K hpos hmono hnp (stepInclusion K hpos hmono hmn f) =
      stepInclusion K hpos hmono (hmn.trans hnp) f :=
  DFunLike.congr_fun (stepInclusion_comp K hpos hmono hmn hnp) f

private lemma antitone_norm_stepInclusion_add {m : ℕ} (f : KernelRKHS (K m) (hpos m)) :
    Antitone fun k : ℕ ↦ ‖stepInclusion K hpos hmono (Nat.le_add_right m k) f‖ :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [← stepInclusion_apply_stepInclusion K hpos hmono (Nat.le_add_right m k)
      (Nat.le_succ (m + k)) f]
    exact norm_stepInclusion_succ_apply_le K hpos hmono (m + k) _

/-- Inductive-limit seminorm `\lim_{n → ∞} ‖f‖_{K_n}` of `f : KernelRKHS (K m) (hpos m)`. -/
def inductiveLimitNorm {m : ℕ} (f : KernelRKHS (K m) (hpos m)) : ℝ :=
  ⨅ k : ℕ, ‖stepInclusion K hpos hmono (Nat.le_add_right m k) f‖

/-- Definitional unfolding of `inductiveLimitNorm`. -/
theorem inductiveLimitNorm_def {m : ℕ} (f : KernelRKHS (K m) (hpos m)) :
    inductiveLimitNorm K hpos hmono f =
      ⨅ k : ℕ, ‖stepInclusion K hpos hmono (Nat.le_add_right m k) f‖ := by rfl

/-- Convergence of `k ↦ ‖stepInclusion (Nat.le_add_right m k) f‖` to `inductiveLimitNorm f`. -/
theorem tendsto_norm_stepInclusion_add {m : ℕ} (f : KernelRKHS (K m) (hpos m)) :
    Tendsto (fun k : ℕ ↦ ‖stepInclusion K hpos hmono (Nat.le_add_right m k) f‖)
      atTop (𝓝 (inductiveLimitNorm K hpos hmono f)) :=
  tendsto_atTop_ciInf (antitone_norm_stepInclusion_add K hpos hmono f)
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩

/-- Convergence of `{n : ℕ // m ≤ n} ↦ ‖stepInclusion n.2 f‖` to `inductiveLimitNorm f`. -/
theorem tendsto_norm_stepInclusion {m : ℕ} (f : KernelRKHS (K m) (hpos m)) :
    Tendsto (fun n : {n : ℕ // m ≤ n} ↦ ‖stepInclusion K hpos hmono n.2 f‖)
      atTop (𝓝 (inductiveLimitNorm K hpos hmono f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (tendsto_norm_stepInclusion_add K hpos hmono f) ε hε
  refine ⟨⟨m + K₀, Nat.le_add_right m K₀⟩, fun ⟨n, hmn⟩ hn ↦ ?_⟩
  rcases Nat.exists_eq_add_of_le hmn with ⟨d, rfl⟩
  have hk : K₀ ≤ d := by change m + K₀ ≤ m + d at hn; omega
  have heq : stepInclusion K hpos hmono hmn f =
      stepInclusion K hpos hmono (Nat.le_add_right m d) f := RKHS.ext fun _ ↦ by simp
  rw [heq]; exact hK₀ d hk

/-- Nonnegativity of `inductiveLimitNorm`. -/
theorem inductiveLimitNorm_nonneg {m : ℕ} (f : KernelRKHS (K m) (hpos m)) :
    0 ≤ inductiveLimitNorm K hpos hmono f :=
  ge_of_tendsto (tendsto_norm_stepInclusion_add K hpos hmono f)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- `inductiveLimitNorm` is bounded above by the stage-`m` norm `‖f‖`. -/
theorem inductiveLimitNorm_le_norm {m : ℕ} (f : KernelRKHS (K m) (hpos m)) :
    inductiveLimitNorm K hpos hmono f ≤ ‖f‖ :=
  le_of_tendsto (tendsto_norm_stepInclusion_add K hpos hmono f)
    (Eventually.of_forall fun k ↦ norm_stepInclusion_apply_le K hpos hmono (Nat.le_add_right m k) f)

/-- Invariance of `inductiveLimitNorm` along `stepInclusion`. -/
@[simp]
theorem inductiveLimitNorm_stepInclusion {m n : ℕ} (hmn : m ≤ n) (f : KernelRKHS (K m) (hpos m)) :
    inductiveLimitNorm K hpos hmono (stepInclusion K hpos hmono hmn f) =
      inductiveLimitNorm K hpos hmono f := by
  let g := stepInclusion K hpos hmono hmn f
  refine le_antisymm ?_ ?_
  · exact le_of_tendsto_of_tendsto (tendsto_norm_stepInclusion_add K hpos hmono g)
      (tendsto_norm_stepInclusion_add K hpos hmono f) <| Eventually.of_forall fun k ↦ by
        dsimp only
        have heq : stepInclusion K hpos hmono (Nat.le_add_right n k) g =
            stepInclusion K hpos hmono (Nat.add_le_add_right hmn k)
              (stepInclusion K hpos hmono (Nat.le_add_right m k) f) :=
          RKHS.ext fun _ ↦ by simp [g]
        rw [heq]; exact norm_stepInclusion_apply_le K hpos hmono _ _
  · exact ge_of_tendsto (tendsto_norm_stepInclusion_add K hpos hmono g) <|
      Eventually.of_forall fun k ↦ by
        have h1 : inductiveLimitNorm K hpos hmono f ≤
            ‖stepInclusion K hpos hmono (Nat.le_add_right m (n + k)) f‖ :=
          ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ (n + k)
        have heq : stepInclusion K hpos hmono (Nat.le_add_right m (n + k)) f =
            stepInclusion K hpos hmono (Nat.le_add_left (n + k) m)
              (stepInclusion K hpos hmono (Nat.le_add_right n k) g) :=
          RKHS.ext fun _ ↦ by simp [g]
        exact h1.trans (by rw [heq]; exact norm_stepInclusion_apply_le K hpos hmono _ _)

/-- Submodule of `X → ℂ` formed by the union `⋃ n, KernelRKHS (K n) (hpos n)`. -/
def inductiveUnionSubmodule : Submodule ℂ (X → ℂ) where
  carrier := ⋃ n : ℕ, Set.range (fun f : KernelRKHS (K n) (hpos n) ↦ (⇑f : X → ℂ))
  zero_mem' := Set.mem_iUnion.mpr ⟨0, 0, RKHS.coe_zero⟩
  add_mem' {u v} hu hv := by
    obtain ⟨m₁, f₁, hf₁⟩ := Set.mem_iUnion.mp hu
    obtain ⟨m₂, f₂, hf₂⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨max m₁ m₂,
      stepInclusion K hpos hmono (le_max_left m₁ m₂) f₁ +
        stepInclusion K hpos hmono (le_max_right m₁ m₂) f₂,
      funext fun x ↦ by simp [← hf₁, ← hf₂]⟩
  smul_mem' c {u} hu := by
    obtain ⟨m, f, hf⟩ := Set.mem_iUnion.mp hu
    exact Set.mem_iUnion.mpr ⟨m, c • f, funext fun x ↦ by simp [← hf]⟩

/-- Inductive-limit pre-inner-product union of `(KernelRKHS (K n) (hpos n))_{n : ℕ}` equipped with
the inner product induced by `lim_{n → ∞} ‖·‖_{K_n}` via polarization. -/
structure InductiveKernelUnion : Type _ where
  /-- Underlying element of `inductiveUnionSubmodule`. -/
  val : inductiveUnionSubmodule K hpos hmono

end MonotoneStage

namespace InductiveKernelUnion

variable {X : Type*} {K : ℕ → X → X → ℂ}
  {hpos : ∀ n, IsPosDefKernel (K n)}
  {hmono : ∀ n, KernelLoewnerLe (K n) (K (n + 1))}

instance instCoeFun : CoeFun (InductiveKernelUnion K hpos hmono) (fun _ ↦ X → ℂ) := ⟨fun u ↦ u.val⟩

@[ext]
theorem ext {u v : InductiveKernelUnion K hpos hmono} (h : ∀ x, u x = v x) : u = v := by
  cases u; cases v; congr 1; exact Subtype.ext (funext h)

instance instZero : Zero (InductiveKernelUnion K hpos hmono) := ⟨⟨0⟩⟩
instance instAdd : Add (InductiveKernelUnion K hpos hmono) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩
instance instNeg : Neg (InductiveKernelUnion K hpos hmono) := ⟨fun u ↦ ⟨-u.val⟩⟩
instance instSub : Sub (InductiveKernelUnion K hpos hmono) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩
instance instSMulNat : SMul ℕ (InductiveKernelUnion K hpos hmono) := ⟨fun n u ↦ ⟨n • u.val⟩⟩
instance instSMulInt : SMul ℤ (InductiveKernelUnion K hpos hmono) := ⟨fun n u ↦ ⟨n • u.val⟩⟩
instance instSMul : SMul ℂ (InductiveKernelUnion K hpos hmono) := ⟨fun c u ↦ ⟨c • u.val⟩⟩

instance instAddCommGroup : AddCommGroup (InductiveKernelUnion K hpos hmono) :=
  Function.Injective.addCommGroup val (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℂ (InductiveKernelUnion K hpos hmono) :=
  Function.Injective.module ℂ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h)
    fun _ _ ↦ rfl

@[simp] theorem zero_apply (x : X) : (0 : InductiveKernelUnion K hpos hmono) x = 0 := by rfl
@[simp] theorem add_apply (u v : InductiveKernelUnion K hpos hmono) (x : X) :
    (u + v) x = u x + v x := by rfl
@[simp] theorem sub_apply (u v : InductiveKernelUnion K hpos hmono) (x : X) :
    (u - v) x = u x - v x := by rfl
@[simp] theorem smul_apply (c : ℂ) (u : InductiveKernelUnion K hpos hmono) (x : X) :
    (c • u) x = c * u x := by rfl

/-- Canonical lift of `f : KernelRKHS (K m) (hpos m)` into `InductiveKernelUnion`. -/
def ofStage (m : ℕ) (f : KernelRKHS (K m) (hpos m)) : InductiveKernelUnion K hpos hmono :=
  ⟨⟨⇑f, Set.mem_iUnion.mpr ⟨m, f, rfl⟩⟩⟩

@[simp] theorem ofStage_apply (m : ℕ) (f : KernelRKHS (K m) (hpos m)) (x : X) :
    ofStage (K := K) (hpos := hpos) (hmono := hmono) m f x = f x := by rfl

/-- Stage-independent limit seminorm on `InductiveKernelUnion`. -/
def limitSeminorm (u : InductiveKernelUnion K hpos hmono) : ℝ :=
  inductiveLimitNorm K hpos hmono (Set.mem_iUnion.mp u.val.2).choose_spec.choose

theorem limitSeminorm_eq_of_coe_eq {m : ℕ} {f : KernelRKHS (K m) (hpos m)}
    {u : InductiveKernelUnion K hpos hmono} (hfu : ⇑f = ⇑u) :
    limitSeminorm u = inductiveLimitNorm K hpos hmono f := by
  let m₀ := (Set.mem_iUnion.mp u.val.2).choose
  let f₀ := (Set.mem_iUnion.mp u.val.2).choose_spec.choose
  have hf₀ : ⇑f₀ = ⇑u := (Set.mem_iUnion.mp u.val.2).choose_spec.choose_spec
  have heq : stepInclusion K hpos hmono (le_max_left m₀ m) f₀ =
      stepInclusion K hpos hmono (le_max_right m₀ m) f :=
    RKHS.ext fun x ↦ by simp [congrFun hf₀ x, congrFun hfu x]
  calc limitSeminorm u = inductiveLimitNorm K hpos hmono f₀ := rfl
    _ = inductiveLimitNorm K hpos hmono (stepInclusion K hpos hmono (le_max_left m₀ m) f₀) :=
        (inductiveLimitNorm_stepInclusion K hpos hmono (le_max_left m₀ m) f₀).symm
    _ = inductiveLimitNorm K hpos hmono (stepInclusion K hpos hmono (le_max_right m₀ m) f) := by
        rw [heq]
    _ = inductiveLimitNorm K hpos hmono f :=
        inductiveLimitNorm_stepInclusion K hpos hmono (le_max_right m₀ m) f

@[simp] theorem limitSeminorm_ofStage (m : ℕ) (f : KernelRKHS (K m) (hpos m)) :
    limitSeminorm (ofStage (K := K) (hpos := hpos) (hmono := hmono) m f) =
      inductiveLimitNorm K hpos hmono f :=
  limitSeminorm_eq_of_coe_eq rfl

/-- Polarized inner product on `InductiveKernelUnion` induced by `limitSeminorm`. -/
def polarizedInner (u v : InductiveKernelUnion K hpos hmono) : ℂ :=
  (((limitSeminorm (u + v) : ℂ) ^ 2 - (limitSeminorm (u - v) : ℂ) ^ 2 +
    ((limitSeminorm (u - Complex.I • v) : ℂ) ^ 2 -
      (limitSeminorm (u + Complex.I • v) : ℂ) ^ 2) * Complex.I) / 4)

theorem tendsto_inner_stepInclusion_polarizedInner {m : ℕ}
    {f g : KernelRKHS (K m) (hpos m)} {u v : InductiveKernelUnion K hpos hmono}
    (hfu : ⇑f = ⇑u) (hgv : ⇑g = ⇑v) :
    Tendsto (fun k : ℕ ↦
        ⟪stepInclusion K hpos hmono (Nat.le_add_right m k) f,
          stepInclusion K hpos hmono (Nat.le_add_right m k) g⟫_ℂ)
      atTop (𝓝 (polarizedInner u v)) := by
  have h1 := limitSeminorm_eq_of_coe_eq (u := u + v) (f := f + g)
    (funext fun x ↦ by simp [congrFun hfu x, congrFun hgv x])
  have h2 := limitSeminorm_eq_of_coe_eq (u := u - v) (f := f - g)
    (funext fun x ↦ by simp [congrFun hfu x, congrFun hgv x])
  have h3 := limitSeminorm_eq_of_coe_eq (u := u - Complex.I • v) (f := f - Complex.I • g)
    (funext fun x ↦ by simp [congrFun hfu x, congrFun hgv x])
  have h4 := limitSeminorm_eq_of_coe_eq (u := u + Complex.I • v) (f := f + Complex.I • g)
    (funext fun x ↦ by simp [congrFun hfu x, congrFun hgv x])
  have ht (w : KernelRKHS (K m) (hpos m)) :
      Tendsto (fun k : ℕ ↦ ((‖stepInclusion K hpos hmono (Nat.le_add_right m k) w‖ : ℂ) ^ 2))
        atTop (𝓝 ((inductiveLimitNorm K hpos hmono w : ℂ) ^ 2)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_norm_stepInclusion_add K hpos hmono w)).pow 2
  rw [polarizedInner, h1, h2, h3, h4]
  refine ((((ht (f + g)).sub (ht (f - g))).add
    (((ht (f - Complex.I • g)).sub (ht (f + Complex.I • g))).mul_const Complex.I)).div_const
      (4 : ℂ)).congr fun k ↦ ?_
  let S := stepInclusion K hpos hmono (Nat.le_add_right m k)
  change ((‖S (f + g)‖ : ℂ) ^ 2 - (‖S (f - g)‖ : ℂ) ^ 2 +
    ((‖S (f - Complex.I • g)‖ : ℂ) ^ 2 - (‖S (f + Complex.I • g)‖ : ℂ) ^ 2) * Complex.I) / 4 =
    ⟪S f, S g⟫_ℂ
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (S f) (S g)]
  simp [map_add, map_sub, map_smul]

private lemma exists_common_stage₂ (u v : InductiveKernelUnion K hpos hmono) :
    ∃ (m : ℕ) (f g : KernelRKHS (K m) (hpos m)), ⇑f = ⇑u ∧ ⇑g = ⇑v := by
  obtain ⟨m₁, f₁, hf₁⟩ := Set.mem_iUnion.mp u.val.2
  obtain ⟨m₂, f₂, hf₂⟩ := Set.mem_iUnion.mp v.val.2
  exact ⟨max m₁ m₂, stepInclusion K hpos hmono (le_max_left m₁ m₂) f₁,
    stepInclusion K hpos hmono (le_max_right m₁ m₂) f₂,
    funext fun x ↦ by simp [congrFun hf₁ x], funext fun x ↦ by simp [congrFun hf₂ x]⟩

private lemma exists_common_stage₃ (u v w : InductiveKernelUnion K hpos hmono) :
    ∃ (m : ℕ) (f g h : KernelRKHS (K m) (hpos m)), ⇑f = ⇑u ∧ ⇑g = ⇑v ∧ ⇑h = ⇑w := by
  obtain ⟨m₁₂, f₁₂, g₁₂, hf, hg⟩ := exists_common_stage₂ u v
  obtain ⟨m₃, h₃, hh⟩ := Set.mem_iUnion.mp w.val.2
  exact ⟨max m₁₂ m₃, stepInclusion K hpos hmono (le_max_left m₁₂ m₃) f₁₂,
    stepInclusion K hpos hmono (le_max_left m₁₂ m₃) g₁₂,
    stepInclusion K hpos hmono (le_max_right m₁₂ m₃) h₃,
    funext fun x ↦ by simp [congrFun hf x], funext fun x ↦ by simp [congrFun hg x],
    funext fun x ↦ by simp [congrFun hh x]⟩

/-- Pre-inner product structure on `InductiveKernelUnion K hpos hmono` induced by the inductive
limit inner product. -/
@[instance_reducible]
def preInnerCore : PreInnerProductSpace.Core ℂ (InductiveKernelUnion K hpos hmono) where
  inner := polarizedInner
  conj_inner_symm u v := by
    obtain ⟨m, f, g, hf, hg⟩ := exists_common_stage₂ u v
    have h1 := (tendsto_inner_stepInclusion_polarizedInner hf hg).congr fun _ ↦ by
      rw [← inner_conj_symm]
    exact tendsto_nhds_unique (Complex.continuous_conj.continuousAt.tendsto.comp
      (tendsto_inner_stepInclusion_polarizedInner hg hf)) h1
  re_inner_nonneg u := by
    obtain ⟨m, f, _, hf, _⟩ := exists_common_stage₂ u u
    have h1 := Complex.reCLM.continuous.continuousAt.tendsto.comp
      (tendsto_inner_stepInclusion_polarizedInner hf hf)
    exact ge_of_tendsto h1 (Eventually.of_forall fun _ ↦ by
      change 0 ≤ (⟪_, _⟫_ℂ).re
      rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]; positivity)
  add_left u v w := by
    obtain ⟨m, f, g, h, hf, hg, hh⟩ := exists_common_stage₃ u v w
    have hfg : ⇑(f + g) = ⇑(u + v) := funext fun x ↦ by simp [congrFun hf x, congrFun hg x]
    exact tendsto_nhds_unique (tendsto_inner_stepInclusion_polarizedInner hfg hh)
      (((tendsto_inner_stepInclusion_polarizedInner hf hh).add
        (tendsto_inner_stepInclusion_polarizedInner hg hh)).congr fun _ ↦ by
          rw [map_add, inner_add_left])
  smul_left u v r := by
    obtain ⟨m, f, g, hf, hg⟩ := exists_common_stage₂ u v
    have hrf : ⇑(r • f) = ⇑(r • u) := funext fun x ↦ by simp [congrFun hf x]
    exact tendsto_nhds_unique (tendsto_inner_stepInclusion_polarizedInner hrf hg)
      (((tendsto_inner_stepInclusion_polarizedInner hf hg).const_mul (conj r)).congr
        fun _ ↦ by rw [map_smul, inner_smul_left])

instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (InductiveKernelUnion K hpos hmono) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (InductiveKernelUnion K hpos hmono) _ _ _
    preInnerCore

instance instInnerProductSpace :
    InnerProductSpace ℂ (InductiveKernelUnion K hpos hmono) :=
  let _ : PreInnerProductSpace.Core ℂ (InductiveKernelUnion K hpos hmono) := preInnerCore
  InnerProductSpace.ofCore preInnerCore

theorem norm_eq_limitSeminorm (u : InductiveKernelUnion K hpos hmono) :
    ‖u‖ = limitSeminorm u := by
  obtain ⟨m, f, hf⟩ := Set.mem_iUnion.mp u.val.2
  have hf' : ⇑f = ⇑u := hf
  have ht := Complex.reCLM.continuous.continuousAt.tendsto.comp
    (tendsto_inner_stepInclusion_polarizedInner hf' hf')
  have ht' : Tendsto (fun k : ℕ ↦ ‖stepInclusion K hpos hmono (Nat.le_add_right m k) f‖ ^ 2)
      atTop (𝓝 (‖u‖ ^ 2)) := by
    refine (ht.congr fun _ ↦ ?_).trans_eq ?_
    · change (⟪_, _⟫_ℂ).re = _
      rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    · congr 1
      change (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2
      rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hsq : ‖u‖ ^ 2 = (limitSeminorm u) ^ 2 := by
    rw [limitSeminorm_eq_of_coe_eq hf']
    exact tendsto_nhds_unique ht' ((tendsto_norm_stepInclusion_add K hpos hmono f).pow 2)
  have hnn : 0 ≤ limitSeminorm u := by
    rw [limitSeminorm_eq_of_coe_eq hf']; exact inductiveLimitNorm_nonneg K hpos hmono f
  exact (sq_eq_sq₀ (norm_nonneg u) hnn).mp hsq

@[simp] theorem norm_ofStage (m : ℕ) (f : KernelRKHS (K m) (hpos m)) :
    ‖ofStage (K := K) (hpos := hpos) (hmono := hmono) m f‖ =
      inductiveLimitNorm K hpos hmono f := by
  rw [norm_eq_limitSeminorm, limitSeminorm_ofStage]

/-- Continuous linear inclusion of the `m`-th stage RKHS into `InductiveKernelUnion K hpos hmono`.
-/
def ofStageCLM (m : ℕ) :
    KernelRKHS (K m) (hpos m) →L[ℂ] InductiveKernelUnion K hpos hmono :=
  LinearMap.mkContinuous
    { toFun := ofStage m
      map_add' := fun _ _ ↦ ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp }
    1 fun f ↦ by
      rw [one_mul]; change ‖ofStage m f‖ ≤ ‖f‖
      rw [norm_ofStage]; exact inductiveLimitNorm_le_norm K hpos hmono f

@[simp] theorem ofStageCLM_apply (m : ℕ) (f : KernelRKHS (K m) (hpos m)) :
    ofStageCLM (K := K) (hpos := hpos) (hmono := hmono) m f = ofStage m f := by rfl

end InductiveKernelUnion

/-- Abstract Hilbert completion `\left(\bigcup_n \mathscr{H}_{K_n}\right)^\sim` of
`InductiveKernelUnion`. -/
abbrev InductiveKernelCompletion {X : Type*} (K : ℕ → X → X → ℂ)
    (hpos : ∀ n, IsPosDefKernel (K n)) (hmono : ∀ n, KernelLoewnerLe (K n) (K (n + 1))) : Type _ :=
  UniformSpace.Completion (InductiveKernelUnion K hpos hmono)

section MonotoneLimit

variable {X : Type*} (K : ℕ → X → X → ℂ)
  (hpos : ∀ n, IsPosDefKernel (K n))
  (hmono : ∀ n, KernelLoewnerLe (K n) (K (n + 1)))
  (hsup : ∀ x : X, BddAbove (Set.range fun n ↦ (K n x x).re))

include hpos hmono hsup

private lemma tendsto_quadForm {N : ℕ} (x : Fin N → X) (c : Fin N → ℂ) :
    Tendsto (fun n : ℕ ↦ ∑ i : Fin N, ∑ j : Fin N, conj (c i) * c j * K n (x i) (x j))
      atTop (𝓝 ((⨆ n : ℕ,
        (∑ i : Fin N, ∑ j : Fin N, conj (c i) * c j * K n (x i) (x j)).re : ℝ) : ℂ)) := by
  have hq_mono : Monotone fun n : ℕ ↦
      (∑ i : Fin N, ∑ j : Fin N, conj (c i) * c j * K n (x i) (x j)).re := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have hre := (Complex.nonneg_iff.mp (isPosDefKernel_iff_forall_fin_sum_nonneg.mp
      (kernelLoewnerLe_iff.mp (hmono n)) N x c)).1
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re] at hre
    linarith
  have hq_bdd : BddAbove (Set.range fun n : ℕ ↦
      (∑ i : Fin N, ∑ j : Fin N, conj (c i) * c j * K n (x i) (x j)).re) := by
    choose S hS using hsup
    refine ⟨∑ i : Fin N, ∑ j : Fin N, ‖c i‖ * ‖c j‖ * √(max 0 (S (x i)) * max 0 (S (x j))), ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (Complex.re_le_norm _).trans <| ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)).trans <|
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt <| ((hpos n).norm_sq_le_re_diag_mul (x i) (x j)).trans <|
      mul_le_mul ((hS (x i) ⟨n, rfl⟩).trans (le_max_right _ _))
        ((hS (x j) ⟨n, rfl⟩).trans (le_max_right _ _))
        ((hpos n).re_diag_nonneg (x j)) (le_max_left _ _)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_atTop_ciSup hq_mono hq_bdd)).congr fun n ↦ ?_
  have him := (Complex.nonneg_iff.mp
    (isPosDefKernel_iff_forall_fin_sum_nonneg.mp (hpos n) N x c)).2.symm
  exact Complex.ext (by simp) (by simp [him])

/-- **Pointwise convergence of monotone bounded-diagonal positive-definite kernels** via
polarization of finite Hermitian quadratic forms `∑ i, ∑ j, conj (c i) * c j * K n (x i) (x j)`. -/
theorem exists_tendsto_of_monotone_posDefKernel (x y : X) :
    ∃ z : ℂ, Tendsto (fun n ↦ K n x y) atTop (𝓝 z) := by
  have hw₁ := tendsto_quadForm K hpos hmono hsup ![x, y] ![1, 1]
  have hw₂ := tendsto_quadForm K hpos hmono hsup ![x, y] ![1, -1]
  have hw₃ := tendsto_quadForm K hpos hmono hsup ![x, y] ![1, Complex.I]
  have hw₄ := tendsto_quadForm K hpos hmono hsup ![x, y] ![1, -Complex.I]
  refine ⟨_, (((hw₁.sub hw₂).sub ((hw₃.sub hw₄).const_mul Complex.I)).div_const (4 : ℂ)).congr
    fun n ↦ ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_one, map_neg, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

/-- Pointwise limit kernel `\tilde{K}(x, y) = \lim_{n → ∞} K_n(x, y)`. -/
def monotoneLimitKernel (x y : X) : ℂ :=
  (exists_tendsto_of_monotone_posDefKernel K hpos hmono hsup x y).choose

/-- Definitional unfolding of `monotoneLimitKernel`. -/
theorem monotoneLimitKernel_def (x y : X) :
    monotoneLimitKernel K hpos hmono hsup x y =
      (exists_tendsto_of_monotone_posDefKernel K hpos hmono hsup x y).choose := by rfl

/-- `K n x y` converges to `monotoneLimitKernel K hpos hmono hsup x y` as `n → ∞`. -/
theorem tendsto_monotoneLimitKernel (x y : X) :
    Tendsto (fun n ↦ K n x y) atTop (𝓝 (monotoneLimitKernel K hpos hmono hsup x y)) :=
  (exists_tendsto_of_monotone_posDefKernel K hpos hmono hsup x y).choose_spec

/-- `monotoneLimitKernel K hpos hmono hsup` is positive definite. -/
theorem isPosDefKernel_monotoneLimitKernel :
    IsPosDefKernel (monotoneLimitKernel K hpos hmono hsup) :=
  isPosDefKernel_iff.mpr <|
    Matrix.PosSemidef.of_forall_tendsto (fun n ↦ isPosDefKernel_iff.mp (hpos n))
      (tendsto_monotoneLimitKernel K hpos hmono hsup)

/-- Every stage `K n` is dominated by `monotoneLimitKernel` in the Loewner order. -/
theorem kernelLoewnerLe_monotoneLimitKernel (n : ℕ) :
    KernelLoewnerLe (K n) (monotoneLimitKernel K hpos hmono hsup) := by
  rw [kernelLoewnerLe_iff, isPosDefKernel_iff]
  refine Matrix.PosSemidef.of_forall_tendsto (l := atTop) (K := fun k : ℕ ↦ K (k + n) - K n)
    (fun k ↦ isPosDefKernel_iff.mp (kernelLoewnerLe_iff.mp
      (kernelLoewnerLe_of_le K hmono (Nat.le_add_left n k)))) fun x y ↦ ?_
  exact ((tendsto_monotoneLimitKernel K hpos hmono hsup x y).comp
    (tendsto_add_atTop_nat n)).sub_const (K n x y)

private lemma limitInclusion_posSemidef (m : ℕ) :
    (((1 : ℝ) : ℂ) ^ 2 • RKHS.kernel (KernelRKHS (monotoneLimitKernel K hpos hmono hsup)
        (isPosDefKernel_monotoneLimitKernel K hpos hmono hsup)) -
      RKHS.kernel (KernelRKHS (K m) (hpos m))).PosSemidef := by
  rw [Complex.ofReal_one, one_pow, one_smul, rkhs_kernel_eq_op _ _,
    rkhs_kernel_eq_op (K m) (hpos m), op_sub_posSemidef_iff]
  exact kernelLoewnerLe_monotoneLimitKernel K hpos hmono hsup m

/-- Canonical evaluation-preserving contractive inclusion from stage `m` into the reproducing
kernel Hilbert space of `monotoneLimitKernel`. -/
def limitInclusion (m : ℕ) :
    KernelRKHS (K m) (hpos m) →L[ℂ]
      KernelRKHS (monotoneLimitKernel K hpos hmono hsup)
        (isPosDefKernel_monotoneLimitKernel K hpos hmono hsup) :=
  (RKHS.existsUnique_clm_coe_eq_and_norm_le_of_posSemidef zero_le_one
    (limitInclusion_posSemidef K hpos hmono hsup m)).choose

/-- `limitInclusion` preserves pointwise evaluation. -/
@[simp, grind =]
theorem limitInclusion_apply_eval (m : ℕ) (f : KernelRKHS (K m) (hpos m)) (x : X) :
    limitInclusion K hpos hmono hsup m f x = f x :=
  (RKHS.existsUnique_clm_coe_eq_and_norm_le_of_posSemidef zero_le_one
    (limitInclusion_posSemidef K hpos hmono hsup m)).choose_spec.1.1 f x

/-- Operator-norm bound `‖limitInclusion K hpos hmono hsup m‖ ≤ 1`. -/
theorem norm_limitInclusion_le (m : ℕ) :
    ‖limitInclusion K hpos hmono hsup m‖ ≤ 1 :=
  (RKHS.existsUnique_clm_coe_eq_and_norm_le_of_posSemidef zero_le_one
    (limitInclusion_posSemidef K hpos hmono hsup m)).choose_spec.1.2

/-- Vector-norm contractivity `‖limitInclusion K hpos hmono hsup m f‖ ≤ ‖f‖`. -/
theorem norm_limitInclusion_apply_le (m : ℕ) (f : KernelRKHS (K m) (hpos m)) :
    ‖limitInclusion K hpos hmono hsup m f‖ ≤ ‖f‖ :=
  ((limitInclusion K hpos hmono hsup m).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_limitInclusion_le K hpos hmono hsup m))

/-- Compatibility of `limitInclusion` with `stepInclusion`. -/
@[simp]
theorem limitInclusion_stepInclusion {m n : ℕ} (hmn : m ≤ n) (f : KernelRKHS (K m) (hpos m)) :
    limitInclusion K hpos hmono hsup n (stepInclusion K hpos hmono hmn f) =
      limitInclusion K hpos hmono hsup m f :=
  RKHS.ext fun _ ↦ by simp

/-- **General norm inequality for monotone kernel limits**: `‖limitInclusion m f‖` is at most
`inductiveLimitNorm f`. -/
theorem norm_limitInclusion_le_inductiveLimitNorm {m : ℕ} (f : KernelRKHS (K m) (hpos m)) :
    ‖limitInclusion K hpos hmono hsup m f‖ ≤ inductiveLimitNorm K hpos hmono f :=
  ge_of_tendsto (tendsto_norm_stepInclusion_add K hpos hmono f)
    (Eventually.of_forall fun k ↦ by
      rw [← limitInclusion_stepInclusion K hpos hmono hsup (Nat.le_add_right m k) f]
      exact norm_limitInclusion_apply_le K hpos hmono hsup (m + k) _)

/-- Continuous linear point-evaluation functional at `x : X` on `InductiveKernelUnion`. -/
def evalUnionPointCLM (x : X) :
    InductiveKernelUnion K hpos hmono →L[ℂ] ℂ := by
  let Sx : ℝ := max 0 (hsup x).choose
  have hSx : ∀ n, (K n x x).re ≤ Sx := fun n ↦
    ((hsup x).choose_spec ⟨n, rfl⟩).trans (le_max_right _ _)
  exact LinearMap.mkContinuous
    { toFun := fun u ↦ u x
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    √Sx fun u ↦ by
      obtain ⟨m, f, hf⟩ := Set.mem_iUnion.mp u.val.2
      have hf' : ⇑f = ⇑u := hf
      have hbound (k : ℕ) :
          ‖u x‖ ≤ √Sx * ‖stepInclusion K hpos hmono (Nat.le_add_right m k) f‖ := by
        let fk := stepInclusion K hpos hmono (Nat.le_add_right m k) f
        have hfkx : fk x = u x := by simp [fk, congrFun hf' x]
        rw [← hfkx, ← inner_reproducingVec (K (m + k)) (hpos (m + k)) x fk]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg fk))
        rw [← Real.sqrt_sq (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
          inner_reproducingVec_self, RCLike.re_to_complex]
        exact Real.sqrt_le_sqrt (hSx (m + k))
      have hlim := ge_of_tendsto
        ((tendsto_norm_stepInclusion_add K hpos hmono f).const_mul √Sx)
        (Eventually.of_forall hbound)
      rwa [← InductiveKernelUnion.limitSeminorm_eq_of_coe_eq hf',
        ← InductiveKernelUnion.norm_eq_limitSeminorm] at hlim

/-- Continuous linear point-evaluation operator `InductiveKernelCompletion →L[ℂ] (X → ℂ)`. -/
def evalInductiveCLM : InductiveKernelCompletion K hpos hmono →L[ℂ] (X → ℂ) :=
  ContinuousLinearMap.pi fun x : X ↦ (evalUnionPointCLM K hpos hmono hsup x).fromCompletion

/-- Definitional unfolding of `evalInductiveCLM`. -/
theorem evalInductiveCLM_def :
    evalInductiveCLM K hpos hmono hsup =
      ContinuousLinearMap.pi fun x : X ↦
        (evalUnionPointCLM K hpos hmono hsup x).fromCompletion := by rfl

/-- On elements coerced from `InductiveKernelUnion`, `evalInductiveCLM` recovers evaluation. -/
@[simp, grind =]
theorem evalInductiveCLM_coe (u : InductiveKernelUnion K hpos hmono) (x : X) :
    evalInductiveCLM K hpos hmono hsup (u : InductiveKernelCompletion K hpos hmono) x = u x := by
  simp [evalInductiveCLM, evalUnionPointCLM]

/-- Closed nullspace `N_0 = \ker(\mathrm{evalInductiveCLM})` of abstract completion vectors whose
pointwise evaluations vanish identically on `X`. -/
def zeroEvalSubspace : Submodule ℂ (InductiveKernelCompletion K hpos hmono) :=
  LinearMap.ker (evalInductiveCLM K hpos hmono hsup).toLinearMap

/-- Definitional unfolding of `zeroEvalSubspace`. -/
theorem zeroEvalSubspace_def :
    zeroEvalSubspace K hpos hmono hsup =
      LinearMap.ker (evalInductiveCLM K hpos hmono hsup).toLinearMap := by rfl

/-- Membership in `zeroEvalSubspace` means vanishing of `evalInductiveCLM` at every `x : X`. -/
@[simp, grind =]
theorem mem_zeroEvalSubspace_iff {w : InductiveKernelCompletion K hpos hmono} :
    w ∈ zeroEvalSubspace K hpos hmono hsup ↔
      ∀ x : X, evalInductiveCLM K hpos hmono hsup w x = 0 := by
  simp [zeroEvalSubspace, LinearMap.mem_ker, funext_iff]

/-- `zeroEvalSubspace` is closed in `InductiveKernelCompletion`. -/
instance instIsClosedZeroEvalSubspace :
    IsClosed (zeroEvalSubspace K hpos hmono hsup :
      Set (InductiveKernelCompletion K hpos hmono)) :=
  (evalInductiveCLM K hpos hmono hsup).isClosed_ker

/-- Reproducing kernel Hilbert space structure on `InductiveKernelCompletion ⧸ zeroEvalSubspace`. -/
instance instRKHSInductiveQuotient :
    RKHS ℂ (InductiveKernelCompletion K hpos hmono ⧸ zeroEvalSubspace K hpos hmono hsup) X ℂ where
  coeCLM := (zeroEvalSubspace K hpos hmono hsup).liftQL
    (evalInductiveCLM K hpos hmono hsup) (by rw [zeroEvalSubspace_def])
  coeCLM_injective := fun _ _ hfg ↦ by
    refine (Function.Injective.eq_iff ?_).mp hfg
    change Function.Injective ⇑((zeroEvalSubspace K hpos hmono hsup).liftQ
      (evalInductiveCLM K hpos hmono hsup).toLinearMap _)
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (by rw [zeroEvalSubspace_def])

@[simp]
theorem inductiveQuotient_mk_apply (w : InductiveKernelCompletion K hpos hmono) (x : X) :
    (Submodule.Quotient.mk w :
      InductiveKernelCompletion K hpos hmono ⧸ zeroEvalSubspace K hpos hmono hsup) x =
      evalInductiveCLM K hpos hmono hsup w x := by
  change ((zeroEvalSubspace K hpos hmono hsup).liftQL (evalInductiveCLM K hpos hmono hsup)
    (by rw [zeroEvalSubspace_def]) (Submodule.Quotient.mk w)) x = _
  simp

private def unionToLimitCLM :
    InductiveKernelUnion K hpos hmono →L[ℂ]
      KernelRKHS (monotoneLimitKernel K hpos hmono hsup)
        (isPosDefKernel_monotoneLimitKernel K hpos hmono hsup) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        limitInclusion K hpos hmono hsup
          (Set.mem_iUnion.mp u.val.2).choose
          (Set.mem_iUnion.mp u.val.2).choose_spec.choose
      map_add' := fun u v ↦ RKHS.ext fun x ↦ by
        have hu : (Set.mem_iUnion.mp u.val.2).choose_spec.choose x = u x :=
          congrFun (Set.mem_iUnion.mp u.val.2).choose_spec.choose_spec x
        have hv : (Set.mem_iUnion.mp v.val.2).choose_spec.choose x = v x :=
          congrFun (Set.mem_iUnion.mp v.val.2).choose_spec.choose_spec x
        have huv : (Set.mem_iUnion.mp (u + v).val.2).choose_spec.choose x = (u + v) x :=
          congrFun (Set.mem_iUnion.mp (u + v).val.2).choose_spec.choose_spec x
        simp [hu, hv, huv]
      map_smul' := fun c u ↦ RKHS.ext fun x ↦ by
        have hu : (Set.mem_iUnion.mp u.val.2).choose_spec.choose x = u x :=
          congrFun (Set.mem_iUnion.mp u.val.2).choose_spec.choose_spec x
        have hcu : (Set.mem_iUnion.mp (c • u).val.2).choose_spec.choose x = (c • u) x :=
          congrFun (Set.mem_iUnion.mp (c • u).val.2).choose_spec.choose_spec x
        simp [hu, hcu] }
    1 fun u ↦ by
      rw [one_mul, InductiveKernelUnion.norm_eq_limitSeminorm]
      exact norm_limitInclusion_le_inductiveLimitNorm K hpos hmono hsup _

private lemma completionToLimitCLM_apply_eval (w : InductiveKernelCompletion K hpos hmono)
    (x : X) :
    (unionToLimitCLM K hpos hmono hsup).fromCompletion w x =
      evalInductiveCLM K hpos hmono hsup w x := by
  have hc₁ : Continuous fun z : InductiveKernelCompletion K hpos hmono ↦
      (unionToLimitCLM K hpos hmono hsup).fromCompletion z x :=
    (((RKHS.eval _ x).continuous.comp
      (unionToLimitCLM K hpos hmono hsup).fromCompletion.continuous)).congr fun _ ↦ by simp
  have hc₂ : Continuous fun z : InductiveKernelCompletion K hpos hmono ↦
      evalInductiveCLM K hpos hmono hsup z x :=
    (ContinuousLinearMap.proj (R := ℂ) x).continuous.comp
      (evalInductiveCLM K hpos hmono hsup).continuous
  refine UniformSpace.Completion.induction_on w (isClosed_eq hc₁ hc₂) fun u ↦ ?_
  simp only [ContinuousLinearMap.fromCompletion_apply_coe, evalInductiveCLM_coe]
  change limitInclusion K hpos hmono hsup _ _ x = u x
  rw [limitInclusion_apply_eval]
  exact congrFun (Set.mem_iUnion.mp u.val.2).choose_spec.choose_spec x

private theorem scalarKernel_inductiveQuotient_eq (x y : X) :
    scalarKernel
        (InductiveKernelCompletion K hpos hmono ⧸ zeroEvalSubspace K hpos hmono hsup) x y =
      monotoneLimitKernel K hpos hmono hsup x y := by
  let Q := InductiveKernelCompletion K hpos hmono ⧸ zeroEvalSubspace K hpos hmono hsup
  let L := scalarKernel Q
  have hKn_le_L : ∀ m : ℕ, KernelLoewnerLe (K m) L := fun m ↦ by
    let complCLM : InductiveKernelUnion K hpos hmono →L[ℂ]
        InductiveKernelCompletion K hpos hmono := UniformSpace.Completion.toComplL
    let ι : KernelRKHS (K m) (hpos m) →L[ℂ] Q :=
      (zeroEvalSubspace K hpos hmono hsup).mkQL.comp
        (complCLM.comp
          (InductiveKernelUnion.ofStageCLM (K := K) (hpos := hpos) (hmono := hmono) m))
    have hι_norm : ‖ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul]
      dsimp only [ι, complCLM, ContinuousLinearMap.coe_comp, Function.comp_apply]
      refine (Submodule.Quotient.norm_mk_le _ _).trans ?_
      rw [UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe,
        InductiveKernelUnion.ofStageCLM_apply, InductiveKernelUnion.norm_ofStage]
      exact inductiveLimitNorm_le_norm K hpos hmono f
    have hpsd := (RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef zero_le_one).mp
      ⟨ι, fun f a ↦ by dsimp only [Q, ι, complCLM]; simp, hι_norm⟩
    simp only [map_one, one_pow, one_smul] at hpsd
    rwa [scalar_rkhs_kernel_eq_op (H := Q),
      rkhs_kernel_eq_op (K m) (hpos m), op_sub_posSemidef_iff] at hpsd
  have hKinf_le_L : KernelLoewnerLe (monotoneLimitKernel K hpos hmono hsup) L :=
    kernelLoewnerLe_iff.mpr <| isPosDefKernel_iff.mpr <|
      Matrix.PosSemidef.of_forall_tendsto (K := fun m ↦ L - K m)
        (fun m ↦ isPosDefKernel_iff.mp (kernelLoewnerLe_iff.mp (hKn_le_L m))) fun a b ↦
          tendsto_const_nhds.sub (tendsto_monotoneLimitKernel K hpos hmono hsup a b)
  have hL_le_Kinf : KernelLoewnerLe L (monotoneLimitKernel K hpos hmono hsup) := by
    let Φ := (unionToLimitCLM K hpos hmono hsup).fromCompletion
    have hΦ_norm : ∀ w, ‖Φ w‖ ≤ ‖w‖ := fun w ↦
      UniformSpace.Completion.induction_on w (isClosed_le Φ.continuous.norm continuous_norm)
        fun u ↦ by
          rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
          exact ((unionToLimitCLM K hpos hmono hsup).le_opNorm u).trans
            (mul_le_of_le_one_left (norm_nonneg u)
              (LinearMap.mkContinuous_norm_le _ zero_le_one _))
    have hker_le : zeroEvalSubspace K hpos hmono hsup ≤ LinearMap.ker Φ.toLinearMap := fun w hw ↦
      LinearMap.mem_ker.mpr <| RKHS.ext fun a ↦ by
        have hwa := (mem_zeroEvalSubspace_iff K hpos hmono hsup).mp hw a
        simp only [ContinuousLinearMap.coe_coe, Φ, completionToLimitCLM_apply_eval, hwa,
          RKHS.coe_zero, Pi.zero_apply]
    let Θ : Q →L[ℂ] KernelRKHS (monotoneLimitKernel K hpos hmono hsup)
        (isPosDefKernel_monotoneLimitKernel K hpos hmono hsup) :=
      (zeroEvalSubspace K hpos hmono hsup).liftQL Φ hker_le
    have hΘ_eval : ∀ q a, Θ q a = q a := by
      rintro ⟨w⟩ a; exact completionToLimitCLM_apply_eval K hpos hmono hsup w a
    have hΘ_norm : ‖Θ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
      rw [one_mul]
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      let N := zeroEvalSubspace K hpos hmono hsup
      let p := Nᗮ.starProjection w
      have hmk : (Submodule.Quotient.mk w : Q) = Submodule.Quotient.mk p := by
        rw [Submodule.Quotient.eq]
        have hmem := Nᗮ.sub_starProjection_mem_orthogonal w
        rwa [Submodule.orthogonal_orthogonal] at hmem
      rw [norm_quotient_mk_eq_norm_starProjection N w, hmk]
      exact hΦ_norm p
    have hpsd := (RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef zero_le_one).mp
      ⟨Θ, hΘ_eval, hΘ_norm⟩
    simp only [map_one, one_pow, one_smul] at hpsd
    rwa [rkhs_kernel_eq_op _ _, scalar_rkhs_kernel_eq_op (H := Q), op_sub_posSemidef_iff] at hpsd
  exact congrFun (congrFun (KernelLoewnerLe.antisymm hL_le_Kinf hKinf_le_L) x) y

/-- **Aronszajn's monotone-limit quotient theorem (part 1)**: the quotient of
`InductiveKernelCompletion` by `zeroEvalSubspace` is evaluation-preservingly linearly isometric
to `KernelRKHS (monotoneLimitKernel K hpos hmono hsup) _`. -/
def inductiveQuotientEquivLimitRKHS :
    (InductiveKernelCompletion K hpos hmono ⧸ zeroEvalSubspace K hpos hmono hsup) ≃ₗᵢ[ℂ]
      KernelRKHS (monotoneLimitKernel K hpos hmono hsup)
        (isPosDefKernel_monotoneLimitKernel K hpos hmono hsup) :=
  rkhsEquivKernelRKHS (monotoneLimitKernel K hpos hmono hsup)
    (isPosDefKernel_monotoneLimitKernel K hpos hmono hsup)
    (scalarKernel_inductiveQuotient_eq K hpos hmono hsup)

/-- `inductiveQuotientEquivLimitRKHS` preserves pointwise function evaluation. -/
@[simp, grind =]
theorem inductiveQuotientEquivLimitRKHS_apply_eval
    (q : InductiveKernelCompletion K hpos hmono ⧸ zeroEvalSubspace K hpos hmono hsup) (x : X) :
    inductiveQuotientEquivLimitRKHS K hpos hmono hsup q x = q x :=
  rkhsEquivKernelRKHS_apply_eval _ _ _ q x

/-- `inductiveQuotientEquivLimitRKHS.symm` preserves pointwise function evaluation. -/
@[simp, grind =]
theorem inductiveQuotientEquivLimitRKHS_symm_apply_eval
    (f : KernelRKHS (monotoneLimitKernel K hpos hmono hsup)
      (isPosDefKernel_monotoneLimitKernel K hpos hmono hsup)) (x : X) :
    (inductiveQuotientEquivLimitRKHS K hpos hmono hsup).symm f x = f x :=
  rkhsEquivKernelRKHS_symm_apply_eval _ _ _ f x

/-- **Aronszajn's monotone-limit quotient theorem (part 2 — sharp isometric criterion)**:
`‖limitInclusion m f‖ = inductiveLimitNorm f` holds for every stage `m` and every
`f : KernelRKHS (K m) (hpos m)` if and only if `zeroEvalSubspace = ⊥`. -/
theorem forall_norm_limitInclusion_eq_iff_zeroEvalSubspace_eq_bot :
    (∀ (m : ℕ) (f : KernelRKHS (K m) (hpos m)),
        ‖limitInclusion K hpos hmono hsup m f‖ = inductiveLimitNorm K hpos hmono f) ↔
      zeroEvalSubspace K hpos hmono hsup = ⊥ := by
  let N := zeroEvalSubspace K hpos hmono hsup
  let U := inductiveQuotientEquivLimitRKHS K hpos hmono hsup
  have hnorm_proj (m : ℕ) (f : KernelRKHS (K m) (hpos m)) :
      ‖limitInclusion K hpos hmono hsup m f‖ =
        ‖Nᗮ.starProjection
          (InductiveKernelUnion.ofStage (K := K) (hpos := hpos) (hmono := hmono) m f :
            InductiveKernelCompletion K hpos hmono)‖ := by
    let w : InductiveKernelCompletion K hpos hmono :=
      InductiveKernelUnion.ofStage (K := K) (hpos := hpos) (hmono := hmono) m f
    have hU : U (Submodule.Quotient.mk w) = limitInclusion K hpos hmono hsup m f :=
      RKHS.ext fun x ↦ by simp [U, w]
    rw [← hU, U.norm_map, norm_quotient_mk_eq_norm_starProjection N w]
  constructor
  · intro hall
    have hmem_coe : ∀ u : InductiveKernelUnion K hpos hmono,
        (u : InductiveKernelCompletion K hpos hmono) ∈ Nᗮ := fun u ↦ by
      obtain ⟨m, f, hf⟩ := Set.mem_iUnion.mp u.val.2
      have hu_eq : u = InductiveKernelUnion.ofStage m f :=
        InductiveKernelUnion.ext fun x ↦ (congrFun hf x).symm
      rw [hu_eq, Nᗮ.mem_iff_norm_starProjection, ← hnorm_proj m f, hall m f,
        UniformSpace.Completion.norm_coe, InductiveKernelUnion.norm_ofStage]
    have htop : Nᗮ = ⊤ := eq_top_iff.mpr fun w _ ↦
      UniformSpace.Completion.induction_on w N.isClosed_orthogonal hmem_coe
    calc N = Nᗮᗮ := N.orthogonal_orthogonal.symm
      _ = (⊤ : Submodule ℂ (InductiveKernelCompletion K hpos hmono))ᗮ := by rw [htop]
      _ = ⊥ := Submodule.top_orthogonal_eq_bot
  · intro hbot m f
    let w : InductiveKernelCompletion K hpos hmono :=
      InductiveKernelUnion.ofStage (K := K) (hpos := hpos) (hmono := hmono) m f
    have hw_mem : w ∈ Nᗮ := by
      dsimp only [N]; rw [hbot, Submodule.bot_orthogonal_eq_top]; trivial
    rw [hnorm_proj m f, Nᗮ.starProjection_eq_self_iff.mpr hw_mem,
      UniformSpace.Completion.norm_coe, InductiveKernelUnion.norm_ofStage]

end MonotoneLimit

/-! ### 4. Separable counterexample for strict norm drop in monotone kernel limits -/

section MonotoneLimitCounterexample

private def normDropBaseFun : ℕ → ℂ
  | 0 => 0
  | x + 1 => ((√2)⁻¹ : ℂ) ^ (x + 1)

private def normDropSpike (k x : ℕ) : ℂ := if x = k + 1 then 1 else 0

private def normDropTailKernel (x y : ℕ) : ℂ := if x = y ∧ x ≠ 0 then 1 else 0

private def normDropSeqKernel (n x y : ℕ) : ℂ :=
  normDropBaseFun x * conj (normDropBaseFun y) +
    ∑ k ∈ Finset.range n, normDropSpike k x * conj (normDropSpike k y)

private def normDropStageFrame (n : ℕ) : Fin (n + 1) → ℕ → ℂ :=
  Fin.cases normDropBaseFun (fun k ↦ normDropSpike k.1)

private lemma hasSum_normDropSpike (x y : ℕ) :
    HasSum (fun k : ℕ ↦ normDropSpike k x * conj (normDropSpike k y))
      (normDropTailKernel x y) := by
  by_cases hxy : x = y ∧ x ≠ 0
  · simp only [normDropTailKernel, hxy]
    obtain ⟨rfl, hx0⟩ := hxy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
    refine (hasSum_single m fun k hkm ↦ ?_).trans_eq (by simp [normDropSpike])
    simp [normDropSpike, Ne.symm hkm]
  · simp only [normDropTailKernel, hxy, ↓reduceIte]
    refine (hasSum_zero (α := ℂ)).congr_fun fun k ↦ ?_
    by_cases hxk : x = k + 1
    · simp [normDropSpike, show y ≠ k + 1 from fun hyk ↦ hxy ⟨hxk.trans hyk.symm, by omega⟩]
    · simp [normDropSpike, hxk]

private lemma hasSum_normDropStageFrame (n x y : ℕ) :
    HasSum (fun i : Fin (n + 1) ↦ normDropStageFrame n i x * conj (normDropStageFrame n i y))
      (normDropSeqKernel n x y) := by
  have heq : (∑ i : Fin (n + 1), normDropStageFrame n i x * conj (normDropStageFrame n i y)) =
      normDropSeqKernel n x y := by
    rw [Fin.sum_univ_succ, normDropStageFrame, Fin.cases_zero]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun k ↦ normDropSpike k x * conj (normDropSpike k y)) n
  exact heq ▸ hasSum_fintype _

private lemma isPosDefKernel_normDropSeqKernel (n : ℕ) :
    IsPosDefKernel (normDropSeqKernel n) :=
  isPosDefKernel_of_hasSum_mul_conj (hasSum_normDropStageFrame n)

private lemma injective_l2SynthesisMap_normDropStageFrame (n : ℕ) :
    Function.Injective (l2SynthesisMap (normDropStageFrame n)) := by
  intro c₁ c₂ hc
  let d : Fin (n + 1) → ℂ := fun i ↦ (c₁ : Fin (n + 1) → ℂ) i - (c₂ : Fin (n + 1) → ℂ) i
  have hsub : ∀ x : ℕ, ∑ i : Fin (n + 1), d i * normDropStageFrame n i x = 0 := fun x ↦ by
    have hx := congrFun hc x
    simp only [l2SynthesisMap_apply, tsum_fintype] at hx
    simpa only [d, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hx
  have hd0 : d 0 = 0 := by
    have htop := hsub (n + 1)
    rw [Fin.sum_univ_succ, normDropStageFrame, Fin.cases_zero] at htop
    have htail : ∑ j : Fin n, d j.succ * normDropStageFrame n j.succ (n + 1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp [normDropStageFrame, Fin.cases_succ, normDropSpike, show n ≠ j.1 by omega]
    rw [htail, add_zero] at htop
    exact (mul_eq_zero.mp htop).resolve_right
      (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))))
  refine lp.ext (funext fun i ↦ Fin.cases (sub_eq_zero.mp hd0) (fun k ↦ ?_) i)
  have hk := hsub (k.1 + 1)
  rw [Fin.sum_univ_succ, normDropStageFrame, Fin.cases_zero, hd0, zero_mul, zero_add,
    Finset.sum_eq_single k] at hk
  · simp only [normDropStageFrame, Fin.cases_succ, normDropSpike, ↓reduceIte, mul_one] at hk
    exact sub_eq_zero.mp hk
  · intro j _ hjk
    simp [normDropStageFrame, Fin.cases_succ, normDropSpike,
      show k.1 ≠ j.1 from fun h ↦ hjk (Fin.ext h.symm)]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

private lemma kernelLoewnerLe_normDropSeqKernel (n : ℕ) :
    KernelLoewnerLe (normDropSeqKernel n) (normDropSeqKernel (n + 1)) := by
  rw [kernelLoewnerLe_iff]
  have hdiff : normDropSeqKernel (n + 1) - normDropSeqKernel n =
      fun x y ↦ normDropSpike n x * conj (normDropSpike n y) := by
    ext x y; simp [normDropSeqKernel, Finset.sum_range_succ]
  rw [hdiff]
  exact isPosDefKernel_of_hasSum_mul_conj (F := fun (_ : Unit) ↦ normDropSpike n) fun x y ↦ by
    simpa only [Fintype.univ_punit, Finset.sum_singleton] using
      hasSum_fintype fun _ : Unit ↦ normDropSpike n x * conj (normDropSpike n y)

private lemma bddAbove_normDropSeqKernel_diag (x : ℕ) :
    BddAbove (Set.range fun n ↦ (normDropSeqKernel n x x).re) := by
  have ht := Complex.reCLM.continuous.continuousAt.tendsto.comp
    ((hasSum_normDropSpike x x).tendsto_sum_nat.const_add
      (normDropBaseFun x * conj (normDropBaseFun x)))
  exact ht.bddAbove_range

/-- **Compiled-source discrepancy counterexample for monotone kernel limits**: on `X = ℕ`,
`K_n(x, y) = g_0(x) \overline{g_0(y)} + ∑_{k < n} h_k(x) \overline{h_k(y)}` with
`g_0(0) = 0`, `g_0(x + 1) = (√2)⁻¹ ^ (x + 1)` and `h_k(x) = δ_{x, k + 1}` is a Loewner-monotone
sequence of positive-definite kernels with uniformly bounded diagonal such that every
`\mathscr{H}_{K_n}` and `\mathscr{H}_{\tilde{K}}` is separable, `g_0` lifts to
`f_0 ∈ \mathscr{H}_{K_0}` with `‖f_0‖_{\mathscr{H}_{K_n}} = 1` for all `n : ℕ` (so
`\lim_{n → ∞} ‖f_0‖_{\mathscr{H}_{K_n}} = 1` and `zeroEvalSubspace ≠ ⊥`), yet
`‖f_0‖_{\mathscr{H}_{\tilde{K}}} = (√2)⁻¹ < 1`. -/
theorem exists_monotone_posDefKernel_limit_norm_lt :
    ∃ (K : ℕ → ℕ → ℕ → ℂ)
      (hpos : ∀ n, IsPosDefKernel (K n))
      (hmono : ∀ n, KernelLoewnerLe (K n) (K (n + 1)))
      (hsup : ∀ x : ℕ, BddAbove (Set.range fun n ↦ (K n x x).re))
      (f₀ : KernelRKHS (K 0) (hpos 0)),
      (∀ n, TopologicalSpace.SeparableSpace (KernelRKHS (K n) (hpos n))) ∧
      TopologicalSpace.SeparableSpace
        (KernelRKHS (monotoneLimitKernel K hpos hmono hsup)
          (isPosDefKernel_monotoneLimitKernel K hpos hmono hsup)) ∧
      (∀ n, ‖stepInclusion K hpos hmono (Nat.zero_le n) f₀‖ = 1) ∧
      inductiveLimitNorm K hpos hmono f₀ = 1 ∧
      ‖limitInclusion K hpos hmono hsup 0 f₀‖ = (√2)⁻¹ ∧
      ‖limitInclusion K hpos hmono hsup 0 f₀‖ < 1 ∧
      zeroEvalSubspace K hpos hmono hsup ≠ ⊥ := by
  let K := normDropSeqKernel
  let hpos := isPosDefKernel_normDropSeqKernel
  let hmono := kernelLoewnerLe_normDropSeqKernel
  let hsup := bddAbove_normDropSeqKernel_diag
  have hb_stage (n : ℕ) :
      ∃ b : HilbertBasis (Fin (n + 1)) ℂ (KernelRKHS (K n) (hpos n)),
        ∀ i x, b i x = normDropStageFrame n i x :=
    (exists_hilbertBasis_kernelRKHS_iff_of_hasSum
      (hasSum_normDropStageFrame n) (hpos n)).2.mpr
      (injective_l2SynthesisMap_normDropStageFrame n)
  let f₀ : KernelRKHS (K 0) (hpos 0) := (hb_stage 0).choose 0
  have hf₀_eval : ∀ x, f₀ x = normDropBaseFun x := fun x ↦ (hb_stage 0).choose_spec 0 x
  have hstep_norm : ∀ n, ‖stepInclusion K hpos hmono (Nat.zero_le n) f₀‖ = 1 := fun n ↦ by
    let bₙ := (hb_stage n).choose
    have heq : stepInclusion K hpos hmono (Nat.zero_le n) f₀ = bₙ 0 :=
      RKHS.ext fun x ↦ by rw [stepInclusion_apply_eval, hf₀_eval, (hb_stage n).choose_spec 0 x]; rfl
    rw [heq]; exact bₙ.orthonormal.1 0
  have hind_norm : inductiveLimitNorm K hpos hmono f₀ = 1 :=
    tendsto_nhds_unique (tendsto_norm_stepInclusion_add K hpos hmono f₀)
      (tendsto_const_nhds.congr fun k ↦ by
        have heq : stepInclusion K hpos hmono (Nat.le_add_right 0 k) f₀ =
            stepInclusion K hpos hmono (Nat.zero_le (0 + k)) f₀ := RKHS.ext fun _ ↦ by simp
        rw [heq, hstep_norm])
  have hsep_stage : ∀ n, TopologicalSpace.SeparableSpace (KernelRKHS (K n) (hpos n)) := fun n ↦ by
    let Fpad : ℕ → ℕ → ℂ := fun i x ↦ if h : i < n + 1 then normDropStageFrame n ⟨i, h⟩ x else 0
    have hFpad : ∀ x y, HasSum (fun i ↦ Fpad i x * conj (Fpad i y)) (K n x y) := fun x y ↦ by
      have hfin : ∑ i ∈ Finset.range (n + 1), Fpad i x * conj (Fpad i y) = K n x y := by
        dsimp only [K]
        rw [← (hasSum_normDropStageFrame n x y).tsum_eq, tsum_fintype,
          ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [Fpad, i.2, ↓reduceDIte]
      exact hfin ▸ hasSum_sum_of_ne_finset_zero fun i hi ↦ by
        have hge : ¬ i < n + 1 := fun hlt ↦ hi (Finset.mem_range.mpr hlt)
        simp only [Fpad, hge, ↓reduceDIte, zero_mul]
    exact separableSpace_of_isParsevalFrame_nat
      (isParsevalFrame_liftedParsevalFrame Fpad (K n) hFpad (hpos n))
  let Kinf := monotoneLimitKernel K hpos hmono hsup
  let hKinf := isPosDefKernel_monotoneLimitKernel K hpos hmono hsup
  have hKinf_eq : ∀ x y, Kinf x y =
      normDropBaseFun x * conj (normDropBaseFun y) + normDropTailKernel x y :=
    fun x y ↦ tendsto_nhds_unique (tendsto_monotoneLimitKernel K hpos hmono hsup x y)
      ((hasSum_normDropSpike x y).tendsto_sum_nat.const_add _)
  let hΔ_pos : IsPosDefKernel normDropTailKernel :=
    isPosDefKernel_of_hasSum_mul_conj hasSum_normDropSpike
  have hsep_inf : TopologicalSpace.SeparableSpace (KernelRKHS Kinf hKinf) := by
    let Finf : ℕ → ℕ → ℂ | 0 => normDropBaseFun | k + 1 => normDropSpike k
    have hFinf : ∀ x y, HasSum (fun i ↦ Finf i x * conj (Finf i y)) (Kinf x y) := fun x y ↦ by
      rw [hKinf_eq x y, ← hasSum_nat_add_iff' 1, Finset.sum_range_one]
      simpa [Finf] using hasSum_normDropSpike x y
    exact separableSpace_of_isParsevalFrame_nat
      (isParsevalFrame_liftedParsevalFrame Finf Kinf hFinf hKinf)
  have hinj_Δ : Function.Injective (l2SynthesisMap normDropSpike) := fun c₁ c₂ hc ↦
    lp.ext <| funext fun k ↦ by
      have hk := congrFun hc (k + 1)
      have hs (c : lp (fun _ : ℕ ↦ ℂ) 2) :
          (∑' j : ℕ, c j * normDropSpike j (k + 1)) = c k := by
        rw [tsum_eq_single k]; · simp [normDropSpike]
        · intro j hjk; simp [normDropSpike, Ne.symm hjk]
      simpa only [l2SynthesisMap_apply, hs] using hk
  obtain ⟨bΔ, hbΔ⟩ :=
    (exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum hasSum_normDropSpike hΔ_pos).2.mpr hinj_Δ
  have hsq2 : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcoeff_sum : HasSum (fun k : ℕ ↦ ‖(((√2)⁻¹ : ℂ) ^ (k + 1))‖ ^ 2) 1 := by
    have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) 1 := by
      convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (1 / 2 : ℝ) using 1
      norm_num
    refine hgeom.congr_fun fun k ↦ ?_
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), ← pow_mul, mul_comm (k + 1) 2, pow_mul, hsq2, pow_succ']
  let cΔ : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨fun k ↦ ((√2)⁻¹ : ℂ) ^ (k + 1),
      memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hcoeff_sum.summable)⟩
  let wΔ : KernelRKHS normDropTailKernel hΔ_pos := bΔ.repr.symm cΔ
  have hwΔ_norm : ‖wΔ‖ = 1 := by
    rw [bΔ.repr.symm.norm_map]
    have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) cΔ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
    have hts : (∑' i : ℕ, ‖cΔ i‖ ^ 2) = 1 := hcoeff_sum.tsum_eq
    have hlp' : ‖cΔ‖ ^ 2 = 1 ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg cΔ) zero_le_one).mp hlp'
  have hwΔ_eval : ∀ x : ℕ, wΔ x = normDropBaseFun x := fun x ↦ by
    have heval := (RKHS.eval (KernelRKHS normDropTailKernel hΔ_pos) x).hasSum (bΔ.hasSum_repr wΔ)
    rw [show bΔ.repr wΔ = cΔ from bΔ.repr.apply_symm_apply cΔ] at heval
    simp only [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul] at heval
    rcases x with _ | m
    · exact heval.unique ((hasSum_zero (α := ℂ)).congr_fun fun k ↦ by
        simp [hbΔ k 0, normDropSpike])
    · refine heval.unique ((hasSum_single m fun k hkm ↦ ?_).trans_eq ?_)
      · simp [hbΔ k (m + 1), normDropSpike, Ne.symm hkm]
      · simp [hbΔ m (m + 1), normDropSpike, cΔ, normDropBaseFun]
  have hpsd_sub {M : ℕ → ℕ → ℂ} (hM : IsPosDefKernel M) (v : KernelRKHS M hM)
      (hv : ⇑v = normDropBaseFun) (r : ℝ) (hr : 0 ≤ r) :
      IsPosDefKernel (fun x y ↦ ((r : ℂ) ^ 2) * M x y -
        normDropBaseFun x * conj (normDropBaseFun y)) ↔ ‖v‖ ≤ r := by
    have h1 := Set.ext_iff.mp (RKHS.setOf_posSemidef_smul_kernel_sub_outerKernel v) r
    simp only [Set.mem_ofPred_eq, Set.mem_Ici] at h1
    rw [← h1, and_iff_right hr, rkhs_kernel_eq_op M hM, hv, outerKernel_eq_op,
      ← posSemidef_op_iff]
    refine iff_of_eq (congrArg Matrix.PosSemidef ?_)
    exact Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp [TauCeti.positiveDefiniteKernelOperator_apply, sub_mul, mul_assoc]
  let f_inf := limitInclusion K hpos hmono hsup 0 f₀
  have hfinf_eval : ⇑f_inf = normDropBaseFun := funext fun x ↦ by simp [f_inf, hf₀_eval]
  have hsq2C : (((√2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, hsq2]; push_cast; rfl
  have hnorm_le : ‖f_inf‖ ≤ (√2)⁻¹ := by
    refine (hpsd_sub hKinf f_inf hfinf_eval (√2)⁻¹ (by positivity)).mp ?_
    have hsmul := (isPosDefKernel_iff.mp ((hpsd_sub hΔ_pos wΔ (funext hwΔ_eval) 1
      zero_le_one).mpr hwΔ_norm.le)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hmat : ((1 / 2 : ℝ) • fun x y ↦ ((1 : ℝ) : ℂ) ^ 2 * normDropTailKernel x y -
        normDropBaseFun x * conj (normDropBaseFun y)) =
        fun x y ↦ (((√2)⁻¹ : ℝ) : ℂ) ^ 2 * Kinf x y -
          normDropBaseFun x * conj (normDropBaseFun y) := by
      ext x y
      simp only [Pi.smul_apply, Complex.real_smul]
      rw [hsq2C, hKinf_eq x y]
      push_cast; ring
    exact isPosDefKernel_iff.mpr (Eq.mp (congrArg Matrix.PosSemidef hmat) hsmul)
  have hnorm_ge : (√2)⁻¹ ≤ ‖f_inf‖ := by
    let c := ‖f_inf‖
    have hc_nonneg : 0 ≤ c := norm_nonneg f_inf
    have h1mc_pos : 0 < 1 - c ^ 2 := by
      have : c ^ 2 ≤ (√2)⁻¹ ^ 2 := pow_le_pow_left₀ hc_nonneg hnorm_le 2
      linarith [hsq2]
    have hc_psd := isPosDefKernel_iff.mp
      ((hpsd_sub hKinf f_inf hfinf_eval c hc_nonneg).mpr le_rfl)
    let r : ℝ := c / √(1 - c ^ 2)
    have hr_sqC : ((r : ℂ) ^ 2) = ((c : ℂ) ^ 2) / (1 - (c : ℂ) ^ 2) := by
      have hr_sq : r ^ 2 = c ^ 2 / (1 - c ^ 2) := by rw [div_pow, Real.sq_sqrt h1mc_pos.le]
      rw [← Complex.ofReal_pow, hr_sq]; push_cast; rfl
    have hr_psd : IsPosDefKernel (fun x y ↦ ((r : ℂ) ^ 2) * normDropTailKernel x y -
        normDropBaseFun x * conj (normDropBaseFun y)) := by
      have hscale := hc_psd.smul (inv_nonneg.mpr h1mc_pos.le)
      have hmat : (((1 - c ^ 2)⁻¹ : ℝ) • fun x y ↦
          ((c : ℂ) ^ 2) * Kinf x y - normDropBaseFun x * conj (normDropBaseFun y)) =
          fun x y ↦ ((r : ℂ) ^ 2) * normDropTailKernel x y -
            normDropBaseFun x * conj (normDropBaseFun y) := by
        ext x y
        simp only [Pi.smul_apply, Complex.real_smul]
        rw [hr_sqC, hKinf_eq x y]
        have hne : (1 - (c : ℂ) ^ 2) ≠ 0 := by
          have : ((1 - c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mc_pos.ne'
          simpa using this
        push_cast; field_simp [hne]; ring
      exact isPosDefKernel_iff.mpr (Eq.mp (congrArg Matrix.PosSemidef hmat) hscale)
    have hr_ge : 1 ≤ r := by
      rw [← hwΔ_norm]
      exact (hpsd_sub hΔ_pos wΔ (funext hwΔ_eval) r (by positivity)).mp hr_psd
    have hcsq_ge : 1 / 2 ≤ c ^ 2 := by
      have h1 : 1 ≤ r ^ 2 := by nlinarith
      rw [show r ^ 2 = c ^ 2 / (1 - c ^ 2) by rw [div_pow, Real.sq_sqrt h1mc_pos.le],
        le_div_iff₀ h1mc_pos] at h1
      linarith
    rw [← hsq2] at hcsq_ge
    exact (sq_le_sq₀ (by positivity) hc_nonneg).mp hcsq_ge
  have hfinf_norm : ‖f_inf‖ = (√2)⁻¹ := le_antisymm hnorm_le hnorm_ge
  have hlt_one : ‖f_inf‖ < 1 := by
    rw [hfinf_norm]
    have hgt : (1 : ℝ) < √2 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact inv_lt_one_of_one_lt₀ hgt
  have hne_bot : zeroEvalSubspace K hpos hmono hsup ≠ ⊥ := fun hbot ↦
    hlt_one.ne <| ((forall_norm_limitInclusion_eq_iff_zeroEvalSubspace_eq_bot K hpos hmono
      hsup).mpr hbot 0 f₀).trans hind_norm
  exact ⟨K, hpos, hmono, hsup, f₀, hsep_stage, hsep_inf, hstep_norm, hind_norm,
    hfinf_norm, hlt_one, hne_bot⟩

end MonotoneLimitCounterexample

end Papers.arxiv_2501_11206

end
