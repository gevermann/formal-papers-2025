module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Ren, Peyman Mohajerin Esfahani, Angelos
   Georghiou, "Inverse Optimization via Learning Feasible Regions", arXiv:2505.15025 (v1,
   arXiv:2505.15025v1), https://arxiv.org/abs/2505.15025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Papers.arxiv_2505_15025.HypothesisClass

/-!
# Exact Dualized Reformulations for Linear Objective Functions

Formalizes Section 3.1 (`\label{thm:convex}`, `\eqref{optimization_problems}`,
`\eqref{predictability_problem}`, `\eqref{suboptimality_problem}`) and Appendix B
(`\label{app:proof:reformulation}`, `\label{lemma:reformulation}`) of *Inverse Optimization via
Learning Feasible Regions* (`arXiv:2505.15025v1`):

1. **Linear-objective suboptimality and loss specialization**: `linearSubopt`, `conicPredLoss`,
   `conicSuboptLossWith`, and `conicSuboptLoss`, together with exact equivalence bridges to
   `suboptimalityFn`, `predLoss`, `suboptLoss`, and `empiricalRisk` from `LossFunctions.lean`.
2. **Constraint-level dualization (`\label{lemma:reformulation}`)**: exact primal-dual equivalence
   for `J_θ(x, s) ≤ γ_o` and `J_θ(x + γ, s) ≤ 0` both unconditionally on any nonempty polyhedral
   primitive set (`ProperCone.nonnegOrthant`) and on any compact Slater-regular conic primitive set.
3. **Empirical training risk reformulations (`\label{thm:convex}`)**: exact equality between
   empirical predictability / suboptimality risk minimization (`ermPredOptVal`,
   `ermSuboptOptValWith`) and the single-level bilinear conic programs (`reformPredOptVal`,
   `reformSuboptOptValWith`), instantiated unconditionally on polyhedral primitive sets and on the
   second-order-cone Euclidean unit ball (`thm_convex_socUnitBall`).

## Main declarations

- `Papers.«arxiv-2505.15025».linearSubopt`,
  `Papers.«arxiv-2505.15025».linearSubopt_eq_suboptimalityFn`,
  `Papers.«arxiv-2505.15025».conicPredLoss`,
  `Papers.«arxiv-2505.15025».conicPredLoss_eq_predLoss`,
  `Papers.«arxiv-2505.15025».conicSuboptLossWith`,
  `Papers.«arxiv-2505.15025».conicSuboptLoss`,
  `Papers.«arxiv-2505.15025».conicSuboptLoss_eq_suboptLoss_two`.
- `Papers.«arxiv-2505.15025».suboptGap_reform_polyhedral`,
  `Papers.«arxiv-2505.15025».predSubopt_reform_polyhedral`,
  `Papers.«arxiv-2505.15025».suboptGap_reform_conic`,
  `Papers.«arxiv-2505.15025».predSubopt_reform_conic`.
- `Papers.«arxiv-2505.15025».PredReformFeasible`,
  `Papers.«arxiv-2505.15025».SuboptReformFeasible`,
  `Papers.«arxiv-2505.15025».ermPredLoss`,
  `Papers.«arxiv-2505.15025».ermPredLoss_eq_empiricalRisk`,
  `Papers.«arxiv-2505.15025».ermPredOptVal`,
  `Papers.«arxiv-2505.15025».reformPredOptVal`,
  `Papers.«arxiv-2505.15025».ermSuboptOptValWith`,
  `Papers.«arxiv-2505.15025».reformSuboptOptValWith`.
- `Papers.«arxiv-2505.15025».thm_convex_polyhedral`,
  `Papers.«arxiv-2505.15025».thm_convex_conic`,
  `Papers.«arxiv-2505.15025».thm_convex_socUnitBall`.

## Source correspondence

Anchored to `ICML_2025_CameraReady.tex`:
- Section 3.1 (`\label{thm:convex}`, lines 410–448), equations `(8a)`–`(8b)`
  (`\label{optimization_problems}`, `\label{predictability_problem}`,
  `\label{suboptimality_problem}`): `PredReformFeasible`, `SuboptReformFeasible`,
  `reformPredOptVal`, `reformSuboptOptValWith`, `thm_convex_polyhedral`, `thm_convex_conic`,
  `thm_convex_socUnitBall`.
- Appendix B (`\label{app:proof:reformulation}`, `\label{lemma:reformulation}`, lines 721–811):
  `suboptGap_reform_polyhedral`, `predSubopt_reform_polyhedral`,
  `suboptGap_reform_conic_of_isClosed`, `suboptGap_reform_conic`, `predSubopt_reform_conic`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2505_15025

section Reformulations

/-- Extended-real suboptimality function
`J_θ(x) = ⟪c, x⟫ - inf_{y : g_θ(y) ≤ 0} ⟪c, y⟫` for a known linear objective `y ↦ ⟪c, y⟫`. -/
noncomputable def linearSubopt {n p : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (inner ℝ c x : EReal) -
    sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ (inner ℝ c y : EReal)) ''
      {y | conicConstraint A b Z y ≤ 0})

lemma linearSubopt_def {n p : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (x : EuclideanSpace ℝ (Fin n)) :
    linearSubopt c A b Z x =
      (inner ℝ c x : EReal) -
        sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ (inner ℝ c y : EReal)) ''
          {y | conicConstraint A b Z y ≤ 0}) := rfl

/-- Exact bridge between `linearSubopt` and `suboptimalityFn` on a conic distance constraint. -/
theorem linearSubopt_eq_suboptimalityFn {n p : ℕ} {S : Type*}
    (c : S → EuclideanSpace ℝ (Fin n)) (A : S → Matrix (Fin n) (Fin p) ℝ)
    (b : S → EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (x : EuclideanSpace ℝ (Fin n)) (s : S) :
    linearSubopt (c s) (A s) (b s) Z x =
      suboptimalityFn (fun y s' ↦ inner ℝ (c s') y)
        (fun y s' ↦ conicConstraint (A s') (b s') Z y) x s := rfl

private lemma coe_sub_le_coe_iff_le (r γ : ℝ) (V : EReal) :
    (r : EReal) - V ≤ (γ : EReal) ↔ ((r - γ : ℝ) : EReal) ≤ V := by
  cases V with
  | bot =>
    rw [EReal.coe_sub_bot, top_le_iff, le_bot_iff]
    exact ⟨fun h ↦ absurd h ((EReal.top_ne_coe _).symm), fun h ↦ absurd h (EReal.coe_ne_bot _)⟩
  | top => simp
  | coe v =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

/-- Exact universal characterization of `linearSubopt c A b Z x ≤ (γo : EReal)` whenever `Z` is
nonempty and its affine image `(fun z ↦ matMulCLM A z + b) '' Z` is closed. -/
theorem linearSubopt_le_iff_of_isClosed {n p : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin p) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {Z : Set (EuclideanSpace ℝ (Fin p))} {x : EuclideanSpace ℝ (Fin n)} {γo : ℝ}
    (hZ : Z.Nonempty) (hclosed : IsClosed ((fun z ↦ matMulCLM A z + b) '' Z)) :
    linearSubopt c A b Z x ≤ (γo : EReal) ↔
      ∀ z ∈ Z, inner ℝ c x - γo ≤ inner ℝ c (matMulCLM A z + b) := by
  rw [linearSubopt_def, coe_sub_le_coe_iff_le, le_sInf_iff, Set.forall_mem_image]
  simp only [Set.mem_ofPred_eq, conicConstraint_le_zero_iff_of_isClosed hZ hclosed,
    EReal.coe_le_coe_iff]
  exact ⟨fun h z hz ↦ @h (matMulCLM A z + b) ⟨z, hz, rfl⟩,
    fun h y ⟨z, hz, hy⟩ ↦ hy ▸ h z hz⟩

/-- When `Z` is compact and nonempty, `linearSubopt c A b Z x` equals the real difference
`⟪c, x⟫ - sInf ((inner ℝ c ·) '' {y | conicConstraint A b Z y ≤ 0})`. -/
theorem linearSubopt_eq_coe_real_of_isCompact {n p : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin p) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {Z : Set (EuclideanSpace ℝ (Fin p))} (x : EuclideanSpace ℝ (Fin n))
    (hZ : Z.Nonempty) (hcomp : IsCompact Z) :
    linearSubopt c A b Z x =
      ((inner ℝ c x -
        sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y) ''
          {y | conicConstraint A b Z y ≤ 0}) : ℝ) : EReal) := by
  have hset : {y | conicConstraint A b Z y ≤ 0} = (fun z ↦ matMulCLM A z + b) '' Z := by
    ext y; simp [conicConstraint_le_zero_iff hZ hcomp, eq_comm]
  have himg_comp : IsCompact ((fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y) ''
      {y | conicConstraint A b Z y ≤ 0}) := by
    rw [hset, Set.image_image]
    exact hcomp.image (continuous_const.inner ((matMulCLM A).continuous.add continuous_const))
  have himg_ne : ((fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y) ''
      {y | conicConstraint A b Z y ≤ 0}).Nonempty := by
    rcases hZ with ⟨z, hz⟩
    rw [hset]
    exact ⟨inner ℝ c (matMulCLM A z + b), matMulCLM A z + b, ⟨z, hz, rfl⟩, rfl⟩
  have hleast := himg_comp.isLeast_sInf himg_ne
  set v : ℝ := sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y) ''
    {y | conicConstraint A b Z y ≤ 0})
  have hsInf_ereal :
      sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ (inner ℝ c y : EReal)) ''
        {y | conicConstraint A b Z y ≤ 0}) = (v : EReal) := by
    refine le_antisymm ?_ (le_sInf fun w hw ↦ by
      rcases hw with ⟨y, hy, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hleast.2 ⟨y, hy, rfl⟩))
    obtain ⟨y, hy, hyv⟩ := hleast.1
    rw [← hyv]; exact sInf_le ⟨y, hy, rfl⟩
  rw [linearSubopt_def, hsInf_ereal, EReal.coe_sub]

/-- Weak conic duality lower bound `⟪λ, h⟫ ≤ ⟪c, A z⟫` for any `z ∈ conicPrimitiveSet H h K` and
dual-feasible `λ ∈ K*` satisfying `Aᵀ c - Hᵀ λ = 0`. -/
theorem inner_dual_le_inner_of_mem_conicPrimitiveSet {n l p : ℕ}
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin p) ℝ}
    {z : EuclideanSpace ℝ (Fin p)} {lam : EuclideanSpace ℝ (Fin l)}
    (hz : z ∈ conicPrimitiveSet H h K)
    (hlam : lam ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin l))))
    (heq : matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0) :
    inner ℝ lam h ≤ inner ℝ c (matMulCLM A z) := by
  have h1 : 0 ≤ inner ℝ (matMulCLM H z - h) lam := hlam (mem_conicPrimitiveSet_iff.mp hz)
  have heq' : matMulCLM Hᵀ lam = matMulCLM Aᵀ c := (sub_eq_zero.mp heq).symm
  have hc1 : inner ℝ (matMulCLM H z) lam = inner ℝ lam (matMulCLM H z) := real_inner_comm _ _
  have hc2 : inner ℝ h lam = inner ℝ lam h := real_inner_comm _ _
  rw [inner_sub_left, hc1, inner_matMulCLM_right, heq', ← inner_matMulCLM_right, hc2] at h1
  linarith

/-- Dualized suboptimality constraint `J_θ(x, s) ≤ γo` on any nonempty polyhedral primitive set
(`K = ProperCone.nonnegOrthant (Fin l)`), proved unconditionally via LP strong duality. -/
theorem suboptGap_reform_polyhedral {n l p : ℕ}
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {c : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {γo : ℝ}
    (hZ : (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))).Nonempty) :
    linearSubopt c A b (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))) x ≤
        (γo : EReal) ↔
      ∃ lam ∈ ProperCone.innerDual
          (ProperCone.nonnegOrthant (Fin l) : Set (EuclideanSpace ℝ (Fin l))),
        inner ℝ c (x - b) - inner ℝ lam h ≤ γo ∧
          matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 := by
  rw [linearSubopt_le_iff_of_isClosed hZ (isClosed_image_affine_polyhedral A b H h)]
  have hP : ∃ z₀ : Fin p → ℝ, LinearProgramming.IsUnrestrictedIneqPrimalFeasible H h.ofLp z₀ := by
    obtain ⟨z₀, hz₀⟩ := hZ
    refine ⟨z₀.ofLp, fun i ↦ ?_⟩
    have hi := hz₀ i
    simp only [WithLp.ofLp_sub, Pi.sub_apply, matMulCLM_ofLp_apply] at hi
    change h.ofLp i ≤ ∑ j : Fin p, H i j * z₀.ofLp j; linarith
  have hmem_iff (z : Fin p → ℝ) :
      WithLp.toLp 2 z ∈ conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l)) ↔
        LinearProgramming.IsUnrestrictedIneqPrimalFeasible H h.ofLp z := by
    refine forall_congr' fun i ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, matMulCLM_ofLp_apply, Matrix.mulVec, dotProduct]
    constructor <;> intro hi <;> linarith
  have hinner_eq (z : EuclideanSpace ℝ (Fin p)) :
      inner ℝ c (matMulCLM A z + b) = (Aᵀ *ᵥ c.ofLp) ⬝ᵥ z.ofLp + inner ℝ c b := by
    rw [inner_add_right, inner_matMulCLM_right, inner_eq_dotProduct, matMulCLM_apply,
      WithLp.ofLp_toLp, dotProduct_comm]
  have hiff :
      (∀ z ∈ conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l)),
        inner ℝ c x - γo ≤ inner ℝ c (matMulCLM A z + b)) ↔
      (∀ z : Fin p → ℝ, LinearProgramming.IsUnrestrictedIneqPrimalFeasible H h.ofLp z →
        inner ℝ c (x - b) - γo ≤ (Aᵀ *ᵥ c.ofLp) ⬝ᵥ z) := by
    refine ⟨fun hz z hfz ↦ ?_, fun hz z hz_mem ↦ ?_⟩
    · have hle := hz (WithLp.toLp 2 z) ((hmem_iff z).mpr hfz)
      rw [hinner_eq, WithLp.ofLp_toLp, inner_sub_right] at *; linarith
    · have hle := hz z.ofLp ((hmem_iff z.ofLp).mp (by simpa using hz_mem))
      rw [hinner_eq]; rw [inner_sub_right] at hle; linarith
  rw [hiff, LinearProgramming.forall_le_dotProduct_iff_exists_isUnrestrictedIneqDualFeasible hP]
  constructor
  · rintro ⟨lam, hlam, hbound⟩
    let lamVec : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 lam
    refine ⟨lamVec, ?_, ?_, ?_⟩
    · rw [(ProperCone.isSelfDual_nonnegOrthant (Fin l)).innerDual_eq,
        ProperCone.mem_nonnegOrthant_iff]
      exact hlam.nonneg
    · have hi : inner ℝ lamVec h = h.ofLp ⬝ᵥ lam := by
        rw [inner_eq_dotProduct, dotProduct_comm]
      linarith
    · ext j
      have hj := congrFun hlam.transpose_mulVec_eq j
      simp only [WithLp.ofLp_sub, Pi.sub_apply, matMulCLM_ofLp_apply, WithLp.ofLp_zero,
        Pi.zero_apply]
      change (Aᵀ *ᵥ c.ofLp) j - (Hᵀ *ᵥ lam) j = 0
      rw [hj, sub_self]
  · rintro ⟨lam, hlam, hbound, heq⟩
    refine ⟨lam.ofLp, ⟨?_, ?_⟩, ?_⟩
    · ext j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp j) heq
      simp only [WithLp.ofLp_sub, Pi.sub_apply, matMulCLM_ofLp_apply, WithLp.ofLp_zero,
        Pi.zero_apply] at hj
      rw [show (Hᵀ *ᵥ lam.ofLp) j = ∑ x, Hᵀ j x * lam.ofLp x from rfl,
        show (Aᵀ *ᵥ c.ofLp) j = ∑ x, Aᵀ j x * c.ofLp x from rfl]; linarith
    · rw [(ProperCone.isSelfDual_nonnegOrthant (Fin l)).innerDual_eq,
        ProperCone.mem_nonnegOrthant_iff] at hlam
      exact hlam
    · have hi : inner ℝ lam h = h.ofLp ⬝ᵥ lam.ofLp := by rw [inner_eq_dotProduct, dotProduct_comm]
      linarith

/-- Dualized predictability optimality constraint `J_θ(x + γ, s) ≤ 0` in the polyhedral case. -/
theorem predSubopt_reform_polyhedral {n l p : ℕ}
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {c : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {x γ : EuclideanSpace ℝ (Fin n)}
    (hZ : (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))).Nonempty) :
    linearSubopt c A b (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))) (x + γ) ≤ 0 ↔
      ∃ lam ∈ ProperCone.innerDual
          (ProperCone.nonnegOrthant (Fin l) : Set (EuclideanSpace ℝ (Fin l))),
        inner ℝ c (x + γ - b) - inner ℝ lam h ≤ 0 ∧
          matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 :=
  suboptGap_reform_polyhedral (x := x + γ) (γo := 0) hZ

private noncomputable def conicLiftOp {l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin l)) →L[ℝ]
      EuclideanSpace ℝ (Fin l) :=
  (matMulCLM H).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin l))) -
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin l))

private lemma conicLiftOp_apply {l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin l))) :
    conicLiftOp H w = matMulCLM H w.fst - w.snd := rfl

private lemma adjoint_conicLiftOp_apply {l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (lam : EuclideanSpace ℝ (Fin l)) :
    (conicLiftOp H).adjoint lam = WithLp.toLp 2 (matMulCLM Hᵀ lam, -lam) := by
  apply ext_inner_left ℝ; intro w
  rw [ContinuousLinearMap.adjoint_inner_right, conicLiftOp_apply, inner_sub_left,
    WithLp.prod_inner_apply]
  change inner ℝ (matMulCLM H w.fst) lam - inner ℝ w.snd lam =
    inner ℝ w.fst (matMulCLM Hᵀ lam) + inner ℝ w.snd (-lam)
  have h1 : inner ℝ (matMulCLM H w.fst) lam = inner ℝ w.fst (matMulCLM Hᵀ lam) := by
    rw [real_inner_comm, inner_matMulCLM_right, real_inner_comm]
  rw [inner_neg_right, h1]; ring

private lemma mem_innerDual_top_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : E} :
    u ∈ ProperCone.innerDual ((⊤ : ProperCone ℝ E) : Set E) ↔ u = 0 := by
  rw [ProperCone.mem_innerDual]
  refine ⟨fun h ↦ ?_, fun h _ _ ↦ by simp [h]⟩
  have hneg : 0 ≤ inner ℝ (-u) u := h (x := -u) trivial
  rw [inner_neg_left, neg_nonneg] at hneg
  exact real_inner_self_nonpos.mp hneg

/-- Dualized suboptimality constraint `J_θ(x, s) ≤ γo` for a general proper cone `K` under primal
Slater regularity (`∃ z₀, H z₀ - h ∈ interior K`) and closedness of `(fun z ↦ A z + b) '' Z`. -/
theorem suboptGap_reform_conic_of_isClosed {n l p : ℕ}
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {γo : ℝ}
    (hSlater : ∃ z₀ : EuclideanSpace ℝ (Fin p),
      matMulCLM H z₀ - h ∈ interior (K : Set (EuclideanSpace ℝ (Fin l))))
    (hclosed : IsClosed ((fun z ↦ matMulCLM A z + b) '' conicPrimitiveSet H h K)) :
    linearSubopt c A b (conicPrimitiveSet H h K) x ≤ (γo : EReal) ↔
      ∃ lam ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin l))),
        inner ℝ c (x - b) - inner ℝ lam h ≤ γo ∧
          matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 := by
  obtain ⟨z₀, hz₀_int⟩ := hSlater
  have hZ : (conicPrimitiveSet H h K).Nonempty :=
    ⟨z₀, mem_conicPrimitiveSet_iff.mpr (interior_subset hz₀_int)⟩
  rw [linearSubopt_le_iff_of_isClosed hZ hclosed]
  constructor
  · intro hforall
    let K' : ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin l))) :=
      (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin p))).prodLp K
    let c' : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin l)) :=
      WithLp.toLp 2 (matMulCLM Aᵀ c, (0 : EuclideanSpace ℝ (Fin l)))
    have hP_slater : K'.HasPrimalSlater (conicLiftOp H) h := by
      refine ⟨WithLp.toLp 2 (z₀, matMulCLM H z₀ - h), ?_, by simp [conicLiftOp_apply]⟩
      rw [ProperCone.mem_interior_prodLp_iff]
      exact ⟨by rw [ClosedSubmodule.coe_top, interior_univ]; trivial, hz₀_int⟩
    let bound : ℝ := inner ℝ c (x - b) - γo
    have hbot : (bound : EReal) ≤ K'.primalOptVal (conicLiftOp H) h c' := by
      rw [ProperCone.le_primalOptVal_iff]
      intro w hw
      rw [ProperCone.mem_primalFeasible_iff, ProperCone.mem_prodLp_iff, conicLiftOp_apply] at hw
      have hz_mem : w.fst ∈ conicPrimitiveSet H h K := by
        rw [mem_conicPrimitiveSet_iff, ← hw.2]; convert hw.1.2 using 1; abel
      have hle := hforall w.fst hz_mem
      have hmat : inner ℝ (matMulCLM Aᵀ c) w.fst = inner ℝ c (matMulCLM A w.fst) :=
        (inner_matMulCLM_right A c w.fst).symm
      have hc'w : inner ℝ c' w = inner ℝ c (matMulCLM A w.fst) := by
        rw [WithLp.prod_inner_apply]
        change inner ℝ (matMulCLM Aᵀ c) w.fst + inner ℝ (0 : EuclideanSpace ℝ (Fin l)) w.snd = _
        rw [inner_zero_left, add_zero, hmat]
      rw [EReal.coe_le_coe_iff, hc'w]
      have hsub_eq : inner ℝ c (x - b) = inner ℝ c x - inner ℝ c b := inner_sub_right _ _ _
      rw [inner_add_right] at hle
      change inner ℝ c (x - b) - γo ≤ inner ℝ c (matMulCLM A w.fst)
      rw [hsub_eq]; linarith
    obtain ⟨lam, hlam_opt, hlam_eq⟩ :=
      hP_slater.exists_isDualOptimal_of_bot_lt_primalOptVal ((EReal.bot_lt_coe bound).trans_le hbot)
    have hlam_feas := hlam_opt.1
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_prodLp, ProperCone.mem_prodLp_iff,
      adjoint_conicLiftOp_apply] at hlam_feas
    have hfst : matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 := by
      rw [← mem_innerDual_top_iff]; simpa [c'] using hlam_feas.1
    have hsnd : lam ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin l))) := by
      simpa [c'] using hlam_feas.2
    have hcomm : inner ℝ lam h = inner ℝ h lam := real_inner_comm _ _
    have hbound_le : bound ≤ inner ℝ lam h := by
      rw [← EReal.coe_le_coe_iff, hcomm]; exact hbot.trans_eq hlam_eq.symm
    exact ⟨lam, hsnd, by dsimp [bound] at hbound_le; linarith, hfst⟩
  · rintro ⟨lam, hlam, hbound, heq⟩ z hz
    have hdual := inner_dual_le_inner_of_mem_conicPrimitiveSet hz hlam heq
    rw [inner_add_right, inner_sub_right] at *; linarith

/-- Dualized suboptimality constraint `J_θ(x, s) ≤ γo` for a compact Slater-regular conic
primitive set. -/
theorem suboptGap_reform_conic {n l p : ℕ}
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {γo : ℝ}
    (hSlater : ∃ z₀ : EuclideanSpace ℝ (Fin p),
      matMulCLM H z₀ - h ∈ interior (K : Set (EuclideanSpace ℝ (Fin l))))
    (hcomp : IsCompact (conicPrimitiveSet H h K)) :
    linearSubopt c A b (conicPrimitiveSet H h K) x ≤ (γo : EReal) ↔
      ∃ lam ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin l))),
        inner ℝ c (x - b) - inner ℝ lam h ≤ γo ∧
          matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 :=
  suboptGap_reform_conic_of_isClosed hSlater
    (hcomp.image ((matMulCLM A).continuous.add continuous_const)).isClosed

/-- Dualized predictability optimality constraint `J_θ(x + γ, s) ≤ 0` for a compact Slater-regular
conic primitive set. -/
theorem predSubopt_reform_conic {n l p : ℕ}
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {x γ : EuclideanSpace ℝ (Fin n)}
    (hSlater : ∃ z₀ : EuclideanSpace ℝ (Fin p),
      matMulCLM H z₀ - h ∈ interior (K : Set (EuclideanSpace ℝ (Fin l))))
    (hcomp : IsCompact (conicPrimitiveSet H h K)) :
    linearSubopt c A b (conicPrimitiveSet H h K) (x + γ) ≤ 0 ↔
      ∃ lam ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin l))),
        inner ℝ c (x + γ - b) - inner ℝ lam h ≤ 0 ∧
          matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 :=
  suboptGap_reform_conic (x := x + γ) (γo := 0) hSlater hcomp

/-! ### Empirical Training Losses and Exact Single-Level Reformulations -/

/-- Pointwise predictability loss `ℓ_θ^p(x, s)` in `EReal` (`⊤` when infeasible). -/
noncomputable def conicPredLoss {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  sInf ((fun γ : EuclideanSpace ℝ (Fin n) ↦ (‖γ‖ : EReal)) ''
    {γ | conicConstraint A b Z (x + γ) ≤ 0 ∧ linearSubopt c A b Z (x + γ) ≤ 0})

lemma conicPredLoss_def {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (x : EuclideanSpace ℝ (Fin n)) :
    conicPredLoss A b c Z x =
      sInf ((fun γ : EuclideanSpace ℝ (Fin n) ↦ (‖γ‖ : EReal)) ''
        {γ | conicConstraint A b Z (x + γ) ≤ 0 ∧ linearSubopt c A b Z (x + γ) ≤ 0}) := rfl

/-- Exact bridge between `conicPredLoss` and `predLoss` on a conic distance constraint. -/
theorem conicPredLoss_eq_predLoss {n p : ℕ} {S : Type*}
    (c : S → EuclideanSpace ℝ (Fin n)) (A : S → Matrix (Fin n) (Fin p) ℝ)
    (b : S → EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (x : EuclideanSpace ℝ (Fin n)) (s : S) :
    conicPredLoss (A s) (b s) (c s) Z x =
      predLoss (fun y s' ↦ inner ℝ (c s') y)
        (fun y s' ↦ conicConstraint (A s') (b s') Z y) x s := by
  rw [conicPredLoss_def, predLoss_def]
  congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, linearSubopt_eq_suboptimalityFn]
  exact ⟨fun ⟨γ, h, hv⟩ ↦ ⟨γ, hv.symm, h⟩, fun ⟨γ, hv, h⟩ ↦ ⟨γ, h, hv.symm⟩⟩

/-- Pointwise suboptimality loss `ℓ_θ^sub(x, s)` in `EReal` with respect to `pairNorm`. -/
noncomputable def conicSuboptLossWith {n p : ℕ} (pairNorm : ℝ × ℝ → ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  sInf ((fun q : ℝ × ℝ ↦ (pairNorm q : EReal)) ''
    {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ conicConstraint A b Z x ≤ q.1 ∧
      linearSubopt c A b Z x ≤ (q.2 : EReal)})

/-- Pointwise suboptimality loss `ℓ_θ^sub(x, s)` using the Euclidean `ℓ₂` norm on `ℝ²`. -/
noncomputable def conicSuboptLoss {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  conicSuboptLossWith (fun q ↦ ‖WithLp.toLp 2 q‖) A b c Z x

/-- Exact bridge between `conicSuboptLossWith` with `ℓ^q` pair norm and `suboptLoss qExp`. -/
theorem conicSuboptLossWith_lp_eq_suboptLoss {n p : ℕ} {S : Type*} (qExp : ℝ≥0∞)
    (c : S → EuclideanSpace ℝ (Fin n)) (A : S → Matrix (Fin n) (Fin p) ℝ)
    (b : S → EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (x : EuclideanSpace ℝ (Fin n)) (s : S) :
    conicSuboptLossWith (fun q ↦ ‖WithLp.toLp qExp ![q.1, q.2]‖) (A s) (b s) (c s) Z x =
      suboptLoss qExp (fun y s' ↦ inner ℝ (c s') y)
        (fun y s' ↦ conicConstraint (A s') (b s') Z y) x s := by
  rw [conicSuboptLossWith, suboptLoss_def]
  congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, linearSubopt_eq_suboptimalityFn]
  exact ⟨fun ⟨γf, γo, ⟨h1, h2, h3, h4⟩, hv⟩ ↦ ⟨γf, γo, h1, h2, hv.symm, h3, h4⟩,
    fun ⟨γf, γo, h1, h2, hv, h3, h4⟩ ↦ ⟨γf, γo, ⟨h1, h2, h3, h4⟩, hv.symm⟩⟩

/-- Exact bridge between `conicSuboptLoss` (`ℓ₂` norm on `ℝ × ℝ`) and `suboptLoss 2`. -/
theorem conicSuboptLoss_eq_suboptLoss_two {n p : ℕ} {S : Type*}
    (c : S → EuclideanSpace ℝ (Fin n)) (A : S → Matrix (Fin n) (Fin p) ℝ)
    (b : S → EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (x : EuclideanSpace ℝ (Fin n)) (s : S) :
    conicSuboptLoss (A s) (b s) (c s) Z x =
      suboptLoss 2 (fun y s' ↦ inner ℝ (c s') y)
        (fun y s' ↦ conicConstraint (A s') (b s') Z y) x s := by
  rw [conicSuboptLoss, ← conicSuboptLossWith_lp_eq_suboptLoss]
  congr 3; ext ⟨a, b'⟩
  have h1 : ‖WithLp.toLp 2 (a, b')‖ = √(a ^ 2 + b' ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  rw [h1, norm_toLp_two_L2]

/-- Reformulated per-sample constraints for the predictability loss program `(8a)`. -/
def PredReformFeasible {n l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c x : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (γ : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin l)) : Prop :=
  z ∈ conicPrimitiveSet H h K ∧
    lam ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin l))) ∧
    x + γ = matMulCLM A z + b ∧ matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 ∧
    inner ℝ c (x + γ - b) - inner ℝ lam h ≤ 0

@[simp, grind =] lemma predReformFeasible_iff {n l p : ℕ} {H : Matrix (Fin l) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin l)} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c x : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {γ : EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin p)} {lam : EuclideanSpace ℝ (Fin l)} :
    PredReformFeasible H h K c x A b γ z lam ↔
      z ∈ conicPrimitiveSet H h K ∧
        lam ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin l))) ∧
        x + γ = matMulCLM A z + b ∧ matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 ∧
        inner ℝ c (x + γ - b) - inner ℝ lam h ≤ 0 := .rfl

/-- Reformulated per-sample constraints for the suboptimality loss program `(8b)`. -/
def SuboptReformFeasible {n l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c x : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (γf γo : ℝ) (γ : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin l)) : Prop :=
  0 ≤ γf ∧ 0 ≤ γo ∧ x + γ = matMulCLM A z + b ∧ ‖γ‖ ≤ γf ∧
    z ∈ conicPrimitiveSet H h K ∧
    lam ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin l))) ∧
    matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 ∧ inner ℝ c (x - b) - inner ℝ lam h ≤ γo

@[simp, grind =] lemma suboptReformFeasible_iff {n l p : ℕ} {H : Matrix (Fin l) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin l)} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c x : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {γf γo : ℝ} {γ : EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin p)} {lam : EuclideanSpace ℝ (Fin l)} :
    SuboptReformFeasible H h K c x A b γf γo γ z lam ↔
      0 ≤ γf ∧ 0 ≤ γo ∧ x + γ = matMulCLM A z + b ∧ ‖γ‖ ≤ γf ∧
        z ∈ conicPrimitiveSet H h K ∧
        lam ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin l))) ∧
        matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 ∧
        inner ℝ c (x - b) - inner ℝ lam h ≤ γo := .rfl

private lemma coe_sum_fin {N : ℕ} (a : Fin N → ℝ) :
    ((∑ i : Fin N, a i : ℝ) : EReal) = ∑ i : Fin N, (a i : EReal) := by
  induction N with
  | zero => simp
  | succ N ih => simp [Fin.sum_univ_castSucc, EReal.coe_add, ih]

private lemma sum_sInf_eq_sInf_sum {N : ℕ} (S : Fin N → Set EReal)
    (hnonneg : ∀ i, ∀ v ∈ S i, (0 : EReal) ≤ v) (hlt_top : ∀ i, ∀ v ∈ S i, v < ⊤) :
    ∑ i : Fin N, sInf (S i) =
      sInf {w : EReal | ∃ f : Fin N → EReal, (∀ i, f i ∈ S i) ∧ w = ∑ i, f i} := by
  have hsInf_nn : ∀ i, (0 : EReal) ≤ sInf (S i) := fun i ↦ le_sInf (hnonneg i)
  have hsInf_ne_bot : ∀ i, sInf (S i) ≠ ⊥ := fun i heq ↦ by
    have h0 := hsInf_nn i; rw [heq] at h0; exact absurd h0 (by decide)
  by_cases hall : ∀ i, (S i).Nonempty
  · have hle_dir : ∑ i : Fin N, sInf (S i) ≤
        sInf {w : EReal | ∃ f : Fin N → EReal, (∀ i, f i ∈ S i) ∧ w = ∑ i, f i} := by
      refine le_sInf fun w hw ↦ ?_
      rcases hw with ⟨f, hf, rfl⟩; exact Finset.sum_le_sum fun i _ ↦ sInf_le (hf i)
    refine le_antisymm hle_dir ?_
    have hsInf_lt : ∀ i, sInf (S i) < ⊤ := fun i ↦
      let ⟨v, hv⟩ := hall i; (sInf_le hv).trans_lt (hlt_top i v hv)
    let r : Fin N → ℝ := fun i ↦ (sInf (S i)).toReal
    have hr_eq : ∀ i, sInf (S i) = (r i : EReal) := fun i ↦
      (EReal.coe_toReal (hsInf_lt i).ne (hsInf_ne_bot i)).symm
    have hlhs : ∑ i : Fin N, sInf (S i) = ((∑ i : Fin N, r i : ℝ) : EReal) := by
      simp_rw [hr_eq]; exact (coe_sum_fin r).symm
    rw [hlhs]
    let W : Set EReal := {w | ∃ f : Fin N → EReal, (∀ i, f i ∈ S i) ∧ w = ∑ i, f i}
    have hW_nn : 0 ≤ sInf W := le_sInf fun w hw ↦ by
      rcases hw with ⟨f, hf, rfl⟩; exact Finset.sum_nonneg fun i _ ↦ hnonneg i (f i) (hf i)
    have hW_ne_bot : sInf W ≠ ⊥ := fun hbot ↦ by rw [hbot] at hW_nn; exact absurd hW_nn (by decide)
    have hW_lt_top : sInf W < ⊤ := by
      choose f₀ hf₀ using hall
      have hsum_lt : ∑ i : Fin N, f₀ i < ⊤ := by
        have hf_eq : ∀ i, ∃ a : ℝ, f₀ i = (a : EReal) := fun i ↦
          ⟨(f₀ i).toReal, (EReal.coe_toReal (hlt_top i _ (hf₀ i)).ne (fun hbot ↦ by
            have := hnonneg i _ (hf₀ i); rw [hbot] at this; exact absurd this (by decide))).symm⟩
        choose a ha using hf_eq; simp_rw [ha]; rw [← coe_sum_fin a]; exact EReal.coe_lt_top _
      exact (sInf_le (⟨f₀, hf₀, rfl⟩ : ∑ i, f₀ i ∈ W)).trans_lt hsum_lt
    let w₀ : ℝ := (sInf W).toReal
    have hw₀_eq : sInf W = (w₀ : EReal) := (EReal.coe_toReal hW_lt_top.ne hW_ne_bot).symm
    rw [hw₀_eq, EReal.coe_le_coe_iff]
    by_contra hlt; push Not at hlt
    let ε : ℝ := (w₀ - ∑ i : Fin N, r i) / ((N : ℝ) + 1)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hchoice : ∀ i : Fin N, ∃ v ∈ S i, v < ((r i + ε : ℝ) : EReal) := fun i ↦
      sInf_lt_iff.mp (by rw [hr_eq, EReal.coe_lt_coe_iff]; linarith)
    choose f hf_mem hf_lt using hchoice
    have hle : sInf W ≤ ∑ i : Fin N, f i := sInf_le (⟨f, hf_mem, rfl⟩ : ∑ i, f i ∈ W)
    have hsum_le : ∑ i : Fin N, f i ≤ ∑ i : Fin N, ((r i + ε : ℝ) : EReal) :=
      Finset.sum_le_sum fun i _ ↦ (hf_lt i).le
    have hsum_eq : ∑ i : Fin N, ((r i + ε : ℝ) : EReal) =
        ((∑ i : Fin N, r i + (N : ℝ) * ε : ℝ) : EReal) := by
      rw [← coe_sum_fin (fun i ↦ r i + ε)]; congr 1
      simp [Finset.sum_add_distrib, Finset.sum_const]
    rw [hw₀_eq] at hle
    have hreal := EReal.coe_le_coe_iff.mp (hle.trans (hsum_le.trans_eq hsum_eq))
    have h1 : (N : ℝ) * ε < ((N : ℝ) + 1) * ε := by nlinarith
    have h2 : ((N : ℝ) + 1) * ε = w₀ - ∑ i : Fin N, r i := by
      have hden : (N : ℝ) + 1 ≠ 0 := by positivity
      dsimp [ε]; field_simp
    linarith
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hsInf_top : sInf (S i₀) = ⊤ := by simp [hi₀]
    have hset_empty :
        {w : EReal | ∃ f : Fin N → EReal, (∀ i, f i ∈ S i) ∧ w = ∑ i, f i} = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_exists, not_and]
      intro f hf _; have hm := hf i₀; rw [hi₀] at hm; exact hm
    rw [hset_empty, sInf_empty]
    have hsub : sInf (S i₀) + ∑ i ∈ Finset.univ.erase i₀, sInf (S i) = ∑ i : Fin N, sInf (S i) :=
      Finset.add_sum_erase Finset.univ (fun i ↦ sInf (S i)) (Finset.mem_univ i₀)
    rw [← hsub, hsInf_top]
    have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, sInf (S i) :=
      Finset.sum_nonneg fun i _ ↦ hsInf_nn i
    cases hrest : ∑ i ∈ Finset.univ.erase i₀, sInf (S i) with
    | bot => rw [hrest] at hrest_nn; exact absurd hrest_nn (by decide)
    | top => simp
    | coe _ => simp

private lemma pos_coe_mul_sInf {c : ℝ} (hc : 0 < c) (S : Set EReal)
    (hnonneg : ∀ v ∈ S, (0 : EReal) ≤ v) :
    (c : EReal) * sInf S = sInf {w : EReal | ∃ v ∈ S, w = (c : EReal) * v} := by
  by_cases hS : S.Nonempty
  · have hnn : 0 ≤ sInf S := le_sInf hnonneg
    refine le_antisymm (le_sInf fun w hw ↦ by
      rcases hw with ⟨v, hv, rfl⟩
      exact mul_le_mul_of_nonneg_left (sInf_le hv) (EReal.coe_nonneg.mpr hc.le)) ?_
    rcases eq_top_or_lt_top (sInf S) with htop | hlt
    · rw [htop, EReal.coe_mul_top_of_pos hc]; exact le_top
    · have hne_bot : sInf S ≠ ⊥ := fun hbot ↦ by rw [hbot] at hnn; exact absurd hnn (by decide)
      let r : ℝ := (sInf S).toReal
      have hr_eq : sInf S = (r : EReal) := (EReal.coe_toReal hlt.ne hne_bot).symm
      rw [hr_eq, ← EReal.coe_mul]
      let W : Set EReal := {w | ∃ v ∈ S, w = (c : EReal) * v}
      have hW_nn : 0 ≤ sInf W := le_sInf fun _ ⟨v, hv, hw⟩ ↦
        hw ▸ EReal.mul_nonneg (EReal.coe_nonneg.mpr hc.le) (hnonneg v hv)
      have hW_ne_bot : sInf W ≠ ⊥ := fun hbot ↦ by
        rw [hbot] at hW_nn; exact absurd hW_nn (by decide)
      have hW_lt : sInf W < ⊤ := by
        obtain ⟨v, hv, hv_lt⟩ := sInf_lt_iff.mp hlt
        have hv_ne_bot : v ≠ ⊥ := fun hb ↦ by
          have := hnonneg v hv; rw [hb] at this; exact absurd this (by decide)
        let vr : ℝ := v.toReal
        have hvr : v = (vr : EReal) := (EReal.coe_toReal hv_lt.ne hv_ne_bot).symm
        exact (sInf_le (⟨v, hv, rfl⟩ : (c : EReal) * v ∈ W)).trans_lt
          (by rw [hvr, ← EReal.coe_mul]; exact EReal.coe_lt_top _)
      let w₀ : ℝ := (sInf W).toReal
      have hw₀_eq : sInf W = (w₀ : EReal) := (EReal.coe_toReal hW_lt.ne hW_ne_bot).symm
      rw [hw₀_eq, EReal.coe_le_coe_iff]
      by_contra hlt'; push Not at hlt'
      let ε : ℝ := (w₀ - c * r) / (2 * c)
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      obtain ⟨v, hv, hv_lt⟩ := sInf_lt_iff.mp
        (by rw [hr_eq, EReal.coe_lt_coe_iff]; linarith : sInf S < ((r + ε : ℝ) : EReal))
      have hmul_le : (c : EReal) * v ≤ ((c * (r + ε) : ℝ) : EReal) := by
        rw [EReal.coe_mul]; exact mul_le_mul_of_nonneg_left hv_lt.le (EReal.coe_nonneg.mpr hc.le)
      have hW_mem : (c : EReal) * v ∈ W := ⟨v, hv, rfl⟩
      have hW_le := (sInf_le hW_mem).trans hmul_le
      rw [hw₀_eq, EReal.coe_le_coe_iff] at hW_le
      have hcancel : c * ε = (w₀ - c * r) / 2 := by have := hc.ne'; dsimp [ε]; field_simp
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    have hset : {w : EReal | ∃ v ∈ S, w = (c : EReal) * v} = ∅ := by ext w; simp [hS]
    rw [hset, hS, sInf_empty, EReal.coe_mul_top_of_pos hc]

private lemma avg_sInf_eq_sInf_avg {N : ℕ} (hN : 0 < N) {α : Fin N → Type*}
    (P : ∀ i, α i → Prop) (obj : ∀ i, α i → ℝ) (hnn : ∀ i a, 0 ≤ obj i a) :
    ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, sInf ((fun a ↦ (obj i a : EReal)) '' {a | P i a}) =
      sInf {v : EReal | ∃ a : ∀ i, α i, (∀ i, P i (a i)) ∧
        v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (obj i (a i) : EReal)} := by
  let S : Fin N → Set EReal := fun i ↦ (fun a ↦ (obj i a : EReal)) '' {a | P i a}
  let W : Set EReal := {w : EReal | ∃ f : Fin N → EReal, (∀ i, f i ∈ S i) ∧ w = ∑ i, f i}
  have hsum : ∑ i : Fin N, sInf (S i) = sInf W := sum_sInf_eq_sInf_sum S
    (fun i _ ⟨a, _, ha⟩ ↦ ha ▸ EReal.coe_nonneg.mpr (hnn i a))
    (fun i _ ⟨a, _, ha⟩ ↦ ha ▸ EReal.coe_lt_top _)
  have hmul : (((N : ℝ)⁻¹ : ℝ) : EReal) * sInf W =
      sInf {w : EReal | ∃ v ∈ W, w = (((N : ℝ)⁻¹ : ℝ) : EReal) * v} :=
    pos_coe_mul_sInf (inv_pos.mpr (Nat.cast_pos.mpr hN)) W (fun _ hw ↦ by
      rcases hw with ⟨f, hf, rfl⟩
      exact Finset.sum_nonneg fun i _ ↦ let ⟨a, _, ha⟩ := hf i; ha ▸ EReal.coe_nonneg.mpr (hnn i a))
  have hcomb : ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, sInf (S i) =
      sInf {w : EReal | ∃ v ∈ W, w = ((N : ℝ)⁻¹ : EReal) * v} := by
    rw [hsum]; exact hmul
  change ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, sInf (S i) = _
  rw [hcomb]; congr 1; ext v; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨f, hf, rfl⟩, rfl⟩
    have hc : ∀ i, ∃ a, P i a ∧ (obj i a : EReal) = f i := fun i ↦ by simpa [S] using hf i
    choose a ha_p ha_e using hc; exact ⟨a, ha_p, by simp_rw [ha_e]⟩
  · rintro ⟨a, ha_p, rfl⟩
    exact ⟨∑ i, (obj i (a i) : EReal),
      ⟨fun i ↦ (obj i (a i) : EReal), fun i ↦ ⟨a i, ha_p i, rfl⟩, rfl⟩, rfl⟩

/-- Empirical predictability loss for parameter `(A0, A1, b0, b1)` on `(xData, sData)`. -/
noncomputable def ermPredLoss {n p K N : ℕ} (A0 : Matrix (Fin n) (Fin p) ℝ)
    (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) (b0 : EuclideanSpace ℝ (Fin n))
    (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) : EReal :=
  ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
    conicPredLoss (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
      (c (sData i)) Z (xData i)

lemma ermPredLoss_def {n p K N : ℕ} (A0 : Matrix (Fin n) (Fin p) ℝ)
    (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) (b0 : EuclideanSpace ℝ (Fin n))
    (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    ermPredLoss A0 A1 b0 b1 c Z xData sData = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
      conicPredLoss (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
        (c (sData i)) Z (xData i) := rfl

/-- Exact bridge between `ermPredLoss` and `empiricalRisk (predLoss ...)` when `0 < N`. -/
theorem ermPredLoss_eq_empiricalRisk {n p K N : ℕ} (hN : 0 < N)
    (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    ermPredLoss A0 A1 b0 b1 c Z xData sData =
      empiricalRisk
        (predLoss (fun y s ↦ inner ℝ (c s) y)
          (fun y s ↦ conicConstraint (affineMatrixParam A0 A1 s) (affineVecParam b0 b1 s) Z y))
        (fun i ↦ (xData i, sData i)) := by
  rw [ermPredLoss_def, empiricalRisk_of_ne_zero _ hN.ne']
  simp_rw [conicPredLoss_eq_predLoss c (affineMatrixParam A0 A1) (affineVecParam b0 b1) Z]
  change ((N : ℝ)⁻¹ : EReal) * _ = _ * (N : EReal)⁻¹
  rw [mul_comm, ← EReal.coe_coe_eq_natCast, ← EReal.coe_inv]

/-- Empirical suboptimality loss for parameter `(A0, A1, b0, b1)` on `(xData, sData)`. -/
noncomputable def ermSuboptLossWith {n p K N : ℕ} (pairNorm : ℝ × ℝ → ℝ)
    (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) : EReal :=
  ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
    conicSuboptLossWith pairNorm (affineMatrixParam A0 A1 (sData i))
      (affineVecParam b0 b1 (sData i)) (c (sData i)) Z (xData i)

/-- Exact bridge between `ermSuboptLossWith` with `ℓ^q` pair norm and
`empiricalRisk (suboptLoss qExp ...)` when `0 < N`. -/
theorem ermSuboptLossWith_lp_eq_empiricalRisk {n p K N : ℕ} (hN : 0 < N) (qExp : ℝ≥0∞)
    (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    ermSuboptLossWith (fun q ↦ ‖WithLp.toLp qExp ![q.1, q.2]‖) A0 A1 b0 b1 c Z xData sData =
      empiricalRisk
        (suboptLoss qExp (fun y s ↦ inner ℝ (c s) y)
          (fun y s ↦ conicConstraint (affineMatrixParam A0 A1 s) (affineVecParam b0 b1 s) Z y))
        (fun i ↦ (xData i, sData i)) := by
  rw [ermSuboptLossWith, empiricalRisk_of_ne_zero _ hN.ne']
  simp_rw [conicSuboptLossWith_lp_eq_suboptLoss qExp c (affineMatrixParam A0 A1)
    (affineVecParam b0 b1) Z]
  change ((N : ℝ)⁻¹ : EReal) * _ = _ * (N : EReal)⁻¹
  rw [mul_comm, ← EReal.coe_coe_eq_natCast, ← EReal.coe_inv]

/-- Optimal value of the empirical predictability loss minimization problem. -/
noncomputable def ermPredOptVal {n p K N : ℕ}
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) : EReal :=
  sInf {v : EReal | ∃ A0 A1 b0 b1, v = ermPredLoss A0 A1 b0 b1 c Z xData sData}

lemma ermPredOptVal_def {n p K N : ℕ}
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    ermPredOptVal c Z xData sData =
      sInf {v : EReal | ∃ A0 A1 b0 b1, v = ermPredLoss A0 A1 b0 b1 c Z xData sData} := rfl

/-- Optimal value of the reformulated predictability loss problem `(8a)`. -/
noncomputable def reformPredOptVal {n l p K N : ℕ}
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin l) (Fin p) ℝ) (h : EuclideanSpace ℝ (Fin l))
    (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) : EReal :=
  sInf {v : EReal | ∃ (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γ : Fin N → EuclideanSpace ℝ (Fin n)) (z : Fin N → EuclideanSpace ℝ (Fin p))
    (lam : Fin N → EuclideanSpace ℝ (Fin l)),
      (∀ i, PredReformFeasible H h Kcone (c (sData i)) (xData i)
        (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
        (γ i) (z i) (lam i)) ∧
      v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal)}

/-- Optimal value of the empirical suboptimality loss minimization problem. -/
noncomputable def ermSuboptOptValWith {n p K N : ℕ} (pairNorm : ℝ × ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin p))) (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) : EReal :=
  sInf {v : EReal | ∃ A0 A1 b0 b1, v = ermSuboptLossWith pairNorm A0 A1 b0 b1 c Z xData sData}

/-- Optimal value of the reformulated suboptimality loss problem `(8b)`. -/
noncomputable def reformSuboptOptValWith {n l p K N : ℕ} (pairNorm : ℝ × ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin l) (Fin p) ℝ) (h : EuclideanSpace ℝ (Fin l))
    (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) : EReal :=
  sInf {v : EReal | ∃ (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γf γo : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin p)) (lam : Fin N → EuclideanSpace ℝ (Fin l)),
      (∀ i, SuboptReformFeasible H h Kcone (c (sData i)) (xData i)
        (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
        (γf i) (γo i) (γ i) (z i) (lam i)) ∧
      v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (pairNorm (γf i, γo i) : EReal)}

private lemma thm_convex_of_pointwise {n l p K N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (pairNorm : ℝ × ℝ → ℝ) (hpnn : ∀ q, 0 ≤ pairNorm q)
    (hpt_pred : ∀ (A : Matrix (Fin n) (Fin p) ℝ) (b cc x γ : EuclideanSpace ℝ (Fin n)),
      (conicConstraint A b (conicPrimitiveSet H h Kcone) (x + γ) ≤ 0 ∧
        linearSubopt cc A b (conicPrimitiveSet H h Kcone) (x + γ) ≤ 0) ↔
      ∃ z lam, PredReformFeasible H h Kcone cc x A b γ z lam)
    (hpt_sub : ∀ (A : Matrix (Fin n) (Fin p) ℝ) (b cc x : EuclideanSpace ℝ (Fin n))
      (γf γo : ℝ),
      (0 ≤ γf ∧ 0 ≤ γo ∧ conicConstraint A b (conicPrimitiveSet H h Kcone) x ≤ γf ∧
        linearSubopt cc A b (conicPrimitiveSet H h Kcone) x ≤ (γo : EReal)) ↔
      ∃ γ z lam, SuboptReformFeasible H h Kcone cc x A b γf γo γ z lam) :
    ermPredOptVal c (conicPrimitiveSet H h Kcone) xData sData =
        reformPredOptVal c H h Kcone xData sData ∧
      ermSuboptOptValWith pairNorm c (conicPrimitiveSet H h Kcone) xData sData =
        reformSuboptOptValWith pairNorm c H h Kcone xData sData := by
  have hermP (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
      (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n)) :
      ermPredLoss A0 A1 b0 b1 c (conicPrimitiveSet H h Kcone) xData sData =
        sInf {v : EReal | ∃ (γ : Fin N → EuclideanSpace ℝ (Fin n))
          (z : Fin N → EuclideanSpace ℝ (Fin p)) (lam : Fin N → EuclideanSpace ℝ (Fin l)),
          (∀ i, PredReformFeasible H h Kcone (c (sData i)) (xData i)
            (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
            (γ i) (z i) (lam i)) ∧
          v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal)} := by
    let P : ∀ i : Fin N, EuclideanSpace ℝ (Fin n) → Prop := fun i γ ↦
      conicConstraint (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
        (conicPrimitiveSet H h Kcone) (xData i + γ) ≤ 0 ∧
      linearSubopt (c (sData i)) (affineMatrixParam A0 A1 (sData i))
        (affineVecParam b0 b1 (sData i)) (conicPrimitiveSet H h Kcone) (xData i + γ) ≤ 0
    have heq : ermPredLoss A0 A1 b0 b1 c (conicPrimitiveSet H h Kcone) xData sData =
        sInf {v : EReal | ∃ γ : Fin N → EuclideanSpace ℝ (Fin n),
          (∀ i, P i (γ i)) ∧ v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal)} :=
      avg_sInf_eq_sInf_avg hN P (fun _ γ ↦ ‖γ‖) (fun _ γ ↦ norm_nonneg γ)
    rw [heq]; congr 1; ext v; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨γ, hγ, rfl⟩
      have hzl : ∀ i, ∃ p : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin l),
          PredReformFeasible H h Kcone (c (sData i)) (xData i)
            (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
            (γ i) p.1 p.2 := fun i ↦
        let ⟨z, lam, h⟩ := (hpt_pred _ _ _ _ _).mp (hγ i); ⟨(z, lam), h⟩
      choose zl hzl_f using hzl
      exact ⟨γ, fun i ↦ (zl i).1, fun i ↦ (zl i).2, hzl_f, rfl⟩
    · rintro ⟨γ, z, lam, hfeas, rfl⟩
      exact ⟨γ, fun i ↦ (hpt_pred _ _ _ _ _).mpr ⟨z i, lam i, hfeas i⟩, rfl⟩
  have hermS (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
      (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n)) :
      ermSuboptLossWith pairNorm A0 A1 b0 b1 c (conicPrimitiveSet H h Kcone) xData sData =
        sInf {v : EReal | ∃ (γf γo : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin n))
          (z : Fin N → EuclideanSpace ℝ (Fin p)) (lam : Fin N → EuclideanSpace ℝ (Fin l)),
          (∀ i, SuboptReformFeasible H h Kcone (c (sData i)) (xData i)
            (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
            (γf i) (γo i) (γ i) (z i) (lam i)) ∧
          v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (pairNorm (γf i, γo i) : EReal)} := by
    let P : ∀ i : Fin N, (ℝ × ℝ) → Prop := fun i q ↦
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧
      conicConstraint (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
        (conicPrimitiveSet H h Kcone) (xData i) ≤ q.1 ∧
      linearSubopt (c (sData i)) (affineMatrixParam A0 A1 (sData i))
        (affineVecParam b0 b1 (sData i)) (conicPrimitiveSet H h Kcone) (xData i) ≤ (q.2 : EReal)
    have heq : ermSuboptLossWith pairNorm A0 A1 b0 b1 c (conicPrimitiveSet H h Kcone) xData sData =
        sInf {v : EReal | ∃ q : Fin N → ℝ × ℝ,
          (∀ i, P i (q i)) ∧ v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (pairNorm (q i) : EReal)} :=
      avg_sInf_eq_sInf_avg hN P (fun _ q ↦ pairNorm q) (fun _ q ↦ hpnn q)
    rw [heq]; congr 1; ext v; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨q, hq, rfl⟩
      have hw : ∀ i, ∃ t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
          EuclideanSpace ℝ (Fin l),
          SuboptReformFeasible H h Kcone (c (sData i)) (xData i)
            (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
            (q i).1 (q i).2 t.1 t.2.1 t.2.2 := fun i ↦
        let ⟨γ, z, lam, h⟩ := (hpt_sub _ _ _ _ (q i).1 (q i).2).mp (hq i); ⟨(γ, z, lam), h⟩
      choose t ht_f using hw
      exact ⟨fun i ↦ (q i).1, fun i ↦ (q i).2, fun i ↦ (t i).1, fun i ↦ (t i).2.1,
        fun i ↦ (t i).2.2, ht_f, rfl⟩
    · rintro ⟨γf, γo, γ, z, lam, hfeas, rfl⟩
      exact ⟨fun i ↦ (γf i, γo i),
        fun i ↦ (hpt_sub _ _ _ _ _ _).mpr ⟨γ i, z i, lam i, hfeas i⟩, rfl⟩
  constructor
  · rw [ermPredOptVal, reformPredOptVal]
    refine le_antisymm
      (le_sInf fun v ⟨A0, A1, b0, b1, γ, z, lam, hfeas, hv⟩ ↦ ?_)
      (le_sInf fun v ⟨A0, A1, b0, b1, hv⟩ ↦ ?_)
    · have hmem : ermPredLoss A0 A1 b0 b1 c (conicPrimitiveSet H h Kcone) xData sData ∈
          {v : EReal | ∃ A0 A1 b0 b1,
            v = ermPredLoss A0 A1 b0 b1 c (conicPrimitiveSet H h Kcone) xData sData} :=
        ⟨A0, A1, b0, b1, rfl⟩
      exact (sInf_le hmem).trans (hv ▸ (hermP A0 A1 b0 b1).trans_le
        (sInf_le ⟨γ, z, lam, hfeas, rfl⟩))
    · rw [hv, hermP A0 A1 b0 b1]
      exact le_sInf fun w ⟨γ, z, lam, hfeas, hw⟩ ↦ sInf_le ⟨A0, A1, b0, b1, γ, z, lam, hfeas, hw⟩
  · rw [ermSuboptOptValWith, reformSuboptOptValWith]
    refine le_antisymm
      (le_sInf fun v ⟨A0, A1, b0, b1, γf, γo, γ, z, lam, hfeas, hv⟩ ↦ ?_)
      (le_sInf fun v ⟨A0, A1, b0, b1, hv⟩ ↦ ?_)
    · have hmem : ermSuboptLossWith pairNorm A0 A1 b0 b1 c
          (conicPrimitiveSet H h Kcone) xData sData ∈
          {v : EReal | ∃ A0 A1 b0 b1,
            v = ermSuboptLossWith pairNorm A0 A1 b0 b1 c
              (conicPrimitiveSet H h Kcone) xData sData} := ⟨A0, A1, b0, b1, rfl⟩
      exact (sInf_le hmem).trans (hv ▸ (hermS A0 A1 b0 b1).trans_le
        (sInf_le ⟨γf, γo, γ, z, lam, hfeas, rfl⟩))
    · rw [hv, hermS A0 A1 b0 b1]
      exact le_sInf fun w ⟨γf, γo, γ, z, lam, hfeas, hw⟩ ↦
        sInf_le ⟨A0, A1, b0, b1, γf, γo, γ, z, lam, hfeas, hw⟩

/-- Exact equivalence of empirical risk minimization for both predictability and suboptimality
loss when `Z` is a nonempty polyhedral primitive set (`K = ProperCone.nonnegOrthant (Fin l)`). -/
theorem thm_convex_polyhedral {n l p K N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    (hZ : (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))).Nonempty)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (pairNorm : ℝ × ℝ → ℝ) (hpnn : ∀ q, 0 ≤ pairNorm q) :
    ermPredOptVal c (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))) xData sData =
        reformPredOptVal c H h (ProperCone.nonnegOrthant (Fin l)) xData sData ∧
      ermSuboptOptValWith pairNorm c (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l)))
          xData sData =
        reformSuboptOptValWith pairNorm c H h (ProperCone.nonnegOrthant (Fin l)) xData sData := by
  refine thm_convex_of_pointwise hN c xData sData pairNorm hpnn (fun A b cc x γ ↦ ?_)
    (fun A b cc x γf γo ↦ ?_)
  · rw [conicConstraint_le_zero_iff_polyhedral hZ, predSubopt_reform_polyhedral hZ]
    exact ⟨fun ⟨⟨z, hz, hxz⟩, ⟨lam, hlam, hsub, heq⟩⟩ ↦ ⟨z, lam, hz, hlam, hxz, heq, hsub⟩,
      fun ⟨z, lam, hz, hlam, hxz, heq, hsub⟩ ↦ ⟨⟨z, hz, hxz⟩, ⟨lam, hlam, hsub, heq⟩⟩⟩
  · rw [conicConstraint_le_iff_polyhedral hZ, suboptGap_reform_polyhedral hZ]
    exact ⟨fun ⟨h1, h2, ⟨z, hz, γ, hxz, hγ⟩, ⟨lam, hlam, hsub, heq⟩⟩ ↦
        ⟨γ, z, lam, h1, h2, hxz, hγ, hz, hlam, heq, hsub⟩,
      fun ⟨γ, z, lam, h1, h2, hxz, hγ, hz, hlam, heq, hsub⟩ ↦
        ⟨h1, h2, ⟨z, hz, γ, hxz, hγ⟩, ⟨lam, hlam, hsub, heq⟩⟩⟩

/-- Exact equivalence of empirical risk minimization for both predictability and suboptimality
loss for a general proper cone `Kcone` under compactness and primal Slater regularity. -/
theorem thm_convex_conic {n l p K N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    (hSlater : ∃ z₀ : EuclideanSpace ℝ (Fin p),
      matMulCLM H z₀ - h ∈ interior (Kcone : Set (EuclideanSpace ℝ (Fin l))))
    (hcomp : IsCompact (conicPrimitiveSet H h Kcone))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (pairNorm : ℝ × ℝ → ℝ) (hpnn : ∀ q, 0 ≤ pairNorm q) :
    ermPredOptVal c (conicPrimitiveSet H h Kcone) xData sData =
        reformPredOptVal c H h Kcone xData sData ∧
      ermSuboptOptValWith pairNorm c (conicPrimitiveSet H h Kcone) xData sData =
        reformSuboptOptValWith pairNorm c H h Kcone xData sData := by
  obtain ⟨z₀, hz₀⟩ := hSlater
  have hZ : (conicPrimitiveSet H h Kcone).Nonempty :=
    ⟨z₀, mem_conicPrimitiveSet_iff.mpr (interior_subset hz₀)⟩
  refine thm_convex_of_pointwise hN c xData sData pairNorm hpnn (fun A b cc x γ ↦ ?_)
    (fun A b cc x γf γo ↦ ?_)
  · rw [conicConstraint_le_zero_iff hZ hcomp, predSubopt_reform_conic ⟨z₀, hz₀⟩ hcomp]
    exact ⟨fun ⟨⟨z, hz, hxz⟩, ⟨lam, hlam, hsub, heq⟩⟩ ↦ ⟨z, lam, hz, hlam, hxz, heq, hsub⟩,
      fun ⟨z, lam, hz, hlam, hxz, heq, hsub⟩ ↦ ⟨⟨z, hz, hxz⟩, ⟨lam, hlam, hsub, heq⟩⟩⟩
  · rw [conicConstraint_le_iff hZ hcomp, suboptGap_reform_conic ⟨z₀, hz₀⟩ hcomp]
    exact ⟨fun ⟨h1, h2, ⟨z, hz, γ, hxz, hγ⟩, ⟨lam, hlam, hsub, heq⟩⟩ ↦
        ⟨γ, z, lam, h1, h2, hxz, hγ, hz, hlam, heq, hsub⟩,
      fun ⟨γ, z, lam, h1, h2, hxz, hγ, hz, hlam, heq, hsub⟩ ↦
        ⟨h1, h2, ⟨z, hz, γ, hxz, hγ⟩, ⟨lam, hlam, hsub, heq⟩⟩⟩

/-- Unconditional exact reformulation on the second-order-cone Euclidean unit ball
`conicPrimitiveSet (socUnitBallH p) (socUnitBallh p) (finSecondOrderCone p)` (`{z | ‖z‖₂ ≤ 1}`),
discharging compactness and primal Slater regularity automatically. -/
theorem thm_convex_socUnitBall {n p K N : ℕ} (hN : 0 < N)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (pairNorm : ℝ × ℝ → ℝ) (hpnn : ∀ q, 0 ≤ pairNorm q) :
    ermPredOptVal c
        (conicPrimitiveSet (socUnitBallH p) (socUnitBallh p) (finSecondOrderCone p)) xData sData =
      reformPredOptVal c (socUnitBallH p) (socUnitBallh p) (finSecondOrderCone p) xData sData ∧
    ermSuboptOptValWith pairNorm c
        (conicPrimitiveSet (socUnitBallH p) (socUnitBallh p) (finSecondOrderCone p)) xData sData =
      reformSuboptOptValWith pairNorm c (socUnitBallH p) (socUnitBallh p) (finSecondOrderCone p)
        xData sData :=
  thm_convex_conic hN (exists_slater_socUnitBall p) (isCompact_conicPrimitiveSet_socUnitBall p)
    c xData sData pairNorm hpnn

end Reformulations

end Papers.arxiv_2505_15025
