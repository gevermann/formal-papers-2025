module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis Rousseas, Haejoon Lee, Dimos V.
   Dimarogonas, Dimitra Panagou, "Feasibility Analysis and Constraint Selection in
   Optimization-Based Controllers", arXiv:2505.05502v2, https://arxiv.org/abs/2505.05502v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05502.Defs
public import Papers.arxiv_2505_05502.ConstraintSelection
public import PaperLib.Dynamics.HybridSystem.HybridArc
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith

/-!
# Optimization-Based Controllers and Hybrid System Extension (`arXiv:2505.05502`)

Formalizes Sections 2.2 and 4.3 of Panagiotis Rousseas, Haejoon Lee, Dimos V. Dimarogonas, and
Dimitra Panagou, *Feasibility Analysis and Constraint Selection in Optimization-Based Controllers*,
`arXiv:2505.05502` (`main.tex`, lines 235–255, 834–894), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2505.05502».optControllerSet`, `Papers.«arxiv-2505.05502».qpObj`,
  `Papers.«arxiv-2505.05502».existsUnique_qpController`,
  `Papers.«arxiv-2505.05502».qpController`: optimization-based controller family, minimum-norm QP
  objective, convexity and closedness of `configAdmissibleSet`, existence and uniqueness of the
  minimum-norm QP control input, and well-defined QP feedback controller.
- `Papers.«arxiv-2505.05502».constraintHybridInclusion`,
  `Papers.«arxiv-2505.05502».constraintHybridInclusionTV`,
  `Papers.«arxiv-2505.05502».isForwardInvariant_feasibleConfigs_constraintHybridInclusion`,
  `Papers.«arxiv-2505.05502».jump_via_ica_mem_jumpMap`,
  `Papers.«arxiv-2505.05502».jump_via_lcs_mem_jumpMap`: hybrid system extension on
  `Dynamics.HybridInclusion`, forward invariance of feasible configurations, and discrete jumps
  via `iterativeConstraintAddition` and `localConfigurationSearch`.

## Source correspondence

- `\label{eq:opt:based:ctrler}`, `\label{eq:cbf-qp}`, `\label{eq:dynamics}`:
  `optControllerSet`, `qpObj`, `convex_configAdmissibleSet`, `isClosed_configAdmissibleSet`,
  `existsUnique_qpController`, `qpController`, `qpController_mem_configAdmissibleSet`,
  `isMinOn_qpController`.
- `\label{eq:dynamics:hybrid}`: `constraintHybridInclusion`, `constraintHybridInclusionTV`,
  `isForwardInvariant_feasibleConfigs_constraintHybridInclusion`, `jump_via_ica_mem_jumpMap`,
  `jump_via_lcs_mem_jumpMap`.
-/

public section

namespace Papers.arxiv_2505_05502

open scoped Matrix InnerProductSpace

/-! ### 1. Optimization-Based Controller and Minimum-Norm QP (`\label{eq:cbf-qp}`) -/

section QPController

variable {n m c : ℕ}

/-- The optimal controller set (`\label{eq:opt:based:ctrler}`): all inputs $u \in \mathcal{U}'(P)$
minimizing cost $k$ at state $x$ and time $t$. -/
def optControllerSet (A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ)
    (B : (Fin n → ℝ) → ℝ → Fin c → ℝ) (P : Fin c → ℝ) (k : (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (t : ℝ) : Set (Fin m → ℝ) :=
  {u ∈ configAdmissibleSet (A x t) (B x t) P |
    IsMinOn k (configAdmissibleSet (A x t) (B x t) P) u}

/-- Definitional unfolding of `optControllerSet`. -/
lemma optControllerSet_def (A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ)
    (B : (Fin n → ℝ) → ℝ → Fin c → ℝ) (P : Fin c → ℝ) (k : (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    optControllerSet A B P k x t =
      {u ∈ configAdmissibleSet (A x t) (B x t) P |
        IsMinOn k (configAdmissibleSet (A x t) (B x t) P) u} := by
  rfl

/-- Membership characterization for `optControllerSet`. -/
@[simp, grind =]
lemma mem_optControllerSet_iff {A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ}
    {B : (Fin n → ℝ) → ℝ → Fin c → ℝ} {P : Fin c → ℝ} {k : (Fin m → ℝ) → ℝ}
    {x : Fin n → ℝ} {t : ℝ} {u : Fin m → ℝ} :
    u ∈ optControllerSet A B P k x t ↔
      u ∈ configAdmissibleSet (A x t) (B x t) P ∧
        IsMinOn k (configAdmissibleSet (A x t) (B x t) P) u := by
  rfl

/-- Minimum-norm QP objective $\|u - u_{\mathrm{ref}}\|_2^2$ (`\label{eq:cbf-qp}`). -/
noncomputable def qpObj (uRef u : Fin m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (u - uRef)‖ ^ 2

/-- Definitional unfolding of `qpObj`. -/
lemma qpObj_def (uRef u : Fin m → ℝ) :
    qpObj uRef u = ‖WithLp.toLp 2 (u - uRef)‖ ^ 2 := by
  rfl

/-- `qpObj` equals the sum of squared coordinate differences. -/
theorem qpObj_eq_sum_sq (uRef u : Fin m → ℝ) :
    qpObj uRef u = ∑ i : Fin m, (u i - uRef i) ^ 2 := by
  rw [qpObj_def, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- `qpObj` is everywhere nonnegative. -/
theorem qpObj_nonneg (uRef u : Fin m → ℝ) : 0 ≤ qpObj uRef u := by
  rw [qpObj_def]
  exact sq_nonneg _

/-- The configuration-masked admissible input set $\mathcal{U}'(P)$ is convex. -/
theorem convex_configAdmissibleSet (A : Matrix (Fin m) (Fin c) ℝ) (B P : Fin c → ℝ) :
    Convex ℝ (configAdmissibleSet A B P) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_configAdmissibleSet_iff] at hu₁ hu₂ ⊢
  intro i
  have hlin : (Matrix.diagonal P *ᵥ (Aᵀ *ᵥ (a • u₁ + b • u₂))) i =
      a * (Matrix.diagonal P *ᵥ (Aᵀ *ᵥ u₁)) i +
        b * (Matrix.diagonal P *ᵥ (Aᵀ *ᵥ u₂)) i := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [smul_eq_mul]
  rw [hlin]
  have h1 := mul_le_mul_of_nonneg_left (hu₁ i) ha
  have h2 := mul_le_mul_of_nonneg_left (hu₂ i) hb
  have h3 : a * (Matrix.diagonal P *ᵥ B) i + b * (Matrix.diagonal P *ᵥ B) i =
      (Matrix.diagonal P *ᵥ B) i := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- The configuration-masked admissible input set $\mathcal{U}'(P)$ is closed in
`Fin m → ℝ`. -/
theorem isClosed_configAdmissibleSet (A : Matrix (Fin m) (Fin c) ℝ) (B P : Fin c → ℝ) :
    IsClosed (configAdmissibleSet A B P) := by
  have heq : configAdmissibleSet A B P =
      ⋂ i : Fin c, (fun u : Fin m → ℝ ↦ (Matrix.diagonal P *ᵥ (Aᵀ *ᵥ u)) i) ⁻¹'
        Set.Iic ((Matrix.diagonal P *ᵥ B) i) := by
    ext u
    simp [mem_configAdmissibleSet_iff, Pi.le_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_Iic.preimage ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  fun_prop

/-- Existence and uniqueness of the minimum-norm QP minimizer whenever
`(configAdmissibleSet A B P).Nonempty`. -/
theorem existsUnique_qpController_of_nonempty {A : Matrix (Fin m) (Fin c) ℝ}
    {B P : Fin c → ℝ} {uRef : Fin m → ℝ} (hne : (configAdmissibleSet A B P).Nonempty) :
    ∃! uStar : Fin m → ℝ, uStar ∈ configAdmissibleSet A B P ∧
      IsMinOn (qpObj uRef) (configAdmissibleSet A B P) uStar := by
  let K : Set (EuclideanSpace ℝ (Fin m)) := WithLp.ofLp ⁻¹' configAdmissibleSet A B P
  have hK_ne : K.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hne
    exact ⟨WithLp.toLp 2 u₀, hu₀⟩
  have hK_closed : IsClosed K :=
    (isClosed_configAdmissibleSet A B P).preimage
      (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin m ↦ ℝ))
  have hK_conv : Convex ℝ K := fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ by
    change WithLp.ofLp (a • v₁ + b • v₂) ∈ configAdmissibleSet A B P
    simpa [WithLp.ofLp_add, WithLp.ofLp_smul] using
      convex_configAdmissibleSet A B P hv₁ hv₂ ha hb hab
  obtain ⟨vStar, hvStar, hvMin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv (WithLp.toLp 2 uRef)
  let uStar : Fin m → ℝ := WithLp.ofLp vStar
  have huStar_mem : uStar ∈ configAdmissibleSet A B P := hvStar
  have huStar_min : IsMinOn (qpObj uRef) (configAdmissibleSet A B P) uStar := by
    rw [isMinOn_iff]
    intro u hu
    rw [qpObj_def, qpObj_def]
    have hbdd : BddBelow
        (Set.range fun w : K ↦ ‖WithLp.toLp 2 uRef - (w : EuclideanSpace ℝ (Fin m))‖) :=
      ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
    have hci : (⨅ w : K, ‖WithLp.toLp 2 uRef - (w : EuclideanSpace ℝ (Fin m))‖) ≤
        ‖WithLp.toLp 2 uRef - WithLp.toLp 2 u‖ :=
      ciInf_le hbdd ⟨WithLp.toLp 2 u, hu⟩
    have h1 : ‖WithLp.toLp 2 uStar - WithLp.toLp 2 uRef‖ ≤
        ‖WithLp.toLp 2 u - WithLp.toLp 2 uRef‖ := by
      rw [norm_sub_rev, norm_sub_rev (WithLp.toLp 2 u)]
      exact hvMin.trans_le hci
    rw [← WithLp.toLp_sub, ← WithLp.toLp_sub] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine ⟨uStar, ⟨huStar_mem, huStar_min⟩, fun u ⟨hu_mem, hu_min⟩ ↦ ?_⟩
  have hobj_eq : qpObj uRef u = qpObj uRef uStar :=
    le_antisymm (isMinOn_iff.mp hu_min _ huStar_mem) (isMinOn_iff.mp huStar_min _ hu_mem)
  let uMid : Fin m → ℝ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uStar
  have huMid_mem : uMid ∈ configAdmissibleSet A B P :=
    convex_configAdmissibleSet A B P hu_mem huStar_mem (by norm_num) (by norm_num) (by norm_num)
  have huMid_le : qpObj uRef u ≤ qpObj uRef uMid :=
    hobj_eq ▸ isMinOn_iff.mp huStar_min uMid huMid_mem
  let a : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (u - uRef)
  let b : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (uStar - uRef)
  have hab_mid : WithLp.toLp 2 (uMid - uRef) = (1 / 2 : ℝ) • (a + b) := by
    ext i
    simp [uMid, a, b]
    ring
  have hab_diff : a - b = WithLp.toLp 2 (u - uStar) := by
    ext i
    simp [a, b]
  have hpara := parallelogram_law_with_norm ℝ a b
  have hmid_norm : ‖a + b‖ ^ 2 = 4 * qpObj uRef uMid := by
    rw [qpObj_def, hab_mid, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    ring
  have ha_sq : ‖a‖ ^ 2 = qpObj uRef u := by rw [qpObj_def]
  have hb_sq : ‖b‖ ^ 2 = qpObj uRef uStar := by rw [qpObj_def]
  rw [hmid_norm, ha_sq, hb_sq, hobj_eq] at hpara
  have hdiff_zero : ‖a - b‖ ^ 2 ≤ 0 := by linarith
  have hdiff_eq : a - b = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_zero (sq_nonneg _)))
  exact sub_eq_zero.mp (by
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hdiff_eq) i
    simpa [hab_diff] using hi)

/-- Existence and uniqueness of the minimum-norm QP minimizer (`\label{eq:cbf-qp}`) for every
feasible configuration `IsFeasibleConfig A B P`. -/
theorem existsUnique_qpController {A : Matrix (Fin m) (Fin c) ℝ} {B P : Fin c → ℝ}
    {uRef : Fin m → ℝ} (hfeas : IsFeasibleConfig A B P) :
    ∃! uStar : Fin m → ℝ, uStar ∈ configAdmissibleSet A B P ∧
      IsMinOn (qpObj uRef) (configAdmissibleSet A B P) uStar :=
  existsUnique_qpController_of_nonempty (isFeasibleConfig_iff.mp hfeas).2

/-- The minimum-norm QP controller $\pi_{A,B}(P, x, t)$ (`\label{eq:cbf-qp}`), returning the
unique minimizer of $\|u - u_{\mathrm{ref}}\|_2^2$ on $\mathcal{U}'(P)$ when nonempty and
`uRef` otherwise. -/
noncomputable def qpController (A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ)
    (B : (Fin n → ℝ) → ℝ → Fin c → ℝ) (uRef : Fin m → ℝ) (P : Fin c → ℝ)
    (x : Fin n → ℝ) (t : ℝ) : Fin m → ℝ :=
  @dite _ ((configAdmissibleSet (A x t) (B x t) P).Nonempty) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_qpController_of_nonempty (uRef := uRef) h).exists)
    (fun _ ↦ uRef)

/-- Definitional unfolding of `qpController`. -/
lemma qpController_def (A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ)
    (B : (Fin n → ℝ) → ℝ → Fin c → ℝ) (uRef : Fin m → ℝ) (P : Fin c → ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    qpController A B uRef P x t =
      @dite _ ((configAdmissibleSet (A x t) (B x t) P).Nonempty) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (existsUnique_qpController_of_nonempty (uRef := uRef) h).exists)
        (fun _ ↦ uRef) := by
  rfl

/-- Under `IsFeasibleConfig (A x t) (B x t) P`, `qpController` belongs to
`configAdmissibleSet (A x t) (B x t) P`. -/
theorem qpController_mem_configAdmissibleSet
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ}
    {B : (Fin n → ℝ) → ℝ → Fin c → ℝ} {uRef : Fin m → ℝ} {P : Fin c → ℝ}
    {x : Fin n → ℝ} {t : ℝ} (hfeas : IsFeasibleConfig (A x t) (B x t) P) :
    qpController A B uRef P x t ∈ configAdmissibleSet (A x t) (B x t) P := by
  have hne : (configAdmissibleSet (A x t) (B x t) P).Nonempty :=
    (isFeasibleConfig_iff.mp hfeas).2
  rw [qpController_def]
  split_ifs
  exact (Classical.choose_spec (existsUnique_qpController_of_nonempty (uRef := uRef) hne).exists).1

/-- Under `IsFeasibleConfig (A x t) (B x t) P`, `qpController` minimizes `qpObj uRef` over
`configAdmissibleSet (A x t) (B x t) P`. -/
theorem isMinOn_qpController
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ}
    {B : (Fin n → ℝ) → ℝ → Fin c → ℝ} {uRef : Fin m → ℝ} {P : Fin c → ℝ}
    {x : Fin n → ℝ} {t : ℝ} (hfeas : IsFeasibleConfig (A x t) (B x t) P) :
    IsMinOn (qpObj uRef) (configAdmissibleSet (A x t) (B x t) P)
      (qpController A B uRef P x t) := by
  have hne : (configAdmissibleSet (A x t) (B x t) P).Nonempty :=
    (isFeasibleConfig_iff.mp hfeas).2
  rw [qpController_def]
  split_ifs
  exact (Classical.choose_spec (existsUnique_qpController_of_nonempty (uRef := uRef) hne).exists).2

/-- Under `IsFeasibleConfig (A x t) (B x t) P`, `qpController` belongs to `optControllerSet`. -/
theorem qpController_mem_optControllerSet
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ}
    {B : (Fin n → ℝ) → ℝ → Fin c → ℝ} {uRef : Fin m → ℝ} {P : Fin c → ℝ}
    {x : Fin n → ℝ} {t : ℝ} (hfeas : IsFeasibleConfig (A x t) (B x t) P) :
    qpController A B uRef P x t ∈ optControllerSet A B P (qpObj uRef) x t :=
  ⟨qpController_mem_configAdmissibleSet hfeas, isMinOn_qpController hfeas⟩

/-- Any admissible minimizer of `qpObj uRef` equals `qpController`. -/
theorem qpController_eq_of_isMinOn
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ}
    {B : (Fin n → ℝ) → ℝ → Fin c → ℝ} {uRef : Fin m → ℝ} {P : Fin c → ℝ}
    {x : Fin n → ℝ} {t : ℝ} {u : Fin m → ℝ}
    (hu_mem : u ∈ configAdmissibleSet (A x t) (B x t) P)
    (hu_min : IsMinOn (qpObj uRef) (configAdmissibleSet (A x t) (B x t) P) u) :
    qpController A B uRef P x t = u := by
  have hne : (configAdmissibleSet (A x t) (B x t) P).Nonempty := ⟨u, hu_mem⟩
  have huniq := existsUnique_qpController_of_nonempty (uRef := uRef) hne
  rw [qpController_def]
  split_ifs
  exact huniq.unique (Classical.choose_spec huniq.exists) ⟨hu_mem, hu_min⟩

end QPController

/-! ### 2. Hybrid System Extension (`\label{eq:dynamics:hybrid}`) -/

section HybridExtension

variable {n m c k : ℕ}

/-- Hybrid system extension $\mathcal{H}$ (`\label{eq:dynamics:hybrid}`) on the state-configuration
space $\mathbb{R}^n \times \mathbb{R}^c$ in `Dynamics.HybridInclusion`. -/
def constraintHybridInclusion (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin c) ℝ) (B : Fin c → ℝ) :
    Dynamics.HybridInclusion ((Fin n → ℝ) × (Fin c → ℝ)) where
  flowSet := {xp | IsFeasibleConfig A B xp.2}
  flowMap := fun xp ↦ {v | ∃ u ∈ configAdmissibleSet A B xp.2, v = (f xp.1 + g xp.1 *ᵥ u, 0)}
  jumpSet := {xp | IsConfig xp.2 ∧ ¬ IsFeasibleConfig A B xp.2}
  jumpMap := fun xp ↦ {q | q.1 = xp.1 ∧ IsFeasibleConfig A B q.2}

/-- Definitional unfolding of `constraintHybridInclusion`. -/
lemma constraintHybridInclusion_def (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin c) ℝ)
    (B : Fin c → ℝ) :
    constraintHybridInclusion f g A B =
      Dynamics.HybridInclusion.mk {xp | IsFeasibleConfig A B xp.2}
        (fun xp ↦ {v | ∃ u ∈ configAdmissibleSet A B xp.2, v = (f xp.1 + g xp.1 *ᵥ u, 0)})
        {xp | IsConfig xp.2 ∧ ¬ IsFeasibleConfig A B xp.2}
        (fun xp ↦ {q | q.1 = xp.1 ∧ IsFeasibleConfig A B q.2}) := by rfl

/-- Flow set of `constraintHybridInclusion`. -/
@[simp, grind =] lemma constraintHybridInclusion_flowSet (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin c) ℝ)
    (B : Fin c → ℝ) :
    (constraintHybridInclusion f g A B).flowSet = {xp | IsFeasibleConfig A B xp.2} := by rfl

/-- Flow map of `constraintHybridInclusion`. -/
@[simp, grind =] lemma constraintHybridInclusion_flowMap (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin c) ℝ)
    (B : Fin c → ℝ) (xp : (Fin n → ℝ) × (Fin c → ℝ)) :
    (constraintHybridInclusion f g A B).flowMap xp =
      {v | ∃ u ∈ configAdmissibleSet A B xp.2, v = (f xp.1 + g xp.1 *ᵥ u, 0)} := by rfl

/-- Jump set of `constraintHybridInclusion`. -/
@[simp, grind =] lemma constraintHybridInclusion_jumpSet (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin c) ℝ)
    (B : Fin c → ℝ) :
    (constraintHybridInclusion f g A B).jumpSet =
      {xp | IsConfig xp.2 ∧ ¬ IsFeasibleConfig A B xp.2} := by rfl

/-- Jump map of `constraintHybridInclusion`. -/
@[simp, grind =] lemma constraintHybridInclusion_jumpMap (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin c) ℝ)
    (B : Fin c → ℝ) (xp : (Fin n → ℝ) × (Fin c → ℝ)) :
    (constraintHybridInclusion f g A B).jumpMap xp =
      {q | q.1 = xp.1 ∧ IsFeasibleConfig A B q.2} := by rfl

private lemma eq_of_continuousOn_Icc_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn ψ (Set.Icc a b)) (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt ψ 0 t) :
    ψ b = ψ a := by
  have hdiff : DifferentiableOn ℝ ψ (Set.Ioo a b) := fun t ht ↦
    (hderiv t ht).differentiableAt.differentiableWithinAt
  have heq0 : (Set.Ioo a b).EqOn (deriv ψ) 0 := fun t ht ↦ (hderiv t ht).deriv
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff heq0
  have ha_tend : Filter.Tendsto ψ (nhdsWithin a (Set.Ioo a b)) (nhds (ψ a)) :=
    (hcont a (Set.left_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
  have hb_tend : Filter.Tendsto ψ (nhdsWithin b (Set.Ioo a b)) (nhds (ψ b)) :=
    (hcont b (Set.right_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_mono b Set.Ioo_subset_Icc_self)
  have hca_tend : Filter.Tendsto ψ (nhdsWithin a (Set.Ioo a b)) (nhds c) :=
    tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ (hc t ht).symm)
  have hcb_tend : Filter.Tendsto ψ (nhdsWithin b (Set.Ioo a b)) (nhds c) :=
    tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ (hc t ht).symm)
  have ha_ne : (nhdsWithin a (Set.Ioo a b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hab.ne]; exact Set.left_mem_Icc.mpr hab.le)
  have hb_ne : (nhdsWithin b (Set.Ioo a b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hab.ne]; exact Set.right_mem_Icc.mpr hab.le)
  exact (tendsto_nhds_unique hb_tend hcb_tend).trans (tendsto_nhds_unique ha_tend hca_tend).symm

/-- Every feasible configuration set `{xp | IsFeasibleConfig A B xp.2}` is forward invariant under
`constraintHybridInclusion f g A B`. -/
theorem isForwardInvariant_feasibleConfigs_constraintHybridInclusion
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin c) ℝ) (B : Fin c → ℝ) :
    (constraintHybridInclusion f g A B).IsForwardInvariant {xp | IsFeasibleConfig A B xp.2} := by
  refine Dynamics.HybridInclusion.isForwardInvariant_of_step ?_ ?_
  · intro E_dom φ hsol j a b hab ha hb hPa
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hPa
    · have hcont : ContinuousOn (fun s ↦ (φ (s, j)).2) (Set.Icc a b) :=
        continuous_snd.comp_continuousOn (hsol.isHybridArc.continuousOn_Icc_of_mem ha hb)
      have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s ↦ (φ (s, j)).2) 0 t := by
        intro t ht
        have ht_int : t ∈ interior (Dynamics.hybridTimeSlice E_dom j) :=
          interior_maximal (Set.Ioo_subset_Icc_self.trans
            (hsol.isHybridTimeDomain.Icc_subset_hybridTimeSlice ha hb)) isOpen_Ioo ht
        obtain ⟨v, hv_mem, hv_deriv⟩ := hsol.exists_hasDerivAt ht_int
        rw [constraintHybridInclusion_flowMap] at hv_mem
        rcases hv_mem with ⟨u, _, rfl⟩
        exact hv_deriv.snd
      have heq : (φ (b, j)).2 = (φ (a, j)).2 :=
        eq_of_continuousOn_Icc_hasDerivAt_zero hlt hcont hderiv
      simpa [heq] using hPa
  · intro xp _ _ q hq
    rw [constraintHybridInclusion_jumpMap] at hq
    exact hq.2

/-- Time-varying augmented hybrid inclusion (`\label{eq:dynamics:hybrid}`) on
`(Fin n → ℝ) × ℝ × (Fin c → ℝ)` tracking `(x, t, P)` with $\dot{t} = 1$, state- and
time-dependent constraints `A(x, t), B(x, t)`, and jump policy `V(t, x, P)`. -/
def constraintHybridInclusionTV (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ)
    (B : (Fin n → ℝ) → ℝ → Fin c → ℝ)
    (V : ℝ × (Fin n → ℝ) × (Fin c → ℝ) → Fin c → ℝ) :
    Dynamics.HybridInclusion ((Fin n → ℝ) × ℝ × (Fin c → ℝ)) where
  flowSet := {xtp | IsFeasibleConfig (A xtp.1 xtp.2.1) (B xtp.1 xtp.2.1) xtp.2.2}
  flowMap := fun xtp ↦
    {v | ∃ u ∈ configAdmissibleSet (A xtp.1 xtp.2.1) (B xtp.1 xtp.2.1) xtp.2.2,
      v = (f xtp.1 + g xtp.1 *ᵥ u, 1, 0)}
  jumpSet := {xtp | IsConfig xtp.2.2 ∧
    ¬ IsFeasibleConfig (A xtp.1 xtp.2.1) (B xtp.1 xtp.2.1) xtp.2.2}
  jumpMap := fun xtp ↦ {(xtp.1, xtp.2.1, V (xtp.2.1, xtp.1, xtp.2.2))}

/-- Definitional unfolding of `constraintHybridInclusionTV`. -/
lemma constraintHybridInclusionTV_def (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ)
    (B : (Fin n → ℝ) → ℝ → Fin c → ℝ) (V : ℝ × (Fin n → ℝ) × (Fin c → ℝ) → Fin c → ℝ) :
    constraintHybridInclusionTV f g A B V =
      Dynamics.HybridInclusion.mk
        {xtp | IsFeasibleConfig (A xtp.1 xtp.2.1) (B xtp.1 xtp.2.1) xtp.2.2}
        (fun xtp ↦ {v | ∃ u ∈ configAdmissibleSet (A xtp.1 xtp.2.1) (B xtp.1 xtp.2.1) xtp.2.2,
          v = (f xtp.1 + g xtp.1 *ᵥ u, 1, 0)})
        {xtp | IsConfig xtp.2.2 ∧
          ¬ IsFeasibleConfig (A xtp.1 xtp.2.1) (B xtp.1 xtp.2.1) xtp.2.2}
        (fun xtp ↦ {(xtp.1, xtp.2.1, V (xtp.2.1, xtp.1, xtp.2.2))}) := by rfl

/-- Flow set of `constraintHybridInclusionTV`. -/
@[simp, grind =] lemma constraintHybridInclusionTV_flowSet (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ)
    (B : (Fin n → ℝ) → ℝ → Fin c → ℝ) (V : ℝ × (Fin n → ℝ) × (Fin c → ℝ) → Fin c → ℝ) :
    (constraintHybridInclusionTV f g A B V).flowSet =
      {xtp | IsFeasibleConfig (A xtp.1 xtp.2.1) (B xtp.1 xtp.2.1) xtp.2.2} := by rfl

/-- Flow map of `constraintHybridInclusionTV`. -/
@[simp, grind =] lemma constraintHybridInclusionTV_flowMap (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ)
    (B : (Fin n → ℝ) → ℝ → Fin c → ℝ) (V : ℝ × (Fin n → ℝ) × (Fin c → ℝ) → Fin c → ℝ)
    (xtp : (Fin n → ℝ) × ℝ × (Fin c → ℝ)) :
    (constraintHybridInclusionTV f g A B V).flowMap xtp =
      {v | ∃ u ∈ configAdmissibleSet (A xtp.1 xtp.2.1) (B xtp.1 xtp.2.1) xtp.2.2,
        v = (f xtp.1 + g xtp.1 *ᵥ u, 1, 0)} := by rfl

/-- Jump set of `constraintHybridInclusionTV`. -/
@[simp, grind =] lemma constraintHybridInclusionTV_jumpSet (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ)
    (B : (Fin n → ℝ) → ℝ → Fin c → ℝ) (V : ℝ × (Fin n → ℝ) × (Fin c → ℝ) → Fin c → ℝ) :
    (constraintHybridInclusionTV f g A B V).jumpSet =
      {xtp | IsConfig xtp.2.2 ∧
        ¬ IsFeasibleConfig (A xtp.1 xtp.2.1) (B xtp.1 xtp.2.1) xtp.2.2} := by rfl

/-- Jump map of `constraintHybridInclusionTV`. -/
@[simp, grind =] lemma constraintHybridInclusionTV_jumpMap (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ)
    (B : (Fin n → ℝ) → ℝ → Fin c → ℝ) (V : ℝ × (Fin n → ℝ) × (Fin c → ℝ) → Fin c → ℝ)
    (xtp : (Fin n → ℝ) × ℝ × (Fin c → ℝ)) :
    (constraintHybridInclusionTV f g A B V).jumpMap xtp =
      {(xtp.1, xtp.2.1, V (xtp.2.1, xtp.1, xtp.2.2))} := by rfl

/-- Along any continuous flow slice of `constraintHybridInclusionTV`, the configuration vector
remains constant. -/
theorem slice_config_const_constraintHybridInclusionTV
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ}
    {B : (Fin n → ℝ) → ℝ → Fin c → ℝ}
    {V : ℝ × (Fin n → ℝ) × (Fin c → ℝ) → Fin c → ℝ}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → (Fin n → ℝ) × ℝ × (Fin c → ℝ)}
    (hsol : (constraintHybridInclusionTV f g A B V).IsSolution E_dom φ)
    {j : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : (a, j) ∈ E_dom) (hb : (b, j) ∈ E_dom) :
    (φ (b, j)).2.2 = (φ (a, j)).2.2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hcont : ContinuousOn (fun s ↦ (φ (s, j)).2.2) (Set.Icc a b) :=
      continuous_snd.comp_continuousOn
        (continuous_snd.comp_continuousOn (hsol.isHybridArc.continuousOn_Icc_of_mem ha hb))
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s ↦ (φ (s, j)).2.2) 0 t := by
      intro t ht
      have ht_int : t ∈ interior (Dynamics.hybridTimeSlice E_dom j) :=
        interior_maximal (Set.Ioo_subset_Icc_self.trans
          (hsol.isHybridTimeDomain.Icc_subset_hybridTimeSlice ha hb)) isOpen_Ioo ht
      obtain ⟨v, hv_mem, hv_deriv⟩ := hsol.exists_hasDerivAt ht_int
      rw [constraintHybridInclusionTV_flowMap] at hv_mem
      rcases hv_mem with ⟨u, _, rfl⟩
      exact hv_deriv.snd.snd
    exact eq_of_continuousOn_Icc_hasDerivAt_zero hlt hcont hderiv

/-- Along any continuous flow slice of `constraintHybridInclusionTV`, the clock state advances
at unit rate: `(φ (b, j)).2.1 = (φ (a, j)).2.1 + (b - a)`. -/
theorem slice_time_eq_constraintHybridInclusionTV
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ}
    {B : (Fin n → ℝ) → ℝ → Fin c → ℝ}
    {V : ℝ × (Fin n → ℝ) × (Fin c → ℝ) → Fin c → ℝ}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → (Fin n → ℝ) × ℝ × (Fin c → ℝ)}
    (hsol : (constraintHybridInclusionTV f g A B V).IsSolution E_dom φ)
    {j : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : (a, j) ∈ E_dom) (hb : (b, j) ∈ E_dom) :
    (φ (b, j)).2.1 = (φ (a, j)).2.1 + (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun s ↦ (φ (s, j)).2.1 - s) (Set.Icc a b) :=
      (continuous_fst.comp_continuousOn
        (continuous_snd.comp_continuousOn (hsol.isHybridArc.continuousOn_Icc_of_mem ha hb))).sub
        continuousOn_id
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s ↦ (φ (s, j)).2.1 - s) 0 t := by
      intro t ht
      have ht_int : t ∈ interior (Dynamics.hybridTimeSlice E_dom j) :=
        interior_maximal (Set.Ioo_subset_Icc_self.trans
          (hsol.isHybridTimeDomain.Icc_subset_hybridTimeSlice ha hb)) isOpen_Ioo ht
      obtain ⟨v, hv_mem, hv_deriv⟩ := hsol.exists_hasDerivAt ht_int
      rw [constraintHybridInclusionTV_flowMap] at hv_mem
      rcases hv_mem with ⟨u, _, rfl⟩
      exact HasDerivAt.congr_deriv (HasDerivAt.sub hv_deriv.snd.fst (hasDerivAt_id t))
        (sub_self 1)
    have heq := eq_of_continuousOn_Icc_hasDerivAt_zero hlt hcont hderiv
    linarith

/-- Whenever jump update `V` returns binary configurations on `jumpSet`, the set
`{xtp | IsConfig xtp.2.2}` is forward invariant under `constraintHybridInclusionTV`. -/
theorem isForwardInvariant_isConfig_constraintHybridInclusionTV
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ}
    {B : (Fin n → ℝ) → ℝ → Fin c → ℝ}
    {V : ℝ × (Fin n → ℝ) × (Fin c → ℝ) → Fin c → ℝ}
    (hV : ∀ t x P, IsConfig P → ¬ IsFeasibleConfig (A x t) (B x t) P →
      IsConfig (V (t, x, P))) :
    (constraintHybridInclusionTV f g A B V).IsForwardInvariant {xtp | IsConfig xtp.2.2} := by
  refine Dynamics.HybridInclusion.isForwardInvariant_of_step ?_ ?_
  · intro E_dom φ hsol j a b hab ha hb hPa
    rw [Set.mem_ofPred_eq] at hPa ⊢
    rwa [slice_config_const_constraintHybridInclusionTV hsol hab ha hb]
  · intro xtp hcfg hjump q hq
    rw [constraintHybridInclusionTV_jumpSet] at hjump
    rw [constraintHybridInclusionTV_jumpMap, Set.mem_singleton_iff] at hq
    subst hq
    exact hV xtp.2.1 xtp.1 xtp.2.2 hcfg hjump.2

/-- Whenever jump update `V` yields feasible configurations on `jumpSet`, every post-jump state
of `constraintHybridInclusionTV` lands in `flowSet`. -/
theorem postJump_mem_flowSet_constraintHybridInclusionTV
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin m) (Fin c) ℝ}
    {B : (Fin n → ℝ) → ℝ → Fin c → ℝ}
    {V : ℝ × (Fin n → ℝ) × (Fin c → ℝ) → Fin c → ℝ}
    (hV : ∀ t x P, IsConfig P → ¬ IsFeasibleConfig (A x t) (B x t) P →
      IsFeasibleConfig (A x t) (B x t) (V (t, x, P)))
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → (Fin n → ℝ) × ℝ × (Fin c → ℝ)}
    (hsol : (constraintHybridInclusionTV f g A B V).IsSolution E_dom φ)
    {t : ℝ} {j : ℕ} (htj : (t, j) ∈ E_dom) (htj1 : (t, j + 1) ∈ E_dom) :
    φ (t, j + 1) ∈ (constraintHybridInclusionTV f g A B V).flowSet := by
  have hjump := hsol.mem_jumpSet htj htj1
  have hmap := hsol.mem_jumpMap htj htj1
  rw [constraintHybridInclusionTV_jumpSet] at hjump
  rw [constraintHybridInclusionTV_jumpMap, Set.mem_singleton_iff] at hmap
  rw [hmap, constraintHybridInclusionTV_flowSet]
  exact hV (φ (t, j)).2.1 (φ (t, j)).1 (φ (t, j)).2.2 hjump.1 hjump.2

/-- Jumping via `iterativeConstraintAddition` (`\label{alg:iter}`) lands in
`(constraintHybridInclusion f g A B).jumpMap (x, P)` and yields a unique well-defined
`qpController` input. -/
theorem jump_via_ica_mem_jumpMap
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin c) ℝ} {N_A : Matrix (Fin c) (Fin k) ℝ} {B P : Fin c → ℝ}
    {n_h : ℕ} (hN : IsNullspaceBasis A N_A) (hhard : HardConstraintsCompatible A B n_h)
    (hP : IsConfig P) (x : Fin n → ℝ) (uRef : Fin m → ℝ) (t : ℝ) :
    let P_next := (iterativeConstraintAddition N_A (reducedB N_A B) n_h P).1
    (x, P_next) ∈ (constraintHybridInclusion f g A B).jumpMap (x, P) ∧
      IsFeasibleConfig A B P_next ∧
      (∃! uStar : Fin m → ℝ, uStar ∈ configAdmissibleSet A B P_next ∧
        IsMinOn (qpObj uRef) (configAdmissibleSet A B P_next) uStar) ∧
      qpController (fun _ _ ↦ A) (fun _ _ ↦ B) uRef P_next x t ∈
        configAdmissibleSet A B P_next ∧
      IsMinOn (qpObj uRef) (configAdmissibleSet A B P_next)
        (qpController (fun _ _ ↦ A) (fun _ _ ↦ B) uRef P_next x t) := by
  obtain ⟨P_out, _, hres, hfeas, _⟩ :=
    isFeasibleConfig_iterativeConstraintAddition hN hhard hP
  have hPnext_feas :
      IsFeasibleConfig A B (iterativeConstraintAddition N_A (reducedB N_A B) n_h P).1 := by
    simpa [hres] using hfeas
  refine ⟨⟨rfl, hPnext_feas⟩, hPnext_feas, existsUnique_qpController hPnext_feas,
    qpController_mem_configAdmissibleSet (A := fun _ _ ↦ A) (B := fun _ _ ↦ B) hPnext_feas,
    isMinOn_qpController (A := fun _ _ ↦ A) (B := fun _ _ ↦ B) hPnext_feas⟩

/-- Jumping via `localConfigurationSearch` (`\label{alg:local_search}`) lands in
`(constraintHybridInclusion f g A B).jumpMap (x, P)` and yields a unique well-defined
`qpController` input. -/
theorem jump_via_lcs_mem_jumpMap
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin c) ℝ} {N_A : Matrix (Fin c) (Fin k) ℝ}
    {B P P_prev nu_prev : Fin c → ℝ} {n_h D : ℕ}
    (hN : IsNullspaceBasis A N_A) (hhard : HardConstraintsCompatible A B n_h)
    (hP : IsConfig P) (x : Fin n → ℝ) (uRef : Fin m → ℝ) (t : ℝ) :
    let P_next := localConfigurationSearch N_A (reducedB N_A B) n_h D P P_prev nu_prev
    (x, P_next) ∈ (constraintHybridInclusion f g A B).jumpMap (x, P) ∧
      IsFeasibleConfig A B P_next ∧
      (∃! uStar : Fin m → ℝ, uStar ∈ configAdmissibleSet A B P_next ∧
        IsMinOn (qpObj uRef) (configAdmissibleSet A B P_next) uStar) ∧
      qpController (fun _ _ ↦ A) (fun _ _ ↦ B) uRef P_next x t ∈
        configAdmissibleSet A B P_next ∧
      IsMinOn (qpObj uRef) (configAdmissibleSet A B P_next)
        (qpController (fun _ _ ↦ A) (fun _ _ ↦ B) uRef P_next x t) := by
  have hPnext_feas :
      IsFeasibleConfig A B (localConfigurationSearch N_A (reducedB N_A B) n_h D P P_prev nu_prev) :=
    isFeasibleConfig_localConfigurationSearch hN hhard hP
  refine ⟨⟨rfl, hPnext_feas⟩, hPnext_feas, existsUnique_qpController hPnext_feas,
    qpController_mem_configAdmissibleSet (A := fun _ _ ↦ A) (B := fun _ _ ↦ B) hPnext_feas,
    isMinOn_qpController (A := fun _ _ ↦ A) (B := fun _ _ ↦ B) hPnext_feas⟩

end HybridExtension

end Papers.arxiv_2505_05502
