module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aron Karakai, Jaap Eising, Andrea
   Martinelli, Florian Dörfler, "Convergence Analysis of Distributed Optimization: A
   Dissipativity Framework", arXiv:2510.27645, https://arxiv.org/abs/2510.27645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27645.LureSystem
public import Papers.arxiv_2510_27645.Dissipativity
public import Papers.arxiv_2510_27645.Interconnection
public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Standing-Assumption-Compliant Counterexamples for Compiled Source Discrepancies

Rigorous formalizations of standing-assumption-compliant counterexamples for the compiled source
discrepancies in `main.tex` (`arXiv:2510.27645`), constructed
inside `namespace Papers.«arxiv-2510.27645»`.

## Main declarations

- **Note 1 (`lem:network-diss-LMI`)**:
  `gamma_interval_inverted_empty`, `lemma1_nonsymmetric_sector_counterexample`.
- **Note 2 (`thm:general-static-interconnection`)**:
  `erratum2Plant`, `erratum2Network`, `erratum2Cost`,
  `erratum2Storage`, `erratum2Network_isWellPosed`, `erratum2Storage_isIncDissipative`,
  `erratum2_nonquadratic_storage_counterexample`.
- **Note 3 (`prop:general-interconnection-weak`)**:
  `erratum3ScalarGrad`, `erratum3ScalarCost`, `erratum3Oracle`, `erratum3Cost`, `erratum3Grad`,
  `erratum3Plant`, `erratum3Network`, `erratum3Network_isWellPosed`,
  `erratum3Cost_hasFDerivAt`, `erratum3Cost_strictConvexOn`,
  `erratum3_strict_sector_bound`, `erratum3_detectable`, `erratum3_local_dissipativity`,
  `erratum3_strict_global_lmi`, `erratum3_traj_diff_lower_bound`,
  `erratum3_weak_interconnection_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27645v2`), Section III.B
(`lem:network-diss-LMI`, `thm:general-static-interconnection`,
`prop:general-interconnection-weak`):

1. **`lem:network-diss-LMI`**: omits explicit symmetry of `S_{\varphi_i}`; for skew-symmetric
   `S_\varphi`, quadratic incremental dissipativity holds while `localDissipationLMI` fails
   positive semidefiniteness (`gamma_interval_inverted_empty` also records `Set.Ioc 1 0 = ∅`,
   while `main.tex` v2 states `\gamma \in (0, 1]`).
2. **`thm:general-static-interconnection`**: omits the quadratic storage assumption on `V_i`
   from the theorem statement (relying on prose after Definition 3 and in the proof), whereas a
   quartic storage `V(\Delta x) = (\Delta x_0)^4` satisfies `IsIncDissipative` at rate
   `\gamma = 1 / 2` for `x^+ = (3 / 4) x` even though no positive definite quadratic contraction
   metric exists at rate `1 / 2`.
3. **`prop:general-interconnection-weak`**: asserts `\Delta x(k) \to 0` under detectability,
   strict sector bound, incremental dissipativity at `\gamma = 1`, and strict global LMI,
   applying autonomous LaSalle invariance to the non-autonomous incremental difference; a scalar
   strictly convex gradient system exhibits `x_1(k), x_2(k) \to -\infty` with
   `3 / 4 \le x_1(k) - x_2(k)` for all `k` and no fixed point.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_27645

/-! ### Global Interconnection LMI Helper -/

private lemma globalInterconnectionLMI_of_M_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n m p q r : ι → ℕ} {net : CoupledNetwork ι n m p q r} (hM : net.M = 0)
    (Q : ∀ i, Matrix (Fin (p i)) (Fin (p i)) ℝ)
    (S : ∀ i, Matrix (Fin (p i)) (Fin (m i)) ℝ)
    (R : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    globalInterconnectionLMI net Q S R = Matrix.blockDiagonal' Q := by
  rw [globalInterconnectionLMI_def, hM]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-! ### Erratum 1: Inverted Rate Interval and Skew-Symmetric Sector Matrix -/

/-- The inverted interval `(1, 0]` is empty. -/
theorem gamma_interval_inverted_empty : Set.Ioc (1 : ℝ) 0 = ∅ := by
  exact Set.Ioc_eq_empty (by norm_num)

/-- Counterexample showing that without symmetry of `Sφ`, quadratic incremental dissipativity
does not imply positive semidefiniteness of `localDissipationLMI`: with `P = 1 ≻ 0`,
`γ = 1 ∈ (0, 1]`, `α = 1 > 0`, symmetric `Q = S = R = 0`, and skew-symmetric
`Sφ = [[0, 1], [-1, 0]]`, every oracle satisfies `HasSectorBound φ Sφ` and the plant satisfies
`IsQuadIncDissipative`, yet `localDissipationLMI` is not positive semidefinite. -/
theorem lemma1_nonsymmetric_sector_counterexample :
    let Z₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sφ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks Z₁ I₁ (-I₁) Z₁
    I₁.PosDef ∧ (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧ (0 : ℝ) < 1 ∧
      Z₁.IsSymm ∧ Z₁.IsSymm ∧ Sφᵀ = -Sφ ∧
      (∀ Δz Δw : Fin 1 → ℝ, sectorSupply Sφ Δz Δw = 0) ∧
      (∀ φ : (Fin 1 → ℝ) → (Fin 1 → ℝ), HasSectorBound φ Sφ) ∧
      IsQuadIncDissipative (ltiStep Z₁ Z₁ Z₁) (ltiOut Z₁ Z₁ Z₁ I₁ Z₁ Z₁)
        (fun (y, z) (u, w) ↦ localSupplyRate 1 Sφ Z₁ Z₁ Z₁ z w y u) 1 I₁ ∧
      ¬ (localDissipationLMI Z₁ Z₁ Z₁ Z₁ Z₁ Z₁ I₁ Z₁ Z₁ I₁ 1 1 Sφ Z₁ Z₁ Z₁).PosSemidef := by
  intro Z₁ I₁ Sφ
  have hsup : ∀ Δz Δw : Fin 1 → ℝ, sectorSupply Sφ Δz Δw = 0 := fun Δz Δw ↦ by
    rw [sectorSupply_apply, Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, zero_add,
      add_zero, Matrix.one_mulVec, Matrix.neg_mulVec, sumElim_dotProduct_sumElim, dotProduct_neg,
      Z₁, I₁]
    rw [dotProduct_comm Δz Δw]
    ring
  have hsymm : Z₁.IsSymm := by simp [Z₁]
  have hskew : Sφᵀ = -Sφ := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Sφ, Z₁, I₁]
  have hwit := not_posSemidef_localDissipationLMI_skew_witness
  exact ⟨Matrix.PosDef.one, ⟨zero_lt_one, le_rfl⟩, zero_lt_one, hsymm, hsymm, hskew, hsup,
    fun φ z₁ z₂ ↦ by rw [hsup], hwit.1, hwit.2⟩

/-! ### Erratum 2: Non-Quadratic Storage Function and Exponential Contraction Failure -/

/-- Local LTI plant for the non-quadratic storage counterexample: `x⁺ = (3 / 4) x`, `y = x`,
`z = x`. -/
def erratum2Plant : LtiPlant 1 1 1 1 1 where
  A := (3 / 4 : ℝ) • 1; B := 0; G := 0; Ccon := 1; Dcon := 0; Hcon := 0
  Copt := 1; Dopt := 0; Hopt := 0

/-- Definitional equation for `erratum2Plant`. -/
theorem erratum2Plant_def :
    erratum2Plant = LtiPlant.mk ((3 / 4 : ℝ) • 1) 0 0 1 0 0 1 0 0 := by rfl

/-- `A` matrix of `erratum2Plant`. -/
@[simp, grind =] theorem erratum2Plant_A : erratum2Plant.A = (3 / 4 : ℝ) • 1 := by rfl
/-- `B` matrix of `erratum2Plant`. -/
@[simp, grind =] theorem erratum2Plant_B : erratum2Plant.B = 0 := by rfl
/-- `G` matrix of `erratum2Plant`. -/
@[simp, grind =] theorem erratum2Plant_G : erratum2Plant.G = 0 := by rfl
/-- `Ccon` matrix of `erratum2Plant`. -/
@[simp, grind =] theorem erratum2Plant_Ccon : erratum2Plant.Ccon = 1 := by rfl
/-- `Dcon` matrix of `erratum2Plant`. -/
@[simp, grind =] theorem erratum2Plant_Dcon : erratum2Plant.Dcon = 0 := by rfl
/-- `Hcon` matrix of `erratum2Plant`. -/
@[simp, grind =] theorem erratum2Plant_Hcon : erratum2Plant.Hcon = 0 := by rfl
/-- `Copt` matrix of `erratum2Plant`. -/
@[simp, grind =] theorem erratum2Plant_Copt : erratum2Plant.Copt = 1 := by rfl
/-- `Dopt` matrix of `erratum2Plant`. -/
@[simp, grind =] theorem erratum2Plant_Dopt : erratum2Plant.Dopt = 0 := by rfl
/-- `Hopt` matrix of `erratum2Plant`. -/
@[simp, grind =] theorem erratum2Plant_Hopt : erratum2Plant.Hopt = 0 := by rfl

/-- Single-agent scalar coupled network for the non-quadratic storage counterexample with
`M = 0` and oracle `φ = id`. -/
def erratum2Network :
    CoupledNetwork (Fin 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) where
  agents := fun _ ↦ LureAgent.mk erratum2Plant id
  M := 0

/-- Definitional equation for `erratum2Network`. -/
theorem erratum2Network_def :
    erratum2Network =
      CoupledNetwork.mk (fun _ ↦ LureAgent.mk erratum2Plant id) 0 := by rfl

/-- Agent `i` of `erratum2Network`. -/
@[simp, grind =] theorem erratum2Network_agents (i : Fin 1) :
    erratum2Network.agents i = LureAgent.mk erratum2Plant id := by rfl

/-- Coupling matrix `M` of `erratum2Network`. -/
@[simp, grind =] theorem erratum2Network_M : erratum2Network.M = 0 := by rfl

/-- Local cost function `f₁(z) = (1 / 2) * ‖z‖²` on `EuclideanSpace ℝ (Fin 1)`. -/
def erratum2Cost : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2

/-- Definitional equation for `erratum2Cost`. -/
theorem erratum2Cost_def :
    erratum2Cost = fun _ (z : EuclideanSpace ℝ (Fin 1)) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by rfl

/-- Evaluation of `erratum2Cost`. -/
@[simp, grind =] theorem erratum2Cost_apply (i : Fin 1) (z : EuclideanSpace ℝ (Fin 1)) :
    erratum2Cost i z = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by rfl

/-- Non-quadratic quartic positive definite storage function `V(Δx) = (Δx 0) ^ 4`. -/
def erratum2Storage (Δx : Fin 1 → ℝ) : ℝ := (Δx 0) ^ 4

/-- Definitional equation for `erratum2Storage`. -/
theorem erratum2Storage_def : erratum2Storage = fun Δx : Fin 1 → ℝ ↦ (Δx 0) ^ 4 := by rfl

/-- Evaluation of `erratum2Storage`. -/
@[simp, grind =] theorem erratum2Storage_apply (Δx : Fin 1 → ℝ) :
    erratum2Storage Δx = (Δx 0) ^ 4 := by rfl

/-- `erratum2Network` is well-posed. -/
theorem erratum2Network_isWellPosed : erratum2Network.IsWellPosed := by
  exact CoupledNetwork.isWellPosed_of_feedthrough_zero _ fun _ ↦ ⟨rfl, rfl, rfl⟩

/-- Closed-loop transition map of `erratum2Network` acts as scalar multiplication by `3 / 4`. -/
theorem erratum2Network_stepMap_apply (x : Fin 1 → ℝ) :
    erratum2Network.stepMap (fun _ ↦ x) 0 = (3 / 4 : ℝ) • x := by
  simp [CoupledNetwork.stepMap_apply, LtiPlant.step_apply, erratum2Network_agents,
    erratum2Plant_A, erratum2Plant_B, erratum2Plant_G, Matrix.smul_mulVec]

/-- `erratum2Cost 0` is `1`-strongly convex on `Set.univ`. -/
theorem erratum2Cost_strongConvexOn : StrongConvexOn Set.univ (1 : ℝ) (erratum2Cost 0) := by
  exact TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 1)) 1

/-- `erratum2Cost 0` has `1`-Lipschitz gradient `id`. -/
theorem erratum2Cost_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad (1 : ℝ) (erratum2Cost 0) id := by
  have heq : erratum2Cost 0 = fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2 := by
    ext z; simp [erratum2Cost_apply]; ring
  rw [heq]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

/-- `erratum2Plant` is incrementally dissipative at rate `γ = 1 / 2` with respect to
`localSupplyRate 1 (sectorNesterovMatrix 1 1 1) 0 0 0` using the non-quadratic quartic storage
`erratum2Storage`. -/
theorem erratum2Storage_isIncDissipative :
    IsIncDissipative (ltiStep erratum2Plant.A erratum2Plant.B erratum2Plant.G)
      (ltiOut erratum2Plant.Ccon erratum2Plant.Dcon erratum2Plant.Hcon
        erratum2Plant.Copt erratum2Plant.Dopt erratum2Plant.Hopt)
      (fun (y, z) (u, w) ↦ localSupplyRate 1 (sectorNesterovMatrix 1 1 1) 0 0 0 z w y u)
      (1 / 2) erratum2Storage := by
  refine ⟨⟨by norm_num, by norm_num⟩, by simp, fun x hx ↦ ?_, fun x₁ x₂ ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ ↦ ?_⟩
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    simpa only [erratum2Storage_apply] using pow_pos (sq_pos_iff.mpr hx0) 2 |>.trans_eq (by ring)
  · simp only [ltiStep_apply, ltiOut_apply, Prod.mk_sub_mk, erratum2Plant_A, erratum2Plant_B,
      erratum2Plant_G, erratum2Plant_Ccon, erratum2Plant_Dcon, erratum2Plant_Hcon,
      erratum2Plant_Copt, erratum2Plant_Dopt, erratum2Plant_Hopt, Matrix.zero_mulVec, add_zero,
      Matrix.one_mulVec, Matrix.smul_mulVec, erratum2Storage_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [localSupplyRate_eq, sectorSupply_sectorNesterovMatrix]
    simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]
    set Δx := x₁ 0 - x₂ 0
    set Δw := w₁ 0 - w₂ 0
    have hdot1 : (x₁ - x₂) ⬝ᵥ (x₁ - x₂) = Δx ^ 2 := by
      simp [dotProduct, Δx, sq]
    have hdot2 : (w₁ - w₂) ⬝ᵥ (x₁ - x₂) = Δw * Δx := by
      simp [dotProduct, Δw, Δx]
    have hdot3 : (w₁ - w₂) ⬝ᵥ (w₁ - w₂) = Δw ^ 2 := by
      simp [dotProduct, Δw, sq]
    rw [hdot1, hdot2, hdot3]
    have hlhs : (3 / 4 * x₁ 0 - 3 / 4 * x₂ 0) ^ 4 - 1 / 2 * Δx ^ 4 =
        -(47 / 256 : ℝ) * (Δx ^ 2) ^ 2 := by
      simp only [Δx]; ring
    have hrhs : 1 * (2 * 1 * 1 * Δx ^ 2 - 2 * (1 + 1) * (Δw * Δx) + 2 * Δw ^ 2) =
        2 * (Δx - Δw) ^ 2 := by ring
    rw [hlhs, hrhs]
    nlinarith [sq_nonneg (Δx ^ 2), sq_nonneg (Δx - Δw)]

/-- Counterexample showing that without restricting storage functions to positive definite
quadratic forms, incremental dissipativity of every subsystem at rate `γ ∈ (0, 1)` together with
the global interconnection LMI does not imply exponential contraction of the interconnection with
rate `γ`: all standing hypotheses hold with `V(Δx) = (Δx 0) ^ 4` and `γ = 1 / 2`, `0` is a
consensus fixed point and global minimizer of `erratum2Cost`, yet no positive definite quadratic
matrix `P` satisfies exponential contraction at rate `1 / 2`. -/
theorem erratum2_nonquadratic_storage_counterexample :
    let Sφ := sectorNesterovMatrix 1 1 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let S : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 0
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) < 1 ∧
      Sφ.IsSymm ∧ Q.IsSymm ∧ R.IsSymm ∧
      erratum2Network.IsWellPosed ∧
      StrongConvexOn Set.univ (1 : ℝ) (erratum2Cost 0) ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) (erratum2Cost 0) id ∧
      (∀ i, (erratum2Network.agents i).oracle = fun z ↦ WithLp.ofLp (id (WithLp.toLp 2 z))) ∧
      HasSectorBound (erratum2Network.agents 0).oracle Sφ ∧
      erratum2Storage 0 = 0 ∧ (∀ x : Fin 1 → ℝ, x ≠ 0 → 0 < erratum2Storage x) ∧
      IsIncDissipative (ltiStep erratum2Plant.A erratum2Plant.B erratum2Plant.G)
        (ltiOut erratum2Plant.Ccon erratum2Plant.Dcon erratum2Plant.Hcon
          erratum2Plant.Copt erratum2Plant.Dopt erratum2Plant.Hopt)
        (fun (y, z) (u, w) ↦ localSupplyRate 1 Sφ Q S R z w y u) (1 / 2) erratum2Storage ∧
      globalInterconnectionLMI erratum2Network (fun _ ↦ Q) (fun _ ↦ S) (fun _ ↦ R) = 0 ∧
      (-globalInterconnectionLMI erratum2Network (fun _ ↦ Q) (fun _ ↦ S)
        (fun _ ↦ R)).PosSemidef ∧
      erratum2Network.IsFixedPoint 0 ∧
      (∀ i j : Fin 1, (0 : Fin 1 → Fin 1 → ℝ) i = (0 : Fin 1 → Fin 1 → ℝ) j) ∧
      IsGlobalMinimizer erratum2Cost 0 ∧
      ¬ IsExponentiallyContractive
        (fun x : Fin 1 → ℝ ↦ erratum2Network.stepMap (fun _ ↦ x) 0) (1 / 2) := by
  intro Sφ Q S R
  have hQ : Q.IsSymm := by simp [Q]
  have hgl : globalInterconnectionLMI erratum2Network (fun _ ↦ Q) (fun _ ↦ S) (fun _ ↦ R) = 0 := by
    rw [globalInterconnectionLMI_of_M_eq_zero erratum2Network_M]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a; fin_cases b
    simp [Q]
  have hgl_psd :
      (-globalInterconnectionLMI erratum2Network (fun _ ↦ Q) (fun _ ↦ S)
        (fun _ ↦ R)).PosSemidef := by
    rw [hgl, neg_zero]
    exact Matrix.PosSemidef.zero
  have hfix : erratum2Network.IsFixedPoint 0 := by
    rw [CoupledNetwork.isFixedPoint_iff]
    ext i a
    fin_cases i; fin_cases a
    simp [CoupledNetwork.stepMap_apply, LtiPlant.step_apply]
  have hmin : IsGlobalMinimizer erratum2Cost 0 := fun x ↦ by
    simp only [erratum2Cost_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      one_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hnot_exp : ¬ IsExponentiallyContractive
      (fun x : Fin 1 → ℝ ↦ erratum2Network.stepMap (fun _ ↦ x) 0) (1 / 2) := by
    rintro ⟨P, -, hPpos, hcon⟩
    let x₁ : Fin 1 → ℝ := fun _ ↦ 1
    have hx_ne : x₁ ≠ (0 : Fin 1 → ℝ) := fun h ↦ by
      have h0 := congr_fun h 0
      norm_num [x₁] at h0
    have hineq := hcon x₁ 0 hx_ne
    dsimp only at hineq
    have hstep0 : erratum2Network.stepMap (fun _ ↦ (0 : Fin 1 → ℝ)) 0 = 0 := by
      rw [erratum2Network_stepMap_apply, smul_zero]
    have hstep1 : erratum2Network.stepMap (fun _ ↦ x₁) 0 = (3 / 4 : ℝ) • x₁ :=
      erratum2Network_stepMap_apply x₁
    rw [hstep1, hstep0, sub_zero, sub_zero, QuadraticMap.map_smul, smul_eq_mul] at hineq
    have hpos : 0 < P.toQuadraticForm' x₁ := by
      simpa only [Matrix.toQuadraticForm'_apply, star_trivial] using
        hPpos.dotProduct_mulVec_pos hx_ne
    linarith
  refine ⟨⟨by norm_num, by norm_num⟩, zero_lt_one, sectorNesterovMatrix_isSymm 1 1 1, hQ, hQ,
    erratum2Network_isWellPosed, erratum2Cost_strongConvexOn, erratum2Cost_hasLipschitzGrad,
    fun _ ↦ rfl, hasStrictSectorBound_nesterov_witness.1, by simp, fun x hx ↦ ?_,
    erratum2Storage_isIncDissipative, hgl, hgl_psd, hfix, fun _ _ ↦ rfl, hmin, hnot_exp⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  simpa only [erratum2Storage_apply] using pow_pos (sq_pos_iff.mpr hx0) 2 |>.trans_eq (by ring)

/-! ### Erratum 3: Non-Autonomous Incremental Difference and Failure of LaSalle Argument -/

/-- Scalar oracle derivative `t ↦ 1 + 1 / (2 + exp (-t))`. -/
def erratum3ScalarGrad (t : ℝ) : ℝ := 1 + 1 / (2 + Real.exp (-t))

/-- Definitional equation for `erratum3ScalarGrad`. -/
theorem erratum3ScalarGrad_def :
    erratum3ScalarGrad = fun t : ℝ ↦ 1 + 1 / (2 + Real.exp (-t)) := by rfl

/-- Evaluation of `erratum3ScalarGrad`. -/
@[simp, grind =] theorem erratum3ScalarGrad_apply (t : ℝ) :
    erratum3ScalarGrad t = 1 + 1 / (2 + Real.exp (-t)) := by rfl

/-- Scalar strictly convex cost `t ↦ t + (1 / 2) * log (2 * exp t + 1)`. -/
def erratum3ScalarCost (t : ℝ) : ℝ := t + (1 / 2 : ℝ) * Real.log (2 * Real.exp t + 1)

/-- Definitional equation for `erratum3ScalarCost`. -/
theorem erratum3ScalarCost_def :
    erratum3ScalarCost = fun t : ℝ ↦ t + (1 / 2 : ℝ) * Real.log (2 * Real.exp t + 1) := by rfl

/-- Evaluation of `erratum3ScalarCost`. -/
@[simp, grind =] theorem erratum3ScalarCost_apply (t : ℝ) :
    erratum3ScalarCost t = t + (1 / 2 : ℝ) * Real.log (2 * Real.exp t + 1) := by rfl

/-- Static oracle `φ(z) = fun _ ↦ 1 + 1 / (2 + exp (-z 0))`. -/
def erratum3Oracle (z : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ erratum3ScalarGrad (z 0)

/-- Definitional equation for `erratum3Oracle`. -/
theorem erratum3Oracle_def :
    erratum3Oracle = fun (z : Fin 1 → ℝ) (_ : Fin 1) ↦ erratum3ScalarGrad (z 0) := by rfl

/-- Evaluation of `erratum3Oracle`. -/
@[simp, grind =] theorem erratum3Oracle_apply (z : Fin 1 → ℝ) (i : Fin 1) :
    erratum3Oracle z i = erratum3ScalarGrad (z 0) := by rfl

/-- Smooth strictly convex local cost `f(x) = x 0 + (1 / 2) * log (2 * exp (x 0) + 1)` on
`EuclideanSpace ℝ (Fin 1)`. -/
def erratum3Cost : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ x ↦ erratum3ScalarCost (x 0)

/-- Definitional equation for `erratum3Cost`. -/
theorem erratum3Cost_def :
    erratum3Cost = fun _ (x : EuclideanSpace ℝ (Fin 1)) ↦ erratum3ScalarCost (x 0) := by rfl

/-- Evaluation of `erratum3Cost`. -/
@[simp, grind =] theorem erratum3Cost_apply (i : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    erratum3Cost i x = erratum3ScalarCost (x 0) := by rfl

/-- Gradient field of `erratum3Cost` on `EuclideanSpace ℝ (Fin 1)`. -/
def erratum3Grad : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ x ↦ WithLp.toLp 2 (fun _ ↦ erratum3ScalarGrad (x 0))

/-- Definitional equation for `erratum3Grad`. -/
theorem erratum3Grad_def :
    erratum3Grad = fun _ (x : EuclideanSpace ℝ (Fin 1)) ↦
      WithLp.toLp 2 (fun _ ↦ erratum3ScalarGrad (x 0)) := by
  rfl

/-- Evaluation of `erratum3Grad`. -/
@[simp, grind =] theorem erratum3Grad_apply (i : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    erratum3Grad i x = WithLp.toLp 2 (fun _ ↦ erratum3ScalarGrad (x 0)) := by rfl

/-- Local LTI plant `x⁺ = x - w`, `y = w`, `z = x`. -/
def erratum3Plant : LtiPlant 1 1 1 1 1 where
  A := 1; B := 0; G := -1; Ccon := 0; Dcon := 0; Hcon := 1; Copt := 1; Dopt := 0; Hopt := 0

/-- Definitional equation for `erratum3Plant`. -/
theorem erratum3Plant_def :
    erratum3Plant = LtiPlant.mk 1 0 (-1) 0 0 1 1 0 0 := by rfl

/-- `A` matrix of `erratum3Plant`. -/
@[simp, grind =] theorem erratum3Plant_A : erratum3Plant.A = 1 := by rfl
/-- `B` matrix of `erratum3Plant`. -/
@[simp, grind =] theorem erratum3Plant_B : erratum3Plant.B = 0 := by rfl
/-- `G` matrix of `erratum3Plant`. -/
@[simp, grind =] theorem erratum3Plant_G : erratum3Plant.G = -1 := by rfl
/-- `Ccon` matrix of `erratum3Plant`. -/
@[simp, grind =] theorem erratum3Plant_Ccon : erratum3Plant.Ccon = 0 := by rfl
/-- `Dcon` matrix of `erratum3Plant`. -/
@[simp, grind =] theorem erratum3Plant_Dcon : erratum3Plant.Dcon = 0 := by rfl
/-- `Hcon` matrix of `erratum3Plant`. -/
@[simp, grind =] theorem erratum3Plant_Hcon : erratum3Plant.Hcon = 1 := by rfl
/-- `Copt` matrix of `erratum3Plant`. -/
@[simp, grind =] theorem erratum3Plant_Copt : erratum3Plant.Copt = 1 := by rfl
/-- `Dopt` matrix of `erratum3Plant`. -/
@[simp, grind =] theorem erratum3Plant_Dopt : erratum3Plant.Dopt = 0 := by rfl
/-- `Hopt` matrix of `erratum3Plant`. -/
@[simp, grind =] theorem erratum3Plant_Hopt : erratum3Plant.Hopt = 0 := by rfl

/-- Single-agent scalar coupled network for the non-autonomous weak-interconnection
counterexample. -/
def erratum3Network :
    CoupledNetwork (Fin 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) where
  agents := fun _ ↦ LureAgent.mk erratum3Plant erratum3Oracle
  M := 0

/-- Definitional equation for `erratum3Network`. -/
theorem erratum3Network_def :
    erratum3Network =
      CoupledNetwork.mk (fun _ ↦ LureAgent.mk erratum3Plant erratum3Oracle) 0 := by rfl

/-- Agent `i` of `erratum3Network`. -/
@[simp, grind =] theorem erratum3Network_agents (i : Fin 1) :
    erratum3Network.agents i = LureAgent.mk erratum3Plant erratum3Oracle := by rfl

/-- Coupling matrix `M` of `erratum3Network`. -/
@[simp, grind =] theorem erratum3Network_M : erratum3Network.M = 0 := by rfl

private lemma erratum3ScalarGrad_gt_one (t : ℝ) : 1 < erratum3ScalarGrad t := by
  have hden : 0 < 2 + Real.exp (-t) := by positivity
  simpa [erratum3ScalarGrad_apply] using one_div_pos.mpr hden

private lemma erratum3ScalarGrad_strictMono : StrictMono erratum3ScalarGrad := by
  intro a b hab
  simp only [erratum3ScalarGrad_apply]
  have hexp : Real.exp (-b) < Real.exp (-a) := Real.exp_strictMono (neg_lt_neg hab)
  have hden : 0 < 2 + Real.exp (-b) := by positivity
  linarith [one_div_lt_one_div_of_lt hden (by linarith : 2 + Real.exp (-b) < 2 + Real.exp (-a))]

private lemma erratum3ScalarGrad_sub_eq (a b : ℝ) :
    erratum3ScalarGrad a - erratum3ScalarGrad b =
      (Real.exp (-b) - Real.exp (-a)) / ((2 + Real.exp (-a)) * (2 + Real.exp (-b))) := by
  have ha : 2 + Real.exp (-a) ≠ 0 := by positivity
  have hb : 2 + Real.exp (-b) ≠ 0 := by positivity
  simp only [erratum3ScalarGrad_apply]
  field_simp
  ring

private lemma erratum3ScalarGrad_sub_bounds {a b : ℝ} (hba : b < a) :
    0 < erratum3ScalarGrad a - erratum3ScalarGrad b ∧
      erratum3ScalarGrad a - erratum3ScalarGrad b < (1 / 2 : ℝ) * (a - b) := by
  have hpos : 0 < erratum3ScalarGrad a - erratum3ScalarGrad b :=
    sub_pos.mpr (erratum3ScalarGrad_strictMono hba)
  refine ⟨hpos, ?_⟩
  rw [erratum3ScalarGrad_sub_eq]
  have hexp_le : Real.exp (-b) * (b - a + 1) ≤ Real.exp (-a) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos (-b)).le
    rwa [← Real.exp_add, show -b + (b - a) = -a by ring] at h1
  have hnum_le : Real.exp (-b) - Real.exp (-a) ≤ Real.exp (-b) * (a - b) := by linarith
  have hden_pos : 0 < (2 + Real.exp (-a)) * (2 + Real.exp (-b)) := by positivity
  have hden_gt : 2 * Real.exp (-b) < (2 + Real.exp (-a)) * (2 + Real.exp (-b)) := by
    nlinarith [Real.exp_pos (-a), Real.exp_pos (-b)]
  have hmul : 2 * (Real.exp (-b) - Real.exp (-a)) <
      (2 + Real.exp (-a)) * (2 + Real.exp (-b)) * (a - b) :=
    calc 2 * (Real.exp (-b) - Real.exp (-a)) ≤ 2 * Real.exp (-b) * (a - b) := by linarith
      _ < (2 + Real.exp (-a)) * (2 + Real.exp (-b)) * (a - b) :=
          mul_lt_mul_of_pos_right hden_gt (sub_pos.mpr hba)
  exact (div_lt_iff₀ hden_pos).mpr (by linarith)

private lemma erratum3ScalarGrad_sub_le_exp {a b : ℝ} (hba : b ≤ a) :
    erratum3ScalarGrad a - erratum3ScalarGrad b ≤ Real.exp a * (a - b) := by
  rcases hba.eq_or_lt with rfl | hlt
  · simp
  · rw [erratum3ScalarGrad_sub_eq]
    have hexp_le : Real.exp (-b) * (b - a + 1) ≤ Real.exp (-a) := by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos (-b)).le
      rwa [← Real.exp_add, show -b + (b - a) = -a by ring] at h1
    have hnum_le : Real.exp (-b) - Real.exp (-a) ≤ Real.exp (-b) * (a - b) := by linarith
    have hc_nn : 0 ≤ Real.exp (-b) * (a - b) :=
      mul_nonneg (Real.exp_pos (-b)).le (sub_nonneg.mpr hlt.le)
    have hden_pos : 0 < Real.exp (-a) * Real.exp (-b) := by positivity
    have hden_le : Real.exp (-a) * Real.exp (-b) ≤ (2 + Real.exp (-a)) * (2 + Real.exp (-b)) := by
      nlinarith [Real.exp_pos (-a), Real.exp_pos (-b)]
    have hdiv := div_le_div₀ hc_nn hnum_le hden_pos hden_le
    have hid : Real.exp (-b) * (a - b) / (Real.exp (-a) * Real.exp (-b)) =
        Real.exp a * (a - b) := by
      have ha0 : Real.exp (-a) ≠ 0 := (Real.exp_pos (-a)).ne'
      have hb0 : Real.exp (-b) ≠ 0 := (Real.exp_pos (-b)).ne'
      rw [Real.exp_neg a]
      field_simp
    exact hdiv.trans_eq hid

/-- Derivative of `erratum3ScalarCost` equals `erratum3ScalarGrad`. -/
theorem erratum3ScalarCost_hasDerivAt (t : ℝ) :
    HasDerivAt erratum3ScalarCost (erratum3ScalarGrad t) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp s + 1) (2 * Real.exp t) t :=
    ((Real.hasDerivAt_exp t).const_mul 2).add_const 1
  have hne : 2 * Real.exp t + 1 ≠ 0 := by positivity
  have hlog := hinner.log hne
  have hcomb : HasDerivAt (fun s : ℝ ↦ s + (1 / 2 : ℝ) * Real.log (2 * Real.exp s + 1))
      (1 + (1 / 2 : ℝ) * (2 * Real.exp t / (2 * Real.exp t + 1))) t :=
    (hasDerivAt_id t).add (hlog.const_mul (1 / 2 : ℝ))
  have hval : (1 : ℝ) + (1 / 2 : ℝ) * (2 * Real.exp t / (2 * Real.exp t + 1)) =
      erratum3ScalarGrad t := by
    have h2 : 2 * Real.exp t + 1 ≠ 0 := hne
    have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hden : 2 + Real.exp (-t) ≠ 0 := by positivity
    simp only [erratum3ScalarGrad_apply, Real.exp_neg]
    field_simp
  simpa only [erratum3ScalarCost_def, hval] using hcomb

/-- Fréchet derivative of `erratum3Cost 0` on `EuclideanSpace ℝ (Fin 1)` equals
`innerSL ℝ (erratum3Grad 0 x)`. -/
theorem erratum3Cost_hasFDerivAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (erratum3Cost 0) (innerSL ℝ (erratum3Grad 0 x)) x := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hcoord : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) = innerSL ℝ e₁ := by
    ext y
    simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, e₁, dotProduct]
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (innerSL ℝ e₁) x := by
    rw [hcoord]
    exact (innerSL ℝ e₁).hasFDerivAt
  have hcomp := (erratum3ScalarCost_hasDerivAt (x 0)).comp_hasFDerivAt x hproj
  refine hcomp.congr_fderiv ?_
  ext v
  simp [erratum3Grad_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, e₁,
    dotProduct, mul_comm]

/-- `erratum3Cost 0` is strictly convex on `Set.univ`. -/
theorem erratum3Cost_strictConvexOn : StrictConvexOn ℝ Set.univ (erratum3Cost 0) := by
  have hdiff : Differentiable ℝ erratum3ScalarCost :=
    fun t ↦ (erratum3ScalarCost_hasDerivAt t).differentiableAt
  have hderiv : deriv erratum3ScalarCost = erratum3ScalarGrad :=
    funext fun t ↦ (erratum3ScalarCost_hasDerivAt t).deriv
  have hsc : StrictConvexOn ℝ Set.univ erratum3ScalarCost :=
    StrictMono.strictConvexOn_univ_of_deriv hdiff.continuous
      (by simpa only [hderiv] using erratum3ScalarGrad_strictMono)
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hxy0 : x 0 ≠ y 0 := fun h ↦ hxy (by ext i; fin_cases i; exact h)
  simpa only [erratum3Cost_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    hsc.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) hxy0 ha hb hab

/-- `erratum3Network` is well-posed. -/
theorem erratum3Network_isWellPosed : erratum3Network.IsWellPosed := by
  intro x
  let y : Fin 1 → Fin 1 → ℝ := fun i ↦ erratum3Oracle (x i)
  refine ⟨(0, y, x, y), ⟨fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ rfl, ?_⟩, ?_⟩
  · simp [LtiPlant.outCon_apply, erratum3Network_agents, erratum3Plant_Ccon,
      erratum3Plant_Dcon, erratum3Plant_Hcon]
  · simp [LtiPlant.outOpt_apply, erratum3Network_agents, erratum3Plant_Copt,
      erratum3Plant_Dopt, erratum3Plant_Hopt]
  · ext i a; simp [CoupledNetwork.coupleMulVec_apply, erratum3Network_M]
  · rintro ⟨u', y', z', w'⟩ ⟨hy', hz', hw', hu'⟩
    dsimp only at hy' hz' hw' hu'
    have hz_eq : z' = x := funext fun i ↦ by
      simpa [LtiPlant.outOpt_apply, erratum3Network_agents, erratum3Plant_Copt,
        erratum3Plant_Dopt, erratum3Plant_Hopt] using hz' i
    have hw_eq : w' = y := funext fun i ↦ by
      rw [hw' i, hz_eq]
      rfl
    have hy_eq : y' = y := funext fun i ↦ by
      simpa [LtiPlant.outCon_apply, erratum3Network_agents, erratum3Plant_Ccon,
        erratum3Plant_Dcon, erratum3Plant_Hcon, hw_eq] using hy' i
    have hu_eq : u' = 0 := by
      rw [hu']; ext i a; simp [CoupledNetwork.coupleMulVec_apply, erratum3Network_M]
    simp [hu_eq, hy_eq, hz_eq, hw_eq]

/-- Closed-loop one-step update of `erratum3Network`: `x⁺ = x - (1 + 1 / (2 + exp (-x)))`. -/
theorem erratum3Network_stepMap_apply (x : Fin 1 → Fin 1 → ℝ) :
    erratum3Network.stepMap x 0 0 = x 0 0 - erratum3ScalarGrad (x 0 0) := by
  have hsig : erratum3Network.IsClosedLoopSignals x 0 (fun i ↦ erratum3Oracle (x i)) x
      (fun i ↦ erratum3Oracle (x i)) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ rfl, ?_⟩
    · simp [LtiPlant.outCon_apply, erratum3Network_agents, erratum3Plant_Ccon,
        erratum3Plant_Dcon, erratum3Plant_Hcon]
    · simp [LtiPlant.outOpt_apply, erratum3Network_agents, erratum3Plant_Copt,
        erratum3Plant_Dopt, erratum3Plant_Hopt]
    · ext i a; simp [CoupledNetwork.coupleMulVec_apply, erratum3Network_M]
  rw [congr_fun (congr_fun (CoupledNetwork.stepMap_eq_of_isClosedLoopSignals
    erratum3Network_isWellPosed hsig) 0) 0]
  simp only [LtiPlant.step_apply, erratum3Network_agents, erratum3Plant_A, erratum3Plant_B,
    erratum3Plant_G, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, add_zero,
    Pi.add_apply, Pi.neg_apply, erratum3Oracle_apply]
  ring

/-- Slope bounds `0 < (φ z₁ 0 - φ z₂ 0) / (z₁ 0 - z₂ 0) < 1 / 2` for `z₁ ≠ z₂`. -/
theorem erratum3Oracle_slope_bounds {z₁ z₂ : Fin 1 → ℝ} (hz : z₁ ≠ z₂) :
    0 < (erratum3Oracle z₁ 0 - erratum3Oracle z₂ 0) / (z₁ 0 - z₂ 0) ∧
      (erratum3Oracle z₁ 0 - erratum3Oracle z₂ 0) / (z₁ 0 - z₂ 0) < (1 / 2 : ℝ) := by
  have hne : z₁ 0 ≠ z₂ 0 := fun h ↦ hz (by ext i; fin_cases i; exact h)
  simp only [erratum3Oracle_apply]
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨hp, hb⟩ := erratum3ScalarGrad_sub_bounds hlt
    have hden : 0 < z₂ 0 - z₁ 0 := sub_pos.mpr hlt
    rw [show (erratum3ScalarGrad (z₁ 0) - erratum3ScalarGrad (z₂ 0)) / (z₁ 0 - z₂ 0) =
        (erratum3ScalarGrad (z₂ 0) - erratum3ScalarGrad (z₁ 0)) / (z₂ 0 - z₁ 0) by
      rw [← neg_div_neg_eq]; ring_nf]
    exact ⟨div_pos hp hden, (div_lt_iff₀ hden).mpr (by linarith)⟩
  · obtain ⟨hp, hb⟩ := erratum3ScalarGrad_sub_bounds hgt
    have hden : 0 < z₁ 0 - z₂ 0 := sub_pos.mpr hgt
    exact ⟨div_pos hp hden, (div_lt_iff₀ hden).mpr (by linarith)⟩

/-- `erratum3Oracle` satisfies the strict sector bound `sectorNesterovMatrix 1 0 1`. -/
theorem erratum3_strict_sector_bound :
    HasStrictSectorBound erratum3Oracle (sectorNesterovMatrix 1 0 1) := by
  rw [hasStrictSectorBound_iff_of_sub_ne_zero]
  intro z₁ z₂ hz
  have hne : z₁ 0 ≠ z₂ 0 := fun h ↦ hz (by ext i; fin_cases i; exact sub_eq_zero.mpr h)
  rw [sectorSupply_sectorNesterovMatrix]
  set Δz := (z₁ - z₂) 0
  set Δw := (erratum3Oracle z₁ - erratum3Oracle z₂) 0
  have hzz : (z₁ - z₂) ⬝ᵥ (z₁ - z₂) = Δz ^ 2 := by simp [dotProduct, Δz, sq]
  have hwz : (erratum3Oracle z₁ - erratum3Oracle z₂) ⬝ᵥ (z₁ - z₂) = Δw * Δz := by
    simp [dotProduct, Δw, Δz]
  have hww : (erratum3Oracle z₁ - erratum3Oracle z₂) ⬝ᵥ
      (erratum3Oracle z₁ - erratum3Oracle z₂) = Δw ^ 2 := by simp [dotProduct, Δw, sq]
  rw [hzz, hwz, hww, show 2 * 1 * 0 * Δz ^ 2 - 2 * (1 + 0) * (Δw * Δz) + 2 * Δw ^ 2 =
      2 * Δw * (Δw - Δz) by ring]
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨hp, hb⟩ := erratum3ScalarGrad_sub_bounds hlt
    have hΔw_neg : Δw < 0 := by
      simp only [Δw, Pi.sub_apply, erratum3Oracle_apply]
      linarith
    have hsub_pos : 0 < Δw - Δz := by
      simp only [Δw, Δz, Pi.sub_apply, erratum3Oracle_apply]
      linarith
    exact mul_neg_of_neg_of_pos (by linarith) hsub_pos
  · obtain ⟨hp, hb⟩ := erratum3ScalarGrad_sub_bounds hgt
    have hΔw_pos : 0 < Δw := by
      simp only [Δw, Pi.sub_apply, erratum3Oracle_apply]
      linarith
    have hsub_neg : Δw - Δz < 0 := by
      simp only [Δw, Δz, Pi.sub_apply, erratum3Oracle_apply]
      linarith
    exact mul_neg_of_pos_of_neg (by linarith) hsub_neg

/-- Detectability of `(erratum3Plant.Copt, erratum3Plant.A)`: `Matrix.IsDetectable` holds and
`A - 1 * Copt = 0` is discrete-time attracting. -/
theorem erratum3_detectable :
    erratum3Plant.A - 1 * erratum3Plant.Copt = 0 ∧
      Matrix.IsDetectable erratum3Plant.A erratum3Plant.Copt ∧
      Dynamics.IsDiscreteAttracting
        (Matrix.toLin' (erratum3Plant.A - 1 * erratum3Plant.Copt)) := by
  have hzero : erratum3Plant.A - 1 * erratum3Plant.Copt = 0 := by simp
  refine ⟨hzero, Matrix.isDetectable_iff.mpr ⟨1, ?_⟩, ?_⟩
  · rw [hzero]
    exact Matrix.isSchurStable_zero
  · rw [hzero, map_zero]
    exact Dynamics.isDiscreteAttracting_zero

/-- Quadratic incremental dissipativity of `erratum3Plant` at `γ = 1` with `P = 1`, `α = 1`,
`Sφ = sectorNesterovMatrix 1 0 1`, `Q = -1`, `S = 0`, `R = 0`: `localDissipationLMI = 0`. -/
theorem erratum3_local_dissipativity :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sφ := sectorNesterovMatrix 1 0 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := -1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 0
    localDissipationLMI erratum3Plant.A erratum3Plant.B erratum3Plant.G
        erratum3Plant.Ccon erratum3Plant.Dcon erratum3Plant.Hcon
        erratum3Plant.Copt erratum3Plant.Dopt erratum3Plant.Hopt P 1 1 Sφ Q S R = 0 ∧
      (localDissipationLMI erratum3Plant.A erratum3Plant.B erratum3Plant.G
        erratum3Plant.Ccon erratum3Plant.Dcon erratum3Plant.Hcon
        erratum3Plant.Copt erratum3Plant.Dopt erratum3Plant.Hopt P 1 1 Sφ Q S R).PosSemidef ∧
      IsQuadIncDissipative (ltiStep erratum3Plant.A erratum3Plant.B erratum3Plant.G)
        (ltiOut erratum3Plant.Ccon erratum3Plant.Dcon erratum3Plant.Hcon
          erratum3Plant.Copt erratum3Plant.Dopt erratum3Plant.Hopt)
        (fun (y, z) (u, w) ↦ localSupplyRate 1 Sφ Q S R z w y u) 1 P := by
  intro P Sφ Q S R
  have hlmi : localDissipationLMI erratum3Plant.A erratum3Plant.B erratum3Plant.G
      erratum3Plant.Ccon erratum3Plant.Dcon erratum3Plant.Hcon
      erratum3Plant.Copt erratum3Plant.Dopt erratum3Plant.Hopt P 1 1 Sφ Q S R = 0 := by
    have hsymm : (localDissipationLMI erratum3Plant.A erratum3Plant.B erratum3Plant.G
        erratum3Plant.Ccon erratum3Plant.Dcon erratum3Plant.Hcon
        erratum3Plant.Copt erratum3Plant.Dopt erratum3Plant.Hopt P 1 1 Sφ Q S R).IsSymm :=
      localDissipationLMI_isSymm _ _ _ _ _ _ _ _ _ 1 1 _
        (by ext a b; fin_cases a; fin_cases b; rfl)
        (sectorNesterovMatrix_isSymm 1 0 1)
        (by ext a b; fin_cases a; fin_cases b; rfl)
        (by ext a b; fin_cases a; fin_cases b; rfl)
    have hquad : ∀ v : Fin 1 ⊕ Fin 1 ⊕ Fin 1 → ℝ,
        v ⬝ᵥ (localDissipationLMI erratum3Plant.A erratum3Plant.B erratum3Plant.G
          erratum3Plant.Ccon erratum3Plant.Dcon erratum3Plant.Hcon
          erratum3Plant.Copt erratum3Plant.Dopt erratum3Plant.Hopt P 1 1 Sφ Q S R *ᵥ v) = 0 := by
      intro v
      have hv : v = Sum.elim (v ∘ Sum.inl)
          (Sum.elim (v ∘ Sum.inr ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inr)) := by
        ext s; rcases s with s | (s | s) <;> rfl
      rw [hv, dotProduct_localDissipationLMI_mulVec, localSupplyRate_eq,
        sectorSupply_sectorNesterovMatrix]
      simp [Matrix.toQuadraticForm'_apply, ltiStep_apply, ltiOut_apply, dotProduct, mulVec,
        P, Q, S, R]
      ring
    have hsingle : ∀ p q : Fin 1 ⊕ Fin 1 ⊕ Fin 1,
        (Pi.single p (1 : ℝ)) ⬝ᵥ (localDissipationLMI erratum3Plant.A erratum3Plant.B
          erratum3Plant.G erratum3Plant.Ccon erratum3Plant.Dcon erratum3Plant.Hcon
          erratum3Plant.Copt erratum3Plant.Dopt erratum3Plant.Hopt P 1 1 Sφ Q S R *ᵥ
          Pi.single q 1) =
        localDissipationLMI erratum3Plant.A erratum3Plant.B erratum3Plant.G
          erratum3Plant.Ccon erratum3Plant.Dcon erratum3Plant.Hcon
          erratum3Plant.Copt erratum3Plant.Dopt erratum3Plant.Hopt P 1 1 Sφ Q S R p q := by
      intro p q; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hdiag : ∀ i, localDissipationLMI erratum3Plant.A erratum3Plant.B erratum3Plant.G
        erratum3Plant.Ccon erratum3Plant.Dcon erratum3Plant.Hcon
        erratum3Plant.Copt erratum3Plant.Dopt erratum3Plant.Hopt P 1 1 Sφ Q S R i i = 0 :=
      fun i ↦ by simpa only [hsingle i i] using hquad (Pi.single i 1)
    ext i j
    have hsum := hquad (Pi.single i 1 + Pi.single j 1)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hsingle i i, hsingle i j, hsingle j i, hsingle j j, hsymm.apply j i,
      hdiag i, hdiag j] at hsum
    simp only [Matrix.zero_apply]
    linarith [hsymm.apply j i]
  have hpsd : (localDissipationLMI erratum3Plant.A erratum3Plant.B erratum3Plant.G
      erratum3Plant.Ccon erratum3Plant.Dcon erratum3Plant.Hcon
      erratum3Plant.Copt erratum3Plant.Dopt erratum3Plant.Hopt P 1 1 Sφ Q S R).PosSemidef := by
    rw [hlmi]
    exact Matrix.PosSemidef.zero
  exact ⟨hlmi, hpsd, isQuadIncDissipative_of_posSemidef_localDissipationLMI _ _ _ _ _ _ _ _ _
    Matrix.PosDef.one ⟨zero_lt_one, le_rfl⟩ hpsd⟩

/-- Strict global LMI `-(globalInterconnectionLMI erratum3Network (-1) 0 0) ≻ 0`. -/
theorem erratum3_strict_global_lmi :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := -1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 0
    (-globalInterconnectionLMI erratum3Network (fun _ ↦ Q) (fun _ ↦ S) (fun _ ↦ R)).PosDef := by
  intro Q S R
  have heq :
      -globalInterconnectionLMI erratum3Network (fun _ ↦ Q) (fun _ ↦ S) (fun _ ↦ R) = 1 := by
    rw [globalInterconnectionLMI_of_M_eq_zero erratum3Network_M]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a; fin_cases b
    simp [Q]
  rw [heq]
  exact Matrix.PosDef.one

/-- Uniform positive lower bound `3 / 4 ≤ x₁(k) - x₂(k)` along the trajectories starting from
`x₁₀ = -3` and `x₂₀ = -4`. -/
theorem erratum3_traj_diff_lower_bound :
    let x₁₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -3
    let x₂₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -4
    ∀ k : ℕ,
      erratum3Network.traj x₁₀ k 0 0 ≤ -(k : ℝ) - 3 ∧
      0 < erratum3Network.traj x₁₀ k 0 0 - erratum3Network.traj x₂₀ k 0 0 ∧
      erratum3Network.traj x₁₀ k 0 0 - erratum3Network.traj x₂₀ k 0 0 ≤ 1 ∧
      (3 / 4 : ℝ) ≤ erratum3Network.traj x₁₀ k 0 0 - erratum3Network.traj x₂₀ k 0 0 := by
  intro x₁₀ x₂₀
  have hinv : ∀ k : ℕ,
      erratum3Network.traj x₁₀ k 0 0 ≤ -(k : ℝ) - 3 ∧
      0 < erratum3Network.traj x₁₀ k 0 0 - erratum3Network.traj x₂₀ k 0 0 ∧
      erratum3Network.traj x₁₀ k 0 0 - erratum3Network.traj x₂₀ k 0 0 ≤ 1 ∧
      (3 / 4 : ℝ) + (1 / 2 : ℝ) ^ (k + 2) ≤
        erratum3Network.traj x₁₀ k 0 0 - erratum3Network.traj x₂₀ k 0 0 := by
    intro k
    induction k with
    | zero =>
      simp [x₁₀, x₂₀]
      norm_num
    | succ k ih =>
      rcases ih with ⟨ha_le, hpos, hle1, hlb⟩
      rw [CoupledNetwork.traj_succ, CoupledNetwork.traj_succ, erratum3Network_stepMap_apply,
        erratum3Network_stepMap_apply]
      set a := erratum3Network.traj x₁₀ k 0 0
      set b := erratum3Network.traj x₂₀ k 0 0
      have hgt1 : 1 < erratum3ScalarGrad a := erratum3ScalarGrad_gt_one a
      have ha_succ : a - erratum3ScalarGrad a ≤ -((k + 1 : ℕ) : ℝ) - 3 := by
        rw [Nat.cast_succ]; linarith
      have hb_lt_a : b < a := sub_pos.mp hpos
      obtain ⟨hdiff_pos, hdiff_lt⟩ := erratum3ScalarGrad_sub_bounds hb_lt_a
      have hsub_pos : 0 < a - erratum3ScalarGrad a - (b - erratum3ScalarGrad b) := by linarith
      have hsub_le1 : a - erratum3ScalarGrad a - (b - erratum3ScalarGrad b) ≤ 1 := by linarith
      have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h2
      have ha_bound : Real.exp a ≤ (1 / 2 : ℝ) ^ (k + 3) := by
        calc Real.exp a ≤ Real.exp (-((k + 3 : ℕ) : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              rw [Nat.cast_add, Nat.cast_ofNat]
              linarith
          _ = (Real.exp (-1)) ^ (k + 3) := by
              rw [show -((k + 3 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) * (-1) by ring, Real.exp_nat_mul]
          _ ≤ (1 / 2 : ℝ) ^ (k + 3) := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 (k + 3)
      have hgrad_le : erratum3ScalarGrad a - erratum3ScalarGrad b ≤ (1 / 2 : ℝ) ^ (k + 3) :=
        (erratum3ScalarGrad_sub_le_exp hb_lt_a.le).trans
          (calc Real.exp a * (a - b) ≤ (1 / 2 : ℝ) ^ (k + 3) * 1 :=
                mul_le_mul ha_bound hle1 hpos.le (by positivity)
            _ = (1 / 2 : ℝ) ^ (k + 3) := mul_one _)
      have hpow_step : (1 / 2 : ℝ) ^ (k + 2) - (1 / 2 : ℝ) ^ (k + 3) =
          (1 / 2 : ℝ) ^ (k + 1 + 2) := by
        rw [show k + 3 = (k + 2) + 1 by omega, show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
        ring
      refine ⟨ha_succ, hsub_pos, hsub_le1, ?_⟩
      linarith
  exact fun k ↦
    let ⟨ha, hp, hl, hb⟩ := hinv k
    ⟨ha, hp, hl, le_trans (le_add_of_nonneg_right (by positivity)) hb⟩

/-- Counterexample refuting the non-exponential weak interconnection convergence claim: the
`N = 1` network `erratum3Network` is well-posed, detectable (`Matrix.IsDetectable`), satisfies
`HasStrictSectorBound`, is quadratically incrementally dissipative at `γ = 1` with
`localDissipationLMI = 0`, satisfies the strict global LMI, and uses the exact gradient of a
smooth strictly convex cost, yet the incremental trajectory starting at `(-3, -4)` stays bounded
away from `0` by at least `3 / 4` and no fixed point exists. -/
theorem erratum3_weak_interconnection_counterexample :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sφ := sectorNesterovMatrix 1 0 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := -1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 0
    let x₁₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -3
    let x₂₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -4
    erratum3Network.IsWellPosed ∧
      Matrix.IsDetectable erratum3Plant.A erratum3Plant.Copt ∧
      Dynamics.IsDiscreteAttracting
        (Matrix.toLin' (erratum3Plant.A - 1 * erratum3Plant.Copt)) ∧
      (∀ x, HasFDerivAt (erratum3Cost 0) (innerSL ℝ (erratum3Grad 0 x)) x) ∧
      StrictConvexOn ℝ Set.univ (erratum3Cost 0) ∧
      (∀ i, (erratum3Network.agents i).oracle =
        fun z ↦ WithLp.ofLp (erratum3Grad 0 (WithLp.toLp 2 z))) ∧
      Sφ.IsSymm ∧ Q.IsSymm ∧ R.IsSymm ∧
      HasStrictSectorBound (erratum3Network.agents 0).oracle Sφ ∧
      P.PosDef ∧ (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧ (0 : ℝ) < 1 ∧
      IsQuadIncDissipative (ltiStep erratum3Plant.A erratum3Plant.B erratum3Plant.G)
        (ltiOut erratum3Plant.Ccon erratum3Plant.Dcon erratum3Plant.Hcon
          erratum3Plant.Copt erratum3Plant.Dopt erratum3Plant.Hopt)
        (fun (y, z) (u, w) ↦ localSupplyRate 1 Sφ Q S R z w y u) 1 P ∧
      (-globalInterconnectionLMI erratum3Network (fun _ ↦ Q) (fun _ ↦ S) (fun _ ↦ R)).PosDef ∧
      (∀ k : ℕ, (3 / 4 : ℝ) ≤
        erratum3Network.traj x₁₀ k 0 0 - erratum3Network.traj x₂₀ k 0 0) ∧
      ¬ Tendsto (fun k ↦ erratum3Network.traj x₁₀ k - erratum3Network.traj x₂₀ k)
        atTop (𝓝 0) ∧
      ¬ ∃ xStar, erratum3Network.IsFixedPoint xStar := by
  intro P Sφ Q S R x₁₀ x₂₀
  have hQ : Q.IsSymm := by simp [Q]
  have hR : R.IsSymm := by simp [R]
  have hlb : ∀ k : ℕ,
      (3 / 4 : ℝ) ≤ erratum3Network.traj x₁₀ k 0 0 - erratum3Network.traj x₂₀ k 0 0 :=
    fun k ↦ (erratum3_traj_diff_lower_bound k).2.2.2
  have hntend : ¬ Tendsto (fun k ↦ erratum3Network.traj x₁₀ k - erratum3Network.traj x₂₀ k)
      atTop (𝓝 0) := by
    intro ht
    have hcoord : Tendsto
        (fun k ↦ erratum3Network.traj x₁₀ k 0 0 - erratum3Network.traj x₂₀ k 0 0) atTop (𝓝 0) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ht) 0)) 0
    have hle :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hcoord (Filter.Eventually.of_forall hlb)
    norm_num at hle
  have hnofix : ¬ ∃ xStar, erratum3Network.IsFixedPoint xStar := by
    rintro ⟨xStar, hfix⟩
    rw [CoupledNetwork.isFixedPoint_iff] at hfix
    have h0 := congr_fun (congr_fun hfix 0) 0
    rw [erratum3Network_stepMap_apply] at h0
    have hgt1 := erratum3ScalarGrad_gt_one (xStar 0 0)
    linarith
  exact ⟨erratum3Network_isWellPosed, erratum3_detectable.2.1, erratum3_detectable.2.2,
    erratum3Cost_hasFDerivAt, erratum3Cost_strictConvexOn, fun _ ↦ rfl,
    sectorNesterovMatrix_isSymm 1 0 1, hQ, hR, erratum3_strict_sector_bound, Matrix.PosDef.one,
    ⟨zero_lt_one, le_rfl⟩, zero_lt_one, erratum3_local_dissipativity.2.2,
    erratum3_strict_global_lmi, hlb, hntend, hnofix⟩

end Papers.arxiv_2510_27645
