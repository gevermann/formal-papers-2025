module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Alessandro Bondi, Nathan
   De Carvalho, Eyal Neuman, Sturmius Tuschmann, "Fredholm Approach to Nonlinear Propagator
   Models", arXiv:2503.04323 (v1), https://arxiv.org/abs/2503.04323. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04323.Optimality
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterative Fredholm Scheme and Contraction Convergence

Linear-impact-shifted nonlinear operator `𝐀̃`, Lax–Milgram well-posedness of the regularized linear
stochastic Fredholm operator on `ProgL2 ℱ P`, fixed-point iterative scheme `u^{[n]}`, geometric
`ℒ²`-convergence rate, and uniqueness by-product for `arXiv:2503.04323v1` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2503.04323».tildeNonlinearOp`, `Papers.«arxiv-2503.04323».linearFredholmOp`,
  `Papers.«arxiv-2503.04323».isFredholmSolution_iff_linearFredholmOp`: shifted nonlinear operator
  `𝐀̃(u) := 𝐀(u) - 𝐆 u - 𝐆^* u`, linear Fredholm operator, and reformulated equation `(2.21)`.
* `Papers.«arxiv-2503.04323».inner_linearFredholmOp_self_ge`,
  `Papers.«arxiv-2503.04323».linearFredholmEquiv`,
  `Papers.«arxiv-2503.04323».existsUnique_linearFredholmOp_eq`: Hilbert coercivity and Lax–Milgram
  continuous linear equivalence on `ProgL2 ℱ P`.
* `Papers.«arxiv-2503.04323».schemeSource`, `Papers.«arxiv-2503.04323».schemeIter`: iterative
  Fredholm scheme `(2.23)`–`(2.25)` initialized at `u^{[0]} = 0`.
* `Papers.«arxiv-2503.04323».schemeRatioConst`,
  `Papers.«arxiv-2503.04323».norm_schemeIter_succ_sub_le`,
  `Papers.«arxiv-2503.04323».norm_schemeIter_sub_le`,
  `Papers.«arxiv-2503.04323».tendsto_schemeIter_of_ratio_lt`,
  `Papers.«arxiv-2503.04323».eq_of_isFredholmSolution_of_schemeRatioConst_lt`: contraction constant
  `C̃`, one-step contraction bound, geometric convergence rate `(2.28)`, `ℒ²`-convergence, and
  uniqueness of bounded-path-energy solutions satisfying `C̃ < γ`.

## Source correspondence

* Section 2.3 and Section 7, `\label{ss:proof_conv_scheme}` (`Nonlinear_Impact_paper.tex`,
  lines 562–608, 1391–1452): `\label{eq:Atilde}`, `\label{eq:nonlinear_fredholm_for_scheme}`,
  `\label{scheme_initialization}`, `\label{scheme_update}`,
  `\label{eq:source_term_Fredholm_scheme}`, `\label{pp:conv_scheme}`,
  `\label{eq:common_ratio_geometric_sequence}`, `\label{eq:convergence_rate}`, and
  `\label{eq:conve_proof1}`.
-/

public section
namespace Papers.arxiv_2503_04323
open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section LinearFredholmSolver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
/-- Shifted nonlinear operator `𝐀̃(u) := 𝐀(u) - 𝐆 u - 𝐆^* u` obtained by subtracting the linear
transient price impact from `𝐀` (`\label{eq:Atilde}`). -/
noncomputable def tildeNonlinearOp (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (g u : ProgL2 ℱ P) : ProgL2 ℱ P :=
  nonlinearOp ℱ P hG hh g u - volterraOp ℱ P hG u - volterraAdjoint ℱ P hG u
/-- Definitional unfolding of `tildeNonlinearOp` (`\label{eq:Atilde}`). -/
theorem tildeNonlinearOp_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (g u : ProgL2 ℱ P) :
    tildeNonlinearOp ℱ P hG hh g u =
      nonlinearOp ℱ P hG hh g u - volterraOp ℱ P hG u - volterraAdjoint ℱ P hG u := by rfl
/-- Regularized linear stochastic Fredholm operator
`u ↦ γ u + (𝐆 + 𝐇_{φ,ϱ}) u + (𝐆 + 𝐇_{φ,ϱ})^* u` on `ProgL2 ℱ P`
(`\label{eq:nonlinear_fredholm_for_scheme}`, `\label{scheme_update}`). -/
noncomputable def linearFredholmOp (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] (γ φ ϱ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    ProgL2 ℱ P →L[ℝ] ProgL2 ℱ P :=
  γ • ContinuousLinearMap.id ℝ (ProgL2 ℱ P) +
    (volterraOp ℱ P hG + volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ)) +
    (volterraAdjoint ℱ P hG + volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ))
/-- Definitional unfolding of `linearFredholmOp`. -/
theorem linearFredholmOp_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] (γ φ ϱ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    linearFredholmOp ℱ P γ φ ϱ hG =
      γ • ContinuousLinearMap.id ℝ (ProgL2 ℱ P) +
        (volterraOp ℱ P hG + volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ)) +
        (volterraAdjoint ℱ P hG +
          volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ)) := by rfl
/-- Evaluation rule for `linearFredholmOp` on `ProgL2 ℱ P` (`\label{scheme_update}`). -/
theorem linearFredholmOp_apply (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] (γ φ ϱ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (u : ProgL2 ℱ P) :
    linearFredholmOp ℱ P γ φ ϱ hG u =
      γ • u + (volterraOp ℱ P hG u + volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u) +
        (volterraAdjoint ℱ P hG u +
          volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u) := by
  simp [linearFredholmOp]
/-- Kernel-sum representation of `linearFredholmOp` via `G + H_{φ,ϱ}`
(`\label{eq:nonlinear_fredholm_for_scheme}`). -/
theorem linearFredholmOp_eq_add_kernel (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] (γ φ ϱ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    linearFredholmOp ℱ P γ φ ϱ hG =
      γ • ContinuousLinearMap.id ℝ (ProgL2 ℱ P) +
        volterraOp ℱ P (hG.add (isAdmissibleKernel_penaltyKernel T φ ϱ)) +
        volterraAdjoint ℱ P (hG.add (isAdmissibleKernel_penaltyKernel T φ ϱ)) := by
  rw [linearFredholmOp_def, volterraOp_add_kernel, volterraAdjoint_add_kernel]

variable (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [IsFiniteMeasure P]
/-- Reformulation of `IsFredholmSolution` via `linearFredholmOp` and `tildeNonlinearOp`
(`\label{eq:nonlinear_fredholm_for_scheme}`). -/
theorem isFredholmSolution_iff_linearFredholmOp (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g u : ProgL2 ℱ P) :
    IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u ↔
      linearFredholmOp ℱ P γ φ ϱ hG u =
        effectiveSignal ℱ P X₀ φ ϱ α - tildeNonlinearOp ℱ P hG hh g u := by
  rw [isFredholmSolution_iff, linearFredholmOp_apply, tildeNonlinearOp_def]
  refine ⟨fun hsol ↦ by rw [← hsol]; abel, fun hlin ↦ ?_⟩
  have hsub := congrArg
    (· + (nonlinearOp ℱ P hG hh g u - volterraOp ℱ P hG u - volterraAdjoint ℱ P hG u)) hlin
  calc
    γ • u + nonlinearOp ℱ P hG hh g u +
        volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u +
        volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u =
      (γ • u +
          (volterraOp ℱ P hG u + volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u) +
          (volterraAdjoint ℱ P hG u +
            volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u)) +
        (nonlinearOp ℱ P hG hh g u - volterraOp ℱ P hG u - volterraAdjoint ℱ P hG u) := by abel
    _ = effectiveSignal ℱ P X₀ φ ϱ α := by rw [hsub]; abel
/-- Coercivity lower bound `γ ‖v‖² ≤ ⟪linearFredholmOp v, v⟫` under positive semi-definiteness of
`𝐆` and nonnegative penalty weights `φ, ϱ ≥ 0` (`\label{scheme_update}`). -/
theorem inner_linearFredholmOp_self_ge (hT : 0 ≤ T) (γ : ℝ) {φ ϱ : ℝ} (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (hpsd : IsPosSemidefKernel ℱ P hG)
    (v : ProgL2 ℱ P) :
    γ * ‖v‖ ^ 2 ≤ ⟪linearFredholmOp ℱ P γ φ ϱ hG v, v⟫_ℝ := by
  let hH := isAdmissibleKernel_penaltyKernel T φ ϱ
  have hG_nn := (isPosSemidefKernel_iff_add_adjoint ℱ P hG).mp hpsd v
  have hH_nn := (isPosSemidefKernel_iff_add_adjoint ℱ P hH).mp
    (isPosSemidefKernel_penaltyKernel ℱ P hT hφ hϱ) v
  have hdecomp : linearFredholmOp ℱ P γ φ ϱ hG v =
      γ • v + (volterraOp ℱ P hG + volterraAdjoint ℱ P hG) v +
        (volterraOp ℱ P hH + volterraAdjoint ℱ P hH) v := by
    rw [linearFredholmOp_apply, add_apply, add_apply]; abel
  rw [hdecomp, inner_add_left, inner_add_left, real_inner_smul_left v v γ,
    real_inner_self_eq_norm_sq, real_inner_comm v, real_inner_comm v]
  linarith
private theorem isCoercive_linearFredholmBilin (hT : 0 ≤ T) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ)
    (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hpsd : IsPosSemidefKernel ℱ P hG) :
    IsCoercive ((innerSL ℝ).comp (linearFredholmOp ℱ P γ φ ϱ hG)) :=
  ⟨γ, hγ, fun v ↦ by
    simpa only [comp_apply, innerSL_apply_apply, mul_assoc, ← sq] using
      inner_linearFredholmOp_self_ge ℱ P hT γ hφ hϱ hG hpsd v⟩
/-- Lax–Milgram continuous linear equivalence on `ProgL2 ℱ P` induced by `linearFredholmOp` for
`γ > 0`, `φ, ϱ ≥ 0`, and positive semi-definite `𝐆` (`\label{scheme_update}`). -/
noncomputable def linearFredholmEquiv (hT : 0 ≤ T) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ)
    (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hpsd : IsPosSemidefKernel ℱ P hG) : ProgL2 ℱ P ≃L[ℝ] ProgL2 ℱ P :=
  have : CompleteSpace (ProgL2 ℱ P) := completeSpace_progL2 ℱ P
  (isCoercive_linearFredholmBilin ℱ P hT hγ hφ hϱ hG hpsd).continuousLinearEquivOfBilin
/-- Forward evaluation of `linearFredholmEquiv` agrees with `linearFredholmOp`. -/
@[simp]
theorem linearFredholmEquiv_apply (hT : 0 ≤ T) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (hpsd : IsPosSemidefKernel ℱ P hG)
    (u : ProgL2 ℱ P) :
    linearFredholmEquiv ℱ P hT hγ hφ hϱ hG hpsd u = linearFredholmOp ℱ P γ φ ϱ hG u :=
  have : CompleteSpace (ProgL2 ℱ P) := completeSpace_progL2 ℱ P
  ((isCoercive_linearFredholmBilin ℱ P hT hγ hφ hϱ hG hpsd).unique_continuousLinearEquivOfBilin
    fun _ ↦ rfl).symm
/-- Right-inverse identity `linearFredholmOp (linearFredholmEquiv.symm Y) = Y`
(`\label{scheme_update}`). -/
@[simp]
theorem linearFredholmOp_symm_apply (hT : 0 ≤ T) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (hpsd : IsPosSemidefKernel ℱ P hG)
    (Y : ProgL2 ℱ P) :
    linearFredholmOp ℱ P γ φ ϱ hG ((linearFredholmEquiv ℱ P hT hγ hφ hϱ hG hpsd).symm Y) = Y := by
  rw [← linearFredholmEquiv_apply ℱ P hT hγ hφ hϱ hG hpsd,
    ContinuousLinearEquiv.apply_symm_apply]
/-- Left-inverse identity `linearFredholmEquiv.symm (linearFredholmOp u) = u`. -/
@[simp]
theorem linearFredholmEquiv_symm_linearFredholmOp (hT : 0 ≤ T) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hpsd : IsPosSemidefKernel ℱ P hG) (u : ProgL2 ℱ P) :
    (linearFredholmEquiv ℱ P hT hγ hφ hϱ hG hpsd).symm
      (linearFredholmOp ℱ P γ φ ϱ hG u) = u := by
  rw [← linearFredholmEquiv_apply ℱ P hT hγ hφ hϱ hG hpsd,
    ContinuousLinearEquiv.symm_apply_apply]
/-- Unique solvability of the linear stochastic Fredholm equation `linearFredholmOp u = Y` in
`ProgL2 ℱ P` (`\label{scheme_update}`). -/
theorem existsUnique_linearFredholmOp_eq (hT : 0 ≤ T) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ)
    (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hpsd : IsPosSemidefKernel ℱ P hG) (Y : ProgL2 ℱ P) :
    ∃! u : ProgL2 ℱ P, linearFredholmOp ℱ P γ φ ϱ hG u = Y :=
  ⟨(linearFredholmEquiv ℱ P hT hγ hφ hϱ hG hpsd).symm Y,
    linearFredholmOp_symm_apply ℱ P hT hγ hφ hϱ hG hpsd Y,
    fun u hu ↦ by
      rw [← hu, linearFredholmEquiv_symm_linearFredholmOp ℱ P hT hγ hφ hϱ hG hpsd u]⟩
end LinearFredholmSolver

section IterativeScheme
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
  (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [IsFiniteMeasure P]
/-- Source term `Y(w) := α - 𝐀̃(w) - X₀ (φ (T - ·) + ϱ) = α̃ - 𝐀̃(w)` in `ProgL2 ℱ P` for the
iterative Fredholm scheme (`\label{eq:source_term_Fredholm_scheme}`). -/
noncomputable def schemeSource (X₀ φ ϱ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g w : ProgL2 ℱ P) : ProgL2 ℱ P :=
  effectiveSignal ℱ P X₀ φ ϱ α - tildeNonlinearOp ℱ P hG hh g w
/-- Definitional unfolding of `schemeSource` (`\label{eq:source_term_Fredholm_scheme}`). -/
theorem schemeSource_def (X₀ φ ϱ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g w : ProgL2 ℱ P) :
    schemeSource ℱ P X₀ φ ϱ hG hh α g w =
      effectiveSignal ℱ P X₀ φ ϱ α - tildeNonlinearOp ℱ P hG hh g w := by rfl
/-- Almost-everywhere evaluation formula `Y_t(w) = α_t - 𝐀̃(w)_t - X₀ (φ (T - t) + ϱ)` for
`schemeSource` (`\label{eq:source_term_Fredholm_scheme}`). -/
theorem schemeSource_coeFn (X₀ φ ϱ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g w : ProgL2 ℱ P) :
    (schemeSource ℱ P X₀ φ ϱ hG hh α g w : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      fun p ↦ (α : Set.Icc (0 : ℝ) T × Ω → ℝ) p -
        (tildeNonlinearOp ℱ P hG hh g w : Set.Icc (0 : ℝ) T × Ω → ℝ) p -
        X₀ * (φ * (T - p.1.1) + ϱ) := by
  have hsub := Lp.coeFn_sub (effectiveSignal ℱ P X₀ φ ϱ α : Lp ℝ 2 (ambMeasure T P))
    (tildeNonlinearOp ℱ P hG hh g w : Lp ℝ 2 (ambMeasure T P))
  filter_upwards [hsub, effectiveSignal_coeFn ℱ P X₀ φ ϱ α] with p hp heff
  change (((effectiveSignal ℱ P X₀ φ ϱ α : Lp ℝ 2 (ambMeasure T P)) -
      (tildeNonlinearOp ℱ P hG hh g w : Lp ℝ 2 (ambMeasure T P)) : Lp ℝ 2 (ambMeasure T P)) :
      Set.Icc (0 : ℝ) T × Ω → ℝ) p = _
  rw [hp, Pi.sub_apply, heff]; ring
/-- Iterative stochastic Fredholm scheme `u^{[n]}` initialized at `u^{[0]} = 0` and updated by
solving the linear Fredholm equation `linearFredholmOp u^{[n+1]} = schemeSource u^{[n]}`
(`\label{scheme_initialization}`, `\label{scheme_update}`). -/
noncomputable def schemeIter (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ)
    (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hpsd : IsPosSemidefKernel ℱ P hG) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g : ProgL2 ℱ P) : ℕ → ProgL2 ℱ P
  | 0 => 0
  | n + 1 =>
      (linearFredholmEquiv ℱ P hT hγ hφ hϱ hG hpsd).symm
        (schemeSource ℱ P X₀ φ ϱ hG hh α g (schemeIter hT X₀ hγ hφ hϱ hG hpsd hh α g n))
/-- Initialization `u^{[0]} = 0` of the iterative Fredholm scheme
(`\label{scheme_initialization}`). -/
@[simp]
theorem schemeIter_zero (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (hpsd : IsPosSemidefKernel ℱ P hG)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g : ProgL2 ℱ P) :
    schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g 0 = 0 := by rfl
/-- Explicit inverse-operator update rule for `u^{[n+1]}` (`\label{scheme_update}`). -/
theorem schemeIter_succ (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (hpsd : IsPosSemidefKernel ℱ P hG)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g : ProgL2 ℱ P) (n : ℕ) :
    schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g (n + 1) =
      (linearFredholmEquiv ℱ P hT hγ hφ hϱ hG hpsd).symm
        (schemeSource ℱ P X₀ φ ϱ hG hh α g
          (schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g n)) := by rfl
/-- Linear Fredholm update equation satisfied by `u^{[n+1]}` (`\label{scheme_update}`). -/
@[simp]
theorem linearFredholmOp_schemeIter_succ (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hpsd : IsPosSemidefKernel ℱ P hG) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g : ProgL2 ℱ P) (n : ℕ) :
    linearFredholmOp ℱ P γ φ ϱ hG (schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g (n + 1)) =
      schemeSource ℱ P X₀ φ ϱ hG hh α g (schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g n) :=
  linearFredholmOp_symm_apply ℱ P hT hγ hφ hϱ hG hpsd _
/-- Expanded operator identity `γ u^{[n+1]} + 𝐀(u^{[n]}) + (𝐆 + 𝐆^*)(u^{[n+1]} - u^{[n]}) +
(𝐇_{φ,ϱ} + 𝐇_{φ,ϱ}^*) u^{[n+1]} = α̃` for the iterates (`\label{ss:proof_conv_scheme}`). -/
theorem schemeIter_succ_expanded_eq (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ)
    (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hpsd : IsPosSemidefKernel ℱ P hG) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g : ProgL2 ℱ P) (n : ℕ) :
    let u_next := schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g (n + 1)
    let u_curr := schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g n
    γ • u_next + nonlinearOp ℱ P hG hh g u_curr +
        (volterraOp ℱ P hG + volterraAdjoint ℱ P hG) (u_next - u_curr) +
        volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u_next +
        volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u_next =
      effectiveSignal ℱ P X₀ φ ϱ α := by
  intro u_next u_curr
  have hlin := linearFredholmOp_schemeIter_succ ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g n
  change linearFredholmOp ℱ P γ φ ϱ hG u_next = schemeSource ℱ P X₀ φ ϱ hG hh α g u_curr at hlin
  rw [linearFredholmOp_apply, schemeSource_def, tildeNonlinearOp_def] at hlin
  have hsub := congrArg (· + tildeNonlinearOp ℱ P hG hh g u_curr) hlin
  rw [tildeNonlinearOp_def] at hsub
  rw [add_apply, map_sub, map_sub]
  calc
    γ • u_next + nonlinearOp ℱ P hG hh g u_curr +
        (volterraOp ℱ P hG u_next - volterraOp ℱ P hG u_curr +
          (volterraAdjoint ℱ P hG u_next - volterraAdjoint ℱ P hG u_curr)) +
        volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u_next +
        volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u_next =
      (γ • u_next +
          (volterraOp ℱ P hG u_next +
            volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u_next) +
          (volterraAdjoint ℱ P hG u_next +
            volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u_next)) +
        (nonlinearOp ℱ P hG hh g u_curr - volterraOp ℱ P hG u_curr -
          volterraAdjoint ℱ P hG u_curr) := by abel
    _ = effectiveSignal ℱ P X₀ φ ϱ α := by rw [hsub]; abel
end IterativeScheme

section ConvergenceProof
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- Contraction numerator constant
`C̃ := 2 √(T C_G) (1 + ‖h'‖_∞ + (L / 2) √(C_G M_γ(u_hat)))` governing the geometric convergence
ratio `C̃ / γ` of the iterative Fredholm scheme (`\label{eq:common_ratio_geometric_sequence}`). -/
noncomputable def schemeRatioConst (T : ℝ) {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {P : Measure Ω} (G : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (L : ℝ) (u_hat : ProgL2 ℱ P) : ℝ :=
  2 * Real.sqrt (T * kernelConst T G) *
    (1 + derivSupNorm h + (L / 2) * Real.sqrt (kernelConst T G * essSupPathL2Sq u_hat))
/-- Definitional unfolding of `schemeRatioConst` (`\label{eq:common_ratio_geometric_sequence}`). -/
theorem schemeRatioConst_def (T : ℝ) {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (G : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (L : ℝ) (u_hat : ProgL2 ℱ P) :
    schemeRatioConst T G h L u_hat =
      2 * Real.sqrt (T * kernelConst T G) *
        (1 + derivSupNorm h + (L / 2) * Real.sqrt (kernelConst T G * essSupPathL2Sq u_hat)) := by
  rfl
/-- Nonnegativity of `schemeRatioConst` for bounded-derivative `h` and `0 ≤ L`
(`\label{eq:common_ratio_geometric_sequence}`). -/
theorem schemeRatioConst_nonneg (T : ℝ) {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (G : ℝ → ℝ → ℝ) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {L : ℝ} (hL : 0 ≤ L)
    (u_hat : ProgL2 ℱ P) : 0 ≤ schemeRatioConst T G h L u_hat := by
  rw [schemeRatioConst_def]; have hd := derivSupNorm_nonneg hh; positivity

section Estimates
variable {T : ℝ}
private theorem ae_omega_ae_time {P : Measure Ω} [SFinite P]
    {Q : Set.Icc (0 : ℝ) T × Ω → Prop} (hQ : ∀ᵐ p ∂(ambMeasure T P), Q p) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), Q (s, ω) := by
  rw [ambMeasure_def] at hQ
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := P)
      (ν := timeMeasure T)).quasiMeasurePreserving.tendsto_ae hQ)
private theorem sq_setIntegral_Iic_le_kernelConst {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {f : Set.Icc (0 : ℝ) T → ℝ} (hf_m : AEStronglyMeasurable f (timeMeasure T))
    (hf_sq : Integrable (fun s ↦ (f s) ^ 2) (timeMeasure T)) (t : Set.Icc (0 : ℝ) T) :
    (∫ s : Set.Icc (0 : ℝ) T in Set.Iic t, G t.1 s.1 * f s ∂(timeMeasure T)) ^ 2 ≤
      kernelConst T G * ∫ s : Set.Icc (0 : ℝ) T, (f s) ^ 2 ∂(timeMeasure T) := by
  let μ_t := (timeMeasure T).restrict (Set.Iic t)
  let g_t : Set.Icc (0 : ℝ) T → ℝ := fun s ↦ G t.1 s.1
  have hG_m : Measurable g_t :=
    ((isAdmissibleKernel_iff T G).mp hG).1.comp ((measurable_const (a := t)).prodMk measurable_id)
  have hG_mem : MemLp g_t 2 μ_t := by
    refine (memLp_two_iff_integrable_sq hG_m.aestronglyMeasurable).mpr ?_
    change IntegrableOn (fun s : Set.Icc (0 : ℝ) T ↦ (G t.1 s.1) ^ 2) (Set.Iic t) (timeMeasure T)
    rw [← integrable_indicator_iff measurableSet_Iic]
    have hind : (Set.Iic t).indicator (fun s : Set.Icc (0 : ℝ) T ↦ (G t.1 s.1) ^ 2) =
        fun s : Set.Icc (0 : ℝ) T ↦
          (Set.Icc (0 : ℝ) t.1).indicator (fun r ↦ |G t.1 r| ^ 2) s.1 := by
      ext s; by_cases hs : s.1 ≤ t.1
      · rw [indicator_of_mem (show s ∈ Set.Iic t from hs),
          indicator_of_mem (show s.1 ∈ Set.Icc (0 : ℝ) t.1 from ⟨s.2.1, hs⟩), sq_abs]
      · rw [indicator_of_notMem (show s ∉ Set.Iic t from hs),
          indicator_of_notMem (show s.1 ∉ Set.Icc (0 : ℝ) t.1 from fun h ↦ hs h.2)]
    rw [hind, integrable_timeMeasure_iff]
    exact ((integrableOn_kernel_sq hG t.2).integrable_indicator measurableSet_Icc).integrableOn
  have hf_mem : MemLp f 2 μ_t :=
    ((memLp_two_iff_integrable_sq hf_m).mpr hf_sq).restrict (Set.Iic t)
  have hin : ∫ s, G t.1 s.1 * f s ∂μ_t = ⟪hG_mem.toLp g_t, hf_mem.toLp f⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hG_mem.coeFn_toLp.mul hf_mem.coeFn_toLp).symm.mono fun s hs ↦ by
      dsimp only [Pi.mul_apply] at hs; simp [hs, g_t, mul_comm])
  have hcs : (∫ s, G t.1 s.1 * f s ∂μ_t) ^ 2 ≤
      ‖hG_mem.toLp g_t‖ ^ 2 * ‖hf_mem.toLp f‖ ^ 2 := by
    rw [hin, ← mul_pow]
    exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans_eq
      (abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm)
  have hnorm_sq : ∀ {w : Set.Icc (0 : ℝ) T → ℝ} (hw : MemLp w 2 μ_t),
      ‖hw.toLp w‖ ^ 2 = ∫ s, (w s) ^ 2 ∂μ_t := fun hw ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae ((hw.coeFn_toLp.mul hw.coeFn_toLp).mono fun s hs ↦ by
      dsimp only [Pi.mul_apply] at hs; simp [hs, sq])
  have h1 : ‖hG_mem.toLp g_t‖ ^ 2 ≤ kernelConst T G := by
    rw [hnorm_sq, setIntegral_Iic_timeMeasure t (fun r ↦ (G t.1 r) ^ 2),
      show (fun r : ℝ ↦ (G t.1 r) ^ 2) = fun r ↦ |G t.1 r| ^ 2 by ext r; exact (sq_abs _).symm]
    exact setIntegral_sq_le_kernelConst hG t.2
  have h2 : ‖hf_mem.toLp f‖ ^ 2 ≤ ∫ s, (f s) ^ 2 ∂(timeMeasure T) := by
    rw [hnorm_sq]; exact setIntegral_le_integral hf_sq (.of_forall fun _ ↦ sq_nonneg _)
  exact hcs.trans (mul_le_mul h1 h2 (sq_nonneg _) ((sq_nonneg _).trans h1))

variable (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [IsFiniteMeasure P]
private theorem ae_integrable_volterraOp_sq_mul {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (v u : ProgL2 ℱ P) :
    ∀ᵐ ω ∂P, Integrable (fun t : Set.Icc (0 : ℝ) T ↦
      ((volterraOp ℱ P hG v : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2 *
        ((u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2) (timeMeasure T) := by
  have hv_l1 : Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦ (v : _ → ℝ) p)
      ((timeMeasure T).prod P) := by
    rw [← ambMeasure_def]; exact (Lp.memLp (v : Lp ℝ 2 (ambMeasure T P))).integrable one_le_two
  filter_upwards [ae_omega_ae_time (volterraOp_coeFn ℱ P hG v), ae_integrable_time_sq v,
    ae_integrable_time_sq u, ae_integrable_time_sq (volterraOp ℱ P hG v), hv_l1.prod_left_ae]
    with ω hgv hv_sq hu_sq hgv_sq hv_int
  have hpt : ∀ᵐ t ∂(timeMeasure T),
      ((volterraOp ℱ P hG v : _ → ℝ) (t, ω)) ^ 2 * ((u : _ → ℝ) (t, ω)) ^ 2 ≤
        (kernelConst T G * pathL2Sq v ω) * ((u : _ → ℝ) (t, ω)) ^ 2 := by
    filter_upwards [hgv] with t ht
    have hval : (volterraOp ℱ P hG v : _ → ℝ) (t, ω) =
        ∫ s : Set.Icc (0 : ℝ) T in Set.Iic t, G t.1 s.1 * (v : _ → ℝ) (s, ω) ∂(timeMeasure T) := by
      rw [ht, ← setIntegral_Iic_timeMeasure t (fun s ↦ G t.1 s * evalProg v s ω)]
      exact integral_congr_ae (.of_forall fun s ↦ by dsimp only; rw [evalProg_coe])
    rw [hval, pathL2Sq_def]
    exact mul_le_mul_of_nonneg_right
      (sq_setIntegral_Iic_le_kernelConst hG hv_int.aestronglyMeasurable hv_sq t) (sq_nonneg _)
  exact (hu_sq.const_mul (kernelConst T G * pathL2Sq v ω)).mono'
    (hgv_sq.aestronglyMeasurable.mul hu_sq.aestronglyMeasurable)
    (hpt.mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact ht)
private theorem norm_mulBoundedProgL2_deriv_sub_le (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {L : ℝ≥0}
    (hL : LipschitzWith L (deriv h)) (g w : ProgL2 ℱ P) {u_hat : ProgL2 ℱ P}
    (hm : MemProgLinftyL2 u_hat) :
    ‖mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh)
        (distortionProcess ℱ P hG g u_hat) u_hat -
      mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh)
        (distortionProcess ℱ P hG g w) u_hat‖ ≤
      (L : ℝ) * Real.sqrt (kernelConst T G * essSupPathL2Sq u_hat) * ‖w - u_hat‖ := by
  let μ := ambMeasure T P
  let z_hat := distortionProcess ℱ P hG g u_hat
  let z_w := distortionProcess ℱ P hG g w
  let v := u_hat - w
  let M_hat := mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z_hat u_hat
  let M_mid := mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z_w u_hat
  have hz_sub : z_hat - z_w = volterraOp ℱ P hG v := by
    dsimp only [z_hat, z_w, v]; rw [distortionProcess_def, distortionProcess_def, map_sub]; abel
  have hpt_amb : ∀ᵐ p ∂μ,
      (((M_hat - M_mid : ProgL2 ℱ P) : Set.Icc (0 : ℝ) T × Ω → ℝ) p) ^ 2 ≤
        (L : ℝ) ^ 2 * (((volterraOp ℱ P hG v : _ → ℝ) p) ^ 2 * ((u_hat : _ → ℝ) p) ^ 2) := by
    have hM_coe := (Lp.coeFn_sub (M_hat : Lp ℝ 2 μ) (M_mid : Lp ℝ 2 μ)).trans
      ((mulBoundedProgL2_coeFn ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z_hat
        u_hat).sub
        (mulBoundedProgL2_coeFn ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z_w u_hat))
    have hz_coe : (volterraOp ℱ P hG v : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[μ]
        fun p ↦ (z_hat : _ → ℝ) p - (z_w : _ → ℝ) p := by
      rw [← hz_sub]; exact Lp.coeFn_sub (z_hat : Lp ℝ 2 μ) (z_w : Lp ℝ 2 μ)
    filter_upwards [hM_coe, hz_coe] with p hp hzp
    dsimp only [Pi.sub_apply] at hp
    change (((M_hat : Lp ℝ 2 μ) - (M_mid : Lp ℝ 2 μ) : Lp ℝ 2 μ) : _ → ℝ) p ^ 2 ≤ _
    rw [hp, ← sub_mul, mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hlip : |deriv h ((z_hat : _ → ℝ) p) - deriv h ((z_w : _ → ℝ) p)| ≤
        (L : ℝ) * |(volterraOp ℱ P hG v : _ → ℝ) p| := by
      rw [hzp]
      simpa only [Real.dist_eq] using hL.dist_le_mul ((z_hat : _ → ℝ) p) ((z_w : _ → ℝ) p)
    rw [← mul_pow]
    exact sq_le_sq.mpr (hlip.trans_eq (by rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg L)]))
  have hC_nn : 0 ≤ kernelConst T G := kernelConst_nonneg hT hG
  have hpath : ∀ᵐ ω ∂P, pathL2Sq (M_hat - M_mid) ω ≤
      ((L : ℝ) ^ 2 * (kernelConst T G * essSupPathL2Sq u_hat)) * pathL2Sq v ω := by
    filter_upwards [ae_omega_ae_time hpt_amb, ae_integrable_time_sq (M_hat - M_mid),
      ae_integrable_volterraOp_sq_mul ℱ P hG v u_hat,
      ae_integral_volterraOp_sq_mul_le ℱ P hG v u_hat,
      ae_pathL2Sq_le_essSupPathL2Sq hm] with ω hω hM_int hgv_int hgv_le hpath_le
    rw [pathL2Sq_def]
    refine (integral_mono_ae hM_int (hgv_int.const_mul _) hω).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hgv_le.trans (mul_le_mul_of_nonneg_left hpath_le
      (mul_nonneg hC_nn (pathL2Sq_nonneg v ω)))) (sq_nonneg _)).trans_eq (by ring)
  have hCM_nn : 0 ≤ kernelConst T G * essSupPathL2Sq u_hat :=
    mul_nonneg hC_nn (essSupPathL2Sq_nonneg u_hat)
  have hsq : ‖M_hat - M_mid‖ ^ 2 ≤
      ((L : ℝ) * Real.sqrt (kernelConst T G * essSupPathL2Sq u_hat) * ‖w - u_hat‖) ^ 2 := by
    rw [← integral_pathL2Sq_eq_norm_sq (M_hat - M_mid), mul_pow, mul_pow, Real.sq_sqrt hCM_nn,
      norm_sub_rev w u_hat, ← integral_pathL2Sq_eq_norm_sq v, ← integral_const_mul]
    exact integral_mono_ae (integrable_pathL2Sq (M_hat - M_mid))
      ((integrable_pathL2Sq v).const_mul _) hpath
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (mul_nonneg L.2 (Real.sqrt_nonneg _)) (norm_nonneg _)))
/-- Combined `I_n + II_n` Lipschitz-type bound on `nonlinearOp` around a bounded-path-energy
control `u_hat` (`\label{eq:conve_proof1}`). -/
theorem norm_nonlinearOp_sub_le (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {L : ℝ≥0} (hL : LipschitzWith L (deriv h))
    (g w : ProgL2 ℱ P) {u_hat : ProgL2 ℱ P} (hm : MemProgLinftyL2 u_hat) :
    ‖nonlinearOp ℱ P hG hh g u_hat - nonlinearOp ℱ P hG hh g w‖ ≤
      Real.sqrt (T * kernelConst T G) *
        (2 * derivSupNorm h +
          (L : ℝ) * Real.sqrt (kernelConst T G * essSupPathL2Sq u_hat)) * ‖w - u_hat‖ := by
  let μ := ambMeasure T P
  let z_hat := distortionProcess ℱ P hG g u_hat
  let z_w := distortionProcess ℱ P hG g w
  let hm_d := measurable_deriv h
  let hb_d := abs_deriv_le_derivSupNorm hh
  let M_hat := mulBoundedProgL2 ℱ P hm_d hb_d z_hat u_hat
  let M_w := mulBoundedProgL2 ℱ P hm_d hb_d z_w w
  let M_mid := mulBoundedProgL2 ℱ P hm_d hb_d z_w u_hat
  let D_uw := mulBoundedProgL2 ℱ P hm_d hb_d z_w (u_hat - w)
  have hd_nn : 0 ≤ derivSupNorm h := derivSupNorm_nonneg hh
  have hI : ‖compProgL2 ℱ P hh.hasLinearGrowth z_hat -
      compProgL2 ℱ P hh.hasLinearGrowth z_w‖ ≤
      derivSupNorm h * (Real.sqrt (T * kernelConst T G) * ‖w - u_hat‖) := by
    have hlip := norm_compProgL2_sub_le ℱ P hh.lipschitzWith hh.hasLinearGrowth z_hat z_w
    rw [Real.coe_toNNReal _ hd_nn, show z_hat - z_w = volterraOp ℱ P hG (u_hat - w) by
      dsimp only [z_hat, z_w]; rw [distortionProcess_def, distortionProcess_def, map_sub]; abel]
      at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left
      ((norm_volterraOp_le ℱ P hT hG (u_hat - w)).trans_eq (by rw [norm_sub_rev u_hat w])) hd_nn)
  have hM_sub : M_mid - M_w = D_uw := by
    rw [progL2_ext_ae]
    have h1 := (Lp.coeFn_sub (M_mid : Lp ℝ 2 μ) (M_w : Lp ℝ 2 μ)).trans
      ((mulBoundedProgL2_coeFn ℱ P hm_d hb_d z_w u_hat).sub
        (mulBoundedProgL2_coeFn ℱ P hm_d hb_d z_w w))
    have h2 := (mulBoundedProgL2_coeFn ℱ P hm_d hb_d z_w (u_hat - w)).trans
      ((Lp.coeFn_sub (u_hat : Lp ℝ 2 μ) (w : Lp ℝ 2 μ)).mono fun p hp ↦
        congrArg (deriv h ((z_w : _ → ℝ) p) * ·) hp)
    exact h1.trans (h2.symm.mono fun p hp ↦ by
      dsimp only [Pi.sub_apply, D_uw] at hp ⊢; rw [← hp]; ring)
  have hII₁ : ‖volterraAdjoint ℱ P hG (M_mid - M_w)‖ ≤
      Real.sqrt (T * kernelConst T G) * (derivSupNorm h * ‖w - u_hat‖) := by
    rw [hM_sub]
    exact (norm_volterraAdjoint_le ℱ P hT hG D_uw).trans
      (mul_le_mul_of_nonneg_left
        ((norm_mulBoundedProgL2_le ℱ P hm_d hb_d z_w (u_hat - w)).trans_eq
          (by rw [norm_sub_rev u_hat w])) (Real.sqrt_nonneg _))
  have hII₂ : ‖volterraAdjoint ℱ P hG (M_hat - M_mid)‖ ≤
      Real.sqrt (T * kernelConst T G) *
        ((L : ℝ) * Real.sqrt (kernelConst T G * essSupPathL2Sq u_hat) * ‖w - u_hat‖) :=
    (norm_volterraAdjoint_le ℱ P hT hG (M_hat - M_mid)).trans
      (mul_le_mul_of_nonneg_left
        (norm_mulBoundedProgL2_deriv_sub_le ℱ P hT hG hh hL g w hm) (Real.sqrt_nonneg _))
  have hsplit : nonlinearOp ℱ P hG hh g u_hat - nonlinearOp ℱ P hG hh g w =
      (compProgL2 ℱ P hh.hasLinearGrowth z_hat - compProgL2 ℱ P hh.hasLinearGrowth z_w) +
        (volterraAdjoint ℱ P hG (M_mid - M_w) + volterraAdjoint ℱ P hG (M_hat - M_mid)) := by
    rw [nonlinearOp_def, nonlinearOp_def, ← map_add (volterraAdjoint ℱ P hG),
      show (M_mid - M_w) + (M_hat - M_mid) = M_hat - M_w by abel, map_sub]
    dsimp only [z_hat, z_w, M_hat, M_w, hm_d, hb_d]; abel
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans
    ((add_le_add hI (add_le_add hII₁ hII₂)).trans_eq (by ring))
/-- Combined `I_n + II_n + III_n` Lipschitz-type bound on `tildeNonlinearOp` around `u_hat` with
constant `schemeRatioConst` (`\label{eq:conve_proof1}`). -/
theorem norm_tildeNonlinearOp_sub_le (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {L : ℝ≥0} (hL : LipschitzWith L (deriv h))
    (g w : ProgL2 ℱ P) {u_hat : ProgL2 ℱ P} (hm : MemProgLinftyL2 u_hat) :
    ‖tildeNonlinearOp ℱ P hG hh g u_hat - tildeNonlinearOp ℱ P hG hh g w‖ ≤
      schemeRatioConst T G h (L : ℝ) u_hat * ‖w - u_hat‖ := by
  have hsplit : tildeNonlinearOp ℱ P hG hh g u_hat - tildeNonlinearOp ℱ P hG hh g w =
      (nonlinearOp ℱ P hG hh g u_hat - nonlinearOp ℱ P hG hh g w) -
        (volterraOp ℱ P hG (u_hat - w) + volterraAdjoint ℱ P hG (u_hat - w)) := by
    rw [tildeNonlinearOp_def, tildeNonlinearOp_def, map_sub, map_sub]; abel
  have hA := norm_nonlinearOp_sub_le ℱ P hT hG hh hL g w hm
  have hG₁ : ‖volterraOp ℱ P hG (u_hat - w)‖ ≤
      Real.sqrt (T * kernelConst T G) * ‖w - u_hat‖ :=
    (norm_volterraOp_le ℱ P hT hG (u_hat - w)).trans_eq (by rw [norm_sub_rev u_hat w])
  have hG₂ : ‖volterraAdjoint ℱ P hG (u_hat - w)‖ ≤
      Real.sqrt (T * kernelConst T G) * ‖w - u_hat‖ :=
    (norm_volterraAdjoint_le ℱ P hT hG (u_hat - w)).trans_eq (by rw [norm_sub_rev u_hat w])
  rw [hsplit, schemeRatioConst_def]
  exact ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans
    ((add_le_add hA (add_le_add hG₁ hG₂)).trans_eq (by ring))
/-- One-step contraction inequality `‖u^{[n+1]} - u_hat‖ ≤ (C̃ / γ) ‖u^{[n]} - u_hat‖` for any
solution `u_hat` of the nonlinear Fredholm equation in `ℒ^∞(Ω, L²([0, T]))`
(`\label{ss:proof_conv_scheme}`). -/
theorem norm_schemeIter_succ_sub_le (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hpsd : IsPosSemidefKernel ℱ P hG) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {L : ℝ≥0}
    (hL : LipschitzWith L (deriv h)) (α g : ProgL2 ℱ P) {u_hat : ProgL2 ℱ P}
    (hu_hat : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat) (hm : MemProgLinftyL2 u_hat)
    (n : ℕ) :
    ‖schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g (n + 1) - u_hat‖ ≤
      (schemeRatioConst T G h (L : ℝ) u_hat / γ) *
        ‖schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g n - u_hat‖ := by
  let u_next := schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g (n + 1)
  let u_curr := schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g n
  let d := u_next - u_hat
  have hdiff_op : linearFredholmOp ℱ P γ φ ϱ hG d =
      tildeNonlinearOp ℱ P hG hh g u_hat - tildeNonlinearOp ℱ P hG hh g u_curr := by
    dsimp only [d, u_next, u_curr]
    rw [map_sub, linearFredholmOp_schemeIter_succ,
      (isFredholmSolution_iff_linearFredholmOp ℱ P X₀ γ φ ϱ hG hh α g u_hat).mp hu_hat,
      schemeSource_def]
    abel
  have hcoerc : γ * ‖d‖ ^ 2 ≤
      ‖tildeNonlinearOp ℱ P hG hh g u_hat - tildeNonlinearOp ℱ P hG hh g u_curr‖ * ‖d‖ :=
    (inner_linearFredholmOp_self_ge ℱ P hT γ hφ hϱ hG hpsd d).trans
      (by rw [hdiff_op]; exact real_inner_le_norm _ d)
  have hmul_le : γ * ‖d‖ ≤ schemeRatioConst T G h (L : ℝ) u_hat * ‖u_curr - u_hat‖ := by
    have htilde := norm_tildeNonlinearOp_sub_le ℱ P hT hG hh hL g u_curr hm
    rcases eq_or_lt_of_le (norm_nonneg d) with hd0 | hd_pos
    · rw [← hd0, mul_zero]
      exact mul_nonneg (schemeRatioConst_nonneg T G hh L.2 u_hat) (norm_nonneg _)
    · exact (le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hcoerc) hd_pos).trans
        htilde
  rwa [div_mul_eq_mul_div, le_div_iff₀' hγ]
/-- Geometric error bound `‖u^{[n]} - u_hat‖ ≤ (C̃ / γ)^n ‖u_hat‖` for all `n ∈ ℕ`
(`\label{eq:convergence_rate}`). -/
theorem norm_schemeIter_sub_le (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ) (hφ : 0 ≤ φ)
    (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hpsd : IsPosSemidefKernel ℱ P hG) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {L : ℝ≥0}
    (hL : LipschitzWith L (deriv h)) (α g : ProgL2 ℱ P) {u_hat : ProgL2 ℱ P}
    (hu_hat : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat) (hm : MemProgLinftyL2 u_hat)
    (n : ℕ) :
    ‖schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g n - u_hat‖ ≤
      (schemeRatioConst T G h (L : ℝ) u_hat / γ) ^ n * ‖u_hat‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr_nn : 0 ≤ schemeRatioConst T G h (L : ℝ) u_hat / γ :=
      div_nonneg (schemeRatioConst_nonneg T G hh L.2 u_hat) hγ.le
    exact (norm_schemeIter_succ_sub_le ℱ P hT X₀ hγ hφ hϱ hG hpsd hh hL α g hu_hat hm n).trans
      ((mul_le_mul_of_nonneg_left ih hr_nn).trans_eq (by rw [pow_succ']; ring))
/-- Strong `ℒ²`-convergence `lim_{n → ∞} u^{[n]} = u_hat` of the iterative Fredholm scheme when
`C̃ < γ` (`\label{pp:conv_scheme}`). -/
theorem tendsto_schemeIter_of_ratio_lt (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 < γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hpsd : IsPosSemidefKernel ℱ P hG) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {L : ℝ≥0}
    (hL : LipschitzWith L (deriv h)) (α g : ProgL2 ℱ P) {u_hat : ProgL2 ℱ P}
    (hu_hat : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat) (hm : MemProgLinftyL2 u_hat)
    (hratio : schemeRatioConst T G h (L : ℝ) u_hat < γ) :
    Tendsto (fun n ↦ schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g n) atTop (𝓝 u_hat) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hr_nn : 0 ≤ schemeRatioConst T G h (L : ℝ) u_hat / γ :=
    div_nonneg (schemeRatioConst_nonneg T G hh L.2 u_hat) hγ.le
  have hr_lt : schemeRatioConst T G h (L : ℝ) u_hat / γ < 1 := (div_lt_one hγ).mpr hratio
  have hpow : Tendsto (fun n : ℕ ↦ (schemeRatioConst T G h (L : ℝ) u_hat / γ) ^ n * ‖u_hat‖)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const ‖u_hat‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_schemeIter_sub_le ℱ P hT X₀ hγ hφ hϱ hG hpsd hh hL α g hu_hat hm) hpow
/-- Uniqueness of solutions to the nonlinear stochastic Fredholm equation in `ℒ^∞(Ω, L²([0, T]))`
satisfying `schemeRatioConst < γ`, deduced from convergence of the common sequence `u^{[n]}`
(`\label{pp:conv_scheme}`, `Nonlinear_Impact_paper.tex`, lines 605–606). -/
theorem eq_of_isFredholmSolution_of_schemeRatioConst_lt (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ}
    (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hpsd : IsPosSemidefKernel ℱ P hG) {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {L : ℝ≥0}
    (hL : LipschitzWith L (deriv h)) (α g : ProgL2 ℱ P) {u₁ u₂ : ProgL2 ℱ P}
    (hu₁ : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u₁) (hm₁ : MemProgLinftyL2 u₁)
    (hr₁ : schemeRatioConst T G h (L : ℝ) u₁ < γ)
    (hu₂ : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u₂) (hm₂ : MemProgLinftyL2 u₂)
    (hr₂ : schemeRatioConst T G h (L : ℝ) u₂ < γ) :
    u₁ = u₂ :=
  tendsto_nhds_unique
    (tendsto_schemeIter_of_ratio_lt ℱ P hT X₀ hγ hφ hϱ hG hpsd hh hL α g hu₁ hm₁ hr₁)
    (tendsto_schemeIter_of_ratio_lt ℱ P hT X₀ hγ hφ hϱ hG hpsd hh hL α g hu₂ hm₂ hr₂)
end Estimates
end ConvergenceProof
end Papers.arxiv_2503_04323
