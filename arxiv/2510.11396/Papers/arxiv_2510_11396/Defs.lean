module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Othman Cherkaoui Dekkaki,
   "Hamilton-Jacobi Reachability for Viability Analysis of Constrained Waste-to-Energy Systems
   under Adversarial Uncertainty", arXiv:2510.11396, https://arxiv.org/abs/2510.11396, DOI:
   https://doi.org/10.1016/j.ejcon.2026.101501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.OrientedDistance
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Waste-to-Energy Viability System: State, Parameters, Signed Distances, and Hamiltonian

Core mathematical definitions, parameter spaces, signed distance functions, clamped Lipschitz
extensions, explicit Hamiltonian formulas, Isaacs minimax identity, and optimal bang-bang
controls for the three-dimensional Waste-to-Energy (WtE) robust reachability and viability system
of Bouhmady and Cherkaoui Dekkaki (`arXiv:2510.11396`, Sections 2, 3.1, 3.3, 3.5, and Table 2).

## Main declarations

- **State carrier and nonnegative orthant**:
  `State3`, `mkState3`, `mkState3_zero`, `mkState3_one`, `mkState3_two`, `state3_eq_mkState3`,
  `norm_mkState3_sq`, `mkState3_add`, `mkState3_smul`, `nonnegOrthant3`, `mem_nonnegOrthant3_iff`,
  `isClosed_nonnegOrthant3`, `convex_nonnegOrthant3`.
- **System parameters and baseline instance**: `WteParams`, `table2Params`.
- **Control and disturbance spaces**: `controlBox`, `disturbBox`, `IsAdmissibleControl`,
  `IsAdmissibleDisturb`, compactness/convexity/nonemptiness and constant-function lemmas.
- **Controlled dynamics and globally Lipschitz clamped extension**:
  `wteField`, `continuous_wteField`, `clampBox3`, `lipschitzWith_one_clampBox3`,
  `clampBox3_eq_self_of_norm_le`, `abs_clampBox3_apply_le`, `norm_clampBox3_le`, `wteClampedField`,
  `wteField_eq_wteClampedField_of_norm_le`, `exists_lipschitz_wteField_on_closedBall`,
  `wteClampedLipConst`, `lipschitzWith_wteClampedField`, `wteClampedBound`,
  `norm_wteClampedField_le`.
- **Feasible domain, target region, and signed distances**:
  `feasibleDomain`, `targetRegion`, `orientedDist_eq_piecewise`, `gD`, `gQ`, `gD_nonpos_iff`,
  `gQ_nonpos_iff`, `lipschitzWith_one_gD`, `lipschitzWith_one_gQ`, `gD_le_gQ`, `clampReal`,
  `gDClamped`, `gQClamped`.
- **Hamiltonian, Isaacs condition, and bang-bang controls**:
  `wteHamiltonian`, `wteUpperHamiltonian`, `wteClampedHamiltonian`,
  `wteHamiltonian_eq_wteUpperHamiltonian`, `wteClampedHamiltonian_eq_upper`,
  `wteHamiltonian_eq_explicit`, `bangBangI`, `bangBangQ`, `bangBangControl_mem_controlBox`,
  `wteHamiltonian_eq_sSup_bangBang`, `wteClampedHamiltonian_lipschitz_cov`,
  `wteClampedHamiltonian_lipschitz_state`, `table2Params_witness`.
  (All exported inside `namespace Papers.arxiv_2510_11396`.)

## Source correspondence

Formalizes `elsarticle-template-num.tex`:
- Section 2: state $\mathbf{z} = (x, K, E) \in \mathbb{R}^3_+$, control
  set $\mathcal{U}$ and disturbance set $\mathcal{A}$, controlled ODE `\label{eq:dynamics}`,
  compact feasible domain $\mathcal{D}$, sustainable target region $\mathcal{M}_Q$, and
  Hamiltonian $H(\mathbf{z}, p)$.
- Section 3.1: standing regularity and Isaacs condition (A1)–(A2).
- Section 3.3: signed distance functions $g_Q$ and $g_D$.
- Section 3.5: explicit Hamiltonian formula and bang-bang optimal controls $(q^*, I^*)$.
- Section 4: baseline model parameter values `table2Params`.

## Formalization Notes

- In Section 3.5, the display formula for $H(y, p)$ writes $p_x(-\beta x - q K x)$ while also
  including the term $\min_q (\mu p_E - p_x) q K x$, duplicating $-p_x q K x$; the exact
  identity `wteHamiltonian_eq_explicit` drops the duplicate $-q K x$ from the first term.
- Under the standing hypothesis $z \in \mathbb{R}^3_+$, `wteHamiltonian_eq_sSup_bangBang` states
  the nonnegative product guard `0 ≤ z 0 * z 1` explicitly.
- In Section 3.1, assumption (A1) describes $f$ as globally Lipschitz with linear growth; because
  of the bilinear term $q K x$, $f$ is locally Lipschitz on $\mathbb{R}^3$ and uniformly Lipschitz
  on each compact ball `Metric.closedBall 0 R`, captured globally via the clamped extension
  `wteClampedField`.
-/

@[expose] public section

namespace Papers.arxiv_2510_11396

open Set
open scoped NNReal InnerProductSpace

/-! ### 1. State Carrier and Nonnegative Orthant -/

/-- Three-dimensional Euclidean state carrier `(x, K, E) ∈ ℝ³`. -/
abbrev State3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Constructs a state vector `(x, K, E)` in `State3`. -/
noncomputable def mkState3 (x K E : ℝ) : State3 := WithLp.toLp 2 ![x, K, E]

/-- Definitional formula for `mkState3`. -/
theorem mkState3_def (x K E : ℝ) : mkState3 x K E = WithLp.toLp 2 ![x, K, E] := rfl

@[simp, grind =]
theorem mkState3_zero (x K E : ℝ) : mkState3 x K E 0 = x := rfl

@[simp, grind =]
theorem mkState3_one (x K E : ℝ) : mkState3 x K E 1 = K := rfl

@[simp, grind =]
theorem mkState3_two (x K E : ℝ) : mkState3 x K E 2 = E := rfl

@[simp, grind =]
theorem mkState3_eta (z : State3) : mkState3 (z 0) (z 1) (z 2) = z := by
  ext i; fin_cases i <;> rfl

/-- Any `z : State3` equals `mkState3 (z 0) (z 1) (z 2)`. -/
theorem state3_eq_mkState3 (z : State3) : z = mkState3 (z 0) (z 1) (z 2) :=
  (mkState3_eta z).symm

/-- Squared Euclidean norm of `mkState3 x K E`. -/
theorem norm_mkState3_sq (x K E : ℝ) : ‖mkState3 x K E‖ ^ 2 = x ^ 2 + K ^ 2 + E ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [add_assoc]

@[simp, grind =]
theorem mkState3_add (x₁ K₁ E₁ x₂ K₂ E₂ : ℝ) :
    mkState3 x₁ K₁ E₁ + mkState3 x₂ K₂ E₂ = mkState3 (x₁ + x₂) (K₁ + K₂) (E₁ + E₂) := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem mkState3_smul (c x K E : ℝ) :
    c • mkState3 x K E = mkState3 (c * x) (c * K) (c * E) := by
  ext i; fin_cases i <;> simp

/-- Real inner product on `State3` expanded in coordinates. -/
theorem inner_state3 (z w : State3) :
    ⟪z, w⟫_ℝ = z 0 * w 0 + z 1 * w 1 + z 2 * w 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm, add_assoc]

/-- Joint continuity of `mkState3` in its three coordinate inputs. -/
theorem continuous_mkState3 :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ mkState3 q.1 q.2.1 q.2.2) := by
  change Continuous (WithLp.toLp 2 ∘ (fun q : ℝ × ℝ × ℝ ↦ ![q.1, q.2.1, q.2.2]))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private lemma abs_coord_le_norm_state3 (z : State3) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma norm_state3_le_sum_abs (z : State3) : ‖z‖ ≤ |z 0| + |z 1| + |z 2| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z 0| + |z 1| + |z 2|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2),
      sq_abs (z 0), sq_abs (z 1), sq_abs (z 2)]
  exact (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp hsq

/-- The nonnegative orthant `ℝ³_+` inside `State3`. -/
def nonnegOrthant3 : Set State3 := {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2}

/-- Definitional formula for `nonnegOrthant3`. -/
theorem nonnegOrthant3_def : nonnegOrthant3 = {z : State3 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2} := rfl

@[simp, grind =]
theorem mem_nonnegOrthant3_iff (z : State3) :
    z ∈ nonnegOrthant3 ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 := Iff.rfl

/-- `nonnegOrthant3` is closed in `State3`. -/
theorem isClosed_nonnegOrthant3 : IsClosed nonnegOrthant3 := by
  have h : ∀ i : Fin 3, IsClosed {z : State3 | 0 ≤ z i} := fun i ↦
    isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i)
  simpa only [nonnegOrthant3, Set.ofPred_and] using (h 0).inter ((h 1).inter (h 2))

/-- `nonnegOrthant3` is convex in `State3`. -/
theorem convex_nonnegOrthant3 : Convex ℝ nonnegOrthant3 := by
  intro x hx y hy a b ha hb _
  simp only [mem_nonnegOrthant3_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩

/-- The origin belongs to `nonnegOrthant3`. -/
theorem zero_mem_nonnegOrthant3 : (0 : State3) ∈ nonnegOrthant3 := by simp

/-! ### 2. System Parameters and Table 2 Instance -/

/-- Physical, control, disturbance, and constraint parameters for the Waste-to-Energy system. -/
@[ext]
structure WteParams where
  /-- Lower bound on the waste inflow disturbance rate `η`. -/
  etaMin : ℝ
  /-- Upper bound on the waste inflow disturbance rate `η`. -/
  etaMax : ℝ
  /-- Strict positivity of `etaMin`. -/
  etaMin_pos : 0 < etaMin
  /-- Ordering `etaMin ≤ etaMax`. -/
  etaMin_le_etaMax : etaMin ≤ etaMax
  /-- Maximum waste processing fraction `q`. -/
  qMax : ℝ
  /-- Maximum capital investment rate `I`. -/
  IMax : ℝ
  /-- Nonnegativity of `qMax`. -/
  qMax_nonneg : 0 ≤ qMax
  /-- Nonnegativity of `IMax`. -/
  IMax_nonneg : 0 ≤ IMax
  /-- Natural biodegradation rate of waste. -/
  beta : ℝ
  /-- Depreciation rate of installed processing capital. -/
  gamma : ℝ
  /-- Energy conversion efficiency of waste processing. -/
  mu : ℝ
  /-- Energy dissipation coefficient. -/
  alpha : ℝ
  /-- Energy cost coefficient for capital maintenance. -/
  alphaK : ℝ
  /-- Nonnegativity of `beta`. -/
  beta_nonneg : 0 ≤ beta
  /-- Strict positivity of `gamma`. -/
  gamma_pos : 0 < gamma
  /-- Strict positivity of `mu`. -/
  mu_pos : 0 < mu
  /-- Strict positivity of `alpha`. -/
  alpha_pos : 0 < alpha
  /-- Nonnegativity of `alphaK`. -/
  alphaK_nonneg : 0 ≤ alphaK
  /-- Upper storage limit on waste stock `x` in `feasibleDomain`. -/
  xMax : ℝ
  /-- Upper bound on processing capital `K` in `feasibleDomain`. -/
  KMax : ℝ
  /-- Upper bound on cumulative energy `E` in `feasibleDomain`. -/
  EMax : ℝ
  /-- Strict positivity of `xMax`. -/
  xMax_pos : 0 < xMax
  /-- Strict positivity of `KMax`. -/
  KMax_pos : 0 < KMax
  /-- Strict positivity of `EMax`. -/
  EMax_pos : 0 < EMax
  /-- Admissible residual waste threshold `Q` in `targetRegion`. -/
  Q : ℝ
  /-- Effective sustainable capital limit `Keff` in `targetRegion`. -/
  Keff : ℝ
  /-- Minimum cumulative energy requirement `Emin` in `targetRegion`. -/
  Emin : ℝ
  /-- Strict positivity of `Q`. -/
  Q_pos : 0 < Q
  /-- Nonnegativity of `Keff`. -/
  Keff_nonneg : 0 ≤ Keff
  /-- Consistency bound `Keff ≤ KMax`. -/
  Keff_le_KMax : Keff ≤ KMax
  /-- Nonnegativity of `Emin`. -/
  Emin_nonneg : 0 ≤ Emin
  /-- Consistency bound `Emin ≤ EMax`. -/
  Emin_le_EMax : Emin ≤ EMax

/-- Strict positivity of `p.etaMax`. -/
theorem WteParams.etaMax_pos (p : WteParams) : 0 < p.etaMax :=
  lt_of_lt_of_le p.etaMin_pos p.etaMin_le_etaMax

/-- Nonnegativity of `p.etaMin`. -/
theorem WteParams.etaMin_nonneg (p : WteParams) : 0 ≤ p.etaMin := p.etaMin_pos.le

/-- Nonnegativity of `p.etaMax`. -/
theorem WteParams.etaMax_nonneg (p : WteParams) : 0 ≤ p.etaMax := p.etaMax_pos.le

/-- Baseline simulation parameter configuration from Table 2 and the numerical domain setup. -/
def table2Params : WteParams where
  etaMin := 22.5
  etaMax := 27.5
  etaMin_pos := by norm_num
  etaMin_le_etaMax := by norm_num
  qMax := 1
  IMax := 1
  qMax_nonneg := by norm_num
  IMax_nonneg := by norm_num
  beta := 0.2
  gamma := 0.2
  mu := 0.8
  alpha := 0.2
  alphaK := 0.2
  beta_nonneg := by norm_num
  gamma_pos := by norm_num
  mu_pos := by norm_num
  alpha_pos := by norm_num
  alphaK_nonneg := by norm_num
  xMax := 50
  KMax := 50
  EMax := 50
  xMax_pos := by norm_num
  KMax_pos := by norm_num
  EMax_pos := by norm_num
  Q := 15
  Keff := 10
  Emin := 0
  Q_pos := by norm_num
  Keff_nonneg := by norm_num
  Keff_le_KMax := by norm_num
  Emin_nonneg := by norm_num
  Emin_le_EMax := by norm_num

/-! ### 3. Control and Disturbance Spaces -/

/-- Instantaneous control constraint box `[0, qMax] × [0, IMax]`. -/
def controlBox (p : WteParams) : Set (ℝ × ℝ) := Set.Icc 0 p.qMax ×ˢ Set.Icc 0 p.IMax

/-- Definitional formula for `controlBox`. -/
theorem controlBox_def (p : WteParams) :
    controlBox p = Set.Icc 0 p.qMax ×ˢ Set.Icc 0 p.IMax := rfl

@[simp, grind =]
theorem mem_controlBox_iff (p : WteParams) (u : ℝ × ℝ) :
    u ∈ controlBox p ↔ (0 ≤ u.1 ∧ u.1 ≤ p.qMax) ∧ (0 ≤ u.2 ∧ u.2 ≤ p.IMax) := Iff.rfl

/-- `controlBox p` is compact in `ℝ × ℝ`. -/
theorem isCompact_controlBox (p : WteParams) : IsCompact (controlBox p) :=
  isCompact_Icc.prod isCompact_Icc

/-- `controlBox p` is closed in `ℝ × ℝ`. -/
theorem isClosed_controlBox (p : WteParams) : IsClosed (controlBox p) :=
  (isCompact_controlBox p).isClosed

/-- `controlBox p` is convex in `ℝ × ℝ`. -/
theorem convex_controlBox (p : WteParams) : Convex ℝ (controlBox p) :=
  (convex_Icc 0 p.qMax).prod (convex_Icc 0 p.IMax)

/-- `(0, 0)` belongs to `controlBox p`. -/
theorem zero_mem_controlBox (p : WteParams) : (0 : ℝ × ℝ) ∈ controlBox p :=
  ⟨⟨le_rfl, p.qMax_nonneg⟩, ⟨le_rfl, p.IMax_nonneg⟩⟩

/-- `controlBox p` is nonempty. -/
theorem nonempty_controlBox (p : WteParams) : (controlBox p).Nonempty :=
  ⟨0, zero_mem_controlBox p⟩

/-- Instantaneous disturbance interval `[etaMin, etaMax]`. -/
def disturbBox (p : WteParams) : Set ℝ := Set.Icc p.etaMin p.etaMax

/-- Definitional formula for `disturbBox`. -/
theorem disturbBox_def (p : WteParams) : disturbBox p = Set.Icc p.etaMin p.etaMax := rfl

@[simp, grind =]
theorem mem_disturbBox_iff (p : WteParams) (η : ℝ) :
    η ∈ disturbBox p ↔ p.etaMin ≤ η ∧ η ≤ p.etaMax := Iff.rfl

/-- `disturbBox p` is compact in `ℝ`. -/
theorem isCompact_disturbBox (p : WteParams) : IsCompact (disturbBox p) := isCompact_Icc

/-- `disturbBox p` is closed in `ℝ`. -/
theorem isClosed_disturbBox (p : WteParams) : IsClosed (disturbBox p) := isClosed_Icc

/-- `disturbBox p` is convex in `ℝ`. -/
theorem convex_disturbBox (p : WteParams) : Convex ℝ (disturbBox p) :=
  convex_Icc p.etaMin p.etaMax

/-- `p.etaMin` belongs to `disturbBox p`. -/
theorem etaMin_mem_disturbBox (p : WteParams) : p.etaMin ∈ disturbBox p :=
  ⟨le_rfl, p.etaMin_le_etaMax⟩

/-- `p.etaMax` belongs to `disturbBox p`. -/
theorem etaMax_mem_disturbBox (p : WteParams) : p.etaMax ∈ disturbBox p :=
  ⟨p.etaMin_le_etaMax, le_rfl⟩

/-- `disturbBox p` is nonempty. -/
theorem nonempty_disturbBox (p : WteParams) : (disturbBox p).Nonempty :=
  ⟨p.etaMin, etaMin_mem_disturbBox p⟩

/-- Admissibility of `u : ℝ → ℝ × ℝ`: measurable and valued in `controlBox p` on `[0, ∞)`. -/
def IsAdmissibleControl (p : WteParams) (u : ℝ → ℝ × ℝ) : Prop :=
  Measurable u ∧ ∀ t ≥ 0, u t ∈ controlBox p

/-- Definitional formula for `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (p : WteParams) (u : ℝ → ℝ × ℝ) :
    IsAdmissibleControl p u = (Measurable u ∧ ∀ t ≥ 0, u t ∈ controlBox p) := rfl

@[simp, grind =]
theorem isAdmissibleControl_iff (p : WteParams) (u : ℝ → ℝ × ℝ) :
    IsAdmissibleControl p u ↔ Measurable u ∧ ∀ t ≥ 0, u t ∈ controlBox p := Iff.rfl

/-- Any constant control in `controlBox p` is admissible. -/
theorem isAdmissibleControl_const (p : WteParams) {u₀ : ℝ × ℝ} (hu : u₀ ∈ controlBox p) :
    IsAdmissibleControl p (fun _ ↦ u₀) :=
  ⟨measurable_const, fun _ _ ↦ hu⟩

/-- Admissibility of `η : ℝ → ℝ`: measurable and valued in `disturbBox p` on `[0, ∞)`. -/
def IsAdmissibleDisturb (p : WteParams) (η : ℝ → ℝ) : Prop :=
  Measurable η ∧ ∀ t ≥ 0, η t ∈ disturbBox p

/-- Definitional formula for `IsAdmissibleDisturb`. -/
theorem isAdmissibleDisturb_def (p : WteParams) (η : ℝ → ℝ) :
    IsAdmissibleDisturb p η = (Measurable η ∧ ∀ t ≥ 0, η t ∈ disturbBox p) := rfl

@[simp, grind =]
theorem isAdmissibleDisturb_iff (p : WteParams) (η : ℝ → ℝ) :
    IsAdmissibleDisturb p η ↔ Measurable η ∧ ∀ t ≥ 0, η t ∈ disturbBox p := Iff.rfl

/-- Any constant disturbance in `disturbBox p` is admissible. -/
theorem isAdmissibleDisturb_const (p : WteParams) {η₀ : ℝ} (hη : η₀ ∈ disturbBox p) :
    IsAdmissibleDisturb p (fun _ ↦ η₀) :=
  ⟨measurable_const, fun _ _ ↦ hη⟩

/-! ### 4. Controlled Dynamics and Clamped Globally Lipschitz Extension -/

/-- Controlled WtE vector field `f(z, η, u)` governing `(ẋ, K̇, Ė)`. -/
noncomputable def wteField (p : WteParams) (z : State3) (η : ℝ) (u : ℝ × ℝ) : State3 :=
  mkState3 (η - (p.beta + u.1 * z 1) * z 0) (u.2 - p.gamma * z 1)
    (p.mu * u.1 * z 1 * z 0 - p.alpha * z 2 - p.alphaK * z 1)

/-- Definitional formula for `wteField`. -/
theorem wteField_def (p : WteParams) (z : State3) (η : ℝ) (u : ℝ × ℝ) :
    wteField p z η u = mkState3 (η - (p.beta + u.1 * z 1) * z 0) (u.2 - p.gamma * z 1)
      (p.mu * u.1 * z 1 * z 0 - p.alpha * z 2 - p.alphaK * z 1) := rfl

@[simp, grind =]
theorem wteField_zero (p : WteParams) (z : State3) (η : ℝ) (u : ℝ × ℝ) :
    wteField p z η u 0 = η - (p.beta + u.1 * z 1) * z 0 := rfl

@[simp, grind =]
theorem wteField_one (p : WteParams) (z : State3) (η : ℝ) (u : ℝ × ℝ) :
    wteField p z η u 1 = u.2 - p.gamma * z 1 := rfl

@[simp, grind =]
theorem wteField_two (p : WteParams) (z : State3) (η : ℝ) (u : ℝ × ℝ) :
    wteField p z η u 2 = p.mu * u.1 * z 1 * z 0 - p.alpha * z 2 - p.alphaK * z 1 := rfl

/-- Joint continuity of `wteField p` in `(z, η, u)`. -/
theorem continuous_wteField (p : WteParams) :
    Continuous (fun arg : State3 × ℝ × (ℝ × ℝ) ↦ wteField p arg.1 arg.2.1 arg.2.2) := by
  have hz : ∀ i : Fin 3, Continuous (fun arg : State3 × ℝ × (ℝ × ℝ) ↦ arg.1 i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_fst
  have hη : Continuous (fun arg : State3 × ℝ × (ℝ × ℝ) ↦ arg.2.1) :=
    continuous_fst.comp continuous_snd
  have hq : Continuous (fun arg : State3 × ℝ × (ℝ × ℝ) ↦ arg.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hI : Continuous (fun arg : State3 × ℝ × (ℝ × ℝ) ↦ arg.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact continuous_mkState3.comp
    ((hη.sub ((continuous_const.add (hq.mul (hz 1))).mul (hz 0))).prodMk
      ((hI.sub (continuous_const.mul (hz 1))).prodMk
        (((((continuous_const.mul hq).mul (hz 1)).mul (hz 0)).sub
          (continuous_const.mul (hz 2))).sub (continuous_const.mul (hz 1)))))

/-- Coordinatewise clamping of `State3` onto `[-R, R]³`. -/
noncomputable def clampBox3 {R : ℝ} (hR : 0 ≤ R) (z : State3) : State3 :=
  WithLp.toLp 2 (fun i ↦ (Set.projIcc (-R) R (by linarith) (z i) : ℝ))

/-- Definitional formula for `clampBox3`. -/
theorem clampBox3_def {R : ℝ} (hR : 0 ≤ R) (z : State3) :
    clampBox3 hR z = WithLp.toLp 2 (fun i ↦ (Set.projIcc (-R) R (by linarith) (z i) : ℝ)) := rfl

@[simp, grind =]
theorem clampBox3_apply {R : ℝ} (hR : 0 ≤ R) (z : State3) (i : Fin 3) :
    clampBox3 hR z i = (Set.projIcc (-R) R (by linarith) (z i) : ℝ) := rfl

/-- `clampBox3 hR` is `1`-Lipschitz on `State3`. -/
theorem lipschitzWith_one_clampBox3 {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (clampBox3 hR) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  have hsq : dist (clampBox3 hR x) (clampBox3 hR y) ^ 2 ≤ dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ dist_nonneg dist_nonneg).mpr ?_
    simpa only [clampBox3_apply, Real.dist_eq] using
      Set.abs_projIcc_sub_projIcc (by linarith : -R ≤ R) (c := x i) (d := y i)
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- `clampBox3 hR` acts as the identity on `Metric.closedBall (0 : State3) R`. -/
theorem clampBox3_eq_self_of_norm_le {R : ℝ} (hR : 0 ≤ R) {z : State3} (hz : ‖z‖ ≤ R) :
    clampBox3 hR z = z := by
  ext i
  have hmem : z i ∈ Set.Icc (-R) R := abs_le.mp ((abs_coord_le_norm_state3 z i).trans hz)
  simp [clampBox3_apply, Set.projIcc_of_mem (by linarith : -R ≤ R) hmem]

/-- Each coordinate of `clampBox3 hR z` has absolute value at most `R`. -/
theorem abs_clampBox3_apply_le {R : ℝ} (hR : 0 ≤ R) (z : State3) (i : Fin 3) :
    |clampBox3 hR z i| ≤ R :=
  abs_le.mpr (Set.projIcc (-R) R (by linarith) (z i)).2

/-- The Euclidean norm of `clampBox3 hR z` is bounded by `√3 * R`. -/
theorem norm_clampBox3_le {R : ℝ} (hR : 0 ≤ R) (z : State3) :
    ‖clampBox3 hR z‖ ≤ √3 * R := by
  have hcoord : ∀ i : Fin 3, (clampBox3 hR z i) ^ 2 ≤ R ^ 2 := fun i ↦ by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hR).mpr (abs_clampBox3_apply_le hR z i)
  have hsq : ‖clampBox3 hR z‖ ^ 2 ≤ (√3 * R) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [hcoord 0, hcoord 1, hcoord 2]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Globally Lipschitz, uniformly bounded clamped extension of `wteField`. -/
noncomputable def wteClampedField (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (z : State3) (η : ℝ)
    (u : ℝ × ℝ) : State3 :=
  wteField p (clampBox3 hR z) η u

/-- Definitional formula for `wteClampedField`. -/
theorem wteClampedField_def (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (z : State3) (η : ℝ)
    (u : ℝ × ℝ) :
    wteClampedField p hR z η u = wteField p (clampBox3 hR z) η u := rfl

@[simp, grind =]
theorem wteClampedField_zero (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (z : State3) (η : ℝ)
    (u : ℝ × ℝ) :
    wteClampedField p hR z η u 0 =
      η - (p.beta + u.1 * clampBox3 hR z 1) * clampBox3 hR z 0 := rfl

@[simp, grind =]
theorem wteClampedField_one (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (z : State3) (η : ℝ)
    (u : ℝ × ℝ) :
    wteClampedField p hR z η u 1 = u.2 - p.gamma * clampBox3 hR z 1 := rfl

@[simp, grind =]
theorem wteClampedField_two (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (z : State3) (η : ℝ)
    (u : ℝ × ℝ) :
    wteClampedField p hR z η u 2 =
      p.mu * u.1 * clampBox3 hR z 1 * clampBox3 hR z 0 -
        p.alpha * clampBox3 hR z 2 - p.alphaK * clampBox3 hR z 1 := rfl

/-- `wteField` agrees with `wteClampedField` on `Metric.closedBall (0 : State3) R`. -/
theorem wteField_eq_wteClampedField_of_norm_le (p : WteParams) {R : ℝ} (hR : 0 ≤ R)
    {z : State3} (hz : ‖z‖ ≤ R) (η : ℝ) (u : ℝ × ℝ) :
    wteField p z η u = wteClampedField p hR z η u := by
  rw [wteClampedField_def, clampBox3_eq_self_of_norm_le hR hz]

/-- Joint continuity of `wteClampedField p hR` in `(z, η, u)`. -/
theorem continuous_wteClampedField (p : WteParams) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (fun arg : State3 × ℝ × (ℝ × ℝ) ↦
      wteClampedField p hR arg.1 arg.2.1 arg.2.2) :=
  (continuous_wteField p).comp
    (((lipschitzWith_one_clampBox3 hR).continuous.comp continuous_fst).prodMk continuous_snd)

/-- Explicit global state Lipschitz constant for `wteClampedField p hR`. -/
noncomputable def wteClampedLipConst (p : WteParams) (R : ℝ) : ℝ≥0 :=
  ⟨p.beta + p.gamma + p.alpha + p.alphaK + 2 * (1 + p.mu) * p.qMax * max R 0, by
    have := p.beta_nonneg; have := p.gamma_pos.le; have := p.alpha_pos.le
    have := p.alphaK_nonneg; have := p.mu_pos.le; have := p.qMax_nonneg
    positivity⟩

/-- Definitional formula for `wteClampedLipConst`. -/
theorem wteClampedLipConst_def (p : WteParams) (R : ℝ) :
    (wteClampedLipConst p R : ℝ) =
      p.beta + p.gamma + p.alpha + p.alphaK + 2 * (1 + p.mu) * p.qMax * max R 0 := rfl

/-- Formula for `(wteClampedLipConst p R : ℝ)` when `0 ≤ R`. -/
theorem coe_wteClampedLipConst_of_nonneg (p : WteParams) {R : ℝ} (hR : 0 ≤ R) :
    (wteClampedLipConst p R : ℝ) =
      p.beta + p.gamma + p.alpha + p.alphaK + 2 * (1 + p.mu) * p.qMax * R := by
  rw [wteClampedLipConst_def, max_eq_left hR]

/-- `wteClampedField p hR` is globally Lipschitz in `z`, with constant `wteClampedLipConst p R`
independent of `η` and `u ∈ controlBox p`. -/
theorem lipschitzWith_wteClampedField (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (η : ℝ)
    {u : ℝ × ℝ} (hu : u ∈ controlBox p) :
    LipschitzWith (wteClampedLipConst p R) (fun z ↦ wteClampedField p hR z η u) := by
  have hβ := p.beta_nonneg; have hγ := p.gamma_pos.le; have hα := p.alpha_pos.le
  have hαK := p.alphaK_nonneg; have hμ := p.mu_pos.le; have hqM_nn := p.qMax_nonneg
  refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
  set c := clampBox3 hR z
  set c' := clampBox3 hR z'
  have hcc' : ‖c - c'‖ ≤ ‖z - z'‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_clampBox3 hR).dist_le_mul z z'
  have hc0 : |c 0| ≤ R := abs_clampBox3_apply_le hR z 0
  have hc'1 : |c' 1| ≤ R := abs_clampBox3_apply_le hR z' 1
  have hd : ∀ i : Fin 3, |c i - c' i| ≤ ‖c - c'‖ := fun i ↦ by
    simpa only [PiLp.sub_apply] using abs_coord_le_norm_state3 (c - c') i
  have hq0 : 0 ≤ u.1 := ((mem_controlBox_iff p u).mp hu).1.1
  have hqM : u.1 ≤ p.qMax := ((mem_controlBox_iff p u).mp hu).1.2
  have hprod : |c 1 * c 0 - c' 1 * c' 0| ≤ 2 * R * ‖c - c'‖ := by
    rw [show c 1 * c 0 - c' 1 * c' 0 = (c 1 - c' 1) * c 0 + c' 1 * (c 0 - c' 0) by ring]
    calc |(c 1 - c' 1) * c 0 + c' 1 * (c 0 - c' 0)|
        ≤ |c 1 - c' 1| * |c 0| + |c' 1| * |c 0 - c' 0| := by
          simpa only [abs_mul] using abs_add_le ((c 1 - c' 1) * c 0) (c' 1 * (c 0 - c' 0))
      _ ≤ ‖c - c'‖ * R + R * ‖c - c'‖ := add_le_add
          (mul_le_mul (hd 1) hc0 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hc'1 (hd 0) (abs_nonneg _) hR)
      _ = 2 * R * ‖c - c'‖ := by ring
  have hdiff0 : |wteClampedField p hR z η u 0 - wteClampedField p hR z' η u 0| ≤
      (p.beta + 2 * p.qMax * R) * ‖c - c'‖ := by
    rw [show wteClampedField p hR z η u 0 - wteClampedField p hR z' η u 0 =
        -(p.beta * (c 0 - c' 0)) - u.1 * (c 1 * c 0 - c' 1 * c' 0) by
      simp only [wteClampedField_zero, c, c']; ring]
    calc |-(p.beta * (c 0 - c' 0)) - u.1 * (c 1 * c 0 - c' 1 * c' 0)|
        ≤ p.beta * |c 0 - c' 0| + u.1 * |c 1 * c 0 - c' 1 * c' 0| := by
          simpa only [abs_neg, abs_mul, abs_of_nonneg hβ, abs_of_nonneg hq0] using
            abs_sub (-(p.beta * (c 0 - c' 0))) (u.1 * (c 1 * c 0 - c' 1 * c' 0))
      _ ≤ p.beta * ‖c - c'‖ + p.qMax * (2 * R * ‖c - c'‖) := by gcongr; exact hd 0
      _ = (p.beta + 2 * p.qMax * R) * ‖c - c'‖ := by ring
  have hdiff1 : |wteClampedField p hR z η u 1 - wteClampedField p hR z' η u 1| ≤
      p.gamma * ‖c - c'‖ := by
    rw [show wteClampedField p hR z η u 1 - wteClampedField p hR z' η u 1 =
        -(p.gamma * (c 1 - c' 1)) by simp only [wteClampedField_one, c, c']; ring,
      abs_neg, abs_mul, abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left (hd 1) hγ
  have hdiff2 : |wteClampedField p hR z η u 2 - wteClampedField p hR z' η u 2| ≤
      (2 * p.mu * p.qMax * R + p.alpha + p.alphaK) * ‖c - c'‖ := by
    rw [show wteClampedField p hR z η u 2 - wteClampedField p hR z' η u 2 =
        p.mu * u.1 * (c 1 * c 0 - c' 1 * c' 0) - p.alpha * (c 2 - c' 2) -
          p.alphaK * (c 1 - c' 1) by simp only [wteClampedField_two, c, c']; ring]
    have htri : |p.mu * u.1 * (c 1 * c 0 - c' 1 * c' 0) - p.alpha * (c 2 - c' 2) -
          p.alphaK * (c 1 - c' 1)| ≤
        p.mu * u.1 * |c 1 * c 0 - c' 1 * c' 0| + p.alpha * |c 2 - c' 2| +
          p.alphaK * |c 1 - c' 1| := by
      calc _ ≤ |p.mu * u.1 * (c 1 * c 0 - c' 1 * c' 0) - p.alpha * (c 2 - c' 2)| +
              |p.alphaK * (c 1 - c' 1)| := abs_sub _ _
        _ ≤ (|p.mu * u.1 * (c 1 * c 0 - c' 1 * c' 0)| + |p.alpha * (c 2 - c' 2)|) +
              |p.alphaK * (c 1 - c' 1)| := add_le_add (abs_sub _ _) le_rfl
        _ = _ := by
            simp only [abs_mul, abs_of_nonneg hμ, abs_of_nonneg hq0,
              abs_of_nonneg hα, abs_of_nonneg hαK]
    calc _ ≤ p.mu * p.qMax * (2 * R * ‖c - c'‖) + p.alpha * ‖c - c'‖ + p.alphaK * ‖c - c'‖ := by
          refine htri.trans (add_le_add (add_le_add ?_ ?_) ?_)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hqM hμ) hprod (abs_nonneg _)
              (mul_nonneg hμ hqM_nn)
          · exact mul_le_mul_of_nonneg_left (hd 2) hα
          · exact mul_le_mul_of_nonneg_left (hd 1) hαK
      _ = (2 * p.mu * p.qMax * R + p.alpha + p.alphaK) * ‖c - c'‖ := by ring
  rw [dist_eq_norm, coe_wteClampedLipConst_of_nonneg p hR, ← dist_eq_norm, dist_eq_norm z z']
  calc ‖wteClampedField p hR z η u - wteClampedField p hR z' η u‖
      ≤ |(wteClampedField p hR z η u - wteClampedField p hR z' η u) 0| +
          |(wteClampedField p hR z η u - wteClampedField p hR z' η u) 1| +
          |(wteClampedField p hR z η u - wteClampedField p hR z' η u) 2| :=
        norm_state3_le_sum_abs _
    _ ≤ (p.beta + 2 * p.qMax * R) * ‖c - c'‖ + p.gamma * ‖c - c'‖ +
          (2 * p.mu * p.qMax * R + p.alpha + p.alphaK) * ‖c - c'‖ := by
        simpa only [PiLp.sub_apply] using add_le_add (add_le_add hdiff0 hdiff1) hdiff2
    _ = (p.beta + p.gamma + p.alpha + p.alphaK + 2 * (1 + p.mu) * p.qMax * R) * ‖c - c'‖ := by
        ring
    _ ≤ (p.beta + p.gamma + p.alpha + p.alphaK + 2 * (1 + p.mu) * p.qMax * R) * ‖z - z'‖ :=
        mul_le_mul_of_nonneg_left hcc' (by positivity)

/-- Uniform Lipschitz regularity of `wteField p · η u` on `Metric.closedBall (0 : State3) R`. -/
theorem exists_lipschitz_wteField_on_closedBall (p : WteParams) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, ∀ η ∈ disturbBox p, ∀ u ∈ controlBox p,
      LipschitzOnWith L (fun z ↦ wteField p z η u) (Metric.closedBall (0 : State3) R) := by
  refine ⟨wteClampedLipConst p R, fun η _ u hu x hx y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  change edist (wteField p x η u) (wteField p y η u) ≤ _
  rw [wteField_eq_wteClampedField_of_norm_le p hR hx,
    wteField_eq_wteClampedField_of_norm_le p hR hy]
  exact lipschitzWith_wteClampedField p hR η hu x y

/-- Explicit uniform norm bound for `wteClampedField p hR`. -/
noncomputable def wteClampedBound (p : WteParams) (R : ℝ) : ℝ :=
  p.etaMax + p.IMax + (p.beta + p.gamma + p.alpha + p.alphaK) * max R 0 +
    (1 + p.mu) * p.qMax * max R 0 ^ 2

/-- Definitional formula for `wteClampedBound`. -/
theorem wteClampedBound_def (p : WteParams) (R : ℝ) :
    wteClampedBound p R =
      p.etaMax + p.IMax + (p.beta + p.gamma + p.alpha + p.alphaK) * max R 0 +
        (1 + p.mu) * p.qMax * max R 0 ^ 2 := rfl

/-- Strict positivity of `wteClampedBound p R`. -/
theorem wteClampedBound_pos (p : WteParams) (R : ℝ) : 0 < wteClampedBound p R := by
  have := p.etaMax_pos; have := p.IMax_nonneg; have := p.beta_nonneg
  have := p.gamma_pos; have := p.alpha_pos; have := p.alphaK_nonneg
  have := p.mu_pos; have := p.qMax_nonneg
  rw [wteClampedBound_def]; positivity

/-- Nonnegativity of `wteClampedBound p R`. -/
theorem wteClampedBound_nonneg (p : WteParams) (R : ℝ) : 0 ≤ wteClampedBound p R :=
  (wteClampedBound_pos p R).le

/-- Uniform norm bound on `wteClampedField p hR` for all `z`, `η ∈ disturbBox p`, and
`u ∈ controlBox p`. -/
theorem norm_wteClampedField_le (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (z : State3)
    {η : ℝ} (hη : η ∈ disturbBox p) {u : ℝ × ℝ} (hu : u ∈ controlBox p) :
    ‖wteClampedField p hR z η u‖ ≤ wteClampedBound p R := by
  have hβ := p.beta_nonneg; have hγ := p.gamma_pos.le; have hα := p.alpha_pos.le
  have hαK := p.alphaK_nonneg; have hμ := p.mu_pos.le; have hqM_nn := p.qMax_nonneg
  set c := clampBox3 hR z
  have hc0 : |c 0| ≤ R := abs_clampBox3_apply_le hR z 0
  have hc1 : |c 1| ≤ R := abs_clampBox3_apply_le hR z 1
  have hc2 : |c 2| ≤ R := abs_clampBox3_apply_le hR z 2
  have hη_abs : |η| ≤ p.etaMax := by
    have hη_nn : 0 ≤ η := p.etaMin_nonneg.trans ((mem_disturbBox_iff p η).mp hη).1
    rw [abs_of_nonneg hη_nn]; exact ((mem_disturbBox_iff p η).mp hη).2
  have hq0 : 0 ≤ u.1 := ((mem_controlBox_iff p u).mp hu).1.1
  have hqM : u.1 ≤ p.qMax := ((mem_controlBox_iff p u).mp hu).1.2
  have hI0 : 0 ≤ u.2 := ((mem_controlBox_iff p u).mp hu).2.1
  have hIM : u.2 ≤ p.IMax := ((mem_controlBox_iff p u).mp hu).2.2
  have hf0 : |wteClampedField p hR z η u 0| ≤ p.etaMax + (p.beta + p.qMax * R) * R := by
    have htri : |η - (p.beta + u.1 * c 1) * c 0| ≤ |η| + (p.beta + u.1 * |c 1|) * |c 0| := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((abs_add_le _ _).trans (by rw [abs_of_nonneg hβ, abs_mul, abs_of_nonneg hq0]))
        (abs_nonneg _)
    exact htri.trans (add_le_add hη_abs
      (mul_le_mul (add_le_add le_rfl (mul_le_mul hqM hc1 (abs_nonneg _) hqM_nn)) hc0
        (abs_nonneg _) (by positivity)))
  have hf1 : |wteClampedField p hR z η u 1| ≤ p.IMax + p.gamma * R := by
    have htri : |u.2 - p.gamma * c 1| ≤ u.2 + p.gamma * |c 1| := by
      simpa only [abs_of_nonneg hI0, abs_mul, abs_of_nonneg hγ] using abs_sub u.2 (p.gamma * c 1)
    exact htri.trans (add_le_add hIM (mul_le_mul_of_nonneg_left hc1 hγ))
  have hf2 : |wteClampedField p hR z η u 2| ≤
      p.mu * p.qMax * R * R + p.alpha * R + p.alphaK * R := by
    have htri : |p.mu * u.1 * c 1 * c 0 - p.alpha * c 2 - p.alphaK * c 1| ≤
        p.mu * u.1 * |c 1| * |c 0| + p.alpha * |c 2| + p.alphaK * |c 1| := by
      calc _ ≤ |p.mu * u.1 * c 1 * c 0 - p.alpha * c 2| + |p.alphaK * c 1| := abs_sub _ _
        _ ≤ (|p.mu * u.1 * c 1 * c 0| + |p.alpha * c 2|) + |p.alphaK * c 1| :=
            add_le_add (abs_sub _ _) le_rfl
        _ = _ := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ, abs_of_nonneg hq0,
              abs_mul, abs_of_nonneg hα, abs_mul, abs_of_nonneg hαK]
    exact htri.trans (add_le_add (add_le_add
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqM hμ) hc1 (abs_nonneg _)
        (mul_nonneg hμ hqM_nn)) hc0 (abs_nonneg _) (mul_nonneg (mul_nonneg hμ hqM_nn) hR))
      (mul_le_mul_of_nonneg_left hc2 hα)) (mul_le_mul_of_nonneg_left hc1 hαK))
  rw [wteClampedBound_def, max_eq_left hR]
  calc ‖wteClampedField p hR z η u‖
      ≤ |wteClampedField p hR z η u 0| + |wteClampedField p hR z η u 1| +
          |wteClampedField p hR z η u 2| := norm_state3_le_sum_abs _
    _ ≤ (p.etaMax + (p.beta + p.qMax * R) * R) + (p.IMax + p.gamma * R) +
          (p.mu * p.qMax * R * R + p.alpha * R + p.alphaK * R) :=
        add_le_add (add_le_add hf0 hf1) hf2
    _ = p.etaMax + p.IMax + (p.beta + p.gamma + p.alpha + p.alphaK) * R +
          (1 + p.mu) * p.qMax * R ^ 2 := by ring

/-! ### 5. Feasible Domain, Target Region, and Signed Distances -/

/-- Compact operational constraint box `𝒟 = [0, xMax] × [0, KMax] × [0, EMax]`. -/
def feasibleDomain (p : WteParams) : Set State3 :=
  {z | z 0 ∈ Set.Icc 0 p.xMax ∧ z 1 ∈ Set.Icc 0 p.KMax ∧ z 2 ∈ Set.Icc 0 p.EMax}

/-- Definitional formula for `feasibleDomain`. -/
theorem feasibleDomain_def (p : WteParams) :
    feasibleDomain p =
      {z : State3 | z 0 ∈ Set.Icc 0 p.xMax ∧ z 1 ∈ Set.Icc 0 p.KMax ∧ z 2 ∈ Set.Icc 0 p.EMax} :=
  rfl

@[simp, grind =]
theorem mem_feasibleDomain_iff (p : WteParams) (z : State3) :
    z ∈ feasibleDomain p ↔
      (0 ≤ z 0 ∧ z 0 ≤ p.xMax) ∧ (0 ≤ z 1 ∧ z 1 ≤ p.KMax) ∧ (0 ≤ z 2 ∧ z 2 ≤ p.EMax) :=
  Iff.rfl

/-- Sustainable target region `ℳ_Q = {z ∈ 𝒟 : x ≤ Q, K ≤ Keff, E ≥ Emin}`. -/
def targetRegion (p : WteParams) : Set State3 :=
  {z ∈ feasibleDomain p | z 0 ≤ p.Q ∧ z 1 ≤ p.Keff ∧ p.Emin ≤ z 2}

/-- Definitional formula for `targetRegion`. -/
theorem targetRegion_def (p : WteParams) :
    targetRegion p = {z ∈ feasibleDomain p | z 0 ≤ p.Q ∧ z 1 ≤ p.Keff ∧ p.Emin ≤ z 2} := rfl

@[simp, grind =]
theorem mem_targetRegion_iff (p : WteParams) (z : State3) :
    z ∈ targetRegion p ↔ z ∈ feasibleDomain p ∧ z 0 ≤ p.Q ∧ z 1 ≤ p.Keff ∧ p.Emin ≤ z 2 :=
  Iff.rfl

/-- Inclusion of the target region `ℳ_Q` in the feasible domain `𝒟`. -/
theorem targetRegion_subset_feasibleDomain (p : WteParams) :
    targetRegion p ⊆ feasibleDomain p := fun _ hz ↦ hz.1

/-- Inclusion of the feasible domain `𝒟` in `nonnegOrthant3`. -/
theorem feasibleDomain_subset_nonnegOrthant3 (p : WteParams) :
    feasibleDomain p ⊆ nonnegOrthant3 := fun _ hz ↦ ⟨hz.1.1, hz.2.1.1, hz.2.2.1⟩

/-- `feasibleDomain p` is closed in `State3`. -/
theorem isClosed_feasibleDomain (p : WteParams) : IsClosed (feasibleDomain p) := by
  have h0 : IsClosed {z : State3 | z 0 ∈ Set.Icc 0 p.xMax} :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)
  have h1 : IsClosed {z : State3 | z 1 ∈ Set.Icc 0 p.KMax} :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)
  have h2 : IsClosed {z : State3 | z 2 ∈ Set.Icc 0 p.EMax} :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
  simpa only [feasibleDomain, Set.ofPred_and] using h0.inter (h1.inter h2)

/-- `feasibleDomain p` is compact in `State3`. -/
theorem isCompact_feasibleDomain (p : WteParams) : IsCompact (feasibleDomain p) := by
  set R := p.xMax + p.KMax + p.EMax
  have hsub : feasibleDomain p ⊆ Metric.closedBall (0 : State3) R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have ha0 : |z 0| ≤ p.xMax := by rw [abs_of_nonneg hz.1.1]; exact hz.1.2
    have ha1 : |z 1| ≤ p.KMax := by rw [abs_of_nonneg hz.2.1.1]; exact hz.2.1.2
    have ha2 : |z 2| ≤ p.EMax := by rw [abs_of_nonneg hz.2.2.1]; exact hz.2.2.2
    exact (norm_state3_le_sum_abs z).trans (add_le_add (add_le_add ha0 ha1) ha2)
  exact (isCompact_closedBall (0 : State3) R).of_isClosed_subset (isClosed_feasibleDomain p) hsub

/-- `feasibleDomain p` is convex in `State3`. -/
theorem convex_feasibleDomain (p : WteParams) : Convex ℝ (feasibleDomain p) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_feasibleDomain_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨⟨by nlinarith [hx.1.1, hy.1.1], ?_⟩, ⟨by nlinarith [hx.2.1.1, hy.2.1.1], ?_⟩,
      ⟨by nlinarith [hx.2.2.1, hy.2.2.1], ?_⟩⟩ <;>
    linarith [mul_le_mul_of_nonneg_left hx.1.2 ha, mul_le_mul_of_nonneg_left hy.1.2 hb,
      mul_le_mul_of_nonneg_left hx.2.1.2 ha, mul_le_mul_of_nonneg_left hy.2.1.2 hb,
      mul_le_mul_of_nonneg_left hx.2.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2.2 hb,
      show (a + b) * p.xMax = p.xMax by rw [hab, one_mul],
      show (a + b) * p.KMax = p.KMax by rw [hab, one_mul],
      show (a + b) * p.EMax = p.EMax by rw [hab, one_mul]]

/-- `feasibleDomain p` is nonempty (`0 ∈ feasibleDomain p`). -/
theorem nonempty_feasibleDomain (p : WteParams) : (feasibleDomain p).Nonempty :=
  ⟨0, by simp [p.xMax_pos.le, p.KMax_pos.le, p.EMax_pos.le]⟩

/-- The complement of `feasibleDomain p` is nonempty. -/
theorem nonempty_compl_feasibleDomain (p : WteParams) : (feasibleDomain p)ᶜ.Nonempty :=
  ⟨mkState3 (-1) 0 0, fun h ↦ by
    have h0 : (0 : ℝ) ≤ mkState3 (-1) 0 0 0 := ((mem_feasibleDomain_iff p _).mp h).1.1
    rw [mkState3_zero] at h0; linarith⟩

/-- `targetRegion p` is closed in `State3`. -/
theorem isClosed_targetRegion (p : WteParams) : IsClosed (targetRegion p) := by
  have hx : IsClosed {z : State3 | z 0 ≤ p.Q} :=
    isClosed_Iic.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)
  have hK : IsClosed {z : State3 | z 1 ≤ p.Keff} :=
    isClosed_Iic.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)
  have hE : IsClosed {z : State3 | p.Emin ≤ z 2} :=
    isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
  have heq : targetRegion p =
      feasibleDomain p ∩ ({z : State3 | z 0 ≤ p.Q} ∩
        ({z : State3 | z 1 ≤ p.Keff} ∩ {z : State3 | p.Emin ≤ z 2})) := by
    ext z; simp [targetRegion, and_assoc]
  rw [heq]
  exact (isClosed_feasibleDomain p).inter (hx.inter (hK.inter hE))

/-- `targetRegion p` is compact in `State3`. -/
theorem isCompact_targetRegion (p : WteParams) : IsCompact (targetRegion p) :=
  (isCompact_feasibleDomain p).of_isClosed_subset (isClosed_targetRegion p)
    (targetRegion_subset_feasibleDomain p)

/-- `targetRegion p` is convex in `State3`. -/
theorem convex_targetRegion (p : WteParams) : Convex ℝ (targetRegion p) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(convex_feasibleDomain p) hx.1 hy.1 ha hb hab, ?_, ?_, ?_⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · linarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb,
      show (a + b) * p.Q = p.Q by rw [hab, one_mul]]
  · linarith [mul_le_mul_of_nonneg_left hx.2.2.1 ha, mul_le_mul_of_nonneg_left hy.2.2.1 hb,
      show (a + b) * p.Keff = p.Keff by rw [hab, one_mul]]
  · linarith [mul_le_mul_of_nonneg_left hx.2.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2.2 hb,
      show (a + b) * p.Emin = p.Emin by rw [hab, one_mul]]

/-- `targetRegion p` is nonempty (witnessed by `(0, 0, Emin)`). -/
theorem nonempty_targetRegion (p : WteParams) : (targetRegion p).Nonempty :=
  ⟨mkState3 0 0 p.Emin, by
    simp [p.xMax_pos.le, p.KMax_pos.le, p.Emin_nonneg, p.Emin_le_EMax, p.Q_pos.le, p.Keff_nonneg]⟩

/-- The complement of `targetRegion p` is nonempty. -/
theorem nonempty_compl_targetRegion (p : WteParams) : (targetRegion p)ᶜ.Nonempty :=
  (nonempty_compl_feasibleDomain p).mono
    (compl_subset_compl.mpr (targetRegion_subset_feasibleDomain p))

/-- Piecewise representation of `Metric.orientedDist S z` for any set `S : Set State3` with
`S.Nonempty` and `Sᶜ.Nonempty`, connecting `Metric.orientedDist` to the piecewise signed
distance formulas of Section 3.3. -/
theorem orientedDist_eq_piecewise {S : Set State3} [DecidablePred (· ∈ S)]
    (hs : S.Nonempty) (hsc : Sᶜ.Nonempty) (z : State3) :
    Metric.orientedDist S z =
      if z ∈ S then -Metric.infDist z Sᶜ else Metric.infDist z (frontier S) := by
  split_ifs with hz
  · rw [Metric.orientedDist_apply, Metric.infDist_zero_of_mem hz, zero_sub]
  · have hscc : (Sᶜ)ᶜ.Nonempty := by simpa only [compl_compl] using hs
    have hfr := Metric.inwardSignedDist_eq_infDist_frontier_of_mem_closure hsc hscc
      (subset_closure hz)
    rw [Metric.inwardSignedDist_compl, Metric.inwardSignedDist_eq_neg_orientedDist, neg_neg,
      frontier_compl] at hfr
    exact hfr

/-- Signed distance function `g_D` to the feasible domain `feasibleDomain p`. -/
noncomputable def gD (p : WteParams) (z : State3) : ℝ :=
  Metric.orientedDist (feasibleDomain p) z

/-- Signed distance function `g_Q` to the target region `targetRegion p`. -/
noncomputable def gQ (p : WteParams) (z : State3) : ℝ :=
  Metric.orientedDist (targetRegion p) z

/-- Definitional formula for `gD`. -/
theorem gD_def (p : WteParams) (z : State3) :
    gD p z = Metric.orientedDist (feasibleDomain p) z := rfl

/-- Definitional formula for `gQ`. -/
theorem gQ_def (p : WteParams) (z : State3) :
    gQ p z = Metric.orientedDist (targetRegion p) z := rfl

/-- Piecewise distance characterization of `gD`. -/
theorem gD_eq_piecewise (p : WteParams) (z : State3) [DecidablePred (· ∈ feasibleDomain p)] :
    gD p z = if z ∈ feasibleDomain p then -Metric.infDist z (feasibleDomain p)ᶜ
      else Metric.infDist z (frontier (feasibleDomain p)) :=
  orientedDist_eq_piecewise (nonempty_feasibleDomain p) (nonempty_compl_feasibleDomain p) z

/-- Piecewise distance characterization of `gQ`. -/
theorem gQ_eq_piecewise (p : WteParams) (z : State3) [DecidablePred (· ∈ targetRegion p)] :
    gQ p z = if z ∈ targetRegion p then -Metric.infDist z (targetRegion p)ᶜ
      else Metric.infDist z (frontier (targetRegion p)) :=
  orientedDist_eq_piecewise (nonempty_targetRegion p) (nonempty_compl_targetRegion p) z

@[simp, grind =]
theorem gD_nonpos_iff (p : WteParams) (z : State3) :
    gD p z ≤ 0 ↔ z ∈ feasibleDomain p := by
  rw [gD_def, Metric.orientedDist_nonpos_iff_mem_closure (nonempty_feasibleDomain p),
    (isClosed_feasibleDomain p).closure_eq]

@[simp, grind =]
theorem gQ_nonpos_iff (p : WteParams) (z : State3) :
    gQ p z ≤ 0 ↔ z ∈ targetRegion p := by
  rw [gQ_def, Metric.orientedDist_nonpos_iff_mem_closure (nonempty_targetRegion p),
    (isClosed_targetRegion p).closure_eq]

/-- `gD p` is `1`-Lipschitz on `State3`. -/
theorem lipschitzWith_one_gD (p : WteParams) : LipschitzWith 1 (gD p) :=
  Metric.lipschitzWith_one_orientedDist (feasibleDomain p)

/-- `gQ p` is `1`-Lipschitz on `State3`. -/
theorem lipschitzWith_one_gQ (p : WteParams) : LipschitzWith 1 (gQ p) :=
  Metric.lipschitzWith_one_orientedDist (targetRegion p)

/-- Since `targetRegion p ⊆ feasibleDomain p`, `gD p z ≤ gQ p z` for all `z`. -/
theorem gD_le_gQ (p : WteParams) (z : State3) : gD p z ≤ gQ p z := by
  have h1 : Metric.infDist z (feasibleDomain p) ≤ Metric.infDist z (targetRegion p) :=
    Metric.infDist_le_infDist_of_subset (targetRegion_subset_feasibleDomain p)
      (nonempty_targetRegion p)
  have h2 : Metric.infDist z (targetRegion p)ᶜ ≤ Metric.infDist z (feasibleDomain p)ᶜ :=
    Metric.infDist_le_infDist_of_subset
      (compl_subset_compl.mpr (targetRegion_subset_feasibleDomain p))
      (nonempty_compl_feasibleDomain p)
  simp only [gD_def, gQ_def, Metric.orientedDist_apply]; linarith

/-- Symmetric scalar clamping of `r : ℝ` onto `[-M, M]` for `M ≥ 0`. -/
noncomputable def clampReal {M : ℝ} (hM : 0 ≤ M) (r : ℝ) : ℝ :=
  (Set.projIcc (-M) M (by linarith) r : ℝ)

/-- Definitional formula for `clampReal`. -/
theorem clampReal_def {M : ℝ} (hM : 0 ≤ M) (r : ℝ) :
    clampReal hM r = max (-M) (min M r) := rfl

/-- `clampReal hM r` lies in `[-M, M]`. -/
theorem clampReal_mem_Icc {M : ℝ} (hM : 0 ≤ M) (r : ℝ) :
    clampReal hM r ∈ Set.Icc (-M) M :=
  (Set.projIcc (-M) M (by linarith) r).2

/-- `|clampReal hM r| ≤ M`. -/
theorem abs_clampReal_le {M : ℝ} (hM : 0 ≤ M) (r : ℝ) : |clampReal hM r| ≤ M :=
  abs_le.mpr (clampReal_mem_Icc hM r)

/-- `clampReal hM r = r` whenever `|r| ≤ M`. -/
theorem clampReal_eq_self_of_abs_le {M : ℝ} (hM : 0 ≤ M) {r : ℝ} (hr : |r| ≤ M) :
    clampReal hM r = r := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hr
  rw [clampReal_def, min_eq_right hhi, max_eq_right hlo]

/-- `clampReal hM` is monotone on `ℝ`. -/
theorem monotone_clampReal {M : ℝ} (hM : 0 ≤ M) : Monotone (clampReal hM) := fun _ _ hxy ↦
  max_le_max_left (-M) (min_le_min_left M hxy)

/-- `clampReal hM` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_clampReal {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith 1 (clampReal hM) := by
  refine LipschitzWith.of_dist_le_mul fun r s ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  exact Set.abs_projIcc_sub_projIcc (by linarith : -M ≤ M) (c := r) (d := s)

/-- Clamped signed distance to `feasibleDomain p`, bounded in `[-M, M]`. -/
noncomputable def gDClamped (p : WteParams) {M : ℝ} (hM : 0 ≤ M) (z : State3) : ℝ :=
  clampReal hM (gD p z)

/-- Clamped signed distance to `targetRegion p`, bounded in `[-M, M]`. -/
noncomputable def gQClamped (p : WteParams) {M : ℝ} (hM : 0 ≤ M) (z : State3) : ℝ :=
  clampReal hM (gQ p z)

/-- Definitional formula for `gDClamped`. -/
theorem gDClamped_def (p : WteParams) {M : ℝ} (hM : 0 ≤ M) (z : State3) :
    gDClamped p hM z = clampReal hM (gD p z) := rfl

/-- Definitional formula for `gQClamped`. -/
theorem gQClamped_def (p : WteParams) {M : ℝ} (hM : 0 ≤ M) (z : State3) :
    gQClamped p hM z = clampReal hM (gQ p z) := rfl

/-- `gDClamped p hM` is `1`-Lipschitz on `State3`. -/
theorem lipschitzWith_one_gDClamped (p : WteParams) {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith 1 (gDClamped p hM) := by
  change LipschitzWith (1 : ℝ≥0) (clampReal hM ∘ gD p)
  simpa only [mul_one] using (lipschitzWith_one_clampReal hM).comp (lipschitzWith_one_gD p)

/-- `gQClamped p hM` is `1`-Lipschitz on `State3`. -/
theorem lipschitzWith_one_gQClamped (p : WteParams) {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith 1 (gQClamped p hM) := by
  change LipschitzWith (1 : ℝ≥0) (clampReal hM ∘ gQ p)
  simpa only [mul_one] using (lipschitzWith_one_clampReal hM).comp (lipschitzWith_one_gQ p)

/-- `|gDClamped p hM z| ≤ M`. -/
theorem abs_gDClamped_le (p : WteParams) {M : ℝ} (hM : 0 ≤ M) (z : State3) :
    |gDClamped p hM z| ≤ M :=
  abs_clampReal_le hM (gD p z)

/-- `|gQClamped p hM z| ≤ M`. -/
theorem abs_gQClamped_le (p : WteParams) {M : ℝ} (hM : 0 ≤ M) (z : State3) :
    |gQClamped p hM z| ≤ M :=
  abs_clampReal_le hM (gQ p z)

/-- Ordering `gDClamped p hM z ≤ gQClamped p hM z`. -/
theorem gDClamped_le_gQClamped (p : WteParams) {M : ℝ} (hM : 0 ≤ M) (z : State3) :
    gDClamped p hM z ≤ gQClamped p hM z :=
  monotone_clampReal hM (gD_le_gQ p z)

/-- `gDClamped p hM z = gD p z` whenever `|gD p z| ≤ M`. -/
theorem gDClamped_eq_gD_of_abs_le (p : WteParams) {M : ℝ} (hM : 0 ≤ M) {z : State3}
    (hz : |gD p z| ≤ M) : gDClamped p hM z = gD p z :=
  clampReal_eq_self_of_abs_le hM hz

/-- `gQClamped p hM z = gQ p z` whenever `|gQ p z| ≤ M`. -/
theorem gQClamped_eq_gQ_of_abs_le (p : WteParams) {M : ℝ} (hM : 0 ≤ M) {z : State3}
    (hz : |gQ p z| ≤ M) : gQClamped p hM z = gQ p z :=
  clampReal_eq_self_of_abs_le hM hz

/-- For `M > 0`, `gDClamped p hM.le z ≤ 0 ↔ z ∈ feasibleDomain p`. -/
theorem gDClamped_nonpos_iff (p : WteParams) {M : ℝ} (hM : 0 < M) (z : State3) :
    gDClamped p hM.le z ≤ 0 ↔ z ∈ feasibleDomain p := by
  rw [gDClamped_def, clampReal_def, max_le_iff, min_le_iff, ← gD_nonpos_iff p z]
  constructor
  · rintro ⟨_, hle | hle⟩ <;> [linarith; exact hle]
  · intro h; exact ⟨by linarith, Or.inr h⟩

/-- For `M > 0`, `gQClamped p hM.le z ≤ 0 ↔ z ∈ targetRegion p`. -/
theorem gQClamped_nonpos_iff (p : WteParams) {M : ℝ} (hM : 0 < M) (z : State3) :
    gQClamped p hM.le z ≤ 0 ↔ z ∈ targetRegion p := by
  rw [gQClamped_def, clampReal_def, max_le_iff, min_le_iff, ← gQ_nonpos_iff p z]
  constructor
  · rintro ⟨_, hle | hle⟩ <;> [linarith; exact hle]
  · intro h; exact ⟨by linarith, Or.inr h⟩

/-! ### 6. Hamiltonian, Isaacs Condition, Explicit Formula, and Bang-Bang Controls -/

/-- Lower Hamilton–Jacobi–Isaacs Hamiltonian `H(z, cov) = inf_u sup_η ⟨cov, f(z, η, u)⟩`. -/
noncomputable def wteHamiltonian (p : WteParams) (z cov : State3) : ℝ :=
  sInf ((fun u ↦ sSup ((fun η ↦ ⟪cov, wteField p z η u⟫_ℝ) '' disturbBox p)) '' controlBox p)

/-- Upper Hamilton–Jacobi–Isaacs Hamiltonian `H⁺(z, cov) = sup_η inf_u ⟨cov, f(z, η, u)⟩`. -/
noncomputable def wteUpperHamiltonian (p : WteParams) (z cov : State3) : ℝ :=
  sSup ((fun η ↦ sInf ((fun u ↦ ⟪cov, wteField p z η u⟫_ℝ) '' controlBox p)) '' disturbBox p)

/-- Clamped Hamiltonian `inf_u sup_η ⟨cov, wteClampedField p hR z η u⟩`. -/
noncomputable def wteClampedHamiltonian (p : WteParams) {R : ℝ} (hR : 0 ≤ R)
    (z cov : State3) : ℝ :=
  sInf ((fun u ↦ sSup ((fun η ↦ ⟪cov, wteClampedField p hR z η u⟫_ℝ) '' disturbBox p)) ''
    controlBox p)

/-- Definitional formula for `wteHamiltonian`. -/
theorem wteHamiltonian_def (p : WteParams) (z cov : State3) :
    wteHamiltonian p z cov =
      sInf ((fun u ↦ sSup ((fun η ↦ ⟪cov, wteField p z η u⟫_ℝ) '' disturbBox p)) ''
        controlBox p) := rfl

/-- Definitional formula for `wteUpperHamiltonian`. -/
theorem wteUpperHamiltonian_def (p : WteParams) (z cov : State3) :
    wteUpperHamiltonian p z cov =
      sSup ((fun η ↦ sInf ((fun u ↦ ⟪cov, wteField p z η u⟫_ℝ) '' controlBox p)) ''
        disturbBox p) := rfl

/-- Definitional formula for `wteClampedHamiltonian`. -/
theorem wteClampedHamiltonian_def (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (z cov : State3) :
    wteClampedHamiltonian p hR z cov =
      sInf ((fun u ↦ sSup ((fun η ↦ ⟪cov, wteClampedField p hR z η u⟫_ℝ) '' disturbBox p)) ''
        controlBox p) := rfl

/-- `wteClampedHamiltonian p hR z cov` equals `wteHamiltonian p (clampBox3 hR z) cov`. -/
theorem wteClampedHamiltonian_eq_wteHamiltonian_clampBox3 (p : WteParams) {R : ℝ} (hR : 0 ≤ R)
    (z cov : State3) :
    wteClampedHamiltonian p hR z cov = wteHamiltonian p (clampBox3 hR z) cov := rfl

private lemma inner_wteField_eq_affine (p : WteParams) (z cov : State3) (η : ℝ) (u : ℝ × ℝ) :
    ⟪cov, wteField p z η u⟫_ℝ =
      -(p.beta * z 0 * cov 0) - p.gamma * z 1 * cov 1 -
        (p.alpha * z 2 + p.alphaK * z 1) * cov 2 +
        cov 0 * η + cov 1 * u.2 + (p.mu * cov 2 - cov 0) * z 1 * z 0 * u.1 := by
  rw [inner_state3]; simp only [wteField_zero, wteField_one, wteField_two]; ring

private lemma affine_disturb_le (p : WteParams) (a b η : ℝ) (hη : η ∈ disturbBox p) :
    a + b * η ≤ a + max (p.etaMin * b) (p.etaMax * b) := by
  rw [mem_disturbBox_iff] at hη
  rcases le_total 0 b with hb | hb
  · have h1 : b * η ≤ b * p.etaMax := mul_le_mul_of_nonneg_left hη.2 hb
    linarith [le_max_right (p.etaMin * b) (p.etaMax * b), show b * p.etaMax = p.etaMax * b by ring]
  · have h1 : b * η ≤ b * p.etaMin := mul_le_mul_of_nonpos_left hη.1 hb
    linarith [le_max_left (p.etaMin * b) (p.etaMax * b), show b * p.etaMin = p.etaMin * b by ring]

private lemma sSup_affine_disturbBox (p : WteParams) (a b : ℝ) :
    sSup ((fun η ↦ a + b * η) '' disturbBox p) = a + max (p.etaMin * b) (p.etaMax * b) := by
  have hbdd : BddAbove ((fun η ↦ a + b * η) '' disturbBox p) :=
    ⟨a + max (p.etaMin * b) (p.etaMax * b), fun _ ⟨η, hη, heq⟩ ↦
      heq ▸ affine_disturb_le p a b η hη⟩
  refine le_antisymm (csSup_le ((nonempty_disturbBox p).image _) fun _ ⟨η, hη, heq⟩ ↦
      heq ▸ affine_disturb_le p a b η hη) ?_
  rcases le_total (p.etaMin * b) (p.etaMax * b) with hle | hle
  · rw [max_eq_right hle, mul_comm p.etaMax b]
    exact le_csSup hbdd ⟨p.etaMax, etaMax_mem_disturbBox p, rfl⟩
  · rw [max_eq_left hle, mul_comm p.etaMin b]
    exact le_csSup hbdd ⟨p.etaMin, etaMin_mem_disturbBox p, rfl⟩

private lemma bilinear_control_ge (p : WteParams) (a c₁ c₂ : ℝ) (u : ℝ × ℝ)
    (hu : u ∈ controlBox p) :
    a + min 0 (p.qMax * c₁) + min 0 (p.IMax * c₂) ≤ a + c₁ * u.1 + c₂ * u.2 := by
  rw [mem_controlBox_iff] at hu
  have h1 : min 0 (p.qMax * c₁) ≤ c₁ * u.1 := by
    rcases le_total 0 c₁ with h | h
    · exact (min_le_left _ _).trans (mul_nonneg h hu.1.1)
    · exact (min_le_right _ _).trans
        (by rw [mul_comm p.qMax c₁]; exact mul_le_mul_of_nonpos_left hu.1.2 h)
  have h2 : min 0 (p.IMax * c₂) ≤ c₂ * u.2 := by
    rcases le_total 0 c₂ with h | h
    · exact (min_le_left _ _).trans (mul_nonneg h hu.2.1)
    · exact (min_le_right _ _).trans
        (by rw [mul_comm p.IMax c₂]; exact mul_le_mul_of_nonpos_left hu.2.2 h)
  linarith

private lemma sInf_bilinear_controlBox (p : WteParams) (a c₁ c₂ : ℝ) :
    sInf ((fun u : ℝ × ℝ ↦ a + c₁ * u.1 + c₂ * u.2) '' controlBox p) =
      a + min 0 (p.qMax * c₁) + min 0 (p.IMax * c₂) := by
  have hbdd : BddBelow ((fun u : ℝ × ℝ ↦ a + c₁ * u.1 + c₂ * u.2) '' controlBox p) :=
    ⟨a + min 0 (p.qMax * c₁) + min 0 (p.IMax * c₂), fun _ ⟨u, hu, heq⟩ ↦
      heq ▸ bilinear_control_ge p a c₁ c₂ u hu⟩
  refine le_antisymm ?_ (le_csInf ((nonempty_controlBox p).image _) fun _ ⟨u, hu, heq⟩ ↦
      heq ▸ bilinear_control_ge p a c₁ c₂ u hu)
  let q₀ : ℝ := if 0 ≤ c₁ then 0 else p.qMax
  let I₀ : ℝ := if 0 ≤ c₂ then 0 else p.IMax
  have hu₀ : (q₀, I₀) ∈ controlBox p := by
    refine ⟨?_, ?_⟩
    · by_cases hc₁ : 0 ≤ c₁ <;> simp [q₀, hc₁, p.qMax_nonneg]
    · by_cases hc₂ : 0 ≤ c₂ <;> simp [I₀, hc₂, p.IMax_nonneg]
  have hq_val : c₁ * q₀ = min 0 (p.qMax * c₁) := by
    by_cases hc₁ : 0 ≤ c₁
    · simp [q₀, hc₁, min_eq_left (mul_nonneg p.qMax_nonneg hc₁)]
    · push Not at hc₁
      simp only [q₀, hc₁.not_ge, ↓reduceIte, mul_comm c₁ p.qMax]
      exact (min_eq_right (mul_nonpos_of_nonneg_of_nonpos p.qMax_nonneg hc₁.le)).symm
  have hI_val : c₂ * I₀ = min 0 (p.IMax * c₂) := by
    by_cases hc₂ : 0 ≤ c₂
    · simp [I₀, hc₂, min_eq_left (mul_nonneg p.IMax_nonneg hc₂)]
    · push Not at hc₂
      simp only [I₀, hc₂.not_ge, ↓reduceIte, mul_comm c₂ p.IMax]
      exact (min_eq_right (mul_nonpos_of_nonneg_of_nonpos p.IMax_nonneg hc₂.le)).symm
  calc sInf ((fun u : ℝ × ℝ ↦ a + c₁ * u.1 + c₂ * u.2) '' controlBox p)
      ≤ a + c₁ * q₀ + c₂ * I₀ := csInf_le hbdd ⟨(q₀, I₀), hu₀, rfl⟩
    _ = a + min 0 (p.qMax * c₁) + min 0 (p.IMax * c₂) := by rw [hq_val, hI_val]

private lemma sSup_inner_wteField_eq (p : WteParams) (z cov : State3) (u : ℝ × ℝ) :
    sSup ((fun η ↦ ⟪cov, wteField p z η u⟫_ℝ) '' disturbBox p) =
      (-(p.beta * z 0 * cov 0) - p.gamma * z 1 * cov 1 -
          (p.alpha * z 2 + p.alphaK * z 1) * cov 2 +
          max (p.etaMin * cov 0) (p.etaMax * cov 0)) +
        ((p.mu * cov 2 - cov 0) * z 1 * z 0) * u.1 + cov 1 * u.2 := by
  have hfun : (fun η ↦ ⟪cov, wteField p z η u⟫_ℝ) =
      fun η ↦ (-(p.beta * z 0 * cov 0) - p.gamma * z 1 * cov 1 -
        (p.alpha * z 2 + p.alphaK * z 1) * cov 2 +
        ((p.mu * cov 2 - cov 0) * z 1 * z 0) * u.1 + cov 1 * u.2) + cov 0 * η := by
    ext η; rw [inner_wteField_eq_affine]; ring
  rw [hfun, sSup_affine_disturbBox]; ring

/-- Explicit closed-form formula for `wteHamiltonian`. -/
theorem wteHamiltonian_eq_explicit (p : WteParams) (z cov : State3) :
    wteHamiltonian p z cov =
      -(p.beta * z 0 * cov 0) - p.gamma * z 1 * cov 1 -
        (p.alpha * z 2 + p.alphaK * z 1) * cov 2 +
        max (p.etaMin * cov 0) (p.etaMax * cov 0) +
        min 0 (p.IMax * cov 1) +
        min 0 ((p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0) := by
  rw [wteHamiltonian_def]
  have himg : ((fun u ↦ sSup ((fun η ↦ ⟪cov, wteField p z η u⟫_ℝ) '' disturbBox p)) ''
      controlBox p) =
      ((fun u : ℝ × ℝ ↦
        (-(p.beta * z 0 * cov 0) - p.gamma * z 1 * cov 1 -
          (p.alpha * z 2 + p.alphaK * z 1) * cov 2 +
          max (p.etaMin * cov 0) (p.etaMax * cov 0)) +
          ((p.mu * cov 2 - cov 0) * z 1 * z 0) * u.1 + cov 1 * u.2) '' controlBox p) := by
    ext y; simp only [mem_image, sSup_inner_wteField_eq]
  rw [himg, sInf_bilinear_controlBox,
    show p.qMax * ((p.mu * cov 2 - cov 0) * z 1 * z 0) =
      (p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0 by ring]
  ring

/-- Explicit closed-form formula for `wteUpperHamiltonian`. -/
theorem wteUpperHamiltonian_eq_explicit (p : WteParams) (z cov : State3) :
    wteUpperHamiltonian p z cov =
      -(p.beta * z 0 * cov 0) - p.gamma * z 1 * cov 1 -
        (p.alpha * z 2 + p.alphaK * z 1) * cov 2 +
        max (p.etaMin * cov 0) (p.etaMax * cov 0) +
        min 0 (p.IMax * cov 1) +
        min 0 ((p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0) := by
  let A : ℝ := -(p.beta * z 0 * cov 0) - p.gamma * z 1 * cov 1 -
    (p.alpha * z 2 + p.alphaK * z 1) * cov 2
  let c₁ : ℝ := (p.mu * cov 2 - cov 0) * z 1 * z 0
  have hinner : ∀ η : ℝ,
      sInf ((fun u ↦ ⟪cov, wteField p z η u⟫_ℝ) '' controlBox p) =
        (A + min 0 (p.qMax * c₁) + min 0 (p.IMax * cov 1)) + cov 0 * η := by
    intro η
    have hfun : (fun u ↦ ⟪cov, wteField p z η u⟫_ℝ) =
        fun u ↦ (A + cov 0 * η) + c₁ * u.1 + cov 1 * u.2 := by
      ext u; rw [inner_wteField_eq_affine]; dsimp only [A, c₁]; ring
    rw [hfun, sInf_bilinear_controlBox]; ring
  rw [wteUpperHamiltonian_def]
  have himg : ((fun η ↦ sInf ((fun u ↦ ⟪cov, wteField p z η u⟫_ℝ) '' controlBox p)) ''
      disturbBox p) =
      ((fun η : ℝ ↦ (A + min 0 (p.qMax * c₁) + min 0 (p.IMax * cov 1)) + cov 0 * η) ''
        disturbBox p) := by
    ext y; simp only [mem_image, hinner]
  rw [himg, sSup_affine_disturbBox,
    show p.qMax * c₁ = (p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0 by dsimp only [c₁]; ring]
  dsimp only [A]; ring

/-- **Isaacs Condition (A2)**: lower and upper Hamiltonians coincide for all `(z, cov)`. -/
theorem wteHamiltonian_eq_wteUpperHamiltonian (p : WteParams) (z cov : State3) :
    wteHamiltonian p z cov = wteUpperHamiltonian p z cov := by
  rw [wteHamiltonian_eq_explicit, wteUpperHamiltonian_eq_explicit]

/-- **Isaacs Condition (A2)** for the clamped Hamiltonian `wteClampedHamiltonian`. -/
theorem wteClampedHamiltonian_eq_upper (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (z cov : State3) :
    wteClampedHamiltonian p hR z cov =
      sSup ((fun η ↦ sInf ((fun u ↦ ⟪cov, wteClampedField p hR z η u⟫_ℝ) '' controlBox p)) ''
        disturbBox p) :=
  wteHamiltonian_eq_wteUpperHamiltonian p (clampBox3 hR z) cov

/-- Bang-bang optimal investment rate `I*` associated with costate `cov`. -/
noncomputable def bangBangI (p : WteParams) (cov : State3) : ℝ :=
  if 0 < cov 1 then 0 else p.IMax

/-- Bang-bang optimal processing rate `q*` associated with costate `cov`. -/
noncomputable def bangBangQ (p : WteParams) (cov : State3) : ℝ :=
  if 0 < p.mu * cov 2 - cov 0 then 0 else p.qMax

/-- Definitional formula for `bangBangI`. -/
theorem bangBangI_def (p : WteParams) (cov : State3) :
    bangBangI p cov = if 0 < cov 1 then 0 else p.IMax := rfl

/-- Definitional formula for `bangBangQ`. -/
theorem bangBangQ_def (p : WteParams) (cov : State3) :
    bangBangQ p cov = if 0 < p.mu * cov 2 - cov 0 then 0 else p.qMax := rfl

/-- The bang-bang control pair `(bangBangQ p cov, bangBangI p cov)` lies in `controlBox p`. -/
theorem bangBangControl_mem_controlBox (p : WteParams) (cov : State3) :
    (bangBangQ p cov, bangBangI p cov) ∈ controlBox p := by
  refine ⟨?_, ?_⟩
  · by_cases hq : 0 < p.mu * cov 2 - cov 0 <;> simp [bangBangQ, hq, p.qMax_nonneg]
  · by_cases hI : 0 < cov 1 <;> simp [bangBangI, hI, p.IMax_nonneg]

/-- Any instantaneous control `u ∈ controlBox p` gives an upper bound on
`wteHamiltonian p z cov`. -/
theorem wteHamiltonian_le_sSup_inner (p : WteParams) (z cov : State3)
    {u : ℝ × ℝ} (hu : u ∈ controlBox p) :
    wteHamiltonian p z cov ≤
      sSup ((fun η ↦ ⟪cov, wteField p z η u⟫_ℝ) '' disturbBox p) := by
  rw [wteHamiltonian_eq_explicit, sSup_inner_wteField_eq]
  have hge := bilinear_control_ge p
    (-(p.beta * z 0 * cov 0) - p.gamma * z 1 * cov 1 -
      (p.alpha * z 2 + p.alphaK * z 1) * cov 2 +
      max (p.etaMin * cov 0) (p.etaMax * cov 0))
    ((p.mu * cov 2 - cov 0) * z 1 * z 0) (cov 1) u hu
  rw [show p.qMax * ((p.mu * cov 2 - cov 0) * z 1 * z 0) =
      (p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0 by ring] at hge
  linarith

/-- When `0 ≤ z 0 * z 1`, `(bangBangQ p cov, bangBangI p cov)` attains `wteHamiltonian p z cov`. -/
theorem wteHamiltonian_eq_sSup_bangBang (p : WteParams) {z : State3} (hz : 0 ≤ z 0 * z 1)
    (cov : State3) :
    wteHamiltonian p z cov =
      sSup ((fun η ↦ ⟪cov, wteField p z η (bangBangQ p cov, bangBangI p cov)⟫_ℝ) ''
        disturbBox p) := by
  rw [sSup_inner_wteField_eq, wteHamiltonian_eq_explicit]
  have hI : min 0 (p.IMax * cov 1) = cov 1 * bangBangI p cov := by
    by_cases hc : 0 < cov 1
    · simp [bangBangI, hc, min_eq_left (mul_nonneg p.IMax_nonneg hc.le)]
    · push Not at hc
      simp only [bangBangI, hc.not_gt, ↓reduceIte, mul_comm (cov 1) p.IMax]
      exact min_eq_right (mul_nonpos_of_nonneg_of_nonpos p.IMax_nonneg hc)
  have hq : min 0 ((p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0) =
      (p.mu * cov 2 - cov 0) * z 1 * z 0 * bangBangQ p cov := by
    have hz' : 0 ≤ z 1 * z 0 := by rwa [mul_comm]
    by_cases hc : 0 < p.mu * cov 2 - cov 0
    · simp only [bangBangQ, hc, ↓reduceIte, mul_zero]
      exact min_eq_left ((mul_nonneg (mul_nonneg hc.le p.qMax_nonneg) hz').trans_eq (by ring))
    · push Not at hc
      simp only [bangBangQ, hc.not_gt, ↓reduceIte]
      rw [show (p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0 =
          (p.mu * cov 2 - cov 0) * z 1 * z 0 * p.qMax by ring]
      exact min_eq_right (mul_nonpos_of_nonpos_of_nonneg
        (by rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hc hz') p.qMax_nonneg)
  rw [hI, hq]; ring

/-- Specialization of `wteHamiltonian_eq_sSup_bangBang` to `z ∈ nonnegOrthant3`. -/
theorem wteHamiltonian_eq_sSup_bangBang_of_mem_nonnegOrthant3 (p : WteParams) {z : State3}
    (hz : z ∈ nonnegOrthant3) (cov : State3) :
    wteHamiltonian p z cov =
      sSup ((fun η ↦ ⟪cov, wteField p z η (bangBangQ p cov, bangBangI p cov)⟫_ℝ) ''
        disturbBox p) :=
  wteHamiltonian_eq_sSup_bangBang p (mul_nonneg hz.1 hz.2.1) cov

private lemma sSup_image_sub_le {α : Type*} {s : Set α} (hs : s.Nonempty) (f g : α → ℝ)
    (c : ℝ) (hg : BddAbove (g '' s)) (h : ∀ a ∈ s, f a ≤ g a + c) :
    sSup (f '' s) ≤ sSup (g '' s) + c := by
  refine csSup_le (hs.image f) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact (h a ha).trans (add_le_add (le_csSup hg ⟨a, ha, rfl⟩) le_rfl)

private lemma abs_sSup_image_sub_le {α : Type*} {s : Set α} (hs : s.Nonempty) (f g : α → ℝ)
    (c : ℝ) (hf : BddAbove (f '' s)) (hg : BddAbove (g '' s))
    (h : ∀ a ∈ s, |f a - g a| ≤ c) :
    |sSup (f '' s) - sSup (g '' s)| ≤ c := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [sSup_image_sub_le hs f g c hg fun a ha ↦ by linarith [(abs_le.mp (h a ha)).2]]
  · linarith [sSup_image_sub_le hs g f c hf fun a ha ↦ by linarith [(abs_le.mp (h a ha)).1]]

private lemma sInf_image_sub_le {α : Type*} {s : Set α} (hs : s.Nonempty) (f g : α → ℝ)
    (c : ℝ) (hf : BddBelow (f '' s)) (h : ∀ a ∈ s, f a ≤ g a + c) :
    sInf (f '' s) ≤ sInf (g '' s) + c := by
  have hle : sInf (f '' s) - c ≤ sInf (g '' s) := by
    refine le_csInf (hs.image g) ?_
    rintro _ ⟨a, ha, rfl⟩
    linarith [csInf_le hf ⟨a, ha, rfl⟩, h a ha]
  linarith

private lemma abs_sInf_image_sub_le {α : Type*} {s : Set α} (hs : s.Nonempty) (f g : α → ℝ)
    (c : ℝ) (hf : BddBelow (f '' s)) (hg : BddBelow (g '' s))
    (h : ∀ a ∈ s, |f a - g a| ≤ c) :
    |sInf (f '' s) - sInf (g '' s)| ≤ c := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [sInf_image_sub_le hs f g c hf fun a ha ↦ by linarith [(abs_le.mp (h a ha)).2]]
  · linarith [sInf_image_sub_le hs g f c hg fun a ha ↦ by linarith [(abs_le.mp (h a ha)).1]]

private lemma bddAbove_inner_wteClampedField (p : WteParams) {R : ℝ} (hR : 0 ≤ R)
    (z cov : State3) (u : ℝ × ℝ) (hu : u ∈ controlBox p) :
    BddAbove ((fun η ↦ ⟪cov, wteClampedField p hR z η u⟫_ℝ) '' disturbBox p) := by
  refine ⟨‖cov‖ * wteClampedBound p R, ?_⟩
  rintro _ ⟨η, hη, rfl⟩
  calc ⟪cov, wteClampedField p hR z η u⟫_ℝ
      ≤ |⟪cov, wteClampedField p hR z η u⟫_ℝ| := le_abs_self _
    _ ≤ ‖cov‖ * ‖wteClampedField p hR z η u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖cov‖ * wteClampedBound p R :=
        mul_le_mul_of_nonneg_left (norm_wteClampedField_le p hR z hη hu) (norm_nonneg cov)

private lemma bddBelow_sSup_inner_wteClampedField (p : WteParams) {R : ℝ} (hR : 0 ≤ R)
    (z cov : State3) :
    BddBelow ((fun u ↦ sSup ((fun η ↦ ⟪cov, wteClampedField p hR z η u⟫_ℝ) '' disturbBox p)) ''
      controlBox p) := by
  refine ⟨-(‖cov‖ * wteClampedBound p R), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h1 : |⟪cov, wteClampedField p hR z p.etaMin u⟫_ℝ| ≤ ‖cov‖ * wteClampedBound p R :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_wteClampedField_le p hR z (etaMin_mem_disturbBox p) hu)
        (norm_nonneg cov))
  exact (abs_le.mp h1).1.trans
    (le_csSup (bddAbove_inner_wteClampedField p hR z cov u hu)
      ⟨p.etaMin, etaMin_mem_disturbBox p, rfl⟩)

/-- Lipschitz bound of `wteClampedHamiltonian p hR` in the costate variable `cov`. -/
theorem wteClampedHamiltonian_lipschitz_cov (p : WteParams) {R : ℝ} (hR : 0 ≤ R)
    (z cov₁ cov₂ : State3) :
    |wteClampedHamiltonian p hR z cov₁ - wteClampedHamiltonian p hR z cov₂| ≤
      wteClampedBound p R * ‖cov₁ - cov₂‖ := by
  rw [wteClampedHamiltonian_def, wteClampedHamiltonian_def]
  refine abs_sInf_image_sub_le (nonempty_controlBox p) _ _ _
    (bddBelow_sSup_inner_wteClampedField p hR z cov₁)
    (bddBelow_sSup_inner_wteClampedField p hR z cov₂) fun u hu ↦ ?_
  refine abs_sSup_image_sub_le (nonempty_disturbBox p) _ _ _
    (bddAbove_inner_wteClampedField p hR z cov₁ u hu)
    (bddAbove_inner_wteClampedField p hR z cov₂ u hu) fun η hη ↦ ?_
  rw [← inner_sub_left]
  calc |⟪cov₁ - cov₂, wteClampedField p hR z η u⟫_ℝ|
      ≤ ‖cov₁ - cov₂‖ * ‖wteClampedField p hR z η u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖cov₁ - cov₂‖ * wteClampedBound p R :=
        mul_le_mul_of_nonneg_left (norm_wteClampedField_le p hR z hη hu) (norm_nonneg _)
    _ = wteClampedBound p R * ‖cov₁ - cov₂‖ := mul_comm _ _

/-- State Lipschitz estimate for `wteClampedHamiltonian p hR`. -/
theorem wteClampedHamiltonian_lipschitz_state (p : WteParams) {R : ℝ} (hR : 0 ≤ R)
    (x y cov : State3) :
    |wteClampedHamiltonian p hR x cov - wteClampedHamiltonian p hR y cov| ≤
      (wteClampedLipConst p R : ℝ) * ‖x - y‖ * ‖cov‖ := by
  rw [wteClampedHamiltonian_def, wteClampedHamiltonian_def]
  refine abs_sInf_image_sub_le (nonempty_controlBox p) _ _ _
    (bddBelow_sSup_inner_wteClampedField p hR x cov)
    (bddBelow_sSup_inner_wteClampedField p hR y cov) fun u hu ↦ ?_
  refine abs_sSup_image_sub_le (nonempty_disturbBox p) _ _ _
    (bddAbove_inner_wteClampedField p hR x cov u hu)
    (bddAbove_inner_wteClampedField p hR y cov u hu) fun η hη ↦ ?_
  rw [← inner_sub_right]
  have hfield : ‖wteClampedField p hR x η u - wteClampedField p hR y η u‖ ≤
      (wteClampedLipConst p R : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using (lipschitzWith_wteClampedField p hR η hu).dist_le_mul x y
  calc |⟪cov, wteClampedField p hR x η u - wteClampedField p hR y η u⟫_ℝ|
      ≤ ‖cov‖ * ‖wteClampedField p hR x η u - wteClampedField p hR y η u‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖cov‖ * ((wteClampedLipConst p R : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hfield (norm_nonneg cov)
    _ = (wteClampedLipConst p R : ℝ) * ‖x - y‖ * ‖cov‖ := by ring

/-- Concrete non-vacuity witness on `table2Params`: `(10, 5, 50) ∈ feasibleDomain table2Params`,
`(10, 5, 50) ∈ targetRegion table2Params`, `gD ≤ gQ ≤ 0`, and explicit evaluation of
`wteHamiltonian` matching the bang-bang control at costate `(1, 1, 1)`. -/
theorem table2Params_witness :
    let z := mkState3 10 5 50
    let cov := mkState3 1 1 1
    z ∈ feasibleDomain table2Params ∧
      z ∈ targetRegion table2Params ∧
      gD table2Params z ≤ 0 ∧
      gQ table2Params z ≤ 0 ∧
      (bangBangQ table2Params cov, bangBangI table2Params cov) ∈ controlBox table2Params ∧
      wteHamiltonian table2Params z cov =
        sSup ((fun η ↦ ⟪cov, wteField table2Params z η
          (bangBangQ table2Params cov, bangBangI table2Params cov)⟫_ℝ) ''
            disturbBox table2Params) := by
  intro z cov
  have hD : z ∈ feasibleDomain table2Params := by
    simp only [z, mem_feasibleDomain_iff, mkState3_zero, mkState3_one, mkState3_two, table2Params]
    norm_num
  have hM : z ∈ targetRegion table2Params := by
    refine ⟨hD, ?_⟩
    simp only [z, mkState3_zero, mkState3_one, mkState3_two, table2Params]
    norm_num
  have hnonneg : z ∈ nonnegOrthant3 := feasibleDomain_subset_nonnegOrthant3 table2Params hD
  exact ⟨hD, hM, (gD_nonpos_iff table2Params z).mpr hD, (gQ_nonpos_iff table2Params z).mpr hM,
    bangBangControl_mem_controlBox table2Params cov,
    wteHamiltonian_eq_sSup_bangBang_of_mem_nonnegOrthant3 table2Params hnonneg cov⟩

end Papers.arxiv_2510_11396
