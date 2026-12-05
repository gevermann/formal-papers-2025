module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger,
   "Multi-fidelity Learning of Reduced Order Models for Parabolic PDE Constrained Optimization",
   arXiv:2503.21252, https://arxiv.org/abs/2503.21252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Discrete Temporal Grids and Bochner-Type Trajectory Hilbert Spaces

Discrete temporal grids and the primal and adjoint discrete Bochner-type Hilbert spaces
$Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$ and $Q^{\mathrm{ad}}_{\Delta t}(0,T;V)$, together with the
time-weighted primal and dual space-time norms $\mathcal{S}$ and $\mathcal{T}$, discrete
Cauchy–Schwarz pairing bounds, and subspace embeddings.

## Main declarations

- `Papers.arxiv_2503_21252.timeStep`, `Papers.arxiv_2503_21252.gridTime`
- `Papers.arxiv_2503_21252.BochnerPrimal`, `Papers.arxiv_2503_21252.BochnerAdjoint`
- `Papers.arxiv_2503_21252.BochnerPrimal.stepIsometryEquiv`,
  `Papers.arxiv_2503_21252.BochnerAdjoint.stepIsometryEquiv`
- `Papers.arxiv_2503_21252.timeSpaceNormSq`, `Papers.arxiv_2503_21252.timeSpaceNorm`,
  `Papers.arxiv_2503_21252.dualTimeSpaceNorm`
- `Papers.arxiv_2503_21252.abs_sum_dual_apply_le_dualTimeSpaceNorm_mul_timeSpaceNorm`,
  `Papers.arxiv_2503_21252.abs_sum_bilin_le_timeSpaceNorm`
- `Papers.arxiv_2503_21252.liftPrimal`, `Papers.arxiv_2503_21252.liftAdjoint`

## Source correspondence

- `RB_ML_1.tex` (`arXiv:2503.21252v1`), Section 2 (`sec:problem`) and Subsection 3.1
  (`sssec:a_post_err_est`, norms $\mathcal{S}$ and
  $\mathcal{T}$).
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2503_21252

/-! ### 1. Uniform Temporal Grid -/

section TemporalGrid

/-- Uniform temporal step size $\Delta t = T / K$ for $K$ subintervals of $[0, T]$. -/
def timeStep (T : ℝ) (K : ℕ) : ℝ := T / (K : ℝ)

theorem timeStep_def (T : ℝ) (K : ℕ) : timeStep T K = T / (K : ℝ) := by rfl

/-- When $T > 0$ and $K > 0$, the uniform temporal step size $\Delta t = T / K$ is positive. -/
theorem timeStep_pos {T : ℝ} {K : ℕ} (hT : 0 < T) (hK : 0 < K) : 0 < timeStep T K := by
  rw [timeStep_def]
  exact div_pos hT (Nat.cast_pos.mpr hK)

/-- Uniform temporal grid point $t^k = k \Delta t$. -/
def gridTime (T : ℝ) (K k : ℕ) : ℝ := (k : ℝ) * timeStep T K

theorem gridTime_def (T : ℝ) (K k : ℕ) : gridTime T K k = (k : ℝ) * timeStep T K := by rfl

@[simp, grind =] theorem gridTime_zero (T : ℝ) (K : ℕ) : gridTime T K 0 = 0 := by
  simp [gridTime_def]

/-- For $K \neq 0$, the $K$-th uniform grid point equals the terminal time $T$. -/
theorem gridTime_last {T : ℝ} {K : ℕ} (hK : K ≠ 0) : gridTime T K K = T := by
  rw [gridTime_def, timeStep_def, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hK)]

/-- Consecutive grid points are separated by $\Delta t$. -/
theorem gridTime_succ_sub (T : ℝ) (K k : ℕ) :
    gridTime T K (k + 1) - gridTime T K k = timeStep T K := by
  simp only [gridTime_def, Nat.cast_add, Nat.cast_one]
  ring

end TemporalGrid

/-! ### 2. Discrete Primal Bochner Space $Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$ -/

section PrimalSpace

/-- Discrete primal Bochner-type trajectory space $Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$, consisting
of grid trajectories $\{0, \dots, K\} \to V$ vanishing at the initial node $k = 0$. -/
structure BochnerPrimal (V : Type*) [Zero V] (K : ℕ) where
  /-- Underlying grid trajectory $\{0, \dots, K\} \to V$. -/
  val : Fin (K + 1) → V
  /-- Homogeneous initial condition $u(t^0) = 0$. -/
  zero_at_start : val 0 = 0

@[ext]
theorem BochnerPrimal.ext {V : Type*} [Zero V] {K : ℕ} {u v : BochnerPrimal V K}
    (h : u.val = v.val) : u = v := by
  cases u; cases v; simp only [BochnerPrimal.mk.injEq]; exact h

/-- Active step evaluation $u^k = u(t^{k+1})$ for $k \in \{0, \dots, K - 1\}$. -/
@[expose]
def BochnerPrimal.step {V : Type*} [Zero V] {K : ℕ} (u : BochnerPrimal V K) (k : Fin K) : V :=
  u.val k.succ

@[grind =] theorem BochnerPrimal.step_def {V : Type*} [Zero V] {K : ℕ}
    (u : BochnerPrimal V K) (k : Fin K) : u.step k = u.val k.succ := by rfl

@[simp, grind =] theorem BochnerPrimal.val_zero {V : Type*} [Zero V] {K : ℕ}
    (u : BochnerPrimal V K) : u.val 0 = 0 := u.zero_at_start

/-- Previous step evaluation $u^{k-1} = u(t^k)$ for $k \in \{0, \dots, K - 1\}$. -/
@[expose]
def BochnerPrimal.prevStep {V : Type*} [Zero V] {K : ℕ} (u : BochnerPrimal V K)
    (k : Fin K) : V :=
  u.val k.castSucc

@[grind =] theorem BochnerPrimal.prevStep_def {V : Type*} [Zero V] {K : ℕ}
    (u : BochnerPrimal V K) (k : Fin K) : u.prevStep k = u.val k.castSucc := by rfl

@[simp] theorem BochnerPrimal.prevStep_zero {V : Type*} [Zero V] {K : ℕ} [NeZero K]
    (u : BochnerPrimal V K) : u.prevStep 0 = 0 := by
  change u.val 0 = 0
  exact u.zero_at_start

/-- Extensionality of `BochnerPrimal` by its $K$ active steps. -/
theorem BochnerPrimal.ext_step {V : Type*} [Zero V] {K : ℕ} {u v : BochnerPrimal V K}
    (h : ∀ k : Fin K, u.step k = v.step k) : u = v := by
  ext i
  refine Fin.cases ?_ (fun k ↦ h k) i
  rw [u.zero_at_start, v.zero_at_start]

/-- Constructs a `BochnerPrimal` trajectory from its $K$ active step values `Fin K → V`, extending
by `0` at index `0`. -/
def BochnerPrimal.ofSteps {V : Type*} [Zero V] {K : ℕ} (f : Fin K → V) : BochnerPrimal V K where
  val := Fin.cases 0 f
  zero_at_start := rfl

@[simp, grind =] theorem BochnerPrimal.ofSteps_step {V : Type*} [Zero V] {K : ℕ}
    (f : Fin K → V) (k : Fin K) : (BochnerPrimal.ofSteps f).step k = f k := by
  simp [BochnerPrimal.ofSteps, BochnerPrimal.step]

theorem BochnerPrimal.ofSteps_val_zero {V : Type*} [Zero V] {K : ℕ}
    (f : Fin K → V) : (BochnerPrimal.ofSteps f).val 0 = 0 := by rfl

@[simp] theorem BochnerPrimal.ofSteps_val_succ {V : Type*} [Zero V] {K : ℕ}
    (f : Fin K → V) (k : Fin K) : (BochnerPrimal.ofSteps f).val k.succ = f k := by
  simp [BochnerPrimal.ofSteps]

@[simp] theorem BochnerPrimal.ofSteps_step_self {V : Type*} [Zero V] {K : ℕ}
    (u : BochnerPrimal V K) : BochnerPrimal.ofSteps u.step = u :=
  BochnerPrimal.ext_step fun k ↦ BochnerPrimal.ofSteps_step u.step k

/-- Embedding of `BochnerPrimal V K` into the $\ell^2$-product `PiLp 2 (fun _ : Fin K ↦ V)`. -/
@[expose]
def BochnerPrimal.toPiLp {V : Type*} [Zero V] {K : ℕ} (u : BochnerPrimal V K) :
    PiLp 2 (fun _ : Fin K ↦ V) :=
  WithLp.toLp 2 u.step

@[simp] theorem BochnerPrimal.toPiLp_apply {V : Type*} [Zero V] {K : ℕ}
    (u : BochnerPrimal V K) (k : Fin K) : u.toPiLp k = u.step k := by rfl

theorem BochnerPrimal.toPiLp_injective {V : Type*} [Zero V] {K : ℕ} :
    Function.Injective (BochnerPrimal.toPiLp (V := V) (K := K)) := by
  intro u v h
  exact BochnerPrimal.ext_step fun k ↦ congr_fun (congrArg WithLp.ofLp h) k

section PrimalNormed

variable {V : Type*} [NormedAddCommGroup V] {K : ℕ}

instance instZeroBochnerPrimal : Zero (BochnerPrimal V K) := ⟨⟨0, rfl⟩⟩
instance instAddBochnerPrimal : Add (BochnerPrimal V K) :=
  ⟨fun u v ↦ ⟨u.val + v.val, by simp⟩⟩
instance instNegBochnerPrimal : Neg (BochnerPrimal V K) :=
  ⟨fun u ↦ ⟨-u.val, by simp⟩⟩
instance instSubBochnerPrimal : Sub (BochnerPrimal V K) :=
  ⟨fun u v ↦ ⟨u.val - v.val, by simp⟩⟩
instance instSMulNatBochnerPrimal : SMul ℕ (BochnerPrimal V K) :=
  ⟨fun n u ↦ ⟨n • u.val, by simp⟩⟩
instance instSMulIntBochnerPrimal : SMul ℤ (BochnerPrimal V K) :=
  ⟨fun n u ↦ ⟨n • u.val, by simp⟩⟩

@[simp] theorem BochnerPrimal.zero_val (i : Fin (K + 1)) :
    (0 : BochnerPrimal V K).val i = 0 := by rfl
@[simp] theorem BochnerPrimal.add_val (u v : BochnerPrimal V K) (i : Fin (K + 1)) :
    (u + v).val i = u.val i + v.val i := by rfl
@[simp] theorem BochnerPrimal.sub_val (u v : BochnerPrimal V K) (i : Fin (K + 1)) :
    (u - v).val i = u.val i - v.val i := by rfl
@[simp] theorem BochnerPrimal.neg_val (u : BochnerPrimal V K) (i : Fin (K + 1)) :
    (-u).val i = -u.val i := by rfl

theorem BochnerPrimal.zero_step (k : Fin K) : (0 : BochnerPrimal V K).step k = 0 := by rfl
theorem BochnerPrimal.add_step (u v : BochnerPrimal V K) (k : Fin K) :
    (u + v).step k = u.step k + v.step k := by rfl
theorem BochnerPrimal.sub_step (u v : BochnerPrimal V K) (k : Fin K) :
    (u - v).step k = u.step k - v.step k := by rfl
theorem BochnerPrimal.neg_step (u : BochnerPrimal V K) (k : Fin K) :
    (-u).step k = -u.step k := by rfl
theorem BochnerPrimal.sub_prevStep (u v : BochnerPrimal V K) (k : Fin K) :
    (u - v).prevStep k = u.prevStep k - v.prevStep k := by rfl

instance instAddCommGroupBochnerPrimal : AddCommGroup (BochnerPrimal V K) :=
  Function.Injective.addCommGroup BochnerPrimal.val
    (fun _ _ h ↦ BochnerPrimal.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group isomorphism between `BochnerPrimal V K` and `PiLp 2 (fun _ : Fin K ↦ V)`. -/
@[expose]
def BochnerPrimal.toPiLpAddEquiv : BochnerPrimal V K ≃+ PiLp 2 (fun _ : Fin K ↦ V) where
  toFun := BochnerPrimal.toPiLp
  invFun f := BochnerPrimal.ofSteps f.ofLp
  left_inv := BochnerPrimal.ofSteps_step_self
  right_inv f := by ext k; exact BochnerPrimal.ofSteps_step f.ofLp k
  map_add' _ _ := by ext k; rfl

/-- Normed group structure on `BochnerPrimal V K` induced by the $\ell^2$ norm over
$k \in \{1, \dots, K\}$. -/
instance instNormedAddCommGroupBochnerPrimal : NormedAddCommGroup (BochnerPrimal V K) :=
  NormedAddCommGroup.induced (BochnerPrimal V K) (PiLp 2 (fun _ : Fin K ↦ V))
    BochnerPrimal.toPiLpAddEquiv.toAddMonoidHom BochnerPrimal.toPiLp_injective

theorem BochnerPrimal.norm_eq_toPiLp (u : BochnerPrimal V K) : ‖u‖ = ‖u.toPiLp‖ := by rfl

theorem BochnerPrimal.norm_sq_eq_sum (u : BochnerPrimal V K) :
    ‖u‖ ^ 2 = ∑ k : Fin K, ‖u.step k‖ ^ 2 := by
  rw [BochnerPrimal.norm_eq_toPiLp, PiLp.norm_sq_eq_of_L2]
  rfl

end PrimalNormed

section PrimalInner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K : ℕ}

instance instSMulRealBochnerPrimal : SMul ℝ (BochnerPrimal V K) :=
  ⟨fun c u ↦ ⟨c • u.val, by simp⟩⟩

@[simp] theorem BochnerPrimal.smul_val (c : ℝ) (u : BochnerPrimal V K) (i : Fin (K + 1)) :
    (c • u).val i = c • u.val i := by rfl

theorem BochnerPrimal.smul_step (c : ℝ) (u : BochnerPrimal V K) (k : Fin K) :
    (c • u).step k = c • u.step k := by rfl

instance instModuleRealBochnerPrimal : Module ℝ (BochnerPrimal V K) :=
  Function.Injective.module ℝ
    { toFun := BochnerPrimal.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ BochnerPrimal.ext h) (fun _ _ ↦ rfl)

instance instNormedSpaceBochnerPrimal : NormedSpace ℝ (BochnerPrimal V K) where
  norm_smul_le a u := by
    rw [BochnerPrimal.norm_eq_toPiLp, BochnerPrimal.norm_eq_toPiLp]
    have hsmul : (a • u).toPiLp = a • u.toPiLp := by ext k; rfl
    rw [hsmul, norm_smul]

instance instInnerBochnerPrimal : Inner ℝ (BochnerPrimal V K) :=
  ⟨fun u v ↦ ∑ k : Fin K, ⟪u.step k, v.step k⟫_ℝ⟩

theorem BochnerPrimal.inner_def (u v : BochnerPrimal V K) :
    ⟪u, v⟫_ℝ = ∑ k : Fin K, ⟪u.step k, v.step k⟫_ℝ := by rfl

/-- Hilbert inner product space instance on $Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$ with inner product
$\langle f, g \rangle = \sum_{k=1}^K \langle f(t^k), g(t^k) \rangle_V$. -/
instance instInnerProductSpaceBochnerPrimal : InnerProductSpace ℝ (BochnerPrimal V K) where
  norm_sq_eq_re_inner u := by
    rw [BochnerPrimal.norm_sq_eq_sum]
    simp only [BochnerPrimal.inner_def, RCLike.re_to_real, real_inner_self_eq_norm_sq]
  conj_inner_symm u v := by
    simp only [BochnerPrimal.inner_def, conj_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_comm (u.step k) (v.step k)
  add_left u v w := by
    simp only [BochnerPrimal.inner_def, BochnerPrimal.add_step, inner_add_left,
      Finset.sum_add_distrib]
  smul_left u v r := by
    simp only [BochnerPrimal.inner_def, BochnerPrimal.smul_step, real_inner_smul_left,
      conj_trivial, Finset.mul_sum]

/-- Linear isometric equivalence between `BochnerPrimal V K` and `PiLp 2 (fun _ : Fin K ↦ V)`. -/
def BochnerPrimal.stepIsometryEquiv :
    BochnerPrimal V K ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin K ↦ V) where
  toFun := BochnerPrimal.toPiLp
  invFun f := BochnerPrimal.ofSteps f.ofLp
  left_inv := BochnerPrimal.ofSteps_step_self
  right_inv f := by ext k; exact BochnerPrimal.ofSteps_step f.ofLp k
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  norm_map' _ := rfl

@[simp] theorem BochnerPrimal.stepIsometryEquiv_apply (u : BochnerPrimal V K) (k : Fin K) :
    u.stepIsometryEquiv k = u.step k := by rfl

theorem BochnerPrimal.stepIsometryEquiv_symm_step
    (f : PiLp 2 (fun _ : Fin K ↦ V)) (k : Fin K) :
    (BochnerPrimal.stepIsometryEquiv.symm f).step k = f k := by
  exact BochnerPrimal.ofSteps_step f.ofLp k

/-- Completeness of the discrete Bochner space $Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$ when $V$ is a
Hilbert space. -/
instance instCompleteSpaceBochnerPrimal [CompleteSpace V] :
    CompleteSpace (BochnerPrimal V K) :=
  (BochnerPrimal.stepIsometryEquiv (V := V) (K := K)).toIsometryEquiv.completeSpace

end PrimalInner

end PrimalSpace

/-! ### 3. Discrete Adjoint Bochner Space $Q^{\mathrm{ad}}_{\Delta t}(0,T;V)$ -/

section AdjointSpace

/-- Discrete adjoint Bochner-type trajectory space $Q^{\mathrm{ad}}_{\Delta t}(0,T;V)$, consisting
of grid trajectories $\{1, \dots, K+1\} \to V$ (indexed by `Fin (K + 1)`) vanishing at the terminal
node $t^{K+1}$. -/
structure BochnerAdjoint (V : Type*) [Zero V] (K : ℕ) where
  /-- Underlying grid trajectory $\{1, \dots, K+1\} \to V$. -/
  val : Fin (K + 1) → V
  /-- Homogeneous terminal condition $p(t^{K+1}) = 0$. -/
  zero_at_end : val (Fin.last K) = 0

@[ext]
theorem BochnerAdjoint.ext {V : Type*} [Zero V] {K : ℕ} {p q : BochnerAdjoint V K}
    (h : p.val = q.val) : p = q := by
  cases p; cases q; simp only [BochnerAdjoint.mk.injEq]; exact h

/-- Active adjoint step $p^k = p(t^{k+1})$ for $k \in \{0, \dots, K - 1\}$ (`k.castSucc`). -/
@[expose]
def BochnerAdjoint.step {V : Type*} [Zero V] {K : ℕ} (p : BochnerAdjoint V K)
    (k : Fin K) : V :=
  p.val k.castSucc

@[grind =] theorem BochnerAdjoint.step_def {V : Type*} [Zero V] {K : ℕ}
    (p : BochnerAdjoint V K) (k : Fin K) : p.step k = p.val k.castSucc := by rfl

@[simp, grind =] theorem BochnerAdjoint.val_last {V : Type*} [Zero V] {K : ℕ}
    (p : BochnerAdjoint V K) : p.val (Fin.last K) = 0 := p.zero_at_end

/-- Next adjoint step $p^{k+1}$ for $k \in \{0, \dots, K - 1\}$ (`k.succ`). -/
@[expose]
def BochnerAdjoint.nextStep {V : Type*} [Zero V] {K : ℕ} (p : BochnerAdjoint V K)
    (k : Fin K) : V :=
  p.val k.succ

@[grind =] theorem BochnerAdjoint.nextStep_def {V : Type*} [Zero V] {K : ℕ}
    (p : BochnerAdjoint V K) (k : Fin K) : p.nextStep k = p.val k.succ := by rfl

/-- Extensionality of `BochnerAdjoint` by its $K$ active steps. -/
theorem BochnerAdjoint.ext_step {V : Type*} [Zero V] {K : ℕ} {p q : BochnerAdjoint V K}
    (h : ∀ k : Fin K, p.step k = q.step k) : p = q := by
  ext i
  refine Fin.lastCases ?_ (fun k ↦ h k) i
  rw [p.zero_at_end, q.zero_at_end]

/-- Constructs a `BochnerAdjoint` trajectory from its $K$ active step values `Fin K → V`,
extending by `0` at `Fin.last K`. -/
def BochnerAdjoint.ofSteps {V : Type*} [Zero V] {K : ℕ} (f : Fin K → V) :
    BochnerAdjoint V K where
  val := Fin.snoc (α := fun _ : Fin (K + 1) ↦ V) f 0
  zero_at_end := Fin.snoc_last (α := fun _ : Fin (K + 1) ↦ V) 0 f

@[grind =] theorem BochnerAdjoint.ofSteps_step {V : Type*} [Zero V] {K : ℕ}
    (f : Fin K → V) (k : Fin K) : (BochnerAdjoint.ofSteps f).step k = f k := by
  simp [BochnerAdjoint.ofSteps, BochnerAdjoint.step]

@[simp] theorem BochnerAdjoint.ofSteps_step_self {V : Type*} [Zero V] {K : ℕ}
    (p : BochnerAdjoint V K) : BochnerAdjoint.ofSteps p.step = p :=
  BochnerAdjoint.ext_step fun k ↦ BochnerAdjoint.ofSteps_step p.step k

/-- Embedding of `BochnerAdjoint V K` into `PiLp 2 (fun _ : Fin K ↦ V)`. -/
@[expose]
def BochnerAdjoint.toPiLp {V : Type*} [Zero V] {K : ℕ} (p : BochnerAdjoint V K) :
    PiLp 2 (fun _ : Fin K ↦ V) :=
  WithLp.toLp 2 p.step

@[simp] theorem BochnerAdjoint.toPiLp_apply {V : Type*} [Zero V] {K : ℕ}
    (p : BochnerAdjoint V K) (k : Fin K) : p.toPiLp k = p.step k := by rfl

theorem BochnerAdjoint.toPiLp_injective {V : Type*} [Zero V] {K : ℕ} :
    Function.Injective (BochnerAdjoint.toPiLp (V := V) (K := K)) := by
  intro p q h
  exact BochnerAdjoint.ext_step fun k ↦ congr_fun (congrArg WithLp.ofLp h) k

section AdjointNormed

variable {V : Type*} [NormedAddCommGroup V] {K : ℕ}

instance instZeroBochnerAdjoint : Zero (BochnerAdjoint V K) := ⟨⟨0, rfl⟩⟩
instance instAddBochnerAdjoint : Add (BochnerAdjoint V K) :=
  ⟨fun p q ↦ ⟨p.val + q.val, by simp⟩⟩
instance instNegBochnerAdjoint : Neg (BochnerAdjoint V K) :=
  ⟨fun p ↦ ⟨-p.val, by simp⟩⟩
instance instSubBochnerAdjoint : Sub (BochnerAdjoint V K) :=
  ⟨fun p q ↦ ⟨p.val - q.val, by simp⟩⟩
instance instSMulNatBochnerAdjoint : SMul ℕ (BochnerAdjoint V K) :=
  ⟨fun n p ↦ ⟨n • p.val, by simp⟩⟩
instance instSMulIntBochnerAdjoint : SMul ℤ (BochnerAdjoint V K) :=
  ⟨fun n p ↦ ⟨n • p.val, by simp⟩⟩

@[simp] theorem BochnerAdjoint.zero_val (i : Fin (K + 1)) :
    (0 : BochnerAdjoint V K).val i = 0 := by rfl
@[simp] theorem BochnerAdjoint.add_val (p q : BochnerAdjoint V K) (i : Fin (K + 1)) :
    (p + q).val i = p.val i + q.val i := by rfl
@[simp] theorem BochnerAdjoint.sub_val (p q : BochnerAdjoint V K) (i : Fin (K + 1)) :
    (p - q).val i = p.val i - q.val i := by rfl
@[simp] theorem BochnerAdjoint.neg_val (p : BochnerAdjoint V K) (i : Fin (K + 1)) :
    (-p).val i = -p.val i := by rfl

theorem BochnerAdjoint.zero_step (k : Fin K) : (0 : BochnerAdjoint V K).step k = 0 := by rfl
theorem BochnerAdjoint.add_step (p q : BochnerAdjoint V K) (k : Fin K) :
    (p + q).step k = p.step k + q.step k := by rfl
theorem BochnerAdjoint.sub_step (p q : BochnerAdjoint V K) (k : Fin K) :
    (p - q).step k = p.step k - q.step k := by rfl
theorem BochnerAdjoint.neg_step (p : BochnerAdjoint V K) (k : Fin K) :
    (-p).step k = -p.step k := by rfl
theorem BochnerAdjoint.sub_nextStep (p q : BochnerAdjoint V K) (k : Fin K) :
    (p - q).nextStep k = p.nextStep k - q.nextStep k := by rfl

instance instAddCommGroupBochnerAdjoint : AddCommGroup (BochnerAdjoint V K) :=
  Function.Injective.addCommGroup BochnerAdjoint.val
    (fun _ _ h ↦ BochnerAdjoint.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group isomorphism between `BochnerAdjoint V K` and `PiLp 2 (fun _ : Fin K ↦ V)`. -/
@[expose]
def BochnerAdjoint.toPiLpAddEquiv : BochnerAdjoint V K ≃+ PiLp 2 (fun _ : Fin K ↦ V) where
  toFun := BochnerAdjoint.toPiLp
  invFun f := BochnerAdjoint.ofSteps f.ofLp
  left_inv := BochnerAdjoint.ofSteps_step_self
  right_inv f := by ext k; exact BochnerAdjoint.ofSteps_step f.ofLp k
  map_add' _ _ := by ext k; rfl

/-- Normed group structure on `BochnerAdjoint V K` induced by the $\ell^2$ norm over
$k \in \{1, \dots, K\}$. -/
instance instNormedAddCommGroupBochnerAdjoint : NormedAddCommGroup (BochnerAdjoint V K) :=
  NormedAddCommGroup.induced (BochnerAdjoint V K) (PiLp 2 (fun _ : Fin K ↦ V))
    BochnerAdjoint.toPiLpAddEquiv.toAddMonoidHom BochnerAdjoint.toPiLp_injective

theorem BochnerAdjoint.norm_eq_toPiLp (p : BochnerAdjoint V K) : ‖p‖ = ‖p.toPiLp‖ := by rfl

theorem BochnerAdjoint.norm_sq_eq_sum (p : BochnerAdjoint V K) :
    ‖p‖ ^ 2 = ∑ k : Fin K, ‖p.step k‖ ^ 2 := by
  rw [BochnerAdjoint.norm_eq_toPiLp, PiLp.norm_sq_eq_of_L2]
  rfl

end AdjointNormed

section AdjointInner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K : ℕ}

instance instSMulRealBochnerAdjoint : SMul ℝ (BochnerAdjoint V K) :=
  ⟨fun c p ↦ ⟨c • p.val, by simp⟩⟩

@[simp] theorem BochnerAdjoint.smul_val (c : ℝ) (p : BochnerAdjoint V K) (i : Fin (K + 1)) :
    (c • p).val i = c • p.val i := by rfl

theorem BochnerAdjoint.smul_step (c : ℝ) (p : BochnerAdjoint V K) (k : Fin K) :
    (c • p).step k = c • p.step k := by rfl

instance instModuleRealBochnerAdjoint : Module ℝ (BochnerAdjoint V K) :=
  Function.Injective.module ℝ
    { toFun := BochnerAdjoint.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ BochnerAdjoint.ext h) (fun _ _ ↦ rfl)

instance instNormedSpaceBochnerAdjoint : NormedSpace ℝ (BochnerAdjoint V K) where
  norm_smul_le a p := by
    rw [BochnerAdjoint.norm_eq_toPiLp, BochnerAdjoint.norm_eq_toPiLp]
    have hsmul : (a • p).toPiLp = a • p.toPiLp := by ext k; rfl
    rw [hsmul, norm_smul]

instance instInnerBochnerAdjoint : Inner ℝ (BochnerAdjoint V K) :=
  ⟨fun p q ↦ ∑ k : Fin K, ⟪p.step k, q.step k⟫_ℝ⟩

theorem BochnerAdjoint.inner_def (p q : BochnerAdjoint V K) :
    ⟪p, q⟫_ℝ = ∑ k : Fin K, ⟪p.step k, q.step k⟫_ℝ := by rfl

/-- Hilbert inner product space instance on $Q^{\mathrm{ad}}_{\Delta t}(0,T;V)$. -/
instance instInnerProductSpaceBochnerAdjoint : InnerProductSpace ℝ (BochnerAdjoint V K) where
  norm_sq_eq_re_inner p := by
    rw [BochnerAdjoint.norm_sq_eq_sum]
    simp only [BochnerAdjoint.inner_def, RCLike.re_to_real, real_inner_self_eq_norm_sq]
  conj_inner_symm p q := by
    simp only [BochnerAdjoint.inner_def, conj_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_comm (p.step k) (q.step k)
  add_left p q r := by
    simp only [BochnerAdjoint.inner_def, BochnerAdjoint.add_step, inner_add_left,
      Finset.sum_add_distrib]
  smul_left p q r := by
    simp only [BochnerAdjoint.inner_def, BochnerAdjoint.smul_step, real_inner_smul_left,
      conj_trivial, Finset.mul_sum]

/-- Linear isometric equivalence between `BochnerAdjoint V K` and `PiLp 2 (fun _ : Fin K ↦ V)`. -/
def BochnerAdjoint.stepIsometryEquiv :
    BochnerAdjoint V K ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin K ↦ V) where
  toFun := BochnerAdjoint.toPiLp
  invFun f := BochnerAdjoint.ofSteps f.ofLp
  left_inv := BochnerAdjoint.ofSteps_step_self
  right_inv f := by ext k; exact BochnerAdjoint.ofSteps_step f.ofLp k
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  norm_map' _ := rfl

/-- Completeness of $Q^{\mathrm{ad}}_{\Delta t}(0,T;V)$ when $V$ is a Hilbert space. -/
instance instCompleteSpaceBochnerAdjoint [CompleteSpace V] :
    CompleteSpace (BochnerAdjoint V K) :=
  (BochnerAdjoint.stepIsometryEquiv (V := V) (K := K)).toIsometryEquiv.completeSpace

end AdjointInner

end AdjointSpace

/-! ### 4. Time-Weighted Space-Time Norms $\mathcal{S}$ and $\mathcal{T}$ & Subspace Lifts -/

section TimeSpaceNorms

variable {V : Type*} [NormedAddCommGroup V]

/-- Squared time-weighted discrete $L^2(0,T;V)$ norm $\Delta t \sum_{k=1}^K \|u^k\|_V^2$. -/
def timeSpaceNormSq {K : ℕ} (Δt : ℝ) (u : Fin K → V) : ℝ :=
  Δt * ∑ k : Fin K, ‖u k‖ ^ 2

theorem timeSpaceNormSq_def {K : ℕ} (Δt : ℝ) (u : Fin K → V) :
    timeSpaceNormSq Δt u = Δt * ∑ k : Fin K, ‖u k‖ ^ 2 := by rfl

/-- Time-weighted discrete Bochner norm
$\mathcal{S}(u) = \left(\Delta t \sum_{k=1}^K \|u^k\|_V^2\right)^{1/2}$. -/
def timeSpaceNorm {K : ℕ} (Δt : ℝ) (u : Fin K → V) : ℝ :=
  Real.sqrt (timeSpaceNormSq Δt u)

theorem timeSpaceNorm_def {K : ℕ} (Δt : ℝ) (u : Fin K → V) :
    timeSpaceNorm Δt u = Real.sqrt (timeSpaceNormSq Δt u) := by rfl

theorem timeSpaceNormSq_nonneg {K : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt) (u : Fin K → V) :
    0 ≤ timeSpaceNormSq Δt u := by
  rw [timeSpaceNormSq_def]
  exact mul_nonneg hΔt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem timeSpaceNorm_nonneg {K : ℕ} (Δt : ℝ) (u : Fin K → V) :
    0 ≤ timeSpaceNorm Δt u := by
  rw [timeSpaceNorm_def]
  exact Real.sqrt_nonneg _

@[simp] theorem sq_timeSpaceNorm {K : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt) (u : Fin K → V) :
    timeSpaceNorm Δt u ^ 2 = timeSpaceNormSq Δt u := by
  rw [timeSpaceNorm_def]
  exact Real.sq_sqrt (timeSpaceNormSq_nonneg hΔt u)

@[simp] theorem timeSpaceNorm_zero {K : ℕ} (Δt : ℝ) :
    timeSpaceNorm Δt (0 : Fin K → V) = 0 := by
  simp [timeSpaceNorm_def, timeSpaceNormSq_def]

/-- Exact scaling relation $\mathcal{S}(u) = \sqrt{\Delta t} \|u\|_{Q^{\mathrm{pr}}}$ for
$u \in Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$ and $\Delta t \ge 0$. -/
theorem timeSpaceNorm_primal_eq {K : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt) (u : BochnerPrimal V K) :
    timeSpaceNorm Δt u.step = Real.sqrt Δt * ‖u‖ := by
  rw [timeSpaceNorm_def, timeSpaceNormSq_def, ← u.norm_sq_eq_sum, Real.sqrt_mul hΔt,
    Real.sqrt_sq (norm_nonneg u)]

/-- Exact scaling relation $\mathcal{S}(p) = \sqrt{\Delta t} \|p\|_{Q^{\mathrm{ad}}}$ for
$p \in Q^{\mathrm{ad}}_{\Delta t}(0,T;V)$ and $\Delta t \ge 0$. -/
theorem timeSpaceNorm_adjoint_eq {K : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt) (p : BochnerAdjoint V K) :
    timeSpaceNorm Δt p.step = Real.sqrt Δt * ‖p‖ := by
  rw [timeSpaceNorm_def, timeSpaceNormSq_def, ← p.norm_sq_eq_sum, Real.sqrt_mul hΔt,
    Real.sqrt_sq (norm_nonneg p)]

theorem timeSpaceNormSq_smul [NormedSpace ℝ V] {K : ℕ} (Δt c : ℝ) (u : Fin K → V) :
    timeSpaceNormSq Δt (c • u) = c ^ 2 * timeSpaceNormSq Δt u := by
  simp only [timeSpaceNormSq_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]
  ring

theorem timeSpaceNorm_smul [NormedSpace ℝ V] {K : ℕ} (Δt c : ℝ) (u : Fin K → V) :
    timeSpaceNorm Δt (c • u) = |c| * timeSpaceNorm Δt u := by
  rw [timeSpaceNorm_def, timeSpaceNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    timeSpaceNorm_def]

/-- Time-weighted discrete dual norm
$\mathcal{T}(f) = \left(\Delta t \sum_{k=1}^K \|f^k\|_{V'}^2\right)^{1/2}$. -/
def dualTimeSpaceNorm [NormedSpace ℝ V] {K : ℕ} (Δt : ℝ) (f : Fin K → StrongDual ℝ V) : ℝ :=
  timeSpaceNorm Δt f

theorem dualTimeSpaceNorm_def [NormedSpace ℝ V] {K : ℕ} (Δt : ℝ)
    (f : Fin K → StrongDual ℝ V) : dualTimeSpaceNorm Δt f = timeSpaceNorm Δt f := by rfl

theorem dualTimeSpaceNorm_nonneg [NormedSpace ℝ V] {K : ℕ} (Δt : ℝ)
    (f : Fin K → StrongDual ℝ V) : 0 ≤ dualTimeSpaceNorm Δt f := by
  rw [dualTimeSpaceNorm_def]
  exact timeSpaceNorm_nonneg Δt f

@[simp] theorem dualTimeSpaceNorm_zero [NormedSpace ℝ V] {K : ℕ} (Δt : ℝ) :
    dualTimeSpaceNorm Δt (0 : Fin K → StrongDual ℝ V) = 0 := by
  rw [dualTimeSpaceNorm_def, timeSpaceNorm_zero]

/-- Discrete Cauchy–Schwarz pairing bound for a dual family $f^k \in V'$ against $u^k \in V$:
$\left|\Delta t \sum_{k=1}^K f^k(u^k)\right| \le \mathcal{T}(f) \mathcal{S}(u)$. -/
theorem abs_sum_dual_apply_le_dualTimeSpaceNorm_mul_timeSpaceNorm [NormedSpace ℝ V] {K : ℕ}
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (f : Fin K → StrongDual ℝ V) (u : Fin K → V) :
    |Δt * ∑ k : Fin K, f k (u k)| ≤ dualTimeSpaceNorm Δt f * timeSpaceNorm Δt u := by
  have h1 : |Δt * ∑ k : Fin K, f k (u k)| ≤ Δt * ∑ k : Fin K, ‖f k‖ * ‖u k‖ := by
    rw [abs_mul, abs_of_nonneg hΔt]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hΔt
    exact Finset.sum_le_sum fun k _ ↦ (f k).le_opNorm (u k)
  have hcs : (∑ k : Fin K, ‖f k‖ * ‖u k‖) ^ 2 ≤
      (∑ k : Fin K, ‖f k‖ ^ 2) * (∑ k : Fin K, ‖u k‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖f k‖) (fun k ↦ ‖u k‖)
  have hsq : (Δt * ∑ k : Fin K, ‖f k‖ * ‖u k‖) ^ 2 ≤
      (dualTimeSpaceNorm Δt f * timeSpaceNorm Δt u) ^ 2 := by
    rw [dualTimeSpaceNorm_def, mul_pow, mul_pow, sq_timeSpaceNorm hΔt f, sq_timeSpaceNorm hΔt u,
      timeSpaceNormSq_def, timeSpaceNormSq_def]
    calc Δt ^ 2 * (∑ k : Fin K, ‖f k‖ * ‖u k‖) ^ 2
        ≤ Δt ^ 2 * ((∑ k : Fin K, ‖f k‖ ^ 2) * ∑ k : Fin K, ‖u k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg Δt)
      _ = (Δt * ∑ k : Fin K, ‖f k‖ ^ 2) * (Δt * ∑ k : Fin K, ‖u k‖ ^ 2) := by ring
  refine h1.trans <| (sq_le_sq₀ (mul_nonneg hΔt (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (dualTimeSpaceNorm_nonneg _ _) (timeSpaceNorm_nonneg _ _))).mp hsq

/-- Discrete Cauchy–Schwarz bound for a continuous bilinear form $d : V \times V \to \mathbb{R}$
with continuity constant $\gamma_d \ge 0$:
$\left|\Delta t \sum_{k=1}^K d(u^k, w^k)\right| \le \gamma_d \mathcal{S}(u) \mathcal{S}(w)$. -/
theorem abs_sum_bilin_le_timeSpaceNorm [NormedSpace ℝ V] {K : ℕ} {Δt γd : ℝ} (hΔt : 0 ≤ Δt)
    (hγ : 0 ≤ γd) (d : V →L[ℝ] V →L[ℝ] ℝ) (hd : ∀ x y, |d x y| ≤ γd * ‖x‖ * ‖y‖)
    (u w : Fin K → V) :
    |Δt * ∑ k : Fin K, d (u k) (w k)| ≤ γd * timeSpaceNorm Δt u * timeSpaceNorm Δt w := by
  have h1 : |Δt * ∑ k : Fin K, d (u k) (w k)| ≤ γd * (Δt * ∑ k : Fin K, ‖u k‖ * ‖w k‖) := by
    rw [abs_mul, abs_of_nonneg hΔt]
    calc Δt * |∑ k : Fin K, d (u k) (w k)|
        ≤ Δt * ∑ k : Fin K, |d (u k) (w k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hΔt
      _ ≤ Δt * ∑ k : Fin K, γd * ‖u k‖ * ‖w k‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hd (u k) (w k)) hΔt
      _ = γd * (Δt * ∑ k : Fin K, ‖u k‖ * ‖w k‖) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  have hcs : (∑ k : Fin K, ‖u k‖ * ‖w k‖) ^ 2 ≤
      (∑ k : Fin K, ‖u k‖ ^ 2) * (∑ k : Fin K, ‖w k‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖u k‖) (fun k ↦ ‖w k‖)
  have h2 : Δt * ∑ k : Fin K, ‖u k‖ * ‖w k‖ ≤ timeSpaceNorm Δt u * timeSpaceNorm Δt w := by
    refine (sq_le_sq₀ (mul_nonneg hΔt (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (mul_nonneg (timeSpaceNorm_nonneg _ _) (timeSpaceNorm_nonneg _ _))).mp ?_
    rw [mul_pow, mul_pow, sq_timeSpaceNorm hΔt u, sq_timeSpaceNorm hΔt w,
      timeSpaceNormSq_def, timeSpaceNormSq_def]
    calc Δt ^ 2 * (∑ k : Fin K, ‖u k‖ * ‖w k‖) ^ 2
        ≤ Δt ^ 2 * ((∑ k : Fin K, ‖u k‖ ^ 2) * ∑ k : Fin K, ‖w k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg Δt)
      _ = (Δt * ∑ k : Fin K, ‖u k‖ ^ 2) * (Δt * ∑ k : Fin K, ‖w k‖ ^ 2) := by ring
  exact h1.trans <| (mul_le_mul_of_nonneg_left h2 hγ).trans_eq (by ring)

end TimeSpaceNorms

section SubspaceLift

variable {V : Type*} [AddCommMonoid V] [Module ℝ V] {K : ℕ}

/-- Canonical embedding of a subspace primal trajectory `BochnerPrimal W K` into
`BochnerPrimal V K` for a submodule `W : Submodule ℝ V`. -/
def liftPrimal {W : Submodule ℝ V} (u : BochnerPrimal W K) : BochnerPrimal V K where
  val i := (u.val i).1
  zero_at_start := by simp [u.zero_at_start]

@[simp, grind =] theorem liftPrimal_val {W : Submodule ℝ V} (u : BochnerPrimal W K)
    (i : Fin (K + 1)) : (liftPrimal u).val i = (u.val i).1 := by rfl

@[grind =] theorem liftPrimal_step {W : Submodule ℝ V} (u : BochnerPrimal W K)
    (k : Fin K) : (liftPrimal u).step k = (u.step k).1 := by rfl

@[grind =] theorem liftPrimal_prevStep {W : Submodule ℝ V} (u : BochnerPrimal W K)
    (k : Fin K) : (liftPrimal u).prevStep k = (u.prevStep k).1 := by rfl

/-- Canonical embedding of a subspace adjoint trajectory `BochnerAdjoint W K` into
`BochnerAdjoint V K` for a submodule `W : Submodule ℝ V`. -/
def liftAdjoint {W : Submodule ℝ V} (p : BochnerAdjoint W K) : BochnerAdjoint V K where
  val i := (p.val i).1
  zero_at_end := by simp [p.zero_at_end]

@[simp, grind =] theorem liftAdjoint_val {W : Submodule ℝ V} (p : BochnerAdjoint W K)
    (i : Fin (K + 1)) : (liftAdjoint p).val i = (p.val i).1 := by rfl

@[grind =] theorem liftAdjoint_step {W : Submodule ℝ V} (p : BochnerAdjoint W K)
    (k : Fin K) : (liftAdjoint p).step k = (p.step k).1 := by rfl

@[grind =] theorem liftAdjoint_nextStep {W : Submodule ℝ V} (p : BochnerAdjoint W K)
    (k : Fin K) : (liftAdjoint p).nextStep k = (p.nextStep k).1 := by rfl

end SubspaceLift

end Papers.arxiv_2503_21252
