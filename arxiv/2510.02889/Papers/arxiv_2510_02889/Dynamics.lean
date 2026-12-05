module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02889.AugmentedErgodicity
public import Papers.arxiv_2510_02889.DistributedObjective

/-!
# Delay-Free ADD-OPT and Augmented State-Space DTAC-ADDOPT Dynamics

Discrete-time distributed optimization algorithms over directed networks with column-stochastic
weights and bounded heterogeneous communication delays:

1. **Delay-free ADD-OPT dynamics**: `AddOptState`, `addOptInit`, `addOptStep`, `addOptOrbit`,
   gradient-tracking sum conservation (`sum_addOpt_g_eq`), and average iterate recursion
   (`avg_addOpt_x_succ`).
2. **Delay indicator and nodewise DTAC-ADDOPT**: `delayIndicator`, `dtacNodeXStep`,
   `dtacNodeYStep`, `dtacNodeZ`, and `dtacNodeGStep`.
3. **Augmented state-space DTAC-ADDOPT and buffer unrolling**: `DtacState`, `dtacAugInit`,
   `dtacAugStep`, `dtacAugOrbit`, block projections `dtacAugX`, `dtacAugY`, `dtacAugG`, `dtacAugZ`,
   and `dtacAugOrbit_projBlock0_eq_delayed`.
4. **Conservation and average dynamics**: `sum_dtacAugG_eq`, `augSumAvg_dtacAugG_eq`, and
   `augSumAvg_dtacAugX_succ`.
5. **Positivity, uniform bounds, and geometric convergence of `y_k`**: `dtacAugY_eq_pow_mulVec`,
   `dtacAugY_slot0_pos`, and `exists_dtacAugY_bounds_and_rates`.
-/

@[expose] public section

open Filter Finset
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2510_02889

noncomputable section

/-! ### 1. Delay-free ADD-OPT dynamics -/

section DelayFreeAddOpt

/-- State of the delay-free ADD-OPT algorithm across `n` agents on `EuclideanSpace ℝ (Fin m)`. -/
@[ext]
structure AddOptState (n m : ℕ) where
  /-- Primal consensus state vectors `x_{k,i}`. -/ x : Fin n → EuclideanSpace ℝ (Fin m)
  /-- Positive scalar normalization weights `y_{k,i}`. -/ y : Fin n → ℝ
  /-- Gradient-tracking auxiliary vectors `g_{k,i}`. -/ g : Fin n → EuclideanSpace ℝ (Fin m)

/-- Standard ADD-OPT initialization `y₀ = 1`, `x₀`, and `g_{0,i} = g i (x₀ i)`. -/
def addOptInit {n m : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) : AddOptState n m :=
  ⟨x₀, fun _ ↦ 1, fun i ↦ g i (x₀ i)⟩

/-- Ratio estimate `z_i = y_i⁻¹ • x_i` for an ADD-OPT state. -/
def addOptZ {n m : ℕ} (s : AddOptState n m) (i : Fin n) : EuclideanSpace ℝ (Fin m) :=
  (s.y i)⁻¹ • s.x i

/-- Definitional unfolding of `addOptZ`. -/
theorem addOptZ_def {n m : ℕ} (s : AddOptState n m) : addOptZ s = fun i ↦ (s.y i)⁻¹ • s.x i := rfl

/-- Entrywise evaluation of `addOptZ`. -/
@[simp, grind =]
theorem addOptZ_apply {n m : ℕ} (s : AddOptState n m) (i : Fin n) :
    addOptZ s i = (s.y i)⁻¹ • s.x i := rfl

/-- Single synchronous step of delay-free ADD-OPT with column-stochastic weight matrix `C`, local
gradient map `g`, and step size `α`. -/
def addOptStep {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (s : AddOptState n m) : AddOptState n m :=
  let x' := augMulVec C s.x - α • s.g
  let y' := C *ᵥ s.y
  let z' : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ (y' i)⁻¹ • x' i
  ⟨x', y', augMulVec C s.g + fun i ↦ g i (z' i) - g i (addOptZ s i)⟩

/-- `k`-th iterate of delay-free ADD-OPT starting from `addOptInit g x₀`. -/
def addOptOrbit {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (k : ℕ) : AddOptState n m :=
  (addOptStep C g α)^[k] (addOptInit g x₀)

/-- Initial state of `addOptOrbit`. -/
@[simp]
theorem addOptOrbit_zero {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) : addOptOrbit C g α x₀ 0 = addOptInit g x₀ := rfl

/-- One-step recursion for `addOptOrbit`. -/
theorem addOptOrbit_succ {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    addOptOrbit C g α x₀ (k + 1) = addOptStep C g α (addOptOrbit C g α x₀ k) :=
  Function.iterate_succ_apply' (addOptStep C g α) k (addOptInit g x₀)

/-- Network average of local gradients `(n : ℝ)⁻¹ • ∑ i, g i (z i)` evaluated at nodewise points
`z : Fin n → EuclideanSpace ℝ (Fin m)`. -/
def nodeAvgGrad {n m : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z : Fin n → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, g i (z i)

/-- Definitional unfolding of `nodeAvgGrad`. -/
theorem nodeAvgGrad_def {n m : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z : Fin n → EuclideanSpace ℝ (Fin m)) :
    nodeAvgGrad g z = (n : ℝ)⁻¹ • ∑ i : Fin n, g i (z i) := rfl

/-- Coordinatewise evaluation of `nodeAvgGrad`. -/
@[simp, grind =]
theorem nodeAvgGrad_apply {n m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z : Fin n → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    nodeAvgGrad g z j = (n : ℝ)⁻¹ * ∑ i : Fin n, g i (z i) j := by
  simp [nodeAvgGrad_def, euclideanSpace_sum_apply]

/-- On consensus profiles `fun _ ↦ z₀`, `nodeAvgGrad` reduces to `avgGrad`. -/
theorem nodeAvgGrad_const {n m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) : nodeAvgGrad g (fun _ ↦ z₀) = avgGrad g z₀ := rfl

/-- Gradient-tracking sum conservation for delay-free ADD-OPT when `C` is column-stochastic. -/
theorem sum_addOpt_g_eq {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    ∑ i, (addOptOrbit C g α x₀ k).g i = ∑ i, g i (addOptZ (addOptOrbit C g α x₀ k) i) := by
  induction k with
  | zero => simp [addOptOrbit_zero, addOptInit, addOptZ]
  | succ k ih =>
    rw [addOptOrbit_succ]
    set s := addOptOrbit C g α x₀ k; set s' := addOptStep C g α s
    have hstep : s'.g = augMulVec C s.g + fun i ↦ g i (addOptZ s' i) - g i (addOptZ s i) := rfl
    rw [hstep]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_augMulVec_eq hC s.g, ih, add_sub_cancel]

/-- Average primal iterate recursion for delay-free ADD-OPT when `C` is column-stochastic. -/
theorem avg_addOpt_x_succ {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    (n : ℝ)⁻¹ • ∑ i, (addOptOrbit C g α x₀ (k + 1)).x i =
      (n : ℝ)⁻¹ • ∑ i, (addOptOrbit C g α x₀ k).x i -
        α • nodeAvgGrad g (addOptZ (addOptOrbit C g α x₀ k)) := by
  rw [addOptOrbit_succ]; set s := addOptOrbit C g α x₀ k
  have hx : (addOptStep C g α s).x = augMulVec C s.x - α • s.g := rfl
  rw [hx]
  have hsum : ∑ i, (augMulVec C s.x - α • s.g) i = ∑ i, s.x i - α • ∑ i, g i (addOptZ s i) := by
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [sum_augMulVec_eq hC s.x, sum_addOpt_g_eq hC g α x₀ k]
  rw [hsum, smul_sub, smul_comm (n : ℝ)⁻¹ α, nodeAvgGrad_def]

end DelayFreeAddOpt

/-! ### 2. Delay indicator and nodewise delayed DTAC-ADDOPT -/

section NodewiseDtacAddOpt

/-- Link delay indicator `I_{ij}(r)`: `1` when `τ i j = r` and `0` otherwise. -/
def delayIndicator {n : ℕ} (τ : Fin n → Fin n → ℕ) (i j : Fin n) (r : ℕ) : ℝ :=
  if τ i j = r then 1 else 0

/-- Definitional unfolding of `delayIndicator`. -/
theorem delayIndicator_def {n : ℕ} (τ : Fin n → Fin n → ℕ) (i j : Fin n) (r : ℕ) :
    delayIndicator τ i j r = if τ i j = r then 1 else 0 := rfl

/-- Entry evaluation of `delayIndicator`. -/
@[simp, grind =]
theorem delayIndicator_apply {n : ℕ} (τ : Fin n → Fin n → ℕ) (i j : Fin n) (r : ℕ) :
    delayIndicator τ i j r = if τ i j = r then 1 else 0 := rfl

/-- Product `C i j * delayIndicator τ i j r` equals `delayBlock C τ r i j`. -/
theorem mul_delayIndicator_eq_delayBlock {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (r : ℕ) (i j : Fin n) :
    C i j * delayIndicator τ i j r = delayBlock C τ r i j := by
  simp only [delayIndicator_apply, delayBlock_apply, mul_ite, mul_one, mul_zero]

/-- Nodewise primal update `x_{k+1,i}` of delayed DTAC-ADDOPT. -/
def dtacNodeXStep {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (gCur : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (xHist : Fin (τbar + 1) → Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  (∑ j : Fin n, ∑ r : Fin (τbar + 1), (C i j * delayIndicator τ i j r.1) • xHist r j) - α • gCur i

/-- Definitional unfolding of `dtacNodeXStep`. -/
theorem dtacNodeXStep_def {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (gCur : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (xHist : Fin (τbar + 1) → Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    dtacNodeXStep C τ gCur α xHist i =
      (∑ j : Fin n, ∑ r : Fin (τbar + 1), (C i j * delayIndicator τ i j r.1) • xHist r j) -
        α • gCur i := rfl

/-- Nodewise normalization weight update `y_{k+1,i}` of delayed DTAC-ADDOPT. -/
def dtacNodeYStep {n τbar : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (yHist : Fin (τbar + 1) → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, ∑ r : Fin (τbar + 1), (C i j * delayIndicator τ i j r.1) * yHist r j

/-- Definitional unfolding of `dtacNodeYStep`. -/
theorem dtacNodeYStep_def {n τbar : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (yHist : Fin (τbar + 1) → Fin n → ℝ) (i : Fin n) :
    dtacNodeYStep C τ yHist i =
      ∑ j : Fin n, ∑ r : Fin (τbar + 1), (C i j * delayIndicator τ i j r.1) * yHist r j := rfl

/-- Nodewise ratio estimate `z_i = y_i⁻¹ • x_i`. -/
def dtacNodeZ {m : ℕ} (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) := y⁻¹ • x

/-- Definitional unfolding of `dtacNodeZ`. -/
theorem dtacNodeZ_def {m : ℕ} (y : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    dtacNodeZ y x = y⁻¹ • x := rfl

/-- Nodewise gradient-tracking update `g_{k+1,i}` of delayed DTAC-ADDOPT. -/
def dtacNodeGStep {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (zCur zNext : Fin n → EuclideanSpace ℝ (Fin m))
    (gHist : Fin (τbar + 1) → Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  (∑ j : Fin n, ∑ r : Fin (τbar + 1), (C i j * delayIndicator τ i j r.1) • gHist r j) +
    (g i (zNext i) - g i (zCur i))

/-- Definitional unfolding of `dtacNodeGStep`. -/
theorem dtacNodeGStep_def {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (zCur zNext : Fin n → EuclideanSpace ℝ (Fin m))
    (gHist : Fin (τbar + 1) → Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    dtacNodeGStep C τ g zCur zNext gHist i =
      (∑ j : Fin n, ∑ r : Fin (τbar + 1), (C i j * delayIndicator τ i j r.1) • gHist r j) +
        (g i (zNext i) - g i (zCur i)) := rfl

end NodewiseDtacAddOpt

/-! ### 3. Augmented state-space DTAC-ADDOPT and buffer unrolling -/

section AugmentedDtacAddOpt

/-- Augmented state of DTAC-ADDOPT over `Fin (τbar + 1) × Fin n`. -/
@[ext]
structure DtacState (n τbar m : ℕ) where
  /-- Augmented primal state `\hat{x}_k`. -/ x : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)
  /-- Augmented scalar weight state `\hat{y}_k`. -/ y : Fin (τbar + 1) × Fin n → ℝ
  /-- Augmented gradient-tracking state `\hat{g}_k`. -/
  g : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)

/-- Augmented DTAC-ADDOPT initialization: slot `0` holds `(x₀, 1, g(x₀))` and delayed slots
`r ≥ 1` are initialized to `0`. -/
def dtacAugInit {n τbar m : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) : DtacState n τbar m :=
  ⟨injBlock0 (τbar := τbar) x₀, injBlock0Scalar (τbar := τbar) (fun _ ↦ 1),
    injBlock0 (τbar := τbar) (fun i ↦ g i (x₀ i))⟩

/-- Primal component of `dtacAugInit`. -/
theorem dtacAugInit_x {n τbar m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) :
    (dtacAugInit (τbar := τbar) g x₀).x = injBlock0 (τbar := τbar) x₀ := rfl

/-- Scalar weight component of `dtacAugInit`. -/
theorem dtacAugInit_y {n τbar m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) :
    (dtacAugInit (τbar := τbar) g x₀).y = injBlock0Scalar (τbar := τbar) (fun _ ↦ 1) := rfl

/-- Gradient-tracking component of `dtacAugInit`. -/
theorem dtacAugInit_g {n τbar m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) :
    (dtacAugInit (τbar := τbar) g x₀).g = injBlock0 (τbar := τbar) (fun i ↦ g i (x₀ i)) := rfl

/-- Single synchronous step of augmented state-space DTAC-ADDOPT. -/
def dtacAugStep {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (s : DtacState n τbar m) : DtacState n τbar m :=
  let cBar := augConsensusMatrix (τbar := τbar) C τ
  let x' := augMulVec cBar s.x - α • s.g
  let y' := cBar *ᵥ s.y
  let zCur : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ (s.y (0, i))⁻¹ • s.x (0, i)
  let zNext : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ (y' (0, i))⁻¹ • x' (0, i)
  ⟨x', y', augMulVec cBar s.g + injBlock0 (τbar := τbar) fun i ↦ g i (zNext i) - g i (zCur i)⟩

/-- `k`-th iterate of augmented DTAC-ADDOPT starting from `dtacAugInit g x₀`. -/
def dtacAugOrbit {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) : DtacState n τbar m :=
  (dtacAugStep C τ g α)^[k] (dtacAugInit g x₀)

/-- Initial state of `dtacAugOrbit`. -/
@[simp] theorem dtacAugOrbit_zero {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    dtacAugOrbit (τbar := τbar) C τ g x₀ α 0 = dtacAugInit g x₀ := rfl

/-- One-step recursion for `dtacAugOrbit`. -/
theorem dtacAugOrbit_succ {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    dtacAugOrbit (τbar := τbar) C τ g x₀ α (k + 1) =
      dtacAugStep C τ g α (dtacAugOrbit (τbar := τbar) C τ g x₀ α k) :=
  Function.iterate_succ_apply' (dtacAugStep C τ g α) k (dtacAugInit g x₀)

/-- Augmented primal iterate `\hat{x}_k`. -/
def dtacAugX {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :=
  (dtacAugOrbit (τbar := τbar) C τ g x₀ α k).x

/-- Augmented scalar weight iterate `\hat{y}_k`. -/
def dtacAugY {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :=
  (dtacAugOrbit (τbar := τbar) C τ g x₀ α k).y

/-- Augmented gradient-tracking iterate `\hat{g}_k`. -/
def dtacAugG {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :=
  (dtacAugOrbit (τbar := τbar) C τ g x₀ α k).g

/-- Initial value of `dtacAugX`. -/
theorem dtacAugX_zero {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    dtacAugX (τbar := τbar) C τ g x₀ α 0 = injBlock0 (τbar := τbar) x₀ := rfl

/-- Initial value of `dtacAugY`. -/
theorem dtacAugY_zero {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    dtacAugY (τbar := τbar) C τ g x₀ α 0 = injBlock0Scalar (τbar := τbar) (fun _ ↦ 1) := rfl

/-- Initial value of `dtacAugG`. -/
theorem dtacAugG_zero {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    dtacAugG (τbar := τbar) C τ g x₀ α 0 = injBlock0 (τbar := τbar) (fun i ↦ g i (x₀ i)) := rfl

/-- One-step recursion for `dtacAugX`. -/
theorem dtacAugX_succ {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    dtacAugX (τbar := τbar) C τ g x₀ α (k + 1) =
      augMulVec (augConsensusMatrix (τbar := τbar) C τ) (dtacAugX (τbar := τbar) C τ g x₀ α k) -
        α • dtacAugG (τbar := τbar) C τ g x₀ α k :=
  congrArg DtacState.x (dtacAugOrbit_succ C τ g x₀ α k)

/-- One-step recursion for `dtacAugY`. -/
theorem dtacAugY_succ {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) =
      augConsensusMatrix (τbar := τbar) C τ *ᵥ dtacAugY (τbar := τbar) C τ g x₀ α k :=
  congrArg DtacState.y (dtacAugOrbit_succ C τ g x₀ α k)

/-- Augmented ratio iterate `\hat{z}_k` defined blockwise by `(y_k a)⁻¹ • x_k a`. -/
def dtacAugZ {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ)
    (a : Fin (τbar + 1) × Fin n) : EuclideanSpace ℝ (Fin m) :=
  (dtacAugY (τbar := τbar) C τ g x₀ α k a)⁻¹ • dtacAugX (τbar := τbar) C τ g x₀ α k a

/-- Entrywise evaluation formula for `dtacAugZ`. -/
theorem dtacAugZ_apply {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) (a : Fin (τbar + 1) × Fin n) :
    dtacAugZ (τbar := τbar) C τ g x₀ α k a =
      (dtacAugY (τbar := τbar) C τ g x₀ α k a)⁻¹ • dtacAugX (τbar := τbar) C τ g x₀ α k a := rfl

private lemma augMulVec_consensus_apply_last {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    augMulVec (augConsensusMatrix (τbar := τbar) C τ) w (Fin.last τbar, i) =
      ∑ j : Fin n, delayBlock C τ τbar i j • w (0, j) := by
  ext c
  rw [augMulVec_apply_coord, augConsensusMatrix_def, augMatrix_mulVec_apply_last]
  simp only [Matrix.mulVec, dotProduct, euclideanSpace_sum_apply, Fin.val_last, delayBlock_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [smul_eq_mul]

private lemma augMulVec_consensus_apply_castSucc {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin τbar) (i : Fin n) :
    augMulVec (augConsensusMatrix (τbar := τbar) C τ) w (r.castSucc, i) =
      (∑ j : Fin n, delayBlock C τ r.1 i j • w (0, j)) + w (r.succ, i) := by
  ext c
  rw [augMulVec_apply_coord, augConsensusMatrix_def, augMatrix_mulVec_apply_castSucc]
  simp only [PiLp.add_apply, Matrix.mulVec, dotProduct, euclideanSpace_sum_apply]
  congr 1

private lemma augMulVec_buffer_unroll_partial {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ)
    (w u : ℕ → Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m))
    (hw : ∀ t, w (t + 1) = augMulVec (augConsensusMatrix (τbar := τbar) C τ) (w t) + u t) :
    ∀ d : ℕ, d ≤ τbar → ∀ k : ℕ, d ≤ k → ∀ i : Fin n,
      w (k + 1) (0, i) =
        (∑ r ∈ Finset.range (d + 1), ∑ j : Fin n, delayBlock C τ r i j • w (k - r) (0, j)) +
        (∑ r ∈ Finset.range (d + 1),
          if hr : r < τbar + 1 then u (k - r) (⟨r, hr⟩, i) else 0) +
        if h : d < τbar then w (k - d) (⟨d + 1, by omega⟩, i) else 0 := by
  intro d; induction d with
  | zero =>
    intro _ k _ i
    rw [hw k, Pi.add_apply, Finset.sum_range_one, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.zero_lt_succ, ↓reduceDIte]
    have hu0 : u k (⟨0, Nat.zero_lt_succ τbar⟩, i) = u k (0, i) := rfl
    rw [hu0]
    by_cases hlt : 0 < τbar
    · rw [show augMulVec (augConsensusMatrix (τbar := τbar) C τ) (w k) (0, i) =
          augMulVec (augConsensusMatrix (τbar := τbar) C τ) (w k)
            ((⟨0, hlt⟩ : Fin τbar).castSucc, i) from rfl, augMulVec_consensus_apply_castSucc]
      simp only [hlt, ↓reduceDIte, Fin.succ_mk]; abel
    · have hlast : augMulVec (augConsensusMatrix (τbar := τbar) C τ) (w k) (0, i) =
          augMulVec (augConsensusMatrix (τbar := τbar) C τ) (w k) (Fin.last τbar, i) :=
        congrArg _ (Prod.ext (Fin.ext (by simp; omega)) rfl)
      rw [hlast, augMulVec_consensus_apply_last,
        show delayBlock C τ τbar = delayBlock C τ 0 from congrArg (delayBlock C τ) (by omega)]
      simp only [hlt, ↓reduceDIte, add_zero]
  | succ d ih =>
    intro hd k hk i
    have hd_lt : d < τbar := by omega
    have hih := ih hd_lt.le k (by omega) i
    simp only [hd_lt, ↓reduceDIte] at hih
    rw [hih, show k - d = (k - (d + 1)) + 1 by omega, hw (k - (d + 1)), Pi.add_apply,
      Finset.sum_range_succ _ (d + 1), Finset.sum_range_succ _ (d + 1)]
    simp only [Nat.lt_succ_of_le hd, ↓reduceDIte]
    by_cases hlt' : d + 1 < τbar
    · rw [show augMulVec (augConsensusMatrix (τbar := τbar) C τ) (w (k - (d + 1)))
          (⟨d + 1, Nat.lt_succ_of_le hd⟩, i) =
          augMulVec (augConsensusMatrix (τbar := τbar) C τ) (w (k - (d + 1)))
            ((⟨d + 1, hlt'⟩ : Fin τbar).castSucc, i) from rfl, augMulVec_consensus_apply_castSucc]
      simp only [hlt', ↓reduceDIte, Fin.succ_mk]; abel
    · have hlast : augMulVec (augConsensusMatrix (τbar := τbar) C τ) (w (k - (d + 1)))
          (⟨d + 1, Nat.lt_succ_of_le hd⟩, i) =
          augMulVec (augConsensusMatrix (τbar := τbar) C τ) (w (k - (d + 1))) (Fin.last τbar, i) :=
        congrArg _ (Prod.ext (Fin.ext (by simp; omega)) rfl)
      rw [hlast, augMulVec_consensus_apply_last,
        show delayBlock C τ τbar = delayBlock C τ (d + 1) from
          congrArg (delayBlock C τ) (by omega)]
      simp only [hlt', ↓reduceDIte, add_zero]; abel

/-- General buffer-unrolling identity for linear augmented recursions driven by
`augConsensusMatrix C τ` and an additive input sequence `u`: for `k ≥ τbar`, slot `0` at step
`k + 1` equals the delayed neighbor sum over `r : Fin (τbar + 1)` plus `∑ r, u (k - r) (r, i)`. -/
theorem augMulVec_buffer_unroll {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ)
    (w u : ℕ → Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m))
    (hw : ∀ t, w (t + 1) = augMulVec (augConsensusMatrix (τbar := τbar) C τ) (w t) + u t)
    {k : ℕ} (hk : τbar ≤ k) (i : Fin n) :
    w (k + 1) (0, i) =
      (∑ j : Fin n, ∑ r : Fin (τbar + 1), delayBlock C τ r.1 i j • w (k - r.1) (0, j)) +
      ∑ r : Fin (τbar + 1), u (k - r.1) (r, i) := by
  have h := augMulVec_buffer_unroll_partial C τ w u hw τbar le_rfl k hk i
  simp only [lt_irrefl, ↓reduceDIte, add_zero] at h
  rw [h, Finset.sum_comm]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦
      (Fin.sum_univ_eq_sum_range (fun r ↦ delayBlock C τ r i j • w (k - r) (0, j)) (τbar + 1)).symm)
    ?_
  rw [show ∑ r : Fin (τbar + 1), u (k - r.1) (r, i) =
        ∑ r : Fin (τbar + 1), if hr : r.1 < τbar + 1 then u (k - r.1) (⟨r.1, hr⟩, i) else 0 from
      Finset.sum_congr rfl fun r _ ↦ by simp [r.2], Fin.sum_univ_eq_sum_range
      (fun r ↦ if hr : r < τbar + 1 then u (k - r) (⟨r, hr⟩, i) else 0) (τbar + 1)]

/-- Buffer-unrolling theorem for augmented DTAC-ADDOPT (`k ≥ τbar`): the slot-`0` updates of
`dtacAugX`, `dtacAugY`, and `dtacAugG` match the delayed neighbor sums over `r : Fin (τbar + 1)`.
-/
theorem dtacAugOrbit_projBlock0_eq_delayed {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) {k : ℕ} (hk : τbar ≤ k) (i : Fin n) :
    (projBlock0 (dtacAugX (τbar := τbar) C τ g x₀ α (k + 1)) i =
      (∑ j : Fin n, ∑ r : Fin (τbar + 1),
        delayBlock C τ r.1 i j • projBlock0 (dtacAugX (τbar := τbar) C τ g x₀ α (k - r.1)) j) -
        α • ∑ r : Fin (τbar + 1), dtacAugG (τbar := τbar) C τ g x₀ α (k - r.1) (r, i)) ∧
    (projBlock0Scalar (dtacAugY (τbar := τbar) C τ g x₀ α (k + 1)) i =
      ∑ j : Fin n, ∑ r : Fin (τbar + 1), delayBlock C τ r.1 i j *
        projBlock0Scalar (dtacAugY (τbar := τbar) C τ g x₀ α (k - r.1)) j) ∧
    (projBlock0 (dtacAugG (τbar := τbar) C τ g x₀ α (k + 1)) i =
      (∑ j : Fin n, ∑ r : Fin (τbar + 1),
        delayBlock C τ r.1 i j • projBlock0 (dtacAugG (τbar := τbar) C τ g x₀ α (k - r.1)) j) +
        (g i (projBlock0 (dtacAugZ (τbar := τbar) C τ g x₀ α (k + 1)) i) -
          g i (projBlock0 (dtacAugZ (τbar := τbar) C τ g x₀ α k) i))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hx := augMulVec_buffer_unroll C τ (dtacAugX (τbar := τbar) C τ g x₀ α)
      (fun t ↦ -(α • dtacAugG (τbar := τbar) C τ g x₀ α t))
      (fun t ↦ by simp [dtacAugX, dtacAugG, dtacAugOrbit_succ, dtacAugStep, sub_eq_add_neg])
      hk i
    rw [projBlock0_apply, hx]
    simp [sub_eq_add_neg, Finset.smul_sum]
  · let wy : ℕ → Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin 1) :=
      fun t a ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ dtacAugY (τbar := τbar) C τ g x₀ α t a
    have hwy : ∀ t, wy (t + 1) = augMulVec (augConsensusMatrix (τbar := τbar) C τ) (wy t) + 0 := by
      intro t; ext a c
      have hy : dtacAugY (τbar := τbar) C τ g x₀ α (t + 1) =
          augConsensusMatrix (τbar := τbar) C τ *ᵥ dtacAugY (τbar := τbar) C τ g x₀ α t := by
        simp [dtacAugY, dtacAugOrbit_succ, dtacAugStep]
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, augMulVec_apply,
        euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul]
      exact congrFun hy a
    have hy0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (augMulVec_buffer_unroll C τ wy 0 hwy hk i)
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, euclideanSpace_sum_apply,
      PiLp.smul_apply, smul_eq_mul] at hy0
    exact hy0
  · have hg := augMulVec_buffer_unroll C τ (dtacAugG (τbar := τbar) C τ g x₀ α)
      (fun t ↦ injBlock0 (τbar := τbar) fun l ↦
        g l (projBlock0 (dtacAugZ (τbar := τbar) C τ g x₀ α (t + 1)) l) -
          g l (projBlock0 (dtacAugZ (τbar := τbar) C τ g x₀ α t) l))
      (fun t ↦ by simp [dtacAugG, dtacAugZ, dtacAugY, dtacAugX, dtacAugOrbit_succ, dtacAugStep,
        projBlock0_apply]) hk i
    rw [projBlock0_apply, hg, Finset.sum_eq_single (0 : Fin (τbar + 1))]
    · simp [projBlock0_apply]
    · intro r _ hr; simp [show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem

end AugmentedDtacAddOpt

/-! ### 4. Conservation and average dynamics (Lemma 7) -/

section LemmaSeven

/-- Gradient-tracking sum conservation for augmented DTAC-ADDOPT:
`∑ a, dtacAugG ... k a = ∑ i, g i (dtacAugZ ... k (0, i))`. -/
theorem sum_dtacAugG_eq {n τbar m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) {τ : Fin n → Fin n → ℕ}
    (hτ : ∀ i j, τ i j ≤ τbar) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    ∑ a, dtacAugG (τbar := τbar) C τ g x₀ α k a =
      ∑ i, g i (dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i)) := by
  have haug := augConsensusMatrix_mem_colStochastic (τbar := τbar) hC hτ
  induction k with
  | zero =>
    have hz : ∀ i : Fin n, dtacAugZ (τbar := τbar) C τ g x₀ α 0 (0, i) = x₀ i := fun i ↦ by
      simp [dtacAugZ, dtacAugX, dtacAugY, dtacAugInit]
    simp_rw [hz]; exact sum_injBlock0 (τbar := τbar) (fun i ↦ g i (x₀ i))
  | succ k ih =>
    have hg : dtacAugG (τbar := τbar) C τ g x₀ α (k + 1) =
        augMulVec (augConsensusMatrix (τbar := τbar) C τ) (dtacAugG (τbar := τbar) C τ g x₀ α k) +
        injBlock0 (τbar := τbar) fun i ↦
          g i (dtacAugZ (τbar := τbar) C τ g x₀ α (k + 1) (0, i)) -
            g i (dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i)) := by
      simp [dtacAugG, dtacAugZ, dtacAugY, dtacAugX, dtacAugOrbit_succ, dtacAugStep]
    rw [hg]
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_augMulVec_eq haug, sum_injBlock0,
      Finset.sum_sub_distrib, ih, add_sub_cancel]

/-- Network average of augmented gradient-tracking variables equals `nodeAvgGrad` at slot-`0`
estimates (`\eqref{eq_ghk}`). -/
theorem augSumAvg_dtacAugG_eq {n τbar m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) {τ : Fin n → Fin n → ℕ}
    (hτ : ∀ i j, τ i j ≤ τbar) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    augSumAvg (dtacAugG (τbar := τbar) C τ g x₀ α k) =
      nodeAvgGrad g (projBlock0 (dtacAugZ (τbar := τbar) C τ g x₀ α k)) := by
  rw [augSumAvg_def, sum_dtacAugG_eq hC hτ, nodeAvgGrad_def]; rfl

/-- Average primal iterate recursion for augmented DTAC-ADDOPT (`\eqref{eq_xhk}`). -/
theorem augSumAvg_dtacAugX_succ {n τbar m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) {τ : Fin n → Fin n → ℕ}
    (hτ : ∀ i j, τ i j ≤ τbar) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α (k + 1)) =
      augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k) -
        α • nodeAvgGrad g (projBlock0 (dtacAugZ (τbar := τbar) C τ g x₀ α k)) := by
  have haug := augConsensusMatrix_mem_colStochastic (τbar := τbar) hC hτ
  have hx : dtacAugX (τbar := τbar) C τ g x₀ α (k + 1) =
      augMulVec (augConsensusMatrix (τbar := τbar) C τ) (dtacAugX (τbar := τbar) C τ g x₀ α k) -
      α • dtacAugG (τbar := τbar) C τ g x₀ α k := by
    simp [dtacAugX, dtacAugG, dtacAugOrbit_succ, dtacAugStep]
  rw [← augSumAvg_dtacAugG_eq hC hτ, augSumAvg_def, hx]
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_augMulVec_eq haug, smul_sub, smul_comm (n : ℝ)⁻¹ α, augSumAvg_def]

end LemmaSeven

/-! ### 5. Positivity, uniform bounds, and geometric convergence of `y_k` (Lemmas 1 & 8) -/

section YBoundsAndConvergence

/-- Stationary limit vector `y_∞ = n • augStationaryVec C τ τbar` of the weight iterates. -/
def dtacAugYInf {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) : Fin (τbar + 1) × Fin n → ℝ :=
  (n : ℝ) • augStationaryVec C τ τbar

/-- Definitional unfolding of `dtacAugYInf`. -/
theorem dtacAugYInf_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) : dtacAugYInf C τ τbar = (n : ℝ) • augStationaryVec C τ τbar := rfl

/-- Closed-form matrix power representation `y_k = C̄^k *ᵥ injBlock0Scalar (fun _ ↦ 1)`. -/
theorem dtacAugY_eq_pow_mulVec {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    dtacAugY (τbar := τbar) C τ g x₀ α k =
      augConsensusMatrix (τbar := τbar) C τ ^ k *ᵥ injBlock0Scalar (fun _ ↦ 1) := by
  induction k with
  | zero => simp [dtacAugY, dtacAugInit]
  | succ k ih =>
    have hy : dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) =
        augConsensusMatrix (τbar := τbar) C τ *ᵥ dtacAugY (τbar := τbar) C τ g x₀ α k := by
      simp [dtacAugY, dtacAugOrbit_succ, dtacAugStep]
    rw [hy, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Nonnegativity of `dtacAugY` when `C` is column-stochastic. -/
theorem dtacAugY_nonneg {n τbar m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) (a : Fin (τbar + 1) × Fin n) :
    0 ≤ dtacAugY (τbar := τbar) C τ g x₀ α k a := by
  rw [dtacAugY_eq_pow_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun b _ ↦ mul_nonneg ?_ ?_
  · exact Matrix.pow_apply_nonneg
      (augConsensusMatrix_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hC) τ) k a b
  · simp only [injBlock0Scalar_apply]; split_ifs <;> norm_num

/-- Strict positivity of `dtacAugY` on all slot-`0` entries `(0, i)` for all `k : ℕ` when every
node has a positive zero-delay self-loop (`0 < delayBlock C τ 0 i i`). -/
theorem dtacAugY_slot0_pos {n τbar m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) {τ : Fin n → Fin n → ℕ}
    (hself : ∀ i : Fin n, 0 < delayBlock C τ 0 i i)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) (i : Fin n) :
    0 < dtacAugY (τbar := τbar) C τ g x₀ α k (0, i) := by
  have hCnn : ∀ i j, 0 ≤ C i j := fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hC
  induction k with
  | zero => simp [dtacAugY, dtacAugInit]
  | succ k ih =>
    have hy : dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i) =
        (augConsensusMatrix (τbar := τbar) C τ *ᵥ dtacAugY (τbar := τbar) C τ g x₀ α k) (0, i) := by
      simp [dtacAugY, dtacAugOrbit_succ, dtacAugStep]
    rw [hy, Matrix.mulVec, dotProduct]
    have hterm : 0 < augConsensusMatrix (τbar := τbar) C τ (0, i) (0, i) *
        dtacAugY (τbar := τbar) C τ g x₀ α k (0, i) := by
      rw [show augConsensusMatrix (τbar := τbar) C τ (0, i) (0, i) = delayBlock C τ 0 i i by
        simp [augConsensusMatrix_apply]]
      exact mul_pos (hself i) ih
    refine lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun b ↦
      augConsensusMatrix (τbar := τbar) C τ (0, i) b * dtacAugY (τbar := τbar) C τ g x₀ α k b)
      (fun b _ ↦ mul_nonneg (augConsensusMatrix_nonneg hCnn τ (0, i) b)
        (dtacAugY_nonneg hC τ g x₀ α k b)) (Finset.mem_univ (0, i)))

/-- Entrywise geometric convergence of `dtacAugY` to `dtacAugYInf C τ τbar` (Lemma 1). -/
theorem exists_dtacAugY_sub_le {n τbar m : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ T > 0, ∀ (k : ℕ) (a : Fin (τbar + 1) × Fin n),
      |dtacAugY (τbar := τbar) C τ g x₀ α k a - dtacAugYInf C τ τbar a| ≤ T * γ₁ ^ k := by
  obtain ⟨γ₁, hγ₁, T₀, hT₀, hbound⟩ := exists_augConsensusMatrix_pow_sub_le hC hC_irr hτ hdiag
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  refine ⟨γ₁, hγ₁, T₀ * n, mul_pos hT₀ hn_pos, fun k a ↦ ?_⟩
  let y₀ : Fin (τbar + 1) × Fin n → ℝ := injBlock0Scalar (τbar := τbar) (fun _ : Fin n ↦ (1 : ℝ))
  let M := augConsensusMatrix (τbar := τbar) C τ ^ k -
    Matrix.vecMulVec (augStationaryVec C τ τbar) (1 : Fin (τbar + 1) × Fin n → ℝ)
  have hy₀_nn : ∀ b, 0 ≤ y₀ b := fun b ↦ by
    simp only [y₀, injBlock0Scalar_apply]; split_ifs <;> norm_num
  have hy₀_sum : ∑ b, y₀ b = (n : ℝ) :=
    (sum_injBlock0Scalar (τbar := τbar) (fun _ : Fin n ↦ (1 : ℝ))).trans (by simp)
  have hdiff : dtacAugY (τbar := τbar) C τ g x₀ α k a - dtacAugYInf C τ τbar a =
      ∑ b, M a b * y₀ b := by
    rw [dtacAugY_eq_pow_mulVec, dtacAugYInf_def, Pi.smul_apply, smul_eq_mul, ← hy₀_sum,
      Finset.sum_mul, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [M, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one, y₀]; ring
  rw [hdiff]
  calc |∑ b, M a b * y₀ b| ≤ ∑ b, |M a b * y₀ b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b, |M a b| * y₀ b :=
        Finset.sum_congr rfl fun b _ ↦ by rw [abs_mul, abs_of_nonneg (hy₀_nn b)]
    _ ≤ ∑ b, (T₀ * γ₁ ^ k) * y₀ b :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right (hbound k a b) (hy₀_nn b)
    _ = (T₀ * n) * γ₁ ^ k := by rw [← Finset.mul_sum, hy₀_sum]; ring

/-- Uniform upper and inverse bounds `y`, `y_`, and geometric inverse error rates for `dtacAugY`
(Lemmas 1 & 8). -/
theorem exists_dtacAugY_bounds_and_rates {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hself : ∀ i : Fin n, 0 < delayBlock C τ 0 i i)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    ∃ y > 0, ∃ y_ > 0, ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ T > 0, ∀ k : ℕ,
      (∀ a, |dtacAugY (τbar := τbar) C τ g x₀ α k a| ≤ y) ∧
      (∀ a, |dtacAugYInf C τ τbar a| ≤ y) ∧
      (∀ i, (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_) ∧
      (∀ i, (dtacAugYInf C τ τbar (0, i))⁻¹ ≤ y_) ∧
      (∀ i, |(dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
        dtacAugYInf C τ τbar (0, i) - 1| ≤ y_ * T * γ₁ ^ k) ∧
      (∀ i, |(dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i))⁻¹ -
        (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹| ≤ 2 * y_ ^ 2 * T * γ₁ ^ k) := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_neZero n⟩
  obtain ⟨γ₁, hγ₁, T, hT, hconv⟩ := exists_dtacAugY_sub_le hC hC_irr hτ ⟨i₀, hself i₀⟩ g x₀ α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ dtacAugYInf C τ τbar (0, i)
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ mul_pos hn_pos
    ((augStationaryVec_pos_iff_mem hC hC_irr hτ (0, i)).mpr (zero_mem_essentialClass C τ τbar i))
  have htend : Tendsto (fun k ↦ T * γ₁ ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₁.1.le hγ₁.2).const_mul T
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend (δ / 2) (half_pos hδ)
  let S : Finset (ℕ × Fin n) := Finset.range (K₀ + 1) ×ˢ Finset.univ
  have hS_ne : S.Nonempty :=
    ⟨(0, i₀), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos K₀), Finset.mem_univ i₀⟩⟩
  let μ_init : ℝ := S.inf' hS_ne fun p ↦ dtacAugY (τbar := τbar) C τ g x₀ α p.1 (0, p.2)
  have hμ_pos : 0 < μ_init :=
    (Finset.lt_inf'_iff _).mpr fun p _ ↦ dtacAugY_slot0_pos (τbar := τbar) hC hself g x₀ α p.1 p.2
  let c_min : ℝ := min (δ / 2) μ_init
  have hc_pos : 0 < c_min := lt_min (half_pos hδ) hμ_pos
  let y : ℝ := (n : ℝ) + T
  let y_ : ℝ := c_min⁻¹
  have hy'_nn : 0 ≤ y_ := inv_nonneg.mpr hc_pos.le
  have hinf_ub_n : ∀ a, |dtacAugYInf C τ τbar a| ≤ n := by
    intro a
    have hle1 : augStationaryVec C τ τbar a ≤ 1 := by
      rw [← sum_augStationaryVec hC hC_irr hτ]
      exact Finset.single_le_sum
        (fun b _ ↦ augStationaryVec_nonneg hC hC_irr hτ b) (Finset.mem_univ a)
    rw [dtacAugYInf_def, Pi.smul_apply, smul_eq_mul,
      abs_of_nonneg (mul_nonneg hn_pos.le (augStationaryVec_nonneg hC hC_irr hτ a))]
    exact mul_le_of_le_one_right hn_pos.le hle1
  have hinf_ub : ∀ a, |dtacAugYInf C τ τbar a| ≤ y := fun a ↦
    (hinf_ub_n a).trans (by dsimp [y]; linarith)
  have hinf_le : ∀ i, δ ≤ dtacAugYInf C τ τbar (0, i) := fun i ↦
    Finset.inf'_le (f := fun j : Fin n ↦ dtacAugYInf C τ τbar (0, j)) (Finset.mem_univ i)
  have hlb : ∀ k i, c_min ≤ dtacAugY (τbar := τbar) C τ g x₀ α k (0, i) := by
    intro k i
    by_cases hk : k ≤ K₀
    · refine (min_le_right (δ / 2) μ_init).trans (Finset.inf'_le
        (f := fun p : ℕ × Fin n ↦ dtacAugY (τbar := τbar) C τ g x₀ α p.1 (0, p.2)) (b := (k, i)) ?_)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), Finset.mem_univ i⟩
    · have hdist := hK₀ k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hγ₁.1; positivity)] at hdist
      have hdiff := (abs_le.mp (hconv k (0, i))).1
      have := hinf_le i
      exact (min_le_left _ _).trans (by linarith)
  have hinv_ub : ∀ k i, (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_ := fun k i ↦
    inv_anti₀ hc_pos (hlb k i)
  refine ⟨y, add_pos hn_pos hT, y_, inv_pos.mpr hc_pos, γ₁, hγ₁, T, hT,
    fun k ↦ ⟨?_, hinf_ub, hinv_ub k, ?_, ?_, ?_⟩⟩
  · intro a
    have hpow := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k) hγ₁.1.le hγ₁.2.le) hT.le
    have htri : |dtacAugY (τbar := τbar) C τ g x₀ α k a| ≤
        |dtacAugY (τbar := τbar) C τ g x₀ α k a - dtacAugYInf C τ τbar a| +
          |dtacAugYInf C τ τbar a| := by
      simpa using abs_sub_le (dtacAugY (τbar := τbar) C τ g x₀ α k a) (dtacAugYInf C τ τbar a) 0
    have := hconv k a; have := hinf_ub_n a; dsimp [y]; linarith
  · intro i; have := hinf_le i; exact inv_anti₀ hc_pos ((min_le_left _ _).trans (by linarith))
  · intro i
    have hyk_pos := dtacAugY_slot0_pos (τbar := τbar) hC hself g x₀ α k i
    have hid : (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ * dtacAugYInf C τ τbar (0, i) - 1 =
        (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
          (dtacAugYInf C τ τbar (0, i) - dtacAugY (τbar := τbar) C τ g x₀ α k (0, i)) := by
      rw [mul_sub, inv_mul_cancel₀ hyk_pos.ne']
    rw [hid, abs_mul, abs_of_nonneg (inv_nonneg.mpr hyk_pos.le), abs_sub_comm]
    exact (mul_le_mul (hinv_ub k i) (hconv k (0, i)) (abs_nonneg _) hy'_nn).trans_eq (by ring)
  · intro i
    have hyk_pos := dtacAugY_slot0_pos (τbar := τbar) hC hself g x₀ α k i
    have hyk1_pos := dtacAugY_slot0_pos (τbar := τbar) hC hself g x₀ α (k + 1) i
    set yk := dtacAugY (τbar := τbar) C τ g x₀ α k (0, i)
    set yk1 := dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i)
    set yinf := dtacAugYInf C τ τbar (0, i)
    have hid : yk1⁻¹ - yk⁻¹ = yk1⁻¹ * yk⁻¹ * ((yk - yinf) - (yk1 - yinf)) := by
      field_simp [hyk_pos.ne', hyk1_pos.ne']; ring
    have hpow_succ : γ₁ ^ (k + 1) ≤ γ₁ ^ k := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hγ₁.1.le k) hγ₁.2.le
    rw [hid, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hyk1_pos.le),
      abs_of_nonneg (inv_nonneg.mpr hyk_pos.le)]
    calc yk1⁻¹ * yk⁻¹ * |(yk - yinf) - (yk1 - yinf)|
        ≤ (y_ * y_) * (|yk - yinf| + |yk1 - yinf|) :=
          mul_le_mul (mul_le_mul (hinv_ub (k + 1) i) (hinv_ub k i)
            (inv_nonneg.mpr hyk_pos.le) hy'_nn) (abs_sub _ _) (abs_nonneg _)
            (mul_nonneg hy'_nn hy'_nn)
      _ ≤ (y_ * y_) * (T * γ₁ ^ k + T * γ₁ ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hconv k (0, i)) (hconv (k + 1) (0, i)))
            (mul_nonneg hy'_nn hy'_nn)
      _ ≤ (y_ * y_) * (T * γ₁ ^ k + T * γ₁ ^ k) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow_succ hT.le))
            (mul_nonneg hy'_nn hy'_nn)
      _ = 2 * y_ ^ 2 * T * γ₁ ^ k := by ring

private lemma norm_diagonal_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd : ∀ a, |d a| ≤ B) (v : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 (Matrix.diagonal d *ᵥ v.ofLp)‖ ≤ B * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hB (norm_nonneg v))
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hentry : (Matrix.diagonal d *ᵥ v.ofLp) a = d a * v a := by simp [Matrix.mulVec_diagonal]
  rw [WithLp.ofLp_toLp, hentry, mul_pow]
  have hd_sq : d a ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (d a)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd a) 2
  exact mul_le_mul_of_nonneg_right hd_sq (sq_nonneg _)

/-- **Lemma 1 in diagonal matrix Euclidean 2-norm form:** there exist
`γ₁ ∈ (0, 1)` and `T > 0` such that the diagonal scaling matrices `Y_k = diag(ŷ_k)` and
`Y_∞ = diag(ŷ_∞)` satisfy `‖(Y_k - Y_∞) v‖₂ ≤ T * γ₁ ^ k * ‖v‖₂` for all `k` and `v`. -/
theorem exists_diag_dtacAugY_sub_norm_le {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ T > 0,
      ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin (τbar + 1) × Fin n)),
        ‖WithLp.toLp 2
          ((Matrix.diagonal (dtacAugY (τbar := τbar) C τ g x₀ α k) -
            Matrix.diagonal (dtacAugYInf C τ τbar)) *ᵥ v.ofLp)‖ ≤
          T * γ₁ ^ k * ‖v‖ := by
  obtain ⟨γ₁, hγ₁, T, hT, hconv⟩ := exists_dtacAugY_sub_le hC hC_irr hτ hdiag g x₀ α
  refine ⟨γ₁, hγ₁, T, hT, fun k v ↦ ?_⟩
  have hsub : Matrix.diagonal (dtacAugY (τbar := τbar) C τ g x₀ α k) -
      Matrix.diagonal (dtacAugYInf C τ τbar) =
      Matrix.diagonal
        (fun a ↦ dtacAugY (τbar := τbar) C τ g x₀ α k a - dtacAugYInf C τ τbar a) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [hsub]
  exact norm_diagonal_mulVec_le (mul_nonneg hT.le (pow_nonneg hγ₁.1.le k)) (hconv k) v

/-- **Lemma 8 in slot-`0` diagonal matrix Euclidean 2-norm form:** letting
`Y₀_k = diag(y_{k,0}, …, y_{k,n-1})` and `Y₀_∞ = diag(y_{∞,0}, …, y_{∞,n-1})` be the invertible
slot-`0` agent weight matrices, there exist `y_ > 0`, `γ₁ ∈ (0, 1)`, and `T > 0` such that
`‖(Y₀_k⁻¹ Y₀_∞ - I_n) v‖₂ ≤ y_ * T * γ₁ ^ k * ‖v‖₂` and
`‖(Y₀_{k+1}⁻¹ - Y₀_k⁻¹) v‖₂ ≤ 2 * y_ ^ 2 * T * γ₁ ^ k * ‖v‖₂`. -/
theorem exists_diag_dtacAugY_slot0_inv_norm_rates {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hself : ∀ i : Fin n, 0 < delayBlock C τ 0 i i)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    ∃ y_ > 0, ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ T > 0, ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin n)),
      let YkInv := Matrix.diagonal fun i : Fin n ↦
        (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹
      let Yk1Inv := Matrix.diagonal fun i : Fin n ↦
        (dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i))⁻¹
      let YInf := Matrix.diagonal fun i : Fin n ↦ dtacAugYInf C τ τbar (0, i)
      ‖WithLp.toLp 2 ((YkInv * YInf - (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp)‖ ≤
          y_ * T * γ₁ ^ k * ‖v‖ ∧
        ‖WithLp.toLp 2 ((Yk1Inv - YkInv) *ᵥ v.ofLp)‖ ≤
          2 * y_ ^ 2 * T * γ₁ ^ k * ‖v‖ := by
  obtain ⟨_, _, y_, hy_, γ₁, hγ₁, T, hT, hrates⟩ :=
    exists_dtacAugY_bounds_and_rates hC hC_irr hτ hself g x₀ α
  refine ⟨y_, hy_, γ₁, hγ₁, T, hT, fun k v ↦ ?_⟩
  dsimp only
  have h1 : Matrix.diagonal (fun i : Fin n ↦ (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹) *
        Matrix.diagonal (fun i : Fin n ↦ dtacAugYInf C τ τbar (0, i)) -
        (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i : Fin n ↦
        (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ * dtacAugYInf C τ τbar (0, i) - 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have h2 : Matrix.diagonal
          (fun i : Fin n ↦ (dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i))⁻¹) -
        Matrix.diagonal (fun i : Fin n ↦ (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹) =
      Matrix.diagonal (fun i : Fin n ↦
        (dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i))⁻¹ -
          (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h1, h2]
  exact ⟨norm_diagonal_mulVec_le (by have := hγ₁.1.le; positivity) (hrates k).2.2.2.2.1 v,
    norm_diagonal_mulVec_le (by have := hγ₁.1.le; positivity) (hrates k).2.2.2.2.2 v⟩

end YBoundsAndConvergence

end

end Papers.arxiv_2510_02889
