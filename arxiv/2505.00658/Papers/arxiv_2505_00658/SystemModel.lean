module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "RIS
   Partitioning and User Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks",
   arXiv:2505.00658 (v1), https://arxiv.org/abs/2505.00658v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# System Model, Channel Models, and Exact SINR Formulations for RIS-Aided NOMA UAV Networks

This module formalizes the system model, reconfigurable intelligent surface (RIS) virtual
partitioning, channel models, received signal decompositions, optimal and discrete RIS phase-shift
designs, and exact SINR expressions from Mohammed Saif and Shahrokh Valaee, *"RIS Partitioning and
User Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks"* (`arXiv:2505.00658v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The canonical
Nakagami-$f$ fading moments, approximate SINR, imperfect-CSI SINR, and NOMA/OMA sum-rate models
live in `Papers.arxiv_2505_00658.ChannelMoments`.

## Main declarations

* `Papers.arxiv_2505_00658.upaElementCount`: Uniform planar array (UPA) total element count
  $K = K_h \times K_v$.
* `Papers.arxiv_2505_00658.IsDenseNetwork`: Dense network regime predicate $U > A R$.
* `Papers.arxiv_2505_00658.IsFeasibleRISAllocation`,
  `Papers.arxiv_2505_00658.IsTightRISAllocation`: Continuous RIS partitioning allocation factor
  constraints $\alpha^a_{u,r} \in [0, 1]$ with $\sum_{u \in \mathcal{U}_r} \alpha^a_{u,r} \le 1$
  (and $= 1$).
* `Papers.arxiv_2505_00658.allocatedElements`: Integer element allocation
  $K^a_{u,r} = \lceil \alpha^a_{u,r} K \rceil$ and subadditivity/exact-partition theorems.
* `Papers.arxiv_2505_00658.risReflectionCoeff`,
  `Papers.arxiv_2505_00658.risReflectionMatrix`: Unit-modulus RIS reflection coefficient
  $J_{r,k} = e^{j \theta^{(k)}_r}$ and unitary diagonal reflection matrix
  $\mathbf{\Theta}_r = \mathrm{diag}(J)$.
* `Papers.arxiv_2505_00658.largeScalePathLoss`,
  `Papers.arxiv_2505_00658.cascadedPathLoss`: Large-scale distance-dependent path loss
  $d^{-\tau / 2}$ and cascaded path loss $\Gamma_u = \tilde{G}_{u,r} \tilde{H}_{r,a}$.
* `Papers.arxiv_2505_00658.polarChannel`,
  `Papers.arxiv_2505_00658.cascadedElementChannel`,
  `Papers.arxiv_2505_00658.risCascadedGain`: Polar small-scale fading coefficients, per-element
  cascaded channel $h^{(k)}_{u,r,a} = g^{(k)}_{u,r} h^{(k)}_{r,a}$, and bilinear RIS cascaded gain
  $\mathbf{h}_{r,a} \mathbf{\Theta}_r \mathbf{g}_{u,r}$.
* `Papers.arxiv_2505_00658.ueReceivedComponent`,
  `Papers.arxiv_2505_00658.fullReceivedSignal`,
  `Papers.arxiv_2505_00658.simplifiedReceivedSignal`: Full and simplified received signals at
  UAV $a$ from cluster $\mathcal{U}_r$ via RIS $r$.
* `Papers.arxiv_2505_00658.cophasedPhase`,
  `Papers.arxiv_2505_00658.directAlignedPhase`,
  `Papers.arxiv_2505_00658.cophasedCascadedGain`: Optimal phase alignment nullifying cascade
  phases and maximizing the composite direct-plus-RIS channel amplitude.
* `Papers.arxiv_2505_00658.discretePhaseAngle`,
  `Papers.arxiv_2505_00658.discretePhaseCoeff`: Quantized $b$-bit RIS phase shifts with $2^b$
  uniform levels in $[0, 2\pi)$.
* `Papers.arxiv_2505_00658.exactSINR`,
  `Papers.arxiv_2505_00658.cophasedExactSINR`: Exact SINR and cophased exact SINR at UAV $a$.

## Source correspondence

* Section II-A (, lines 256–302): `upaElementCount`, `IsDenseNetwork`,
  `transmittingUE_card_le_sum`, `transmittingUE_card_le_mul`, `IsFeasibleRISAllocation`,
  `IsTightRISAllocation`, `allocatedElements`, `sum_allocatedElements_ge_total`,
  `sum_allocatedElements_eq_total_of_int`, `risReflectionCoeff`, `risReflectionMatrix`,
  `risReflectionMatrix_conjTranspose_mul_self`, `risReflectionMatrix_mul_conjTranspose_self`.
* Section II-B (, Equations (1)–(4), , , ,
  , lines 307–363): `largeScalePathLoss`, `cascadedPathLoss`,
  `polarChannel`, `cascadedElementChannel`, `risCascadedGain`, `risCascadedGain_eq_matrix_mul`,
  `ueReceivedComponent`, `fullReceivedSignal`, `fullReceivedSignal_split`,
  `risSignal_partition_decomp`, `alignedSubarray_eq_proportional`, `simplifiedReceivedSignal`,
  `fullReceivedSignal_eq_simplifiedReceivedSignal`.
* Section II-C (, Equations (5)–(7), , ,
  lines 364–395): `cophasedPhase`, `directAlignedPhase`, `cophasedCascadedGain`,
  `risCascadedGain_cophased`, `norm_risCascadedGain_le_cophasedCascadedGain`,
  `norm_direct_add_ris_le_aligned`, `norm_direct_add_ris_eq_aligned`, `discretePhaseAngle`,
  `discretePhaseCoeff`, `card_discretePhaseAngle`, `exactSINR`, `cophasedExactSINR`,
  `exactSINR_eq_cophasedExactSINR`.
* Section VI-A (line 816): `refDistancePathLoss_eq`.

## Statement Discrepancies and Repairs

1. In line 300, $K^a_{u,r} = \lceil \alpha^a_{u,r} K \rceil$ satisfies the ceiling subadditivity
   bound $\sum_{u \in \mathcal{U}_r} \lceil \alpha^a_{u,r} K \rceil \ge K$ when
   $\sum_{u \in \mathcal{U}_r} \alpha^a_{u,r} = 1$, with exact equality
   $\sum_{u \in \mathcal{U}_r} K^a_{u,r} = K$ holding whenever each $\alpha^a_{u,r} K$ is an
   integer (see `## Formalization Notes` §1 in `Papers/arxiv_2505_00658/README.md`).
2. In line 370, under the paper's polar convention $g^{(k)}_{i,r} = |g^{(k)}_{i,r}|
   e^{-j\phi^{(k)}_{i,r}}$ and $h^{(k)}_{r,a} = |h^{(k)}_{r,a}| e^{-j\psi^{(k)}_{r,a}}$
   (lines 311–312), the printed phase formula $\theta^{(r)}_{i,k} = \arg[h_{i,a}] -
   (\phi^{(k)}_{i,r} + \psi^{(k)}_{r,a})$ doubles the cascade phase rather than cancelling it;
   coherent alignment requires $\theta^{(k)}_{i,r} = \arg[h_{i,a}] + (\phi^{(k)}_{i,r} +
   \psi^{(k)}_{r,a})$ (`directAlignedPhase`, reducing to `cophasedPhase` when $\arg[h_{i,a}] = 0$;
   see `## Formalization Notes` §2 in `Papers/arxiv_2505_00658/README.md`).
-/

public section

namespace Papers.arxiv_2505_00658

/-! ### Network Model and RIS Virtual Partitioning -/

/-- Total number of passive reflecting elements $K = K_h \times K_v$ on a uniform planar array
(UPA) RIS with horizontal dimension $K_h$ and vertical dimension $K_v$. -/
def upaElementCount (K_h K_v : ℕ) : ℕ := K_h * K_v
/-- Definitional unfolding of `upaElementCount`. -/
@[simp]
theorem upaElementCount_def (K_h K_v : ℕ) : upaElementCount K_h K_v = K_h * K_v := by rfl
/-- Symmetry of the UPA element count under swapping horizontal and vertical array dimensions. -/
theorem upaElementCount_comm (K_h K_v : ℕ) :
    upaElementCount K_h K_v = upaElementCount K_v K_h := Nat.mul_comm K_h K_v
/-- A UPA RIS with positive horizontal and vertical dimensions has a strictly positive number of
reflecting elements. -/
theorem upaElementCount_pos {K_h K_v : ℕ} (hKh : 0 < K_h) (hKv : 0 < K_v) :
    0 < upaElementCount K_h K_v := Nat.mul_pos hKh hKv

/-- Dense network regime predicate $U > A R$, expressing that the number of user equipments $U$
strictly exceeds the product of the number of UAVs $A$ and the number of RISs $R$. -/
def IsDenseNetwork (U A R : ℕ) : Prop := A * R < U
/-- Definitional unfolding of `IsDenseNetwork`. -/
theorem isDenseNetwork_def (U A R : ℕ) : IsDenseNetwork U A R = (A * R < U) := by rfl
/-- Equivalence characterization of `IsDenseNetwork`. -/
@[simp]
theorem isDenseNetwork_iff (U A R : ℕ) : IsDenseNetwork U A R ↔ A * R < U := Iff.rfl

/-- The cardinality of the union of transmitting user equipments across all RIS clusters is at
most the sum of the individual cluster sizes. -/
theorem transmittingUE_card_le_sum {ι α : Type*} [DecidableEq α]
    (R_set : Finset ι) (U_cluster : ι → Finset α) :
    (R_set.biUnion U_cluster).card ≤ ∑ r ∈ R_set, (U_cluster r).card := Finset.card_biUnion_le

/-- When each RIS cluster has size at most $U_r$, the total number of scheduled transmitting user
equipments $|\mathcal{U}_t|$ across all RISs in `R_set` is at most $U_r \cdot |\mathcal{R}|$. -/
theorem transmittingUE_card_le_mul {ι α : Type*} [DecidableEq α]
    (R_set : Finset ι) (U_cluster : ι → Finset α) (U_r : ℕ)
    (hcard : ∀ r ∈ R_set, (U_cluster r).card ≤ U_r) :
    (R_set.biUnion U_cluster).card ≤ U_r * R_set.card := by
  calc (R_set.biUnion U_cluster).card ≤ ∑ r ∈ R_set, (U_cluster r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ R_set, U_r := Finset.sum_le_sum hcard
    _ = U_r * R_set.card := by simp [Nat.mul_comm]

/-- In a dense network with $U > A R$ and cluster size bound $U_r \le A$, the number of
simultaneously scheduled transmitting user equipments is strictly less than the total number of
user equipments $U$. -/
theorem transmittingUE_card_lt_total_of_dense {ι α : Type*} [DecidableEq α]
    (R_set : Finset ι) (U_cluster : ι → Finset α) (U A U_r : ℕ)
    (hcard : ∀ r ∈ R_set, (U_cluster r).card ≤ U_r)
    (hUr : U_r ≤ A) (hdense : IsDenseNetwork U A R_set.card) :
    (R_set.biUnion U_cluster).card < U :=
  lt_of_le_of_lt (le_trans (transmittingUE_card_le_mul R_set U_cluster U_r hcard)
    (Nat.mul_le_mul_right R_set.card hUr)) hdense

/-- Feasibility predicate for continuous RIS element allocation factors
$\alpha : \iota \to \mathbb{R}$ on a user cluster $\mathcal{U}_r$: each factor satisfies
$0 \le \alpha_u \le 1$ and the total allocated fraction satisfies
$\sum_{u \in \mathcal{U}_r} \alpha_u \le 1$. -/
def IsFeasibleRISAllocation {ι : Type*} (U_r : Finset ι) (α : ι → ℝ) : Prop :=
  (∀ u ∈ U_r, 0 ≤ α u ∧ α u ≤ 1) ∧ ∑ u ∈ U_r, α u ≤ 1
/-- Definitional unfolding of `IsFeasibleRISAllocation`. -/
theorem isFeasibleRISAllocation_def {ι : Type*} (U_r : Finset ι) (α : ι → ℝ) :
    IsFeasibleRISAllocation U_r α = ((∀ u ∈ U_r, 0 ≤ α u ∧ α u ≤ 1) ∧ ∑ u ∈ U_r, α u ≤ 1) := by
  rfl
/-- Equivalence characterization of `IsFeasibleRISAllocation`. -/
@[simp, grind =]
theorem isFeasibleRISAllocation_iff {ι : Type*} (U_r : Finset ι) (α : ι → ℝ) :
    IsFeasibleRISAllocation U_r α ↔ (∀ u ∈ U_r, 0 ≤ α u ∧ α u ≤ 1) ∧ ∑ u ∈ U_r, α u ≤ 1 := Iff.rfl
/-- Nonnegativity of an individual user's RIS allocation factor under `IsFeasibleRISAllocation`. -/
theorem IsFeasibleRISAllocation.nonneg {ι : Type*} {U_r : Finset ι} {α : ι → ℝ}
    (h : IsFeasibleRISAllocation U_r α) {u : ι} (hu : u ∈ U_r) : 0 ≤ α u := (h.1 u hu).1
/-- Upper bound $\alpha_u \le 1$ for an individual user's RIS allocation factor under
`IsFeasibleRISAllocation`. -/
theorem IsFeasibleRISAllocation.le_one {ι : Type*} {U_r : Finset ι} {α : ι → ℝ}
    (h : IsFeasibleRISAllocation U_r α) {u : ι} (hu : u ∈ U_r) : α u ≤ 1 := (h.1 u hu).2
/-- Budget bound $\sum_{u \in \mathcal{U}_r} \alpha_u \le 1$ under `IsFeasibleRISAllocation`. -/
theorem IsFeasibleRISAllocation.sum_le_one {ι : Type*} {U_r : Finset ι} {α : ι → ℝ}
    (h : IsFeasibleRISAllocation U_r α) : ∑ u ∈ U_r, α u ≤ 1 := h.2

/-- Full-utilization (tight) RIS allocation predicate on a cluster $\mathcal{U}_r$: each factor
satisfies $0 \le \alpha_u \le 1$ and the total allocated fraction equals $1$. -/
def IsTightRISAllocation {ι : Type*} (U_r : Finset ι) (α : ι → ℝ) : Prop :=
  (∀ u ∈ U_r, 0 ≤ α u ∧ α u ≤ 1) ∧ ∑ u ∈ U_r, α u = 1
/-- Definitional unfolding of `IsTightRISAllocation`. -/
theorem isTightRISAllocation_def {ι : Type*} (U_r : Finset ι) (α : ι → ℝ) :
    IsTightRISAllocation U_r α = ((∀ u ∈ U_r, 0 ≤ α u ∧ α u ≤ 1) ∧ ∑ u ∈ U_r, α u = 1) := by rfl
/-- Equivalence characterization of `IsTightRISAllocation`. -/
@[simp, grind =]
theorem isTightRISAllocation_iff {ι : Type*} (U_r : Finset ι) (α : ι → ℝ) :
    IsTightRISAllocation U_r α ↔ (∀ u ∈ U_r, 0 ≤ α u ∧ α u ≤ 1) ∧ ∑ u ∈ U_r, α u = 1 := Iff.rfl
/-- Every tight RIS allocation is a feasible RIS allocation. -/
theorem IsTightRISAllocation.isFeasibleRISAllocation {ι : Type*} {U_r : Finset ι} {α : ι → ℝ}
    (h : IsTightRISAllocation U_r α) : IsFeasibleRISAllocation U_r α := ⟨h.1, le_of_eq h.2⟩

/-- Equal partitioning $\alpha_u = 1 / |\mathcal{U}_r|$ on a nonempty cluster $\mathcal{U}_r$ forms
a tight RIS allocation. -/
theorem isTightRISAllocation_uniform {ι : Type*} {U_r : Finset ι} (hne : U_r.Nonempty) :
    IsTightRISAllocation U_r (fun _ ↦ 1 / (U_r.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (U_r.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard_ge_one : (1 : ℝ) ≤ (U_r.card : ℝ) := Nat.one_le_cast.mpr hne.card_pos
  refine ⟨fun _ _ ↦ ⟨by positivity, div_le_one_of_le₀ hcard_ge_one (le_of_lt hcard_pos)⟩, ?_⟩
  simp [ne_of_gt hcard_pos]

/-- Discrete number of RIS reflecting elements allocated to user equipment $u$ under continuous
allocation factor $\alpha_u$ on an RIS with $K$ total elements:
$K^a_{u,r} = \lceil \alpha_u K \rceil$. -/
noncomputable def allocatedElements (α_u : ℝ) (K : ℕ) : ℤ := ⌈α_u * (K : ℝ)⌉
/-- Definitional unfolding of `allocatedElements`. -/
theorem allocatedElements_def (α_u : ℝ) (K : ℕ) :
    allocatedElements α_u K = ⌈α_u * (K : ℝ)⌉ := by rfl
/-- Zero allocation factor yields zero allocated RIS elements. -/
@[simp]
theorem allocatedElements_zero (K : ℕ) : allocatedElements 0 K = 0 := by simp [allocatedElements]
/-- Full allocation factor $\alpha_u = 1$ yields all $K$ RIS elements. -/
@[simp]
theorem allocatedElements_one (K : ℕ) : allocatedElements 1 K = (K : ℤ) := by
  simp [allocatedElements]
/-- Nonnegativity of `allocatedElements` for $\alpha_u \ge 0$. -/
theorem allocatedElements_nonneg {α_u : ℝ} (hα : 0 ≤ α_u) (K : ℕ) :
    0 ≤ allocatedElements α_u K := Int.ceil_nonneg (mul_nonneg hα (Nat.cast_nonneg K))
/-- Upper bound `allocatedElements α_u K ≤ K` when $\alpha_u \le 1$. -/
theorem allocatedElements_le_total {α_u : ℝ} (hα : α_u ≤ 1) (K : ℕ) :
    allocatedElements α_u K ≤ (K : ℤ) := by
  rw [allocatedElements, Int.ceil_le]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) K]
/-- The integer ceiling `allocatedElements α_u K` is at least the continuous product
$\alpha_u K$. -/
theorem le_allocatedElements_mul (α_u : ℝ) (K : ℕ) :
    α_u * (K : ℝ) ≤ (allocatedElements α_u K : ℝ) := Int.le_ceil (α_u * (K : ℝ))

/-- By subadditivity of the ceiling operation, when the continuous allocation factors sum to $1$
over cluster $\mathcal{U}_r$, the sum of the ceiling-rounded element counts is at least $K$. -/
theorem sum_allocatedElements_ge_total {ι : Type*} (U_r : Finset ι) (α : ι → ℝ) (K : ℕ)
    (hsum : ∑ u ∈ U_r, α u = 1) : (K : ℤ) ≤ ∑ u ∈ U_r, allocatedElements (α u) K := by
  have hreal : ((K : ℤ) : ℝ) ≤ ((∑ u ∈ U_r, allocatedElements (α u) K : ℤ) : ℝ) := by
    calc ((K : ℤ) : ℝ) = (∑ u ∈ U_r, α u) * (K : ℝ) := by simp [hsum]
      _ = ∑ u ∈ U_r, α u * (K : ℝ) := Finset.sum_mul U_r α (K : ℝ)
      _ ≤ ∑ u ∈ U_r, (allocatedElements (α u) K : ℝ) :=
        Finset.sum_le_sum (fun u _ ↦ le_allocatedElements_mul (α u) K)
      _ = ((∑ u ∈ U_r, allocatedElements (α u) K : ℤ) : ℝ) := by push_cast; rfl
  exact_mod_cast hreal

/-- When each continuous product $\alpha_u K$ is an integer and $\sum_{u \in \mathcal{U}_r} \alpha_u
= 1$, the discrete element allocations partition the $K$ RIS elements exactly:
$\sum_{u \in \mathcal{U}_r} K^a_{u,r} = K$. -/
theorem sum_allocatedElements_eq_total_of_int {ι : Type*} (U_r : Finset ι) (α : ι → ℝ) (K : ℕ)
    (hsum : ∑ u ∈ U_r, α u = 1) (k_int : ι → ℤ)
    (hk : ∀ u ∈ U_r, α u * (K : ℝ) = (k_int u : ℝ)) :
    ∑ u ∈ U_r, allocatedElements (α u) K = (K : ℤ) := by
  have hterm : ∀ u ∈ U_r, allocatedElements (α u) K = k_int u := fun u hu ↦ by
    simp [allocatedElements, hk u hu]
  rw [Finset.sum_congr rfl hterm]
  have hreal : ((∑ u ∈ U_r, k_int u : ℤ) : ℝ) = ((K : ℤ) : ℝ) := by
    push_cast
    calc ∑ u ∈ U_r, (k_int u : ℝ) = ∑ u ∈ U_r, α u * (K : ℝ) :=
          Finset.sum_congr rfl (fun u hu ↦ (hk u hu).symm)
      _ = (∑ u ∈ U_r, α u) * (K : ℝ) := (Finset.sum_mul U_r α (K : ℝ)).symm
      _ = (K : ℝ) := by rw [hsum, one_mul]
  exact_mod_cast hreal

/-- Reflection coefficient $J_{r,k} = e^{j \theta}$ of a passive RIS reflecting element with phase
shift $\theta \in \mathbb{R}$. -/
noncomputable def risReflectionCoeff (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))
/-- Definitional unfolding of `risReflectionCoeff`. -/
theorem risReflectionCoeff_def (θ : ℝ) :
    risReflectionCoeff θ = Complex.exp (Complex.I * (θ : ℂ)) := by rfl
/-- At zero phase shift, the RIS reflection coefficient is $1$. -/
@[simp]
theorem risReflectionCoeff_zero : risReflectionCoeff 0 = 1 := by simp [risReflectionCoeff]
/-- Addition of phase shifts corresponds to multiplication of RIS reflection coefficients. -/
theorem risReflectionCoeff_add (θ₁ θ₂ : ℝ) :
    risReflectionCoeff (θ₁ + θ₂) = risReflectionCoeff θ₁ * risReflectionCoeff θ₂ := by
  rw [risReflectionCoeff, risReflectionCoeff, risReflectionCoeff, ← Complex.exp_add]
  push_cast; ring_nf
/-- Every passive RIS reflection coefficient has unit modulus $\|e^{j\theta}\| = 1$. -/
@[simp]
theorem norm_risReflectionCoeff (θ : ℝ) : ‖risReflectionCoeff θ‖ = 1 := by
  rw [risReflectionCoeff, mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
/-- Complex conjugate (star) of an RIS reflection coefficient has negated phase. -/
theorem star_risReflectionCoeff (θ : ℝ) :
    star (risReflectionCoeff θ) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [risReflectionCoeff, Complex.star_def, ← Complex.exp_conj]; simp
/-- Multiplying the conjugate of an RIS reflection coefficient by itself yields $1$. -/
theorem star_mul_risReflectionCoeff (θ : ℝ) :
    star (risReflectionCoeff θ) * risReflectionCoeff θ = 1 := by
  rw [star_risReflectionCoeff, risReflectionCoeff, ← Complex.exp_add]
  have h : -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]
/-- Multiplying an RIS reflection coefficient by its conjugate yields $1$. -/
theorem risReflectionCoeff_mul_star (θ : ℝ) :
    risReflectionCoeff θ * star (risReflectionCoeff θ) = 1 := by
  rw [mul_comm, star_mul_risReflectionCoeff]

/-- Diagonal RIS reflection matrix $\mathbf{\Theta}_r = \mathrm{diag}(e^{j\theta^{(1)}_r}, \dots,
e^{j\theta^{(K)}_r}) \in \mathbb{C}^{K \times K}$. -/
noncomputable def risReflectionMatrix {K : ℕ} (θ : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal (fun k ↦ risReflectionCoeff (θ k))
/-- Definitional unfolding of `risReflectionMatrix`. -/
theorem risReflectionMatrix_def {K : ℕ} (θ : Fin K → ℝ) :
    risReflectionMatrix θ = Matrix.diagonal (fun k ↦ risReflectionCoeff (θ k)) := by rfl
/-- Diagonal entry of `risReflectionMatrix`. -/
@[simp]
theorem risReflectionMatrix_apply_same {K : ℕ} (θ : Fin K → ℝ) (k : Fin K) :
    risReflectionMatrix θ k k = risReflectionCoeff (θ k) := by simp [risReflectionMatrix]
/-- Off-diagonal entries of `risReflectionMatrix` vanish. -/
theorem risReflectionMatrix_apply_ne {K : ℕ} (θ : Fin K → ℝ) {k l : Fin K} (h : k ≠ l) :
    risReflectionMatrix θ k l = 0 := by simp [risReflectionMatrix, h]
/-- The conjugate transpose of `risReflectionMatrix` is the diagonal matrix of conjugated reflection
coefficients. -/
theorem risReflectionMatrix_conjTranspose {K : ℕ} (θ : Fin K → ℝ) :
    (risReflectionMatrix θ).conjTranspose =
      Matrix.diagonal (fun k ↦ star (risReflectionCoeff (θ k))) := by
  rw [risReflectionMatrix, Matrix.diagonal_conjTranspose]; rfl
/-- The RIS reflection matrix $\mathbf{\Theta}_r$ is unitary:
$\mathbf{\Theta}_r^{\mathrm{H}} \mathbf{\Theta}_r = \mathbf{I}_K$. -/
@[simp]
theorem risReflectionMatrix_conjTranspose_mul_self {K : ℕ} (θ : Fin K → ℝ) :
    (risReflectionMatrix θ).conjTranspose * risReflectionMatrix θ = 1 := by
  rw [risReflectionMatrix_conjTranspose, risReflectionMatrix, Matrix.diagonal_mul_diagonal]
  simp only [star_mul_risReflectionCoeff, Matrix.diagonal_one]
/-- The RIS reflection matrix $\mathbf{\Theta}_r$ satisfies
$\mathbf{\Theta}_r \mathbf{\Theta}_r^{\mathrm{H}} = \mathbf{I}_K$. -/
@[simp]
theorem risReflectionMatrix_mul_conjTranspose_self {K : ℕ} (θ : Fin K → ℝ) :
    risReflectionMatrix θ * (risReflectionMatrix θ).conjTranspose = 1 := by
  rw [risReflectionMatrix_conjTranspose, risReflectionMatrix, Matrix.diagonal_mul_diagonal]
  simp only [risReflectionCoeff_mul_star, Matrix.diagonal_one]

/-! ### Channel Models and Signal Reception -/

/-- Large-scale distance-dependent path-loss amplitude factor $d^{-\tau / 2}$ for link distance $d$
and path-loss exponent $\tau$. -/
noncomputable def largeScalePathLoss (d τ : ℝ) : ℝ := d ^ (-τ / 2)
/-- Definitional unfolding of `largeScalePathLoss`. -/
theorem largeScalePathLoss_def (d τ : ℝ) : largeScalePathLoss d τ = d ^ (-τ / 2) := by rfl
/-- Strict positivity of the large-scale path loss for strictly positive link distance $d > 0$. -/
theorem largeScalePathLoss_pos {d : ℝ} (hd : 0 < d) (τ : ℝ) :
    0 < largeScalePathLoss d τ := Real.rpow_pos_of_pos hd (-τ / 2)
/-- Nonnegativity of the large-scale path loss for nonnegative link distance $d \ge 0$. -/
theorem largeScalePathLoss_nonneg {d : ℝ} (hd : 0 ≤ d) (τ : ℝ) :
    0 ≤ largeScalePathLoss d τ := Real.rpow_nonneg hd (-τ / 2)
/-- At unit reference distance $d = 1$, the large-scale path loss equals $1$. -/
@[simp]
theorem largeScalePathLoss_one (τ : ℝ) : largeScalePathLoss 1 τ = 1 := by simp [largeScalePathLoss]

/-- Cascaded large-scale path-loss factor $\Gamma_u = \tilde{G}_{u,r} \tilde{H}_{r,a}$ for the
$\mathrm{UE}_u \to \mathrm{RIS}_r \to \mathrm{UAV}_a$ link. -/
def cascadedPathLoss (G_tilde H_tilde : ℝ) : ℝ := G_tilde * H_tilde
/-- Definitional unfolding of `cascadedPathLoss`. -/
@[simp]
theorem cascadedPathLoss_def (G_tilde H_tilde : ℝ) :
    cascadedPathLoss G_tilde H_tilde = G_tilde * H_tilde := by rfl
/-- Strict positivity of the cascaded path loss when both hop path-loss factors are positive. -/
theorem cascadedPathLoss_pos {G_tilde H_tilde : ℝ} (hG : 0 < G_tilde) (hH : 0 < H_tilde) :
    0 < cascadedPathLoss G_tilde H_tilde := mul_pos hG hH
/-- The cascaded large-scale path loss of two hops with distances $d_{u,r}, d_{r,a} > 0$ and common
path-loss exponent $\tau$ equals $(d_{u,r} d_{r,a})^{-\tau / 2}$. -/
theorem cascadedPathLoss_largeScalePathLoss {d_ur d_ra : ℝ}
    (hd₁ : 0 < d_ur) (hd₂ : 0 < d_ra) (τ : ℝ) :
    cascadedPathLoss (largeScalePathLoss d_ur τ) (largeScalePathLoss d_ra τ) =
      (d_ur * d_ra) ^ (-τ / 2) := by
  rw [cascadedPathLoss, largeScalePathLoss, largeScalePathLoss,
    ← Real.mul_rpow (le_of_lt hd₁) (le_of_lt hd₂)]
/-- Reference-distance path-loss model $\sqrt{\beta_0 / d^2}$ coincides with
$\sqrt{\beta_0} \cdot \mathrm{largeScalePathLoss}(d, 2)$ for $\beta_0 \ge 0$ and $d > 0$. -/
theorem refDistancePathLoss_eq {β₀ d : ℝ} (hβ : 0 ≤ β₀) (hd : 0 < d) :
    √(β₀ / d ^ 2) = √β₀ * largeScalePathLoss d 2 := by
  rw [Real.sqrt_div hβ, Real.sqrt_sq (le_of_lt hd), largeScalePathLoss]
  have hexp : (-2 / 2 : ℝ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, div_eq_mul_inv]

/-- Polar representation $|c| e^{-j \phi}$ of a small-scale fading channel coefficient with real
amplitude `amp` and phase `phase`. -/
noncomputable def polarChannel (amp phase : ℝ) : ℂ :=
  (amp : ℂ) * Complex.exp (-Complex.I * (phase : ℂ))
/-- Definitional unfolding of `polarChannel`. -/
theorem polarChannel_def (amp phase : ℝ) :
    polarChannel amp phase = (amp : ℂ) * Complex.exp (-Complex.I * (phase : ℂ)) := by rfl
/-- The norm of `polarChannel amp phase` equals $|amp|$. -/
@[simp]
theorem norm_polarChannel (amp phase : ℝ) : ‖polarChannel amp phase‖ = |amp| := by
  rw [polarChannel, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : -Complex.I * (phase : ℂ) = ((-phase : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
/-- When `0 ≤ amp`, the norm of `polarChannel amp phase` equals `amp`. -/
theorem norm_polarChannel_of_nonneg {amp : ℝ} (hamp : 0 ≤ amp) (phase : ℝ) :
    ‖polarChannel amp phase‖ = amp := by rw [norm_polarChannel, abs_of_nonneg hamp]

/-- Single-element cascaded channel coefficient $h^{(k)}_{u,r,a} = g^{(k)}_{u,r} h^{(k)}_{r,a}$
through the $k$-th element of RIS $r$. -/
def cascadedElementChannel (g h : ℂ) : ℂ := g * h

/-- Definitional unfolding of `cascadedElementChannel`. -/
theorem cascadedElementChannel_def (g h : ℂ) : cascadedElementChannel g h = g * h := by rfl

/-- The single-element cascaded channel of two polar channels multiplies their amplitudes and adds
their phases. -/
theorem cascadedElementChannel_polarChannel (amp_g φ amp_h ψ : ℝ) :
    cascadedElementChannel (polarChannel amp_g φ) (polarChannel amp_h ψ) =
      polarChannel (amp_g * amp_h) (φ + ψ) := by
  rw [cascadedElementChannel, polarChannel, polarChannel, polarChannel]
  have hmul : (amp_g : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
      ((amp_h : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ))) = ((amp_g : ℂ) * (amp_h : ℂ)) *
      (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (ψ : ℂ))) := by ring
  rw [hmul, ← Complex.exp_add]; push_cast; ring_nf

/-- Norm of the single-element cascaded channel of two polar channels. -/
@[simp]
theorem norm_cascadedElementChannel_polarChannel (amp_g φ amp_h ψ : ℝ) :
    ‖cascadedElementChannel (polarChannel amp_g φ) (polarChannel amp_h ψ)‖ = |amp_g| * |amp_h| := by
  rw [cascadedElementChannel_polarChannel, norm_polarChannel, abs_mul]

/-- Effective RIS cascaded channel gain
$\mathbf{h}_{r,a} \mathbf{\Theta}_r \mathbf{g}_{u,r} =
\sum_{k=1}^K g^{(k)}_{u,r} h^{(k)}_{r,a} e^{j \theta^{(k)}_r}$. -/
noncomputable def risCascadedGain {K : ℕ} (g h : Fin K → ℂ) (θ : Fin K → ℝ) : ℂ :=
  ∑ k : Fin K, g k * h k * risReflectionCoeff (θ k)
/-- Definitional unfolding of `risCascadedGain`. -/
@[simp]
theorem risCascadedGain_def {K : ℕ} (g h : Fin K → ℂ) (θ : Fin K → ℝ) :
    risCascadedGain g h θ = ∑ k : Fin K, g k * h k * risReflectionCoeff (θ k) := by rfl
/-- Representation of `risCascadedGain` in terms of `cascadedElementChannel`. -/
theorem risCascadedGain_eq_sum_cascadedElement {K : ℕ} (g h : Fin K → ℂ) (θ : Fin K → ℝ) :
    risCascadedGain g h θ =
      ∑ k : Fin K, cascadedElementChannel (g k) (h k) * risReflectionCoeff (θ k) := by rfl
/-- Matrix bilinear-form identity: the $1 \times 1$ matrix product
$\mathbf{h}_{r,a} \mathbf{\Theta}_r \mathbf{g}_{u,r}$ equals `risCascadedGain g h θ`. -/
theorem risCascadedGain_eq_matrix_mul {K : ℕ} (g h : Fin K → ℂ) (θ : Fin K → ℝ) :
    ((Matrix.of fun (_ : Unit) k ↦ h k) * risReflectionMatrix θ *
      (Matrix.of fun k (_ : Unit) ↦ g k)) () () = risCascadedGain g h θ := by
  simp only [risReflectionMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
    risCascadedGain]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- Signal component $y_u$ received at UAV $a$ from user equipment $u \in \mathcal{U}_r$, combining
the direct link $\sqrt{\tilde{G}_{u,a}} h_{u,a}$, the aligned RIS $r$ link
$\sqrt{\tilde{G}_{u,r} \tilde{H}_{r,a}} \mathbf{h}_{r,a} \mathbf{\Theta}_r \mathbf{g}_{u,r}$, and
the cross-RIS reflections over $r' \in \mathcal{R} \setminus \{r\}$, scaled by $\sqrt{p} s_u$. -/
noncomputable def ueReceivedComponent {ρ : Type*} [DecidableEq ρ] {K : ℕ}
    (R_set : Finset ρ) (r : ρ) (G_ua : ℝ) (h_ua : ℂ) (G_ur H_ra : ρ → ℝ)
    (g h : ρ → Fin K → ℂ) (θ : ρ → Fin K → ℝ) (p : ℝ) (s_u : ℂ) : ℂ :=
  ((√G_ua : ℂ) * h_ua + (√(G_ur r * H_ra r) : ℂ) * risCascadedGain (g r) (h r) (θ r) +
    ∑ r' ∈ R_set.erase r,
      (√(G_ur r' * H_ra r') : ℂ) * risCascadedGain (g r') (h r') (θ r')) * (√p : ℂ) * s_u
/-- Definitional unfolding of `ueReceivedComponent`. -/
theorem ueReceivedComponent_def {ρ : Type*} [DecidableEq ρ] {K : ℕ}
    (R_set : Finset ρ) (r : ρ) (G_ua : ℝ) (h_ua : ℂ) (G_ur H_ra : ρ → ℝ)
    (g h : ρ → Fin K → ℂ) (θ : ρ → Fin K → ℝ) (p : ℝ) (s_u : ℂ) :
    ueReceivedComponent R_set r G_ua h_ua G_ur H_ra g h θ p s_u =
      ((√G_ua : ℂ) * h_ua + (√(G_ur r * H_ra r) : ℂ) * risCascadedGain (g r) (h r) (θ r) +
        ∑ r' ∈ R_set.erase r,
          (√(G_ur r' * H_ra r') : ℂ) * risCascadedGain (g r') (h r') (θ r')) *
        (√p : ℂ) * s_u := by rfl

/-- Total signal $y^{(r)}_a = \sum_{u \in \mathcal{U}_r} y_u + \zeta_a$ received at UAV $a$ from
cluster $\mathcal{U}_r$ with additive white Gaussian noise $\zeta_a$. -/
def fullReceivedSignal {ι : Type*} (U_r : Finset ι) (y : ι → ℂ) (ζ_a : ℂ) : ℂ :=
  (∑ u ∈ U_r, y u) + ζ_a
/-- Definitional unfolding of `fullReceivedSignal`. -/
@[simp]
theorem fullReceivedSignal_def {ι : Type*} (U_r : Finset ι) (y : ι → ℂ) (ζ_a : ℂ) :
    fullReceivedSignal U_r y ζ_a = (∑ u ∈ U_r, y u) + ζ_a := by rfl
/-- Decomposition of the total received signal $y^{(r)}_a$ at UAV $a$ into the desired signal $y_u$
from user $u \in \mathcal{U}_r$, intra-cluster NOMA interference
$\sum_{u' \in \mathcal{U}_r, u' \neq u} y_{u'}$, and AWGN $\zeta_a$. -/
theorem fullReceivedSignal_split {ι : Type*} [DecidableEq ι] {U_r : Finset ι} {u : ι}
    (hu : u ∈ U_r) (y : ι → ℂ) (ζ_a : ℂ) :
    fullReceivedSignal U_r y ζ_a = y u + (∑ u' ∈ U_r.erase u, y u') + ζ_a := by
  rw [fullReceivedSignal, ← Finset.add_sum_erase U_r y hu]
/-- Decomposition of the RIS-reflected signal across a virtual partition $\{P_{u'}\}_{u' \in
\mathcal{U}_r}$ of the $K$ reflecting elements into the aligned sub-array portion $P_u$ dedicated to
user $u$ and the non-aligned sub-array portions $\bigcup_{u' \neq u} P_{u'}$ configured for the
other users in $\mathcal{U}_r$. -/
theorem risSignal_partition_decomp {ι : Type*} [DecidableEq ι] {K : ℕ}
    {U_r : Finset ι} {u : ι} (hu : u ∈ U_r) (P : ι → Finset (Fin K))
    (hcov : U_r.biUnion P = Finset.univ) (hdisj : (U_r : Set ι).PairwiseDisjoint P)
    (Γ_u : ℝ) (h_ura : Fin K → ℂ) (θ : Fin K → ℝ) :
    (√Γ_u : ℂ) * (∑ k : Fin K, h_ura k * risReflectionCoeff (θ k)) =
      (√Γ_u : ℂ) * (∑ k ∈ P u, h_ura k * risReflectionCoeff (θ k)) +
      (√Γ_u : ℂ) * (∑ u' ∈ U_r.erase u, ∑ k ∈ P u', h_ura k * risReflectionCoeff (θ k)) := by
  rw [← mul_add, ← hcov, Finset.sum_biUnion hdisj,
    ← Finset.add_sum_erase U_r (fun u' ↦ ∑ k ∈ P u', h_ura k * risReflectionCoeff (θ k)) hu]
/-- Proportional sub-array representation: when the sum over the allocated sub-array $P_u$ of size
$K^a_{u,r} = \lceil \alpha^a_{u,r} K \rceil$ equals the fraction $\alpha^a_{u,r}$ of the full-array
cophased sum, the aligned RIS signal term equals
$\sqrt{\Gamma_u} \alpha^a_{u,r} \sum_{k=1}^K h^{(k)}_{u,r,a} e^{j \theta^{(k)}_{u,r}}$. -/
theorem alignedSubarray_eq_proportional {K : ℕ} (P_u : Finset (Fin K))
    (Γ_u α_u : ℝ) (h_ura : Fin K → ℂ) (θ_u : Fin K → ℝ)
    (hprop : ∑ k ∈ P_u, h_ura k * risReflectionCoeff (θ_u k) =
      (α_u : ℂ) * ∑ k : Fin K, h_ura k * risReflectionCoeff (θ_u k)) :
    (√Γ_u : ℂ) * (∑ k ∈ P_u, h_ura k * risReflectionCoeff (θ_u k)) =
      (√Γ_u : ℂ) * (α_u : ℂ) * ∑ k : Fin K, h_ura k * risReflectionCoeff (θ_u k) := by
  rw [hprop, mul_assoc]

/-- Simplified received signal $y^{(r)}_a(\boldsymbol{\alpha}_r)$ at UAV $a$ obtained by retaining
the direct links and the aligned RIS partitions while neglecting cross-RIS and non-aligned intra-RIS
reflections. -/
noncomputable def simplifiedReceivedSignal {ι : Type*} {K : ℕ}
    (U_r : Finset ι) (G_ua Γ : ι → ℝ) (h_ua : ι → ℂ) (α : ι → ℝ)
    (g h : ι → Fin K → ℂ) (θ : ι → Fin K → ℝ) (p : ℝ) (s : ι → ℂ) (ζ_a : ℂ) : ℂ :=
  (∑ u ∈ U_r, (((√(G_ua u) : ℂ) * h_ua u +
    (α u : ℂ) * (√(Γ u) : ℂ) * risCascadedGain (g u) (h u) (θ u)) * s u * (√p : ℂ))) + ζ_a
/-- Definitional unfolding of `simplifiedReceivedSignal`. -/
theorem simplifiedReceivedSignal_def {ι : Type*} {K : ℕ}
    (U_r : Finset ι) (G_ua Γ : ι → ℝ) (h_ua : ι → ℂ) (α : ι → ℝ)
    (g h : ι → Fin K → ℂ) (θ : ι → Fin K → ℝ) (p : ℝ) (s : ι → ℂ) (ζ_a : ℂ) :
    simplifiedReceivedSignal U_r G_ua Γ h_ua α g h θ p s ζ_a =
      (∑ u ∈ U_r, (((√(G_ua u) : ℂ) * h_ua u +
        (α u : ℂ) * (√(Γ u) : ℂ) * risCascadedGain (g u) (h u) (θ u)) *
        s u * (√p : ℂ))) + ζ_a := by rfl
/-- Reduction from the full received signal model to `simplifiedReceivedSignal` when cross-RIS
reflections vanish and each user's RIS reflection is given by its aligned partition share
$\alpha^a_{u,r} \sqrt{\Gamma_u} \mathbf{h}_{r,a} \mathbf{\Theta}_r \mathbf{g}_{u,r}$. -/
theorem fullReceivedSignal_eq_simplifiedReceivedSignal
    {ι ρ : Type*} [DecidableEq ρ] {K : ℕ} (U_r : Finset ι) (R_set : Finset ρ) (r : ρ)
    (G_ua : ι → ℝ) (h_ua : ι → ℂ) (G_ur : ι → ρ → ℝ) (H_ra : ρ → ℝ)
    (α : ι → ℝ) (g_full h_full : ι → ρ → Fin K → ℂ) (θ_full : ι → ρ → Fin K → ℝ)
    (g h : ι → Fin K → ℂ) (θ : ι → Fin K → ℝ) (p : ℝ) (s : ι → ℂ) (ζ_a : ℂ)
    (hcross : ∀ u ∈ U_r, ∑ r' ∈ R_set.erase r,
      (√(G_ur u r' * H_ra r') : ℂ) *
        risCascadedGain (g_full u r') (h_full u r') (θ_full u r') = 0)
    (halign : ∀ u ∈ U_r,
      (√(G_ur u r * H_ra r) : ℂ) * risCascadedGain (g_full u r) (h_full u r) (θ_full u r) =
        (α u : ℂ) * (√(G_ur u r * H_ra r) : ℂ) * risCascadedGain (g u) (h u) (θ u)) :
    fullReceivedSignal U_r
      (fun u ↦ ueReceivedComponent R_set r (G_ua u) (h_ua u) (G_ur u) H_ra
        (g_full u) (h_full u) (θ_full u) p (s u)) ζ_a =
    simplifiedReceivedSignal U_r G_ua (fun u ↦ cascadedPathLoss (G_ur u r) (H_ra r))
      h_ua α g h θ p s ζ_a := by
  simp only [fullReceivedSignal, simplifiedReceivedSignal, ueReceivedComponent, cascadedPathLoss]
  congr 1
  refine Finset.sum_congr rfl (fun u hu ↦ ?_)
  rw [hcross u hu, halign u hu, add_zero]; ring

/-! ### Optimal and Discrete RIS Phase Shifts -/

/-- Optimal cophasing phase shift $\theta^{(k)}_{i,r} = \phi^{(k)}_{i,r} + \psi^{(k)}_{r,a}$ that
cancels the cascaded small-scale channel phase $-(\phi^{(k)}_{i,r} + \psi^{(k)}_{r,a})$. -/
def cophasedPhase (φ ψ : ℝ) : ℝ := φ + ψ
/-- Definitional unfolding of `cophasedPhase`. -/
@[simp]
theorem cophasedPhase_def (φ ψ : ℝ) : cophasedPhase φ ψ = φ + ψ := by rfl
/-- Phase shift $\theta^{(k)}_{i,r} = \theta_{\mathrm{direct}} + \phi^{(k)}_{i,r} +
\psi^{(k)}_{r,a}$ that aligns the $k$-th RIS element with both the cascaded phase and the
direct-link phase $\theta_{\mathrm{direct}} = \arg(h_{i,a})$. -/
def directAlignedPhase (θ_direct φ ψ : ℝ) : ℝ := θ_direct + φ + ψ
/-- Definitional unfolding of `directAlignedPhase`. -/
@[simp]
theorem directAlignedPhase_def (θ_direct φ ψ : ℝ) :
    directAlignedPhase θ_direct φ ψ = θ_direct + φ + ψ := by rfl
/-- Cophased cascaded amplitude sum $H_i = \sum_{k=1}^K |g^{(k)}_{i,r}| |h^{(k)}_{r,a}|$. -/
def cophasedCascadedGain {K : ℕ} (amp_g amp_h : Fin K → ℝ) : ℝ := ∑ k : Fin K, amp_g k * amp_h k
/-- Definitional unfolding of `cophasedCascadedGain`. -/
@[simp]
theorem cophasedCascadedGain_def {K : ℕ} (amp_g amp_h : Fin K → ℝ) :
    cophasedCascadedGain amp_g amp_h = ∑ k : Fin K, amp_g k * amp_h k := by rfl
/-- Nonnegativity of `cophasedCascadedGain` when all channel amplitudes are nonnegative. -/
theorem cophasedCascadedGain_nonneg {K : ℕ} {amp_g amp_h : Fin K → ℝ}
    (hg : ∀ k, 0 ≤ amp_g k) (hh : ∀ k, 0 ≤ amp_h k) :
    0 ≤ cophasedCascadedGain amp_g amp_h :=
  Finset.sum_nonneg (fun k _ ↦ mul_nonneg (hg k) (hh k))
/-- Single-element phase cancellation: cophasing the $k$-th RIS reflection coefficient with
$\phi + \psi$ cancels the polar channel phases and leaves the real amplitude product
$\mathrm{amp}_g \cdot \mathrm{amp}_h$. -/
theorem polarChannel_mul_cophased (amp_g φ amp_h ψ : ℝ) :
    polarChannel amp_g φ * polarChannel amp_h ψ * risReflectionCoeff (cophasedPhase φ ψ) =
      ((amp_g * amp_h : ℝ) : ℂ) := by
  have h1 := cascadedElementChannel_polarChannel amp_g φ amp_h ψ
  rw [cascadedElementChannel] at h1
  rw [h1, polarChannel, risReflectionCoeff, cophasedPhase, mul_assoc, ← Complex.exp_add]
  have hexp : -Complex.I * ((φ + ψ : ℝ) : ℂ) + Complex.I * ((φ + ψ : ℝ) : ℂ) = 0 := by ring
  rw [hexp, Complex.exp_zero, mul_one]
/-- Single-element direct-link alignment: setting the $k$-th RIS phase shift to
`directAlignedPhase θ_d φ ψ` aligns the reflected element channel with $e^{j \theta_d}$. -/
theorem polarChannel_mul_directAligned (θ_d amp_g φ amp_h ψ : ℝ) :
    polarChannel amp_g φ * polarChannel amp_h ψ *
      risReflectionCoeff (directAlignedPhase θ_d φ ψ) =
      ((amp_g * amp_h : ℝ) : ℂ) * Complex.exp (Complex.I * (θ_d : ℂ)) := by
  have hsplit : directAlignedPhase θ_d φ ψ = cophasedPhase φ ψ + θ_d := by
    simp [directAlignedPhase, cophasedPhase]; ring
  rw [hsplit, risReflectionCoeff_add, ← mul_assoc, polarChannel_mul_cophased, risReflectionCoeff]
/-- Under cophased RIS phase shifts $\theta^{(k)}_{i,r} = \phi^{(k)}_{i,r} + \psi^{(k)}_{r,a}$, the
complex cascaded RIS channel sum reduces to the real amplitude sum
$H_i = \sum_{k=1}^K |g^{(k)}_{i,r}| |h^{(k)}_{r,a}|$. -/
theorem risCascadedGain_cophased {K : ℕ} (amp_g amp_h φ ψ : Fin K → ℝ) :
    risCascadedGain (fun k ↦ polarChannel (amp_g k) (φ k))
      (fun k ↦ polarChannel (amp_h k) (ψ k)) (fun k ↦ cophasedPhase (φ k) (ψ k)) =
      (cophasedCascadedGain amp_g amp_h : ℂ) := by
  simp only [risCascadedGain, cophasedCascadedGain, polarChannel_mul_cophased]; push_cast; rfl
/-- Under direct-link-aligned phase shifts $\theta^{(k)}_{i,r} = \theta_d + \phi^{(k)}_{i,r} +
\psi^{(k)}_{r,a}$, the cascaded RIS channel gain equals $H_i e^{j \theta_d}$. -/
theorem risCascadedGain_directAligned {K : ℕ} (θ_d : ℝ) (amp_g amp_h φ ψ : Fin K → ℝ) :
    risCascadedGain (fun k ↦ polarChannel (amp_g k) (φ k))
      (fun k ↦ polarChannel (amp_h k) (ψ k)) (fun k ↦ directAlignedPhase θ_d (φ k) (ψ k)) =
      (cophasedCascadedGain amp_g amp_h : ℂ) * Complex.exp (Complex.I * (θ_d : ℂ)) := by
  simp only [risCascadedGain, cophasedCascadedGain, polarChannel_mul_directAligned,
    ← Finset.sum_mul]
  push_cast; rfl
/-- Global optimality of cophased RIS phase shifts: for any phase vector $\theta \in \mathbb{R}^K$
and nonnegative channel amplitudes, the modulus of `risCascadedGain` is bounded above by
`cophasedCascadedGain amp_g amp_h`. -/
theorem norm_risCascadedGain_le_cophasedCascadedGain {K : ℕ}
    (amp_g amp_h φ ψ θ : Fin K → ℝ) (hg : ∀ k, 0 ≤ amp_g k) (hh : ∀ k, 0 ≤ amp_h k) :
    ‖risCascadedGain (fun k ↦ polarChannel (amp_g k) (φ k))
      (fun k ↦ polarChannel (amp_h k) (ψ k)) θ‖ ≤ cophasedCascadedGain amp_g amp_h := by
  rw [risCascadedGain, cophasedCascadedGain]
  calc ‖∑ k : Fin K, polarChannel (amp_g k) (φ k) * polarChannel (amp_h k) (ψ k) *
        risReflectionCoeff (θ k)‖ ≤
      ∑ k : Fin K, ‖polarChannel (amp_g k) (φ k) * polarChannel (amp_h k) (ψ k) *
        risReflectionCoeff (θ k)‖ := norm_sum_le _ _
    _ = ∑ k : Fin K, amp_g k * amp_h k := Finset.sum_congr rfl (fun k _ ↦ by
      rw [norm_mul, norm_mul, norm_risReflectionCoeff, mul_one,
        norm_polarChannel_of_nonneg (hg k), norm_polarChannel_of_nonneg (hh k)])
/-- The cophased phase shift achieves the maximum cascaded channel modulus
`cophasedCascadedGain amp_g amp_h`. -/
theorem norm_risCascadedGain_cophased {K : ℕ}
    (amp_g amp_h φ ψ : Fin K → ℝ) (hg : ∀ k, 0 ≤ amp_g k) (hh : ∀ k, 0 ≤ amp_h k) :
    ‖risCascadedGain (fun k ↦ polarChannel (amp_g k) (φ k))
      (fun k ↦ polarChannel (amp_h k) (ψ k)) (fun k ↦ cophasedPhase (φ k) (ψ k))‖ =
      cophasedCascadedGain amp_g amp_h := by
  rw [risCascadedGain_cophased, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (cophasedCascadedGain_nonneg hg hh)]
/-- Triangle-inequality upper bound on the combined direct-plus-RIS channel amplitude for arbitrary
RIS phase shifts $\theta$. -/
theorem norm_direct_add_ris_le_aligned {K : ℕ}
    (G_ua Γ_u α_u amp_d θ_d : ℝ) (amp_g amp_h φ ψ θ : Fin K → ℝ)
    (hα : 0 ≤ α_u) (hd : 0 ≤ amp_d) (hg : ∀ k, 0 ≤ amp_g k) (hh : ∀ k, 0 ≤ amp_h k) :
    ‖(√G_ua : ℂ) * ((amp_d : ℂ) * Complex.exp (Complex.I * (θ_d : ℂ))) +
      ((α_u * √Γ_u : ℝ) : ℂ) * risCascadedGain
        (fun k ↦ polarChannel (amp_g k) (φ k))
        (fun k ↦ polarChannel (amp_h k) (ψ k)) θ‖ ≤
      √G_ua * amp_d + α_u * √Γ_u * cophasedCascadedGain amp_g amp_h := by
  have h1 : ‖(√G_ua : ℂ) * ((amp_d : ℂ) * Complex.exp (Complex.I * (θ_d : ℂ)))‖ =
      √G_ua * amp_d := by
    rw [norm_mul, norm_mul, mul_comm Complex.I (θ_d : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg G_ua), abs_of_nonneg hd]
  have h2 : ‖((α_u * √Γ_u : ℝ) : ℂ) * risCascadedGain
        (fun k ↦ polarChannel (amp_g k) (φ k)) (fun k ↦ polarChannel (amp_h k) (ψ k)) θ‖ ≤
      α_u * √Γ_u * cophasedCascadedGain amp_g amp_h := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hα (Real.sqrt_nonneg Γ_u))]
    exact mul_le_mul_of_nonneg_left
      (norm_risCascadedGain_le_cophasedCascadedGain amp_g amp_h φ ψ θ hg hh)
      (mul_nonneg hα (Real.sqrt_nonneg Γ_u))
  have htri := norm_add_le ((√G_ua : ℂ) * ((amp_d : ℂ) * Complex.exp (Complex.I * (θ_d : ℂ))))
    (((α_u * √Γ_u : ℝ) : ℂ) * risCascadedGain
      (fun k ↦ polarChannel (amp_g k) (φ k)) (fun k ↦ polarChannel (amp_h k) (ψ k)) θ)
  linarith
/-- Direct-link-aligned RIS phase shifts achieve the maximum combined direct-plus-RIS channel
amplitude $\sqrt{\tilde{G}_{u,a}} |h_{u,a}| + \alpha_u \sqrt{\Gamma_u} H_u$. -/
theorem norm_direct_add_ris_eq_aligned {K : ℕ}
    (G_ua Γ_u α_u amp_d θ_d : ℝ) (amp_g amp_h φ ψ : Fin K → ℝ)
    (hα : 0 ≤ α_u) (hd : 0 ≤ amp_d) (hg : ∀ k, 0 ≤ amp_g k) (hh : ∀ k, 0 ≤ amp_h k) :
    ‖(√G_ua : ℂ) * ((amp_d : ℂ) * Complex.exp (Complex.I * (θ_d : ℂ))) +
      ((α_u * √Γ_u : ℝ) : ℂ) * risCascadedGain
        (fun k ↦ polarChannel (amp_g k) (φ k)) (fun k ↦ polarChannel (amp_h k) (ψ k))
        (fun k ↦ directAlignedPhase θ_d (φ k) (ψ k))‖ =
      √G_ua * amp_d + α_u * √Γ_u * cophasedCascadedGain amp_g amp_h := by
  rw [risCascadedGain_directAligned]
  have hfactor :
      (√G_ua : ℂ) * ((amp_d : ℂ) * Complex.exp (Complex.I * (θ_d : ℂ))) +
        ((α_u * √Γ_u : ℝ) : ℂ) *
          ((cophasedCascadedGain amp_g amp_h : ℂ) * Complex.exp (Complex.I * (θ_d : ℂ))) =
      (((√G_ua * amp_d + α_u * √Γ_u * cophasedCascadedGain amp_g amp_h : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ_d : ℂ))) := by push_cast; ring
  rw [hfactor, norm_mul, mul_comm Complex.I (θ_d : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact add_nonneg (mul_nonneg (Real.sqrt_nonneg G_ua) hd)
    (mul_nonneg (mul_nonneg hα (Real.sqrt_nonneg Γ_u)) (cophasedCascadedGain_nonneg hg hh))

/-- Quantized phase-shift angle $2\pi c / 2^b$ for bit resolution $b$ and discrete index $c$. -/
noncomputable def discretePhaseAngle (b c : ℕ) : ℝ := 2 * Real.pi * (c : ℝ) / (2 ^ b : ℝ)
/-- Definitional unfolding of `discretePhaseAngle`. -/
@[simp]
theorem discretePhaseAngle_def (b c : ℕ) :
    discretePhaseAngle b c = 2 * Real.pi * (c : ℝ) / (2 ^ b : ℝ) := by rfl
/-- Nonnegativity of `discretePhaseAngle`. -/
theorem discretePhaseAngle_nonneg (b c : ℕ) : 0 ≤ discretePhaseAngle b c := by
  rw [discretePhaseAngle]; positivity
/-- For every quantization index $c \in \{0, \dots, 2^b - 1\}$, the quantized angle lies strictly
below $2\pi$. -/
theorem discretePhaseAngle_lt_two_pi (b : ℕ) (c : Fin (2 ^ b)) :
    discretePhaseAngle b c.val < 2 * Real.pi := by
  rw [discretePhaseAngle, div_lt_iff₀ (by positivity)]
  have hc : (c.val : ℝ) < (2 ^ b : ℝ) := by exact_mod_cast c.isLt
  nlinarith [Real.pi_pos]
/-- Injectivity of `discretePhaseAngle b` with respect to the quantization level index $c$. -/
theorem discretePhaseAngle_injective (b : ℕ) :
    Function.Injective (fun c : ℕ ↦ discretePhaseAngle b c) := by
  intro c₁ c₂ h
  simp only [discretePhaseAngle] at h
  have hpow : (2 ^ b : ℝ) ≠ 0 := by positivity
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact_mod_cast mul_left_cancel₀ hpi ((div_left_inj₀ hpow).mp h)
/-- A $b$-bit quantized phase shifter provides exactly $2^b$ distinct phase-shift angles across
$c \in \{0, \dots, 2^b - 1\}$. -/
theorem card_discretePhaseAngle (b : ℕ) :
    (Finset.univ.image (fun c : Fin (2 ^ b) ↦ discretePhaseAngle b c.val)).card = 2 ^ b := by
  rw [Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h; exact Fin.ext (discretePhaseAngle_injective b h)

/-- Quantized RIS reflection coefficient $e^{j 2\pi c / 2^b}$ for bit resolution $b$ and index
$c$. -/
noncomputable def discretePhaseCoeff (b c : ℕ) : ℂ :=
  risReflectionCoeff (discretePhaseAngle b c)
/-- Definitional unfolding of `discretePhaseCoeff`. -/
theorem discretePhaseCoeff_def (b c : ℕ) :
    discretePhaseCoeff b c = risReflectionCoeff (discretePhaseAngle b c) := by rfl
/-- Every $b$-bit quantized RIS reflection coefficient has unit modulus. -/
@[simp]
theorem norm_discretePhaseCoeff (b c : ℕ) : ‖discretePhaseCoeff b c‖ = 1 :=
  norm_risReflectionCoeff (discretePhaseAngle b c)
/-- Each $b$-bit quantized RIS reflection coefficient is a $2^b$-th root of unity:
$(e^{j 2\pi c / 2^b})^{2^b} = 1$. -/
theorem discretePhaseCoeff_pow_two_pow (b c : ℕ) : (discretePhaseCoeff b c) ^ (2 ^ b) = 1 := by
  rw [discretePhaseCoeff, risReflectionCoeff, ← Complex.exp_nat_mul]
  have hpowC : (2 : ℂ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
  have hexp : ((2 ^ b : ℕ) : ℂ) * (Complex.I * (discretePhaseAngle b c : ℂ)) =
      (c : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [discretePhaseAngle]; push_cast; field_simp [hpowC]
  rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-! ### Exact and Moment-Approximated SINR Formulations -/

/-- Direct UE-UAV signal term $X_u^{\mathrm{direct}} = \sqrt{\tilde{G}_{u,a}} h_{u,a}$. -/
noncomputable def directSignalTerm (G_ua : ℝ) (h_ua : ℂ) : ℂ := (√G_ua : ℂ) * h_ua
/-- Definitional unfolding of `directSignalTerm`. -/
@[simp]
theorem directSignalTerm_def (G_ua : ℝ) (h_ua : ℂ) :
    directSignalTerm G_ua h_ua = (√G_ua : ℂ) * h_ua := by rfl
/-- Aligned RIS signal term
$X_u^{\mathrm{aligned}} = \alpha^a_{u,r} \sqrt{\Gamma_u} \sum_{k=1}^K h^{(k)}_{u,r,a}
e^{j \theta^{(k)}_{u,r}}$. -/
noncomputable def alignedSignalTerm {K : ℕ}
    (α_u Γ_u : ℝ) (g h : Fin K → ℂ) (θ : Fin K → ℝ) : ℂ :=
  ((α_u * √Γ_u : ℝ) : ℂ) * risCascadedGain g h θ
/-- Definitional unfolding of `alignedSignalTerm`. -/
@[simp]
theorem alignedSignalTerm_def {K : ℕ}
    (α_u Γ_u : ℝ) (g h : Fin K → ℂ) (θ : Fin K → ℝ) :
    alignedSignalTerm α_u Γ_u g h θ = ((α_u * √Γ_u : ℝ) : ℂ) * risCascadedGain g h θ := by rfl

/-- Exact instantaneous SINR $\gamma^{(r)}_{u,a}(\boldsymbol{\alpha}_r)$ at UAV $a$ for user $u \in
\mathcal{U}_r$ in terms of the direct and aligned RIS signal components. -/
noncomputable def exactSINR {ι : Type*} [DecidableEq ι] {K : ℕ}
    (U_r : Finset ι) (p σSq : ℝ) (G_ua Γ : ι → ℝ) (h_ua : ι → ℂ) (α : ι → ℝ)
    (g h : ι → Fin K → ℂ) (θ : ι → Fin K → ℝ) (u : ι) : ℝ :=
  (p * ‖directSignalTerm (G_ua u) (h_ua u) +
      alignedSignalTerm (α u) (Γ u) (g u) (h u) (θ u)‖ ^ 2) /
    ((∑ u' ∈ U_r.erase u, p * ‖directSignalTerm (G_ua u') (h_ua u') +
        alignedSignalTerm (α u') (Γ u') (g u') (h u') (θ u')‖ ^ 2) + σSq)
/-- Definitional unfolding of `exactSINR`. -/
theorem exactSINR_def {ι : Type*} [DecidableEq ι] {K : ℕ}
    (U_r : Finset ι) (p σSq : ℝ) (G_ua Γ : ι → ℝ) (h_ua : ι → ℂ) (α : ι → ℝ)
    (g h : ι → Fin K → ℂ) (θ : ι → Fin K → ℝ) (u : ι) :
    exactSINR U_r p σSq G_ua Γ h_ua α g h θ u =
      (p * ‖directSignalTerm (G_ua u) (h_ua u) +
          alignedSignalTerm (α u) (Γ u) (g u) (h u) (θ u)‖ ^ 2) /
        ((∑ u' ∈ U_r.erase u, p * ‖directSignalTerm (G_ua u') (h_ua u') +
            alignedSignalTerm (α u') (Γ u') (g u') (h u') (θ u')‖ ^ 2) + σSq) := by rfl
/-- Nonnegativity of `exactSINR` for nonnegative transmit power $p \ge 0$ and positive noise
variance $\sigma^2_{\zeta_a} > 0$. -/
theorem exactSINR_nonneg {ι : Type*} [DecidableEq ι] {K : ℕ}
    (U_r : Finset ι) {p σSq : ℝ} (hp : 0 ≤ p) (hσ : 0 < σSq)
    (G_ua Γ : ι → ℝ) (h_ua : ι → ℂ) (α : ι → ℝ)
    (g h : ι → Fin K → ℂ) (θ : ι → Fin K → ℝ) (u : ι) :
    0 ≤ exactSINR U_r p σSq G_ua Γ h_ua α g h θ u := by
  rw [exactSINR]
  refine div_nonneg (mul_nonneg hp (sq_nonneg _)) ?_
  have hsum : 0 ≤ ∑ u' ∈ U_r.erase u, p * ‖directSignalTerm (G_ua u') (h_ua u') +
      alignedSignalTerm (α u') (Γ u') (g u') (h u') (θ u')‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ ↦ mul_nonneg hp (sq_nonneg _))
  linarith

/-- Cophased exact SINR $\gamma^{(r)}_{u,a}(\boldsymbol{\alpha}_r)$ expressed in terms of the
cophased double-Nakagami-$f$ amplitude sums $H_i = \sum_{k=1}^K |g^{(k)}_{i,r}| |h^{(k)}_{r,a}|$. -/
noncomputable def cophasedExactSINR {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (p σSq : ℝ) (G_ua Γ : ι → ℝ) (h_ua : ι → ℂ) (α H : ι → ℝ) (u : ι) : ℝ :=
  (p * ‖(√(G_ua u) : ℂ) * h_ua u + ((√(Γ u) * α u * H u : ℝ) : ℂ)‖ ^ 2) /
    ((∑ u' ∈ U_r.erase u,
      p * ‖(√(G_ua u') : ℂ) * h_ua u' + ((√(Γ u') * α u' * H u' : ℝ) : ℂ)‖ ^ 2) + σSq)
/-- Definitional unfolding of `cophasedExactSINR`. -/
theorem cophasedExactSINR_def {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (p σSq : ℝ) (G_ua Γ : ι → ℝ) (h_ua : ι → ℂ) (α H : ι → ℝ) (u : ι) :
    cophasedExactSINR U_r p σSq G_ua Γ h_ua α H u =
      (p * ‖(√(G_ua u) : ℂ) * h_ua u + ((√(Γ u) * α u * H u : ℝ) : ℂ)‖ ^ 2) /
        ((∑ u' ∈ U_r.erase u,
          p * ‖(√(G_ua u') : ℂ) * h_ua u' + ((√(Γ u') * α u' * H u' : ℝ) : ℂ)‖ ^ 2) + σSq) := by
  rfl

/-- Under cophased RIS phase shifts $\theta^{(k)}_{i,r} = \phi^{(k)}_{i,r} + \psi^{(k)}_{r,a}$, the
general exact SINR expression reduces identically to `cophasedExactSINR`. -/
theorem exactSINR_eq_cophasedExactSINR {ι : Type*} [DecidableEq ι] {K : ℕ}
    (U_r : Finset ι) (p σSq : ℝ) (G_ua Γ : ι → ℝ) (h_ua : ι → ℂ) (α : ι → ℝ)
    (amp_g amp_h φ ψ : ι → Fin K → ℝ) (u : ι) :
    exactSINR U_r p σSq G_ua Γ h_ua α
      (fun i k ↦ polarChannel (amp_g i k) (φ i k))
      (fun i k ↦ polarChannel (amp_h i k) (ψ i k))
      (fun i k ↦ cophasedPhase (φ i k) (ψ i k)) u =
    cophasedExactSINR U_r p σSq G_ua Γ h_ua α
      (fun i ↦ cophasedCascadedGain (amp_g i) (amp_h i)) u := by
  have hterm : ∀ i : ι, directSignalTerm (G_ua i) (h_ua i) +
      alignedSignalTerm (α i) (Γ i) (fun k ↦ polarChannel (amp_g i k) (φ i k))
        (fun k ↦ polarChannel (amp_h i k) (ψ i k)) (fun k ↦ cophasedPhase (φ i k) (ψ i k)) =
      (√(G_ua i) : ℂ) * h_ua i +
        ((√(Γ i) * α i * cophasedCascadedGain (amp_g i) (amp_h i) : ℝ) : ℂ) := fun i ↦ by
    rw [directSignalTerm, alignedSignalTerm, risCascadedGain_cophased]; push_cast; ring
  simp only [exactSINR, cophasedExactSINR, hterm]

end Papers.arxiv_2505_00658
