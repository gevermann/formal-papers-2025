module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Li, Wenjun Ying, Yulin Zhang, "A
   structure-preserving parametric finite element method with optimal energy stability condition
   for anisotropic surface diffusion", arXiv:2501.16660 (v1), https://arxiv.org/abs/2501.16660,
   DOI: https://doi.org/10.1007/s10915-025-02996-w. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2501_16660.FunctionSpaces

import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Conforming Parametric Finite Element Spaces on the Unit Interval (`arXiv:2501.16660v1`)

This module formalizes the uniform mesh partition and conforming piecewise-linear parametric finite
element spaces $\mathbb{K}^h \le H^1(\mathbb{I})$ and $\mathbb{K}_p^h \le H_p^1(\mathbb{I})$ on the
unit interval $\mathbb{I} = [0, 1]$ used in the structure-preserving parametric finite element
discretization (`arXiv:2501.16660v1`, Section 3) under standard Lean axioms:

1. **Uniform mesh partition**: grid nodes $\rho_j = j / N$ (`meshNode`), closed cells
   $I_j = [\rho_{j-1}, \rho_j]$ (`meshCell`), open cells $(\rho_{j-1}, \rho_j)$ (`meshOpenCell`),
   covering of $[0, 1]$, and mesh-cell interval integral decomposition (`integral_eq_sum_meshCell`).
2. **Conforming piecewise-linear spaces $\mathbb{K}^h$ (`femSubmodule`) and $\mathbb{K}_p^h$
   (`PeriodicFem`, `PeriodicFemVec`)**: defined via `Polynomial.degreeLE ℝ 1` on each cell $I_j$,
   establishing cellwise affine interpolation (`eval_eq_affine_on_meshCell`,
   `eval_periodicFemVec_eq_affine_on_meshCell`) and cellwise constant weak derivatives
   (`deriv_ae_eq_on_meshOpenCell`, `deriv_periodicFemVec_ae_eq_on_meshOpenCell`).
3. **Hat basis lift and nodal linear equivalences**: explicit nodal isomorphisms
   `PeriodicFem N ≃ₗ[ℝ] (Fin N → ℝ)` (`finrank = N`) and
   `PeriodicFemVec N ≃ₗ[ℝ] (Fin N → EuclideanSpace ℝ (Fin 2))` (`finrank = 2 * N`) for $N > 0$,
   together with subspace separation and $N > 0$ sharpness benchmarks.

## Main declarations

* `Papers.arxiv_2501_16660.meshNode`, `Papers.arxiv_2501_16660.meshCell`,
  `Papers.arxiv_2501_16660.meshOpenCell`, `Papers.arxiv_2501_16660.integral_eq_sum_meshCell`.
* `Papers.arxiv_2501_16660.femSubmodule`, `Papers.arxiv_2501_16660.periodicFemSubmodule`,
  `Papers.arxiv_2501_16660.periodicFemSubspace`, `Papers.arxiv_2501_16660.PeriodicFem`,
  `Papers.arxiv_2501_16660.PeriodicFemVec`.
* `Papers.arxiv_2501_16660.eval_eq_affine_on_meshCell`,
  `Papers.arxiv_2501_16660.deriv_ae_eq_on_meshOpenCell`,
  `Papers.arxiv_2501_16660.periodicFemNodalEquiv`,
  `Papers.arxiv_2501_16660.finrank_periodicFemSubspace`,
  `Papers.arxiv_2501_16660.periodicFemVecNodalEquiv`,
  `Papers.arxiv_2501_16660.finrank_periodicFemVec`.

## Source correspondence (`arXiv:2501.16660v1`, `SymPFEM.tex`)

* Section 3 (`\label{sec:SP-PFEM}`, `\eqref{eqn:mass-lumped inner product}`,
  `\eqref{eqn:discretized differential operator}`, `\eqref{eqn:SP-PFEM}`):
  `Papers.arxiv_2501_16660.meshNode`, `Papers.arxiv_2501_16660.meshCell`,
  `Papers.arxiv_2501_16660.femSubmodule`, `Papers.arxiv_2501_16660.periodicFemSubmodule`,
  `Papers.arxiv_2501_16660.periodicFemSubspace`, `Papers.arxiv_2501_16660.PeriodicFem`,
  `Papers.arxiv_2501_16660.PeriodicFemVec`,
  `Papers.arxiv_2501_16660.eval_eq_affine_on_meshCell`,
  `Papers.arxiv_2501_16660.deriv_ae_eq_on_meshOpenCell`,
  `Papers.arxiv_2501_16660.periodicFemNodalEquiv`,
  `Papers.arxiv_2501_16660.periodicFemVecNodalEquiv`.
-/

public section

namespace Papers.arxiv_2501_16660

open MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace NNReal Polynomial Topology

/-! ### 1. Uniform Mesh Partition and Conforming $\mathcal{P}^1$ Finite Element Spaces -/

/-- The $j$-th uniform grid node $\rho_j = j / N$ ($0 \le j \le N$) on $[0, 1]$. -/
noncomputable def meshNode (N : ℕ) (j : Fin (N + 1)) : ℝ := (j : ℝ) / (N : ℝ)

/-- Definitional expansion of `meshNode`. -/
theorem meshNode_def (N : ℕ) (j : Fin (N + 1)) : meshNode N j = (j : ℝ) / (N : ℝ) := by rfl

@[simp, grind =]
theorem meshNode_zero (N : ℕ) : meshNode N 0 = 0 := by simp [meshNode]

/-- For $N > 0$, the terminal uniform grid node $\rho_N$ equals $1$. -/
@[simp, grind =]
theorem meshNode_last {N : ℕ} (hN : 0 < N) : meshNode N (Fin.last N) = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [meshNode, div_self hN_ne]

/-- Adjacent uniform grid nodes are separated by the mesh step $h = 1 / N$. -/
theorem meshNode_succ_sub_castSucc {N : ℕ} (j : Fin N) :
    meshNode N j.succ - meshNode N j.castSucc = 1 / (N : ℝ) := by
  simp only [meshNode, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

/-- Strictly increasing order of adjacent uniform grid nodes $\rho_j < \rho_{j+1}$. -/
theorem meshNode_castSucc_lt_succ {N : ℕ} (j : Fin N) :
    meshNode N j.castSucc < meshNode N j.succ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos
  rw [← sub_pos, meshNode_succ_sub_castSucc]; positivity

/-- Every uniform grid node $\rho_j$ lies in $[0, 1]$. -/
theorem meshNode_mem_Icc {N : ℕ} (j : Fin (N + 1)) : meshNode N j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  exact_mod_cast Nat.lt_succ_iff.mp j.isLt

/-- Strict monotonicity of `meshNode N : Fin (N + 1) → ℝ`. -/
theorem strictMono_meshNode {N : ℕ} : StrictMono (meshNode N) := by
  intro i j hij
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr (by omega))

/-- The $j$-th closed subinterval $I_{j+1} = [\rho_j, \rho_{j+1}] \subseteq [0, 1]$. -/
noncomputable def meshCell (N : ℕ) (j : Fin N) : Set ℝ :=
  Set.Icc (meshNode N j.castSucc) (meshNode N j.succ)

/-- Definitional expansion of `meshCell`. -/
theorem meshCell_def (N : ℕ) (j : Fin N) :
    meshCell N j = Set.Icc (meshNode N j.castSucc) (meshNode N j.succ) := by rfl

/-- The $j$-th open subinterval $(\rho_j, \rho_{j+1}) \subseteq (0, 1)$. -/
noncomputable def meshOpenCell (N : ℕ) (j : Fin N) : Set ℝ :=
  Set.Ioo (meshNode N j.castSucc) (meshNode N j.succ)

/-- Definitional expansion of `meshOpenCell`. -/
theorem meshOpenCell_def (N : ℕ) (j : Fin N) :
    meshOpenCell N j = Set.Ioo (meshNode N j.castSucc) (meshNode N j.succ) := by rfl

/-- Every closed mesh cell is contained in $[0, 1]$. -/
theorem meshCell_subset_Icc {N : ℕ} (j : Fin N) : meshCell N j ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc (meshNode_mem_Icc j.castSucc).1 (meshNode_mem_Icc j.succ).2

/-- Every open mesh cell is contained in $(0, 1)$. -/
theorem meshOpenCell_subset_Ioo {N : ℕ} (j : Fin N) : meshOpenCell N j ⊆ Set.Ioo (0 : ℝ) 1 :=
  fun _ hρ ↦ ⟨lt_of_le_of_lt (meshNode_mem_Icc j.castSucc).1 hρ.1,
    lt_of_lt_of_le hρ.2 (meshNode_mem_Icc j.succ).2⟩

/-- Every open mesh cell is contained in its closed mesh cell. -/
theorem meshOpenCell_subset_meshCell {N : ℕ} (j : Fin N) : meshOpenCell N j ⊆ meshCell N j :=
  Set.Ioo_subset_Icc_self

/-- For $N > 0$, every point $\rho \in [0, 1]$ belongs to at least one closed mesh cell. -/
theorem exists_mem_meshCell {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : Fin N, ρ ∈ meshCell N j := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hρ.2 with rfl | hρ_lt
  · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
    · simp only [meshNode, Fin.val_castSucc]; rw [div_le_one hN_pos]
      exact_mod_cast Nat.sub_le N 1
    · simp only [meshNode, Fin.val_succ]
      rw [show N - 1 + 1 = N from Nat.sub_add_cancel hN, div_self hN_pos.ne']
  · set x : ℝ := (N : ℝ) * ρ
    have hx0 : 0 ≤ x := mul_nonneg hN_pos.le hρ.1
    have hxN : x < N := by simpa [x] using mul_lt_of_lt_one_right hN_pos hρ_lt
    refine ⟨⟨Nat.floor x, (Nat.floor_lt hx0).mpr hxN⟩, ?_, ?_⟩
    · simp only [meshNode, Fin.val_castSucc]; rw [div_le_iff₀ hN_pos, mul_comm]
      exact Nat.floor_le hx0
    · simp only [meshNode, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [le_div_iff₀ hN_pos, mul_comm]; exact (Nat.lt_floor_add_one x).le

/-- For $N > 0$, the union of the $N$ closed mesh cells covers $[0, 1]$. -/
theorem iUnion_meshCell {N : ℕ} (hN : 0 < N) :
    (⋃ j : Fin N, meshCell N j) = Set.Icc (0 : ℝ) 1 := by
  ext ρ; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ ↦ meshCell_subset_Icc j hj, exists_mem_meshCell hN⟩

/-- Subinterval integral decomposition across the $N$ uniform mesh cells ($N > 0$). -/
theorem integral_eq_sum_meshCell {N : ℕ} (hN : 0 < N) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 1) :
    ∫ ρ in (0 : ℝ)..1, g ρ =
      ∑ j : Fin N, ∫ ρ in meshNode N j.castSucc..meshNode N j.succ, g ρ := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hint : ∀ k < N, IntervalIntegrable g MeasureTheory.volume (a k) (a (k + 1)) := by
    intro k hk
    have hk0 : a k ∈ Set.uIcc (0 : ℝ) 1 :=
      Set.uIcc_of_le (zero_le_one' ℝ) ▸ meshNode_mem_Icc (N := N) ⟨k, by omega⟩
    have hk1 : a (k + 1) ∈ Set.uIcc (0 : ℝ) 1 :=
      Set.uIcc_of_le (zero_le_one' ℝ) ▸ meshNode_mem_Icc (N := N) ⟨k + 1, by omega⟩
    exact hg.mono_set (Set.uIcc_subset_uIcc hk0 hk1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [a, div_self hN_ne]
  rw [ha0, haN] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [a, meshNode, Fin.val_castSucc, Fin.val_succ]

/-- The conforming piecewise-linear finite element submodule $\mathbb{K}^h \le H^1(\mathbb{I})$. -/
noncomputable def femSubmodule (N : ℕ) : Submodule ℝ H1Unit where
  carrier := {u : H1Unit |
    ∀ j : Fin N, ∃ p ∈ Polynomial.degreeLE ℝ 1, ∀ ρ ∈ meshCell N j, H1Unit.eval u ρ = p.eval ρ}
  zero_mem' j := ⟨0, (Polynomial.degreeLE ℝ 1).zero_mem, fun ρ _ ↦ by simp⟩
  add_mem' {u v} hu hv j := by
    obtain ⟨p, hp, hup⟩ := hu j; obtain ⟨q, hq, hvq⟩ := hv j
    exact ⟨p + q, (Polynomial.degreeLE ℝ 1).add_mem hp hq,
      fun ρ hρ ↦ by rw [H1Unit.eval_add, hup ρ hρ, hvq ρ hρ, Polynomial.eval_add]⟩
  smul_mem' c {u} hu j := by
    obtain ⟨p, hp, hup⟩ := hu j
    exact ⟨c • p, (Polynomial.degreeLE ℝ 1).smul_mem c hp,
      fun ρ hρ ↦ by rw [H1Unit.eval_smul, hup ρ hρ, Polynomial.eval_smul, smul_eq_mul]⟩

@[simp, grind =]
theorem mem_femSubmodule_iff {N : ℕ} (u : H1Unit) :
    u ∈ femSubmodule N ↔
      ∀ j : Fin N, ∃ p ∈ Polynomial.degreeLE ℝ 1,
        ∀ ρ ∈ meshCell N j, H1Unit.eval u ρ = p.eval ρ := by rfl

/-- The periodic conforming finite element submodule
$\mathbb{K}_p^h = \mathbb{K}^h \cap H_p^1(\mathbb{I}) \le H^1(\mathbb{I})$. -/
noncomputable def periodicFemSubmodule (N : ℕ) : Submodule ℝ H1Unit :=
  femSubmodule N ⊓ periodicH1Submodule

/-- Definitional expansion of `periodicFemSubmodule`. -/
theorem periodicFemSubmodule_def (N : ℕ) :
    periodicFemSubmodule N = femSubmodule N ⊓ periodicH1Submodule := by rfl

@[simp, grind =]
theorem mem_periodicFemSubmodule_iff {N : ℕ} (u : H1Unit) :
    u ∈ periodicFemSubmodule N ↔ u ∈ femSubmodule N ∧ u ∈ periodicH1Submodule := by rfl

/-- The periodic finite element subspace $\mathbb{K}_p^h$ viewed inside $H_p^1(\mathbb{I})$. -/
noncomputable def periodicFemSubspace (N : ℕ) : Submodule ℝ PeriodicH1 :=
  (femSubmodule N).comap periodicH1Submodule.subtype

/-- Definitional expansion of `periodicFemSubspace`. -/
theorem periodicFemSubspace_def (N : ℕ) :
    periodicFemSubspace N = (femSubmodule N).comap periodicH1Submodule.subtype := by rfl

@[simp, grind =]
theorem mem_periodicFemSubspace_iff {N : ℕ} (u : PeriodicH1) :
    u ∈ periodicFemSubspace N ↔ u.1 ∈ femSubmodule N := by rfl

/-- The periodic conforming piecewise-linear finite element space $\mathbb{K}_p^h$. -/
abbrev PeriodicFem (N : ℕ) : Type := ↥(periodicFemSubspace N)

/-- The planar vector-valued periodic finite element space $[\mathbb{K}_p^h]^2$. -/
abbrev PeriodicFemVec (N : ℕ) : Type := Fin 2 → PeriodicFem N

/-- **Cellwise affine interpolation formula** on `meshCell N j` for $u \in \mathbb{K}^h$. -/
theorem eval_eq_affine_on_meshCell {N : ℕ} {u : H1Unit} (hu : u ∈ femSubmodule N)
    (j : Fin N) {ρ : ℝ} (hρ : ρ ∈ meshCell N j) :
    H1Unit.eval u ρ =
      H1Unit.eval u (meshNode N j.castSucc) +
        (H1Unit.eval u (meshNode N j.succ) - H1Unit.eval u (meshNode N j.castSucc)) *
          (N : ℝ) * (ρ - meshNode N j.castSucc) := by
  obtain ⟨p, hp, hup⟩ := hu j
  have hp_eq : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.mem_degreeLE.mp hp)
  have heval : ∀ r ∈ meshCell N j, H1Unit.eval u r = p.coeff 1 * r + p.coeff 0 := by
    intro r hr; rw [hup r hr, hp_eq]; simp
  have hle : meshNode N j.castSucc ≤ meshNode N j.succ := (meshNode_castSucc_lt_succ j).le
  have ha := heval (meshNode N j.castSucc) (Set.left_mem_Icc.mpr hle)
  have hb := heval (meshNode N j.succ) (Set.right_mem_Icc.mpr hle)
  have hρ_eq := heval ρ hρ
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  have hstep : (meshNode N j.succ - meshNode N j.castSucc) * (N : ℝ) = 1 := by
    rw [meshNode_succ_sub_castSucc, one_div_mul_cancel hN_ne]
  have hslope : (H1Unit.eval u (meshNode N j.succ) - H1Unit.eval u (meshNode N j.castSucc)) *
      (N : ℝ) = p.coeff 1 := by
    calc (H1Unit.eval u (meshNode N j.succ) - H1Unit.eval u (meshNode N j.castSucc)) * (N : ℝ)
        = p.coeff 1 * ((meshNode N j.succ - meshNode N j.castSucc) * (N : ℝ)) := by
          rw [ha, hb]; ring
      _ = p.coeff 1 := by rw [hstep, mul_one]
  rw [hslope, ha, hρ_eq]; ring

/-- **Cellwise constant weak derivative** on `meshOpenCell N j` for $u \in \mathbb{K}^h$. -/
theorem deriv_ae_eq_on_meshOpenCell {N : ℕ} {u : H1Unit} (hu : u ∈ femSubmodule N) (j : Fin N) :
    ∀ᵐ ρ ∂MeasureTheory.volume.restrict (meshOpenCell N j),
      H1Unit.deriv u ρ =
        (H1Unit.eval u (meshNode N j.succ) - H1Unit.eval u (meshNode N j.castSucc)) * (N : ℝ) := by
  set m : ℝ :=
    (H1Unit.eval u (meshNode N j.succ) - H1Unit.eval u (meshNode N j.castSucc)) * (N : ℝ)
  set a : ℝ := meshNode N j.castSucc
  rw [meshOpenCell_def, ae_restrict_iff' isOpen_Ioo.measurableSet]
  filter_upwards [H1Unit.ae_hasDerivAt_eval u] with ρ hderiv hρ
  have hρ_open : ρ ∈ meshOpenCell N j := by rwa [meshOpenCell_def]
  have h1 : HasDerivAt (H1Unit.eval u) (H1Unit.deriv u ρ) ρ :=
    hderiv (meshOpenCell_subset_Ioo j hρ_open)
  have h_aff : HasDerivAt (fun r ↦ H1Unit.eval u a + m * (r - a)) m ρ := by
    simpa only [mul_one, zero_add] using
      (((hasDerivAt_id' ρ).sub_const a).const_mul m).const_add (H1Unit.eval u a)
  have heq : H1Unit.eval u =ᶠ[𝓝 ρ] fun r ↦ H1Unit.eval u a + m * (r - a) := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ] with r hr
    have hr_open : r ∈ meshOpenCell N j := by rwa [meshOpenCell_def]
    simpa only [m, a, mul_assoc] using
      eval_eq_affine_on_meshCell hu j (meshOpenCell_subset_meshCell j hr_open)
  exact h1.unique (h_aff.congr_of_eventuallyEq heq)

/-- Constant functions belong to `femSubmodule N`. -/
theorem const_mem_femSubmodule (N : ℕ) (c : ℝ) : H1Unit.const c ∈ femSubmodule N := fun _ ↦
  ⟨Polynomial.C c, Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans zero_le_one),
    fun _ _ ↦ by simp⟩

/-- Constant functions in the periodic finite element space $\mathbb{K}_p^h$. -/
noncomputable def PeriodicFem.const (N : ℕ) (c : ℝ) : PeriodicFem N :=
  ⟨PeriodicH1.const c, (mem_periodicFemSubspace_iff _).mpr (by
    rw [PeriodicH1.coe_const]; exact const_mem_femSubmodule N c)⟩

/-- Definitional expansion of `PeriodicFem.const`. -/
theorem PeriodicFem.const_def (N : ℕ) (c : ℝ) :
    PeriodicFem.const N c = ⟨PeriodicH1.const c, (mem_periodicFemSubspace_iff _).mpr (by
      rw [PeriodicH1.coe_const]; exact const_mem_femSubmodule N c)⟩ := by rfl

@[simp, grind =]
theorem PeriodicFem.coe_const (N : ℕ) (c : ℝ) :
    (PeriodicFem.const N c).1 = PeriodicH1.const c := by rfl

/-- Evaluating `PeriodicFem.const N c` at any point returns `c`. -/
theorem PeriodicFem.eval_const (N : ℕ) (c ρ : ℝ) :
    PeriodicH1.eval (PeriodicFem.const N c).1 ρ = c := by simp

/-! ### 2. Hat Basis Construction and Nodal Linear Equivalences -/

/-- Periodic wrap-around index rule on `PeriodicH1`: for $N > 0$ and $j \in \mathrm{Fin}\,N$,
evaluating at $\rho_{j+1}$ equals evaluating at $\rho_{(j+1) \bmod N}$. -/
theorem PeriodicH1.eval_meshNode_succ {N : ℕ} (hN : 0 < N) (u : PeriodicH1) (j : Fin N) :
    PeriodicH1.eval u (meshNode N j.succ) =
      PeriodicH1.eval u (meshNode N (⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N).castSucc) := by
  have hj : j.val + 1 ≤ N := j.isLt
  rcases Nat.lt_or_eq_of_le hj with hlt | heq
  · have hmod : (j.val + 1) % N = j.val + 1 := Nat.mod_eq_of_lt hlt
    congr 2; ext; simp [hmod]
  · have hmod : (j.val + 1) % N = 0 := by rw [heq, Nat.mod_self]
    have hsucc : j.succ = Fin.last N := Fin.ext (by simp [Fin.val_succ, heq])
    have hcast : (⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N).castSucc = 0 :=
      Fin.ext (by simp [hmod])
    rw [hsucc, hcast, meshNode_last hN, meshNode_zero, PeriodicH1.eval_zero_eq_eval_one]

private noncomputable def meshHatFun (N : ℕ) (k : Fin (N + 1)) (ρ : ℝ) : ℝ :=
  max 0 (1 - |(N : ℝ) * ρ - (k : ℝ)|)

private theorem lipschitzOnWith_meshHatFun (N : ℕ) (k : Fin (N + 1)) :
    LipschitzOnWith (N : ℝ≥0) (meshHatFun N k) (Set.Icc (0 : ℝ) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  simp only [meshHatFun, Real.dist_eq, NNReal.coe_natCast]
  set a : ℝ := 1 - |(N : ℝ) * x - (k : ℝ)|
  set b : ℝ := 1 - |(N : ℝ) * y - (k : ℝ)|
  have hab : |max 0 a - max 0 b| ≤ |a - b| := by
    rw [abs_le]
    rcases max_cases (0 : ℝ) a with ⟨ha0, _⟩ | ⟨ha0, _⟩ <;>
      rcases max_cases (0 : ℝ) b with ⟨hb0, _⟩ | ⟨hb0, _⟩ <;>
      rw [ha0, hb0] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  calc |max 0 a - max 0 b|
      ≤ |a - b| := hab
    _ = |(|(N : ℝ) * y - (k : ℝ)| - |(N : ℝ) * x - (k : ℝ)|)| := by dsimp [a, b]; ring_nf
    _ ≤ |((N : ℝ) * x - (k : ℝ)) - ((N : ℝ) * y - (k : ℝ))| := by
        rw [abs_sub_comm]; exact abs_abs_sub_abs_le_abs_sub _ _
    _ = (N : ℝ) * |x - y| := by
        rw [show ((N : ℝ) * x - (k : ℝ)) - ((N : ℝ) * y - (k : ℝ)) = (N : ℝ) * (x - y) by ring,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]

private theorem meshHatFun_meshNode {N : ℕ} (hN : 0 < N) (k m : Fin (N + 1)) :
    meshHatFun N k (meshNode N m) = if k = m then 1 else 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hscale : (N : ℝ) * meshNode N m = (m : ℝ) := by rw [meshNode_def, mul_div_cancel₀ _ hN_ne]
  rw [meshHatFun, hscale]
  split_ifs with hkm
  · subst hkm; simp
  · have hne : (m : ℕ) ≠ (k : ℕ) := fun h ↦ hkm (Fin.ext h.symm)
    have hge : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    exact max_eq_left (by linarith)

private theorem c_mul_x_mem_degreeLE_one (r : ℝ) :
    Polynomial.C r * Polynomial.X ∈ Polynomial.degreeLE ℝ 1 :=
  Polynomial.mem_degreeLE.mpr <|
    ((Polynomial.degree_mul_le _ _).trans
      (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)).trans (by simp)

private theorem exists_poly_meshHatFun (N : ℕ) (k : Fin (N + 1)) (j : Fin N) :
    ∃ p ∈ Polynomial.degreeLE ℝ 1, ∀ ρ ∈ meshCell N j, meshHatFun N k ρ = p.eval ρ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos
  have hcell : ∀ ρ ∈ meshCell N j, (j : ℝ) ≤ (N : ℝ) * ρ ∧ (N : ℝ) * ρ ≤ (j : ℝ) + 1 := by
    intro ρ ⟨hlo, hhi⟩
    have h1 : (N : ℝ) * meshNode N j.castSucc = (j : ℝ) := by
      simp [meshNode_def, mul_div_cancel₀ _ hN_pos.ne']
    have h2 : (N : ℝ) * meshNode N j.succ = (j : ℝ) + 1 := by
      simp [meshNode_def, mul_div_cancel₀ _ hN_pos.ne']
    exact ⟨h1 ▸ mul_le_mul_of_nonneg_left hlo hN_pos.le,
      h2 ▸ mul_le_mul_of_nonneg_left hhi hN_pos.le⟩
  by_cases hk1 : k = j.castSucc
  · subst hk1
    refine ⟨Polynomial.C (1 + (j : ℝ)) - Polynomial.C (N : ℝ) * Polynomial.X,
      (Polynomial.degreeLE ℝ 1).sub_mem
        (Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans zero_le_one))
        (c_mul_x_mem_degreeLE_one _), fun ρ hρ ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hcell ρ hρ
    rw [meshHatFun, Fin.val_castSucc, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    simp; ring
  · by_cases hk2 : k = j.succ
    · subst hk2
      refine ⟨Polynomial.C (N : ℝ) * Polynomial.X - Polynomial.C (j : ℝ),
        (Polynomial.degreeLE ℝ 1).sub_mem (c_mul_x_mem_degreeLE_one _)
          (Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans zero_le_one)), fun ρ hρ ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := hcell ρ hρ
      rw [meshHatFun, Fin.val_succ, Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith),
        show 1 - -((N : ℝ) * ρ - ((j : ℝ) + 1)) = (N : ℝ) * ρ - (j : ℝ) by ring,
        max_eq_right (by linarith)]
      simp
    · refine ⟨0, (Polynomial.degreeLE ℝ 1).zero_mem, fun ρ hρ ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := hcell ρ hρ
      have hne1 : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hk1 (Fin.ext (by simpa using h))
      have hne2 : (k : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hk2 (Fin.ext (by simpa using h))
      have hge : (1 : ℝ) ≤ |(N : ℝ) * ρ - (k : ℝ)| := by
        have hcases : (k : ℕ) + 1 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (k : ℕ) := by omega
        rcases hcases with hlt | hgt
        · have hk_le : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hk_ge : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonpos (by linarith)]; linarith
      rw [meshHatFun, max_eq_left (by linarith), Polynomial.eval_zero]

private noncomputable def meshHatH1 (N : ℕ) (k : Fin (N + 1)) : H1Unit :=
  H1Unit.ofLipschitzOn (lipschitzOnWith_meshHatFun N k)

private theorem meshHatH1_mem_femSubmodule (N : ℕ) (k : Fin (N + 1)) :
    meshHatH1 N k ∈ femSubmodule N := by
  intro j
  obtain ⟨p, hp, heval⟩ := exists_poly_meshHatFun N k j
  exact ⟨p, hp, fun ρ hρ ↦ by
    rw [meshHatH1, H1Unit.eval_ofLipschitzOn _ (meshCell_subset_Icc j hρ), heval ρ hρ]⟩

private noncomputable def periodicFemLiftH1 {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) : H1Unit :=
  ∑ k : Fin (N + 1), v ⟨k.val % N, Nat.mod_lt _ hN⟩ • meshHatH1 N k

private theorem eval_periodicFemLiftH1_meshNode {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ)
    (m : Fin (N + 1)) :
    H1Unit.eval (periodicFemLiftH1 hN v) (meshNode N m) = v ⟨m.val % N, Nat.mod_lt _ hN⟩ := by
  rw [periodicFemLiftH1, H1Unit.eval_sum]
  have hterm : ∀ k : Fin (N + 1),
      H1Unit.eval (v ⟨k.val % N, Nat.mod_lt _ hN⟩ • meshHatH1 N k) (meshNode N m) =
        if k = m then v ⟨m.val % N, Nat.mod_lt _ hN⟩ else 0 := by
    intro k
    rw [H1Unit.eval_smul, meshHatH1, H1Unit.eval_ofLipschitzOn _ (meshNode_mem_Icc m),
      meshHatFun_meshNode hN k m]
    split_ifs with hkm
    · subst hkm; ring
    · ring
  simp_rw [hterm]; simp

private noncomputable def periodicFemLift {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) : PeriodicFem N :=
  ⟨⟨periodicFemLiftH1 hN v, by
      rw [mem_periodicH1Submodule_iff, ← meshNode_zero N, ← meshNode_last hN,
        eval_periodicFemLiftH1_meshNode hN v 0, eval_periodicFemLiftH1_meshNode hN v (Fin.last N)]
      simp⟩,
    (mem_periodicFemSubspace_iff _).mpr <| by
      dsimp only [periodicFemLiftH1]
      exact (femSubmodule N).sum_mem fun k _ ↦
        (femSubmodule N).smul_mem _ (meshHatH1_mem_femSubmodule N k)⟩

/-- **Bundled nodal linear equivalence** identifying $\mathbb{K}_p^h$ (`PeriodicFem N`) for $N > 0$
with its vector of nodal values `(u(ρ_0), ..., u(ρ_{N-1})) : Fin N → ℝ`. -/
noncomputable def periodicFemNodalEquiv {N : ℕ} (hN : 0 < N) :
    PeriodicFem N ≃ₗ[ℝ] (Fin N → ℝ) where
  toFun u j := PeriodicH1.eval u.1 (meshNode N j.castSucc)
  map_add' u v := by ext j; simp
  map_smul' c u := by ext j; simp
  invFun := periodicFemLift hN
  left_inv u := by
    let v : Fin N → ℝ := fun j ↦ PeriodicH1.eval u.1 (meshNode N j.castSucc)
    have hdiff_zero : ∀ j : Fin N,
        PeriodicH1.eval (periodicFemLift hN v - u).1 (meshNode N j.castSucc) = 0 := by
      intro j; rw [Submodule.coe_sub, PeriodicH1.eval_sub, PeriodicH1.eval_def, periodicFemLift,
        eval_periodicFemLiftH1_meshNode hN v j.castSucc]
      simp [v, Nat.mod_eq_of_lt j.isLt]
    have hzero : periodicFemLift hN v - u = 0 := by
      apply Subtype.ext; apply PeriodicH1.ext_eval; intro ρ hρ
      obtain ⟨j, hj⟩ := exists_mem_meshCell hN hρ
      have hfem : (periodicFemLift hN v - u).1.1 ∈ femSubmodule N :=
        (mem_periodicFemSubspace_iff _).mp (periodicFemLift hN v - u).2
      have hcast : H1Unit.eval (periodicFemLift hN v - u).1.1 (meshNode N j.castSucc) = 0 := by
        rw [← PeriodicH1.eval_def]; exact hdiff_zero j
      have hsucc : H1Unit.eval (periodicFemLift hN v - u).1.1 (meshNode N j.succ) = 0 := by
        rw [← PeriodicH1.eval_def, PeriodicH1.eval_meshNode_succ hN, hdiff_zero]
      rw [PeriodicH1.eval_def, eval_eq_affine_on_meshCell hfem j hj, hcast, hsucc]; simp
    exact sub_eq_zero.mp hzero
  right_inv v := by
    ext j
    dsimp only
    rw [PeriodicH1.eval_def, periodicFemLift, eval_periodicFemLiftH1_meshNode hN v j.castSucc]
    simp [Nat.mod_eq_of_lt j.isLt]

@[simp, grind =]
theorem periodicFemNodalEquiv_apply {N : ℕ} (hN : 0 < N) (u : PeriodicFem N) (j : Fin N) :
    periodicFemNodalEquiv hN u j = PeriodicH1.eval u.1 (meshNode N j.castSucc) := by rfl

@[simp, grind =]
theorem eval_periodicFemNodalEquiv_symm_castSucc {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ)
    (j : Fin N) :
    PeriodicH1.eval ((periodicFemNodalEquiv hN).symm v).1 (meshNode N j.castSucc) = v j :=
  congrFun ((periodicFemNodalEquiv hN).apply_symm_apply v) j

@[simp, grind =]
theorem eval_periodicFemNodalEquiv_symm_succ {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (j : Fin N) :
    PeriodicH1.eval ((periodicFemNodalEquiv hN).symm v).1 (meshNode N j.succ) =
      v ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ := by
  rw [PeriodicH1.eval_meshNode_succ hN, eval_periodicFemNodalEquiv_symm_castSucc]

/-- For $N > 0$, $\mathbb{K}_p^h$ is finite-dimensional over $\mathbb{R}$. -/
theorem finiteDimensional_periodicFem {N : ℕ} (hN : 0 < N) :
    FiniteDimensional ℝ (PeriodicFem N) :=
  (periodicFemNodalEquiv hN).symm.finiteDimensional

/-- Typeclass instance for finite-dimensionality of `PeriodicFem N` when `[NeZero N]`. -/
instance instFiniteDimensionalPeriodicFem {N : ℕ} [NeZero N] :
    FiniteDimensional ℝ (PeriodicFem N) :=
  finiteDimensional_periodicFem (NeZero.pos N)

/-- For $N > 0$, $\dim_{\mathbb{R}} \mathbb{K}_p^h = N$. -/
@[simp]
theorem finrank_periodicFemSubspace {N : ℕ} (hN : 0 < N) :
    Module.finrank ℝ (PeriodicFem N) = N :=
  (periodicFemNodalEquiv hN).finrank_eq.trans (Module.finrank_fin_fun ℝ)

/-- **Bundled vector nodal linear equivalence** identifying $[\mathbb{K}_p^h]^2$
(`PeriodicFemVec N`) for $N > 0$ with `Fin N → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def periodicFemVecNodalEquiv {N : ℕ} (hN : 0 < N) :
    PeriodicFemVec N ≃ₗ[ℝ] (Fin N → EuclideanSpace ℝ (Fin 2)) where
  toFun X j := PeriodicH1Vec.eval (fun i ↦ (X i).1) (meshNode N j.castSucc)
  map_add' X Y := by ext j i; fin_cases i <;> simp
  map_smul' c X := by ext j i; fin_cases i <;> simp
  invFun V i := (periodicFemNodalEquiv hN).symm (fun j ↦ V j i)
  left_inv X := by funext i; apply (periodicFemNodalEquiv hN).injective; ext j; simp
  right_inv V := by ext j i; fin_cases i <;> simp

@[simp, grind =]
theorem periodicFemVecNodalEquiv_apply {N : ℕ} (hN : 0 < N) (X : PeriodicFemVec N) (j : Fin N) :
    periodicFemVecNodalEquiv hN X j =
      PeriodicH1Vec.eval (fun i ↦ (X i).1) (meshNode N j.castSucc) := by rfl

@[simp]
theorem eval_periodicFemVecNodalEquiv_symm_castSucc {N : ℕ} (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    PeriodicH1Vec.eval (fun i ↦ ((periodicFemVecNodalEquiv hN).symm v i).1)
      (meshNode N j.castSucc) = v j :=
  congrFun ((periodicFemVecNodalEquiv hN).apply_symm_apply v) j

@[simp]
theorem eval_periodicFemVecNodalEquiv_symm_succ {N : ℕ} (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    PeriodicH1Vec.eval (fun i ↦ ((periodicFemVecNodalEquiv hN).symm v i).1)
      (meshNode N j.succ) = v ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ := by
  ext i; simp only [PeriodicH1Vec.eval_apply]
  change PeriodicH1.eval ((periodicFemNodalEquiv hN).symm (fun k ↦ v k i)).1
    (meshNode N j.succ) = v ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ i
  rw [eval_periodicFemNodalEquiv_symm_succ]

/-- Cellwise constant vector weak derivative for polygonal curves
$\boldsymbol{X} \in [\mathbb{K}_p^h]^2$ on `meshOpenCell N j`. -/
theorem deriv_periodicFemVec_ae_eq_on_meshOpenCell {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    ∀ᵐ ρ ∂MeasureTheory.volume.restrict (meshOpenCell N j),
      PeriodicH1Vec.deriv (fun i ↦ (X i).1) ρ =
        (N : ℝ) •
          (PeriodicH1Vec.eval (fun i ↦ (X i).1) (meshNode N j.succ) -
            PeriodicH1Vec.eval (fun i ↦ (X i).1) (meshNode N j.castSucc)) := by
  have hall : ∀ᵐ ρ ∂MeasureTheory.volume.restrict (meshOpenCell N j),
      ∀ i : Fin 2, H1Unit.deriv (X i).1.1 ρ =
        (H1Unit.eval (X i).1.1 (meshNode N j.succ) -
          H1Unit.eval (X i).1.1 (meshNode N j.castSucc)) * (N : ℝ) :=
    ae_all_iff.mpr fun i ↦
      deriv_ae_eq_on_meshOpenCell ((mem_periodicFemSubspace_iff (X i).1).mp (X i).2) j
  filter_upwards [hall] with ρ hρ
  ext i
  simpa only [PeriodicH1Vec.deriv_apply, PeriodicH1.deriv_apply, PiLp.smul_apply,
    PiLp.sub_apply, PeriodicH1Vec.eval_apply, PeriodicH1.eval_def, smul_eq_mul, mul_comm]
    using hρ i

/-- Cellwise affine evaluation formula for polygonal curves
$\boldsymbol{X} \in [\mathbb{K}_p^h]^2$ on `meshCell N j`. -/
theorem eval_periodicFemVec_eq_affine_on_meshCell {N : ℕ} (X : PeriodicFemVec N) (j : Fin N)
    {ρ : ℝ} (hρ : ρ ∈ meshCell N j) :
    PeriodicH1Vec.eval (fun i ↦ (X i).1) ρ =
      PeriodicH1Vec.eval (fun i ↦ (X i).1) (meshNode N j.castSucc) +
        ((N : ℝ) * (ρ - meshNode N j.castSucc)) •
          (PeriodicH1Vec.eval (fun i ↦ (X i).1) (meshNode N j.succ) -
            PeriodicH1Vec.eval (fun i ↦ (X i).1) (meshNode N j.castSucc)) := by
  ext i
  have hmem : (X i).1.1 ∈ femSubmodule N := (mem_periodicFemSubspace_iff (X i).1).mp (X i).2
  simp only [PeriodicH1Vec.eval_apply, PeriodicH1.eval_def, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  rw [eval_eq_affine_on_meshCell hmem j hρ]; ring

/-- For $N > 0$, $\dim_{\mathbb{R}} [\mathbb{K}_p^h]^2 = 2 N$. -/
@[simp]
theorem finrank_periodicFemVec {N : ℕ} (hN : 0 < N) :
    Module.finrank ℝ (PeriodicFemVec N) = 2 * N := by
  have : FiniteDimensional ℝ (PeriodicFem N) := finiteDimensional_periodicFem hN
  rw [Module.finrank_pi_fintype]
  simp [finrank_periodicFemSubspace hN, two_mul]

/-! ### 3. Subspace Separation and Sharpness Benchmarks -/

/-- The coordinate function $\rho \mapsto \rho$ lifted to $H^1(\mathbb{I})$ belongs to
$\mathbb{K}^h$ for every $N$, yet fails periodicity $u(0) = u(1)$, witnessing the strict inclusion
$\mathbb{K}_p^h < \mathbb{K}^h$. -/
theorem exists_mem_femSubmodule_not_mem_periodicH1Submodule (N : ℕ) :
    ∃ u : H1Unit, u ∈ femSubmodule N ∧ u ∉ periodicH1Submodule := by
  have hlip : LipschitzOnWith 1 (fun ρ : ℝ ↦ ρ) (Set.Icc (0 : ℝ) 1) :=
    LipschitzWith.id.lipschitzOnWith
  refine ⟨H1Unit.ofLipschitzOn hlip, fun j ↦ ⟨Polynomial.X,
    Polynomial.mem_degreeLE.mpr Polynomial.degree_X_le, fun ρ hρ ↦ ?_⟩, ?_⟩
  · rw [H1Unit.eval_ofLipschitzOn hlip (meshCell_subset_Icc j hρ), Polynomial.eval_X]
  · rw [mem_periodicH1Submodule_iff,
      H1Unit.eval_ofLipschitzOn hlip (Set.left_mem_Icc.mpr zero_le_one),
      H1Unit.eval_ofLipschitzOn hlip (Set.right_mem_Icc.mpr zero_le_one)]
    exact zero_ne_one

/-- For $N = 0$, the nodal equivalence hypothesis $0 < N$ is sharp: `femSubmodule 0 = ⊤`, so
`PeriodicFem 0` contains distinct constants whereas `Fin 0 → ℝ` is subsingleton. -/
theorem nontrivial_periodicFem_zero : Nontrivial (PeriodicFem 0) :=
  ⟨PeriodicFem.const 0 0, PeriodicFem.const 0 1, fun h ↦ by
    have h0 := congrArg (fun u : PeriodicFem 0 ↦ PeriodicH1.eval u.1 0) h
    simp at h0⟩

end Papers.arxiv_2501_16660
