module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Troppens, Mathieu Besançon, St.
   Elmo Wilken, Sebastian Pokutta, "Mixed-Integer Optimization for Loopless Flux Distributions
   in Metabolic Networks", arXiv:2502.00807, https://arxiv.org/abs/2502.00807. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2502_00807.LooplessFBA

import PaperLib.Optimization.Benders.IntegerLShaped

/-!
# Indicator and Big-$M$ Mixed-Integer Reformulations of Loopless FBA

This module formalizes under standard Lean axioms the mixed-integer indicator and Big-$M$
reformulations of loopless Flux Balance Analysis (`ll-FBA`) from Troppens, Besançon, Wilken, and
Pokutta, *Mixed-Integer Optimization for Loopless Flux Distributions in Metabolic Networks*
(`arXiv:2502.00807`).

Specifically, for finite index types of internal metabolites `m`, reactions `n`, and internal
reactions `k` embedded via `ι : k ↪ n`:

1. **Indicator MIP Reformulation (`ll-FBA (indicator)`)**: joint feasibility
   `IsIndicatorFeasible`, projected flux set `indicatorFluxSet`, optimality `IsIndicatorOptimal`,
   uniqueness of the binary direction indicator `a` when `0 < ε`, and unconditional exact
   equivalence with the $\varepsilon$-separated disjunctive `ll-FBA` model across all parameters.
2. **Flux-Bound Big-$M$ Constant, Printed Single-$M$ MIP, and Decoupled Two-Constant Repair**:
   the maximal absolute flux bound `fluxBoundBigM l u`, its agreement with `Finset.univ.sup'` on
   nonempty reaction sets, FBA flux bounding `|v j| ≤ fluxBoundBigM l u`, the printed single-$M$
   model (`IsBigMFeasible`, `bigMFluxSet`, `IsBigMOptimal`), and the decoupled two-constant model
   (`IsDecoupledBigMFeasible`, `decoupledBigMFluxSet`, `IsDecoupledBigMOptimal`) separating flux
   bounds `Mv` from thermodynamic driving-force bounds `MΔ`.
3. **Unconditional Soundness, Pointwise Exactness, and Global Finite Big-$M$ Thresholds**:
   unconditional soundness of both Big-$M$ models into `IsIndicatorFeasible` and
   `IsLooplessFeasible`, pointwise characterization via `|v (ι i)| ≤ Mv` and `|Δμ i| ≤ MΔ` for
   `0 ≤ ε`, and existence for every finite network and `0 ≤ ε` of finite thresholds `MΔ₀` and
   `M₀` above which `decoupledBigMFluxSet` and `bigMFluxSet` coincide with `looplessFluxSet`.
4. **Worked Five-Reaction Benchmark Instantiation**: exact verification that on `loopExampleS`
   with `ε = 1`, `fluxBoundBigM = 30` suffices for `bigMFluxSet = looplessFluxSet`.
5. **Pathway-with-Bypass Counterexample for `bigM = fluxBoundBigM l u`**: a four-metabolite,
   six-reaction unimolecular network `bypassExampleS` with nonzero reaction columns, flux box
   `[0, 2]^6`, `ε = 1`, and `fluxBoundBigM = 2`, on which the unique `ll-FBA` optimum
   `bypassExampleFlux` (objective `6`) is cut off by `bigMFluxSet` at `M = 2` (whose maximum
   objective drops to `0`), while decoupling `MΔ = 3` (or taking unified `M = 3`) restores exact
   equality with `looplessFluxSet`.

## Main declarations

- `Papers.arxiv_2502_00807.IsIndicatorFeasible`, `Papers.arxiv_2502_00807.indicatorFluxSet`,
  `Papers.arxiv_2502_00807.IsIndicatorOptimal`,
  `Papers.arxiv_2502_00807.exists_isIndicatorFeasible_iff_isLooplessFeasible`,
  `Papers.arxiv_2502_00807.indicatorFluxSet_eq_looplessFluxSet`,
  `Papers.arxiv_2502_00807.isIndicatorOptimal_iff_isLooplessOptimal`: indicator MIP model and
  unconditional equivalence with `ll-FBA`.
- `Papers.arxiv_2502_00807.fluxBoundBigM`, `Papers.arxiv_2502_00807.fluxBoundBigM_eq_sup'`,
  `Papers.arxiv_2502_00807.abs_le_fluxBoundBigM_of_isFBAFeasible`,
  `Papers.arxiv_2502_00807.IsBigMFeasible`, `Papers.arxiv_2502_00807.bigMFluxSet`,
  `Papers.arxiv_2502_00807.IsBigMOptimal`,
  `Papers.arxiv_2502_00807.IsDecoupledBigMFeasible`,
  `Papers.arxiv_2502_00807.decoupledBigMFluxSet`,
  `Papers.arxiv_2502_00807.IsDecoupledBigMOptimal`: single-constant and decoupled Big-$M$ MIPs.
- `Papers.arxiv_2502_00807.IsDecoupledBigMFeasible.isIndicatorFeasible`,
  `Papers.arxiv_2502_00807.bigMFluxSet_subset_looplessFluxSet`,
  `Papers.arxiv_2502_00807.isDecoupledBigMFeasible_iff_isIndicatorFeasible_and_bounds`,
  `Papers.arxiv_2502_00807.exists_thermodynamic_bigM_exact`,
  `Papers.arxiv_2502_00807.exists_unified_bigM_exact`: soundness, pointwise exactness, and
  global existence of finite exact Big-$M$ thresholds.
- `Papers.arxiv_2502_00807.fluxBoundBigM_loopExample`,
  `Papers.arxiv_2502_00807.bigMFluxSet_loopExample_fluxBoundBigM_eq_looplessFluxSet`: benchmark
  exactness on the five-reaction loop network.
- `Papers.arxiv_2502_00807.bypassExampleS`, `Papers.arxiv_2502_00807.bypassExampleFlux`,
  `Papers.arxiv_2502_00807.isLooplessOptimal_bypassExampleFlux`,
  `Papers.arxiv_2502_00807.bypassExampleFlux_notMem_bigMFluxSet_fluxBoundBigM`,
  `Papers.arxiv_2502_00807.decoupledBigMFluxSet_bypassExample_three_eq_looplessFluxSet`:
  pathway-with-bypass counterexample and decoupled repair.

## Source correspondence

Source file `loopless_fluxes_with_mixed_integer_optimization.tex`
(`arXiv:2502.00807`, Section 3.1, lines 317–344):

- `\label{ll-FBA (indicator)}` (lines 320–332): `IsIndicatorFeasible`, `indicatorFluxSet`,
  `IsIndicatorOptimal`, `IsIndicatorFeasible.isLooplessFeasible`,
  `exists_isIndicatorFeasible_iff_isLooplessFeasible`, `indicatorFluxSet_eq_looplessFluxSet`,
  `isIndicatorOptimal_iff_isLooplessOptimal`.
- `\label{ll-FBA (big-M)}` (lines 333–344): `fluxBoundBigM`, `fluxBoundBigM_eq_sup'`,
  `abs_le_fluxBoundBigM_of_isFBAFeasible`, `IsBigMFeasible`, `bigMFluxSet`, `IsBigMOptimal`,
  `IsDecoupledBigMFeasible`, `decoupledBigMFluxSet`, `IsDecoupledBigMOptimal`,
  `isDecoupledBigMFeasible_iff_isIndicatorFeasible_and_bounds`,
  `exists_thermodynamic_bigM_exact`, `exists_unified_bigM_exact`,
  `bigMFluxSet_loopExample_fluxBoundBigM_eq_looplessFluxSet`.

## Formalization Notes

In `arXiv:2502.00807`, Section 3.1 (`\label{ll-FBA (big-M)}`, lines 334–344), a single scalar
constant $M$ defined on line 343 as the maximal absolute value of the flux bounds $\mathbf{l},
\mathbf{u}$ (with $\epsilon = 1$) is used simultaneously to bound reaction fluxes $v_i$ on line 339
and Gibbs free energy differences $\Delta^\mu_i = (\mathbf{S}_{\mathcal{I}}^\intercal
\boldsymbol{\mu})_i$ on line 338. While $M_v = \max_j \max(|l_j|, |u_j|)$ validly bounds every
FBA-feasible flux (`abs_le_fluxBoundBigM_of_isFBAFeasible`), active series pathways of $L$
internal reactions force at least $|\Delta^\mu_i| \ge L \epsilon$ across a parallel internal
reaction independently of the flux bound scale. On the four-metabolite, six-reaction unimolecular
pathway-with-bypass network `bypassExampleS` (`l = 0`, `u = 2`, `ε = 1`, `fluxBoundBigM = 2`), the
unique loopless optimum `bypassExampleFlux` has objective value `6`
(`isLooplessOptimal_bypassExampleFlux`), whereas `bigMFluxSet` at `M = fluxBoundBigM = 2` excludes
`bypassExampleFlux` (`bypassExampleFlux_notMem_bigMFluxSet_fluxBoundBigM`) and attains maximum
objective value `0` (`isBigMOptimal_zero_fluxBoundBigM`). Decoupling the constants into `(Mv, MΔ)`
with sufficiently large `MΔ` (`exists_thermodynamic_bigM_exact`, or `MΔ = 3` on `bypassExampleS`)
or choosing a sufficiently large unified constant `bigM` (`exists_unified_bigM_exact`) restores
exact equality with `looplessFluxSet`.
-/

@[expose] public section

namespace Papers.arxiv_2502_00807

open scoped Matrix

/-! ### 1. Indicator Mixed-Integer Reformulation (`ll-FBA (indicator)`) -/

/-- Joint feasibility of `(v, a, Δμ, μ)` in the indicator mixed-integer reformulation of loopless
FBA: `v` is FBA-feasible, `a : k → ℝ` is a binary vector selecting between forward (`a i = 1`,
implying `0 ≤ v (ι i)` and `Δμ i ≤ -ε`) and backward (`a i = 0`, implying `v (ι i) ≤ 0` and
`ε ≤ Δμ i`) thermodynamic regimes on each internal reaction, and
`Δμ = (internalMatrix S ι)ᵀ *ᵥ μ`. -/
def IsIndicatorFeasible {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε : ℝ) (v : n → ℝ) (a Δμ : k → ℝ) (μ : m → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧
    (∀ i : k, a i = 1 → 0 ≤ v (ι i)) ∧
    (∀ i : k, a i = 1 → Δμ i ≤ -ε) ∧
    (∀ i : k, a i = 0 → v (ι i) ≤ 0) ∧
    (∀ i : k, a i = 0 → ε ≤ Δμ i) ∧
    Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
    Optimization.IsBinaryVec a

/-- Definitional equality for `IsIndicatorFeasible`. -/
lemma isIndicatorFeasible_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) (v : n → ℝ) (a Δμ : k → ℝ) (μ : m → ℝ) :
    IsIndicatorFeasible S ι l u ε v a Δμ μ =
      (IsFBAFeasible S l u v ∧
        (∀ i : k, a i = 1 → 0 ≤ v (ι i)) ∧
        (∀ i : k, a i = 1 → Δμ i ≤ -ε) ∧
        (∀ i : k, a i = 0 → v (ι i) ≤ 0) ∧
        (∀ i : k, a i = 0 → ε ≤ Δμ i) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        Optimization.IsBinaryVec a) := rfl

/-- Unfolding characterization of `IsIndicatorFeasible`. -/
@[simp, grind =]
lemma isIndicatorFeasible_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {a Δμ : k → ℝ} {μ : m → ℝ} :
    IsIndicatorFeasible S ι l u ε v a Δμ μ ↔
      IsFBAFeasible S l u v ∧
        (∀ i : k, a i = 1 → 0 ≤ v (ι i)) ∧
        (∀ i : k, a i = 1 → Δμ i ≤ -ε) ∧
        (∀ i : k, a i = 0 → v (ι i) ≤ 0) ∧
        (∀ i : k, a i = 0 → ε ≤ Δμ i) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        Optimization.IsBinaryVec a := Iff.rfl

/-- Projection onto flux space `n → ℝ` of the feasible set of the indicator MIP reformulation. -/
def indicatorFluxSet {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε : ℝ) : Set (n → ℝ) :=
  {v | ∃ (a Δμ : k → ℝ) (μ : m → ℝ), IsIndicatorFeasible S ι l u ε v a Δμ μ}

/-- Definitional equality for `indicatorFluxSet`. -/
lemma indicatorFluxSet_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε : ℝ) :
    indicatorFluxSet S ι l u ε =
      {v | ∃ (a Δμ : k → ℝ) (μ : m → ℝ), IsIndicatorFeasible S ι l u ε v a Δμ μ} := rfl

/-- Membership characterization of `indicatorFluxSet`. -/
@[simp, grind =]
lemma mem_indicatorFluxSet_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} :
    v ∈ indicatorFluxSet S ι l u ε ↔
      ∃ (a Δμ : k → ℝ) (μ : m → ℝ), IsIndicatorFeasible S ι l u ε v a Δμ μ := Iff.rfl

/-- Optimality of `v : n → ℝ` for the indicator MIP reformulation maximizing `c ⬝ᵥ w` over
`indicatorFluxSet S ι l u ε`. -/
def IsIndicatorOptimal {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u c : n → ℝ) (ε : ℝ) (v : n → ℝ) : Prop :=
  v ∈ indicatorFluxSet S ι l u ε ∧ IsMaxOn (fun w ↦ c ⬝ᵥ w) (indicatorFluxSet S ι l u ε) v

/-- Definitional equality for `IsIndicatorOptimal`. -/
lemma isIndicatorOptimal_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u c : n → ℝ) (ε : ℝ) (v : n → ℝ) :
    IsIndicatorOptimal S ι l u c ε v =
      (v ∈ indicatorFluxSet S ι l u ε ∧
        IsMaxOn (fun w ↦ c ⬝ᵥ w) (indicatorFluxSet S ι l u ε) v) := rfl

/-- Pointwise optimality characterization of `IsIndicatorOptimal`. -/
@[simp, grind =]
lemma isIndicatorOptimal_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u c : n → ℝ} {ε : ℝ} {v : n → ℝ} :
    IsIndicatorOptimal S ι l u c ε v ↔
      v ∈ indicatorFluxSet S ι l u ε ∧ ∀ w ∈ indicatorFluxSet S ι l u ε, c ⬝ᵥ w ≤ c ⬝ᵥ v :=
  and_congr_right' isMaxOn_iff

/-- Every indicator-feasible tuple has an FBA-feasible flux vector. -/
lemma IsIndicatorFeasible.isFBAFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {a Δμ : k → ℝ}
    {μ : m → ℝ} (h : IsIndicatorFeasible S ι l u ε v a Δμ μ) :
    IsFBAFeasible S l u v :=
  (isIndicatorFeasible_iff.mp h).1

/-- Strict forward flux `0 < v (ι i)` forces `a i = 1` in any indicator-feasible solution. -/
lemma IsIndicatorFeasible.eq_one_of_flux_pos {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {a Δμ : k → ℝ}
    {μ : m → ℝ} (h : IsIndicatorFeasible S ι l u ε v a Δμ μ) {i : k} (hpos : 0 < v (ι i)) :
    a i = 1 := by
  rcases isIndicatorFeasible_iff.mp h with ⟨_, _, _, hv0, _, _, hbin⟩
  exact (Optimization.isBinaryVec_iff.mp hbin i).eq_one_of_ne_zero fun ha0 ↦
    (hv0 i ha0).not_gt hpos

/-- Strict backward flux `v (ι i) < 0` forces `a i = 0` in any indicator-feasible solution. -/
lemma IsIndicatorFeasible.eq_zero_of_flux_neg {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {a Δμ : k → ℝ}
    {μ : m → ℝ} (h : IsIndicatorFeasible S ι l u ε v a Δμ μ) {i : k} (hneg : v (ι i) < 0) :
    a i = 0 := by
  rcases isIndicatorFeasible_iff.mp h with ⟨_, hv1, _, _, _, _, hbin⟩
  exact (Optimization.isBinaryVec_iff.mp hbin i).eq_zero_of_ne_one fun ha1 ↦
    (hv1 i ha1).not_gt hneg

/-- When `0 < ε`, the binary indicator `a` in `IsIndicatorFeasible S ι l u ε v a Δμ μ` is uniquely
determined by `Δμ` via `a i = 1 ↔ Δμ i ≤ -ε`. -/
theorem IsIndicatorFeasible.eq_one_iff_of_pos {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {a Δμ : k → ℝ}
    {μ : m → ℝ} (hε : 0 < ε) (h : IsIndicatorFeasible S ι l u ε v a Δμ μ) (i : k) :
    a i = 1 ↔ Δμ i ≤ -ε := by
  rcases isIndicatorFeasible_iff.mp h with ⟨_, _, hΔ1, _, hΔ0, _, hbin⟩
  refine ⟨hΔ1 i, fun hle ↦ ?_⟩
  exact (Optimization.isBinaryVec_iff.mp hbin i).eq_one_of_ne_zero fun ha0 ↦ by
    linarith [hΔ0 i ha0]

/-- Every indicator-feasible tuple `(v, a, Δμ, μ)` satisfies `IsLooplessFeasible S ι l u ε v Δμ μ`
after dropping the binary indicator vector `a`. -/
theorem IsIndicatorFeasible.isLooplessFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {a Δμ : k → ℝ}
    {μ : m → ℝ} (h : IsIndicatorFeasible S ι l u ε v a Δμ μ) :
    IsLooplessFeasible S ι l u ε v Δμ μ := by
  rcases isIndicatorFeasible_iff.mp h with ⟨hfba, hv1, hΔ1, hv0, hΔ0, hμ, hbin⟩
  refine isLooplessFeasible_iff.mpr ⟨hfba, fun i ↦ ?_, hμ⟩
  rcases (Optimization.isBinary_iff (a i)).mp (Optimization.isBinaryVec_iff.mp hbin i) with
    ha0 | ha1
  · exact Or.inr ⟨hv0 i ha0, hΔ0 i ha0⟩
  · exact Or.inl ⟨hv1 i ha1, hΔ1 i ha1⟩

/-- Every disjunctive `ll-FBA`-feasible triple `(v, Δμ, μ)` admits a binary direction indicator
vector `a : k → ℝ` satisfying `IsIndicatorFeasible S ι l u ε v a Δμ μ`. -/
theorem IsLooplessFeasible.exists_isIndicatorFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {Δμ : k → ℝ}
    {μ : m → ℝ} (h : IsLooplessFeasible S ι l u ε v Δμ μ) :
    ∃ a : k → ℝ, IsIndicatorFeasible S ι l u ε v a Δμ μ := by
  classical
  rcases isLooplessFeasible_iff.mp h with ⟨hfba, hdisj, hμ⟩
  let a : k → ℝ := fun i ↦ if 0 ≤ v (ι i) ∧ Δμ i ≤ -ε then 1 else 0
  refine ⟨a, isIndicatorFeasible_iff.mpr ⟨hfba, fun i ha1 ↦ ?_, fun i ha1 ↦ ?_, fun i ha0 ↦ ?_,
    fun i ha0 ↦ ?_, hμ, Optimization.isBinaryVec_iff.mpr fun i ↦ Optimization.isBinary_ite _⟩⟩
  · dsimp only [a] at ha1
    split_ifs at ha1 with hi
    · exact hi.1
    · norm_num at ha1
  · dsimp only [a] at ha1
    split_ifs at ha1 with hi
    · exact hi.2
    · norm_num at ha1
  · dsimp only [a] at ha0
    split_ifs at ha0 with hi
    · norm_num at ha0
    · exact ((hdisj i).resolve_left hi).1
  · dsimp only [a] at ha0
    split_ifs at ha0 with hi
    · norm_num at ha0
    · exact ((hdisj i).resolve_left hi).2

/-- **Exact equivalence of indicator and disjunctive feasibility.** A triple `(v, Δμ, μ)` admits a
binary indicator vector `a : k → ℝ` satisfying `IsIndicatorFeasible S ι l u ε v a Δμ μ` if and
only if `IsLooplessFeasible S ι l u ε v Δμ μ`. -/
theorem exists_isIndicatorFeasible_iff_isLooplessFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {Δμ : k → ℝ}
    {μ : m → ℝ} :
    (∃ a : k → ℝ, IsIndicatorFeasible S ι l u ε v a Δμ μ) ↔
      IsLooplessFeasible S ι l u ε v Δμ μ :=
  ⟨fun ⟨_, h⟩ ↦ h.isLooplessFeasible, IsLooplessFeasible.exists_isIndicatorFeasible⟩

/-- **Exact equality of projected feasible flux sets.** The indicator MIP reformulation has the
exact same feasible flux set as the disjunctive `ll-FBA` model. -/
theorem indicatorFluxSet_eq_looplessFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) :
    indicatorFluxSet S ι l u ε = looplessFluxSet S ι l u ε := by
  ext v
  simp only [mem_indicatorFluxSet_iff, mem_looplessFluxSet_iff]
  exact ⟨fun ⟨a, Δμ, μ, h⟩ ↦ ⟨Δμ, μ, h.isLooplessFeasible⟩,
    fun ⟨Δμ, μ, h⟩ ↦ let ⟨a, ha⟩ := h.exists_isIndicatorFeasible; ⟨a, Δμ, μ, ha⟩⟩

/-- **Exact equivalence of indicator and disjunctive optimality.** A flux vector `v : n → ℝ` is
optimal for the indicator MIP reformulation if and only if it is optimal for `ll-FBA`. -/
theorem isIndicatorOptimal_iff_isLooplessOptimal {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u c : n → ℝ} {ε : ℝ} {v : n → ℝ} :
    IsIndicatorOptimal S ι l u c ε v ↔ IsLooplessOptimal S ι l u c ε v := by
  rw [isIndicatorOptimal_def, isLooplessOptimal_def, indicatorFluxSet_eq_looplessFluxSet]

/-- The indicator MIP feasible flux set is compact in `n → ℝ`. -/
theorem isCompact_indicatorFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) :
    IsCompact (indicatorFluxSet S ι l u ε) := by
  rw [indicatorFluxSet_eq_looplessFluxSet]
  exact isCompact_looplessFluxSet S ι l u ε

/-- Every nonempty indicator MIP feasible flux set admits an optimal flux vector. -/
theorem exists_isIndicatorOptimal_of_nonempty {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} (c : n → ℝ) {ε : ℝ}
    (hne : (indicatorFluxSet S ι l u ε).Nonempty) :
    ∃ v : n → ℝ, IsIndicatorOptimal S ι l u c ε v := by
  rw [indicatorFluxSet_eq_looplessFluxSet] at hne
  obtain ⟨v, hv⟩ := exists_isLooplessOptimal_of_nonempty c hne
  exact ⟨v, isIndicatorOptimal_iff_isLooplessOptimal.mpr hv⟩

/-! ### 2. Flux-Bound Big-$M$ Constant, Single-Constant MIP, and Decoupled Two-Constant MIP -/

/-- Maximal absolute value of the reaction flux bounds `l, u : n → ℝ` across all reactions `j : n`
(defaulting to `0` when `n` is empty). -/
def fluxBoundBigM {n : Type*} [Fintype n] (l u : n → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun j ↦ max |l j| |u j|)

/-- Definitional equality for `fluxBoundBigM`. -/
lemma fluxBoundBigM_def {n : Type*} [Fintype n] (l u : n → ℝ) :
    fluxBoundBigM l u = Finset.univ.fold max 0 (fun j ↦ max |l j| |u j|) := rfl

/-- Upper-bound characterization of `fluxBoundBigM l u`. -/
theorem fluxBoundBigM_le_iff {n : Type*} [Fintype n] {l u : n → ℝ} {M : ℝ} :
    fluxBoundBigM l u ≤ M ↔ 0 ≤ M ∧ ∀ j : n, max |l j| |u j| ≤ M := by
  rw [fluxBoundBigM_def, Finset.fold_max_le]
  exact and_congr_right fun _ ↦ ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- The flux-bound Big-$M$ constant `fluxBoundBigM l u` is always nonnegative. -/
theorem fluxBoundBigM_nonneg {n : Type*} [Fintype n] (l u : n → ℝ) :
    0 ≤ fluxBoundBigM l u := by
  rw [fluxBoundBigM_def]
  exact (Finset.le_fold_max 0).mpr (Or.inl le_rfl)

/-- For every reaction `j : n`, `max |l j| |u j| ≤ fluxBoundBigM l u`. -/
lemma max_abs_bounds_le_fluxBoundBigM {n : Type*} [Fintype n] (l u : n → ℝ) (j : n) :
    max |l j| |u j| ≤ fluxBoundBigM l u := by
  rw [fluxBoundBigM_def]
  exact (Finset.le_fold_max _).mpr (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)

/-- Every lower bound magnitude `|l j|` is bounded above by `fluxBoundBigM l u`. -/
theorem abs_lower_le_fluxBoundBigM {n : Type*} [Fintype n] (l u : n → ℝ) (j : n) :
    |l j| ≤ fluxBoundBigM l u :=
  (le_max_left _ _).trans (max_abs_bounds_le_fluxBoundBigM l u j)

/-- Every upper bound magnitude `|u j|` is bounded above by `fluxBoundBigM l u`. -/
theorem abs_upper_le_fluxBoundBigM {n : Type*} [Fintype n] (l u : n → ℝ) (j : n) :
    |u j| ≤ fluxBoundBigM l u :=
  (le_max_right _ _).trans (max_abs_bounds_le_fluxBoundBigM l u j)

/-- Every FBA-feasible flux vector `v` satisfies `|v j| ≤ fluxBoundBigM l u` on all reactions. -/
theorem abs_le_fluxBoundBigM_of_isFBAFeasible {m n : Type*} [Fintype n] {S : Matrix m n ℝ}
    {l u v : n → ℝ} (hv : IsFBAFeasible S l u v) (j : n) :
    |v j| ≤ fluxBoundBigM l u := by
  rcases isFBAFeasible_iff.mp hv with ⟨_, hlv, hvu⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [neg_abs_le (l j), abs_lower_le_fluxBoundBigM l u j, hlv j]
  · linarith [le_abs_self (u j), abs_upper_le_fluxBoundBigM l u j, hvu j]

/-- On a nonempty reaction index type `n`, `fluxBoundBigM l u` equals the supremum
`Finset.univ.sup' Finset.univ_nonempty (fun j ↦ max |l j| |u j|)` of the absolute flux bounds. -/
theorem fluxBoundBigM_eq_sup' {n : Type*} [Fintype n] [Nonempty n] (l u : n → ℝ) :
    fluxBoundBigM l u = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ max |l j| |u j|) := by
  refine le_antisymm (fluxBoundBigM_le_iff.mpr ⟨?_, fun j ↦ ?_⟩) ?_
  · obtain ⟨j₀⟩ := ‹Nonempty n›
    have h0 : 0 ≤ max |l j₀| |u j₀| := (abs_nonneg (l j₀)).trans (le_max_left _ _)
    exact h0.trans
      (Finset.le_sup' (fun j ↦ max |l j| |u j|) (Finset.mem_univ j₀))
  · exact Finset.le_sup' (fun k ↦ max |l k| |u k|) (Finset.mem_univ j)
  · exact Finset.sup'_le _ _ fun j _ ↦ max_abs_bounds_le_fluxBoundBigM l u j

/-- Joint feasibility of `(v, a, Δμ, μ)` in the single-constant Big-$M$ mixed-integer formulation
of loopless FBA with threshold `ε` and shared Big-$M$ scalar `bigM`. -/
def IsBigMFeasible {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε bigM : ℝ) (v : n → ℝ) (a Δμ : k → ℝ) (μ : m → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧
    (∀ i : k, -bigM * a i + ε * (1 - a i) ≤ Δμ i ∧ Δμ i ≤ -ε * a i + bigM * (1 - a i)) ∧
    (∀ i : k, -bigM * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ bigM * a i) ∧
    Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
    Optimization.IsBinaryVec a

/-- Definitional equality for `IsBigMFeasible`. -/
lemma isBigMFeasible_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε bigM : ℝ) (v : n → ℝ) (a Δμ : k → ℝ) (μ : m → ℝ) :
    IsBigMFeasible S ι l u ε bigM v a Δμ μ =
      (IsFBAFeasible S l u v ∧
        (∀ i : k, -bigM * a i + ε * (1 - a i) ≤ Δμ i ∧ Δμ i ≤ -ε * a i + bigM * (1 - a i)) ∧
        (∀ i : k, -bigM * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ bigM * a i) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        Optimization.IsBinaryVec a) := rfl

/-- Unfolding characterization of `IsBigMFeasible`. -/
@[simp, grind =]
lemma isBigMFeasible_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε bigM : ℝ} {v : n → ℝ} {a Δμ : k → ℝ} {μ : m → ℝ} :
    IsBigMFeasible S ι l u ε bigM v a Δμ μ ↔
      IsFBAFeasible S l u v ∧
        (∀ i : k, -bigM * a i + ε * (1 - a i) ≤ Δμ i ∧ Δμ i ≤ -ε * a i + bigM * (1 - a i)) ∧
        (∀ i : k, -bigM * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ bigM * a i) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        Optimization.IsBinaryVec a := Iff.rfl

/-- Projection onto flux space `n → ℝ` of the single-constant Big-$M$ MIP feasible set. -/
def bigMFluxSet {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε bigM : ℝ) : Set (n → ℝ) :=
  {v | ∃ (a Δμ : k → ℝ) (μ : m → ℝ), IsBigMFeasible S ι l u ε bigM v a Δμ μ}

/-- Definitional equality for `bigMFluxSet`. -/
lemma bigMFluxSet_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε bigM : ℝ) :
    bigMFluxSet S ι l u ε bigM =
      {v | ∃ (a Δμ : k → ℝ) (μ : m → ℝ), IsBigMFeasible S ι l u ε bigM v a Δμ μ} := rfl

/-- Membership characterization of `bigMFluxSet`. -/
@[simp, grind =]
lemma mem_bigMFluxSet_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε bigM : ℝ} {v : n → ℝ} :
    v ∈ bigMFluxSet S ι l u ε bigM ↔
      ∃ (a Δμ : k → ℝ) (μ : m → ℝ), IsBigMFeasible S ι l u ε bigM v a Δμ μ := Iff.rfl

/-- Optimality of `v : n → ℝ` for the single-constant Big-$M$ MIP maximizing `c ⬝ᵥ w` over
`bigMFluxSet S ι l u ε bigM`. -/
def IsBigMOptimal {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u c : n → ℝ) (ε bigM : ℝ) (v : n → ℝ) : Prop :=
  v ∈ bigMFluxSet S ι l u ε bigM ∧ IsMaxOn (fun w ↦ c ⬝ᵥ w) (bigMFluxSet S ι l u ε bigM) v

/-- Definitional equality for `IsBigMOptimal`. -/
lemma isBigMOptimal_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u c : n → ℝ) (ε bigM : ℝ) (v : n → ℝ) :
    IsBigMOptimal S ι l u c ε bigM v =
      (v ∈ bigMFluxSet S ι l u ε bigM ∧
        IsMaxOn (fun w ↦ c ⬝ᵥ w) (bigMFluxSet S ι l u ε bigM) v) := rfl

/-- Pointwise optimality characterization of `IsBigMOptimal`. -/
@[simp, grind =]
lemma isBigMOptimal_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u c : n → ℝ} {ε bigM : ℝ} {v : n → ℝ} :
    IsBigMOptimal S ι l u c ε bigM v ↔
      v ∈ bigMFluxSet S ι l u ε bigM ∧ ∀ w ∈ bigMFluxSet S ι l u ε bigM, c ⬝ᵥ w ≤ c ⬝ᵥ v :=
  and_congr_right' isMaxOn_iff

/-- Joint feasibility of `(v, a, Δμ, μ)` in the decoupled two-constant Big-$M$ mixed-integer
formulation of loopless FBA, using `Mv` to bound internal reaction fluxes `v (ι i)` and an
independent constant `MΔ` to bound thermodynamic driving forces `Δμ i`. -/
def IsDecoupledBigMFeasible {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε Mv MΔ : ℝ) (v : n → ℝ) (a Δμ : k → ℝ) (μ : m → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧
    (∀ i : k, -MΔ * a i + ε * (1 - a i) ≤ Δμ i ∧ Δμ i ≤ -ε * a i + MΔ * (1 - a i)) ∧
    (∀ i : k, -Mv * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ Mv * a i) ∧
    Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
    Optimization.IsBinaryVec a

/-- Definitional equality for `IsDecoupledBigMFeasible`. -/
lemma isDecoupledBigMFeasible_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε Mv MΔ : ℝ) (v : n → ℝ) (a Δμ : k → ℝ) (μ : m → ℝ) :
    IsDecoupledBigMFeasible S ι l u ε Mv MΔ v a Δμ μ =
      (IsFBAFeasible S l u v ∧
        (∀ i : k, -MΔ * a i + ε * (1 - a i) ≤ Δμ i ∧ Δμ i ≤ -ε * a i + MΔ * (1 - a i)) ∧
        (∀ i : k, -Mv * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ Mv * a i) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        Optimization.IsBinaryVec a) := rfl

/-- Unfolding characterization of `IsDecoupledBigMFeasible`. -/
@[simp, grind =]
lemma isDecoupledBigMFeasible_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε Mv MΔ : ℝ} {v : n → ℝ} {a Δμ : k → ℝ} {μ : m → ℝ} :
    IsDecoupledBigMFeasible S ι l u ε Mv MΔ v a Δμ μ ↔
      IsFBAFeasible S l u v ∧
        (∀ i : k, -MΔ * a i + ε * (1 - a i) ≤ Δμ i ∧ Δμ i ≤ -ε * a i + MΔ * (1 - a i)) ∧
        (∀ i : k, -Mv * (1 - a i) ≤ v (ι i) ∧ v (ι i) ≤ Mv * a i) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ ∧
        Optimization.IsBinaryVec a := Iff.rfl

/-- Projection onto flux space `n → ℝ` of the decoupled two-constant Big-$M$ MIP feasible set. -/
def decoupledBigMFluxSet {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε Mv MΔ : ℝ) : Set (n → ℝ) :=
  {v | ∃ (a Δμ : k → ℝ) (μ : m → ℝ), IsDecoupledBigMFeasible S ι l u ε Mv MΔ v a Δμ μ}

/-- Definitional equality for `decoupledBigMFluxSet`. -/
lemma decoupledBigMFluxSet_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε Mv MΔ : ℝ) :
    decoupledBigMFluxSet S ι l u ε Mv MΔ =
      {v | ∃ (a Δμ : k → ℝ) (μ : m → ℝ), IsDecoupledBigMFeasible S ι l u ε Mv MΔ v a Δμ μ} := rfl

/-- Membership characterization of `decoupledBigMFluxSet`. -/
@[simp, grind =]
lemma mem_decoupledBigMFluxSet_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε Mv MΔ : ℝ} {v : n → ℝ} :
    v ∈ decoupledBigMFluxSet S ι l u ε Mv MΔ ↔
      ∃ (a Δμ : k → ℝ) (μ : m → ℝ), IsDecoupledBigMFeasible S ι l u ε Mv MΔ v a Δμ μ := Iff.rfl

/-- Optimality of `v : n → ℝ` for the decoupled two-constant Big-$M$ MIP maximizing `c ⬝ᵥ w` over
`decoupledBigMFluxSet S ι l u ε Mv MΔ`. -/
def IsDecoupledBigMOptimal {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u c : n → ℝ) (ε Mv MΔ : ℝ) (v : n → ℝ) : Prop :=
  v ∈ decoupledBigMFluxSet S ι l u ε Mv MΔ ∧
    IsMaxOn (fun w ↦ c ⬝ᵥ w) (decoupledBigMFluxSet S ι l u ε Mv MΔ) v

/-- Definitional equality for `IsDecoupledBigMOptimal`. -/
lemma isDecoupledBigMOptimal_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u c : n → ℝ) (ε Mv MΔ : ℝ) (v : n → ℝ) :
    IsDecoupledBigMOptimal S ι l u c ε Mv MΔ v =
      (v ∈ decoupledBigMFluxSet S ι l u ε Mv MΔ ∧
        IsMaxOn (fun w ↦ c ⬝ᵥ w) (decoupledBigMFluxSet S ι l u ε Mv MΔ) v) := rfl

/-- Pointwise optimality characterization of `IsDecoupledBigMOptimal`. -/
@[simp, grind =]
lemma isDecoupledBigMOptimal_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u c : n → ℝ} {ε Mv MΔ : ℝ} {v : n → ℝ} :
    IsDecoupledBigMOptimal S ι l u c ε Mv MΔ v ↔
      v ∈ decoupledBigMFluxSet S ι l u ε Mv MΔ ∧
        ∀ w ∈ decoupledBigMFluxSet S ι l u ε Mv MΔ, c ⬝ᵥ w ≤ c ⬝ᵥ v :=
  and_congr_right' isMaxOn_iff

/-- The single-constant Big-$M$ formulation is the diagonal `Mv = MΔ = bigM` specialization of
`IsDecoupledBigMFeasible`. -/
theorem isBigMFeasible_iff_isDecoupledBigMFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε bigM : ℝ} {v : n → ℝ} {a Δμ : k → ℝ}
    {μ : m → ℝ} :
    IsBigMFeasible S ι l u ε bigM v a Δμ μ ↔
      IsDecoupledBigMFeasible S ι l u ε bigM bigM v a Δμ μ := Iff.rfl

/-- Diagonal `Mv = MΔ = bigM` identity for `bigMFluxSet` and `decoupledBigMFluxSet`. -/
theorem bigMFluxSet_eq_decoupledBigMFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε bigM : ℝ) :
    bigMFluxSet S ι l u ε bigM = decoupledBigMFluxSet S ι l u ε bigM bigM := rfl

/-- Diagonal `Mv = MΔ = bigM` identity for `IsBigMOptimal` and `IsDecoupledBigMOptimal`. -/
theorem isBigMOptimal_iff_isDecoupledBigMOptimal {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u c : n → ℝ} {ε bigM : ℝ} {v : n → ℝ} :
    IsBigMOptimal S ι l u c ε bigM v ↔ IsDecoupledBigMOptimal S ι l u c ε bigM bigM v := Iff.rfl

/-! ### 3. Soundness, Pointwise Exactness, and Global Existence of Exact Big-$M$ Thresholds -/

/-- Enlarging the constants `Mv₁ ≤ Mv₂` and `MΔ₁ ≤ MΔ₂` preserves `IsDecoupledBigMFeasible`. -/
theorem IsDecoupledBigMFeasible.mono {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε Mv₁ Mv₂ MΔ₁ MΔ₂ : ℝ} {v : n → ℝ} {a Δμ : k → ℝ} {μ : m → ℝ}
    (h : IsDecoupledBigMFeasible S ι l u ε Mv₁ MΔ₁ v a Δμ μ)
    (hMv : Mv₁ ≤ Mv₂) (hMΔ : MΔ₁ ≤ MΔ₂) :
    IsDecoupledBigMFeasible S ι l u ε Mv₂ MΔ₂ v a Δμ μ := by
  rcases isDecoupledBigMFeasible_iff.mp h with ⟨hfba, hΔ, hv, hμ, hbin⟩
  refine isDecoupledBigMFeasible_iff.mpr ⟨hfba, fun i ↦ ?_, fun i ↦ ?_, hμ, hbin⟩
  · have hai0 : 0 ≤ a i := (Optimization.isBinaryVec_iff.mp hbin i).nonneg
    have hai1 : 0 ≤ 1 - a i := sub_nonneg.mpr (Optimization.isBinaryVec_iff.mp hbin i).le_one
    exact ⟨by nlinarith [(hΔ i).1], by nlinarith [(hΔ i).2]⟩
  · have hai0 : 0 ≤ a i := (Optimization.isBinaryVec_iff.mp hbin i).nonneg
    have hai1 : 0 ≤ 1 - a i := sub_nonneg.mpr (Optimization.isBinaryVec_iff.mp hbin i).le_one
    exact ⟨by nlinarith [(hv i).1], by nlinarith [(hv i).2]⟩

/-- Monotonicity of `decoupledBigMFluxSet` in both constants `Mv` and `MΔ`. -/
theorem decoupledBigMFluxSet_mono {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) {Mv₁ Mv₂ MΔ₁ MΔ₂ : ℝ}
    (hMv : Mv₁ ≤ Mv₂) (hMΔ : MΔ₁ ≤ MΔ₂) :
    decoupledBigMFluxSet S ι l u ε Mv₁ MΔ₁ ⊆ decoupledBigMFluxSet S ι l u ε Mv₂ MΔ₂ :=
  fun _ ⟨a, Δμ, μ, h⟩ ↦ ⟨a, Δμ, μ, h.mono hMv hMΔ⟩

/-- Monotonicity of `bigMFluxSet` in `bigM`. -/
theorem bigMFluxSet_mono {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) {bigM₁ bigM₂ : ℝ} (hM : bigM₁ ≤ bigM₂) :
    bigMFluxSet S ι l u ε bigM₁ ⊆ bigMFluxSet S ι l u ε bigM₂ :=
  decoupledBigMFluxSet_mono S ι l u ε hM hM

/-- **Unconditional soundness of decoupled Big-$M$ feasibility.** Regardless of the values of `ε`,
`Mv`, and `MΔ`, every decoupled Big-$M$-feasible tuple `(v, a, Δμ, μ)` satisfies
`IsIndicatorFeasible S ι l u ε v a Δμ μ`. -/
theorem IsDecoupledBigMFeasible.isIndicatorFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε Mv MΔ : ℝ} {v : n → ℝ} {a Δμ : k → ℝ}
    {μ : m → ℝ} (h : IsDecoupledBigMFeasible S ι l u ε Mv MΔ v a Δμ μ) :
    IsIndicatorFeasible S ι l u ε v a Δμ μ := by
  rcases isDecoupledBigMFeasible_iff.mp h with ⟨hfba, hΔ, hv, hμ, hbin⟩
  refine isIndicatorFeasible_iff.mpr
    ⟨hfba, fun i ha1 ↦ ?_, fun i ha1 ↦ ?_, fun i ha0 ↦ ?_, fun i ha0 ↦ ?_, hμ, hbin⟩
  · have hvi := (hv i).1
    rw [ha1] at hvi
    linarith
  · have hΔi := (hΔ i).2
    rw [ha1] at hΔi
    linarith
  · have hvi := (hv i).2
    rw [ha0] at hvi
    linarith
  · have hΔi := (hΔ i).1
    rw [ha0] at hΔi
    linarith

/-- Unconditional soundness of decoupled Big-$M$ feasibility into disjunctive `ll-FBA`. -/
theorem IsDecoupledBigMFeasible.isLooplessFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε Mv MΔ : ℝ} {v : n → ℝ} {a Δμ : k → ℝ}
    {μ : m → ℝ} (h : IsDecoupledBigMFeasible S ι l u ε Mv MΔ v a Δμ μ) :
    IsLooplessFeasible S ι l u ε v Δμ μ :=
  h.isIndicatorFeasible.isLooplessFeasible

/-- Unconditional soundness of single-constant Big-$M$ feasibility into `IsIndicatorFeasible`. -/
theorem IsBigMFeasible.isIndicatorFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε bigM : ℝ} {v : n → ℝ} {a Δμ : k → ℝ}
    {μ : m → ℝ} (h : IsBigMFeasible S ι l u ε bigM v a Δμ μ) :
    IsIndicatorFeasible S ι l u ε v a Δμ μ :=
  (isBigMFeasible_iff_isDecoupledBigMFeasible.mp h).isIndicatorFeasible

/-- Unconditional soundness of single-constant Big-$M$ feasibility into `IsLooplessFeasible`. -/
theorem IsBigMFeasible.isLooplessFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε bigM : ℝ} {v : n → ℝ} {a Δμ : k → ℝ}
    {μ : m → ℝ} (h : IsBigMFeasible S ι l u ε bigM v a Δμ μ) :
    IsLooplessFeasible S ι l u ε v Δμ μ :=
  h.isIndicatorFeasible.isLooplessFeasible

/-- For all `ε, Mv, MΔ : ℝ`, `decoupledBigMFluxSet S ι l u ε Mv MΔ ⊆ looplessFluxSet S ι l u ε`. -/
theorem decoupledBigMFluxSet_subset_looplessFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε Mv MΔ : ℝ) :
    decoupledBigMFluxSet S ι l u ε Mv MΔ ⊆ looplessFluxSet S ι l u ε :=
  fun _ ⟨_, Δμ, μ, h⟩ ↦ ⟨Δμ, μ, h.isLooplessFeasible⟩

/-- For all `ε, bigM : ℝ`, `bigMFluxSet S ι l u ε bigM ⊆ looplessFluxSet S ι l u ε`. -/
theorem bigMFluxSet_subset_looplessFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε bigM : ℝ) :
    bigMFluxSet S ι l u ε bigM ⊆ looplessFluxSet S ι l u ε :=
  decoupledBigMFluxSet_subset_looplessFluxSet S ι l u ε bigM bigM

/-- **Pointwise exactness of decoupled Big-$M$ feasibility.** For `0 ≤ ε`, a tuple `(v, a, Δμ, μ)`
satisfies `IsDecoupledBigMFeasible S ι l u ε Mv MΔ v a Δμ μ` if and only if it satisfies
`IsIndicatorFeasible S ι l u ε v a Δμ μ` together with the uniform coordinatewise bounds
`|v (ι i)| ≤ Mv` and `|Δμ i| ≤ MΔ` across all internal reactions `i : k`. -/
theorem isDecoupledBigMFeasible_iff_isIndicatorFeasible_and_bounds {m n k : Type*}
    [Fintype m] [Fintype n] {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ}
    {ε Mv MΔ : ℝ} (hε : 0 ≤ ε) {v : n → ℝ} {a Δμ : k → ℝ} {μ : m → ℝ} :
    IsDecoupledBigMFeasible S ι l u ε Mv MΔ v a Δμ μ ↔
      IsIndicatorFeasible S ι l u ε v a Δμ μ ∧
        (∀ i : k, |v (ι i)| ≤ Mv) ∧ (∀ i : k, |Δμ i| ≤ MΔ) := by
  constructor
  · intro h
    have hind := h.isIndicatorFeasible
    rcases isDecoupledBigMFeasible_iff.mp h with ⟨_, hΔ, hv, _, hbin⟩
    refine ⟨hind, fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases (Optimization.isBinary_iff (a i)).mp
          (Optimization.isBinaryVec_iff.mp hbin i) with ha0 | ha1
      · have hvi := hv i; rw [ha0] at hvi
        exact abs_le.mpr ⟨by linarith [hvi.1], by linarith [hvi.1, hvi.2]⟩
      · have hvi := hv i; rw [ha1] at hvi
        exact abs_le.mpr ⟨by linarith [hvi.1, hvi.2], by linarith [hvi.2]⟩
    · rcases (Optimization.isBinary_iff (a i)).mp
          (Optimization.isBinaryVec_iff.mp hbin i) with ha0 | ha1
      · have hΔi := hΔ i; rw [ha0] at hΔi
        exact abs_le.mpr ⟨by linarith [hΔi.1, hΔi.2], by linarith [hΔi.2]⟩
      · have hΔi := hΔ i; rw [ha1] at hΔi
        exact abs_le.mpr ⟨by linarith [hΔi.1], by linarith [hΔi.1, hΔi.2]⟩
  · rintro ⟨hind, hvBnd, hΔBnd⟩
    rcases isIndicatorFeasible_iff.mp hind with ⟨hfba, hv1, hΔ1, hv0, hΔ0, hμ, hbin⟩
    refine isDecoupledBigMFeasible_iff.mpr ⟨hfba, fun i ↦ ?_, fun i ↦ ?_, hμ, hbin⟩
    · have hΔi := abs_le.mp (hΔBnd i)
      rcases (Optimization.isBinary_iff (a i)).mp
          (Optimization.isBinaryVec_iff.mp hbin i) with ha0 | ha1
      · rw [ha0]; exact ⟨by linarith [hΔ0 i ha0], by linarith [hΔi.2]⟩
      · rw [ha1]; exact ⟨by linarith [hΔi.1], by linarith [hΔ1 i ha1]⟩
    · have hvi := abs_le.mp (hvBnd i)
      rcases (Optimization.isBinary_iff (a i)).mp
          (Optimization.isBinaryVec_iff.mp hbin i) with ha0 | ha1
      · rw [ha0]; exact ⟨by linarith [hvi.1], by linarith [hv0 i ha0]⟩
      · rw [ha1]; exact ⟨by linarith [hv1 i ha1], by linarith [hvi.2]⟩

/-- Pointwise exactness for the single-constant Big-$M$ formulation when `0 ≤ ε`. -/
theorem isBigMFeasible_iff_isIndicatorFeasible_and_bounds {m n k : Type*}
    [Fintype m] [Fintype n] {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ}
    {ε bigM : ℝ} (hε : 0 ≤ ε) {v : n → ℝ} {a Δμ : k → ℝ} {μ : m → ℝ} :
    IsBigMFeasible S ι l u ε bigM v a Δμ μ ↔
      IsIndicatorFeasible S ι l u ε v a Δμ μ ∧
        (∀ i : k, |v (ι i)| ≤ bigM) ∧ (∀ i : k, |Δμ i| ≤ bigM) :=
  isDecoupledBigMFeasible_iff_isIndicatorFeasible_and_bounds hε

/-- Whenever `0 ≤ ε` and `fluxBoundBigM l u ≤ Mv`, the flux Big-$M$ constraints are automatically
non-restrictive on FBA-feasible fluxes, so `IsDecoupledBigMFeasible` reduces to
`IsIndicatorFeasible` plus `∀ i, |Δμ i| ≤ MΔ`. -/
theorem isDecoupledBigMFeasible_iff_isIndicatorFeasible_and_abs_le {m n k : Type*}
    [Fintype m] [Fintype n] {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ}
    {ε Mv MΔ : ℝ} (hε : 0 ≤ ε) (hMv : fluxBoundBigM l u ≤ Mv)
    {v : n → ℝ} {a Δμ : k → ℝ} {μ : m → ℝ} :
    IsDecoupledBigMFeasible S ι l u ε Mv MΔ v a Δμ μ ↔
      IsIndicatorFeasible S ι l u ε v a Δμ μ ∧ ∀ i : k, |Δμ i| ≤ MΔ := by
  rw [isDecoupledBigMFeasible_iff_isIndicatorFeasible_and_bounds hε]
  exact ⟨fun ⟨hind, _, hΔ⟩ ↦ ⟨hind, hΔ⟩, fun ⟨hind, hΔ⟩ ↦
    ⟨hind, fun i ↦ (abs_le_fluxBoundBigM_of_isFBAFeasible hind.isFBAFeasible (ι i)).trans hMv, hΔ⟩⟩

/-- **Global existence of a finite exact thermodynamic Big-$M$ threshold.** For any finite
stoichiometric network `(S, ι, l, u)` and tolerance `0 ≤ ε`, there exists a finite threshold
`MΔ₀ ≥ ε` such that for all `Mv ≥ fluxBoundBigM l u` and `MΔ ≥ MΔ₀`, the decoupled Big-$M$ MIP has
the exact same feasible flux set as `ll-FBA`. -/
theorem exists_thermodynamic_bigM_exact {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ MΔ₀ : ℝ, ε ≤ MΔ₀ ∧ ∀ Mv MΔ : ℝ, fluxBoundBigM l u ≤ Mv → MΔ₀ ≤ MΔ →
      decoupledBigMFluxSet S ι l u ε Mv MΔ = looplessFluxSet S ι l u ε := by
  classical
  have : Finite k := Finite.of_injective ι ι.injective
  let _ : Fintype k := Fintype.ofFinite k
  let TFeas : Set (k → ℝ) :=
    {a | Optimization.IsBinaryVec a ∧
      ∃ μ : m → ℝ,
        (∀ i : k, a i = 1 → ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε) ∧
        (∀ i : k, a i = 0 → ε ≤ ((internalMatrix S ι)ᵀ *ᵥ μ) i)}
  have hFin : TFeas.Finite := (Optimization.finite_isBinaryVec k).subset fun _ h ↦ h.1
  let _ : Fintype TFeas := hFin.fintype
  have hWit : ∀ x : TFeas, ∃ μ : m → ℝ,
      (∀ i : k, x.1 i = 1 → ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε) ∧
      (∀ i : k, x.1 i = 0 → ε ≤ ((internalMatrix S ι)ᵀ *ᵥ μ) i) := fun x ↦ x.2.2
  choose μ_wit hμ_wit using hWit
  let MΔ₀ : ℝ :=
    Finset.univ.fold max ε (fun p : TFeas × k ↦ |((internalMatrix S ι)ᵀ *ᵥ μ_wit p.1) p.2|)
  refine ⟨MΔ₀, (Finset.le_fold_max ε).mpr (Or.inl le_rfl), fun Mv MΔ hMv hMΔ ↦ ?_⟩
  refine Set.Subset.antisymm (decoupledBigMFluxSet_subset_looplessFluxSet S ι l u ε Mv MΔ) ?_
  rw [← indicatorFluxSet_eq_looplessFluxSet]
  rintro v ⟨a, Δμ, μ, hind⟩
  rcases isIndicatorFeasible_iff.mp hind with ⟨hfba, hv1, hΔ1, hv0, hΔ0, rfl, hbin⟩
  have ha_mem : a ∈ TFeas := ⟨hbin, μ, hΔ1, hΔ0⟩
  let x : TFeas := ⟨a, ha_mem⟩
  refine ⟨a, (internalMatrix S ι)ᵀ *ᵥ μ_wit x, μ_wit x, ?_⟩
  rw [isDecoupledBigMFeasible_iff_isIndicatorFeasible_and_abs_le hε hMv]
  refine ⟨isIndicatorFeasible_iff.mpr ⟨hfba, hv1, (hμ_wit x).1, hv0, (hμ_wit x).2, rfl, hbin⟩,
    fun i ↦ ?_⟩
  have hle : |((internalMatrix S ι)ᵀ *ᵥ μ_wit x) i| ≤ MΔ₀ :=
    (Finset.le_fold_max _).mpr (Or.inr ⟨(x, i), Finset.mem_univ (x, i), le_rfl⟩)
  exact hle.trans hMΔ

/-- **Global existence of a finite exact unified Big-$M$ threshold.** For any finite stoichiometric
network `(S, ι, l, u)` and tolerance `0 ≤ ε`, there exists a finite threshold
`M₀ ≥ max ε (fluxBoundBigM l u)` such that for all `bigM ≥ M₀`, `bigMFluxSet S ι l u ε bigM` equals
`looplessFluxSet S ι l u ε`. -/
theorem exists_unified_bigM_exact {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M₀ : ℝ, max ε (fluxBoundBigM l u) ≤ M₀ ∧ ∀ bigM : ℝ, M₀ ≤ bigM →
      bigMFluxSet S ι l u ε bigM = looplessFluxSet S ι l u ε := by
  obtain ⟨MΔ₀, hεM, hExact⟩ := exists_thermodynamic_bigM_exact S ι l u hε
  refine ⟨max (fluxBoundBigM l u) MΔ₀, max_le (hεM.trans (le_max_right _ _)) (le_max_left _ _),
    fun bigM hM ↦ ?_⟩
  rw [bigMFluxSet_eq_decoupledBigMFluxSet]
  exact hExact bigM bigM ((le_max_left _ _).trans hM) ((le_max_right _ _).trans hM)

/-- Whenever `bigMFluxSet S ι l u ε bigM = looplessFluxSet S ι l u ε`, optimality in the
single-constant Big-$M$ MIP coincides with `IsLooplessOptimal`. -/
theorem isBigMOptimal_iff_isLooplessOptimal_of_fluxSet_eq {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} (c : n → ℝ) {ε bigM : ℝ}
    (heq : bigMFluxSet S ι l u ε bigM = looplessFluxSet S ι l u ε) (v : n → ℝ) :
    IsBigMOptimal S ι l u c ε bigM v ↔ IsLooplessOptimal S ι l u c ε v := by
  rw [isBigMOptimal_def, isLooplessOptimal_def, heq]

/-- For every finite network and `0 ≤ ε`, above a finite unified threshold `M₀`, optimality in the
single-constant Big-$M$ MIP coincides with `IsLooplessOptimal` for every objective `c`. -/
theorem exists_unified_bigM_optimal_iff {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M₀ : ℝ, max ε (fluxBoundBigM l u) ≤ M₀ ∧ ∀ (bigM : ℝ), M₀ ≤ bigM → ∀ (c v : n → ℝ),
      (IsBigMOptimal S ι l u c ε bigM v ↔ IsLooplessOptimal S ι l u c ε v) := by
  obtain ⟨M₀, hM₀, hExact⟩ := exists_unified_bigM_exact S ι l u hε
  exact ⟨M₀, hM₀, fun bigM hM c v ↦
    isBigMOptimal_iff_isLooplessOptimal_of_fluxSet_eq c (hExact bigM hM) v⟩

/-! ### 4. Worked Five-Reaction Benchmark Network Instantiation -/

/-- On the worked five-reaction benchmark network, `fluxBoundBigM` equals `30`. -/
theorem fluxBoundBigM_loopExample :
    fluxBoundBigM loopExampleLower loopExampleUpper = 30 := by
  refine le_antisymm (fluxBoundBigM_le_iff.mpr ⟨by norm_num, fun j ↦ ?_⟩) ?_
  · fin_cases j <;> norm_num
  · have h1 := abs_upper_le_fluxBoundBigM loopExampleLower loopExampleUpper 1
    norm_num at h1
    exact h1

/-- Every loopless-feasible flux on `loopExampleS` at `ε = 1` has nonnegative internal fluxes on
all three internal reactions `(1, 2, 3)`. -/
private lemma internal_nonneg_of_mem_loopExample_looplessFluxSet {v : Fin 5 → ℝ}
    (hv : v ∈ looplessFluxSet loopExampleS loopExampleInternal loopExampleLower
      loopExampleUpper 1) :
    0 ≤ v 1 ∧ 0 ≤ v 2 ∧ 0 ≤ v 3 := by
  rcases mem_looplessFluxSet_iff.mp hv with ⟨Δμ, μ, hfeas⟩
  rcases isLooplessFeasible_iff.mp hfeas with ⟨hfba, hdisj, hμ⟩
  rcases isFBAFeasible_iff.mp hfba with ⟨hSv, hlv, _⟩
  have hr0 : v 0 + -v 1 + -v 3 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hSv 0
  have hr1 : v 1 + -v 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hSv 1
  have hl0 : 0 ≤ v 0 := by simpa using hlv 0
  have hkirch : Δμ 2 = Δμ 0 + Δμ 1 := by
    have h0 := congrFun hμ 0
    have h1 := congrFun hμ 1
    have h2 := congrFun hμ 2
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, internalMatrix_apply,
      Fin.sum_univ_three, loopExampleInternal_apply, loopExampleS_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    linarith
  have hv1 : 0 ≤ v 1 := by
    by_contra hneg
    push Not at hneg
    have hv2_neg : v 2 < 0 := by linarith
    have hv3_pos : 0 < v 3 := by linarith
    have hd0 : 1 ≤ Δμ 0 :=
      ((hdisj 0).resolve_left fun h ↦ (by simpa using h.1 : 0 ≤ v 1).not_gt hneg).2
    have hd1 : 1 ≤ Δμ 1 :=
      ((hdisj 1).resolve_left fun h ↦ (by simpa using h.1 : 0 ≤ v 2).not_gt hv2_neg).2
    have hd2 : Δμ 2 ≤ -1 :=
      ((hdisj 2).resolve_right fun h ↦ (by simpa using h.1 : v 3 ≤ 0).not_gt hv3_pos).2
    linarith
  have hv3 : 0 ≤ v 3 := by
    by_contra hneg
    push Not at hneg
    have hv1_pos : 0 < v 1 := by linarith
    have hv2_pos : 0 < v 2 := by linarith
    have hd0 : Δμ 0 ≤ -1 :=
      ((hdisj 0).resolve_right fun h ↦ (by simpa using h.1 : v 1 ≤ 0).not_gt hv1_pos).2
    have hd1 : Δμ 1 ≤ -1 :=
      ((hdisj 1).resolve_right fun h ↦ (by simpa using h.1 : v 2 ≤ 0).not_gt hv2_pos).2
    have hd2 : 1 ≤ Δμ 2 :=
      ((hdisj 2).resolve_left fun h ↦ (by simpa using h.1 : 0 ≤ v 3).not_gt hneg).2
    linarith
  exact ⟨hv1, by linarith, hv3⟩

/-- On the worked five-reaction benchmark network with `ε = 1`, the single-constant Big-$M$ model
at `bigM = 30` is exact: `bigMFluxSet ... 1 30 = looplessFluxSet ... 1`. -/
theorem bigMFluxSet_loopExample_thirty_eq_looplessFluxSet :
    bigMFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1 30 =
      looplessFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1 := by
  refine Set.Subset.antisymm
    (bigMFluxSet_subset_looplessFluxSet _ _ _ _ 1 30) fun v hv ↦ ?_
  have hnn := internal_nonneg_of_mem_loopExample_looplessFluxSet hv
  have hfba : IsFBAFeasible loopExampleS loopExampleLower loopExampleUpper v :=
    looplessFluxSet_subset_fbaFeasibleSet _ _ _ _ 1 hv
  have hvu := (isFBAFeasible_iff.mp hfba).2.2
  refine mem_bigMFluxSet_iff.mpr ⟨![1, 1, 1], ![-1, -1, -2], ![2, 1, 0],
    isBigMFeasible_iff.mpr ⟨hfba, fun i ↦ ?_, fun i ↦ ?_, funext fun i ↦ ?_,
      Optimization.isBinaryVec_iff.mpr fun i ↦ ?_⟩⟩
  · fin_cases i <;> norm_num
  · fin_cases i
    · exact ⟨by norm_num [hnn.1], by simpa using hvu 1⟩
    · exact ⟨by norm_num [hnn.2.1], by simpa using hvu 2⟩
    · exact ⟨by norm_num [hnn.2.2], by simpa using hvu 3⟩
  · fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
  · fin_cases i <;> exact Optimization.isBinary_one

/-- On the worked five-reaction benchmark network with `ε = 1`, setting
`bigM = fluxBoundBigM loopExampleLower loopExampleUpper` yields `bigMFluxSet = looplessFluxSet`. -/
theorem bigMFluxSet_loopExample_fluxBoundBigM_eq_looplessFluxSet :
    bigMFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1
        (fluxBoundBigM loopExampleLower loopExampleUpper) =
      looplessFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1 := by
  rw [fluxBoundBigM_loopExample]
  exact bigMFluxSet_loopExample_thirty_eq_looplessFluxSet

/-- `loopExampleLooplessOpt` is optimal for the Big-$M$ MIP on `loopExampleS` at `ε = 1` and
`bigM = fluxBoundBigM loopExampleLower loopExampleUpper`. -/
theorem isBigMOptimal_loopExampleLooplessOpt :
    IsBigMOptimal loopExampleS loopExampleInternal loopExampleLower loopExampleUpper
      loopExampleObj 1 (fluxBoundBigM loopExampleLower loopExampleUpper)
      loopExampleLooplessOpt :=
  (isBigMOptimal_iff_isLooplessOptimal_of_fluxSet_eq loopExampleObj
    bigMFluxSet_loopExample_fluxBoundBigM_eq_looplessFluxSet loopExampleLooplessOpt).mpr
    isLooplessOptimal_loopExampleLooplessOpt

/-! ### 5. Pathway-with-Bypass Network and Flux-Bound Big-$M$ Cutoff Counterexample -/

/-- Stoichiometric matrix `S : Matrix (Fin 4) (Fin 6) ℝ` of a four-metabolite, six-reaction
metabolic network consisting of a three-step internal pathway `m₀ → m₁ → m₂ → m₃` (columns
`0, 1, 2`), a parallel internal bypass `m₀ → m₃` (column `3`), an uptake reaction `∅ → m₀`
(column `4`), and a secretion reaction `m₃ → ∅` (column `5`). -/
def bypassExampleS : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of ![![-1, 0, 0, -1, 1, 0], ![1, -1, 0, 0, 0, 0], ![0, 1, -1, 0, 0, 0],
    ![0, 0, 1, 1, 0, -1]]

/-- Definitional equality for `bypassExampleS`. -/
lemma bypassExampleS_def :
    bypassExampleS =
      Matrix.of ![![-1, 0, 0, -1, 1, 0], ![1, -1, 0, 0, 0, 0], ![0, 1, -1, 0, 0, 0],
        ![0, 0, 1, 1, 0, -1]] := rfl

/-- Entrywise evaluation of `bypassExampleS`. -/
@[simp, grind =]
lemma bypassExampleS_apply (r : Fin 4) (j : Fin 6) :
    bypassExampleS r j =
      ![![-1, 0, 0, -1, 1, 0], ![1, -1, 0, 0, 0, 0], ![0, 1, -1, 0, 0, 0],
        ![0, 0, 1, 1, 0, -1]] r j := rfl

/-- Embedding of the four internal reactions `(0, 1, 2, 3)` into `Fin 6`. -/
def bypassExampleInternal : Fin 4 ↪ Fin 6 := ⟨![0, 1, 2, 3], by decide⟩

/-- Definitional equality for `bypassExampleInternal`. -/
lemma bypassExampleInternal_def : bypassExampleInternal = ⟨![0, 1, 2, 3], by decide⟩ := rfl

/-- Applying `bypassExampleInternal` selects reactions `![0, 1, 2, 3]`. -/
@[simp, grind =]
lemma bypassExampleInternal_apply (i : Fin 4) :
    bypassExampleInternal i = (![0, 1, 2, 3] : Fin 4 → Fin 6) i := rfl

/-- Lower flux bounds `0` on all six reactions of the pathway-with-bypass network. -/
def bypassExampleLower : Fin 6 → ℝ := fun _ ↦ 0

/-- Definitional equality for `bypassExampleLower`. -/
lemma bypassExampleLower_def : bypassExampleLower = fun _ ↦ 0 := rfl

/-- Coordinatewise evaluation of `bypassExampleLower`. -/
@[simp, grind =]
lemma bypassExampleLower_apply (j : Fin 6) : bypassExampleLower j = 0 := rfl

/-- Upper flux bounds `2` on all six reactions of the pathway-with-bypass network. -/
def bypassExampleUpper : Fin 6 → ℝ := fun _ ↦ 2

/-- Definitional equality for `bypassExampleUpper`. -/
lemma bypassExampleUpper_def : bypassExampleUpper = fun _ ↦ 2 := rfl

/-- Coordinatewise evaluation of `bypassExampleUpper`. -/
@[simp, grind =]
lemma bypassExampleUpper_apply (j : Fin 6) : bypassExampleUpper j = 2 := rfl

/-- Objective vector `![1, 1, 1, 0, 0, 0]` maximizing flux through the three-step pathway. -/
def bypassExampleObj : Fin 6 → ℝ := ![1, 1, 1, 0, 0, 0]

/-- Definitional equality for `bypassExampleObj`. -/
lemma bypassExampleObj_def : bypassExampleObj = ![1, 1, 1, 0, 0, 0] := rfl

/-- Coordinatewise evaluation of `bypassExampleObj`. -/
@[simp, grind =]
lemma bypassExampleObj_apply (j : Fin 6) :
    bypassExampleObj j = (![1, 1, 1, 0, 0, 0] : Fin 6 → ℝ) j := rfl

/-- Unique optimal loopless flux distribution `![2, 2, 2, 0, 2, 2]` routing flux `2` along the
three-step pathway `m₀ → m₁ → m₂ → m₃`. -/
def bypassExampleFlux : Fin 6 → ℝ := ![2, 2, 2, 0, 2, 2]

/-- Definitional equality for `bypassExampleFlux`. -/
lemma bypassExampleFlux_def : bypassExampleFlux = ![2, 2, 2, 0, 2, 2] := rfl

/-- Coordinatewise evaluation of `bypassExampleFlux`. -/
@[simp, grind =]
lemma bypassExampleFlux_apply (j : Fin 6) :
    bypassExampleFlux j = (![2, 2, 2, 0, 2, 2] : Fin 6 → ℝ) j := rfl

/-- Every reaction column of `bypassExampleS` is nonzero. -/
theorem bypassExampleS_col_ne_zero (j : Fin 6) : (fun r : Fin 4 ↦ bypassExampleS r j) ≠ 0 := by
  fin_cases j
  · exact fun h ↦ by have h0 := congrFun h 0; norm_num at h0
  · exact fun h ↦ by have h0 := congrFun h 1; norm_num at h0
  · exact fun h ↦ by have h0 := congrFun h 2; norm_num at h0
  · exact fun h ↦ by have h0 := congrFun h 0; norm_num at h0
  · exact fun h ↦ by have h0 := congrFun h 0; norm_num at h0
  · exact fun h ↦ by have h0 := congrFun h 3; norm_num at h0

/-- On `bypassExampleS`, the maximal absolute flux bound `fluxBoundBigM` equals `2`. -/
theorem fluxBoundBigM_bypassExample :
    fluxBoundBigM bypassExampleLower bypassExampleUpper = 2 := by
  refine le_antisymm (fluxBoundBigM_le_iff.mpr ⟨by norm_num, fun j ↦ ?_⟩) ?_
  · fin_cases j <;> norm_num
  · have h0 := abs_upper_le_fluxBoundBigM bypassExampleLower bypassExampleUpper 0
    norm_num at h0
    exact h0

/-- Objective value of `bypassExampleFlux` under `bypassExampleObj` equals `6`. -/
theorem bypassExampleObj_dotProduct_flux :
    bypassExampleObj ⬝ᵥ bypassExampleFlux = 6 := by
  norm_num [dotProduct, Fin.sum_univ_six]

/-- Every FBA-feasible flux on `bypassExampleS` belongs to `decoupledBigMFluxSet` at `ε = 1`,
`Mv = 2`, and `MΔ = 3` (via potential `μ = ![3, 2, 1, 0]`, giving `Δμ = ![-1, -1, -1, -3]`). -/
private lemma mem_decoupledBigMFluxSet_three_of_isFBAFeasible {w : Fin 6 → ℝ}
    (hw : IsFBAFeasible bypassExampleS bypassExampleLower bypassExampleUpper w) :
    w ∈ decoupledBigMFluxSet bypassExampleS bypassExampleInternal bypassExampleLower
      bypassExampleUpper 1 2 3 := by
  rcases isFBAFeasible_iff.mp hw with ⟨hSw, hlw, hwu⟩
  refine mem_decoupledBigMFluxSet_iff.mpr ⟨![1, 1, 1, 1], ![-1, -1, -1, -3], ![3, 2, 1, 0],
    isDecoupledBigMFeasible_iff.mpr ⟨isFBAFeasible_iff.mpr ⟨hSw, hlw, hwu⟩, fun i ↦ ?_,
      fun i ↦ ?_, funext fun i ↦ ?_, Optimization.isBinaryVec_iff.mpr fun i ↦ ?_⟩⟩
  · fin_cases i <;> norm_num
  · fin_cases i
    · exact ⟨by simpa using hlw 0, by simpa using hwu 0⟩
    · exact ⟨by simpa using hlw 1, by simpa using hwu 1⟩
    · exact ⟨by simpa using hlw 2, by simpa using hwu 2⟩
    · exact ⟨by simpa using hlw 3, by simpa using hwu 3⟩
  · fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
  · fin_cases i <;> exact Optimization.isBinary_one

/-- `bypassExampleFlux` belongs to `decoupledBigMFluxSet` with `ε = 1`, `Mv = fluxBoundBigM = 2`,
and `MΔ = 3`. -/
theorem bypassExampleFlux_mem_decoupledBigMFluxSet_three :
    bypassExampleFlux ∈
      decoupledBigMFluxSet bypassExampleS bypassExampleInternal bypassExampleLower
        bypassExampleUpper 1 (fluxBoundBigM bypassExampleLower bypassExampleUpper) 3 := by
  rw [fluxBoundBigM_bypassExample]
  refine mem_decoupledBigMFluxSet_three_of_isFBAFeasible (isFBAFeasible_iff.mpr ⟨?_, ?_, ?_⟩)
  · ext r; fin_cases r <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> norm_num

/-- `bypassExampleFlux` belongs to the unified `bigMFluxSet` at `ε = 1` and `bigM = 3`. -/
theorem bypassExampleFlux_mem_bigMFluxSet_three :
    bypassExampleFlux ∈
      bigMFluxSet bypassExampleS bypassExampleInternal bypassExampleLower
        bypassExampleUpper 1 3 := by
  rw [bigMFluxSet_eq_decoupledBigMFluxSet]
  refine decoupledBigMFluxSet_mono _ _ _ _ 1 (by norm_num : (2 : ℝ) ≤ 3) le_rfl ?_
  simpa [fluxBoundBigM_bypassExample] using bypassExampleFlux_mem_decoupledBigMFluxSet_three

/-- `bypassExampleFlux` is feasible in `ll-FBA` at `ε = 1`. -/
theorem bypassExampleFlux_mem_looplessFluxSet :
    bypassExampleFlux ∈
      looplessFluxSet bypassExampleS bypassExampleInternal bypassExampleLower
        bypassExampleUpper 1 :=
  decoupledBigMFluxSet_subset_looplessFluxSet _ _ _ _ 1 _ 3
    bypassExampleFlux_mem_decoupledBigMFluxSet_three

/-- `bypassExampleFlux` is globally optimal for `ll-FBA` on `bypassExampleS` at `ε = 1`. -/
theorem isLooplessOptimal_bypassExampleFlux :
    IsLooplessOptimal bypassExampleS bypassExampleInternal bypassExampleLower bypassExampleUpper
      bypassExampleObj 1 bypassExampleFlux := by
  rw [isLooplessOptimal_iff]
  refine ⟨bypassExampleFlux_mem_looplessFluxSet, fun w hw ↦ ?_⟩
  have hfba := looplessFluxSet_subset_fbaFeasibleSet _ _ _ _ 1 hw
  rcases isFBAFeasible_iff.mp hfba with ⟨hSw, hlw, hwu⟩
  have hr0 : -w 0 + -w 3 + w 4 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hSw 0
  have hr1 : w 0 + -w 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hSw 1
  have hr2 : w 1 + -w 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hSw 2
  have hl3 : 0 ≤ w 3 := by simpa using hlw 3
  have hu4 : w 4 ≤ 2 := by simpa using hwu 4
  have hobj : bypassExampleObj ⬝ᵥ w = w 0 + w 1 + w 2 := by
    simp [dotProduct, Fin.sum_univ_six]
  rw [hobj, bypassExampleObj_dotProduct_flux]
  linarith

/-- `bypassExampleFlux` is the **unique** optimal `ll-FBA` flux distribution on `bypassExampleS` at
`ε = 1`. -/
theorem eq_bypassExampleFlux_of_isLooplessOptimal {w : Fin 6 → ℝ}
    (hopt : IsLooplessOptimal bypassExampleS bypassExampleInternal bypassExampleLower
      bypassExampleUpper bypassExampleObj 1 w) :
    w = bypassExampleFlux := by
  rcases isLooplessOptimal_iff.mp hopt with ⟨hw, hmax⟩
  have hge : 6 ≤ bypassExampleObj ⬝ᵥ w := by
    simpa [bypassExampleObj_dotProduct_flux] using hmax bypassExampleFlux
      bypassExampleFlux_mem_looplessFluxSet
  have hfba := looplessFluxSet_subset_fbaFeasibleSet _ _ _ _ 1 hw
  rcases isFBAFeasible_iff.mp hfba with ⟨hSw, hlw, hwu⟩
  have hr0 : -w 0 + -w 3 + w 4 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hSw 0
  have hr1 : w 0 + -w 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hSw 1
  have hr2 : w 1 + -w 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hSw 2
  have hr3 : w 2 + w 3 + -w 5 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hSw 3
  have hl3 : 0 ≤ w 3 := by simpa using hlw 3
  have hu4 : w 4 ≤ 2 := by simpa using hwu 4
  have hobj : bypassExampleObj ⬝ᵥ w = w 0 + w 1 + w 2 := by
    simp [dotProduct, Fin.sum_univ_six]
  rw [hobj] at hge
  ext j
  fin_cases j <;> simp <;> linarith

/-- **Pathway cutoff at `bigM = 2`.** Every flux vector `w` in `bigMFluxSet` on `bypassExampleS` at
`ε = 1` and `bigM = 2` is forced to have zero flux on all three reactions `(0, 1, 2)` of the
three-step pathway, because positive pathway flux forces `a 0 = a 1 = a 2 = 1`, hence
`Δμ 0, Δμ 1, Δμ 2 ≤ -1` and `Δμ 3 = Δμ 0 + Δμ 1 + Δμ 2 ≤ -3 < -2`. -/
theorem pathway_zero_of_mem_bigMFluxSet_two {w : Fin 6 → ℝ}
    (hw : w ∈ bigMFluxSet bypassExampleS bypassExampleInternal bypassExampleLower
      bypassExampleUpper 1 2) :
    w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
  rcases mem_bigMFluxSet_iff.mp hw with ⟨a, Δμ, μ, hbig⟩
  have hind := hbig.isIndicatorFeasible
  rcases isBigMFeasible_iff.mp hbig with ⟨hfba, hΔ, _, hμ, hbin⟩
  rcases isFBAFeasible_iff.mp hfba with ⟨hSw, hlw, _⟩
  have hr1 : w 0 + -w 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hSw 1
  have hr2 : w 1 + -w 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hSw 2
  have hl0 : 0 ≤ w 0 := by simpa using hlw 0
  have hw0 : w 0 = 0 := by
    by_contra hne
    have hw0_pos : 0 < w 0 := lt_of_le_of_ne hl0 (Ne.symm hne)
    have hw1_pos : 0 < w 1 := by linarith
    have hw2_pos : 0 < w 2 := by linarith
    have ha0 : a 0 = 1 := hind.eq_one_of_flux_pos (i := 0) (by simpa using hw0_pos)
    have ha1 : a 1 = 1 := hind.eq_one_of_flux_pos (i := 1) (by simpa using hw1_pos)
    have ha2 : a 2 = 1 := hind.eq_one_of_flux_pos (i := 2) (by simpa using hw2_pos)
    have hΔ0 : Δμ 0 ≤ -1 := by have h := (hΔ 0).2; rw [ha0] at h; linarith
    have hΔ1 : Δμ 1 ≤ -1 := by have h := (hΔ 1).2; rw [ha1] at h; linarith
    have hΔ2 : Δμ 2 ≤ -1 := by have h := (hΔ 2).2; rw [ha2] at h; linarith
    have hkirch : Δμ 3 = Δμ 0 + Δμ 1 + Δμ 2 := by
      have h0 := congrFun hμ 0
      have h1 := congrFun hμ 1
      have h2 := congrFun hμ 2
      have h3 := congrFun hμ 3
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, internalMatrix_apply,
        Fin.sum_univ_four, bypassExampleInternal_apply, bypassExampleS_apply] at h0 h1 h2 h3
      norm_num at h0 h1 h2 h3
      linarith
    have hΔ3_le : Δμ 3 ≤ -3 := by linarith
    have hΔ3_ge := (hΔ 3).1
    rcases (Optimization.isBinary_iff (a 3)).mp
        (Optimization.isBinaryVec_iff.mp hbin 3) with ha3 | ha3
    · rw [ha3] at hΔ3_ge; linarith
    · rw [ha3] at hΔ3_ge; linarith
  exact ⟨hw0, by linarith, by linarith⟩

/-- **Compiled-source Big-$M$ cutoff theorem.** At `ε = 1` and
`bigM = fluxBoundBigM bypassExampleLower bypassExampleUpper`, the unique `ll-FBA` optimum
`bypassExampleFlux` does **not** belong to `bigMFluxSet`. -/
theorem bypassExampleFlux_notMem_bigMFluxSet_fluxBoundBigM :
    bypassExampleFlux ∉
      bigMFluxSet bypassExampleS bypassExampleInternal bypassExampleLower bypassExampleUpper 1
        (fluxBoundBigM bypassExampleLower bypassExampleUpper) := by
  rw [fluxBoundBigM_bypassExample]
  intro hmem
  have h0 := (pathway_zero_of_mem_bigMFluxSet_two hmem).1
  norm_num at h0

/-- The zero flux belongs to `bigMFluxSet` on `bypassExampleS` at `ε = 1` and
`bigM = fluxBoundBigM bypassExampleLower bypassExampleUpper` (witnessed by `a = ![1, 0, 1, 1]` and
`μ = ![1, 0, 1, 0]`, giving `Δμ = ![-1, 1, -1, -1]`). -/
theorem zero_mem_bigMFluxSet_fluxBoundBigM :
    (0 : Fin 6 → ℝ) ∈
      bigMFluxSet bypassExampleS bypassExampleInternal bypassExampleLower bypassExampleUpper 1
        (fluxBoundBigM bypassExampleLower bypassExampleUpper) := by
  rw [fluxBoundBigM_bypassExample]
  refine mem_bigMFluxSet_iff.mpr ⟨![1, 0, 1, 1], ![-1, 1, -1, -1], ![1, 0, 1, 0],
    isBigMFeasible_iff.mpr ⟨isFBAFeasible_iff.mpr ⟨by simp, fun j ↦ ?_, fun j ↦ ?_⟩,
      fun i ↦ ?_, fun i ↦ ?_, funext fun i ↦ ?_,
      Optimization.isBinaryVec_iff.mpr fun i ↦ ?_⟩⟩
  · fin_cases j <;> norm_num
  · fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
  · fin_cases i
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_one

/-- At `bigM = fluxBoundBigM bypassExampleLower bypassExampleUpper`, the zero flux is optimal for
`IsBigMOptimal` with objective value `0`, strictly below the true `ll-FBA` optimum `6`. -/
theorem isBigMOptimal_zero_fluxBoundBigM :
    IsBigMOptimal bypassExampleS bypassExampleInternal bypassExampleLower bypassExampleUpper
      bypassExampleObj 1 (fluxBoundBigM bypassExampleLower bypassExampleUpper) 0 := by
  rw [isBigMOptimal_iff]
  refine ⟨zero_mem_bigMFluxSet_fluxBoundBigM, fun w hw ↦ ?_⟩
  rw [fluxBoundBigM_bypassExample] at hw
  rcases pathway_zero_of_mem_bigMFluxSet_two hw with ⟨hw0, hw1, hw2⟩
  simp [dotProduct, Fin.sum_univ_six, hw0, hw1, hw2]

/-- Strict subset gap: at `ε = 1` and `bigM = fluxBoundBigM`, `bigMFluxSet` is a strict subset of
`looplessFluxSet` on `bypassExampleS`. -/
theorem bigMFluxSet_fluxBoundBigM_ssubset_looplessFluxSet :
    bigMFluxSet bypassExampleS bypassExampleInternal bypassExampleLower bypassExampleUpper 1
        (fluxBoundBigM bypassExampleLower bypassExampleUpper) ⊂
      looplessFluxSet bypassExampleS bypassExampleInternal bypassExampleLower
        bypassExampleUpper 1 :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨bigMFluxSet_subset_looplessFluxSet _ _ _ _ 1 _,
      fun heq ↦ bypassExampleFlux_notMem_bigMFluxSet_fluxBoundBigM
        (heq.symm ▸ bypassExampleFlux_mem_looplessFluxSet)⟩

/-- Decoupling the driving-force Big-$M$ constant to `MΔ = 3` while keeping `Mv = fluxBoundBigM`
restores exact equality `decoupledBigMFluxSet = looplessFluxSet` on `bypassExampleS`. -/
theorem decoupledBigMFluxSet_bypassExample_three_eq_looplessFluxSet :
    decoupledBigMFluxSet bypassExampleS bypassExampleInternal bypassExampleLower bypassExampleUpper
        1 (fluxBoundBigM bypassExampleLower bypassExampleUpper) 3 =
      looplessFluxSet bypassExampleS bypassExampleInternal bypassExampleLower
        bypassExampleUpper 1 := by
  rw [fluxBoundBigM_bypassExample]
  exact Set.Subset.antisymm
    (decoupledBigMFluxSet_subset_looplessFluxSet _ _ _ _ 1 2 3)
    fun w hw ↦ mem_decoupledBigMFluxSet_three_of_isFBAFeasible
      (looplessFluxSet_subset_fbaFeasibleSet _ _ _ _ 1 hw)

/-- Increasing the single-constant `bigM` from `fluxBoundBigM = 2` to `3` also restores exact
equality `bigMFluxSet = looplessFluxSet` on `bypassExampleS`. -/
theorem bigMFluxSet_bypassExample_three_eq_looplessFluxSet :
    bigMFluxSet bypassExampleS bypassExampleInternal bypassExampleLower bypassExampleUpper 1 3 =
      looplessFluxSet bypassExampleS bypassExampleInternal bypassExampleLower
        bypassExampleUpper 1 := by
  refine Set.Subset.antisymm (bigMFluxSet_subset_looplessFluxSet _ _ _ _ 1 3) ?_
  rw [← decoupledBigMFluxSet_bypassExample_three_eq_looplessFluxSet, fluxBoundBigM_bypassExample,
    bigMFluxSet_eq_decoupledBigMFluxSet]
  exact decoupledBigMFluxSet_mono _ _ _ _ 1 (by norm_num : (2 : ℝ) ≤ 3) le_rfl

end Papers.arxiv_2502_00807
