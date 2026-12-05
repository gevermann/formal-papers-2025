module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia G. Berloff, "Exact Spin Elimination
   for Quadratic and k-Local Ising Optimization", arXiv:2505.07163,
   https://arxiv.org/abs/2505.07163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Exact Spin Elimination in k-Local Ising Hamiltonians

This module defines the core mathematical objects of Natalia G. Berloff,
*Exact Spin Elimination for Quadratic and k-Local Ising Optimization* (`arXiv:2505.07163`,
Section 2, `main.tex:114-189`), built on the canonical Boolean Fourier analysis library
`CslibFrontier.Foundations.BooleanAnalysis.Fourier` (`Cslib.BitString.signVal`,
`Cslib.BitString.chi`, `Cslib.BitString.fourierCoeff`).

## Main definitions

* `Papers.arxiv_2505_07163.IsSpin`: predicate characterizing real Ising spins `s ∈ {+1, -1}`.
* `Papers.arxiv_2505_07163.IsingHamiltonian`: a multilinear Ising Hamiltonian on spin index
  type `ι`, represented by real coupling coefficients `coeff : Finset ι → ℝ` (Eq. `eq:H_general`).
* `Papers.arxiv_2505_07163.IsingHamiltonian.eval`: energy evaluation `H(s) = ∑ S, c_S χ_S(s)`.
* `Papers.arxiv_2505_07163.IsingHamiltonian.IsKLocal`: `k`-locality condition (`|S| ≤ k` for
  every nonzero term).
* `Papers.arxiv_2505_07163.IsingHamiltonian.IsGroundState` and `groundEnergy`: global ground
  states and minimum energy of an Ising Hamiltonian.
* `Papers.arxiv_2505_07163.IsingHamiltonian.localPoly`, `remEval`, `neighbors`: the local block
  decomposition `H(s) = H_rem(s) + s_a P(s_nbr)` (Eq. `eq:local-block`).
* `Papers.arxiv_2505_07163.IsingHamiltonian.eliminate`, `eliminateSub`, `eliminateSet`: exact
  single-spin and multi-spin elimination operators via Walsh–Hadamard expansion of `-|P|`,
  together with `optimalSpin` and `backMap` for ground-state recovery.
-/

public section

namespace Papers.arxiv_2505_07163

open Cslib.BitString

/-! ### Real spin values `±1` -/

/-- Predicate asserting that a real number is an Ising spin value in `{+1, -1}`. -/
def IsSpin (s : ℝ) : Prop :=
  s = 1 ∨ s = -1

/-- Characterization of `IsSpin` without `@[simp]` to preserve abstraction. -/
theorem isSpin_iff (s : ℝ) : IsSpin s ↔ s = 1 ∨ s = -1 :=
  Iff.rfl

/-- `1` is a valid Ising spin. -/
theorem isSpin_one : IsSpin 1 :=
  Or.inl rfl

/-- `-1` is a valid Ising spin. -/
theorem isSpin_neg_one : IsSpin (-1) :=
  Or.inr rfl

/-- Every `Cslib.BitString.signVal b` is a valid Ising spin in `{+1, -1}`. -/
theorem isSpin_signVal (b : Bool) : IsSpin (signVal b) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A real spin squares to `1`. -/
theorem IsSpin.sq {s : ℝ} (hs : IsSpin s) : s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- A real spin satisfies `s * s = 1`. -/
theorem IsSpin.mul_self {s : ℝ} (hs : IsSpin s) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- A real spin has absolute value `1`. -/
theorem IsSpin.abs_eq_one {s : ℝ} (hs : IsSpin s) : |s| = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- The negation of a spin is a spin. -/
theorem IsSpin.neg {s : ℝ} (hs : IsSpin s) : IsSpin (-s) := by
  rcases hs with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by norm_num)

/-- The product of two spins is a spin. -/
theorem IsSpin.mul {s t : ℝ} (hs : IsSpin s) (ht : IsSpin t) : IsSpin (s * t) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact Or.inl (by norm_num)
  · exact Or.inr (by norm_num)
  · exact Or.inr (by norm_num)
  · exact Or.inl (by norm_num)

/-- A finite product of spins is a spin. -/
theorem isSpin_prod {α : Type*} {S : Finset α} {f : α → ℝ} (hf : ∀ i ∈ S, IsSpin (f i)) :
    IsSpin (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact isSpin_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `IsSpin s` is equivalent to `s ^ 2 = 1`. -/
theorem isSpin_iff_sq_eq_one (s : ℝ) : IsSpin s ↔ s ^ 2 = 1 := by
  constructor
  · exact IsSpin.sq
  · intro h
    have h0 : (s - 1) * (s + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- Every spin `s ∈ {±1}` is `signVal b` for a unique bit `b : Bool`. -/
theorem IsSpin.exists_signVal {s : ℝ} (hs : IsSpin s) : ∃ b : Bool, signVal b = s := by
  rcases hs with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- Every real spin satisfies `s * x ≥ -|x|`. -/
theorem IsSpin.neg_abs_le_mul {s : ℝ} (hs : IsSpin s) (x : ℝ) : -|x| ≤ s * x := by
  rcases hs with rfl | rfl
  · simp [neg_abs_le]
  · simp [le_abs_self]

/-! ### Multilinear k-local Ising Hamiltonians -/

/-- A multilinear Ising Hamiltonian on spin index type `ι`, specified by real coupling
coefficients `coeff S` for each subset `S : Finset ι` (Section 2, Eq. `eq:H_general`). -/
@[ext]
structure IsingHamiltonian (ι : Type*) where
  /-- Coupling coefficient `c_S` associated with the monomial `∏_{i ∈ S} s_i`. -/
  coeff : Finset ι → ℝ

namespace IsingHamiltonian

variable {ι : Type*}

/-- Construct the Ising Hamiltonian with Walsh–Hadamard coefficients matching any function
`F : (ι → Bool) → ℝ`. -/
noncomputable def ofFun [Fintype ι] [DecidableEq ι] (F : (ι → Bool) → ℝ) :
    IsingHamiltonian ι where
  coeff := fourierCoeff F

/-- Coefficient of `ofFun F` at subset `S`. -/
@[simp]
theorem ofFun_coeff [Fintype ι] [DecidableEq ι] (F : (ι → Bool) → ℝ) (S : Finset ι) :
    (ofFun F).coeff S = fourierCoeff F S := by
  unfold ofFun
  rfl

/-- Evaluate a multilinear Ising Hamiltonian `H` at spin configuration `s : ι → Bool`,
using `chi ℝ S s = ∏ i ∈ S, signVal (s i)` (Section 2, Eq. `eq:H_general`). -/
def eval [Fintype ι] (H : IsingHamiltonian ι) (s : ι → Bool) : ℝ :=
  ∑ S : Finset ι, H.coeff S * chi ℝ S s

/-- Expansion of `H.eval s` in terms of Boolean characters `chi ℝ S s`. -/
theorem eval_eq_sum_chi [Fintype ι] (H : IsingHamiltonian ι) (s : ι → Bool) :
    H.eval s = ∑ S : Finset ι, H.coeff S * chi ℝ S s := by
  unfold eval
  rfl

/-- Expansion of `H.eval s` in terms of `signVal` products. -/
theorem eval_eq_sum_prod [Fintype ι] (H : IsingHamiltonian ι) (s : ι → Bool) :
    H.eval s = ∑ S : Finset ι, H.coeff S * ∏ i ∈ S, signVal (s i) := by
  simp only [eval, chi_eq_prod_signVal]

/-- Evaluating `ofFun F` recovers `F` pointwise via Boolean Fourier inversion. -/
@[simp]
theorem eval_ofFun [Fintype ι] [DecidableEq ι] (F : (ι → Bool) → ℝ) (s : ι → Bool) :
    (ofFun F).eval s = F s :=
  sum_fourierCoeff_mul_chi F s

/-- Two Hamiltonians with the same evaluation on `{±1}^ι` have identical coefficients
(uniqueness of the multilinear representation, Section 2, `main.tex:158-172`). -/
theorem eq_of_eval_eq [Fintype ι] {H₁ H₂ : IsingHamiltonian ι}
    (h : ∀ s, H₁.eval s = H₂.eval s) : H₁ = H₂ := by
  classical
  ext S
  have h1 : fourierCoeff H₁.eval S = H₁.coeff S := fourierCoeff_sum_mul_chi H₁.coeff S
  have h2 : fourierCoeff H₂.eval S = H₂.coeff S := fourierCoeff_sum_mul_chi H₂.coeff S
  rw [← h1, ← h2, funext h]

/-- `ofFun H.eval = H`: Fourier coefficients of `H.eval` recover `H.coeff`. -/
@[simp]
theorem ofFun_eval [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) :
    ofFun H.eval = H := by
  ext S
  exact fourierCoeff_sum_mul_chi H.coeff S

/-- `H` is `k`-local if every nonzero coupling coefficient is supported on a subset of size
at most `k` (Section 2, Eq. `eq:H_general`). -/
def IsKLocal (H : IsingHamiltonian ι) (k : ℕ) : Prop :=
  ∀ S : Finset ι, H.coeff S ≠ 0 → S.card ≤ k

/-- Characterization of `IsKLocal`. -/
theorem isKLocal_iff (H : IsingHamiltonian ι) (k : ℕ) :
    H.IsKLocal k ↔ ∀ S : Finset ι, H.coeff S ≠ 0 → S.card ≤ k :=
  Iff.rfl

/-- A `k`-local Hamiltonian is also `k'`-local for any `k ≤ k'`. -/
theorem IsKLocal.mono {H : IsingHamiltonian ι} {k k' : ℕ} (hH : H.IsKLocal k) (hkk' : k ≤ k') :
    H.IsKLocal k' :=
  fun S hS => (hH S hS).trans hkk'

/-- Evaluation of a `k`-local Hamiltonian restricts to subsets of cardinality at most `k`. -/
theorem eval_eq_sum_filter_card_le [Fintype ι] {H : IsingHamiltonian ι} {k : ℕ}
    (hH : H.IsKLocal k) (s : ι → Bool) :
    H.eval s = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ k),
      H.coeff S * chi ℝ S s := by
  classical
  unfold eval
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro S _ hS
  have hzero : H.coeff S = 0 := by
    by_contra hne
    exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hH S hne⟩)
  simp [hzero]

/-- A configuration `s` is a global ground state of `H` if it minimizes `H.eval` over all
configurations in `{±1}^ι`. -/
def IsGroundState [Fintype ι] (H : IsingHamiltonian ι) (s : ι → Bool) : Prop :=
  ∀ s' : ι → Bool, H.eval s ≤ H.eval s'

/-- Characterization of `IsGroundState`. -/
theorem isGroundState_iff [Fintype ι] (H : IsingHamiltonian ι) (s : ι → Bool) :
    H.IsGroundState s ↔ ∀ s' : ι → Bool, H.eval s ≤ H.eval s' :=
  Iff.rfl

/-- Every Ising Hamiltonian on a finite spin set attains a global ground state. -/
theorem exists_isGroundState [Fintype ι] (H : IsingHamiltonian ι) :
    ∃ s : ι → Bool, H.IsGroundState s := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ H.eval Finset.univ_nonempty
  exact ⟨s, fun s' => hs s' (Finset.mem_univ s')⟩

/-- Global ground-state energy of `H`: the minimum of `H.eval` over all spin configurations. -/
noncomputable def groundEnergy [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty H.eval

/-- The ground-state energy is a lower bound on `H.eval s` for every configuration `s`. -/
theorem groundEnergy_le [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (s : ι → Bool) :
    H.groundEnergy ≤ H.eval s :=
  Finset.inf'_le H.eval (Finset.mem_univ s)

/-- `groundEnergy H` is attained by some configuration `s`. -/
theorem exists_eval_eq_groundEnergy [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) :
    ∃ s : ι → Bool, H.eval s = H.groundEnergy := by
  obtain ⟨s, hs⟩ := H.exists_isGroundState
  refine ⟨s, le_antisymm ?_ (H.groundEnergy_le s)⟩
  exact Finset.le_inf' Finset.univ_nonempty H.eval fun s' _ => hs s'

/-- A configuration `s` is a ground state iff `H.eval s = H.groundEnergy`. -/
theorem isGroundState_iff_eval_eq_groundEnergy [Fintype ι] [DecidableEq ι]
    (H : IsingHamiltonian ι) (s : ι → Bool) :
    H.IsGroundState s ↔ H.eval s = H.groundEnergy := by
  constructor
  · intro hs
    exact le_antisymm (Finset.le_inf' Finset.univ_nonempty H.eval fun s' _ => hs s')
      (H.groundEnergy_le s)
  · intro heq s'
    rw [heq]
    exact H.groundEnergy_le s'

/-- Ground-state energy equals `e` iff `e` is a lower bound attained by some configuration. -/
theorem groundEnergy_eq_iff [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (e : ℝ) :
    H.groundEnergy = e ↔ (∀ s, e ≤ H.eval s) ∧ ∃ s, H.eval s = e := by
  constructor
  · rintro rfl
    exact ⟨H.groundEnergy_le, H.exists_eval_eq_groundEnergy⟩
  · rintro ⟨hle, s, hs⟩
    exact le_antisymm (hs ▸ H.groundEnergy_le s)
      (Finset.le_inf' Finset.univ_nonempty H.eval fun s' _ => hle s')

/-! ### Local block decomposition and exact spin elimination -/

/-- The neighbor set of spin `a` in `H`: all spins `j ≠ a` that co-occur with `a` in some
nonzero interaction term of `H` (Section 2, `main.tex:141-150`). -/
noncomputable def neighbors [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι) :
    Finset ι := by
  classical
  exact (Finset.univ.filter (fun S : Finset ι => a ∈ S ∧ H.coeff S ≠ 0)).biUnion
    (fun S => S.erase a)

/-- Membership in `H.neighbors a`. -/
theorem mem_neighbors_iff [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a j : ι) :
    j ∈ H.neighbors a ↔ ∃ S : Finset ι, a ∈ S ∧ H.coeff S ≠ 0 ∧ j ∈ S.erase a := by
  classical
  simp [neighbors, and_assoc]

/-- A spin `a` is never in its own neighbor set. -/
theorem not_mem_neighbors_self [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι) :
    a ∉ H.neighbors a := by
  rw [mem_neighbors_iff]
  rintro ⟨S, _, _, hmem⟩
  exact (Finset.mem_erase.mp hmem).1 rfl

/-- The local field polynomial `P(s_nbr)` multiplying spin `s_a` in `H`
(Section 2, Eq. `eq:local-block`). -/
def localPoly [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι) (s : ι → Bool) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι => a ∈ S),
    H.coeff S * chi ℝ (S.erase a) s

/-- The remainder energy `H_rem(s_{\setminus a})` collecting all terms of `H` not involving
spin `a` (Section 2, `main.tex:141-150`). -/
def remEval [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι) (s : ι → Bool) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι => a ∉ S),
    H.coeff S * chi ℝ S s

/-- Expansion of `H.localPoly a s` as a sum over subsets containing `a`. -/
theorem localPoly_eq_sum [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (s : ι → Bool) :
    H.localPoly a s =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => a ∈ S),
        H.coeff S * chi ℝ (S.erase a) s := by
  unfold localPoly
  rfl

/-- Expansion of `H.remEval a s` as a sum over subsets avoiding `a`. -/
theorem remEval_eq_sum [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (s : ι → Bool) :
    H.remEval a s =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => a ∉ S),
        H.coeff S * chi ℝ S s := by
  unfold remEval
  rfl

/-- Updating spin `a` does not change `localPoly H a`. -/
theorem localPoly_update [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (s : ι → Bool) (b : Bool) :
    H.localPoly a (Function.update s a b) = H.localPoly a s := by
  unfold localPoly
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [chi_update_of_notMem (Finset.notMem_erase a S)]

/-- Updating spin `a` does not change `remEval H a`. -/
theorem remEval_update [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (s : ι → Bool) (b : Bool) :
    H.remEval a (Function.update s a b) = H.remEval a s := by
  unfold remEval
  refine Finset.sum_congr rfl fun S hS => ?_
  have ha : a ∉ S := (Finset.mem_filter.mp hS).2
  rw [chi_update_of_notMem ha]

/-- `localPoly H a` depends only on the values of `s` on `H.neighbors a`. -/
theorem localPoly_congr_neighbors [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    {s₁ s₂ : ι → Bool} (h : ∀ j ∈ H.neighbors a, s₁ j = s₂ j) :
    H.localPoly a s₁ = H.localPoly a s₂ := by
  unfold localPoly
  refine Finset.sum_congr rfl fun S hS => ?_
  by_cases hc : H.coeff S = 0
  · simp [hc]
  · congr 1
    simp only [chi_eq_prod_signVal]
    refine Finset.prod_congr rfl fun j hj => ?_
    have ha : a ∈ S := (Finset.mem_filter.mp hS).2
    have hnbr : j ∈ H.neighbors a := (mem_neighbors_iff H a j).mpr ⟨S, ha, hc, hj⟩
    rw [h j hnbr]

/-- Exact local block decomposition `H(s) = H_rem(s) + s_a * P(s_nbr)`
(Section 2, Eq. `eq:local-block`). -/
theorem eval_eq_remEval_add_localPoly [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι)
    (a : ι) (s : ι → Bool) :
    H.eval s = H.remEval a s + signVal (s a) * H.localPoly a s := by
  unfold eval remEval localPoly
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι => a ∉ S)]
  have hnot : Finset.univ.filter (fun S : Finset ι => ¬a ∉ S) =
      Finset.univ.filter (fun S : Finset ι => a ∈ S) := by
    ext S; simp
  rw [hnot, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  have ha : a ∈ S := (Finset.mem_filter.mp hS).2
  have hchi : chi ℝ S s = signVal (s a) * chi ℝ (S.erase a) s := by
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, ← Finset.mul_prod_erase S _ ha]
  rw [hchi]
  ring

/-- Exact single-spin elimination operator replacing `s_a P(s_nbr)` with the unique multilinear
polynomial matching `-|P(s_nbr)|` (Section 2, `main.tex:152-187`). -/
noncomputable def eliminate [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι) :
    IsingHamiltonian ι :=
  ofFun (fun s => H.remEval a s - |H.localPoly a s|)

/-- Reduced `(N - 1)`-spin Hamiltonian on `{i : ι // i ≠ a}` obtained by restricting
`H.eliminate a` to the remaining spins. -/
noncomputable def eliminateSub [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι) :
    IsingHamiltonian {i : ι // i ≠ a} :=
  ofFun (fun s' =>
    let s : ι → Bool := fun i => if h : i = a then false else s' ⟨i, h⟩
    H.remEval a s - |H.localPoly a s|)

/-- Multi-spin exact elimination of a subset `I : Finset ι` of spins: for any assignment to
spins outside `I`, minimizes `H.eval` over all assignments to the spins in `I`. -/
noncomputable def eliminateSet [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι)
    (I : Finset ι) : IsingHamiltonian ι :=
  ofFun (fun s =>
    Finset.univ.inf' Finset.univ_nonempty
      (fun t : I → Bool => H.eval (fun i => if hi : i ∈ I then t ⟨i, hi⟩ else s i)))

/-- Optimal recovery bit for spin `a` given the remaining configuration `s`:
`false` (`+1`) when `P(s_nbr) ≤ 0`, `true` (`-1`) when `P(s_nbr) > 0`, realizing
`s_a = -sgn(P(s_nbr))` (Section 2, `main.tex:153-154`). -/
noncomputable def optimalSpin [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (s : ι → Bool) : Bool := by
  classical
  exact decide (0 < H.localPoly a s)

/-- Back-mapping a configuration `s` on the reduced system to a full configuration by setting
spin `a` to `H.optimalSpin a s`. -/
noncomputable def backMap [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (s : ι → Bool) : ι → Bool :=
  Function.update s a (H.optimalSpin a s)

/-- The optimal spin satisfies
`signVal (H.optimalSpin a s) * H.localPoly a s = -|H.localPoly a s|`. -/
theorem signVal_optimalSpin_mul_localPoly [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι)
    (a : ι) (s : ι → Bool) :
    signVal (H.optimalSpin a s) * H.localPoly a s = -|H.localPoly a s| := by
  classical
  unfold optimalSpin
  by_cases h : 0 < H.localPoly a s
  · simp [h, abs_of_pos h]
  · simp [h, abs_of_nonpos (le_of_not_gt h)]

/-- `H.eval (H.backMap a s)` equals `H.remEval a s - |H.localPoly a s|`. -/
theorem eval_backMap [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (s : ι → Bool) :
    H.eval (H.backMap a s) = H.remEval a s - |H.localPoly a s| := by
  unfold backMap
  rw [eval_eq_remEval_add_localPoly H a, remEval_update, localPoly_update, Function.update_self,
    signVal_optimalSpin_mul_localPoly, sub_eq_add_neg]

/-- Fourier coefficient characterization of `H.eliminate a`. -/
theorem eliminate_coeff [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (S : Finset ι) :
    (H.eliminate a).coeff S = fourierCoeff (fun s => H.remEval a s - |H.localPoly a s|) S := by
  unfold eliminate
  rw [ofFun_coeff]

/-- Evaluation of `H.eliminate a` equals `H.remEval a s - |H.localPoly a s|`. -/
theorem eliminate_eval [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (s : ι → Bool) :
    (H.eliminate a).eval s = H.remEval a s - |H.localPoly a s| := by
  unfold eliminate
  rw [eval_ofFun]

/-- Evaluation of the `(N - 1)`-spin restriction `H.eliminateSub a`. -/
theorem eliminateSub_eval [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (s' : {i : ι // i ≠ a} → Bool) :
    (H.eliminateSub a).eval s' =
      (H.eliminate a).eval (fun i => if h : i = a then false else s' ⟨i, h⟩) := by
  unfold eliminateSub
  rw [eval_ofFun, eliminate_eval]

/-- Evaluation of `H.eliminateSet I`. -/
theorem eliminateSet_eval [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (I : Finset ι)
    (s : ι → Bool) :
    (H.eliminateSet I).eval s =
      Finset.univ.inf' Finset.univ_nonempty
        (fun t : I → Bool => H.eval (fun i => if hi : i ∈ I then t ⟨i, hi⟩ else s i)) := by
  unfold eliminateSet
  rw [eval_ofFun]

/-- Decision predicate for `H.optimalSpin a s`. -/
theorem optimalSpin_eq_true_iff [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (s : ι → Bool) :
    H.optimalSpin a s = true ↔ 0 < H.localPoly a s := by
  classical
  unfold optimalSpin
  simp

/-- `H.optimalSpin a s = false` iff `H.localPoly a s ≤ 0`. -/
theorem optimalSpin_eq_false_iff [Fintype ι] [DecidableEq ι] (H : IsingHamiltonian ι) (a : ι)
    (s : ι → Bool) :
    H.optimalSpin a s = false ↔ H.localPoly a s ≤ 0 := by
  classical
  unfold optimalSpin
  simp

end IsingHamiltonian

end Papers.arxiv_2505_07163
