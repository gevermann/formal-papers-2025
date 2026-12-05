module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Sperl, Luca Saluzzi, Dante Kalise,
   Lars Grüne, "Separable Approximations of Optimal Value Functions and Their Representation by
   Neural Networks", arXiv:2502.08559, https://arxiv.org/abs/2502.08559v2, DOI:
   https://doi.org/10.1137/25m173346x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08559.NeuralNetworkRepresentation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sequential Path Digraphs, Logistic Sigmoid, Sobolev Losses, and Trigonometric Benchmarks

This module formalizes the structural corollaries of Section 5 (`sections/Connection_NN.tex`)
and the mathematical benchmarks of Section 6 (`sections/NN_ocp.tex`) of *Separable approximations
of high-dimensional functions with decaying sensitivity* (`arXiv:2502.08559`):

1. **Sequential Path Digraph (`pathDigraph`) and Curse-of-Dimensionality Avoidance**:
   nearest-neighbor path digraph on `Fin s`, exact shortest-path distance `|i - j|`, constant
   sphere growth bound `r ≡ 2`, exact forward-neighborhood cardinality, and dimension-independent
   bound `maxNeighborhoodDim (pathDigraph s) (fun _ ↦ 1) l ≤ l + 1` (attained with equality when
   `l + 1 ≤ s`).
2. **Logistic Sigmoid Activation and Training Loss Functionals**:
   standard logistic sigmoid `logisticSigmoid t = (1 + exp (-t))⁻¹` with `(0, 1)` bounds,
   `C^∞` smoothness, strict monotonicity, and non-polynomiality (`logisticSigmoid_not_polynomial`);
   guarded empirical MSE (`empiricalMSE`) and pointwise Sobolev-origin training loss
   (`sobolevOriginLoss`).
3. **Non-Quadratic Trigonometric Benchmarks (`NN_ocp.tex` lines 168–181)**:
   exponential benchmark `sinExpValue` and polynomial benchmark `sinPolyValue`, proving
   non-separability at `s = 2` (`not_isDSeparableAgent_one_sinExpValue`), global decaying
   sensitivity on `pathDigraph s` (`hasDecayingSensitivity_sinExpValue`,
   `hasDecayingSensitivity_sinPolyValue`), failure of uniform decay at `ρ = 1`
   (`not_exists_uniform_hasDecayingSensitivity_sinExpValue_one`), and unconditional polynomial-size
   logistic-sigmoid S-NN approximation across all dimensions `s`
   (`exists_snn_logisticSigmoid_sinExpValue`, `exists_snn_logisticSigmoid_sinPolyValue`).

## Main declarations

- `DecayingSensitivity.pathDigraph`, `DecayingSensitivity.isLoopless_pathDigraph`,
  `DecayingSensitivity.isSymmetric_pathDigraph`, `DecayingSensitivity.edist_pathDigraph`,
  `DecayingSensitivity.isGraphGrowthBound_pathDigraph`,
  `DecayingSensitivity.mem_forwardNeighborhood_pathDigraph_iff`,
  `DecayingSensitivity.maxNeighborhoodDim_pathDigraph_le`,
  `DecayingSensitivity.maxNeighborhoodDim_pathDigraph_eq_of_add_one_le`.
- `DecayingSensitivity.logisticSigmoid`, `DecayingSensitivity.logisticSigmoid_mem_Ioo`,
  `DecayingSensitivity.contDiff_logisticSigmoid`,
  `DecayingSensitivity.logisticSigmoid_not_polynomial`.
- `DecayingSensitivity.empiricalMSE`, `DecayingSensitivity.empiricalMSE_eq_zero_iff`,
  `DecayingSensitivity.empiricalMSE_le_of_forall_abs_sub_le`,
  `DecayingSensitivity.sobolevOriginLoss`, `DecayingSensitivity.sobolevOriginLoss_self_eq_zero`.
- `DecayingSensitivity.sinExpValue`, `DecayingSensitivity.sinPolyValue`,
  `DecayingSensitivity.not_isDSeparableAgent_one_sinExpValue`,
  `DecayingSensitivity.hasDecayingSensitivity_sinExpValue`,
  `DecayingSensitivity.not_exists_uniform_hasDecayingSensitivity_sinExpValue_one`,
  `DecayingSensitivity.exists_snn_logisticSigmoid_sinExpValue`,
  `DecayingSensitivity.hasDecayingSensitivity_sinPolyValue`,
  `DecayingSensitivity.exists_snn_logisticSigmoid_sinPolyValue`.

## Source correspondence

- `sections/Connection_NN.tex`:
  - Sequential-graph curse-of-dimensionality remark (lines 56–67): `pathDigraph`,
    `edist_pathDigraph`, `isGraphGrowthBound_pathDigraph`, `maxNeighborhoodDim_pathDigraph_le`,
    `maxNeighborhoodDim_pathDigraph_eq_of_add_one_le`.
- `sections/NN_ocp.tex`:
  - `\label{eq:NN_ocp:MSE}`, logistic sigmoid, and Sobolev-origin loss (lines 11–20):
    `logisticSigmoid`, `contDiff_logisticSigmoid`, `logisticSigmoid_not_polynomial`,
    `empiricalMSE`, `sobolevOriginLoss`.
  - Non-quadratic sensitivity benchmarks `V` and `Ṽ` (lines 168–181): `sinExpValue`,
    `sinPolyValue`, `not_isDSeparableAgent_one_sinExpValue`, `hasDecayingSensitivity_sinExpValue`,
    `not_exists_uniform_hasDecayingSensitivity_sinExpValue_one`,
    `exists_snn_logisticSigmoid_sinExpValue`, `hasDecayingSensitivity_sinPolyValue`,
    `exists_snn_logisticSigmoid_sinPolyValue`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_08559

open Filter Finset Function Set Topology
open scoped ContDiff InnerProductSpace Real

namespace DecayingSensitivity

section SequentialPathDigraph

/-- Undirected nearest-neighbor sequential path digraph on `Fin s` (`i ~ j` iff `|i - j| = 1`,
`Connection_NN.tex` lines 56–67). -/
def pathDigraph (s : ℕ) : Digraph (Fin s) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)

lemma pathDigraph_def (s : ℕ) :
    pathDigraph s = ⟨fun i j ↦ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)⟩ := rfl

@[simp, grind =] theorem pathDigraph_adj {s : ℕ} {i j : Fin s} :
    (pathDigraph s).Adj i j ↔ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) := .rfl

/-- `pathDigraph s` is loopless. -/
theorem isLoopless_pathDigraph (s : ℕ) : (pathDigraph s).IsLoopless := by
  intro i hi
  rcases hi with h | h <;> omega

/-- `pathDigraph s` is symmetric. -/
theorem isSymmetric_pathDigraph (s : ℕ) : (pathDigraph s).IsSymmetric := by
  intro i j h
  exact h.symm

/-- Shortest-path distance in `pathDigraph s` equals `(|(i : ℤ) - (j : ℤ)|.natAbs : ℕ∞)`. -/
@[simp, grind =] theorem edist_pathDigraph {s : ℕ} (i j : Fin s) :
    (pathDigraph s).edist i j = ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℕ) : ℕ∞) := by
  let d : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))
  have hle_fwd : ∀ (a b : Fin s), a.val ≤ b.val →
      (pathDigraph s).edist a b ≤ ((b.val - a.val : ℕ) : ℕ∞) := by
    intro a b hab
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
    induction k generalizing a with
    | zero =>
      have ha : a = b := Fin.ext (by omega)
      subst ha
      simp
    | succ k ih =>
      have hsucc_lt : a.val + 1 < s := by omega
      let a' : Fin s := ⟨a.val + 1, hsucc_lt⟩
      have hadj : (pathDigraph s).Adj a a' := Or.inl rfl
      have h1 : (pathDigraph s).edist a a' ≤ 1 := Digraph.edist_le_of_adj hadj
      have h2 := ih a' (by change a.val + 1 ≤ b.val; omega) (by change b.val = a.val + 1 + k; omega)
      have htri := (pathDigraph s).edist_triangle a a' b
      have hcast : (1 : ℕ∞) + ((b.val - (a.val + 1) : ℕ) : ℕ∞) = ((b.val - a.val : ℕ) : ℕ∞) := by
        norm_cast
        omega
      calc
        (pathDigraph s).edist a b ≤ (pathDigraph s).edist a a' + (pathDigraph s).edist a' b := htri
        _ ≤ 1 + ((b.val - (a.val + 1) : ℕ) : ℕ∞) := add_le_add h1 h2
        _ = ((b.val - a.val : ℕ) : ℕ∞) := hcast
  have hle : (pathDigraph s).edist i j ≤ (d : ℕ∞) := by
    rcases le_total i.val j.val with hij | hji
    · have hd : d = j.val - i.val := by dsimp [d]; omega
      rw [hd]
      exact hle_fwd i j hij
    · have hd : d = i.val - j.val := by dsimp [d]; omega
      rw [hd]
      calc
        (pathDigraph s).edist i j = (pathDigraph s).reverse.edist j i :=
          (Digraph.edist_reverse (pathDigraph s) j i).symm
        _ = (pathDigraph s).edist j i := by
          rw [Digraph.isSymmetric_iff_reverse_eq.mp (isSymmetric_pathDigraph s)]
        _ ≤ ((i.val - j.val : ℕ) : ℕ∞) := hle_fwd j i hji
  have hge_walk : ∀ {u v : Fin s} (p : TauCeti.ArrowWalk (pathDigraph s).AdjHom u v),
      Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp
    | @cons x y q e ih =>
      have hadj : (pathDigraph s).Adj x y := e.down
      change Int.natAbs ((u : ℤ) - (y : ℤ)) ≤ TauCeti.ArrowWalk.length q + 1
      rcases hadj with hxy | hyx <;> omega
  have hge : (d : ℕ∞) ≤ (pathDigraph s).edist i j := by
    rw [Digraph.edist_def]
    refine le_iInf fun p ↦ ?_
    change ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℕ) : ℕ∞) ≤ (p.length : ℕ∞)
    exact Nat.cast_le.mpr (hge_walk p)
  exact le_antisymm hle hge

/-- `pathDigraph s` satisfies `IsGraphGrowthBound` with constant sphere bound `r ≡ 2`
(`C_hat = 2`, `μ = 1`), since each vertex has at most two vertices at exact distance `k ≥ 1`. -/
theorem isGraphGrowthBound_pathDigraph (s : ℕ) :
    IsGraphGrowthBound (pathDigraph s) (fun _ ↦ 2) := by
  classical
  rw [isGraphGrowthBound_iff_forall_one_le]
  intro k hk j
  let hiIdx : Fin s := ⟨min (j.val + k) (s - 1), by omega⟩
  let loIdx : Fin s := ⟨j.val - k, by omega⟩
  refine (Finset.card_le_card (t := ({hiIdx, loIdx} : Finset (Fin s))) ?_).trans ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hed := hi.2
    rw [edist_pathDigraph, Nat.cast_inj] at hed
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases le_or_gt j.val i.val with hji | hij
    · left
      ext
      dsimp only [hiIdx]
      have hiv : i.val = j.val + k := by omega
      have hlt : i.val < s := i.isLt
      omega
    · right
      ext
      dsimp only [loIdx]
      omega
  · exact Finset.card_le_two

/-- Exact forward-neighborhood membership in `pathDigraph s`:
`i ∈ forwardNeighborhood (pathDigraph s) l j` iff `j.val ≤ i.val` and `i.val ≤ j.val + l`. -/
@[grind =] theorem mem_forwardNeighborhood_pathDigraph_iff {s l : ℕ} {i j : Fin s} :
    i ∈ forwardNeighborhood (pathDigraph s) l j ↔ j.val ≤ i.val ∧ i.val ≤ j.val + l := by
  rw [mem_forwardNeighborhood_iff, edist_pathDigraph, Nat.cast_le]
  omega

/-- Exact forward-neighborhood cardinality `(forwardNeighborhood (pathDigraph s) l j).card ≤ l + 1`.
-/
theorem card_forwardNeighborhood_pathDigraph_le (s l : ℕ) (j : Fin s) :
    (forwardNeighborhood (pathDigraph s) l j).card ≤ l + 1 := by
  have hsub : forwardNeighborhood (pathDigraph s) l j ⊆
      Finset.univ.filter fun i : Fin s ↦ i.val ∈ Finset.Icc j.val (j.val + l) := by
    intro i hi
    rw [mem_forwardNeighborhood_pathDigraph_iff] at hi
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨Finset.mem_univ i, hi⟩
  refine (Finset.card_le_card hsub).trans ?_
  have hcard : (Finset.univ.filter fun i : Fin s ↦ i.val ∈ Finset.Icc j.val (j.val + l)).card ≤
      (Finset.Icc j.val (j.val + l)).card :=
    Finset.card_le_card_of_injOn Fin.val (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun a _ b _ h ↦ Fin.ext h)
  refine hcard.trans ?_
  rw [Nat.card_Icc]
  omega

/-- **Curse-of-dimensionality avoidance on sequential graphs (`Connection_NN.tex` lines 60–67)**:
for `1`-dimensional subsystems `n ≡ 1` on `pathDigraph s`, `maxNeighborhoodDim (pathDigraph s) n l`
is bounded by `l + 1`, **completely independent of `s`**. -/
theorem maxNeighborhoodDim_pathDigraph_le (s l : ℕ) :
    maxNeighborhoodDim (pathDigraph s) (fun _ : Fin s ↦ 1) l ≤ l + 1 := by
  rw [maxNeighborhoodDim_def]
  refine Finset.sup_le fun j _ ↦ ?_
  rw [neighborhoodDim_def, Finset.sum_const, smul_eq_mul, mul_one]
  exact card_forwardNeighborhood_pathDigraph_le s l j

/-- Whenever `l + 1 ≤ s`, `maxNeighborhoodDim (pathDigraph s) (fun _ ↦ 1) l = l + 1` exactly
(`Connection_NN.tex` line 66: `d = l + 1`). -/
theorem maxNeighborhoodDim_pathDigraph_eq_of_add_one_le {s l : ℕ} (hs : l + 1 ≤ s) :
    maxNeighborhoodDim (pathDigraph s) (fun _ : Fin s ↦ 1) l = l + 1 := by
  refine le_antisymm (maxNeighborhoodDim_pathDigraph_le s l) ?_
  let j0 : Fin s := ⟨0, by omega⟩
  have hle := neighborhoodDim_le_maxNeighborhoodDim (pathDigraph s) (fun _ : Fin s ↦ 1) l j0
  refine le_trans ?_ hle
  rw [neighborhoodDim_def, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : (Finset.range (l + 1)).card ≤ (forwardNeighborhood (pathDigraph s) l j0).card :=
    Finset.card_le_card_of_injOn
      (fun m ↦ if hm : m < l + 1 then (⟨m, by omega⟩ : Fin s) else j0)
      (fun m hm ↦ by
        have hm' : m < l + 1 := Finset.mem_range.mp hm
        simp only [hm', ↓reduceDIte, Finset.mem_coe]
        rw [mem_forwardNeighborhood_pathDigraph_iff]
        exact ⟨Nat.zero_le _, by dsimp [j0]; omega⟩)
      (fun a ha b hb h ↦ by
        have ha' : a < l + 1 := Finset.mem_range.mp ha
        have hb' : b < l + 1 := Finset.mem_range.mp hb
        simp only [ha', hb', ↓reduceDIte] at h
        simpa using congrArg Fin.val h)
  simpa using hcard

end SequentialPathDigraph

section LogisticAndLosses

/-- Standard logistic sigmoid activation `σ(t) = (1 + exp(-t))⁻¹` (`NN_ocp.tex` line 14). -/
noncomputable def logisticSigmoid (t : ℝ) : ℝ :=
  (1 + Real.exp (-t))⁻¹

lemma logisticSigmoid_def (t : ℝ) : logisticSigmoid t = (1 + Real.exp (-t))⁻¹ := rfl

/-- `logisticSigmoid` is strictly bounded in `(0, 1)`. -/
theorem logisticSigmoid_mem_Ioo (t : ℝ) : logisticSigmoid t ∈ Set.Ioo 0 1 := by
  rw [logisticSigmoid_def]
  have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Magnitude bound `|logisticSigmoid t| ≤ 1` for every `t : ℝ`. -/
theorem abs_logisticSigmoid_le_one (t : ℝ) : |logisticSigmoid t| ≤ 1 := by
  have h := logisticSigmoid_mem_Ioo t
  rw [abs_of_pos h.1]
  exact h.2.le

/-- `logisticSigmoid` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_logisticSigmoid {m : WithTop ℕ∞} : ContDiff ℝ m logisticSigmoid := by
  have heq : logisticSigmoid = fun t ↦ (1 + Real.exp (-t))⁻¹ := funext logisticSigmoid_def
  rw [heq]
  exact (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv
    fun t ↦ (by linarith [Real.exp_pos (-t)] : 1 + Real.exp (-t) ≠ 0)

/-- `logisticSigmoid` is strictly monotone on `ℝ`. -/
theorem strictMono_logisticSigmoid : StrictMono logisticSigmoid := by
  intro a b hab
  rw [logisticSigmoid_def, logisticSigmoid_def]
  have ha : 0 < 1 + Real.exp (-b) := by linarith [Real.exp_pos (-b)]
  exact inv_strictAnti₀ ha (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)])

/-- `logisticSigmoid` is not globally equal to any polynomial (`Corominas`-eligible activation). -/
theorem logisticSigmoid_not_polynomial :
    ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, logisticSigmoid t = p.eval t :=
  ShallowNetwork.not_exists_polynomial_of_bounded_nonconstant
    ⟨1, abs_logisticSigmoid_le_one⟩
    ⟨0, 1, (strictMono_logisticSigmoid zero_lt_one).ne⟩

/-- Guarded empirical Mean Squared Error (`\label{eq:NN_ocp:MSE}`, `NN_ocp.tex` line 12) over a
finite dataset `pts : ι → X`, totalizing to `0` on empty index sets `[IsEmpty ι]`. -/
noncomputable def empiricalMSE {X ι : Type*} [Fintype ι] (V W : X → ℝ) (pts : ι → X) : ℝ :=
  (∑ i : ι, (V (pts i) - W (pts i)) ^ 2) / (Fintype.card ι : ℝ)

lemma empiricalMSE_def {X ι : Type*} [Fintype ι] (V W : X → ℝ) (pts : ι → X) :
    empiricalMSE V W pts = (∑ i : ι, (V (pts i) - W (pts i)) ^ 2) / (Fintype.card ι : ℝ) := rfl

@[simp, grind =] theorem empiricalMSE_empty {X ι : Type*} [Fintype ι] [IsEmpty ι]
    (V W : X → ℝ) (pts : ι → X) : empiricalMSE V W pts = 0 := by
  simp [empiricalMSE_def]

@[simp, grind =] theorem empiricalMSE_self {X ι : Type*} [Fintype ι] (V : X → ℝ)
    (pts : ι → X) : empiricalMSE V V pts = 0 := by
  simp [empiricalMSE_def]

/-- `empiricalMSE` is always nonnegative. -/
theorem empiricalMSE_nonneg {X ι : Type*} [Fintype ι] (V W : X → ℝ) (pts : ι → X) :
    0 ≤ empiricalMSE V W pts := by
  rw [empiricalMSE_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty finite dataset, `empiricalMSE V W pts = 0` iff `W` matches `V` at every data
point. -/
theorem empiricalMSE_eq_zero_iff {X ι : Type*} [Fintype ι] [Nonempty ι] (V W : X → ℝ)
    (pts : ι → X) : empiricalMSE V W pts = 0 ↔ ∀ i : ι, W (pts i) = V (pts i) := by
  rw [empiricalMSE_def, div_eq_zero_iff]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [or_iff_left hcard, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- Uniform pointwise approximation `|W x - V x| ≤ ε` on a domain containing `pts` implies
`empiricalMSE V W pts ≤ ε ^ 2`. -/
theorem empiricalMSE_le_of_forall_abs_sub_le {X ι : Type*} [Fintype ι] {V W : X → ℝ}
    {pts : ι → X} {ε : ℝ} (h : ∀ i : ι, |W (pts i) - V (pts i)| ≤ ε) :
    empiricalMSE V W pts ≤ ε ^ 2 := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · rw [empiricalMSE_empty]
    exact sq_nonneg ε
  · rw [empiricalMSE_def]
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hcard_pos]
    calc
      (∑ i : ι, (V (pts i) - W (pts i)) ^ 2)
        ≤ ∑ _ : ι, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (V (pts i) - W (pts i)), abs_sub_comm]
            exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = ε ^ 2 * (Fintype.card ι : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Sobolev-origin pointwise training loss `L(x; W)` (`NN_ocp.tex` line 18):
`(V(x) - W(x))² + ν_g ‖∇V(x) - ∇W(x)‖² + ν_z (W(0)² + ‖∇W(0)‖²)` for differentiable scalar
functions on `AgentState n`. -/
noncomputable def sobolevOriginLoss {s : ℕ} {n : Fin s → ℕ} (ν_g ν_z : ℝ)
    (V W : AgentState n → ℝ) (x : AgentState n) : ℝ :=
  (V x - W x) ^ 2 + ν_g * ‖fderiv ℝ V x - fderiv ℝ W x‖ ^ 2 +
    ν_z * (W 0 ^ 2 + ‖fderiv ℝ W 0‖ ^ 2)

lemma sobolevOriginLoss_def {s : ℕ} {n : Fin s → ℕ} (ν_g ν_z : ℝ) (V W : AgentState n → ℝ)
    (x : AgentState n) :
    sobolevOriginLoss ν_g ν_z V W x =
      (V x - W x) ^ 2 + ν_g * ‖fderiv ℝ V x - fderiv ℝ W x‖ ^ 2 +
        ν_z * (W 0 ^ 2 + ‖fderiv ℝ W 0‖ ^ 2) := rfl

/-- When `ν_g = 0` and `ν_z = 0`, `sobolevOriginLoss` reduces to squared pointwise error. -/
@[simp, grind =] theorem sobolevOriginLoss_zero_weights {s : ℕ} {n : Fin s → ℕ}
    (V W : AgentState n → ℝ) (x : AgentState n) :
    sobolevOriginLoss 0 0 V W x = (V x - W x) ^ 2 := by
  simp [sobolevOriginLoss_def]

/-- `sobolevOriginLoss` is nonnegative whenever `0 ≤ ν_g` and `0 ≤ ν_z`. -/
theorem sobolevOriginLoss_nonneg {s : ℕ} {n : Fin s → ℕ} {ν_g ν_z : ℝ} (hg : 0 ≤ ν_g)
    (hz : 0 ≤ ν_z) (V W : AgentState n → ℝ) (x : AgentState n) :
    0 ≤ sobolevOriginLoss ν_g ν_z V W x := by
  rw [sobolevOriginLoss_def]
  positivity

/-- When `V 0 = 0` and `fderiv ℝ V 0 = 0`, `V` achieves exact zero `sobolevOriginLoss` at every
point `x` (`sobolevOriginLoss ν_g ν_z V V x = 0`). -/
theorem sobolevOriginLoss_self_eq_zero {s : ℕ} {n : Fin s → ℕ} (ν_g ν_z : ℝ)
    {V : AgentState n → ℝ} (h0 : V 0 = 0) (hd0 : fderiv ℝ V 0 = 0) (x : AgentState n) :
    sobolevOriginLoss ν_g ν_z V V x = 0 := by
  simp [sobolevOriginLoss_def, h0, hd0]

end LogisticAndLosses

section TrigonometricBenchmarks

/-- Non-quadratic exponential trigonometric benchmark (`NN_ocp.tex` line 171):
`V_ρ(x) = ∑_{i, j : Fin s} sin(x_i) sin(x_j) ρ ^ |i - j|` on `AgentState (fun _ : Fin s ↦ 1)`. -/
noncomputable def sinExpValue (s : ℕ) (ρ : ℝ) (x : AgentState (fun _ : Fin s ↦ 1)) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s,
    Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) *
      ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))

lemma sinExpValue_def (s : ℕ) (ρ : ℝ) (x : AgentState (fun _ : Fin s ↦ 1)) :
    sinExpValue s ρ x = ∑ i : Fin s, ∑ j : Fin s,
      Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) *
        ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := rfl

@[simp, grind =] theorem sinExpValue_zero_state (s : ℕ) (ρ : ℝ) :
    sinExpValue s ρ 0 = 0 := by
  simp [sinExpValue_def]

/-- Non-quadratic polynomial trigonometric benchmark (`NN_ocp.tex` line 176):
`Ṽ_α(x) = ∑_{i, j : Fin s} sin(x_i) sin(x_j) (|i - j| + 1) ^ (-α)` on
`AgentState (fun _ : Fin s ↦ 1)`. -/
noncomputable def sinPolyValue (s : ℕ) (α : ℝ) (x : AgentState (fun _ : Fin s ↦ 1)) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s,
    Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) *
      ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) + 1) ^ (-α)

lemma sinPolyValue_def (s : ℕ) (α : ℝ) (x : AgentState (fun _ : Fin s ↦ 1)) :
    sinPolyValue s α x = ∑ i : Fin s, ∑ j : Fin s,
      Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) *
        ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) + 1) ^ (-α) := rfl

@[simp, grind =] theorem sinPolyValue_zero_state (s : ℕ) (α : ℝ) :
    sinPolyValue s α 0 = 0 := by
  simp [sinPolyValue_def]

private noncomputable def coordSinFun {s : ℕ} (i : Fin s)
    (x : AgentState (fun _ : Fin s ↦ 1)) : ℝ :=
  Real.sin ((x i).ofLp 0)

private lemma coordSinFun_contDiff {s : ℕ} (i : Fin s) :
    ContDiff ℝ ∞ (coordSinFun (s := s) i) := by
  let L : AgentState (fun _ : Fin s ↦ 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (PiLp.proj 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin 1)) i)
  have heq : coordSinFun (s := s) i = fun x ↦ Real.sin (L x) := rfl
  rw [heq]
  exact Real.contDiff_sin.comp L.contDiff

private lemma sinWeightedSum_contDiff (s : ℕ) (w : Fin s → Fin s → ℝ) :
    ContDiff ℝ ∞ (fun x : AgentState (fun _ : Fin s ↦ 1) ↦
      ∑ i : Fin s, ∑ j : Fin s,
        Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) * w i j) := by
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  exact ((coordSinFun_contDiff i).mul (coordSinFun_contDiff j)).mul contDiff_const

private lemma sinWeightedSum_hasDecayingSensitivity {s : ℕ} (w : Fin s → Fin s → ℝ)
    (hw_symm : ∀ i j, w i j = w j i) {γ : ℝ → ℝ} (hγ : IsClassL γ)
    (hw_bound : ∀ i j : Fin s, i ≠ j →
      2 * |w i j| ≤ evalClassLENat γ ((pathDigraph s).edist i j)) :
    HasDecayingSensitivity (pathDigraph s) Set.univ γ
      (fun x : AgentState (fun _ : Fin s ↦ 1) ↦
        ∑ i : Fin s, ∑ j : Fin s,
          Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) * w i j) := by
  let V : AgentState (fun _ : Fin s ↦ 1) → ℝ := fun x ↦
    ∑ i : Fin s, ∑ j : Fin s, Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) * w i j
  refine ⟨hγ, fun i j hij x _ z_i _ ↦ ?_⟩
  let x' : AgentState (fun _ : Fin s ↦ 1) := updateBlock x i z_i
  let Δ : Fin s → Fin s → ℝ := fun a b ↦
    (Real.sin ((x a).ofLp 0) * Real.sin ((x b).ofLp 0) -
        Real.sin ((blockZero j x a).ofLp 0) * Real.sin ((blockZero j x b).ofLp 0)) * w a b -
      (Real.sin ((x' a).ofLp 0) * Real.sin ((x' b).ofLp 0) -
        Real.sin ((blockZero j x' a).ofLp 0) * Real.sin ((blockZero j x' b).ofLp 0)) * w a b
  have hsum : influenceMap V j x - influenceMap V j x' = ∑ a : Fin s, ∑ b : Fin s, Δ a b := by
    simp only [influenceMap_def, V, ← Finset.sum_sub_distrib, sub_mul, Δ]
  have hrow_zero : ∀ a : Fin s, a ≠ i → a ≠ j → ∑ b : Fin s, Δ a b = 0 := fun a hai haj ↦
    Finset.sum_eq_zero fun b _ ↦ by
      rcases eq_or_ne b j with rfl | hbj
      · simp [Δ, x', hai, hij.symm]
      · simp [Δ, blockZero_ne _ haj, blockZero_ne _ hbj]
  have hsum2 : ∑ a : Fin s, ∑ b : Fin s, Δ a b = (∑ b : Fin s, Δ i b) + (∑ b : Fin s, Δ j b) := by
    rw [← Finset.sum_pair (f := fun a ↦ ∑ b : Fin s, Δ a b) hij]
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact hrow_zero a ha.1 ha.2
  have h_i : ∑ b : Fin s, Δ i b =
      (Real.sin ((x i).ofLp 0) - Real.sin (z_i.ofLp 0)) * Real.sin ((x j).ofLp 0) * w i j := by
    rw [Fintype.sum_eq_single j]
    · simp [Δ, x', hij.symm]
      ring
    · intro b hbj
      simp [Δ, blockZero_ne _ hij, blockZero_ne _ hbj]
  have h_j : ∑ b : Fin s, Δ j b =
      (Real.sin ((x i).ofLp 0) - Real.sin (z_i.ofLp 0)) * Real.sin ((x j).ofLp 0) * w j i := by
    rw [Fintype.sum_eq_single i]
    · simp [Δ, x', hij.symm]
      ring
    · intro b hbi
      rcases eq_or_ne b j with rfl | hbj <;> simp [Δ, x', hij.symm, *]
  have hdiff : influenceMap V j x - influenceMap V j x' =
      (Real.sin ((x i).ofLp 0) - Real.sin (z_i.ofLp 0)) *
        Real.sin ((x j).ofLp 0) * (2 * w i j) := by
    rw [hsum, hsum2, h_i, h_j, hw_symm j i]
    ring
  rw [hdiff, abs_mul, abs_mul]
  have hsin_xi : |Real.sin ((x i).ofLp 0) - Real.sin (z_i.ofLp 0)| ≤ ‖x i - z_i‖ := by
    have hnorm : ‖x i - z_i‖ = |(x i).ofLp 0 - z_i.ofLp 0| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_one, sq_abs]
      simp
    rw [hnorm]
    exact Real.abs_sin_sub_sin_le _ _
  have hsin_xj : |Real.sin ((x j).ofLp 0)| ≤ ‖x j‖ := by
    have hnorm : ‖x j‖ = |(x j).ofLp 0| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_one, sq_abs]
    rw [hnorm]
    exact Real.abs_sin_le_abs
  have hw2 : |2 * w i j| ≤ evalClassLENat γ ((pathDigraph s).edist i j) := by
    simpa [abs_mul] using hw_bound i j hij
  calc
    |Real.sin ((x i).ofLp 0) - Real.sin (z_i.ofLp 0)| * |Real.sin ((x j).ofLp 0)| * |2 * w i j|
      ≤ ‖x i - z_i‖ * ‖x j‖ * evalClassLENat γ ((pathDigraph s).edist i j) := by
          refine mul_le_mul (mul_le_mul hsin_xi hsin_xj (abs_nonneg _) (norm_nonneg _)) hw2
            (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = evalClassLENat γ ((pathDigraph s).edist i j) * ‖x j‖ * ‖x i - z_i‖ := by ring

private lemma c1NormOn_sinWeightedSum_le (s : ℕ) (w : Fin s → Fin s → ℝ) (R : ℝ) (hR : 0 < R) :
    c1NormOn (agentCube (fun _ : Fin s ↦ 1) R)
      (fun x : AgentState (fun _ : Fin s ↦ 1) ↦
        ∑ i : Fin s, ∑ j : Fin s,
          Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) * w i j) ≤
      (1 + 2 * Real.sqrt (s : ℝ)) * ∑ i : Fin s, ∑ j : Fin s, |w i j| := by
  let Ω := agentCube (fun _ : Fin s ↦ 1) R
  let V : AgentState (fun _ : Fin s ↦ 1) → ℝ := fun x ↦
    ∑ i : Fin s, ∑ j : Fin s, Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) * w i j
  let Wsum : ℝ := ∑ i : Fin s, ∑ j : Fin s, |w i j|
  have hWsum_nonneg : 0 ≤ Wsum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hV_val : ∀ x ∈ Ω, ‖V x‖ ≤ Wsum := fun x _ ↦ by
    rw [Real.norm_eq_abs]
    calc
      |V x| ≤ ∑ i : Fin s, |∑ j : Fin s,
          Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) * w i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin s, ∑ j : Fin s,
          |Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) * w i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ Wsum := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul]
          have h1 : |Real.sin ((x i).ofLp 0)| ≤ 1 := Real.abs_sin_le_one _
          have h2 : |Real.sin ((x j).ofLp 0)| ≤ 1 := Real.abs_sin_le_one _
          have hprod : |Real.sin ((x i).ofLp 0)| * |Real.sin ((x j).ofLp 0)| ≤ 1 := by
            nlinarith [abs_nonneg (Real.sin ((x i).ofLp 0)), abs_nonneg (Real.sin ((x j).ofLp 0))]
          exact mul_le_of_le_one_left (abs_nonneg _) hprod
  let coordProj : Fin s → AgentState (fun _ : Fin s ↦ 1) →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (PiLp.proj 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin 1)) i)
  have hcoord_deriv : ∀ (i : Fin s) (x : AgentState (fun _ : Fin s ↦ 1)),
      HasFDerivAt (fun y : AgentState (fun _ : Fin s ↦ 1) ↦ Real.sin ((y i).ofLp 0))
        ((Real.cos ((x i).ofLp 0)) • coordProj i) x := fun i x ↦
    (Real.hasDerivAt_sin (coordProj i x)).comp_hasFDerivAt x (coordProj i).hasFDerivAt
  have hV_deriv : ∀ x : AgentState (fun _ : Fin s ↦ 1),
      HasFDerivAt V
        (∑ i : Fin s, ∑ j : Fin s, w i j •
          (Real.sin ((x i).ofLp 0) • ((Real.cos ((x j).ofLp 0)) • coordProj j) +
            Real.sin ((x j).ofLp 0) • ((Real.cos ((x i).ofLp 0)) • coordProj i))) x := by
    intro x
    change HasFDerivAt
      (fun y : AgentState (fun _ : Fin s ↦ 1) ↦ ∑ i : Fin s, ∑ j : Fin s,
        (Real.sin ((y i).ofLp 0) * Real.sin ((y j).ofLp 0)) * w i j) _ x
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hhmul : HasFDerivAt (fun y : AgentState (fun _ : Fin s ↦ 1) ↦
        w i j * (Real.sin ((y i).ofLp 0) * Real.sin ((y j).ofLp 0)))
        (w i j • (Real.sin ((x i).ofLp 0) • ((Real.cos ((x j).ofLp 0)) • coordProj j) +
          Real.sin ((x j).ofLp 0) • ((Real.cos ((x i).ofLp 0)) • coordProj i))) x :=
      ((hcoord_deriv i x).mul (hcoord_deriv j x)).const_mul (w i j)
    simpa [mul_comm] using hhmul
  have hUQ : UniqueDiffOn ℝ Ω := uniqueDiffOn_agentCube hR
  have hV_fderiv : ∀ x ∈ Ω, ‖fderivWithin ℝ V Ω x‖ ≤ (2 * Real.sqrt (s : ℝ)) * Wsum := by
    intro x hx
    rw [(hV_deriv x).differentiableAt.fderivWithin (hUQ x hx), (hV_deriv x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hsum_v :
        ‖(∑ i : Fin s, ∑ j : Fin s, w i j •
          (Real.sin ((x i).ofLp 0) • ((Real.cos ((x j).ofLp 0)) • coordProj j) +
            Real.sin ((x j).ofLp 0) • ((Real.cos ((x i).ofLp 0)) • coordProj i))) v‖ ≤
          2 * Wsum * ‖v‖ := by
      have happly :
          (∑ i : Fin s, ∑ j : Fin s, w i j •
            (Real.sin ((x i).ofLp 0) • ((Real.cos ((x j).ofLp 0)) • coordProj j) +
              Real.sin ((x j).ofLp 0) • ((Real.cos ((x i).ofLp 0)) • coordProj i))) v =
          ∑ i : Fin s, ∑ j : Fin s, w i j *
            (Real.sin ((x i).ofLp 0) * (Real.cos ((x j).ofLp 0) * (v j).ofLp 0) +
              Real.sin ((x j).ofLp 0) * (Real.cos ((x i).ofLp 0) * (v i).ofLp 0)) := by
        simp [sum_apply, smul_apply, add_apply, smul_eq_mul, coordProj, mul_add]
      rw [happly]
      calc
        ‖∑ i : Fin s, ∑ j : Fin s, w i j *
            (Real.sin ((x i).ofLp 0) * (Real.cos ((x j).ofLp 0) * (v j).ofLp 0) +
              Real.sin ((x j).ofLp 0) * (Real.cos ((x i).ofLp 0) * (v i).ofLp 0))‖
          ≤ ∑ i : Fin s, ∑ j : Fin s, |w i j| *
              (|(v j).ofLp 0| + |(v i).ofLp 0|) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
              rw [Real.norm_eq_abs, abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul, abs_mul]
                have hb1 : |Real.sin ((x i).ofLp 0)| * |Real.cos ((x j).ofLp 0)| ≤ 1 := by
                  nlinarith [Real.abs_sin_le_one ((x i).ofLp 0),
                    Real.abs_cos_le_one ((x j).ofLp 0),
                    abs_nonneg (Real.sin ((x i).ofLp 0)),
                    abs_nonneg (Real.cos ((x j).ofLp 0))]
                calc
                  |Real.sin ((x i).ofLp 0)| * (|Real.cos ((x j).ofLp 0)| * |(v j).ofLp 0|)
                    = (|Real.sin ((x i).ofLp 0)| * |Real.cos ((x j).ofLp 0)|) * |(v j).ofLp 0| :=
                        by ring
                  _ ≤ 1 * |(v j).ofLp 0| := mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
                  _ = |(v j).ofLp 0| := one_mul _
              · rw [abs_mul, abs_mul]
                have hb2 : |Real.sin ((x j).ofLp 0)| * |Real.cos ((x i).ofLp 0)| ≤ 1 := by
                  nlinarith [Real.abs_sin_le_one ((x j).ofLp 0),
                    Real.abs_cos_le_one ((x i).ofLp 0),
                    abs_nonneg (Real.sin ((x j).ofLp 0)),
                    abs_nonneg (Real.cos ((x i).ofLp 0))]
                calc
                  |Real.sin ((x j).ofLp 0)| * (|Real.cos ((x i).ofLp 0)| * |(v i).ofLp 0|)
                    = (|Real.sin ((x j).ofLp 0)| * |Real.cos ((x i).ofLp 0)|) * |(v i).ofLp 0| :=
                        by ring
                  _ ≤ 1 * |(v i).ofLp 0| := mul_le_mul_of_nonneg_right hb2 (abs_nonneg _)
                  _ = |(v i).ofLp 0| := one_mul _
        _ ≤ ∑ i : Fin s, ∑ j : Fin s, |w i j| * (2 * ‖v‖) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hvi : |(v i).ofLp 0| ≤ ‖v‖ := by
                have hni : |(v i).ofLp 0| = ‖v i‖ := by
                  rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg (v i)),
                    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
                exact hni ▸ norm_block_le v i
              have hvj : |(v j).ofLp 0| ≤ ‖v‖ := by
                have hnj : |(v j).ofLp 0| = ‖v j‖ := by
                  rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg (v j)),
                    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
                exact hnj ▸ norm_block_le v j
              linarith
        _ = 2 * Wsum * ‖v‖ := by
              simp only [← Finset.sum_mul, Wsum]
              ring
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, Wsum, mul_zero, zero_mul] at hsum_v ⊢
      exact hsum_v
    · have h1_sq : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hs)
      calc
        _ ≤ 2 * Wsum * ‖v‖ := hsum_v
        _ ≤ 2 * (Real.sqrt (s : ℝ) * Wsum) * ‖v‖ := by
              have hmul := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hWsum_nonneg h1_sq)
                zero_le_two
              exact mul_le_mul_of_nonneg_right hmul (norm_nonneg v)
        _ = 2 * Real.sqrt (s : ℝ) * Wsum * ‖v‖ := by ring
  refine (c1NormOn_le hWsum_nonneg (by positivity) hV_val hV_fderiv).trans_eq ?_
  ring

/-- `sinExpValue 2 ρ` (`ρ > 0`) is NOT `1`-separable on `agentCube (fun _ ↦ 1) 1`
(`NN_ocp.tex` line 173). -/
theorem not_isDSeparableAgent_one_sinExpValue {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsDSeparableAgent 1 (agentCube (fun _ : Fin 2 ↦ 1) 1) (sinExpValue 2 ρ) := by
  intro h
  rw [isDSeparableAgent_iff_flat] at h
  obtain ⟨k, d_j, hdj, κ, F_j, hsum⟩ := h
  let mkPt : ℝ → ℝ → EuclideanSpace ℝ (Fin (∑ _ : Fin 2, (1 : ℕ))) := fun u v ↦
    WithLp.toLp 2 (fun k ↦ if k.val = 0 then u else v)
  have hmem_cube : ∀ u v : ℝ, u ∈ Set.Icc (-1 : ℝ) 1 → v ∈ Set.Icc (-1 : ℝ) 1 →
      mkPt u v ∈ agentStateFlatEquiv '' agentCube (fun _ : Fin 2 ↦ 1) 1 := by
    intro u v hu hv
    refine ⟨agentStateFlatEquiv.symm (mkPt u v), fun j r ↦ ?_,
      agentStateFlatEquiv.apply_symm_apply _⟩
    have hr0 : r = 0 := Fin.eq_zero r
    subst hr0
    rw [agentStateFlatEquiv_symm_apply]
    dsimp [mkPt]
    split_ifs <;> assumption
  have hrect : ((sinExpValue 2 ρ ∘ agentStateFlatEquiv.symm) (mkPt 1 1) -
        (sinExpValue 2 ρ ∘ agentStateFlatEquiv.symm) (mkPt 1 0)) -
      ((sinExpValue 2 ρ ∘ agentStateFlatEquiv.symm) (mkPt 0 1) -
        (sinExpValue 2 ρ ∘ agentStateFlatEquiv.symm) (mkPt 0 0)) = 0 := by
    rw [hsum _ (hmem_cube 1 1 (by norm_num) (by norm_num)),
      hsum _ (hmem_cube 1 0 (by norm_num) (by norm_num)),
      hsum _ (hmem_cube 0 1 (by norm_num) (by norm_num)),
      hsum _ (hmem_cube 0 0 (by norm_num) (by norm_num)),
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hdj1 : d_j j = 0 ∨ d_j j = 1 := by have := hdj j; omega
    rcases hdj1 with h0 | h1
    · have hconst : ∀ x y : EuclideanSpace ℝ (Fin (∑ _ : Fin 2, (1 : ℕ))),
          (WithLp.toLp 2 (fun i : Fin (d_j j) ↦ x.ofLp (κ j i))) =
            (WithLp.toLp 2 (fun i : Fin (d_j j) ↦ y.ofLp (κ j i))) := fun x y ↦ by
        ext i; exact Fin.elim0 (h0 ▸ i)
      rw [hconst (mkPt 1 1) (mkPt 1 0), hconst (mkPt 0 1) (mkPt 0 0), sub_self, sub_self, sub_self]
    · let i₀ : Fin (d_j j) := ⟨0, by omega⟩
      have hi_eq : ∀ i : Fin (d_j j), i = i₀ := fun i ↦ Fin.ext (by omega)
      have hκ : (κ j i₀).val = 0 ∨ (κ j i₀).val = 1 := by
        have hlt : (κ j i₀).val < 2 := (κ j i₀).isLt
        omega
      rcases hκ with hc0 | hc1
      · have hrow1 : (WithLp.toLp 2 (fun i ↦ (mkPt 1 1).ofLp (κ j i))) =
            (WithLp.toLp 2 (fun i ↦ (mkPt 1 0).ofLp (κ j i))) := by
          ext i; dsimp only [mkPt]; rw [hi_eq i, hc0]; rfl
        have hrow0 : (WithLp.toLp 2 (fun i ↦ (mkPt 0 1).ofLp (κ j i))) =
            (WithLp.toLp 2 (fun i ↦ (mkPt 0 0).ofLp (κ j i))) := by
          ext i; dsimp only [mkPt]; rw [hi_eq i, hc0]; rfl
        rw [hrow1, hrow0, sub_self, sub_self, sub_self]
      · have hcol1 : (WithLp.toLp 2 (fun i ↦ (mkPt 1 1).ofLp (κ j i))) =
            (WithLp.toLp 2 (fun i ↦ (mkPt 0 1).ofLp (κ j i))) := by
          ext i; dsimp only [mkPt]; rw [hi_eq i, hc1]; rfl
        have hcol0 : (WithLp.toLp 2 (fun i ↦ (mkPt 1 0).ofLp (κ j i))) =
            (WithLp.toLp 2 (fun i ↦ (mkPt 0 0).ofLp (κ j i))) := by
          ext i; dsimp only [mkPt]; rw [hi_eq i, hc1]; rfl
        rw [hcol1, hcol0]
        ring
  have heval : ∀ u v : ℝ,
      (sinExpValue 2 ρ ∘ agentStateFlatEquiv.symm) (mkPt u v) =
        Real.sin u ^ 2 + 2 * ρ * (Real.sin u * Real.sin v) + Real.sin v ^ 2 := by
    intro u v
    simp only [Function.comp_apply, sinExpValue_def, Fin.sum_univ_two,
      agentStateFlatEquiv_symm_apply]
    have h0 : (finSigmaFinEquiv (n := fun _ : Fin 2 ↦ 1) ⟨(0 : Fin 2), (0 : Fin 1)⟩).val = 0 := by
      decide
    have h1' : (finSigmaFinEquiv (n := fun _ : Fin 2 ↦ 1) ⟨(1 : Fin 2), (0 : Fin 1)⟩).val = 1 := by
      decide
    dsimp only [mkPt]
    simp only [h0, h1', ↓reduceIte, one_ne_zero]
    have hd00 : Int.natAbs (((0 : Fin 2) : ℤ) - ((0 : Fin 2) : ℤ)) = 0 := rfl
    have hd01 : Int.natAbs (((0 : Fin 2) : ℤ) - ((1 : Fin 2) : ℤ)) = 1 := rfl
    have hd10 : Int.natAbs (((1 : Fin 2) : ℤ) - ((0 : Fin 2) : ℤ)) = 1 := rfl
    have hd11 : Int.natAbs (((1 : Fin 2) : ℤ) - ((1 : Fin 2) : ℤ)) = 0 := rfl
    rw [hd00, hd01, hd10, hd11]
    simp only [pow_zero, pow_one, mul_one]
    ring
  rw [heval 1 1, heval 1 0, heval 0 1, heval 0 0] at hrect
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  simp only [Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, zero_add] at hrect
  have hpos : 0 < 2 * ρ * (Real.sin 1 * Real.sin 1) := by positivity
  linarith

/-- Global decaying sensitivity for `sinExpValue s ρ` on `pathDigraph s` whenever `ρ ∈ (0, 1)`,
with explicit comparison rate `τ ↦ 2 * ρ ^ τ`. -/
theorem hasDecayingSensitivity_sinExpValue (s : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    HasDecayingSensitivity (pathDigraph s) Set.univ (fun τ ↦ 2 * ρ ^ τ) (sinExpValue s ρ) := by
  let w : Fin s → Fin s → ℝ := fun i j ↦ ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))
  have heq : sinExpValue s ρ = fun x ↦
      ∑ i : Fin s, ∑ j : Fin s,
        Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) * w i j :=
    funext (sinExpValue_def s ρ)
  rw [heq]
  refine sinWeightedSum_hasDecayingSensitivity w
    (fun i j ↦ by dsimp [w]; rw [abs_sub_comm_natAbs i j])
    (isClassL_exp_decay zero_lt_two hρ) fun i j _ ↦ ?_
  dsimp only [w]
  rw [edist_pathDigraph, evalClassLENat_coe, abs_of_nonneg (pow_nonneg hρ.1.le _),
    ← Real.rpow_natCast]
where
  abs_sub_comm_natAbs (i j : Fin s) :
      Int.natAbs ((i : ℤ) - (j : ℤ)) = Int.natAbs ((j : ℤ) - (i : ℤ)) := by
    rw [← Int.natAbs_neg ((i : ℤ) - (j : ℤ)), neg_sub]

/-- Negative witness at `ρ = 1` (`NN_ocp.tex` line 173): `sinExpValue` does NOT admit a uniform
`(s, n)`-independent decaying sensitivity function `γ ∈ ℒ` across all dimensions `s` when `ρ = 1`.
-/
theorem not_exists_uniform_hasDecayingSensitivity_sinExpValue_one :
    ¬ ∃ γ : ℝ → ℝ, IsClassL γ ∧
      ∀ s : ℕ, HasDecayingSensitivity (pathDigraph s) (agentCube (fun _ : Fin s ↦ 1) 1) γ
        (sinExpValue s 1) := by
  rintro ⟨γ, hγ, hall⟩
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp
    (hγ.tendsto_atTop.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let m : ℕ := max 2 (Nat.ceil s0 + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_real : s0 ≤ ((m - 1 : ℕ) : ℝ) := by
    have : Nat.ceil s0 + 1 ≤ m := le_max_right _ _
    have hceil : s0 ≤ (Nat.ceil s0 : ℝ) := Nat.le_ceil s0
    have hnat : Nat.ceil s0 ≤ m - 1 := by omega
    exact hceil.trans (by exact_mod_cast hnat)
  have hγ_lt : γ ((m - 1 : ℕ) : ℝ) < 1 / 2 := hs0 ((m - 1 : ℕ) : ℝ) hm_real
  let i0 : Fin m := ⟨0, by omega⟩
  let j0 : Fin m := ⟨m - 1, by omega⟩
  have hij : i0 ≠ j0 := by
    intro h
    have := congrArg Fin.val h
    dsimp [i0, j0] at this
    omega
  let x : AgentState (fun _ : Fin m ↦ 1) :=
    WithLp.toLp 2 (fun k ↦ WithLp.toLp 2 (fun _ ↦ if k = i0 ∨ k = j0 then (1 : ℝ) else 0))
  have hx : x ∈ agentCube (fun _ : Fin m ↦ 1) 1 := fun k r ↦ by
    dsimp [x]
    split_ifs <;> norm_num
  have hz : updateBlock x i0 0 ∈ agentCube (fun _ : Fin m ↦ 1) 1 :=
    by simpa using isBlockZeroClosed_agentCube (n := fun _ : Fin m ↦ 1) 1 i0 x hx
  have hle := (hall m).abs_influenceMap_sub_le hij hx hz
  have hed : (pathDigraph m).edist i0 j0 = ((m - 1 : ℕ) : ℕ∞) := by
    rw [edist_pathDigraph]
    dsimp [i0, j0]
    congr 1
    omega
  rw [hed, evalClassLENat_coe] at hle
  have hnorm_xj : ‖x j0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [x]
  have hnorm_xi : ‖x i0 - (0 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    rw [sub_zero, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one]
    simp [x]
  have hdiff_val :
      influenceMap (sinExpValue m 1) j0 x - influenceMap (sinExpValue m 1) j0 (updateBlock x i0 0) =
        2 * Real.sin 1 * Real.sin 1 := by
    let x' := updateBlock x i0 0
    have hsin_x : ∀ k : Fin m, Real.sin ((x k).ofLp 0) =
        if k = i0 ∨ k = j0 then Real.sin 1 else 0 := fun k ↦ by
      dsimp [x]
      split_ifs <;> simp
    have hsin_x' : ∀ k : Fin m, Real.sin ((x' k).ofLp 0) =
        if k = j0 then Real.sin 1 else 0 := fun k ↦ by
      rcases eq_or_ne k i0 with rfl | hki
      · simp [x', hij]
      · rw [updateBlock_ne _ _ hki, hsin_x k]
        simp [hki]
    have hg1 : influenceMap (sinExpValue m 1) j0 x =
        Real.sin 1 ^ 2 + 2 * Real.sin 1 ^ 2 := by
      rw [influenceMap_def, sinExpValue_def, sinExpValue_def]
      simp only [one_pow, mul_one]
      have hs1 : ∑ a : Fin m, Real.sin ((x a).ofLp 0) = 2 * Real.sin 1 := by
        rw [Fintype.sum_eq_add i0 j0 hij]
        · simp [hsin_x]
          ring
        · rintro k ⟨hki, hkj⟩
          simp [hsin_x, hki, hkj]
      have hs2 : ∑ a : Fin m, Real.sin ((blockZero j0 x a).ofLp 0) = Real.sin 1 := by
        rw [Fintype.sum_eq_single i0]
        · rw [blockZero_ne _ hij, hsin_x]
          simp
        · intro k hki
          rcases eq_or_ne k j0 with rfl | hkj
          · simp
          · rw [blockZero_ne _ hkj, hsin_x]
            simp [hki, hkj]
      have hsq : ∀ v : AgentState (fun _ : Fin m ↦ 1),
          (∑ a : Fin m, ∑ b : Fin m, Real.sin ((v a).ofLp 0) * Real.sin ((v b).ofLp 0)) =
            (∑ a : Fin m, Real.sin ((v a).ofLp 0)) ^ 2 := fun v ↦ by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hsq x, hsq (blockZero j0 x), hs1, hs2]
      ring
    have hg2 : influenceMap (sinExpValue m 1) j0 x' = Real.sin 1 ^ 2 := by
      rw [influenceMap_def, sinExpValue_def, sinExpValue_def]
      simp only [one_pow, mul_one]
      have hs1 : ∑ a : Fin m, Real.sin ((x' a).ofLp 0) = Real.sin 1 := by
        rw [Fintype.sum_eq_single j0]
        · simp [hsin_x']
        · intro k hkj; simp [hsin_x', hkj]
      have hs2 : ∑ a : Fin m, Real.sin ((blockZero j0 x' a).ofLp 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rcases eq_or_ne k j0 with rfl | hkj
        · simp
        · rw [blockZero_ne _ hkj, hsin_x']
          simp [hkj]
      have hsq : ∀ v : AgentState (fun _ : Fin m ↦ 1),
          (∑ a : Fin m, ∑ b : Fin m, Real.sin ((v a).ofLp 0) * Real.sin ((v b).ofLp 0)) =
            (∑ a : Fin m, Real.sin ((v a).ofLp 0)) ^ 2 := fun v ↦ by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hsq x', hsq (blockZero j0 x'), hs1, hs2]
      ring
    rw [hg1, hg2]
    ring
  rw [hnorm_xj, hnorm_xi, mul_one, mul_one, hdiff_val] at hle
  have hsin_lb : 3 / 4 < Real.sin 1 := by
    have hgt : (1 : ℝ) - 1 ^ 3 / 6 < Real.sin 1 := Real.sin_gt_sub_cube zero_lt_one
    linarith
  have hpos_lhs : (1 : ℝ) < 2 * Real.sin 1 * Real.sin 1 := by nlinarith
  have hnonneg_lhs : |2 * Real.sin 1 * Real.sin 1| = 2 * Real.sin 1 * Real.sin 1 :=
    abs_of_pos (by linarith)
  rw [hnonneg_lhs] at hle
  linarith

/-- **End-to-end exponential trigonometric benchmark (`NN_ocp.tex` line 171 +
`\label{thm:separableNN}`)**: for every dimension `s : ℕ`, radius `R > 0`, `ρ ∈ (0, 1)`, and
accuracy `ε > 0`, there exists a logistic-sigmoid S-NN on `pathDigraph s` achieving uniform error
`≤ ε * (1 + ‖x‖ ^ 2)` on `agentCube (fun _ ↦ 1) R` with neighborhood dimension `d ≤ l + 1`
(independent of `s`) and polynomial neuron and active parameter bounds. -/
theorem exists_snn_logisticSigmoid_sinExpValue {s : ℕ} {R ρ ε : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    ∃ (l d M K : ℕ) (W : SeparableNetParams (pathDigraph s) (fun _ : Fin s ↦ 1) l M),
      0 < d ∧ d ≤ l + 1 ∧ 0 < K ∧ M = s ^ d * K ^ d ∧
      (∀ x ∈ agentCube (fun _ : Fin s ↦ 1) R,
        |W.eval logisticSigmoid x - sinExpValue s ρ x| ≤ ε * (1 + ‖x‖ ^ 2)) ∧
      SeparableNetParams.neuronCount (fun _ : Fin s ↦ 1) M ≤
        s ^ (d + 1) * K ^ d + s + 1 ∧
      SeparableNetParams.trainableParamCount (pathDigraph s) (fun _ : Fin s ↦ 1) l M ≤
        s ^ (d + 1) * K ^ d * (d + s + 1) + 1 := by
  let δ : ℝ := (ρ + 1) / 2
  have hδ : δ ∈ Set.Ioo (ρ * 1) 1 := ⟨by dsimp [δ]; linarith [hρ.2], by dsimp [δ]; linarith [hρ.2]⟩
  let C_V : ℝ := max 1 ((1 + 2 * Real.sqrt (s : ℝ)) *
    ∑ i : Fin s, ∑ j : Fin s, |ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))|)
  have hCV : 0 < C_V := zero_lt_one.trans_le (le_max_left 1 _)
  have hV_c1 : ContDiffOn ℝ 1 (sinExpValue s ρ) (agentCube (fun _ : Fin s ↦ 1) R) := by
    have heq : sinExpValue s ρ = fun x ↦
        ∑ i : Fin s, ∑ j : Fin s,
          Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) * ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) :=
      funext (sinExpValue_def s ρ)
    rw [heq]
    exact (sinWeightedSum_contDiff s _).of_le (by simp) |>.contDiffOn
  have hV_norm : c1NormOn (agentCube (fun _ : Fin s ↦ 1) R) (sinExpValue s ρ) ≤ C_V := by
    have heq : sinExpValue s ρ = fun x ↦
        ∑ i : Fin s, ∑ j : Fin s,
          Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) * ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) :=
      funext (sinExpValue_def s ρ)
    rw [heq]
    exact (c1NormOn_sinWeightedSum_le s _ R hR).trans (le_max_right 1 _)
  have hV_decay : HasDecayingSensitivity (pathDigraph s) (agentCube (fun _ : Fin s ↦ 1) R)
      (fun τ ↦ 2 * ρ ^ τ) (sinExpValue s ρ) :=
    (hasDecayingSensitivity_sinExpValue s hρ).mono_set (Set.subset_univ _)
  obtain ⟨l, d, M, K, W, hd_pos, hd_eq, hK_pos, hM_eq, happrox, hcnt1, hcnt2⟩ :=
    exists_separableNetParams_expDecay hR zero_lt_two hρ zero_lt_two le_rfl hδ
      (isGraphGrowthBound_pathDigraph s) (fun _ ↦ by norm_num) hV_decay hV_c1 hCV hV_norm
      contDiff_logisticSigmoid logisticSigmoid_not_polynomial hε
  have hd_le : d ≤ l + 1 := by
    rw [hd_eq]
    exact max_le (Nat.le_add_left 1 l) (maxNeighborhoodDim_pathDigraph_le s l)
  have hs_sum : (∑ _ : Fin s, (1 : ℕ)) = s := by simp
  rw [hs_sum] at hcnt1
  exact ⟨l, d, M, K, W, hd_pos, hd_le, hK_pos, hM_eq, happrox, hcnt1, hcnt2⟩

/-- Global polynomial decaying sensitivity for `sinPolyValue s α` on `pathDigraph s` whenever
`α > 0`, with explicit comparison rate `τ ↦ 2 * (τ + 1) ^ (-α)`. -/
theorem hasDecayingSensitivity_sinPolyValue (s : ℕ) {α : ℝ} (hα : 0 < α) :
    HasDecayingSensitivity (pathDigraph s) Set.univ (fun τ ↦ 2 * (τ + 1) ^ (-α))
      (sinPolyValue s α) := by
  let w : Fin s → Fin s → ℝ := fun i j ↦ ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) + 1) ^ (-α)
  have heq : sinPolyValue s α = fun x ↦
      ∑ i : Fin s, ∑ j : Fin s,
        Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) * w i j :=
    funext (sinPolyValue_def s α)
  rw [heq]
  refine sinWeightedSum_hasDecayingSensitivity w
    (fun i j ↦ by dsimp [w]; rw [← Int.natAbs_neg ((i : ℤ) - (j : ℤ)), neg_sub])
    (isClassL_poly_decay zero_lt_two hα) fun i j _ ↦ ?_
  dsimp only [w]
  rw [edist_pathDigraph, evalClassLENat_coe,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]

/-- **End-to-end polynomial trigonometric benchmark (`NN_ocp.tex` line 176 + polynomial S-NN
theorem)**: for every `s : ℕ`, `R > 0`, `α > 1`, and `ε > 0`, there exists a logistic-sigmoid
S-NN on `pathDigraph s` achieving uniform error `≤ ε * (1 + ‖x‖ ^ 2)` on
`agentCube (fun _ ↦ 1) R` with neighborhood dimension `d ≤ l + 1` (independent of `s`) and
polynomial neuron and active parameter bounds. -/
theorem exists_snn_logisticSigmoid_sinPolyValue {s : ℕ} {R α ε : ℝ} (hR : 0 < R) (hα : 1 < α)
    (hε : 0 < ε) :
    ∃ (l d M K : ℕ) (W : SeparableNetParams (pathDigraph s) (fun _ : Fin s ↦ 1) l M),
      0 < d ∧ d ≤ l + 1 ∧ 0 < K ∧ M = s ^ d * K ^ d ∧
      (∀ x ∈ agentCube (fun _ : Fin s ↦ 1) R,
        |W.eval logisticSigmoid x - sinPolyValue s α x| ≤ ε * (1 + ‖x‖ ^ 2)) ∧
      SeparableNetParams.neuronCount (fun _ : Fin s ↦ 1) M ≤
        s ^ (d + 1) * K ^ d + s + 1 ∧
      SeparableNetParams.trainableParamCount (pathDigraph s) (fun _ : Fin s ↦ 1) l M ≤
        s ^ (d + 1) * K ^ d * (d + s + 1) + 1 := by
  let C_V : ℝ := max 1 ((1 + 2 * Real.sqrt (s : ℝ)) *
    ∑ i : Fin s, ∑ j : Fin s, |((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) + 1) ^ (-α)|)
  have hCV : 0 < C_V := zero_lt_one.trans_le (le_max_left 1 _)
  have hV_c1 : ContDiffOn ℝ 1 (sinPolyValue s α) (agentCube (fun _ : Fin s ↦ 1) R) := by
    have heq : sinPolyValue s α = fun x ↦
        ∑ i : Fin s, ∑ j : Fin s,
          Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) *
            ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) + 1) ^ (-α) :=
      funext (sinPolyValue_def s α)
    rw [heq]
    exact (sinWeightedSum_contDiff s _).of_le (by simp) |>.contDiffOn
  have hV_norm : c1NormOn (agentCube (fun _ : Fin s ↦ 1) R) (sinPolyValue s α) ≤ C_V := by
    have heq : sinPolyValue s α = fun x ↦
        ∑ i : Fin s, ∑ j : Fin s,
          Real.sin ((x i).ofLp 0) * Real.sin ((x j).ofLp 0) *
            ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) + 1) ^ (-α) :=
      funext (sinPolyValue_def s α)
    rw [heq]
    exact (c1NormOn_sinWeightedSum_le s _ R hR).trans (le_max_right 1 _)
  have hV_decay : HasDecayingSensitivity (pathDigraph s) (agentCube (fun _ : Fin s ↦ 1) R)
      (fun τ ↦ 2 * (τ + 1) ^ (-α)) (sinPolyValue s α) :=
    (hasDecayingSensitivity_sinPolyValue s (zero_lt_one.trans hα)).mono_set (Set.subset_univ _)
  obtain ⟨l, d, M, K, W, -, hd_pos, hd_eq, hK_pos, hM_eq, happrox, hcnt1, hcnt2⟩ :=
    exists_separableNetParams_polyDecay hR zero_lt_two zero_lt_two (sub_pos.mpr hα)
      (isGraphGrowthBound_pathDigraph s) (fun _ _ ↦ by norm_num) hV_decay hV_c1 hCV hV_norm
      contDiff_logisticSigmoid logisticSigmoid_not_polynomial hε
  have hd_le : d ≤ l + 1 := by
    rw [hd_eq]
    exact max_le (Nat.le_add_left 1 l) (maxNeighborhoodDim_pathDigraph_le s l)
  have hs_sum : (∑ _ : Fin s, (1 : ℕ)) = s := by simp
  rw [hs_sum] at hcnt1
  exact ⟨l, d, M, K, W, hd_pos, hd_le, hK_pos, hM_eq, happrox, hcnt1, hcnt2⟩

end TrigonometricBenchmarks

end DecayingSensitivity

end Papers.arxiv_2502_08559
