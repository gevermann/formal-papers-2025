module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heorhii Zhylinskyi, "Random braids and
   random walks on finite groups", arXiv:2507.21999v1, https://arxiv.org/abs/2507.21999v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2507_21999.Defs
public import TauCeti.GroupTheory.Coxeter.Length
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Large Deviations for Block-Diagonal Random Braids

This module formalizes the Section 5 setup of H. M. Zhylinskyi, *Random braids and random walks
on finite groups* (`arXiv:2507.21999`), together with non-vacuity and standard-Lean-axioms
refutations of the claimed large-deviations rate function in Proposition 5.1:

* `EvenPerm`: the finite type of permutations in `Equiv.Perm (Fin n)` with even Coxeter length,
  of cardinality `n! / 2` for `n ≥ 2`.
* `shiftBraidBlock`, `shiftBraidBlock_comm`, `blockDiagBraid`, and `totalBraidLength`: block
  embeddings of `TauCeti.BraidGroup n` into `TauCeti.BraidGroup (N * n)` with pairwise commuting
  blocks, their block-diagonal product, and the total Artin word length `L_N`.
* `uniformEvenPermMeasure` and `probTotalBraidLength`: the canonical i.i.d. uniform probability
  measure on `Fin N → EvenPerm n` and the exact event probability `Pr(L_N = k)`.
* `maxHalfLength` and `claimedRateFn`: the upper bound `M = ⌊n(n - 1) / 4⌋` and the rate function
  `I(x)` claimed in Proposition 5.1.
* `large_deviations_standing_hypotheses_nonvacuous`: simultaneous non-vacuity of all standing
  hypotheses for every `n ≥ 3`.
* `prop_5_1_refuted_for_all_ge_three`, `claimedRateFn_three_zero_neg`,
  `prop_5_1_refuted_three_one`, and `probTotalBraidLength_three_one_ne_formula`: disproofs of
  Proposition 5.1 for every `n ≥ 3` at `x = 0`, positivity of `-I_3(0)` at `n = 3, x = 0`, and
  refutation of both the claimed limit and the exact multiplicity identity at `n = 3, x = 1`.
-/

namespace Papers.arxiv_2507_21999

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

/-! ## Even-length permutations in `S_n` -/

/-- The finite type of permutations of `Fin n` having even Coxeter length. -/
@[expose] def EvenPerm (n : ℕ) : Type :=
  {σ : Equiv.Perm (Fin n) // Even ((TauCeti.permCoxeterSystem n).length σ)}

instance instDecidableEqEvenPerm (n : ℕ) : DecidableEq (EvenPerm n) :=
  inferInstanceAs
    (DecidableEq {σ : Equiv.Perm (Fin n) // Even ((TauCeti.permCoxeterSystem n).length σ)})

noncomputable instance instFintypeEvenPerm (n : ℕ) : Fintype (EvenPerm n) :=
  @Fintype.ofFinite (EvenPerm n)
    (inferInstanceAs
      (Finite {σ : Equiv.Perm (Fin n) // Even ((TauCeti.permCoxeterSystem n).length σ)}))

instance instMeasurableSpaceEvenPerm (n : ℕ) : MeasurableSpace (EvenPerm n) := ⊤

instance instDiscreteMeasurableSpaceEvenPerm (n : ℕ) : DiscreteMeasurableSpace (EvenPerm n) :=
  ⟨fun _ => trivial⟩

instance instNonemptyEvenPerm (n : ℕ) : Nonempty (EvenPerm n) :=
  ⟨⟨1, by simp⟩⟩

/-- For every `n`, the identity permutation has even Coxeter length, so `EvenPerm n` is nonempty. -/
theorem evenPerm_nonempty (n : ℕ) : Nonempty (EvenPerm n) :=
  instNonemptyEvenPerm n

/-- For `n ≥ 2`, twice the number of even-length permutations of `Fin n` equals `n!`. -/
theorem evenPerm_card_mul_two {n : ℕ} (hn : 2 ≤ n) :
    2 * Fintype.card (EvenPerm n) = n.factorial := by
  classical
  let cs := TauCeti.permCoxeterSystem n
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have hEqNat :
      Nat.card {σ : Equiv.Perm (Fin n) // Even (cs.length σ)} =
        Nat.card {σ : Equiv.Perm (Fin n) // Odd (cs.length σ)} :=
    cs.natCard_length_even_eq_natCard_length_odd
  have hEq :
      Fintype.card (EvenPerm n) =
        Fintype.card {σ : Equiv.Perm (Fin n) // Odd (cs.length σ)} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hEqNat
  have hcompl :
      Fintype.card {σ : Equiv.Perm (Fin n) // ¬ Even (cs.length σ)} =
        Fintype.card (Equiv.Perm (Fin n)) -
          Fintype.card {σ : Equiv.Perm (Fin n) // Even (cs.length σ)} :=
    Fintype.card_subtype_compl fun σ : Equiv.Perm (Fin n) => Even (cs.length σ)
  have hle :
      Fintype.card {σ : Equiv.Perm (Fin n) // Even (cs.length σ)} ≤
        Fintype.card (Equiv.Perm (Fin n)) :=
    Fintype.card_subtype_le _
  have heven_eq :
      Fintype.card (EvenPerm n) =
        Fintype.card {σ : Equiv.Perm (Fin n) // Even (cs.length σ)} :=
    Fintype.card_congr (Equiv.refl _)
  have hodd :
      Fintype.card {σ : Equiv.Perm (Fin n) // Odd (cs.length σ)} =
        Fintype.card {σ : Equiv.Perm (Fin n) // ¬ Even (cs.length σ)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun σ => Nat.not_even_iff_odd.symm)
  have hperm : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  omega

/-- For `n ≥ 2`, the number of even-length permutations of `Fin n` is `n! / 2`. -/
theorem evenPerm_card {n : ℕ} (hn : 2 ≤ n) : Fintype.card (EvenPerm n) = n.factorial / 2 := by
  have h := evenPerm_card_mul_two hn
  omega

private lemma evenPerm_card_cast {n : ℕ} (hn : 2 ≤ n) :
    (Fintype.card (EvenPerm n) : ℝ) = (n.factorial : ℝ) / 2 := by
  have h : (2 : ℝ) * (Fintype.card (EvenPerm n) : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast evenPerm_card_mul_two hn
  linarith

/-! ## Block-diagonal braid embeddings and total braid length -/

/-- Bounds proof for the shifted Artin generator index `i * n + j` in `Fin (N * n - 1)`. -/
theorem shiftBraidIndex_lt {n N : ℕ} (i : Fin N) (j : Fin (n - 1)) :
    i.1 * n + j.1 < N * n - 1 := by
  have hi : i.1 + 1 ≤ N := i.2
  have hj : j.1 + 2 ≤ n := by omega
  have hmul : (i.1 + 1) * n ≤ N * n := Nat.mul_le_mul_right n hi
  have hstep : i.1 * n + j.1 + 2 ≤ (i.1 + 1) * n := by
    rw [Nat.add_mul, one_mul]
    omega
  omega

/-- The block embedding `TauCeti.BraidGroup n →* TauCeti.BraidGroup (N * n)` shifting the
generators of the `i`-th block to strand positions `[i * n, (i + 1) * n)`. -/
def shiftBraidBlock (n N : ℕ) (i : Fin N) :
    TauCeti.BraidGroup n →* TauCeti.BraidGroup (N * n) :=
  TauCeti.BraidGroup.lift
    (fun j : Fin (n - 1) =>
      TauCeti.BraidGroup.sigma ⟨i.1 * n + j.1, shiftBraidIndex_lt i j⟩)
    (fun {j₁ j₂} h => by
      apply TauCeti.BraidGroup.sigma_mul_sigma_comm
      rcases h with h | h
      · left; simp only; omega
      · right; simp only; omega)
    (fun {j₁ j₂} h => by
      apply TauCeti.BraidGroup.sigma_braid
      rcases h with h | h
      · left; simp only; omega
      · right; simp only; omega)

/-- Action of `shiftBraidBlock` on a standard Artin generator `σ_j`. -/
@[simp]
theorem shiftBraidBlock_sigma (n N : ℕ) (i : Fin N) (j : Fin (n - 1)) :
    shiftBraidBlock n N i (TauCeti.BraidGroup.sigma j) =
      TauCeti.BraidGroup.sigma ⟨i.1 * n + j.1, shiftBraidIndex_lt i j⟩ :=
  TauCeti.BraidGroup.lift_sigma _ _ _ j

/-- Distinct blocks in the block-diagonal braid embedding commute pairwise. -/
theorem shiftBraidBlock_comm (n N : ℕ) {i₁ i₂ : Fin N} (hi : i₁ ≠ i₂)
    (b₁ b₂ : TauCeti.BraidGroup n) :
    Commute (shiftBraidBlock n N i₁ b₁) (shiftBraidBlock n N i₂ b₂) := by
  refine TauCeti.BraidGroup.sigma_induction_on
    (p := fun x => Commute (shiftBraidBlock n N i₁ x) (shiftBraidBlock n N i₂ b₂))
    b₁ ?_ ?_ ?_ ?_
  · intro j₁
    refine TauCeti.BraidGroup.sigma_induction_on
      (p := fun y =>
        Commute (shiftBraidBlock n N i₁ (TauCeti.BraidGroup.sigma j₁))
          (shiftBraidBlock n N i₂ y))
      b₂ ?_ ?_ ?_ ?_
    · intro j₂
      rw [shiftBraidBlock_sigma, shiftBraidBlock_sigma]
      apply TauCeti.BraidGroup.sigma_mul_sigma_comm
      have hne : i₁.1 ≠ i₂.1 := fun h => hi (Fin.ext h)
      have hj₁ : j₁.1 + 2 ≤ n := by omega
      have hj₂ : j₂.1 + 2 ≤ n := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        have hmul : (i₁.1 + 1) * n ≤ i₂.1 * n := Nat.mul_le_mul_right n hlt
        rw [Nat.add_mul, one_mul] at hmul
        simp only
        omega
      · right
        have hmul : (i₂.1 + 1) * n ≤ i₁.1 * n := Nat.mul_le_mul_right n hgt
        rw [Nat.add_mul, one_mul] at hmul
        simp only
        omega
    · rw [map_one]
      exact Commute.one_right _
    · intro x y hx hy
      rw [map_mul]
      exact hx.mul_right hy
    · intro x hx
      rw [map_inv]
      exact hx.inv_right
  · rw [map_one]
    exact Commute.one_left _
  · intro x y hx hy
    rw [map_mul]
    exact hx.mul_left hy
  · intro x hx
    rw [map_inv]
    exact hx.inv_left

/-- The block-diagonal braid composition of `N` Matsumoto lifts of even-length permutations. -/
noncomputable def blockDiagBraid (n N : ℕ) (u : Fin N → EvenPerm n) :
    TauCeti.BraidGroup (N * n) :=
  ((List.finRange N).map fun i =>
    shiftBraidBlock n N i (braidLift (TauCeti.permCoxeterSystem n) (u i).1)).prod

/-- Definitional unfolding of `blockDiagBraid`. -/
theorem blockDiagBraid_def (n N : ℕ) (u : Fin N → EvenPerm n) :
    blockDiagBraid n N u =
      ((List.finRange N).map fun i =>
        shiftBraidBlock n N i (braidLift (TauCeti.permCoxeterSystem n) (u i).1)).prod := by
  rfl

/-- The total braid length `L_N = ∑_{i=1}^N ℓ_{Br}(u_ĩ)` of the block-diagonal composition. -/
noncomputable def totalBraidLength (n N : ℕ) (u : Fin N → EvenPerm n) : ℕ :=
  ∑ i : Fin N,
    artinWordLength (CoxeterMatrix.A (n - 1)) (braidLift (TauCeti.permCoxeterSystem n) (u i).1)

/-- Definitional unfolding of `totalBraidLength`. -/
theorem totalBraidLength_def (n N : ℕ) (u : Fin N → EvenPerm n) :
    totalBraidLength n N u =
      ∑ i : Fin N,
        artinWordLength (CoxeterMatrix.A (n - 1))
          (braidLift (TauCeti.permCoxeterSystem n) (u i).1) := by
  rfl

/-- By length preservation of the Matsumoto lift, `totalBraidLength` equals the sum of the
Coxeter lengths of the underlying permutations. -/
theorem totalBraidLength_eq_sum_coxeterLength (n N : ℕ) (u : Fin N → EvenPerm n) :
    totalBraidLength n N u = ∑ i : Fin N, (TauCeti.permCoxeterSystem n).length (u i).1 := by
  rw [totalBraidLength_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact artinWordLength_braidLift (TauCeti.permCoxeterSystem n) (u i).1

/-- `totalBraidLength n N u = 0` if and only if every coordinate permutation is the identity. -/
theorem totalBraidLength_eq_zero_iff (n N : ℕ) (u : Fin N → EvenPerm n) :
    totalBraidLength n N u = 0 ↔ ∀ i : Fin N, (u i).1 = 1 := by
  rw [totalBraidLength_eq_sum_coxeterLength, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, CoxeterSystem.length_eq_zero_iff]

/-! ## Canonical i.i.d. uniform probability measure and exact probabilities -/

/-- The canonical i.i.d. uniform probability measure on `Fin N → EvenPerm n`. -/
noncomputable def uniformEvenPermMeasure (n N : ℕ) : Measure (Fin N → EvenPerm n) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → EvenPerm n))

/-- Definitional unfolding of `uniformEvenPermMeasure`. -/
theorem uniformEvenPermMeasure_def (n N : ℕ) :
    uniformEvenPermMeasure n N =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → EvenPerm n)) := by
  rfl

/-- `uniformEvenPermMeasure n N` is a probability measure for all `n` and `N`. -/
instance isProbabilityMeasure_uniformEvenPermMeasure (n N : ℕ) :
    IsProbabilityMeasure (uniformEvenPermMeasure n N) := by
  rw [uniformEvenPermMeasure_def]
  infer_instance

/-- `uniformEvenPermMeasure n N` coincides with the `N`-fold i.i.d. product of the uniform
probability measure on `EvenPerm n`. -/
theorem uniformEvenPermMeasure_eq_pi (n N : ℕ) :
    uniformEvenPermMeasure n N =
      Measure.pi fun _ : Fin N =>
        ProbabilityTheory.uniformOn (Set.univ : Set (EvenPerm n)) := by
  have huniv :
      (Set.univ : Set (Fin N → EvenPerm n)) =
        Set.univ.pi (fun _ : Fin N => (Set.univ : Set (EvenPerm n))) := by
    ext u
    simp
  rw [uniformEvenPermMeasure_def, huniv]
  exact ProbabilityTheory.uniformOn_pi

/-- The probability `Pr(L_N = k)` under the i.i.d. uniform measure on `Fin N → EvenPerm n`. -/
noncomputable def probTotalBraidLength (n N k : ℕ) : ℝ :=
  (uniformEvenPermMeasure n N {u | totalBraidLength n N u = k}).toReal

/-- Definitional unfolding of `probTotalBraidLength`. -/
theorem probTotalBraidLength_def (n N k : ℕ) :
    probTotalBraidLength n N k =
      (uniformEvenPermMeasure n N {u | totalBraidLength n N u = k}).toReal := by
  rfl

/-- Counting formula for `probTotalBraidLength n N k`. -/
theorem probTotalBraidLength_eq_card_div (n N k : ℕ) :
    probTotalBraidLength n N k =
      ((Finset.univ.filter fun u : Fin N → EvenPerm n =>
        totalBraidLength n N u = k).card : ℝ) / ((Fintype.card (EvenPerm n) : ℝ) ^ N) := by
  classical
  let s : Finset (Fin N → EvenPerm n) :=
    Finset.univ.filter fun u : Fin N → EvenPerm n => totalBraidLength n N u = k
  have hs : {u : Fin N → EvenPerm n | totalBraidLength n N u = k} = (s : Set _) := by
    ext u
    simp [s]
  rw [probTotalBraidLength_def, uniformEvenPermMeasure_def, hs, ← Finset.coe_univ,
    ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter]
  have hcard_univ : (Finset.univ : Finset (Fin N → EvenPerm n)).card =
      (Fintype.card (EvenPerm n)) ^ N := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [hcard_univ, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow]

/-- Exact probability of the zero-length event `L_N = 0` for all `n ≥ 2`. -/
theorem probTotalBraidLength_zero {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    probTotalBraidLength n N 0 = (2 / (n.factorial : ℝ)) ^ N := by
  classical
  rw [probTotalBraidLength_eq_card_div]
  let u₀ : Fin N → EvenPerm n := fun _ => ⟨1, by simp⟩
  have hfilt :
      (Finset.univ.filter fun u : Fin N → EvenPerm n => totalBraidLength n N u = 0) = {u₀} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      totalBraidLength_eq_zero_iff]
    constructor
    · intro hu
      funext i
      exact Subtype.ext (hu i)
    · rintro rfl i
      rfl
  rw [hfilt, Finset.card_singleton, Nat.cast_one, evenPerm_card_cast hn]
  rw [one_div, ← inv_pow, inv_div]

/-- Exact normalized log-probability `(1 / N) log Pr(L_N = 0)` for `n ≥ 2` and `N > 0`. -/
theorem log_probTotalBraidLength_zero_div {n : ℕ} (hn : 2 ≤ n) {N : ℕ} (hN : 0 < N) :
    Real.log (probTotalBraidLength n N 0) / (N : ℝ) = -Real.log ((n.factorial : ℝ) / 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [probTotalBraidLength_zero hn N, Real.log_pow, mul_div_cancel_left₀ _ hN_ne]
  have hinv : (2 : ℝ) / (n.factorial : ℝ) = ((n.factorial : ℝ) / 2)⁻¹ := by
    rw [inv_div]
  rw [hinv, Real.log_inv]

/-- Exact asymptotic limit of `(1 / N) log Pr(L_N = 0)` as `N → ∞` for all `n ≥ 2`. -/
theorem tendsto_log_probTotalBraidLength_zero_div {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun N : ℕ => Real.log (probTotalBraidLength n N 0) / (N : ℝ)) atTop
      (𝓝 (-Real.log ((n.factorial : ℝ) / 2))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (log_probTotalBraidLength_zero_div hn hN).symm

/-! ## Maximum half-length, claimed rate function, and non-vacuity -/

/-- The maximum half-length `M = ⌊n(n - 1) / 4⌋` of even-length permutations in `S_n`. -/
def maxHalfLength (n : ℕ) : ℕ :=
  n * (n - 1) / 4

/-- Definitional unfolding of `maxHalfLength`. -/
theorem maxHalfLength_def (n : ℕ) : maxHalfLength n = n * (n - 1) / 4 := by
  rfl

/-- The claimed rate function `I(x)` on `[0, M]` from Proposition 5.1. -/
noncomputable def claimedRateFn (n : ℕ) (x : ℝ) : ℝ :=
  let M : ℕ := maxHalfLength n
  (1 - 1 / ((M : ℝ) + 1 - x)) ^ (M + 1) +
    ((M : ℝ) - x) * Real.log ((M : ℝ) - x) -
    ((M : ℝ) + 1 - x) * Real.log ((M : ℝ) + 1 - x) +
    Real.log ((n.factorial : ℝ) / 2)

/-- Definitional unfolding of `claimedRateFn`. -/
theorem claimedRateFn_def (n : ℕ) (x : ℝ) :
    claimedRateFn n x =
      (1 - 1 / ((maxHalfLength n : ℝ) + 1 - x)) ^ (maxHalfLength n + 1) +
        ((maxHalfLength n : ℝ) - x) * Real.log ((maxHalfLength n : ℝ) - x) -
        ((maxHalfLength n : ℝ) + 1 - x) * Real.log ((maxHalfLength n : ℝ) + 1 - x) +
        Real.log ((n.factorial : ℝ) / 2) := by
  rfl

/-- Non-vacuity witness showing all standing hypotheses of Section 5 hold jointly for `n ≥ 3`. -/
theorem large_deviations_standing_hypotheses_nonvacuous {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (EvenPerm n) ∧
    Fintype.card (EvenPerm n) = n.factorial / 2 ∧
    1 ≤ maxHalfLength n ∧
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) (maxHalfLength n : ℝ) ∧
    (maxHalfLength n : ℝ) ∈ Set.Icc (0 : ℝ) (maxHalfLength n : ℝ) ∧
    (∀ N : ℕ, IsProbabilityMeasure (uniformEvenPermMeasure n N)) ∧
    (∀ N : ℕ, ∃ k : ℤ, (N : ℝ) * (0 : ℝ) = k) := by
  have hM : 1 ≤ maxHalfLength n := by
    rw [maxHalfLength_def]
    have hmul : 6 ≤ n * (n - 1) := by
      have h1 : 2 ≤ n - 1 := by omega
      calc 6 = 3 * 2 := by norm_num
        _ ≤ n * (n - 1) := Nat.mul_le_mul hn h1
    omega
  refine ⟨evenPerm_nonempty n, evenPerm_card (by omega), hM, ?_, ?_,
    fun N => isProbabilityMeasure_uniformEvenPermMeasure n N,
    fun _ => ⟨0, by simp⟩⟩
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · exact ⟨Nat.cast_nonneg _, le_rfl⟩

/-! ## Disproofs of Proposition 5.1 -/

/-- For every `n ≥ 3`, the claimed rate function at `x = 0` is strictly smaller than the true
rate `log(n! / 2)`. -/
theorem claimedRateFn_zero_lt_log_half_factorial {n : ℕ} (hn : 3 ≤ n) :
    claimedRateFn n 0 < Real.log ((n.factorial : ℝ) / 2) := by
  rw [claimedRateFn_def]
  set M : ℕ := maxHalfLength n
  have hM_nat : 1 ≤ M := by
    have h1 : 2 ≤ n - 1 := by omega
    have hmul : 6 ≤ n * (n - 1) := by
      calc 6 = 3 * 2 := by norm_num
        _ ≤ n * (n - 1) := Nat.mul_le_mul hn h1
    change 1 ≤ n * (n - 1) / 4
    omega
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_nat
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
  have hpow_lt : (1 - 1 / ((M : ℝ) + 1)) ^ (M + 1) < 1 := by
    refine pow_lt_one₀ ?_ ?_ (Nat.succ_ne_zero M)
    · have : 1 / ((M : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hM1_pos]
        linarith
      linarith
    · have : (0 : ℝ) < 1 / ((M : ℝ) + 1) := div_pos zero_lt_one hM1_pos
      linarith
  have hlog_ge_two : Real.log 2 ≤ Real.log ((M : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_ratio :
      1 - ((M : ℝ) / ((M : ℝ) + 1)) ≤ Real.log (((M : ℝ) + 1) / (M : ℝ)) := by
    have hpos : (0 : ℝ) < ((M : ℝ) + 1) / (M : ℝ) := div_pos hM1_pos hM_pos
    have h := Real.one_sub_inv_le_log_of_pos hpos
    simpa only [inv_div] using h
  have hlog_diff :
      Real.log (((M : ℝ) + 1) / (M : ℝ)) = Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) :=
    Real.log_div (ne_of_gt hM1_pos) (ne_of_gt hM_pos)
  have hmul_log :
      (M : ℝ) / ((M : ℝ) + 1) ≤ (M : ℝ) * (Real.log ((M : ℝ) + 1) - Real.log (M : ℝ)) := by
    have h1 : (M : ℝ) * (1 - (M : ℝ) / ((M : ℝ) + 1)) = (M : ℝ) / ((M : ℝ) + 1) := by
      field_simp
      ring
    rw [← h1, ← hlog_diff]
    exact mul_le_mul_of_nonneg_left hlog_ratio (le_of_lt hM_pos)
  have hhalf : (1 : ℝ) / 2 ≤ (M : ℝ) / ((M : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) hM1_pos]
    linarith
  have hdiff_gt :
      (1 : ℝ) < ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1) - (M : ℝ) * Real.log (M : ℝ) := by
    have hsplit :
        ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1) - (M : ℝ) * Real.log (M : ℝ) =
          Real.log ((M : ℝ) + 1) + (M : ℝ) * (Real.log ((M : ℝ) + 1) - Real.log (M : ℝ)) := by
      ring
    linarith
  simp only [sub_zero]
  linarith

/-- Disproof of Proposition 5.1 at `x = 0` for every `n ≥ 3`: the normalized log-probability of
`L_N = 0` does not converge to `-claimedRateFn n 0`. -/
theorem prop_5_1_refuted_for_all_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ¬ Tendsto (fun N : ℕ => Real.log (probTotalBraidLength n N 0) / (N : ℝ)) atTop
      (𝓝 (-claimedRateFn n 0)) := by
  intro h
  have heq : -Real.log ((n.factorial : ℝ) / 2) = -claimedRateFn n 0 :=
    tendsto_nhds_unique (tendsto_log_probTotalBraidLength_zero_div (by omega)) h
  have hlt := claimedRateFn_zero_lt_log_half_factorial hn
  linarith

/-- At `n = 3, x = 0`, the claimed rate function `I_3(0)` is strictly negative (so `-I_3(0) > 0`,
which is impossible as a limit of `(1 / N) log Pr(L_N = 0) ≤ 0`). -/
theorem claimedRateFn_three_zero_neg : claimedRateFn 3 0 < 0 := by
  rw [claimedRateFn_def]
  have hM : maxHalfLength 3 = 1 := by rfl
  have hfac : (Nat.factorial 3 : ℝ) / 2 = 3 := by norm_num [Nat.factorial]
  rw [hM, hfac]
  have hexp : (-1 / 4 : ℝ) + 1 < Real.exp (-1 / 4) :=
    Real.add_one_lt_exp (by norm_num)
  have hexp_lt : Real.exp (1 / 4) < 4 / 3 := by
    have hpos : (0 : ℝ) < Real.exp (1 / 4) := Real.exp_pos _
    have hinv : (3 : ℝ) / 4 < (Real.exp (1 / 4))⁻¹ := by
      rw [← Real.exp_neg]
      have hneg : -(1 / 4 : ℝ) = -1 / 4 := by norm_num
      rw [hneg]
      linarith
    have hmul : (3 : ℝ) / 4 * Real.exp (1 / 4) < 1 := by
      have := mul_lt_mul_of_pos_right hinv hpos
      rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at this
    linarith
  have hlog_gt : (1 : ℝ) / 4 < Real.log (4 / 3) := by
    have h := Real.log_lt_log (Real.exp_pos (1 / 4)) hexp_lt
    rwa [Real.log_exp] at h
  have hlog_eq : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hval :
      (1 - 1 / (((1 : ℕ) : ℝ) + 1 - 0)) ^ (1 + 1) +
          (((1 : ℕ) : ℝ) - 0) * Real.log (((1 : ℕ) : ℝ) - 0) -
          (((1 : ℕ) : ℝ) + 1 - 0) * Real.log (((1 : ℕ) : ℝ) + 1 - 0) + Real.log 3 =
        1 / 4 - (2 * Real.log 2 - Real.log 3) := by
    norm_num [Real.log_one]
    ring
  linarith

private lemma perm3_even_length_le_two (σ : EvenPerm 3) :
    (TauCeti.permCoxeterSystem 3).length σ.1 ≤ 2 := by
  have h := σ.2
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion] at h ⊢
  rw [Nat.even_iff] at h
  revert h
  generalize σ.1 = τ
  decide +revert

/-- In `EvenPerm 3`, exactly two permutations have Coxeter length `2` (the two 3-cycles). -/
theorem card_evenPerm_three_length_two :
    (Finset.univ.filter fun σ : EvenPerm 3 =>
      (TauCeti.permCoxeterSystem 3).length σ.1 = 2).card = 2 := by
  have hdec :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) =>
        (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
          p.1 < p.2 ∧ σ p.2 < σ p.1).card = 2).card = 2 := by
    decide
  rw [← hdec]
  refine Finset.card_bij (fun σ _ => σ.1) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rwa [← TauCeti.permCoxeterSystem_length_eq_card_inversion]
  · intro σ₁ _ σ₂ _ h
    exact Subtype.ext h
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    rw [← TauCeti.permCoxeterSystem_length_eq_card_inversion] at hτ
    exact ⟨⟨τ, by rw [hτ]; exact even_two⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩, rfl⟩

/-- Exact probability `Pr(L_N = 2N) = (2 / 3)^N` at `n = 3, x = 1 = M`. -/
theorem probTotalBraidLength_three_max (N : ℕ) :
    probTotalBraidLength 3 N (2 * N) = (2 / 3 : ℝ) ^ N := by
  classical
  rw [probTotalBraidLength_eq_card_div]
  let S₂ : Finset (EvenPerm 3) :=
    Finset.univ.filter fun σ : EvenPerm 3 => (TauCeti.permCoxeterSystem 3).length σ.1 = 2
  have hfilt :
      (Finset.univ.filter fun u : Fin N → EvenPerm 3 => totalBraidLength 3 N u = 2 * N) =
        Fintype.piFinset (fun _ : Fin N => S₂) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      totalBraidLength_eq_sum_coxeterLength, S₂]
    have hsum2 : (∑ _i : Fin N, (2 : ℕ)) = 2 * N := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [← hsum2, Finset.sum_eq_sum_iff_of_le (fun i _ => perm3_even_length_le_two (u i))]
    simp only [Finset.mem_univ, true_implies]
  rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hS₂ : S₂.card = 2 := card_evenPerm_three_length_two
  have hcard3 : Fintype.card (EvenPerm 3) = 3 := by
    rw [evenPerm_card (by norm_num)]
    norm_num [Nat.factorial]
  rw [hS₂, hcard3, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, div_pow]

/-- Exact asymptotic limit `(1 / N) log Pr(L_N = 2N) → log(2 / 3)` at `n = 3, x = 1`. -/
theorem tendsto_log_probTotalBraidLength_three_max :
    Tendsto (fun N : ℕ => Real.log (probTotalBraidLength 3 N (2 * N)) / (N : ℝ)) atTop
      (𝓝 (Real.log (2 / 3))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [probTotalBraidLength_three_max N, Real.log_pow, mul_div_cancel_left₀ _ hN_ne]

/-- Value of the claimed rate function at `n = 3, x = 1`: `I_3(1) = log 3`. -/
theorem claimedRateFn_three_one : claimedRateFn 3 1 = Real.log 3 := by
  rw [claimedRateFn_def]
  have hM : maxHalfLength 3 = 1 := by rfl
  have hfac : (Nat.factorial 3 : ℝ) / 2 = 3 := by norm_num [Nat.factorial]
  rw [hM, hfac]
  norm_num [Real.log_one]

/-- Disproof of Proposition 5.1 at `n = 3, x = 1 = M`: the normalized log-probability converges
to `log(2 / 3)`, not to `-I_3(1) = -log 3`. -/
theorem prop_5_1_refuted_three_one :
    ¬ Tendsto (fun N : ℕ => Real.log (probTotalBraidLength 3 N (2 * N)) / (N : ℝ)) atTop
      (𝓝 (-claimedRateFn 3 1)) := by
  intro h
  have heq : Real.log (2 / 3) = -claimedRateFn 3 1 :=
    tendsto_nhds_unique tendsto_log_probTotalBraidLength_three_max h
  rw [claimedRateFn_three_one, ← Real.log_inv] at heq
  have hinj : (2 : ℝ) / 3 = (3 : ℝ)⁻¹ :=
    Real.log_injOn_pos (by norm_num) (by norm_num) heq
  norm_num at hinj

/-- Direct refutation of the intermediate multiplicity identity
`Pr(L_N = 2Nx) = κ(Nx, M + 1, N) (2 / n!)^N` at `n = 3, N = 1, x = 1` (where `κ(1, 2, 1) = 1`,
giving `2 / 3 ≠ 1 / 3`). -/
theorem probTotalBraidLength_three_one_ne_formula :
    probTotalBraidLength 3 1 2 ≠ 1 * (2 / (Nat.factorial 3 : ℝ)) ^ 1 := by
  have h := probTotalBraidLength_three_max 1
  norm_num [Nat.factorial] at h ⊢
  linarith

end

end Papers.arxiv_2507_21999
