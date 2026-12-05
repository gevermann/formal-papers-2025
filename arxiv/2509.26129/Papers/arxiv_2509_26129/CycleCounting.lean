module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "A note on the
   distribution of the sum of lengths of the initial longest increasing sequences in cycles of
   random permutations", arXiv:2509.26129, https://arxiv.org/abs/2509.26129. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26129.PermMeasure
public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries

import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Combinatorial Cycle-Weight Formula and Formal Exponential Identity

This module defines $f_n(y) = \sum_{\sigma \in S_n} y^{s_n(\sigma)}$ (`fVal`) and proves the
formal exponential generating function identities underlying the cycle-ILIS generating series:

- Partition decomposition of $S_n$ into set partitions decorated by single-orbit cycle
  permutations (`permEquivPartitionCycles`), yielding
  $\sum_{n \ge 0} \frac{f_n(y)}{n!} X^n = \exp(A_y(X))$ where $A_y$ is the exponential
  generating series of single-orbit cycle weights (`cycleWeight y`).

## Main declarations

- `Papers.arxiv_2509_26129.fVal`, `Papers.arxiv_2509_26129.fVal_div_factorial_eq_expectation`
- `Papers.arxiv_2509_26129.IsSingleOrbit`, `Papers.arxiv_2509_26129.cycleWeight`
- `Papers.arxiv_2509_26129.permEquivPartitionCycles`,
  `Papers.arxiv_2509_26129.fVal_eq_sum_finpartition`,
  `Papers.arxiv_2509_26129.egf_fVal_eq_exp_subst`

## Source correspondence

Section 2 of `IIS_rand_perm.tex` (`arXiv:2509.26129v1`):
- `\label{f}`, formal EGF factorization, and `\label{expect}`.

## Formalization Notes

None.
-/

public section

open scoped Nat PowerSeries

namespace Papers.arxiv_2509_26129

section WeightPolynomial

/-- The generating polynomial $f_n(y) := \sum_{\sigma \in S_n} y^{s_n(\sigma)}$ evaluated at
$y \in \mathbb{C}$ (with $f_0(y) = 1$). -/
noncomputable def fVal (n : ℕ) (y : ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), y ^ sumCycleIlis σ

theorem fVal_def (n : ℕ) (y : ℂ) :
    fVal n y = ∑ σ : Equiv.Perm (Fin n), y ^ sumCycleIlis σ := by
  rfl

@[simp]
theorem fVal_zero (y : ℂ) : fVal 0 y = 1 := by
  rw [fVal_def, Finset.univ_unique, Finset.sum_singleton, sumCycleIlis_zero, pow_zero]

/-- Cast compatibility of `fVal n` on real arguments `y : ℝ`. -/
theorem fVal_ofReal (n : ℕ) (y : ℝ) :
    fVal n (y : ℂ) = ((∑ σ : Equiv.Perm (Fin n), y ^ sumCycleIlis σ : ℝ) : ℂ) := by
  rw [fVal_def]
  push_cast
  rfl

/-- For any real $y$, $f_n(y) / n!$ equals the expectation $\mathbb{E}[y^{s_n}]$ under the
canonical uniform probability measure `@Equiv.Perm.uniformMeasure (Fin n) ⊤`. -/
theorem fVal_div_factorial_eq_expectation (n : ℕ) (y : ℝ) :
    (fVal n (y : ℂ) / (n ! : ℂ)).re =
      ∫ σ, y ^ sumCycleIlis σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) := by
  rw [fVal_ofReal, integral_uniformMeasure_top_real]
  have hcast : ((∑ σ : Equiv.Perm (Fin n), y ^ sumCycleIlis σ : ℝ) : ℂ) / (n ! : ℂ) =
      (((∑ σ : Equiv.Perm (Fin n), y ^ sumCycleIlis σ) / (n ! : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Complex cast form of `f_n(y) / n! = E[y^{s_n}]` for real `y`. -/
theorem fVal_ofReal_div_factorial_eq_expectation (n : ℕ) (y : ℝ) :
    fVal n (y : ℂ) / (n ! : ℂ) =
      ((∫ σ, y ^ sumCycleIlis σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) : ℝ) : ℂ) := by
  rw [fVal_ofReal, integral_uniformMeasure_top_real]
  push_cast
  rfl

/-- Upper bound `‖fVal n y / n!‖ ≤ (max 1 ‖y‖) ^ n` deduced from `sumCycleIlis σ ≤ n`. -/
theorem norm_fVal_div_factorial_le (n : ℕ) (y : ℂ) :
    ‖fVal n y / (n ! : ℂ)‖ ≤ (max 1 ‖y‖) ^ n := by
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos)]
  calc
    ‖fVal n y‖
        ≤ ∑ σ : Equiv.Perm (Fin n), ‖y ^ sumCycleIlis σ‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (max 1 ‖y‖) ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [norm_pow]
        calc
          ‖y‖ ^ sumCycleIlis σ ≤ (max 1 ‖y‖) ^ sumCycleIlis σ :=
            pow_le_pow_left₀ (norm_nonneg y) (le_max_right 1 ‖y‖) _
          _ ≤ (max 1 ‖y‖) ^ n :=
            pow_le_pow_right₀ (le_max_left 1 ‖y‖) (sumCycleIlis_le σ)
    _ = (max 1 ‖y‖) ^ n * (n ! : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_comm]

end WeightPolynomial

section SingleOrbit

/-- Predicate characterizing permutations on `Fin r` (`r > 0`) consisting of a single full orbit
(including the unique `1`-cycle on `Fin 1`). -/
def IsSingleOrbit {r : ℕ} (τ : Equiv.Perm (Fin r)) : Prop :=
  0 < r ∧ ∀ x y : Fin r, τ.SameCycle x y

theorem isSingleOrbit_iff {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    IsSingleOrbit τ ↔ 0 < r ∧ ∀ x y : Fin r, τ.SameCycle x y := by
  rfl

/-- Every permutation on `Fin 1` consists of a single orbit. -/
theorem isSingleOrbit_one (τ : Equiv.Perm (Fin 1)) : IsSingleOrbit τ :=
  ⟨Nat.one_pos, fun x y ↦ by rw [Subsingleton.elim x y]⟩

/-- A single-orbit permutation on `Fin r` has `Finset.univ` as its unique cycle finset. -/
theorem cycleFinsets_eq_singleton_of_isSingleOrbit {r : ℕ} {τ : Equiv.Perm (Fin r)}
    (hτ : IsSingleOrbit τ) : cycleFinsets τ = {Finset.univ} := by
  ext B
  rw [mem_cycleFinsets_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx⟩
    ext y
    simp only [Finset.mem_univ, iff_true]
    exact (hx y).mpr (hτ.2 x y)
  · rintro rfl
    exact ⟨⟨0, hτ.1⟩, fun y ↦ ⟨fun _ ↦ hτ.2 ⟨0, hτ.1⟩ y, fun _ ↦ Finset.mem_univ y⟩⟩

/-- Finset of all single-orbit permutations on `Fin r`. -/
noncomputable def singleOrbitFinset (r : ℕ) : Finset (Equiv.Perm (Fin r)) := by
  classical
  exact Finset.univ.filter fun τ : Equiv.Perm (Fin r) ↦ IsSingleOrbit τ

@[simp]
theorem mem_singleOrbitFinset_iff {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    τ ∈ singleOrbitFinset r ↔ IsSingleOrbit τ := by
  classical
  simp [singleOrbitFinset]

/-- Total $y^{l(c)}$ weight over all single-orbit permutations on `Fin r` (with `0` for `r = 0`). -/
noncomputable def cycleWeight (y : ℂ) (r : ℕ) : ℂ :=
  ∑ τ ∈ singleOrbitFinset r, y ^ cycleIlis τ Finset.univ

theorem cycleWeight_def (y : ℂ) (r : ℕ) :
    cycleWeight y r =
      ∑ τ ∈ singleOrbitFinset r, y ^ cycleIlis τ Finset.univ := by
  rfl

@[simp]
theorem cycleWeight_zero (y : ℂ) : cycleWeight y 0 = 0 := by
  have hempty : singleOrbitFinset 0 = ∅ := by
    ext τ
    simp [mem_singleOrbitFinset_iff, isSingleOrbit_iff]
  rw [cycleWeight_def, hempty, Finset.sum_empty]

@[simp]
theorem cycleWeight_one (y : ℂ) : cycleWeight y 1 = y := by
  have hs : singleOrbitFinset 1 = {(1 : Equiv.Perm (Fin 1))} := by
    ext τ
    simp only [mem_singleOrbitFinset_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim τ 1, by rintro rfl; exact isSingleOrbit_one 1⟩
  have hword : cycleWord (1 : Equiv.Perm (Fin 1)) Finset.univ = [0] := by
    have hne : (Finset.univ : Finset (Fin 1)).Nonempty := Finset.univ_nonempty
    rw [cycleWord_of_nonempty _ hne, Finset.card_univ, Fintype.card_fin]
    exact List.ext_getElem (by simp) fun i hi1 _ ↦ by
      have hi0 : i = 0 := by simpa using hi1
      subst hi0
      exact Subsingleton.elim _ _
  have h1 : cycleIlis (1 : Equiv.Perm (Fin 1)) Finset.univ = 1 := by
    rw [cycleIlis_def, hword]
    simp
  rw [cycleWeight_def, hs, Finset.sum_singleton, h1, pow_one]

end SingleOrbit

section PartitionDecomposition

private noncomputable def permOnPart {n : ℕ} (σ : Equiv.Perm (Fin n))
    (B : {B : Finset (Fin n) // B ∈ cycleFinsets σ}) : Equiv.Perm B.1 where
  toFun x := ⟨σ x.1, (mem_cycleFinsets_apply_mem_iff σ B.2 x.1).mpr x.2⟩
  invFun x := ⟨σ⁻¹ x.1, by
    have h := mem_cycleFinsets_apply_mem_iff σ B.2 (σ⁻¹ x.1)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
    exact h.mp x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)

private theorem permOnPart_zpow {n : ℕ} (σ : Equiv.Perm (Fin n))
    (B : {B : Finset (Fin n) // B ∈ cycleFinsets σ}) (k : ℤ) (x : B.1) :
    ((permOnPart σ B ^ k) x).1 = (σ ^ k) x.1 := by
  induction k using Int.induction_on generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact ih (permOnPart σ B x)
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    exact ih ((permOnPart σ B)⁻¹ x)

private theorem conj_perm_zpow {α β : Type*} (e : α ≃ β) (g : Equiv.Perm β) (k : ℤ) (a : α) :
    ((e.trans (g.trans e.symm) ^ k) a) = e.symm ((g ^ k) (e a)) := by
  induction k using Int.induction_on generalizing a with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
    simp [Equiv.trans_apply]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    have hinv : ((e.trans (g.trans e.symm))⁻¹ a) = e.symm (g⁻¹ (e a)) := by
      rw [Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
      rfl
    rw [hinv, Equiv.apply_symm_apply]

private theorem conj_perm_pow {α β : Type*} (e : α ≃ β) (g : Equiv.Perm β) (k : ℕ) (a : α) :
    ((e.trans (g.trans e.symm) ^ k) a) = e.symm ((g ^ k) (e a)) := by
  simpa using conj_perm_zpow e g (k : ℤ) a

private noncomputable def partCycleOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (B : (orbitFinpartition σ).parts) :
    {τ : Equiv.Perm (Fin B.1.card) // IsSingleOrbit τ} := by
  let eB : Fin B.1.card ≃ B.1 := (B.1.orderIsoOfFin rfl).toEquiv
  have hBmem : B.1 ∈ cycleFinsets σ := parts_orbitFinpartition σ ▸ B.2
  let B' : {C : Finset (Fin n) // C ∈ cycleFinsets σ} := ⟨B.1, hBmem⟩
  refine ⟨eB.trans ((permOnPart σ B').trans eB.symm), ?_⟩
  have hne : B.1.Nonempty := cycleFinsets_nonempty_mem σ hBmem
  refine ⟨Finset.card_pos.mpr hne, fun i j ↦ ?_⟩
  obtain ⟨w, hw⟩ := (mem_cycleFinsets_iff σ B.1).mp hBmem
  have hij : σ.SameCycle (eB i).1 (eB j).1 :=
    ((hw (eB i).1).mp (eB i).2).symm.trans ((hw (eB j).1).mp (eB j).2)
  obtain ⟨k, hk⟩ := hij
  refine ⟨k, ?_⟩
  rw [conj_perm_zpow]
  apply eB.symm_apply_eq.mpr
  exact Subtype.ext ((permOnPart_zpow σ B' k (eB i)).trans hk)

private theorem cycleIlis_partCycleOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (B : (orbitFinpartition σ).parts) :
    cycleIlis (partCycleOfPerm σ B).1 Finset.univ = cycleIlis σ B.1 := by
  have hBmem : B.1 ∈ cycleFinsets σ := parts_orbitFinpartition σ ▸ B.2
  have hne : B.1.Nonempty := cycleFinsets_nonempty_mem σ hBmem
  have hpos : 0 < B.1.card := Finset.card_pos.mpr hne
  let oB : Fin B.1.card ≃o B.1 := B.1.orderIsoOfFin rfl
  let f : Fin B.1.card → Fin n := fun i ↦ (oB i).1
  have hf : StrictMono f := fun i j hij ↦ oB.strictMono hij
  have hf0 : f ⟨0, hpos⟩ = cycleMin B.1 hne := by
    apply le_antisymm
    · rw [le_cycleMin_iff]
      intro y hy
      obtain ⟨j, hj⟩ := oB.surjective ⟨y, hy⟩
      have h0j : (⟨0, hpos⟩ : Fin B.1.card) ≤ j := Nat.zero_le _
      simpa [f, hj] using hf.monotone h0j
    · exact cycleMin_le_of_mem hne (oB ⟨0, hpos⟩).2
  have huniv_ne : (Finset.univ : Finset (Fin B.1.card)).Nonempty :=
    ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  have hmin_univ : cycleMin (Finset.univ : Finset (Fin B.1.card)) huniv_ne = ⟨0, hpos⟩ := by
    apply le_antisymm
    · exact cycleMin_le_of_mem huniv_ne (Finset.mem_univ _)
    · rw [le_cycleMin_iff]
      intro x _
      exact Nat.zero_le _
  have hword :
      (cycleWord (partCycleOfPerm σ B).1 Finset.univ).map f = cycleWord σ B.1 := by
    rw [cycleWord_of_nonempty _ huniv_ne, cycleWord_of_nonempty _ hne, hmin_univ,
      Finset.card_univ, Fintype.card_fin, List.map_ofFn]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn, Function.comp_apply]
    dsimp only [f, partCycleOfPerm, oB]
    rw [conj_perm_pow]
    change ((B.1.orderIsoOfFin rfl).toEquiv
      ((B.1.orderIsoOfFin rfl).toEquiv.symm
        ((permOnPart σ ⟨B.1, hBmem⟩ ^ i) (B.1.orderIsoOfFin rfl ⟨0, hpos⟩)))).1 =
      (σ ^ i) (cycleMin B.1 hne)
    rw [Equiv.apply_symm_apply]
    have hpow : ∀ m : ℕ, ((permOnPart σ ⟨B.1, hBmem⟩ ^ m) (B.1.orderIsoOfFin rfl ⟨0, hpos⟩)).1 =
        (σ ^ m) (B.1.orderIsoOfFin rfl ⟨0, hpos⟩).1 := fun m ↦ by
      simpa using permOnPart_zpow σ ⟨B.1, hBmem⟩ (m : ℤ) (B.1.orderIsoOfFin rfl ⟨0, hpos⟩)
    rw [hpow i]
    exact congrArg (σ ^ i) hf0
  rw [cycleIlis_def, cycleIlis_def, ← hword, ilisList_map_strictMono hf]

private noncomputable def permOfPartitionCycles {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (τ : (B : P.parts) → {τ : Equiv.Perm (Fin B.1.card) // IsSingleOrbit τ}) :
    Equiv.Perm (Fin n) where
  toFun x :=
    let B := P.part x
    let hB : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
    let eB := (B.orderIsoOfFin rfl).toEquiv
    (eB ((τ ⟨B, hB⟩).1 (eB.symm ⟨x, P.mem_part (Finset.mem_univ x)⟩))).1
  invFun x :=
    let B := P.part x
    let hB : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
    let eB := (B.orderIsoOfFin rfl).toEquiv
    (eB ((τ ⟨B, hB⟩).1⁻¹ (eB.symm ⟨x, P.mem_part (Finset.mem_univ x)⟩))).1
  left_inv x := by
    dsimp only
    set B := P.part x
    have hB : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
    set eB := (B.orderIsoOfFin rfl).toEquiv
    set y : B := eB ((τ ⟨B, hB⟩).1 (eB.symm ⟨x, P.mem_part (Finset.mem_univ x)⟩))
    have hyB : y.1 ∈ B := y.2
    have hpart : P.part y.1 = B := P.part_eq_of_mem hB hyB
    have hsub : ∀ {B₁ B₂ : Finset (Fin n)} (h12 : B₁ = B₂) (h1 : B₁ ∈ P.parts)
        (h2 : B₂ ∈ P.parts) (z : B₁) (hz : z.1 ∈ B₂),
        ((B₁.orderIsoOfFin rfl).toEquiv
          ((τ ⟨B₁, h1⟩).1⁻¹ ((B₁.orderIsoOfFin rfl).toEquiv.symm z))).1 =
          ((B₂.orderIsoOfFin rfl).toEquiv
            ((τ ⟨B₂, h2⟩).1⁻¹ ((B₂.orderIsoOfFin rfl).toEquiv.symm ⟨z.1, hz⟩))).1 := by
      intro B₁ B₂ h12 h1 h2 z hz
      subst h12
      rfl
    have heq := hsub hpart (P.part_mem.mpr (Finset.mem_univ y.1)) hB
      ⟨y.1, P.mem_part (Finset.mem_univ y.1)⟩ hyB
    rw [heq]
    have hzy : (⟨y.1, hyB⟩ : B) = y := rfl
    rw [hzy]
    dsimp only [y]
    rw [Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply,
      Equiv.apply_symm_apply]
  right_inv x := by
    dsimp only
    set B := P.part x
    have hB : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
    set eB := (B.orderIsoOfFin rfl).toEquiv
    set y : B := eB ((τ ⟨B, hB⟩).1⁻¹ (eB.symm ⟨x, P.mem_part (Finset.mem_univ x)⟩))
    have hyB : y.1 ∈ B := y.2
    have hpart : P.part y.1 = B := P.part_eq_of_mem hB hyB
    have hsub : ∀ {B₁ B₂ : Finset (Fin n)} (h12 : B₁ = B₂) (h1 : B₁ ∈ P.parts)
        (h2 : B₂ ∈ P.parts) (z : B₁) (hz : z.1 ∈ B₂),
        ((B₁.orderIsoOfFin rfl).toEquiv
          ((τ ⟨B₁, h1⟩).1 ((B₁.orderIsoOfFin rfl).toEquiv.symm z))).1 =
          ((B₂.orderIsoOfFin rfl).toEquiv
            ((τ ⟨B₂, h2⟩).1 ((B₂.orderIsoOfFin rfl).toEquiv.symm ⟨z.1, hz⟩))).1 := by
      intro B₁ B₂ h12 h1 h2 z hz
      subst h12
      rfl
    have heq := hsub hpart (P.part_mem.mpr (Finset.mem_univ y.1)) hB
      ⟨y.1, P.mem_part (Finset.mem_univ y.1)⟩ hyB
    rw [heq]
    have hzy : (⟨y.1, hyB⟩ : B) = y := rfl
    rw [hzy]
    dsimp only [y]
    rw [Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
      Equiv.apply_symm_apply]

private theorem permOfPartitionCycles_apply_mem {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (τ : (B : P.parts) → {τ : Equiv.Perm (Fin B.1.card) // IsSingleOrbit τ})
    (B : P.parts) (x : B.1) :
    permOfPartitionCycles P τ x.1 =
      ((B.1.orderIsoOfFin rfl).toEquiv
        ((τ B).1 ((B.1.orderIsoOfFin rfl).toEquiv.symm x))).1 := by
  have hpart : P.part x.1 = B.1 := P.part_eq_of_mem B.2 x.2
  have hsub : ∀ {B₁ B₂ : Finset (Fin n)} (h12 : B₁ = B₂) (h1 : B₁ ∈ P.parts)
      (h2 : B₂ ∈ P.parts) (z : B₁) (hz : z.1 ∈ B₂),
      ((B₁.orderIsoOfFin rfl).toEquiv
        ((τ ⟨B₁, h1⟩).1 ((B₁.orderIsoOfFin rfl).toEquiv.symm z))).1 =
        ((B₂.orderIsoOfFin rfl).toEquiv
          ((τ ⟨B₂, h2⟩).1 ((B₂.orderIsoOfFin rfl).toEquiv.symm ⟨z.1, hz⟩))).1 := by
    intro B₁ B₂ h12 h1 h2 z hz
    subst h12
    rfl
  exact hsub hpart (P.part_mem.mpr (Finset.mem_univ x.1)) B.2
    ⟨x.1, P.mem_part (Finset.mem_univ x.1)⟩ x.2

private theorem permOfPartitionCycles_zpow_apply_mem {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (τ : (B : P.parts) → {τ : Equiv.Perm (Fin B.1.card) // IsSingleOrbit τ})
    (B : P.parts) (k : ℤ) (x : B.1) :
    (permOfPartitionCycles P τ ^ k) x.1 =
      ((B.1.orderIsoOfFin rfl).toEquiv
        (((τ B).1 ^ k) ((B.1.orderIsoOfFin rfl).toEquiv.symm x))).1 := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    let eB := (B.1.orderIsoOfFin rfl).toEquiv
    have hy := ih (eB ((τ B).1 (eB.symm x)))
    rw [← permOfPartitionCycles_apply_mem P τ B x] at hy
    simpa [eB] using hy
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    let eB := (B.1.orderIsoOfFin rfl).toEquiv
    let y : B.1 := eB ((τ B).1⁻¹ (eB.symm x))
    have hy : (permOfPartitionCycles P τ)⁻¹ x.1 = y.1 := by
      apply Equiv.Perm.inv_eq_iff_eq.mpr
      symm
      rw [permOfPartitionCycles_apply_mem P τ B y]
      simp [y, eB]
    rw [hy, ih y]
    simp [y, eB]

private theorem orbitFinpartition_permOfPartitionCycles {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (τ : (B : P.parts) → {τ : Equiv.Perm (Fin B.1.card) // IsSingleOrbit τ}) :
    orbitFinpartition (permOfPartitionCycles P τ) = P := by
  ext B
  rw [parts_orbitFinpartition, mem_cycleFinsets_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hBx : B = P.part x := by
      ext y
      rw [hx y]
      have hPx : P.part x ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
      constructor
      · rintro ⟨k, rfl⟩
        rw [permOfPartitionCycles_zpow_apply_mem P τ ⟨P.part x, hPx⟩ k
          ⟨x, P.mem_part (Finset.mem_univ x)⟩]
        exact Finset.coe_mem _
      · intro hy
        let eB := ((P.part x).orderIsoOfFin rfl).toEquiv
        obtain ⟨k, hk⟩ := (τ ⟨P.part x, hPx⟩).2.2
          (eB.symm ⟨x, P.mem_part (Finset.mem_univ x)⟩) (eB.symm ⟨y, hy⟩)
        refine ⟨k, ?_⟩
        rw [permOfPartitionCycles_zpow_apply_mem P τ ⟨P.part x, hPx⟩ k
          ⟨x, P.mem_part (Finset.mem_univ x)⟩, hk, Equiv.apply_symm_apply]
    rw [hBx]
    exact P.part_mem.mpr (Finset.mem_univ x)
  · intro hB
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    refine ⟨x, fun y ↦ ?_⟩
    constructor
    · intro hy
      let eB := (B.orderIsoOfFin rfl).toEquiv
      obtain ⟨k, hk⟩ := (τ ⟨B, hB⟩).2.2 (eB.symm ⟨x, hx⟩) (eB.symm ⟨y, hy⟩)
      refine ⟨k, ?_⟩
      rw [permOfPartitionCycles_zpow_apply_mem P τ ⟨B, hB⟩ k ⟨x, hx⟩, hk, Equiv.apply_symm_apply]
    · rintro ⟨k, rfl⟩
      rw [permOfPartitionCycles_zpow_apply_mem P τ ⟨B, hB⟩ k ⟨x, hx⟩]
      exact Finset.coe_mem _

private theorem heq_pi_parts {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} (hQP : Q = P)
    {f : (B : Q.parts) → {τ : Equiv.Perm (Fin B.1.card) // IsSingleOrbit τ}}
    {g : (B : P.parts) → {τ : Equiv.Perm (Fin B.1.card) // IsSingleOrbit τ}}
    (h : ∀ B : P.parts, f ⟨B.1, hQP ▸ B.2⟩ = g B) : HEq f g := by
  subst hQP
  exact heq_of_eq (funext h)

/-- Canonical equivalence decomposing a permutation $\sigma \in S_n$ into its cycle set partition
`orbitFinpartition σ` paired with a single-orbit permutation on `Fin #B` for each cycle block
`B ∈ P.parts`. -/
noncomputable def permEquivPartitionCycles (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      (Σ P : Finpartition (Finset.univ : Finset (Fin n)),
        (B : P.parts) → {τ : Equiv.Perm (Fin B.1.card) // IsSingleOrbit τ}) where
  toFun σ := ⟨orbitFinpartition σ, fun B ↦ partCycleOfPerm σ B⟩
  invFun p := permOfPartitionCycles p.1 p.2
  left_inv σ := by
    ext x
    let B : (orbitFinpartition σ).parts :=
      ⟨σ.cycleOrbit x, parts_orbitFinpartition σ ▸ cycleOrbit_mem_cycleFinsets σ x⟩
    have hxB : x ∈ B.1 := σ.self_mem_cycleOrbit x
    rw [permOfPartitionCycles_apply_mem _ _ B ⟨x, hxB⟩]
    dsimp only [partCycleOfPerm, permOnPart]
    simp [Equiv.trans_apply]
  right_inv p := by
    rcases p with ⟨P, τ⟩
    have hP : orbitFinpartition (permOfPartitionCycles P τ) = P :=
      orbitFinpartition_permOfPartitionCycles P τ
    refine Sigma.ext hP (heq_pi_parts hP fun B ↦ ?_)
    apply Subtype.ext
    refine Equiv.Perm.ext fun i ↦ ?_
    dsimp only [partCycleOfPerm, permOnPart]
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq]
    apply Subtype.ext
    change permOfPartitionCycles P τ ((B.1.orderIsoOfFin rfl).toEquiv i).1 = _
    rw [permOfPartitionCycles_apply_mem P τ B ((B.1.orderIsoOfFin rfl).toEquiv i),
      Equiv.symm_apply_apply]

/-- Set-partition factorization of $f_n(y)$: summing over all set partitions `P` of `Fin n` the
product of single-orbit cycle weights `cycleWeight y B.card`. -/
theorem fVal_eq_sum_finpartition (n : ℕ) (y : ℂ) :
    fVal n y = ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
      ∏ B ∈ P.parts, cycleWeight y B.card := by
  classical
  rw [fVal_def]
  have hsum :
      (∑ σ : Equiv.Perm (Fin n), y ^ sumCycleIlis σ) =
        ∑ p : Σ P : Finpartition (Finset.univ : Finset (Fin n)),
          (B : P.parts) → {τ : Equiv.Perm (Fin B.1.card) // IsSingleOrbit τ},
          ∏ B : p.1.parts, y ^ cycleIlis (p.2 B).1 Finset.univ := by
    refine Fintype.sum_equiv (permEquivPartitionCycles n) _ _ fun σ ↦ ?_
    dsimp only [permEquivPartitionCycles, Equiv.coe_fn_mk]
    rw [sumCycleIlis_def, ← parts_orbitFinpartition σ, ← Finset.prod_pow_eq_pow_sum]
    have hcongr :
        (∏ B ∈ (orbitFinpartition σ).parts, y ^ cycleIlis σ B) =
          ∏ B : (orbitFinpartition σ).parts, y ^ cycleIlis (partCycleOfPerm σ B).1 Finset.univ := by
      rw [← Finset.prod_coe_sort ((orbitFinpartition σ).parts)]
      refine Finset.prod_congr rfl fun B _ ↦ ?_
      rw [cycleIlis_partCycleOfPerm σ B]
    exact hcongr
  rw [hsum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hpi := Fintype.prod_sum
    (fun (B : P.parts) (τ : {τ : Equiv.Perm (Fin B.1.card) // IsSingleOrbit τ}) ↦
      y ^ cycleIlis τ.1 Finset.univ)
  rw [← hpi, ← Finset.prod_coe_sort P.parts]
  refine Finset.prod_congr rfl fun B _ ↦ ?_
  rw [cycleWeight_def]
  exact (Finset.sum_subtype (singleOrbitFinset B.1.card)
    (fun τ ↦ mem_singleOrbitFinset_iff τ) fun τ ↦ y ^ cycleIlis τ Finset.univ).symm

/-- Coefficient form of the exponential formula: `fVal n y / n!` is the `n`-th coefficient of
`(exp ℂ).subst (egf (cycleWeight y))`. -/
theorem fVal_div_factorial_eq_coeff_exp_subst (n : ℕ) (y : ℂ) :
    fVal n y / (n ! : ℂ) =
      PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (PowerSeries.egf (cycleWeight y))) := by
  have hfac := PowerSeries.factorial_smul_coeff_exp_subst_egf (cycleWeight_zero y) n
  rw [← fVal_eq_sum_finpartition n y, nsmul_eq_mul] at hfac
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_iff hn, mul_comm, hfac]

/-- Formal exponential formula for $f_n(y)$:
$\mathrm{egf}(n \mapsto f_n(y)) = \exp(\mathrm{egf}(\mathrm{cycleWeight}\;y))$. -/
theorem egf_fVal_eq_exp_subst (y : ℂ) :
    PowerSeries.egf (fun n ↦ fVal n y) =
      (PowerSeries.exp ℂ).subst (PowerSeries.egf (cycleWeight y)) := by
  ext n
  rw [PowerSeries.coeff_egf, ← fVal_div_factorial_eq_coeff_exp_subst n y]
  simp [div_eq_mul_inv, mul_comm]

end PartitionDecomposition

end Papers.arxiv_2509_26129
