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

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Papers.arxiv_2510_02889.AugmentedBlockMatrix

import PaperLib.LinearAlgebra.Matrix.Substochastic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Radius Bounds and B-Connected Products for Augmented Delay Matrices

Spectral radius comparisons and uniform `B`-strong-connectivity ergodicity estimates for augmented
delay matrices:

1. **Spectral radius comparison for augmented nonnegative block matrices**:
   `le_perronRoot_of_smul_le_mulVec`, `perronRoot_augMatrix_le_rpow`,
   `perronRoot_augMatrix_lt_one`, and `perronRoot_augMatrix_eq_one`.
2. **Uniformly strongly connected time-varying networks**: `unionSupportDigraph`, `augProduct`,
   Dobrushin contraction over finite windows, and `tendsto_spanSeminorm_bConnected_augProduct`.
-/

@[expose] public section

open Filter
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2510_02889

/-! ### 1. Spectral radius bounds for augmented nonnegative block matrices -/

section SpectralRadiusAugmented

/-- Collatz–Wielandt lower bound for `Matrix.perronRoot`: if `M ≥ 0` entrywise and `c • u ≤ M *ᵥ u`
for a nonzero nonnegative vector `u`, then `c ≤ Matrix.perronRoot M`. -/
theorem le_perronRoot_of_smul_le_mulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {u : ι → ℝ} (hu : 0 ≤ u) (hu0 : u ≠ 0) {c : ℝ}
    (hcu : c • u ≤ M *ᵥ u) : c ≤ Matrix.perronRoot M := by
  have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hM hu hu0 hcu
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot M] at hspec
  exact ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg M) |>.mp hspec

private lemma augMatrix_mulVec_eq_smul_backward {n τbar : ℕ}
    {A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ} {r : ℝ} (hr : 0 < r)
    {v : Fin (τbar + 1) × Fin n → ℝ} (hv : augMatrix A *ᵥ v = r • v) :
    ∀ (d : ℕ) (s : Fin (τbar + 1)), τbar - s.1 = d → ∀ i : Fin n,
      v (s, i) = ∑ t : Fin (τbar + 1),
        if s.1 ≤ t.1 then r⁻¹ ^ (t.1 - s.1 + 1) * (A t *ᵥ fun j ↦ v (0, j)) i else 0 := by
  intro d
  induction d with
  | zero =>
    intro s hs i
    have hs_val : s.1 = τbar := by have hlt := Nat.lt_succ_iff.mp s.2; omega
    have hs_last : s = Fin.last τbar := Fin.ext (by simp [hs_val])
    subst hs_last
    have hrow := congrFun hv (Fin.last τbar, i)
    rw [augMatrix_mulVec_apply_last, Pi.smul_apply, smul_eq_mul] at hrow
    have hinv : v (Fin.last τbar, i) =
        r⁻¹ * (A (Fin.last τbar) *ᵥ fun j ↦ v (0, j)) i := by
      have h := congrArg (r⁻¹ * ·) hrow.symm
      simpa [← mul_assoc, inv_mul_cancel₀ hr.ne'] using h
    rw [hinv, Finset.sum_eq_single (Fin.last τbar)]
    · simp
    · intro t _ ht
      have ht_le : t.1 ≤ τbar := Nat.le_of_lt_succ t.2
      have hne : t.1 ≠ τbar := fun h ↦ ht (Fin.ext (by simpa using h))
      have hnot : ¬ (Fin.last τbar).1 ≤ t.1 := by simp only [Fin.val_last]; omega
      simp only [Fin.val_last] at hnot
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ (Fin.last τbar)) hmem
  | succ d ih =>
    intro s hs i
    have hs_lt : s.1 < τbar := by have hlt := Nat.lt_succ_iff.mp s.2; omega
    let s' : Fin τbar := ⟨s.1, hs_lt⟩
    have hs_eq : s = s'.castSucc := Fin.ext rfl
    have hrow := congrFun hv (s'.castSucc, i)
    rw [augMatrix_mulVec_apply_castSucc, Pi.smul_apply, smul_eq_mul, ← hs_eq] at hrow
    have hih := ih s'.succ (by simp [s']; omega) i
    have hv_eq : v (s, i) =
        r⁻¹ * (A s *ᵥ fun j ↦ v (0, j)) i + r⁻¹ * v (s'.succ, i) := by
      have h := congrArg (r⁻¹ * ·) hrow.symm
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at h
      exact h
    rw [hv_eq, hih]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    symm
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (τbar + 1))) _ (Finset.mem_univ s)]
    have hs_self : (if s.1 ≤ s.1 then
        r⁻¹ ^ (s.1 - s.1 + 1) * (A s *ᵥ fun j ↦ v (0, j)) i else 0) =
        r⁻¹ * (A s *ᵥ fun j ↦ v (0, j)) i := by simp
    rw [hs_self]
    congr 1
    symm
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (τbar + 1))) _ (Finset.mem_univ s)]
    have hs_succ : ¬ s'.succ.1 ≤ s.1 := by simp [s']
    simp only [hs_succ, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hne : t ≠ s := (Finset.mem_erase.mp ht).1
    by_cases hst : s.1 ≤ t.1
    · have hlt : s.1 < t.1 := lt_of_le_of_ne hst (fun h ↦ hne (Fin.ext h.symm))
      have hsucc : s'.succ.1 ≤ t.1 := by dsimp [s']; omega
      have hexp : t.1 - s.1 + 1 = (t.1 - s'.succ.1 + 1) + 1 := by dsimp [s']; omega
      simp only [hst, ↓reduceIte, hsucc, hexp, pow_succ', mul_assoc]
    · have hnot : ¬ s'.succ.1 ≤ t.1 := by dsimp [s']; omega
      simp only [hst, hnot, ↓reduceIte]

/-- Spectral radius bound for augmented nonnegative block matrices: when every block `A r` is
entrywise nonnegative and `perronRoot (∑ r, A r) ≤ 1`, the augmented matrix satisfies
`perronRoot (augMatrix A) ≤ (perronRoot (∑ r, A r)) ^ (1 / (τbar + 1))`. -/
theorem perronRoot_augMatrix_le_rpow {n τbar : ℕ} [NeZero n]
    {A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ r i j, 0 ≤ A r i j)
    (hρ : Matrix.perronRoot (∑ r : Fin (τbar + 1), A r) ≤ 1) :
    Matrix.perronRoot (augMatrix A) ≤
      Matrix.perronRoot (∑ r : Fin (τbar + 1), A r) ^ ((1 : ℝ) / (τbar + 1)) := by
  set A_sum := ∑ r : Fin (τbar + 1), A r
  have hAsum_nn : ∀ i j, 0 ≤ A_sum i j := fun i j ↦ by
    dsimp [A_sum]; rw [Matrix.sum_apply]; exact Finset.sum_nonneg fun r _ ↦ hA r i j
  by_cases hr0 : Matrix.perronRoot (augMatrix A) = 0
  · rw [hr0]
    exact Real.rpow_nonneg (Matrix.perronRoot_nonneg A_sum) _
  · have haug_nn : ∀ a b, 0 ≤ augMatrix A a b := augMatrix_nonneg hA
    obtain ⟨r, hr_nn, hspec, v, hv_nn, hv_ne, hv_eq⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg haug_nn
    have hr_eq : Matrix.perronRoot (augMatrix A) = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr_nn]
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn fun h ↦ hr0 (hr_eq.trans h.symm)
    have hback := augMatrix_mulVec_eq_smul_backward hr_pos hv_eq
    let v₀ : Fin n → ℝ := fun j ↦ v (0, j)
    have hv₀_nn : 0 ≤ v₀ := fun j ↦ hv_nn (0, j)
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv₀_zero
      apply hv_ne
      ext ⟨s, i⟩
      rw [hback (τbar - s.1) s rfl i]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      split_ifs
      · have hmv : (A t *ᵥ v₀) i = 0 := by rw [hv₀_zero, Matrix.mulVec_zero, Pi.zero_apply]
        exact mul_eq_zero_of_right _ hmv
      · rfl
    have hv₀_eq : ∀ i, v₀ i = ∑ t : Fin (τbar + 1), r⁻¹ ^ (t.1 + 1) * (A t *ᵥ v₀) i :=
      fun i ↦ by simpa [v₀] using hback τbar 0 rfl i
    have hmul_nn : ∀ t i, 0 ≤ (A t *ᵥ v₀) i := fun t i ↦
      Matrix.mulVec_nonneg (hA t) hv₀_nn i
    by_cases hr1 : r ≤ 1
    · have hinv_ge : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr1
      have hpow_le : ∀ t : Fin (τbar + 1), r⁻¹ ^ (t.1 + 1) ≤ r⁻¹ ^ (τbar + 1) := fun t ↦
        pow_le_pow_right₀ hinv_ge (Nat.succ_le_succ (Nat.le_of_lt_succ t.2))
      have hv₀_le : ∀ i, v₀ i ≤ r⁻¹ ^ (τbar + 1) * (A_sum *ᵥ v₀) i := fun i ↦ by
        calc v₀ i = ∑ t : Fin (τbar + 1), r⁻¹ ^ (t.1 + 1) * (A t *ᵥ v₀) i := hv₀_eq i
          _ ≤ ∑ t : Fin (τbar + 1), r⁻¹ ^ (τbar + 1) * (A t *ᵥ v₀) i :=
              Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hpow_le t) (hmul_nn t i)
          _ = r⁻¹ ^ (τbar + 1) * ∑ t : Fin (τbar + 1), (A t *ᵥ v₀) i :=
              (Finset.mul_sum _ _ _).symm
          _ = r⁻¹ ^ (τbar + 1) * (A_sum *ᵥ v₀) i := by
              rw [Matrix.sum_mulVec]
              simp only [Finset.sum_apply]
      have hsmul_le : r ^ (τbar + 1) • v₀ ≤ A_sum *ᵥ v₀ := fun i ↦ by
        have h := mul_le_mul_of_nonneg_left (hv₀_le i) (pow_nonneg hr_pos.le (τbar + 1))
        have hcancel : r ^ (τbar + 1) * r⁻¹ ^ (τbar + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow]
        rwa [← mul_assoc, hcancel, one_mul] at h
      have hr_pow_le : r ^ (τbar + 1) ≤ Matrix.perronRoot A_sum :=
        le_perronRoot_of_smul_le_mulVec hAsum_nn hv₀_nn hv₀_ne hsmul_le
      have hexp_pos : (0 : ℝ) < (1 : ℝ) / (τbar + 1) := by positivity
      have hr_rpow := Real.rpow_le_rpow (pow_nonneg hr_pos.le _) hr_pow_le hexp_pos.le
      have hcast : ((τbar + 1 : ℕ) : ℝ) = (τbar : ℝ) + 1 := by push_cast; ring
      have hlhs : (r ^ (τbar + 1)) ^ ((1 : ℝ) / (τbar + 1)) = r := by
        rw [← hcast, ← Real.rpow_natCast r (τbar + 1), ← Real.rpow_mul hr_pos.le]
        have hne : ((τbar + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [mul_one_div_cancel hne, Real.rpow_one]
      rw [hr_eq, ← hlhs]
      exact hr_rpow
    · have hgt1 : 1 < r := lt_of_not_ge hr1
      have hinv_le1 : r⁻¹ ≤ 1 := (inv_le_one_of_one_le₀ hgt1.le)
      have hinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
      have hpow_le : ∀ t : Fin (τbar + 1), r⁻¹ ^ (t.1 + 1) ≤ r⁻¹ := fun t ↦ by
        calc r⁻¹ ^ (t.1 + 1) ≤ r⁻¹ ^ 1 := pow_le_pow_of_le_one hinv_nn hinv_le1 (Nat.succ_pos _)
          _ = r⁻¹ := pow_one _
      have hv₀_le : ∀ i, v₀ i ≤ r⁻¹ * (A_sum *ᵥ v₀) i := fun i ↦ by
        calc v₀ i = ∑ t : Fin (τbar + 1), r⁻¹ ^ (t.1 + 1) * (A t *ᵥ v₀) i := hv₀_eq i
          _ ≤ ∑ t : Fin (τbar + 1), r⁻¹ * (A t *ᵥ v₀) i :=
              Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hpow_le t) (hmul_nn t i)
          _ = r⁻¹ * ∑ t : Fin (τbar + 1), (A t *ᵥ v₀) i := (Finset.mul_sum _ _ _).symm
          _ = r⁻¹ * (A_sum *ᵥ v₀) i := by
              rw [Matrix.sum_mulVec]
              simp only [Finset.sum_apply]
      have hsmul_le : r • v₀ ≤ A_sum *ᵥ v₀ := fun i ↦ by
        have h := mul_le_mul_of_nonneg_left (hv₀_le i) hr_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at h
      have hr_le : r ≤ Matrix.perronRoot A_sum :=
        le_perronRoot_of_smul_le_mulVec hAsum_nn hv₀_nn hv₀_ne hsmul_le
      linarith

/-- Strict spectral radius contraction for augmented nonnegative block matrices:
if `perronRoot (∑ r, A r) < 1`, then `perronRoot (augMatrix A) < 1`. -/
theorem perronRoot_augMatrix_lt_one {n τbar : ℕ} [NeZero n]
    {A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ r i j, 0 ≤ A r i j)
    (hρ : Matrix.perronRoot (∑ r : Fin (τbar + 1), A r) < 1) :
    Matrix.perronRoot (augMatrix A) < 1 := by
  have hle := perronRoot_augMatrix_le_rpow hA hρ.le
  have hrpow : Matrix.perronRoot (∑ r : Fin (τbar + 1), A r) ^ ((1 : ℝ) / (τbar + 1)) < 1 :=
    Real.rpow_lt_one (Matrix.perronRoot_nonneg _) hρ (by positivity)
  exact hle.trans_lt hrpow

/-- Spectral radius preservation at `1`: if `perronRoot (∑ r, A r) = 1`, then
`perronRoot (augMatrix A) = 1`. -/
theorem perronRoot_augMatrix_eq_one {n τbar : ℕ} [NeZero n]
    {A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ r i j, 0 ≤ A r i j)
    (hρ : Matrix.perronRoot (∑ r : Fin (τbar + 1), A r) = 1) :
    Matrix.perronRoot (augMatrix A) = 1 := by
  set A_sum := ∑ r : Fin (τbar + 1), A r
  have hupper : Matrix.perronRoot (augMatrix A) ≤ 1 := by
    have h := perronRoot_augMatrix_le_rpow hA hρ.le
    rw [hρ, Real.one_rpow] at h
    exact h
  have hAsum_nn : ∀ i j, 0 ≤ A_sum i j := fun i j ↦ by
    dsimp [A_sum]; rw [Matrix.sum_apply]; exact Finset.sum_nonneg fun r _ ↦ hA r i j
  obtain ⟨r, hr_nn, hspec, w, hw_nn, hw_ne, hw_eq⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg hAsum_nn
  have hr_eq : r = 1 := by
    have hper : Matrix.perronRoot A_sum = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr_nn]
    linarith
  rw [hr_eq, one_smul] at hw_eq
  let v : Fin (τbar + 1) × Fin n → ℝ := fun a ↦
    ∑ s : Fin (τbar + 1), if a.1.1 ≤ s.1 then (A s *ᵥ w) a.2 else 0
  have hv_nn : 0 ≤ v := fun a ↦
    Finset.sum_nonneg fun s _ ↦ by
      split_ifs
      · exact Matrix.mulVec_nonneg (hA s) hw_nn a.2
      · exact le_rfl
  have hv0 : ∀ i, v (0, i) = w i := fun i ↦ by
    calc v (0, i) = ∑ s : Fin (τbar + 1), (A s *ᵥ w) i := by simp [v]
      _ = (A_sum *ᵥ w) i := by rw [Matrix.sum_mulVec]; simp [Finset.sum_apply]
      _ = w i := congrFun hw_eq i
  have hv_ne : v ≠ 0 := by
    intro hzero
    apply hw_ne
    ext i
    rw [← hv0 i, hzero, Pi.zero_apply, Pi.zero_apply]
  have hv_fix : augMatrix A *ᵥ v = (1 : ℝ) • v := by
    rw [one_smul]
    ext ⟨r, i⟩
    rcases Nat.lt_or_ge r.1 τbar with hr_lt | hr_ge
    · let r' : Fin τbar := ⟨r.1, hr_lt⟩
      have hr_eq : r = r'.castSucc := Fin.ext rfl
      rw [hr_eq, augMatrix_mulVec_apply_castSucc]
      have h0 : (fun j ↦ v (0, j)) = w := funext hv0
      rw [h0]
      simp only [v, Fin.val_succ, ← hr_eq]
      symm
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (τbar + 1))) _ (Finset.mem_univ r)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      congr 1
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (τbar + 1))) _ (Finset.mem_univ r)]
      have hnot_r : ¬ r'.1 + 1 ≤ r.1 := by dsimp [r']; omega
      simp only [hnot_r, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hne : s ≠ r := (Finset.mem_erase.mp hs).1
      by_cases hrs : r.1 ≤ s.1
      · have hlt : r.1 < s.1 := lt_of_le_of_ne hrs (fun h ↦ hne (Fin.ext h.symm))
        have hsucc : r'.1 + 1 ≤ s.1 := by dsimp [r']; omega
        simp only [hrs, hsucc, ↓reduceIte]
      · have hnot : ¬ r'.1 + 1 ≤ s.1 := by dsimp [r']; omega
        simp only [hrs, hnot, ↓reduceIte]
    · have hr_val : r.1 = τbar := by have hlt := Nat.lt_succ_iff.mp r.2; omega
      have hr_last : r = Fin.last τbar := Fin.ext (by simp [hr_val])
      subst hr_last
      rw [augMatrix_mulVec_apply_last]
      have h0 : (fun j ↦ v (0, j)) = w := funext hv0
      rw [h0]
      simp only [v, Fin.val_last]
      rw [Finset.sum_eq_single (Fin.last τbar)]
      · simp
      · intro s _ hs
        have hs_le : s.1 ≤ τbar := Nat.le_of_lt_succ s.2
        have hne : s.1 ≠ τbar := fun h ↦ hs (Fin.ext (by simpa using h))
        have hnot : ¬ τbar ≤ s.1 := by omega
        simp [hnot]
      · intro hmem; exact absurd (Finset.mem_univ (Fin.last τbar)) hmem
  have hlower : 1 ≤ Matrix.perronRoot (augMatrix A) :=
    le_perronRoot_of_smul_le_mulVec (augMatrix_nonneg hA) hv_nn hv_ne hv_fix.ge
  exact le_antisymm hupper hlower

/-- **Lemma 2 / Lemma 3** specialized to
`augConsensusMatrix C τ`: if `C` is entrywise nonnegative, `τ i j ≤ τbar`, and
`Matrix.perronRoot C ≤ 1`, then
`Matrix.perronRoot (augConsensusMatrix C τ) ≤ (Matrix.perronRoot C) ^ (1 / (τbar + 1))`. -/
theorem perronRoot_augConsensusMatrix_le_rpow {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) (hρ : Matrix.perronRoot C ≤ 1) :
    Matrix.perronRoot (augConsensusMatrix (τbar := τbar) C τ) ≤
      Matrix.perronRoot C ^ ((1 : ℝ) / (τbar + 1)) := by
  rw [augConsensusMatrix_def]
  have hsum : ∑ r : Fin (τbar + 1), delayBlock C τ r.1 = C := sum_delayBlock_eq C hτ
  have h := perronRoot_augMatrix_le_rpow (fun r i j ↦ delayBlock_nonneg hC τ r.1 i j)
    (by rwa [hsum])
  rwa [hsum] at h

/-- Strict spectral radius contraction (`Matrix.perronRoot (augConsensusMatrix C τ) < 1`) when
`Matrix.perronRoot C < 1`. -/
theorem perronRoot_augConsensusMatrix_lt_one {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) (hρ : Matrix.perronRoot C < 1) :
    Matrix.perronRoot (augConsensusMatrix (τbar := τbar) C τ) < 1 := by
  rw [augConsensusMatrix_def]
  have hsum : ∑ r : Fin (τbar + 1), delayBlock C τ r.1 = C := sum_delayBlock_eq C hτ
  exact perronRoot_augMatrix_lt_one (fun r i j ↦ delayBlock_nonneg hC τ r.1 i j)
    (by rwa [hsum])

/-- Spectral radius preservation at `1` (`Matrix.perronRoot (augConsensusMatrix C τ) = 1`) when
`Matrix.perronRoot C = 1`. -/
theorem perronRoot_augConsensusMatrix_eq_one {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) (hρ : Matrix.perronRoot C = 1) :
    Matrix.perronRoot (augConsensusMatrix (τbar := τbar) C τ) = 1 := by
  rw [augConsensusMatrix_def]
  have hsum : ∑ r : Fin (τbar + 1), delayBlock C τ r.1 = C := sum_delayBlock_eq C hτ
  exact perronRoot_augMatrix_eq_one (fun r i j ↦ delayBlock_nonneg hC τ r.1 i j)
    (by rwa [hsum])

/-- Communication digraph associated with weight matrix `C`: an arc `j → i` exists iff `0 < C i j`
(Section 2.1, Assumption 1). -/
def supportDigraph {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Digraph (Fin n) where
  Adj j i := 0 < C i j

/-- Adjacency characterization for `supportDigraph`. -/
@[simp, grind =]
theorem supportDigraph_adj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    (supportDigraph C).Adj j i ↔ 0 < C i j := Iff.rfl

/-- **Assumption 1 equivalence (Section 2.1):** for a column-stochastic matrix `C` on `Fin n`, `C`
is irreducible if and only if its communication digraph `supportDigraph C` is strongly connected.
-/
theorem isIrreducible_iff_supportDigraph_isStronglyConnected {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) :
    C.IsIrreducible ↔ (supportDigraph C).IsStronglyConnected := by
  have hCnn : ∀ i j, 0 ≤ C i j := fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hC
  rw [Matrix.isIrreducible_iff_forall_hasAccess hCnn,
    Digraph.isStronglyConnected_iff_forall_reflTransGen]
  constructor
  · intro hIrr j i
    obtain ⟨m, _, hm⟩ := hIrr i j
    have hpow : ∀ k (a b : Fin n), 0 < (C ^ k) a b →
        Relation.ReflTransGen (supportDigraph C).Adj b a := by
      intro k
      induction k with
      | zero =>
        intro a b h0
        by_cases hab : a = b
        · subst hab; exact Relation.ReflTransGen.refl
        · simp [hab] at h0
      | succ k ih =>
        intro a b h0
        rw [pow_succ, Matrix.mul_apply] at h0
        obtain ⟨l, _, hl⟩ := (Finset.sum_pos_iff_of_nonneg fun l _ ↦
          mul_nonneg (Matrix.pow_apply_nonneg hCnn k a l) (hCnn l b)).mp h0
        have hal : 0 < (C ^ k) a l := lt_of_le_of_ne (Matrix.pow_apply_nonneg hCnn k a l)
          fun h ↦ by simp [← h] at hl
        have hlb : 0 < C l b := lt_of_le_of_ne (hCnn l b) fun h ↦ by simp [← h] at hl
        exact Relation.ReflTransGen.head hlb (ih a l hal)
    exact hpow m i j hm
  · intro hSC i j
    have hstep : ∀ a b, Relation.ReflTransGen (supportDigraph C).Adj b a →
        ∃ m : ℕ, 0 < (C ^ m) a b := by
      intro a b hrt
      induction hrt with
      | refl => exact ⟨0, by simp⟩
      | @tail x y _ hxy ih =>
        obtain ⟨m, hm⟩ := ih
        refine ⟨m + 1, ?_⟩
        rw [pow_succ', Matrix.mul_apply]
        have hterm : 0 < C y x * (C ^ m) x b := mul_pos hxy hm
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (fun l _ ↦ mul_nonneg (hCnn y l) (Matrix.pow_apply_nonneg hCnn m l b))
          (Finset.mem_univ x))
    have hcol : ∃ k : Fin n, 0 < C k j := by
      have hsum : (0 : ℝ) < ∑ k : Fin n, C k j := by
        rw [Matrix.sum_col_of_mem_colStochastic hC j]; exact zero_lt_one
      obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ ↦ hCnn k j).mp hsum
      exact ⟨k, hk⟩
    obtain ⟨k, hkj⟩ := hcol
    obtain ⟨m, hm⟩ := hstep i k (hSC k i)
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    have hterm : 0 < (C ^ m) i k * C k j := mul_pos hm hkj
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun l _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hCnn m i l) (hCnn l j))
      (Finset.mem_univ k))

end SpectralRadiusAugmented

/-! ### 2. Uniformly strongly connected time-varying augmented products -/

section TimeVaryingBConnected

/-- Union support digraph of a matrix sequence `C` over the `B`-step window `[k, k + B)`. -/
def unionSupportDigraph {n : ℕ} (C : ℕ → Matrix (Fin n) (Fin n) ℝ) (k B : ℕ) :
    Digraph (Fin n) where
  Adj i j := ∃ t ∈ Finset.Ico k (k + B), 0 < C t i j

/-- Definitional unfolding of `unionSupportDigraph`. -/
theorem unionSupportDigraph_def {n : ℕ} (C : ℕ → Matrix (Fin n) (Fin n) ℝ) (k B : ℕ) :
    unionSupportDigraph C k B = ⟨fun i j ↦ ∃ t ∈ Finset.Ico k (k + B), 0 < C t i j⟩ := rfl

/-- Adjacency characterization for `unionSupportDigraph`. -/
@[simp, grind =]
theorem unionSupportDigraph_adj {n : ℕ} (C : ℕ → Matrix (Fin n) (Fin n) ℝ) (k B : ℕ)
    (i j : Fin n) :
    (unionSupportDigraph C k B).Adj i j ↔ ∃ t ∈ Finset.Ico k (k + B), 0 < C t i j := Iff.rfl

/-- Forward augmented matrix product `C̄_{k + m - 1} * ... * C̄_k` over `m` steps starting at `k`.
-/
noncomputable def augProduct {n τbar : ℕ} (C : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (τ : ℕ → Fin n → Fin n → ℕ) (k : ℕ) :
    ℕ → Matrix (Fin (τbar + 1) × Fin n) (Fin (τbar + 1) × Fin n) ℝ
  | 0 => 1
  | m + 1 => augConsensusMatrix (τbar := τbar) (C (k + m)) (τ (k + m)) * augProduct C τ k m

/-- Definitional unfolding of `augProduct`. -/
theorem augProduct_def {n τbar : ℕ} (C : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (τ : ℕ → Fin n → Fin n → ℕ) (k m : ℕ) :
    augProduct (τbar := τbar) C τ k m =
      match m with
      | 0 => 1
      | p + 1 => augConsensusMatrix (τbar := τbar) (C (k + p)) (τ (k + p)) *
          augProduct (τbar := τbar) C τ k p := by
  cases m <;> rfl

/-- Zero-length `augProduct` is the identity matrix. -/
@[simp, grind =]
theorem augProduct_zero {n τbar : ℕ} (C : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (τ : ℕ → Fin n → Fin n → ℕ) (k : ℕ) :
    augProduct (τbar := τbar) C τ k 0 = 1 := rfl

/-- Inductive step for `augProduct`. -/
@[simp, grind =]
theorem augProduct_succ {n τbar : ℕ} (C : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (τ : ℕ → Fin n → Fin n → ℕ) (k m : ℕ) :
    augProduct (τbar := τbar) C τ k (m + 1) =
      augConsensusMatrix (τbar := τbar) (C (k + m)) (τ (k + m)) *
        augProduct (τbar := τbar) C τ k m := rfl

/-- Cocycle decomposition `augProduct C τ k (m₁ + m₂) = augProduct C τ (k + m₁) m₂ * ...`. -/
theorem augProduct_add {n τbar : ℕ} (C : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (τ : ℕ → Fin n → Fin n → ℕ) (k m₁ m₂ : ℕ) :
    augProduct (τbar := τbar) C τ k (m₁ + m₂) =
      augProduct (τbar := τbar) C τ (k + m₁) m₂ * augProduct (τbar := τbar) C τ k m₁ := by
  induction m₂ with
  | zero => simp
  | succ m₂ ih =>
    rw [← Nat.add_assoc, augProduct_succ, ih, augProduct_succ, Matrix.mul_assoc,
      Nat.add_assoc k m₁ m₂]

/-- Entrywise nonnegativity of `augProduct` when each `C t` is entrywise nonnegative. -/
theorem augProduct_nonneg {n τbar : ℕ} {C : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ t i j, 0 ≤ C t i j) (τ : ℕ → Fin n → Fin n → ℕ) (k m : ℕ)
    (a b : Fin (τbar + 1) × Fin n) :
    0 ≤ augProduct (τbar := τbar) C τ k m a b := by
  induction m generalizing a b with
  | zero => by_cases hab : a = b <;> simp [hab]
  | succ m ih =>
    rw [augProduct_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg (augConsensusMatrix_nonneg (hC (k + m)) (τ (k + m)) a x) (ih x b)

/-- Every finite-horizon `augProduct` is column-stochastic when each `C t` is column-stochastic
with delays bounded by `τbar`. -/
theorem augProduct_mem_colStochastic {n τbar : ℕ} {C : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ t, C t ∈ Matrix.colStochastic ℝ (Fin n)) {τ : ℕ → Fin n → Fin n → ℕ}
    (hτ : ∀ t i j, τ t i j ≤ τbar) (k m : ℕ) :
    augProduct (τbar := τbar) C τ k m ∈ Matrix.colStochastic ℝ (Fin (τbar + 1) × Fin n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [augProduct_succ]
    exact Submonoid.mul_mem _
      (augConsensusMatrix_mem_colStochastic (hC (k + m)) (hτ (k + m))) ih

/-- The transpose of `augProduct` is row-stochastic. -/
theorem transpose_augProduct_mem_rowStochastic {n τbar : ℕ} {C : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ t, C t ∈ Matrix.colStochastic ℝ (Fin n)) {τ : ℕ → Fin n → Fin n → ℕ}
    (hτ : ∀ t i j, τ t i j ≤ τbar) (k m : ℕ) :
    (augProduct (τbar := τbar) C τ k m)ᵀ ∈ Matrix.rowStochastic ℝ (Fin (τbar + 1) × Fin n) :=
  Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr
    (augProduct_mem_colStochastic hC hτ k m)

private lemma le_transpose_augProduct_add {n τbar : ℕ}
    {C : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ → Fin n → Fin n → ℕ}
    (hnn : ∀ t i j, 0 ≤ C t i j) {k m₁ m₂ : ℕ}
    {a x b : Fin (τbar + 1) × Fin n} {c₁ c₂ : ℝ}
    (hc₂ : 0 ≤ c₂)
    (h1 : c₁ ≤ (augProduct (τbar := τbar) C τ k m₁)ᵀ a x)
    (h2 : c₂ ≤ (augProduct (τbar := τbar) C τ (k + m₁) m₂)ᵀ x b) :
    c₁ * c₂ ≤ (augProduct (τbar := τbar) C τ k (m₁ + m₂))ᵀ a b := by
  rw [augProduct_add, Matrix.transpose_mul, Matrix.mul_apply]
  have hterm : c₁ * c₂ ≤ (augProduct (τbar := τbar) C τ k m₁)ᵀ a x *
      (augProduct (τbar := τbar) C τ (k + m₁) m₂)ᵀ x b :=
    mul_le_mul h1 h2 hc₂ (augProduct_nonneg hnn τ k m₁ x a)
  have hsum := Finset.single_le_sum
    (f := fun y ↦ (augProduct (τbar := τbar) C τ k m₁)ᵀ a y *
      (augProduct (τbar := τbar) C τ (k + m₁) m₂)ᵀ y b)
    (fun y _ ↦ mul_nonneg (augProduct_nonneg hnn τ k m₁ y a)
      (augProduct_nonneg hnn τ (k + m₁) m₂ b y))
    (Finset.mem_univ x)
  exact hterm.trans hsum

private lemma le_transpose_augProduct_stay {n τbar : ℕ}
    {C : ℕ → Matrix (Fin n) (Fin n) ℝ} (hnn : ∀ t i j, 0 ≤ C t i j)
    {τ : ℕ → Fin n → Fin n → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ_diag : ∀ t i, δ ≤ delayBlock (C t) (τ t) 0 i i) (i : Fin n) (k m : ℕ) :
    δ ^ m ≤ (augProduct (τbar := τbar) C τ k m)ᵀ (0, i) (0, i) := by
  induction m generalizing k with
  | zero => simp [pow_zero]
  | succ m ih =>
    rw [show m + 1 = 1 + m by omega, pow_add, pow_one]
    refine le_transpose_augProduct_add hnn (pow_nonneg hδ m) ?_ (ih (k + 1))
    simpa [augProduct_succ, augConsensusMatrix_apply] using hδ_diag k i

private lemma one_le_transpose_augProduct_shift {n τbar : ℕ}
    {C : ℕ → Matrix (Fin n) (Fin n) ℝ} (hnn : ∀ t i j, 0 ≤ C t i j)
    (τ : ℕ → Fin n → Fin n → ℕ) (i : Fin n) :
    ∀ (d : ℕ) (k : ℕ) (r : Fin (τbar + 1)), r.1 = d →
      1 ≤ (augProduct (τbar := τbar) C τ k d)ᵀ (r, i) (0, i) := by
  intro d
  induction d with
  | zero =>
    intro k r hr
    have hr0 : r = 0 := Fin.ext hr
    subst hr0
    simp
  | succ d ih =>
    intro k r hr
    let r' : Fin (τbar + 1) := ⟨d, by omega⟩
    rw [show d + 1 = 1 + d by omega, ← one_mul (1 : ℝ)]
    refine le_transpose_augProduct_add hnn zero_le_one ?_ (ih (k + 1) r' rfl)
    have hstep : r.1 = r'.1 + 1 := by dsimp [r']; omega
    simp [augProduct_succ, augConsensusMatrix_apply, hstep]

private lemma le_transpose_augProduct_tauBar_to_zero {n τbar : ℕ}
    {C : ℕ → Matrix (Fin n) (Fin n) ℝ} (hnn : ∀ t i j, 0 ≤ C t i j)
    {τ : ℕ → Fin n → Fin n → ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_diag : ∀ t i, δ ≤ delayBlock (C t) (τ t) 0 i i)
    (k : ℕ) (a : Fin (τbar + 1) × Fin n) :
    δ ^ τbar ≤ (augProduct (τbar := τbar) C τ k τbar)ᵀ a (0, a.2) := by
  rcases a with ⟨r, i⟩
  have hr_le : r.1 ≤ τbar := Nat.le_of_lt_succ r.2
  have h1 : (1 : ℝ) ≤ (augProduct (τbar := τbar) C τ k r.1)ᵀ (r, i) (0, i) :=
    one_le_transpose_augProduct_shift hnn τ i r.1 k r rfl
  have h2 : δ ^ (τbar - r.1) ≤
      (augProduct (τbar := τbar) C τ (k + r.1) (τbar - r.1))ᵀ (0, i) (0, i) :=
    le_transpose_augProduct_stay hnn hδ0.le hδ_diag i (k + r.1) (τbar - r.1)
  have hcomb := le_transpose_augProduct_add hnn (pow_nonneg hδ0.le _) h1 h2
  have hlen : (augProduct (τbar := τbar) C τ k (r.1 + (τbar - r.1)))ᵀ (r, i) (0, i) =
      (augProduct (τbar := τbar) C τ k τbar)ᵀ (r, i) (0, i) := by
    rw [show r.1 + (τbar - r.1) = τbar by omega]
  rw [hlen] at hcomb
  have hδ_pow : δ ^ τbar ≤ 1 * δ ^ (τbar - r.1) := by
    rw [one_mul]
    exact pow_le_pow_of_le_one hδ0.le hδ1 (by omega)
  exact hδ_pow.trans hcomb

private lemma le_transpose_augProduct_window_step {n τbar B : ℕ}
    {C : ℕ → Matrix (Fin n) (Fin n) ℝ} (hnn : ∀ t i j, 0 ≤ C t i j)
    {τ : ℕ → Fin n → Fin n → ℕ} (hτ : ∀ t i j, τ t i j ≤ τbar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_nz : ∀ t i j, 0 < C t i j → δ ≤ C t i j)
    (hδ_diag : ∀ t i, δ ≤ delayBlock (C t) (τ t) 0 i i)
    {k₁ t : ℕ} (ht : t ∈ Finset.Ico k₁ (k₁ + B)) {u v : Fin n} (hCuv : 0 < C t v u) :
    δ ^ (B + τbar) ≤ (augProduct (τbar := τbar) C τ k₁ (B + τbar))ᵀ (0, u) (0, v) := by
  rw [Finset.mem_Ico] at ht
  let m₀ : ℕ := t - k₁
  let s : ℕ := τ t v u
  have hs_le : s ≤ τbar := hτ t v u
  have hsum_le : m₀ + (1 + s) ≤ B + τbar := by dsimp [m₀, s]; omega
  let m₁ : ℕ := (B + τbar) - (m₀ + (1 + s))
  let sfin : Fin (τbar + 1) := ⟨s, Nat.lt_succ_of_le hs_le⟩
  have hseg1 : δ ^ m₀ ≤ (augProduct (τbar := τbar) C τ k₁ m₀)ᵀ (0, u) (0, u) :=
    le_transpose_augProduct_stay hnn hδ0.le hδ_diag u k₁ m₀
  have hseg2 : δ ≤ (augProduct (τbar := τbar) C τ (k₁ + m₀) 1)ᵀ (0, u) (sfin, v) := by
    have ht_eq : k₁ + m₀ = t := by dsimp [m₀]; omega
    rw [ht_eq]
    simpa [augProduct_succ, augConsensusMatrix_apply, delayBlock_apply, sfin, s] using
      hδ_nz t v u hCuv
  have hseg3 : (1 : ℝ) ≤ (augProduct (τbar := τbar) C τ (k₁ + m₀ + 1) s)ᵀ (sfin, v) (0, v) :=
    one_le_transpose_augProduct_shift hnn τ v s (k₁ + m₀ + 1) sfin rfl
  have hseg4 : δ ^ m₁ ≤
      (augProduct (τbar := τbar) C τ (k₁ + (m₀ + (1 + s))) m₁)ᵀ (0, v) (0, v) :=
    le_transpose_augProduct_stay hnn hδ0.le hδ_diag v _ m₁
  have h23 : δ * 1 ≤
      (augProduct (τbar := τbar) C τ (k₁ + m₀) (1 + s))ᵀ (0, u) (0, v) :=
    le_transpose_augProduct_add hnn zero_le_one hseg2 (by simpa [Nat.add_assoc] using hseg3)
  have h123 : δ ^ m₀ * (δ * 1) ≤
      (augProduct (τbar := τbar) C τ k₁ (m₀ + (1 + s)))ᵀ (0, u) (0, v) :=
    le_transpose_augProduct_add hnn (mul_nonneg hδ0.le zero_le_one) hseg1 h23
  have h1234 : (δ ^ m₀ * (δ * 1)) * δ ^ m₁ ≤
      (augProduct (τbar := τbar) C τ k₁ ((m₀ + (1 + s)) + m₁))ᵀ (0, u) (0, v) :=
    le_transpose_augProduct_add hnn (pow_nonneg hδ0.le _) h123 hseg4
  have hm_eq : (m₀ + (1 + s)) + m₁ = B + τbar := by dsimp [m₁]; omega
  rw [hm_eq] at h1234
  have hpow_le : δ ^ (B + τbar) ≤ (δ ^ m₀ * (δ * 1)) * δ ^ m₁ := by
    have heq : (δ ^ m₀ * (δ * 1)) * δ ^ m₁ = δ ^ (m₀ + 1 + m₁) := by
      rw [mul_one, pow_add, pow_add, pow_one]
    rw [heq]
    exact pow_le_pow_of_le_one hδ0.le hδ1 (by dsimp [m₁]; omega)
  exact hpow_le.trans h1234

private lemma delta_le_one_of_colStochastic {n : ℕ} [NeZero n]
    {C : ℕ → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ t, C t ∈ Matrix.colStochastic ℝ (Fin n))
    {τ : ℕ → Fin n → Fin n → ℕ} {δ : ℝ}
    (hδ_diag : ∀ t i, δ ≤ delayBlock (C t) (τ t) 0 i i) : δ ≤ 1 := by
  have h0 := hδ_diag 0 0
  have h1 := delayBlock_le_of_nonneg (C := C 0)
    (fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic (hC 0)) (τ 0) 0 0 0
  have h2 := Matrix.le_one_of_mem_colStochastic (hC 0) (i := (0 : Fin n)) (j := (0 : Fin n))
  linarith

/-- Over a window of length `M := τbar + n * (B + τbar)`, every transposed augmented product
`(augProduct C τ k M)ᵀ` has column `(0, 0)` bounded below by `δ ^ M > 0`. -/
theorem le_transpose_augProduct_window {n τbar B : ℕ} [NeZero n]
    {C : ℕ → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ t, C t ∈ Matrix.colStochastic ℝ (Fin n))
    {τ : ℕ → Fin n → Fin n → ℕ} (hτ : ∀ t i j, τ t i j ≤ τbar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_nz : ∀ t i j, 0 < C t i j → δ ≤ C t i j)
    (hδ_diag : ∀ t i, δ ≤ delayBlock (C t) (τ t) 0 i i)
    (hconn : ∀ t, (unionSupportDigraph C t B).IsStronglyConnected) (k : ℕ) :
    ∀ a : Fin (τbar + 1) × Fin n,
      δ ^ (τbar + n * (B + τbar)) ≤
        (augProduct (τbar := τbar) C τ k (τbar + n * (B + τbar)))ᵀ a (0, 0) := by
  have hnn : ∀ t i j, 0 ≤ C t i j := fun t _ _ ↦ Matrix.nonneg_of_mem_colStochastic (hC t)
  have hδ1 : δ ≤ 1 := delta_le_one_of_colStochastic hC hδ_diag
  have hreach : ∀ (k₀ : ℕ) (j : Fin n) (d : ℕ),
      ∃ S : Finset (Fin n), min (d + 1) n ≤ S.card ∧
        ∀ u ∈ S, δ ^ (d * (B + τbar)) ≤
          (augProduct (τbar := τbar) C τ k₀ (d * (B + τbar)))ᵀ (0, j) (0, u) := by
    intro k₀ j d
    induction d with
    | zero =>
      refine ⟨{j}, by simp, fun u hu ↦ ?_⟩
      rw [Finset.mem_singleton] at hu
      subst hu
      simp [pow_zero]
    | succ d ih =>
      obtain ⟨S, hS_card, hS_le⟩ := ih
      let k₁ := k₀ + d * (B + τbar)
      by_cases hfull : S = Finset.univ
      · refine ⟨Finset.univ, by simp, fun u _ ↦ ?_⟩
        rw [Nat.succ_mul, pow_add]
        have hstay := le_transpose_augProduct_stay (τbar := τbar) hnn hδ0.le hδ_diag u k₁ (B + τbar)
        exact le_transpose_augProduct_add hnn (pow_nonneg hδ0.le _)
          (hS_le u (hfull ▸ Finset.mem_univ u)) hstay
      · have hne : (S : Set (Fin n)).Nonempty := by
          have hpos : 0 < S.card := lt_of_lt_of_le
            (lt_min (Nat.succ_pos d) (Nat.pos_of_ne_zero (NeZero.ne n))) hS_card
          exact Finset.card_pos.mp hpos
        have hne_univ : (S : Set (Fin n)) ≠ Set.univ := by
          intro hce
          apply hfull
          ext u
          simp only [Finset.mem_univ, iff_true]
          have hu : u ∈ (Set.univ : Set (Fin n)) := Set.mem_univ u
          rw [← hce] at hu
          exact hu
        have hrev : (unionSupportDigraph C k₁ B).reverse.IsStronglyConnected :=
          (hconn k₁).reverse
        obtain ⟨u, huS, v, hvS, hadj⟩ := hrev.exists_adj_mem_notMem hne hne_univ
        obtain ⟨t, ht, hCvu⟩ := (unionSupportDigraph_adj C k₁ B v u).mp hadj
        have hv_reach : δ ^ ((d + 1) * (B + τbar)) ≤
            (augProduct (τbar := τbar) C τ k₀ ((d + 1) * (B + τbar)))ᵀ (0, j) (0, v) := by
          rw [Nat.succ_mul, pow_add]
          exact le_transpose_augProduct_add hnn (pow_nonneg hδ0.le _)
            (hS_le u huS)
            (le_transpose_augProduct_window_step hnn hτ hδ0 hδ1 hδ_nz hδ_diag ht hCvu)
        refine ⟨insert v S, ?_, fun w hw ↦ ?_⟩
        · rw [Finset.card_insert_of_notMem (show v ∉ S from hvS)]
          omega
        · rcases Finset.mem_insert.mp hw with rfl | hwS
          · exact hv_reach
          · rw [Nat.succ_mul, pow_add]
            exact le_transpose_augProduct_add hnn (pow_nonneg hδ0.le _)
              (hS_le w hwS)
              (le_transpose_augProduct_stay (τbar := τbar) hnn hδ0.le hδ_diag w k₁ (B + τbar))
  intro a
  obtain ⟨S, hS_card, hS_le⟩ := hreach (k + τbar) a.2 n
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by
    rw [Fintype.card_fin]
    have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    omega)
  have h0_mem : (0 : Fin n) ∈ S := hS_univ ▸ Finset.mem_univ 0
  rw [pow_add]
  exact le_transpose_augProduct_add hnn (pow_nonneg hδ0.le _)
    (le_transpose_augProduct_tauBar_to_zero hnn hδ0 hδ1 hδ_diag k a) (hS_le 0 h0_mem)

/-- Dobrushin contraction coefficient of `(augProduct C τ k M)ᵀ` over a full connectivity window
`M := τbar + n * (B + τbar)`. -/
theorem dobrushinCoeff_transpose_augProduct_le {n τbar B : ℕ} [NeZero n]
    {C : ℕ → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ t, C t ∈ Matrix.colStochastic ℝ (Fin n))
    {τ : ℕ → Fin n → Fin n → ℕ} (hτ : ∀ t i j, τ t i j ≤ τbar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_nz : ∀ t i j, 0 < C t i j → δ ≤ C t i j)
    (hδ_diag : ∀ t i, δ ≤ delayBlock (C t) (τ t) 0 i i)
    (hconn : ∀ t, (unionSupportDigraph C t B).IsStronglyConnected) (k : ℕ) :
    Matrix.dobrushinCoeff (augProduct (τbar := τbar) C τ k (τbar + n * (B + τbar)))ᵀ ≤
      1 - δ ^ (τbar + n * (B + τbar)) := by
  let M := τbar + n * (B + τbar)
  have hnn : ∀ t i j, 0 ≤ C t i j := fun t _ _ ↦ Matrix.nonneg_of_mem_colStochastic (hC t)
  have hcol := le_transpose_augProduct_window hC hτ hδ0 hδ_nz hδ_diag hconn k
  rw [Matrix.dobrushinCoeff_eq_sup']
  refine Finset.sup'_le _ _ fun ⟨a₁, a₂⟩ _ ↦ ?_
  have hmin : δ ^ M ≤
      ∑ b : Fin (τbar + 1) × Fin n,
        min ((augProduct (τbar := τbar) C τ k M)ᵀ a₁ b)
          ((augProduct (τbar := τbar) C τ k M)ᵀ a₂ b) := by
    have h0 : δ ^ M ≤ min ((augProduct (τbar := τbar) C τ k M)ᵀ a₁ (0, 0))
        ((augProduct (τbar := τbar) C τ k M)ᵀ a₂ (0, 0)) := le_min (hcol a₁) (hcol a₂)
    have hle := Finset.single_le_sum
      (f := fun b : Fin (τbar + 1) × Fin n ↦
        min ((augProduct (τbar := τbar) C τ k M)ᵀ a₁ b)
          ((augProduct (τbar := τbar) C τ k M)ᵀ a₂ b))
      (fun b _ ↦ le_min (augProduct_nonneg hnn τ k M b a₁)
        (augProduct_nonneg hnn τ k M b a₂))
      (Finset.mem_univ ((0, 0) : Fin (τbar + 1) × Fin n))
    exact h0.trans hle
  linarith

/-- Quantitative geometric decay of `spanSeminorm ((augProduct C τ k N)ᵀ *ᵥ u)` under uniform
`B`-connectivity. -/
theorem spanSeminorm_transpose_augProduct_mulVec_le {n τbar B : ℕ} [NeZero n] (hB : 0 < B)
    {C : ℕ → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ t, C t ∈ Matrix.colStochastic ℝ (Fin n))
    {τ : ℕ → Fin n → Fin n → ℕ} (hτ : ∀ t i j, τ t i j ≤ τbar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_nz : ∀ t i j, 0 < C t i j → δ ≤ C t i j)
    (hδ_diag : ∀ t i, δ ≤ delayBlock (C t) (τ t) 0 i i)
    (hconn : ∀ t, (unionSupportDigraph C t B).IsStronglyConnected)
    (k N : ℕ) (u : Fin (τbar + 1) × Fin n → ℝ) :
    Matrix.spanSeminorm ((augProduct (τbar := τbar) C τ k N)ᵀ *ᵥ u) ≤
      (1 - δ ^ (τbar + n * (B + τbar))) ^ (N / (τbar + n * (B + τbar))) *
        Matrix.spanSeminorm u := by
  let M := τbar + n * (B + τbar)
  have hM_pos : 0 < M := Nat.add_pos_right _ (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n))
    (Nat.add_pos_left hB _))
  have hδ1 : δ ≤ 1 := delta_le_one_of_colStochastic hC hδ_diag
  have hq_nn : 0 ≤ 1 - δ ^ M := sub_nonneg.mpr (pow_le_one₀ hδ0.le hδ1)
  have hdiv : ∀ (q k₀ r : ℕ), r < M →
      Matrix.spanSeminorm ((augProduct (τbar := τbar) C τ k₀ (q * M + r))ᵀ *ᵥ u) ≤
        (1 - δ ^ M) ^ q * Matrix.spanSeminorm u := by
    intro q
    induction q with
    | zero =>
      intro k₀ r _
      rw [zero_mul, zero_add, pow_zero, one_mul]
      have hrow := transpose_augProduct_mem_rowStochastic (τbar := τbar) hC hτ k₀ r
      exact (Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul hrow u).trans
        (mul_le_of_le_one_left (Matrix.spanSeminorm_nonneg u) (Matrix.dobrushinCoeff_le_one hrow))
    | succ q ih =>
      intro k₀ r hr
      rw [Nat.succ_mul, show q * M + M + r = M + (q * M + r) by omega, augProduct_add,
        Matrix.transpose_mul, ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
      let v := (augProduct (τbar := τbar) C τ (k₀ + M) (q * M + r))ᵀ *ᵥ u
      have hrowM := transpose_augProduct_mem_rowStochastic (τbar := τbar) hC hτ k₀ M
      have hdob := dobrushinCoeff_transpose_augProduct_le hC hτ hδ0 hδ_nz hδ_diag hconn k₀
      have hstep : Matrix.spanSeminorm ((augProduct (τbar := τbar) C τ k₀ M)ᵀ *ᵥ v) ≤
          (1 - δ ^ M) * Matrix.spanSeminorm v :=
        (Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul hrowM v).trans
          (mul_le_mul_of_nonneg_right hdob (Matrix.spanSeminorm_nonneg v))
      have htail : Matrix.spanSeminorm v ≤ (1 - δ ^ M) ^ q * Matrix.spanSeminorm u :=
        ih (k₀ + M) r hr
      exact hstep.trans (mul_le_mul_of_nonneg_left htail hq_nn)
  have hdecomp : N / M * M + N % M = N := Nat.div_add_mod' N M
  simpa only [hdecomp] using hdiv (N / M) k (N % M) (Nat.mod_lt N hM_pos)

/-- Weak ergodicity under uniform `B`-strong connectivity: the span seminorm of
`(augProduct C τ k N)ᵀ *ᵥ u` converges to `0` exponentially as `N → ∞`. -/
theorem tendsto_spanSeminorm_bConnected_augProduct {n τbar B : ℕ} [NeZero n] (hB : 0 < B)
    {C : ℕ → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ t, C t ∈ Matrix.colStochastic ℝ (Fin n))
    {τ : ℕ → Fin n → Fin n → ℕ} (hτ : ∀ t i j, τ t i j ≤ τbar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_nz : ∀ t i j, 0 < C t i j → δ ≤ C t i j)
    (hδ_diag : ∀ t i, δ ≤ delayBlock (C t) (τ t) 0 i i)
    (hconn : ∀ t, (unionSupportDigraph C t B).IsStronglyConnected)
    (k : ℕ) (u : Fin (τbar + 1) × Fin n → ℝ) :
    Tendsto (fun N : ℕ ↦ Matrix.spanSeminorm ((augProduct (τbar := τbar) C τ k N)ᵀ *ᵥ u))
      atTop (𝓝 0) := by
  let M := τbar + n * (B + τbar)
  have hM_pos : 0 < M := Nat.add_pos_right _ (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n))
    (Nat.add_pos_left hB _))
  have hδ1 : δ ≤ 1 := delta_le_one_of_colStochastic hC hδ_diag
  have hq0 : 0 ≤ 1 - δ ^ M := sub_nonneg.mpr (pow_le_one₀ hδ0.le hδ1)
  have hq1 : 1 - δ ^ M < 1 := sub_lt_self _ (pow_pos hδ0 M)
  have hdiv_tendsto : Tendsto (fun N : ℕ ↦ N / M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨K * M, fun N hN ↦ (Nat.le_div_iff_mul_le hM_pos).mpr hN⟩
  have hrhs : Tendsto (fun N : ℕ ↦ (1 - δ ^ M) ^ (N / M) * Matrix.spanSeminorm u)
      atTop (𝓝 0) := by
    simpa [zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hdiv_tendsto).mul_const
        (Matrix.spanSeminorm u)
  exact squeeze_zero (fun _ ↦ Matrix.spanSeminorm_nonneg _)
    (fun N ↦ spanSeminorm_transpose_augProduct_mulVec_le hB hC hτ hδ0 hδ_nz hδ_diag hconn k N u)
    hrhs

/-- Entrywise column-oscillation bound for `augProduct` under uniform `B`-strong connectivity. -/
theorem augProduct_entry_osc_le {n τbar B : ℕ} [NeZero n] (hB : 0 < B)
    {C : ℕ → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ t, C t ∈ Matrix.colStochastic ℝ (Fin n))
    {τ : ℕ → Fin n → Fin n → ℕ} (hτ : ∀ t i j, τ t i j ≤ τbar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_nz : ∀ t i j, 0 < C t i j → δ ≤ C t i j)
    (hδ_diag : ∀ t i, δ ≤ delayBlock (C t) (τ t) 0 i i)
    (hconn : ∀ t, (unionSupportDigraph C t B).IsStronglyConnected)
    (k N : ℕ) (a b b' : Fin (τbar + 1) × Fin n) :
    |(augProduct (τbar := τbar) C τ k N) a b - (augProduct (τbar := τbar) C τ k N) a b'| ≤
      (1 - δ ^ (τbar + n * (B + τbar))) ^ (N / (τbar + n * (B + τbar))) := by
  classical
  let e : Fin (τbar + 1) × Fin n → ℝ := Pi.single a 1
  have he_span : Matrix.spanSeminorm e ≤ 1 :=
    Matrix.spanSeminorm_le_iff.mpr fun x y ↦ by
      have hx : e x ≤ 1 := by
        dsimp [e]; by_cases h : x = a <;> simp [h]
      have hy : 0 ≤ e y := by
        dsimp [e]; by_cases h : y = a <;> simp [h]
      linarith
  have heval : ∀ c, ((augProduct (τbar := τbar) C τ k N)ᵀ *ᵥ e) c =
      (augProduct (τbar := τbar) C τ k N) a c := fun c ↦ by
    rw [Matrix.mulVec, dotProduct]
    dsimp [e]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [hx]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  have h1 : |((augProduct (τbar := τbar) C τ k N)ᵀ *ᵥ e) b -
      ((augProduct (τbar := τbar) C τ k N)ᵀ *ᵥ e) b'| ≤
      Matrix.spanSeminorm ((augProduct (τbar := τbar) C τ k N)ᵀ *ᵥ e) :=
    Matrix.abs_sub_le_spanSeminorm _ b b'
  rw [heval b, heval b'] at h1
  have h2 := spanSeminorm_transpose_augProduct_mulVec_le hB hC hτ hδ0 hδ_nz hδ_diag hconn k N e
  have hq_nn : 0 ≤ (1 - δ ^ (τbar + n * (B + τbar))) ^ (N / (τbar + n * (B + τbar))) :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hδ0.le (delta_le_one_of_colStochastic hC hδ_diag))) _
  exact h1.trans (h2.trans (mul_le_of_le_one_right hq_nn he_span))

end TimeVaryingBConnected

end Papers.arxiv_2510_02889
