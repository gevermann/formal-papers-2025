module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Papers.arxiv_2511_01058.FiberComparison

import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2511_01058.DoubleCosetBounds

/-!
# Exact Kernel and Small-Prime Spectral Counterexample for `k = 1`

This module formalizes the exact double-coset counts, stationary distribution, and transition
kernel for the Sylow--Burnside process when `k = 1` (Section 5.1 and
Appendix B of Howes, `arXiv:2511.01058v1`), defines the double-coset partition vectors and putative
eigenvalues from `Table 1`, and verifies the `p = 3` counterexample showing
that the eigendecomposition claims require `5 ≤ p`.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `kOneCountSmall` (`n₁ = p - 1`), `kOneCountLarge` (`n₂ = ((p - 1)! - (p - 1)) / p`),
  `doubleCosetCount_one_one`, `doubleCosetCount_one_two_mul`, `doubleCosetCount_one_two`,
  `totalDoubleCosetCount_one`, `sylow_doubleCosetCount_one_one`, `sylow_doubleCosetCount_one_two`,
  `sylow_totalDoubleCosetCount_one`, `kOneCountLarge_pos`.
* `card_doubleCoset_k_one_eq_or`, `sylowBurnsideStatDist_k_one_of_card_eq_p`,
  `sylowBurnsideStatDist_k_one_of_card_eq_sq`.
* `sylowBurnsideMatrix_k_one_eq`, `sylowBurnsideMatrix_k_one_of_card_eq_sq`,
  `sylowBurnsideMatrix_k_one_of_mem`, `sylowBurnsideMatrix_k_one_of_notMem`.
* `kOneEigValTwo`, `kOneEigValThree`, `SmallCosetQuot`, `smallCosetFinset`, `smallFiberFinset`,
  `largeFiberFinset`, `kOneRightVecThree`, `kOneLeftVecThree`.
* `kOne_eigendecomp_three_counterexample`: verified `p = 3, k = 1` counterexample for
  `table:eigens`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* Section 5.1 (lines 707–713): `kOneCountSmall`, `kOneCountLarge`, `sylowBurnsideStatDist_k_one_*`.
* Appendix B, `\label{lem:P_k_eq_1}` (lines 1063–1093): `sylowBurnsideMatrix_k_one_eq`.
* Appendix B, `\label{table:eigens}` (lines 1099–1115): boundary analysis `p = 3` in
  `kOne_eigendecomp_three_counterexample` (recorded in `README.md#formalization-notes`).

## Formalization Notes

* `\label{lem:eigendecomp}` / `\label{table:eigens}` and `\label{lem:powers-of-P}` require `5 ≤ p`;
  at `p = 3, k = 1`, `n₂ = 0`, `λ₃ = 0`, `(1 / n₁) 1_A` is a `1`-eigenvector, and
  `dim ker(P) = 4 ≠ 3! - 3` (`kOne_eigendecomp_three_counterexample`).
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise

namespace Papers.arxiv_2511_01058

/-! ### 1. Exact double-coset counts and stationary distribution for `k = 1` -/

section KOneCounts

/-- Number `n₁ = p - 1` of Sylow `p`-double cosets of size `p` in `S_p` (`k = 1`). -/
def kOneCountSmall (p : ℕ) : ℕ := p - 1

theorem kOneCountSmall_def (p : ℕ) : kOneCountSmall p = p - 1 := rfl

/-- Number `n₂ = ((p - 1)! - (p - 1)) / p` of Sylow `p`-double cosets of size `p²` in `S_p`. -/
def kOneCountLarge (p : ℕ) : ℕ := (Nat.factorial (p - 1) - (p - 1)) / p

theorem kOneCountLarge_def (p : ℕ) :
    kOneCountLarge p = (Nat.factorial (p - 1) - (p - 1)) / p := rfl

variable (p : ℕ)

/-- For prime `p` and `k = 1`, `f(1; 1) = n₁ = p - 1`. -/
theorem doubleCosetCount_one_one [hp : Fact p.Prime] :
    doubleCosetCount p 1 1 = kOneCountSmall p := by
  have hsum := pow_mul_doubleCosetCount_eq_sum p 1 (a := 1) le_rfl (by omega)
  rw [show Finset.Icc (2 * 1 - 1) 1 = {1} by decide, Finset.sum_singleton] at hsum
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one, numCosetsTerm_def, Nat.zero_mul,
    Nat.factorial_zero, Nat.factorial_one, Nat.choose_self, one_pow, mul_one] at hsum
  exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by exact_mod_cast hsum)

/-- For prime `p`, `p * f(2; 1) = (p - 1)! - (p - 1)`. -/
theorem doubleCosetCount_one_two_mul [hp : Fact p.Prime] :
    p * doubleCosetCount p 1 2 = Nat.factorial (p - 1) - (p - 1) := by
  have hsum := pow_mul_doubleCosetCount_eq_sum p 1 (a := 2) (by omega) le_rfl
  rw [show Finset.Icc (2 * 1 - 2) 1 = {0, 1} by decide, Finset.sum_pair (by decide)] at hsum
  simp only [Nat.sub_self, Nat.sub_zero, pow_zero, one_mul, pow_one,
    show (-1 : ℤ) ^ 1 = -1 by decide, numCosetsTerm_def, Nat.zero_mul, Nat.factorial_zero,
    Nat.factorial_one, Nat.choose_zero_right, Nat.choose_self, one_pow, mul_one] at hsum
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hfac : Nat.factorial p = p * Nat.factorial (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ, Nat.sub_add_cancel hp1]
  have hle : p - 1 ≤ Nat.factorial (p - 1) := Nat.self_le_factorial (p - 1)
  have hz : ((p * doubleCosetCount p 1 2 : ℕ) : ℤ) =
      ((Nat.factorial (p - 1) - (p - 1) : ℕ) : ℤ) :=
    Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hp.out.ne_zero) (by
      calc (p : ℤ) * ((p * doubleCosetCount p 1 2 : ℕ) : ℤ)
          = (p ^ 2 : ℤ) * (doubleCosetCount p 1 2 : ℤ) := by push_cast; ring
        _ = (Nat.factorial p : ℤ) + (-1 : ℤ) * ((p * (p - 1) : ℕ) : ℤ) := hsum
        _ = (p : ℤ) * ((Nat.factorial (p - 1) : ℤ) - ((p - 1 : ℕ) : ℤ)) := by
              rw [hfac, Nat.cast_mul, Nat.cast_mul]; ring
        _ = (p : ℤ) * ((Nat.factorial (p - 1) - (p - 1) : ℕ) : ℤ) := by rw [Nat.cast_sub hle])
  exact_mod_cast hz

/-- For prime `p` and `k = 1`, `f(2; 1) = n₂ = ((p - 1)! - (p - 1)) / p`. -/
theorem doubleCosetCount_one_two [hp : Fact p.Prime] :
    doubleCosetCount p 1 2 = kOneCountLarge p := by
  rw [kOneCountLarge_def, ← doubleCosetCount_one_two_mul p, Nat.mul_div_cancel_left _ hp.out.pos]

/-- Total double-coset count `Z = n₁ + n₂` for `sylowBlockSubgroup p 1`. -/
theorem totalDoubleCosetCount_one [Fact p.Prime] :
    totalDoubleCosetCount p 1 (sylowBlockSubgroup p 1) = kOneCountSmall p + kOneCountLarge p := by
  rw [totalDoubleCosetCount_eq_sum_Icc, show Finset.Icc 1 (2 * 1) = {1, 2} by decide,
    Finset.sum_pair (by decide), doubleCosetCount_one_one, doubleCosetCount_one_two]

/-- Sylow-invariant count `f(1; 1) = n₁` for any `P : Sylow p S_p`. -/
theorem sylow_doubleCosetCount_one_one [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    doubleCosetCountFor p 1 (P : Subgroup _) 1 = kOneCountSmall p := by
  rw [doubleCosetCountFor_sylow_eq p 1 hp.out.one_lt P 1, doubleCosetCount_one_one]

/-- Sylow-invariant count `f(2; 1) = n₂` for any `P : Sylow p S_p`. -/
theorem sylow_doubleCosetCount_one_two [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    doubleCosetCountFor p 1 (P : Subgroup _) 2 = kOneCountLarge p := by
  rw [doubleCosetCountFor_sylow_eq p 1 hp.out.one_lt P 2, doubleCosetCount_one_two]

/-- Sylow-invariant total double-coset count `Z = n₁ + n₂` for any `P : Sylow p S_p`. -/
theorem sylow_totalDoubleCosetCount_one [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    totalDoubleCosetCount p 1 (P : Subgroup _) = kOneCountSmall p + kOneCountLarge p := by
  rw [totalDoubleCosetCount_sylow_eq p 1 hp.out.one_lt P, totalDoubleCosetCount_one]

/-- Positivity of `kOneCountSmall p` for every prime `p`. -/
theorem kOneCountSmall_pos [hp : Fact p.Prime] : 0 < kOneCountSmall p := by
  have := hp.out.one_lt
  rw [kOneCountSmall_def]; omega

/-- Positivity of `kOneCountLarge p` for every prime `p ≥ 5`. -/
theorem kOneCountLarge_pos [Fact p.Prime] (hp5 : 5 ≤ p) : 0 < kOneCountLarge p := by
  rw [← doubleCosetCount_one_two]
  exact doubleCosetCount_top_pos p 1 hp5

/-- Every `P`-double coset in `S_p` (`p` prime, `k = 1`) has log size `1` or `2` and cardinality `p`
or `p ^ 2`. -/
theorem card_doubleCoset_k_one_eq_or [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) (σ : Equiv.Perm (Fin (p * 1))) :
    (sylowCosetLog p 1 P σ = 1 ∨ sylowCosetLog p 1 P σ = 2) ∧
      (Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p ∨
        Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p ^ 2) := by
  have h := card_doubleCoset_sylow_eq_pow p 1 hp.out.one_lt P σ
  rcases (show sylowCosetLog p 1 P σ = 1 ∨ sylowCosetLog p 1 P σ = 2 by omega) with h1 | h2
  · exact ⟨Or.inl h1, Or.inl (by rw [h.1, h1, pow_one])⟩
  · exact ⟨Or.inr h2, Or.inr (by rw [h.1, h2])⟩

/-- Stationary probability for `k = 1` when `|P σ P| = p`. -/
theorem sylowBurnsideStatDist_k_one_of_card_eq_p [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) {σ : Equiv.Perm (Fin (p * 1))}
    (hcard : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p) :
    sylowBurnsideStatDist p 1 (P : Subgroup _) σ =
      (((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ))⁻¹ := by
  have hcard' : Nat.card (DoubleCoset.doubleCoset σ
      (↑(P : Subgroup (Equiv.Perm (Fin (p * 1)))) : Set _)
      ↑(P : Subgroup (Equiv.Perm (Fin (p * 1))))) = p := hcard
  rw [sylowBurnsideStatDist_apply, hcard', sylow_totalDoubleCosetCount_one]
  simp only [Nat.cast_add]

/-- Stationary probability for `k = 1` when `|P σ P| = p ^ 2`. -/
theorem sylowBurnsideStatDist_k_one_of_card_eq_sq [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) {σ : Equiv.Perm (Fin (p * 1))}
    (hcard : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p ^ 2) :
    sylowBurnsideStatDist p 1 (P : Subgroup _) σ =
      (((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ) ^ 2)⁻¹ := by
  have hcard' : Nat.card (DoubleCoset.doubleCoset σ
      (↑(P : Subgroup (Equiv.Perm (Fin (p * 1)))) : Set _)
      ↑(P : Subgroup (Equiv.Perm (Fin (p * 1))))) = p ^ 2 := hcard
  rw [sylowBurnsideStatDist_apply, hcard', sylow_totalDoubleCosetCount_one]
  simp only [Nat.cast_add, Nat.cast_pow]

end KOneCounts

/-! ### 2. Exact transition kernel `lem:P_k_eq_1` -/

section KOneKernelFormula

variable (p : ℕ)

private lemma blockShiftHom_pow_apply_k_one [NeZero p] (g : sylowBlockSubgroup p 1)
    (i : Fin p) (m : ℕ) :
    ((g : Equiv.Perm (Fin (p * 1))) ^ m) (blockEquiv p 1 (0, i)) =
      blockEquiv p 1 (0, (finZModEquiv p).symm
        (finZModEquiv p i + (m : ZMod p) * ((sylowBlockMulEquiv p 1).symm g 0).toAdd)) := by
  induction m with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, zero_mul, add_zero,
      (finZModEquiv p).symm_apply_apply]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, ← blockShiftHom_sylowBlockMulEquiv_symm p 1 g,
      blockShiftHom_apply_blockEquiv, (finZModEquiv p).apply_symm_apply]
    refine congrArg (fun z ↦ blockEquiv p 1 (0, (finZModEquiv p).symm z)) ?_
    push_cast
    ring

private lemma mem_sylowBlockSubgroup_of_comm [hp : Fact p.Prime] {g : sylowBlockSubgroup p 1}
    (hg : g ≠ 1) {ρ : Equiv.Perm (Fin (p * 1))}
    (hcomm : ρ * (g : Equiv.Perm (Fin (p * 1))) = (g : Equiv.Perm (Fin (p * 1))) * ρ) :
    ρ ∈ sylowBlockSubgroup p 1 := by
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  set c : ZMod p := ((sylowBlockMulEquiv p 1).symm g 0).toAdd
  have hc : c ≠ 0 := by
    intro h0
    apply hg
    apply (sylowBlockMulEquiv p 1).symm.injective
    rw [map_one]
    ext j
    fin_cases j
    exact Multiplicative.toAdd.injective h0
  let x₀ : Fin (p * 1) := blockEquiv p 1 (0, ⟨0, hp.out.pos⟩)
  let pr0 := (blockEquiv p 1).symm (ρ x₀)
  have hpr0_fst : pr0.1 = 0 := Subsingleton.elim pr0.1 0
  have hρx₀ : ρ x₀ = blockEquiv p 1 (0, pr0.2) := by
    have h : blockEquiv p 1 pr0 = ρ x₀ := (blockEquiv p 1).apply_symm_apply (ρ x₀)
    rw [← h]
    exact congrArg (blockEquiv p 1) (Prod.ext hpr0_fst rfl)
  set d : ZMod p := finZModEquiv p pr0.2
  have hρ_eq (i : Fin p) :
      ρ (blockEquiv p 1 (0, i)) =
        blockShiftHom p 1 (fun _ ↦ Multiplicative.ofAdd d) (blockEquiv p 1 (0, i)) := by
    let z : ZMod p := finZModEquiv p i * c⁻¹
    have hz : (z.val : ZMod p) * c = finZModEquiv p i := by
      rw [ZMod.natCast_zmod_val z]
      dsimp only [z]
      exact inv_mul_cancel_right₀ hc (finZModEquiv p i)
    have hpow_x₀ :
        ((g : Equiv.Perm (Fin (p * 1))) ^ z.val) x₀ = blockEquiv p 1 (0, i) := by
      rw [blockShiftHom_pow_apply_k_one, show (⟨0, hp.out.pos⟩ : Fin p) = 0 from rfl,
        finZModEquiv_zero, zero_add, hz, (finZModEquiv p).symm_apply_apply]
    have hcomm_pow : ρ * (g : Equiv.Perm (Fin (p * 1))) ^ z.val =
        (g : Equiv.Perm (Fin (p * 1))) ^ z.val * ρ :=
      Commute.pow_right hcomm z.val
    calc ρ (blockEquiv p 1 (0, i))
        = (ρ * (g : Equiv.Perm (Fin (p * 1))) ^ z.val) x₀ := by
            rw [Equiv.Perm.mul_apply, hpow_x₀]
      _ = ((g : Equiv.Perm (Fin (p * 1))) ^ z.val * ρ) x₀ := by rw [hcomm_pow]
      _ = ((g : Equiv.Perm (Fin (p * 1))) ^ z.val) (blockEquiv p 1 (0, pr0.2)) := by
            rw [Equiv.Perm.mul_apply, hρx₀]
      _ = blockEquiv p 1 (0, (finZModEquiv p).symm (d + finZModEquiv p i)) := by
            rw [blockShiftHom_pow_apply_k_one, hz]
      _ = blockShiftHom p 1 (fun _ ↦ Multiplicative.ofAdd d) (blockEquiv p 1 (0, i)) := by
            rw [blockShiftHom_apply_blockEquiv, toAdd_ofAdd, add_comm]
  rw [sylowBlockSubgroup_eq_range]
  refine ⟨fun _ ↦ Multiplicative.ofAdd d, ?_⟩
  ext x
  obtain ⟨⟨j, i⟩, rfl⟩ := (blockEquiv p 1).surjective x
  obtain rfl : j = 0 := Subsingleton.elim j 0
  exact congrArg Fin.val (hρ_eq i).symm

private lemma card_fixedBy_sylow_k_one [Fact p.Prime]
    (x : ↥(sylowBlockSubgroup p 1) × ↥(sylowBlockSubgroup p 1))
    (hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * 1))) x).Nonempty) :
    Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * 1))) x) =
      if x.2 = 1 then Nat.factorial p else p := by
  rw [card_fixedBy_sylowBlockSubgroup p 1 x.1 x.2 hne]
  by_cases h1 : x.2 = 1
  · have hR : cycleSupportCount p 1 x.2 = 0 := by
      rw [h1, cycleSupportCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; rw [mem_cycleIndices_iff, map_one] at hj; exact hj rfl
    rw [hR, h1]
    simp
  · have hR : cycleSupportCount p 1 x.2 = 1 := by
      have hle : cycleSupportCount p 1 x.2 ≤ 1 := cycleSupportCount_le p 1 x.2
      have hpos : 0 < cycleSupportCount p 1 x.2 := by
        rw [cycleSupportCount_def, Finset.card_pos]
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply h1; apply (sylowBlockMulEquiv p 1).symm.injective; rw [map_one]; ext j
        have hnot : j ∉ cycleIndices p 1 x.2 := by rw [hempty]; simp
        rwa [mem_cycleIndices_iff, not_not] at hnot
      omega
    rw [hR]
    simp [h1]

private lemma sylowBurnsideMatrix_k_one_block [hp : Fact p.Prime]
    (σ τ : Equiv.Perm (Fin (p * 1)))
    [Decidable (τ ∈ DoubleCoset.doubleCoset σ (sylowBlockSubgroup p 1 : Set _)
      (sylowBlockSubgroup p 1))] :
    sylowBurnsideMatrix p 1 (sylowBlockSubgroup p 1) σ τ =
      if Nat.card (DoubleCoset.doubleCoset σ (sylowBlockSubgroup p 1 : Set _)
          (sylowBlockSubgroup p 1)) = p ^ 2 then
        1 / (Nat.factorial p : ℝ)
      else if τ ∈ DoubleCoset.doubleCoset σ (sylowBlockSubgroup p 1 : Set _)
          (sylowBlockSubgroup p 1) then
        ((p : ℝ) - 1) / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * (Nat.factorial p : ℝ))
      else
        1 / ((p : ℝ) * (Nat.factorial p : ℝ)) := by
  classical
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  let H := sylowBlockSubgroup p 1
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  have hH_card : Fintype.card ↥H = p := by
    rw [← Nat.card_eq_fintype_card, card_sylowBlockSubgroup, pow_one]
  have hfix1 : Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * 1))) (1 : ↥H × ↥H)) =
      Nat.factorial p := by
    have hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * 1))) (1 : ↥H × ↥H)).Nonempty :=
      ⟨1, MulAction.mem_fixedBy.mpr (one_smul _ 1)⟩
    have h := card_fixedBy_sylow_k_one p (1 : ↥H × ↥H) hne
    simpa using h
  rcases (doubleCosetSizeLog_mem_Icc p 1 σ) with ⟨hlo, hhi⟩
  rcases show doubleCosetSizeLog p 1 σ = 1 ∨ doubleCosetSizeLog p 1 σ = 2 by omega with
    hlog | hlog
  · have hcard : Nat.card (DoubleCoset.doubleCoset σ (H : Set _) H) = p := by
      rw [card_doubleCoset_sylowBlockSubgroup, hlog, pow_one]
    have hne_sq : Nat.card (DoubleCoset.doubleCoset σ (H : Set _) H) ≠ p ^ 2 := by
      rw [hcard]; exact ne_of_lt (by nlinarith [hp.out.one_lt])
    have hstab_card : Fintype.card (MulAction.stabilizer (↥H × ↥H) σ) = p := by
      rw [← Nat.card_eq_fintype_card, card_stabilizer_sylowBlockSubgroup, hlog]
      simp
    have hinter_le : H ⊓ (MulAut.conj σ⁻¹ • H) ≤ H := inf_le_left
    have hinter_card : Nat.card ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) = Nat.card ↥H := by
      rw [← Nat.card_congr (stabilizerEquivInterConj H σ).toEquiv, Nat.card_eq_fintype_card,
        hstab_card, Nat.card_eq_fintype_card, hH_card]
    have hinter_eq : H ⊓ (MulAut.conj σ⁻¹ • H) = H :=
      Subgroup.eq_of_le_of_card_ge hinter_le hinter_card.symm.le
    have hconj_mem (g : ↥H) : σ * (g : Equiv.Perm (Fin (p * 1))) * σ⁻¹ ∈ H := by
      have hg : (g : Equiv.Perm (Fin (p * 1))) ∈ MulAut.conj σ⁻¹ • H := by
        have hg' : (g : Equiv.Perm (Fin (p * 1))) ∈ H ⊓ (MulAut.conj σ⁻¹ • H) := by
          rw [hinter_eq]; exact g.2
        exact hg'.2
      rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, MulAut.smul_def,
        MulAut.conj_apply] at hg
    have hstab_iff (x : ↥H × ↥H) :
        x ∈ MulAction.stabilizer (↥H × ↥H) σ ↔ (x.1 : Equiv.Perm (Fin (p * 1))) =
          σ * (x.2 : Equiv.Perm (Fin (p * 1))) * σ⁻¹ :=
      stabilizer_doubleCosetAction_iff H σ x
    by_cases hτ : τ ∈ DoubleCoset.doubleCoset σ (H : Set _) H
    · dsimp only [H] at hne_sq hτ
      rw [ite_eq_right hne_sq, ite_eq_left hτ]
      obtain ⟨h₀, hh₀, g₀, hg₀, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hτ
      have hcomm_l (a : ↥H) : (a : Equiv.Perm _) * h₀ = h₀ * (a : Equiv.Perm _) :=
        congrArg Subtype.val (sylowBlockSubgroup_comm p 1 a ⟨h₀, hh₀⟩)
      have hcomm_r (b : ↥H) : g₀ * (b : Equiv.Perm _)⁻¹ = (b : Equiv.Perm _)⁻¹ * g₀ :=
        congrArg Subtype.val (sylowBlockSubgroup_comm p 1 ⟨g₀, hg₀⟩ b⁻¹)
      have hstab_sub : ∀ x ∈ MulAction.stabilizer (↥H × ↥H) σ,
          x ∈ MulAction.stabilizer (↥H × ↥H) (h₀ * σ * g₀) := fun x hx ↦ by
        rw [MulAction.mem_stabilizer_iff, doubleCosetAction_smul] at hx ⊢
        calc (x.1 : Equiv.Perm _) * (h₀ * σ * g₀) * (x.2 : Equiv.Perm _)⁻¹
            = ((x.1 : Equiv.Perm _) * h₀) * σ * (g₀ * (x.2 : Equiv.Perm _)⁻¹) := by group
          _ = (h₀ * (x.1 : Equiv.Perm _)) * σ * ((x.2 : Equiv.Perm _)⁻¹ * g₀) := by
                rw [hcomm_l, hcomm_r]
          _ = h₀ * ((x.1 : Equiv.Perm _) * σ * (x.2 : Equiv.Perm _)⁻¹) * g₀ := by group
          _ = h₀ * σ * g₀ := by rw [hx]
      let pair : ↥H → ↥H × ↥H := fun g ↦ (⟨σ * g.1 * σ⁻¹, hconj_mem g⟩, g)
      have hpair_stab (g : ↥H) : pair g ∈ MulAction.stabilizer (↥H × ↥H) σ :=
        (hstab_iff (pair g)).mpr rfl
      have hsum_pair : (∑ x : ↥H × ↥H,
            if x ∈ MulAction.stabilizer (↥H × ↥H) σ ∧
                x ∈ MulAction.stabilizer (↥H × ↥H) (h₀ * σ * g₀) then
              (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * 1))) x) : ℝ)⁻¹ else 0) =
        ∑ g : ↥H, (if g = 1 then (Nat.factorial p : ℝ)⁻¹ else (p : ℝ)⁻¹) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.sum_eq_single ⟨σ * g.1 * σ⁻¹, hconj_mem g⟩]
        · have hm1 := hpair_stab g
          have hm2 := hstab_sub (pair g) hm1
          simp only [pair, hm1, hm2, and_self, ↓reduceIte]
          have hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * 1))) (pair g)).Nonempty :=
            ⟨σ, MulAction.mem_fixedBy.mpr ((MulAction.mem_stabilizer_iff).mp hm1)⟩
          rw [card_fixedBy_sylow_k_one p (pair g) hne]
          split_ifs <;> rfl
        · intro h _ hne_h
          rw [ite_eq_right_iff]
          rintro ⟨hs, _⟩
          exact absurd (Subtype.ext ((hstab_iff (h, g)).mp hs)) hne_h
        · intro hn; exact absurd (Finset.mem_univ _) hn
      rw [sylowBurnsideMatrix_apply, hstab_card, hsum_pair,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : ↥H)),
        ite_eq_left rfl,
        Finset.sum_congr rfl (fun g hg ↦ ite_eq_right (Finset.ne_of_mem_erase hg)),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (1 : ↥H)),
        Finset.card_univ, hH_card, nsmul_eq_mul]
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hfac_ne : (Nat.factorial p : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
      field_simp [hp_ne, hfac_ne]
      ring
    · dsimp only [H] at hne_sq hτ
      rw [ite_eq_right hne_sq, ite_eq_right hτ]
      have huniq : ∀ x : ↥H × ↥H,
          x ∈ MulAction.stabilizer (↥H × ↥H) σ → x ∈ MulAction.stabilizer (↥H × ↥H) τ →
          x = 1 := by
        intro x hxσ hxτ
        have hx1 : (x.1 : Equiv.Perm _) = σ * (x.2 : Equiv.Perm _) * σ⁻¹ := (hstab_iff x).mp hxσ
        have hx2 : (x.1 : Equiv.Perm _) = τ * (x.2 : Equiv.Perm _) * τ⁻¹ :=
          (stabilizer_doubleCosetAction_iff H τ x).mp hxτ
        by_cases hx2_one : x.2 = 1
        · ext1
          · exact Subtype.ext (by rw [hx1, hx2_one]; simp)
          · exact hx2_one
        · have hcomm : (τ⁻¹ * σ) * (x.2 : Equiv.Perm _) = (x.2 : Equiv.Perm _) * (τ⁻¹ * σ) := by
            have heq : σ * (x.2 : Equiv.Perm _) * σ⁻¹ = τ * (x.2 : Equiv.Perm _) * τ⁻¹ :=
              hx1.symm.trans hx2
            calc (τ⁻¹ * σ) * (x.2 : Equiv.Perm _)
                = τ⁻¹ * (σ * (x.2 : Equiv.Perm _) * σ⁻¹) * σ := by group
              _ = τ⁻¹ * (τ * (x.2 : Equiv.Perm _) * τ⁻¹) * σ := by rw [heq]
              _ = (x.2 : Equiv.Perm _) * (τ⁻¹ * σ) := by group
          have hmem : τ⁻¹ * σ ∈ H := mem_sylowBlockSubgroup_of_comm p hx2_one hcomm
          exfalso
          apply hτ
          rw [DoubleCoset.mem_doubleCoset]
          exact ⟨1, H.one_mem, (τ⁻¹ * σ)⁻¹, H.inv_mem hmem, by group⟩
      rw [sylowBurnsideMatrix_apply, hstab_card, Finset.sum_eq_single (1 : ↥H × ↥H)]
      · have h1σ := (MulAction.stabilizer (↥H × ↥H) σ).one_mem
        have h1τ := (MulAction.stabilizer (↥H × ↥H) τ).one_mem
        dsimp only [H] at h1σ h1τ hfix1
        simp only [h1σ, h1τ, and_self, ↓reduceIte, hfix1]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hfac_ne : (Nat.factorial p : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
        field_simp [hp_ne, hfac_ne]
      · intro x _ hx1
        rw [ite_eq_right_iff]
        rintro ⟨hxσ, hxτ⟩
        exact absurd (huniq x hxσ hxτ) hx1
      · intro h; exact absurd (Finset.mem_univ _) h
  · have hcard : Nat.card (DoubleCoset.doubleCoset σ (H : Set _) H) = p ^ 2 := by
      rw [card_doubleCoset_sylowBlockSubgroup, hlog]
    dsimp only [H] at hcard
    rw [ite_eq_left hcard]
    have hstab_card : Fintype.card (MulAction.stabilizer (↥H × ↥H) σ) = 1 := by
      rw [← Nat.card_eq_fintype_card, card_stabilizer_sylowBlockSubgroup, hlog]
      simp
    have hsub : Subsingleton (MulAction.stabilizer (↥H × ↥H) σ) :=
      Fintype.card_le_one_iff_subsingleton.mp hstab_card.le
    rw [sylowBurnsideMatrix_apply, hstab_card, Finset.sum_eq_single (1 : ↥H × ↥H)]
    · have h1σ := (MulAction.stabilizer (↥H × ↥H) σ).one_mem
      have h1τ := (MulAction.stabilizer (↥H × ↥H) τ).one_mem
      dsimp only [H] at h1σ h1τ hfix1
      simp only [h1σ, h1τ, and_self, ↓reduceIte, hfix1]
      ring
    · intro x _ hx1
      rw [ite_eq_right_iff]
      rintro ⟨hxσ, _⟩
      exact absurd (congrArg Subtype.val (hsub.elim ⟨x, hxσ⟩ 1)) hx1
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact `k = 1` transition kernel**: for every prime `p` and every
Sylow `p`-subgroup `P` of `Equiv.Perm (Fin (p * 1))`,
`P(σ, τ)` is `1 / p!` when `|P σ P| = p²`, `(p - 1)/p² + 1/(p · p!)` when `|P σ P| = p` and
`τ ∈ P σ P`, and `1 / (p · p!)` when `|P σ P| = p` and `τ ∉ P σ P`. -/
theorem sylowBurnsideMatrix_k_one_eq [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) (σ τ : Equiv.Perm (Fin (p * 1))) :
    let _ := Classical.propDecidable (τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P)
    sylowBurnsideMatrix p 1 (P : Subgroup _) σ τ =
      if Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p ^ 2 then
        1 / (Nat.factorial p : ℝ)
      else if τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P then
        ((p : ℝ) - 1) / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * (Nat.factorial p : ℝ))
      else
        1 / ((p : ℝ) * (Nat.factorial p : ℝ)) := by
  classical
  intro _
  obtain ⟨u, hu⟩ := exists_sylow_conj_eq p 1 hp.out.one_lt P
  let H := sylowBlockSubgroup p 1
  have hP_mat : sylowBurnsideMatrix p 1 (P : Subgroup _) σ τ =
      sylowBurnsideMatrix p 1 H (u⁻¹ * σ * u) (u⁻¹ * τ * u) := by
    rw [hu]
    have h := sylowBurnsideMatrix_conj_apply p 1 H u (u⁻¹ * σ * u) (u⁻¹ * τ * u)
    rwa [show u * (u⁻¹ * σ * u) * u⁻¹ = σ by group,
      show u * (u⁻¹ * τ * u) * u⁻¹ = τ by group] at h
  have hcard : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) =
      Nat.card (DoubleCoset.doubleCoset (u⁻¹ * σ * u) (H : Set _) H) := by
    have hset : (P : Set (Equiv.Perm (Fin (p * 1)))) =
        ↑(MulAut.conj u • sylowBlockSubgroup p 1) := by rw [← hu]; rfl
    have hσ : σ = u * (u⁻¹ * σ * u) * u⁻¹ := by group
    conv_lhs => rw [hset, hσ]
    exact card_doubleCoset_conj H u (u⁻¹ * σ * u)
  have hmem : τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P ↔
      u⁻¹ * τ * u ∈ DoubleCoset.doubleCoset (u⁻¹ * σ * u) (H : Set _) H := by
    have hset : (P : Set (Equiv.Perm (Fin (p * 1)))) =
        ↑(MulAut.conj u • sylowBlockSubgroup p 1) := by rw [← hu]; rfl
    have hσ : σ = u * (u⁻¹ * σ * u) * u⁻¹ := by group
    rw [hset, hσ, ← conj_doubleCoset_eq H u (u⁻¹ * σ * u)]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [mul_assoc] using hx
    · intro h
      exact ⟨u⁻¹ * τ * u, by simpa [mul_assoc] using h, by group⟩
  dsimp only [H] at hP_mat hcard hmem
  rw [hP_mat, sylowBurnsideMatrix_k_one_block]
  simp only [hcard, hmem]

/-- Branch 1 of `\label{lem:P_k_eq_1}`: if `|P σ P| = p²`, then `P(σ, τ) = 1 / p!`. -/
theorem sylowBurnsideMatrix_k_one_of_card_eq_sq [Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) {σ : Equiv.Perm (Fin (p * 1))}
    (hcard : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p ^ 2)
    (τ : Equiv.Perm (Fin (p * 1))) :
    sylowBurnsideMatrix p 1 (P : Subgroup _) σ τ = 1 / (Nat.factorial p : ℝ) := by
  rw [sylowBurnsideMatrix_k_one_eq, ite_eq_left hcard]

/-- Branch 2 of `\label{lem:P_k_eq_1}`: if `|P σ P| = p` and `τ ∈ P σ P`, then
`P(σ, τ) = (p - 1) / p² + 1 / (p · p!)`. -/
theorem sylowBurnsideMatrix_k_one_of_mem [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) {σ τ : Equiv.Perm (Fin (p * 1))}
    (hcard : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p)
    (hmem : τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P) :
    sylowBurnsideMatrix p 1 (P : Subgroup _) σ τ =
      ((p : ℝ) - 1) / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * (Nat.factorial p : ℝ)) := by
  have hne : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) ≠ p ^ 2 := by
    rw [hcard]; exact ne_of_lt (by nlinarith [hp.out.one_lt])
  rw [sylowBurnsideMatrix_k_one_eq, ite_eq_right hne, ite_eq_left hmem]

/-- Branch 3 of `\label{lem:P_k_eq_1}`: if `|P σ P| = p` and `τ ∉ P σ P`, then
`P(σ, τ) = 1 / (p · p!)`. -/
theorem sylowBurnsideMatrix_k_one_of_notMem [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) {σ τ : Equiv.Perm (Fin (p * 1))}
    (hcard : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p)
    (hnot : τ ∉ DoubleCoset.doubleCoset σ (P : Set _) P) :
    sylowBurnsideMatrix p 1 (P : Subgroup _) σ τ =
      1 / ((p : ℝ) * (Nat.factorial p : ℝ)) := by
  have hne : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) ≠ p ^ 2 := by
    rw [hcard]; exact ne_of_lt (by nlinarith [hp.out.one_lt])
  rw [sylowBurnsideMatrix_k_one_eq, ite_eq_right hne, ite_eq_right hnot]

end KOneKernelFormula

/-! ### 3. Spectral vectors for `k = 1` and the `p = 3` boundary counterexample -/

section KOneSpectralObjects

variable (p : ℕ)

/-- Second eigenvalue `λ₂ = 1 - 1 / p` from `\label{table:eigens}`. -/
noncomputable def kOneEigValTwo : ℝ := 1 - 1 / (p : ℝ)

theorem kOneEigValTwo_def : kOneEigValTwo p = 1 - 1 / (p : ℝ) := rfl

/-- Third eigenvalue `λ₃ = 1 - 1 / p - (p - 1) / (p · (p - 2)!)` from `\label{table:eigens}`. -/
noncomputable def kOneEigValThree : ℝ :=
  1 - 1 / (p : ℝ) - ((p : ℝ) - 1) / ((p : ℝ) * (Nat.factorial (p - 2) : ℝ))

theorem kOneEigValThree_def :
    kOneEigValThree p =
      1 - 1 / (p : ℝ) - ((p : ℝ) - 1) / ((p : ℝ) * (Nat.factorial (p - 2) : ℝ)) := rfl

/-- Quotient type indexing `P`-double cosets of size `p` in `S_p`. -/
def SmallCosetQuot (P : Sylow p (Equiv.Perm (Fin (p * 1)))) : Type :=
  let H : Subgroup (Equiv.Perm (Fin (p * 1))) := P
  { q : DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (p * 1)))) (H : Set _) //
    Nat.card (DoubleCoset.quotToDoubleCoset H H q) = p }

/-- `SmallCosetQuot p P` is finite. -/
instance instFiniteSmallCosetQuot {p : ℕ} (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    Finite (SmallCosetQuot p P) := by
  unfold SmallCosetQuot
  infer_instance

/-- Canonical `Fintype` instance on `SmallCosetQuot p P`. -/
noncomputable instance instFintypeSmallCosetQuot {p : ℕ}
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    Fintype (SmallCosetQuot p P) :=
  Fintype.ofFinite (SmallCosetQuot p P)

/-- Finite set of permutations belonging to a small double coset `q : SmallCosetQuot p P`. -/
noncomputable def smallCosetFinset {p : ℕ} {P : Sylow p (Equiv.Perm (Fin (p * 1)))}
    (q : SmallCosetQuot p P) : Finset (Equiv.Perm (Fin (p * 1))) :=
  let H : Subgroup (Equiv.Perm (Fin (p * 1))) := P
  let _ := Classical.decEq (DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin (p * 1)))) (H : Set _))
  Finset.univ.filter fun σ ↦ DoubleCoset.mk H H σ = q.1

theorem mem_smallCosetFinset {p : ℕ} {P : Sylow p (Equiv.Perm (Fin (p * 1)))}
    (q : SmallCosetQuot p P) (σ : Equiv.Perm (Fin (p * 1))) :
    σ ∈ smallCosetFinset q ↔ DoubleCoset.mk (P : Subgroup _) (P : Subgroup _) σ = q.1 := by
  simp [smallCosetFinset]

/-- Set `A ⊆ S_p` of permutations lying in `P`-double cosets of size `p`. -/
noncomputable def smallFiberFinset {p : ℕ} (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    Finset (Equiv.Perm (Fin (p * 1))) :=
  Finset.univ.filter fun σ ↦ Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p

theorem smallFiberFinset_def {p : ℕ} (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    smallFiberFinset P =
      Finset.univ.filter fun σ ↦ Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p := rfl

theorem mem_smallFiberFinset {p : ℕ} (P : Sylow p (Equiv.Perm (Fin (p * 1))))
    (σ : Equiv.Perm (Fin (p * 1))) :
    σ ∈ smallFiberFinset P ↔ Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p := by
  simp only [smallFiberFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Set `B = S_p \ A` of permutations lying in `P`-double cosets of size `p²`. -/
noncomputable def largeFiberFinset {p : ℕ} (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    Finset (Equiv.Perm (Fin (p * 1))) :=
  (smallFiberFinset P)ᶜ

theorem largeFiberFinset_def {p : ℕ} (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    largeFiberFinset P = (smallFiberFinset P)ᶜ := rfl

theorem mem_largeFiberFinset {p : ℕ} (P : Sylow p (Equiv.Perm (Fin (p * 1))))
    (σ : Equiv.Perm (Fin (p * 1))) :
    σ ∈ largeFiberFinset P ↔ Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) ≠ p := by
  simp [largeFiberFinset, mem_smallFiberFinset]

/-- Right third eigenvector candidate `(1 / n₁) 1_A - (1 / n₂) 1_B` from `\label{table:eigens}`. -/
noncomputable def kOneRightVecThree {p : ℕ} (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    Equiv.Perm (Fin (p * 1)) → ℝ := fun σ ↦
  (if σ ∈ smallFiberFinset P then (1 : ℝ) / (kOneCountSmall p : ℝ) else 0) -
    (if σ ∈ largeFiberFinset P then (1 : ℝ) / (kOneCountLarge p : ℝ) else 0)

/-- Left third eigenvector candidate `(1 / (p n₁)) 1_A - (1 / (p² n₂)) 1_B` from
`\label{table:eigens}` and `\label{lem:powers-of-P}`. -/
noncomputable def kOneLeftVecThree {p : ℕ} (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    Equiv.Perm (Fin (p * 1)) → ℝ := fun σ ↦
  (if σ ∈ smallFiberFinset P then (1 : ℝ) / ((p : ℝ) * (kOneCountSmall p : ℝ)) else 0) -
    (if σ ∈ largeFiberFinset P then (1 : ℝ) / ((p : ℝ) ^ 2 * (kOneCountLarge p : ℝ)) else 0)

theorem kOneRightVecThree_def {p : ℕ} (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    kOneRightVecThree P = fun σ ↦
      (if σ ∈ smallFiberFinset P then (1 : ℝ) / (kOneCountSmall p : ℝ) else 0) -
        (if σ ∈ largeFiberFinset P then (1 : ℝ) / (kOneCountLarge p : ℝ) else 0) := rfl

theorem kOneLeftVecThree_def {p : ℕ} (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    kOneLeftVecThree P = fun σ ↦
      (if σ ∈ smallFiberFinset P then (1 : ℝ) / ((p : ℝ) * (kOneCountSmall p : ℝ)) else 0) -
        (if σ ∈ largeFiberFinset P then (1 : ℝ) / ((p : ℝ) ^ 2 * (kOneCountLarge p : ℝ)) else 0) :=
  rfl

private lemma sylow_three_small_card (σ : Equiv.Perm (Fin (3 * 1))) :
    Nat.card (DoubleCoset.doubleCoset σ
      (sylowBlock 3 1 (by decide) : Set _) (sylowBlock 3 1 (by decide))) = 3 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard := (card_doubleCoset_k_one_eq_or 3 (sylowBlock 3 1 (by decide)) σ).2
  rcases hcard with h3 | h9
  · exact h3
  · exfalso
    have hlog := card_doubleCoset_sylowBlockSubgroup 3 1 σ
    have h9' : Nat.card (DoubleCoset.doubleCoset σ
        (sylowBlockSubgroup 3 1 : Set _) (sylowBlockSubgroup 3 1)) = 3 ^ 2 := by
      have hsub : (sylowBlock 3 1 (by decide) : Set (Equiv.Perm (Fin (3 * 1)))) =
          (sylowBlockSubgroup 3 1 : Set _) := by
        rw [← coe_sylowBlock 3 1 (by decide)]; rfl
      simpa [hsub] using h9
    have heq : 3 ^ doubleCosetSizeLog 3 1 σ = 3 ^ 2 := hlog.symm.trans h9'
    have h2 : doubleCosetSizeLog 3 1 σ = 2 := Nat.pow_right_injective (by decide) heq
    have hpos : 0 < (Finset.univ.filter fun τ : Equiv.Perm (Fin (3 * 1)) ↦
        doubleCosetSizeLog 3 1 τ = 2).card :=
      Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    rw [card_filter_doubleCosetSizeLog_eq, not_surjective_doubleCosetLogMap_three_one.1,
      mul_zero] at hpos
    omega

/-- **Erratum counterexample for `p = 3, k = 1`**: at `p = 3`, `n₂ = 0`, `B = ∅`,
`kOneEigValThree 3 = 0`, the claimed `λ₃`-eigenvector `kOneRightVecThree` is instead a nonzero
`1`-eigenvector, and `dim ker(P) = 4 ≠ 3! - 3 = 3`. -/
theorem kOne_eigendecomp_three_counterexample :
    let P3 := sylowBlock 3 1 (by decide)
    let M := sylowBurnsideMatrix 3 1 (P3 : Subgroup _)
    kOneCountLarge 3 = 0 ∧
      largeFiberFinset P3 = ∅ ∧
      kOneEigValThree 3 = 0 ∧
      kOneRightVecThree P3 ≠ 0 ∧
      M *ᵥ kOneRightVecThree P3 = (1 : ℝ) • kOneRightVecThree P3 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) = 4 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) ≠ Nat.factorial 3 - 3 := by
  classical
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro P3 M
  have hn1 : kOneCountSmall 3 = 2 := by decide
  have hn2 : kOneCountLarge 3 = 0 := by decide
  have hl3 : kOneEigValThree 3 = 0 := by
    rw [kOneEigValThree_def]; norm_num [Nat.factorial]
  have hcard3 (σ : Equiv.Perm (Fin (3 * 1))) :
      Nat.card (DoubleCoset.doubleCoset σ (P3 : Set _) P3) = 3 :=
    sylow_three_small_card σ
  have hA : smallFiberFinset P3 = Finset.univ := by
    ext σ
    simp only [smallFiberFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hcard3 σ
  have hB : largeFiberFinset P3 = ∅ := by simp [largeFiberFinset, hA]
  have hvec : kOneRightVecThree P3 = fun _ ↦ (1 / 2 : ℝ) := by
    ext σ; simp [kOneRightVecThree, hA, hB, hn1]
  have hne0 : kOneRightVecThree P3 ≠ 0 := by
    intro h0
    have := congrFun h0 1
    rw [hvec] at this; norm_num at this
  have hmul_one : M *ᵥ kOneRightVecThree P3 = (1 : ℝ) • kOneRightVecThree P3 := by
    ext σ
    rw [Matrix.mulVec, dotProduct, hvec]
    have hrow := (isStochasticMatrix_sylowBurnsideMatrix 3 1 (P3 : Subgroup _)).row_sum σ
    simp only [Pi.smul_apply, smul_eq_mul, one_mul]
    rw [← Finset.sum_mul]
    change (∑ x, sylowBurnsideMatrix 3 1 (P3 : Subgroup _) σ x) * (1 / 2 : ℝ) = 1 / 2
    rw [hrow, one_mul]
  let C1 : Finset (Equiv.Perm (Fin (3 * 1))) :=
    Finset.univ.filter fun τ ↦ τ ∈ DoubleCoset.doubleCoset (1 : Equiv.Perm (Fin (3 * 1)))
      (P3 : Set _) P3
  let v1 : Equiv.Perm (Fin (3 * 1)) → ℝ := fun τ ↦ if τ ∈ C1 then 1 else 0
  let v2 : Equiv.Perm (Fin (3 * 1)) → ℝ := fun τ ↦ if τ ∈ C1 then 0 else 1
  have hC1_card : C1.card = 3 := by
    rw [show C1.card = Fintype.card ↥(DoubleCoset.doubleCoset (1 : Equiv.Perm (Fin (3 * 1)))
        (P3 : Set _) P3) from (Fintype.card_subtype _).symm,
      ← Nat.card_eq_fintype_card]
    exact hcard3 1
  have hc_compl : (C1ᶜ).card = 3 := by
    have htot : C1.card + (C1ᶜ).card = Fintype.card (Equiv.Perm (Fin (3 * 1))) :=
      Finset.card_add_card_compl C1
    rw [hC1_card, Fintype.card_perm, Fintype.card_fin] at htot
    have hfac : Nat.factorial (3 * 1) = 6 := by decide
    omega
  have hrow_eq (σ τ : Equiv.Perm (Fin (3 * 1))) :
      M σ τ = if σ ∈ C1 then (5 / 18 : ℝ) * v1 τ + (1 / 18 : ℝ) * v2 τ
        else (1 / 18 : ℝ) * v1 τ + (5 / 18 : ℝ) * v2 τ := by
    have hM := sylowBurnsideMatrix_k_one_eq 3 P3 σ τ
    have hc3 := hcard3 σ
    have hne9 : Nat.card (DoubleCoset.doubleCoset σ (P3 : Set _) P3) ≠ 3 ^ 2 := by
      rw [hc3]; decide
    have hsum1 : ((3 : ℝ) - 1) / (3 : ℝ) ^ 2 + 1 / ((3 : ℝ) * (Nat.factorial 3 : ℝ)) = 5 / 18 := by
      norm_num [Nat.factorial]
    have hsum2 : 1 / ((3 : ℝ) * (Nat.factorial 3 : ℝ)) = 1 / 18 := by norm_num [Nat.factorial]
    have hnotC1_eq (ρ : Equiv.Perm (Fin (3 * 1))) (hρ : ρ ∉ C1) :
        Finset.univ.filter (fun τ ↦ τ ∈ DoubleCoset.doubleCoset ρ (P3 : Set _) P3) = C1ᶜ := by
      refine Finset.eq_of_subset_of_card_le (fun τ hτ ↦ ?_) ?_
      · rw [Finset.mem_compl, Finset.mem_filter]
        rintro ⟨_, hτ1⟩
        apply hρ
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hτρ : τ ∈ DoubleCoset.doubleCoset ρ (P3 : Set _) P3 := (Finset.mem_filter.mp hτ).2
        have hτ1' : τ ∈ DoubleCoset.doubleCoset (1 : Equiv.Perm (Fin (3 * 1))) (P3 : Set _) P3 :=
          hτ1
        have heq1 : DoubleCoset.doubleCoset τ (P3 : Set _) P3 =
            DoubleCoset.doubleCoset ρ (P3 : Set _) P3 := DoubleCoset.doubleCoset_eq_of_mem hτρ
        have heq2 : DoubleCoset.doubleCoset τ (P3 : Set _) P3 =
            DoubleCoset.doubleCoset 1 (P3 : Set _) P3 := DoubleCoset.doubleCoset_eq_of_mem hτ1'
        have hρ_self : ρ ∈ DoubleCoset.doubleCoset ρ (P3 : Set _) P3 :=
          DoubleCoset.mem_doubleCoset_self _ _ _
        rwa [← heq1, heq2] at hρ_self
      · have hcardρ : (Finset.univ.filter fun τ : Equiv.Perm (Fin (3 * 1)) ↦
            τ ∈ DoubleCoset.doubleCoset ρ (P3 : Set _) P3).card = 3 := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          exact hcard3 ρ
        omega
    change sylowBurnsideMatrix 3 1 (P3 : Subgroup _) σ τ = _
    rw [hM, ite_eq_right hne9]
    simp only [Nat.cast_ofNat]
    rw [hsum1, hsum2]
    by_cases hσ : σ ∈ C1
    · have hDC : DoubleCoset.doubleCoset σ (P3 : Set _) P3 =
          DoubleCoset.doubleCoset 1 (P3 : Set _) P3 :=
        DoubleCoset.doubleCoset_eq_of_mem (Finset.mem_filter.mp hσ).2
      rw [ite_eq_left hσ, hDC]
      by_cases hτ : τ ∈ C1
      · have hτ' := (Finset.mem_filter.mp hτ).2
        simp [v1, v2, hτ, hτ']
      · have hτ' : τ ∉ DoubleCoset.doubleCoset (1 : Equiv.Perm (Fin (3 * 1))) (P3 : Set _) P3 :=
          fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [v1, v2, hτ, hτ']
    · have hfil := hnotC1_eq σ hσ
      rw [ite_eq_right hσ]
      by_cases hτ : τ ∈ C1
      · have hτ' : τ ∉ DoubleCoset.doubleCoset σ (P3 : Set _) P3 := by
          intro h
          have hm : τ ∈ Finset.univ.filter
              (fun τ ↦ τ ∈ DoubleCoset.doubleCoset σ (P3 : Set _) P3) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hfil, Finset.mem_compl] at hm
          exact hm hτ
        simp [v1, v2, hτ, hτ']
      · have hτ' : τ ∈ DoubleCoset.doubleCoset σ (P3 : Set _) P3 := by
          have hm : τ ∈ C1ᶜ := Finset.mem_compl.mpr hτ
          rw [← hfil, Finset.mem_filter] at hm
          exact hm.2
        simp [v1, v2, hτ, hτ']
  have hlin_apply (f : Equiv.Perm (Fin (3 * 1)) → ℝ) :
      Matrix.toLin' M f =
        (∑ τ, ((5 / 18 : ℝ) * v1 τ + (1 / 18 : ℝ) * v2 τ) * f τ) • v1 +
          (∑ τ, ((1 / 18 : ℝ) * v1 τ + (5 / 18 : ℝ) * v2 τ) * f τ) • v2 := by
    ext σ
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hrow_eq σ τ]
    by_cases hσ : σ ∈ C1 <;> simp [v1, v2, hσ]
  have hv11 : (∑ τ, v1 τ * v1 τ) = 3 := by
    have : (∑ τ, v1 τ * v1 τ) = ∑ τ, (if τ ∈ C1 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun τ _ ↦ by by_cases h : τ ∈ C1 <;> simp [v1, h]
    rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hC1_card]
    norm_num
  have hv22 : (∑ τ, v2 τ * v2 τ) = 3 := by
    have : (∑ τ, v2 τ * v2 τ) = ∑ τ, (if τ ∈ C1ᶜ then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun τ _ ↦ by by_cases h : τ ∈ C1 <;> simp [v2, h]
    rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hc_compl]
    norm_num
  have hv12 : (∑ τ, v1 τ * v2 τ) = 0 :=
    Finset.sum_eq_zero fun τ _ ↦ by by_cases h : τ ∈ C1 <;> simp [v1, v2, h]
  have hdot (a b c d : ℝ) :
      (∑ τ, (a * v1 τ + b * v2 τ) * (c • v1 + d • v2) τ) = 3 * (a * c + b * d) := by
    calc (∑ τ, (a * v1 τ + b * v2 τ) * (c • v1 + d • v2) τ)
        = (a * c) * (∑ τ, v1 τ * v1 τ) + (b * d) * (∑ τ, v2 τ * v2 τ) +
            (a * d + b * c) * (∑ τ, v1 τ * v2 τ) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun τ _ ↦ by ring
      _ = 3 * (a * c + b * d) := by rw [hv11, hv22, hv12]; ring
  have hrng_eq : LinearMap.range (Matrix.toLin' M) = Submodule.span ℝ {v1, v2} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      rw [hlin_apply f]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · refine ⟨(5 / 4 : ℝ) • v1 + (-1 / 4 : ℝ) • v2, ?_⟩
        rw [hlin_apply, hdot (5 / 18) (1 / 18) (5 / 4) (-1 / 4),
          hdot (1 / 18) (5 / 18) (5 / 4) (-1 / 4)]
        norm_num
      · refine ⟨(-1 / 4 : ℝ) • v1 + (5 / 4 : ℝ) • v2, ?_⟩
        rw [hlin_apply, hdot (5 / 18) (1 / 18) (-1 / 4) (5 / 4),
          hdot (1 / 18) (5 / 18) (-1 / 4) (5 / 4)]
        norm_num
  have h1_mem : (1 : Equiv.Perm (Fin (3 * 1))) ∈ C1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, DoubleCoset.mem_doubleCoset_self _ _ _⟩
  obtain ⟨τ₀, hτ₀⟩ : (C1ᶜ).Nonempty := Finset.card_pos.mp (by omega)
  have hτ₀_not : τ₀ ∉ C1 := Finset.mem_compl.mp hτ₀
  have hli : LinearIndependent ℝ ![v1, v2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrFun hc 1
    have h2 := congrFun hc τ₀
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
    have h1' : c 0 * v1 1 + c 1 * v2 1 = 0 := h1
    have h2' : c 0 * v1 τ₀ + c 1 * v2 τ₀ = 0 := h2
    simp only [v1, v2, h1_mem, ↓reduceIte, mul_one, mul_zero, add_zero] at h1'
    simp only [v1, v2, hτ₀_not, ↓reduceIte, mul_one, mul_zero, zero_add] at h2'
    fin_cases i <;> assumption
  have hset_eq : Set.range ![v1, v2] = {v1, v2} := by
    ext x; simp; tauto
  have hrng_dim : Module.finrank ℝ (LinearMap.range (Matrix.toLin' M)) = 2 := by
    rw [hrng_eq, ← hset_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have hrank_null := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
  have hdom : Module.finrank ℝ (Equiv.Perm (Fin (3 * 1)) → ℝ) = 6 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hker_dim : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) = 4 := by omega
  exact ⟨hn2, hB, hl3, hne0, hmul_one, hker_dim, by rw [hker_dim]; decide⟩

end KOneSpectralObjects

end Papers.arxiv_2511_01058
