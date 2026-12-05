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

public import Papers.arxiv_2511_01058.KOneEigenspaces

import PaperLib.Probability.MarkovChain.MixingMcDiarmid

/-!
# Exact Kernel Powers and Total-Variation Formula for `k = 1` (`eq:exact`)

This module derives the exact `t`-step kernel powers for primes `5 ≤ p` and `1 ≤ t`, proves
the exact total-variation distance formula for **all** primes `p` (covering
`p = 2`, `p = 3`, and `5 ≤ p`) and all `1 ≤ t`, and records the `p = 2` boundary counterexample to
`\label{table:eigens}` complementing `kOne_eigendecomp_three_counterexample`.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `sylowBurnsideMatrix_pow_k_one_of_card_eq_p`, `sylowBurnsideMatrix_pow_k_one_of_card_eq_sq`.
* `tvDistVec_sylowBurnsideMatrix_k_one_eq`, `tvDistVec_sylowBurnsideMatrix_k_one_of_card_eq_p`,
  `tvDistVec_sylowBurnsideMatrix_k_one_of_card_eq_sq`, `kOne_eigendecomp_two_counterexample`.

## Source correspondence

`main.tex` (`arXiv:2511.01058`):
* Appendix B, `\label{eq:P-power-large}`
  (lines 1143–1184): `sylowBurnsideMatrix_pow_k_one_of_card_eq_p`,
  `sylowBurnsideMatrix_pow_k_one_of_card_eq_sq`.
* Section 5.1 & Appendix B, `\label{eq:exact}` (lines 724–729, 1185–1211):
  `tvDistVec_sylowBurnsideMatrix_k_one_eq`, `tvDistVec_sylowBurnsideMatrix_k_one_of_card_eq_p`,
  `tvDistVec_sylowBurnsideMatrix_k_one_of_card_eq_sq`.

## Formalization Notes

* `\label{lem:eigendecomp}` / `\label{table:eigens}` and `\label{lem:powers-of-P}` require `5 ≤ p`
  (boundary counterexamples for `p = 2, 3` in `kOne_eigendecomp_two_counterexample` and
  `kOne_eigendecomp_three_counterexample`).
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise

namespace Papers.arxiv_2511_01058

/-! ### 1. Exact `t`-step powers of `P` (`lem:powers-of-P`, `5 ≤ p` and `1 ≤ t`) -/

section KOnePowers

variable {p : ℕ}

private def smallCosetOf' (P : Sylow p (Equiv.Perm (Fin (p * 1))))
    (σ : Equiv.Perm (Fin (p * 1))) (hσ : σ ∈ smallFiberFinset P) : SmallCosetQuot p P :=
  ⟨DoubleCoset.mk (P : Subgroup _) (P : Subgroup _) σ, by
    let H : Subgroup (Equiv.Perm (Fin (p * 1))) := P
    change Nat.card (DoubleCoset.quotToDoubleCoset H H (DoubleCoset.mk H H σ)) = p
    rw [PaperLib.DoubleCoset.quotToDoubleCoset_mk]
    exact (mem_smallFiberFinset P σ).mp hσ⟩

private lemma mem_smallCosetFinset_smallCosetOf' (P : Sylow p (Equiv.Perm (Fin (p * 1))))
    {σ : Equiv.Perm (Fin (p * 1))} (hσ : σ ∈ smallFiberFinset P) :
    σ ∈ smallCosetFinset (smallCosetOf' P σ hσ) := by
  rw [mem_smallCosetFinset]; rfl

private lemma mem_smallCosetFinset_iff_doubleCoset' (P : Sylow p (Equiv.Perm (Fin (p * 1))))
    (q : SmallCosetQuot p P) {σ : Equiv.Perm (Fin (p * 1))}
    (hσ : σ ∈ smallCosetFinset q) (τ : Equiv.Perm (Fin (p * 1))) :
    τ ∈ smallCosetFinset q ↔ τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P := by
  let H : Subgroup (Equiv.Perm (Fin (p * 1))) := P
  rw [mem_smallCosetFinset] at hσ ⊢
  change DoubleCoset.mk H H τ = q.1 ↔ τ ∈ DoubleCoset.doubleCoset σ (H : Set _) H
  have hσ' : DoubleCoset.mk H H σ = q.1 := hσ
  rw [← hσ', ← PaperLib.DoubleCoset.quotToDoubleCoset_mk H H σ,
    DoubleCoset.mem_quotToDoubleCoset_iff]

private lemma eq_of_mem_smallCosetFinset' {P : Sylow p (Equiv.Perm (Fin (p * 1)))}
    {q₁ q₂ : SmallCosetQuot p P} {σ : Equiv.Perm (Fin (p * 1))}
    (h1 : σ ∈ smallCosetFinset q₁) (h2 : σ ∈ smallCosetFinset q₂) : q₁ = q₂ := by
  rw [mem_smallCosetFinset] at h1 h2
  exact Subtype.ext (h1.symm.trans h2)

private lemma vecMul_pow_of_left_eigenvector {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (v : S → ℝ) (μ : ℝ) (hv : v ᵥ* M = μ • v) (t : ℕ) :
    v ᵥ* (M ^ t) = (μ ^ t) • v := by
  induction t with
  | zero => simp [pow_zero]
  | succ t ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hv, smul_smul, pow_succ',
      mul_comm]

private lemma vecMul_pow_left_eigenvector_transpose {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (v : S → ℝ) (μ : ℝ)
    (hv : v ∈ Module.End.eigenspace (Matrix.toLin' Mᵀ) μ) (t : ℕ) :
    v ᵥ* (M ^ t) = (μ ^ t) • v := by
  refine vecMul_pow_of_left_eigenvector M v μ ?_ t
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.mulVec_transpose] at hv
  exact hv

private lemma row_eq_single_vecMul_pow {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (σ : S) (t : ℕ) :
    (M ^ t) σ = (Pi.single σ (1 : ℝ)) ᵥ* (M ^ t) := by
  ext τ
  rw [Matrix.vecMul, dotProduct]
  symm
  rw [Finset.sum_eq_single σ (fun ρ _ hρ ↦ by simp [hρ])
    (fun h ↦ absurd (Finset.mem_univ σ) h)]
  simp

/-- **Exact `t`-step row on a small double coset**: for primes `5 ≤ p`, `|P σ P| = p`, and `1 ≤
t`. -/
theorem sylowBurnsideMatrix_pow_k_one_of_card_eq_p [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) {σ : Equiv.Perm (Fin (p * 1))}
    (hcard : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p) {t : ℕ} (ht : 1 ≤ t) :
    let _ : DecidablePred (· ∈ DoubleCoset.doubleCoset σ (P : Set _) P) := Classical.decPred _
    (sylowBurnsideMatrix p 1 (P : Subgroup _) ^ t) σ = fun τ ↦
      (1 - 1 / (p : ℝ)) ^ t *
          ((if τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P then 1 / (p : ℝ) else 0) -
            (if τ ∈ smallFiberFinset P then 1 / ((p : ℝ) * (kOneCountSmall p : ℝ)) else 0)) +
        ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
          (kOneEigValThree p) ^ t * kOneLeftVecThree P τ +
        sylowBurnsideStatDist p 1 (P : Subgroup _) τ := by
  classical
  intro _
  let M := sylowBurnsideMatrix p 1 (P : Subgroup _)
  let π := sylowBurnsideStatDist p 1 (P : Subgroup _)
  have hE := eigenspace_sylowBurnsideMatrix_transpose_k_one hp5 P
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hn1_ne : (kOneCountSmall p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (kOneCountSmall_pos p).ne'
  have hn2_ne : (kOneCountLarge p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (kOneCountLarge_pos p hp5).ne'
  have hZ_ne : (kOneCountSmall p : ℝ) + kOneCountLarge p ≠ 0 := by positivity
  have hσ : σ ∈ smallFiberFinset P := (mem_smallFiberFinset P σ).mpr hcard
  let q₀ := smallCosetOf' P σ hσ
  have hσq₀ : σ ∈ smallCosetFinset q₀ := mem_smallCosetFinset_smallCosetOf' P hσ
  let u₀ : Equiv.Perm (Fin (p * 1)) → ℝ := fun τ ↦
    (Pi.single σ (1 : ℝ) : Equiv.Perm (Fin (p * 1)) → ℝ) τ -
      if τ ∈ smallCosetFinset q₀ then 1 / (p : ℝ) else 0
  let u₂ : Equiv.Perm (Fin (p * 1)) → ℝ := fun τ ↦
    (if τ ∈ smallCosetFinset q₀ then 1 / (p : ℝ) else 0) -
      (if τ ∈ smallFiberFinset P then 1 / ((p : ℝ) * (kOneCountSmall p : ℝ)) else 0)
  have hu₀_mem : u₀ ∈ kOneEigSpaceZero P := by
    refine ⟨fun q ↦ ?_, ?_⟩
    · simp only [u₀, Finset.sum_sub_distrib, Pi.single_apply]
      by_cases hq : q = q₀
      · subst hq
        rw [Finset.sum_ite_eq', ite_eq_left hσq₀, Finset.sum_ite_mem, Finset.inter_self,
          Finset.sum_const, card_smallCosetFinset, nsmul_eq_mul]
        field_simp [hp_ne]; ring
      · have hσ_not : σ ∉ smallCosetFinset q := fun hm ↦
          hq (eq_of_mem_smallCosetFinset' hm hσq₀)
        have hsum0 : ∑ τ ∈ smallCosetFinset q,
            (if τ ∈ smallCosetFinset q₀ then 1 / (p : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun τ hτ ↦ ite_eq_right fun hm ↦
            hq (eq_of_mem_smallCosetFinset' hτ hm)
        rw [Finset.sum_ite_eq', ite_eq_right hσ_not, hsum0, sub_zero]
    · refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      have hτ_notA : τ ∉ smallFiberFinset P := by rw [largeFiberFinset_def] at hτ; simpa using hτ
      have hτ_ne_σ : τ ≠ σ := fun h ↦ hτ_notA (h ▸ hσ)
      have hτ_notq₀ : τ ∉ smallCosetFinset q₀ := fun h ↦
        hτ_notA (mem_smallFiberFinset_of_mem_smallCosetFinset P h)
      simp [u₀, Pi.single_apply, hτ_ne_σ, hτ_notq₀]
  have hu₂_mem : u₂ ∈ kOneEigSpaceTwo P := by
    rw [mem_kOneEigSpaceTwo_iff]
    let c : SmallCosetQuot p P → ℝ := fun q ↦
      (if q = q₀ then 1 / (p : ℝ) else 0) - 1 / ((p : ℝ) * (kOneCountSmall p : ℝ))
    refine ⟨c, ?_, ?_⟩
    · simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, card_smallCosetQuot, nsmul_eq_mul]
      field_simp [hp_ne, hn1_ne]; ring
    · ext τ
      by_cases hτ : τ ∈ smallFiberFinset P
      · let q₁ := smallCosetOf' P τ hτ
        have hτq₁ : τ ∈ smallCosetFinset q₁ := mem_smallCosetFinset_smallCosetOf' P hτ
        rw [Finset.sum_eq_single q₁ (fun q' _ hne_q' ↦ ite_eq_right fun hm ↦
          hne_q' (eq_of_mem_smallCosetFinset' hm hτq₁)) (fun hn ↦ absurd (Finset.mem_univ q₁) hn),
          ite_eq_left hτq₁]
        have hiff : τ ∈ smallCosetFinset q₀ ↔ q₁ = q₀ :=
          ⟨fun h ↦ eq_of_mem_smallCosetFinset' hτq₁ h, fun h ↦ h ▸ hτq₁⟩
        simp only [u₂, c, hτ, ↓reduceIte, hiff]
      · have hzero : (∑ q : SmallCosetQuot p P, if τ ∈ smallCosetFinset q then c q else 0) = 0 :=
          Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun hm ↦
            hτ (mem_smallFiberFinset_of_mem_smallCosetFinset P hm)
        have hτ_notq₀ : τ ∉ smallCosetFinset q₀ := fun h ↦
          hτ (mem_smallFiberFinset_of_mem_smallCosetFinset P h)
        simp [u₂, hτ, hτ_notq₀, hzero]
  have hdecomp : Pi.single σ (1 : ℝ) =
      u₀ + u₂ + ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) + kOneCountLarge p)) •
        kOneLeftVecThree P + π := by
    ext τ
    rw [kOneLeftVecThree_def]
    simp only [u₀, u₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases (card_doubleCoset_k_one_eq_or p P τ).2 with hτ_card | hτ_card
    · have hτA : τ ∈ smallFiberFinset P := (mem_smallFiberFinset P τ).mpr hτ_card
      have hτB : τ ∉ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hτA
      have hπ : π τ = (((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ))⁻¹ :=
        sylowBurnsideStatDist_k_one_of_card_eq_p p P hτ_card
      simp only [π, hπ, hτA, hτB, ↓reduceIte, sub_zero]
      field_simp [hp_ne, hn1_ne, hZ_ne]; ring
    · have hτA : τ ∉ smallFiberFinset P := by
        rw [mem_smallFiberFinset, hτ_card]; exact ne_of_gt (by nlinarith [hp.out.one_lt])
      have hτB : τ ∈ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hτA
      have hτ_notq₀ : τ ∉ smallCosetFinset q₀ := fun h ↦
        hτA (mem_smallFiberFinset_of_mem_smallCosetFinset P h)
      have hπ : π τ = (((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ) ^ 2)⁻¹ :=
        sylowBurnsideStatDist_k_one_of_card_eq_sq p P hτ_card
      simp only [π, hπ, hτA, hτB, hτ_notq₀, ↓reduceIte, zero_sub]
      field_simp [hp_ne, hn2_ne, hZ_ne]; ring
  have hu₀_eig : u₀ ∈ Module.End.eigenspace (Matrix.toLin' Mᵀ) 0 := by
    rw [hE.2.2.2.1.1]; exact hu₀_mem
  have hu₂_eig : u₂ ∈ Module.End.eigenspace (Matrix.toLin' Mᵀ) (kOneEigValTwo p) := by
    rw [hE.2.1.1]; exact hu₂_mem
  have hu₃_eig :
      kOneLeftVecThree P ∈ Module.End.eigenspace (Matrix.toLin' Mᵀ) (kOneEigValThree p) := by
    rw [hE.2.2.1.1]; exact Submodule.mem_span_singleton_self _
  have hπ_eig : π ∈ Module.End.eigenspace (Matrix.toLin' Mᵀ) 1 := by
    rw [hE.1.1]; exact Submodule.mem_span_singleton_self _
  have hp0 : u₀ ᵥ* (M ^ t) = 0 := by
    rw [vecMul_pow_left_eigenvector_transpose M u₀ 0 hu₀_eig t,
      zero_pow (by omega : t ≠ 0), zero_smul]
  have hp2 : u₂ ᵥ* (M ^ t) = (kOneEigValTwo p ^ t) • u₂ :=
    vecMul_pow_left_eigenvector_transpose M u₂ (kOneEigValTwo p) hu₂_eig t
  have hp3 : kOneLeftVecThree P ᵥ* (M ^ t) = (kOneEigValThree p ^ t) • kOneLeftVecThree P :=
    vecMul_pow_left_eigenvector_transpose M _ (kOneEigValThree p) hu₃_eig t
  have hp1 : π ᵥ* (M ^ t) = π := by
    rw [vecMul_pow_left_eigenvector_transpose M π 1 hπ_eig t, one_pow, one_smul]
  dsimp only [M, π] at hdecomp hp0 hp2 hp3 hp1
  rw [row_eq_single_vecMul_pow, hdecomp]
  simp only [Matrix.add_vecMul, Matrix.smul_vecMul, hp0, hp2, hp3, hp1, zero_add]
  ext τ
  simp only [u₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, kOneEigValTwo_def]
  simp only [mem_smallCosetFinset_iff_doubleCoset' P q₀ hσq₀ τ]
  ring

/-- **Exact `t`-step row on a large double coset**: for primes `5 ≤ p`, `|P σ P| = p²`, and `1 ≤
t`. -/
theorem sylowBurnsideMatrix_pow_k_one_of_card_eq_sq [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) {σ : Equiv.Perm (Fin (p * 1))}
    (hcard : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p ^ 2) {t : ℕ} (ht : 1 ≤ t) :
    (sylowBurnsideMatrix p 1 (P : Subgroup _) ^ t) σ = fun τ ↦
      -((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
          (kOneEigValThree p) ^ t * kOneLeftVecThree P τ +
        sylowBurnsideStatDist p 1 (P : Subgroup _) τ := by
  classical
  let M := sylowBurnsideMatrix p 1 (P : Subgroup _)
  let π := sylowBurnsideStatDist p 1 (P : Subgroup _)
  have hE := eigenspace_sylowBurnsideMatrix_transpose_k_one hp5 P
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hn1_ne : (kOneCountSmall p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (kOneCountSmall_pos p).ne'
  have hn2_ne : (kOneCountLarge p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (kOneCountLarge_pos p hp5).ne'
  have hZ_ne : (kOneCountSmall p : ℝ) + kOneCountLarge p ≠ 0 := by positivity
  have hσ : σ ∈ largeFiberFinset P := by
    rw [mem_largeFiberFinset, hcard]; exact ne_of_gt (by nlinarith [hp.out.one_lt])
  let u₀ : Equiv.Perm (Fin (p * 1)) → ℝ := fun τ ↦
    (Pi.single σ (1 : ℝ) : Equiv.Perm (Fin (p * 1)) → ℝ) τ - if τ ∈ largeFiberFinset P then
      1 / ((p : ℝ) ^ 2 * (kOneCountLarge p : ℝ)) else 0
  have hu₀_mem : u₀ ∈ kOneEigSpaceZero P := by
    refine ⟨fun q ↦ ?_, ?_⟩
    · refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      have hτA := mem_smallFiberFinset_of_mem_smallCosetFinset P hτ
      have hτ_notB : τ ∉ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hτA
      have hτ_ne_σ : τ ≠ σ := fun h ↦ hτ_notB (h ▸ hσ)
      simp [u₀, Pi.single_apply, hτ_ne_σ, hτ_notB]
    · simp only [u₀, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq', ite_eq_left hσ,
        Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, card_largeFiberFinset,
        Nat.cast_mul, Nat.cast_pow, nsmul_eq_mul]
      field_simp [hp_ne, hn2_ne]; ring
  have hdecomp : Pi.single σ (1 : ℝ) =
      u₀ + (-((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + kOneCountLarge p))) •
        kOneLeftVecThree P + π := by
    ext τ
    rw [kOneLeftVecThree_def]
    simp only [u₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases (card_doubleCoset_k_one_eq_or p P τ).2 with hτ_card | hτ_card
    · have hτA : τ ∈ smallFiberFinset P := (mem_smallFiberFinset P τ).mpr hτ_card
      have hτB : τ ∉ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hτA
      have hπ : π τ = (((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ))⁻¹ :=
        sylowBurnsideStatDist_k_one_of_card_eq_p p P hτ_card
      simp only [π, hπ, hτA, hτB, ↓reduceIte, sub_zero]
      field_simp [hp_ne, hn1_ne, hZ_ne]; ring
    · have hτA : τ ∉ smallFiberFinset P := by
        rw [mem_smallFiberFinset, hτ_card]; exact ne_of_gt (by nlinarith [hp.out.one_lt])
      have hτB : τ ∈ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hτA
      have hπ : π τ = (((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ) ^ 2)⁻¹ :=
        sylowBurnsideStatDist_k_one_of_card_eq_sq p P hτ_card
      simp only [π, hπ, hτA, hτB, ↓reduceIte, zero_sub]
      field_simp [hp_ne, hn2_ne, hZ_ne]; ring
  have hu₀_eig : u₀ ∈ Module.End.eigenspace (Matrix.toLin' Mᵀ) 0 := by
    rw [hE.2.2.2.1.1]; exact hu₀_mem
  have hu₃_eig :
      kOneLeftVecThree P ∈ Module.End.eigenspace (Matrix.toLin' Mᵀ) (kOneEigValThree p) := by
    rw [hE.2.2.1.1]; exact Submodule.mem_span_singleton_self _
  have hπ_eig : π ∈ Module.End.eigenspace (Matrix.toLin' Mᵀ) 1 := by
    rw [hE.1.1]; exact Submodule.mem_span_singleton_self _
  have hp0 : u₀ ᵥ* (M ^ t) = 0 := by
    rw [vecMul_pow_left_eigenvector_transpose M u₀ 0 hu₀_eig t,
      zero_pow (by omega : t ≠ 0), zero_smul]
  have hp3 : kOneLeftVecThree P ᵥ* (M ^ t) = (kOneEigValThree p ^ t) • kOneLeftVecThree P :=
    vecMul_pow_left_eigenvector_transpose M _ (kOneEigValThree p) hu₃_eig t
  have hp1 : π ᵥ* (M ^ t) = π := by
    rw [vecMul_pow_left_eigenvector_transpose M π 1 hπ_eig t, one_pow, one_smul]
  dsimp only [M, π] at hdecomp hp0 hp3 hp1
  rw [row_eq_single_vecMul_pow, hdecomp]
  simp only [Matrix.add_vecMul, Matrix.smul_vecMul, hp0, hp3, hp1, zero_add]
  ext τ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end KOnePowers

/-! ### 2. Exact total-variation formula (`eq:exact`, all primes `p`) and `p = 2` boundary -/

section KOneExactTV

variable {p : ℕ}

private lemma tvDistVec_sylowBurnsideMatrix_k_one_of_five_le [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) (σ : Equiv.Perm (Fin (p * 1))) {t : ℕ}
    (ht : 1 ≤ t) :
    ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p 1 (P : Subgroup _) ^ t) σ)
        (sylowBurnsideStatDist p 1 (P : Subgroup _)) =
      if Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p then
        (1 - 1 / (kOneCountSmall p : ℝ)) * (1 - 1 / (p : ℝ)) ^ t +
          ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) *
            ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ)))) *
            (kOneEigValThree p) ^ t
      else
        ((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
          (kOneEigValThree p) ^ t := by
  classical
  let M := sylowBurnsideMatrix p 1 (P : Subgroup _)
  let π := sylowBurnsideStatDist p 1 (P : Subgroup _)
  have hsum : ∑ τ : Equiv.Perm (Fin (p * 1)), (M ^ t) σ τ =
      ∑ τ : Equiv.Perm (Fin (p * 1)), π τ := by
    rw [((isStochasticMatrix_sylowBurnsideMatrix p 1 (P : Subgroup _)).pow t).row_sum σ,
      (isProbDist_sylowBurnsideStatDist p 1 (P : Subgroup _)).sum_eq_one]
  rw [ProbabilityTheory.tvDistVec_eq_sum_max_sub_zero hsum]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hn1_pos : (0 : ℝ) < kOneCountSmall p := Nat.cast_pos.mpr (kOneCountSmall_pos p)
  have hn1_ne : (kOneCountSmall p : ℝ) ≠ 0 := hn1_pos.ne'
  have hn2_pos : (0 : ℝ) < kOneCountLarge p := Nat.cast_pos.mpr (kOneCountLarge_pos p hp5)
  have hn2_ne : (kOneCountLarge p : ℝ) ≠ 0 := hn2_pos.ne'
  have hZ_pos : (0 : ℝ) < (kOneCountSmall p : ℝ) + kOneCountLarge p := by positivity
  have hZ_ne : (kOneCountSmall p : ℝ) + kOneCountLarge p ≠ 0 := hZ_pos.ne'
  have hlam3_pos : 0 < kOneEigValThree p := kOneEigValThree_pos p hp5
  have hlam3_lt2 : kOneEigValThree p < kOneEigValTwo p := kOneEigValThree_lt_kOneEigValTwo p
  have hlam2_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
    rw [sub_nonneg, one_div]
    exact inv_le_one_of_one_le₀ this
  have hlam3_pow_le : (kOneEigValThree p) ^ t ≤ (1 - 1 / (p : ℝ)) ^ t := by
    rw [← kOneEigValTwo_def]
    exact pow_le_pow_left₀ hlam3_pos.le hlam3_lt2.le t
  rcases (card_doubleCoset_k_one_eq_or p P σ).2 with hcard | hcard
  · rw [ite_eq_left hcard, sylowBurnsideMatrix_pow_k_one_of_card_eq_p hp5 P hcard ht]
    have hσ : σ ∈ smallFiberFinset P := (mem_smallFiberFinset P σ).mpr hcard
    let q₀ := smallCosetOf' P σ hσ
    have hσq₀ : σ ∈ smallCosetFinset q₀ := mem_smallCosetFinset_smallCosetOf' P hσ
    have hdiff_mem {τ : Equiv.Perm (Fin (p * 1))}
        (hτ : τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P) :
        max ((1 - 1 / (p : ℝ)) ^ t * ((1 / (p : ℝ)) - 1 / ((p : ℝ) * (kOneCountSmall p : ℝ))) +
          ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
            (kOneEigValThree p) ^ t * kOneLeftVecThree P τ) 0 =
        (1 - 1 / (p : ℝ)) ^ t * ((1 - 1 / (kOneCountSmall p : ℝ)) / (p : ℝ)) +
          ((kOneCountLarge p : ℝ) /
            ((p : ℝ) * (kOneCountSmall p : ℝ) *
              ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ)))) *
            (kOneEigValThree p) ^ t := by
      have hτA : τ ∈ smallFiberFinset P := by
        rw [mem_smallFiberFinset,
          show DoubleCoset.doubleCoset τ (P : Set _) P =
            DoubleCoset.doubleCoset σ (P : Set _) P from DoubleCoset.doubleCoset_eq_of_mem hτ,
          hcard]
      have hτB : τ ∉ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hτA
      have hL : kOneLeftVecThree P τ = 1 / ((p : ℝ) * (kOneCountSmall p : ℝ)) := by
        rw [kOneLeftVecThree_def]; simp [hτA, hτB]
      rw [hL]
      have h1_le_n1 : (1 : ℝ) ≤ kOneCountSmall p := by
        rw [kOneCountSmall_def, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
        have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        linarith
      have hnonneg : 0 ≤ (1 - 1 / (p : ℝ)) ^ t * ((1 / (p : ℝ)) -
            1 / ((p : ℝ) * (kOneCountSmall p : ℝ))) +
          ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
            (kOneEigValThree p) ^ t * (1 / ((p : ℝ) * (kOneCountSmall p : ℝ))) := by
        have ht1 : 0 ≤ (1 - 1 / (p : ℝ)) ^ t := pow_nonneg hlam2_nonneg t
        have ht2 : 0 ≤ 1 / (p : ℝ) - 1 / ((p : ℝ) * (kOneCountSmall p : ℝ)) := by
          rw [sub_nonneg, one_div, one_div]
          exact inv_anti₀ hp_pos (le_mul_of_one_le_right hp_pos.le h1_le_n1)
        have ht3 : 0 ≤ ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) +
            (kOneCountLarge p : ℝ))) * (kOneEigValThree p) ^ t *
            (1 / ((p : ℝ) * (kOneCountSmall p : ℝ))) := by positivity
        exact add_nonneg (mul_nonneg ht1 ht2) ht3
      rw [max_eq_left hnonneg]
      field_simp [hp_ne, hn1_ne, hZ_ne]
    have hdiff_not {τ : Equiv.Perm (Fin (p * 1))}
        (hτ : τ ∉ DoubleCoset.doubleCoset σ (P : Set _) P) :
        max ((1 - 1 / (p : ℝ)) ^ t * (0 -
            (if τ ∈ smallFiberFinset P then 1 / ((p : ℝ) * (kOneCountSmall p : ℝ)) else 0)) +
          ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
            (kOneEigValThree p) ^ t * kOneLeftVecThree P τ) 0 = 0 := by
      rw [max_eq_right]
      rcases (card_doubleCoset_k_one_eq_or p P τ).2 with hτ_card | hτ_card
      · have hτA : τ ∈ smallFiberFinset P := (mem_smallFiberFinset P τ).mpr hτ_card
        have hτB : τ ∉ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hτA
        have hL : kOneLeftVecThree P τ = 1 / ((p : ℝ) * (kOneCountSmall p : ℝ)) := by
          rw [kOneLeftVecThree_def]; simp [hτA, hτB]
        simp only [hτA, ↓reduceIte, zero_sub, hL]
        have hfrac : (kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ)) ≤
            1 := (div_le_one hZ_pos).mpr (by linarith)
        have hbound : ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
            (kOneEigValThree p) ^ t ≤ (1 - 1 / (p : ℝ)) ^ t :=
          (mul_le_mul_of_nonneg_right hfrac (pow_nonneg hlam3_pos.le t)).trans
            (by simpa using hlam3_pow_le)
        nlinarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) * (kOneCountSmall p : ℝ)) by positivity]
      · have hτA : τ ∉ smallFiberFinset P := by
          rw [mem_smallFiberFinset, hτ_card]; exact ne_of_gt (by nlinarith [hp.out.one_lt])
        have hτB : τ ∈ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hτA
        have hL : kOneLeftVecThree P τ = -(1 / ((p : ℝ) ^ 2 * (kOneCountLarge p : ℝ))) := by
          rw [kOneLeftVecThree_def]; simp [hτA, hτB]
        simp only [hτA, ↓reduceIte, sub_self, mul_zero, zero_add, hL]
        have : 0 ≤ ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
            (kOneEigValThree p) ^ t * (1 / ((p : ℝ) ^ 2 * (kOneCountLarge p : ℝ))) := by
          positivity
        linarith
    rw [← Finset.sum_add_sum_compl (smallCosetFinset q₀)]
    have hsum_in : ∑ τ ∈ smallCosetFinset q₀,
        max (((1 - 1 / (p : ℝ)) ^ t *
          ((if τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P then 1 / (p : ℝ) else 0) -
            (if τ ∈ smallFiberFinset P then 1 / ((p : ℝ) * (kOneCountSmall p : ℝ)) else 0)) +
          ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
            (kOneEigValThree p) ^ t * kOneLeftVecThree P τ + π τ) - π τ) 0 =
        (p : ℝ) * ((1 - 1 / (p : ℝ)) ^ t * ((1 - 1 / (kOneCountSmall p : ℝ)) / (p : ℝ)) +
          ((kOneCountLarge p : ℝ) /
            ((p : ℝ) * (kOneCountSmall p : ℝ) *
              ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ)))) *
            (kOneEigValThree p) ^ t) := by
      have hcon : ∑ τ ∈ smallCosetFinset q₀,
          max (((1 - 1 / (p : ℝ)) ^ t *
            ((if τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P then 1 / (p : ℝ) else 0) -
              (if τ ∈ smallFiberFinset P then 1 / ((p : ℝ) * (kOneCountSmall p : ℝ)) else 0)) +
            ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
              (kOneEigValThree p) ^ t * kOneLeftVecThree P τ + π τ) - π τ) 0 =
          ∑ _τ ∈ smallCosetFinset q₀,
            ((1 - 1 / (p : ℝ)) ^ t * ((1 - 1 / (kOneCountSmall p : ℝ)) / (p : ℝ)) +
              ((kOneCountLarge p : ℝ) /
                ((p : ℝ) * (kOneCountSmall p : ℝ) *
                  ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ)))) *
                (kOneEigValThree p) ^ t) := by
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hm := (mem_smallCosetFinset_iff_doubleCoset' P q₀ hσq₀ τ).mp hτ
        have hτA : τ ∈ smallFiberFinset P := mem_smallFiberFinset_of_mem_smallCosetFinset P hτ
        rw [add_sub_cancel_right, ite_eq_left hm, ite_eq_left hτA]
        exact hdiff_mem hm
      rw [hcon, Finset.sum_const, card_smallCosetFinset, nsmul_eq_mul]
    have hsum_out : ∑ τ ∈ (smallCosetFinset q₀)ᶜ,
        max (((1 - 1 / (p : ℝ)) ^ t *
          ((if τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P then 1 / (p : ℝ) else 0) -
            (if τ ∈ smallFiberFinset P then 1 / ((p : ℝ) * (kOneCountSmall p : ℝ)) else 0)) +
          ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
            (kOneEigValThree p) ^ t * kOneLeftVecThree P τ + π τ) - π τ) 0 = 0 := by
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      have hnot : τ ∉ DoubleCoset.doubleCoset σ (P : Set _) P := fun hm ↦
        (Finset.mem_compl.mp hτ) ((mem_smallCosetFinset_iff_doubleCoset' P q₀ hσq₀ τ).mpr hm)
      rw [add_sub_cancel_right, ite_eq_right hnot]
      exact hdiff_not hnot
    change (∑ τ ∈ smallCosetFinset q₀, max _ 0) +
        (∑ τ ∈ (smallCosetFinset q₀)ᶜ, max _ 0) = _
    rw [hsum_in, hsum_out, add_zero]
    field_simp [hp_ne, hn1_ne, hZ_ne]
  · have hne : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) ≠ p := by
      rw [hcard]; exact ne_of_gt (by nlinarith [hp.out.one_lt])
    rw [ite_eq_right hne, sylowBurnsideMatrix_pow_k_one_of_card_eq_sq hp5 P hcard ht]
    rw [← Finset.sum_add_sum_compl (largeFiberFinset P)]
    have hsum_in : ∑ τ ∈ largeFiberFinset P,
        max ((-((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
          (kOneEigValThree p) ^ t * kOneLeftVecThree P τ + π τ) - π τ) 0 =
        ((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
          (kOneEigValThree p) ^ t := by
      have hcon : ∑ τ ∈ largeFiberFinset P,
          max ((-((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
            (kOneEigValThree p) ^ t * kOneLeftVecThree P τ + π τ) - π τ) 0 =
          ∑ _τ ∈ largeFiberFinset P,
            ((kOneCountSmall p : ℝ) /
              ((p : ℝ) ^ 2 * (kOneCountLarge p : ℝ) *
                ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ)))) *
              (kOneEigValThree p) ^ t := by
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hτA : τ ∉ smallFiberFinset P := by rw [largeFiberFinset_def] at hτ; simpa using hτ
        have hL : kOneLeftVecThree P τ = -(1 / ((p : ℝ) ^ 2 * (kOneCountLarge p : ℝ))) := by
          rw [kOneLeftVecThree_def]; simp [hτA, hτ]
        rw [add_sub_cancel_right, hL]
        have hval_nonneg : 0 ≤
            -((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
              (kOneEigValThree p) ^ t * (-(1 / ((p : ℝ) ^ 2 * (kOneCountLarge p : ℝ)))) := by
          have : 0 ≤ ((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
              (kOneEigValThree p) ^ t * (1 / ((p : ℝ) ^ 2 * (kOneCountLarge p : ℝ))) := by
            positivity
          linarith
        rw [max_eq_left hval_nonneg]
        field_simp [hp_ne, hn2_ne, hZ_ne]
      rw [hcon, Finset.sum_const, card_largeFiberFinset, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
      field_simp [hp_ne, hn2_ne, hZ_ne]
    have hsum_out : ∑ τ ∈ (largeFiberFinset P)ᶜ,
        max ((-((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
          (kOneEigValThree p) ^ t * kOneLeftVecThree P τ + π τ) - π τ) 0 = 0 := by
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      have hτA : τ ∈ smallFiberFinset P := by rw [largeFiberFinset_def] at hτ; simpa using hτ
      have hτB : τ ∉ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hτA
      have hL : kOneLeftVecThree P τ = 1 / ((p : ℝ) * (kOneCountSmall p : ℝ)) := by
        rw [kOneLeftVecThree_def]; simp [hτA, hτB]
      rw [add_sub_cancel_right, hL, max_eq_right]
      have : 0 ≤ ((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
          (kOneEigValThree p) ^ t * (1 / ((p : ℝ) * (kOneCountSmall p : ℝ))) := by
        positivity
      linarith
    change (∑ τ ∈ largeFiberFinset P, max _ 0) + (∑ τ ∈ (largeFiberFinset P)ᶜ, max _ 0) = _
    rw [hsum_in, hsum_out, add_zero]

private lemma card_doubleCoset_two_one (P : Sylow 2 (Equiv.Perm (Fin (2 * 1))))
    (σ : Equiv.Perm (Fin (2 * 1))) :
    Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = 2 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  rcases (card_doubleCoset_k_one_eq_or 2 P σ).2 with h2 | h4
  · exact h2
  · exfalso
    let _ : DecidablePred (· ∈ DoubleCoset.doubleCoset σ (P : Set _) P) := Classical.decPred _
    have hle : Fintype.card ↥(DoubleCoset.doubleCoset σ (P : Set _) P) ≤
        Fintype.card (Equiv.Perm (Fin (2 * 1))) :=
      Fintype.card_le_of_injective Subtype.val Subtype.coe_injective
    rw [← Nat.card_eq_fintype_card, h4, Fintype.card_perm, Fintype.card_fin] at hle
    norm_num [Nat.factorial] at hle

private lemma tvDistVec_sylowBurnsideMatrix_k_one_two
    (P : Sylow 2 (Equiv.Perm (Fin (2 * 1)))) (σ : Equiv.Perm (Fin (2 * 1))) {t : ℕ}
    (ht : 1 ≤ t) :
    ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix 2 1 (P : Subgroup _) ^ t) σ)
        (sylowBurnsideStatDist 2 1 (P : Subgroup _)) = 0 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let M := sylowBurnsideMatrix 2 1 (P : Subgroup _)
  let π := sylowBurnsideStatDist 2 1 (P : Subgroup _)
  have hall (ρ τ : Equiv.Perm (Fin (2 * 1))) : M ρ τ = (1 / 2 : ℝ) := by
    have hcard := card_doubleCoset_two_one P ρ
    have hfin : (Finset.univ.filter (· ∈ DoubleCoset.doubleCoset ρ (P : Set _) P)).card = 2 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hcard
    have huniv : Finset.univ.filter (· ∈ DoubleCoset.doubleCoset ρ (P : Set _) P) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [hfin, Fintype.card_perm, Fintype.card_fin]; decide)
    have hmem : τ ∈ DoubleCoset.doubleCoset ρ (P : Set _) P := by
      have : τ ∈ Finset.univ.filter (· ∈ DoubleCoset.doubleCoset ρ (P : Set _) P) := by
        rw [huniv]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp this).2
    dsimp only [M]
    rw [sylowBurnsideMatrix_k_one_of_mem 2 P hcard hmem]
    norm_num [Nat.factorial]
  have hπ (τ : Equiv.Perm (Fin (2 * 1))) : π τ = (1 / 2 : ℝ) := by
    dsimp only [π]
    rw [sylowBurnsideStatDist_k_one_of_card_eq_p 2 P (card_doubleCoset_two_one P τ),
      kOneCountSmall_def, kOneCountLarge_def]
    norm_num [Nat.factorial]
  have hrow1 (ρ : Equiv.Perm (Fin (2 * 1))) : M ρ = π := funext fun τ ↦ (hall ρ τ).trans (hπ τ).symm
  have hrowt : ∀ m ≥ 1, (M ^ m) σ = π := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    induction k with
    | zero => simpa [pow_one] using hrow1 σ
    | succ k ih =>
      rw [pow_succ]
      ext τ
      have hvec : (M ^ (k + 1)) σ = π := ih (by omega)
      have hstep : ((M ^ (k + 1)) * M) σ τ = ∑ ρ, (M ^ (k + 1)) σ ρ * M ρ τ :=
        Matrix.mul_apply
      change ((M ^ (k + 1)) * M) σ τ = π τ
      rw [hstep]
      have hcon : ∑ ρ, (M ^ (k + 1)) σ ρ * M ρ τ = ∑ _ρ, (1 / 2 : ℝ) * (1 / 2) :=
        Finset.sum_congr rfl fun ρ _ ↦ by rw [hvec, hπ ρ, hall ρ τ]
      rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, hπ τ]
      norm_num [Nat.factorial]
  rw [hrowt t ht, ProbabilityTheory.tvDistVec_self]

private lemma card_doubleCoset_three_one (P : Sylow 3 (Equiv.Perm (Fin (3 * 1))))
    (σ : Equiv.Perm (Fin (3 * 1))) :
    Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = 3 := by
  classical
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases (card_doubleCoset_k_one_eq_or 3 P σ).2 with h3 | h9
  · exact h3
  · exfalso
    let _ : DecidablePred (· ∈ DoubleCoset.doubleCoset σ (P : Set _) P) := Classical.decPred _
    have hle : Fintype.card ↥(DoubleCoset.doubleCoset σ (P : Set _) P) ≤
        Fintype.card (Equiv.Perm (Fin (3 * 1))) :=
      Fintype.card_le_of_injective Subtype.val Subtype.coe_injective
    rw [← Nat.card_eq_fintype_card, h9, Fintype.card_perm, Fintype.card_fin] at hle
    norm_num [Nat.factorial] at hle

private lemma tvDistVec_sylowBurnsideMatrix_k_one_three
    (P : Sylow 3 (Equiv.Perm (Fin (3 * 1)))) (σ : Equiv.Perm (Fin (3 * 1))) {t : ℕ}
    (ht : 1 ≤ t) :
    ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix 3 1 (P : Subgroup _) ^ t) σ)
        (sylowBurnsideStatDist 3 1 (P : Subgroup _)) =
      (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ t := by
  classical
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let M := sylowBurnsideMatrix 3 1 (P : Subgroup _)
  let π := sylowBurnsideStatDist 3 1 (P : Subgroup _)
  let Cσ : Finset (Equiv.Perm (Fin (3 * 1))) :=
    Finset.univ.filter (· ∈ DoubleCoset.doubleCoset σ (P : Set _) P)
  have hCσ_mem (τ : Equiv.Perm (Fin (3 * 1))) :
      τ ∈ Cσ ↔ τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P := by simp [Cσ]
  have hCσ_card : Cσ.card = 3 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_doubleCoset_three_one P σ
  have hCσ_compl : (Cσᶜ).card = 3 := by
    have htot := Finset.card_add_card_compl Cσ
    rw [hCσ_card, Fintype.card_perm, Fintype.card_fin] at htot
    have hfac : Nat.factorial (3 * 1) = 6 := by decide
    omega
  have hπ (τ : Equiv.Perm (Fin (3 * 1))) : π τ = (1 / 6 : ℝ) := by
    dsimp only [π]
    rw [sylowBurnsideStatDist_k_one_of_card_eq_p 3 P (card_doubleCoset_three_one P τ),
      kOneCountSmall_def, kOneCountLarge_def]
    norm_num [Nat.factorial]
  have hM_in {ρ τ : Equiv.Perm (Fin (3 * 1))} (hρ : ρ ∈ Cσ) (hτ : τ ∈ Cσ) :
      M ρ τ = (5 / 18 : ℝ) := by
    have hdc : DoubleCoset.doubleCoset ρ (P : Set _) P =
        DoubleCoset.doubleCoset σ (P : Set _) P :=
      DoubleCoset.doubleCoset_eq_of_mem ((hCσ_mem ρ).mp hρ)
    have hm : τ ∈ DoubleCoset.doubleCoset ρ (P : Set _) P := by rw [hdc]; exact (hCσ_mem τ).mp hτ
    dsimp only [M]
    rw [sylowBurnsideMatrix_k_one_of_mem 3 P (card_doubleCoset_three_one P ρ) hm]
    norm_num [Nat.factorial]
  have hM_not {ρ τ : Equiv.Perm (Fin (3 * 1))} (hρ : ρ ∈ Cσ) (hτ : τ ∉ Cσ) :
      M ρ τ = (1 / 18 : ℝ) := by
    have hdc : DoubleCoset.doubleCoset ρ (P : Set _) P =
        DoubleCoset.doubleCoset σ (P : Set _) P :=
      DoubleCoset.doubleCoset_eq_of_mem ((hCσ_mem ρ).mp hρ)
    have hm : τ ∉ DoubleCoset.doubleCoset ρ (P : Set _) P := by
      rw [hdc]; exact (hCσ_mem τ).not.mp hτ
    dsimp only [M]
    rw [sylowBurnsideMatrix_k_one_of_notMem 3 P (card_doubleCoset_three_one P ρ) hm]
    norm_num [Nat.factorial]
  have hM_out_in {ρ τ : Equiv.Perm (Fin (3 * 1))} (hρ : ρ ∉ Cσ) (hτ : τ ∈ Cσ) :
      M ρ τ = (1 / 18 : ℝ) := by
    have hm : τ ∉ DoubleCoset.doubleCoset ρ (P : Set _) P := by
      intro hmem
      apply hρ
      rw [hCσ_mem]
      have h1 := DoubleCoset.doubleCoset_eq_of_mem hmem
      have h2 := DoubleCoset.doubleCoset_eq_of_mem ((hCσ_mem τ).mp hτ)
      have hself := DoubleCoset.mem_doubleCoset_self (P : Subgroup _) (P : Subgroup _) ρ
      rwa [← h1, h2] at hself
    dsimp only [M]
    rw [sylowBurnsideMatrix_k_one_of_notMem 3 P (card_doubleCoset_three_one P ρ) hm]
    norm_num [Nat.factorial]
  have hM_out_out {ρ τ : Equiv.Perm (Fin (3 * 1))} (hρ : ρ ∉ Cσ) (hτ : τ ∉ Cσ) :
      M ρ τ = (5 / 18 : ℝ) := by
    have hsub : Finset.univ.filter (· ∈ DoubleCoset.doubleCoset ρ (P : Set _) P) ⊆ Cσᶜ := by
      intro x hx
      rw [Finset.mem_compl, hCσ_mem]
      intro hxσ
      apply hρ
      rw [hCσ_mem]
      have h1 := DoubleCoset.doubleCoset_eq_of_mem (Finset.mem_filter.mp hx).2
      have h2 := DoubleCoset.doubleCoset_eq_of_mem hxσ
      have hself := DoubleCoset.mem_doubleCoset_self (P : Subgroup _) (P : Subgroup _) ρ
      rwa [← h1, h2] at hself
    have hcard_f : (Finset.univ.filter (· ∈ DoubleCoset.doubleCoset ρ (P : Set _) P)).card = 3 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_doubleCoset_three_one P ρ
    have heq : Finset.univ.filter (· ∈ DoubleCoset.doubleCoset ρ (P : Set _) P) = Cσᶜ :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hm : τ ∈ DoubleCoset.doubleCoset ρ (P : Set _) P := by
      have : τ ∈ Cσᶜ := Finset.mem_compl.mpr hτ
      rw [← heq, Finset.mem_filter] at this
      exact this.2
    dsimp only [M]
    rw [sylowBurnsideMatrix_k_one_of_mem 3 P (card_doubleCoset_three_one P ρ) hm]
    norm_num [Nat.factorial]
  let v₀ : Equiv.Perm (Fin (3 * 1)) → ℝ := fun τ ↦ if τ ∈ Cσ then 1 / 6 else -(1 / 6)
  have hv₀_eig : v₀ ᵥ* M = (2 / 3 : ℝ) • v₀ := by
    ext τ
    rw [Matrix.vecMul, dotProduct, ← Finset.sum_add_sum_compl Cσ, Pi.smul_apply, smul_eq_mul]
    by_cases hτ : τ ∈ Cσ
    · have h1 : ∑ ρ ∈ Cσ, v₀ ρ * M ρ τ = ∑ _ρ ∈ Cσ, (1 / 6 : ℝ) * (5 / 18) :=
        Finset.sum_congr rfl fun ρ hρ ↦ by simp [v₀, hρ, hM_in hρ hτ]
      have h2 : ∑ ρ ∈ Cσᶜ, v₀ ρ * M ρ τ = ∑ _ρ ∈ Cσᶜ, (-(1 / 6 : ℝ)) * (1 / 18) :=
        Finset.sum_congr rfl fun ρ hρ ↦ by
          have hρ' := Finset.mem_compl.mp hρ
          simp [v₀, hρ', hM_out_in hρ' hτ]
      rw [h1, h2, Finset.sum_const, Finset.sum_const, hCσ_card, hCσ_compl, nsmul_eq_mul,
        nsmul_eq_mul]
      simp [v₀, hτ]; norm_num
    · have h1 : ∑ ρ ∈ Cσ, v₀ ρ * M ρ τ = ∑ _ρ ∈ Cσ, (1 / 6 : ℝ) * (1 / 18) :=
        Finset.sum_congr rfl fun ρ hρ ↦ by simp [v₀, hρ, hM_not hρ hτ]
      have h2 : ∑ ρ ∈ Cσᶜ, v₀ ρ * M ρ τ = ∑ _ρ ∈ Cσᶜ, (-(1 / 6 : ℝ)) * (5 / 18) :=
        Finset.sum_congr rfl fun ρ hρ ↦ by
          have hρ' := Finset.mem_compl.mp hρ
          simp [v₀, hρ', hM_out_out hρ' hτ]
      rw [h1, h2, Finset.sum_const, Finset.sum_const, hCσ_card, hCσ_compl, nsmul_eq_mul,
        nsmul_eq_mul]
      simp [v₀, hτ]; norm_num
  have hrow1 : M σ = π + (2 / 3 : ℝ) • v₀ := by
    ext τ
    have hσ : σ ∈ Cσ := (hCσ_mem σ).mpr (DoubleCoset.mem_doubleCoset_self _ _ _)
    by_cases hτ : τ ∈ Cσ
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hπ τ, v₀, hτ, ↓reduceIte]
      rw [hM_in hσ hτ]; norm_num
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hπ τ, v₀, hτ, ↓reduceIte]
      rw [hM_not hσ hτ]; norm_num
  have hrowt : ∀ m ≥ 1, (M ^ m) σ = π + ((2 / 3 : ℝ) ^ m) • v₀ := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    induction k with
    | zero => simpa [pow_one] using hrow1
    | succ k ih =>
      have hprev : (M ^ (k + 1)) σ = π + ((2 / 3 : ℝ) ^ (k + 1)) • v₀ := ih (by omega)
      have hmul : (M ^ (k + 1 + 1)) σ = ((M ^ (k + 1)) σ) ᵥ* M := by
        ext τ
        rw [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
      have hπ_stat : π ᵥ* M = π := by
        ext τ
        rw [Matrix.vecMul, dotProduct, ← Finset.sum_add_sum_compl Cσ]
        by_cases hτ : τ ∈ Cσ
        · have h1 : ∑ ρ ∈ Cσ, π ρ * M ρ τ = ∑ _ρ ∈ Cσ, (1 / 6 : ℝ) * (5 / 18) :=
            Finset.sum_congr rfl fun ρ hρ ↦ by rw [hπ ρ, hM_in hρ hτ]
          have h2 : ∑ ρ ∈ Cσᶜ, π ρ * M ρ τ = ∑ _ρ ∈ Cσᶜ, (1 / 6 : ℝ) * (1 / 18) :=
            Finset.sum_congr rfl fun ρ hρ ↦ by
              rw [hπ ρ, hM_out_in (Finset.mem_compl.mp hρ) hτ]
          rw [h1, h2, Finset.sum_const, Finset.sum_const, hCσ_card, hCσ_compl, nsmul_eq_mul,
            nsmul_eq_mul, hπ τ]
          norm_num
        · have h1 : ∑ ρ ∈ Cσ, π ρ * M ρ τ = ∑ _ρ ∈ Cσ, (1 / 6 : ℝ) * (1 / 18) :=
            Finset.sum_congr rfl fun ρ hρ ↦ by rw [hπ ρ, hM_not hρ hτ]
          have h2 : ∑ ρ ∈ Cσᶜ, π ρ * M ρ τ = ∑ _ρ ∈ Cσᶜ, (1 / 6 : ℝ) * (5 / 18) :=
            Finset.sum_congr rfl fun ρ hρ ↦ by
              rw [hπ ρ, hM_out_out (Finset.mem_compl.mp hρ) hτ]
          rw [h1, h2, Finset.sum_const, Finset.sum_const, hCσ_card, hCσ_compl, nsmul_eq_mul,
            nsmul_eq_mul, hπ τ]
          norm_num
      rw [hmul, hprev, Matrix.add_vecMul, Matrix.smul_vecMul, hπ_stat, hv₀_eig, smul_smul,
        mul_comm ((2 / 3 : ℝ) ^ (k + 1)) (2 / 3), ← pow_succ']
  rw [hrowt t ht, ProbabilityTheory.tvDistVec_apply]
  have habs (τ : Equiv.Perm (Fin (3 * 1))) :
      |(π + ((2 / 3 : ℝ) ^ t) • v₀) τ - π τ| = (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ t := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) t)]
    by_cases hτ : τ ∈ Cσ <;> simp [v₀, hτ] <;> ring
  rw [Finset.sum_congr rfl fun τ _ ↦ habs τ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have hfac : (Nat.factorial (3 * 1) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac]; ring

/-- **Exact `k = 1` total-variation distance formula**: for **every** prime
`p`, every Sylow `p`-subgroup `P : Sylow p S_p`, every `σ ∈ S_p`, and every `t ≥ 1`,
`‖P^t_σ - π‖_TV` equals `(1 - 1/n₁)(1 - 1/p)^t + (n₂ / (n₁(n₁ + n₂))) λ₃^t` when `|P σ P| = p`,
and `(n₁ / (n₁ + n₂)) λ₃^t` when `|P σ P| = p²`. -/
theorem tvDistVec_sylowBurnsideMatrix_k_one_eq [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) (σ : Equiv.Perm (Fin (p * 1))) {t : ℕ}
    (ht : 1 ≤ t) :
    ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p 1 (P : Subgroup _) ^ t) σ)
        (sylowBurnsideStatDist p 1 (P : Subgroup _)) =
      if Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p then
        (1 - 1 / (kOneCountSmall p : ℝ)) * (1 - 1 / (p : ℝ)) ^ t +
          ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) *
            ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ)))) *
            (kOneEigValThree p) ^ t
      else
        ((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
          (kOneEigValThree p) ^ t := by
  by_cases hp5 : 5 ≤ p
  · exact tvDistVec_sylowBurnsideMatrix_k_one_of_five_le hp5 P σ ht
  · have hp_cases : p = 2 ∨ p = 3 := by
      have hp2 := hp.out.two_le
      have hlt : p < 5 := by omega
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; exact absurd hp.out (by decide)
    rcases hp_cases with rfl | rfl
    · rw [ite_eq_left (card_doubleCoset_two_one P σ),
        tvDistVec_sylowBurnsideMatrix_k_one_two P σ ht,
        kOneCountSmall_def, kOneCountLarge_def]
      norm_num [Nat.factorial]
    · rw [ite_eq_left (card_doubleCoset_three_one P σ),
        tvDistVec_sylowBurnsideMatrix_k_one_three P σ ht,
        kOneCountSmall_def, kOneCountLarge_def]
      norm_num [Nat.factorial]

/-- Branch 1 of `\label{eq:exact}`: when `|P σ P| = p` and `t ≥ 1`. -/
theorem tvDistVec_sylowBurnsideMatrix_k_one_of_card_eq_p [Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) {σ : Equiv.Perm (Fin (p * 1))}
    (hcard : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p) {t : ℕ} (ht : 1 ≤ t) :
    ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p 1 (P : Subgroup _) ^ t) σ)
        (sylowBurnsideStatDist p 1 (P : Subgroup _)) =
      (1 - 1 / (kOneCountSmall p : ℝ)) * (1 - 1 / (p : ℝ)) ^ t +
        ((kOneCountLarge p : ℝ) / ((kOneCountSmall p : ℝ) *
          ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ)))) *
          (kOneEigValThree p) ^ t := by
  rw [tvDistVec_sylowBurnsideMatrix_k_one_eq P σ ht, ite_eq_left hcard]

/-- Branch 2 of `\label{eq:exact}`: when `|P σ P| = p²` and `t ≥ 1`. -/
theorem tvDistVec_sylowBurnsideMatrix_k_one_of_card_eq_sq [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) {σ : Equiv.Perm (Fin (p * 1))}
    (hcard : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p ^ 2) {t : ℕ} (ht : 1 ≤ t) :
    ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p 1 (P : Subgroup _) ^ t) σ)
        (sylowBurnsideStatDist p 1 (P : Subgroup _)) =
      ((kOneCountSmall p : ℝ) / ((kOneCountSmall p : ℝ) + (kOneCountLarge p : ℝ))) *
        (kOneEigValThree p) ^ t := by
  have hne : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) ≠ p := by
    rw [hcard]; exact ne_of_gt (by nlinarith [hp.out.one_lt])
  rw [tvDistVec_sylowBurnsideMatrix_k_one_eq P σ ht, ite_eq_right hne]

/-- **Erratum counterexample for `p = 2, k = 1`**: at `p = 2`, `n₁ = 1`, `n₂ = 0`, `B = ∅`,
`kOneEigValThree 2 = 0`, `kOneRightVecThree P2 = 1` is a nonzero `1`-eigenvector, and
`dim ker(P) = 1 ≠ 2! - 2 = 0`. -/
theorem kOne_eigendecomp_two_counterexample :
    let P2 := sylowBlock 2 1 (by decide)
    let M := sylowBurnsideMatrix 2 1 (P2 : Subgroup _)
    kOneCountLarge 2 = 0 ∧
      largeFiberFinset P2 = ∅ ∧
      kOneEigValThree 2 = 0 ∧
      kOneRightVecThree P2 ≠ 0 ∧
      M *ᵥ kOneRightVecThree P2 = (1 : ℝ) • kOneRightVecThree P2 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) = 1 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) ≠ Nat.factorial 2 - 2 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro P2 M
  have hn1 : kOneCountSmall 2 = 1 := by decide
  have hn2 : kOneCountLarge 2 = 0 := by decide
  have hl3 : kOneEigValThree 2 = 0 := by
    rw [kOneEigValThree_def]; norm_num [Nat.factorial]
  have hcard2 (σ : Equiv.Perm (Fin (2 * 1))) :
      Nat.card (DoubleCoset.doubleCoset σ (P2 : Set _) P2) = 2 :=
    card_doubleCoset_two_one P2 σ
  have hA : smallFiberFinset P2 = Finset.univ := by
    ext σ
    rw [mem_smallFiberFinset]
    exact iff_of_true (hcard2 σ) (Finset.mem_univ σ)
  have hB : largeFiberFinset P2 = ∅ := by rw [largeFiberFinset_def, hA, Finset.compl_univ]
  have hvec : kOneRightVecThree P2 = fun _ ↦ (1 : ℝ) := by
    ext σ; rw [kOneRightVecThree_def]; simp [hA, hB, hn1]
  have hne0 : kOneRightVecThree P2 ≠ 0 := by
    intro h0
    have := congrFun h0 1
    rw [hvec] at this; norm_num at this
  have hM_entry (σ τ : Equiv.Perm (Fin (2 * 1))) : M σ τ = (1 / 2 : ℝ) := by
    have hcard := hcard2 σ
    have huniv :
        Finset.univ.filter (· ∈ DoubleCoset.doubleCoset σ (P2 : Set _) P2) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hcard, Fintype.card_perm,
        Fintype.card_fin]
      decide
    have hmem : τ ∈ DoubleCoset.doubleCoset σ (P2 : Set _) P2 := by
      have : τ ∈ Finset.univ.filter (· ∈ DoubleCoset.doubleCoset σ (P2 : Set _) P2) := by
        rw [huniv]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp this).2
    change sylowBurnsideMatrix 2 1 (P2 : Subgroup _) σ τ = (1 / 2 : ℝ)
    rw [sylowBurnsideMatrix_k_one_of_mem 2 P2 hcard hmem]
    norm_num [Nat.factorial]
  have hmul_one : M *ᵥ kOneRightVecThree P2 = (1 : ℝ) • kOneRightVecThree P2 := by
    ext σ
    rw [Matrix.mulVec, dotProduct, hvec]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, hM_entry σ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.factorial]
  have hrng_eq : LinearMap.range (Matrix.toLin' M) =
      ℝ ∙ (fun _ : Equiv.Perm (Fin (2 * 1)) ↦ (1 : ℝ)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨(1 / 2 : ℝ) * ∑ τ, f τ, ?_⟩
      ext σ
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hM_entry σ τ]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
      rw [Matrix.toLin'_apply, ← hvec, hmul_one, hvec]
      ext _; simp
  have hrng_dim : Module.finrank ℝ (LinearMap.range (Matrix.toLin' M)) = 1 := by
    rw [hrng_eq]
    exact finrank_span_singleton fun h ↦ by simpa using congrFun h 1
  have hrank_null := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
  have hdom : Module.finrank ℝ (Equiv.Perm (Fin (2 * 1)) → ℝ) = 2 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hker_dim : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) = 1 := by omega
  exact ⟨hn2, hB, hl3, hne0, hmul_one, hker_dim, by rw [hker_dim]; decide⟩

end KOneExactTV

end Papers.arxiv_2511_01058
