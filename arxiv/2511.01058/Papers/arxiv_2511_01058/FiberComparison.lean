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

public import Papers.arxiv_2511_01058.LumpedChain

import Papers.arxiv_2511_01058.DoubleCosetBounds

/-!
# Top-Fiber Conditional Uniformity and Total-Variation Lumping Comparison

This module proves conditional uniformity on the maximal double-coset fiber `T(τ) = 2k`, derives
the two-sided total-variation comparison between the full
Sylow--Burnside process and its lumped chain for both
`sylowBlockSubgroup p k` and arbitrary Sylow `p`-subgroups `P : Sylow p (Equiv.Perm (Fin (p * k)))`
(`k < p`), and provides concrete `S_2`, `S_3`, and `S_5` witnesses.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `tvDistVec_lumped_le`, `sylowBurnsideMatrix_pow_top_eq`, `sylowBurnsideStatDist_top_eq`.
* `sylowBurnsideMatrix_pow_cond_top_eq`, `sylowBurnsideStatDist_cond_top_eq`,
  `sylow_pow_cond_top_eq`, `sylow_statDist_cond_top_eq`.
* `tvDistVec_sylowBurnside_le_lumped_add`, `tvDistVec_lumped_le_sylow`,
  `tvDistVec_sylow_le_lumped_add`, `maxTvDist_lumped_le_sylow`, `maxTvDist_sylow_le_lumped_add`.
* `not_surjective_doubleCosetLogMap_two_one`, `not_surjective_doubleCosetLogMap_three_one`,
  `surjective_doubleCosetLogMap_five_one`, `sylowLumpedStatDist_five_one`,
  `sylowLumpedMatrix_five_one`, `sylowBurnsideMatrix_three_one_one`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{lem:conditional}`: `sylowBurnsideMatrix_pow_top_eq`, `sylowBurnsideStatDist_top_eq`,
  `sylowBurnsideMatrix_pow_cond_top_eq`, `sylowBurnsideStatDist_cond_top_eq`,
  `sylow_pow_cond_top_eq`, `sylow_statDist_cond_top_eq`.
* `\label{lem:tv-comparison}`: `tvDistVec_lumped_le`, `tvDistVec_sylowBurnside_le_lumped_add`,
  `tvDistVec_lumped_le_sylow`, `tvDistVec_sylow_le_lumped_add`, `maxTvDist_lumped_le_sylow`,
  `maxTvDist_sylow_le_lumped_add`.
* Section 6 / Appendix B (`k = 1`): `not_surjective_doubleCosetLogMap_two_one`,
  `not_surjective_doubleCosetLogMap_three_one`, `surjective_doubleCosetLogMap_five_one`,
  `sylowLumpedStatDist_five_one`, `sylowLumpedMatrix_five_one`,
  `sylowBurnsideMatrix_three_one_one`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Pointwise

namespace Papers.arxiv_2511_01058

/-! ### 1. Total-variation projection lower bound and top-fiber uniformity (`lem:tv-comparison`)
-/

section LumpedTotalVariationBounds

variable (p k : ℕ)

/-- General lumping total-variation lower bound: for any `σ` and `t`, the TV distance on the
lumped chain is bounded above by the TV distance on the full Sylow--Burnside chain. -/
theorem tvDistVec_lumped_le [Fact p.Prime] (σ : Equiv.Perm (Fin (p * k))) (t : ℕ) :
    ProbabilityTheory.tvDistVec
        ((sylowLumpedMatrix p k ^ t) (doubleCosetLogMap p k σ)) (sylowLumpedStatDist p k) ≤
      ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ)
        (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) := by
  classical
  rw [ProbabilityTheory.tvDistVec_apply, ProbabilityTheory.tvDistVec_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hentry (b : sylowCosetLogIcc k) :
      (sylowLumpedMatrix p k ^ t) (doubleCosetLogMap p k σ) b =
        ∑ τ ∈ Finset.univ.filter (fun τ ↦ doubleCosetLogMap p k τ = b),
          (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ := by
    have hI := congr_fun (congr_fun (pow_mul_detKernel_sylowLumpedMatrix p k t) σ) b
    rw [ProbabilityTheory.mul_detKernel_apply, ProbabilityTheory.detKernel_mul_apply] at hI
    exact hI.symm
  have hstat (b : sylowCosetLogIcc k) : sylowLumpedStatDist p k b =
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ doubleCosetLogMap p k τ = b),
        sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ := by
    rw [← lumpedDist_sylowBurnsideStatDist_eq, ProbabilityTheory.lumpedDist_apply]
  calc ∑ b : sylowCosetLogIcc k,
        |(sylowLumpedMatrix p k ^ t) (doubleCosetLogMap p k σ) b - sylowLumpedStatDist p k b|
      = ∑ b : sylowCosetLogIcc k,
          |∑ τ ∈ Finset.univ.filter (fun τ ↦ doubleCosetLogMap p k τ = b),
            ((sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ -
              sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ)| :=
        Finset.sum_congr rfl fun b _ ↦ by rw [hentry b, hstat b, Finset.sum_sub_distrib]
    _ ≤ ∑ b : sylowCosetLogIcc k,
          ∑ τ ∈ Finset.univ.filter (fun τ ↦ doubleCosetLogMap p k τ = b),
            |(sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ -
              sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ τ : Equiv.Perm (Fin (p * k)),
          |(sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ -
            sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ| :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := doubleCosetLogMap p k) (fun _ _ ↦ Finset.mem_univ _) _

private lemma sylowBurnsideMatrix_top_eq [hp : Fact p.Prime]
    (σ τ : Equiv.Perm (Fin (p * k))) (hτ : doubleCosetSizeLog p k τ = 2 * k) :
    sylowBurnsideMatrix p k (sylowBlockSubgroup p k) σ τ =
      ((p : ℝ) ^ (2 * k - doubleCosetSizeLog p k σ) * (Nat.factorial (p * k) : ℝ))⁻¹ := by
  classical
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  let H := sylowBlockSubgroup p k
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  have hAτ : (blockConjSet p k τ).card = 0 := by
    have hle : (blockConjSet p k τ).card ≤ k :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    rw [doubleCosetSizeLog_def] at hτ; omega
  have hsub_τ : Subsingleton (MulAction.stabilizer (↥H × ↥H) τ) := by
    rw [← Fintype.card_le_one_iff_subsingleton, ← Nat.card_eq_fintype_card,
      Nat.card_congr (stabilizerEquivInterConj H τ).toEquiv,
      card_inter_conj_sylowBlockSubgroup, hAτ, pow_zero]
  have hstab_σ : Fintype.card (MulAction.stabilizer (↥H × ↥H) σ) =
      p ^ (2 * k - doubleCosetSizeLog p k σ) := by
    have hle : (blockConjSet p k σ).card ≤ k :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (stabilizerEquivInterConj H σ).toEquiv,
      card_inter_conj_sylowBlockSubgroup, doubleCosetSizeLog_def]; congr 1; omega
  let hbij : MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (1 : ↥H × ↥H) ≃
      Equiv.Perm (Fin (p * k)) :=
    ⟨Subtype.val, fun ρ ↦ ⟨ρ, MulAction.mem_fixedBy.mpr (one_smul _ ρ)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfix_one : Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (1 : ↥H × ↥H)) =
      Nat.factorial (p * k) := by
    rw [Fintype.card_congr hbij, ← Nat.card_eq_fintype_card, Nat.card_perm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [sylowBurnsideMatrix_apply, hstab_σ]
  have hsum : (∑ x : ↥H × ↥H, if x ∈ MulAction.stabilizer (↥H × ↥H) σ ∧
        x ∈ MulAction.stabilizer (↥H × ↥H) τ then
        (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x) : ℝ)⁻¹ else 0) =
      (Nat.factorial (p * k) : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single (1 : ↥H × ↥H)]
    · simp only [(MulAction.stabilizer (↥H × ↥H) σ).one_mem,
        (MulAction.stabilizer (↥H × ↥H) τ).one_mem, and_self, ↓reduceIte, hfix_one]
    · intro x _ hx1; rw [ite_eq_right_iff]; rintro ⟨_, hxτ⟩
      exact absurd (congrArg Subtype.val (hsub_τ.elim ⟨x, hxτ⟩ 1)) hx1
    · intro h; exact absurd (Finset.mem_univ (1 : ↥H × ↥H)) h
  rw [hsum, Nat.cast_pow, mul_inv]

private lemma sylowBurnsideMatrix_pow_top_const [Fact p.Prime]
    (σ τ₁ τ₂ : Equiv.Perm (Fin (p * k))) {t : ℕ} (ht : 1 ≤ t)
    (hτ₁ : doubleCosetSizeLog p k τ₁ = 2 * k) (hτ₂ : doubleCosetSizeLog p k τ₂ = 2 * k) :
    (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ₁ =
      (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ₂ := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun ρ _ ↦
    by rw [sylowBurnsideMatrix_top_eq p k ρ τ₁ hτ₁, sylowBurnsideMatrix_top_eq p k ρ τ₂ hτ₂]

private lemma sylowBurnsideMatrix_pow_pos (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (σ τ : Equiv.Perm (Fin (p * k))) {t : ℕ} (ht : 1 ≤ t) :
    0 < (sylowBurnsideMatrix p k H ^ t) σ τ := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  let P := sylowBurnsideMatrix p k H
  have hPs : ProbabilityTheory.IsStochasticMatrix (P ^ s) :=
    (isStochasticMatrix_sylowBurnsideMatrix p k H).pow s
  have hsum : ∑ ρ : Equiv.Perm (Fin (p * k)), (P ^ s) σ ρ = 1 := hPs.row_sum σ
  obtain ⟨ρ₀, _, hρ₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hρ₀_pos : 0 < (P ^ s) σ ρ₀ := lt_of_le_of_ne (hPs.nonneg σ ρ₀) (Ne.symm hρ₀)
  have hP_pos : ∀ ρ, 0 < P ρ τ := fun ρ ↦ by
    let _ : Fintype ↥H := Fintype.ofFinite ↥H
    simpa [P] using ProbabilityTheory.burnsideMatrix_pos (↥H × ↥H) (Equiv.Perm (Fin (p * k))) ρ τ
  rw [pow_succ, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hρ₀_pos (hP_pos ρ₀)) (Finset.single_le_sum
    (fun ρ _ ↦ mul_nonneg (hPs.nonneg σ ρ) (hP_pos ρ).le) (Finset.mem_univ ρ₀))

/-- Conditional uniformity on the maximal double-coset fiber:
for `t ≥ 1` and `T(τ) = 2k`, `(P^t)_σ(τ)` equals `\overline{P}^t_{T(σ)}(2k) / (p^{2k} f(2k; k))`.
-/
theorem sylowBurnsideMatrix_pow_top_eq [Fact p.Prime]
    (σ τ : Equiv.Perm (Fin (p * k))) {t : ℕ} (ht : 1 ≤ t)
    (hτ : doubleCosetSizeLog p k τ = 2 * k) :
    (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ =
      (sylowLumpedMatrix p k ^ t) (doubleCosetLogMap p k σ)
          ⟨2 * k, mem_sylowCosetLogIcc.mpr ⟨by omega, le_rfl⟩⟩ /
        ((p : ℝ) ^ (2 * k) * (doubleCosetCount p k (2 * k) : ℝ)) := by
  let top : sylowCosetLogIcc k := ⟨2 * k, mem_sylowCosetLogIcc.mpr ⟨by omega, le_rfl⟩⟩
  let B := Finset.univ.filter fun ρ : Equiv.Perm (Fin (p * k)) ↦ doubleCosetSizeLog p k ρ = 2 * k
  have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩⟩
  have hsum : ∑ ρ ∈ B, (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ ρ =
      (sylowLumpedMatrix p k ^ t) (doubleCosetLogMap p k σ) top := by
    have hI := congr_fun (congr_fun (pow_mul_detKernel_sylowLumpedMatrix p k t) σ) top
    rw [ProbabilityTheory.mul_detKernel_apply, ProbabilityTheory.detKernel_mul_apply] at hI
    have hfil : Finset.univ.filter (fun ρ : Equiv.Perm (Fin (p * k)) ↦
        doubleCosetLogMap p k ρ = top) = B := by ext ρ; simp [B, top, Subtype.ext_iff]
    rwa [hfil] at hI
  have hconst : ∑ ρ ∈ B, (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ ρ =
      (B.card : ℝ) * (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ := by
    rw [Finset.sum_congr rfl fun ρ hρ ↦
      sylowBurnsideMatrix_pow_top_const p k σ ρ τ ht (Finset.mem_filter.mp hρ).2 hτ,
      Finset.sum_const, nsmul_eq_mul]
  have hcast : (B.card : ℝ) = (p : ℝ) ^ (2 * k) * (doubleCosetCount p k (2 * k) : ℝ) := by
    exact_mod_cast card_filter_doubleCosetSizeLog_eq p k (2 * k)
  have hcard_ne : ((p : ℝ) ^ (2 * k) * (doubleCosetCount p k (2 * k) : ℝ)) ≠ 0 := by
    rw [← hcast]; exact Nat.cast_ne_zero.mpr hB_pos.ne'
  rw [← hsum, hconst, hcast, mul_div_cancel_left₀ _ hcard_ne]

/-- Conditional uniformity of the stationary distribution on the maximal double-coset fiber. -/
theorem sylowBurnsideStatDist_top_eq [hp : Fact p.Prime]
    (τ : Equiv.Perm (Fin (p * k))) (hτ : doubleCosetSizeLog p k τ = 2 * k) :
    sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ =
      sylowLumpedStatDist p k ⟨2 * k, mem_sylowCosetLogIcc.mpr ⟨by omega, le_rfl⟩⟩ /
        ((p : ℝ) ^ (2 * k) * (doubleCosetCount p k (2 * k) : ℝ)) := by
  have hB_pos : 0 < (Finset.univ.filter fun ρ : Equiv.Perm (Fin (p * k)) ↦
      doubleCosetSizeLog p k ρ = 2 * k).card :=
    Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩⟩
  rw [card_filter_doubleCosetSizeLog_eq p k (2 * k)] at hB_pos
  have hf_ne : (doubleCosetCount p k (2 * k) : ℝ) ≠ 0 := fun h0 ↦ by
    have hnat : doubleCosetCount p k (2 * k) = 0 := by exact_mod_cast h0
    simp [hnat] at hB_pos
  have hp_ne : (p : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hZ_ne : (totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (totalDoubleCosetCount_pos p k _).ne'
  rw [sylowBurnsideStatDist_sylowBlockSubgroup_apply, hτ, sylowLumpedStatDist_apply]
  field_simp [hf_ne, hp_ne, hZ_ne]

/-- For `p ≥ 5` prime, the maximal double-coset fiber `T(τ) = 2k` is nonempty. -/
theorem nonempty_top_fiber [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦
      doubleCosetSizeLog p k τ = 2 * k).Nonempty := by
  rw [← Finset.card_pos, card_filter_doubleCosetSizeLog_eq]
  exact mul_pos (pow_pos hp.out.pos _) (doubleCosetCount_top_pos p k hp5)

/-- Literal conditional distribution equality for `(P^t)_σ(· ∣ B)` on
`B = {τ | T(τ) = 2k}` when `t ≥ 1`. -/
theorem sylowBurnsideMatrix_pow_cond_top_eq [Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) {t : ℕ} (ht : 1 ≤ t)
    (A : Finset (Equiv.Perm (Fin (p * k)))) :
    let B := Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦ doubleCosetSizeLog p k τ = 2 * k
    (∑ τ ∈ A ∩ B, (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ) /
        (∑ τ ∈ B, (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ) =
      ((A ∩ B).card : ℝ) / (B.card : ℝ) := by
  intro B
  by_cases hB : B.Nonempty
  · obtain ⟨τ₀, hτ₀⟩ := hB
    have hτ₀_eq : doubleCosetSizeLog p k τ₀ = 2 * k := (Finset.mem_filter.mp hτ₀).2
    set c : ℝ := (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ₀
    have hc_pos : 0 < c := sylowBurnsideMatrix_pow_pos p k (sylowBlockSubgroup p k) σ τ₀ ht
    have hconst : ∀ τ ∈ B,
        (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ = c :=
      fun τ hτ ↦ sylowBurnsideMatrix_pow_top_const p k σ τ τ₀ ht
        (Finset.mem_filter.mp hτ).2 hτ₀_eq
    rw [Finset.sum_congr rfl fun τ hτ ↦ hconst τ (Finset.mem_inter.mp hτ).2,
      Finset.sum_congr rfl hconst, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_div_mul_right _ _ hc_pos.ne']
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    simp [hBe]

/-- Literal conditional distribution equality for `π(· ∣ B)` on
`B = {τ | T(τ) = 2k}`. -/
theorem sylowBurnsideStatDist_cond_top_eq [hp : Fact p.Prime]
    (A : Finset (Equiv.Perm (Fin (p * k)))) :
    let B := Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦ doubleCosetSizeLog p k τ = 2 * k
    (∑ τ ∈ A ∩ B, sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ) /
        (∑ τ ∈ B, sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ) =
      ((A ∩ B).card : ℝ) / (B.card : ℝ) := by
  intro B
  have hconst : ∀ τ ∈ B, sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ =
      ((totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) * (p : ℝ) ^ (2 * k))⁻¹ :=
    fun τ hτ ↦ by
      rw [sylowBurnsideStatDist_sylowBlockSubgroup_apply, (Finset.mem_filter.mp hτ).2]
  have hc_ne :
      ((totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) * (p : ℝ) ^ (2 * k))⁻¹ ≠ 0 := by
    have hZ : (totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (totalDoubleCosetCount_pos p k _).ne'
    have hp0 : (p : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    exact inv_ne_zero (mul_ne_zero hZ hp0)
  rw [Finset.sum_congr rfl fun τ hτ ↦ hconst τ (Finset.mem_inter.mp hτ).2,
    Finset.sum_congr rfl hconst, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_div_mul_right _ _ hc_ne]

private lemma sylowBurnsideMatrix_pow_conj_inv_apply (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (u σ τ : Equiv.Perm (Fin (p * k))) (t : ℕ) :
    (sylowBurnsideMatrix p k (MulAut.conj u • H) ^ t) σ τ =
      (sylowBurnsideMatrix p k H ^ t) (u⁻¹ * σ * u) (u⁻¹ * τ * u) := by
  have h := sylowBurnsideMatrix_pow_conj_apply p k H u (u⁻¹ * σ * u) (u⁻¹ * τ * u) t
  rwa [show u * (u⁻¹ * σ * u) * u⁻¹ = σ by group,
    show u * (u⁻¹ * τ * u) * u⁻¹ = τ by group] at h

/-- Conditional uniformity of `(P^t)_σ(· ∣ B)` for an arbitrary Sylow
`p`-subgroup `P` when `k < p` and `1 ≤ t`. -/
theorem sylow_pow_cond_top_eq [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k)))
    {t : ℕ} (ht : 1 ≤ t) (A : Finset (Equiv.Perm (Fin (p * k)))) :
    let B := Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦ sylowCosetLog p k P τ = 2 * k
    (∑ τ ∈ A ∩ B, (sylowBurnsideMatrix p k (P : Subgroup _) ^ t) σ τ) /
        (∑ τ ∈ B, (sylowBurnsideMatrix p k (P : Subgroup _) ^ t) σ τ) =
      ((A ∩ B).card : ℝ) / (B.card : ℝ) := by
  intro B
  by_cases hB : B.Nonempty
  · obtain ⟨τ₀, hτ₀⟩ := hB
    obtain ⟨u, hu⟩ := exists_sylow_conj_eq p k hk P
    have hlog (x : Equiv.Perm (Fin (p * k))) :
        sylowCosetLog p k P x = doubleCosetSizeLog p k (u⁻¹ * x * u) := by
      rw [hu, sylowCosetLog_conj_sylowBlockSubgroup]
    let σ₀ := u⁻¹ * σ * u
    let τ₀' := u⁻¹ * τ₀ * u
    have hτ₀' : doubleCosetSizeLog p k τ₀' = 2 * k := by
      rw [← hlog τ₀]; exact (Finset.mem_filter.mp hτ₀).2
    set c : ℝ := (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ₀ τ₀'
    have hconst : ∀ τ ∈ B, (sylowBurnsideMatrix p k (P : Subgroup _) ^ t) σ τ = c := by
      intro τ hτ
      rw [hu, sylowBurnsideMatrix_pow_conj_inv_apply]
      exact sylowBurnsideMatrix_pow_top_const p k σ₀ (u⁻¹ * τ * u) τ₀' ht
        (by rw [← hlog τ]; exact (Finset.mem_filter.mp hτ).2) hτ₀'
    have hc_pos : 0 < c := sylowBurnsideMatrix_pow_pos p k (sylowBlockSubgroup p k) σ₀ τ₀' ht
    rw [Finset.sum_congr rfl fun τ hτ ↦ hconst τ (Finset.mem_inter.mp hτ).2,
      Finset.sum_congr rfl hconst, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_div_mul_right _ _ hc_pos.ne']
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    simp [hBe]

/-- Conditional uniformity of `π(· ∣ B)` for an arbitrary Sylow
`p`-subgroup `P` when `k < p`. -/
theorem sylow_statDist_cond_top_eq [hp : Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (A : Finset (Equiv.Perm (Fin (p * k)))) :
    let B := Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦ sylowCosetLog p k P τ = 2 * k
    (∑ τ ∈ A ∩ B, sylowBurnsideStatDist p k (P : Subgroup _) τ) /
        (∑ τ ∈ B, sylowBurnsideStatDist p k (P : Subgroup _) τ) =
      ((A ∩ B).card : ℝ) / (B.card : ℝ) := by
  intro B
  have hconst : ∀ τ ∈ B, sylowBurnsideStatDist p k (P : Subgroup _) τ =
      ((totalDoubleCosetCount p k (P : Subgroup _) : ℝ) * (p : ℝ) ^ (2 * k))⁻¹ := by
    intro τ hτ
    have hcard : Nat.card (DoubleCoset.doubleCoset τ
        (↑(P : Subgroup (Equiv.Perm (Fin (p * k)))) : Set _)
        ↑(P : Subgroup (Equiv.Perm (Fin (p * k))))) = p ^ (2 * k) := by
      have h1 := (card_doubleCoset_sylow_eq_pow p k hk P τ).1
      rw [(Finset.mem_filter.mp hτ).2] at h1
      exact h1
    rw [sylowBurnsideStatDist_apply, hcard, Nat.cast_pow]
  have hc_ne : ((totalDoubleCosetCount p k (P : Subgroup _) : ℝ) * (p : ℝ) ^ (2 * k))⁻¹ ≠ 0 := by
    have hZ : (totalDoubleCosetCount p k (P : Subgroup _) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (totalDoubleCosetCount_pos p k _).ne'
    have hp0 : (p : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    exact inv_ne_zero (mul_ne_zero hZ hp0)
  rw [Finset.sum_congr rfl fun τ hτ ↦ hconst τ (Finset.mem_inter.mp hτ).2,
    Finset.sum_congr rfl hconst, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_div_mul_right _ _ hc_ne]

private lemma tvDistVec_sylowBurnside_le_lumped_add_one_sub [Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) {t : ℕ} (ht : 1 ≤ t) :
    ProbabilityTheory.tvDistVec
        ((sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ)
        (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) ≤
      ProbabilityTheory.tvDistVec ((sylowLumpedMatrix p k ^ t) (doubleCosetLogMap p k σ))
          (sylowLumpedStatDist p k) +
        (1 - sylowLumpedStatDist p k ⟨2 * k, mem_sylowCosetLogIcc.mpr ⟨by omega, le_rfl⟩⟩) := by
  classical
  let top : sylowCosetLogIcc k := ⟨2 * k, mem_sylowCosetLogIcc.mpr ⟨by omega, le_rfl⟩⟩
  let B := Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦ doubleCosetSizeLog p k τ = 2 * k
  set x : ℝ := (sylowLumpedMatrix p k ^ t) (doubleCosetLogMap p k σ) top
  set y : ℝ := sylowLumpedStatDist p k top
  have hfil : Finset.univ.filter (fun τ : Equiv.Perm (Fin (p * k)) ↦
      doubleCosetLogMap p k τ = top) = B := by ext τ; simp [B, top, Subtype.ext_iff]
  have hx_sum : ∑ τ ∈ B, (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ = x := by
    have hI := congr_fun (congr_fun (pow_mul_detKernel_sylowLumpedMatrix p k t) σ) top
    rwa [ProbabilityTheory.mul_detKernel_apply, ProbabilityTheory.detKernel_mul_apply, hfil] at hI
  have hy_sum : ∑ τ ∈ B, sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ = y := by
    have hL := congr_fun (lumpedDist_sylowBurnsideStatDist_eq p k) top
    rwa [ProbabilityTheory.lumpedDist_apply, hfil] at hL
  have hPt := (isStochasticMatrix_sylowBurnsideMatrix p k (sylowBlockSubgroup p k)).pow t
  have hπ := isProbDist_sylowBurnsideStatDist p k (sylowBlockSubgroup p k)
  have hB_abs : ∑ τ ∈ B, |(sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ -
      sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ| = |x - y| := by
    by_cases hB : B.Nonempty
    · have hcard_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
      have hcard_eq : (B.card : ℝ) =
          (p : ℝ) ^ (2 * k) * (doubleCosetCount p k (2 * k) : ℝ) := by
        exact_mod_cast card_filter_doubleCosetSizeLog_eq p k (2 * k)
      have hterm : ∀ τ ∈ B, |(sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ -
          sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ| = |x - y| / (B.card : ℝ) :=
        fun τ hτ ↦ by rw [sylowBurnsideMatrix_pow_top_eq p k σ τ ht (Finset.mem_filter.mp hτ).2,
          sylowBurnsideStatDist_top_eq p k τ (Finset.mem_filter.mp hτ).2, ← hcard_eq, ← sub_div,
          abs_div, abs_of_pos hcard_pos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      rw [hB, Finset.sum_empty] at hx_sum hy_sum
      rw [hB, Finset.sum_empty, ← hx_sum, ← hy_sum, sub_self, abs_zero]
  have hBc_abs : ∑ τ ∈ Bᶜ, |(sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ -
      sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ| ≤ (1 - x) + (1 - y) := by
    have hsumP : ∑ τ ∈ Bᶜ, (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ = 1 - x := by
      linarith [Finset.sum_add_sum_compl B (fun τ ↦
        (sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ), hPt.row_sum σ]
    have hsumπ : ∑ τ ∈ Bᶜ, sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ = 1 - y := by
      linarith [Finset.sum_add_sum_compl B (fun τ ↦
        sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ), hπ.sum_eq_one]
    calc ∑ τ ∈ Bᶜ, |(sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ -
          sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ|
        ≤ ∑ τ ∈ Bᶜ, ((sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ +
            sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ) :=
          Finset.sum_le_sum fun τ _ ↦ (abs_sub _ _).trans_eq
            (by rw [abs_of_nonneg (hPt.nonneg σ τ), abs_of_nonneg (hπ.nonneg τ)])
      _ = (1 - x) + (1 - y) := by rw [Finset.sum_add_distrib, hsumP, hsumπ]
  have hxy_tv : |x - y| ≤ ProbabilityTheory.tvDistVec
      ((sylowLumpedMatrix p k ^ t) (doubleCosetLogMap p k σ)) (sylowLumpedStatDist p k) := by
    have heq : ∑ b : sylowCosetLogIcc k, (sylowLumpedMatrix p k ^ t) (doubleCosetLogMap p k σ) b =
        ∑ b : sylowCosetLogIcc k, sylowLumpedStatDist p k b := by
      rw [((isStochasticMatrix_sylowLumpedMatrix p k).pow t).row_sum _,
        (isProbDist_sylowLumpedStatDist p k).sum_eq_one]
    simpa [x, y] using ProbabilityTheory.abs_sum_sub_le_tvDistVec heq ({top} : Finset _)
  have hsplit := (Finset.sum_add_sum_compl B (fun τ ↦
    |(sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ τ -
      sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ|)).symm
  have hcomb : |x - y| + ((1 - x) + (1 - y)) ≤ 2 * |x - y| + 2 * (1 - y) := by
    rcases le_or_gt x y with hle | hlt
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
    · rw [abs_of_pos (sub_pos.mpr hlt)]; linarith
  rw [ProbabilityTheory.tvDistVec_apply, hsplit, hB_abs]; linarith

/-- Two-sided total-variation comparison: for prime `p ≥ 11`,
`k < p`, `t ≥ 1`, and `σ ∈ S_{pk}`,
`‖P^t_σ - π‖_TV ≤ ‖\overline{P}^t_{T(σ)} - \overline{\pi}‖_TV + 2 p^4 / (p - 1)!`. -/
theorem tvDistVec_sylowBurnside_le_lumped_add [Fact p.Prime] (hp11 : 11 ≤ p)
    (hk : k < p) (σ : Equiv.Perm (Fin (p * k))) {t : ℕ} (ht : 1 ≤ t) :
    ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ)
        (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) ≤
      ProbabilityTheory.tvDistVec ((sylowLumpedMatrix p k ^ t) (doubleCosetLogMap p k σ))
          (sylowLumpedStatDist p k) + 2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) := by
  have hbd := (doubleCosetCount_top_div_total_bounds p k hp11 hk).1
  have hZ : (0 : ℝ) < (totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) :=
    Nat.cast_pos.mpr (totalDoubleCosetCount_pos p k _)
  have h1sub : 1 - sylowLumpedStatDist p k
      ⟨2 * k, mem_sylowCosetLogIcc.mpr ⟨by omega, le_rfl⟩⟩ ≤
      2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) := by
    rw [sylowLumpedStatDist_apply]; rw [mul_comm] at hbd
    have hdiv := (le_div_iff₀ hZ).mpr hbd; linarith
  exact (tvDistVec_sylowBurnside_le_lumped_add_one_sub p k σ ht).trans (by linarith)

/-- Lumping TV lower bound transferred to any Sylow `p`-subgroup `P` when `k < p`. -/
theorem tvDistVec_lumped_le_sylow [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k))) (t : ℕ) :
    ProbabilityTheory.tvDistVec
        ((sylowLumpedMatrix p k ^ t) (sylowCosetLogMap p k hk P σ)) (sylowLumpedStatDist p k) ≤
      ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p k (P : Subgroup _) ^ t) σ)
        (sylowBurnsideStatDist p k (P : Subgroup _)) := by
  obtain ⟨σ₀, hlog, htv⟩ := exists_tvDistVec_sylow_eq p k hk P σ
  rw [show sylowCosetLogMap p k hk P σ = doubleCosetLogMap p k σ₀ from Subtype.ext hlog.symm, htv t]
  exact tvDistVec_lumped_le p k σ₀ t

/-- Two-sided TV comparison transferred to any Sylow `p`-subgroup
`P` for prime `p ≥ 11`, `k < p`, and `t ≥ 1`. -/
theorem tvDistVec_sylow_le_lumped_add [Fact p.Prime] (hp11 : 11 ≤ p) (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k))) {t : ℕ}
    (ht : 1 ≤ t) :
    ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p k (P : Subgroup _) ^ t) σ)
        (sylowBurnsideStatDist p k (P : Subgroup _)) ≤
      ProbabilityTheory.tvDistVec ((sylowLumpedMatrix p k ^ t) (sylowCosetLogMap p k hk P σ))
          (sylowLumpedStatDist p k) + 2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) := by
  obtain ⟨σ₀, hlog, htv⟩ := exists_tvDistVec_sylow_eq p k hk P σ
  rw [show sylowCosetLogMap p k hk P σ = doubleCosetLogMap p k σ₀ from Subtype.ext hlog.symm, htv t]
  exact tvDistVec_sylowBurnside_le_lumped_add p k hp11 hk σ₀ ht

/-- Worst-case TV lower bound `d_lumped(t) ≤ d(t)` for any Sylow `p`-subgroup `P` when
`5 ≤ p` and `k < p`. -/
theorem maxTvDist_lumped_le_sylow [Fact p.Prime] (hp5 : 5 ≤ p) (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (t : ℕ) :
    (sylowLumpedMatrix p k).maxTvDist (sylowLumpedStatDist p k) t ≤
      (sylowBurnsideMatrix p k (P : Subgroup _)).maxTvDist
        (sylowBurnsideStatDist p k (P : Subgroup _)) t := by
  rw [maxTvDist_sylowBurnsideMatrix_sylow_eq p k hk P t,
    Matrix.maxTvDist_eq_sup', Matrix.maxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun a _ ↦ ?_
  obtain ⟨σ, rfl⟩ := doubleCosetLogMap_surjective p k hp5 a
  exact (tvDistVec_lumped_le p k σ t).trans (Finset.le_sup' (fun x ↦
    ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) x)
      (sylowBurnsideStatDist p k (sylowBlockSubgroup p k))) (Finset.mem_univ σ))

/-- Worst-case TV upper comparison `d(t) ≤ d_lumped(t) + 2 p^4 / (p - 1)!` for any Sylow
`p`-subgroup `P` when `11 ≤ p`, `k < p`, and `t ≥ 1`. -/
theorem maxTvDist_sylow_le_lumped_add [Fact p.Prime] (hp11 : 11 ≤ p) (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) {t : ℕ} (ht : 1 ≤ t) :
    (sylowBurnsideMatrix p k (P : Subgroup _)).maxTvDist
        (sylowBurnsideStatDist p k (P : Subgroup _)) t ≤
      (sylowLumpedMatrix p k).maxTvDist (sylowLumpedStatDist p k) t +
        2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) := by
  rw [maxTvDist_sylowBurnsideMatrix_sylow_eq p k hk P t,
    Matrix.maxTvDist_eq_sup', Matrix.maxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun σ _ ↦
    (tvDistVec_sylowBurnside_le_lumped_add p k hp11 hk σ ht).trans ?_
  gcongr; exact Finset.le_sup' (fun a ↦ ProbabilityTheory.tvDistVec
    ((sylowLumpedMatrix p k ^ t) a) (sylowLumpedStatDist p k)) (Finset.mem_univ _)

end LumpedTotalVariationBounds

/-! ### 2. Concrete nontrivial witnesses on `S_2`, `S_3`, and `S_5` -/

section Witnesses

private lemma doubleCosetCount_one_one (p : ℕ) [hp : Fact p.Prime] :
    doubleCosetCount p 1 1 = p - 1 := by
  have hsum := pow_mul_doubleCosetCount_eq_sum p 1 (a := 1) le_rfl (by omega)
  rw [show Finset.Icc (2 * 1 - 1) 1 = {1} by decide, Finset.sum_singleton] at hsum
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one, numCosetsTerm_def, Nat.zero_mul,
    Nat.factorial_zero, Nat.factorial_one, Nat.choose_self, one_pow, mul_one] at hsum
  exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by exact_mod_cast hsum)

private lemma doubleCosetCount_one_two_mul (p : ℕ) [hp : Fact p.Prime] :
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

private lemma not_surjective_doubleCosetLogMap_of_zero (p : ℕ) [Fact p.Prime]
    (hf : doubleCosetCount p 1 2 = 0) : ¬ Function.Surjective (doubleCosetLogMap p 1) := by
  intro hsurj; obtain ⟨σ, hσ⟩ := hsurj ⟨2, mem_sylowCosetLogIcc.mpr (by decide)⟩
  have hpos : 0 < (Finset.univ.filter fun τ : Equiv.Perm (Fin (p * 1)) ↦
      doubleCosetSizeLog p 1 τ = 2).card :=
    Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val hσ⟩⟩
  rw [card_filter_doubleCosetSizeLog_eq, hf, mul_zero] at hpos; omega

/-- For `p = 2, k = 1`, there are no double cosets of size `2^2 = 4`, so `doubleCosetLogMap 2 1`
fails to be surjective. -/
theorem not_surjective_doubleCosetLogMap_two_one :
    doubleCosetCount 2 1 2 = 0 ∧ ¬ Function.Surjective (doubleCosetLogMap 2 1) :=
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hf2 : doubleCosetCount 2 1 2 = 0 := by
    have h := doubleCosetCount_one_two_mul 2; norm_num [Nat.factorial] at h; omega
  ⟨hf2, not_surjective_doubleCosetLogMap_of_zero 2 hf2⟩

/-- For `p = 3, k = 1`, there are no double cosets of size `3^2 = 9`, so `doubleCosetLogMap 3 1`
fails to be surjective (showing `5 ≤ p` is sharp for `k = 1`). -/
theorem not_surjective_doubleCosetLogMap_three_one :
    doubleCosetCount 3 1 2 = 0 ∧ ¬ Function.Surjective (doubleCosetLogMap 3 1) :=
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hf2 : doubleCosetCount 3 1 2 = 0 := by
    have h := doubleCosetCount_one_two_mul 3; norm_num [Nat.factorial] at h; omega
  ⟨hf2, not_surjective_doubleCosetLogMap_of_zero 3 hf2⟩

/-- Exact double-coset counts and surjectivity of `doubleCosetLogMap 5 1` on `S_5`. -/
theorem surjective_doubleCosetLogMap_five_one :
    doubleCosetCount 5 1 1 = 4 ∧ doubleCosetCount 5 1 2 = 4 ∧
      totalDoubleCosetCount 5 1 (sylowBlockSubgroup 5 1) = 8 ∧
      Function.Surjective (doubleCosetLogMap 5 1) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf1 : doubleCosetCount 5 1 1 = 4 := doubleCosetCount_one_one 5
  have hf2 : doubleCosetCount 5 1 2 = 4 := by
    have h := doubleCosetCount_one_two_mul 5; have hfac : Nat.factorial 4 = 24 := by decide
    rw [hfac] at h; omega
  have hZ : totalDoubleCosetCount 5 1 (sylowBlockSubgroup 5 1) = 8 := by
    rw [totalDoubleCosetCount_eq_sum_Icc, show Finset.Icc 1 (2 * 1) = {1, 2} by decide,
      Finset.sum_pair (by decide), hf1, hf2]
  exact ⟨hf1, hf2, hZ, doubleCosetLogMap_surjective 5 1 le_rfl⟩

/-- Exact lumped stationary distribution `(1/2, 1/2)` for `p = 5, k = 1`. -/
theorem sylowLumpedStatDist_five_one :
    let s1 : sylowCosetLogIcc 1 := ⟨1, mem_sylowCosetLogIcc.mpr (by decide)⟩
    let s2 : sylowCosetLogIcc 1 := ⟨2, mem_sylowCosetLogIcc.mpr (by decide)⟩
    sylowLumpedStatDist 5 1 s1 = 1 / 2 ∧ sylowLumpedStatDist 5 1 s2 = 1 / 2 := by
  obtain ⟨hf1, hf2, hZ, _⟩ := surjective_doubleCosetLogMap_five_one
  refine ⟨?_, ?_⟩ <;> simp only [sylowLumpedStatDist_apply, hf1, hf2, hZ] <;> norm_num

/-- Exact lumped `2 × 2` transition matrix `[[5/6, 1/6], [1/6, 5/6]]` for `p = 5, k = 1`. -/
theorem sylowLumpedMatrix_five_one :
    let s1 : sylowCosetLogIcc 1 := ⟨1, mem_sylowCosetLogIcc.mpr (by decide)⟩
    let s2 : sylowCosetLogIcc 1 := ⟨2, mem_sylowCosetLogIcc.mpr (by decide)⟩
    sylowLumpedMatrix 5 1 s1 s1 = 5 / 6 ∧ sylowLumpedMatrix 5 1 s1 s2 = 1 / 6 ∧
      sylowLumpedMatrix 5 1 s2 s1 = 1 / 6 ∧ sylowLumpedMatrix 5 1 s2 s2 = 5 / 6 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hf1, hf2, _, _⟩ := surjective_doubleCosetLogMap_five_one
  have hf00 : doubleCosetCount 5 0 0 = 1 := by
    have h := pow_mul_doubleCosetCount_eq_sum 5 0 (a := 0) le_rfl le_rfl
    simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton,
      numCosetsTerm_def, Nat.zero_mul, Nat.factorial_zero, Nat.choose_self, one_pow, mul_one] at h
    exact_mod_cast h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sylowLumpedMatrix_apply, max] <;>
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, hf1, hf2, hf00, Nat.factorial]

private lemma card_fixedBy_sylow_three_one (g : sylowBlockSubgroup 3 1) :
    Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (3 * 1))) (g, g)) =
      if g = 1 then 6 else 3 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : NeZero 3 := ⟨by decide⟩
  have hne : (MulAction.fixedBy (Equiv.Perm (Fin (3 * 1))) (g, g)).Nonempty :=
    ⟨1, MulAction.mem_fixedBy.mpr (show (g : Equiv.Perm (Fin 3)) * 1 * g⁻¹ = 1 by simp)⟩
  by_cases hg : g = 1
  · subst hg
    simp only [↓reduceIte, card_fixedBy_sylowBlockSubgroup 3 1 1 1 hne]
    have hR : cycleSupportCount 3 1 (1 : sylowBlockSubgroup 3 1) = 0 := by
      rw [cycleSupportCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; rw [mem_cycleIndices_iff, map_one] at hj; exact hj rfl
    rw [hR]; decide
  · simp only [hg, ↓reduceIte, card_fixedBy_sylowBlockSubgroup 3 1 g g hne]
    have hR : cycleSupportCount 3 1 g = 1 := by
      have hle : cycleSupportCount 3 1 g ≤ 1 := cycleSupportCount_le 3 1 g
      have hpos : 0 < cycleSupportCount 3 1 g := by
        rw [cycleSupportCount_def, Finset.card_pos]
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hg; apply (sylowBlockMulEquiv 3 1).symm.injective; rw [map_one]; ext j
        have hnot : j ∉ cycleIndices 3 1 g := by rw [hempty]; simp
        rwa [mem_cycleIndices_iff, not_not] at hnot
      omega
    rw [hR]; decide

private lemma zmod3_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> [left; (right; left); (right; right)] <;> rfl

private lemma fin3_swap_ne_one :
    (finZModEquiv 3).symm (finZModEquiv 3 ⟨2, by decide⟩ + 1) ≠
      Equiv.swap (0 : Fin 3) ⟨1, by decide⟩
        ((finZModEquiv 3).symm (finZModEquiv 3 ⟨2, by decide⟩ + 1)) := by decide

private lemma fin3_swap_ne_two :
    (finZModEquiv 3).symm (finZModEquiv 3 ⟨2, by decide⟩ + 2) ≠
      Equiv.swap (0 : Fin 3) ⟨1, by decide⟩
        ((finZModEquiv 3).symm (finZModEquiv 3 ⟨2, by decide⟩ + 2)) := by decide

/-- Concrete Burnside transition entries on `S_3` (`p = 3, k = 1`): `P(1, 1) = 5 / 18` and
`P(1, swap 0 1) = 1 / 18`, matching `(p - 1)/p^2 + 1/(p * p!)` and `1/(p * p!)`. -/
theorem sylowBurnsideMatrix_three_one_one :
    sylowBurnsideMatrix 3 1 (sylowBlockSubgroup 3 1) 1 1 = 5 / 18 ∧
      sylowBurnsideMatrix 3 1 (sylowBlockSubgroup 3 1) 1
        (Equiv.swap (0 : Fin (3 * 1)) ⟨1, by decide⟩) = 1 / 18 := by
  classical
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : NeZero 3 := ⟨by decide⟩
  let H := sylowBlockSubgroup 3 1
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  have hH_card : Fintype.card ↥H = 3 := by
    let eH : ↥H ≃ ZMod 3 := (sylowBlockMulEquiv 3 1).symm.toEquiv.trans
      ⟨fun v ↦ (v 0).toAdd, fun c _ ↦ Multiplicative.ofAdd c,
        fun v ↦ by ext j; fin_cases j; rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eH, ← Nat.card_eq_fintype_card, Nat.card_zmod]
  have hst1_eq : ∀ x : ↥H × ↥H,
      x ∈ MulAction.stabilizer (↥H × ↥H) (1 : Equiv.Perm (Fin (3 * 1))) → x.1 = x.2 := fun x hx ↦ by
    have h := (stabilizer_doubleCosetAction_iff H 1 x).mp hx
    rw [one_mul (x.2.1 : Equiv.Perm (Fin (3 * 1))), inv_one,
      mul_one (x.2.1 : Equiv.Perm (Fin (3 * 1)))] at h
    exact Subtype.ext h
  have hstab1 :
      Fintype.card (MulAction.stabilizer (↥H × ↥H) (1 : Equiv.Perm (Fin (3 * 1)))) = 3 := by
    rw [Fintype.card_congr (⟨fun x ↦ x.1.2,
      fun g ↦ ⟨(g, g), (stabilizer_doubleCosetAction_iff H 1 (g, g)).mpr (by simp)⟩,
      fun x ↦ Subtype.ext (Prod.ext (hst1_eq x.1 x.2).symm rfl),
      fun _ ↦ rfl⟩ : MulAction.stabilizer (↥H × ↥H) (1 : Equiv.Perm (Fin (3 * 1))) ≃ ↥H), hH_card]
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) ⟨1, by decide⟩
  have hdiag (g : ↥H) : (g, g) ∈ MulAction.stabilizer (↥H × ↥H) (1 : Equiv.Perm (Fin (3 * 1))) :=
    (stabilizer_doubleCosetAction_iff H 1 (g, g)).mpr (by simp)
  have hsum_pair (f : ↥H × ↥H → ℝ)
      (hf0 : ∀ x : ↥H × ↥H,
        x ∉ MulAction.stabilizer (↥H × ↥H) (1 : Equiv.Perm (Fin (3 * 1))) → f x = 0) :
      (∑ x : ↥H × ↥H, f x) = ∑ g : ↥H, f (g, g) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_eq_single h (fun g _ hgh ↦ ?_)
      (fun hn ↦ absurd (Finset.mem_univ h) hn)
    by_cases hm : (h, g) ∈ MulAction.stabilizer (↥H × ↥H) (1 : Equiv.Perm (Fin (3 * 1)))
    · exact absurd (hst1_eq (h, g) hm).symm hgh
    · exact hf0 (h, g) hm
  refine ⟨?_, ?_⟩
  · have hterm (g : ↥H) : (if (g, g) ∈ MulAction.stabilizer (↥H × ↥H)
          (1 : Equiv.Perm (Fin (3 * 1))) ∧ (g, g) ∈ MulAction.stabilizer (↥H × ↥H)
          (1 : Equiv.Perm (Fin (3 * 1))) then
        (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (3 * 1))) (g, g)) : ℝ)⁻¹ else 0) =
        ((if g = 1 then 6 else 3 : ℕ) : ℝ)⁻¹ := by
      have hc : Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (3 * 1))) (g, g)) =
          if g = 1 then 6 else 3 := by convert card_fixedBy_sylow_three_one g
      by_cases hm : (g, g) ∈ MulAction.stabilizer (↥H × ↥H) (1 : Equiv.Perm (Fin (3 * 1))) ∧
          (g, g) ∈ MulAction.stabilizer (↥H × ↥H) (1 : Equiv.Perm (Fin (3 * 1)))
      · simp only [hm, and_self, ↓reduceIte, hc]
      · exact absurd ⟨hdiag g, hdiag g⟩ hm
    rw [sylowBurnsideMatrix_apply, hstab1,
      hsum_pair _ fun x hx ↦ by split_ifs with h <;> [exact absurd h.1 hx; rfl],
      Finset.sum_congr rfl fun g _ ↦ hterm g,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : ↥H)),
      show (if (1 : ↥H) = 1 then 6 else 3) = 6 from by split_ifs <;> [rfl; contradiction],
      Finset.sum_congr rfl (fun g hg ↦ by
        split_ifs with h <;> [exact absurd h (Finset.ne_of_mem_erase hg); rfl]),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (1 : ↥H)), Finset.card_univ,
      hH_card, nsmul_eq_mul]; norm_num
  · rw [sylowBurnsideMatrix_apply, hstab1,
      hsum_pair _ fun x hx ↦ by split_ifs with h <;> [exact absurd h.1 hx; rfl]]
    have hτ_one (g : ↥H) : (g, g) ∈ MulAction.stabilizer (↥H × ↥H) τ → g = 1 := by
      intro hg
      have hτg : (g : Equiv.Perm (Fin 3)) * τ = τ * (g : Equiv.Perm (Fin 3)) :=
        (mul_inv_eq_iff_eq_mul.mp ((stabilizer_doubleCosetAction_iff H τ (g, g)).mp hg).symm).symm
      have heval : (g : Equiv.Perm (Fin 3)) ⟨2, by decide⟩ =
          τ ((g : Equiv.Perm (Fin 3)) ⟨2, by decide⟩) := by
        have hτ2 : τ ⟨2, by decide⟩ = ⟨2, by decide⟩ :=
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        have h' := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f ⟨2, by decide⟩) hτg
        dsimp only [Equiv.Perm.coe_mul, Function.comp_apply] at h'; rwa [hτ2] at h'
      set c := ((sylowBlockMulEquiv 3 1).symm g 0).toAdd
      have hblock (i : Fin 3) : blockEquiv 3 1 (0, i) = i := by fin_cases i <;> decide
      have hg_apply (i : Fin 3) : (g : Equiv.Perm (Fin 3)) i =
          (finZModEquiv 3).symm (finZModEquiv 3 i + c) := by
        rw [← blockShiftHom_sylowBlockMulEquiv_symm 3 1 g]
        conv_lhs => rw [← hblock i]
        rw [blockShiftHom_apply_blockEquiv, hblock]
      have hc0 : c = 0 := by
        rcases zmod3_cases c with hc | hc | hc
        · exact hc
        · rw [hg_apply ⟨2, by decide⟩, hc] at heval; exact absurd heval fin3_swap_ne_one
        · rw [hg_apply ⟨2, by decide⟩, hc] at heval; exact absurd heval fin3_swap_ne_two
      apply (sylowBlockMulEquiv 3 1).symm.injective; rw [map_one]; ext j; fin_cases j
      exact Multiplicative.toAdd.injective hc0
    rw [Finset.sum_eq_single (1 : ↥H)]
    · have h11 := (MulAction.stabilizer (↥H × ↥H) (1 : Equiv.Perm (Fin (3 * 1)))).one_mem
      have h1τ := (MulAction.stabilizer (↥H × ↥H) τ).one_mem
      have hcard1 : Fintype.card
          (MulAction.fixedBy (Equiv.Perm (Fin (3 * 1))) (1 : ↥H × ↥H)) = 6 :=
        card_fixedBy_sylow_three_one 1
      change (3 : ℝ)⁻¹ * (if (1 : ↥H × ↥H) ∈ MulAction.stabilizer (↥H × ↥H)
            (1 : Equiv.Perm (Fin (3 * 1))) ∧ (1 : ↥H × ↥H) ∈ MulAction.stabilizer (↥H × ↥H) τ
          then (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (3 * 1))) (1 : ↥H × ↥H)) : ℝ)⁻¹
          else 0) = 1 / 18
      simp only [h11, h1τ, and_self, ↓reduceIte, hcard1]; norm_num
    · intro g _ hg1; rw [ite_eq_right_iff]; rintro ⟨_, hgτ⟩; exact absurd (hτ_one g hgτ) hg1
    · intro h; exact absurd (Finset.mem_univ (1 : ↥H)) h

end Witnesses

end Papers.arxiv_2511_01058
