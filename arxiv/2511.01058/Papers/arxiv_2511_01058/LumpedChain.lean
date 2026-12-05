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

public import PaperLib.Probability.MarkovProcess.Lumpability
public import Papers.arxiv_2511_01058.SylowBurnsideChain
public import Papers.arxiv_2511_01058.SylowFixedBy

import Papers.arxiv_2511_01058.DoubleCosetBounds

/-!
# Lumped Double-Coset Chain and Kemeny--Snell Strong Lumpability

This module establishes the cycle-support binomial distribution, the
fixed-point log-size distribution, and Kemeny--Snell strong lumpability of the Sylow--Burnside
process under the double-coset log-size map `T`
on `Equiv.Perm (Fin (p * k))`, both for `sylowBlockSubgroup p k` and for every Sylow
`p`-subgroup `P : Sylow p (Equiv.Perm (Fin (p * k)))` when `k < p`.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `card_filter_inter_conj_cycleSupportCount`, `prob_inter_conj_cycleSupportCount`.
* `card_filter_fixedBy_doubleCosetSizeLog`, `prob_fixedBy_doubleCosetSizeLog`.
* `sylowCosetLogIcc`, `doubleCosetLogMap`, `doubleCosetLogMap_surjective`, `sylowCosetLogMap`,
  `sylowCosetLogMap_surjective`, `sylowLumpedMatrix`, `sylowLumpedStatDist`.
* `sum_sylowBurnsideMatrix_fiber_eq`, `isStronglyLumpable_sylowBurnsideMatrix`,
  `mul_detKernel_eq_detKernel_mul_sylowLumpedMatrix`, `lumpedMatrix_sylowBurnsideMatrix_eq`,
  `pow_mul_detKernel_sylowLumpedMatrix`, `lumpedDist_sylowBurnsideStatDist_eq`.
* `sum_sylowBurnsideMatrix_fiber_sylow_eq`, `isStronglyLumpable_sylowBurnsideMatrix_sylow`,
  `mul_detKernel_eq_detKernel_mul_sylowLumpedMatrix_sylow`,
  `lumpedMatrix_sylowBurnsideMatrix_sylow_eq`, `pow_mul_detKernel_sylowLumpedMatrix_sylow`,
  `lumpedDist_sylowBurnsideStatDist_sylow_eq`.
* `isStochasticMatrix_sylowLumpedMatrix`, `isProbDist_sylowLumpedStatDist`,
  `isStationaryMeasure_sylowLumpedMatrix`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{lem:dist-R}`: `card_filter_inter_conj_cycleSupportCount`,
  `prob_inter_conj_cycleSupportCount`.
* `\label{lem:dist-T}`: `card_filter_fixedBy_doubleCosetSizeLog`,
  `prob_fixedBy_doubleCosetSizeLog`.
* `\label{thrm:lump}`, `\label{eq:dynkin-2}`: `doubleCosetLogMap`, `sylowCosetLogMap`,
  `sylowLumpedMatrix`, `sylowLumpedStatDist`, `sum_sylowBurnsideMatrix_fiber_eq`,
  `isStronglyLumpable_sylowBurnsideMatrix`, `lumpedMatrix_sylowBurnsideMatrix_eq`,
  `lumpedDist_sylowBurnsideStatDist_eq`, `isStronglyLumpable_sylowBurnsideMatrix_sylow`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise

namespace Papers.arxiv_2511_01058

/-! ### 1. Exact distribution of the cycle-support count `R(g)` (`lem:dist-R`) -/

section CycleSupportDistribution

variable (p k : ℕ)

private lemma cycleSupportCount_blockShiftHomOn [NeZero p] (S : Finset (Fin k))
    (v : ↥S → Multiplicative (ZMod p))
    (hv : blockShiftHomOn p k S v ∈ sylowBlockSubgroup p k) :
    cycleSupportCount p k ⟨blockShiftHomOn p k S v, hv⟩ =
      (Finset.univ.filter fun u : ↥S ↦ v u ≠ 1).card := by
  classical
  let vExt : Fin k → Multiplicative (ZMod p) := fun j ↦ if hj : j ∈ S then v ⟨j, hj⟩ else 1
  have hsub : sylowBlockMulEquiv p k vExt = ⟨blockShiftHomOn p k S v, hv⟩ := by
    apply Subtype.ext; dsimp only; rw [coe_sylowBlockMulEquiv_apply, blockShiftHomOn_def]; rfl
  have hsymm : (sylowBlockMulEquiv p k).symm ⟨blockShiftHomOn p k S v, hv⟩ = vExt := by
    rw [← hsub, (sylowBlockMulEquiv p k).symm_apply_apply]
  rw [cycleSupportCount_def]
  refine Finset.card_bij (fun j hj ↦ ⟨j, by
    rw [mem_cycleIndices_iff, hsymm] at hj
    by_contra hn; exact hj (by simp [vExt, hn])⟩)
    (fun j hj ↦ by
      rw [mem_cycleIndices_iff, hsymm] at hj
      have hjs : j ∈ S := by by_contra hn; exact hj (by simp [vExt, hn])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [vExt, hjs] using hj⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨j, hj⟩ hm ↦ ⟨j, by rw [mem_cycleIndices_iff, hsymm]; simpa [vExt, hj] using
      (Finset.mem_filter.mp hm).2, rfl⟩)

private lemma card_fun_support_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (b₀ : β) (y : ℕ) :
    Nat.card { v : α → β // (Finset.univ.filter fun a : α ↦ v a ≠ b₀).card = y } =
      (Fintype.card α).choose y * (Fintype.card β - 1) ^ y := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset α).powersetCard y)
      (g := fun v : α → β ↦ Finset.univ.filter fun a : α ↦ v a ≠ b₀) (fun v hv ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩)]
  have hterm : ∀ T ∈ (Finset.univ : Finset α).powersetCard y,
      (∑ _v ∈ (Finset.univ.filter fun v : α → β ↦
          (Finset.univ.filter fun a : α ↦ v a ≠ b₀).card = y).filter
          (fun v ↦ Finset.univ.filter (fun a : α ↦ v a ≠ b₀) = T), (1 : ℕ)) =
        (Fintype.card β - 1) ^ y := by
    intro T hT; rw [Finset.sum_const, smul_eq_mul, mul_one]
    let e : { v : α → β // Finset.univ.filter (fun a : α ↦ v a ≠ b₀) = T } ≃
        (↥T → { b : β // b ≠ b₀ }) :=
      ⟨fun v a ↦ ⟨v.1 a.1, (Finset.mem_filter.mp (by
          rw [v.2]; exact a.2 : a.1 ∈ Finset.univ.filter (fun x : α ↦ v.1 x ≠ b₀))).2⟩,
       fun f ↦ ⟨fun a ↦ if ha : a ∈ T then (f ⟨a, ha⟩).1 else b₀, by
          ext a; by_cases ha : a ∈ T <;> simp [ha, (fun h ↦ (f ⟨a, h⟩).2)]⟩,
       fun v ↦ Subtype.ext (funext fun a ↦ by
          by_cases ha : a ∈ T
          · simp [ha]
          · have hnot : a ∉ Finset.univ.filter (fun x : α ↦ v.1 x ≠ b₀) := by rwa [v.2]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            simp [ha, hnot]),
       fun f ↦ funext fun ⟨a, ha⟩ ↦ by simp [ha]⟩
    have hfil_eq : (Finset.univ.filter fun v : α → β ↦
          (Finset.univ.filter fun a : α ↦ v a ≠ b₀).card = y).filter
          (fun v ↦ Finset.univ.filter (fun a : α ↦ v a ≠ b₀) = T) =
        Finset.univ.filter
          (fun v : α → β ↦ Finset.univ.filter (fun a : α ↦ v a ≠ b₀) = T) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h, (Finset.mem_powersetCard.mp hT).2], h⟩⟩
    rw [hfil_eq, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
      Fintype.card_coe, (Finset.mem_powersetCard.mp hT).2]
    exact congrArg (· ^ y) ((Fintype.card_subtype_compl (fun b : β ↦ b = b₀)).trans
      (congrArg (Fintype.card β - ·) (Fintype.card_eq_one_iff.mpr
        ⟨⟨b₀, rfl⟩, fun ⟨_, hb⟩ ↦ Subtype.ext hb⟩)))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    smul_eq_mul]

/-- Exact count of stabilizer elements `(σ g σ⁻¹, g)` in `H ∩ σ⁻¹ H σ` with `R(g) = y`. -/
theorem card_filter_inter_conj_cycleSupportCount [Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) (y : ℕ) :
    Nat.card { g : ↥(sylowBlockSubgroup p k ⊓ (MulAut.conj σ⁻¹ • sylowBlockSubgroup p k)) //
        cycleSupportCount p k ⟨g.1, g.2.1⟩ = y } =
      (2 * k - doubleCosetSizeLog p k σ).choose y * (p - 1) ^ y := by
  classical
  let S := blockConjSet p k σ
  let f : (↥S → Multiplicative (ZMod p)) →
      ↥(sylowBlockSubgroup p k ⊓ (MulAut.conj σ⁻¹ • sylowBlockSubgroup p k)) :=
    fun v ↦ ⟨blockShiftHomOn p k S v, (inter_conj_eq_range_blockShiftHomOn p k σ).symm ▸ ⟨v, rfl⟩⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun _ _ hv ↦ blockShiftHomOn_injective p k S (congrArg Subtype.val hv), fun ⟨g, hg⟩ ↦ by
      obtain ⟨v, hv⟩ := (inter_conj_eq_range_blockShiftHomOn p k σ) ▸ hg
      exact ⟨v, Subtype.ext hv⟩⟩
  let e := Equiv.ofBijective f hf_bij
  have heq :
      { v : ↥S → Multiplicative (ZMod p) //
          (Finset.univ.filter fun u : ↥S ↦ v u ≠ 1).card = y } ≃
        { g : ↥(sylowBlockSubgroup p k ⊓ (MulAut.conj σ⁻¹ • sylowBlockSubgroup p k)) //
            cycleSupportCount p k ⟨g.1, g.2.1⟩ = y } :=
    Equiv.subtypeEquiv e fun v ↦ by
      have hcs : cycleSupportCount p k ⟨(e v).1, (e v).2.1⟩ =
          (Finset.univ.filter fun u : ↥S ↦ v u ≠ 1).card :=
        cycleSupportCount_blockShiftHomOn p k S v (e v).2.1
      rw [hcs, eq_comm]
  have hS : Fintype.card ↥S = 2 * k - doubleCosetSizeLog p k σ := by
    have hle : (blockConjSet p k σ).card ≤ k :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    rw [Fintype.card_coe, doubleCosetSizeLog_def]; dsimp only [S]; omega
  have hM : Fintype.card (Multiplicative (ZMod p)) = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [← Nat.card_congr heq, card_fun_support_eq (1 : Multiplicative (ZMod p)) y, hS, hM]

/-- Exact binomial distribution of `R(g)` for uniform `g ∈ H ∩ σ⁻¹ H σ`.
-/
theorem prob_inter_conj_cycleSupportCount [hp : Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) (y : ℕ) :
    (Nat.card { g : ↥(sylowBlockSubgroup p k ⊓ (MulAut.conj σ⁻¹ • sylowBlockSubgroup p k)) //
          cycleSupportCount p k ⟨g.1, g.2.1⟩ = y } : ℝ) /
        (Nat.card ↥(sylowBlockSubgroup p k ⊓ (MulAut.conj σ⁻¹ • sylowBlockSubgroup p k)) : ℝ) =
      ((2 * k - doubleCosetSizeLog p k σ).choose y : ℝ) *
        (((p : ℝ) - 1) / p) ^ y * (1 / (p : ℝ)) ^ (2 * k - doubleCosetSizeLog p k σ - y) := by
  set r := 2 * k - doubleCosetSizeLog p k σ
  have hr : (blockConjSet p k σ).card = r := by
    have hle : (blockConjSet p k σ).card ≤ k :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    rw [show r = 2 * k - doubleCosetSizeLog p k σ from rfl, doubleCosetSizeLog_def]; omega
  rw [card_filter_inter_conj_cycleSupportCount, card_inter_conj_sylowBlockSubgroup, hr]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  rcases lt_or_ge r y with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt]; simp
  · have hpow : (p : ℝ) ^ r = (p : ℝ) ^ y * (p : ℝ) ^ (r - y) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow, div_pow, div_pow, one_pow]; field_simp [hp_pos.ne']; ring

end CycleSupportDistribution

/-! ### 2. Fixed-point log distribution (`lem:dist-T`) and Kemeny--Snell lumping (`thrm:lump`) -/

section FixedByDistributionAndLumping

variable (p k : ℕ)

/-- Exact count of permutations `τ ∈ S_{pk}^{h, g}` with `doubleCosetSizeLog p k τ = b`
(`\label{lem:dist-T}` numerator). -/
theorem card_filter_fixedBy_doubleCosetSizeLog [Fact p.Prime]
    (h g : sylowBlockSubgroup p k)
    (hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)).Nonempty) (b : ℕ) :
    Fintype.card { τ : MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g) //
        doubleCosetSizeLog p k τ.1 = b } =
      if cycleSupportCount p k g ≤ b ∧ b ≤ 2 * k - cycleSupportCount p k g then
        Nat.factorial (cycleSupportCount p k g) * p ^ b *
          doubleCosetCount p (k - cycleSupportCount p k g) (b - cycleSupportCount p k g)
      else 0 := by
  classical
  set y := cycleSupportCount p k g
  have hyle : y ≤ k := cycleSupportCount_le p k g
  have hbij :
      { τ : MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g) //
          doubleCosetSizeLog p k τ.1 = b } ≃
        { q : Equiv.Perm (Fin (p * (k - y))) × Equiv.Perm (Fin y) × (Fin y → Fin p) //
          y + doubleCosetSizeLog p (k - y) q.1 = b } :=
    Equiv.subtypeEquiv (fixedByEquiv p k h g hne) fun τ ↦
      by rw [doubleCosetSizeLog_fixedByEquiv p k h g hne τ]
  rw [Fintype.card_congr hbij]
  by_cases hb : y ≤ b ∧ b ≤ 2 * k - y
  · simp only [hb, and_self, ↓reduceIte]
    let e2 :
        { q : Equiv.Perm (Fin (p * (k - y))) × Equiv.Perm (Fin y) × (Fin y → Fin p) //
            y + doubleCosetSizeLog p (k - y) q.1 = b } ≃
          { ρ : Equiv.Perm (Fin (p * (k - y))) // doubleCosetSizeLog p (k - y) ρ = b - y } ×
            Equiv.Perm (Fin y) × (Fin y → Fin p) :=
      ⟨fun ⟨⟨ρ, γ, d⟩, hq⟩ ↦ ⟨⟨ρ, by dsimp only at hq; omega⟩, γ, d⟩,
       fun ⟨⟨ρ, hρ⟩, γ, d⟩ ↦ ⟨⟨ρ, γ, d⟩, by dsimp only; omega⟩,
       fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl⟩
    rw [Fintype.card_congr e2, Fintype.card_prod, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype,
      card_filter_doubleCosetSizeLog_eq]
    have hpow : p ^ (b - y) * p ^ y = p ^ b := by rw [← pow_add, Nat.sub_add_cancel hb.1]
    calc (p ^ (b - y) * doubleCosetCount p (k - y) (b - y)) * (Nat.factorial y * p ^ y)
        = Nat.factorial y * (p ^ (b - y) * p ^ y) * doubleCosetCount p (k - y) (b - y) := by ring
      _ = Nat.factorial y * p ^ b * doubleCosetCount p (k - y) (b - y) := by rw [hpow]
  · simp only [hb, ↓reduceIte, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨⟨ρ, _, _⟩, hq⟩ ↦
      hb (by have := doubleCosetSizeLog_mem_Icc p (k - y) ρ; dsimp only at hq; omega)⟩

/-- Exact conditional distribution of `T(τ)` for uniform `τ ∈ S_{pk}^{h, g}`.
On `ℕ`, the guard `y ≤ b` handles truncated subtraction `b - y` for `b < k`. -/
theorem prob_fixedBy_doubleCosetSizeLog [hp : Fact p.Prime]
    (h g : sylowBlockSubgroup p k)
    (hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)).Nonempty) (b : ℕ) :
    (Fintype.card { τ : MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g) //
          doubleCosetSizeLog p k τ.1 = b } : ℝ) /
        (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)) : ℝ) =
      if cycleSupportCount p k g ≤ b ∧ b ≤ 2 * k - cycleSupportCount p k g then
        (p : ℝ) ^ (b - cycleSupportCount p k g) *
          (doubleCosetCount p (k - cycleSupportCount p k g) (b - cycleSupportCount p k g) : ℝ) /
            (Nat.factorial (p * (k - cycleSupportCount p k g)) : ℝ)
      else 0 := by
  set y := cycleSupportCount p k g
  rw [card_filter_fixedBy_doubleCosetSizeLog p k h g hne b,
    card_fixedBy_sylowBlockSubgroup p k h g hne]
  by_cases hb : y ≤ b ∧ b ≤ 2 * k - y
  · change ((if y ≤ b ∧ b ≤ 2 * k - y then Nat.factorial y * p ^ b *
        doubleCosetCount p (k - y) (b - y) else 0 : ℕ) : ℝ) / _ =
      if y ≤ b ∧ b ≤ 2 * k - y then _ else 0
    simp only [hb, and_self, ↓reduceIte]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hpow : (p : ℝ) ^ b = (p : ℝ) ^ (b - y) * (p : ℝ) ^ y := by
      rw [← pow_add, Nat.sub_add_cancel hb.1]
    simp only [Nat.cast_mul, Nat.cast_pow]; rw [hpow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y),
      pow_ne_zero y hp_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p * (k - y)))]
    dsimp only [y]; ring
  · change ((if y ≤ b ∧ b ≤ 2 * k - y then Nat.factorial y * p ^ b *
        doubleCosetCount p (k - y) (b - y) else 0 : ℕ) : ℝ) / _ =
      if y ≤ b ∧ b ≤ 2 * k - y then _ else 0
    simp [hb]

/-- Lumped state space `[k, 2k]` for double-coset log-sizes `T(σ) = log_p |H σ H|`. -/
def sylowCosetLogIcc (k : ℕ) : Finset ℕ := Finset.Icc k (2 * k)

theorem sylowCosetLogIcc_def (k : ℕ) : sylowCosetLogIcc k = Finset.Icc k (2 * k) := rfl

@[simp, grind =]
theorem mem_sylowCosetLogIcc {k a : ℕ} : a ∈ sylowCosetLogIcc k ↔ k ≤ a ∧ a ≤ 2 * k :=
  Finset.mem_Icc

/-- `sylowCosetLogIcc k` is always nonempty since `k ∈ [k, 2 * k]`. -/
instance instNonemptySylowCosetLogIcc (k : ℕ) : Nonempty (sylowCosetLogIcc k) :=
  ⟨⟨k, mem_sylowCosetLogIcc.mpr ⟨le_rfl, by omega⟩⟩⟩

/-- Lumping map `T : S_{pk} → [k, 2k]` sending `σ` to `doubleCosetSizeLog p k σ`. -/
noncomputable def doubleCosetLogMap (p k : ℕ) (σ : Equiv.Perm (Fin (p * k))) :
    sylowCosetLogIcc k :=
  ⟨doubleCosetSizeLog p k σ, mem_sylowCosetLogIcc.mpr (doubleCosetSizeLog_mem_Icc p k σ)⟩

theorem doubleCosetLogMap_def (p k : ℕ) (σ : Equiv.Perm (Fin (p * k))) :
    doubleCosetLogMap p k σ = ⟨doubleCosetSizeLog p k σ,
      mem_sylowCosetLogIcc.mpr (doubleCosetSizeLog_mem_Icc p k σ)⟩ := rfl

@[simp, grind =]
theorem coe_doubleCosetLogMap (p k : ℕ) (σ : Equiv.Perm (Fin (p * k))) :
    (doubleCosetLogMap p k σ : ℕ) = doubleCosetSizeLog p k σ := rfl

/-- For prime `p ≥ 5`, `doubleCosetLogMap p k : S_{pk} → [k, 2k]` is surjective. -/
theorem doubleCosetLogMap_surjective [Fact p.Prime] (hp5 : 5 ≤ p) :
    Function.Surjective (doubleCosetLogMap p k) := fun ⟨_, ha⟩ ↦
  let ⟨σ, hσ⟩ := exists_doubleCosetSizeLog_eq p k hp5
    (mem_sylowCosetLogIcc.mp ha).1 (mem_sylowCosetLogIcc.mp ha).2
  ⟨σ, Subtype.ext hσ⟩

/-- Lumped transition kernel `\overline{P}(a, b)` on `sylowCosetLogIcc k`
(`\label{eq:lump-P}` / `\label{eq:dynkin}`). -/
noncomputable def sylowLumpedMatrix (p k : ℕ) :
    Matrix (sylowCosetLogIcc k) (sylowCosetLogIcc k) ℝ := Matrix.of fun a b ↦
  ∑ y ∈ Finset.range (2 * k - max a.1 b.1 + 1),
    ((2 * k - a.1).choose y : ℝ) * (((p : ℝ) - 1) / p) ^ y *
      ((p : ℝ) ^ (a.1 + b.1 - 2 * k) / (Nat.factorial (p * (k - y)) : ℝ)) *
      (doubleCosetCount p (k - y) (b.1 - y) : ℝ)

theorem sylowLumpedMatrix_def : sylowLumpedMatrix p k = Matrix.of fun a b ↦
    ∑ y ∈ Finset.range (2 * k - max a.1 b.1 + 1),
      ((2 * k - a.1).choose y : ℝ) * (((p : ℝ) - 1) / p) ^ y *
        ((p : ℝ) ^ (a.1 + b.1 - 2 * k) / (Nat.factorial (p * (k - y)) : ℝ)) *
        (doubleCosetCount p (k - y) (b.1 - y) : ℝ) := rfl

@[simp, grind =]
theorem sylowLumpedMatrix_apply (a b : sylowCosetLogIcc k) : sylowLumpedMatrix p k a b =
    ∑ y ∈ Finset.range (2 * k - max a.1 b.1 + 1),
      ((2 * k - a.1).choose y : ℝ) * (((p : ℝ) - 1) / p) ^ y *
        ((p : ℝ) ^ (a.1 + b.1 - 2 * k) / (Nat.factorial (p * (k - y)) : ℝ)) *
        (doubleCosetCount p (k - y) (b.1 - y) : ℝ) := rfl

private lemma sylowLumpedMatrix_apply_eq_sum_range [hp : Fact p.Prime]
    (a b : sylowCosetLogIcc k) :
    sylowLumpedMatrix p k a b = ∑ y ∈ Finset.range (2 * k - a.1 + 1),
      ((2 * k - a.1).choose y : ℝ) * (((p : ℝ) - 1) / p) ^ y *
        (1 / (p : ℝ)) ^ (2 * k - a.1 - y) *
        (if y ≤ b.1 ∧ b.1 ≤ 2 * k - y then (p : ℝ) ^ (b.1 - y) *
          (doubleCosetCount p (k - y) (b.1 - y) : ℝ) /
          (Nat.factorial (p * (k - y)) : ℝ) else 0) := by
  have ha := mem_sylowCosetLogIcc.mp a.2; have hb := mem_sylowCosetLogIcc.mp b.2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  rw [sylowLumpedMatrix_apply, ← Finset.sum_subset (Finset.range_mono
    (show 2 * k - max a.1 b.1 + 1 ≤ 2 * k - a.1 + 1 by omega))]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_; rw [Finset.mem_range] at hy
    have hyb : y ≤ b.1 ∧ b.1 ≤ 2 * k - y := ⟨by omega, by omega⟩
    simp only [hyb, and_self, ↓reduceIte]
    rw [one_div, inv_pow,
      show (p : ℝ) ^ (b.1 - y) = (p : ℝ) ^ (2 * k - a.1 - y) * (p : ℝ) ^ (a.1 + b.1 - 2 * k) from
        by rw [← pow_add, show (2 * k - a.1 - y) + (a.1 + b.1 - 2 * k) = b.1 - y by omega]]
    field_simp [pow_ne_zero (2 * k - a.1 - y) hp_pos.ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p * (k - y)))]
  · intro y hy hnot; rw [Finset.mem_range] at hy hnot
    simp [show ¬ (y ≤ b.1 ∧ b.1 ≤ 2 * k - y) by omega]

/-- Lumped stationary distribution `\overline{\pi}(a) = f(a; k) / Z` on `sylowCosetLogIcc k`
(`\label{eq:lump-pi}` / `\label{eq:dynkin-2}`). -/
noncomputable def sylowLumpedStatDist (p k : ℕ) : sylowCosetLogIcc k → ℝ := fun a ↦
  (doubleCosetCount p k a.1 : ℝ) / (totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ)

theorem sylowLumpedStatDist_def : sylowLumpedStatDist p k = fun a ↦
    (doubleCosetCount p k a.1 : ℝ) / (totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) :=
  rfl

@[simp, grind =]
theorem sylowLumpedStatDist_apply (a : sylowCosetLogIcc k) : sylowLumpedStatDist p k a =
    (doubleCosetCount p k a.1 : ℝ) / (totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) :=
  rfl

private lemma card_filter_fixedBy_eq (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (x : ↥H × ↥H) (b : ℕ) :
    ((Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦ doubleCosetSizeLog p k τ = b).filter
        (fun τ ↦ x ∈ MulAction.stabilizer (↥H × ↥H) τ)).card =
      Fintype.card { τ : MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x //
        doubleCosetSizeLog p k τ.1 = b } := by
  classical
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun τ hτ ↦ ⟨τ, MulAction.mem_fixedBy.mpr
      (MulAction.mem_stabilizer_iff.mp (Finset.mem_filter.mp hτ).2)⟩)
    (fun _ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨τ, hτ⟩ hm ↦ ⟨τ, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩,
        MulAction.mem_stabilizer_iff.mpr (MulAction.mem_fixedBy.mp hτ)⟩, rfl⟩)

/-- Strong-lumpability fiber sum identity:
for every `σ : Equiv.Perm (Fin (p * k))` and `b ∈ [k, 2k]`, the total transition probability
from `σ` into `{ τ | T(τ) = b }` equals `sylowLumpedMatrix p k (doubleCosetLogMap p k σ) b`. -/
theorem sum_sylowBurnsideMatrix_fiber_eq [hp : Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) (b : sylowCosetLogIcc k) :
    ∑ τ ∈ Finset.univ.filter (fun τ ↦ doubleCosetLogMap p k τ = b),
        sylowBurnsideMatrix p k (sylowBlockSubgroup p k) σ τ =
      sylowLumpedMatrix p k (doubleCosetLogMap p k σ) b := by
  classical
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  let H := sylowBlockSubgroup p k
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  have hfil_eq : (Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦
      doubleCosetLogMap p k τ = b) =
      Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦
        doubleCosetSizeLog p k τ = b.1 := by ext τ; simp [Subtype.ext_iff]
  rw [hfil_eq]
  simp_rw [sylowBurnsideMatrix_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner (x : ↥H × ↥H) :
      (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (p * k)) ↦
          doubleCosetSizeLog p k τ = b.1),
        if x ∈ MulAction.stabilizer (↥H × ↥H) σ ∧ x ∈ MulAction.stabilizer (↥H × ↥H) τ then
          (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x) : ℝ)⁻¹ else 0) =
        if x ∈ MulAction.stabilizer (↥H × ↥H) σ then
          (Fintype.card { τ : MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x //
              doubleCosetSizeLog p k τ.1 = b.1 } : ℝ) /
            (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x) : ℝ) else 0 := by
    by_cases hx : x ∈ MulAction.stabilizer (↥H × ↥H) σ
    · have hsum : (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (p * k)) ↦
          doubleCosetSizeLog p k τ = b.1), if x ∈ MulAction.stabilizer (↥H × ↥H) σ ∧
            x ∈ MulAction.stabilizer (↥H × ↥H) τ then
          (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x) : ℝ)⁻¹ else 0) =
          ∑ τ ∈ (Finset.univ.filter (fun τ : Equiv.Perm (Fin (p * k)) ↦
              doubleCosetSizeLog p k τ = b.1)).filter
            (fun τ ↦ x ∈ MulAction.stabilizer (↥H × ↥H) τ),
            (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x) : ℝ)⁻¹ := by
        conv_rhs => rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun τ _ ↦ by
          by_cases hτ : x ∈ MulAction.stabilizer (↥H × ↥H) τ <;> simp [hx, hτ]
      rw [hsum]; simp only [hx, ↓reduceIte]
      rw [Finset.sum_const, nsmul_eq_mul, card_filter_fixedBy_eq, div_eq_mul_inv]
    · simp only [hx, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs with h <;> [exact h.1.elim; rfl]
  rw [Finset.sum_congr rfl fun x _ ↦ by convert hinner x]
  let eStab := stabilizerEquivInterConj H σ
  have hstab_card : Fintype.card (MulAction.stabilizer (↥H × ↥H) σ) =
      Nat.card ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eStab.toEquiv]
  let w : ℕ → ℝ := fun y ↦ if y ≤ b.1 ∧ b.1 ≤ 2 * k - y then
    (p : ℝ) ^ (b.1 - y) * (doubleCosetCount p (k - y) (b.1 - y) : ℝ) /
      (Nat.factorial (p * (k - y)) : ℝ) else 0
  have hsum_stab :
      (∑ x : ↥H × ↥H, if x ∈ MulAction.stabilizer (↥H × ↥H) σ then
          (Fintype.card { τ : MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x //
              doubleCosetSizeLog p k τ.1 = b.1 } : ℝ) /
            (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x) : ℝ) else 0) =
        ∑ g : ↥(H ⊓ (MulAut.conj σ⁻¹ • H)), w (cycleSupportCount p k ⟨g.1, g.2.1⟩) := by
    rw [← Finset.sum_filter, ← Finset.sum_coe_sort (Finset.univ.filter
      (· ∈ MulAction.stabilizer (↥H × ↥H) σ)) (fun x ↦
        (Fintype.card { τ : MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x //
            doubleCosetSizeLog p k τ.1 = b.1 } : ℝ) /
          (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x) : ℝ))]
    let eSort : ↥(Finset.univ.filter (· ∈ MulAction.stabilizer (↥H × ↥H) σ)) ≃
        ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) :=
      ⟨fun x ↦ eStab ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
       fun g ↦ ⟨(eStab.symm g).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eStab.symm g).2⟩⟩,
       fun x ↦ Subtype.ext (show (eStab.symm (eStab ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)).1 =
         x.1 from congrArg Subtype.val (eStab.symm_apply_apply _)),
       fun g ↦ eStab.apply_symm_apply g⟩
    refine Fintype.sum_equiv eSort _ _ fun x ↦ ?_
    have hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x.1).Nonempty :=
      ⟨σ, MulAction.mem_fixedBy.mpr (MulAction.mem_stabilizer_iff.mp (Finset.mem_filter.mp x.2).2)⟩
    have hprob := prob_fixedBy_doubleCosetSizeLog p k x.1.1 x.1.2 hne b.1
    rwa [show (⟨(eSort x).1, (eSort x).2.1⟩ : ↥H) = x.1.2 from Subtype.ext rfl]
  rw [hsum_stab, hstab_card, Finset.mul_sum]
  have hmaps : ∀ g ∈ (Finset.univ : Finset ↥(H ⊓ (MulAut.conj σ⁻¹ • H))),
      cycleSupportCount p k ⟨g.1, g.2.1⟩ ∈
        Finset.range (2 * k - doubleCosetSizeLog p k σ + 1) := by
    intro g _; rw [Finset.mem_range]
    have hg_range : g.1 ∈ (blockShiftHomOn p k (blockConjSet p k σ)).range := by
      rw [← inter_conj_eq_range_blockShiftHomOn p k σ]; exact g.2
    obtain ⟨v, hv⟩ := hg_range
    have hsub : (⟨blockShiftHomOn p k (blockConjSet p k σ) v,
        (by rw [hv]; exact g.2.1)⟩ : ↥(sylowBlockSubgroup p k)) = ⟨g.1, g.2.1⟩ := Subtype.ext hv
    have hc : cycleSupportCount p k ⟨g.1, g.2.1⟩ ≤ (blockConjSet p k σ).card := by
      rw [← hsub, cycleSupportCount_blockShiftHomOn]
      exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_coe])
    have hle : (blockConjSet p k σ).card ≤ k :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    rw [doubleCosetSizeLog_def]; omega
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.range (2 * k - doubleCosetSizeLog p k σ + 1)) hmaps,
    sylowLumpedMatrix_apply_eq_sum_range, coe_doubleCosetLogMap]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hfib : (∑ g ∈ Finset.univ.filter (fun g : ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) ↦
        cycleSupportCount p k ⟨g.1, g.2.1⟩ = y),
      (Nat.card ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) : ℝ)⁻¹ * w (cycleSupportCount p k ⟨g.1, g.2.1⟩)) =
      ∑ _g ∈ Finset.univ.filter (fun g : ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) ↦
        cycleSupportCount p k ⟨g.1, g.2.1⟩ = y),
      (Nat.card ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) : ℝ)⁻¹ * w y :=
    Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  have hnum : (Finset.univ.filter (fun g : ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) ↦
      cycleSupportCount p k ⟨g.1, g.2.1⟩ = y)).card =
      Nat.card { g : ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) //
        cycleSupportCount p k ⟨g.1, g.2.1⟩ = y } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hquot : (Nat.card { g : ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) //
        cycleSupportCount p k ⟨g.1, g.2.1⟩ = y } : ℝ) *
      ((Nat.card ↥(H ⊓ (MulAut.conj σ⁻¹ • H)) : ℝ)⁻¹ * w y) =
      ((Nat.card { g : ↥(sylowBlockSubgroup p k ⊓ (MulAut.conj σ⁻¹ • sylowBlockSubgroup p k)) //
          cycleSupportCount p k ⟨g.1, g.2.1⟩ = y } : ℝ) /
        (Nat.card
          ↥(sylowBlockSubgroup p k ⊓ (MulAut.conj σ⁻¹ • sylowBlockSubgroup p k)) : ℝ)) *
        w y := by
    dsimp only [H]; rw [div_eq_mul_inv]; ring
  rw [hfib, Finset.sum_const, nsmul_eq_mul, hnum, hquot, prob_inter_conj_cycleSupportCount]

/-- Strong lumpability of `sylowBurnsideMatrix p k (sylowBlockSubgroup p k)` under
`doubleCosetLogMap p k`. -/
theorem isStronglyLumpable_sylowBurnsideMatrix [Fact p.Prime] :
    ProbabilityTheory.IsStronglyLumpable
      (sylowBurnsideMatrix p k (sylowBlockSubgroup p k)) (doubleCosetLogMap p k) :=
  fun _ _ hσ b ↦ by rw [sum_sylowBurnsideMatrix_fiber_eq, sum_sylowBurnsideMatrix_fiber_eq, hσ]

/-- Matrix intertwining `P * Φ = Φ * K` between `sylowBurnsideMatrix` and `sylowLumpedMatrix`. -/
theorem mul_detKernel_eq_detKernel_mul_sylowLumpedMatrix [Fact p.Prime] :
    sylowBurnsideMatrix p k (sylowBlockSubgroup p k) *
        ProbabilityTheory.detKernel (R := ℝ) (doubleCosetLogMap p k) =
      ProbabilityTheory.detKernel (R := ℝ) (doubleCosetLogMap p k) * sylowLumpedMatrix p k := by
  ext σ b
  rw [ProbabilityTheory.mul_detKernel_apply, ProbabilityTheory.detKernel_mul_apply]
  exact sum_sylowBurnsideMatrix_fiber_eq p k σ b

/-- When `p ≥ 5` is prime, the abstract Kemeny--Snell `lumpedMatrix` agrees identically with
`sylowLumpedMatrix p k`. -/
theorem lumpedMatrix_sylowBurnsideMatrix_eq [Fact p.Prime] (hp5 : 5 ≤ p) :
    ProbabilityTheory.lumpedMatrix (sylowBurnsideMatrix p k (sylowBlockSubgroup p k))
        (doubleCosetLogMap p k) (doubleCosetLogMap_surjective p k hp5) =
      sylowLumpedMatrix p k :=
  ProbabilityTheory.lumpedMatrix_eq_of_intertwine (doubleCosetLogMap_surjective p k hp5)
    (mul_detKernel_eq_detKernel_mul_sylowLumpedMatrix p k)

/-- Iterated intertwining `P ^ t * Φ = Φ * K ^ t` for all `t : ℕ`. -/
theorem pow_mul_detKernel_sylowLumpedMatrix [Fact p.Prime] (t : ℕ) :
    sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t *
        ProbabilityTheory.detKernel (R := ℝ) (doubleCosetLogMap p k) =
      ProbabilityTheory.detKernel (R := ℝ) (doubleCosetLogMap p k) *
        sylowLumpedMatrix p k ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Matrix.mul_assoc, mul_detKernel_eq_detKernel_mul_sylowLumpedMatrix,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

/-- Pushforward of `sylowBurnsideStatDist` along `doubleCosetLogMap` equals `sylowLumpedStatDist`
(`\label{eq:lump-pi}` / `\label{eq:dynkin-2}`). -/
theorem lumpedDist_sylowBurnsideStatDist_eq [hp : Fact p.Prime] :
    ProbabilityTheory.lumpedDist (sylowBurnsideStatDist p k (sylowBlockSubgroup p k))
        (doubleCosetLogMap p k) =
      sylowLumpedStatDist p k := by
  ext b
  have hfil : (Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦
      doubleCosetLogMap p k τ = b) =
      Finset.univ.filter fun τ : Equiv.Perm (Fin (p * k)) ↦
        doubleCosetSizeLog p k τ = b.1 := by ext τ; simp [Subtype.ext_iff]
  rw [ProbabilityTheory.lumpedDist_apply, sylowLumpedStatDist_apply, hfil]
  have hterm : ∀ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (p * k)) ↦
      doubleCosetSizeLog p k τ = b.1),
      sylowBurnsideStatDist p k (sylowBlockSubgroup p k) τ =
        ((totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) * (p : ℝ) ^ b.1)⁻¹ :=
    fun τ hτ ↦ by rw [sylowBurnsideStatDist_sylowBlockSubgroup_apply, (Finset.mem_filter.mp hτ).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_filter_doubleCosetSizeLog_eq]
  have hp0 : (p : ℝ) ^ b.1 ≠ 0 := pow_ne_zero b.1 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [Nat.cast_mul, Nat.cast_pow]; field_simp [hp0]

/-- Lumping map `T_P : S_{pk} → [k, 2k]` for an arbitrary Sylow `p`-subgroup `P` (`k < p`). -/
noncomputable def sylowCosetLogMap [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k))) :
    sylowCosetLogIcc k :=
  ⟨sylowCosetLog p k P σ, Finset.mem_Icc.mpr (card_doubleCoset_sylow_eq_pow p k hk P σ).2⟩

theorem sylowCosetLogMap_def [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k))) :
    sylowCosetLogMap p k hk P σ = ⟨sylowCosetLog p k P σ,
      Finset.mem_Icc.mpr (card_doubleCoset_sylow_eq_pow p k hk P σ).2⟩ := rfl

@[simp, grind =]
theorem coe_sylowCosetLogMap [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k))) :
    (sylowCosetLogMap p k hk P σ : ℕ) = sylowCosetLog p k (P : Subgroup _) σ := rfl

/-- For prime `p ≥ 5` and `k < p`, `sylowCosetLogMap p k hk P : S_{pk} → [k, 2k]` is surjective
for every Sylow `p`-subgroup `P`. -/
theorem sylowCosetLogMap_surjective [Fact p.Prime] (hp5 : 5 ≤ p) (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) :
    Function.Surjective (sylowCosetLogMap p k hk P) := by
  obtain ⟨u, hu⟩ := exists_sylow_conj_eq p k hk P
  intro a
  obtain ⟨σ₀, hσ₀⟩ := doubleCosetLogMap_surjective p k hp5 a
  refine ⟨u * σ₀ * u⁻¹, Subtype.ext ?_⟩
  rw [coe_sylowCosetLogMap, hu, sylowCosetLog_conj_sylowBlockSubgroup]
  simpa [mul_assoc] using congrArg Subtype.val hσ₀

/-- Strong-lumpability fiber sum identity for any Sylow `p`-subgroup `P`
when `k < p`. -/
theorem sum_sylowBurnsideMatrix_fiber_sylow_eq [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k)))
    (b : sylowCosetLogIcc k) :
    ∑ τ ∈ Finset.univ.filter (fun τ ↦ sylowCosetLogMap p k hk P τ = b),
        sylowBurnsideMatrix p k (P : Subgroup _) σ τ =
      sylowLumpedMatrix p k (sylowCosetLogMap p k hk P σ) b := by
  obtain ⟨u, hu⟩ := exists_sylow_conj_eq p k hk P
  have hlog (x : Equiv.Perm (Fin (p * k))) :
      sylowCosetLogMap p k hk P x = doubleCosetLogMap p k (u⁻¹ * x * u) :=
    Subtype.ext (by
      rw [coe_sylowCosetLogMap, coe_doubleCosetLogMap, hu, sylowCosetLog_conj_sylowBlockSubgroup])
  rw [hlog σ, ← sum_sylowBurnsideMatrix_fiber_eq p k (u⁻¹ * σ * u) b]
  refine Finset.sum_bij (fun τ _ ↦ u⁻¹ * τ * u) ?_ ?_ ?_ ?_
  · intro τ hτ
    rw [Finset.mem_filter] at hτ ⊢
    exact ⟨Finset.mem_univ _, (hlog τ).symm.trans hτ.2⟩
  · intro τ₁ _ τ₂ _ h
    exact mul_left_cancel (mul_right_cancel h)
  · intro τ₀ hτ₀
    rw [Finset.mem_filter] at hτ₀
    refine ⟨u * τ₀ * u⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hlog]; simpa [mul_assoc] using hτ₀.2
    · group
  · intro τ _
    rw [hu]
    conv_lhs => rw [show σ = u * (u⁻¹ * σ * u) * u⁻¹ by group,
      show τ = u * (u⁻¹ * τ * u) * u⁻¹ by group]
    exact sylowBurnsideMatrix_conj_apply p k (sylowBlockSubgroup p k) u (u⁻¹ * σ * u) (u⁻¹ * τ * u)

/-- Strong lumpability of `sylowBurnsideMatrix p k P` under `sylowCosetLogMap`
for any Sylow `p`-subgroup `P` when `k < p`. -/
theorem isStronglyLumpable_sylowBurnsideMatrix_sylow [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) :
    ProbabilityTheory.IsStronglyLumpable
      (sylowBurnsideMatrix p k (P : Subgroup _)) (sylowCosetLogMap p k hk P) :=
  fun _ _ hσ b ↦ by
    rw [sum_sylowBurnsideMatrix_fiber_sylow_eq, sum_sylowBurnsideMatrix_fiber_sylow_eq, hσ]

/-- Matrix intertwining `P * Φ = Φ * K` for an arbitrary Sylow `p`-subgroup `P` (`k < p`). -/
theorem mul_detKernel_eq_detKernel_mul_sylowLumpedMatrix_sylow [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) :
    sylowBurnsideMatrix p k (P : Subgroup _) *
        ProbabilityTheory.detKernel (R := ℝ) (sylowCosetLogMap p k hk P) =
      ProbabilityTheory.detKernel (R := ℝ) (sylowCosetLogMap p k hk P) *
        sylowLumpedMatrix p k := by
  ext σ b
  rw [ProbabilityTheory.mul_detKernel_apply, ProbabilityTheory.detKernel_mul_apply]
  exact sum_sylowBurnsideMatrix_fiber_sylow_eq p k hk P σ b

/-- When `p ≥ 5` is prime and `k < p`, the Kemeny--Snell `lumpedMatrix` for any Sylow `p`-subgroup
`P` agrees identically with `sylowLumpedMatrix p k`. -/
theorem lumpedMatrix_sylowBurnsideMatrix_sylow_eq [Fact p.Prime] (hp5 : 5 ≤ p) (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) :
    ProbabilityTheory.lumpedMatrix (sylowBurnsideMatrix p k (P : Subgroup _))
        (sylowCosetLogMap p k hk P) (sylowCosetLogMap_surjective p k hp5 hk P) =
      sylowLumpedMatrix p k :=
  ProbabilityTheory.lumpedMatrix_eq_of_intertwine (sylowCosetLogMap_surjective p k hp5 hk P)
    (mul_detKernel_eq_detKernel_mul_sylowLumpedMatrix_sylow p k hk P)

/-- Iterated intertwining for an arbitrary Sylow `p`-subgroup `P` (`k < p`). -/
theorem pow_mul_detKernel_sylowLumpedMatrix_sylow [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (t : ℕ) :
    sylowBurnsideMatrix p k (P : Subgroup _) ^ t *
        ProbabilityTheory.detKernel (R := ℝ) (sylowCosetLogMap p k hk P) =
      ProbabilityTheory.detKernel (R := ℝ) (sylowCosetLogMap p k hk P) *
        sylowLumpedMatrix p k ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Matrix.mul_assoc, mul_detKernel_eq_detKernel_mul_sylowLumpedMatrix_sylow,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

/-- Pushforward of `sylowBurnsideStatDist p k P` along `sylowCosetLogMap` equals
`sylowLumpedStatDist` for any Sylow `p`-subgroup `P` (`k < p`). -/
theorem lumpedDist_sylowBurnsideStatDist_sylow_eq [Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) :
    ProbabilityTheory.lumpedDist (sylowBurnsideStatDist p k (P : Subgroup _))
        (sylowCosetLogMap p k hk P) =
      sylowLumpedStatDist p k := by
  obtain ⟨u, hu⟩ := exists_sylow_conj_eq p k hk P
  have hlog (x : Equiv.Perm (Fin (p * k))) :
      sylowCosetLogMap p k hk P x = doubleCosetLogMap p k (u⁻¹ * x * u) :=
    Subtype.ext (by
      rw [coe_sylowCosetLogMap, coe_doubleCosetLogMap, hu, sylowCosetLog_conj_sylowBlockSubgroup])
  ext b
  rw [← lumpedDist_sylowBurnsideStatDist_eq p k, ProbabilityTheory.lumpedDist_apply,
    ProbabilityTheory.lumpedDist_apply]
  refine Finset.sum_bij (fun τ _ ↦ u⁻¹ * τ * u) ?_ ?_ ?_ ?_
  · intro τ hτ
    rw [Finset.mem_filter] at hτ ⊢
    exact ⟨Finset.mem_univ _, (hlog τ).symm.trans hτ.2⟩
  · intro τ₁ _ τ₂ _ h
    exact mul_left_cancel (mul_right_cancel h)
  · intro τ₀ hτ₀
    rw [Finset.mem_filter] at hτ₀
    refine ⟨u * τ₀ * u⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hlog]; simpa [mul_assoc] using hτ₀.2
    · group
  · intro τ _
    rw [hu]
    conv_lhs => rw [show τ = u * (u⁻¹ * τ * u) * u⁻¹ by group]
    exact sylowBurnsideStatDist_conj_apply p k (sylowBlockSubgroup p k) u (u⁻¹ * τ * u)

private lemma sum_Icc_pow_mul_doubleCosetCount [Fact p.Prime] (m : ℕ) :
    ∑ c ∈ Finset.Icc m (2 * m), p ^ c * doubleCosetCount p m c = Nat.factorial (p * m) := by
  simp_rw [← card_filter_doubleCosetSizeLog_eq]
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.Icc m (2 * m)).biUnion (fun c ↦
        Finset.univ.filter fun τ : Equiv.Perm (Fin (p * m)) ↦
          doubleCosetSizeLog p m τ = c) = Finset.univ := by
      ext τ
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact ⟨_, doubleCosetSizeLog_mem_Icc p m τ, rfl⟩
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ ↦
      hne ((Finset.mem_filter.mp hτ₁).2.symm.trans (Finset.mem_filter.mp hτ₂).2)

/-- `sylowLumpedMatrix p k` is a row-stochastic matrix for every prime `p` and `k : ℕ`. -/
theorem isStochasticMatrix_sylowLumpedMatrix [hp : Fact p.Prime] :
    ProbabilityTheory.IsStochasticMatrix (sylowLumpedMatrix p k) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  refine ⟨fun a b ↦ (by
      rw [sylowLumpedMatrix_apply]; refine Finset.sum_nonneg fun y _ ↦ ?_
      have hq : 0 ≤ ((p : ℝ) - 1) / (p : ℝ) := div_nonneg (sub_nonneg.mpr hp1) hp_pos.le
      positivity), fun a ↦ ?_⟩
  have ha := mem_sylowCosetLogIcc.mp a.2
  simp_rw [sylowLumpedMatrix_apply_eq_sum_range]
  rw [Finset.sum_comm]
  have hinner (y : ℕ) (hy : y ∈ Finset.range (2 * k - a.1 + 1)) :
      (∑ b : sylowCosetLogIcc k,
        ((2 * k - a.1).choose y : ℝ) * (((p : ℝ) - 1) / p) ^ y *
          (1 / (p : ℝ)) ^ (2 * k - a.1 - y) *
          (if y ≤ b.1 ∧ b.1 ≤ 2 * k - y then (p : ℝ) ^ (b.1 - y) *
            (doubleCosetCount p (k - y) (b.1 - y) : ℝ) /
            (Nat.factorial (p * (k - y)) : ℝ) else 0)) =
        ((2 * k - a.1).choose y : ℝ) * (((p : ℝ) - 1) / p) ^ y *
          (1 / (p : ℝ)) ^ (2 * k - a.1 - y) := by
    rw [← Finset.mul_sum]
    suffices h1 : (∑ b : sylowCosetLogIcc k, if y ≤ b.1 ∧ b.1 ≤ 2 * k - y then
        (p : ℝ) ^ (b.1 - y) * (doubleCosetCount p (k - y) (b.1 - y) : ℝ) /
          (Nat.factorial (p * (k - y)) : ℝ) else 0) = 1 by rw [h1, mul_one]
    have hyk : y ≤ k := by rw [Finset.mem_range] at hy; omega
    have htot : (∑ b : sylowCosetLogIcc k, if y ≤ b.1 ∧ b.1 ≤ 2 * k - y then
        (p : ℝ) ^ (b.1 - y) * (doubleCosetCount p (k - y) (b.1 - y) : ℝ) /
          (Nat.factorial (p * (k - y)) : ℝ) else 0) =
        ∑ c ∈ Finset.Icc (k - y) (2 * (k - y)), (p : ℝ) ^ c *
          (doubleCosetCount p (k - y) c : ℝ) / (Nat.factorial (p * (k - y)) : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun b _ ↦ b.1 - y)
        (fun b hb ↦ Finset.mem_Icc.mpr (by
          have := mem_sylowCosetLogIcc.mp b.2; have := (Finset.mem_filter.mp hb).2; omega))
        (fun _ hb₁ _ hb₂ h ↦ Subtype.ext (by
          have := (Finset.mem_filter.mp hb₁).2
          have := (Finset.mem_filter.mp hb₂).2; omega))
        (fun c hc ↦ by
          have hc' := Finset.mem_Icc.mp hc
          refine ⟨⟨c + y, mem_sylowCosetLogIcc.mpr ⟨by omega, by omega⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          dsimp only; omega)
        (fun _ _ ↦ rfl)
    have hperm : (∑ c ∈ Finset.Icc (k - y) (2 * (k - y)),
        (p : ℝ) ^ c * (doubleCosetCount p (k - y) c : ℝ)) =
        (Nat.factorial (p * (k - y)) : ℝ) := by
      exact_mod_cast sum_Icc_pow_mul_doubleCosetCount p (k - y)
    rw [htot, ← Finset.sum_div, hperm, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rw [Finset.sum_congr rfl hinner]
  have hbin := (add_pow (((p : ℝ) - 1) / p) (1 / (p : ℝ)) (2 * k - a.1)).symm
  have hadd1 : (((p : ℝ) - 1) / p + 1 / (p : ℝ)) = 1 := by field_simp [hp_pos.ne']; ring
  rw [hadd1, one_pow] at hbin
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans hbin

/-- `sylowLumpedStatDist p k` is a probability distribution on `sylowCosetLogIcc k`. -/
theorem isProbDist_sylowLumpedStatDist [Fact p.Prime] :
    ProbabilityTheory.IsProbDist (sylowLumpedStatDist p k) := by
  rw [ProbabilityTheory.isProbDist_iff]
  have hpos : (0 : ℝ) < (totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) :=
    Nat.cast_pos.mpr (totalDoubleCosetCount_pos p k _)
  refine ⟨fun a ↦ div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
  simp_rw [sylowLumpedStatDist_apply]
  rw [← Finset.sum_div]
  have hsum : (∑ a : sylowCosetLogIcc k, (doubleCosetCount p k a.1 : ℝ)) =
      ∑ x ∈ Finset.Icc k (2 * k), (doubleCosetCount p k x : ℝ) := by
    rw [← sylowCosetLogIcc_def]
    exact Finset.sum_coe_sort (sylowCosetLogIcc k) (fun x ↦ (doubleCosetCount p k x : ℝ))
  have hZ : (∑ x ∈ Finset.Icc k (2 * k), (doubleCosetCount p k x : ℝ)) =
      (totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) := by
    exact_mod_cast (totalDoubleCosetCount_eq_sum_Icc p k).symm
  rw [hsum, hZ, div_self hpos.ne']

/-- `sylowLumpedStatDist p k` is stationary for `sylowLumpedMatrix p k`. -/
theorem isStationaryMeasure_sylowLumpedMatrix [Fact p.Prime] :
    ProbabilityTheory.IsStationaryMeasure (sylowLumpedMatrix p k) (sylowLumpedStatDist p k) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff, ← lumpedDist_sylowBurnsideStatDist_eq,
    ProbabilityTheory.lumpedDist_eq_vecMul_detKernel, Matrix.vecMul_vecMul,
    ← mul_detKernel_eq_detKernel_mul_sylowLumpedMatrix, ← Matrix.vecMul_vecMul]
  exact congrArg (· ᵥ* ProbabilityTheory.detKernel (R := ℝ) (doubleCosetLogMap p k))
    (isStationaryMeasure_sylowBurnsideMatrix p k (sylowBlockSubgroup p k))

end FixedByDistributionAndLumping

end Papers.arxiv_2511_01058
