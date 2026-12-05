module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.EpsilonRange

import Papers.arxiv_2510_03580.ColoredPinnacles

/-!
# Complement Characterization, Sub-Maximal Equality, and Odd Complement Criterion

Complement characterization of $\APS(m, 1, n) \setminus \APS(m, p, n)$, equality
$\APS_d(m, p, n) = \APS_d(m, 1, n)$ for $d < \lceil (n - 1)/2 \rceil$ and all even $n = 2r$,
and the odd-length complement exponent criterion ($\exists z \in P,\; z.\mathrm{expOf} < m - p
\implies P \in \APS(m, p, 2r + 1)$), proved under standard Lean axioms.

## Main declarations

- `mem_apsAllFinset_sdiff_apsComplexAllFinset_iff`,
  `mem_apsAllFinset_sdiff_apsComplexAllFinset_iff_int`.
- `apsComplexFinset_eq_apsFinset`, `apsComplexAllFinset_two_mul_eq_apsAllFinset`,
  `apsComplexAllFinset_two_two_four_eq_apsAllFinset`,
  `singleton_one_zero_mem_apsAll_sdiff_apsComplex_two_two_three`.
- `mem_apsComplexAllFinset_odd_of_exists_expOf_lt`, `expOf_ge_sub_of_mem_sdiff_odd`.

## Source correspondence

Corresponds to Section 3 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 953–996; unlabelled Corollary, `\label{thm:APS-complex-equal}`, `\label{cor:APS-even}`,
`\label{lem:APScomplement}`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section ComplementAndEvenEquality

/-- Characterization of the complement $\APS(m, 1, n) \setminus \APS(m, p, n)$
(`Arxiv.tex` lines 953–961, $\mathbb{N}$-multiplier form). -/
theorem mem_apsAllFinset_sdiff_apsComplexAllFinset_iff {m p n : ℕ}
    {P : Finset (WreathElem m n)} :
    P ∈ apsAllFinset m n \ apsComplexAllFinset m p n ↔
      P ∈ apsAllFinset m n ∧
        ∀ (hm : 0 < m) (hP : P ∈ apsAllFinset m n) (w : EquivariantWreathPerm m n),
          EquivariantWreathPerm.pin hm w = P →
            ¬ ∃ k : ℕ, epsilonSum hm w ≤ p * k ∧
              p * k ≤ epsilonSum hm (canonicalWitness hm P hP) := by
  rw [Finset.mem_sdiff]
  refine and_congr_right fun hP ↦ ⟨fun hnot hm hP' w hw ⟨k, hk1, hk2⟩ ↦ ?_, fun hall hc ↦ ?_⟩
  · obtain ⟨w', hw'_pin, hw'_eps⟩ := exists_witness_epsilonSum_eq_of_le hm hP' w hw hk1 hk2
    exact hnot (mem_apsComplexAllFinset_iff.mpr ⟨hm, w', hw'_eps ▸ dvd_mul_right p k, hw'_pin⟩)
  · rcases mem_apsComplexAllFinset_iff.mp hc with ⟨hm, w, ⟨k, hk⟩, hw⟩
    exact hall hm hP w hw ⟨k, hk.le, hk ▸ epsilonSum_le_epsilonSum_canonicalWitness hm hP w hw⟩

/-- Integer-multiplier characterization of $\APS(m, 1, n) \setminus \APS(m, p, n)$
(`Arxiv.tex` lines 953–961). -/
theorem mem_apsAllFinset_sdiff_apsComplexAllFinset_iff_int {m p n : ℕ}
    {P : Finset (WreathElem m n)} :
    P ∈ apsAllFinset m n \ apsComplexAllFinset m p n ↔
      P ∈ apsAllFinset m n ∧
        ∀ (hm : 0 < m) (hP : P ∈ apsAllFinset m n) (w : EquivariantWreathPerm m n),
          EquivariantWreathPerm.pin hm w = P →
            ¬ ∃ k : ℤ, (epsilonSum hm w : ℤ) ≤ (p : ℤ) * k ∧
              (p : ℤ) * k ≤ (epsilonSum hm (canonicalWitness hm P hP) : ℤ) := by
  rw [mem_apsAllFinset_sdiff_apsComplexAllFinset_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun hm hP w _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨k, hk1, hk2⟩
    exact ⟨(k : ℤ), by exact_mod_cast hk1, by exact_mod_cast hk2⟩
  · rintro ⟨k, hk1, hk2⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · refine ⟨0, ?_, ?_⟩
      · simp only [Nat.cast_zero, zero_mul] at hk1; omega
      · simp only [Nat.cast_zero, zero_mul] at hk2 ⊢; exact Nat.zero_le _
    · have hk_nonneg : (0 : ℤ) ≤ k := by
        have hmul : (0 : ℤ) ≤ (p : ℤ) * k := le_trans (Int.natCast_nonneg _) hk1
        exact nonneg_of_mul_nonneg_right hmul (by exact_mod_cast hp_pos)
      have hpk_mul : ((p * k.toNat : ℕ) : ℤ) = (p : ℤ) * k := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg hk_nonneg]
      exact ⟨k.toNat, by omega, by omega⟩

/-- Sub-maximal equality (`\label{thm:APS-complex-equal}`, `Arxiv.tex` lines 965–977):
whenever `0 < m`, `p ∣ m`, and `2 * d + 2 ≤ n` (equivalently `d < n / 2`), we have
$\APS_d(m, p, n) = \APS_d(m, 1, n)$. -/
theorem apsComplexFinset_eq_apsFinset {m p n d : ℕ} (hm : 0 < m) (hp : p ∣ m)
    (hd : 2 * d + 2 ≤ n) :
    apsComplexFinset m p n d = apsFinset m n d := by
  apply Finset.Subset.antisymm (apsComplexFinset_subset_apsFinset m p n d)
  intro P hP
  have hP_card : P.card ≤ d := (mem_apsFinset_iff.mp hP).2.1
  have hP_all : P ∈ apsAllFinset m n := apsFinset_subset_apsAllFinset m n d hP
  have hp_pos : 0 < p := Nat.pos_of_dvd_of_pos hp hm
  have hp_le_m : p ≤ m := Nat.le_of_dvd hm hp
  let ω := canonicalWitness hm P hP_all; let r := epsilonSum hm ω % p
  by_cases hr0 : r = 0
  · exact mem_apsComplexFinset_iff.mpr
      ⟨hm, hP_card, ω, Nat.dvd_of_mod_eq_zero hr0, pin_canonicalWitness hm P hP_all⟩
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  have hr_lt_p : r < p := Nat.mod_lt _ hp_pos
  have hn2 : 2 ≤ n := by omega
  let v : Fin n → WreathElem m n := fun k ↦ ω.1 (WreathElem.baseElem hm k)
  have hvinj := EquivariantWreathPerm.injective_coordOf_apply_baseElem hm ω
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hi0_np : ¬ (i0.rev.val < 2 * P.card ∧ i0.rev.val % 2 = 1) := by
    have : i0.rev.val = n - 1 := by simp [i0, Fin.val_rev]
    omega
  have hi1_np : ¬ (i1.rev.val < 2 * P.card ∧ i1.rev.val % 2 = 1) := by
    have : i1.rev.val = n - 2 := by simp [i1, Fin.val_rev]
    omega
  have he0 := canonicalWitness_nonpeak_expOf hm P hP_all hi0_np
  have he1 := canonicalWitness_nonpeak_expOf hm P hP_all hi1_np
  let v' : Fin n → WreathElem m n := fun k ↦
    if k = i0 then WreathElem.mk ⟨(m - 1) - r, by omega⟩ (v i0).coordOf else v k
  have hvinj' : Function.Injective fun k ↦ (v' k).coordOf := fun k₁ k₂ h ↦ by
    have hcoord : ∀ k, (v' k).coordOf = (v k).coordOf := fun k ↦ by
      dsimp only [v']; split_ifs with hk
      · subst hk; exact WreathElem.coordOf_mk hm _ _
      · rfl
    exact hvinj ((hcoord k₁).symm.trans (h.trans (hcoord k₂)))
  let w' := EquivariantWreathPerm.ofBaseFn hm v' hvinj'
  have hw'_apply : ∀ k : Fin n, w'.1 (WreathElem.baseElem hm k) = v' k :=
    fun k ↦ ofBaseFn_apply_baseElem hm v' hvinj' k
  have hpeak_iff : ∀ k : Fin n,
      EquivariantWreathPerm.IsPeakAt hm w' k ↔ EquivariantWreathPerm.IsPeakAt hm ω k := by
    intro k
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ 2 ≤ k.val) with hk0 | hk1 | hk2
    · obtain rfl : k = i0 := Fin.ext hk0
      rw [EquivariantWreathPerm.isPeakAt_iff, EquivariantWreathPerm.isPeakAt_iff]
      simp [show ¬ 0 < i0.val by simp [i0]]
    · obtain rfl : k = i1 := Fin.ext hk1
      have hnp_ω : ¬ EquivariantWreathPerm.IsPeakAt hm ω i1 := by
        rw [isPeakAt_canonicalWitness_iff hm P hP_all]; exact hi1_np
      refine ⟨fun hpk ↦ False.elim ?_, fun hpk ↦ False.elim (hnp_ω hpk)⟩
      rcases (EquivariantWreathPerm.isPeakAt_iff hm w' i1).mp hpk with ⟨_, _, hl, -⟩
      have hpred : (⟨i1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i1.isLt⟩ : Fin n) = i0 :=
        Fin.ext rfl
      rw [hpred, hw'_apply, hw'_apply] at hl
      have hne10 : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
      simp only [v', ↓reduceIte, hne10] at hl
      conv_rhs at hl => rw [← WreathElem.mk_expOf_coordOf hm (v i1)]
      rw [he1, WreathElem.mk_lt_mk_iff hm] at hl
      rcases hl with hlt | ⟨heq, _⟩
      · have : m - 1 < (m - 1) - r := hlt; omega
      · have : (m - 1) - r = m - 1 := congrArg Fin.val heq; omega
    · rw [EquivariantWreathPerm.isPeakAt_iff, EquivariantWreathPerm.isPeakAt_iff]
      refine and_congr_right fun _ ↦ exists_congr fun hlt ↦ ?_
      have hne0 : k ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0] at this; omega
      have hne_l : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin n) ≠ i0 :=
        fun h ↦ by have := congrArg Fin.val h; simp [i0] at this; omega
      have hne_r : (⟨k.val + 1, hlt⟩ : Fin n) ≠ i0 := fun h ↦ by
        have := congrArg Fin.val h; simp [i0] at this
      rw [hw'_apply, hw'_apply, hw'_apply]
      simp only [v', hne0, hne_l, hne_r, ↓reduceIte]; rfl
  have hw'_pin : EquivariantWreathPerm.pin hm w' = P := by
    rw [← pin_canonicalWitness hm P hP_all]
    ext z; rw [EquivariantWreathPerm.mem_pin_iff, EquivariantWreathPerm.mem_pin_iff]
    refine exists_congr fun k ↦ ?_
    rw [hpeak_iff k]
    refine and_congr_right fun hpk ↦ ?_
    have hk_ne0 : k ≠ i0 := fun h ↦ by
      rw [h] at hpk; have := ((EquivariantWreathPerm.isPeakAt_iff hm ω i0).mp hpk).1
      simp [i0] at this
    rw [hw'_apply]; simp only [v', hk_ne0, ↓reduceIte]; rfl
  have hw'_eps : epsilonSum hm w' = epsilonSum hm ω - r := by
    rw [epsilonSum_ofBaseFn, epsilonSum_def]
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (v' k).expOf.val) (Finset.mem_univ i0),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ (v k).expOf.val) (Finset.mem_univ i0)]
    have hsum_eq : ∑ k ∈ Finset.univ.erase i0, (v' k).expOf.val =
        ∑ k ∈ Finset.univ.erase i0, (v k).expOf.val :=
      Finset.sum_congr rfl fun k hk ↦ by simp only [v', Finset.ne_of_mem_erase hk, ↓reduceIte]
    have he0' : (v' i0).expOf.val = (m - 1) - r := by
      simp only [v', ↓reduceIte, WreathElem.expOf_mk hm]
    have he0v : (v i0).expOf.val = m - 1 := congrArg Fin.val he0
    rw [hsum_eq, he0', he0v]; omega
  have hdvd : p ∣ epsilonSum hm w' := by
    rw [hw'_eps]; refine ⟨epsilonSum hm ω / p, ?_⟩
    have hdiv := Nat.div_add_mod (epsilonSum hm ω) p; dsimp only [r] at *; omega
  exact mem_apsComplexFinset_iff.mpr ⟨hm, hP_card, w', hdvd, hw'_pin⟩

/-- Even-length equality (`\label{cor:APS-even}`, `Arxiv.tex` lines 981–984):
for positive `m, p, r` with `p ∣ m`, $\APS(m, p, 2r) = \APS(m, 1, 2r)$. -/
theorem apsComplexAllFinset_two_mul_eq_apsAllFinset {m p r : ℕ} (hm : 0 < m) (hp : p ∣ m)
    (hr : 0 < r) :
    apsComplexAllFinset m p (2 * r) = apsAllFinset m (2 * r) := by
  rw [← apsComplexFinset_floor_eq_apsComplexAllFinset, ← apsFinset_floor_eq_apsAllFinset]
  exact apsComplexFinset_eq_apsFinset hm hp (by omega)

end ComplementAndEvenEquality

section Witnesses

/-- Even-length non-vacuity witness for `\label{cor:APS-even}`:
$\APS(2, 2, 4) = \APS(2, 4)$ and $\{\xi^0(1)\}$ lies in $\APS(2, 2, 4)$. -/
theorem apsComplexAllFinset_two_two_four_eq_apsAllFinset :
    apsComplexAllFinset 2 2 4 = apsAllFinset 2 4 ∧
      ({WreathElem.mk (0 : Fin 2) (0 : Fin 4)} : Finset (WreathElem 2 4)) ∈
        apsComplexAllFinset 2 2 4 := by
  have heq : apsComplexAllFinset 2 2 4 = apsAllFinset 2 4 :=
    apsComplexAllFinset_two_mul_eq_apsAllFinset (m := 2) (p := 2) (r := 2)
      (by decide) (by decide) (by decide)
  refine ⟨heq, ?_⟩
  rw [heq]
  refine apsFinset_subset_apsAllFinset 2 4 1
    (mem_apsFinset_of_subset_expOf_le (by decide) (i := (0 : Fin 2)) (by decide) (fun z hz ↦ ?_)
      (by rw [Finset.card_singleton]) (by rw [Finset.card_singleton]))
  rw [Finset.mem_singleton] at hz; subst hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact WreathElem.expOf_mk (by decide : 0 < 2) _ _

/-- Odd-length separation witness: at $n = 3$, $\{\xi^1(1)\} \in \APS(2, 3) \setminus
\APS(2, 2, 3)$, showing that the parity condition in `\label{cor:APS-even}` is sharp. -/
theorem singleton_one_zero_mem_apsAll_sdiff_apsComplex_two_two_three :
    ({WreathElem.mk (1 : Fin 2) (0 : Fin 3)} : Finset (WreathElem 2 3)) ∈
      apsAllFinset 2 3 \ apsComplexAllFinset 2 2 3 := by
  have hm : 0 < 2 := by decide
  let P : Finset (WreathElem 2 3) := {WreathElem.mk 1 0}
  let crd3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let f : Fin 3 → WreathElem 2 3 := fun k ↦ WreathElem.mk 1 (crd3 k)
  have hf : Function.Injective fun k ↦ (f k).coordOf := fun k₁ k₂ h ↦
    crd3.injective (by simpa only [f, WreathElem.coordOf_mk hm] using h)
  let w₀ := EquivariantWreathPerm.ofBaseFn hm f hf
  have hw₀_apply : ∀ k : Fin 3, w₀.1 (WreathElem.baseElem hm k) = f k :=
    fun k ↦ ofBaseFn_apply_baseElem hm f hf k
  have hpeak : ∀ k : Fin 3, EquivariantWreathPerm.IsPeakAt hm w₀ k ↔ k.val = 1 := fun k ↦ by
    rw [EquivariantWreathPerm.isPeakAt_iff]
    fin_cases k <;> simp only [hw₀_apply, f, WreathElem.mk_lt_mk_iff hm] <;> decide
  have hcrd1 : crd3 1 = 0 := by decide
  have hw₀_pin : EquivariantWreathPerm.pin hm w₀ = P := by
    ext z; rw [EquivariantWreathPerm.mem_pin_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      have hk1 : k = 1 := Fin.ext ((hpeak k).mp hk); rw [hk1, hw₀_apply]; simp [f, hcrd1]
    · rintro rfl; exact ⟨1, (hpeak 1).mpr rfl, by rw [hw₀_apply]; simp [f, hcrd1]⟩
  rw [Finset.mem_sdiff]
  refine ⟨mem_apsAllFinset_iff.mpr ⟨hm, w₀, hw₀_pin⟩, ?_⟩
  intro hmem
  rcases mem_apsComplexAllFinset_iff.mp hmem with ⟨hm', w, hdvd, hw⟩
  have hmem_p : WreathElem.mk (1 : Fin 2) (0 : Fin 3) ∈ EquivariantWreathPerm.pin hm' w := by
    rw [hw, Finset.mem_singleton]
  rcases (EquivariantWreathPerm.mem_pin_iff hm' w _).mp hmem_p with ⟨k, hk, hwk⟩
  rcases (EquivariantWreathPerm.isPeakAt_iff hm' w k).mp hk with ⟨hk0, hk1, hl, hr⟩
  obtain rfl : k = 1 := Fin.ext (by omega)
  rw [hwk] at hl hr
  have hlt1 : ∀ z : WreathElem 2 3, z < WreathElem.mk 1 0 → z.expOf.val = 1 := fun z hz ↦ by
    rw [← WreathElem.mk_expOf_coordOf hm' z, WreathElem.mk_lt_mk_iff hm'] at hz
    rcases hz with h | ⟨h, _⟩ <;> omega
  have he0 : (w.1 (WreathElem.baseElem hm' 0)).expOf.val = 1 := hlt1 _ hl
  have he2 : (w.1 (WreathElem.baseElem hm' 2)).expOf.val = 1 := hlt1 _ hr
  have he1 : (w.1 (WreathElem.baseElem hm' 1)).expOf.val = 1 := by
    rw [hwk, WreathElem.expOf_mk hm']; rfl
  have hsum : epsilonSum hm' w = 3 := by rw [epsilonSum_def, Fin.sum_univ_three]; omega
  rw [hsum] at hdvd; revert hdvd; decide

end Witnesses

section OddComplementCriterion

/-- Odd-length complement criterion (`\label{lem:APScomplement}`, `Arxiv.tex` lines 989–996):
for `0 < m`, `0 < p`, and `p < m`, if $P \in \APS(m, 2r + 1)$ contains at least one element with
root exponent strictly less than `m - p`, then $P \in \APS(m, p, 2r + 1)$. -/
theorem mem_apsComplexAllFinset_odd_of_exists_expOf_lt {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hpm : p < m) (r : ℕ) {P : Finset (WreathElem m (2 * r + 1))}
    (hP : P ∈ apsAllFinset m (2 * r + 1)) (hexp : ∃ z ∈ P, z.expOf.val < m - p) :
    P ∈ apsComplexAllFinset m p (2 * r + 1) := by
  let n := 2 * r + 1
  rcases hexp with ⟨z₀, hz₀P, hz₀_lt⟩
  have hP_pos : 0 < P.card := Finset.card_pos.mpr ⟨z₀, hz₀P⟩
  have hP_le_r : P.card ≤ r := by
    simpa [n] using card_le_of_mem_apsAllFinset hP
  have hr_pos : 1 ≤ r := by omega
  let ω := canonicalWitness hm P hP
  let rem := epsilonSum hm ω % p
  by_cases hrem0 : rem = 0
  · exact mem_apsComplexAllFinset_iff.mpr
      ⟨hm, ω, Nat.dvd_of_mod_eq_zero hrem0, pin_canonicalWitness hm P hP⟩
  have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem0
  have hrem_lt_p : rem < p := Nat.mod_lt _ hp
  let v : Fin n → WreathElem m n := fun k ↦ ω.1 (WreathElem.baseElem hm k)
  have hvinj := EquivariantWreathPerm.injective_coordOf_apply_baseElem hm ω
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi0_np : ¬ (i0.rev.val < 2 * P.card ∧ i0.rev.val % 2 = 1) := by
    have hi0_rev : i0.rev.val = 2 * r := by simp [i0, n]
    omega
  have he0 := canonicalWitness_nonpeak_expOf hm P hP hi0_np
  let v' : Fin n → WreathElem m n := fun k ↦
    if k = i0 then WreathElem.mk ⟨(m - 1) - rem, by omega⟩ (v i0).coordOf else v k
  have hvinj' : Function.Injective fun k ↦ (v' k).coordOf := fun k₁ k₂ h ↦ by
    have hcoord : ∀ k, (v' k).coordOf = (v k).coordOf := fun k ↦ by
      dsimp only [v']; split_ifs with hk
      · subst hk; exact WreathElem.coordOf_mk hm _ _
      · rfl
    exact hvinj ((hcoord k₁).symm.trans (h.trans (hcoord k₂)))
  let w' := EquivariantWreathPerm.ofBaseFn hm v' hvinj'
  have hw'_apply : ∀ k : Fin n, w'.1 (WreathElem.baseElem hm k) = v' k :=
    fun k ↦ ofBaseFn_apply_baseElem hm v' hvinj' k
  have hpeak_iff : ∀ k : Fin n,
      EquivariantWreathPerm.IsPeakAt hm w' k ↔ EquivariantWreathPerm.IsPeakAt hm ω k := by
    intro k
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ 2 ≤ k.val) with hk0 | hk1 | hk2
    · obtain rfl : k = i0 := Fin.ext hk0
      rw [EquivariantWreathPerm.isPeakAt_iff, EquivariantWreathPerm.isPeakAt_iff]
      simp [show ¬ 0 < i0.val by simp [i0]]
    · obtain rfl : k = i1 := Fin.ext hk1
      have hi1_rev : i1.rev.val = 2 * r - 1 := by simp [i1, n, Fin.val_rev]
      have hne10 : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
      have hpred : (⟨i1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i1.isLt⟩ : Fin n) = i0 :=
        Fin.ext rfl
      by_cases hcard_lt : P.card < r
      · have hi1_np : ¬ (i1.rev.val < 2 * P.card ∧ i1.rev.val % 2 = 1) := by omega
        have hnp_ω : ¬ EquivariantWreathPerm.IsPeakAt hm ω i1 := by
          rw [isPeakAt_canonicalWitness_iff hm P hP]; exact hi1_np
        have he1 := canonicalWitness_nonpeak_expOf hm P hP hi1_np
        refine ⟨fun hpk ↦ False.elim ?_, fun hpk ↦ False.elim (hnp_ω hpk)⟩
        rcases (EquivariantWreathPerm.isPeakAt_iff hm w' i1).mp hpk with ⟨_, _, hl, -⟩
        rw [hpred, hw'_apply, hw'_apply] at hl
        simp only [v', ↓reduceIte, hne10] at hl
        conv_rhs at hl => rw [← WreathElem.mk_expOf_coordOf hm (v i1)]
        rw [he1, WreathElem.mk_lt_mk_iff hm] at hl
        rcases hl with hlt | ⟨heq, _⟩
        · have : m - 1 < (m - 1) - rem := hlt; omega
        · have : (m - 1) - rem = m - 1 := congrArg Fin.val heq; omega
      · have hcard_eq : P.card = r := by omega
        have hi1_pk : i1.rev.val < 2 * P.card ∧ i1.rev.val % 2 = 1 := by omega
        have hpk_ω : EquivariantWreathPerm.IsPeakAt hm ω i1 :=
          (isPeakAt_canonicalWitness_iff hm P hP i1).mpr hi1_pk
        refine ⟨fun _ ↦ hpk_ω, fun _ ↦ ?_⟩
        rcases (EquivariantWreathPerm.isPeakAt_iff hm ω i1).mp hpk_ω with ⟨h0, hlt1, _, hr_ω⟩
        refine (EquivariantWreathPerm.isPeakAt_iff hm w' i1).mpr ⟨h0, hlt1, ?_, ?_⟩
        · rw [hpred, hw'_apply, hw'_apply]
          simp only [v', ↓reduceIte, hne10]
          have hvi1 : v i1 = P.orderEmbOfFin rfl ⟨i1.rev.val / 2, by omega⟩ :=
            canonicalWitness_apply_baseElem_peak hm P hP hi1_pk.1 hi1_pk.2
          rcases (Finset.range_orderEmbOfFin P rfl).symm.subset hz₀P with ⟨j₀, rfl⟩
          have hj₀_le : j₀ ≤ ⟨i1.rev.val / 2, by omega⟩ :=
            Fin.mk_le_mk.mpr (by have := j₀.isLt; omega)
          have hle_max : P.orderEmbOfFin rfl j₀ ≤ v i1 := by
            rw [hvi1]; exact (P.orderEmbOfFin rfl).monotone hj₀_le
          have hexp_le : (v i1).expOf.val ≤ (P.orderEmbOfFin rfl j₀).expOf.val := by
            rcases (WreathElem.le_iff _ _).mp hle_max with hlt_e | ⟨heq_e, _⟩
            · exact hlt_e.le
            · exact (congrArg Fin.val heq_e).symm.le
          conv_rhs => rw [← WreathElem.mk_expOf_coordOf hm (v i1)]
          rw [WreathElem.mk_lt_mk_iff hm]
          exact Or.inl (Fin.lt_def.mpr (by dsimp only; omega))
        · have hne20 : (⟨i1.val + 1, hlt1⟩ : Fin n) ≠ i0 := fun h ↦ by
            have := congrArg Fin.val h; simp [i0, i1] at this
          rw [hw'_apply, hw'_apply]
          simp only [v', hne20, hne10, ↓reduceIte]
          exact hr_ω
    · rw [EquivariantWreathPerm.isPeakAt_iff, EquivariantWreathPerm.isPeakAt_iff]
      refine and_congr_right fun _ ↦ exists_congr fun hlt ↦ ?_
      have hne0 : k ≠ i0 := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i0] at this; omega
      have hne_l : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin n) ≠ i0 :=
        fun h ↦ by have := congrArg Fin.val h; dsimp only [i0] at this; omega
      have hne_r : (⟨k.val + 1, hlt⟩ : Fin n) ≠ i0 := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i0] at this; omega
      rw [hw'_apply, hw'_apply, hw'_apply]
      simp only [v', hne0, hne_l, hne_r, ↓reduceIte]; rfl
  have hw'_pin : EquivariantWreathPerm.pin hm w' = P := by
    rw [← pin_canonicalWitness hm P hP]
    ext z; rw [EquivariantWreathPerm.mem_pin_iff, EquivariantWreathPerm.mem_pin_iff]
    refine exists_congr fun k ↦ ?_
    rw [hpeak_iff k]
    refine and_congr_right fun hpk ↦ ?_
    have hk_ne0 : k ≠ i0 := fun h ↦ by
      rw [h] at hpk; have := ((EquivariantWreathPerm.isPeakAt_iff hm ω i0).mp hpk).1
      simp [i0] at this
    rw [hw'_apply]; simp only [v', hk_ne0, ↓reduceIte]; rfl
  have hw'_eps : epsilonSum hm w' = epsilonSum hm ω - rem := by
    rw [epsilonSum_ofBaseFn, epsilonSum_def]
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (v' k).expOf.val) (Finset.mem_univ i0),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ (v k).expOf.val) (Finset.mem_univ i0)]
    have hsum_eq : ∑ k ∈ Finset.univ.erase i0, (v' k).expOf.val =
        ∑ k ∈ Finset.univ.erase i0, (v k).expOf.val :=
      Finset.sum_congr rfl fun k hk ↦ by simp only [v', Finset.ne_of_mem_erase hk, ↓reduceIte]
    have he0' : (v' i0).expOf.val = (m - 1) - rem := by
      simp only [v', ↓reduceIte, WreathElem.expOf_mk hm]
    have he0v : (v i0).expOf.val = m - 1 := congrArg Fin.val he0
    rw [hsum_eq, he0', he0v]; omega
  have hdvd : p ∣ epsilonSum hm w' := by
    rw [hw'_eps]; refine ⟨epsilonSum hm ω / p, ?_⟩
    have hdiv := Nat.div_add_mod (epsilonSum hm ω) p; dsimp only [rem] at *; omega
  exact mem_apsComplexAllFinset_iff.mpr ⟨hm, w', hdvd, hw'_pin⟩

/-- Contrapositive form of `\label{lem:APScomplement}`: for `0 < m`, `0 < p`, and `p ≤ m`, every
element of any $P \in \APS(m, 2r + 1) \setminus \APS(m, p, 2r + 1)$ has root exponent at least
`m - p`. -/
theorem expOf_ge_sub_of_mem_sdiff_odd {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (hle : p ≤ m) (r : ℕ)
    {P : Finset (WreathElem m (2 * r + 1))}
    (hP : P ∈ apsAllFinset m (2 * r + 1) \ apsComplexAllFinset m p (2 * r + 1)) :
    ∀ z ∈ P, m - p ≤ z.expOf.val := by
  intro z hz
  rcases eq_or_lt_of_le hle with rfl | hpm
  · omega
  · by_contra hlt
    rcases Finset.mem_sdiff.mp hP with ⟨hP_all, hP_not⟩
    exact hP_not (mem_apsComplexAllFinset_odd_of_exists_expOf_lt hm hp hpm r hP_all
      ⟨z, hz, Nat.lt_of_not_ge hlt⟩)

end OddComplementCriterion

end Papers.arxiv_2510_03580
