module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Binary and Non-Binary
   Self-Dual Sequences and Maximum Period Single-Track Gray Codes", arXiv:2512.09655 (v3),
   https://arxiv.org/abs/2512.09655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09655.TernaryRecurrence
public import Papers.arxiv_2512_09655.SingleTrackGrayCodes

/-!
# Seed Self-Dual Sequences, Example 3, and Component Merging for Non-Binary STGCs

This module formalizes the $m^{m-2}$ seed self-dual sequences and $m^{m-1}$ difference sequences
of length $m$, the bijection between seed prefixes and `MCcrSequence m m`, the difference-sequence
correspondence and common-subsequence Hamming distance theorem, the $m = n = 4$ period-$256$
single-track Gray code construction (Example 3), and the recursive component-splicing Hamming
distance lemmas over $\mathbb{Z}_3$ from Section V of Tuvi Etzion, *"Binary and Non-Binary
Self-Dual Sequences and Maximum Period Single-Track Gray Codes"* (`arXiv:2512.09655v3`,
`ISIT_SD_Arxiv.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_09655.SeedSdsZeroSum`, `Papers.arxiv_2512_09655.card_seedSdsZeroSum`,
  `Papers.arxiv_2512_09655.seedSdsWindowEquiv`,
  `Papers.arxiv_2512_09655.seedSdsZeroSum_hasFullPeriod`,
  `Papers.arxiv_2512_09655.seedSdsZeroSum_shiftE_ne`,
  `Papers.arxiv_2512_09655.seedSdsZeroSumEquivMCcrSequence`: enumeration of the $m^{m-2}$ seed
  self-dual sequences of length $m^2$, their full period $m^2$, pairwise shift inequivalence,
  and bijection with `MCcrSequence m m`.
- `Papers.arxiv_2512_09655.DiffSeqSumOne`, `Papers.arxiv_2512_09655.card_diffSeqSumOne`,
  `Papers.arxiv_2512_09655.hasFullPeriod_of_sum_eq_one`,
  `Papers.arxiv_2512_09655.prefixToDiffSeq`, `Papers.arxiv_2512_09655.diffSeqToPrefix`,
  `Papers.arxiv_2512_09655.prefixToDiffSeqEquiv`,
  `Papers.arxiv_2512_09655.diffD_mCcrExtend_diffSeqToPrefix`,
  `Papers.arxiv_2512_09655.diffSeq_necklace_eq_iff_sds_necklace_eq`,
  `Papers.arxiv_2512_09655.card_diffSeqSumOne_necklaces`,
  `Papers.arxiv_2512_09655.exists_shift_hammingDist_eq_m_of_common_subseq`: bijection between
  zero-starting prefixes and length-$m$ difference sequences summing to $1 \pmod m$, cyclic
  equivalence iff associated SDSs coincide, enumeration of the $m^{m-2}$ cyclic difference
  sequences, and Hamming distance $m$ from a common cyclic subsequence of length $m - 2$.
- `Papers.arxiv_2512_09655.example3DiffCols`, `Papers.arxiv_2512_09655.example3SdsCols`,
  `Papers.arxiv_2512_09655.isSingleTrackGrayCode_example3`,
  `Papers.arxiv_2512_09655.isFullPeriodStgc_example3`: the $4 \times 16$ difference array and
  $16 \times 16$ self-dual sequence array for $m = n = 4$ yielding a full-period STGC of length
  $4$ and period $256 = 4^4$ over $\mathbb{Z}_4$.
- `Papers.arxiv_2512_09655.hammingDist_z3SdsLift_same_YZ_eq_three`,
  `Papers.arxiv_2512_09655.hammingDist_z3SdsLift_same_Z_eq_three`,
  `Papers.arxiv_2512_09655.hammingDist_z3SdsLift_diff_Z_eq_three`: Hamming distance $3$ across
  fixed-$(Y, Z)$, same-$Z$, and different-$Z$ component splices over $\mathbb{Z}_3$.

## Source correspondence

- Section V of `ISIT_SD_Arxiv.tex` (seed SDSs): `SeedSdsZeroSum`, `card_seedSdsZeroSum`,
  `seedSdsWindowEquiv`, `seedSdsZeroSum_hasFullPeriod`, `seedSdsZeroSum_shiftE_ne`,
  `seedSdsZeroSumEquivMCcrSequence`.
- Section V of `ISIT_SD_Arxiv.tex` (difference sequences): `DiffSeqSumOne`, `card_diffSeqSumOne`,
  `hasFullPeriod_of_sum_eq_one`, `prefixToDiffSeq`, `diffSeqToPrefix`, `prefixToDiffSeqEquiv`,
  `diffD_mCcrExtend_diffSeqToPrefix`, `diffSeq_necklace_eq_iff_sds_necklace_eq`,
  `card_diffSeqSumOne_necklaces`, `exists_shift_hammingDist_eq_m_of_common_subseq`.
- Example 3 (Section V of `ISIT_SD_Arxiv.tex`): `example3DiffCols`,
  `example3DiffCols_common_subseq`, `example3SdsCols`, `isSingleTrackGrayCode_example3`,
  `isFullPeriodStgc_example3`.
- Section V of `ISIT_SD_Arxiv.tex` (component merging over $\mathbb{Z}_3$):
  `hammingDist_z3SdsLift_same_YZ_eq_three`, `hammingDist_z3SdsLift_same_Z_eq_three`,
  `hammingDist_z3SdsLift_diff_Z_eq_three`.
-/

public section

namespace Papers.arxiv_2512_09655

open Finset
open scoped Necklace

/-! ### 1. Section V: Seed SDSs, difference sequences, Example 3, and $\mathbb{Z}_3$ splicing -/

section SeedSdsAndExample3

/-- Length-`m` seed prefixes `w : Fin m → ZMod m` starting with `0` and summing to `0`
modulo `m`. -/
@[expose] def SeedSdsZeroSum (m : ℕ) [NeZero m] : Type :=
  {w : Fin m → ZMod m // w ⟨0, NeZero.pos m⟩ = 0 ∧ ∑ i : Fin m, w i = 0}

noncomputable instance instFintypeSeedSdsZeroSum (m : ℕ) [NeZero m] :
    Fintype (SeedSdsZeroSum m) := by
  classical
  dsimp [SeedSdsZeroSum]
  infer_instance

/-- For `2 ≤ m`, there are $m^{m-2}$ zero-starting zero-sum seed prefixes of length `m` over
$\mathbb{Z}_m$. -/
theorem card_seedSdsZeroSum {m : ℕ} (hm : 2 ≤ m) :
    have : NeZero m := ⟨by omega⟩
    Fintype.card (SeedSdsZeroSum m) = m ^ (m - 2) := by
  have : NeZero m := ⟨by omega⟩
  have hequiv : SeedSdsZeroSum m ≃ (Fin (m - 2) → ZMod m) :=
    { toFun := fun w j ↦ w.1 ⟨j.1 + 1, by omega⟩
      invFun := fun f ↦
        ⟨fun i ↦
          if h0 : i.1 = 0 then 0
          else if hlt : i.1 < m - 1 then f ⟨i.1 - 1, by omega⟩
          else -(∑ j : Fin (m - 2), f j), by
          refine ⟨by simp, ?_⟩
          have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
          have hlast_mem : (⟨m - 1, by omega⟩ : Fin m) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
            Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase Finset.univ _ h0_mem,
            ← Finset.add_sum_erase (Finset.univ.erase _) _ hlast_mem]
          simp only [↓reduceDIte, show ¬ m - 1 = 0 by omega, show ¬ m - 1 < m - 1 by omega,
            zero_add]
          have hmid :
              (∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin m)).erase ⟨m - 1, by omega⟩,
                if h0 : i.1 = 0 then (0 : ZMod m)
                else if hlt : i.1 < m - 1 then f ⟨i.1 - 1, by omega⟩
                else -(∑ j : Fin (m - 2), f j)) =
              ∑ j : Fin (m - 2), f j := by
            refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - 1, by
                rw [Finset.mem_erase, Finset.mem_erase] at hi
                have h1 : i.1 ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
                have h2 : i.1 ≠ m - 1 := fun h ↦ hi.1 (Fin.ext h)
                omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ hi₁ i₂ hi₂ heq
              rw [Finset.mem_erase, Finset.mem_erase] at hi₁ hi₂
              have h1 : i₁.1 ≠ 0 := fun h ↦ hi₁.2.1 (Fin.ext h)
              have h2 : i₂.1 ≠ 0 := fun h ↦ hi₂.2.1 (Fin.ext h)
              have hval := congrArg Fin.val heq; dsimp at hval; ext; omega
            · intro j _
              refine ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
                Finset.mem_univ _⟩⟩, ?_⟩
              · intro h; have := congrArg Fin.val h; dsimp at this; omega
              · intro h; have := congrArg Fin.val h; dsimp at this; omega
              · ext; dsimp
            · intro i hi
              rw [Finset.mem_erase, Finset.mem_erase] at hi
              have h1 : i.1 ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
              have h2 : i.1 ≠ m - 1 := fun h ↦ hi.1 (Fin.ext h)
              have hlt : i.1 < m - 1 := by omega
              simp only [h1, hlt, ↓reduceDIte]
          rw [hmid, neg_add_cancel]⟩
      left_inv := fun ⟨w, hw0, hwsum⟩ ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceDIte]
          rw [(Fin.ext h0 : i = ⟨0, by omega⟩), hw0]
        · simp only [h0, ↓reduceDIte]
          by_cases hlt : i.1 < m - 1
          · simp only [hlt, ↓reduceDIte]
            congr 1; ext; dsimp; omega
          · simp only [hlt, ↓reduceDIte]
            have hi_last : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.2; omega)
            rw [hi_last]
            have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
            have hlast_mem : (⟨m - 1, by omega⟩ : Fin m) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
              Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase Finset.univ _ h0_mem,
              ← Finset.add_sum_erase (Finset.univ.erase _) _ hlast_mem, hw0, zero_add] at hwsum
            have hmid :
                (∑ j : Fin (m - 2), w ⟨j.1 + 1, by omega⟩) =
                  ∑ x ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin m)).erase ⟨m - 1, by omega⟩,
                    w x := by
              refine Finset.sum_bij (fun j _ ↦ ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
              · intro j _
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
                · intro h; have := congrArg Fin.val h; dsimp at this; omega
                · intro h; have := congrArg Fin.val h; dsimp at this; omega
              · intro j₁ _ j₂ _ heq
                have hval := congrArg Fin.val heq; dsimp at hval; ext; omega
              · intro x hx
                rw [Finset.mem_erase, Finset.mem_erase] at hx
                have h1 : x.1 ≠ 0 := fun h ↦ hx.2.1 (Fin.ext h)
                have h2 : x.1 ≠ m - 1 := fun h ↦ hx.1 (Fin.ext h)
                refine ⟨⟨x.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
                ext; dsimp; omega
              · intro _ _; rfl
            rw [hmid]
            exact (eq_neg_of_add_eq_zero_left hwsum).symm
      right_inv := fun f ↦ funext fun j ↦ by
        dsimp only
        have h1 : j.1 + 1 ≠ 0 := by omega
        have h2 : j.1 + 1 < m - 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        congr 1 }
  dsimp only
  rw [Fintype.card_congr hequiv, Fintype.card_fun, ZMod.card m, Fintype.card_fin]

/-- Bijection `(SeedSdsZeroSum m × Fin (m * m)) ≃ (Fin m → ZMod m)` sending `(w, j)` to the
length-`m` cyclic window $\mathbf{F}^j (\mathrm{mCcrExtend}\ w)$: every word of length `m` over
$\mathbb{Z}_m$ occurs as a contiguous window in a unique one of the $m^{m-2}$ seed SDSs of length
$m^2$. -/
def seedSdsWindowEquiv {m : ℕ} (hm : 2 ≤ m) :
    have : NeZero m := ⟨by omega⟩
    (SeedSdsZeroSum m × Fin (m * m)) ≃ (Fin m → ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  have hmm : 0 < m * m := Nat.mul_pos (by omega) (by omega)
  have : NeZero (m * m) := ⟨hmm.ne'⟩
  have hsum_win : ∀ (w : Fin m → ZMod m) (hwsum : ∑ i, w i = 0) (j : Fin (m * m)),
      ∑ u : Fin m, windowF m j.1 (mCcrExtend w) u = ((j.1 % m : ℕ) : ZMod m) := by
    intro w hwsum j
    have hcoord : ∀ u : Fin m,
        windowF m j.1 (mCcrExtend w) u =
          w ⟨(u.1 + j.1 % m) % m, Nat.mod_lt _ (by omega)⟩ +
            ((j.1 / m : ℕ) : ZMod m) +
            if u.1 + j.1 % m < m then 0 else 1 := by
      intro u
      rw [windowF_apply_val, mCcrExtend_apply]
      have hmod_m : ((u.1 + j.1) % (m * m)) % m = (u.1 + j.1 % m) % m := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m m), Nat.add_mod_mod]
      have hfin : (⟨((u.1 + j.1) % (m * m)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(u.1 + j.1 % m) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod_m
      rw [hfin, add_assoc]
      congr 1
      have hj_eq : j.1 = (j.1 / m) * m + j.1 % m := by
        rw [Nat.mul_comm (j.1 / m) m]; exact (Nat.div_add_mod j.1 m).symm
      by_cases hlt : u.1 + j.1 % m < m
      · simp only [hlt, ↓reduceIte, add_zero]
        have hlt_mm : u.1 + j.1 < m * m := by
          calc
            u.1 + j.1 = u.1 + ((j.1 / m) * m + j.1 % m) := by conv_lhs => rw [hj_eq]
            _ = (j.1 / m) * m + (u.1 + j.1 % m) := by ring
            _ < (j.1 / m) * m + m := Nat.add_lt_add_left hlt _
            _ = (j.1 / m + 1) * m := by ring
            _ ≤ m * m := Nat.mul_le_mul_right m
              (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr j.2))
        rw [Nat.mod_eq_of_lt hlt_mm]
        have hdiv_eq : (u.1 + j.1) / m = j.1 / m := by
          have hsum_u : u.1 + j.1 = (u.1 + j.1 % m) + (j.1 / m) * m := by
            calc
              u.1 + j.1 = u.1 + ((j.1 / m) * m + j.1 % m) := by conv_lhs => rw [hj_eq]
              _ = (u.1 + j.1 % m) + (j.1 / m) * m := by ring
          rw [hsum_u, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv_eq]
      · simp only [hlt, ↓reduceIte]
        by_cases hwrap_mm : u.1 + j.1 < m * m
        · rw [Nat.mod_eq_of_lt hwrap_mm]
          have hdiv_eq : (u.1 + j.1) / m = j.1 / m + 1 := by
            have hjmod : j.1 % m < m := Nat.mod_lt j.1 (by omega)
            have hsub : u.1 + j.1 % m - m < m := by have := u.2; omega
            have hsum_u : u.1 + j.1 = (u.1 + j.1 % m - m) + (j.1 / m + 1) * m := by
              calc
                u.1 + j.1 = u.1 + ((j.1 / m) * m + j.1 % m) := by conv_lhs => rw [hj_eq]
                _ = (j.1 / m) * m + (u.1 + j.1 % m) := by ring
                _ = (j.1 / m) * m + ((u.1 + j.1 % m - m) + m) := by
                  rw [Nat.sub_add_cancel (Nat.not_lt.mp hlt)]
                _ = (u.1 + j.1 % m - m) + (j.1 / m + 1) * m := by ring
            rw [hsum_u, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hsub, zero_add]
          rw [hdiv_eq, Nat.cast_add, Nat.cast_one]
        · have hsub_mm : u.1 + j.1 - m * m < m := by
            have := u.2; have := j.2; omega
          have hmod_mm : (u.1 + j.1) % (m * m) = u.1 + j.1 - m * m := by
            conv_lhs => rw [show u.1 + j.1 = (u.1 + j.1 - m * m) + m * m by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by nlinarith [hsub_mm])]
          rw [hmod_mm]
          have hq_eq : j.1 / m = m - 1 := by
            have h1 : j.1 / m < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr j.2
            have h2 : m * m ≤ u.1 + ((j.1 / m) * m + j.1 % m) := hj_eq ▸ Nat.not_lt.mp hwrap_mm
            have hj_mod_lt : j.1 % m < m := Nat.mod_lt j.1 (by omega)
            by_contra hlt_sub
            have hq_le : j.1 / m + 2 ≤ m := by omega
            have hmul_le : (j.1 / m + 2) * m ≤ m * m := Nat.mul_le_mul_right m hq_le
            nlinarith [u.2, hj_mod_lt, Nat.zero_le (j.1 / m), hmul_le]
          rw [Nat.div_eq_of_lt hsub_mm, hq_eq, Nat.cast_zero]
          have hm1 : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
            have hsum : (m - 1) + 1 = m := by omega
            have hs := congrArg (Nat.cast (R := ZMod m)) hsum
            push_cast at hs
            rwa [ZMod.natCast_self] at hs
          rw [hm1]
    simp_rw [hcoord]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm (m : ZMod m), ZMod.natCast_self, mul_zero,
      add_zero]
    have hperm :
        (∑ u : Fin m, w ⟨(u.1 + j.1 % m) % m, Nat.mod_lt _ (by omega)⟩) =
          ∑ i : Fin m, w i := by
      refine Finset.sum_bij (fun u _ ↦ ⟨(u.1 + j.1 % m) % m, Nat.mod_lt _ (by omega)⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ _ u₂ _ heq
        have hval := congrArg Fin.val heq; dsimp at hval
        have hmodEq : u₁.1 + j.1 % m ≡ u₂.1 + j.1 % m [MOD m] := hval
        have hu_eq : u₁.1 ≡ u₂.1 [MOD m] := Nat.ModEq.add_right_cancel' (j.1 % m) hmodEq
        ext; simpa [Nat.ModEq, Nat.mod_eq_of_lt u₁.2, Nat.mod_eq_of_lt u₂.2] using hu_eq
      · intro k _
        refine ⟨⟨(k.1 + (m - j.1 % m)) % m, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp
        have hkm : k.1 + (m - j.1 % m) + j.1 % m = k.1 + m := by
          have hjmod : j.1 % m < m := Nat.mod_lt j.1 (by omega)
          omega
        rw [Nat.mod_add_mod, hkm, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
      · intro _ _; rfl
    have hcard_wrap :
        (∑ u : Fin m, (if u.1 + j.1 % m < m then (0 : ZMod m) else 1)) =
          ((j.1 % m : ℕ) : ZMod m) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      congr 1
      suffices hbij :
          #(Finset.univ.filter fun u : Fin m ↦ ¬ u.1 + j.1 % m < m) = #(Finset.range (j.1 % m)) by
        rwa [Finset.card_range] at hbij
      refine Finset.card_bij (fun u _ ↦ u.1 + j.1 % m - m) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_range]
        omega
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_filter] at hu₁ hu₂
        ext; omega
      · intro a ha
        rw [Finset.mem_range] at ha
        have hjmod : j.1 % m < m := Nat.mod_lt j.1 (by omega)
        refine ⟨⟨a + m - j.1 % m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; omega⟩, ?_⟩
        dsimp only; omega
    rw [hperm, hwsum, zero_add, hcard_wrap]
  refine
    { toFun := fun p ↦ windowF m p.2.1 (mCcrExtend p.1.1)
      invFun := fun x ↦
        let r : ℕ := (∑ u : Fin m, x u).val
        let i₀ : Fin m := ⟨(m - r) % m, Nat.mod_lt _ (by omega)⟩
        let q : ℕ := if r = 0 then (x ⟨0, by omega⟩).val else (x i₀ - 1).val
        have hr : r < m := ZMod.val_lt _
        have hq : q < m := by
          dsimp only [q]
          split_ifs <;> exact ZMod.val_lt _
        let j : Fin (m * m) := ⟨q * m + r, by
          calc
            q * m + r < q * m + m := Nat.add_lt_add_left hr _
            _ = (q + 1) * m := by ring
            _ ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hq)⟩
        let w : Fin m → ZMod m := fun v ↦
          x ⟨(v.1 + (m - r)) % m, Nat.mod_lt _ (by omega)⟩ - (q : ZMod m) -
            if v.1 < r then 1 else 0
        (⟨w, by
          refine ⟨?_, ?_⟩
          · dsimp only [w, i₀, q]
            rcases Nat.eq_zero_or_pos r with hr0 | hrpos
            · simp [hr0]
            · simp only [hrpos.ne', hrpos, ↓reduceIte]
              have h0m : (0 + (m - r)) % m = (m - r) % m := by simp
              have hfin0 : (⟨(0 + (m - r)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                  ⟨(m - r) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h0m
              rw [hfin0, ZMod.natCast_zmod_val]
              ring
          · dsimp only [w]
            simp_rw [sub_sub]
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (m : ZMod m),
              ZMod.natCast_self, mul_zero, zero_add]
            have hperm_x :
                (∑ v : Fin m, x ⟨(v.1 + (m - r)) % m, Nat.mod_lt _ (by omega)⟩) =
                  ∑ u : Fin m, x u := by
              refine Finset.sum_bij (fun v _ ↦ ⟨(v.1 + (m - r)) % m, Nat.mod_lt _ (by omega)⟩)
                ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro v₁ _ v₂ _ heq
                have hval := congrArg Fin.val heq; dsimp at hval
                have hmodEq : v₁.1 + (m - r) ≡ v₂.1 + (m - r) [MOD m] := hval
                have hv_eq : v₁.1 ≡ v₂.1 [MOD m] := Nat.ModEq.add_right_cancel' (m - r) hmodEq
                ext; simpa [Nat.ModEq, Nat.mod_eq_of_lt v₁.2, Nat.mod_eq_of_lt v₂.2] using hv_eq
              · intro u _
                refine ⟨⟨(u.1 + r) % m, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
                ext; dsimp
                rw [Nat.mod_add_mod, show u.1 + r + (m - r) = u.1 + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt u.2]
              · intro _ _; rfl
            have hcard_r :
                (∑ v : Fin m, (if v.1 < r then (1 : ZMod m) else 0)) = (r : ZMod m) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                nsmul_eq_mul, mul_one]
              congr 1
              suffices hbij :
                  #(Finset.univ.filter fun v : Fin m ↦ v.1 < r) = #(Finset.range r) by
                rwa [Finset.card_range] at hbij
              refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
              · intro v hv
                rw [Finset.mem_filter] at hv
                exact Finset.mem_range.mpr hv.2
              · intro v₁ _ v₂ _ heq; exact Fin.ext heq
              · intro a ha
                rw [Finset.mem_range] at ha
                exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
            rw [hperm_x, hcard_r]
            have hr_cast : ((r : ℕ) : ZMod m) = ∑ u : Fin m, x u := ZMod.natCast_zmod_val _
            rw [hr_cast, sub_self]⟩, j)
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨w₀, hw₀0, hw₀sum⟩, j₀⟩
    dsimp only
    set x := windowF m j₀.1 (mCcrExtend w₀)
    have hsum_x : ∑ u : Fin m, x u = ((j₀.1 % m : ℕ) : ZMod m) := hsum_win w₀ hw₀sum j₀
    have hr_eq : (∑ u : Fin m, x u).val = j₀.1 % m := by
      rw [hsum_x, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
    set r := (∑ u : Fin m, x u).val
    have hr : r < m := ZMod.val_lt _
    have hq₀ : j₀.1 / m < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr j₀.2
    have hq_eq :
        (if r = 0 then (x ⟨0, by omega⟩).val else
          (x ⟨(m - r) % m, Nat.mod_lt _ (by omega)⟩ - 1).val) = j₀.1 / m := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · simp only [hr0, ↓reduceIte]
        have hj₀_mod : j₀.1 % m = 0 := hr_eq.symm.trans hr0
        have hj₀_eq : j₀.1 = (j₀.1 / m) * m := by
          have := Nat.div_add_mod j₀.1 m
          rw [mul_comm, hj₀_mod, add_zero] at this
          exact this.symm
        have hx0 : x ⟨0, by omega⟩ = ((j₀.1 / m : ℕ) : ZMod m) := by
          dsimp only [x]
          rw [windowF_apply_val, mCcrExtend_apply]
          simp only [zero_add, Nat.mod_eq_of_lt j₀.2, hj₀_mod]
          rw [hw₀0, zero_add]
        rw [hx0, ZMod.val_natCast, Nat.mod_eq_of_lt hq₀]
      · simp only [hrpos.ne', ↓reduceIte]
        have hm_sub : (m - r) % m = m - r := Nat.mod_eq_of_lt (by omega)
        have hj₀_eq : j₀.1 = (j₀.1 / m) * m + r := by
          have := Nat.div_add_mod j₀.1 m
          rw [mul_comm, ← hr_eq] at this
          exact this.symm
        have hsum_idx : m - r + j₀.1 = (j₀.1 / m + 1) * m := by
          conv_lhs => rw [hj₀_eq]
          calc
            m - r + ((j₀.1 / m) * m + r) = (j₀.1 / m) * m + ((m - r) + r) := by ring
            _ = (j₀.1 / m) * m + m := by rw [Nat.sub_add_cancel (le_of_lt hr)]
            _ = (j₀.1 / m + 1) * m := by ring
        have hxi : x ⟨(m - r) % m, Nat.mod_lt _ (by omega)⟩ =
            ((j₀.1 / m : ℕ) : ZMod m) + 1 := by
          dsimp only [x]
          rw [windowF_apply_val, mCcrExtend_apply]
          have hidx_eq : ((m - r) % m) + j₀.1 = (j₀.1 / m + 1) * m := by rw [hm_sub, hsum_idx]
          by_cases hlt_mm : (j₀.1 / m + 1) * m < m * m
          · have hmod_mm : (((m - r) % m) + j₀.1) % (m * m) = (j₀.1 / m + 1) * m := by
              rw [hidx_eq, Nat.mod_eq_of_lt hlt_mm]
            simp only [hmod_mm, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega : 0 < m),
              Nat.cast_add, Nat.cast_one]
            rw [hw₀0, zero_add]
          · have hq_last : j₀.1 / m = m - 1 := by
              have : m * m ≤ (j₀.1 / m + 1) * m := Nat.not_lt.mp hlt_mm
              by_contra hlt_sub
              have hq_le : j₀.1 / m + 2 ≤ m := by omega
              nlinarith [Nat.zero_le (j₀.1 / m), hq_le]
            have hidx_mm : (((m - r) % m) + j₀.1) % (m * m) = 0 := by
              rw [hidx_eq, hq_last, show m - 1 + 1 = m by omega, Nat.mod_self]
            simp only [hidx_mm, Nat.zero_mod, Nat.zero_div, Nat.cast_zero]
            rw [hw₀0, zero_add, hq_last]
            have hsum : (m - 1) + 1 = m := by omega
            have hs := congrArg (Nat.cast (R := ZMod m)) hsum
            push_cast at hs
            rw [ZMod.natCast_self] at hs
            exact hs.symm
        rw [hxi, add_sub_cancel_right, ZMod.val_natCast, Nat.mod_eq_of_lt hq₀]
    have hj_eq : (⟨(if r = 0 then (x ⟨0, by omega⟩).val else
          (x ⟨(m - r) % m, Nat.mod_lt _ (by omega)⟩ - 1).val) * m + r, by
        calc
          _ < _ + m := Nat.add_lt_add_left hr _
          _ = (_ + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (by rw [hq_eq]; exact hq₀))⟩ :
        Fin (m * m)) = j₀ := by
      ext; dsimp only; rw [hq_eq, hr_eq, mul_comm, Nat.div_add_mod]
    refine Prod.ext (Subtype.ext <| funext fun v ↦ ?_) hj_eq
    dsimp only
    rw [hq_eq]
    dsimp only [x]
    rw [windowF_apply_val, mCcrExtend_apply]
    have hj₀_eq : j₀.1 = (j₀.1 / m) * m + r := by
      have := Nat.div_add_mod j₀.1 m; rw [mul_comm] at this; omega
    have hidx_mod : (((v.1 + (m - r)) % m) + j₀.1) % m = v.1 := by
      have hlin : v.1 + (m - r) + ((j₀.1 / m) * m + r) = v.1 + (j₀.1 / m + 1) * m := by
        calc
          v.1 + (m - r) + ((j₀.1 / m) * m + r) = v.1 + (j₀.1 / m) * m + ((m - r) + r) := by ring
          _ = v.1 + (j₀.1 / m) * m + m := by rw [Nat.sub_add_cancel (le_of_lt hr)]
          _ = v.1 + (j₀.1 / m + 1) * m := by ring
      rw [hj₀_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hlin,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]
    have hmod_m : ((((v.1 + (m - r)) % m) + j₀.1) % (m * m)) % m = v.1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m m), hidx_mod]
    have hfin_v :
        (⟨((((v.1 + (m - r)) % m) + j₀.1) % (m * m)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = v :=
      Fin.ext hmod_m
    rw [hfin_v]
    have hr_val : (∑ u, windowF m j₀.1 (mCcrExtend w₀) u).val = r := rfl
    rw [hr_val]
    by_cases hvr : v.1 < r
    · simp only [hvr, ↓reduceIte]
      have hvr_mod : (v.1 + (m - r)) % m = v.1 + (m - r) := Nat.mod_eq_of_lt (by omega)
      have hsum : ((v.1 + (m - r)) % m) + j₀.1 = (j₀.1 / m + 1) * m + v.1 := by
        conv_lhs => rw [hvr_mod, hj₀_eq]
        calc
          v.1 + (m - r) + ((j₀.1 / m) * m + r) = (j₀.1 / m) * m + ((m - r) + r) + v.1 := by ring
          _ = (j₀.1 / m) * m + m + v.1 := by rw [Nat.sub_add_cancel (le_of_lt hr)]
          _ = (j₀.1 / m + 1) * m + v.1 := by ring
      by_cases hlt_mm : (j₀.1 / m + 1) * m + v.1 < m * m
      · have hmod_mm : (((v.1 + (m - r)) % m) + j₀.1) % (m * m) = (j₀.1 / m + 1) * m + v.1 := by
          rw [hsum, Nat.mod_eq_of_lt hlt_mm]
        rw [hmod_mm, show (j₀.1 / m + 1) * m + v.1 = m * (j₀.1 / m + 1) + v.1 by ring,
          Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt v.2, add_zero,
          Nat.cast_add, Nat.cast_one]
        ring
      · have hq_last : j₀.1 / m = m - 1 := by
          have : m * m ≤ (j₀.1 / m + 1) * m + v.1 := Nat.not_lt.mp hlt_mm
          by_contra hlt_sub
          have hq_le : j₀.1 / m + 2 ≤ m := by omega
          nlinarith [v.2, Nat.zero_le v.1, Nat.zero_le (j₀.1 / m), hq_le]
        have hmod_mm : (((v.1 + (m - r)) % m) + j₀.1) % (m * m) = v.1 := by
          rw [hsum, hq_last, show m - 1 + 1 = m by omega,
            show m * m + v.1 = v.1 + 1 * (m * m) by ring, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by nlinarith [v.2] : v.1 < m * m)]
        rw [hmod_mm, Nat.div_eq_of_lt v.2, Nat.cast_zero, hq_last]
        have hm1 : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
          have hs0 : (m - 1) + 1 = m := by omega
          have hs := congrArg (Nat.cast (R := ZMod m)) hs0
          push_cast at hs
          rwa [ZMod.natCast_self] at hs
        calc
          w₀ v + 0 - ((m - 1 : ℕ) : ZMod m) - 1 = w₀ v - (((m - 1 : ℕ) : ZMod m) + 1) := by ring
          _ = w₀ v := by rw [hm1, sub_zero]
    · simp only [hvr, ↓reduceIte]
      have hvr_mod : (v.1 + (m - r)) % m = v.1 - r := by
        conv_lhs => rw [show v.1 + (m - r) = (v.1 - r) + m by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hsum : ((v.1 + (m - r)) % m) + j₀.1 = (j₀.1 / m) * m + v.1 := by
        have : r ≤ v.1 := Nat.not_lt.mp hvr
        conv_lhs => rw [hvr_mod, hj₀_eq]
        calc
          v.1 - r + ((j₀.1 / m) * m + r) = (j₀.1 / m) * m + (v.1 - r + r) := by ring
          _ = (j₀.1 / m) * m + v.1 := by rw [Nat.sub_add_cancel this]
      have hlt_mm : (j₀.1 / m) * m + v.1 < m * m := by
        calc
          (j₀.1 / m) * m + v.1 < (j₀.1 / m) * m + m := Nat.add_lt_add_left v.2 _
          _ = (j₀.1 / m + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hq₀)
      have hmod_mm : (((v.1 + (m - r)) % m) + j₀.1) % (m * m) = (j₀.1 / m) * m + v.1 := by
        rw [hsum, Nat.mod_eq_of_lt hlt_mm]
      rw [hmod_mm, show (j₀.1 / m) * m + v.1 = m * (j₀.1 / m) + v.1 by ring,
        Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt v.2, add_zero]
      ring
  · intro x
    dsimp only
    set r := (∑ u : Fin m, x u).val
    have hr : r < m := ZMod.val_lt _
    set i₀ : Fin m := ⟨(m - r) % m, Nat.mod_lt _ (by omega)⟩
    set q := if r = 0 then (x ⟨0, by omega⟩).val else (x i₀ - 1).val
    have hq : q < m := by
      dsimp only [q]
      split_ifs <;> exact ZMod.val_lt _
    ext u
    rw [windowF_apply_val, mCcrExtend_apply]
    have hidx_mod : (u.1 + (q * m + r)) % m = (u.1 + r) % m := by
      rw [show u.1 + (q * m + r) = (u.1 + r) + q * m by ring, Nat.add_mul_mod_self_right]
    have hmod_m : ((u.1 + (q * m + r)) % (m * m)) % m = (u.1 + r) % m := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m m), hidx_mod]
    have hfin_u :
        (⟨((u.1 + (q * m + r)) % (m * m)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(u.1 + r) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod_m
    rw [hfin_u]
    dsimp only
    have hback : (((u.1 + r) % m) + (m - r)) % m = u.1 := by
      rw [Nat.mod_add_mod, show u.1 + r + (m - r) = u.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt u.2]
    have hfin_back :
        (⟨(((u.1 + r) % m) + (m - r)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = u :=
      Fin.ext hback
    rw [hfin_back]
    by_cases hur : u.1 + r < m
    · have hur_mod : (u.1 + r) % m = u.1 + r := Nat.mod_eq_of_lt hur
      have hnot : ¬ (u.1 + r) % m < r := by omega
      simp only [hnot, ↓reduceIte]
      have hlt_mm : u.1 + (q * m + r) < m * m := by
        calc
          u.1 + (q * m + r) = q * m + (u.1 + r) := by ring
          _ < q * m + m := Nat.add_lt_add_left hur _
          _ = (q + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hq)
      have hmod_mm : (u.1 + (q * m + r)) % (m * m) = q * m + (u.1 + r) := by
        rw [Nat.mod_eq_of_lt hlt_mm]; ring
      rw [hmod_mm, show q * m + (u.1 + r) = m * q + (u.1 + r) by ring,
        Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hur, add_zero]
      ring
    · have hsub_lt : u.1 + r - m < m := by have := u.2; omega
      have hur_mod : (u.1 + r) % m = u.1 + r - m := by
        conv_lhs => rw [show u.1 + r = (u.1 + r - m) + m by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      have hlt : (u.1 + r) % m < r := by omega
      simp only [hlt, ↓reduceIte]
      have hsum : u.1 + (q * m + r) = (q + 1) * m + (u.1 + r - m) := by
        calc
          u.1 + (q * m + r) = q * m + m + (u.1 + r - m) := by omega
          _ = (q + 1) * m + (u.1 + r - m) := by ring
      by_cases hlt_mm : (q + 1) * m + (u.1 + r - m) < m * m
      · have hmod_mm : (u.1 + (q * m + r)) % (m * m) = (q + 1) * m + (u.1 + r - m) := by
          rw [hsum, Nat.mod_eq_of_lt hlt_mm]
        rw [hmod_mm, show (q + 1) * m + (u.1 + r - m) = m * (q + 1) + (u.1 + r - m) by ring,
          Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hsub_lt, add_zero,
          Nat.cast_add, Nat.cast_one]
        ring
      · have hq_last : q = m - 1 := by
          have hq_lt : q < m := hq
          have : m * m ≤ (q + 1) * m + (u.1 + r - m) := Nat.not_lt.mp hlt_mm
          by_contra hlt_sub
          have hq_le : q + 2 ≤ m := by omega
          nlinarith [u.2, hr, Nat.zero_le (u.1 + r - m), Nat.zero_le q, hq_le]
        have hmod_mm : (u.1 + (q * m + r)) % (m * m) = u.1 + r - m := by
          have hsub_mm : u.1 + r - m < m * m := by nlinarith [hsub_lt]
          rw [hsum, hq_last, show m - 1 + 1 = m by omega,
            show m * m + (u.1 + r - m) = (u.1 + r - m) + 1 * (m * m) by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_mm]
        rw [hmod_mm, Nat.div_eq_of_lt hsub_lt, Nat.cast_zero, hq_last]
        have hm1 : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
          have hs0 : (m - 1) + 1 = m := by omega
          have hs := congrArg (Nat.cast (R := ZMod m)) hs0
          push_cast at hs
          rwa [ZMod.natCast_self] at hs
        calc
          x u - ((m - 1 : ℕ) : ZMod m) - 1 + 0 = x u - (((m - 1 : ℕ) : ZMod m) + 1) := by ring
          _ = x u := by rw [hm1, sub_zero]

/-- Evaluation of `seedSdsWindowEquiv` on `(w, j)`. -/
@[simp]
theorem seedSdsWindowEquiv_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (p : SeedSdsZeroSum m × Fin (m * m)) :
    seedSdsWindowEquiv hm p = windowF m p.2.1 (mCcrExtend p.1.1) := by
  rfl

/-- Every seed SDS `mCcrExtend w.1` (`w : SeedSdsZeroSum m`, `2 ≤ m`) has full minimal period
$m^2$. -/
theorem seedSdsZeroSum_hasFullPeriod {m : ℕ} [NeZero m] (hm : 2 ≤ m) (w : SeedSdsZeroSum m) :
    HasFullPeriod (mCcrExtend w.1) := by
  have hmm : 0 < m * m := by nlinarith
  have : NeZero (m * m) := ⟨hmm.ne'⟩
  rw [hasFullPeriod_iff]
  set c := seqPeriod (mCcrExtend w.1)
  have hwin :
      seedSdsWindowEquiv hm (w, ⟨c % (m * m), Nat.mod_lt _ hmm⟩) =
        seedSdsWindowEquiv hm (w, ⟨0, hmm⟩) := by
    rw [seedSdsWindowEquiv_apply, seedSdsWindowEquiv_apply,
      windowF_eq_windowF_zero_shiftE_iterate, shiftE_iterate_mod,
      shiftE_iterate_seqPeriod (mCcrExtend w.1)]
  have hmod : c % (m * m) = 0 :=
    congrArg (fun p : SeedSdsZeroSum m × Fin (m * m) ↦ p.2.1)
      ((seedSdsWindowEquiv hm).injective hwin)
  exact Nat.dvd_antisymm (seqPeriod_dvd hmm _) (Nat.dvd_of_mod_eq_zero hmod)

/-- Distinct zero-starting zero-sum seed prefixes yield cyclically inequivalent SDSs of length
$m^2$. -/
theorem seedSdsZeroSum_shiftE_ne {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {w₁ w₂ : SeedSdsZeroSum m} (hne : w₁ ≠ w₂) (k : ℕ) :
    (shiftE^[k]) (mCcrExtend w₁.1) ≠ mCcrExtend w₂.1 := by
  have hmm : 0 < m * m := by nlinarith
  have : NeZero (m * m) := ⟨hmm.ne'⟩
  intro heq
  have hwin :
      seedSdsWindowEquiv hm (w₁, ⟨k % (m * m), Nat.mod_lt _ hmm⟩) =
        seedSdsWindowEquiv hm (w₂, ⟨0, hmm⟩) := by
    rw [seedSdsWindowEquiv_apply, seedSdsWindowEquiv_apply,
      windowF_eq_windowF_zero_shiftE_iterate, shiftE_iterate_mod, heq]
  exact hne (congrArg Prod.fst ((seedSdsWindowEquiv hm).injective hwin))

/-- For `2 ≤ m`, there are $m^{m-2}$ `m`-CCR sequences of length $m^2$ over $\mathbb{Z}_m$. -/
theorem mCcrSeqCount_self {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    mCcrSeqCount m m = m ^ (m - 2) := by
  have hmul := mCcrSeqCount_mul_eq_sum_coprime (m := m) (n := m) (by omega)
  have hfilt : m.divisors.filter (fun d ↦ Nat.Coprime d m) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hd, _⟩, hcop⟩ ↦
        Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl d) hd),
      fun h ↦ h ▸ ⟨⟨one_dvd m, by omega⟩, Nat.coprime_one_left m⟩⟩
  rw [hfilt, Finset.sum_singleton, Nat.totient_one, one_mul, Nat.div_one] at hmul
  have hpow : m ^ (m - 2) * (m * m) = m ^ m := by
    rw [← sq, ← pow_add, show m - 2 + 2 = m by omega]
  exact Nat.eq_of_mul_eq_mul_right (by nlinarith) (hmul.trans hpow.symm)

/-- Bijection between zero-starting zero-sum seed prefixes and `m`-CCR sequences of length $m^2$,
sending `w` to the necklace of `mCcrExtend w.1`. -/
noncomputable def seedSdsZeroSumEquivMCcrSequence {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    SeedSdsZeroSum m ≃ MCcrSequence m m :=
  Equiv.ofBijective
    (fun w ↦ ⟨Necklace.mk (mCcrExtend w.1),
      (necklaceIsMCcr_mk _).mpr (isMCcrWord_mCcrExtend w.1)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun w₁ w₂ h ↦ by
        obtain ⟨k, hk⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp (congrArg Subtype.val h)
        by_contra hne
        exact seedSdsZeroSum_shiftE_ne hm hne k hk,
      by rw [card_seedSdsZeroSum hm, ← mCcrSeqCount_def, mCcrSeqCount_self hm]⟩)

/-- Evaluation of `seedSdsZeroSumEquivMCcrSequence` on `w`. -/
@[simp]
theorem seedSdsZeroSumEquivMCcrSequence_apply {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (w : SeedSdsZeroSum m) :
    seedSdsZeroSumEquivMCcrSequence hm w =
      ⟨Necklace.mk (mCcrExtend w.1), (necklaceIsMCcr_mk _).mpr (isMCcrWord_mCcrExtend w.1)⟩ := by
  rfl

/-- Length-`m` difference sequences `d : Fin m → ZMod m` whose entries sum to `1` modulo `m`. -/
@[expose] def DiffSeqSumOne (m : ℕ) : Type :=
  {d : Fin m → ZMod m // ∑ i : Fin m, d i = 1}

noncomputable instance instFintypeDiffSeqSumOne (m : ℕ) [NeZero m] :
    Fintype (DiffSeqSumOne m) := by
  classical
  unfold DiffSeqSumOne
  infer_instance

/-- For `1 ≤ m`, there are $m^{m-1}$ length-`m` difference sequences over $\mathbb{Z}_m$ summing
to `1` modulo `m`. -/
theorem card_diffSeqSumOne {m : ℕ} (hm : 1 ≤ m) :
    have : NeZero m := ⟨by omega⟩
    Fintype.card (DiffSeqSumOne m) = m ^ (m - 1) := by
  have : NeZero m := ⟨by omega⟩
  have hequiv : DiffSeqSumOne m ≃ (Fin (m - 1) → ZMod m) :=
    { toFun := fun d j ↦ d.1 ⟨j.1, by omega⟩
      invFun := fun f ↦
        ⟨fun i ↦
          if hlt : i.1 < m - 1 then f ⟨i.1, hlt⟩
          else 1 - ∑ j : Fin (m - 1), f j, by
          have hlast_mem : (⟨m - 1, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase Finset.univ _ hlast_mem]
          simp only [show ¬ m - 1 < m - 1 by omega, ↓reduceDIte]
          have hmid :
              (∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
                if hlt : i.1 < m - 1 then f ⟨i.1, hlt⟩ else 1 - ∑ j : Fin (m - 1), f j) =
              ∑ j : Fin (m - 1), f j := by
            refine Finset.sum_bij (fun i hi ↦ ⟨i.1, by
                have hne : i ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
                have : i.1 ≠ m - 1 := fun h ↦ hne (Fin.ext h)
                omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ heq; ext; exact Fin.mk.inj heq
            · intro j _
              refine ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            · intro i hi
              have hne : i ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
              have : i.1 ≠ m - 1 := fun h ↦ hne (Fin.ext h)
              have hlt : i.1 < m - 1 := by omega
              simp only [hlt, ↓reduceDIte]
          rw [hmid, sub_add_cancel]⟩
      left_inv := fun ⟨d, hdsum⟩ ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only
        by_cases hlt : i.1 < m - 1
        · simp only [hlt, ↓reduceDIte]
        · simp only [hlt, ↓reduceDIte]
          have hi_last : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.2; omega)
          rw [hi_last]
          have hlast_mem : (⟨m - 1, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase Finset.univ _ hlast_mem] at hdsum
          have hmid :
              (∑ j : Fin (m - 1), d ⟨j.1, by omega⟩) =
                ∑ x ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), d x := by
            refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
            · intro j _
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            · intro j₁ _ j₂ _ heq; ext; exact Fin.mk.inj heq
            · intro x hx
              have hne : x ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hx).1
              have : x.1 ≠ m - 1 := fun h ↦ hne (Fin.ext h)
              exact ⟨⟨x.1, by omega⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hmid]
          exact (eq_sub_of_add_eq hdsum).symm
      right_inv := fun f ↦ funext fun j ↦ by
        dsimp only
        simp only [j.2, ↓reduceDIte] }
  dsimp only
  rw [Fintype.card_congr hequiv, Fintype.card_fun, ZMod.card m, Fintype.card_fin]

/-- Every length-`m` word `d : Fin m → ZMod m` (`2 ≤ m`) whose entries sum to `1` modulo `m` is
aperiodic (`HasFullPeriod d`), hence has `m` distinct cyclic shifts. -/
theorem hasFullPeriod_of_sum_eq_one {m : ℕ} (hm : 2 ≤ m) {d : Fin m → ZMod m}
    (hsum : ∑ i : Fin m, d i = 1) : HasFullPeriod d := by
  have : NeZero m := ⟨by omega⟩
  rw [hasFullPeriod_iff]
  set c := seqPeriod d
  have hc_dvd : c ∣ m := seqPeriod_dvd (by omega) d
  have hc_pos : 0 < c := seqPeriod_pos (by omega) d
  have hper : ∀ i : Fin m, d i = d ⟨i.1 % c, Nat.lt_of_lt_of_le (Nat.mod_lt _ hc_pos)
      (Nat.le_of_dvd (by omega) hc_dvd)⟩ := by
    intro i
    have hfix : (shiftE^[c]) d = d := shiftE_iterate_seqPeriod d
    have hmod := (shiftE_iterate_eq_self_iff_mod_gcd c d).mp hfix i
    have hgcd : Nat.gcd m c = c := Nat.gcd_eq_right hc_dvd
    simpa only [hgcd] using hmod
  set q := m / c
  have hqc : q * c = m := Nat.div_mul_cancel hc_dvd
  have hsum_q :
      (∑ i : Fin m, d i) = (q : ZMod m) * ∑ j : Fin c, d ⟨j.1, Nat.lt_of_lt_of_le j.2
        (Nat.le_of_dvd (by omega) hc_dvd)⟩ := by
    have hbij :
        (∑ i : Fin m, d i) =
          ∑ p : Fin q × Fin c, d ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2
            (Nat.le_of_dvd (by omega) hc_dvd)⟩ := by
      refine Finset.sum_bij (fun i _ ↦
          (⟨i.1 / c, (Nat.div_lt_iff_lt_mul hc_pos).mpr (by rw [hqc]; exact i.2)⟩,
           ⟨i.1 % c, Nat.mod_lt _ hc_pos⟩)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ heq
        have h1 := congrArg (fun p : Fin q × Fin c ↦ p.1.1) heq
        have h2 := congrArg (fun p : Fin q × Fin c ↦ p.2.1) heq
        dsimp only at h1 h2
        ext
        rw [← Nat.div_add_mod i₁.1 c, ← Nat.div_add_mod i₂.1 c, h1, h2]
      · rintro ⟨a, b⟩ _
        have hlt : a.1 * c + b.1 < m := by
          calc
            a.1 * c + b.1 < a.1 * c + c := Nat.add_lt_add_left b.2 _
            _ = (a.1 + 1) * c := by ring
            _ ≤ q * c := Nat.mul_le_mul_right c (Nat.succ_le_of_lt a.2)
            _ = m := hqc
        refine ⟨⟨a.1 * c + b.1, hlt⟩, Finset.mem_univ _, ?_⟩
        ext <;> dsimp
        · rw [add_comm, Nat.add_mul_div_right _ _ hc_pos, Nat.div_eq_of_lt b.2, zero_add]
        · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]
      · intro i _; exact hper i
    rw [hbij, Fintype.sum_prod_type]
    dsimp only
    calc
      (∑ _x : Fin q, ∑ y : Fin c, d ⟨y.1, Nat.lt_of_lt_of_le y.2
        (Nat.le_of_dvd (by omega) hc_dvd)⟩) =
          (Finset.univ : Finset (Fin q)).card •
            (∑ y : Fin c, d ⟨y.1, Nat.lt_of_lt_of_le y.2 (Nat.le_of_dvd (by omega) hc_dvd)⟩) :=
        Finset.sum_const _
      _ = (q : ZMod m) * ∑ j : Fin c, d ⟨j.1, Nat.lt_of_lt_of_le j.2
        (Nat.le_of_dvd (by omega) hc_dvd)⟩ := by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hsum_q
  have hunit : IsUnit (q : ZMod m) := isUnit_iff_exists_inv.mpr ⟨_, hsum_q.symm⟩
  have hcop : Nat.Coprime q m := (ZMod.isUnit_iff_coprime q m).mp hunit
  have hq1 : q = 1 :=
    Nat.dvd_antisymm (hcop.dvd_of_dvd_mul_right ⟨c, by rw [one_mul]; exact hqc.symm⟩) (one_dvd q)
  rw [← hqc, hq1, one_mul]

/-- The length-`m` difference sequence of a length-`m` prefix `x : Fin m → ZMod m` (viewed as
`0, x_1, ..., x_{m-1}, 1`), sending `j` to `x (j + 1) - x j` for `j + 1 < m` and to
`1 - x (m - 1)` at the last coordinate. -/
def prefixToDiffSeq {m : ℕ} (x : Fin m → ZMod m) : Fin m → ZMod m :=
  fun j ↦ if h : j.1 + 1 < m then x ⟨j.1 + 1, h⟩ - x j else 1 - x j

/-- Defining equation for `prefixToDiffSeq`. -/
theorem prefixToDiffSeq_def {m : ℕ} (x : Fin m → ZMod m) :
    prefixToDiffSeq x =
      fun j ↦ if h : j.1 + 1 < m then x ⟨j.1 + 1, h⟩ - x j else 1 - x j := by
  rfl

/-- Coordinate evaluation of `prefixToDiffSeq`. -/
@[simp]
theorem prefixToDiffSeq_apply {m : ℕ} (x : Fin m → ZMod m) (j : Fin m) :
    prefixToDiffSeq x j = if h : j.1 + 1 < m then x ⟨j.1 + 1, h⟩ - x j else 1 - x j := by
  rfl

/-- Zero-starting prefix reconstructed from a length-`m` difference sequence `d : Fin m → ZMod m`
via partial sums `i ↦ ∑_{j < i} d j`. -/
def diffSeqToPrefix {m : ℕ} (d : Fin m → ZMod m) : Fin m → ZMod m :=
  fun i ↦ ∑ j ∈ Finset.univ.filter (· < i), d j

/-- Defining equation for `diffSeqToPrefix`. -/
theorem diffSeqToPrefix_def {m : ℕ} (d : Fin m → ZMod m) :
    diffSeqToPrefix d = fun i ↦ ∑ j ∈ Finset.univ.filter (· < i), d j := by
  rfl

/-- Coordinate evaluation of `diffSeqToPrefix`. -/
@[simp]
theorem diffSeqToPrefix_apply {m : ℕ} (d : Fin m → ZMod m) (i : Fin m) :
    diffSeqToPrefix d i = ∑ j ∈ Finset.univ.filter (· < i), d j := by
  rfl

private lemma diffSeqToPrefix_zero {m : ℕ} (hm : 0 < m) (d : Fin m → ZMod m) :
    diffSeqToPrefix d ⟨0, hm⟩ = 0 := by
  rw [diffSeqToPrefix_apply]
  exact Finset.sum_eq_zero fun j hj ↦
    False.elim (Nat.not_lt_zero j.1 (Finset.mem_filter.mp hj).2)

private lemma diffSeqToPrefix_succ {m : ℕ} (d : Fin m → ZMod m) (j : Fin m)
    (h : j.1 + 1 < m) :
    diffSeqToPrefix d ⟨j.1 + 1, h⟩ = diffSeqToPrefix d j + d j := by
  simp only [diffSeqToPrefix_apply]
  have hins : (Finset.univ.filter fun x : Fin m ↦ x < ⟨j.1 + 1, h⟩) =
      insert j (Finset.univ.filter fun x : Fin m ↦ x < j) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff]; omega
  rw [hins, Finset.sum_insert (by simp), add_comm]

private lemma diffSeqToPrefix_last_add {m : ℕ} (hm : 0 < m) (d : Fin m → ZMod m) :
    diffSeqToPrefix d ⟨m - 1, by omega⟩ + d ⟨m - 1, by omega⟩ = ∑ i : Fin m, d i := by
  rw [diffSeqToPrefix_apply]
  have hins : insert (⟨m - 1, by omega⟩ : Fin m)
      (Finset.univ.filter fun x : Fin m ↦ x < ⟨m - 1, by omega⟩) = Finset.univ := by
    ext x; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def, Fin.ext_iff, iff_true]; have := x.2; omega
  rw [add_comm, ← Finset.sum_insert (by simp), hins]

private lemma diffSeqToPrefix_prefixToDiffSeq {m : ℕ} (hm : 0 < m) {x : Fin m → ZMod m}
    (hx0 : x ⟨0, hm⟩ = 0) :
    diffSeqToPrefix (prefixToDiffSeq x) = x := by
  funext ⟨k, hk⟩
  induction k with
  | zero => rw [diffSeqToPrefix_zero hm, hx0]
  | succ k ih =>
    have hk' : k < m := by omega
    rw [diffSeqToPrefix_succ (prefixToDiffSeq x) ⟨k, hk'⟩ hk, ih hk', prefixToDiffSeq_apply]
    simp only [hk, ↓reduceDIte]; ring

private lemma prefixToDiffSeq_diffSeqToPrefix {m : ℕ} (hm : 0 < m) {d : Fin m → ZMod m}
    (hd : ∑ i : Fin m, d i = 1) :
    prefixToDiffSeq (diffSeqToPrefix d) = d := by
  funext j
  rw [prefixToDiffSeq_apply]
  by_cases h : j.1 + 1 < m
  · simp only [h, ↓reduceDIte, diffSeqToPrefix_succ d j h, add_sub_cancel_left]
  · simp only [h, ↓reduceDIte]
    have hj : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.2; omega)
    rw [hj]
    have hlast := diffSeqToPrefix_last_add hm d
    rw [hd] at hlast
    exact (eq_sub_of_add_eq' hlast).symm

/-- Bijection between zero-starting length-`m` prefixes over $\mathbb{Z}_m$ and length-`m`
difference sequences summing to `1` modulo `m`. -/
def prefixToDiffSeqEquiv {m : ℕ} (hm : 2 ≤ m) :
    {x : Fin m → ZMod m // x ⟨0, by omega⟩ = 0} ≃ DiffSeqSumOne m where
  toFun x := ⟨prefixToDiffSeq x.1, by
    have hlast := diffSeqToPrefix_last_add (by omega : 0 < m) (prefixToDiffSeq x.1)
    have hinv := congrFun (diffSeqToPrefix_prefixToDiffSeq (by omega) x.2) ⟨m - 1, by omega⟩
    have hnlt : ¬ (m - 1) + 1 < m := by omega
    rw [← hlast, hinv, prefixToDiffSeq_apply]
    simp only [hnlt, ↓reduceDIte]; ring⟩
  invFun d := ⟨diffSeqToPrefix d.1, diffSeqToPrefix_zero (by omega) d.1⟩
  left_inv x := Subtype.ext (diffSeqToPrefix_prefixToDiffSeq (by omega) x.2)
  right_inv d := Subtype.ext (prefixToDiffSeq_diffSeqToPrefix (by omega) d.2)

/-- Forward evaluation of `prefixToDiffSeqEquiv`. -/
@[simp]
theorem prefixToDiffSeqEquiv_apply {m : ℕ} (hm : 2 ≤ m)
    (x : {x : Fin m → ZMod m // x ⟨0, by omega⟩ = 0}) :
    (prefixToDiffSeqEquiv hm x).1 = prefixToDiffSeq x.1 := by
  rfl

/-- Inverse evaluation of `prefixToDiffSeqEquiv`. -/
@[simp]
theorem prefixToDiffSeqEquiv_symm_apply {m : ℕ} (hm : 2 ≤ m) (d : DiffSeqSumOne m) :
    ((prefixToDiffSeqEquiv hm).symm d).1 = diffSeqToPrefix d.1 := by
  rfl

/-- Taking the cyclic difference `diffD` of the length-$m^2$ SDS associated with
`d : DiffSeqSumOne m` recovers the $m$-fold periodic repetition of `d`. -/
theorem diffD_mCcrExtend_diffSeqToPrefix {m : ℕ} [NeZero m] (d : DiffSeqSumOne m) :
    diffD (mCcrExtend (diffSeqToPrefix d.1)) = periodicRepeat (m * m) d.1 := by
  have hm : 0 < m := NeZero.pos m
  have hmm : 0 < m * m := Nat.mul_pos hm hm
  have : NeZero (m * m) := ⟨hmm.ne'⟩
  funext i
  rw [diffD_apply, periodicRepeat_apply, mCcrExtend_apply, mCcrExtend_apply]
  have hnext_val : (TauCeti.cyclicShiftPerm (m * m) i : ℕ) = (i.1 + 1) % (m * m) :=
    TauCeti.cyclicShiftPerm_apply_val i
  have hq_lt : i.1 / m < m := (Nat.div_lt_iff_lt_mul hm).mpr i.2
  have hr_lt : i.1 % m < m := Nat.mod_lt _ hm
  have hi_eq : i.1 = (i.1 / m) * m + i.1 % m := (Nat.div_add_mod' i.1 m).symm
  by_cases hlt : i.1 % m + 1 < m
  · have hlt_mm : i.1 + 1 < m * m := by
      have : (i.1 / m + 1) * m ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hq_lt)
      linarith
    have hmod_mm : (TauCeti.cyclicShiftPerm (m * m) i : ℕ) = (i.1 / m) * m + (i.1 % m + 1) := by
      rw [hnext_val, Nat.mod_eq_of_lt hlt_mm]; omega
    have hmod_m : (TauCeti.cyclicShiftPerm (m * m) i : ℕ) % m = i.1 % m + 1 := by
      rw [hmod_mm, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv_m : (TauCeti.cyclicShiftPerm (m * m) i : ℕ) / m = i.1 / m := by
      rw [hmod_mm, add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hlt, zero_add]
    have hfin : (⟨(TauCeti.cyclicShiftPerm (m * m) i : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m) =
        ⟨i.1 % m + 1, hlt⟩ := Fin.ext hmod_m
    rw [hfin, hdiv_m, diffSeqToPrefix_succ d.1 ⟨i.1 % m, hr_lt⟩ hlt]; ring
  · have hr_last : i.1 % m = m - 1 := by omega
    have hsum_next : i.1 + 1 = (i.1 / m + 1) * m := by
      have : i.1 % m + 1 = m := by omega
      linarith
    have hmod_m : (TauCeti.cyclicShiftPerm (m * m) i : ℕ) % m = 0 := by
      rw [hnext_val, Nat.mod_mod_of_dvd _ (dvd_mul_left m m), hsum_next, Nat.mul_mod_left]
    have hdiv_cast :
        (((TauCeti.cyclicShiftPerm (m * m) i : ℕ) / m : ℕ) : ZMod m) =
          ((i.1 / m : ℕ) : ZMod m) + 1 := by
      rw [hnext_val, hsum_next]
      by_cases hq1 : i.1 / m + 1 < m
      · rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hq1 hm),
          Nat.mul_div_cancel _ hm, Nat.cast_add, Nat.cast_one]
      · have hq_eq : i.1 / m + 1 = m := by omega
        rw [hq_eq, Nat.mod_self, Nat.zero_div, Nat.cast_zero, ← Nat.cast_one, ← Nat.cast_add,
          hq_eq, ZMod.natCast_self]
    have hfin0 : (⟨(TauCeti.cyclicShiftPerm (m * m) i : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m) =
        ⟨0, hm⟩ := Fin.ext hmod_m
    have hfin_last : (⟨i.1 % m, hr_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hr_last
    rw [hfin0, hdiv_cast, diffSeqToPrefix_zero hm, zero_add, hfin_last]
    have hlast := diffSeqToPrefix_last_add hm d.1
    rw [d.2] at hlast
    rw [show ((i.1 / m : ℕ) : ZMod m) + 1 -
        (diffSeqToPrefix d.1 ⟨m - 1, by omega⟩ + ((i.1 / m : ℕ) : ZMod m)) =
        1 - diffSeqToPrefix d.1 ⟨m - 1, by omega⟩ by ring]
    exact (eq_sub_of_add_eq' hlast).symm

/-- Two difference sequences in `DiffSeqSumOne m` (`2 ≤ m`) are associated with the same
length-$m^2$ SDS necklace if and only if one is a cyclic shift of the other. -/
theorem diffSeq_necklace_eq_iff_sds_necklace_eq {m : ℕ} (hm : 2 ≤ m) (d₁ d₂ : DiffSeqSumOne m) :
    Necklace.mk d₁.1 = Necklace.mk d₂.1 ↔
      Necklace.mk (mCcrExtend (diffSeqToPrefix d₁.1)) =
        Necklace.mk (mCcrExtend (diffSeqToPrefix d₂.1)) := by
  have : NeZero m := ⟨by omega⟩
  have hmm : 0 < m * m := by nlinarith
  constructor
  · intro hmk
    obtain ⟨r, hr⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp hmk
    set s₁ := (shiftE^[r]) (mCcrExtend (diffSeqToPrefix d₁.1))
    set s₂ := mCcrExtend (diffSeqToPrefix d₂.1)
    have hdiff : diffD (s₁ - s₂) = 0 := by
      rw [diffD_sub, diffD_shiftE_iterate, diffD_mCcrExtend_diffSeqToPrefix,
        diffD_mCcrExtend_diffSeqToPrefix, shiftE_iterate_periodicRepeat hmm (dvd_mul_left m m),
        hr, sub_self]
    have hconst := (diffD_eq_zero_iff_eq_constWord hmm (s₁ - s₂)).mp hdiff
    set c : ZMod m := (s₁ - s₂) ⟨0, hmm⟩
    have hs1_eq : (shiftE^[c.val * m]) s₂ = s₁ := by
      rw [(isMCcrWord_mCcrExtend (diffSeqToPrefix d₂.1)).shiftE_iterate_mul c.val,
        ZMod.natCast_zmod_val c]
      exact (add_comm _ _).trans (eq_add_of_sub_eq hconst).symm
    calc
      Necklace.mk (mCcrExtend (diffSeqToPrefix d₁.1))
        = Necklace.mk s₁ := (necklace_mk_shiftE_iterate r _).symm
      _ = Necklace.mk ((shiftE^[c.val * m]) s₂) := by rw [hs1_eq]
      _ = Necklace.mk s₂ := necklace_mk_shiftE_iterate (c.val * m) s₂
  · intro hmk
    obtain ⟨r, hr⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp hmk
    have hdiff := congrArg diffD hr
    rw [diffD_shiftE_iterate, diffD_mCcrExtend_diffSeqToPrefix,
      diffD_mCcrExtend_diffSeqToPrefix] at hdiff
    exact (necklace_mk_periodicRepeat_eq_iff hmm (dvd_mul_left m m)).mp
      (necklace_mk_eq_mk_iff_exists_shiftE.mpr ⟨r, hdiff⟩)

/-- For `2 ≤ m`, there are $m^{m-2}$ distinct cyclic difference sequences (necklaces) among the
$m^{m-1}$ sequences in `DiffSeqSumOne m`. -/
theorem card_diffSeqSumOne_necklaces {m : ℕ} (hm : 2 ≤ m) :
    have : NeZero m := ⟨by omega⟩
    (Finset.univ.image (fun d : DiffSeqSumOne m ↦ Necklace.mk d.1)).card = m ^ (m - 2) := by
  classical
  have : NeZero m := ⟨by omega⟩
  let g : DiffSeqSumOne m → MCcrSequence m m := fun d ↦
    ⟨Necklace.mk (mCcrExtend (diffSeqToPrefix d.1)),
      (necklaceIsMCcr_mk _).mpr (isMCcrWord_mCcrExtend _)⟩
  have hiff : ∀ d₁ d₂ : DiffSeqSumOne m, Necklace.mk d₁.1 = Necklace.mk d₂.1 ↔ g d₁ = g d₂ :=
    fun d₁ d₂ ↦ (diffSeq_necklace_eq_iff_sds_necklace_eq hm d₁ d₂).trans
      ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have himg_g : Finset.univ.image g = Finset.univ := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    let w := (seedSdsZeroSumEquivMCcrSequence hm).symm q
    let d := prefixToDiffSeqEquiv hm ⟨w.1, w.2.1⟩
    refine ⟨d, Subtype.ext ?_⟩
    have hpref : diffSeqToPrefix d.1 = w.1 :=
      congrArg Subtype.val ((prefixToDiffSeqEquiv hm).left_inv ⟨w.1, w.2.1⟩)
    change Necklace.mk (mCcrExtend (diffSeqToPrefix d.1)) = q.1
    rw [hpref]
    exact congrArg Subtype.val ((seedSdsZeroSumEquivMCcrSequence hm).apply_symm_apply q)
  have hbij :
      #(Finset.univ.image (fun d : DiffSeqSumOne m ↦ Necklace.mk d.1)) =
        #(Finset.univ.image g) := by
    refine Finset.card_bij
      (fun y hy ↦ g (Classical.choose (Finset.mem_image.mp hy))) ?_ ?_ ?_
    · intro y hy; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      rw [← (Classical.choose_spec (Finset.mem_image.mp hy₁)).2,
        ← (Classical.choose_spec (Finset.mem_image.mp hy₂)).2]
      exact (hiff _ _).mpr heq
    · intro z hz
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hz
      have hmem : Necklace.mk d.1 ∈ Finset.univ.image (fun d : DiffSeqSumOne m ↦ Necklace.mk d.1) :=
        Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
      exact ⟨Necklace.mk d.1, hmem,
        (hiff _ _).mp (Classical.choose_spec (Finset.mem_image.mp hmem)).2⟩
  dsimp only
  rw [hbij, himg_g, Finset.card_univ, ← mCcrSeqCount_def, mCcrSeqCount_self hm]

private lemma sum_shiftE_iterate {R : Type*} [AddCommMonoid R] {k : ℕ} (r : ℕ) (d : Fin k → R) :
    ∑ i : Fin k, (shiftE^[r]) d i = ∑ i : Fin k, d i := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    simp_rw [shiftE_apply]
    rw [Fintype.sum_equiv (TauCeti.cyclicShiftPerm k) _ _ (fun _ ↦ rfl), ih]

private lemma windowF_zero_mCcrExtend {m : ℕ} [NeZero m] (x : Fin m → ZMod m) :
    windowF m 0 (mCcrExtend x) = x := by
  have hm : 0 < m := NeZero.pos m
  have : NeZero (m * m) := ⟨(Nat.mul_pos hm hm).ne'⟩
  funext u
  rw [windowF_apply_val, mCcrExtend_apply]
  have hu_lt : u.1 < m * m := lt_of_lt_of_le u.2 (Nat.le_mul_of_pos_left m hm)
  simp only [add_zero, Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt u.2, Nat.div_eq_of_lt u.2,
    Nat.cast_zero, Fin.eta]

/-- If two cyclically inequivalent difference sequences `d₁, d₂ : DiffSeqSumOne m` (`2 ≤ m`) share
an identical cyclic subsequence of length `m - 2`, then suitable cyclic shifts of their associated
length-$m^2$ SDSs have Hamming distance `m` (so their length-`m` windows pair up at Hamming
distance `1`). -/
theorem exists_shift_hammingDist_eq_m_of_common_subseq {m : ℕ} (hm : 2 ≤ m)
    {d₁ d₂ : DiffSeqSumOne m} (hineq : Necklace.mk d₁.1 ≠ Necklace.mk d₂.1)
    (hsub : ∃ a b : Fin m, ∀ t : Fin (m - 2),
      d₁.1 ⟨(a.1 + t.1) % m, Nat.mod_lt _ (by omega)⟩ =
        d₂.1 ⟨(b.1 + t.1) % m, Nat.mod_lt _ (by omega)⟩) :
    ∃ k₁ k₂ : ℕ,
      hammingDist ((shiftE^[k₁]) (mCcrExtend (diffSeqToPrefix d₁.1)))
        ((shiftE^[k₂]) (mCcrExtend (diffSeqToPrefix d₂.1))) = m := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨a, b, hab⟩ := hsub
  let e₁ : DiffSeqSumOne m := ⟨(shiftE^[a.1]) d₁.1, by rw [sum_shiftE_iterate, d₁.2]⟩
  let e₂ : DiffSeqSumOne m := ⟨(shiftE^[b.1]) d₂.1, by rw [sum_shiftE_iterate, d₂.2]⟩
  have hpref_agree : ∀ i : Fin m, i ≠ ⟨m - 1, by omega⟩ →
      diffSeqToPrefix e₁.1 i = diffSeqToPrefix e₂.1 i := by
    intro i hi
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
    have hi_ne : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext h)
    dsimp only [e₁, e₂]
    rw [shiftE_iterate_apply_val, shiftE_iterate_apply_val]
    simpa only [Nat.add_comm] using hab ⟨j.1, by have := i.2; omega⟩
  have hpref_ne : diffSeqToPrefix e₁.1 ⟨m - 1, by omega⟩ ≠
      diffSeqToPrefix e₂.1 ⟨m - 1, by omega⟩ := by
    intro heq
    have hfun : diffSeqToPrefix e₁.1 = diffSeqToPrefix e₂.1 := funext fun i ↦
      if hi : i = ⟨m - 1, by omega⟩ then hi ▸ heq else hpref_agree i hi
    have he_eq : e₁.1 = e₂.1 := by
      rw [← prefixToDiffSeq_diffSeqToPrefix (by omega) e₁.2,
        ← prefixToDiffSeq_diffSeqToPrefix (by omega) e₂.2, hfun]
    exact hineq <| (necklace_mk_shiftE_iterate a.1 d₁.1).symm.trans <|
      (congrArg Necklace.mk he_eq).trans (necklace_mk_shiftE_iterate b.1 d₂.1)
  have hdist_pref : hammingDist (diffSeqToPrefix e₁.1) (diffSeqToPrefix e₂.1) = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin m ↦
        diffSeqToPrefix e₁.1 i ≠ diffSeqToPrefix e₂.1 i) = {⟨m - 1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hne ↦ by by_contra hi; exact hne (hpref_agree i hi), fun h ↦ h ▸ hpref_ne⟩
    change (Finset.univ.filter fun i : Fin m ↦
      diffSeqToPrefix e₁.1 i ≠ diffSeqToPrefix e₂.1 i).card = 1
    rw [hfilt, Finset.card_singleton]
  have hdist_sds :
      hammingDist (mCcrExtend (diffSeqToPrefix e₁.1)) (mCcrExtend (diffSeqToPrefix e₂.1)) = m := by
    rw [hammingDist_eq_mul_hammingDist_windowF_zero
        (isMCcrWord_iff.mp (isMCcrWord_mCcrExtend _))
        (isMCcrWord_iff.mp (isMCcrWord_mCcrExtend _)),
      windowF_zero_mCcrExtend, windowF_zero_mCcrExtend, hdist_pref, mul_one]
  obtain ⟨k₁, hk₁⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp <|
    (diffSeq_necklace_eq_iff_sds_necklace_eq hm d₁ e₁).mp
      (necklace_mk_shiftE_iterate a.1 d₁.1).symm
  obtain ⟨k₂, hk₂⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp <|
    (diffSeq_necklace_eq_iff_sds_necklace_eq hm d₂ e₂).mp
      (necklace_mk_shiftE_iterate b.1 d₂.1).symm
  exact ⟨k₁, k₂, by rw [hk₁, hk₂, hdist_sds]⟩

/-- The $4 \times 16$ difference array of Example 3 (Section V of `ISIT_SD_Arxiv.tex`), given
column-by-column
as `example3DiffCols : Fin 16 → (Fin 4 → ZMod 4)`. -/
def example3DiffCols : Fin 16 → (Fin 4 → ZMod 4)
  | 0 => ![0, 1, 0, 0]
  | 1 => ![0, 1, 2, 2]
  | 2 => ![1, 1, 2, 1]
  | 3 => ![2, 1, 2, 0]
  | 4 => ![2, 0, 3, 0]
  | 5 => ![3, 0, 3, 3]
  | 6 => ![2, 1, 3, 3]
  | 7 => ![3, 1, 3, 2]
  | 8 => ![3, 2, 2, 2]
  | 9 => ![1, 0, 2, 2]
  | 10 => ![1, 0, 1, 3]
  | 11 => ![1, 2, 3, 3]
  | 12 => ![1, 1, 0, 3]
  | 13 => ![1, 1, 3, 0]
  | 14 => ![0, 2, 3, 0]
  | 15 => ![0, 3, 2, 0]
  | ⟨n + 16, h⟩ => absurd h (by omega)

/-- Every column of `example3DiffCols` sums to `1` modulo `4`. -/
theorem example3DiffCols_sum_one (c : Fin 16) : ∑ i : Fin 4, example3DiffCols c i = 1 := by
  revert c; decide

/-- Every column of `example3DiffCols` has full minimal period `4`. -/
theorem example3DiffCols_hasFullPeriod (c : Fin 16) : HasFullPeriod (example3DiffCols c) :=
  hasFullPeriod_of_sum_eq_one (by decide) (example3DiffCols_sum_one c)

/-- The 16 difference sequences in `example3DiffCols` are pairwise inequivalent under cyclic
shift. -/
theorem example3DiffCols_inequiv {c₁ c₂ : Fin 16} (hne : c₁ ≠ c₂) (k : ℕ) :
    (shiftE^[k]) (example3DiffCols c₁) ≠ example3DiffCols c₂ := by
  rw [← shiftE_iterate_mod k]
  have hfin : ∀ r : Fin 4, (shiftE^[r.1]) (example3DiffCols c₁) ≠ example3DiffCols c₂ := by
    revert c₁ c₂ hne; decide
  exact hfin ⟨k % 4, Nat.mod_lt k (by decide)⟩

/-- Every two consecutive columns of `example3DiffCols` (including column `15` and column `0`)
share an identical cyclic subsequence of length `2 = 4 - 2`. -/
theorem example3DiffCols_common_subseq (c : Fin 16) :
    ∃ a b : Fin 4,
      example3DiffCols c a = example3DiffCols (TauCeti.cyclicShiftPerm 16 c) b ∧
      example3DiffCols c (TauCeti.cyclicShiftPerm 4 a) =
        example3DiffCols (TauCeti.cyclicShiftPerm 16 c) (TauCeti.cyclicShiftPerm 4 b) := by
  revert c; decide

/-- The $16 \times 16$ self-dual sequence array of Example 3 (Section V of `ISIT_SD_Arxiv.tex`),
given
column-by-column as `example3SdsCols : Fin 16 → (Fin (4 * 4) → ZMod 4)`. -/
def example3SdsCols : Fin 16 → (Fin (4 * 4) → ZMod 4)
  | 0 => ![0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 0]
  | 1 => ![0, 0, 1, 3, 1, 1, 2, 0, 2, 2, 3, 1, 3, 3, 0, 2]
  | 2 => ![3, 0, 1, 3, 0, 1, 2, 0, 1, 2, 3, 1, 2, 3, 0, 2]
  | 3 => ![2, 0, 1, 3, 3, 1, 2, 0, 0, 2, 3, 1, 1, 3, 0, 2]
  | 4 => ![2, 0, 0, 3, 3, 1, 1, 0, 0, 2, 2, 1, 1, 3, 3, 2]
  | 5 => ![1, 0, 0, 3, 2, 1, 1, 0, 3, 2, 2, 1, 0, 3, 3, 2]
  | 6 => ![1, 3, 0, 3, 2, 0, 1, 0, 3, 1, 2, 1, 0, 2, 3, 2]
  | 7 => ![0, 3, 0, 3, 1, 0, 1, 0, 2, 1, 2, 1, 3, 2, 3, 2]
  | 8 => ![0, 3, 1, 3, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 0, 2]
  | 9 => ![0, 1, 1, 3, 1, 2, 2, 0, 2, 3, 3, 1, 3, 0, 0, 2]
  | 10 => ![0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 0, 3, 0, 0, 1]
  | 11 => ![0, 1, 3, 2, 1, 2, 0, 3, 2, 3, 1, 0, 3, 0, 2, 1]
  | 12 => ![0, 1, 2, 2, 1, 2, 3, 3, 2, 3, 0, 0, 3, 0, 1, 1]
  | 13 => ![0, 1, 2, 1, 1, 2, 3, 2, 2, 3, 0, 3, 3, 0, 1, 0]
  | 14 => ![0, 0, 2, 1, 1, 1, 3, 2, 2, 2, 0, 3, 3, 3, 1, 0]
  | 15 => ![0, 0, 3, 1, 1, 1, 0, 2, 2, 2, 1, 3, 3, 3, 2, 0]
  | ⟨n + 16, h⟩ => absurd h (by omega)

/-- Each column `c` of `example3SdsCols` has cyclic consecutive differences matching the cyclic
shift of `example3DiffCols c`. -/
theorem example3SdsCols_diff_eq_shift_example3DiffCols (c : Fin 16) :
    ∃ k : Fin 4,
      (fun u : Fin 4 ↦
        example3SdsCols c ⟨(u.1 + 1) % 16, by omega⟩ - example3SdsCols c ⟨u.1, by omega⟩) =
      (shiftE^[k.1]) (example3DiffCols c) := by
  revert c; decide

/-- Each column of `example3SdsCols` satisfies the quaternary self-dual shift equation
$\mathbf{E}^4 S_c = S_c + \mathbf{1}$ (`IsMCcrWord 4`). -/
theorem isMCcrWord_example3SdsCols (c : Fin 16) : IsMCcrWord 4 (example3SdsCols c) := by
  revert c; decide

/-- Each column of `example3SdsCols` has full minimal period `16`. -/
theorem hasFullPeriod_example3SdsCols (c : Fin 16) : HasFullPeriod (example3SdsCols c) := by
  rw [hasFullPeriod_iff_forall_properDivisors (by decide)]
  revert c; decide

/-- The 16 sequences in `example3SdsCols` are pairwise inequivalent under cyclic shift. -/
theorem shiftE_iterate_example3SdsCols_ne {c₁ c₂ : Fin 16} (hne : c₁ ≠ c₂) (k : ℕ) :
    (shiftE^[k]) (example3SdsCols c₁) ≠ example3SdsCols c₂ := by
  rw [← shiftE_iterate_mod k]
  have hfin : ∀ r : Fin 16, (shiftE^[r.1]) (example3SdsCols c₁) ≠ example3SdsCols c₂ := by
    revert c₁ c₂ hne; decide
  exact hfin ⟨k % 16, Nat.mod_lt k (by decide)⟩

/-- Adjacent columns in `example3SdsCols` have Hamming distance `4`. -/
theorem hammingDist_example3SdsCols_adj (i : ℕ) (hi : i + 1 < 16) :
    hammingDist (example3SdsCols ⟨i, by omega⟩) (example3SdsCols ⟨i + 1, hi⟩) = 4 := by
  have hall : ∀ c : Fin 15,
      hammingDist (example3SdsCols c.castSucc) (example3SdsCols c.succ) = 4 := by
    intro c
    fin_cases c <;> decide
  exact hall ⟨i, by omega⟩

/-- The wrap-around pair `(example3SdsCols 15, (shiftE^[15]) (example3SdsCols 0))` has Hamming
distance `4`. -/
theorem hammingDist_example3SdsCols_wrap :
    hammingDist (example3SdsCols 15) ((shiftE^[15]) (example3SdsCols 0)) = 4 := by
  decide

/-- The window array `sdsStgcArray 4 15 example3SdsCols` from Example 3 (Section V of
`ISIT_SD_Arxiv.tex`)
is a single-track Gray code of length `4` and period `256` over $\mathbb{Z}_4$. -/
theorem isSingleTrackGrayCode_example3 :
    IsSingleTrackGrayCode (sdsStgcArray 4 15 example3SdsCols) :=
  isSingleTrackGrayCode_sdsStgcArray_zmod (m := 4) (n := 4) (r := 16) (l := 15)
    hasFullPeriod_example3SdsCols
    isMCcrWord_example3SdsCols
    (fun _ _ hne k ↦ shiftE_iterate_example3SdsCols_ne hne k)
    hammingDist_example3SdsCols_adj
    (by decide)
    hammingDist_example3SdsCols_wrap

/-- The window array `sdsStgcArray 4 15 example3SdsCols` is a full-period single-track Gray code
of length `4` and period $4^4 = 256$ over $\mathbb{Z}_4$. -/
theorem isFullPeriodStgc_example3 :
    IsFullPeriodStgc (sdsStgcArray 4 15 example3SdsCols) :=
  ⟨isSingleTrackGrayCode_example3, by simp [ZMod.card]⟩

/-- Hamming distance of `threeBlockWord a₀ a₁ a₂` and `threeBlockWord b₀ b₁ b₂` is the sum of
the Hamming distances of the three blocks. -/
theorem hammingDist_threeBlockWord {α : Type*} [DecidableEq α] {m : ℕ}
    (a₀ a₁ a₂ b₀ b₁ b₂ : Fin m → α) :
    hammingDist (threeBlockWord a₀ a₁ a₂) (threeBlockWord b₀ b₁ b₂) =
      hammingDist a₀ b₀ + hammingDist a₁ b₁ + hammingDist a₂ b₂ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hammingDist]
  · unfold hammingDist
    set S := Finset.univ.filter fun i : Fin (3 * m) ↦
      threeBlockWord a₀ a₁ a₂ i ≠ threeBlockWord b₀ b₁ b₂ i
    set S₀ := Finset.univ.filter fun u : Fin m ↦ a₀ u ≠ b₀ u
    set S₁ := Finset.univ.filter fun u : Fin m ↦ a₁ u ≠ b₁ u
    set S₂ := Finset.univ.filter fun u : Fin m ↦ a₂ u ≠ b₂ u
    have hsplit1 :
        #S = #(S.filter fun i : Fin (3 * m) ↦ i.1 < m) +
          #(S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m) := by
      have hunion : (S.filter fun i : Fin (3 * m) ↦ i.1 < m) ∪
          (S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m) = S := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (S.filter fun i : Fin (3 * m) ↦ i.1 < m)
          (S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m) := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsplit2 :
        #(S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m) =
          #((S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m).filter fun i ↦ i.1 < 2 * m) +
          #((S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m).filter fun i ↦ ¬ i.1 < 2 * m) := by
      have hunion :
          ((S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m).filter fun i ↦ i.1 < 2 * m) ∪
          ((S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m).filter fun i ↦ ¬ i.1 < 2 * m) =
          S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m).filter fun i ↦ i.1 < 2 * m)
          ((S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m).filter fun i ↦ ¬ i.1 < 2 * m) := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hc₀ : #(S.filter fun i : Fin (3 * m) ↦ i.1 < m) = #S₀ := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_filter] at hi
        obtain ⟨⟨_, hne⟩, hlt⟩ := hi
        simp only [threeBlockWord_apply, hlt, ↓reduceDIte] at hne
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      · intro i₁ _ i₂ _ heq; ext; exact Fin.mk.inj heq
      · intro u hu
        rw [Finset.mem_filter] at hu
        refine ⟨⟨u.1, by linarith [u.2]⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, u.2⟩, rfl⟩
        simp only [threeBlockWord_apply, u.2, ↓reduceDIte]
        exact hu.2
    have hc₁ : #((S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m).filter fun i ↦ i.1 < 2 * m) = #S₁ := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.1 - m, by
          have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hi
        obtain ⟨⟨⟨_, hne⟩, hnlt⟩, hlt⟩ := hi
        simp only [threeBlockWord_apply, hnlt, hlt, ↓reduceDIte] at hne
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have hn₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2
        have hn₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2
        have hval := congrArg Fin.val heq; dsimp at hval; ext; omega
      · intro u hu
        rw [Finset.mem_filter] at hu
        have hnlt : ¬ m + u.1 < m := by omega
        have hlt : m + u.1 < 2 * m := by omega
        refine ⟨⟨m + u.1, by linarith [u.2]⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnlt⟩, hlt⟩, ?_⟩
        · simp only [threeBlockWord_apply, hnlt, hlt, ↓reduceDIte]
          have hfin : (⟨m + u.1 - m, by omega⟩ : Fin m) = u := by ext; dsimp; omega
          rw [hfin]; exact hu.2
        · ext; dsimp; omega
    have hc₂ :
        #((S.filter fun i : Fin (3 * m) ↦ ¬ i.1 < m).filter fun i ↦ ¬ i.1 < 2 * m) = #S₂ := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.1 - 2 * m, by have := i.2; omega⟩) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hi
        obtain ⟨⟨⟨_, hne⟩, hnlt1⟩, hnlt2⟩ := hi
        simp only [threeBlockWord_apply, hnlt1, hnlt2, ↓reduceDIte] at hne
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have hn₁ := (Finset.mem_filter.mp hi₁).2
        have hn₂ := (Finset.mem_filter.mp hi₂).2
        have hval := congrArg Fin.val heq; dsimp at hval; ext; omega
      · intro u hu
        rw [Finset.mem_filter] at hu
        have hnlt1 : ¬ 2 * m + u.1 < m := by omega
        have hnlt2 : ¬ 2 * m + u.1 < 2 * m := by omega
        refine ⟨⟨2 * m + u.1, by linarith [u.2]⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnlt1⟩, hnlt2⟩, ?_⟩
        · simp only [threeBlockWord_apply, hnlt1, hnlt2, ↓reduceDIte]
          have hfin : (⟨2 * m + u.1 - 2 * m, by omega⟩ : Fin m) = u := by ext; dsimp; omega
          rw [hfin]; exact hu.2
        · ext; dsimp; omega
    rw [hsplit1, hsplit2, hc₀, hc₁, hc₂, add_assoc]

/-- Adding a constant word to both arguments preserves `hammingDist`. -/
private lemma hammingDist_add_constWord {R : Type*} [AddGroup R] [DecidableEq R] {k : ℕ}
    (u v : Fin k → R) (c : R) :
    hammingDist (u + constWord k c) (v + constWord k c) = hammingDist u v := by
  unfold hammingDist
  congr 1
  ext i
  simp [Pi.add_apply]

/-- Hamming distance of `z3SdsLift x y z` and `z3SdsLift x' y' z'` equals `3` times the
Hamming distance of their middle blocks `z3SdsV x y z` and `z3SdsV x' y' z'`. -/
theorem hammingDist_z3SdsLift_eq_three_mul {m : ℕ} (x y z x' y' z' : Fin m → ZMod 3) :
    hammingDist (z3SdsLift x y z) (z3SdsLift x' y' z') =
      3 * hammingDist (z3SdsV x y z) (z3SdsV x' y' z') := by
  rw [z3SdsLift_def, z3SdsLift_def, hammingDist_threeBlockWord,
    hammingDist_add_constWord, hammingDist_add_constWord]
  ring

/-- Fixed-$(Y, Z)$ component adjacency over $\mathbb{Z}_3$: when two ternary components share
the same `y` and `z` and have `hammingDist x x' = 1`, the lifted SDSs `z3SdsLift x y z` and
`z3SdsLift x' y z` differ in only the third block `z + 2 • y + x` and have Hamming distance `3`. -/
theorem hammingDist_z3SdsLift_same_YZ_eq_three {m : ℕ} {x x' y z : Fin m → ZMod 3}
    (hx : hammingDist x x' = 1) :
    hammingDist (z3SdsLift x y z) (z3SdsLift x' y z) = 3 := by
  rw [hammingDist_z3SdsLift_eq_three_mul, z3SdsV_def, z3SdsV_def, hammingDist_threeBlockWord,
    hammingDist_self, hammingDist_self, zero_add, zero_add]
  have hzyx : hammingDist (z + 2 • y + x) (z + 2 • y + x') = hammingDist x x' := by
    unfold hammingDist; congr 1; ext i; simp [Pi.add_apply]
  rw [hzyx, hx]

/-- Same-$Z$ component splice over $\mathbb{Z}_3$ (Section V of `ISIT_SD_Arxiv.tex`): when two
ternary
components share the same `z`, have `hammingDist y y' = 1`, and choose `x'` so that
`z + 2 • y + x = z + 2 • y' + x'`, the lifted SDSs `z3SdsLift x y z` and `z3SdsLift x' y' z`
differ in only the middle block `z + y` and have Hamming distance `3`. -/
theorem hammingDist_z3SdsLift_same_Z_eq_three {m : ℕ} {x x' y y' z : Fin m → ZMod 3}
    (hy : hammingDist y y' = 1) (hx : z + 2 • y + x = z + 2 • y' + x') :
    hammingDist (z3SdsLift x y z) (z3SdsLift x' y' z) = 3 := by
  rw [hammingDist_z3SdsLift_eq_three_mul, z3SdsV_def, z3SdsV_def, hammingDist_threeBlockWord,
    hammingDist_self, hx, hammingDist_self, zero_add, add_zero]
  have hzy : hammingDist (z + y) (z + y') = hammingDist y y' := by
    unfold hammingDist; congr 1; ext i; simp [Pi.add_apply]
  rw [hzy, hy]

/-- Different-$Z$ component splice over $\mathbb{Z}_3$ (Section V of `ISIT_SD_Arxiv.tex`): when two
ternary
components have `hammingDist z z' = 1` and choose `y', x'` so that `z + y = z' + y'` and
`z + 2 • y + x = z' + 2 • y' + x'`, the lifted SDSs `z3SdsLift x y z` and `z3SdsLift x' y' z'`
differ in only the first block `z` and have Hamming distance `3`. -/
theorem hammingDist_z3SdsLift_diff_Z_eq_three {m : ℕ} {x x' y y' z z' : Fin m → ZMod 3}
    (hz : hammingDist z z' = 1) (hy : z + y = z' + y')
    (hx : z + 2 • y + x = z' + 2 • y' + x') :
    hammingDist (z3SdsLift x y z) (z3SdsLift x' y' z') = 3 := by
  rw [hammingDist_z3SdsLift_eq_three_mul, z3SdsV_def, z3SdsV_def, hammingDist_threeBlockWord,
    hy, hx, hammingDist_self, hammingDist_self, add_zero, add_zero, hz]

end SeedSdsAndExample3

end Papers.arxiv_2512_09655
