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

public import Papers.arxiv_2512_09655.ShiftAndPeriod

/-!
# Preliminaries: $\mathrm{CCR}_n$ Enumeration, Power-of-Two SDSs, and $\mathbf{D}^{-2^n}$ Inversion

This module formalizes the enumeration and power-of-two theorems of Section II of Tuvi Etzion,
*"Binary and Non-Binary Self-Dual Sequences and Maximum Period Single-Track Gray Codes"*
(`arXiv:2512.09655v3`, `ISIT_SD_Arxiv.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_09655.ccrSeqCount_mul_eq`, `Papers.arxiv_2512_09655.ccrSeqCount_eq_nat`,
  `Papers.arxiv_2512_09655.ccrSeqCount_eq_rat`: Golomb's enumeration formula for $Z^*(n)$.
- `Papers.arxiv_2512_09655.ccrSeqCount_eq_sum_binarySdsCount`: period decomposition of $Z^*(n)$
  into primitive binary self-dual sequence counts $\mathrm{SD}(d)$ over divisors $d \mid 2n$ with
  $d \nmid n$.
- `Papers.arxiv_2512_09655.diffD_iterate_pow_two`: Freshman's dream identity
  $\mathbf{D}^{2^n} = \mathbf{E}^{2^n} + \mathbf{1}$ over $\mathbb{Z}_2$.
- `Papers.arxiv_2512_09655.mem_recursiveCode_one_add_X_pow_iff_diffD_iterate`,
  `Papers.arxiv_2512_09655.mem_recursiveCode_pow_two_succ_and_not_mem_iff`,
  `Papers.arxiv_2512_09655.mem_recursiveCode_pow_two_succ_and_not_mem_iff_isCcrWord`,
  `Papers.arxiv_2512_09655.diffD_iterate_pow_two_succ_eq_zero_and_ne_zero_iff`,
  `Papers.arxiv_2512_09655.isPrimitiveBinarySds_iff_isCcrWord_pow_two`: characterization of
  primitive binary self-dual sequences of period $2^{n+1}$ via the polynomial
  $(1 + x)^{2^n + 1}$ (`TauCeti.recursiveCode`), $\mathbf{D}^{2^n+1} S = \mathbf{0}$,
  $\mathbf{D}^{2^n} S \neq \mathbf{0}$, and $\mathrm{CCR}_{2^n}$.
- `Papers.arxiv_2512_09655.invDiffDPrefix`, `Papers.arxiv_2512_09655.invDiffD_even_weight`,
  `Papers.arxiv_2512_09655.invDiffD_odd_weight`: even/odd weight $\mathbf{D}^{-1}$ dichotomy.
- `Papers.arxiv_2512_09655.fourBlockWord`, `Papers.arxiv_2512_09655.invDiffPowTwo`,
  `Papers.arxiv_2512_09655.diffD_iterate_pow_two_invDiffPowTwo`,
  `Papers.arxiv_2512_09655.invDiffPowTwo_wordCompl`,
  `Papers.arxiv_2512_09655.card_image_necklace_invDiffPowTwo`: four-block preimage operator
  $\mathbf{D}^{-2^n}[X, Y] = [Z, X+Z, X+Z+Y, Z+Y]$, its $2^{2^n - 1}$ cyclic-sequence count, and
  its specialization to $Y = \bar{X}$.

## Source correspondence

- Theorem 1 (Section II of `ISIT_SD_Arxiv.tex`, Golomb's $Z^*(n)$ formula): `ccrSeqCount_mul_eq`,
  `ccrSeqCount_eq_nat`, `ccrSeqCount_eq_rat`.
- Lemma 1 (Section II of `ISIT_SD_Arxiv.tex`, period decomposition of $Z^*(n)$):
  `ccrSeqCount_eq_sum_binarySdsCount`.
- Theorem 2 (Section II of `ISIT_SD_Arxiv.tex`, polynomial characterization of period-$2^{n+1}$
  SDSs): `mem_recursiveCode_pow_two_succ_and_not_mem_iff`,
  `mem_recursiveCode_pow_two_succ_and_not_mem_iff_isCcrWord`,
  `diffD_iterate_pow_two_succ_eq_zero_and_ne_zero_iff`,
  `isPrimitiveBinarySds_iff_isCcrWord_pow_two`, `ccrSeqCount_pow_two_eq_binarySdsCount`.
- Section II of `ISIT_SD_Arxiv.tex` ($\mathbf{D}^{-1}$ dichotomy): `invDiffD_even_weight`,
  `invDiffD_odd_weight`.
- Section II of `ISIT_SD_Arxiv.tex` ($\mathbf{D}^{-2^n}$ inversion): `invDiffPowTwo`,
  `diffD_iterate_pow_two_invDiffPowTwo`, `invDiffPowTwo_add_eq_shiftE_iterate`,
  `card_image_necklace_invDiffPowTwo`, `invDiffPowTwo_wordCompl`,
  `shiftE_iterate_invDiffPowTwo_wordCompl`.
-/

@[expose] public section

namespace Papers.arxiv_2512_09655

open Finset
open scoped Necklace

/-! ### 1. Theorem 1 (Golomb's $Z^*(n)$ formula) and Lemma 1 ($Z^*(n) = \sum \text{SD}(d)$) -/

section PeriodicRepeatAndEnumeration

/-- Periodic repetition of a length-`d` word `u : Fin d → α` to a length-`N` word `Fin N → α`. -/
def periodicRepeat {α : Type*} {d : ℕ} [NeZero d] (N : ℕ) (u : Fin d → α) : Fin N → α :=
  fun i ↦ u ⟨(i : ℕ) % d, Nat.mod_lt _ (NeZero.pos d)⟩

@[simp, grind =]
theorem periodicRepeat_apply {α : Type*} {d : ℕ} [NeZero d] (N : ℕ) (u : Fin d → α) (i : Fin N) :
    periodicRepeat N u i = u ⟨(i : ℕ) % d, Nat.mod_lt _ (NeZero.pos d)⟩ :=
  rfl

/-- When `d ∣ N` (`0 < N`), `periodicRepeat N` commutes with `shiftE^[r]` for all `r : ℕ`. -/
theorem shiftE_iterate_periodicRepeat {α : Type*} {d N : ℕ} [NeZero d] (hN : 0 < N)
    (hdN : d ∣ N) (r : ℕ) (u : Fin d → α) :
    (shiftE^[r]) (periodicRepeat N u) = periodicRepeat N ((shiftE^[r]) u) := by
  have : NeZero N := ⟨hN.ne'⟩
  ext i
  rw [shiftE_iterate_apply_val, periodicRepeat_apply, periodicRepeat_apply,
    shiftE_iterate_apply_val]
  congr 1; ext; dsimp
  rw [Nat.mod_mod_of_dvd _ hdN, Nat.mod_add_mod]

/-- `periodicRepeat N` commutes with `wordCompl`. -/
theorem wordCompl_periodicRepeat {d N : ℕ} [NeZero d] (u : Fin d → ZMod 2) :
    wordCompl (periodicRepeat N u) = periodicRepeat N (wordCompl u) :=
  rfl

/-- When `d ∣ N` (`0 < N`), `periodicRepeat N` is injective (left-inverted by prefix restriction).
-/
theorem periodicRepeat_injective {α : Type*} {d N : ℕ} [NeZero d] (hN : 0 < N) (hdN : d ∣ N) :
    Function.Injective (periodicRepeat (α := α) (d := d) N) := by
  have hd_le : d ≤ N := Nat.le_of_dvd hN hdN
  intro u v huv
  ext j
  have hj := congrFun huv ⟨(j : ℕ), Nat.lt_of_lt_of_le j.2 hd_le⟩
  simpa only [periodicRepeat_apply, Nat.mod_eq_of_lt j.2] using hj

/-- When `d ∣ N` (`0 < N`), `periodicRepeat N` preserves `seqPeriod`. -/
@[simp]
theorem seqPeriod_periodicRepeat {α : Type*} {d N : ℕ} [NeZero d] (hN : 0 < N) (hdN : d ∣ N)
    (u : Fin d → α) : seqPeriod (periodicRepeat N u) = seqPeriod u := by
  have hd : 0 < d := NeZero.pos d
  apply Nat.dvd_antisymm
  · rw [seqPeriod_dvd_iff hN, shiftE_iterate_periodicRepeat hN hdN,
      shiftE_iterate_seqPeriod]
  · rw [seqPeriod_dvd_iff hd]
    apply periodicRepeat_injective hN hdN
    rw [← shiftE_iterate_periodicRepeat hN hdN, shiftE_iterate_seqPeriod]

/-- When `d ∣ N` (`0 < N`), two words `u v : Fin d → α` define the same necklace iff their periodic
repetitions to length `N` define the same necklace. -/
theorem necklace_mk_periodicRepeat_eq_iff {α : Type*} {d N : ℕ} [NeZero d] (hN : 0 < N)
    (hdN : d ∣ N) {u v : Fin d → α} :
    Necklace.mk (periodicRepeat N u) = Necklace.mk (periodicRepeat N v) ↔
      Necklace.mk u = Necklace.mk v := by
  simp only [necklace_mk_eq_mk_iff_exists_shiftE]
  refine exists_congr fun r ↦ ?_
  rw [shiftE_iterate_periodicRepeat hN hdN, (periodicRepeat_injective hN hdN).eq_iff]

/-- Group action of `Multiplicative (ZMod (2 * n))` (`n ≠ 0`) on
`{s : Fin (2 * n) → ZMod 2 // IsCcrWord s}` by cyclic word rotation. -/
@[instance_reducible]
def ccrWordMulAction (n : ℕ) [NeZero n] :
    MulAction (Multiplicative (ZMod (2 * n))) {s : Fin (2 * n) → ZMod 2 // IsCcrWord s} where
  smul g s := ⟨wordRotate (2 * n) g.toAdd.val s.1, s.2.wordRotate g.toAdd.val⟩
  one_smul s := Subtype.ext (one_smul (Multiplicative (ZMod (2 * n))) s.1)
  mul_smul g₁ g₂ s := Subtype.ext (mul_smul g₁ g₂ s.1)

attribute [local instance] ccrWordMulAction

@[simp]
theorem ccrWordMulAction_ofAdd_smul_val {n : ℕ} [NeZero n] (x : ZMod (2 * n))
    (s : {s : Fin (2 * n) → ZMod 2 // IsCcrWord s}) :
    (Multiplicative.ofAdd x • s).1 = wordRotate (2 * n) x.val s.1 :=
  rfl

/-- Map from the orbit quotient of `{s : Fin (2 * n) → ZMod 2 // IsCcrWord s}` under
`Multiplicative (ZMod (2 * n))` to `CcrSequence n`. -/
def ccrOrbitToSequence (n : ℕ) [NeZero n] :
    MulAction.orbitRel.Quotient (Multiplicative (ZMod (2 * n)))
      {s : Fin (2 * n) → ZMod 2 // IsCcrWord s} → CcrSequence n :=
  Quotient.lift (fun s : {s // IsCcrWord s} ↦ (⟨Necklace.mk s.1, s.2⟩ : CcrSequence n))
    fun a b hab ↦ by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hab
      apply Subtype.ext
      dsimp only
      have hval : wordRotate (2 * n) g.toAdd.val b.1 = a.1 := congrArg Subtype.val hg
      rw [← hval, Necklace.mk_wordRotate]

/-- The orbit quotient of `{s : Fin (2 * n) → ZMod 2 // IsCcrWord s}` under
`Multiplicative (ZMod (2 * n))` is canonically equivalent to `CcrSequence n`. -/
noncomputable def ccrSequenceEquivOrbitQuotient (n : ℕ) [NeZero n] :
    MulAction.orbitRel.Quotient (Multiplicative (ZMod (2 * n)))
      {s : Fin (2 * n) → ZMod 2 // IsCcrWord s} ≃ CcrSequence n := by
  have : NeZero (2 * n) := ⟨by have := NeZero.pos n; omega⟩
  refine Equiv.ofBijective (ccrOrbitToSequence n) ⟨?_, ?_⟩
  · intro q₁ q₂ h
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective q₁
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective q₂
    have hmk : Necklace.mk a.1 = Necklace.mk b.1 := congrArg Subtype.val h
    obtain ⟨k, hk⟩ := Necklace.mk_eq_mk_iff.mp hmk
    obtain ⟨r, hr⟩ := (necklaceSetoid (ZMod 2) (2 * n)).iseqv.symm ⟨k, hk⟩
    apply Quotient.sound
    change MulAction.orbitRel (Multiplicative (ZMod (2 * n)))
      {s : Fin (2 * n) → ZMod 2 // IsCcrWord s} a b
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨Multiplicative.ofAdd (r : ZMod (2 * n)), Subtype.ext ?_⟩
    rw [ccrWordMulAction_ofAdd_smul_val, ZMod.val_natCast, wordRotate_mod, hr]
  · rintro ⟨q, hq⟩
    obtain ⟨s, rfl⟩ := necklace_mk_surjective q
    exact ⟨Quotient.mk _ ⟨s, hq⟩, rfl⟩

private lemma card_fixedBy_ccrWord_eq_zero_of_dvd {n : ℕ} [NeZero n] (hn : 0 < n) {k : ℕ}
    (hdvd : Nat.gcd (2 * n) k ∣ n)
    [Fintype (MulAction.fixedBy {s : Fin (2 * n) → ZMod 2 // IsCcrWord s}
      (Multiplicative.ofAdd (k : ZMod (2 * n))))] :
    Fintype.card (MulAction.fixedBy {s : Fin (2 * n) → ZMod 2 // IsCcrWord s}
      (Multiplicative.ofAdd (k : ZMod (2 * n)))) = 0 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun ⟨⟨s, hs⟩, hfix⟩ ↦ ?_⟩
  have hrot : wordRotate (2 * n) (k : ZMod (2 * n)).val s = s := congrArg Subtype.val hfix
  rw [ZMod.val_natCast, wordRotate_mod, ← shiftE_iterate_eq_self_iff_wordRotate] at hrot
  have hgcd : (shiftE^[Nat.gcd (2 * n) k]) s = s :=
    iterate_gcd_eq_self (shiftE_iterate_self s) hrot
  obtain ⟨q, hq⟩ := hdvd
  have hn_fix : (shiftE^[Nat.gcd (2 * n) k * q]) s = s := iterate_mul_eq_self hgcd q
  rw [← hq, hs] at hn_fix
  exact wordCompl_ne_self (by omega) s hn_fix

private def fixedByCcrWordEquivOfNotDvd {n : ℕ} [NeZero n] (hn : 0 < n) {k : ℕ}
    (hndvd : ¬ Nat.gcd (2 * n) k ∣ n) :
    MulAction.fixedBy {s : Fin (2 * n) → ZMod 2 // IsCcrWord s}
      (Multiplicative.ofAdd (k : ZMod (2 * n))) ≃
      (Fin (Nat.gcd (2 * n) k / 2) → ZMod 2) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  set g := Nat.gcd (2 * n) k
  have hg_dvd : g ∣ 2 * n := Nat.gcd_dvd_left (2 * n) k
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
  have hg_le : g ≤ 2 * n := Nat.le_of_dvd (by omega) hg_dvd
  have hprops := even_and_mod_eq_half_of_dvd_two_mul_of_not_dvd hg_dvd hndvd
  have hg_even : 2 ∣ g := hprops.1
  have hmod : n % g = g / 2 := hprops.2.2
  have hg2 : 2 * (g / 2) = g := Nat.mul_div_cancel' hg_even
  have : NeZero g := ⟨hg_pos.ne'⟩
  have : NeZero (2 * (g / 2)) := ⟨by omega⟩
  refine
    { toFun := fun s j ↦ s.1.1 ⟨(j : ℕ), by have := j.2; omega⟩
      invFun := fun w ↦
        ⟨⟨periodicRepeat (2 * n) (ccrExtend w ∘ finCongr hg2.symm), by
            rw [isCcrWord_iff, shiftE_iterate_periodicRepeat (by omega) hg_dvd,
              wordCompl_periodicRepeat, ← shiftE_iterate_mod n]
            congr 1
            rw [hmod]
            ext j
            have hccr := congrFun (isCcrWord_ccrExtend w) (finCongr hg2.symm j)
            rw [shiftE_iterate_apply_val] at hccr ⊢
            simpa only [Function.comp_apply, finCongr_apply, Fin.val_cast, Fin.cast_mk, hg2,
              wordCompl_apply] using hccr⟩,
          Subtype.ext ?_⟩
      left_inv := fun ⟨⟨s, hs⟩, hfix⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun i ↦ ?_
      right_inv := fun w ↦ funext fun j ↦ ?_ }
  · rw [ccrWordMulAction_ofAdd_smul_val, ZMod.val_natCast, wordRotate_mod,
      ← shiftE_iterate_eq_self_iff_wordRotate, shiftE_iterate_eq_self_iff_mod_gcd]
    intro i
    simp only [periodicRepeat_apply]
    congr 1
    ext
    dsimp only [g]
    rw [Nat.mod_mod]
  · have hrot : wordRotate (2 * n) (k : ZMod (2 * n)).val s = s := congrArg Subtype.val hfix
    rw [ZMod.val_natCast, wordRotate_mod, ← shiftE_iterate_eq_self_iff_wordRotate] at hrot
    have hper := (shiftE_iterate_eq_self_iff_mod_gcd k s).mp hrot
    have himod : (i : ℕ) % g < g := Nat.mod_lt _ hg_pos
    simp only [periodicRepeat_apply, Function.comp_apply, finCongr_apply, ccrExtend_apply,
      Fin.val_cast]
    rw [hper i]
    split_ifs with hlt
    · rfl
    · have hccr := congrFun hs ⟨(i : ℕ) % g - g / 2, by omega⟩
      rw [shiftE_iterate_apply_val, wordCompl_apply] at hccr
      rw [← hccr, hper]
      congr 1; ext; dsimp
      have h1 : (i : ℕ) % g - g / 2 + n = ((i : ℕ) % g - g / 2 + g / 2) + (n - n % g) := by
        omega
      have h2 : g ∣ n - n % g := Nat.dvd_sub_mod n
      obtain ⟨q, hq⟩ := h2
      rw [Nat.mod_mod_of_dvd _ hg_dvd, h1, hq,
        show (i : ℕ) % g - g / 2 + g / 2 = (i : ℕ) % g by omega,
        Nat.add_mul_mod_self_left, Nat.mod_mod]
  · have hj_lt : (j : ℕ) < g := by have := j.2; omega
    simp only [periodicRepeat_apply, Function.comp_apply, finCongr_apply, ccrExtend_apply,
      Fin.val_cast, Nat.mod_eq_of_lt hj_lt, j.2, ↓reduceDIte, Fin.eta]

/-- Bijection between divisors `g ∣ 2 * n` with `¬ (g ∣ n)` and odd divisors `d ∣ n`, sending
`g ↦ (2 * n) / g` with inverse `d ↦ 2 * (n / d)`. -/
theorem sum_divisors_two_mul_not_dvd_eq_sum_odd_divisors {β : Type*} [AddCommMonoid β]
    {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ → β) :
    (∑ g ∈ (2 * n).divisors.filter (fun g ↦ ¬ g ∣ n), f ((2 * n) / g) (g / 2)) =
      ∑ d ∈ n.divisors.filter Odd, f d (n / d) := by
  refine Finset.sum_bij (fun g _ ↦ (2 * n) / g) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter, Nat.mem_divisors] at hg
    rw [Finset.mem_filter, Nat.mem_divisors]
    have hprops := even_and_mod_eq_half_of_dvd_two_mul_of_not_dvd hg.1.1 hg.2
    have hg_even : 2 ∣ g := hprops.1
    have hg2_dvd : g / 2 ∣ n := hprops.2.1
    have hg2_eq : 2 * (g / 2) = g := Nat.mul_div_cancel' hg_even
    obtain ⟨d, hd⟩ := hg2_dvd
    have h2n : 2 * n = g * d := by
      calc
        2 * n = 2 * ((g / 2) * d) := by rw [← hd]
        _ = (2 * (g / 2)) * d := by ring
        _ = g * d := by rw [hg2_eq]
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg.1.1 (by omega)
    have hdiv : (2 * n) / g = d := by rw [h2n, Nat.mul_div_cancel_left d hg_pos]
    rw [hdiv]
    refine ⟨⟨⟨g / 2, by rw [hd, mul_comm]⟩, hn.ne'⟩, ?_⟩
    rw [Nat.odd_iff]
    by_contra hd_even
    have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨k, rfl⟩ := hd2
    have hnk : n = g * k := by
      calc
        n = (g / 2) * (2 * k) := hd
        _ = (2 * (g / 2)) * k := by ring
        _ = g * k := by rw [hg2_eq]
    exact hg.2 ⟨k, hnk⟩
  · intro g₁ hg₁ g₂ hg₂ heq
    rw [Finset.mem_filter, Nat.mem_divisors] at hg₁ hg₂
    have h1 := Nat.div_mul_cancel hg₁.1.1
    have h2 := Nat.div_mul_cancel hg₂.1.1
    have hpos : 0 < (2 * n) / g₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hg₁.1.1)
      (Nat.pos_of_dvd_of_pos hg₁.1.1 (by omega))
    nlinarith
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 hn
    have hnd : (n / d) * d = n := Nat.div_mul_cancel hd.1.1
    have h2nd : 2 * (n / d) * d = 2 * n := by
      calc
        2 * (n / d) * d = 2 * ((n / d) * d) := by ring
        _ = 2 * n := by rw [hnd]
    refine ⟨2 * (n / d), Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨d, h2nd.symm⟩, by omega⟩, ?_⟩, ?_⟩
    · rintro ⟨k, hk⟩
      obtain ⟨m, rfl⟩ := hd.2
      have hnd_pos : 0 < n / (2 * m + 1) := Nat.div_pos (Nat.le_of_dvd hn hd.1.1) hd_pos
      have : 2 * k = 2 * m + 1 := by nlinarith
      omega
    · have hnd_pos : 0 < 2 * (n / d) := by
        have : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd.1.1) hd_pos
        omega
      rw [← h2nd, Nat.mul_div_cancel_left d hnd_pos]
  · intro g hg
    rw [Finset.mem_filter, Nat.mem_divisors] at hg
    have hprops := even_and_mod_eq_half_of_dvd_two_mul_of_not_dvd hg.1.1 hg.2
    have hg2 : 2 * (g / 2) = g := Nat.mul_div_cancel' hprops.1
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg.1.1 (by omega)
    have hdiv_pos : 0 < (2 * n) / g :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hg.1.1) hg_pos
    have hmul : g * ((2 * n) / g) = 2 * n := Nat.mul_div_cancel' hg.1.1
    have h2n_eq : 2 * ((g / 2) * ((2 * n) / g)) = 2 * n := by
      calc
        2 * ((g / 2) * ((2 * n) / g)) = (2 * (g / 2)) * ((2 * n) / g) := by ring
        _ = g * ((2 * n) / g) := by rw [hg2]
        _ = 2 * n := hmul
    have hn_eq : (g / 2) * ((2 * n) / g) = n := by omega
    have hquot : n / ((2 * n) / g) = g / 2 := by
      rw [← Nat.mul_div_cancel (g / 2) hdiv_pos, hn_eq]
    rw [hquot]

/-- Multiplicative form of Golomb's enumeration formula for $\mathrm{CCR}_n$: for every `0 < n`,
$$Z^*(n) \cdot (2n) = \sum_{\substack{d \mid n \\ d \text{ odd}}} \phi(d) \cdot 2^{n / d}.$$ -/
theorem ccrSeqCount_mul_eq {n : ℕ} (hn : 0 < n) :
    ccrSeqCount n * (2 * n) =
      ∑ d ∈ n.divisors.filter Odd, Nat.totient d * 2 ^ (n / d) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have h2n : 0 < 2 * n := by omega
  have : NeZero (2 * n) := ⟨h2n.ne'⟩
  let G := Multiplicative (ZMod (2 * n))
  let X := {s : Fin (2 * n) → ZMod 2 // IsCcrWord s}
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) (X := X)
  have horb : Fintype.card (MulAction.orbitRel.Quotient G X) = ccrSeqCount n :=
    Fintype.card_congr (ccrSequenceEquivOrbitQuotient n)
  have hgrp : Fintype.card G = 2 * n := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card (2 * n)]
  rw [horb, hgrp] at hburn
  rw [← hburn]
  have hsum_Icc :
      (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
        ∑ k ∈ Finset.Icc 1 (2 * n),
          Fintype.card (MulAction.fixedBy X (Multiplicative.ofAdd (k : ZMod (2 * n)))) := by
    rw [← Multiplicative.ofAdd.sum_comp]
    refine Finset.sum_bij (fun (x : ZMod (2 * n)) _ ↦ if x.val = 0 then 2 * n else x.val)
      ?_ ?_ ?_ ?_
    · intro x _
      rw [Finset.mem_Icc]
      split_ifs with hx0
      · exact ⟨h2n, le_rfl⟩
      · exact ⟨Nat.pos_of_ne_zero hx0, (ZMod.val_lt x).le⟩
    · intro x₁ _ x₂ _ heq
      have hlt₁ := ZMod.val_lt x₁
      have hlt₂ := ZMod.val_lt x₂
      apply ZMod.val_injective (2 * n)
      split_ifs at heq <;> omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rcases eq_or_lt_of_le hk.2 with rfl | hlt
      · exact ⟨(0 : ZMod (2 * n)), Finset.mem_univ _, by simp⟩
      · refine ⟨(k : ZMod (2 * n)), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hlt]
        have hne : k ≠ 0 := by omega
        simp [hne]
    · intro x _
      split_ifs with hx0
      · have hx : x = 0 := ZMod.val_injective (2 * n) (by simpa [ZMod.val_zero] using hx0)
        rw [hx, ZMod.natCast_self]
      · rw [ZMod.natCast_zmod_val]
  rw [hsum_Icc]
  have hcard_k : ∀ k ∈ Finset.Icc 1 (2 * n),
      Fintype.card (MulAction.fixedBy X (Multiplicative.ofAdd (k : ZMod (2 * n)))) =
        if Nat.gcd (2 * n) k ∣ n then 0 else 2 ^ (Nat.gcd (2 * n) k / 2) := by
    intro k _
    split_ifs with hdvd
    · exact card_fixedBy_ccrWord_eq_zero_of_dvd hn hdvd
    · rw [Fintype.card_congr (fixedByCcrWordEquivOfNotDvd hn hdvd), Fintype.card_fun,
        ZMod.card 2, Fintype.card_fin]
  rw [Finset.sum_congr rfl hcard_k]
  have hmaps : ∀ k ∈ Finset.Icc 1 (2 * n), Nat.gcd (2 * n) k ∈ (2 * n).divisors :=
    fun k _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left (2 * n) k, h2n.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ g ∈ (2 * n).divisors,
      (∑ k ∈ (Finset.Icc 1 (2 * n)).filter (fun k ↦ Nat.gcd (2 * n) k = g),
          (if Nat.gcd (2 * n) k ∣ n then 0 else 2 ^ (Nat.gcd (2 * n) k / 2))) =
        if ¬ g ∣ n then Nat.totient ((2 * n) / g) * 2 ^ (g / 2) else 0 := by
    intro g hg
    by_cases hgn : g ∣ n
    · simp only [hgn, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2]
      simp [hgn]
    · simp only [hgn, not_false_eq_true, ↓reduceIte]
      calc
        (∑ k ∈ (Finset.Icc 1 (2 * n)).filter (fun k ↦ Nat.gcd (2 * n) k = g),
            (if Nat.gcd (2 * n) k ∣ n then 0 else 2 ^ (Nat.gcd (2 * n) k / 2)))
            = ∑ _k ∈ (Finset.Icc 1 (2 * n)).filter (fun k ↦ Nat.gcd (2 * n) k = g),
                2 ^ (g / 2) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [(Finset.mem_filter.mp hk).2]
              simp [hgn]
        _ = ((Finset.Icc 1 (2 * n)).filter (fun k ↦ Nat.gcd (2 * n) k = g)).card *
              2 ^ (g / 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = Nat.totient ((2 * n) / g) * 2 ^ (g / 2) := by
              rw [Nat.card_filter_Icc_gcd_eq_totient h2n (Nat.dvd_of_mem_divisors hg)]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter]
  exact sum_divisors_two_mul_not_dvd_eq_sum_odd_divisors
    hn (fun d m ↦ Nat.totient d * 2 ^ m)

/-- Exact natural-number division form of Golomb's enumeration formula for $\mathrm{CCR}_n$:
for every `0 < n`,
$$Z^*(n) = \left(\sum_{\substack{d \mid n \\ d \text{ odd}}} \phi(d) \cdot 2^{n / d}\right)
  / (2n).$$ -/
theorem ccrSeqCount_eq_nat {n : ℕ} (hn : 0 < n) :
    ccrSeqCount n =
      (∑ d ∈ n.divisors.filter Odd, Nat.totient d * 2 ^ (n / d)) / (2 * n) := by
  have h2n : 0 < 2 * n := by omega
  rw [← ccrSeqCount_mul_eq hn, Nat.mul_div_cancel _ h2n]

/-- Rational division form of Golomb's enumeration formula for $\mathrm{CCR}_n$: for every `0 < n`,
$$Z^*(n) = \frac{1}{2n} \sum_{\substack{d \mid n \\ d \text{ odd}}} \phi(d) \cdot 2^{n / d}.$$ -/
theorem ccrSeqCount_eq_rat {n : ℕ} (hn : 0 < n) :
    (ccrSeqCount n : ℚ) =
      (1 / (2 * (n : ℚ))) *
        ∑ d ∈ n.divisors.filter Odd, (Nat.totient d : ℚ) * (2 : ℚ) ^ (n / d) := by
  have h := congrArg (Nat.cast (R := ℚ)) (ccrSeqCount_mul_eq hn)
  push_cast at h
  have h2n0 : (2 * (n : ℚ)) ≠ 0 := by positivity
  rw [one_div, ← h, mul_comm, mul_assoc, mul_inv_cancel₀ h2n0, mul_one]

/-- Well-defined minimal shift period on `Necklace α k`. -/
noncomputable def necklaceSeqPeriod {α : Type*} {k : ℕ} (q : Necklace α k) : ℕ :=
  Quotient.liftOn q seqPeriod fun _ _ ⟨r, hr⟩ ↦ by
    rw [← hr, seqPeriod_wordRotate]

@[simp, grind =]
theorem necklaceSeqPeriod_mk {α : Type*} {k : ℕ} (s : Fin k → α) :
    necklaceSeqPeriod (Necklace.mk s) = seqPeriod s :=
  rfl

/-- For `0 < n`, every `s : Fin (2 * n) → ZMod 2` satisfying `IsCcrWord s` has minimal period
`seqPeriod s` dividing `2 * n` and not dividing `n`. -/
theorem IsCcrWord.seqPeriod_mem_divisors_filter_not_dvd {n : ℕ} (hn : 0 < n)
    {s : Fin (2 * n) → ZMod 2} (hs : IsCcrWord s) :
    seqPeriod s ∈ (2 * n).divisors.filter (fun d ↦ ¬ d ∣ n) := by
  have hper := seqPeriod_dvd_two_mul_and_not_dvd_of_eq_wordCompl (by omega) hs
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hper.1, by omega⟩, hper.2⟩

/-- Lift of `periodicRepeat N` to necklaces `Necklace α d → Necklace α N` when `d ∣ N` (`0 < N`). -/
def necklacePeriodicRepeat {α : Type*} {d : ℕ} [NeZero d] {N : ℕ} (hN : 0 < N) (hdN : d ∣ N)
    (q : Necklace α d) : Necklace α N :=
  Quotient.liftOn q (fun u ↦ Necklace.mk (periodicRepeat N u)) fun u v ⟨r, hr⟩ ↦ by
    rw [← hr, (necklace_mk_periodicRepeat_eq_iff hN hdN).mpr (Necklace.mk_wordRotate d r u)]

@[simp, grind =]
theorem necklacePeriodicRepeat_mk {α : Type*} {d : ℕ} [NeZero d] {N : ℕ} (hN : 0 < N)
    (hdN : d ∣ N) (u : Fin d → α) :
    necklacePeriodicRepeat hN hdN (Necklace.mk u) = Necklace.mk (periodicRepeat N u) :=
  rfl

/-- `necklacePeriodicRepeat` is injective when `d ∣ N` (`0 < N`). -/
theorem necklacePeriodicRepeat_injective {α : Type*} {d : ℕ} [NeZero d] {N : ℕ} (hN : 0 < N)
    (hdN : d ∣ N) : Function.Injective (necklacePeriodicRepeat (α := α) (d := d) hN hdN) := by
  intro q₁ q₂
  obtain ⟨u, rfl⟩ := necklace_mk_surjective q₁
  obtain ⟨v, rfl⟩ := necklace_mk_surjective q₂
  exact (necklace_mk_periodicRepeat_eq_iff hN hdN).mp

/-- When `0 < n`, `d ∣ 2 * n`, and `¬ (d ∣ n)`, periodic repetition gives a bijection between
`PrimitiveBinarySdsNecklace d` and the period-`d` fiber of `CcrSequence n`. -/
noncomputable def primitiveBinarySdsNecklaceEquivCcrFiber {n d : ℕ} (hn : 0 < n)
    (hd_dvd : d ∣ 2 * n) (hd_ndvd : ¬ d ∣ n) :
    PrimitiveBinarySdsNecklace d ≃ {q : CcrSequence n // necklaceSeqPeriod q.1 = d} := by
  have h2n : 0 < 2 * n := by omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd h2n
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero (2 * n) := ⟨h2n.ne'⟩
  have hprops := even_and_mod_eq_half_of_dvd_two_mul_of_not_dvd hd_dvd hd_ndvd
  have hmod : n % d = d / 2 := hprops.2.2
  have hccr_iff : ∀ u : Fin d → ZMod 2,
      IsCcrWord (periodicRepeat (2 * n) u) ↔ (shiftE^[d / 2]) u = wordCompl u := fun u ↦ by
    rw [isCcrWord_iff, shiftE_iterate_periodicRepeat h2n hd_dvd, wordCompl_periodicRepeat,
      (periodicRepeat_injective h2n hd_dvd).eq_iff, ← shiftE_iterate_mod n u, hmod]
  refine Equiv.ofBijective
    (fun q : PrimitiveBinarySdsNecklace d ↦
      ⟨⟨necklacePeriodicRepeat h2n hd_dvd q.1, by
          rcases q with ⟨q, hq⟩
          obtain ⟨u, rfl⟩ := necklace_mk_surjective q
          exact (hccr_iff u).mpr hq.2⟩,
        by
          rcases q with ⟨q, hq⟩
          obtain ⟨u, rfl⟩ := necklace_mk_surjective q
          dsimp only
          rw [necklacePeriodicRepeat_mk, necklaceSeqPeriod_mk,
            seqPeriod_periodicRepeat h2n hd_dvd, hq.1]⟩)
    ⟨?_, ?_⟩
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
    have hrep : necklacePeriodicRepeat h2n hd_dvd q₁ = necklacePeriodicRepeat h2n hd_dvd q₂ :=
      congrArg (fun x : {q : CcrSequence n // necklaceSeqPeriod q.1 = d} ↦ x.1.1) h
    exact Subtype.ext (necklacePeriodicRepeat_injective h2n hd_dvd hrep)
  · rintro ⟨⟨q, hq⟩, hper⟩
    obtain ⟨s, rfl⟩ := necklace_mk_surjective q
    dsimp only at hper
    rw [necklaceSeqPeriod_mk] at hper
    let u : Fin d → ZMod 2 :=
      fun j ↦ s ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_dvd h2n hd_dvd)⟩
    have hrep : periodicRepeat (2 * n) u = s := by
      have hfix : (shiftE^[d]) s = s := by
        rw [← hper]; exact shiftE_iterate_seqPeriod s
      have hmod_s := (shiftE_iterate_eq_self_iff_mod_gcd d s).mp hfix
      ext i
      rw [periodicRepeat_apply, hmod_s i]
      dsimp only [u]
      congr 1; ext; dsimp; rw [Nat.gcd_eq_right hd_dvd]
    have hu_sds : IsPrimitiveBinarySds u := by
      refine ⟨?_, ?_⟩
      · rw [hasFullPeriod_iff, ← seqPeriod_periodicRepeat h2n hd_dvd, hrep, hper]
      · rw [← hccr_iff, hrep]; exact hq
    refine ⟨⟨Necklace.mk u, hu_sds⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    rw [necklacePeriodicRepeat_mk, hrep]

/-- Period decomposition of the $\mathrm{CCR}_n$ sequence count $Z^*(n)$ into primitive binary
self-dual sequence counts $\mathrm{SD}(d)$ over divisors $d \mid 2n$ with $d \nmid n$:
$$Z^*(n) = \sum_{\substack{d \mid 2n \\ d \nmid n}} \mathrm{SD}(d).$$ -/
theorem ccrSeqCount_eq_sum_binarySdsCount {n : ℕ} (hn : 0 < n) :
    ccrSeqCount n =
      ∑ d ∈ (2 * n).divisors.filter (fun d ↦ ¬ d ∣ n), binarySdsCount d := by
  classical
  rw [ccrSeqCount_def]
  have hmaps : ∀ q ∈ (Finset.univ : Finset (CcrSequence n)),
      necklaceSeqPeriod q.1 ∈ (2 * n).divisors.filter (fun d ↦ ¬ d ∣ n) := by
    rintro ⟨q, hq⟩ _
    obtain ⟨s, rfl⟩ := necklace_mk_surjective q
    exact hq.seqPeriod_mem_divisors_filter_not_dvd hn
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  rw [binarySdsCount_def,
    Fintype.card_congr (primitiveBinarySdsNecklaceEquivCcrFiber hn hd.1.1 hd.2),
    Fintype.card_subtype]

end PeriodicRepeatAndEnumeration

/-! ### 2. Power-of-two self-dual sequences and $\mathbf{D}^{-2^n}$ 4-block inversion -/

section PowerOfTwoAndInversion

/-- `shiftE^[r]` is additive: `(shiftE^[r]) (u + v) = (shiftE^[r]) u + (shiftE^[r]) v`. -/
theorem shiftE_iterate_add {R : Type*} [Add R] {k : ℕ} (r : ℕ) (u v : Fin k → R) :
    (shiftE^[r]) (u + v) = (shiftE^[r]) u + (shiftE^[r]) v := by
  ext i
  simp only [Pi.add_apply, shiftE_iterate_apply]

/-- Freshman's dream for $\mathbf{D} = \mathbf{E} - \mathbf{1}$ over $\mathbb{Z}_2$:
for every `n : ℕ` and `s : Fin k → ZMod 2`,
$\mathbf{D}^{2^n} S = (\mathbf{E}^{2^n} + \mathbf{1}) S$. -/
theorem diffD_iterate_pow_two (n : ℕ) {k : ℕ} (s : Fin k → ZMod 2) :
    (diffD^[2 ^ n]) s = (shiftE^[2 ^ n]) s + s := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero, Function.iterate_one, Function.iterate_one, diffD_eq_shiftE_add]
  | succ n ih =>
    rw [pow_succ', two_mul, Function.iterate_add_apply, ih, ih, shiftE_iterate_add,
      ← Function.iterate_add_apply]
    ext i
    simp only [Pi.add_apply]
    have hid : ∀ a b c : ZMod 2, (a + b) + (b + c) = a + c := by decide
    exact hid _ _ _

/-- Over `ZMod 2` (`0 < k`), `diffD u = 0 ∧ u ≠ 0` if and only if `u = constWord k 1`. -/
theorem diffD_eq_zero_and_ne_zero_iff_eq_constWord_one {k : ℕ} (hk : 0 < k)
    (u : Fin k → ZMod 2) : (diffD u = 0 ∧ u ≠ 0) ↔ u = constWord k 1 := by
  rw [diffD_eq_zero_iff_eq_constWord hk]
  constructor
  · rintro ⟨hu, hne⟩
    have hc : u ⟨0, hk⟩ = 0 ∨ u ⟨0, hk⟩ = 1 := by
      generalize u ⟨0, hk⟩ = c
      revert c; decide
    rcases hc with h0 | h1
    · exfalso
      apply hne
      rw [hu, h0]
      rfl
    · rw [hu, h1]
  · rintro rfl
    refine ⟨rfl, fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hk⟩)⟩

/-- A binary sequence `s : Fin (2 * 2 ^ n) → ZMod 2` of length $2^{n+1}$ is annihilated by
$\mathbf{D}^{2^n + 1}$ and not by $\mathbf{D}^{2^n}$ if and only if it is generated by
$\mathrm{CCR}_{2^n}$ (`IsCcrWord s`). -/
theorem diffD_iterate_pow_two_succ_eq_zero_and_ne_zero_iff (n : ℕ)
    (s : Fin (2 * 2 ^ n) → ZMod 2) :
    ((diffD^[2 ^ n + 1]) s = 0 ∧ (diffD^[2 ^ n]) s ≠ 0) ↔ IsCcrWord s := by
  have hk : 0 < 2 * 2 ^ n := by positivity
  rw [Function.iterate_succ_apply', diffD_eq_zero_and_ne_zero_iff_eq_constWord_one hk,
    diffD_iterate_pow_two, isCcrWord_iff, wordCompl_def]
  constructor
  · intro h
    calc
      (shiftE^[2 ^ n]) s = ((shiftE^[2 ^ n]) s + s) + s := by
        rw [add_assoc, pi_zmod_two_add_self, add_zero]
      _ = s + constWord (2 * 2 ^ n) 1 := by rw [h, add_comm]
  · intro h
    rw [h, add_comm s, add_assoc, pi_zmod_two_add_self, add_zero]

/-- Every sequence generated by $\mathrm{CCR}_{2^n}$ automatically has full minimal period
$2 \cdot 2^n = 2^{n+1}$. -/
theorem hasFullPeriod_of_isCcrWord_pow_two (n : ℕ) {s : Fin (2 * 2 ^ n) → ZMod 2}
    (hs : IsCcrWord s) : HasFullPeriod s := by
  rw [hasFullPeriod_iff]
  have hmem := hs.seqPeriod_mem_divisors_filter_not_dvd (by positivity)
  rw [Finset.mem_filter, Nat.mem_divisors] at hmem
  have hdvd : seqPeriod s ∣ 2 ^ (n + 1) := by
    rw [pow_succ']
    exact hmem.1.1
  have hndvd : ¬ seqPeriod s ∣ 2 ^ n := hmem.2
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rw [hj_eq] at hndvd ⊢
  have hjn : j = n + 1 := by
    by_contra hne
    have hj_le_n : j ≤ n := by omega
    exact hndvd (pow_dvd_pow 2 hj_le_n)
  rw [hjn, pow_succ']

/-- On length $2 \cdot 2^n = 2^{n+1}$, primitive binary self-dual sequences of period $2^{n+1}$
coincide with sequences generated by $\mathrm{CCR}_{2^n}$. -/
theorem isPrimitiveBinarySds_iff_isCcrWord_pow_two (n : ℕ) (s : Fin (2 * 2 ^ n) → ZMod 2) :
    IsPrimitiveBinarySds s ↔ IsCcrWord s := by
  rw [isPrimitiveBinarySds_iff, Nat.mul_div_right _ (by decide), ← isCcrWord_iff]
  exact ⟨And.right, fun hs ↦ ⟨hasFullPeriod_of_isCcrWord_pow_two n hs, hs⟩⟩

/-- For $n \ge 0$, the number of sequences generated by $\mathrm{CCR}_{2^n}$ equals the number of
primitive binary self-dual sequences of period $2 \cdot 2^n$:
$Z^*(2^n) = \mathrm{SD}(2 \cdot 2^n)$. -/
theorem ccrSeqCount_pow_two_eq_binarySdsCount (n : ℕ) :
    ccrSeqCount (2 ^ n) = binarySdsCount (2 * 2 ^ n) := by
  rw [ccrSeqCount_def, binarySdsCount_def]
  refine Fintype.card_congr
    { toFun := fun q ↦ ⟨q.1, by
        rcases q with ⟨q, hq⟩
        obtain ⟨s, rfl⟩ := necklace_mk_surjective q
        exact (isPrimitiveBinarySds_iff_isCcrWord_pow_two n s).mpr hq⟩
      invFun := fun q ↦ ⟨q.1, by
        rcases q with ⟨q, hq⟩
        obtain ⟨s, rfl⟩ := necklace_mk_surjective q
        exact (isPrimitiveBinarySds_iff_isCcrWord_pow_two n s).mp hq⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma codewordToPoly_add_cyclicShift_sub {N : ℕ} [NeZero N] (v : Fin N → ZMod 2) :
    (Polynomial.X ^ N - 1 : Polynomial (ZMod 2)) ∣
      (TauCeti.codewordToPoly (v + TauCeti.cyclicShift (ZMod 2) N v) -
        (1 + Polynomial.X) * TauCeti.codewordToPoly v) := by
  rw [map_add, TauCeti.codewordToPoly_cyclicShift]
  refine ⟨-Polynomial.C (v ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩), ?_⟩
  ring

private lemma codewordToPoly_iterate_add_cyclicShift_sub {N : ℕ} [NeZero N] (k : ℕ)
    (s : Fin N → ZMod 2) :
    (Polynomial.X ^ N - 1 : Polynomial (ZMod 2)) ∣
      (TauCeti.codewordToPoly (((fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v)^[k]) s) -
        (1 + Polynomial.X) ^ k * TauCeti.codewordToPoly s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have h1 := codewordToPoly_add_cyclicShift_sub
      (((fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v)^[k]) s)
    have h2 : (Polynomial.X ^ N - 1 : Polynomial (ZMod 2)) ∣
        (1 + Polynomial.X) *
          (TauCeti.codewordToPoly (((fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v)^[k]) s) -
            (1 + Polynomial.X) ^ k * TauCeti.codewordToPoly s) :=
      dvd_mul_of_dvd_right ih _
    have hsum := dvd_add h1 h2
    have hid :
        TauCeti.codewordToPoly
            (((fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v)^[k]) s +
              TauCeti.cyclicShift (ZMod 2) N
                (((fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v)^[k]) s)) -
          (1 + Polynomial.X) * (1 + Polynomial.X) ^ k * TauCeti.codewordToPoly s =
        (TauCeti.codewordToPoly
            (((fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v)^[k]) s +
              TauCeti.cyclicShift (ZMod 2) N
                (((fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v)^[k]) s)) -
          (1 + Polynomial.X) *
            TauCeti.codewordToPoly (((fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v)^[k]) s)) +
        (1 + Polynomial.X) *
          (TauCeti.codewordToPoly (((fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v)^[k]) s) -
            (1 + Polynomial.X) ^ k * TauCeti.codewordToPoly s) := by ring
    rwa [mul_assoc, ← mul_assoc (1 + Polynomial.X), hid]

private lemma shiftE_iterate_add_cyclicShift {N : ℕ} (k : ℕ) (s : Fin N → ZMod 2) :
    (shiftE^[k]) (((fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v)^[k]) s) = (diffD^[k]) s := by
  have hstep : ∀ v : Fin N → ZMod 2,
      shiftE (v + TauCeti.cyclicShift (ZMod 2) N v) = diffD v := by
    intro v
    ext i
    rw [shiftE_apply, Pi.add_apply, TauCeti.cyclicShift_apply, Equiv.symm_apply_apply,
      diffD_eq_shiftE_add, Pi.add_apply, shiftE_apply]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' (f := fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v),
      Function.iterate_succ_apply (f := shiftE), hstep, ← diffD_shiftE_iterate, ih,
      ← Function.iterate_succ_apply' (f := diffD)]

/-- Over `ZMod 2` (`[NeZero N]`), a cyclic sequence `s : Fin N → ZMod 2` is generated by the
polynomial $(1 + X)^k$ (`s ∈ TauCeti.recursiveCode N ((1 + Polynomial.X) ^ k)`) if and only if
$\mathbf{D}^k s = \mathbf{0}$. -/
theorem mem_recursiveCode_one_add_X_pow_iff_diffD_iterate {N : ℕ} [NeZero N] (k : ℕ)
    (s : Fin N → ZMod 2) :
    s ∈ TauCeti.recursiveCode N ((1 + Polynomial.X) ^ k) ↔ (diffD^[k]) s = 0 := by
  rw [TauCeti.mem_recursiveCode_iff_dvd_mul, mul_comm]
  have hsub := codewordToPoly_iterate_add_cyclicShift_sub k s
  have hdvd_iff :
      (Polynomial.X ^ N - 1 : Polynomial (ZMod 2)) ∣
          (1 + Polynomial.X) ^ k * TauCeti.codewordToPoly s ↔
        (Polynomial.X ^ N - 1 : Polynomial (ZMod 2)) ∣
          TauCeti.codewordToPoly
            (((fun v ↦ v + TauCeti.cyclicShift (ZMod 2) N v)^[k]) s) := by
    constructor
    · intro h
      have hadd := dvd_add hsub h
      simpa only [sub_add_cancel] using hadd
    · intro h
      have hdiff := dvd_sub h hsub
      simpa only [sub_sub_cancel] using hdiff
  rw [hdvd_iff, ← TauCeti.mem_cyclicCodeOfGenPoly,
    TauCeti.cyclicCodeOfGenPoly_X_pow_sub_one, Submodule.mem_bot]
  constructor
  · intro h
    rw [← shiftE_iterate_add_cyclicShift k s, h]
    exact shiftE_iterate_constWord k N 0
  · intro h
    apply (shiftE_iterate_bijective k).injective
    rw [shiftE_iterate_add_cyclicShift k s, h]
    exact (shiftE_iterate_constWord k N 0).symm

/-- Theorem 2 (Section II of `ISIT_SD_Arxiv.tex`, $\mathrm{CCR}_{2^n}$ characterization): a binary
sequence `s : Fin (2 * 2 ^ n) → ZMod 2` of length $2^{n+1}$ is generated by the polynomial
$(1 + X)^{2^n + 1}$ and not by $(1 + X)^{2^n}$ if and only if it is generated by
$\mathrm{CCR}_{2^n}$ (`IsCcrWord s`). -/
theorem mem_recursiveCode_pow_two_succ_and_not_mem_iff_isCcrWord (n : ℕ)
    (s : Fin (2 * 2 ^ n) → ZMod 2) :
    (s ∈ TauCeti.recursiveCode (2 * 2 ^ n) ((1 + Polynomial.X) ^ (2 ^ n + 1)) ∧
      s ∉ TauCeti.recursiveCode (2 * 2 ^ n) ((1 + Polynomial.X) ^ (2 ^ n))) ↔
      IsCcrWord s := by
  have : NeZero (2 * 2 ^ n) := ⟨by positivity⟩
  rw [mem_recursiveCode_one_add_X_pow_iff_diffD_iterate,
    mem_recursiveCode_one_add_X_pow_iff_diffD_iterate]
  exact diffD_iterate_pow_two_succ_eq_zero_and_ne_zero_iff n s

/-- Theorem 2 (Section II of `ISIT_SD_Arxiv.tex`, primitive SDS characterization): the sequences of
length $2^{n+1}$ generated by $(1 + X)^{2^n + 1}$ and not by $(1 + X)^{2^n}$ are precisely all
primitive binary self-dual sequences of period $2^{n+1}$. -/
theorem mem_recursiveCode_pow_two_succ_and_not_mem_iff (n : ℕ)
    (s : Fin (2 * 2 ^ n) → ZMod 2) :
    (s ∈ TauCeti.recursiveCode (2 * 2 ^ n) ((1 + Polynomial.X) ^ (2 ^ n + 1)) ∧
      s ∉ TauCeti.recursiveCode (2 * 2 ^ n) ((1 + Polynomial.X) ^ (2 ^ n))) ↔
      IsPrimitiveBinarySds s :=
  (mem_recursiveCode_pow_two_succ_and_not_mem_iff_isCcrWord n s).trans
    (isPrimitiveBinarySds_iff_isCcrWord_pow_two n s).symm

/-- Concatenation `[w₀, w₁, w₂, w₃]` of four length-`m` blocks into a word of length `4 * m`. -/
def fourBlockWord {α : Type*} {m : ℕ} (w₀ w₁ w₂ w₃ : Fin m → α) : Fin (4 * m) → α :=
  fun (i : Fin (4 * m)) ↦
    if h₀ : i.1 < m then w₀ ⟨i.1, h₀⟩
    else if h₁ : i.1 < 2 * m then w₁ ⟨i.1 - m, by omega⟩
    else if h₂ : i.1 < 3 * m then w₂ ⟨i.1 - 2 * m, by omega⟩
    else w₃ ⟨i.1 - 3 * m, by omega⟩

@[simp, grind =]
theorem fourBlockWord_apply {α : Type*} {m : ℕ} (w₀ w₁ w₂ w₃ : Fin m → α) (i : Fin (4 * m)) :
    fourBlockWord w₀ w₁ w₂ w₃ i =
      if h₀ : i.1 < m then w₀ ⟨i.1, h₀⟩
      else if h₁ : i.1 < 2 * m then w₁ ⟨i.1 - m, by omega⟩
      else if h₂ : i.1 < 3 * m then w₂ ⟨i.1 - 2 * m, by omega⟩
      else w₃ ⟨i.1 - 3 * m, by omega⟩ :=
  rfl

/-- Shifting `fourBlockWord w₀ w₁ w₂ w₃` by `m` steps cyclically permutes the four blocks to
`fourBlockWord w₁ w₂ w₃ w₀`. -/
theorem shiftE_iterate_fourBlockWord {α : Type*} {m : ℕ} (w₀ w₁ w₂ w₃ : Fin m → α) :
    (shiftE^[m]) (fourBlockWord w₀ w₁ w₂ w₃) = fourBlockWord w₁ w₂ w₃ w₀ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  · have : NeZero (4 * m) := ⟨by omega⟩
    ext i
    rw [shiftE_iterate_apply_val]
    dsimp only [fourBlockWord]
    by_cases h₀ : i.1 < m
    · have hmod : (i.1 + m) % (4 * m) = i.1 + m := Nat.mod_eq_of_lt (by omega)
      have hn₀ : ¬ (i.1 + m) % (4 * m) < m := by omega
      have h₁ : (i.1 + m) % (4 * m) < 2 * m := by omega
      simp only [h₀, hn₀, h₁, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · by_cases h₁ : i.1 < 2 * m
      · have hmod : (i.1 + m) % (4 * m) = i.1 + m := Nat.mod_eq_of_lt (by omega)
        have hn₀ : ¬ (i.1 + m) % (4 * m) < m := by omega
        have hn₁ : ¬ (i.1 + m) % (4 * m) < 2 * m := by omega
        have h₂ : (i.1 + m) % (4 * m) < 3 * m := by omega
        simp only [h₀, h₁, hn₀, hn₁, h₂, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · by_cases h₂ : i.1 < 3 * m
        · have hmod : (i.1 + m) % (4 * m) = i.1 + m := Nat.mod_eq_of_lt (by omega)
          have hn₀ : ¬ (i.1 + m) % (4 * m) < m := by omega
          have hn₁ : ¬ (i.1 + m) % (4 * m) < 2 * m := by omega
          have hn₂ : ¬ (i.1 + m) % (4 * m) < 3 * m := by omega
          simp only [h₀, h₁, h₂, hn₀, hn₁, hn₂, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        · have hmod : (i.1 + m) % (4 * m) = i.1 - 3 * m := by
            rw [show i.1 + m = (i.1 - 3 * m) + 4 * m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have hm₀ : (i.1 + m) % (4 * m) < m := by omega
          simp only [h₀, h₁, h₂, hm₀, ↓reduceDIte]
          congr 1; ext; exact hmod

/-- Shifting `fourBlockWord w₀ w₁ w₂ w₃` by `2 * m` steps swaps the two half-words to
`fourBlockWord w₂ w₃ w₀ w₁`. -/
theorem shiftE_iterate_two_mul_fourBlockWord {α : Type*} {m : ℕ} (w₀ w₁ w₂ w₃ : Fin m → α) :
    (shiftE^[2 * m]) (fourBlockWord w₀ w₁ w₂ w₃) = fourBlockWord w₂ w₃ w₀ w₁ := by
  rw [two_mul, Function.iterate_add_apply, shiftE_iterate_fourBlockWord,
    shiftE_iterate_fourBlockWord]

/-- Pointwise addition distributes across `fourBlockWord`. -/
theorem fourBlockWord_add {R : Type*} [Add R] {m : ℕ} (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Fin m → R) :
    fourBlockWord a₀ a₁ a₂ a₃ + fourBlockWord b₀ b₁ b₂ b₃ =
      fourBlockWord (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
  ext i
  dsimp only [Pi.add_apply, fourBlockWord]
  split_ifs <;> rfl

/-- Bitwise complement `wordCompl` distributes across `fourBlockWord`. -/
theorem wordCompl_fourBlockWord {m : ℕ} (w₀ w₁ w₂ w₃ : Fin m → ZMod 2) :
    wordCompl (fourBlockWord w₀ w₁ w₂ w₃) =
      fourBlockWord (wordCompl w₀) (wordCompl w₁) (wordCompl w₂) (wordCompl w₃) := by
  ext i
  dsimp only [wordCompl_apply, fourBlockWord]
  split_ifs <;> rfl

/-- Congruence for `fourBlockWord` in its four block arguments. -/
theorem fourBlockWord_congr {α : Type*} {m : ℕ} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Fin m → α}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) :
    fourBlockWord a₀ a₁ a₂ a₃ = fourBlockWord b₀ b₁ b₂ b₃ := by
  subst h₀ h₁ h₂ h₃; rfl

/-- The $\mathbf{D}^{-2^n}$ four-block preimage lift:
$\mathbf{D}^{-2^n}[X, Y] = [Z, X + Z, X + Z + Y, Z + Y]$ of length $4 \cdot 2^n = 2^{n+2}$. -/
def invDiffPowTwo (n : ℕ) (x y z : Fin (2 ^ n) → ZMod 2) : Fin (4 * 2 ^ n) → ZMod 2 :=
  fourBlockWord z (x + z) (x + z + y) (z + y)

/-- Defining equation for `invDiffPowTwo`. -/
theorem invDiffPowTwo_def (n : ℕ) (x y z : Fin (2 ^ n) → ZMod 2) :
    invDiffPowTwo n x y z = fourBlockWord z (x + z) (x + z + y) (z + y) :=
  rfl

/-- Applying $\mathbf{D}^{2^n}$ to `invDiffPowTwo n x y z` recovers the repeated sequence
$[X, Y, X, Y]$. -/
theorem diffD_iterate_pow_two_invDiffPowTwo (n : ℕ) (x y z : Fin (2 ^ n) → ZMod 2) :
    (diffD^[2 ^ n]) (invDiffPowTwo n x y z) = fourBlockWord x y x y := by
  rw [diffD_iterate_pow_two, invDiffPowTwo_def, shiftE_iterate_fourBlockWord, fourBlockWord_add]
  have h₀ : ∀ a c : ZMod 2, (a + c) + c = a := by decide
  have h₁ : ∀ a b c : ZMod 2, (a + c + b) + (a + c) = b := by decide
  have h₂ : ∀ a b c : ZMod 2, (c + b) + (a + c + b) = a := by decide
  have h₃ : ∀ b c : ZMod 2, c + (c + b) = b := by decide
  refine fourBlockWord_congr ?_ ?_ ?_ ?_
  · ext i; exact h₀ (x i) (z i)
  · ext i; exact h₁ (x i) (y i) (z i)
  · ext i; exact h₂ (x i) (y i) (z i)
  · ext i; exact h₃ (y i) (z i)

/-- Replacing $Z$ by $Z + X + Y$ in `invDiffPowTwo n x y z` shifts the sequence by $2 \cdot 2^n$
steps, hence produces the same cyclic sequence. -/
theorem invDiffPowTwo_add_eq_shiftE_iterate (n : ℕ) (x y z : Fin (2 ^ n) → ZMod 2) :
    invDiffPowTwo n x y (z + x + y) = (shiftE^[2 * 2 ^ n]) (invDiffPowTwo n x y z) := by
  rw [invDiffPowTwo_def, invDiffPowTwo_def, shiftE_iterate_two_mul_fourBlockWord]
  have h₀ : ∀ a b c : ZMod 2, c + a + b = a + c + b := by decide
  have h₁ : ∀ a b c : ZMod 2, a + (c + a + b) = c + b := by decide
  have h₂ : ∀ a b c : ZMod 2, a + (c + a + b) + b = c := by decide
  have h₃ : ∀ a b c : ZMod 2, (c + a + b) + b = a + c := by decide
  refine fourBlockWord_congr ?_ ?_ ?_ ?_
  · ext i; exact h₀ (x i) (y i) (z i)
  · ext i; exact h₁ (x i) (y i) (z i)
  · ext i; exact h₂ (x i) (y i) (z i)
  · ext i; exact h₃ (x i) (y i) (z i)

/-- When $Y = \bar{X}$, $\mathbf{D}^{-2^n}[X, \bar{X}] = [Z, X + Z, \bar{Z}, X + \bar{Z}]$. -/
theorem invDiffPowTwo_wordCompl (n : ℕ) (x z : Fin (2 ^ n) → ZMod 2) :
    invDiffPowTwo n x (wordCompl x) z =
      fourBlockWord z (x + z) (wordCompl z) (x + wordCompl z) := by
  rw [invDiffPowTwo_def]
  have h₂ : ∀ a c : ZMod 2, a + c + (a + 1) = c + 1 := by decide
  have h₃ : ∀ a c : ZMod 2, c + (a + 1) = a + (c + 1) := by decide
  refine fourBlockWord_congr rfl rfl ?_ ?_
  · ext i; exact h₂ (x i) (z i)
  · ext i; exact h₃ (x i) (z i)

/-- For every $X, Z \in \mathbb{Z}_2^{2^n}$, $\mathbf{D}^{-2^n}[X, \bar{X}]$ satisfies
$\mathbf{E}^{2^{n+1}} S = \bar{S}$, hence is a binary self-dual sequence of length $2^{n+2}$. -/
theorem shiftE_iterate_invDiffPowTwo_wordCompl (n : ℕ) (x z : Fin (2 ^ n) → ZMod 2) :
    (shiftE^[2 * 2 ^ n]) (invDiffPowTwo n x (wordCompl x) z) =
      wordCompl (invDiffPowTwo n x (wordCompl x) z) := by
  rw [invDiffPowTwo_wordCompl, shiftE_iterate_two_mul_fourBlockWord, wordCompl_fourBlockWord,
    wordCompl_wordCompl]
  have hcompl_add : wordCompl (x + z) = x + wordCompl z := by
    rw [wordCompl_def, wordCompl_def, add_assoc]
  have hcompl_add' : wordCompl (x + wordCompl z) = x + z := by
    rw [← hcompl_add, wordCompl_wordCompl]
  rw [hcompl_add, hcompl_add']

/-- Prefix-sum preimage operator for $\mathbf{D}^{-1}$ over $\mathbb{Z}_2$, mapping a length-`k`
binary word `s` and initial bit `b` to $u_i = b + \sum_{j < i} s_j$. -/
def invDiffDPrefix {k : ℕ} (b : ZMod 2) (s : Fin k → ZMod 2) : Fin k → ZMod 2 :=
  fun i ↦ b + ∑ j ∈ Finset.univ.filter (· < i), s j

@[simp, grind =]
theorem invDiffDPrefix_apply {k : ℕ} (b : ZMod 2) (s : Fin k → ZMod 2) (i : Fin k) :
    invDiffDPrefix b s i = b + ∑ j ∈ Finset.univ.filter (· < i), s j :=
  rfl

private lemma filter_lt_succ_fin_p {k : ℕ} (i : Fin k) (hi : i.1 + 1 < k) :
    Finset.univ.filter (fun j : Fin k ↦ j < ⟨i.1 + 1, hi⟩) =
      insert i (Finset.univ.filter (· < i)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
    Fin.ext_iff]
  omega

/-- For an even-weight binary word `s : Fin k → ZMod 2` (`∑ i, s i = 0`), `invDiffDPrefix b s` is
a preimage of `s` under $\mathbf{D}$. -/
theorem diffD_invDiffDPrefix {k : ℕ} (b : ZMod 2) {s : Fin k → ZMod 2}
    (heven : ∑ i : Fin k, s i = 0) :
    diffD (invDiffDPrefix b s) = s := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · ext i; exact Fin.elim0 i
  · have : NeZero k := ⟨hk.ne'⟩
    ext i
    rw [diffD_eq_shiftE_add, Pi.add_apply, shiftE_apply_val, invDiffDPrefix_apply,
      invDiffDPrefix_apply]
    by_cases hi1 : i.1 + 1 < k
    · have hmod : (⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨i.1 + 1, hi1⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi1)
      have hnot_mem : i ∉ Finset.univ.filter (· < i) := by simp
      rw [hmod, filter_lt_succ_fin_p i hi1, Finset.sum_insert hnot_mem]
      generalize s i = a; generalize ∑ j ∈ Finset.univ.filter (· < i), s j = c
      revert a b c; decide
    · have hieq : i.1 + 1 = k := by omega
      have hmod : (⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨0, hk⟩ :=
        Fin.ext (by dsimp; rw [hieq, Nat.mod_self])
      have hempty : Finset.univ.filter (fun j : Fin k ↦ j < ⟨0, hk⟩) = ∅ := by
        ext j; simp
      have hnot_mem : i ∉ Finset.univ.filter (· < i) := by simp
      have huniv : (Finset.univ : Finset (Fin k)) = insert i (Finset.univ.filter (· < i)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.lt_def, Fin.ext_iff]
        omega
      rw [huniv, Finset.sum_insert hnot_mem] at heven
      rw [hmod, hempty, Finset.sum_empty, add_zero]
      have hsum_eq : ∑ j ∈ Finset.univ.filter (· < i), s j = s i := by
        have h1 := congrArg (s i + ·) heven
        simpa only [← add_assoc, zmod_two_add_self, zero_add, add_zero] using h1
      rw [hsum_eq]
      generalize s i = a
      revert a b; decide

/-- Even-weight $\mathbf{D}^{-1}$ dichotomy (Section II of `ISIT_SD_Arxiv.tex`): if
`s : Fin k → ZMod 2`
(`0 < k`) has full minimal period `k` and even weight (`∑ i, s i = 0`), then $\mathbf{D}^{-1} s$
consists of exactly two complementary sequences `u` and `wordCompl u`, both of minimal period `k`,
representing two distinct cyclic sequences (`Necklace.mk u ≠ Necklace.mk (wordCompl u)`). -/
theorem invDiffD_even_weight {k : ℕ} (hk : 0 < k) {s : Fin k → ZMod 2}
    (hfull : HasFullPeriod s) (heven : ∑ i : Fin k, s i = 0) :
    let u := invDiffDPrefix 0 s
    diffD u = s ∧ diffD (wordCompl u) = s ∧
      HasFullPeriod u ∧ HasFullPeriod (wordCompl u) ∧
      Necklace.mk u ≠ Necklace.mk (wordCompl u) ∧
      ∀ v : Fin k → ZMod 2, diffD v = s → v = u ∨ v = wordCompl u := by
  intro u
  have hdu : diffD u = s := diffD_invDiffDPrefix 0 heven
  have hdu' : diffD (wordCompl u) = s := by rw [diffD_wordCompl, hdu]
  have hfull_u : HasFullPeriod u := by
    rw [hasFullPeriod_iff]
    apply Nat.dvd_antisymm (seqPeriod_dvd hk u)
    rw [← hfull.shiftE_iterate_eq_self_iff hk, ← hdu, ← diffD_shiftE_iterate,
      shiftE_iterate_seqPeriod]
  have hfull_u' : HasFullPeriod (wordCompl u) := by
    rw [hasFullPeriod_iff]
    apply Nat.dvd_antisymm (seqPeriod_dvd hk (wordCompl u))
    rw [← hfull.shiftE_iterate_eq_self_iff hk, ← hdu', ← diffD_shiftE_iterate,
      shiftE_iterate_seqPeriod]
  have hne : Necklace.mk u ≠ Necklace.mk (wordCompl u) := by
    intro hmk
    obtain ⟨r, hr⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp hmk
    have hs_fix : (shiftE^[r]) s = s := by
      rw [← hdu, ← diffD_shiftE_iterate, hr, diffD_wordCompl]
    have hdvd : k ∣ r := (hfull.shiftE_iterate_eq_self_iff hk).mp hs_fix
    obtain ⟨q, rfl⟩ := hdvd
    rw [shiftE_iterate_mul_self] at hr
    exact wordCompl_ne_self hk u hr.symm
  have huniq : ∀ v : Fin k → ZMod 2, diffD v = s → v = u ∨ v = wordCompl u := by
    intro v hv
    have hdiff0 : diffD (v + u) = 0 := by
      rw [diffD_add, hv, hdu, pi_zmod_two_add_self]
    have hconst := (diffD_eq_zero_iff_eq_constWord hk (v + u)).mp hdiff0
    have hc : (v + u) ⟨0, hk⟩ = 0 ∨ (v + u) ⟨0, hk⟩ = 1 := by
      generalize (v + u) ⟨0, hk⟩ = c; revert c; decide
    rcases hc with h0 | h1
    · left
      rw [h0] at hconst
      ext i
      have hi := congrFun hconst i
      simp only [Pi.add_apply, constWord_apply] at hi
      generalize v i = a at hi ⊢; generalize u i = b at hi ⊢
      revert a b hi; decide
    · right
      rw [h1] at hconst
      ext i
      have hi := congrFun hconst i
      simp only [Pi.add_apply, constWord_apply, wordCompl_apply] at hi ⊢
      generalize v i = a at hi ⊢; generalize u i = b at hi ⊢
      revert a b hi; decide
  exact ⟨hdu, hdu', hfull_u, hfull_u', hne, huniq⟩

/-- Odd-weight $\mathbf{D}^{-1}$ dichotomy (Section II of `ISIT_SD_Arxiv.tex`): if
`s : Fin k → ZMod 2`
(`[NeZero k]`) has full minimal period `k` and odd weight (`∑ i, s i = 1`), then
`u = ccrExtend (invDiffDPrefix 0 s)` satisfies $\mathbf{D} u = [s, s]$, is a primitive binary
self-dual sequence of period `2 * k`, and every length-`2 * k` preimage of `[s, s]` under
$\mathbf{D}$ defines the same cyclic sequence as `u`. -/
theorem invDiffD_odd_weight {k : ℕ} [NeZero k] {s : Fin k → ZMod 2}
    (hfull : HasFullPeriod s) (hodd : ∑ i : Fin k, s i = 1) :
    let u := ccrExtend (invDiffDPrefix 0 s)
    diffD u = periodicRepeat (2 * k) s ∧
      IsPrimitiveBinarySds u ∧
      ∀ v : Fin (2 * k) → ZMod 2, diffD v = periodicRepeat (2 * k) s →
        Necklace.mk v = Necklace.mk u := by
  have hk : 0 < k := NeZero.pos k
  have h2k : 0 < 2 * k := by omega
  have : NeZero (2 * k) := ⟨h2k.ne'⟩
  intro u
  have hdu : diffD u = periodicRepeat (2 * k) s := by
    ext i
    rw [diffD_eq_shiftE_add, Pi.add_apply, shiftE_apply_val, periodicRepeat_apply]
    dsimp only [u]
    rw [ccrExtend_apply, ccrExtend_apply]
    by_cases hi : i.1 < k
    · by_cases hi1 : i.1 + 1 < k
      · have hmod : (i.1 + 1) % (2 * k) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hlt : (i.1 + 1) % (2 * k) < k := by omega
        simp only [hi, hlt, ↓reduceDIte, invDiffDPrefix_apply]
        have hfin : (⟨(i.1 + 1) % (2 * k), hlt⟩ : Fin k) = ⟨i.1 + 1, hi1⟩ := Fin.ext hmod
        have hnot_mem : (⟨i.1, hi⟩ : Fin k) ∉ Finset.univ.filter (· < ⟨i.1, hi⟩) := by simp
        rw [hfin, filter_lt_succ_fin_p ⟨i.1, hi⟩ hi1, Finset.sum_insert hnot_mem]
        have hmod_i : (⟨i.1 % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨i.1, hi⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hi)
        rw [hmod_i]
        generalize s ⟨i.1, hi⟩ = a
        generalize ∑ j ∈ Finset.univ.filter (· < (⟨i.1, hi⟩ : Fin k)), s j = c
        revert a c; decide
      · have hieq : i.1 + 1 = k := by omega
        have hmod : (i.1 + 1) % (2 * k) = k := by rw [hieq, Nat.mod_eq_of_lt (by omega)]
        have hnot : ¬ (i.1 + 1) % (2 * k) < k := by omega
        simp only [hi, hnot, ↓reduceDIte, invDiffDPrefix_apply]
        have hfin0 : (⟨(i.1 + 1) % (2 * k) - k, by omega⟩ : Fin k) = ⟨0, hk⟩ := by
          ext; dsimp; omega
        have hempty : Finset.univ.filter (fun j : Fin k ↦ j < ⟨0, hk⟩) = ∅ := by
          ext j; simp
        have hnot_mem : (⟨i.1, hi⟩ : Fin k) ∉ Finset.univ.filter (· < ⟨i.1, hi⟩) := by simp
        have huniv : (Finset.univ : Finset (Fin k)) =
            insert ⟨i.1, hi⟩ (Finset.univ.filter (· < ⟨i.1, hi⟩)) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
            Fin.lt_def, Fin.ext_iff]
          omega
        rw [huniv, Finset.sum_insert hnot_mem] at hodd
        have hmod_i : (⟨i.1 % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨i.1, hi⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hi)
        rw [hfin0, hempty, Finset.sum_empty, hmod_i]
        generalize s ⟨i.1, hi⟩ = a at hodd ⊢
        generalize ∑ j ∈ Finset.univ.filter (· < (⟨i.1, hi⟩ : Fin k)), s j = c at hodd ⊢
        revert a c hodd; decide
    · have hisub : i.1 - k < k := by omega
      have hmod_i : (⟨i.1 % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨i.1 - k, hisub⟩ := by
        ext; dsimp
        conv_lhs => rw [show i.1 = (i.1 - k) + k by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hisub]
      by_cases hi1 : i.1 + 1 < 2 * k
      · have hmod : (i.1 + 1) % (2 * k) = i.1 + 1 := Nat.mod_eq_of_lt hi1
        have hnot : ¬ (i.1 + 1) % (2 * k) < k := by omega
        have hsub1 : (i.1 - k) + 1 < k := by omega
        simp only [hi, hnot, ↓reduceDIte, invDiffDPrefix_apply]
        have hfin : (⟨(i.1 + 1) % (2 * k) - k, by omega⟩ : Fin k) = ⟨(i.1 - k) + 1, hsub1⟩ := by
          ext; dsimp; omega
        have hnot_mem : (⟨i.1 - k, hisub⟩ : Fin k) ∉ Finset.univ.filter (· < ⟨i.1 - k, hisub⟩) := by
          simp
        rw [hfin, hmod_i, filter_lt_succ_fin_p ⟨i.1 - k, hisub⟩ hsub1, Finset.sum_insert hnot_mem]
        generalize s ⟨i.1 - k, hisub⟩ = a
        generalize ∑ j ∈ Finset.univ.filter (· < (⟨i.1 - k, hisub⟩ : Fin k)), s j = c
        revert a c; decide
      · have hieq : i.1 + 1 = 2 * k := by omega
        have hmod : (i.1 + 1) % (2 * k) = 0 := by rw [hieq, Nat.mod_self]
        have hlt : (i.1 + 1) % (2 * k) < k := by omega
        simp only [hi, hlt, ↓reduceDIte, invDiffDPrefix_apply]
        have hfin0 : (⟨(i.1 + 1) % (2 * k), hlt⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext hmod
        have hempty : Finset.univ.filter (fun j : Fin k ↦ j < ⟨0, hk⟩) = ∅ := by
          ext j; simp
        have hnot_mem : (⟨i.1 - k, hisub⟩ : Fin k) ∉ Finset.univ.filter (· < ⟨i.1 - k, hisub⟩) := by
          simp
        have huniv : (Finset.univ : Finset (Fin k)) =
            insert ⟨i.1 - k, hisub⟩ (Finset.univ.filter (· < ⟨i.1 - k, hisub⟩)) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
            Fin.lt_def, Fin.ext_iff]
          omega
        rw [huniv, Finset.sum_insert hnot_mem] at hodd
        rw [hfin0, hempty, Finset.sum_empty, hmod_i]
        generalize s ⟨i.1 - k, hisub⟩ = a at hodd ⊢
        generalize ∑ j ∈ Finset.univ.filter (· < (⟨i.1 - k, hisub⟩ : Fin k)), s j = c at hodd ⊢
        revert a c hodd; decide
  have hu_ccr : IsCcrWord u := isCcrWord_ccrExtend _
  have hu_sds : IsPrimitiveBinarySds u := by
    rw [isPrimitiveBinarySds_iff, Nat.mul_div_right _ (by decide)]
    refine ⟨?_, hu_ccr⟩
    rw [hasFullPeriod_iff]
    have hper := seqPeriod_dvd_two_mul_and_not_dvd_of_eq_wordCompl h2k hu_ccr
    have hk_dvd : k ∣ seqPeriod u := by
      have hrep_per : seqPeriod (periodicRepeat (2 * k) s) = k := by
        rw [seqPeriod_periodicRepeat h2k (dvd_mul_left k 2), hfull]
      have hfix : (shiftE^[seqPeriod u]) (periodicRepeat (2 * k) s) = periodicRepeat (2 * k) s := by
        rw [← hdu, ← diffD_shiftE_iterate, shiftE_iterate_seqPeriod]
      have hd := (seqPeriod_dvd_iff h2k (periodicRepeat (2 * k) s)).mpr hfix
      rwa [hrep_per] at hd
    obtain ⟨q, hq⟩ := hk_dvd
    have hq_dvd : q ∣ 2 := by
      obtain ⟨r, hr⟩ := hper.1
      refine ⟨r, ?_⟩
      have hmul : 2 * k = (q * r) * k := by rw [hr, hq]; ring
      exact (Nat.mul_left_inj hk.ne').mp hmul
    rcases (Nat.dvd_prime Nat.prime_two).mp hq_dvd with rfl | rfl
    · exfalso; exact hper.2 ⟨1, by omega⟩
    · omega
  have huniq : ∀ v : Fin (2 * k) → ZMod 2, diffD v = periodicRepeat (2 * k) s →
      Necklace.mk v = Necklace.mk u := by
    intro v hv
    have hdiff0 : diffD (v + u) = 0 := by
      rw [diffD_add, hv, hdu, pi_zmod_two_add_self]
    have hconst := (diffD_eq_zero_iff_eq_constWord h2k (v + u)).mp hdiff0
    have hc : (v + u) ⟨0, h2k⟩ = 0 ∨ (v + u) ⟨0, h2k⟩ = 1 := by
      generalize (v + u) ⟨0, h2k⟩ = c; revert c; decide
    rcases hc with h0 | h1
    · have hvu : v = u := by
        rw [h0] at hconst
        ext i
        have hi := congrFun hconst i
        simp only [Pi.add_apply, constWord_apply] at hi
        generalize v i = a at hi ⊢; generalize u i = b at hi ⊢
        revert a b hi; decide
      rw [hvu]
    · have hvu : v = wordCompl u := by
        rw [h1] at hconst
        ext i
        have hi := congrFun hconst i
        simp only [Pi.add_apply, constWord_apply, wordCompl_apply] at hi ⊢
        generalize v i = a at hi ⊢; generalize u i = b at hi ⊢
        revert a b hi; decide
      rw [hvu, ← hu_ccr, necklace_mk_shiftE_iterate]
  exact ⟨hdu, hu_sds, huniq⟩

/-- Concatenation `[x, y]` of two length-`m` blocks into a word of length `2 * m`. -/
def twoBlockWord {α : Type*} {m : ℕ} (x y : Fin m → α) : Fin (2 * m) → α :=
  fun i ↦ if h : i.1 < m then x ⟨i.1, h⟩ else y ⟨i.1 - m, by omega⟩

@[simp, grind =]
theorem twoBlockWord_apply {α : Type*} {m : ℕ} (x y : Fin m → α) (i : Fin (2 * m)) :
    twoBlockWord x y i = if h : i.1 < m then x ⟨i.1, h⟩ else y ⟨i.1 - m, by omega⟩ :=
  rfl

private lemma fourBlockWord_eq_periodicRepeat_twoBlockWord {α : Type*} {m : ℕ} [NeZero (2 * m)]
    (x y : Fin m → α) :
    fourBlockWord x y x y = periodicRepeat (4 * m) (twoBlockWord x y) := by
  have hm : 0 < m := by have := NeZero.pos (2 * m); omega
  ext i
  rw [fourBlockWord_apply, periodicRepeat_apply, twoBlockWord_apply]
  by_cases h₀ : i.1 < m
  · have hmod : i.1 % (2 * m) = i.1 := Nat.mod_eq_of_lt (by omega)
    have hlt : i.1 % (2 * m) < m := by omega
    simp only [h₀, hlt, ↓reduceDIte]
    congr 1; ext; exact hmod.symm
  · by_cases h₁ : i.1 < 2 * m
    · have hmod : i.1 % (2 * m) = i.1 := Nat.mod_eq_of_lt h₁
      have hnot : ¬ i.1 % (2 * m) < m := by omega
      simp only [h₀, h₁, hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · by_cases h₂ : i.1 < 3 * m
      · have hmod : i.1 % (2 * m) = i.1 - 2 * m := by
          conv_lhs => rw [show i.1 = (i.1 - 2 * m) + 2 * m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hlt : i.1 % (2 * m) < m := by omega
        simp only [h₀, h₁, h₂, hlt, ↓reduceDIte]
        congr 1; ext; exact hmod.symm
      · have hmod : i.1 % (2 * m) = i.1 - 2 * m := by
          conv_lhs => rw [show i.1 = (i.1 - 2 * m) + 2 * m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hnot : ¬ i.1 % (2 * m) < m := by omega
        simp only [h₀, h₁, h₂, hnot, ↓reduceDIte]
        congr 1; ext; dsimp; omega

/-- For a full-period length-$2^{n+1}$ binary word `[x, y]`, two seeds
`z₁, z₂ : Fin (2 ^ n) → ZMod 2` produce the same cyclic sequence under `invDiffPowTwo n x y` if
and only if `z₂ = z₁` or `z₂ = z₁ + x + y`. -/
theorem necklace_mk_invDiffPowTwo_eq_iff (n : ℕ) {x y : Fin (2 ^ n) → ZMod 2}
    (hfull : HasFullPeriod (twoBlockWord x y)) (z₁ z₂ : Fin (2 ^ n) → ZMod 2) :
    Necklace.mk (invDiffPowTwo n x y z₁) = Necklace.mk (invDiffPowTwo n x y z₂) ↔
      z₂ = z₁ ∨ z₂ = z₁ + x + y := by
  have hm : 0 < 2 ^ n := by positivity
  have h2m : 0 < 2 * 2 ^ n := by omega
  have h4m : 0 < 4 * 2 ^ n := by omega
  have : NeZero (2 * 2 ^ n) := ⟨h2m.ne'⟩
  have hdvd : 2 * 2 ^ n ∣ 4 * 2 ^ n := ⟨2, by ring⟩
  constructor
  · intro hmk
    obtain ⟨r, hr⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp hmk
    have hdiff_comm : ∀ (k : ℕ) (w : Fin (4 * 2 ^ n) → ZMod 2),
        (diffD^[k]) ((shiftE^[r]) w) = (shiftE^[r]) ((diffD^[k]) w) := by
      intro k w
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, diffD_shiftE_iterate]
    have hrep_fix : (shiftE^[r]) (periodicRepeat (4 * 2 ^ n) (twoBlockWord x y)) =
        periodicRepeat (4 * 2 ^ n) (twoBlockWord x y) := by
      rw [← fourBlockWord_eq_periodicRepeat_twoBlockWord]
      calc
        (shiftE^[r]) (fourBlockWord x y x y)
            = (shiftE^[r]) ((diffD^[2 ^ n]) (invDiffPowTwo n x y z₁)) := by
              rw [diffD_iterate_pow_two_invDiffPowTwo]
        _ = (diffD^[2 ^ n]) ((shiftE^[r]) (invDiffPowTwo n x y z₁)) := (hdiff_comm _ _).symm
        _ = (diffD^[2 ^ n]) (invDiffPowTwo n x y z₂) := by rw [hr]
        _ = fourBlockWord x y x y := diffD_iterate_pow_two_invDiffPowTwo n x y z₂
    rw [shiftE_iterate_periodicRepeat h4m hdvd] at hrep_fix
    have htwo_fix := periodicRepeat_injective h4m hdvd hrep_fix
    have h2m_dvd_r : 2 * 2 ^ n ∣ r := (hfull.shiftE_iterate_eq_self_iff h2m).mp htwo_fix
    obtain ⟨q, rfl⟩ := h2m_dvd_r
    have hr_mod : (shiftE^[2 * 2 ^ n * q]) (invDiffPowTwo n x y z₁) =
        (shiftE^[2 * 2 ^ n * (q % 2)]) (invDiffPowTwo n x y z₁) := by
      rw [← shiftE_iterate_mod (2 * 2 ^ n * q), ← shiftE_iterate_mod (2 * 2 ^ n * (q % 2))]
      congr 1
      have hdecomp : 2 * 2 ^ n * q = 2 * 2 ^ n * (q % 2) + (4 * 2 ^ n) * (q / 2) := by
        have := (Nat.mod_add_div q 2).symm
        calc
          2 * 2 ^ n * q = 2 * 2 ^ n * (q % 2 + 2 * (q / 2)) := by rw [← this]
          _ = 2 * 2 ^ n * (q % 2) + (4 * 2 ^ n) * (q / 2) := by ring
      rw [hdecomp, Nat.add_mul_mod_self_left]
    rw [hr_mod] at hr
    have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases hq2 with h0 | h1
    · left
      rw [h0, mul_zero, Function.iterate_zero_apply] at hr
      ext i
      have hi := congrFun hr ⟨i.1, by linarith [i.2]⟩
      simpa only [invDiffPowTwo_def, fourBlockWord_apply, i.2, ↓reduceDIte] using hi.symm
    · right
      rw [h1, mul_one, ← invDiffPowTwo_add_eq_shiftE_iterate] at hr
      ext i
      have hi := congrFun hr ⟨i.1, by linarith [i.2]⟩
      simpa only [invDiffPowTwo_def, fourBlockWord_apply, i.2, ↓reduceDIte] using hi.symm
  · rintro (rfl | rfl)
    · rfl
    · rw [invDiffPowTwo_add_eq_shiftE_iterate, necklace_mk_shiftE_iterate]

/-- Enumeration of $\mathbf{D}^{-2^n}[X, Y]$ (Section II of `ISIT_SD_Arxiv.tex`): for any
full-period binary
sequence $S = [X, Y]$ of period $2^{n+1}$, the preimages `invDiffPowTwo n x y z` as `z` ranges over
$\mathbb{Z}_2^{2^n}$ yield exactly $2^{2^n - 1}$ distinct cyclic sequences. -/
theorem card_image_necklace_invDiffPowTwo (n : ℕ) {x y : Fin (2 ^ n) → ZMod 2}
    (hfull : HasFullPeriod (twoBlockWord x y)) :
    (Finset.univ.image
      (fun z : Fin (2 ^ n) → ZMod 2 ↦ Necklace.mk (invDiffPowTwo n x y z))).card =
      2 ^ (2 ^ n - 1) := by
  have hm : 0 < 2 ^ n := by positivity
  have h2m : 0 < 2 * 2 ^ n := by omega
  have : NeZero (2 * 2 ^ n) := ⟨h2m.ne'⟩
  have hxy_ne : x + y ≠ 0 := by
    intro h0
    have hxy : x = y := by
      ext i
      have hi := congrFun h0 i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      generalize x i = a at hi ⊢; generalize y i = b at hi ⊢
      revert a b hi; decide
    subst hxy
    have hfix : (shiftE^[2 ^ n]) (twoBlockWord x x) = twoBlockWord x x := by
      ext i
      rw [shiftE_iterate_apply_val, twoBlockWord_apply, twoBlockWord_apply]
      by_cases hi : i.1 < 2 ^ n
      · have hmod : (i.1 + 2 ^ n) % (2 * 2 ^ n) = i.1 + 2 ^ n := Nat.mod_eq_of_lt (by omega)
        have hnot : ¬ (i.1 + 2 ^ n) % (2 * 2 ^ n) < 2 ^ n := by omega
        simp only [hi, hnot, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hmod : (i.1 + 2 ^ n) % (2 * 2 ^ n) = i.1 - 2 ^ n := by
          rw [show i.1 + 2 ^ n = (i.1 - 2 ^ n) + 2 * 2 ^ n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hlt : (i.1 + 2 ^ n) % (2 * 2 ^ n) < 2 ^ n := by omega
        simp only [hi, hlt, ↓reduceDIte]
        congr 1; ext; exact hmod
    have hdvd : 2 * 2 ^ n ∣ 2 ^ n := (hfull.shiftE_iterate_eq_self_iff h2m).mp hfix
    have hle := Nat.le_of_dvd hm hdvd
    omega
  set f : (Fin (2 ^ n) → ZMod 2) → Necklace (ZMod 2) (4 * 2 ^ n) :=
    fun z ↦ Necklace.mk (invDiffPowTwo n x y z)
  have htot : (Finset.univ : Finset (Fin (2 ^ n) → ZMod 2)).card =
      ∑ q ∈ Finset.univ.image f, (Finset.univ.filter fun z ↦ f z = q).card :=
    Finset.card_eq_sum_card_image f Finset.univ
  have hfib : ∀ q ∈ Finset.univ.image f, (Finset.univ.filter fun z ↦ f z = q).card = 2 := by
    intro q hq
    obtain ⟨z₀, _, rfl⟩ := Finset.mem_image.mp hq
    have hpair : (Finset.univ.filter fun z ↦ f z = f z₀) = {z₀, z₀ + x + y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [eq_comm]
      exact necklace_mk_invDiffPowTwo_eq_iff n hfull z₀ z
    have hne : z₀ ≠ z₀ + x + y := by
      intro heq
      apply hxy_ne
      have h1 := congrArg (z₀ + ·) heq
      rw [pi_zmod_two_add_self, add_assoc z₀, ← add_assoc z₀ z₀, pi_zmod_two_add_self,
        zero_add] at h1
      exact h1.symm
    rw [hpair, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_fun, ZMod.card 2, Fintype.card_fin] at htot
  have hpow : 2 ^ (2 ^ n) = 2 ^ (2 ^ n - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  omega

end PowerOfTwoAndInversion

end Papers.arxiv_2512_09655
