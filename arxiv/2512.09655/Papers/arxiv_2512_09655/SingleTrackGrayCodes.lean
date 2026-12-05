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

public import Papers.arxiv_2512_09655.Preliminaries

/-!
# Single-Track Gray Codes from Full-Period Necklaces and Self-Dual Sequences

This module formalizes the single-track Gray code (STGC) definitions, the full-period necklace
construction, the cyclic window operator $\mathbf{F}^j$, the binary and non-binary self-dual
sequence STGC constructions, concrete binary STGC witnesses, and the ternary period-$27$ STGC
construction of Tuvi Etzion, *"Binary and Non-Binary Self-Dual Sequences and Maximum Period
Single-Track Gray Codes"* (`arXiv:2512.09655v3`, `ISIT_SD_Arxiv.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_09655.IsSingleTrackGrayCode`,
  `Papers.arxiv_2512_09655.IsMaxPeriodBinaryStgc`,
  `Papers.arxiv_2512_09655.IsFullPeriodStgc`: single-track Gray codes of length `n` and period
  `P`, maximum-period binary STGCs ($2^n - P < 2n$), and full-period STGCs ($P = |\alpha|^n$).
- `Papers.arxiv_2512_09655.necklaceStgcArray`,
  `Papers.arxiv_2512_09655.isSingleTrackGrayCode_necklaceStgcArray`,
  `Papers.arxiv_2512_09655.isSingleTrackGrayCode_necklaceStgcArray_binary`: $n \times r$
  necklace-shift schedule produces a single-track Gray code of length $n$ and period $n r$.
- `Papers.arxiv_2512_09655.windowF`,
  `Papers.arxiv_2512_09655.hammingDist_eq_mul_hammingDist_windowF`,
  `Papers.arxiv_2512_09655.hammingDist_windowF_eq_one_iff`,
  `Papers.arxiv_2512_09655.windowF_eq_iff_eq`: length-$n$ cyclic window operator $\mathbf{F}^j$
  and $m$-fold Hamming-distance scaling on self-dual sequences over $\mathbb{Z}_m$.
- `Papers.arxiv_2512_09655.sdsStgcArray`,
  `Papers.arxiv_2512_09655.isSingleTrackGrayCode_sdsStgcArray_zmod`,
  `Papers.arxiv_2512_09655.isSingleTrackGrayCode_sdsStgcArray_binary`: self-dual sequence window
  array produces a single-track Gray code of length $n$ and period $m n r$ over $\mathbb{Z}_m$ (and
  period $2 n r$ over $\mathbb{Z}_2$).
- `Papers.arxiv_2512_09655.example2Sds`,
  `Papers.arxiv_2512_09655.isSingleTrackGrayCode_example2`,
  `Papers.arxiv_2512_09655.isFullPeriodStgc_example2`,
  `Papers.arxiv_2512_09655.example2Row`,
  `Papers.arxiv_2512_09655.shiftE_iterate_nine_example2Row`,
  `Papers.arxiv_2512_09655.hasFullPeriod_example2Row`,
  `Papers.arxiv_2512_09655.exists_adj_ne_example2Sds`,
  `Papers.arxiv_2512_09655.exists_consecutive_ne_example2`: explicit ternary self-dual
  sequences of length $9$ generating a full-period STGC of length $3$ and period $27$ over
  $\mathbb{Z}_3$, whose $9 \times 27$ array rows are full-period ternary SDSs of length $27$ and
  whose consecutive codewords cover every coordinate.
- `Papers.arxiv_2512_09655.binaryNecklaceStgcSeeds`,
  `Papers.arxiv_2512_09655.isSingleTrackGrayCode_binaryNecklaceStgcSeeds`,
  `Papers.arxiv_2512_09655.isMaxPeriodBinaryStgc_binaryNecklaceStgcSeeds`,
  `Papers.arxiv_2512_09655.binarySdsStgcSeeds`,
  `Papers.arxiv_2512_09655.isSingleTrackGrayCode_binarySdsStgcSeeds`,
  `Papers.arxiv_2512_09655.isMaxPeriodBinaryStgc_binarySdsStgcSeeds`: concrete kernel-verified
  binary maximum-period STGC witnesses instantiating Theorem 3 ($n = 3$, period $6$) and
  Theorem 4 ($n = 5$, period $30$).

## Source correspondence

- Section II of `ISIT_SD_Arxiv.tex` (STGC definitions): `IsSingleTrackGrayCode`,
  `IsMaxPeriodBinaryStgc`, `IsFullPeriodStgc`.
- Theorem 3 (Section II & Section V of `ISIT_SD_Arxiv.tex`, full-period necklace STGC):
  `necklaceStgcArray`, `isSingleTrackGrayCode_necklaceStgcArray`,
  `isSingleTrackGrayCode_necklaceStgcArray_binary`,
  `isSingleTrackGrayCode_binaryNecklaceStgcSeeds`.
- Section II & Section V of `ISIT_SD_Arxiv.tex` (window operator $\mathbf{F}^j$): `windowF`,
  `hammingDist_eq_mul_hammingDist_windowF`, `hammingDist_windowF_eq_one_iff`, `windowF_eq_iff_eq`.
- Theorem 4 (Section II of `ISIT_SD_Arxiv.tex`, binary SDS STGC):
  `isSingleTrackGrayCode_sdsStgcArray_binary`, `isSingleTrackGrayCode_binarySdsStgcSeeds`.
- Theorem 7 (Section V of `ISIT_SD_Arxiv.tex`, non-binary SDS STGC over $\mathbb{Z}_m$):
  `sdsStgcArray`, `isSingleTrackGrayCode_sdsStgcArray_zmod`.
- Example 2 (Section V of `ISIT_SD_Arxiv.tex`): `example2Sds`, `isSingleTrackGrayCode_example2`,
  `isFullPeriodStgc_example2`, `bijective_example2`, `example2Row`,
  `shiftE_iterate_nine_example2Row`, `hasFullPeriod_example2Row`.
- Section V of `ISIT_SD_Arxiv.tex` (coordinate-coverage property for recursive STGC seeds):
  `exists_adj_ne_example2Sds`, `exists_consecutive_ne_example2`.
-/

@[expose] public section

namespace Papers.arxiv_2512_09655

open Finset

/-! ### 1. Single-Track Gray Code definitions and column-shift equivalence -/

section Definitions

/-- A length-`n`, period-`P` list of words `c : Fin P → (Fin n → α)` is a **single-track Gray
code** (STGC) if:
1. All `P` codewords are pairwise distinct (`Function.Injective c`),
2. Every two consecutive codewords (including the last and first) differ in Hamming distance by
   exactly `1`, and
3. Viewing the code as a $P \times n$ array, every column is a cyclic shift of every other column.
-/
def IsSingleTrackGrayCode {α : Type*} [DecidableEq α] {P n : ℕ}
    (c : Fin P → (Fin n → α)) : Prop :=
  Function.Injective c ∧
    (∀ t : Fin P, hammingDist (c t) (c (TauCeti.cyclicShiftPerm P t)) = 1) ∧
    (∀ i j : Fin n, ∃ r : ℕ, (shiftE^[r]) (fun t : Fin P ↦ c t i) = (fun t : Fin P ↦ c t j))

/-- Unfolding `IsSingleTrackGrayCode`. -/
@[simp, grind =]
theorem isSingleTrackGrayCode_iff {α : Type*} [DecidableEq α] {P n : ℕ}
    {c : Fin P → (Fin n → α)} :
    IsSingleTrackGrayCode c ↔
      Function.Injective c ∧
        (∀ t : Fin P, hammingDist (c t) (c (TauCeti.cyclicShiftPerm P t)) = 1) ∧
        (∀ i j : Fin n,
          ∃ r : ℕ, (shiftE^[r]) (fun t : Fin P ↦ c t i) = (fun t : Fin P ↦ c t j)) :=
  Iff.rfl

/-- An STGC consists of pairwise distinct codewords. -/
theorem IsSingleTrackGrayCode.injective {α : Type*} [DecidableEq α] {P n : ℕ}
    {c : Fin P → (Fin n → α)} (hc : IsSingleTrackGrayCode c) : Function.Injective c :=
  hc.1

/-- Consecutive codewords in an STGC have Hamming distance `1`. -/
theorem IsSingleTrackGrayCode.hammingDist_step {α : Type*} [DecidableEq α] {P n : ℕ}
    {c : Fin P → (Fin n → α)} (hc : IsSingleTrackGrayCode c) (t : Fin P) :
    hammingDist (c t) (c (TauCeti.cyclicShiftPerm P t)) = 1 :=
  hc.2.1 t

/-- Every pair of columns in an STGC are cyclic shifts of one another. -/
theorem IsSingleTrackGrayCode.column_shift {α : Type*} [DecidableEq α] {P n : ℕ}
    {c : Fin P → (Fin n → α)} (hc : IsSingleTrackGrayCode c) (i j : Fin n) :
    ∃ r : ℕ, (shiftE^[r]) (fun t : Fin P ↦ c t i) = (fun t : Fin P ↦ c t j) :=
  hc.2.2 i j

/-- The period `P` of a length-`n` STGC over a finite alphabet `α` is at most `|α|^n`. -/
theorem IsSingleTrackGrayCode.card_le {α : Type*} [Fintype α] [DecidableEq α] {P n : ℕ}
    {c : Fin P → (Fin n → α)} (hc : IsSingleTrackGrayCode c) :
    P ≤ Fintype.card α ^ n := by
  simpa [Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective c hc.injective

/-- A binary single-track Gray code of length `n` and period `P` has **maximum period** (in the
sense of Section II of the paper for non-constant binary words) if `2 ^ n - P < 2 * n`. -/
def IsMaxPeriodBinaryStgc {P n : ℕ} (c : Fin P → (Fin n → ZMod 2)) : Prop :=
  IsSingleTrackGrayCode c ∧ 2 ^ n - P < 2 * n

/-- Unfolding `IsMaxPeriodBinaryStgc`. -/
@[simp, grind =]
theorem isMaxPeriodBinaryStgc_iff {P n : ℕ} {c : Fin P → (Fin n → ZMod 2)} :
    IsMaxPeriodBinaryStgc c ↔ IsSingleTrackGrayCode c ∧ 2 ^ n - P < 2 * n :=
  Iff.rfl

/-- A single-track Gray code of length `n` and period `P` over a finite alphabet `α` has **full
period** if it visits all `|α|^n` words of length `n` (`P = |α|^n`). -/
def IsFullPeriodStgc {α : Type*} [Fintype α] [DecidableEq α] {P n : ℕ}
    (c : Fin P → (Fin n → α)) : Prop :=
  IsSingleTrackGrayCode c ∧ P = Fintype.card α ^ n

/-- Unfolding `IsFullPeriodStgc`. -/
@[simp, grind =]
theorem isFullPeriodStgc_iff {α : Type*} [Fintype α] [DecidableEq α] {P n : ℕ}
    {c : Fin P → (Fin n → α)} :
    IsFullPeriodStgc c ↔ IsSingleTrackGrayCode c ∧ P = Fintype.card α ^ n :=
  Iff.rfl

/-- A full-period STGC enumerates `Fin n → α` bijectively. -/
theorem IsFullPeriodStgc.bijective {α : Type*} [Fintype α] [DecidableEq α] {P n : ℕ}
    {c : Fin P → (Fin n → α)} (hc : IsFullPeriodStgc c) : Function.Bijective c :=
  (Fintype.bijective_iff_injective_and_card c).mpr
    ⟨hc.1.injective, by simp [hc.2]⟩

/-- Symmetry of cyclic-shift reachability on `Fin P → α`. -/
theorem exists_shiftE_iterate_symm {α : Type*} {P : ℕ} {u v : Fin P → α}
    (h : ∃ r : ℕ, (shiftE^[r]) u = v) : ∃ r : ℕ, (shiftE^[r]) v = u := by
  obtain ⟨r, rfl⟩ := h
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · exact ⟨0, Subsingleton.elim _ _⟩
  · refine ⟨P - r % P, ?_⟩
    rw [← shiftE_iterate_mod r u, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt r hP)), shiftE_iterate_self]

/-- Transitivity of cyclic-shift reachability on `Fin P → α`. -/
theorem exists_shiftE_iterate_trans {α : Type*} {P : ℕ} {u v w : Fin P → α}
    (huv : ∃ r : ℕ, (shiftE^[r]) u = v) (hvw : ∃ r : ℕ, (shiftE^[r]) v = w) :
    ∃ r : ℕ, (shiftE^[r]) u = w := by
  obtain ⟨r₁, rfl⟩ := huv
  obtain ⟨r₂, rfl⟩ := hvw
  exact ⟨r₂ + r₁, Function.iterate_add_apply shiftE r₂ r₁ u⟩

/-- If every column of `c : Fin P → (Fin n → α)` is a cyclic shift of reference column `i₀`, then
every column is a cyclic shift of every other column. -/
theorem column_shift_of_column_shift_from {α : Type*} {P n : ℕ} (c : Fin P → (Fin n → α))
    (i₀ : Fin n)
    (hcol : ∀ j : Fin n, ∃ r : ℕ, (shiftE^[r]) (fun t : Fin P ↦ c t i₀) = (fun t : Fin P ↦ c t j))
    (i j : Fin n) :
    ∃ r : ℕ, (shiftE^[r]) (fun t : Fin P ↦ c t i) = (fun t : Fin P ↦ c t j) :=
  exists_shiftE_iterate_trans (exists_shiftE_iterate_symm (hcol i)) (hcol j)

end Definitions

/-! ### 2. Modular grid arithmetic and the full-period necklace STGC schedule -/

section NecklaceStgc

private lemma fin_mul_eq_iff_div_eq_and_mod_eq {k r : ℕ} (t₁ t₂ : Fin (k * r)) :
    t₁ = t₂ ↔ t₁.1 / r = t₂.1 / r ∧ t₁.1 % r = t₂.1 % r := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hd, hm⟩
    ext
    rw [← Nat.div_add_mod t₁.1 r, ← Nat.div_add_mod t₂.1 r, hd, hm]

private lemma mod_mul_eq_of_lt {k r : ℕ} (hk : 0 < k) (q : ℕ) {rem : ℕ} (hrem : rem < r) :
    (q * r + rem) % (k * r) = (q % k) * r + rem := by
  have hlt : (q % k) * r + rem < k * r := by
    have hq : q % k + 1 ≤ k := Nat.succ_le_of_lt (Nat.mod_lt q hk)
    calc
      (q % k) * r + rem < (q % k) * r + r := Nat.add_lt_add_left hrem _
      _ = (q % k + 1) * r := by ring
      _ ≤ k * r := Nat.mul_le_mul_right r hq
  have hdecomp : q * r + rem = ((q % k) * r + rem) + (k * r) * (q / k) := by
    have hdiv := (Nat.div_add_mod q k).symm
    calc
      q * r + rem = (k * (q / k) + q % k) * r + rem := by rw [← hdiv]
      _ = ((q % k) * r + rem) + (k * r) * (q / k) := by ring
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma mod_mul_div_right_of_lt {k r : ℕ} (hk : 0 < k) (q : ℕ) {rem : ℕ} (hrem : rem < r) :
    ((q * r + rem) % (k * r)) / r = q % k := by
  have hr : 0 < r := Nat.zero_lt_of_lt hrem
  rw [mod_mul_eq_of_lt hk q hrem, add_comm, Nat.add_mul_div_right _ _ hr,
    Nat.div_eq_of_lt hrem, zero_add]

private lemma mod_mul_mod_right_of_lt {k r : ℕ} (hk : 0 < k) (q : ℕ) {rem : ℕ} (hrem : rem < r) :
    ((q * r + rem) % (k * r)) % r = rem := by
  rw [mod_mul_eq_of_lt hk q hrem, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]

/-- Reducing the factor `a` modulo `k` in `(shiftE^[(a % k) * l])` leaves the shifted length-`k`
word unchanged. -/
theorem shiftE_iterate_mod_mul {α : Type*} {k : ℕ} (a l : ℕ) (w : Fin k → α) :
    (shiftE^[(a % k) * l]) w = (shiftE^[a * l]) w := by
  rw [← shiftE_iterate_mod ((a % k) * l), ← shiftE_iterate_mod (a * l), Nat.mod_mul_mod]

private lemma exists_mul_mod_eq_of_coprime {l k : ℕ} (hcop : Nat.Coprime l k) (j : ℕ) (hj : j < k) :
    ∃ u : ℕ, (u * l) % k = j := by
  obtain ⟨x, hx₁, hx₂⟩ := Nat.chineseRemainder hcop 0 j
  have hdvd : l ∣ x := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hx₁)
  refine ⟨x / l, ?_⟩
  rw [Nat.div_mul_cancel hdvd]
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hj] using hx₂

/-- The $k \times r$ necklace-shift schedule ordering the `k * r` words
`[(shiftE^[q * l]) (S i)]` row-by-row for `0 ≤ q < k` and `0 ≤ i < r`. -/
def necklaceStgcArray {α : Type*} {r k : ℕ} [NeZero r] (l : ℕ)
    (S : Fin r → (Fin k → α)) (t : Fin (k * r)) : Fin k → α :=
  (shiftE^[(t.1 / r) * l]) (S ⟨t.1 % r, Nat.mod_lt _ (NeZero.pos r)⟩)

/-- Defining equation for `necklaceStgcArray`. -/
theorem necklaceStgcArray_def {α : Type*} {r k : ℕ} [NeZero r] (l : ℕ)
    (S : Fin r → (Fin k → α)) :
    necklaceStgcArray l S =
      fun t : Fin (k * r) ↦
        (shiftE^[(t.1 / r) * l]) (S ⟨t.1 % r, Nat.mod_lt _ (NeZero.pos r)⟩) :=
  rfl

/-- Evaluation of `necklaceStgcArray` at time index `t : Fin (k * r)`. -/
@[simp, grind =]
theorem necklaceStgcArray_apply {α : Type*} {r k : ℕ} [NeZero r] (l : ℕ)
    (S : Fin r → (Fin k → α)) (t : Fin (k * r)) :
    necklaceStgcArray l S t =
      (shiftE^[(t.1 / r) * l]) (S ⟨t.1 % r, Nat.mod_lt _ (NeZero.pos r)⟩) :=
  rfl

/-- If `S : Fin r → (Fin k → α)` consists of pairwise shift-inequivalent sequences of full period
`k` and `Nat.Coprime l k`, then `necklaceStgcArray l S` is injective. -/
theorem necklaceStgcArray_injective {α : Type*} {r k : ℕ} [NeZero r] {l : ℕ}
    {S : Fin r → (Fin k → α)} (hk : 0 < k)
    (hfull : ∀ i : Fin r, HasFullPeriod (S i))
    (hineq : ∀ i j : Fin r, i ≠ j → ∀ m : ℕ, (shiftE^[m]) (S i) ≠ S j)
    (hcop : Nat.Coprime l k) :
    Function.Injective (necklaceStgcArray l S) := by
  have hr : 0 < r := NeZero.pos r
  intro t₁ t₂ h
  simp only [necklaceStgcArray_apply] at h
  set q₁ := t₁.1 / r
  set q₂ := t₂.1 / r
  set i₁ : Fin r := ⟨t₁.1 % r, Nat.mod_lt _ hr⟩
  set i₂ : Fin r := ⟨t₂.1 % r, Nat.mod_lt _ hr⟩
  have hq₁ : q₁ < k := (Nat.div_lt_iff_lt_mul hr).mpr t₁.2
  have hq₂ : q₂ < k := (Nat.div_lt_iff_lt_mul hr).mpr t₂.2
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    obtain ⟨m, hm⟩ := exists_shiftE_iterate_symm (u := S i₂) (v := (shiftE^[q₂ * l]) (S i₂))
      ⟨q₂ * l, rfl⟩
    have hshift : (shiftE^[m + q₁ * l]) (S i₁) = S i₂ := by
      rw [Function.iterate_add_apply, h, hm]
    exact hineq i₁ i₂ hne (m + q₁ * l) hshift
  rw [← hi_eq] at h
  have hmod : (q₁ * l) % k = (q₂ * l) % k :=
    ((hfull i₁).shiftE_iterate_eq_iff_mod_eq hk).mp h
  have hmodEq : l * q₁ ≡ l * q₂ [MOD k] := by
    simpa [Nat.ModEq, mul_comm] using hmod
  have hq_modEq : q₁ ≡ q₂ [MOD k] := hmodEq.cancel_left_of_coprime hcop.symm
  have hq_eq : q₁ = q₂ := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] using hq_modEq
  exact (fin_mul_eq_iff_div_eq_and_mod_eq t₁ t₂).mpr ⟨hq_eq, congrArg Fin.val hi_eq⟩

/-- If adjacent seeds in `S` and the wrap-around pair `(S (r - 1), (shiftE^[l]) (S 0))` all have
Hamming distance `d`, then every consecutive pair in `necklaceStgcArray l S` has Hamming distance
`d`. -/
theorem hammingDist_necklaceStgcArray_step {α : Type*} [DecidableEq α] {r k : ℕ} [NeZero r]
    {l d : ℕ} {S : Fin r → (Fin k → α)} (hk : 0 < k)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r), hammingDist (S ⟨i, by omega⟩) (S ⟨i + 1, hi⟩) = d)
    (hwrap : hammingDist (S ⟨r - 1, by have := NeZero.pos r; omega⟩)
      ((shiftE^[l]) (S ⟨0, NeZero.pos r⟩)) = d)
    (t : Fin (k * r)) :
    hammingDist (necklaceStgcArray l S t)
      (necklaceStgcArray l S (TauCeti.cyclicShiftPerm (k * r) t)) = d := by
  have hr : 0 < r := NeZero.pos r
  have : NeZero (k * r) := ⟨(Nat.mul_pos hk hr).ne'⟩
  set q := t.1 / r
  set i := t.1 % r
  have hq : q < k := (Nat.div_lt_iff_lt_mul hr).mpr t.2
  have hi_lt : i < r := Nat.mod_lt t.1 hr
  have ht_decomp : t.1 = q * r + i := by
    have hdiv := Nat.div_add_mod t.1 r
    dsimp only [q, i]
    nlinarith
  set t' := TauCeti.cyclicShiftPerm (k * r) t
  have ht'_val : t'.1 = (t.1 + 1) % (k * r) := TauCeti.cyclicShiftPerm_apply_val t
  by_cases hi1 : i + 1 < r
  · have hstep : t.1 + 1 = q * r + (i + 1) := by omega
    have hdiv' : t'.1 / r = q := by
      rw [ht'_val, hstep, mod_mul_div_right_of_lt hk q hi1, Nat.mod_eq_of_lt hq]
    have hmod' : t'.1 % r = i + 1 := by
      rw [ht'_val, hstep, mod_mul_mod_right_of_lt hk q hi1]
    simp only [necklaceStgcArray_apply, hdiv']
    have hfin : (⟨t'.1 % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨i + 1, hi1⟩ := Fin.ext hmod'
    rw [hfin, hammingDist_shiftE_iterate]
    exact hadj i hi1
  · have hi_eq : i = r - 1 := by omega
    have hstep : t.1 + 1 = (q + 1) * r + 0 := by
      calc
        t.1 + 1 = q * r + (i + 1) := by omega
        _ = q * r + r := by omega
        _ = (q + 1) * r + 0 := by ring
    have hdiv' : t'.1 / r = (q + 1) % k := by
      rw [ht'_val, hstep, mod_mul_div_right_of_lt hk (q + 1) hr]
    have hmod' : t'.1 % r = 0 := by
      rw [ht'_val, hstep, mod_mul_mod_right_of_lt hk (q + 1) hr]
    simp only [necklaceStgcArray_apply, hdiv']
    have hfin₁ : (⟨t.1 % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext hi_eq
    have hfin₂ : (⟨t'.1 % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨0, hr⟩ := Fin.ext hmod'
    rw [hfin₁, hfin₂, shiftE_iterate_mod_mul, Nat.succ_mul, Function.iterate_add_apply,
      hammingDist_shiftE_iterate]
    exact hwrap

/-- When `0 < k` and `Nat.Coprime l k`, every column `j : Fin k` of `necklaceStgcArray l S` is
obtained from column `0` by shifting by `u * r` steps for some `u : ℕ`. -/
theorem column_shift_from_zero_necklaceStgcArray {α : Type*} {r k : ℕ} [NeZero r] {l : ℕ}
    (S : Fin r → (Fin k → α)) (hk : 0 < k) (hcop : Nat.Coprime l k) (j : Fin k) :
    ∃ m : ℕ,
      (shiftE^[m]) (fun t : Fin (k * r) ↦ necklaceStgcArray l S t ⟨0, hk⟩) =
        (fun t : Fin (k * r) ↦ necklaceStgcArray l S t j) := by
  have hr : 0 < r := NeZero.pos r
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero (k * r) := ⟨(Nat.mul_pos hk hr).ne'⟩
  obtain ⟨u, hu⟩ := exists_mul_mod_eq_of_coprime hcop j.1 j.2
  refine ⟨u * r, ?_⟩
  ext t
  rw [shiftE_iterate_apply_val]
  set q := t.1 / r
  set i := t.1 % r
  have hi_lt : i < r := Nat.mod_lt t.1 hr
  have ht_add : t.1 + u * r = (q + u) * r + i := by
    have hdiv := Nat.div_add_mod t.1 r
    dsimp only [q, i]
    nlinarith
  have hdiv' : ((t.1 + u * r) % (k * r)) / r = (q + u) % k := by
    rw [ht_add, mod_mul_div_right_of_lt hk (q + u) hi_lt]
  have hmod' : ((t.1 + u * r) % (k * r)) % r = i := by
    rw [ht_add, mod_mul_mod_right_of_lt hk (q + u) hi_lt]
  simp only [necklaceStgcArray_apply, hdiv']
  have hfin : (⟨((t.1 + u * r) % (k * r)) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨i, hi_lt⟩ :=
    Fin.ext hmod'
  rw [hfin, shiftE_iterate_mod_mul, add_mul, add_comm (q * l) (u * l), Function.iterate_add_apply,
    ← shiftE_iterate_mod (u * l), hu, shiftE_iterate_apply_val]
  apply congrArg
  ext
  dsimp
  rw [zero_add, Nat.mod_eq_of_lt j.2]

/-- When `Nat.Coprime l k`, every column of `necklaceStgcArray l S` is a cyclic shift of every
other column. -/
theorem column_shift_necklaceStgcArray {α : Type*} {r k : ℕ} [NeZero r] {l : ℕ}
    (S : Fin r → (Fin k → α)) (hcop : Nat.Coprime l k) (i j : Fin k) :
    ∃ m : ℕ,
      (shiftE^[m]) (fun t : Fin (k * r) ↦ necklaceStgcArray l S t i) =
        (fun t : Fin (k * r) ↦ necklaceStgcArray l S t j) := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.2
  exact column_shift_of_column_shift_from (necklaceStgcArray l S) ⟨0, hk⟩
    (column_shift_from_zero_necklaceStgcArray S hk hcop) i j

/-- If `S : Fin r → (Fin n → α)` consists of `r` pairwise shift-inequivalent sequences of full
period `n`, adjacent sequences `S i` and `S (i + 1)` have Hamming distance `1`, and
`hammingDist (S (r - 1)) ((shiftE^[l]) (S 0)) = 1` with `Nat.Coprime l n`, then
`necklaceStgcArray l S` is a single-track Gray code of length `n` and period `n * r`. -/
theorem isSingleTrackGrayCode_necklaceStgcArray {α : Type*} [DecidableEq α] {r n : ℕ} [NeZero r]
    {l : ℕ} {S : Fin r → (Fin n → α)} (hn : 0 < n)
    (hfull : ∀ i : Fin r, HasFullPeriod (S i))
    (hineq : ∀ i j : Fin r, i ≠ j → ∀ k : ℕ, (shiftE^[k]) (S i) ≠ S j)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r), hammingDist (S ⟨i, by omega⟩) (S ⟨i + 1, hi⟩) = 1)
    (hcop : Nat.Coprime l n)
    (hwrap : hammingDist (S ⟨r - 1, by have := NeZero.pos r; omega⟩)
      ((shiftE^[l]) (S ⟨0, NeZero.pos r⟩)) = 1) :
    IsSingleTrackGrayCode (necklaceStgcArray l S) :=
  ⟨necklaceStgcArray_injective hn hfull hineq hcop,
   hammingDist_necklaceStgcArray_step hn hadj hwrap,
   column_shift_necklaceStgcArray S hcop⟩

/-- Binary specialization of `isSingleTrackGrayCode_necklaceStgcArray` over `ZMod 2`. -/
theorem isSingleTrackGrayCode_necklaceStgcArray_binary {r n : ℕ} [NeZero r] {l : ℕ}
    {S : Fin r → (Fin n → ZMod 2)} (hn : 0 < n)
    (hfull : ∀ i : Fin r, HasFullPeriod (S i))
    (hineq : ∀ i j : Fin r, i ≠ j → ∀ k : ℕ, (shiftE^[k]) (S i) ≠ S j)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r), hammingDist (S ⟨i, by omega⟩) (S ⟨i + 1, hi⟩) = 1)
    (hcop : Nat.Coprime l n)
    (hwrap : hammingDist (S ⟨r - 1, by have := NeZero.pos r; omega⟩)
      ((shiftE^[l]) (S ⟨0, NeZero.pos r⟩)) = 1) :
    IsSingleTrackGrayCode (necklaceStgcArray l S) :=
  isSingleTrackGrayCode_necklaceStgcArray hn hfull hineq hadj hcop hwrap

end NecklaceStgc

/-! ### 3. Cyclic window operator $\mathbf{F}^j$ and self-dual Hamming-distance scaling -/

section WindowOperator

/-- The length-`n` cyclic window operator $\mathbf{F}^j$ extracting `n` consecutive coordinates
starting at cyclic offset `j` from a length-`k` sequence `s : Fin k → α`. -/
def windowF {α : Type*} (n : ℕ) {k : ℕ} [NeZero k] (j : ℕ) (s : Fin k → α) : Fin n → α :=
  fun u ↦ ((shiftE^[j]) s) ⟨u.1 % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- Defining equation for `windowF`. -/
theorem windowF_def {α : Type*} (n : ℕ) {k : ℕ} [NeZero k] (j : ℕ) (s : Fin k → α) :
    windowF n j s = fun u ↦ ((shiftE^[j]) s) ⟨u.1 % k, Nat.mod_lt _ (NeZero.pos k)⟩ :=
  rfl

/-- Coordinate evaluation of `windowF`. -/
@[simp, grind =]
theorem windowF_apply {α : Type*} (n : ℕ) {k : ℕ} [NeZero k] (j : ℕ) (s : Fin k → α)
    (u : Fin n) :
    windowF n j s u = ((shiftE^[j]) s) ⟨u.1 % k, Nat.mod_lt _ (NeZero.pos k)⟩ :=
  rfl

/-- Explicit index formula for `windowF n j s u`. -/
theorem windowF_apply_val {α : Type*} (n : ℕ) {k : ℕ} [NeZero k] (j : ℕ) (s : Fin k → α)
    (u : Fin n) :
    windowF n j s u = s ⟨(u.1 + j) % k, Nat.mod_lt _ (NeZero.pos k)⟩ := by
  rw [windowF_apply, shiftE_iterate_apply_val]
  congr 1; ext; dsimp
  rw [Nat.mod_add_mod]

/-- At offset `j = 0`, `windowF n 0 s` extracts coordinates modulo `k`. -/
@[simp]
theorem windowF_zero {α : Type*} (n : ℕ) {k : ℕ} [NeZero k] (s : Fin k → α) :
    windowF n 0 s = fun u ↦ s ⟨u.1 % k, Nat.mod_lt _ (NeZero.pos k)⟩ :=
  rfl

/-- Shifting the window offset by `j + r` equals applying `windowF n j` to `(shiftE^[r]) s`. -/
theorem windowF_add {α : Type*} (n : ℕ) {k : ℕ} [NeZero k] (j r : ℕ) (s : Fin k → α) :
    windowF n (j + r) s = windowF n j ((shiftE^[r]) s) := by
  ext u
  simp only [windowF_apply, Function.iterate_add_apply]

/-- `windowF n j s` equals the `0`-offset window of `(shiftE^[j]) s`. -/
theorem windowF_eq_windowF_zero_shiftE_iterate {α : Type*} (n : ℕ) {k : ℕ} [NeZero k] (j : ℕ)
    (s : Fin k → α) :
    windowF n j s = windowF n 0 ((shiftE^[j]) s) := by
  simpa using windowF_add n 0 j s

/-- When the window length equals the sequence length `k`, `windowF k j s = (shiftE^[j]) s`. -/
@[simp]
theorem windowF_self_eq_shiftE_iterate {α : Type*} {k : ℕ} [NeZero k] (j : ℕ) (s : Fin k → α) :
    windowF k j s = (shiftE^[j]) s := by
  ext u
  simp [windowF_apply, Nat.mod_eq_of_lt u.2]

/-- If `(shiftE^[n]) u = u + constWord k 1`, then `(shiftE^[r]) u` satisfies the same shift
equation for every `r : ℕ`. -/
theorem shiftE_iterate_eq_add_constWord_of_eq {R : Type*} [Add R] [One R] {k n : ℕ} (r : ℕ)
    {u : Fin k → R} (hu : (shiftE^[n]) u = u + constWord k 1) :
    (shiftE^[n]) ((shiftE^[r]) u) = (shiftE^[r]) u + constWord k 1 := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hu,
    shiftE_iterate_add, shiftE_iterate_constWord]

/-- If `(shiftE^[n]) u = u + constWord k 1`, then shifting by `a * n` steps adds the constant word
`(a : R)` for every `a : ℕ`. -/
theorem shiftE_iterate_mul_of_shiftE_eq_add_constWord {R : Type*} [AddCommMonoidWithOne R]
    {k n : ℕ} {u : Fin k → R} (hu : (shiftE^[n]) u = u + constWord k 1) (a : ℕ) :
    (shiftE^[a * n]) u = u + constWord k (a : R) := by
  induction a with
  | zero =>
    ext i
    simp
  | succ a ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, shiftE_iterate_add, hu,
      shiftE_iterate_constWord]
    ext i
    simp [add_assoc, add_comm (1 : R)]

/-- For a word `u : Fin (m * n) → R` satisfying `(shiftE^[n]) u = u + constWord (m * n) 1`,
evaluating at `finProdFinEquiv (a, i)` adds `(a.1 : R)` to `windowF n 0 u i`. -/
theorem apply_finProdFinEquiv_of_shiftE_eq_add_constWord {R : Type*} [AddCommMonoidWithOne R]
    {m n : ℕ} [NeZero m] [NeZero n] {u : Fin (m * n) → R}
    (hu : (shiftE^[n]) u = u + constWord (m * n) 1) (a : Fin m) (i : Fin n) :
    u (finProdFinEquiv (a, i)) = windowF n 0 u i + (a.1 : R) := by
  have hmn : 0 < m * n := Nat.mul_pos (NeZero.pos m) (NeZero.pos n)
  have hi_lt : i.1 < m * n :=
    Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left n (NeZero.pos m))
  have hval := congrFun (shiftE_iterate_mul_of_shiftE_eq_add_constWord hu a.1) ⟨i.1, hi_lt⟩
  rw [shiftE_iterate_apply_val, Pi.add_apply, constWord_apply] at hval
  have hidx : (⟨(i.1 + a.1 * n) % (m * n), Nat.mod_lt _ hmn⟩ : Fin (m * n)) =
      finProdFinEquiv (a, i) := by
    ext
    dsimp [finProdFinEquiv]
    rw [mul_comm a.1 n]
    exact Nat.mod_eq_of_lt (finProdFinEquiv (a, i)).2
  have hwin : u ⟨i.1, hi_lt⟩ = windowF n 0 u i := by
    simp [windowF_apply, Nat.mod_eq_of_lt hi_lt]
  rw [hidx, hwin] at hval
  exact hval

/-- Zero-offset window Hamming scaling: if `u, v : Fin (m * n) → R` satisfy
`(shiftE^[n]) u = u + constWord (m * n) 1` and `(shiftE^[n]) v = v + constWord (m * n) 1`, then
`hammingDist u v = m * hammingDist (windowF n 0 u) (windowF n 0 v)`. -/
theorem hammingDist_eq_mul_hammingDist_windowF_zero {R : Type*} [AddCommGroupWithOne R]
    [DecidableEq R] {m n : ℕ} [NeZero m] [NeZero n] {u v : Fin (m * n) → R}
    (hu : (shiftE^[n]) u = u + constWord (m * n) 1)
    (hv : (shiftE^[n]) v = v + constWord (m * n) 1) :
    hammingDist u v = m * hammingDist (windowF n 0 u) (windowF n 0 v) := by
  unfold hammingDist
  have hbij :
      #(Finset.univ.filter fun x : Fin (m * n) ↦ u x ≠ v x) =
        #((Finset.univ : Finset (Fin m)) ×ˢ
          (Finset.univ.filter fun i : Fin n ↦ windowF n 0 u i ≠ windowF n 0 v i)) := by
    refine Finset.card_bij (fun x _ ↦ finProdFinEquiv.symm x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      obtain ⟨a, i⟩ := finProdFinEquiv.surjective x
      subst x
      rw [Equiv.symm_apply_apply]
      rw [apply_finProdFinEquiv_of_shiftE_eq_add_constWord hu,
        apply_finProdFinEquiv_of_shiftE_eq_add_constWord hv, ne_eq, add_right_cancel_iff] at hx
      exact hx.2
    · intro x₁ _ x₂ _ h
      exact finProdFinEquiv.symm.injective h
    · rintro ⟨a, i⟩ hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      refine ⟨finProdFinEquiv (a, i), ?_, Equiv.symm_apply_apply _ _⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [apply_finProdFinEquiv_of_shiftE_eq_add_constWord hu,
        apply_finProdFinEquiv_of_shiftE_eq_add_constWord hv, ne_eq, add_right_cancel_iff]
      exact hp.2.2
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Window Hamming scaling: if `u, v : Fin (m * n) → R` satisfy
`(shiftE^[n]) u = u + constWord (m * n) 1` and `(shiftE^[n]) v = v + constWord (m * n) 1`, then for
every offset `j : ℕ`,
$$\mathrm{hammingDist}\ u\ v = m \cdot \mathrm{hammingDist}\ (\mathbf{F}^j u)\ (\mathbf{F}^j v).$$
-/
theorem hammingDist_eq_mul_hammingDist_windowF {R : Type*} [AddCommGroupWithOne R] [DecidableEq R]
    {m n : ℕ} [NeZero m] [NeZero n] (j : ℕ) {u v : Fin (m * n) → R}
    (hu : (shiftE^[n]) u = u + constWord (m * n) 1)
    (hv : (shiftE^[n]) v = v + constWord (m * n) 1) :
    hammingDist u v = m * hammingDist (windowF n j u) (windowF n j v) := by
  rw [← hammingDist_shiftE_iterate j u v, windowF_eq_windowF_zero_shiftE_iterate n j u,
    windowF_eq_windowF_zero_shiftE_iterate n j v]
  exact hammingDist_eq_mul_hammingDist_windowF_zero
    (shiftE_iterate_eq_add_constWord_of_eq j hu)
    (shiftE_iterate_eq_add_constWord_of_eq j hv)

/-- For sequences `u, v : Fin (m * n) → R` satisfying the self-dual shift equation
`(shiftE^[n]) s = s + constWord (m * n) 1`, the length-`n` windows `windowF n j u` and
`windowF n j v` have Hamming distance `1` if and only if `hammingDist u v = m`. -/
theorem hammingDist_windowF_eq_one_iff {R : Type*} [AddCommGroupWithOne R] [DecidableEq R]
    {m n : ℕ} [NeZero m] [NeZero n] (j : ℕ) {u v : Fin (m * n) → R}
    (hu : (shiftE^[n]) u = u + constWord (m * n) 1)
    (hv : (shiftE^[n]) v = v + constWord (m * n) 1) :
    hammingDist (windowF n j u) (windowF n j v) = 1 ↔ hammingDist u v = m := by
  have hm : 0 < m := NeZero.pos m
  rw [hammingDist_eq_mul_hammingDist_windowF j hu hv]
  constructor
  · intro h; rw [h, mul_one]
  · intro h; nlinarith

/-- Binary specialization of `hammingDist_windowF_eq_one_iff`: for `IsCcrWord u` and
`IsCcrWord v` on `Fin (2 * n) → ZMod 2`, `hammingDist (windowF n j u) (windowF n j v) = 1` iff
`hammingDist u v = 2`. -/
theorem hammingDist_windowF_eq_one_iff_of_isCcrWord {n : ℕ} [NeZero n] (j : ℕ)
    {u v : Fin (2 * n) → ZMod 2} (hu : IsCcrWord u) (hv : IsCcrWord v) :
    hammingDist (windowF n j u) (windowF n j v) = 1 ↔ hammingDist u v = 2 :=
  hammingDist_windowF_eq_one_iff (m := 2) j hu hv

/-- For sequences `u, v : Fin (m * n) → R` satisfying the self-dual shift equation
`(shiftE^[n]) s = s + constWord (m * n) 1`, any length-`n` window `windowF n j` uniquely
determines the full length-`m * n` sequence: `windowF n j u = windowF n j v ↔ u = v`. -/
theorem windowF_eq_iff_eq {R : Type*} [AddCommGroupWithOne R]
    {m n : ℕ} [NeZero m] [NeZero n] (j : ℕ) {u v : Fin (m * n) → R}
    (hu : (shiftE^[n]) u = u + constWord (m * n) 1)
    (hv : (shiftE^[n]) v = v + constWord (m * n) 1) :
    windowF n j u = windowF n j v ↔ u = v := by
  classical
  rw [← hammingDist_eq_zero, ← hammingDist_eq_zero (x := u),
    hammingDist_eq_mul_hammingDist_windowF j hu hv, mul_eq_zero,
    or_iff_right (NeZero.ne m)]

end WindowOperator

/-! ### 4. Self-Dual Sequence Single-Track Gray Codes over $\mathbb{Z}_m$ and $\mathbb{Z}_2$ -/

section SdsStgc

/-- The $k \times r$ self-dual window STGC schedule ordering the `k * r` length-`n` windows
`[windowF n (q * l) (S i)]` row-by-row for `0 ≤ q < k` and `0 ≤ i < r`. -/
def sdsStgcArray {α : Type*} {r k : ℕ} [NeZero r] [NeZero k] (n l : ℕ)
    (S : Fin r → (Fin k → α)) (t : Fin (k * r)) : Fin n → α :=
  windowF n ((t.1 / r) * l) (S ⟨t.1 % r, Nat.mod_lt _ (NeZero.pos r)⟩)

/-- Defining equation for `sdsStgcArray`. -/
theorem sdsStgcArray_def {α : Type*} {r k : ℕ} [NeZero r] [NeZero k] (n l : ℕ)
    (S : Fin r → (Fin k → α)) :
    sdsStgcArray n l S =
      fun t : Fin (k * r) ↦
        windowF n ((t.1 / r) * l) (S ⟨t.1 % r, Nat.mod_lt _ (NeZero.pos r)⟩) :=
  rfl

/-- Evaluation of `sdsStgcArray` at time index `t : Fin (k * r)`. -/
@[simp, grind =]
theorem sdsStgcArray_apply {α : Type*} {r k : ℕ} [NeZero r] [NeZero k] (n l : ℕ)
    (S : Fin r → (Fin k → α)) (t : Fin (k * r)) :
    sdsStgcArray n l S t =
      windowF n ((t.1 / r) * l) (S ⟨t.1 % r, Nat.mod_lt _ (NeZero.pos r)⟩) :=
  rfl

/-- `sdsStgcArray n l S t` is the `0`-offset window `windowF n 0` of `necklaceStgcArray l S t`. -/
theorem sdsStgcArray_eq_windowF_zero_necklaceStgcArray {α : Type*} {r k : ℕ} [NeZero r] [NeZero k]
    (n l : ℕ) (S : Fin r → (Fin k → α)) (t : Fin (k * r)) :
    sdsStgcArray n l S t = windowF n 0 (necklaceStgcArray l S t) := by
  rw [sdsStgcArray_apply, windowF_eq_windowF_zero_shiftE_iterate, necklaceStgcArray_apply]

/-- If every seed `S i` satisfies `(shiftE^[n]) (S i) = S i + constWord k 1`, then every row
`necklaceStgcArray l S t` satisfies the same self-dual shift equation. -/
theorem shiftE_iterate_necklaceStgcArray_eq_add_constWord {R : Type*} [Add R] [One R]
    {r k n : ℕ} [NeZero r] (l : ℕ) {S : Fin r → (Fin k → R)}
    (hsds : ∀ i : Fin r, (shiftE^[n]) (S i) = S i + constWord k 1) (t : Fin (k * r)) :
    (shiftE^[n]) (necklaceStgcArray l S t) = necklaceStgcArray l S t + constWord k 1 :=
  shiftE_iterate_eq_add_constWord_of_eq ((t.1 / r) * l)
    (hsds ⟨t.1 % r, Nat.mod_lt _ (NeZero.pos r)⟩)

/-- Non-binary self-dual sequence STGC construction: if `S : Fin r → (Fin (m * n) → ZMod m)`
consists of `r` pairwise shift-inequivalent sequences of full period `m * n` satisfying
`(shiftE^[n]) (S i) = S i + constWord (m * n) 1`, adjacent sequences `S i` and `S (i + 1)` have
Hamming distance `m`, and `hammingDist (S (r - 1)) ((shiftE^[l]) (S 0)) = m` with
`Nat.Coprime l (m * n)`, then `sdsStgcArray n l S` is a single-track Gray code of length `n` and
period `(m * n) * r` over `ZMod m`. -/
theorem isSingleTrackGrayCode_sdsStgcArray_zmod {m n r : ℕ} [NeZero m] [NeZero n] [NeZero r]
    {l : ℕ} {S : Fin r → (Fin (m * n) → ZMod m)}
    (hfull : ∀ i : Fin r, HasFullPeriod (S i))
    (hsds : ∀ i : Fin r, (shiftE^[n]) (S i) = S i + constWord (m * n) 1)
    (hineq : ∀ i j : Fin r, i ≠ j → ∀ k : ℕ, (shiftE^[k]) (S i) ≠ S j)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r), hammingDist (S ⟨i, by omega⟩) (S ⟨i + 1, hi⟩) = m)
    (hcop : Nat.Coprime l (m * n))
    (hwrap : hammingDist (S ⟨r - 1, by have := NeZero.pos r; omega⟩)
      ((shiftE^[l]) (S ⟨0, NeZero.pos r⟩)) = m) :
    IsSingleTrackGrayCode (sdsStgcArray n l S) := by
  have hmn : 0 < m * n := Nat.mul_pos (NeZero.pos m) (NeZero.pos n)
  have hinj_neck := necklaceStgcArray_injective hmn hfull hineq hcop
  refine ⟨?_, ?_, ?_⟩
  · intro t₁ t₂ h
    rw [sdsStgcArray_eq_windowF_zero_necklaceStgcArray,
      sdsStgcArray_eq_windowF_zero_necklaceStgcArray,
      windowF_eq_iff_eq 0 (shiftE_iterate_necklaceStgcArray_eq_add_constWord l hsds t₁)
        (shiftE_iterate_necklaceStgcArray_eq_add_constWord l hsds t₂)] at h
    exact hinj_neck h
  · intro t
    rw [sdsStgcArray_eq_windowF_zero_necklaceStgcArray,
      sdsStgcArray_eq_windowF_zero_necklaceStgcArray,
      hammingDist_windowF_eq_one_iff 0
        (shiftE_iterate_necklaceStgcArray_eq_add_constWord l hsds t)
        (shiftE_iterate_necklaceStgcArray_eq_add_constWord l hsds _)]
    exact hammingDist_necklaceStgcArray_step hmn hadj hwrap t
  · intro i j
    simpa only [sdsStgcArray_eq_windowF_zero_necklaceStgcArray, windowF_apply,
      Function.iterate_zero, id_eq] using
      column_shift_necklaceStgcArray S hcop
        ⟨i.1 % (m * n), Nat.mod_lt _ hmn⟩ ⟨j.1 % (m * n), Nat.mod_lt _ hmn⟩

/-- Binary self-dual sequence STGC construction: if `S : Fin r → (Fin (2 * n) → ZMod 2)` consists
of `r` pairwise shift-inequivalent primitive binary self-dual sequences of period `2 * n`,
adjacent sequences `S i` and `S (i + 1)` have Hamming distance `2`, and
`hammingDist (S (r - 1)) ((shiftE^[l]) (S 0)) = 2` with `Nat.Coprime l (2 * n)`, then
`sdsStgcArray n l S` is a single-track Gray code of length `n` and period `(2 * n) * r`. -/
theorem isSingleTrackGrayCode_sdsStgcArray_binary {n r : ℕ} [NeZero n] [NeZero r] {l : ℕ}
    {S : Fin r → (Fin (2 * n) → ZMod 2)}
    (hsds : ∀ i : Fin r, IsPrimitiveBinarySds (S i))
    (hineq : ∀ i j : Fin r, i ≠ j → ∀ k : ℕ, (shiftE^[k]) (S i) ≠ S j)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r), hammingDist (S ⟨i, by omega⟩) (S ⟨i + 1, hi⟩) = 2)
    (hcop : Nat.Coprime l (2 * n))
    (hwrap : hammingDist (S ⟨r - 1, by have := NeZero.pos r; omega⟩)
      ((shiftE^[l]) (S ⟨0, NeZero.pos r⟩)) = 2) :
    IsSingleTrackGrayCode (sdsStgcArray n l S) :=
  isSingleTrackGrayCode_sdsStgcArray_zmod (m := 2)
    (fun i ↦ (hsds i).1)
    (fun i ↦ by
      have h := (hsds i).2
      rw [Nat.mul_div_right n (by decide), wordCompl_def] at h
      exact h)
    hineq hadj hcop hwrap

end SdsStgc

/-! ### 5. Explicit ternary full-period STGC of length $3$ and period $27$ -/

section Example2

/-- Decidable proper-divisor criterion for `HasFullPeriod`: a length-`k` word `s` (`0 < k`) has
full minimal period `k` if and only if `(shiftE^[d]) s ≠ s` for every proper divisor `d` of `k`. -/
theorem hasFullPeriod_iff_forall_properDivisors {α : Type*} {k : ℕ} (hk : 0 < k)
    (s : Fin k → α) :
    HasFullPeriod s ↔ ∀ d ∈ k.properDivisors, (shiftE^[d]) s ≠ s := by
  constructor
  · intro hfull d hd
    rw [Nat.mem_properDivisors] at hd
    rw [ne_eq, hfull.shiftE_iterate_eq_self_iff hk]
    intro hdvd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hk
    exact Nat.not_le_of_lt hd.2 (Nat.le_of_dvd hd_pos hdvd)
  · intro hprop
    rw [hasFullPeriod_iff]
    by_contra hne
    have hlt : seqPeriod s < k := lt_of_le_of_ne (seqPeriod_le hk s) hne
    have hmem : seqPeriod s ∈ k.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨seqPeriod_dvd hk s, hlt⟩
    exact hprop (seqPeriod s) hmem (shiftE_iterate_seqPeriod s)

/-- The three ternary self-dual sequences $S_0, S_1, S_2 \in \mathbb{Z}_3^9$ of period $9$:
- $S_0 = [0, 0, 0, 1, 1, 1, 2, 2, 2]$,
- $S_1 = [0, 1, 0, 1, 2, 1, 2, 0, 2]$,
- $S_2 = [1, 1, 0, 2, 2, 1, 0, 0, 2]$. -/
def example2Sds : Fin 3 → (Fin (3 * 3) → ZMod 3)
  | 0 => ![0, 0, 0, 1, 1, 1, 2, 2, 2]
  | 1 => ![0, 1, 0, 1, 2, 1, 2, 0, 2]
  | 2 => ![1, 1, 0, 2, 2, 1, 0, 0, 2]

/-- Each sequence in `example2Sds` satisfies the ternary self-dual shift equation
$\mathbf{E}^3 S_i = S_i + \mathbf{1}$. -/
theorem shiftE_iterate_three_example2Sds (i : Fin 3) :
    (shiftE^[3]) (example2Sds i) = example2Sds i + constWord (3 * 3) 1 := by
  revert i; decide

/-- Each sequence in `example2Sds` has full minimal period $9$. -/
theorem hasFullPeriod_example2Sds (i : Fin 3) : HasFullPeriod (example2Sds i) := by
  rw [hasFullPeriod_iff_forall_properDivisors (by decide)]
  revert i; decide

/-- The three sequences in `example2Sds` are pairwise inequivalent under cyclic shift. -/
theorem shiftE_iterate_example2Sds_ne {i j : Fin 3} (hij : i ≠ j) (k : ℕ) :
    (shiftE^[k]) (example2Sds i) ≠ example2Sds j := by
  rw [← shiftE_iterate_mod k]
  have hfin : ∀ r : Fin 9, (shiftE^[r.1]) (example2Sds i) ≠ example2Sds j := by
    revert i j hij; decide
  exact hfin ⟨k % 9, Nat.mod_lt k (by decide)⟩

/-- Adjacent sequences in `example2Sds` have Hamming distance $3$. -/
theorem hammingDist_example2Sds_adj (i : ℕ) (hi : i + 1 < 3) :
    hammingDist (example2Sds ⟨i, by omega⟩) (example2Sds ⟨i + 1, hi⟩) = 3 := by
  have h01 : hammingDist (example2Sds 0) (example2Sds 1) = 3 := by decide
  have h12 : hammingDist (example2Sds 1) (example2Sds 2) = 3 := by decide
  rcases i with _ | _ | i
  · exact h01
  · exact h12
  · omega

/-- The wrap-around pair $(S_2, \mathbf{E}^4 S_0)$ in `example2Sds` has Hamming distance $3$. -/
theorem hammingDist_example2Sds_wrap :
    hammingDist (example2Sds 2) ((shiftE^[4]) (example2Sds 0)) = 3 := by
  decide

/-- The window array `sdsStgcArray 3 4 example2Sds` is a single-track Gray code of length $3$ and
period $27$ over $\mathbb{Z}_3$. -/
theorem isSingleTrackGrayCode_example2 :
    IsSingleTrackGrayCode (sdsStgcArray 3 4 example2Sds) :=
  isSingleTrackGrayCode_sdsStgcArray_zmod (m := 3) (n := 3) (r := 3) (l := 4)
    hasFullPeriod_example2Sds
    shiftE_iterate_three_example2Sds
    (fun _ _ hij k ↦ shiftE_iterate_example2Sds_ne hij k)
    hammingDist_example2Sds_adj
    (by decide)
    hammingDist_example2Sds_wrap

/-- The window array `sdsStgcArray 3 4 example2Sds` is a full-period single-track Gray code of
length $3$ and period $3^3 = 27$ over $\mathbb{Z}_3$, visiting all $27$ ternary words of length
$3$. -/
theorem isFullPeriodStgc_example2 :
    IsFullPeriodStgc (sdsStgcArray 3 4 example2Sds) :=
  ⟨isSingleTrackGrayCode_example2, by simp [ZMod.card]⟩

/-- The period-$27$ ternary STGC `sdsStgcArray 3 4 example2Sds` is a bijection from
`Fin (3 * 3 * 3)` onto `Fin 3 → ZMod 3`. -/
theorem bijective_example2 :
    Function.Bijective (sdsStgcArray 3 4 example2Sds) :=
  isFullPeriodStgc_example2.bijective

/-- Row `r` of the $9 \times 27$ array whose columns are the shifted ternary sequences
`necklaceStgcArray 4 example2Sds t`. -/
def example2Row (r : Fin 9) : Fin (3 * 9) → ZMod 3 :=
  fun t ↦ necklaceStgcArray 4 example2Sds ⟨t.1, t.2⟩ r

/-- Defining equation for `example2Row`. -/
theorem example2Row_def (r : Fin 9) :
    example2Row r = fun t : Fin (3 * 9) ↦ necklaceStgcArray 4 example2Sds ⟨t.1, t.2⟩ r :=
  rfl

/-- Evaluation of `example2Row` at column index `t : Fin (3 * 9)`. -/
theorem example2Row_apply (r : Fin 9) (t : Fin (3 * 9)) :
    example2Row r t = necklaceStgcArray 4 example2Sds ⟨t.1, t.2⟩ r :=
  rfl

/-- Every row of the $9 \times 27$ array generated by `example2Sds` satisfies the ternary
self-dual shift equation $\mathbf{E}^9 w = w + \mathbf{1}$. -/
theorem shiftE_iterate_nine_example2Row (r : Fin 9) :
    (shiftE^[9]) (example2Row r) = example2Row r + constWord (3 * 9) 1 := by
  ext t
  rw [shiftE_iterate_apply_val, Pi.add_apply, constWord_apply,
    example2Row_apply, example2Row_apply, necklaceStgcArray_apply, necklaceStgcArray_apply]
  have ht : t.1 < 27 := t.2
  have hmod : ((t.1 + 9) % (3 * 9)) % 3 = t.1 % 3 := by omega
  have hdiv : (((t.1 + 9) % (3 * 9)) / 3 * 4) % 9 = ((t.1 / 3) * 4 + 3) % 9 := by omega
  have hfin : (⟨((t.1 + 9) % (3 * 9)) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
      ⟨t.1 % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod
  rw [hfin, ← shiftE_iterate_mod (((t.1 + 9) % (3 * 9)) / 3 * 4), hdiv,
    shiftE_iterate_mod ((t.1 / 3) * 4 + 3), add_comm ((t.1 / 3) * 4) 3,
    Function.iterate_add_apply,
    shiftE_iterate_eq_add_constWord_of_eq _ (shiftE_iterate_three_example2Sds _),
    Pi.add_apply, constWord_apply]

/-- Every row of the $9 \times 27$ array generated by `example2Sds` has full minimal period
$27$. -/
theorem hasFullPeriod_example2Row (r : Fin 9) : HasFullPeriod (example2Row r) := by
  rw [hasFullPeriod_iff_forall_properDivisors (by decide)]
  intro d hd hfix
  have hd9 : d ∣ 9 := by
    have hmem : d ∈ ({1, 3, 9} : Finset ℕ) := by
      simpa [show (3 * 9).properDivisors = {1, 3, 9} by decide] using hd
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact one_dvd 9
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact ⟨3, rfl⟩
      · rw [Finset.mem_singleton.mp hmem]
  obtain ⟨k, hk⟩ := hd9
  have hfix9 : (shiftE^[9]) (example2Row r) = example2Row r := by
    calc
      (shiftE^[9]) (example2Row r) = (shiftE^[d * k]) (example2Row r) :=
        congrArg (fun m ↦ (shiftE^[m]) (example2Row r)) hk
      _ = ((shiftE^[d])^[k]) (example2Row r) := by rw [Function.iterate_mul]
      _ = example2Row r := Function.iterate_fixed hfix k
  have h1 := congrFun (hfix9.symm.trans (shiftE_iterate_nine_example2Row r)) 0
  simp only [Pi.add_apply, constWord_apply, left_eq_add] at h1
  exact absurd h1 (by decide)

/-- For every coordinate `i : Fin 3`, one of the three adjacent seed pairs `(S 0, S 1)`,
`(S 1, S 2)`, or `(S 2, (shiftE^[4]) (S 0))` of `example2Sds` differs at position `i`. -/
theorem exists_adj_ne_example2Sds (i : Fin 3) :
    example2Sds 0 ⟨i.1, by omega⟩ ≠ example2Sds 1 ⟨i.1, by omega⟩ ∨
      example2Sds 1 ⟨i.1, by omega⟩ ≠ example2Sds 2 ⟨i.1, by omega⟩ ∨
      example2Sds 2 ⟨i.1, by omega⟩ ≠ (shiftE^[4]) (example2Sds 0) ⟨i.1, by omega⟩ := by
  revert i; decide

/-- For every coordinate `i : Fin 3`, there exist two consecutive codewords in the ternary
period-$27$ STGC `sdsStgcArray 3 4 example2Sds` that differ in position `i`. -/
theorem exists_consecutive_ne_example2 (i : Fin 3) :
    ∃ t : Fin (3 * 3 * 3),
      sdsStgcArray 3 4 example2Sds t i ≠
        sdsStgcArray 3 4 example2Sds (TauCeti.cyclicShiftPerm (3 * 3 * 3) t) i := by
  have hcyc : ∀ (k : Fin (3 * 3 * 3)) (hk : k.1 + 1 < 3 * 3 * 3),
      TauCeti.cyclicShiftPerm (3 * 3 * 3) k = ⟨k.1 + 1, hk⟩ := by
    intro k hk
    ext
    rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt hk]
  rcases exists_adj_ne_example2Sds i with h01 | h12 | h23
  · refine ⟨0, ?_⟩
    rw [hcyc 0 (by decide)]
    simpa [sdsStgcArray_apply, windowF_apply, Nat.mod_eq_of_lt (show i.1 < 9 by omega)] using h01
  · refine ⟨1, ?_⟩
    rw [hcyc 1 (by decide)]
    simpa [sdsStgcArray_apply, windowF_apply, Nat.mod_eq_of_lt (show i.1 < 9 by omega)] using h12
  · refine ⟨2, ?_⟩
    rw [hcyc 2 (by decide)]
    simpa [sdsStgcArray_apply, windowF_apply, Nat.mod_eq_of_lt (show i.1 < 9 by omega)] using h23

end Example2

/-! ### 6. Concrete binary witnesses for Theorems 3 and 4 -/

section BinaryStgcWitnesses

/-- Concrete binary seeds $S_0 = [1, 0, 0]$ and $S_1 = [1, 1, 0]$ of length $3$ for Theorem 3,
producing a maximum-period length-$3$, period-$6$ binary STGC with step $\ell = 2$. -/
def binaryNecklaceStgcSeeds : Fin 2 → (Fin 3 → ZMod 2)
  | 0 => ![1, 0, 0]
  | 1 => ![1, 1, 0]

/-- Concrete kernel witness for Theorem 3 (`isSingleTrackGrayCode_necklaceStgcArray_binary`):
`necklaceStgcArray 2 binaryNecklaceStgcSeeds` is a binary single-track Gray code of length $3$ and
period $6$. -/
theorem isSingleTrackGrayCode_binaryNecklaceStgcSeeds :
    IsSingleTrackGrayCode (necklaceStgcArray 2 binaryNecklaceStgcSeeds) := by
  refine isSingleTrackGrayCode_necklaceStgcArray_binary (n := 3) (r := 2) (l := 2) (by decide)
    (fun i ↦ ?_) (fun i j hij k ↦ ?_) (fun i hi ↦ ?_) (by decide) (by decide)
  · rw [hasFullPeriod_iff_forall_properDivisors (by decide)]
    revert i; decide
  · rw [← shiftE_iterate_mod k]
    have hfin : ∀ r : Fin 3,
        (shiftE^[r.1]) (binaryNecklaceStgcSeeds i) ≠ binaryNecklaceStgcSeeds j := by
      revert i j hij; decide
    exact hfin ⟨k % 3, Nat.mod_lt k (by decide)⟩
  · have h01 : hammingDist (binaryNecklaceStgcSeeds 0) (binaryNecklaceStgcSeeds 1) = 1 := by
      decide
    rcases i with _ | i
    · exact h01
    · omega

/-- The binary necklace STGC `necklaceStgcArray 2 binaryNecklaceStgcSeeds` achieves maximum period
$6$ for length $3$ ($2^3 - 6 < 2 \cdot 3$). -/
theorem isMaxPeriodBinaryStgc_binaryNecklaceStgcSeeds :
    IsMaxPeriodBinaryStgc (necklaceStgcArray 2 binaryNecklaceStgcSeeds) :=
  ⟨isSingleTrackGrayCode_binaryNecklaceStgcSeeds, by decide⟩

/-- Concrete primitive binary self-dual seeds of period $10$ ($n = 5$, $r = 3$, $\ell = 1$) for
Theorem 4:
- $S_0 = [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]$,
- $S_1 = [0, 0, 1, 0, 0, 1, 1, 0, 1, 1]$,
- $S_2 = [0, 0, 1, 0, 1, 1, 1, 0, 1, 0]$. -/
def binarySdsStgcSeeds : Fin 3 → (Fin (2 * 5) → ZMod 2)
  | 0 => ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
  | 1 => ![0, 0, 1, 0, 0, 1, 1, 0, 1, 1]
  | 2 => ![0, 0, 1, 0, 1, 1, 1, 0, 1, 0]

/-- Concrete kernel witness for Theorem 4 (`isSingleTrackGrayCode_sdsStgcArray_binary`):
`sdsStgcArray 5 1 binarySdsStgcSeeds` is a binary single-track Gray code of length $5$ and
period $30$. -/
theorem isSingleTrackGrayCode_binarySdsStgcSeeds :
    IsSingleTrackGrayCode (sdsStgcArray 5 1 binarySdsStgcSeeds) := by
  refine isSingleTrackGrayCode_sdsStgcArray_binary (n := 5) (r := 3) (l := 1)
    (fun i ↦ ?_) (fun i j hij k ↦ ?_) (fun i hi ↦ ?_) (by decide) (by decide)
  · refine ⟨?_, ?_⟩
    · rw [hasFullPeriod_iff_forall_properDivisors (by decide)]
      revert i; decide
    · revert i; decide
  · rw [← shiftE_iterate_mod k]
    have hfin : ∀ r : Fin 10,
        (shiftE^[r.1]) (binarySdsStgcSeeds i) ≠ binarySdsStgcSeeds j := by
      revert i j hij; decide
    exact hfin ⟨k % 10, Nat.mod_lt k (by decide)⟩
  · have h01 : hammingDist (binarySdsStgcSeeds 0) (binarySdsStgcSeeds 1) = 2 := by decide
    have h12 : hammingDist (binarySdsStgcSeeds 1) (binarySdsStgcSeeds 2) = 2 := by decide
    rcases i with _ | _ | i
    · exact h01
    · exact h12
    · omega

/-- The binary SDS STGC `sdsStgcArray 5 1 binarySdsStgcSeeds` achieves maximum period $30$ for
length $5$ ($2^5 - 30 < 2 \cdot 5$). -/
theorem isMaxPeriodBinaryStgc_binarySdsStgcSeeds :
    IsMaxPeriodBinaryStgc (sdsStgcArray 5 1 binarySdsStgcSeeds) :=
  ⟨isSingleTrackGrayCode_binarySdsStgcSeeds, by decide⟩

end BinaryStgcWitnesses

end Papers.arxiv_2512_09655
