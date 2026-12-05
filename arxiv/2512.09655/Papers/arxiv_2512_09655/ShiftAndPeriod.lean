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

public import PaperLib.Combinatorics.Words.Necklace
public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.InformationTheory.Hamming

/-!
# Shift and Difference Operators, Minimal Period, $\mathrm{FSR}_n$, and $\mathrm{CCR}_n$

This module formalizes the foundational sequence operators and shift-register carriers from
Section II of Tuvi Etzion, *"Binary and Non-Binary Self-Dual Sequences and Maximum Period
Single-Track Gray Codes"* (`arXiv:2512.09655v3`, `ISIT_SD_Arxiv.tex`), under standard Lean axioms.

## Main declarations

- `necklace_mk_surjective`, `Papers.arxiv_2512_09655.shiftE`: necklace quotient surjectivity and
  left cyclic shift operator $\mathbf{E}$ on `Fin k → α`.
- `Papers.arxiv_2512_09655.IsPeriodicWith`, `Papers.arxiv_2512_09655.seqPeriod`,
  `Papers.arxiv_2512_09655.HasFullPeriod`: minimal shift period and full-period predicate.
- `Papers.arxiv_2512_09655.constWord`, `Papers.arxiv_2512_09655.wordCompl`,
  `Papers.arxiv_2512_09655.diffD`: constant words, binary bitwise complement, and cyclic
  difference operator $\mathbf{D} = \mathbf{E} - \mathbf{1}$.
- `Papers.arxiv_2512_09655.FeedbackShiftRegister`, `Papers.arxiv_2512_09655.ccrRegister`:
  feedback shift register $\mathrm{FSR}_n$ and complemented cycling register $\mathrm{CCR}_n$.
- `Papers.arxiv_2512_09655.IsCcrWord`, `Papers.arxiv_2512_09655.ccrExtend`,
  `Papers.arxiv_2512_09655.ccrExtendEquiv`, `Papers.arxiv_2512_09655.CcrSequence`,
  `Papers.arxiv_2512_09655.ccrSeqCount`: $\mathrm{CCR}_n$-generated words, half-word extension
  equivalence, cyclic equivalence classes, and sequence count $Z^*(n)$.
- `Papers.arxiv_2512_09655.IsPrimitiveBinarySds`,
  `Papers.arxiv_2512_09655.PrimitiveBinarySdsNecklace`,
  `Papers.arxiv_2512_09655.binarySdsCount`: primitive binary self-dual sequences and count
  $\mathrm{SD}(d)$.

## Source correspondence

- Section II of `ISIT_SD_Arxiv.tex` (Preliminaries): binary self-dual sequences, feedback shift
  registers (Figure 1), complemented cycling register $\mathrm{CCR}_n$, and minimal period.
- Section II of `ISIT_SD_Arxiv.tex` (Operators): cyclic shift operator $\mathbf{E}$ and cyclic
  difference operator $\mathbf{D} = \mathbf{E} - \mathbf{1}$.
-/

@[expose] public section

namespace Papers.arxiv_2512_09655

open Finset
open scoped Necklace

/-! ### 1. Cyclic shift operator $\mathbf{E}$ and bridge to `wordRotate` / `Necklace` -/

section ShiftE

variable {α : Type*}

/-- Every necklace `q : Necklace α k` is of the form `Necklace.mk s` for some word `s`. -/
theorem necklace_mk_surjective {k : ℕ} :
    Function.Surjective (Necklace.mk (α := α) (n := k)) :=
  Quotient.mk_surjective

/-- The left cyclic shift operator $\mathbf{E}$ on length-`k` words `Fin k → α`, sending
$[s_0, s_1, \ldots, s_{k-1}]$ to $[s_1, \ldots, s_{k-1}, s_0]$. -/
def shiftE {k : ℕ} (s : Fin k → α) : Fin k → α :=
  fun i ↦ s (TauCeti.cyclicShiftPerm k i)

/-- Defining equation for `shiftE`. -/
theorem shiftE_def {k : ℕ} (s : Fin k → α) :
    shiftE s = fun i ↦ s (TauCeti.cyclicShiftPerm k i) :=
  rfl

/-- Coordinate evaluation of `shiftE`. -/
@[simp, grind =]
theorem shiftE_apply {k : ℕ} (s : Fin k → α) (i : Fin k) :
    shiftE s i = s (TauCeti.cyclicShiftPerm k i) :=
  rfl

/-- Iterating `shiftE` `r` times acts on coordinates by `(TauCeti.cyclicShiftPerm k) ^ r`. -/
theorem shiftE_iterate_apply {k : ℕ} (r : ℕ) (s : Fin k → α) (i : Fin k) :
    (shiftE^[r]) s i = s (((TauCeti.cyclicShiftPerm k) ^ r) i) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', shiftE_apply, ih, ← Equiv.Perm.mul_apply, ← pow_succ]

private lemma cyclicShiftPerm_pow_apply_val {k : ℕ} [NeZero k] (r : ℕ) (i : Fin k) :
    (((TauCeti.cyclicShiftPerm k) ^ r) i : ℕ) = ((i : ℕ) + r) % k := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Coordinate formula for `(shiftE^[r]) s i` when `k ≠ 0`. -/
theorem shiftE_iterate_apply_val {k : ℕ} [NeZero k] (r : ℕ) (s : Fin k → α) (i : Fin k) :
    (shiftE^[r]) s i = s ⟨((i : ℕ) + r) % k, Nat.mod_lt _ (NeZero.pos k)⟩ := by
  rw [shiftE_iterate_apply]
  congr 1
  exact Fin.ext (cyclicShiftPerm_pow_apply_val r i)

/-- Coordinate formula for `shiftE s i` when `k ≠ 0`. -/
theorem shiftE_apply_val {k : ℕ} [NeZero k] (s : Fin k → α) (i : Fin k) :
    shiftE s i = s ⟨((i : ℕ) + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ := by
  simpa using shiftE_iterate_apply_val 1 s i

/-- Shifting a length-`k` word by `k` steps returns the original word. -/
@[simp]
theorem shiftE_iterate_self {k : ℕ} (s : Fin k → α) : (shiftE^[k]) s = s := by
  ext i
  rw [shiftE_iterate_apply, TauCeti.cyclicShiftPerm_pow_self, Equiv.Perm.one_apply]

/-- Shifting a length-`k` word by any multiple `k * q` returns the original word. -/
theorem shiftE_iterate_mul_self {k : ℕ} (q : ℕ) (s : Fin k → α) : (shiftE^[k * q]) s = s := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, shiftE_iterate_self, ih]

/-- Reducing the shift exponent modulo `k` leaves `shiftE^[r]` unchanged. -/
theorem shiftE_iterate_mod {k : ℕ} (r : ℕ) (s : Fin k → α) :
    (shiftE^[r % k]) s = (shiftE^[r]) s := by
  conv_rhs => rw [← Nat.mod_add_div r k]
  rw [Function.iterate_add_apply, shiftE_iterate_mul_self]

/-- `shiftE^[r]` commutes with `shiftE`. -/
theorem shiftE_iterate_shiftE {k : ℕ} (r : ℕ) (s : Fin k → α) :
    (shiftE^[r]) (shiftE s) = shiftE ((shiftE^[r]) s) :=
  (Function.iterate_succ_apply shiftE r s).symm.trans
    (Function.iterate_succ_apply' shiftE r s)

/-- `shiftE^[r]` and `wordRotate k r` are mutual inverses: `shiftE^[r] (wordRotate k r s) = s`. -/
@[simp]
theorem shiftE_iterate_wordRotate {k : ℕ} (r : ℕ) (s : Fin k → α) :
    (shiftE^[r]) (wordRotate k r s) = s := by
  ext i
  rw [shiftE_iterate_apply, wordRotate_apply, Equiv.symm_apply_apply]

/-- `wordRotate k r` and `shiftE^[r]` are mutual inverses: `wordRotate k r (shiftE^[r] s) = s`. -/
@[simp]
theorem wordRotate_shiftE_iterate {k : ℕ} (r : ℕ) (s : Fin k → α) :
    wordRotate k r ((shiftE^[r]) s) = s := by
  ext i
  rw [wordRotate_apply, shiftE_iterate_apply, Equiv.apply_symm_apply]

/-- Single-step mutual inverse: `shiftE (wordRotate k 1 s) = s`. -/
@[simp]
theorem shiftE_wordRotate_one {k : ℕ} (s : Fin k → α) : shiftE (wordRotate k 1 s) = s :=
  shiftE_iterate_wordRotate 1 s

/-- Single-step mutual inverse: `wordRotate k 1 (shiftE s) = s`. -/
@[simp]
theorem wordRotate_one_shiftE {k : ℕ} (s : Fin k → α) : wordRotate k 1 (shiftE s) = s :=
  wordRotate_shiftE_iterate 1 s

/-- The cyclic shift operator `shiftE` is bijective on `Fin k → α`. -/
theorem shiftE_bijective {k : ℕ} : Function.Bijective (shiftE (α := α) (k := k)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨wordRotate k 1, wordRotate_one_shiftE, shiftE_wordRotate_one⟩

/-- For any `r : ℕ`, `shiftE^[r]` is bijective on `Fin k → α`. -/
theorem shiftE_iterate_bijective {k : ℕ} (r : ℕ) :
    Function.Bijective ((shiftE (α := α) (k := k))^[r]) :=
  shiftE_bijective.iterate r

/-- `(shiftE^[r]) u = v` if and only if `wordRotate k r v = u`. -/
theorem shiftE_iterate_eq_iff_wordRotate {k : ℕ} (r : ℕ) {u v : Fin k → α} :
    (shiftE^[r]) u = v ↔ wordRotate k r v = u :=
  ⟨fun h ↦ by rw [← h, wordRotate_shiftE_iterate],
   fun h ↦ by rw [← h, shiftE_iterate_wordRotate]⟩

/-- A word is fixed by `shiftE^[r]` if and only if it is fixed by `wordRotate k r`. -/
theorem shiftE_iterate_eq_self_iff_wordRotate {k : ℕ} (r : ℕ) (s : Fin k → α) :
    (shiftE^[r]) s = s ↔ wordRotate k r s = s :=
  shiftE_iterate_eq_iff_wordRotate r

/-- Two words are rotationally equivalent in `necklaceSetoid α k` if and only if one is obtained
from the other by iterating `shiftE`. -/
theorem necklaceSetoid_rel_iff_exists_shiftE {k : ℕ} {u v : Fin k → α} :
    (necklaceSetoid α k).r u v ↔ ∃ r : ℕ, (shiftE^[r]) u = v := by
  constructor
  · intro huv
    obtain ⟨r, hr⟩ := (necklaceSetoid α k).iseqv.symm huv
    exact ⟨r, (shiftE_iterate_eq_iff_wordRotate r).mpr hr⟩
  · rintro ⟨r, hr⟩
    exact (necklaceSetoid α k).iseqv.symm ⟨r, (shiftE_iterate_eq_iff_wordRotate r).mp hr⟩

/-- Two words define the same necklace class in `Necklace α k` iff they differ by `shiftE^[r]`. -/
theorem necklace_mk_eq_mk_iff_exists_shiftE {k : ℕ} {u v : Fin k → α} :
    Necklace.mk u = Necklace.mk v ↔ ∃ r : ℕ, (shiftE^[r]) u = v :=
  Quotient.eq.trans necklaceSetoid_rel_iff_exists_shiftE

/-- Applying `shiftE` preserves the necklace equivalence class. -/
@[simp]
theorem necklace_mk_shiftE {k : ℕ} (s : Fin k → α) :
    Necklace.mk (shiftE s) = Necklace.mk s :=
  (necklace_mk_eq_mk_iff_exists_shiftE.mpr ⟨1, rfl⟩).symm

/-- Applying `shiftE^[r]` preserves the necklace equivalence class. -/
@[simp]
theorem necklace_mk_shiftE_iterate {k : ℕ} (r : ℕ) (s : Fin k → α) :
    Necklace.mk ((shiftE^[r]) s) = Necklace.mk s :=
  (necklace_mk_eq_mk_iff_exists_shiftE.mpr ⟨r, rfl⟩).symm

/-- For `k ≠ 0`, a word `s : Fin k → α` is fixed by `shiftE^[r]` if and only if `s` is periodic
modulo `Nat.gcd k r`. -/
theorem shiftE_iterate_eq_self_iff_mod_gcd {k : ℕ} [NeZero k] (r : ℕ) (s : Fin k → α) :
    (shiftE^[r]) s = s ↔
      ∀ i : Fin k,
        s i = s ⟨(i : ℕ) % Nat.gcd k r,
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.gcd_pos_of_pos_left r (NeZero.pos k)))
            (Nat.le_of_dvd (NeZero.pos k) (Nat.gcd_dvd_left k r))⟩ := by
  rw [shiftE_iterate_eq_self_iff_wordRotate, wordRotate_eq_self_iff_mod_gcd]

/-- The single-step cyclic shift `shiftE` preserves Hamming distance. -/
@[simp]
theorem hammingDist_shiftE [DecidableEq α] {k : ℕ} (u v : Fin k → α) :
    hammingDist (shiftE u) (shiftE v) = hammingDist u v := by
  unfold hammingDist
  refine Finset.card_bij (fun i _ ↦ TauCeti.cyclicShiftPerm k i)
    (fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2⟩)
    (fun _ _ _ _ h ↦ (TauCeti.cyclicShiftPerm k).injective h)
    (fun j hj ↦ ⟨(TauCeti.cyclicShiftPerm k).symm j,
      by
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [shiftE_apply] using hj.2,
      (TauCeti.cyclicShiftPerm k).apply_symm_apply j⟩)

/-- Any iterate `shiftE^[r]` preserves Hamming distance. -/
@[simp]
theorem hammingDist_shiftE_iterate [DecidableEq α] {k : ℕ} (r : ℕ) (u v : Fin k → α) :
    hammingDist ((shiftE^[r]) u) ((shiftE^[r]) v) = hammingDist u v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hammingDist_shiftE, ih]

end ShiftE

/-! ### 2. Minimal shift period of a sequence (`IsPeriodicWith`, `seqPeriod`, `HasFullPeriod`) -/

section Period

variable {α : Type*}

/-- A length-`k` word `s : Fin k → α` is periodic with period `d` if `0 < d`, `d ∣ k`, and
`(shiftE^[d]) s = s`. -/
def IsPeriodicWith {k : ℕ} (s : Fin k → α) (d : ℕ) : Prop :=
  0 < d ∧ d ∣ k ∧ (shiftE^[d]) s = s

/-- Unfolding `IsPeriodicWith`. -/
@[simp, grind =]
theorem isPeriodicWith_iff {k : ℕ} {s : Fin k → α} {d : ℕ} :
    IsPeriodicWith s d ↔ 0 < d ∧ d ∣ k ∧ (shiftE^[d]) s = s :=
  Iff.rfl

/-- Every word of positive length `k` is periodic with period `k`. -/
theorem isPeriodicWith_self {k : ℕ} (hk : 0 < k) (s : Fin k → α) : IsPeriodicWith s k :=
  ⟨hk, dvd_refl k, shiftE_iterate_self s⟩

/-- The minimal shift period of a word `s : Fin k → α`, defined as the smallest positive divisor
`d ∣ k` satisfying `(shiftE^[d]) s = s` (and `0` when `k = 0`). -/
noncomputable def seqPeriod {k : ℕ} (s : Fin k → α) : ℕ := by
  classical
  exact if h : ∃ d, IsPeriodicWith s d then Nat.find h else 0

/-- For `0 < k`, `seqPeriod s` satisfies `IsPeriodicWith s (seqPeriod s)`. -/
theorem isPeriodicWith_seqPeriod {k : ℕ} (hk : 0 < k) (s : Fin k → α) :
    IsPeriodicWith s (seqPeriod s) := by
  classical
  have hex : ∃ d, IsPeriodicWith s d := ⟨k, isPeriodicWith_self hk s⟩
  unfold seqPeriod
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- For `0 < k`, `0 < seqPeriod s`. -/
theorem seqPeriod_pos {k : ℕ} (hk : 0 < k) (s : Fin k → α) : 0 < seqPeriod s :=
  (isPeriodicWith_seqPeriod hk s).1

/-- For `0 < k`, `seqPeriod s` divides `k`. -/
theorem seqPeriod_dvd {k : ℕ} (hk : 0 < k) (s : Fin k → α) : seqPeriod s ∣ k :=
  (isPeriodicWith_seqPeriod hk s).2.1

/-- For `0 < k`, `seqPeriod s ≤ k`. -/
theorem seqPeriod_le {k : ℕ} (hk : 0 < k) (s : Fin k → α) : seqPeriod s ≤ k :=
  Nat.le_of_dvd hk (seqPeriod_dvd hk s)

/-- Shifting `s` by `seqPeriod s` returns `s`. -/
@[simp]
theorem shiftE_iterate_seqPeriod {k : ℕ} (s : Fin k → α) :
    (shiftE^[seqPeriod s]) s = s := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Subsingleton.elim _ _
  · exact (isPeriodicWith_seqPeriod hk s).2.2

/-- Minimality of `seqPeriod s`: if `IsPeriodicWith s d`, then `seqPeriod s ≤ d`. -/
theorem seqPeriod_min {k : ℕ} (s : Fin k → α) {d : ℕ} (hd : IsPeriodicWith s d) :
    seqPeriod s ≤ d := by
  classical
  have hex : ∃ d, IsPeriodicWith s d := ⟨d, hd⟩
  unfold seqPeriod
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex hd

/-- If `(f^[a]) x = x`, then `(f^[a * q]) x = x` for every `q : ℕ`. -/
theorem iterate_mul_eq_self {X : Type*} {f : X → X} {x : X} {a : ℕ}
    (ha : (f^[a]) x = x) (q : ℕ) : (f^[a * q]) x = x := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, ha, ih]

/-- If `(f^[a]) x = x` and `(f^[b]) x = x`, then `(f^[Nat.gcd a b]) x = x`. -/
theorem iterate_gcd_eq_self {X : Type*} {f : X → X} {x : X} {a b : ℕ}
    (ha : (f^[a]) x = x) (hb : (f^[b]) x = x) : (f^[Nat.gcd a b]) x = x := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ ha
    have hmod := hb
    conv_lhs at hmod =>
      rw [← Nat.mod_add_div b a, Function.iterate_add_apply, iterate_mul_eq_self ha]
    exact hmod

/-- The minimal period `seqPeriod s` divides `d` if and only if `(shiftE^[d]) s = s`. -/
theorem seqPeriod_dvd_iff {k : ℕ} (hk : 0 < k) (s : Fin k → α) {d : ℕ} :
    seqPeriod s ∣ d ↔ (shiftE^[d]) s = s := by
  constructor
  · rintro ⟨q, rfl⟩
    exact iterate_mul_eq_self (shiftE_iterate_seqPeriod s) q
  · intro hd
    set p := seqPeriod s
    have hp_pos : 0 < p := seqPeriod_pos hk s
    have hp_dvd : p ∣ k := seqPeriod_dvd hk s
    have hgcd_fix : (shiftE^[Nat.gcd p d]) s = s :=
      iterate_gcd_eq_self (shiftE_iterate_seqPeriod s) hd
    have hgcd_per : IsPeriodicWith s (Nat.gcd p d) :=
      ⟨Nat.gcd_pos_of_pos_left d hp_pos, dvd_trans (Nat.gcd_dvd_left p d) hp_dvd, hgcd_fix⟩
    have hle : p ≤ Nat.gcd p d := seqPeriod_min s hgcd_per
    have hge : Nat.gcd p d ≤ p := Nat.le_of_dvd hp_pos (Nat.gcd_dvd_left p d)
    have hgcd_eq : Nat.gcd p d = p := le_antisymm hge hle
    exact hgcd_eq ▸ Nat.gcd_dvd_right p d

/-- For `0 < k`, `IsPeriodicWith s d` holds iff `d ∣ k` and `seqPeriod s ∣ d`. -/
theorem isPeriodicWith_iff_seqPeriod_dvd {k : ℕ} (hk : 0 < k) (s : Fin k → α) {d : ℕ} :
    IsPeriodicWith s d ↔ d ∣ k ∧ seqPeriod s ∣ d := by
  rw [isPeriodicWith_iff, ← seqPeriod_dvd_iff hk s]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨Nat.pos_of_dvd_of_pos h1 hk, h1, h2⟩⟩

/-- `(shiftE^[a]) s = (shiftE^[b]) s` if and only if `a ≡ b [MOD seqPeriod s]`. -/
theorem shiftE_iterate_eq_iff_modEq_seqPeriod {k : ℕ} (hk : 0 < k) (s : Fin k → α) {a b : ℕ} :
    (shiftE^[a]) s = (shiftE^[b]) s ↔ a ≡ b [MOD seqPeriod s] := by
  wlog hab : a ≤ b generalizing a b
  · rw [eq_comm, this (Nat.le_of_not_le hab), Nat.ModEq.comm]
  have hba : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  conv_lhs => rw [hba, Function.iterate_add_apply]
  rw [(shiftE_iterate_bijective a).injective.eq_iff, eq_comm, ← seqPeriod_dvd_iff hk s,
    Nat.modEq_iff_dvd' hab]

/-- `IsPeriodicWith` is invariant under `shiftE`. -/
theorem isPeriodicWith_shiftE {k : ℕ} (s : Fin k → α) (d : ℕ) :
    IsPeriodicWith (shiftE s) d ↔ IsPeriodicWith s d := by
  simp only [isPeriodicWith_iff, shiftE_iterate_shiftE, shiftE_bijective.injective.eq_iff]

/-- The minimal period `seqPeriod` is invariant under `shiftE`. -/
@[simp]
theorem seqPeriod_shiftE {k : ℕ} (s : Fin k → α) : seqPeriod (shiftE s) = seqPeriod s := by
  classical
  have hpred : IsPeriodicWith (shiftE s) = IsPeriodicWith s :=
    funext fun d ↦ propext (isPeriodicWith_shiftE s d)
  unfold seqPeriod
  simp only [hpred]

/-- The minimal period `seqPeriod` is invariant under `shiftE^[r]`. -/
@[simp]
theorem seqPeriod_shiftE_iterate {k : ℕ} (r : ℕ) (s : Fin k → α) :
    seqPeriod ((shiftE^[r]) s) = seqPeriod s := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', seqPeriod_shiftE, ih]

/-- The minimal period `seqPeriod` is invariant under `wordRotate k r`. -/
@[simp]
theorem seqPeriod_wordRotate {k : ℕ} (r : ℕ) (s : Fin k → α) :
    seqPeriod (wordRotate k r s) = seqPeriod s := by
  rw [← seqPeriod_shiftE_iterate r (wordRotate k r s), shiftE_iterate_wordRotate]

/-- A word `s : Fin k → α` has **full period** (is aperiodic / primitive) if `seqPeriod s = k`. -/
def HasFullPeriod {k : ℕ} (s : Fin k → α) : Prop :=
  seqPeriod s = k

/-- Unfolding `HasFullPeriod`. -/
@[simp, grind =]
theorem hasFullPeriod_iff {k : ℕ} {s : Fin k → α} : HasFullPeriod s ↔ seqPeriod s = k :=
  Iff.rfl

/-- `HasFullPeriod` is invariant under `shiftE`. -/
theorem hasFullPeriod_shiftE {k : ℕ} (s : Fin k → α) :
    HasFullPeriod (shiftE s) ↔ HasFullPeriod s := by
  simp only [hasFullPeriod_iff, seqPeriod_shiftE]

/-- `HasFullPeriod` is invariant under `shiftE^[r]`. -/
theorem hasFullPeriod_shiftE_iterate {k : ℕ} (r : ℕ) (s : Fin k → α) :
    HasFullPeriod ((shiftE^[r]) s) ↔ HasFullPeriod s := by
  simp only [hasFullPeriod_iff, seqPeriod_shiftE_iterate]

/-- `HasFullPeriod` is invariant under `wordRotate k r`. -/
theorem hasFullPeriod_wordRotate {k : ℕ} (r : ℕ) (s : Fin k → α) :
    HasFullPeriod (wordRotate k r s) ↔ HasFullPeriod s := by
  simp only [hasFullPeriod_iff, seqPeriod_wordRotate]

/-- For `0 < k`, a full-period word satisfies `(shiftE^[d]) s = s ↔ k ∣ d`. -/
theorem HasFullPeriod.shiftE_iterate_eq_self_iff {k : ℕ} (hk : 0 < k) {s : Fin k → α}
    (hs : HasFullPeriod s) {d : ℕ} : (shiftE^[d]) s = s ↔ k ∣ d := by
  rw [← seqPeriod_dvd_iff hk s, hs]

/-- For `0 < k`, a full-period word satisfies `(shiftE^[a]) s = (shiftE^[b]) s ↔ a % k = b % k`.
-/
theorem HasFullPeriod.shiftE_iterate_eq_iff_mod_eq {k : ℕ} (hk : 0 < k) {s : Fin k → α}
    (hs : HasFullPeriod s) {a b : ℕ} :
    (shiftE^[a]) s = (shiftE^[b]) s ↔ a % k = b % k := by
  rw [shiftE_iterate_eq_iff_modEq_seqPeriod hk s, hs, Nat.ModEq]

/-- Decidability of `IsPeriodicWith` when `[DecidableEq α]`. -/
instance instDecidablePredIsPeriodicWith [DecidableEq α] {k : ℕ} (s : Fin k → α) :
    DecidablePred (IsPeriodicWith s) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end Period

/-! ### 3. Constant words, binary complement, difference $\mathbf{D}$, and $\text{CCR}_n$ -/

section OperatorsAndCcr

/-- The constant word of length `k` with every coordinate equal to `c`. -/
def constWord {α : Type*} (k : ℕ) (c : α) : Fin k → α :=
  fun _ ↦ c

/-- Defining equation for `constWord`. -/
theorem constWord_def {α : Type*} (k : ℕ) (c : α) : constWord k c = fun _ ↦ c :=
  rfl

/-- Coordinate evaluation of `constWord`. -/
@[simp, grind =]
theorem constWord_apply {α : Type*} (k : ℕ) (c : α) (i : Fin k) : constWord k c i = c :=
  rfl

/-- Shifting a constant word leaves it unchanged. -/
@[simp]
theorem shiftE_constWord {α : Type*} (k : ℕ) (c : α) : shiftE (constWord k c) = constWord k c :=
  rfl

/-- Iteratively shifting a constant word leaves it unchanged. -/
@[simp]
theorem shiftE_iterate_constWord {α : Type*} (r k : ℕ) (c : α) :
    (shiftE^[r]) (constWord k c) = constWord k c := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, shiftE_constWord]

/-- The binary bitwise complement $\bar{S} = S + \mathbf{1}$ on `Fin k → ZMod 2`. -/
def wordCompl {k : ℕ} (s : Fin k → ZMod 2) : Fin k → ZMod 2 :=
  s + constWord k 1

/-- Defining equation for `wordCompl`. -/
theorem wordCompl_def {k : ℕ} (s : Fin k → ZMod 2) : wordCompl s = s + constWord k 1 :=
  rfl

/-- Coordinate evaluation of `wordCompl`. -/
@[simp, grind =]
theorem wordCompl_apply {k : ℕ} (s : Fin k → ZMod 2) (i : Fin k) :
    wordCompl s i = s i + 1 :=
  rfl

theorem zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

theorem zmod_two_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  revert x y; decide

theorem pi_zmod_two_add_self {ι : Type*} (u : ι → ZMod 2) : u + u = 0 :=
  funext fun i ↦ zmod_two_add_self (u i)

theorem pi_zmod_two_sub_eq_add {ι : Type*} (u v : ι → ZMod 2) : u - v = u + v :=
  funext fun i ↦ zmod_two_sub_eq_add (u i) (v i)

/-- Bitwise complement is an involution on `Fin k → ZMod 2`. -/
@[simp]
theorem wordCompl_wordCompl {k : ℕ} (s : Fin k → ZMod 2) : wordCompl (wordCompl s) = s := by
  ext i
  simp only [wordCompl_apply, add_assoc, zmod_two_add_self, add_zero]

/-- `shiftE` commutes with `wordCompl`. -/
@[simp]
theorem shiftE_wordCompl {k : ℕ} (s : Fin k → ZMod 2) :
    shiftE (wordCompl s) = wordCompl (shiftE s) :=
  rfl

/-- `shiftE^[r]` commutes with `wordCompl`. -/
@[simp]
theorem shiftE_iterate_wordCompl {k : ℕ} (r : ℕ) (s : Fin k → ZMod 2) :
    (shiftE^[r]) (wordCompl s) = wordCompl ((shiftE^[r]) s) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, shiftE_wordCompl, Function.iterate_succ_apply']

/-- `wordRotate k r` commutes with `wordCompl`. -/
@[simp]
theorem wordRotate_wordCompl {k : ℕ} (r : ℕ) (s : Fin k → ZMod 2) :
    wordRotate k r (wordCompl s) = wordCompl (wordRotate k r s) :=
  rfl

/-- For `0 < k`, `wordCompl s ≠ s`. -/
theorem wordCompl_ne_self {k : ℕ} (hk : 0 < k) (s : Fin k → ZMod 2) : wordCompl s ≠ s := by
  intro h
  have h0 := congrFun h ⟨0, hk⟩
  rw [wordCompl_apply] at h0
  have hne : ∀ x : ZMod 2, x + 1 ≠ x := by decide
  exact hne (s ⟨0, hk⟩) h0

/-- The cyclic difference operator $\mathbf{D} = \mathbf{E} - \mathbf{1}$ sending
$[s_0, s_1, \ldots, s_{k-1}]$ to $[s_1 - s_0, s_2 - s_1, \ldots, s_0 - s_{k-1}]$. -/
def diffD {R : Type*} [AddGroup R] {k : ℕ} (s : Fin k → R) : Fin k → R :=
  shiftE s - s

/-- Defining equation for `diffD`. -/
theorem diffD_def {R : Type*} [AddGroup R] {k : ℕ} (s : Fin k → R) :
    diffD s = shiftE s - s :=
  rfl

/-- Coordinate evaluation of `diffD`. -/
@[simp, grind =]
theorem diffD_apply {R : Type*} [AddGroup R] {k : ℕ} (s : Fin k → R) (i : Fin k) :
    diffD s i = s (TauCeti.cyclicShiftPerm k i) - s i :=
  rfl

/-- `diffD` is additive over any commutative additive group. -/
theorem diffD_add {R : Type*} [AddCommGroup R] {k : ℕ} (s t : Fin k → R) :
    diffD (s + t) = diffD s + diffD t := by
  ext i
  simp only [diffD_apply, Pi.add_apply]
  abel

/-- `diffD` preserves subtraction over any commutative additive group. -/
theorem diffD_sub {R : Type*} [AddCommGroup R] {k : ℕ} (s t : Fin k → R) :
    diffD (s - t) = diffD s - diffD t := by
  ext i
  simp only [diffD_apply, Pi.sub_apply]
  abel

/-- `diffD` maps `0` to `0`. -/
@[simp]
theorem diffD_zero {R : Type*} [AddGroup R] {k : ℕ} : diffD (0 : Fin k → R) = 0 := by
  ext i
  simp

/-- `diffD` vanishes on every constant word. -/
@[simp]
theorem diffD_constWord {R : Type*} [AddGroup R] (k : ℕ) (c : R) :
    diffD (constWord k c) = 0 := by
  ext i
  simp

/-- `diffD` commutes with `shiftE`. -/
theorem diffD_shiftE {R : Type*} [AddGroup R] {k : ℕ} (s : Fin k → R) :
    diffD (shiftE s) = shiftE (diffD s) :=
  rfl

/-- `diffD` commutes with `shiftE^[r]`. -/
theorem diffD_shiftE_iterate {R : Type*} [AddGroup R] {k : ℕ} (r : ℕ) (s : Fin k → R) :
    diffD ((shiftE^[r]) s) = (shiftE^[r]) (diffD s) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', diffD_shiftE, ih, Function.iterate_succ_apply']

/-- Over `ZMod 2`, `diffD s = shiftE s + s`. -/
theorem diffD_eq_shiftE_add {k : ℕ} (s : Fin k → ZMod 2) : diffD s = shiftE s + s :=
  pi_zmod_two_sub_eq_add (shiftE s) s

/-- `diffD` is invariant under `wordCompl`. -/
@[simp]
theorem diffD_wordCompl {k : ℕ} (s : Fin k → ZMod 2) : diffD (wordCompl s) = diffD s := by
  rw [wordCompl_def, diffD_add, diffD_constWord, add_zero]

/-- For `0 < k`, `diffD s = 0` if and only if `s` is a constant word `constWord k (s ⟨0, hk⟩)`. -/
theorem diffD_eq_zero_iff_eq_constWord {R : Type*} [AddGroup R] {k : ℕ} (hk : 0 < k)
    (s : Fin k → R) : diffD s = 0 ↔ s = constWord k (s ⟨0, hk⟩) := by
  have : NeZero k := ⟨hk.ne'⟩
  rw [diffD_def, sub_eq_zero]
  change (shiftE^[1]) s = s ↔ s = constWord k (s ⟨0, hk⟩)
  rw [shiftE_iterate_eq_self_iff_mod_gcd]
  simp only [Nat.gcd_one_right, Nat.mod_one]
  exact ⟨fun h ↦ funext fun i ↦ h i, fun h i ↦ by rw [h]; rfl⟩

/-- A **feedback shift register** of order `n` over an alphabet `α` ($\text{FSR}_n$), specified by
its feedback function `feedback : (Fin n → α) → α`. -/
structure FeedbackShiftRegister (α : Type*) (n : ℕ) where
  /-- The feedback function $f(x_1, \ldots, x_n)$ computing the next register entry. -/
  feedback : (Fin n → α) → α

/-- Single state-transition step of an $\text{FSR}_n$, shifting $(x_0, x_1, \ldots, x_{n-1})$ to
$(x_1, \ldots, x_{n-1}, f(x_0, \ldots, x_{n-1}))$. -/
def FeedbackShiftRegister.step {α : Type*} {n : ℕ}
    (fsr : FeedbackShiftRegister α n) (x : Fin n → α) : Fin n → α :=
  fun (i : Fin n) ↦ if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else fsr.feedback x

/-- Defining equation for `FeedbackShiftRegister.step`. -/
theorem FeedbackShiftRegister.step_def {α : Type*} {n : ℕ}
    (fsr : FeedbackShiftRegister α n) (x : Fin n → α) :
    fsr.step x = fun (i : Fin n) ↦ if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else fsr.feedback x :=
  rfl

/-- Coordinate evaluation of `FeedbackShiftRegister.step`. -/
@[simp, grind =]
theorem FeedbackShiftRegister.step_apply {α : Type*} {n : ℕ}
    (fsr : FeedbackShiftRegister α n) (x : Fin n → α) (i : Fin n) :
    fsr.step x i = if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else fsr.feedback x :=
  rfl

/-- The **complemented cycling register** $\text{CCR}_n$ of order `n` over $\mathbb{Z}_2$, with
feedback function $f(x_1, \ldots, x_n) = x_1 + 1$. -/
def ccrRegister (n : ℕ) [NeZero n] : FeedbackShiftRegister (ZMod 2) n where
  feedback x := x ⟨0, NeZero.pos n⟩ + 1

/-- Defining equation for `ccrRegister`. -/
theorem ccrRegister_def (n : ℕ) [NeZero n] :
    ccrRegister n = ⟨fun x ↦ x ⟨0, NeZero.pos n⟩ + 1⟩ :=
  rfl

/-- Evaluation of the feedback function of `ccrRegister n`. -/
@[simp, grind =]
theorem ccrRegister_feedback {n : ℕ} [NeZero n] (x : Fin n → ZMod 2) :
    (ccrRegister n).feedback x = x ⟨0, NeZero.pos n⟩ + 1 :=
  rfl

/-- A binary word `s : Fin (2 * n) → ZMod 2` is generated by $\text{CCR}_n$ (`IsCcrWord s`) if
shifting by `n` positions complements the word: $\mathbf{E}^n S = \bar{S}$ ($S = [X, \bar{X}]$). -/
def IsCcrWord {n : ℕ} (s : Fin (2 * n) → ZMod 2) : Prop :=
  (shiftE^[n]) s = wordCompl s

/-- Unfolding `IsCcrWord`. -/
@[simp, grind =]
theorem isCcrWord_iff {n : ℕ} {s : Fin (2 * n) → ZMod 2} :
    IsCcrWord s ↔ (shiftE^[n]) s = wordCompl s :=
  Iff.rfl

/-- Decidability of `IsCcrWord`. -/
instance instDecidablePredIsCcrWord {n : ℕ} : DecidablePred (IsCcrWord (n := n)) :=
  fun s ↦ inferInstanceAs (Decidable ((shiftE^[n]) s = wordCompl s))

/-- `IsCcrWord` is preserved under `shiftE`. -/
theorem IsCcrWord.shiftE {n : ℕ} {s : Fin (2 * n) → ZMod 2} (hs : IsCcrWord s) :
    IsCcrWord (Papers.arxiv_2512_09655.shiftE s) := by
  rw [isCcrWord_iff, shiftE_iterate_shiftE, hs, shiftE_wordCompl]

/-- `IsCcrWord` is preserved under `shiftE^[r]`. -/
theorem IsCcrWord.shiftE_iterate {n : ℕ} (r : ℕ) {s : Fin (2 * n) → ZMod 2} (hs : IsCcrWord s) :
    IsCcrWord ((Papers.arxiv_2512_09655.shiftE^[r]) s) := by
  induction r with
  | zero => exact hs
  | succ r ih => rw [Function.iterate_succ_apply']; exact ih.shiftE

/-- `IsCcrWord` is preserved under `wordRotate (2 * n) r`. -/
theorem IsCcrWord.wordRotate {n : ℕ} (r : ℕ) {s : Fin (2 * n) → ZMod 2} (hs : IsCcrWord s) :
    IsCcrWord (_root_.wordRotate (2 * n) r s) := by
  rw [isCcrWord_iff]
  apply (shiftE_iterate_bijective r).injective
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
    shiftE_iterate_wordRotate, hs, shiftE_iterate_wordCompl, shiftE_iterate_wordRotate]

/-- `IsCcrWord` is preserved under `wordCompl`. -/
theorem IsCcrWord.wordCompl {n : ℕ} {s : Fin (2 * n) → ZMod 2} (hs : IsCcrWord s) :
    IsCcrWord (Papers.arxiv_2512_09655.wordCompl s) := by
  rw [isCcrWord_iff, shiftE_iterate_wordCompl, hs]

/-- The $\text{CCR}_n$ extension map sending an initial state $X \in \mathbb{Z}_2^n$ to the
length-$2n$ word $[X, \bar{X}] \in \mathbb{Z}_2^{2n}$. -/
def ccrExtend {n : ℕ} (x : Fin n → ZMod 2) : Fin (2 * n) → ZMod 2 :=
  fun (i : Fin (2 * n)) ↦ if h : i.1 < n then x ⟨i.1, h⟩ else x ⟨i.1 - n, by omega⟩ + 1

/-- Defining equation for `ccrExtend`. -/
theorem ccrExtend_def {n : ℕ} (x : Fin n → ZMod 2) :
    ccrExtend x =
      fun (i : Fin (2 * n)) ↦ if h : i.1 < n then x ⟨i.1, h⟩ else x ⟨i.1 - n, by omega⟩ + 1 :=
  rfl

/-- Coordinate evaluation of `ccrExtend`. -/
@[simp, grind =]
theorem ccrExtend_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin (2 * n)) :
    ccrExtend x i =
      if h : i.1 < n then x ⟨i.1, h⟩ else x ⟨i.1 - n, by omega⟩ + 1 :=
  rfl

/-- For every `x : Fin n → ZMod 2`, `ccrExtend x` satisfies `IsCcrWord`. -/
theorem isCcrWord_ccrExtend {n : ℕ} (x : Fin n → ZMod 2) : IsCcrWord (ccrExtend x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · have : NeZero (2 * n) := ⟨by omega⟩
    ext i
    rw [shiftE_iterate_apply_val, wordCompl_apply, ccrExtend_apply, ccrExtend_apply]
    by_cases hi : i.1 < n
    · have hmod : (i.1 + n) % (2 * n) = i.1 + n := Nat.mod_eq_of_lt (by omega)
      have hnot : ¬ (i.1 + n) % (2 * n) < n := by omega
      simp only [hi, hnot, ↓reduceDIte]
      congr 2; ext; dsimp; omega
    · have hmod : (i.1 + n) % (2 * n) = i.1 - n := by
        rw [show i.1 + n = (i.1 - n) + 2 * n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hlt : (i.1 + n) % (2 * n) < n := by omega
      simp only [hi, hlt, ↓reduceDIte, add_assoc, zmod_two_add_self, add_zero]
      congr 1; ext; exact hmod

/-- Canonical equivalence between initial states `Fin n → ZMod 2` of $\text{CCR}_n$ and
$\text{CCR}_n$-generated words `{s : Fin (2 * n) → ZMod 2 // IsCcrWord s}`. -/
def ccrExtendEquiv (n : ℕ) :
    (Fin n → ZMod 2) ≃ {s : Fin (2 * n) → ZMod 2 // IsCcrWord s} where
  toFun x := ⟨ccrExtend x, isCcrWord_ccrExtend x⟩
  invFun s i := s.1 ⟨i.1, by omega⟩
  left_inv x := funext fun i ↦ by simp [i.2]
  right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| funext fun i ↦ by
    dsimp only
    rw [ccrExtend_apply]
    split_ifs with hi
    · rfl
    · have hn : 0 < n := by omega
      have : NeZero (2 * n) := ⟨by omega⟩
      have hval := congrFun hs ⟨i.1 - n, by omega⟩
      rw [shiftE_iterate_apply_val, wordCompl_apply] at hval
      rw [← hval]
      congr 1; ext; dsimp
      rw [show i.1 - n + n = i.1 by omega, Nat.mod_eq_of_lt i.2]

theorem ccrExtendEquiv_apply {n : ℕ} (x : Fin n → ZMod 2) :
    (ccrExtendEquiv n x).1 = ccrExtend x :=
  rfl

theorem ccrExtendEquiv_symm_apply {n : ℕ}
    (s : {s : Fin (2 * n) → ZMod 2 // IsCcrWord s}) (i : Fin n) :
    (ccrExtendEquiv n).symm s i = s.1 ⟨i.1, by omega⟩ :=
  rfl

/-- `ccrExtend` is injective. -/
theorem ccrExtend_injective {n : ℕ} : Function.Injective (ccrExtend (n := n)) := by
  intro x y h
  have heq : ccrExtendEquiv n x = ccrExtendEquiv n y := Subtype.ext h
  exact (ccrExtendEquiv n).injective heq

/-- Two `IsCcrWord` sequences are equal iff they agree on their first `n` coordinates. -/
theorem IsCcrWord.ext_prefix {n : ℕ} {s₁ s₂ : Fin (2 * n) → ZMod 2}
    (hs₁ : IsCcrWord s₁) (hs₂ : IsCcrWord s₂)
    (h : ∀ i : Fin n, s₁ ⟨i.1, by omega⟩ = s₂ ⟨i.1, by omega⟩) : s₁ = s₂ := by
  have heq : (⟨s₁, hs₁⟩ : {s // IsCcrWord s}) = ⟨s₂, hs₂⟩ :=
    (ccrExtendEquiv n).symm.injective (funext h)
  exact congrArg Subtype.val heq

/-- `ccrExtend` intertwines the $\text{CCR}_n$ register step `(ccrRegister n).step` with `shiftE`.
-/
theorem shiftE_ccrExtend {n : ℕ} [NeZero n] (x : Fin n → ZMod 2) :
    shiftE (ccrExtend x) = ccrExtend ((ccrRegister n).step x) := by
  have hn : 0 < n := NeZero.pos n
  have : NeZero (2 * n) := ⟨by omega⟩
  refine (isCcrWord_ccrExtend x).shiftE.ext_prefix (isCcrWord_ccrExtend _) fun i ↦ ?_
  rw [shiftE_apply_val, ccrExtend_apply, ccrExtend_apply]
  have hmod : (i.1 + 1) % (2 * n) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
  simp only [i.2, ↓reduceDIte, FeedbackShiftRegister.step_apply, ccrRegister_feedback]
  by_cases hi1 : i.1 + 1 < n
  · have hlt : (i.1 + 1) % (2 * n) < n := by omega
    simp only [hi1, hlt, ↓reduceDIte]
    congr 1; ext; exact hmod
  · have hnot : ¬ (i.1 + 1) % (2 * n) < n := by omega
    simp only [hi1, hnot, ↓reduceDIte]
    congr 2; ext; dsimp; omega

/-- Iterating `shiftE` on `ccrExtend x` corresponds to iterating `(ccrRegister n).step` on `x`. -/
theorem shiftE_iterate_ccrExtend {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n → ZMod 2) :
    (shiftE^[k]) (ccrExtend x) = ccrExtend (((ccrRegister n).step^[k]) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, shiftE_ccrExtend]

/-- The $\mathrm{CCR}_n$ register returns to its initial state `x` after `k` steps iff
`seqPeriod (ccrExtend x) ∣ k`. -/
theorem ccrRegister_step_iterate_eq_self_iff {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n → ZMod 2) :
    ((ccrRegister n).step^[k]) x = x ↔ seqPeriod (ccrExtend x) ∣ k := by
  have h2n : 0 < 2 * n := by have := NeZero.pos n; omega
  rw [seqPeriod_dvd_iff h2n, shiftE_iterate_ccrExtend, ccrExtend_injective.eq_iff]

/-- The consecutive feedback outputs $x_{n+1}$ of $\mathrm{CCR}_n$ starting from initial state `x`
form the cyclic shift `(shiftE^[n]) (ccrExtend x)` of the generated word `ccrExtend x`. -/
theorem ccrRegister_feedback_step_iterate {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n → ZMod 2) :
    (ccrRegister n).feedback (((ccrRegister n).step^[k]) x) =
      (shiftE^[n]) (ccrExtend x) ⟨k % (2 * n), Nat.mod_lt _ (by have := NeZero.pos n; omega)⟩ := by
  have hn : 0 < n := NeZero.pos n
  have h2n : 0 < 2 * n := by omega
  have : NeZero (2 * n) := ⟨h2n.ne'⟩
  rw [ccrRegister_feedback, isCcrWord_ccrExtend, wordCompl_apply]
  have h0 := congrFun (shiftE_iterate_ccrExtend k x) ⟨0, h2n⟩
  rw [shiftE_iterate_apply_val, zero_add] at h0
  have h0' : ccrExtend (((ccrRegister n).step^[k]) x) ⟨0, h2n⟩ =
      (((ccrRegister n).step^[k]) x) ⟨0, hn⟩ := by
    simp [ccrExtend_apply, hn]
  rw [← h0', ← h0]

/-- Two initial states `x, y : Fin n → ZMod 2` lie on the same $\mathrm{CCR}_n$ transition cycle
if and only if `ccrExtend x` and `ccrExtend y` define the same cyclic sequence in `CcrSequence n`.
-/
theorem ccrRegister_step_orbit_iff_necklace_eq {n : ℕ} [NeZero n] (x y : Fin n → ZMod 2) :
    (∃ k : ℕ, ((ccrRegister n).step^[k]) x = y) ↔
      Necklace.mk (ccrExtend x) = Necklace.mk (ccrExtend y) := by
  rw [necklace_mk_eq_mk_iff_exists_shiftE]
  refine exists_congr fun k ↦ ?_
  rw [shiftE_iterate_ccrExtend, ccrExtend_injective.eq_iff]


/-- Lift of `IsCcrWord` to cyclic equivalence classes in `Necklace (ZMod 2) (2 * n)`. -/
def NecklaceIsCcr {n : ℕ} (q : Necklace (ZMod 2) (2 * n)) : Prop :=
  Quotient.liftOn q IsCcrWord fun _ _ ⟨k, hk⟩ ↦
    propext ⟨fun hu ↦ hk ▸ hu.wordRotate k, fun hv ↦ by
      obtain ⟨r, hr⟩ := (necklaceSetoid (ZMod 2) (2 * n)).iseqv.symm ⟨k, hk⟩
      exact hr ▸ hv.wordRotate r⟩

@[simp, grind =]
theorem necklaceIsCcr_mk {n : ℕ} (s : Fin (2 * n) → ZMod 2) :
    NecklaceIsCcr (Necklace.mk s) ↔ IsCcrWord s :=
  Iff.rfl

/-- The type of cyclic sequences generated by $\text{CCR}_n$, i.e., necklace equivalence classes in
`Necklace (ZMod 2) (2 * n)` satisfying `IsCcrWord`. -/
def CcrSequence (n : ℕ) : Type :=
  {q : Necklace (ZMod 2) (2 * n) // NecklaceIsCcr q}

noncomputable instance instFintypeCcrSequence (n : ℕ) : Fintype (CcrSequence n) := by
  classical
  dsimp [CcrSequence]
  infer_instance

/-- The number $Z^*(n)$ of cyclic sequences generated by $\text{CCR}_n$. -/
noncomputable def ccrSeqCount (n : ℕ) : ℕ :=
  Fintype.card (CcrSequence n)

/-- Defining equation for `ccrSeqCount`. -/
theorem ccrSeqCount_def (n : ℕ) : ccrSeqCount n = Fintype.card (CcrSequence n) :=
  rfl

/-- A length-`d` binary word `s : Fin d → ZMod 2` is a **primitive binary self-dual sequence** of
period `d` if it has full minimal period `d` and `(shiftE^[d / 2]) s = wordCompl s`. -/
def IsPrimitiveBinarySds {d : ℕ} (s : Fin d → ZMod 2) : Prop :=
  HasFullPeriod s ∧ (shiftE^[d / 2]) s = wordCompl s

/-- Unfolding `IsPrimitiveBinarySds`. -/
@[simp, grind =]
theorem isPrimitiveBinarySds_iff {d : ℕ} {s : Fin d → ZMod 2} :
    IsPrimitiveBinarySds s ↔ HasFullPeriod s ∧ (shiftE^[d / 2]) s = wordCompl s :=
  Iff.rfl

/-- If `(shiftE^[r]) s = wordCompl s`, then `(shiftE^[2 * r]) s = s`. -/
theorem shiftE_iterate_two_mul_of_eq_wordCompl {d : ℕ} {s : Fin d → ZMod 2} {r : ℕ}
    (hr : (shiftE^[r]) s = wordCompl s) : (shiftE^[2 * r]) s = s := by
  rw [two_mul, Function.iterate_add_apply, hr, shiftE_iterate_wordCompl, hr, wordCompl_wordCompl]

/-- For `0 < d`, if `(shiftE^[r]) s = wordCompl s`, then `seqPeriod s ∣ 2 * r` and
`¬ (seqPeriod s ∣ r)`. -/
theorem seqPeriod_dvd_two_mul_and_not_dvd_of_eq_wordCompl {d : ℕ} (hd : 0 < d)
    {s : Fin d → ZMod 2} {r : ℕ} (hr : (shiftE^[r]) s = wordCompl s) :
    seqPeriod s ∣ 2 * r ∧ ¬ (seqPeriod s ∣ r) := by
  rw [seqPeriod_dvd_iff hd s, seqPeriod_dvd_iff hd s]
  refine ⟨shiftE_iterate_two_mul_of_eq_wordCompl hr, ?_⟩
  rw [hr]
  exact wordCompl_ne_self hd s

/-- Any divisor `p ∣ 2 * r` with `¬ (p ∣ r)` satisfies `2 ∣ p`, `p / 2 ∣ r`, and
`r % p = p / 2`. -/
theorem even_and_mod_eq_half_of_dvd_two_mul_of_not_dvd {p r : ℕ}
    (hdvd : p ∣ 2 * r) (hndvd : ¬ p ∣ r) :
    2 ∣ p ∧ p / 2 ∣ r ∧ r % p = p / 2 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_odd : Odd q := by
    rw [Nat.odd_iff]
    by_contra hq0
    have hq_even : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨k, rfl⟩ := hq_even
    have h2r : 2 * r = 2 * (p * k) := by rw [hq]; ring
    exact hndvd ⟨k, by omega⟩
  obtain ⟨k, rfl⟩ := hq_odd
  have hp_even : 2 ∣ p := by
    have h2 : 2 ∣ p * (2 * k + 1) := ⟨r, hq.symm⟩
    exact (Nat.Prime.dvd_mul Nat.prime_two).mp h2 |>.resolve_right (by omega)
  have hp2 : 2 * (p / 2) = p := Nat.mul_div_cancel' hp_even
  have h2r_eq : 2 * r = 2 * ((p / 2) * (2 * k + 1)) := by
    calc
      2 * r = p * (2 * k + 1) := hq
      _ = (2 * (p / 2)) * (2 * k + 1) := by rw [hp2]
      _ = 2 * ((p / 2) * (2 * k + 1)) := by ring
  have hr_eq : r = (p / 2) * (2 * k + 1) := by omega
  have hr_decomp : r = p / 2 + p * k := by
    calc
      r = (p / 2) * (2 * k + 1) := hr_eq
      _ = p / 2 + (2 * (p / 2)) * k := by ring
      _ = p / 2 + p * k := by rw [hp2]
  have hp_pos : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp at hq; omega
    · exact hp
  refine ⟨hp_even, ⟨2 * k + 1, hr_eq⟩, ?_⟩
  rw [hr_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.div_lt_self hp_pos (by decide))]

/-- A word `s : Fin d → ZMod 2` is a primitive binary self-dual sequence of period `d` if and only
if it has full period `d` and some cyclic shift `(shiftE^[r]) s` equals `wordCompl s`. -/
theorem isPrimitiveBinarySds_iff_exists_shiftE_eq_wordCompl {d : ℕ} (s : Fin d → ZMod 2) :
    IsPrimitiveBinarySds s ↔ HasFullPeriod s ∧ ∃ r : ℕ, (shiftE^[r]) s = wordCompl s := by
  rw [isPrimitiveBinarySds_iff]
  refine and_congr_right fun hfull ↦ ⟨fun h ↦ ⟨d / 2, h⟩, ?_⟩
  rintro ⟨r, hr⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · have hper := seqPeriod_dvd_two_mul_and_not_dvd_of_eq_wordCompl hd hr
    rw [hfull] at hper
    have hmod := (even_and_mod_eq_half_of_dvd_two_mul_of_not_dvd hper.1 hper.2).2.2
    rw [← hmod, shiftE_iterate_mod, hr]

/-- For `0 < d`, any primitive binary self-dual sequence of period `d` has even length `2 ∣ d`. -/
theorem IsPrimitiveBinarySds.two_dvd {d : ℕ} (hd : 0 < d) {s : Fin d → ZMod 2}
    (hs : IsPrimitiveBinarySds s) : 2 ∣ d := by
  have hper := seqPeriod_dvd_two_mul_and_not_dvd_of_eq_wordCompl hd hs.2
  rw [hs.1] at hper
  exact (even_and_mod_eq_half_of_dvd_two_mul_of_not_dvd hper.1 hper.2).1

/-- `IsPrimitiveBinarySds` is preserved under `shiftE`. -/
theorem IsPrimitiveBinarySds.shiftE {d : ℕ} {s : Fin d → ZMod 2} (hs : IsPrimitiveBinarySds s) :
    IsPrimitiveBinarySds (Papers.arxiv_2512_09655.shiftE s) :=
  ⟨(hasFullPeriod_shiftE s).mpr hs.1, by
    rw [shiftE_iterate_shiftE, hs.2, shiftE_wordCompl]⟩

/-- `IsPrimitiveBinarySds` is preserved under `wordRotate d r`. -/
theorem IsPrimitiveBinarySds.wordRotate {d : ℕ} (r : ℕ) {s : Fin d → ZMod 2}
    (hs : IsPrimitiveBinarySds s) : IsPrimitiveBinarySds (_root_.wordRotate d r s) := by
  refine ⟨(hasFullPeriod_wordRotate r s).mpr hs.1, ?_⟩
  apply (shiftE_iterate_bijective r).injective
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
    shiftE_iterate_wordRotate, hs.2, shiftE_iterate_wordCompl, shiftE_iterate_wordRotate]

/-- Lift of `IsPrimitiveBinarySds` to `Necklace (ZMod 2) d`. -/
def NecklaceIsPrimitiveBinarySds {d : ℕ} (q : Necklace (ZMod 2) d) : Prop :=
  Quotient.liftOn q IsPrimitiveBinarySds fun _ _ ⟨k, hk⟩ ↦
    propext ⟨fun hu ↦ hk ▸ hu.wordRotate k, fun hv ↦ by
      obtain ⟨r, hr⟩ := (necklaceSetoid (ZMod 2) d).iseqv.symm ⟨k, hk⟩
      exact hr ▸ hv.wordRotate r⟩

@[simp, grind =]
theorem necklaceIsPrimitiveBinarySds_mk {d : ℕ} (s : Fin d → ZMod 2) :
    NecklaceIsPrimitiveBinarySds (Necklace.mk s) ↔ IsPrimitiveBinarySds s :=
  Iff.rfl

/-- The type of primitive binary self-dual cyclic sequences (necklaces) of minimal period `d`. -/
def PrimitiveBinarySdsNecklace (d : ℕ) : Type :=
  {q : Necklace (ZMod 2) d // NecklaceIsPrimitiveBinarySds q}

noncomputable instance instFintypePrimitiveBinarySdsNecklace (d : ℕ) :
    Fintype (PrimitiveBinarySdsNecklace d) := by
  classical
  dsimp [PrimitiveBinarySdsNecklace]
  infer_instance

/-- The number $\text{SD}(d)$ of primitive binary self-dual cyclic sequences of minimal period `d`.
-/
noncomputable def binarySdsCount (d : ℕ) : ℕ :=
  Fintype.card (PrimitiveBinarySdsNecklace d)

/-- Defining equation for `binarySdsCount`. -/
theorem binarySdsCount_def (d : ℕ) :
    binarySdsCount d = Fintype.card (PrimitiveBinarySdsNecklace d) :=
  rfl

end OperatorsAndCcr

end Papers.arxiv_2512_09655
