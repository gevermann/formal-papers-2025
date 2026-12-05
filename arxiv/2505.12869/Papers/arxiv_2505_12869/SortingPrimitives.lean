module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koki Wakiyama, Tomohiro I, Hiroshi
   Sakamoto, "Outsourced Privacy-Preserving Feature Selection Based on Fully Homomorphic
   Encryption", arXiv:2505.12869, https://arxiv.org/abs/2505.12869. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Basic
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.RecordCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Sorting
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Computability.Circuit.Boolean.Word
public import CslibFrontier.Computability.Circuit.Synthesis
public import Mathlib.Order.PiLex
public import Papers.arxiv_2505_12869.Defs
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sorting Network, Stability, Prefix-Label, and Boolean Circuit Primitives

Reusable primitives built on `Cslib.BitonicSort`, `Cslib.Circuits.Boolean.bitonicSortCircuit`,
and `Cslib.Circuits.Synthesis` for formalizing Algorithms 2 and 3 of Koki Wakiyama, Tomohiro I,
and Hiroshi Sakamoto (`arXiv:2505.12869`, Section 4).

## Main definitions

- `Papers.arxiv_2505_12869.msbBits`, `Papers.arxiv_2505_12869.indexBits`: MSB-first binary
  encodings of `BitVec d` and `Fin (BitonicSort.arity d)` so lexicographic comparison agrees with
  standard unsigned numerical order.
- `Papers.arxiv_2505_12869.prefixLabels`: prefix-sum group labeling (`L[j][i]` and `PostL[i]`,
  `main.tex:342-346`, `main.tex:388`, `main.tex:392`) computed without overflow in `BitVec d`.
- `Papers.arxiv_2505_12869.arrayWires`, `Papers.arxiv_2505_12869.wordArrayWires`: wire sets for
  arrays of fixed-width bit strings and `BitVec d` words in `Cslib.Circuits.Synthesis`.

## Main results

- `Papers.arxiv_2505_12869.toLex_msbBits_lt_iff`: exact order isomorphism between MSB-first
  lexicographic order on `BitString d` and unsigned order on `BitVec d`.
- `Papers.arxiv_2505_12869.bitonicSort_injective_strictMono`: Batcher sorting on injective keys
  induces a permutation making keys strictly monotone (providing exact stability when a
  `⌈log n⌉`-bit index suffix is appended, `main.tex:252`).
- `Papers.arxiv_2505_12869.bitonicSort_bijection_eq_symm`: Batcher sorting on a bijective
  `BitVec d` key routes input `π.symm r` to output position `r` (giving both `MapL⁻¹` and
  re-alignment by `MapL⁻¹` in Algorithm 3, `main.tex:393`, `main.tex:419-421`).
- `Papers.arxiv_2505_12869.prefixLabels_eq_iff`: group labels agree iff the underlying monotone
  keys agree.
- `Papers.arxiv_2505_12869.synthesis_bitonicSort`,
  `Papers.arxiv_2505_12869.synthesis_prefixLabels`,
  `Papers.arxiv_2505_12869.synthesis_adjacentInconsistent`: De Morgan Boolean circuit synthesis
  bounds matching the paper's FHE gate analysis.
-/

public section

namespace Papers.arxiv_2505_12869

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Iteration

/-! ### MSB-First `BitVec` Order Isomorphism -/

/-- MSB-first `BitString d` encoding of a `BitVec d`, with coordinate `0` most significant. -/
@[expose] def msbBits {d : ℕ} (v : BitVec d) : BitString d :=
  fun i => v.getLsbD (d - 1 - i.val)

/-- MSB-first `d`-bit encoding of an array index `p : Fin (BitonicSort.arity d)`. -/
@[expose] def indexBits {d : ℕ} (p : Fin (BitonicSort.arity d)) : BitString d :=
  msbBits (BitVec.ofNat d p.val)

/-- `msbBits` of an index word equals `indexBits`. -/
theorem msbBits_ofNat_eq_indexBits {d : ℕ} (p : Fin (BitonicSort.arity d)) :
    msbBits (BitVec.ofNat d p.val) = indexBits p := rfl

/-- Two `BitVec d` values have equal `msbBits` iff they are equal. -/
theorem msbBits_injective (d : ℕ) : Function.Injective (msbBits (d := d)) := by
  intro u v h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hcoord := congrFun h ⟨d - 1 - i, by omega⟩
  simpa only [msbBits, show d - 1 - (d - 1 - i) = i by omega] using hcoord

/-- Lexicographic comparison of `msbBits` agrees with unsigned `BitVec.toNat` order. -/
theorem toLex_msbBits_lt_iff {d : ℕ} (u v : BitVec d) :
    toLex (msbBits u) < toLex (msbBits v) ↔ u.toNat < v.toNat := by
  induction d with
  | zero =>
    have hu := u.isLt
    have hv := v.isLt
    have hnot : ¬ toLex (msbBits u) < toLex (msbBits v) := fun ⟨i, _⟩ => i.elim0
    simp only [hnot, false_iff]
    omega
  | succ d ih =>
    have hlex : toLex (msbBits u) < toLex (msbBits v) ↔
        msbBits u 0 < msbBits v 0 ∨
          msbBits u 0 = msbBits v 0 ∧
            toLex (msbBits u ∘ Fin.succ) < toLex (msbBits v ∘ Fin.succ) := by
      change Pi.Lex (· < ·) (· < ·) (msbBits u) (msbBits v) ↔
        msbBits u 0 < msbBits v 0 ∨
          msbBits u 0 = msbBits v 0 ∧
            Pi.Lex (· < ·) (· < ·) (Fin.tail (msbBits u)) (Fin.tail (msbBits v))
      simpa only [Fin.cons_self_tail] using
        (Fin.pi_lex_lt_cons_cons (x₀ := msbBits u 0) (y₀ := msbBits v 0)
          (x := Fin.tail (msbBits u)) (y := Fin.tail (msbBits v)) (fun {_} => (· < ·)))
    have htail : ∀ w : BitVec (d + 1), msbBits w ∘ Fin.succ = msbBits (w.setWidth d) := by
      intro w
      funext i
      simp only [Function.comp_apply, msbBits, BitVec.getLsbD_setWidth]
      have hlt : d - 1 - i.val < d := by omega
      have heq : d + 1 - 1 - (i.val + 1) = d - 1 - i.val := by omega
      simp only [Fin.val_succ, heq, hlt, decide_true, Bool.true_and]
    have htop : ∀ w : BitVec (d + 1), msbBits w 0 = decide (2 ^ d ≤ w.toNat) := by
      intro w
      have h0 : msbBits w 0 = w.msb := by
        simp only [msbBits, BitVec.msb_eq_getLsbD_last, Fin.val_zero, Nat.sub_zero]
      rw [h0, BitVec.msb_eq_decide]
      simp
    have hdecomp : ∀ w : BitVec (d + 1),
        w.toNat = (if 2 ^ d ≤ w.toNat then 2 ^ d else 0) + (w.setWidth d).toNat := by
      intro w
      have hw := w.isLt
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [BitVec.toNat_setWidth]
      by_cases hle : 2 ^ d ≤ w.toNat
      · simp only [hle, ↓reduceIte]
        have hmod : w.toNat % 2 ^ d = w.toNat - 2 ^ d := by
          have hsub : w.toNat = (w.toNat - 2 ^ d) + 2 ^ d := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [hle, ↓reduceIte, Nat.zero_add]
        exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hlex, htail u, htail v, ih, htop u, htop v]
    have hu_tr := (u.setWidth d).isLt
    have hv_tr := (v.setWidth d).isLt
    have hdu := hdecomp u
    have hdv := hdecomp v
    by_cases hu : 2 ^ d ≤ u.toNat <;> by_cases hv : 2 ^ d ≤ v.toNat <;>
      simp only [hu, hv, decide_true, decide_false, ↓reduceIte] at hdu hdv ⊢
    · simp only [lt_self_iff_false, false_or, true_and]
      omega
    · have hnt : ¬ (true < false) := by decide
      simp only [hnt, Bool.true_eq_false, false_or, false_and, false_iff]
      omega
    · have hlt : false < true := by decide
      simp only [hlt, true_or, true_iff]
      omega
    · simp only [lt_self_iff_false, false_or, true_and]
      omega

/-- Non-strict order isomorphism between `toLex (msbBits ·)` and `BitVec.toNat`. -/
theorem toLex_msbBits_le_iff {d : ℕ} (u v : BitVec d) :
    toLex (msbBits u) ≤ toLex (msbBits v) ↔ u.toNat ≤ v.toNat := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  exact or_congr (toLex_msbBits_lt_iff u v)
    (by rw [toLex.injective.eq_iff, (msbBits_injective d).eq_iff, BitVec.toNat_inj])

/-- Strict order isomorphism between `toLex (indexBits ·)` and `Fin (BitonicSort.arity d)`. -/
theorem toLex_indexBits_lt_iff {d : ℕ} (p q : Fin (BitonicSort.arity d)) :
    toLex (indexBits p) < toLex (indexBits q) ↔ p < q := by
  rw [indexBits, indexBits, toLex_msbBits_lt_iff]
  have hp : p.val < 2 ^ d := by simpa [BitonicSort.arity_eq_two_pow] using p.isLt
  have hq : q.val < 2 ^ d := by simpa [BitonicSort.arity_eq_two_pow] using q.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]
  rfl

/-- `indexBits` is injective. -/
theorem indexBits_injective (d : ℕ) : Function.Injective (indexBits (d := d)) := by
  intro p q h
  have hto := congrArg BitVec.toNat (msbBits_injective d h)
  have hp : p.val < 2 ^ d := by simpa [BitonicSort.arity_eq_two_pow] using p.isLt
  have hq : q.val < 2 ^ d := by simpa [BitonicSort.arity_eq_two_pow] using q.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at hto
  exact Fin.ext hto

/-- Every strictly monotone map `Fin m → Fin m` is the identity. -/
theorem strictMono_fin_eq_id {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) :
    ∀ i : Fin m, f i = i := by
  have hge : ∀ i : Fin m, i.val ≤ (f i).val := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩ := hf (by change i < i + 1; omega)
      have := ih (by omega)
      exact Nat.lt_of_le_of_lt this hlt
  have hle : ∀ d : ℕ, ∀ i : Fin m, i.val + d = m - 1 → (f i).val ≤ i.val := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have := (f i).isLt
      omega
    | succ d ih =>
      intro i hi
      let j : Fin m := ⟨i.val + 1, by omega⟩
      have hlt : f i < f j := hf (by change i.val < i.val + 1; omega)
      have hj : (f j).val ≤ j.val := ih j (by change (i.val + 1) + d = m - 1; omega)
      have : (f i).val < (f j).val := hlt
      change (f i).val ≤ i.val
      have : j.val = i.val + 1 := rfl
      omega
  intro i
  apply Fin.ext
  exact le_antisymm (hle (m - 1 - i.val) i (by omega)) (hge i)

/-! ### Permutation, Stability, and Bijection Properties of `BitonicSort.sort` -/

/-- When `key ∘ inp` is injective, ascending `BitonicSort.sort` induces a bijection `σ` such that
`out p = inp (σ p)` and `key ∘ out` is strictly monotone. -/
theorem bitonicSort_injective_strictMono {α κ : Type*} [LinearOrder κ] {d : ℕ}
    (key : α → κ) (inp : Fin (BitonicSort.arity d) → α)
    (hinj : Function.Injective (key ∘ inp)) :
    ∃ σ : Fin (BitonicSort.arity d) ≃ Fin (BitonicSort.arity d),
      (∀ p, BitonicSort.sort key d true inp p = inp (σ p)) ∧
        StrictMono (key ∘ BitonicSort.sort key d true inp) := by
  let out := BitonicSort.sort key d true inp
  have hperm : (List.ofFn out).Perm (List.ofFn inp) := BitonicSort.sort_perm key d true inp
  have hmono : Monotone (key ∘ out) := BitonicSort.monotone_sort key d inp
  have hinp_inj : Function.Injective inp := fun a b hab =>
    hinj (congrArg key hab)
  have hnodup_inp : (List.ofFn inp).Nodup := List.nodup_ofFn.mpr hinp_inj
  have hnodup_out : (List.ofFn out).Nodup := hperm.nodup_iff.mpr hnodup_inp
  have hout_inj : Function.Injective out := List.nodup_ofFn.mp hnodup_out
  have hex : ∀ p, ∃ q, out p = inp q := fun p => by
    have hmem : out p ∈ List.ofFn inp := hperm.subset (List.mem_ofFn.mpr ⟨p, rfl⟩)
    obtain ⟨q, hq⟩ := List.mem_ofFn.mp hmem
    exact ⟨q, hq.symm⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := fun a b hab => by
    apply hout_inj
    rw [hf a, hf b, hab]
  let σ : Fin (BitonicSort.arity d) ≃ Fin (BitonicSort.arity d) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hstrict : StrictMono (key ∘ out) := by
    intro a b hab
    have hle : key (out a) ≤ key (out b) := hmono hab.le
    have hne : key (out a) ≠ key (out b) := by
      rw [hf a, hf b]
      intro heq
      exact hab.ne (hf_inj (hinj heq))
    exact lt_of_le_of_ne hle hne
  exact ⟨σ, hf, hstrict⟩

/-- When `key (inp p) = toLex (indexBits (π p))` for a bijection `π : Fin N ≃ Fin N`, ascending
`BitonicSort.sort` places `inp (π.symm r)` at output position `r`. -/
theorem bitonicSort_bijection_eq_symm {α : Type*} {d : ℕ}
    (key : α → Lex (BitString d)) (inp : Fin (BitonicSort.arity d) → α)
    (π : Fin (BitonicSort.arity d) ≃ Fin (BitonicSort.arity d))
    (hkey : ∀ p, key (inp p) = toLex (indexBits (π p))) :
    ∀ r : Fin (BitonicSort.arity d),
      BitonicSort.sort key d true inp r = inp (π.symm r) := by
  have hinj : Function.Injective (key ∘ inp) := by
    intro a b hab
    simp only [Function.comp_apply, hkey] at hab
    exact π.injective (indexBits_injective d (toLex.injective hab))
  obtain ⟨σ, hσ, hstrict⟩ := bitonicSort_injective_strictMono key inp hinj
  have hcomp_strict : StrictMono (fun r => π (σ r)) := by
    intro a b hab
    have hlt := hstrict hab
    simp only [Function.comp_apply, hσ, hkey] at hlt
    exact (toLex_indexBits_lt_iff (π (σ a)) (π (σ b))).mp hlt
  have hcomp_id : ∀ r, π (σ r) = r := strictMono_fin_eq_id hcomp_strict
  intro r
  rw [hσ r]
  have hσr : σ r = π.symm r := by
    apply π.injective
    rw [hcomp_id r, π.apply_symm_apply]
  rw [hσr]

/-! ### Prefix-Sum Group Labels (`L[j][i]` and `PostL[i]`, `main.tex:342-346`) -/

/-- Recursive prefix-sum helper computing group labels in `BitVec d`: label `0` at index `0`, and
incrementing by `1` whenever `samePrev (i + 1) = false`. -/
@[expose] def prefixLabelsAux (d : ℕ) (samePrev : Fin (BitonicSort.arity d) → Bool) :
    ℕ → BitVec d
  | 0 => 0#d
  | i + 1 =>
    if h : i + 1 < BitonicSort.arity d then
      prefixLabelsAux d samePrev i + BitVec.setWidth d (BitVec.ofBool (!samePrev ⟨i + 1, h⟩))
    else 0#d

/-- Prefix-sum group label array `Fin (BitonicSort.arity d) → BitVec d`. -/
@[expose] def prefixLabels (d : ℕ) (samePrev : Fin (BitonicSort.arity d) → Bool)
    (p : Fin (BitonicSort.arity d)) : BitVec d :=
  prefixLabelsAux d samePrev p.val

/-- No-overflow invariant: `(prefixLabelsAux d samePrev i).toNat ≤ i` for all `i < 2 ^ d`. -/
theorem prefixLabelsAux_toNat_le (d : ℕ) (samePrev : Fin (BitonicSort.arity d) → Bool)
    {i : ℕ} (hi : i < BitonicSort.arity d) :
    (prefixLabelsAux d samePrev i).toNat ≤ i := by
  induction i with
  | zero => simp [prefixLabelsAux]
  | succ i ih =>
    have ih' := ih (by omega)
    have hpow : BitonicSort.arity d = 2 ^ d := BitonicSort.arity_eq_two_pow d
    simp only [prefixLabelsAux, hi, ↓reduceDIte, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_ofBool]
    have hb : (!samePrev ⟨i + 1, hi⟩).toNat ≤ 1 := by
      cases samePrev ⟨i + 1, hi⟩ <;> decide
    have hsum : (prefixLabelsAux d samePrev i).toNat + (!samePrev ⟨i + 1, hi⟩).toNat % 2 ^ d ≤
        i + 1 := by
      have : (!samePrev ⟨i + 1, hi⟩).toNat % 2 ^ d ≤ (!samePrev ⟨i + 1, hi⟩).toNat :=
        Nat.mod_le _ _
      omega
    have hlt : (prefixLabelsAux d samePrev i).toNat + (!samePrev ⟨i + 1, hi⟩).toNat % 2 ^ d <
        2 ^ d := by omega
    rw [Nat.mod_eq_of_lt hlt]
    exact hsum

/-- Exact step equation for `(prefixLabels d samePrev ·).toNat` without modular wraparound. -/
theorem prefixLabels_toNat_succ (d : ℕ) (samePrev : Fin (BitonicSort.arity d) → Bool)
    {i : ℕ} (hi : i + 1 < BitonicSort.arity d) :
    (prefixLabels d samePrev ⟨i + 1, hi⟩).toNat =
      (prefixLabels d samePrev ⟨i, by omega⟩).toNat +
        (if samePrev ⟨i + 1, hi⟩ then 0 else 1) := by
  have hle := prefixLabelsAux_toNat_le d samePrev (i := i) (by omega)
  have hpow : BitonicSort.arity d = 2 ^ d := BitonicSort.arity_eq_two_pow d
  have h2d : 1 < 2 ^ d := by omega
  simp only [prefixLabels, prefixLabelsAux, hi, ↓reduceDIte, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_ofBool]
  cases h : samePrev ⟨i + 1, hi⟩
  · simp only [Bool.not_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte,
      Nat.mod_eq_of_lt h2d]
    rw [Nat.mod_eq_of_lt (by omega)]
  · simp only [Bool.not_true, Bool.toNat_false, Nat.zero_mod, Nat.add_zero, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega)]

/-- `prefixLabels` is monotone nondecreasing in `BitVec.toNat`. -/
theorem prefixLabels_monotone (d : ℕ) (samePrev : Fin (BitonicSort.arity d) → Bool) :
    Monotone (fun p => (prefixLabels d samePrev p).toNat) := by
  intro a b hab
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show a.val ≤ b.val from hab)
  induction m generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    rw [this]
  | succ m ih =>
    let prev : Fin (BitonicSort.arity d) := ⟨a.val + m, by omega⟩
    have hprev_val : prev.val = a.val + m := rfl
    have hprev := ih (b := prev) (by change a.val ≤ a.val + m; omega) rfl
    have hb : b = ⟨prev.val + 1, by omega⟩ :=
      Fin.ext (by change b.val = prev.val + 1; omega)
    rw [hb]
    dsimp only
    rw [prefixLabels_toNat_succ]
    exact hprev.trans (Nat.le_add_right _ _)

/-- When `samePrev` marks adjacent equalities of a monotone key `κ`, `prefixLabels` assigns equal
labels iff the keys are equal (and preserves strict order). -/
theorem prefixLabels_eq_iff {K : Type*} [LinearOrder K] (d : ℕ)
    (samePrev : Fin (BitonicSort.arity d) → Bool)
    (κ : Fin (BitonicSort.arity d) → K)
    (hmono : Monotone κ)
    (hsame : ∀ (i : ℕ) (hi : i + 1 < BitonicSort.arity d),
      samePrev ⟨i + 1, hi⟩ = true ↔ κ ⟨i, by omega⟩ = κ ⟨i + 1, hi⟩)
    (p q : Fin (BitonicSort.arity d)) :
    prefixLabels d samePrev p = prefixLabels d samePrev q ↔ κ p = κ q := by
  have hle_iff : ∀ a b : Fin (BitonicSort.arity d), a.val ≤ b.val →
      ((prefixLabels d samePrev a).toNat = (prefixLabels d samePrev b).toNat ↔ κ a = κ b) := by
    intro a b hab
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hab
    induction m generalizing b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this
      simp
    | succ m ih =>
      let prev : Fin (BitonicSort.arity d) := ⟨a.val + m, by omega⟩
      have hprev_val : prev.val = a.val + m := rfl
      have hb_eq : b = ⟨prev.val + 1, by omega⟩ :=
        Fin.ext (by change b.val = (a.val + m) + 1; omega)
      have hprev_iff := ih prev (by omega) hprev_val
      have hstep := prefixLabels_toNat_succ d samePrev (i := prev.val) (by omega)
      have hprev_eta : (⟨prev.val, by omega⟩ : Fin (BitonicSort.arity d)) = prev := rfl
      rw [hprev_eta] at hstep
      have hmono_ap : (prefixLabels d samePrev a).toNat ≤ (prefixLabels d samePrev prev).toNat :=
        prefixLabels_monotone d samePrev (by change a.val ≤ prev.val; omega)
      have hmono_kap : κ a ≤ κ prev := hmono (by change a.val ≤ prev.val; omega)
      have hmono_kpb : κ prev ≤ κ b := hmono (by rw [hb_eq]; change prev.val ≤ prev.val + 1; omega)
      rw [hb_eq] at hmono_kpb ⊢
      rw [hstep]
      constructor
      · intro heq
        have h1 : (prefixLabels d samePrev a).toNat = (prefixLabels d samePrev prev).toNat := by
          split_ifs at heq <;> omega
        have h2 : samePrev ⟨prev.val + 1, by omega⟩ = true := by
          by_contra hf
          simp only [Bool.not_eq_true] at hf
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at heq
          omega
        exact (hprev_iff.mp h1).trans ((hsame prev.val _).mp h2)
      · intro hκeq
        have hκap : κ a = κ prev := le_antisymm hmono_kap (hκeq ▸ hmono_kpb)
        have hκpb : κ prev = κ ⟨prev.val + 1, by omega⟩ := hκap.symm.trans hκeq
        have hsame_t : samePrev ⟨prev.val + 1, by omega⟩ = true := (hsame prev.val _).mpr hκpb
        simp only [hsame_t, ↓reduceIte, Nat.add_zero]
        exact hprev_iff.mpr hκap
  rw [← BitVec.toNat_inj]
  rcases le_total p.val q.val with hpq | hqp
  · exact hle_iff p q hpq
  · simpa only [eq_comm] using hle_iff q p hqp

/-! ### Boolean Circuit Synthesis Building Blocks (`Cslib.Circuits.Synthesis`) -/

/-- Wire set of an array of `R` bit strings of width `r`. -/
@[expose] def arrayWires {n R r : ℕ} (a : BitString n → Fin R → BitString r) :
    Set (BooleanFunction n) :=
  ⋃ j, wires fun x => a x j

/-- Wire set of an array of `R` `BitVec w` words. -/
@[expose] def wordArrayWires {n R w : ℕ} (a : BitString n → Fin R → BitVec w) :
    Set (BooleanFunction n) :=
  ⋃ j, wordWires fun x => a x j

/-- Both Boolean constants `false` and `true` are synthesized in `2` gates. -/
theorem synthesis_boolConsts {n : ℕ} (s : Set (BooleanFunction n)) :
    Synthesis interpretation s ({fun _ => false} ∪ {fun _ => true}) 2 :=
  (Synthesis.const false).union (Synthesis.const true)

/-- Size bound for `bitonicSortCircuit`: `size ≤ 2 * d * (d + 1) * 2 ^ d * (w + r + 1)`. -/
theorem size_bitonicSortCircuit_le {w r : ℕ} (key : Fin w → Fin r) (d : ℕ) (ascending : Bool) :
    (bitonicSortCircuit key d ascending).size ≤ 2 * d * (d + 1) * 2 ^ d * (w + r + 1) := by
  have h := four_mul_size_bitonicSortCircuit key d ascending
  have hite : (if r = 0 then 0 else 6 * w + 6 * r + 2) ≤ 8 * (w + r + 1) := by
    split_ifs <;> omega
  have hmul := Nat.mul_le_mul_left (d * (d + 1) * 2 ^ d) hite
  have h4 : 4 * (bitonicSortCircuit key d ascending).size ≤
      4 * (2 * d * (d + 1) * 2 ^ d * (w + r + 1)) := by
    calc
      4 * (bitonicSortCircuit key d ascending).size
          = d * (d + 1) * 2 ^ d * (if r = 0 then 0 else 6 * w + 6 * r + 2) := h
      _ ≤ d * (d + 1) * 2 ^ d * (8 * (w + r + 1)) := hmul
      _ = 4 * (2 * d * (d + 1) * 2 ^ d * (w + r + 1)) := by ring
  omega

/-- Synthesizing `BitonicSort.sort` on an available array of `2 ^ d` bit strings of width `r`
keyed on `key : Fin w → Fin r` costs at most `2 * d * (d + 1) * 2 ^ d * (w + r + 1)` gates. -/
theorem synthesis_bitonicSort {n w r : ℕ} (s : Set (BooleanFunction n))
    (key : Fin w → Fin r) (d : ℕ)
    (records : BitString n → Fin (BitonicSort.arity d) → BitString r)
    (hr : arrayWires records ⊆ s) :
    Synthesis interpretation s
      (arrayWires fun x =>
        BitonicSort.sort (fun row : BitString r => toLex (row ∘ key)) d true (records x))
      (2 * d * (d + 1) * 2 ^ d * (w + r + 1)) := by
  let feed : Fin (BitonicSort.arity d * r) → BooleanFunction n := fun idx x =>
    let pair := finProdFinEquiv.symm idx
    records x pair.1 pair.2
  have hfeed : ∀ idx, feed idx ∈ s := fun idx => by
    let pair := finProdFinEquiv.symm idx
    exact hr (Set.mem_iUnion.mpr ⟨pair.1, ⟨pair.2, rfl⟩⟩)
  have hc := Synthesis.circuit (I := interpretation) (s := s)
    (bitonicSortCircuit key d true) feed hfeed
  refine hc.mono Set.Subset.rfl ?_ (size_bitonicSortCircuit_le key d true)
  rintro _ hfn
  obtain ⟨j, bit, rfl⟩ := Set.mem_iUnion.mp hfn
  refine ⟨finProdFinEquiv (j, bit), funext fun x => ?_⟩
  have hblock : BitString.block (fun idx => feed idx x) = records x := by
    funext p b
    change records x (finProdFinEquiv.symm (finProdFinEquiv (p, b))).1
      (finProdFinEquiv.symm (finProdFinEquiv (p, b))).2 = records x p b
    rw [Equiv.symm_apply_apply]
  have heval := eval_bitonicSortCircuit key d true (fun idx => feed idx x)
  have hcoord := congrFun (congrFun heval j) bit
  simpa only [BitString.block, hblock] using hcoord

/-- Synthesizing equality of two available Boolean functions costs `5` gates (XOR + NOT). -/
theorem synthesis_bool_eq {n : ℕ} (s : Set (BooleanFunction n)) {a b : BooleanFunction n}
    (ha : a ∈ s) (hb : b ∈ s) :
    Synthesis interpretation s {fun x => decide (a x = b x)} 5 := by
  have hxor := (Synthesis.of_mem ha).xor (Synthesis.of_mem hb)
  exact Synthesis.congr_iff hxor.not fun x => by
    cases a x <;> cases b x <;> simp

/-- Synthesizing equality of two available `BitVec w` words costs `6 * w + 1` gates. -/
theorem synthesis_word_eq {n w : ℕ} (s : Set (BooleanFunction n))
    (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis interpretation s {fun x => decide (a x = b x)} (6 * w + 1) := by
  have ha' : wires (fun x (i : Fin w) => (a x).getLsbD i.val) ⊆ s := by
    rintro _ ⟨i, rfl⟩
    exact ha ⟨i, rfl⟩
  have hb' : wires (fun x (i : Fin w) => (b x).getLsbD i.val) ⊆ s := by
    rintro _ ⟨i, rfl⟩
    exact hb ⟨i, rfl⟩
  refine Synthesis.congr_iff (synthesis_bits_eq s _ _ ha' hb') fun x => ?_
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    exact BitVec.eq_of_getLsbD_eq fun i hi => congrFun h ⟨i, hi⟩
  · intro h
    funext i
    rw [h]

/-- Synthesizing `prefixLabelsAux d samePrev m` iteratively for all `i ≤ m`. -/
private theorem synthesis_prefixLabelsAux_stages {n : ℕ} (s : Set (BooleanFunction n))
    (d : ℕ) (samePrev : BitString n → Fin (BitonicSort.arity d) → Bool)
    (hfalse : (fun _ : BitString n => false) ∈ s)
    (hsame : ∀ p, (fun x => samePrev x p) ∈ s) (m : ℕ) (hm : m < BitonicSort.arity d) :
    Synthesis interpretation s
      (⋃ (i : Fin (m + 1)), wordWires fun x => prefixLabelsAux d (samePrev x) i.val)
      (m * (12 * d + 2)) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    refine Synthesis.of_subset ?_
    rintro _ hfn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hfn
    obtain ⟨bit, rfl⟩ := hi
    have hi0 : i.val = 0 := by omega
    simpa only [hi0, prefixLabelsAux, BitVec.getLsbD_zero] using hfalse
  | succ m ih =>
    have hm' : m < BitonicSort.arity d := by omega
    have hprev := ih hm'
    let s₁ := s ∪ ⋃ (i : Fin (m + 1)), wordWires fun x => prefixLabelsAux d (samePrev x) i.val
    let flag : BooleanFunction n := fun x => !samePrev x ⟨m + 1, hm⟩
    have hflag : Synthesis interpretation s₁ {flag} 1 :=
      (Synthesis.of_mem (Or.inl (hsame ⟨m + 1, hm⟩))).not
    let inc : BitString n → BitVec d :=
      fun x => BitVec.setWidth d (BitVec.ofBool (flag x))
    have hinc_mem : ∀ bit : Fin d, (fun x => (inc x).getLsbD bit.val) ∈ s₁ ∪ {flag} := by
      intro bit
      by_cases hb0 : bit.val = 0
      · have hd0 : 0 < d := by omega
        have heq : (fun x => (inc x).getLsbD bit.val) = flag := by
          funext x
          simp only [inc, BitVec.getLsbD_setWidth, hb0, hd0, decide_true, Bool.true_and,
            BitVec.getLsbD_ofBool]
        rw [heq]
        exact Or.inr rfl
      · have heq : (fun x => (inc x).getLsbD bit.val) = fun _ => false := by
          funext x
          simp only [inc, BitVec.getLsbD_setWidth, bit.isLt, decide_true, Bool.true_and,
            BitVec.getLsbD_ofBool, decide_eq_false hb0, Bool.false_and]
        rw [heq]
        exact Or.inl (Or.inl hfalse)
    have hprev_mem : ∀ bit : Fin d,
        (fun x => (prefixLabelsAux d (samePrev x) m).getLsbD bit.val) ∈ s₁ ∪ {flag} :=
      fun bit => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, by omega⟩, ⟨bit, rfl⟩⟩))
    have hadd := Synthesis.word_add (s := s₁ ∪ {flag})
      (fun x => prefixLabelsAux d (samePrev x) m) inc hprev_mem hinc_mem
    have hstep : Synthesis interpretation s₁
        (wordWires fun x => prefixLabelsAux d (samePrev x) (m + 1)) (12 * d + 2) := by
      have heq : (fun x => prefixLabelsAux d (samePrev x) (m + 1)) =
          fun x => prefixLabelsAux d (samePrev x) m + inc x := by
        funext x
        simp only [prefixLabelsAux, hm, ↓reduceDIte, inc, flag]
      rw [heq]
      exact (hflag.trans hadd).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    refine (hprev.comp hstep).mono Set.Subset.rfl ?_ (by ring_nf; omega)
    rintro _ hfn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hfn
    by_cases him : i.val < m + 1
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i.val, him⟩, hi⟩)
    · have hieq : i.val = m + 1 := by omega
      exact Or.inr (hieq ▸ hi)

/-- Synthesizing the full `prefixLabels` array of `2 ^ d` words of width `d` from `samePrev` and
the constant `false` costs at most `2 ^ d * (12 * d + 2)` gates. -/
theorem synthesis_prefixLabels {n : ℕ} (s : Set (BooleanFunction n))
    (d : ℕ) (samePrev : BitString n → Fin (BitonicSort.arity d) → Bool)
    (hfalse : (fun _ : BitString n => false) ∈ s)
    (hsame : ∀ p, (fun x => samePrev x p) ∈ s) :
    Synthesis interpretation s
      (wordArrayWires fun x => prefixLabels d (samePrev x))
      (2 ^ d * (12 * d + 2)) := by
  have hpow : BitonicSort.arity d = 2 ^ d := BitonicSort.arity_eq_two_pow d
  have hpos : 0 < BitonicSort.arity d := by rw [hpow]; exact Nat.two_pow_pos d
  have hst := synthesis_prefixLabelsAux_stages s d samePrev hfalse hsame
    (BitonicSort.arity d - 1) (by omega)
  refine hst.mono Set.Subset.rfl ?_ ?_
  · rintro _ hfn
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hfn
    exact Set.mem_iUnion.mpr ⟨⟨p.val, by omega⟩, hp⟩
  · have hle : BitonicSort.arity d - 1 ≤ 2 ^ d := by omega
    exact Nat.mul_le_mul_right (12 * d + 2) hle

/-- Synthesizing adjacent inconsistency detection:
`∃ p : Fin (2 ^ d - 1), key p = key (p + 1) ∧ cls p ≠ cls (p + 1)`
costs at most `2 ^ d * (6 * w + 7) + 1` gates. -/
theorem synthesis_adjacentInconsistent {n w : ℕ} (s : Set (BooleanFunction n)) (d : ℕ)
    (key : BitString n → Fin (BitonicSort.arity d) → BitString w)
    (cls : BitString n → Fin (BitonicSort.arity d) → Bool)
    (hkey : arrayWires key ⊆ s)
    (hcls : ∀ p, (fun x => cls x p) ∈ s) :
    Synthesis interpretation s
      {fun x => decide (∃ p : Fin (BitonicSort.arity d - 1),
        key x ⟨p.val, by omega⟩ = key x ⟨p.val + 1, by omega⟩ ∧
          cls x ⟨p.val, by omega⟩ ≠ cls x ⟨p.val + 1, by omega⟩)}
      (2 ^ d * (6 * w + 7) + 1) := by
  let term : Fin (BitonicSort.arity d - 1) → BooleanFunction n := fun p x =>
    decide (key x ⟨p.val, by omega⟩ = key x ⟨p.val + 1, by omega⟩) &&
      xor (cls x ⟨p.val, by omega⟩) (cls x ⟨p.val + 1, by omega⟩)
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin (BitonicSort.arity d - 1))),
      Synthesis interpretation s {term p} (6 * w + 6) := fun p _ => by
    have heq := synthesis_bits_eq s
      (fun x => key x ⟨p.val, by omega⟩) (fun x => key x ⟨p.val + 1, by omega⟩)
      (fun _ h => hkey (Set.mem_iUnion.mpr ⟨⟨p.val, by omega⟩, h⟩))
      (fun _ h => hkey (Set.mem_iUnion.mpr ⟨⟨p.val + 1, by omega⟩, h⟩))
    have hxor := (Synthesis.of_mem (hcls ⟨p.val, by omega⟩)).xor
      (Synthesis.of_mem (hcls ⟨p.val + 1, by omega⟩))
    exact (heq.and hxor).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hex := Synthesis.exists_mem Finset.univ term (fun _ => 6 * w + 6) hterm
  have hcongr := Synthesis.congr_iff hex (g := fun x =>
    decide (∃ p : Fin (BitonicSort.arity d - 1),
      key x ⟨p.val, by omega⟩ = key x ⟨p.val + 1, by omega⟩ ∧
        cls x ⟨p.val, by omega⟩ ≠ cls x ⟨p.val + 1, by omega⟩)) fun x => by
    simp only [Finset.mem_univ, true_and, decide_eq_true_eq, term, Bool.and_eq_true, ne_eq]
    constructor
    · rintro ⟨p, h1, h2⟩
      refine ⟨p, h1, ?_⟩
      cases hc1 : cls x ⟨p.val, by omega⟩ <;> cases hc2 : cls x ⟨p.val + 1, by omega⟩ <;>
        simp_all
    · rintro ⟨p, h1, h2⟩
      refine ⟨p, h1, ?_⟩
      cases hc1 : cls x ⟨p.val, by omega⟩ <;> cases hc2 : cls x ⟨p.val + 1, by omega⟩ <;>
        simp_all
  refine hcongr.mono Set.Subset.rfl Set.Subset.rfl ?_
  have hpow : BitonicSort.arity d = 2 ^ d := BitonicSort.arity_eq_two_pow d
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hle : BitonicSort.arity d - 1 ≤ 2 ^ d := by omega
  nlinarith

end Papers.arxiv_2505_12869
