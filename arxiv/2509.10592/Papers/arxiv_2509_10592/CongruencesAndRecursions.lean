module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "The Modular Energy
   Function: Exact Identities and a Primality Equivalence", arXiv:2509.10592 (v1),
   https://arxiv.org/abs/2509.10592v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2509_10592.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Modular Energy Function: Congruences, Residue Blocks, and Recursions

This module formalizes the congruence properties, residue-block decompositions, finite-difference
and additivity recursions, and block recursion for the modular energy function
$E_m(n) = \sum_{k=1}^m (n \bmod k)$.

## Main declarations

* `residueBlockCount`, `natResidueBlockCount`, `multipleCount`: the residue-block count
  $N_{r,t}(m; n) = \#\{1 \le k \le m : n \bmod k \equiv r \pmod t\}$ and the multiple count
  $M_t(m) = \#\{1 \le k \le m : t \mid k\} = \lfloor m / t \rfloor$.
* `emod_modEq_of_dvd`, `nat_mod_modEq_of_dvd`, `sum_emod_dvd_modEq`,
  `intModularEnergy_modEq_split_dvd`, `modularEnergy_modEq_split_dvd`: congruence contributions
  of moduli divisible by $t$ and the split congruence modulo $t$.
* `intModularEnergy_modEq_residueBlockCount`, `modularEnergy_modEq_residueBlockCount`: the
  residue-block congruence decomposition
  $E_m(n) \equiv \sum_{r=0}^{t-1} r\,N_{r,t}(m; n) \pmod t$.
* `modularEnergy_succ_add`, `modularEnergy_succ_sub`, `intModularEnergy_add_one_sub`: the
  finite-difference recursion $E_m(n+1) - E_m(n) = m - \sum_{k \mid n+1,\, k \le m} k$.
* `modularEnergy_add_left`, `modularEnergy_two_mul_left`, `intModularEnergy_add_left`,
  `intModularEnergy_two_mul_left`: additivity in the modulus cutoff $m$.
* `sum_mul_div_block_le`, `blockRecursion`, `blockRecursion_int`: the block recursion for
  $n = qm + r$ expressing $E_m(qm + r)$ in terms of $E_m(m)$ and the remainders $b_k = m \bmod k$.

## Source correspondence

Corresponds to Sections 7 and 8 of `Modular_energy_function.tex`
(`arXiv:2509.10592v1`, lines 364--501):
* Section 7 definition (lines 367--373): `residueBlockCount`, `natResidueBlockCount`,
  `multipleCount`, `multipleCount_eq_div`.
* Section 7 `\label{prop:multiples-congruence}` (lines 375--396): `emod_modEq_of_dvd`,
  `nat_mod_modEq_of_dvd`, `sum_emod_dvd_modEq`, `intModularEnergy_modEq_split_dvd`,
  `modularEnergy_modEq_split_dvd`.
* Section 7 `\label{prop:residue-block}` (lines 398--411):
  `intModularEnergy_modEq_residueBlockCount`, `modularEnergy_modEq_residueBlockCount`.
* Section 8 `\label{prop:recursion-n}` (lines 420--441): `modularEnergy_succ_add`,
  `modularEnergy_succ_sub`, `intModularEnergy_add_one_sub`.
* Section 8 `\label{prop:additivity-m}` (lines 447--460): `modularEnergy_add_left`,
  `modularEnergy_two_mul_left`, `intModularEnergy_add_left`, `intModularEnergy_two_mul_left`.
* Section 8.1 `\label{prop:block-recursion}` (lines 462--497): `sum_mul_div_block_le`,
  `blockRecursion`, `blockRecursion_int`.

## Formalization Notes

None in Sections 7--8.
-/

public section

namespace Papers.arxiv_2509_10592

open Finset

/-! ### Section 7: Residue-block and multiple counts -/

/-- The residue-block count $N_{r,t}(m; n) = \#\{1 \le k \le m : n \bmod k \equiv r \pmod t\}$
for an integer argument $n$. -/
def residueBlockCount (m t : ℕ) (n : ℤ) (r : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun k : ℕ ↦ n % (k : ℤ) ≡ (r : ℤ) [ZMOD (t : ℤ)])).card

/-- Unfolding identity for `residueBlockCount`. -/
theorem residueBlockCount_def (m t : ℕ) (n : ℤ) (r : ℕ) :
    residueBlockCount m t n r =
      ((Finset.Icc 1 m).filter (fun k : ℕ ↦ n % (k : ℤ) ≡ (r : ℤ) [ZMOD (t : ℤ)])).card := by
  rfl

@[simp, grind =]
theorem residueBlockCount_zero_left (t : ℕ) (n : ℤ) (r : ℕ) :
    residueBlockCount 0 t n r = 0 := by
  simp [residueBlockCount_def]

/-- The residue-block count $N_{r,t}(m; n) = \#\{1 \le k \le m : n \bmod k \equiv r \pmod t\}$
for a natural number argument $n$. -/
def natResidueBlockCount (m t n r : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun k ↦ n % k ≡ r [MOD t])).card

/-- Unfolding identity for `natResidueBlockCount`. -/
theorem natResidueBlockCount_def (m t n r : ℕ) :
    natResidueBlockCount m t n r =
      ((Finset.Icc 1 m).filter (fun k ↦ n % k ≡ r [MOD t])).card := by
  rfl

@[simp, grind =]
theorem natResidueBlockCount_zero_left (t n r : ℕ) :
    natResidueBlockCount 0 t n r = 0 := by
  simp [natResidueBlockCount_def]

/-- Bridge between natural-number and integer residue-block counts. -/
theorem natResidueBlockCount_eq (m t n r : ℕ) :
    natResidueBlockCount m t n r = residueBlockCount m t (n : ℤ) r := by
  rw [natResidueBlockCount_def, residueBlockCount_def]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
  intro _
  rw [← Int.natCast_modEq_iff, Int.natCast_mod]

/-- The multiple count $M_t(m) = \#\{1 \le k \le m : t \mid k\}$. -/
def multipleCount (m t : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun k ↦ t ∣ k)).card

/-- Unfolding identity for `multipleCount`. -/
theorem multipleCount_def (m t : ℕ) :
    multipleCount m t = ((Finset.Icc 1 m).filter (fun k ↦ t ∣ k)).card := by
  rfl

@[simp, grind =]
theorem multipleCount_zero_left (t : ℕ) : multipleCount 0 t = 0 := by
  simp [multipleCount_def]

/-- Exact formula $M_t(m) = \lfloor m / t \rfloor$ for $t \ge 1$. -/
theorem multipleCount_eq_div {m t : ℕ} (ht : 1 ≤ t) : multipleCount m t = m / t := by
  rw [multipleCount_def]
  have himg : ((Finset.Icc 1 m).filter (fun k ↦ t ∣ k)) =
      (Finset.Icc 1 (m / t)).image (t * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkm⟩, q, rfl⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.pos_of_ne_zero fun hq ↦ by subst hq; simp at hk1
      · exact (Nat.le_div_iff_mul_le ht).mpr (by simpa [mul_comm] using hkm)
    · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos ht hq1, ?_⟩, dvd_mul_right t q⟩
      exact mul_comm t q ▸ (Nat.le_div_iff_mul_le ht).mp hqle
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)), Nat.card_Icc,
    Nat.add_sub_cancel]

/-! ### Section 7: Congruences coming from multiples and residue blocks -/

private lemma sum_int_modEq {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (t : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD t]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD t] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i hi ↦ Int.modEq_iff_dvd.mp (h i hi)

/-- For $t \ge 1$ and $t \mid k$, $(n \bmod k) \equiv n \pmod t$ (`prop:multiples-congruence`). -/
theorem emod_modEq_of_dvd {t k : ℕ} (_ht : 1 ≤ t) (htk : t ∣ k) (n : ℤ) :
    n % (k : ℤ) ≡ n [ZMOD (t : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have hdiv : n - n % (k : ℤ) = (k : ℤ) * (n / (k : ℤ)) := by
    have h := Int.emod_add_mul_ediv n (k : ℤ)
    linarith
  rw [hdiv]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr htk) _

/-- Natural-number form of `emod_modEq_of_dvd`: for $t \ge 1$ and $t \mid k$,
$n \bmod k \equiv n \pmod t$. -/
theorem nat_mod_modEq_of_dvd {t k : ℕ} (ht : 1 ≤ t) (htk : t ∣ k) (n : ℕ) :
    n % k ≡ n [MOD t] := by
  rw [← Int.natCast_modEq_iff, Int.natCast_mod]
  exact emod_modEq_of_dvd ht htk (n : ℤ)

/-- Congruence for the sum of remainders over multiples of $t$ (`prop:multiples-congruence`). -/
theorem sum_emod_dvd_modEq (m : ℕ) {t : ℕ} (ht : 1 ≤ t) (n : ℤ) :
    ∑ k ∈ (Finset.Icc 1 m).filter (t ∣ ·), n % (k : ℤ) ≡
      (multipleCount m t : ℤ) * n [ZMOD (t : ℤ)] := by
  have hsum := sum_int_modEq ((Finset.Icc 1 m).filter (t ∣ ·))
    (fun k ↦ n % (k : ℤ)) (fun _ ↦ n) (t : ℤ) fun k hk ↦
      emod_modEq_of_dvd ht (Finset.mem_filter.mp hk).2 n
  simpa [Finset.sum_const, nsmul_eq_mul, multipleCount_def] using hsum

/-- Variant of `sum_emod_dvd_modEq` using $\lfloor m / t \rfloor$. -/
theorem sum_emod_dvd_modEq_div (m : ℕ) {t : ℕ} (ht : 1 ≤ t) (n : ℤ) :
    ∑ k ∈ (Finset.Icc 1 m).filter (t ∣ ·), n % (k : ℤ) ≡
      ((m / t : ℕ) : ℤ) * n [ZMOD (t : ℤ)] := by
  rw [← multipleCount_eq_div ht]
  exact sum_emod_dvd_modEq m ht n

/-- Natural-number congruence for the sum of remainders over multiples of $t$. -/
theorem sum_mod_dvd_modEq (m : ℕ) {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    ∑ k ∈ (Finset.Icc 1 m).filter (t ∣ ·), n % k ≡ multipleCount m t * n [MOD t] := by
  rw [← Int.natCast_modEq_iff]
  push_cast
  have h := sum_emod_dvd_modEq m ht (n : ℤ)
  simpa only [Int.natCast_mod] using h

/-- Natural-number variant of `sum_mod_dvd_modEq` using $\lfloor m / t \rfloor$. -/
theorem sum_mod_dvd_modEq_div (m : ℕ) {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    ∑ k ∈ (Finset.Icc 1 m).filter (t ∣ ·), n % k ≡ (m / t) * n [MOD t] := by
  rw [← multipleCount_eq_div ht]
  exact sum_mod_dvd_modEq m ht n

/-- Splitting `intModularEnergy m n` modulo $t$ into multiples and non-multiples of $t$
(`prop:multiples-congruence`). -/
theorem intModularEnergy_modEq_split_dvd (m : ℕ) {t : ℕ} (ht : 1 ≤ t) (n : ℤ) :
    intModularEnergy m n ≡
      (multipleCount m t : ℤ) * n +
        ∑ k ∈ (Finset.Icc 1 m).filter (fun k ↦ ¬ t ∣ k), n % (k : ℤ) [ZMOD (t : ℤ)] := by
  rw [intModularEnergy_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun k ↦ t ∣ k)]
  exact (sum_emod_dvd_modEq m ht n).add_right _

/-- Natural-number form of `intModularEnergy_modEq_split_dvd`. -/
theorem modularEnergy_modEq_split_dvd (m : ℕ) {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    modularEnergy m n ≡
      multipleCount m t * n +
        ∑ k ∈ (Finset.Icc 1 m).filter (fun k ↦ ¬ t ∣ k), n % k [MOD t] := by
  rw [modularEnergy_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun k ↦ t ∣ k)]
  exact (sum_mod_dvd_modEq m ht n).add_right _

/-- **Residue-block congruence decomposition** (`prop:residue-block`) for integer arguments:
$E_m(n) \equiv \sum_{r=0}^{t-1} r\,N_{r,t}(m; n) \pmod t$. -/
theorem intModularEnergy_modEq_residueBlockCount (m : ℕ) {t : ℕ} (ht : 1 ≤ t) (n : ℤ) :
    intModularEnergy m n ≡
      ∑ r ∈ Finset.range t, (r : ℤ) * (residueBlockCount m t n r : ℤ) [ZMOD (t : ℤ)] := by
  have ht0 : (0 : ℤ) < (t : ℤ) := Int.natCast_pos.mpr ht
  let g : ℕ → ℕ := fun k ↦ (n % (k : ℤ) % (t : ℤ)).toNat
  have hmaps : ∀ k ∈ Finset.Icc 1 m, g k ∈ Finset.range t := by
    intro k _
    rw [Finset.mem_range]
    dsimp only [g]
    have hnonneg : 0 ≤ n % (k : ℤ) % (t : ℤ) := Int.emod_nonneg _ ht0.ne'
    have hlt : n % (k : ℤ) % (t : ℤ) < (t : ℤ) := Int.emod_lt_of_pos _ ht0
    omega
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := Finset.Icc 1 m) (t := Finset.range t) (g := g) hmaps (fun k ↦ n % (k : ℤ))
  rw [intModularEnergy_def, ← hfiber]
  refine sum_int_modEq (Finset.range t) _ _ (t : ℤ) fun r hr ↦ ?_
  have hrlt : r < t := Finset.mem_range.mp hr
  have hfilt : (Finset.Icc 1 m).filter (fun k ↦ g k = r) =
      (Finset.Icc 1 m).filter (fun k : ℕ ↦ n % (k : ℤ) ≡ (r : ℤ) [ZMOD (t : ℤ)]) := by
    ext k
    simp only [Finset.mem_filter, g]
    refine and_congr_right fun _ ↦ ?_
    have hnonneg : 0 ≤ n % (k : ℤ) % (t : ℤ) := Int.emod_nonneg _ ht0.ne'
    have hrmod : (r : ℤ) % (t : ℤ) = (r : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg r) (Int.ofNat_lt.mpr hrlt)
    change (n % (k : ℤ) % (t : ℤ)).toNat = r ↔ n % (k : ℤ) % (t : ℤ) = (r : ℤ) % (t : ℤ)
    rw [hrmod]
    constructor
    · intro h
      have h' := congrArg (Nat.cast (R := ℤ)) h
      rwa [Int.toNat_of_nonneg hnonneg] at h'
    · intro h
      rw [h, Int.toNat_natCast]
  rw [hfilt]
  have hterm := sum_int_modEq
    ((Finset.Icc 1 m).filter (fun k : ℕ ↦ n % (k : ℤ) ≡ (r : ℤ) [ZMOD (t : ℤ)]))
    (fun k ↦ n % (k : ℤ)) (fun _ ↦ (r : ℤ)) (t : ℤ)
    fun k hk ↦ (Finset.mem_filter.mp hk).2
  simpa [Finset.sum_const, nsmul_eq_mul, residueBlockCount_def, mul_comm] using hterm

/-- **Residue-block congruence decomposition** (`prop:residue-block`) for natural numbers:
$E_m(n) \equiv \sum_{r=0}^{t-1} r\,N_{r,t}(m; n) \pmod t$. -/
theorem modularEnergy_modEq_residueBlockCount (m : ℕ) {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    modularEnergy m n ≡
      ∑ r ∈ Finset.range t, r * natResidueBlockCount m t n r [MOD t] := by
  rw [← Int.natCast_modEq_iff]
  push_cast
  simp only [← intModularEnergy_natCast, natResidueBlockCount_eq]
  exact intModularEnergy_modEq_residueBlockCount m ht (n : ℤ)

/-! ### Section 8: Finite-difference recursion, additivity, and block recursion -/

private lemma mod_succ_add_ite_dvd {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (n + 1) % k + (if k ∣ n + 1 then k else 0) = n % k + 1 := by
  by_cases hdvd : k ∣ n + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), Nat.mod_eq_zero_of_dvd hdvd, zero_add]
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hq
    have hn : n = k * (q - 1) + (k - 1) := by
      have hmul : k * q = k * (q - 1) + k := by
        calc
          k * q = k * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq1]
          _ = k * (q - 1) + k := by ring
      omega
    have hmod : n % k = k - 1 := by
      rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd), add_zero]
    have hlt_or_eq : n % k + 1 ≤ k := Nat.mod_lt n hk
    have hne : n % k + 1 ≠ k := by
      intro heq
      apply hdvd
      refine ⟨n / k + 1, ?_⟩
      have hdiv := Nat.div_add_mod n k
      linarith
    have hlt : n % k + 1 < k := lt_of_le_of_ne hlt_or_eq hne
    have hn1 : n + 1 = k * (n / k) + (n % k + 1) := by
      have hdiv := Nat.div_add_mod n k
      linarith
    rw [hn1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Additive form of the **finite-difference recursion in $n$** (`prop:recursion-n`):
$E_m(n+1) + \sum_{k \mid (n+1),\, k \le m} k = E_m(n) + m$. -/
theorem modularEnergy_succ_add (m n : ℕ) :
    modularEnergy m (n + 1) + ∑ k ∈ Nat.divisorsLe m (n + 1), k = modularEnergy m n + m := by
  have hdiv : Nat.divisorsLe m (n + 1) = (Finset.Icc 1 m).filter (· ∣ n + 1) := by
    ext k
    simp only [Nat.mem_divisorsLe, Finset.mem_filter, Finset.mem_Icc, Nat.succ_ne_zero,
      ne_eq, not_false_eq_true, true_and]
    exact ⟨fun ⟨hd, hk⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n), hk⟩, hd⟩,
      fun ⟨⟨_, hk⟩, hd⟩ ↦ ⟨hd, hk⟩⟩
  rw [hdiv, Finset.sum_filter, modularEnergy_def, modularEnergy_def, ← Finset.sum_add_distrib]
  have hterm :
      ∑ k ∈ Finset.Icc 1 m, ((n + 1) % k + if k ∣ n + 1 then k else 0) =
        ∑ k ∈ Finset.Icc 1 m, (n % k + 1) :=
    Finset.sum_congr rfl fun k hk ↦ mod_succ_add_ite_dvd (Finset.mem_Icc.mp hk).1 n
  rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
  simp

/-- **Finite-difference recursion in $n$** (`prop:recursion-n`) in $\mathbb{Z}$:
$E_m(n+1) - E_m(n) = m - \sum_{k \mid (n+1),\, k \le m} k$. -/
theorem modularEnergy_succ_sub (m n : ℕ) :
    (modularEnergy m (n + 1) : ℤ) - (modularEnergy m n : ℤ) =
      (m : ℤ) - ∑ k ∈ Nat.divisorsLe m (n + 1), (k : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (modularEnergy_succ_add m n)
  push_cast at h
  linarith

/-- Integer-argument **finite-difference recursion in $n$** (`prop:recursion-n`) for $n \ge 0$. -/
theorem intModularEnergy_add_one_sub {m : ℕ} {n : ℤ} (hn : 0 ≤ n) :
    intModularEnergy m (n + 1) - intModularEnergy m n =
      (m : ℤ) - ∑ k ∈ Nat.divisorsLe m (n + 1).toNat, (k : ℤ) := by
  lift n to ℕ using hn
  have htoNat : ((n : ℤ) + 1).toNat = n + 1 := by omega
  rw [htoNat, ← Nat.cast_one, ← Nat.cast_add, intModularEnergy_natCast, intModularEnergy_natCast]
  exact modularEnergy_succ_sub m n

private lemma sum_Icc_one_add {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m₁ m₂ : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m₁ + m₂), f k =
      ∑ k ∈ Finset.Icc 1 m₁, f k + ∑ k ∈ Finset.Icc (m₁ + 1) (m₁ + m₂), f k := by
  induction m₂ with
  | zero => simp
  | succ m₂ ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, add_assoc]

/-- **Additivity in $m$** (`prop:additivity-m`):
$E_{m_1 + m_2}(n) = E_{m_1}(n) + \sum_{k = m_1 + 1}^{m_1 + m_2} (n \bmod k)$. -/
theorem modularEnergy_add_left (m₁ m₂ n : ℕ) :
    modularEnergy (m₁ + m₂) n =
      modularEnergy m₁ n + ∑ k ∈ Finset.Icc (m₁ + 1) (m₁ + m₂), n % k := by
  simp only [modularEnergy_def]
  exact sum_Icc_one_add (fun k ↦ n % k) m₁ m₂

/-- Doubling identity in $m$ (`prop:additivity-m`):
$E_{2m}(n) = E_m(n) + \sum_{k = m + 1}^{2m} (n \bmod k)$. -/
theorem modularEnergy_two_mul_left (m n : ℕ) :
    modularEnergy (2 * m) n =
      modularEnergy m n + ∑ k ∈ Finset.Icc (m + 1) (2 * m), n % k := by
  rw [two_mul]
  exact modularEnergy_add_left m m n

/-- Integer-argument **additivity in $m$** (`prop:additivity-m`). -/
theorem intModularEnergy_add_left (m₁ m₂ : ℕ) (n : ℤ) :
    intModularEnergy (m₁ + m₂) n =
      intModularEnergy m₁ n + ∑ k ∈ Finset.Icc (m₁ + 1) (m₁ + m₂), n % (k : ℤ) := by
  simp only [intModularEnergy_def]
  exact sum_Icc_one_add (fun k ↦ n % (k : ℤ)) m₁ m₂

/-- Integer-argument doubling identity in $m$ (`prop:additivity-m`). -/
theorem intModularEnergy_two_mul_left (m : ℕ) (n : ℤ) :
    intModularEnergy (2 * m) n =
      intModularEnergy m n + ∑ k ∈ Finset.Icc (m + 1) (2 * m), n % (k : ℤ) := by
  rw [two_mul]
  exact intModularEnergy_add_left m m n

private lemma mod_block_add_mul_div (m q r k : ℕ) :
    (q * m + r) % k + k * ((q * (m % k) + r) / k) = q * (m % k) + r := by
  have hm : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
  have hdecomp : q * m + r = k * (q * (m / k)) + (q * (m % k) + r) := by
    calc
      q * m + r = q * (k * (m / k) + m % k) + r := by rw [← hm]
      _ = k * (q * (m / k)) + (q * (m % k) + r) := by ring
  have hmod : (q * m + r) % k = (q * (m % k) + r) % k := by
    rw [hdecomp, Nat.mul_add_mod]
  rw [hmod]
  exact Nat.mod_add_div (q * (m % k) + r) k

private lemma modularEnergy_block_add (m q r : ℕ) :
    modularEnergy m (q * m + r) + ∑ k ∈ Finset.Icc 1 m, k * ((q * (m % k) + r) / k) =
      q * modularEnergy m m + m * r := by
  rw [modularEnergy_def, ← Finset.sum_add_distrib]
  calc
    ∑ k ∈ Finset.Icc 1 m, ((q * m + r) % k + k * ((q * (m % k) + r) / k))
        = ∑ k ∈ Finset.Icc 1 m, (q * (m % k) + r) :=
          Finset.sum_congr rfl fun k _ ↦ mod_block_add_mul_div m q r k
    _ = ∑ k ∈ Finset.Icc 1 m, q * (m % k) + ∑ _k ∈ Finset.Icc 1 m, r :=
        Finset.sum_add_distrib
    _ = q * modularEnergy m m + m * r := by
        rw [← Finset.mul_sum, ← modularEnergy_def, Finset.sum_const, Nat.card_Icc]
        simp

/-- Upper bound ensuring exact natural-number subtraction in `blockRecursion`:
$\sum_{k=1}^m k \lfloor (q (m \bmod k) + r) / k \rfloor \le q E_m(m) + m r$. -/
theorem sum_mul_div_block_le {m q r : ℕ} (_hm : 1 ≤ m) (_hr : r < m) :
    ∑ k ∈ Finset.Icc 1 m, k * ((q * (m % k) + r) / k) ≤ q * modularEnergy m m + m * r := by
  have h := modularEnergy_block_add m q r
  omega

/-- **Block recursion for $n = qm + r$** (`prop:block-recursion`):
$E_m(qm + r) = q E_m(m) + mr - \sum_{k=1}^m k \lfloor (q (m \bmod k) + r) / k \rfloor$. -/
theorem blockRecursion {m q r : ℕ} (_hm : 1 ≤ m) (_hr : r < m) :
    modularEnergy m (q * m + r) =
      q * modularEnergy m m + m * r - ∑ k ∈ Finset.Icc 1 m, k * ((q * (m % k) + r) / k) := by
  have h := modularEnergy_block_add m q r
  omega

/-- Integer-cast **block recursion for $n = qm + r$** (`prop:block-recursion`). -/
theorem blockRecursion_int {m q r : ℕ} (_hm : 1 ≤ m) (_hr : r < m) :
    (modularEnergy m (q * m + r) : ℤ) =
      (q : ℤ) * (modularEnergy m m : ℤ) + (m : ℤ) * (r : ℤ) -
        ∑ k ∈ Finset.Icc 1 m, (k : ℤ) * (((q * (m % k) + r) / k : ℕ) : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (modularEnergy_block_add m q r)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at h
  linarith

end Papers.arxiv_2509_10592
