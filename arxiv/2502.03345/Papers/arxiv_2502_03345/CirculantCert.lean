module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis and Shannon M. Tefft,
   "Examining $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$", arXiv:2502.03345 (v1),
   https://arxiv.org/abs/2502.03345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03345.Coefficients
public import Papers.arxiv_2502_03345.TransitionGraphs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Fast Modular Certification Engine for Section 4 Ducci Tables

Kernel-fast modular certification engine for Section 4 (`main.tex`,
Figures 3–5 and lines 734–737).

## Main declarations

- `Papers.arxiv_2502_03345.evalNat`, `Papers.arxiv_2502_03345.forceNatListAux`,
  `Papers.arxiv_2502_03345.withNatList`,
  `Papers.arxiv_2502_03345.withNatTuple`: strict kernel-evaluation combinators.
- `Papers.arxiv_2502_03345.convMod`, `Papers.arxiv_2502_03345.stepMod`,
  `Papers.arxiv_2502_03345.idMod`,
  `Papers.arxiv_2502_03345.fastCoeffModAux`, `Papers.arxiv_2502_03345.fastCoeffMod`,
  `Papers.arxiv_2502_03345.fastCoeffMod_eq_coeff_mod`,
  `Papers.arxiv_2502_03345.natCast_fastCoeffMod`,
  `Papers.arxiv_2502_03345.natCast_idMod`, `Papers.arxiv_2502_03345.convMod_fastCoeffMod`:
  modular binary
  exponentiation for $a_{r, s} \bmod m$.
- `Papers.arxiv_2502_03345.shiftIdxMod`, `Papers.arxiv_2502_03345.shiftCoeffMod`,
  `Papers.arxiv_2502_03345.shiftCoeffMod_fastCoeffMod_eq`: modular index reversal and shift
  equivalence.
- `Papers.arxiv_2502_03345.noFactorTree`, `Papers.arxiv_2502_03345.isPrimeBool`,
  `Papers.arxiv_2502_03345.prime_of_isPrimeBool`,
  `Papers.arxiv_2502_03345.exists_mem_dvd_div_of_dvd_prod`: binary-splitting primality
  certification.
- `Papers.arxiv_2502_03345.MinimalHClosedExp`, `Papers.arxiv_2502_03345.MinimalWeakHClosedExp`,
  `Papers.arxiv_2502_03345.dvd_of_minimal_shift_exp`,
  `Papers.arxiv_2502_03345.minimal_shift_exp_dvd_maxPer`,
  `Papers.arxiv_2502_03345.minimal_hclosed_exp_dvd_maxPer`: minimal shift exponents and $P_m(n)$
  division.
- `Papers.arxiv_2502_03345.checkHClosedRow`, `Papers.arxiv_2502_03345.certify_hclosed_row`,
  `Papers.arxiv_2502_03345.checkWeaklyHClosedRow`,
  `Papers.arxiv_2502_03345.certify_weakly_hclosed_row_base`,
  `Papers.arxiv_2502_03345.checkNotWeaklyHClosedRow`,
  `Papers.arxiv_2502_03345.certify_not_weakly_hclosed`,
  `Papers.arxiv_2502_03345.checkNotIsHClosedRow`,
  `Papers.arxiv_2502_03345.certify_not_isHClosed`: table certifiers.

## Source correspondence

- Section 4, Figure 3 (`\label{Hclosed_cases}`, line 414):
  `Papers.arxiv_2502_03345.MinimalHClosedExp`,
  `Papers.arxiv_2502_03345.checkHClosedRow`, `Papers.arxiv_2502_03345.certify_hclosed_row`.
- Section 4, Figure 4 (`\label{weaklyHclosed_cases}`, line 542):
  `Papers.arxiv_2502_03345.MinimalWeakHClosedExp`,
  `Papers.arxiv_2502_03345.checkWeaklyHClosedRow`,
  `Papers.arxiv_2502_03345.certify_weakly_hclosed_row_base`,
  `Papers.arxiv_2502_03345.checkNotIsHClosedRow`,
  `Papers.arxiv_2502_03345.certify_not_isHClosed`.
- Section 4, Figure 5 (`\label{notHclosed_cases}`, lines 604–732):
  `Papers.arxiv_2502_03345.checkNotWeaklyHClosedRow`,
  `Papers.arxiv_2502_03345.certify_not_weakly_hclosed`.
- Section 4, lines 734–737: `Papers.arxiv_2502_03345.fastCoeffMod`,
  `Papers.arxiv_2502_03345.shiftCoeffMod_fastCoeffMod_eq`,
  `Papers.arxiv_2502_03345.dvd_of_minimal_shift_exp`,
  `Papers.arxiv_2502_03345.minimal_shift_exp_dvd_maxPer`,
  `Papers.arxiv_2502_03345.minimal_hclosed_exp_dvd_maxPer`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_03345

section FastModularCoefficients

/-- Kernel evaluation helper forcing `x : ℕ` to weak head normal form before applying `f`. -/
def evalNat {α : Type*} (x : ℕ) (f : ℕ → α) : α :=
  match x with | 0 => f 0 | k + 1 => f (k + 1)

@[simp] lemma evalNat_eq {α : Type*} (x : ℕ) (f : ℕ → α) : evalNat x f = f x := by
  cases x <;> rfl

/-- Tail-recursive helper forcing each natural number in a list before reversing. -/
def forceNatListAux : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => evalNat x fun v ↦ forceNatListAux xs (v :: acc)

private lemma forceNatListAux_eq (l acc : List ℕ) :
    forceNatListAux l acc = acc.reverse ++ l := by
  induction l generalizing acc with
  | nil => simp [forceNatListAux]
  | cons x xs ih => simp [forceNatListAux, ih]

/-- List evaluation wrapper forcing all entries of `l : List ℕ` before applying `f`. -/
def withNatList {α : Type*} (l : List ℕ) (f : List ℕ → α) : α :=
  match forceNatListAux l [] with | [] => f [] | x :: xs => f (x :: xs)

@[simp] lemma withNatList_eq {α : Type*} (l : List ℕ) (f : List ℕ → α) :
    withNatList l f = f l := by
  rw [withNatList, forceNatListAux_eq, List.reverse_nil, List.nil_append]; cases l <;> rfl

/-- Tuple evaluation wrapper tabulating `u : Fin n → ℕ` into a forced list before applying `f`. -/
def withNatTuple {n : ℕ} {α : Type*} (u : Fin n → ℕ) (f : (Fin n → ℕ) → α) : α :=
  withNatList (List.ofFn u) fun l ↦ f (fun i ↦ l.getD i.val 0)

private lemma getD_ofFn_fin {n : ℕ} (u : Fin n → ℕ) (i : Fin n) (d : ℕ) :
    (List.ofFn u).getD i.val d = u i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [i.isLt]

@[simp] lemma withNatTuple_eq {n : ℕ} {α : Type*} (u : Fin n → ℕ) (f : (Fin n → ℕ) → α) :
    withNatTuple u f = f u := by
  simp only [withNatTuple, withNatList_eq, getD_ofFn_fin]

/-- Modular cyclic convolution of two coefficient tuples `a, b : Fin n → ℕ` modulo `m`. -/
def convMod (m n : ℕ) (a b : Fin n → ℕ) (s : Fin n) : ℕ := (∑ i : Fin n, a i * b (s - i)) % m
lemma convMod_def (m n : ℕ) (a b : Fin n → ℕ) :
    convMod m n a b = fun s ↦ (∑ i : Fin n, a i * b (s - i)) % m := rfl
@[simp, grind =] lemma convMod_apply (m n : ℕ) (a b : Fin n → ℕ) (s : Fin n) :
    convMod m n a b s = (∑ i : Fin n, a i * b (s - i)) % m := rfl

/-- Single Ducci coefficient recurrence step on `a : Fin n → ℕ` modulo `m`. -/
def stepMod (m n : ℕ) (a : Fin n → ℕ) (s : Fin n) : ℕ := (a s + a (finModPred s)) % m
lemma stepMod_def (m n : ℕ) (a : Fin n → ℕ) :
    stepMod m n a = fun s ↦ (a s + a (finModPred s)) % m := rfl
@[simp, grind =] lemma stepMod_apply (m n : ℕ) (a : Fin n → ℕ) (s : Fin n) :
    stepMod m n a s = (a s + a (finModPred s)) % m := rfl

/-- Identity coefficient tuple modulo `m`: $1 \bmod m$ at index $0$ and $0$ elsewhere. -/
def idMod (m n : ℕ) (s : Fin n) : ℕ := if s.val = 0 then 1 % m else 0
lemma idMod_def (m n : ℕ) : idMod m n = fun s : Fin n ↦ if s.val = 0 then 1 % m else 0 := rfl
@[simp, grind =] lemma idMod_apply (m n : ℕ) (s : Fin n) :
    idMod m n s = if s.val = 0 then 1 % m else 0 := rfl

/-- Fuel-bounded binary exponentiation computing `Papers.arxiv_2502_03345.coeff n r s % m`. -/
def fastCoeffModAux (m n : ℕ) : ℕ → ℕ → Fin n → ℕ
  | 0, _ => idMod m n
  | fuel + 1, r =>
    if r = 0 then idMod m n
    else
      withNatTuple (fastCoeffModAux m n fuel (r / 2)) fun half ↦
        withNatTuple (convMod m n half half) fun sq ↦
          if r % 2 = 1 then stepMod m n sq else sq

/-- Fast binary-exponentiation computation of `Papers.arxiv_2502_03345.coeff n r s % m` in `r.log2
+ 1`
steps. -/
def fastCoeffMod (m n r : ℕ) : Fin n → ℕ := fastCoeffModAux m n (r.log2 + 1) r

variable {n : ℕ}

private lemma coeff_zero_mod (m : ℕ) (s : Fin n) : coeff n 0 s % m = idMod m n s := by
  rw [coeff_zero_mk, idMod_apply]; split_ifs <;> simp

private lemma convMod_coeff_mod [NeZero n] (m r₁ r₂ : ℕ) (s : Fin n) :
    convMod m n (fun i ↦ coeff n r₁ i % m) (fun i ↦ coeff n r₂ i % m) s =
      coeff n (r₂ + r₁) s % m := by
  rw [convMod_apply, coeff_add r₂ r₁ s, ← ZMod.natCast_eq_natCast_iff']
  push_cast; exact Finset.sum_congr rfl fun i _ ↦ by rw [ZMod.natCast_mod, ZMod.natCast_mod]

private lemma stepMod_coeff_mod (m r : ℕ) (s : Fin n) :
    stepMod m n (fun i ↦ coeff n r i % m) s = coeff n (r + 1) s % m := by
  rw [stepMod_apply, coeff_succ_mk, ← Nat.add_mod]

private lemma fastCoeffModAux_eq_coeff_mod [NeZero n] (m : ℕ) :
    ∀ (fuel r : ℕ), r < 2 ^ fuel → ∀ s : Fin n,
      fastCoeffModAux m n fuel r s = coeff n r s % m
  | 0, r, hr, s => by
    obtain rfl : r = 0 := by omega
    exact (coeff_zero_mod m s).symm
  | fuel + 1, r, hr, s => by
    rw [fastCoeffModAux]
    by_cases hr0 : r = 0
    · subst hr0; simp [coeff_zero_mod]
    · simp only [hr0, ↓reduceIte, withNatTuple_eq]
      have hhalf_lt : r / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hr; omega
      have hhalf_eq : fastCoeffModAux m n fuel (r / 2) = fun i ↦ coeff n (r / 2) i % m :=
        funext fun i ↦ fastCoeffModAux_eq_coeff_mod m fuel (r / 2) hhalf_lt i
      have hsq_eq : convMod m n (fastCoeffModAux m n fuel (r / 2))
          (fastCoeffModAux m n fuel (r / 2)) = fun i ↦ coeff n (r / 2 + r / 2) i % m := by
        rw [hhalf_eq]; exact funext (convMod_coeff_mod m (r / 2) (r / 2))
      by_cases hodd : r % 2 = 1
      · simp only [hodd, ↓reduceIte, hsq_eq, stepMod_coeff_mod, show r / 2 + r / 2 + 1 = r by omega]
      · simp only [hodd, ↓reduceIte, hsq_eq, show r / 2 + r / 2 = r by omega]

/-- For all `m, r : ℕ` and `s : Fin n` (`[NeZero n]`), `fastCoeffMod m n r s = coeff n r s % m`. -/
@[simp] theorem fastCoeffMod_eq_coeff_mod [NeZero n] (m r : ℕ) (s : Fin n) :
    fastCoeffMod m n r s = coeff n r s % m :=
  fastCoeffModAux_eq_coeff_mod m (r.log2 + 1) r Nat.lt_log2_self s

/-- Casting `fastCoeffMod m n r s` to `ZMod m` yields `(coeff n r s : ZMod m)`. -/
lemma natCast_fastCoeffMod [NeZero n] (m r : ℕ) (s : Fin n) :
    (fastCoeffMod m n r s : ZMod m) = (coeff n r s : ZMod m) := by
  rw [fastCoeffMod_eq_coeff_mod, ZMod.natCast_mod]

/-- Casting `idMod m n s` to `ZMod m` yields `(coeff n 0 s : ZMod m)`. -/
lemma natCast_idMod (m : ℕ) (s : Fin n) :
    (idMod m n s : ZMod m) = (coeff n 0 s : ZMod m) := by rw [← coeff_zero_mod, ZMod.natCast_mod]

/-- Modular convolution of `fastCoeffMod m n r₁` and `fastCoeffMod m n r₂` computes
`fastCoeffMod m n (r₁ + r₂)`. -/
lemma convMod_fastCoeffMod [NeZero n] (m r₁ r₂ : ℕ) :
    convMod m n (fastCoeffMod m n r₁) (fastCoeffMod m n r₂) = fastCoeffMod m n (r₁ + r₂) := by
  ext s
  rw [convMod_apply, fastCoeffMod_eq_coeff_mod, add_comm r₁ r₂, coeff_add r₂ r₁ s,
    ← ZMod.natCast_eq_natCast_iff']
  push_cast; exact Finset.sum_congr rfl fun i _ ↦ by rw [natCast_fastCoeffMod, natCast_fastCoeffMod]

/-- Reversed-coordinate index corresponding to `shiftZPow β` on `basicTuple m n`:
evaluating `shiftZPow β` at entry `i` shifts `i` by `+β`, which shifts `i.rev` by `-β`
modulo `n`. -/
def shiftIdxMod (n : ℕ) [NeZero n] (β : ℤ) (s : Fin n) : Fin n :=
  ⟨(((s.val : ℤ) - β) % (n : ℤ)).toNat, by
    have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
    have h1 := Int.emod_nonneg ((s.val : ℤ) - β) hn.ne'
    have h2 := Int.emod_lt_of_pos ((s.val : ℤ) - β) hn; omega⟩

lemma shiftIdxMod_def (n : ℕ) [NeZero n] (β : ℤ) (s : Fin n) :
    shiftIdxMod n β s = ⟨(((s.val : ℤ) - β) % (n : ℤ)).toNat, by
      have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
      have h1 := Int.emod_nonneg ((s.val : ℤ) - β) hn.ne'
      have h2 := Int.emod_lt_of_pos ((s.val : ℤ) - β) hn; omega⟩ := rfl

@[simp] lemma shiftIdxMod_zero [NeZero n] (s : Fin n) : shiftIdxMod n 0 s = s := by
  ext; rw [shiftIdxMod_def]; change (((s.val : ℤ) - 0) % (n : ℤ)).toNat = s.val
  have hlt : (s.val : ℤ) < n := Int.ofNat_lt.mpr s.isLt
  rw [sub_zero, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt, Int.toNat_natCast]

/-- Modular shift of a coefficient tuple `a : Fin n → ℕ` corresponding to `shiftZPow β` on
the reversed-coordinate representation of `basicTuple m n`. -/
def shiftCoeffMod (m n : ℕ) [NeZero n] (β : ℤ) (a : Fin n → ℕ) (s : Fin n) : ℕ :=
  a (shiftIdxMod n β s) % m

lemma shiftCoeffMod_def (m n : ℕ) [NeZero n] (β : ℤ) (a : Fin n → ℕ) :
    shiftCoeffMod m n β a = fun s ↦ a (shiftIdxMod n β s) % m := rfl

@[simp, grind =] lemma shiftCoeffMod_apply (m n : ℕ) [NeZero n] (β : ℤ) (a : Fin n → ℕ)
    (s : Fin n) : shiftCoeffMod m n β a s = a (shiftIdxMod n β s) % m := rfl

lemma natCast_shiftCoeffMod [NeZero n] (m : ℕ) (β : ℤ) (a : Fin n → ℕ) (s : Fin n) :
    (shiftCoeffMod m n β a s : ZMod m) = (a (shiftIdxMod n β s) : ZMod m) := ZMod.natCast_mod _ _

lemma shiftCoeffMod_fastCoeffMod_apply [NeZero n] (m L : ℕ) (β : ℤ) (s : Fin n) :
    shiftCoeffMod m n β (fastCoeffMod m n L) s = coeff n L (shiftIdxMod n β s) % m := by
  rw [shiftCoeffMod_apply, fastCoeffMod_eq_coeff_mod, Nat.mod_mod]

@[simp] lemma shiftCoeffMod_zero_fastCoeffMod [NeZero n] (m L : ℕ) :
    shiftCoeffMod m n 0 (fastCoeffMod m n L) = fastCoeffMod m n L := by
  ext s; rw [shiftCoeffMod_fastCoeffMod_apply, shiftIdxMod_zero, fastCoeffMod_eq_coeff_mod]

private lemma shiftIdxMod_rev_eq [NeZero n] (β : ℤ) (i : Fin n) :
    (⟨(((i.val : ℤ) + β) % (n : ℤ)).toNat, by
      have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
      have h1 := Int.emod_nonneg ((i.val : ℤ) + β) hn.ne'
      have h2 := Int.emod_lt_of_pos ((i.val : ℤ) + β) hn; omega⟩ : Fin n).rev =
      shiftIdxMod n β i.rev := by
  ext
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  let x : ℤ := (i.val : ℤ) + β; let r : ℤ := x % (n : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg x hn.ne'; have hr_lt : r < n := Int.emod_lt_of_pos x hn
  have hr_toNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
  have hrev_int : ((n - (i.val + 1) : ℕ) : ℤ) - β = (n : ℤ) - 1 - x := by
    have hi : i.val < n := i.isLt; omega
  have hmod_eq : ((n : ℤ) - 1 - x) % (n : ℤ) = (n : ℤ) - 1 - r := by
    have hdm := Int.mul_ediv_add_emod x (n : ℤ)
    have hdiv : (n : ℤ) - 1 - x = ((n : ℤ) - 1 - r) + (-(x / (n : ℤ))) * (n : ℤ) := by
      calc (n : ℤ) - 1 - x
        _ = (n : ℤ) - 1 - ((n : ℤ) * (x / (n : ℤ)) + r) := by rw [hdm]
        _ = ((n : ℤ) - 1 - r) + (-(x / (n : ℤ))) * (n : ℤ) := by ring
    rw [hdiv, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have htoNat : (((n : ℤ) - 1 - r).toNat : ℤ) = (n : ℤ) - 1 - r := Int.toNat_of_nonneg (by omega)
  simp only [Fin.val_rev, shiftIdxMod_def, Fin.val_mk]
  rw [hrev_int, hmod_eq]
  have hle : r.toNat + 1 ≤ n := by omega
  apply Int.ofNat.inj
  change ((n - (r.toNat + 1) : ℕ) : ℤ) = (((n : ℤ) - 1 - r).toNat : ℤ)
  rw [Nat.cast_sub hle]; omega

/-- Equivalence between `D^{L + α}(e_n) = H^β(D^L(e_n))` in $\mathbb{Z}_m^n$ (`[NeZero n]`) and
the modular coefficient identity `fastCoeffMod m n (L + α) = shiftCoeffMod m n β
(fastCoeffMod m n L)`. -/
theorem shiftCoeffMod_fastCoeffMod_eq [NeZero n] (m L α : ℕ) (β : ℤ) :
    (map^[L + α]) (basicTuple m n) = shiftZPow β ((map^[L]) (basicTuple m n)) ↔
      fastCoeffMod m n (L + α) = shiftCoeffMod m n β (fastCoeffMod m n L) := by
  constructor
  · intro h; ext s; have hi := congrFun h s.rev
    rw [map_iterate_basicTuple_apply_rev, shiftZPow_apply_mk, map_iterate_basicTuple_apply_rev,
      shiftIdxMod_rev_eq, Fin.rev_rev, ZMod.natCast_eq_natCast_iff',
      ← fastCoeffMod_eq_coeff_mod, ← shiftCoeffMod_fastCoeffMod_apply] at hi
    exact hi
  · intro h; ext i
    rw [map_iterate_basicTuple_apply_rev, shiftZPow_apply_mk, map_iterate_basicTuple_apply_rev,
      shiftIdxMod_rev_eq, ZMod.natCast_eq_natCast_iff',
      ← fastCoeffMod_eq_coeff_mod, ← shiftCoeffMod_fastCoeffMod_apply, h]

end FastModularCoefficients

section PrimeFactorCertification

private lemma mem_of_prime_dvd_prod {p : ℕ} (hp : p.Prime) {fl : List ℕ}
    (hfl : ∀ q ∈ fl, Nat.Prime q) (hdvd : p ∣ fl.prod) : p ∈ fl := by
  induction fl with
  | nil => exact absurd (Nat.dvd_one.mp (by simpa using hdvd)) hp.ne_one
  | cons q qs ih =>
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hq | hqs
    · obtain rfl := ((Nat.dvd_prime (hfl q List.mem_cons_self)).mp hq).resolve_left hp.ne_one
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem q (ih (fun r hr ↦ hfl r (List.mem_cons_of_mem q hr)) hqs)

/-- If `fl.prod = P` with all entries prime, any proper divisor `d ∣ P` divides `P / q` for some
`q ∈ fl`. -/
lemma exists_mem_dvd_div_of_dvd_prod {fl : List ℕ} {P d : ℕ} (hprod : fl.prod = P)
    (hfl : ∀ q ∈ fl, Nat.Prime q) (hd : d ∣ P) (hne : d ≠ P) :
    ∃ q ∈ fl, d ∣ P / q := by
  rcases hd with ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    rintro rfl; rw [mul_zero] at hk
    exact (hfl 0 (List.prod_eq_zero_iff.mp (hprod.trans hk))).ne_zero rfl
  have hk1 : k ≠ 1 := by rintro rfl; exact hne (by omega)
  let p := k.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hk1
  rcases k.minFac_dvd with ⟨t, ht⟩
  have hp_P : p ∣ fl.prod := by rw [hprod, hk, ht]; exact ⟨d * t, by ring⟩
  refine ⟨p, mem_of_prime_dvd_prod hp_prime hfl hp_P, t, ?_⟩
  rw [show P = (d * t) * p by rw [hk, ht]; ring, Nat.mul_div_cancel _ hp_prime.pos]

/-- Binary-splitting trial division helper checking that no `m ∈ [k, k + 2 ^ d)` with `m * m ≤ q`
divides `q`. -/
def noFactorTree (q : ℕ) : ℕ → ℕ → Bool
  | 0, k => decide (q < k * k) || !decide (k ∣ q)
  | d + 1, k =>
    if q < k * k then true else noFactorTree q d k && noFactorTree q d (k + 2 ^ d)

private lemma not_dvd_of_noFactorTree {q : ℕ} :
    ∀ (d k : ℕ), noFactorTree q d k = true →
      ∀ m, k ≤ m → m < k + 2 ^ d → m * m ≤ q → ¬ m ∣ q
  | 0, k, h, m, hkm, hmk, hmq => by
    obtain rfl : m = k := by omega
    simp only [noFactorTree, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at h
    exact h.elim (by omega) id
  | d + 1, k, h, m, hkm, hmk, hmq => by
    rw [noFactorTree] at h
    split_ifs at h with hlt
    · have hkm_sq := Nat.mul_le_mul hkm hkm; omega
    · simp only [Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      by_cases hmid : m < k + 2 ^ d
      · exact not_dvd_of_noFactorTree d k h.1 m hkm hmid hmq
      · exact not_dvd_of_noFactorTree d (k + 2 ^ d) h.2 m (by omega) (by omega) hmq

/-- Fast boolean primality test for $q < (2 + 2^{10})^2 = 1052676$ using `noFactorTree q 10 2`. -/
def isPrimeBool (q : ℕ) : Bool :=
  decide (2 ≤ q) && decide (q < (2 + 2 ^ 10) * (2 + 2 ^ 10)) && noFactorTree q 10 2

/-- Soundness of `isPrimeBool`: if `isPrimeBool q = true`, then `Nat.Prime q`. -/
lemma prime_of_isPrimeBool {q : ℕ} (h : isPrimeBool q = true) : Nat.Prime q := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1.1, fun m hm2 hmsqrt ↦ ?_⟩
  have hmq : m * m ≤ q := Nat.le_sqrt.mp hmsqrt
  exact not_dvd_of_noFactorTree 10 2 h.2 m hm2
    (Nat.mul_self_lt_mul_self_iff.mp (lt_of_le_of_lt hmq h.1.2)) hmq

end PrimeFactorCertification

section MinimalShiftExponents

/-- Predicate asserting that `α > 0` is minimal among positive exponents sending every
`v ∈ cycleSubgroup m n` to a nontrivial cyclic shift `shiftZPow γ v` (`-n < γ < n`, `γ ≠ 0`). -/
def MinimalHClosedExp (m n α : ℕ) [NeZero m] : Prop :=
  0 < α ∧ ∀ r, 0 < r → r < α → ∀ γ : ℤ, -(n : ℤ) < γ → γ < n → γ ≠ 0 →
    ¬ ∀ v ∈ cycleSubgroup m n, (map^[r]) v = shiftZPow γ v

lemma minimalHClosedExp_def (m n α : ℕ) [NeZero m] :
    MinimalHClosedExp m n α ↔
      0 < α ∧ ∀ r, 0 < r → r < α → ∀ γ : ℤ, -(n : ℤ) < γ → γ < n → γ ≠ 0 →
        ¬ ∀ v ∈ cycleSubgroup m n, (map^[r]) v = shiftZPow γ v := Iff.rfl

/-- Predicate asserting that `α > 0` is minimal among positive exponents sending every
`v ∈ cycleSubgroup m n` to a non-unit cyclic shift `shiftZPow γ v` (`-n < γ < n`,
`γ ∉ {-1, 0, 1}`). -/
def MinimalWeakHClosedExp (m n α : ℕ) [NeZero m] : Prop :=
  0 < α ∧ ∀ r, 0 < r → r < α → ∀ γ : ℤ, -(n : ℤ) < γ → γ < n → γ ≠ -1 → γ ≠ 0 → γ ≠ 1 →
    ¬ ∀ v ∈ cycleSubgroup m n, (map^[r]) v = shiftZPow γ v

lemma minimalWeakHClosedExp_def (m n α : ℕ) [NeZero m] :
    MinimalWeakHClosedExp m n α ↔
      0 < α ∧ ∀ r, 0 < r → r < α → ∀ γ : ℤ, -(n : ℤ) < γ → γ < n → γ ≠ -1 → γ ≠ 0 → γ ≠ 1 →
        ¬ ∀ v ∈ cycleSubgroup m n, (map^[r]) v = shiftZPow γ v := Iff.rfl

private lemma map_iterate_mul_eq_shiftZPow_of_eq {n : ℕ} {R : Type*} [Add R] {v : Fin n → R}
    {r : ℕ} {β : ℤ} (h : (map^[r]) v = shiftZPow β v) (k : ℕ) :
    (map^[k * r]) v = shiftZPow ((k : ℤ) * β) v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_one_mul, add_comm (k * r) r, Function.iterate_add_apply, ih,
      map_iterate_shiftZPow, h, ← shiftZPow_add, Nat.cast_add, Nat.cast_one, add_one_mul, add_comm]

private lemma shiftZPow_eq_mod_fin {n : ℕ} {R : Type*} [NeZero n] (β : ℤ) (v : Fin n → R) :
    ∃ b : Fin n, shiftZPow β v = shiftZPow (b.val : ℤ) v := by
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  refine ⟨⟨(β % (n : ℤ)).toNat, by
    have h1 := Int.emod_nonneg β hn.ne'; have h2 := Int.emod_lt_of_pos β hn; omega⟩, ?_⟩
  have hb : (((β % (n : ℤ)).toNat : ℕ) : ℤ) = β % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg β hn.ne')
  exact shiftZPow_eq_of_modEq (by rw [hb]; exact (Int.mod_modEq β n).symm) v

/-- General Euclidean-division minimality lemma: if `r₀ > 0` is minimal among all `r > 0` for
which `(map^[r]) v₀` equals some cyclic shift `shiftZPow (b.val : ℤ) v₀`, then `r₀ ∣ α` for
every `α : ℕ` hitting any cyclic shift `shiftZPow β v₀`. -/
lemma dvd_of_minimal_shift_exp {n : ℕ} {R : Type*} [Add R] [NeZero n] {v₀ : Fin n → R}
    {r₀ : ℕ} (hr₀_pos : 0 < r₀)
    (hr₀_hit : ∃ b : Fin n, (map^[r₀]) v₀ = shiftZPow (b.val : ℤ) v₀)
    (hr₀_min : ∀ r, 0 < r → r < r₀ → ¬ ∃ b : Fin n, (map^[r]) v₀ = shiftZPow (b.val : ℤ) v₀)
    {α : ℕ} {β : ℤ} (hα : (map^[α]) v₀ = shiftZPow β v₀) : r₀ ∣ α := by
  rcases hr₀_hit with ⟨b₀, hb₀⟩
  let q := α / r₀
  let rem := α % r₀
  have hdiv : rem + q * r₀ = α := by
    have hdm := Nat.div_add_mod α r₀; rw [mul_comm] at hdm; exact Nat.add_comm rem (q * r₀) ▸ hdm
  have hrem_eq : (map^[rem]) v₀ = shiftZPow (β - (q : ℤ) * (b₀.val : ℤ)) v₀ := by
    apply shiftZPow_injective ((q : ℤ) * (b₀.val : ℤ))
    rw [← shiftZPow_add, add_sub_cancel, ← hα, ← hdiv, Function.iterate_add_apply,
      ← map_iterate_shiftZPow, ← map_iterate_mul_eq_shiftZPow_of_eq hb₀ q,
      ← Function.iterate_add_apply, add_comm]
  rcases Nat.eq_zero_or_pos rem with hrem0 | hrem_pos
  · exact Nat.dvd_of_mod_eq_zero hrem0
  · obtain ⟨b', hb'⟩ := shiftZPow_eq_mod_fin (β - (q : ℤ) * (b₀.val : ℤ)) v₀
    exact absurd ⟨b', hrem_eq.trans hb'⟩ (hr₀_min rem hrem_pos (Nat.mod_lt α hr₀_pos))

/-- If `v₀ ∈ cycle (basicTuple m n)` and `r₀ > 0` is minimal among all `r > 0` with
`(map^[r]) v₀ = shiftZPow (b.val : ℤ) v₀`, then `r₀ ∣ maxPer m n`. -/
lemma minimal_shift_exp_dvd_maxPer {m n : ℕ} [NeZero m] [NeZero n]
    {v₀ : Fin n → ZMod m} (hv₀ : v₀ ∈ cycle (basicTuple m n)) {r₀ : ℕ} (hr₀_pos : 0 < r₀)
    (hr₀_hit : ∃ b : Fin n, (map^[r₀]) v₀ = shiftZPow (b.val : ℤ) v₀)
    (hr₀_min : ∀ r, 0 < r → r < r₀ → ¬ ∃ b : Fin n, (map^[r]) v₀ = shiftZPow (b.val : ℤ) v₀) :
    r₀ ∣ maxPer m n := by
  have hv₀_mem : v₀ ∈ cycleSubgroup m n := (mem_cycleAddSubgroup_iff v₀).mpr ⟨basicTuple m n, hv₀⟩
  have hper : (map^[maxPer m n]) v₀ = shiftZPow (0 : ℤ) v₀ := by
    rw [shiftZPow_zero]; exact (mem_cycleSubgroup_iff_iterate_maxPer_eq v₀).mp hv₀_mem
  exact dvd_of_minimal_shift_exp hr₀_pos hr₀_hit hr₀_min hper

/-- Any minimal shift exponent `α` witnessing `(map^[α]) v = shiftZPow β v` on `cycleSubgroup m n`
with `-n < β < n` and `β ≠ 0` divides `maxPer m n`. -/
theorem minimal_hclosed_exp_dvd_maxPer {m n α : ℕ} [NeZero m] {β : ℤ}
    (hlo : -(n : ℤ) < β) (hhi : β < n) (hne : β ≠ 0)
    (hstep : ∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v)
    (hmin : MinimalHClosedExp m n α) : α ∣ maxPer m n := by
  have hn_pos : 0 < n := by omega
  have hn : NeZero n := ⟨hn_pos.ne'⟩
  let v₀ : Fin n → ZMod m := (map^[maxLen m n]) (basicTuple m n)
  have hv₀_cyc : v₀ ∈ cycle (basicTuple m n) :=
    (mem_cycle_iff_exists_ge_len _ _).mpr ⟨maxLen m n, le_rfl, rfl⟩
  have hv₀_mem : v₀ ∈ cycleSubgroup m n := map_iterate_maxLen_mem_cycleSubgroup (basicTuple m n)
  obtain ⟨bα, hbα⟩ := shiftZPow_eq_mod_fin β v₀
  have hα_hit : (map^[α]) v₀ = shiftZPow (bα.val : ℤ) v₀ := (hstep v₀ hv₀_mem).trans hbα
  have hα_min : ∀ r, 0 < r → r < α → ¬ ∃ b : Fin n, (map^[r]) v₀ = shiftZPow (b.val : ℤ) v₀ := by
    rintro r hr_pos hr_lt ⟨b, hb⟩
    have hcyc_r : ∀ v ∈ cycleSubgroup m n, (map^[r]) v = shiftZPow (b.val : ℤ) v := by
      rw [← Function.iterate_add_apply, add_comm r (maxLen m n)] at hb
      exact forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple hb
    by_cases hb0 : b = 0
    · subst hb0; simp only [Fin.val_zero, CharP.cast_eq_zero, shiftZPow_zero] at hcyc_r
      apply hmin.2 (α - r) (by omega) (by omega) β hlo hhi hne
      intro v hv
      have hadd : (map^[α - r]) ((map^[r]) v) = (map^[α]) v := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hr_lt.le]
      rw [hcyc_r v hv] at hadd; exact hadd.trans (hstep v hv)
    · have hb_pos : 0 < b.val := Nat.pos_of_ne_zero fun h0 ↦ hb0 (Fin.ext h0)
      exact hmin.2 r hr_pos hr_lt (b.val : ℤ) (by omega) (by omega) (by omega) hcyc_r
  exact minimal_shift_exp_dvd_maxPer hv₀_cyc hmin.1 ⟨bα, hα_hit⟩ hα_min

end MinimalShiftExponents

section RowCertifiers

/-- Shared boolean core checking that `(m, n, L, α, β, fl)` witnesses
`D^{L + α}(e_n) = H^β(D^L(e_n))` and that no `α / q` (`q ∈ fl.dedup`) hits any shift. -/
def checkShiftRowCore (m n L α : ℕ) [NeZero n] (β : ℤ) (fl : List ℕ) : Bool :=
  decide (2 ≤ n) && decide (1 ≤ m) && decide (0 < α) &&
    decide (-(n : ℤ) < β) && decide (β < n) && decide (fl.prod = α) && fl.all isPrimeBool &&
    withNatTuple (fastCoeffMod m n L) fun v0 ↦
      decide (List.ofFn (fastCoeffMod m n (L + α)) = List.ofFn (shiftCoeffMod m n β v0)) &&
      fl.dedup.all fun q ↦ withNatTuple (fastCoeffMod m n (L + α / q)) fun wq ↦
        (List.range n).all fun c ↦ decide (List.ofFn wq ≠ List.ofFn (shiftCoeffMod m n (c : ℤ) v0))

private lemma checkShiftRowCore_sound {m n L α : ℕ} [NeZero m] [NeZero n] {β : ℤ}
    {fl : List ℕ} (h : checkShiftRowCore m n L α β fl = true) :
    2 ≤ n ∧ -(n : ℤ) < β ∧ β < n ∧
      (map^[L + α]) (basicTuple m n) = shiftZPow β ((map^[L]) (basicTuple m n)) ∧
      (∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v) ∧ MinimalHClosedExp m n α := by
  simp only [checkShiftRowCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    withNatTuple_eq, ne_eq, List.ofFn_inj, List.mem_dedup, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hn2, _⟩, hα⟩, hlo⟩, hhi⟩, hprod⟩, hprime_b⟩, ⟨hstep_f, hmin_f⟩⟩
  have hprime : ∀ q ∈ fl, Nat.Prime q := fun q hq ↦ prime_of_isPrimeBool (hprime_b q hq)
  have hstep_bt := (shiftCoeffMod_fastCoeffMod_eq m L α β).mpr hstep_f
  have hcyc := forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple hstep_bt
  let v₀ : Fin n → ZMod m := (map^[L]) (basicTuple m n)
  have hv₀_step : (map^[α]) v₀ = shiftZPow β v₀ := by
    simpa only [v₀, ← Function.iterate_add_apply, add_comm α L] using hstep_bt
  have hper_L : (map^[L + n * α]) (basicTuple m n) = (map^[L]) (basicTuple m n) := by
    rw [add_comm L (n * α), Function.iterate_add_apply]
    change (map^[n * α]) v₀ = v₀
    rw [map_iterate_mul_eq_shiftZPow_of_eq hv₀_step n]
    simpa only [zero_add, mul_comm (n : ℤ) β] using
      (shiftZPow_add_mul_n (0 : ℤ) β v₀).trans (shiftZPow_zero v₀)
  have hlen : len (basicTuple m n) ≤ L :=
    len_le_of_iterate_eq (Nat.mul_pos (NeZero.pos n) hα) hper_L
  have hv₀_mem : v₀ ∈ cycleSubgroup m n :=
    (mem_cycleAddSubgroup_iff v₀).mpr
      ⟨basicTuple m n, (mem_cycle_iff_exists_ge_len _ _).mpr ⟨L, hlen, rfl⟩⟩
  obtain ⟨bα, hbα⟩ := shiftZPow_eq_mod_fin β v₀
  let S : ℕ → Prop := fun r ↦ 0 < r ∧ ∃ b : Fin n, (map^[r]) v₀ = shiftZPow (b.val : ℤ) v₀
  classical
  have hex : ∃ r, S r := ⟨α, hα, bα, hv₀_step.trans hbα⟩
  let r₀ := Nat.find hex
  have hr₀_spec : S r₀ := Nat.find_spec hex
  have hr₀_min : ∀ r, 0 < r → r < r₀ → ¬ ∃ b : Fin n, (map^[r]) v₀ = shiftZPow (b.val : ℤ) v₀ :=
    fun r hr_pos hr_lt hhit ↦ Nat.find_min hex hr_lt ⟨hr_pos, hhit⟩
  have hr₀_dvd : r₀ ∣ α := dvd_of_minimal_shift_exp hr₀_spec.1 hr₀_spec.2 hr₀_min hv₀_step
  have hr₀_eq : r₀ = α := by
    by_contra hne
    obtain ⟨q, hq_mem, t, ht⟩ := exists_mem_dvd_div_of_dvd_prod hprod hprime hr₀_dvd hne
    rcases hr₀_spec.2 with ⟨b₀, hb₀⟩
    have hq_hit : (map^[L + α / q]) (basicTuple m n) =
        shiftZPow (((t * b₀.val) % n : ℕ) : ℤ) ((map^[L]) (basicTuple m n)) := by
      rw [add_comm L (α / q), Function.iterate_add_apply]
      change (map^[α / q]) v₀ = shiftZPow (((t * b₀.val) % n : ℕ) : ℤ) v₀
      rw [ht, mul_comm r₀ t, map_iterate_mul_eq_shiftZPow_of_eq hb₀ t]
      have hmod : ((t : ℤ) * (b₀.val : ℤ)) ≡ (((t * b₀.val) % n : ℕ) : ℤ) [ZMOD n] := by
        have hm := (Int.mod_modEq ((t : ℤ) * (b₀.val : ℤ)) n).symm; simpa [Nat.cast_mul] using hm
      exact shiftZPow_eq_of_modEq hmod v₀
    exact hmin_f q hq_mem ((t * b₀.val) % n) (Nat.mod_lt _ (NeZero.pos n))
      ((shiftCoeffMod_fastCoeffMod_eq m L (α / q) (((t * b₀.val) % n : ℕ) : ℤ)).mp hq_hit)
  have hmin : MinimalHClosedExp m n α := by
    refine ⟨hα, fun r hr_pos hr_lt γ _ _ _ hforall ↦ ?_⟩
    obtain ⟨b, hb⟩ := shiftZPow_eq_mod_fin γ v₀
    exact hr₀_min r hr_pos (hr₀_eq.symm ▸ hr_lt) ⟨b, (hforall v₀ hv₀_mem).trans hb⟩
  exact ⟨hn2, hlo, hhi, hstep_bt, hcyc, hmin⟩

/-- Boolean certifier verifying that `(m, n, L, α, β, fl)` witnesses an $H$-closed space
$\mathbb{Z}_m^n$ with minimal shift exponent `α` and coprime shift `β`. -/
def checkHClosedRow (m n L α : ℕ) (β : ℤ) (fl : List ℕ) : Bool :=
  match n with
  | 0 => false
  | k + 1 => decide (Nat.Coprime β.natAbs (k + 1)) && checkShiftRowCore m (k + 1) L α β fl

/-- One-call soundness theorem for `checkHClosedRow`: certifies `IsHClosed m n`, the shift
action on `cycleSubgroup m n`, and `MinimalHClosedExp m n α`. -/
theorem certify_hclosed_row {m n : ℕ} [NeZero m] (L : ℕ) {α : ℕ} {β : ℤ} (fl : List ℕ)
    (h : checkHClosedRow m n L α β fl = true) :
    IsHClosed m n ∧ (∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v) ∧
      MinimalHClosedExp m n α := by
  rcases n with _ | k
  · simp [checkHClosedRow] at h
  · simp only [checkHClosedRow, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn2, _, _, hstep_bt, hcyc, hmin⟩ := checkShiftRowCore_sound h.2
    exact ⟨isHClosed_of_map_iterate_add_basicTuple_eq_shiftZPow_coprime hn2 hstep_bt h.1,
      hcyc, hmin⟩

/-- Boolean certifier verifying that `(m, n, L, α, β, fl)` witnesses a weakly $H$-closed space
$\mathbb{Z}_m^n$ (`β ∉ {-1, 0, 1}`) with minimal shift exponent `α`. -/
def checkWeaklyHClosedRow (m n L α : ℕ) (β : ℤ) (fl : List ℕ) : Bool :=
  match n with
  | 0 => false
  | k + 1 =>
    decide (β ≠ -1) && decide (β ≠ 0) && decide (β ≠ 1) && checkShiftRowCore m (k + 1) L α β fl

/-- One-call base soundness theorem for `checkWeaklyHClosedRow`: certifies `IsWeaklyHClosed m n`,
the shift action on `cycleSubgroup m n`, `MinimalHClosedExp m n α`, and
`MinimalWeakHClosedExp m n α`. -/
theorem certify_weakly_hclosed_row_base {m n : ℕ} [NeZero m] (L : ℕ) {α : ℕ} {β : ℤ}
    (fl : List ℕ) (h : checkWeaklyHClosedRow m n L α β fl = true) :
    IsWeaklyHClosed m n ∧ (∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v) ∧
      MinimalHClosedExp m n α ∧ MinimalWeakHClosedExp m n α := by
  rcases n with _ | k
  · simp [checkWeaklyHClosedRow] at h
  · simp only [checkWeaklyHClosedRow, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, hne0⟩, _⟩, hcore⟩
    obtain ⟨_, hlo, hhi, hstep_bt, hcyc, hmin⟩ := checkShiftRowCore_sound hcore
    exact ⟨fun u ↦ ⟨β, hlo, hhi, hne0,
      forall_transitionComp_shiftZPow_eq_of_basicTuple hstep_bt u⟩, hcyc, hmin,
      ⟨hmin.1, fun r hr_pos hr_lt γ hlo' hhi' _ h0' _ ↦ hmin.2 r hr_pos hr_lt γ hlo' hhi' h0'⟩⟩

/-- Iterative modular convolution loop checking that `rem` steps starting at `cur` along
step `step` avoid every target tuple list in `targets`. -/
def checkAvoidTargetsLoop (m n : ℕ) (step : Fin n → ℕ) (targets : List (List ℕ)) :
    ℕ → (Fin n → ℕ) → Bool
  | 0, _ => true
  | 1, cur => let curList := List.ofFn cur; targets.all (fun t ↦ decide (curList ≠ t))
  | rem + 2, cur =>
    let curList := List.ofFn cur
    targets.all (fun t ↦ decide (curList ≠ t)) &&
      withNatTuple (convMod m n step cur) fun nxt ↦
        checkAvoidTargetsLoop m n step targets (rem + 1) nxt

private lemma checkAvoidTargetsLoop_spec {n : ℕ} [NeZero n] (m d : ℕ)
    (targets : List (List ℕ)) :
    ∀ (rem r : ℕ),
      checkAvoidTargetsLoop m n (fastCoeffMod m n d) targets rem (fastCoeffMod m n r) = true →
        ∀ j < rem, List.ofFn (fastCoeffMod m n (r + j * d)) ∉ targets
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | 1, r, h, j, hj => by
    obtain rfl : j = 0 := by omega
    simp only [checkAvoidTargetsLoop, List.all_eq_true, decide_eq_true_eq, ne_eq] at h
    intro hmem; exact h _ hmem (by simp)
  | rem + 2, r, h, j, hj => by
    simp only [checkAvoidTargetsLoop, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      ne_eq, withNatTuple_eq] at h
    rw [convMod_fastCoeffMod, add_comm d r] at h
    rcases j with _ | j'
    · intro hmem; exact h.1 _ hmem (by simp)
    · have ih := checkAvoidTargetsLoop_spec m d targets (rem + 1) (r + d) h.2 j' (by omega)
      rwa [show r + (j' + 1) * d = (r + d) + j' * d by ring]

/-- Shared boolean certifier checking that `per (basicTuple m n) = P` and that `gcd(P, n)` steps
of `D^{P / gcd(P, n)}` from `D^L(e_n)` avoid every cyclic shift in `shifts`. -/
def checkPeriodAndAvoidShifts (m n L P : ℕ) [NeZero n] (flP : List ℕ) (shifts : List ℕ) : Bool :=
  decide (1 ≤ m) && decide (2 ≤ n) && decide (0 < P) && decide (flP.prod = P) &&
    flP.all isPrimeBool && withNatTuple (fastCoeffMod m n L) fun v0 ↦
      let v0List := List.ofFn v0
      decide (List.ofFn (fastCoeffMod m n (L + P)) = v0List) &&
        flP.dedup.all (fun q ↦ decide (List.ofFn (fastCoeffMod m n (L + P / q)) ≠ v0List)) &&
        let targets := shifts.map fun (b : ℕ) ↦ List.ofFn (shiftCoeffMod m n (b : ℤ) v0)
        let g := Nat.gcd P n
        if g = 1 then targets.all fun t ↦ decide (v0List ≠ t)
        else withNatTuple (fastCoeffMod m n (P / g)) fun step ↦
          checkAvoidTargetsLoop m n step targets g v0

private lemma not_transitionComp_shiftZPow_of_checkPeriodAndAvoidShifts {m n L P : ℕ}
    [NeZero m] [NeZero n] {flP shifts : List ℕ}
    (h : checkPeriodAndAvoidShifts m n L P flP shifts = true) :
    2 ≤ n ∧ ∀ b ∈ shifts,
      transitionComp (shiftZPow (b : ℤ) (basicTuple m n)) ≠ transitionComp (basicTuple m n) := by
  simp only [checkPeriodAndAvoidShifts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    withNatTuple_eq, ne_eq, List.mem_dedup] at h
  rcases h with ⟨⟨⟨⟨⟨_, hn2⟩, hP⟩, hprod⟩, hprime_b⟩, ⟨⟨hper_f, hmin_f⟩, hloop⟩⟩
  have hprime : ∀ q ∈ flP, Nat.Prime q := fun q hq ↦ prime_of_isPrimeBool (hprime_b q hq)
  let u₀ := basicTuple m n
  have hper_f' : fastCoeffMod m n (L + P) = shiftCoeffMod m n 0 (fastCoeffMod m n L) := by
    rw [shiftCoeffMod_zero_fastCoeffMod]; exact List.ofFn_inj.mp hper_f
  have hper_bt : (map^[L + P]) u₀ = (map^[L]) u₀ := by
    simpa only [shiftZPow_zero] using (shiftCoeffMod_fastCoeffMod_eq m L P 0).mpr hper_f'
  have hlen : len u₀ ≤ L := len_le_of_iterate_eq hP hper_bt
  have hper_eq : per u₀ = P := by
    by_contra hne
    obtain ⟨q, hq_mem, hq_dvd⟩ :=
      exists_mem_dvd_div_of_dvd_prod hprod hprime (per_dvd_of_iterate_eq hper_bt) hne
    have hq_f := (shiftCoeffMod_fastCoeffMod_eq m L (P / q) 0).mp (by
      simpa only [shiftZPow_zero] using (map_iterate_add_eq_iff_per_dvd hlen).mpr hq_dvd)
    rw [shiftCoeffMod_zero_fastCoeffMod] at hq_f; exact hmin_f q hq_mem (congrArg List.ofFn hq_f)
  let v₀ := (map^[L]) u₀
  have hv₀_cyc : v₀ ∈ cycle u₀ := (mem_cycle_iff_exists_ge_len u₀ v₀).mpr ⟨L, hlen, rfl⟩
  have hcyc_v₀ : cycle v₀ = cycle u₀ := cycle_eq_of_mem_cycle hv₀_cyc
  have hlen_v₀ : len v₀ = 0 := (mem_cycle_self_iff_len_eq_zero v₀).mp (hcyc_v₀.symm ▸ hv₀_cyc)
  have hper_v₀ : per v₀ = P := by rw [← cycle_natCard, hcyc_v₀, cycle_natCard, hper_eq]
  have hloop_all : ∀ j < Nat.gcd P n,
      List.ofFn (fastCoeffMod m n (L + j * (P / Nat.gcd P n))) ∉
        shifts.map fun (b : ℕ) ↦ List.ofFn (shiftCoeffMod m n (b : ℤ) (fastCoeffMod m n L)) := by
    by_cases hg1 : Nat.gcd P n = 1
    · simp only [hg1, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at hloop
      intro j hj hmem; obtain rfl : j = 0 := by omega
      exact hloop _ hmem (by simp)
    · simp only [hg1, ↓reduceIte] at hloop
      exact checkAvoidTargetsLoop_spec m (P / Nat.gcd P n) _ (Nat.gcd P n) L hloop
  refine ⟨hn2, fun b hb htc ↦ ?_⟩
  rw [transitionComp_eq_iff_mem, mem_transitionComp_iff_cycle_eq] at htc
  have hsh_mem : shiftZPow (b : ℤ) v₀ ∈ cycle v₀ := by
    rw [hcyc_v₀, ← htc, cycle_shiftZPow]; exact Set.mem_image_of_mem _ hv₀_cyc
  rw [mem_cycle_iff_exists_lt_per, hlen_v₀, hper_v₀] at hsh_mem
  rcases hsh_mem with ⟨r, hr_lt, hr_eq⟩
  rw [zero_add] at hr_eq
  have hr_n : (map^[n * r]) v₀ = v₀ := by
    rw [map_iterate_mul_eq_shiftZPow_of_eq hr_eq.symm n]
    simpa only [zero_add, mul_comm (n : ℤ) (b : ℤ)] using
      (shiftZPow_add_mul_n (0 : ℤ) (b : ℤ) v₀).trans (shiftZPow_zero v₀)
  have hP_dvd : P ∣ n * r :=
    hper_v₀ ▸ per_dvd_of_iterate_eq (α := 0) (by simpa only [zero_add, Function.iterate_zero_apply])
  let g := Nat.gcd P n; let d := P / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hP
  have hd_dvd : d ∣ (n / g) * r := by
    have hmul : g * d ∣ g * ((n / g) * r) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left P n), ← mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right P n)]
      exact hP_dvd
    exact Nat.dvd_of_mul_dvd_mul_left hg_pos hmul
  rcases (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_left hd_dvd with ⟨j, hj_eq⟩
  have hj_lt : j < g := Nat.lt_of_mul_lt_mul_right (by
    rw [mul_comm j d, ← hj_eq, Nat.mul_div_cancel' (Nat.gcd_dvd_left P n)]; exact hr_lt)
  have hhit_bt : (map^[L + j * d]) u₀ = shiftZPow (b : ℤ) ((map^[L]) u₀) := by
    rw [add_comm L (j * d), Function.iterate_add_apply]
    change (map^[j * d]) v₀ = shiftZPow (b : ℤ) v₀
    rw [mul_comm j d, ← hj_eq]; exact hr_eq.symm
  have hhit_f := (shiftCoeffMod_fastCoeffMod_eq m L (j * d) (b : ℤ)).mp hhit_bt
  exact hloop_all j hj_lt (List.mem_map.mpr ⟨b, hb, congrArg List.ofFn hhit_f.symm⟩)

/-- Boolean certifier verifying that `(m, n, L, P, flP)` witnesses `¬ IsWeaklyHClosedSeq
(basicTuple m n)` by verifying `per (basicTuple m n) = P` and checking `gcd(P, n)` steps of
`D^{P / gcd(P, n)}` against all nontrivial shifts `1 ≤ b < n`. -/
def checkNotWeaklyHClosedRow (m n L P : ℕ) (flP : List ℕ) : Bool :=
  match n with | 0 => false | k + 1 => checkPeriodAndAvoidShifts m (k + 1) L P flP (List.range' 1 k)

/-- One-call soundness theorem for `checkNotWeaklyHClosedRow`: certifies
`¬ IsWeaklyHClosedSeq (basicTuple m n)`, `¬ IsWeaklyHClosed m n`, and `¬ IsHClosed m n`. -/
theorem certify_not_weakly_hclosed {m n : ℕ} [NeZero m] (L P : ℕ) (flP : List ℕ)
    (h : checkNotWeaklyHClosedRow m n L P flP = true) :
    ¬ IsWeaklyHClosedSeq (basicTuple m n) ∧ ¬ IsWeaklyHClosed m n ∧ ¬ IsHClosed m n := by
  rcases n with _ | k
  · simp [checkNotWeaklyHClosedRow] at h
  · obtain ⟨hn2, havoid⟩ := not_transitionComp_shiftZPow_of_checkPeriodAndAvoidShifts h
    have hnot_seq : ¬ IsWeaklyHClosedSeq (basicTuple m (k + 1)) := by
      rintro ⟨β, hlo, hhi, hne, htc⟩
      have hk_pos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
      let b : ℕ := (β % ((k + 1 : ℕ) : ℤ)).toNat
      have hb_int : (b : ℤ) = β % ((k + 1 : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg β hk_pos.ne')
      have hlt : β % ((k + 1 : ℕ) : ℤ) < ((k + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos β hk_pos
      have hmod_ne : β % ((k + 1 : ℕ) : ℤ) ≠ 0 := by
        intro h0; rcases Int.dvd_of_emod_eq_zero h0 with ⟨q, hq⟩
        rcases Int.lt_trichotomy q 0 with hq_neg | rfl | hq_pos
        · have hq_le := Int.mul_le_mul_of_nonneg_left (a := q) (b := -1) (by omega) hk_pos.le; omega
        · exact hne (by simpa using hq)
        · have hq_ge := Int.mul_le_mul_of_nonneg_left (a := 1) (b := q) (by omega) hk_pos.le; omega
      have hb_lo : 1 ≤ b := Int.ofNat_le.mp (by rw [hb_int]; omega)
      have hb_hi : b < k + 1 := Int.ofNat_lt.mp (by rw [hb_int]; omega)
      have hb_mem : b ∈ List.range' 1 k := List.mem_range'.mpr ⟨b - 1, by omega, by omega⟩
      have hmod : (b : ℤ) ≡ β [ZMOD ((k + 1 : ℕ) : ℤ)] := by
        rw [hb_int]; exact Int.mod_modEq β ((k + 1 : ℕ) : ℤ)
      rw [← shiftZPow_eq_of_modEq hmod] at htc
      exact havoid b hb_mem htc
    have hnot_w : ¬ IsWeaklyHClosed m (k + 1) := fun hw ↦ hnot_seq (hw (basicTuple m (k + 1)))
    exact ⟨hnot_seq, hnot_w, fun hh ↦ hnot_w (hh.isWeaklyHClosed hn2)⟩

/-- Boolean certifier verifying that `(m, n, L, P, flP)` witnesses `¬ IsHClosedSeq
(basicTuple m n)` by checking `gcd(P, n)` steps of `D^{P / gcd(P, n)}` against `H^1`. -/
def checkNotIsHClosedRow (m n L P : ℕ) (flP : List ℕ) : Bool :=
  match n with | 0 => false | k + 1 => checkPeriodAndAvoidShifts m (k + 1) L P flP [1]

/-- One-call soundness theorem for `checkNotIsHClosedRow`: certifies
`¬ IsHClosedSeq (basicTuple m n)` and `¬ IsHClosed m n`. -/
theorem certify_not_isHClosed {m n : ℕ} [NeZero m] (L P : ℕ) (flP : List ℕ)
    (h : checkNotIsHClosedRow m n L P flP = true) :
    ¬ IsHClosedSeq (basicTuple m n) ∧ ¬ IsHClosed m n := by
  rcases n with _ | k
  · simp [checkNotIsHClosedRow] at h
  · obtain ⟨_, havoid⟩ := not_transitionComp_shiftZPow_of_checkPeriodAndAvoidShifts h
    have hnot_seq : ¬ IsHClosedSeq (basicTuple m (k + 1)) := fun hh ↦ havoid 1
      List.mem_cons_self
      ((isHClosedSeq_iff_transitionComp_eq (basicTuple m (k + 1))).mp hh 1 (by omega) (by omega))
    exact ⟨hnot_seq, fun hh ↦ hnot_seq (hh (basicTuple m (k + 1)))⟩

end RowCertifiers

end Papers.arxiv_2502_03345
