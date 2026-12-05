module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nojan Sheybani, Tengkai Gong, Anees Ahmed,
   Nges Brian Njungle, Michel Kinsy, Farinaz Koushanfar, "Gotta Hash 'Em All! Speeding Up Hash
   Functions for Zero-Knowledge Proof Applications", arXiv:2501.18780,
   https://arxiv.org/abs/2501.18780. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fast Division with Reciprocal Lookup Tables and Mixed-Radix Decomposition

Formalizes the constant-divisor reciprocal lookup-table division method (`Section 5.1`,
`main.tex:332-335`) and the mixed-radix `Decomp` / `Comp` transformations used by Reinforced
Concrete's `Bar` layer (`Section 3.3`, `main.tex:273-275`; `Section 5.2`, `main.tex:339-344`)
from `arXiv:2501.18780`.

## Main definitions

* `Papers.arxiv_2501_18780.fastDivFloor`: lookup-table reciprocal division using floor
  truncation `⌊2^k / s⌋`.
* `Papers.arxiv_2501_18780.fastDivCeil`: lookup-table reciprocal division using ceiling
  rounding `⌈2^k / s⌉ = (2^k + s - 1) / s`.
* `Papers.arxiv_2501_18780.rcDecomp`, `Papers.arxiv_2501_18780.rcComp`: mixed-radix
  decomposition (`Decomp`) and Horner-style composition (`Comp`) for bucket sizes
  `s : Fin n → ℕ`.
* `Papers.arxiv_2501_18780.rcDecompFast`: hardware realization of `Decomp` using
  `fastDivCeil` (`main.tex:334, 342`).
* `Papers.arxiv_2501_18780.mixedRadixEquiv`: explicit bijection between `Fin (∏ i, s i)` and
  `(i : Fin n) → Fin (s i)`.

## Main results

* `Papers.arxiv_2501_18780.fastDivCeil_eq_div`: exactness `(x * ⌈2^k / s⌉) >>> k = x / s`
  whenever `0 < s` and `x * (s - 1) < 2 ^ k`.
* `Papers.arxiv_2501_18780.fastDivCeil_bn254`: BN254 instantiation (`w = 254`, `k = 508`,
  `main.tex:334`).
* `Papers.arxiv_2501_18780.fastDivFloor_self_eq_zero`,
  `Papers.arxiv_2501_18780.fastDivFloor_bn254_counterexample`: counterexample showing that
  floor truncation `⌊2^k / s⌋` fails at `x = s` whenever `s ∤ 2 ^ k`.
* `Papers.arxiv_2501_18780.rcComp_rcDecomp`, `Papers.arxiv_2501_18780.rcDecomp_rcComp`:
  inverse identities for mixed-radix `Decomp` and `Comp`.
* `Papers.arxiv_2501_18780.rcDecompFast_eq_rcDecomp`: exactness of LUT-division `Decomp`.
* `Papers.arxiv_2501_18780.zmod_prime_subfield_eq_top`: every subfield of a prime field
  `ZMod p` is `⊤` (clarifying `main.tex:274`).
-/

public section

namespace Papers.arxiv_2501_18780

/-! ### Fast Division with Precomputed Reciprocal Lookup Tables (`main.tex:332-335`) -/

/-- Floor-truncated reciprocal lookup-table division: `(x * ⌊2^k / s⌋) >>> k`. -/
def fastDivFloor (k s x : ℕ) : ℕ :=
  (x * (2 ^ k / s)) >>> k

/-- Ceiling-rounded reciprocal lookup-table division: `(x * ⌈2^k / s⌉) >>> k`, where
`⌈2^k / s⌉ = (2^k + s - 1) / s` (`main.tex:334`). -/
def fastDivCeil (k s x : ℕ) : ℕ :=
  (x * ((2 ^ k + s - 1) / s)) >>> k

/-- **Exactness of ceiling-rounded reciprocal LUT division** (`Section 5.1`, `main.tex:334`):
for any shift `k`, divisor `s > 0`, and dividend `x` satisfying `x * (s - 1) < 2 ^ k`,
`fastDivCeil k s x = x / s`. -/
theorem fastDivCeil_eq_div {k s x : ℕ} (hs : 0 < s) (hbound : x * (s - 1) < 2 ^ k) :
    fastDivCeil k s x = x / s := by
  unfold fastDivCeil
  rw [Nat.shiftRight_eq_div_pow]
  set m := (2 ^ k + s - 1) / s with hm_def
  set q := x / s with hq_def
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdm : s * m + (2 ^ k + s - 1) % s = 2 ^ k + s - 1 := by
    rw [hm_def, Nat.div_add_mod]
  have hrem_lt : (2 ^ k + s - 1) % s < s := Nat.mod_lt _ hs
  have hsm_ge : 2 ^ k ≤ s * m := by omega
  have hsm_le : s * m ≤ 2 ^ k + (s - 1) := by omega
  have hxq_le : s * q ≤ x := Nat.mul_div_le x s
  have hxq_lt : x < s * (q + 1) := by
    have hx := Nat.div_add_mod x s
    have hr := Nat.mod_lt x hs
    nlinarith
  have hlo : q * 2 ^ k ≤ x * m := by
    have hmul : s * (q * 2 ^ k) ≤ s * (x * m) := by
      calc s * (q * 2 ^ k) = (s * q) * 2 ^ k := by ring
        _ ≤ x * 2 ^ k := Nat.mul_le_mul_right _ hxq_le
        _ ≤ x * (s * m) := Nat.mul_le_mul_left _ hsm_ge
        _ = s * (x * m) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hs
  have hhi : x * m < (q + 1) * 2 ^ k := by
    have hmul : s * (x * m) < s * ((q + 1) * 2 ^ k) := by
      calc s * (x * m) = x * (s * m) := by ring
        _ ≤ x * (2 ^ k + (s - 1)) := Nat.mul_le_mul_left _ hsm_le
        _ = x * 2 ^ k + x * (s - 1) := Nat.mul_add _ _ _
        _ < x * 2 ^ k + 2 ^ k := Nat.add_lt_add_left hbound _
        _ = (x + 1) * 2 ^ k := by ring
        _ ≤ (s * (q + 1)) * 2 ^ k := Nat.mul_le_mul_right _ hxq_lt
        _ = s * ((q + 1) * 2 ^ k) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hge : q ≤ x * m / 2 ^ k := (Nat.le_div_iff_mul_le hpow_pos).2 hlo
  have hlt : x * m / 2 ^ k < q + 1 := (Nat.div_lt_iff_lt_mul hpow_pos).2 hhi
  omega

/-- Exact remainder recovery paired with `fastDivCeil`: `x - s * fastDivCeil k s x = x % s`. -/
theorem fastDivCeil_rem_eq_mod {k s x : ℕ} (hs : 0 < s) (hbound : x * (s - 1) < 2 ^ k) :
    x - s * fastDivCeil k s x = x % s := by
  rw [fastDivCeil_eq_div hs hbound]
  have h := Nat.div_add_mod x s
  omega

/-- Bitwidth sufficiency criterion: if `x < 2 ^ w`, `1 ≤ s ≤ 2 ^ b`, and `w + b ≤ k`, then
`fastDivCeil k s x = x / s`. -/
theorem fastDivCeil_eq_div_of_lt_two_pow {w b k s x : ℕ}
    (hs : 0 < s) (hsb : s ≤ 2 ^ b) (hx : x < 2 ^ w) (hk : w + b ≤ k) :
    fastDivCeil k s x = x / s := by
  apply fastDivCeil_eq_div hs
  have h1 : x * (s - 1) < 2 ^ w * 2 ^ b := by
    have hs1 : s - 1 < 2 ^ b := by omega
    calc x * (s - 1) < 2 ^ w * (s - 1 + 1) := by
          have : x + 1 ≤ 2 ^ w := hx
          nlinarith
      _ = 2 ^ w * s := by rw [Nat.sub_add_cancel hs]
      _ ≤ 2 ^ w * 2 ^ b := Nat.mul_le_mul_left _ hsb
  calc x * (s - 1) < 2 ^ w * 2 ^ b := h1
    _ = 2 ^ (w + b) := (pow_add 2 w b).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk

/-- **BN254 fast division exactness** (`main.tex:334`): with scaling shift `k = 508` (double the
254-bit BN254 input width), `fastDivCeil 508 s x = x / s` for all `x < 2 ^ 254` and all
divisors `1 ≤ s ≤ 2 ^ 254`. -/
theorem fastDivCeil_bn254 {s x : ℕ} (hs : 0 < s) (hsb : s ≤ 2 ^ 254) (hx : x < 2 ^ 254) :
    fastDivCeil 508 s x = x / s :=
  fastDivCeil_eq_div_of_lt_two_pow hs hsb hx (by omega)

/-! ### Formalization Note 2: Floor-Truncation Counterexample (`main.tex:334`) -/

/-- **Counterexample 2a (`main.tex:334`)**: for any shift `k` and any divisor `s > 0` that does
not divide `2 ^ k`, floor-truncated LUT division `fastDivFloor k s s` returns `0` instead of
`s / s = 1`. -/
theorem fastDivFloor_self_eq_zero {k s : ℕ} (hs : 0 < s) (hndvd : ¬ s ∣ 2 ^ k) :
    fastDivFloor k s s = 0 ∧ s / s = 1 := by
  refine ⟨?_, Nat.div_self hs⟩
  unfold fastDivFloor
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_eq_of_lt
  have hmod_ne : 2 ^ k % s ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hdm := Nat.div_add_mod (2 ^ k) s
  omega

/-- **Counterexample 2b (`main.tex:334`, BN254 shift `k = 508`)**: with `k = 508`, `s = 3`,
and `x = 3 < 2 ^ 254`, floor-truncated LUT division gives `0 ≠ 1 = 3 / 3`. -/
theorem fastDivFloor_bn254_counterexample :
    fastDivFloor 508 3 3 = 0 ∧ fastDivFloor 508 3 3 ≠ 3 / 3 := by
  have hndvd : ¬ (3 ∣ 2 ^ 508) := by
    intro h
    have h3 : 3 ∣ 2 := (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  have ⟨h0, h1⟩ := fastDivFloor_self_eq_zero (k := 508) (s := 3) (by decide) hndvd
  exact ⟨h0, by omega⟩

/-! ### Mixed-Radix `Decomp` and `Comp` (`main.tex:273-275, 339-344`) -/

/-- Mixed-radix decomposition `Decomp`: extracts digits `v : Fin n → ℕ` from a natural number
`x` with bucket sizes `s : Fin n → ℕ` by iterated division from the least-significant bucket
`Fin.last` down to `0` (`main.tex:273-275, 334`). -/
def rcDecomp : {n : ℕ} → (s : Fin n → ℕ) → ℕ → Fin n → ℕ
  | 0, _, _ => Fin.elim0
  | _ + 1, s, x =>
    Fin.snoc (rcDecomp (fun i => s i.castSucc) (x / s (Fin.last _))) (x % s (Fin.last _))

@[simp]
theorem rcDecomp_zero (s : Fin 0 → ℕ) (x : ℕ) : rcDecomp s x = Fin.elim0 := by
  rfl

@[simp]
theorem rcDecomp_succ {m : ℕ} (s : Fin (m + 1) → ℕ) (x : ℕ) :
    rcDecomp s x =
      Fin.snoc (rcDecomp (fun i => s i.castSucc) (x / s (Fin.last m))) (x % s (Fin.last m)) := by
  rfl

/-- Mixed-radix Horner composition `Comp`: recomposes digits `v : Fin n → ℕ` into a natural
number with bucket sizes `s : Fin n → ℕ` (`main.tex:273-275, 344`). -/
def rcComp : {n : ℕ} → (s : Fin n → ℕ) → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0
  | _ + 1, s, v =>
    rcComp (fun i => s i.castSucc) (fun i => v i.castSucc) * s (Fin.last _) + v (Fin.last _)

@[simp]
theorem rcComp_zero (s : Fin 0 → ℕ) (v : Fin 0 → ℕ) : rcComp s v = 0 := by
  rfl

@[simp]
theorem rcComp_succ {m : ℕ} (s : Fin (m + 1) → ℕ) (v : Fin (m + 1) → ℕ) :
    rcComp s v =
      rcComp (fun i => s i.castSucc) (fun i => v i.castSucc) * s (Fin.last m) +
        v (Fin.last m) := by
  rfl

/-- Hardware LUT-division realization of `rcDecomp` replacing division by `fastDivCeil k`
(`Section 5.1–5.2`, `main.tex:334, 342`). -/
def rcDecompFast (k : ℕ) : {n : ℕ} → (s : Fin n → ℕ) → ℕ → Fin n → ℕ
  | 0, _, _ => Fin.elim0
  | _ + 1, s, x =>
    let sl := s (Fin.last _)
    let q := fastDivCeil k sl x
    let r := x - sl * q
    Fin.snoc (rcDecompFast k (fun i => s i.castSucc) q) r

/-- Every digit produced by `rcDecomp s x` lies strictly below its bucket modulus `s i`. -/
theorem rcDecomp_lt : ∀ {n : ℕ} (s : Fin n → ℕ), (∀ i, 0 < s i) →
    ∀ (x : ℕ) (i : Fin n), rcDecomp s x i < s i
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, s, hs, x, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [rcDecomp, Fin.snoc_last]
      exact Nat.mod_lt x (hs (Fin.last m))
    · simp only [rcDecomp, Fin.snoc_castSucc]
      exact rcDecomp_lt (fun k => s k.castSucc) (fun k => hs k.castSucc) _ j

/-- Recomposing valid mixed-radix digits yields a value strictly below `∏ i, s i`. -/
theorem rcComp_lt : ∀ {n : ℕ} (s : Fin n → ℕ) (v : Fin n → ℕ),
    (∀ i, v i < s i) → rcComp s v < ∏ i, s i
  | 0, _, _, _ => by simp [rcComp]
  | m + 1, s, v, hv => by
    rw [rcComp, Fin.prod_univ_castSucc]
    have ih := rcComp_lt (fun i => s i.castSucc) (fun i => v i.castSucc) (fun i => hv i.castSucc)
    have hlast := hv (Fin.last m)
    have hle : rcComp (fun i => s i.castSucc) (fun i => v i.castSucc) + 1 ≤
        ∏ i : Fin m, s i.castSucc := ih
    calc rcComp (fun i => s i.castSucc) (fun i => v i.castSucc) * s (Fin.last m) + v (Fin.last m)
        < rcComp (fun i => s i.castSucc) (fun i => v i.castSucc) * s (Fin.last m) +
            s (Fin.last m) := Nat.add_lt_add_left hlast _
      _ = (rcComp (fun i => s i.castSucc) (fun i => v i.castSucc) + 1) * s (Fin.last m) := by ring
      _ ≤ (∏ i : Fin m, s i.castSucc) * s (Fin.last m) := Nat.mul_le_mul_right _ hle

/-- Left-inverse identity: `rcComp s (rcDecomp s x) = x` for all `x < ∏ i, s i`. -/
theorem rcComp_rcDecomp : ∀ {n : ℕ} (s : Fin n → ℕ), (∀ i, 0 < s i) →
    ∀ {x : ℕ}, x < ∏ i, s i → rcComp s (rcDecomp s x) = x
  | 0, _, _, x, hx => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at hx
    simp only [rcComp]
    omega
  | m + 1, s, hs, x, hx => by
    rw [Fin.prod_univ_castSucc] at hx
    simp only [rcComp, rcDecomp, Fin.snoc_castSucc, Fin.snoc_last]
    have hq_lt : x / s (Fin.last m) < ∏ i : Fin m, s i.castSucc :=
      (Nat.div_lt_iff_lt_mul (hs (Fin.last m))).2 hx
    rw [rcComp_rcDecomp (fun i => s i.castSucc) (fun i => hs i.castSucc) hq_lt,
      mul_comm, Nat.div_add_mod]

/-- Right-inverse identity: `rcDecomp s (rcComp s v) = v` for all valid digit tuples
`∀ i, v i < s i`. -/
theorem rcDecomp_rcComp : ∀ {n : ℕ} (s : Fin n → ℕ) (v : Fin n → ℕ),
    (∀ i, v i < s i) → rcDecomp s (rcComp s v) = v
  | 0, _, v, _ => funext fun i => Fin.elim0 i
  | m + 1, s, v, hv => by
    have hsl : 0 < s (Fin.last m) := Nat.pos_of_ne_zero (by
      have := hv (Fin.last m); omega)
    have hdiv : rcComp s v / s (Fin.last m) =
        rcComp (fun i => s i.castSucc) (fun i => v i.castSucc) := by
      rw [rcComp, mul_comm, Nat.mul_add_div hsl, Nat.div_eq_of_lt (hv (Fin.last m)), add_zero]
    have hmod : rcComp s v % s (Fin.last m) = v (Fin.last m) := by
      rw [rcComp, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hv (Fin.last m))]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [rcDecomp, Fin.snoc_last, hmod]
    · simp only [rcDecomp, Fin.snoc_castSucc, hdiv]
      have ih := rcDecomp_rcComp (fun k => s k.castSucc) (fun k => v k.castSucc)
        (fun k => hv k.castSucc)
      exact congrFun ih j

/-- Explicit bijection between `Fin (∏ i, s i)` and the mixed-radix digit space
`(i : Fin n) → Fin (s i)`. -/
def mixedRadixEquiv {n : ℕ} (s : Fin n → ℕ) (hs : ∀ i, 0 < s i) :
    Fin (∏ i, s i) ≃ ((i : Fin n) → Fin (s i)) where
  toFun x i := ⟨rcDecomp s x.val i, rcDecomp_lt s hs x.val i⟩
  invFun v :=
    ⟨rcComp s (fun i => (v i).val), rcComp_lt s (fun i => (v i).val) (fun i => (v i).isLt)⟩
  left_inv x := Fin.ext (rcComp_rcDecomp s hs x.isLt)
  right_inv v := funext fun i => Fin.ext (congrFun (rcDecomp_rcComp s (fun j => (v j).val)
    (fun j => (v j).isLt)) i)

/-- **Exactness of LUT-division `Decomp`** (`Section 5.1–5.2`, `main.tex:334, 342`): when
`x * (s i - 1) < 2 ^ k` holds for every bucket modulus `s i > 0`, `rcDecompFast k s x`
computes the exact same mixed-radix digits as `rcDecomp s x`. -/
theorem rcDecompFast_eq_rcDecomp : ∀ {k n : ℕ} (s : Fin n → ℕ), (∀ i, 0 < s i) →
    ∀ {x : ℕ}, (∀ i, x * (s i - 1) < 2 ^ k) → rcDecompFast k s x = rcDecomp s x
  | _, 0, _, _, _, _ => rfl
  | k, m + 1, s, hs, x, hbound => by
    simp only [rcDecompFast, rcDecomp]
    have hq : fastDivCeil k (s (Fin.last m)) x = x / s (Fin.last m) :=
      fastDivCeil_eq_div (hs (Fin.last m)) (hbound (Fin.last m))
    have hr : x - s (Fin.last m) * fastDivCeil k (s (Fin.last m)) x = x % s (Fin.last m) :=
      fastDivCeil_rem_eq_mod (hs (Fin.last m)) (hbound (Fin.last m))
    rw [hr, hq]
    congr 1
    apply rcDecompFast_eq_rcDecomp (fun i => s i.castSucc) (fun i => hs i.castSucc)
    intro i
    have hle : x / s (Fin.last m) ≤ x := Nat.div_le_self x _
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) (hbound i.castSucc)

/-- Every subfield of a prime field `ZMod p` equals `⊤` (clarifying `main.tex:274`, where
`Decomp` decomposes integer representatives into mixed-radix buckets `Fin (s i)` rather than
proper subfields of `ZMod p`). -/
theorem zmod_prime_subfield_eq_top {p : ℕ} [Fact p.Prime] (K : Subfield (ZMod p)) :
    K = ⊤ := by
  ext x
  simp only [Subfield.mem_top, iff_true]
  rw [← ZMod.natCast_zmod_val x]
  exact natCast_mem K x.val

end Papers.arxiv_2501_18780
