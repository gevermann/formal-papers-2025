module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Colin Percival, Yan X Zhang,
   "Chunking Attacks on File Backup Services using Content-Defined Chunking", arXiv:2504.02095,
   https://arxiv.org/abs/2504.02095. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Borg (Buzhash) Parameter Extraction Attacks

Formalizes Section 3.2 of `arXiv:2504.02095` (*Chunking Attacks on File Backup Services using
Content-Defined Chunking* by Boris Alexeev, Colin Percival, and Yan X Zhang): the simplified
32-bit Buzhash chunker (`N = 4095`, 21 zero tail bits), Attack 3 (known-plaintext linear algebra
over `GF(2)`), the universal 11-dimensional chunk-invariant
constant-shift kernel, the algebraic isomorphism with `R = GF(2)[X] / ⟨X³² - 1⟩`, the key
summation identity `∑_{i=0}^{4094} X^i = X³¹` in `R` (together with a counterexample showing
`∑_{i=0}^{4095} X^i ≠ 0` in `GF(2)[X]`, `main.tex:304`), exact unit invertibility in `R`, and
Attack 4 (chosen-plaintext polynomial attack).

## Main definitions

- `Papers.arxiv_2504_02095.BitWord`: 32-bit words `Fin 32 → ZMod 2` with XOR as addition.
- `Papers.arxiv_2504_02095.cyclicShift`: 1-bit cyclic shift `s` (`main.tex:261,279,292`).
- `Papers.arxiv_2504_02095.buzhashWindow` and `Papers.arxiv_2504_02095.IsBorgClash`:
  32-bit Buzhash rolling hash on a 4095-byte window and its 21-zero-bit clash predicate.
- `Papers.arxiv_2504_02095.borgLinearSystem`: The `21m × 2¹³` homogeneous `GF(2)`-linear system
  of Attack 3 (`main.tex:273-284`).
- `Papers.arxiv_2504_02095.borgShiftSubspace`: The 11-dimensional subspace of constant key shifts
  leaving all Borg clashes invariant.
- `Papers.arxiv_2504_02095.BorgRing`: The quotient ring `AdjoinRoot (X ^ 32 - 1 : (ZMod 2)[X])`
  (`main.tex:289`).
- `Papers.arxiv_2504_02095.bitWordEquivBorgRing`: Explicit `GF(2)`-linear isomorphism between
  `BitWord` and `BorgRing` intertwining `cyclicShift` with multiplication by `X` (`main.tex:291`).

## Main results

- `Papers.arxiv_2504_02095.mem_ker_borgLinearSystem_iff`: Exact equivalence between satisfying `m`
  Borg clashes and lying in `ker (borgLinearSystem w)` (Attack 3, `main.tex:278-282`).
- `Papers.arxiv_2504_02095.buzhash_shift_invariant`,
  `Papers.arxiv_2504_02095.finrank_borgShiftSubspace`,
  `Papers.arxiv_2504_02095.borg_attack3_equation_counts`, and
  `Papers.arxiv_2504_02095.borg_attack3_recovery_of_finrank_eq`: Exact structure of the
  11-dimensional universal kernel, equation counts, and observational key recovery.
- `Papers.arxiv_2504_02095.bitWordEquivBorgRing_cyclicShift`: `p(s(v)) = X · p(v)` in `BorgRing`
  (`main.tex:292`).
- `Papers.arxiv_2504_02095.sum_borgX_4096_eq_zero`,
  `Papers.arxiv_2504_02095.sum_X_4096_ne_zero_poly`, and
  `Papers.arxiv_2504_02095.sum_borgX_4095_eq`: The `∑_{i=0}^{4094} X^i = X³¹` identity in
  `BorgRing` (`main.tex:304`).
- `Papers.arxiv_2504_02095.borg_isUnit_iff_eval1`: An element `q ∈ BorgRing` is a unit iff
  `borgEval1 q = 1`, with explicit inverse `borgInv q`.
- `Papers.arxiv_2504_02095.borg_binary_clash_eq`,
  `Papers.arxiv_2504_02095.borg_two_clash_elim`, and
  `Papers.arxiv_2504_02095.borg_attack4_recovery`: Algebraic elimination and full observational
  recovery for Attack 4 (`main.tex:296-329`).
-/

public section

namespace Papers.arxiv_2504_02095

open Polynomial

/-- A 32-bit word modeled as a vector in `(ZMod 2)³²`, where bitwise XOR is vector addition
(`main.tex:252,269`). -/
abbrev BitWord : Type := Fin 32 → ZMod 2

/-- Hard-coded Borg Buzhash window length `N = 4095` (`main.tex:261`). -/
def borgWindowLen : ℕ := 4095

/-- Number of trailing zero bits triggering a Borg clash (`21`; `main.tex:262`). -/
def borgZeroBits : ℕ := 21

/-- Cyclic 1-bit shift `s : BitWord → BitWord` sending `(y₀, y₁, ..., y₃₁)` to
`(y₁, ..., y₃₁, y₀)` so that `(s v)_j = v_{(j+1) mod 32}` and `p(s(v)) = X · p(v)`
(`main.tex:261,279,292`). -/
def cyclicShift (v : BitWord) : BitWord :=
  fun j ↦ v ⟨(j.val + 1) % 32, Nat.mod_lt _ (by decide)⟩

/-- Iterated cyclic shift formula: `(s^k v)_j = v_{(j + k) mod 32}` (`main.tex:279`). -/
theorem cyclicShift_iterate_apply (k : ℕ) (v : BitWord) (j : Fin 32) :
    (cyclicShift^[k] v) j = v ⟨(j.val + k) % 32, Nat.mod_lt _ (by decide)⟩ := by
  induction k generalizing j with
  | zero =>
    simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', cyclicShift, ih]
    congr 1
    ext
    dsimp only
    omega

/-- `cyclicShift` is additive (commutes with bitwise XOR). -/
theorem cyclicShift_add (u v : BitWord) :
    cyclicShift (u + v) = cyclicShift u + cyclicShift v := by
  ext j
  rfl

/-- `cyclicShift` fixes `0`. -/
theorem cyclicShift_zero : cyclicShift 0 = 0 := by
  ext j
  rfl

/-- Iterated `cyclicShift` commutes with finite sums. -/
theorem cyclicShift_iterate_add (k : ℕ) (u v : BitWord) :
    cyclicShift^[k] (u + v) = cyclicShift^[k] u + cyclicShift^[k] v := by
  ext j
  simp [cyclicShift_iterate_apply]

/-- 32-bit Buzhash rolling hash on a 4095-byte window `w : Fin 4095 → B` (indexed from newest
byte `w 0` to oldest byte `w 4094`, matching `main.tex:270,297`):
`⊕_{i=0}^{4094} s^i(x[w_i])`. -/
def buzhashWindow {B : Type*} (x : B → BitWord) (w : Fin 4095 → B) : BitWord :=
  ∑ i : Fin 4095, cyclicShift^[i.val] (x (w i))

/-- Forward-order Buzhash rolling hash on a 4095-byte stream slice `b₀, ..., b₄₀₉₄`
(`main.tex:260`): `⊕_{i=0}^{4094} s^{4094 - i}(x[b_i])`. -/
def buzhashWindowForward {B : Type*} (x : B → BitWord) (b : Fin 4095 → B) : BitWord :=
  ∑ i : Fin 4095, cyclicShift^[4094 - i.val] (x (b i))

/-- Forward-order Buzhash (`main.tex:260`) equals `buzhashWindow` (`main.tex:270`) on the reversed
window `b ∘ Fin.rev`. -/
theorem buzhashWindowForward_eq_rev {B : Type*} (x : B → BitWord) (b : Fin 4095 → B) :
    buzhashWindowForward x b = buzhashWindow x (b ∘ Fin.rev) := by
  unfold buzhashWindowForward buzhashWindow
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, Fin.val_rev]
  rw [show 4094 - i.val = 4095 - (i.val + 1) by omega]

/-- A 32-bit word satisfies the Borg clash condition iff its last 21 bits (indices `11, ..., 31`)
are all `0` (`main.tex:262,270`). -/
def IsBorgZeroTail (v : BitWord) : Prop :=
  ∀ r : Fin 21, v ⟨11 + r.val, by omega⟩ = 0

/-- A 4095-byte window `w` produces a Borg clash under table `x` iff its Buzhash value has 21
trailing zero bits (`main.tex:262,270`). -/
def IsBorgClash {B : Type*} (x : B → BitWord) (w : Fin 4095 → B) : Prop :=
  IsBorgZeroTail (buzhashWindow x w)

/-- Explicit bit-level characterization of a Borg clash (`main.tex:279`): for each of the 21 low
bit positions `j = 11 + r`, `∑_{k=0}^{4094} x[w_k]_{(j + k) mod 32} = 0 (mod 2)`. -/
theorem isBorgClash_iff_bit_sum {B : Type*} (x : B → BitWord) (w : Fin 4095 → B) :
    IsBorgClash x w ↔
      ∀ r : Fin 21,
        ∑ k : Fin 4095, x (w k) ⟨(11 + r.val + k.val) % 32, Nat.mod_lt _ (by decide)⟩ = 0 := by
  unfold IsBorgClash IsBorgZeroTail buzhashWindow
  refine forall_congr' fun r ↦ ?_
  rw [Finset.sum_apply]
  refine Eq.congr_left ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact cyclicShift_iterate_apply k.val (x (w k)) ⟨11 + r.val, by omega⟩

/-! ### Attack 3: Linear Algebra over `GF(2)` and Universal 11-Dimensional Shift Kernel -/

/-- Flattens a 256-entry Borg byte table `Fin 256 → BitWord` into a vector in
`(Fin 256 × Fin 32) → ZMod 2` (`256 · 32 = 2¹³ = 8192` variables; `main.tex:269`). -/
def flattenBorgTable : (Fin 256 → BitWord) ≃ₗ[ZMod 2] ((Fin 256 × Fin 32) → ZMod 2) where
  toFun x p := x p.1 p.2
  invFun y b j := y (b, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Total number of `GF(2)` unknowns in Attack 3 is `256 · 32 = 2¹³ = 8192` (`main.tex:269,281`). -/
theorem borg_num_unknowns :
    Module.finrank (ZMod 2) ((Fin 256 × Fin 32) → ZMod 2) = 2 ^ 13 := by
  rw [Module.finrank_pi_fintype]
  simp

/-- The homogeneous `GF(2)`-linear system induced by `m` Borg clashes (`21 · m` equations in `2¹³`
unknowns; Attack 3, `main.tex:273-284`). -/
def borgLinearSystem {m : ℕ} (w : Fin m → Fin 4095 → Fin 256) :
    ((Fin 256 × Fin 32) → ZMod 2) →ₗ[ZMod 2] ((Fin m × Fin 21) → ZMod 2) where
  toFun y q :=
    ∑ k : Fin 4095, y (w q.1 k, ⟨(11 + q.2.val + k.val) % 32, Nat.mod_lt _ (by decide)⟩)
  map_add' y₁ y₂ := by
    ext q
    simp [Finset.sum_add_distrib]
  map_smul' c y := by
    ext q
    simp [Finset.mul_sum]

private theorem borgLinearSystem_apply {m : ℕ} (w : Fin m → Fin 4095 → Fin 256)
    (y : (Fin 256 × Fin 32) → ZMod 2) (q : Fin m × Fin 21) :
    borgLinearSystem w y q =
      ∑ k : Fin 4095, y (w q.1 k, ⟨(11 + q.2.val + k.val) % 32, Nat.mod_lt _ (by decide)⟩) := by
  simp only [borgLinearSystem, LinearMap.coe_mk, AddHom.coe_mk]

private theorem flattenBorgTable_apply (x : Fin 256 → BitWord) (p : Fin 256 × Fin 32) :
    flattenBorgTable x p = x p.1 p.2 := by
  rfl

/-- Exact linear-algebra equivalence for Attack 3 (`main.tex:278-282`): a key table `x` satisfies
all `m` Borg clashes `w 0, ..., w (m - 1)` iff `flattenBorgTable x ∈ ker (borgLinearSystem w)`. -/
theorem mem_ker_borgLinearSystem_iff {m : ℕ} (w : Fin m → Fin 4095 → Fin 256)
    (x : Fin 256 → BitWord) :
    flattenBorgTable x ∈ LinearMap.ker (borgLinearSystem w) ↔
      ∀ c : Fin m, IsBorgClash x (w c) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h c
    rw [isBorgClash_iff_bit_sum]
    intro r
    have hr : borgLinearSystem w (flattenBorgTable x) (c, r) = 0 := congrFun h (c, r)
    rw [borgLinearSystem_apply] at hr
    simpa [flattenBorgTable_apply] using hr
  · intro h
    funext q
    rw [borgLinearSystem_apply]
    simpa [flattenBorgTable_apply] using (isBorgClash_iff_bit_sum x (w q.1)).mp (h q.1) q.2

/-- For any constant word `c : BitWord`, summing its `4095` cyclic shifts `s^0(c) ⊕ ⋯ ⊕ s^4094(c)`
cancels `127` full 32-step cycles (`128` copies of every bit except `j + 31`, which occurs `127`
times) and equals `s³¹(c)` (`main.tex:304`). -/
theorem sum_cyclicShift_4095 (c : BitWord) :
    (∑ k : Fin 4095, cyclicShift^[k.val] c) = cyclicShift^[31] c := by
  funext j
  rw [Finset.sum_apply, cyclicShift_iterate_apply]
  have hterm : ∀ k : Fin 4095,
      (cyclicShift^[k.val] c) j = c ⟨(j.val + k.val) % 32, Nat.mod_lt _ (by decide)⟩ :=
    fun k ↦ cyclicShift_iterate_apply k.val c j
  simp_rw [hterm]
  have h4096 : (∑ k ∈ Finset.range 4096,
      c ⟨(j.val + k) % 32, Nat.mod_lt _ (by decide)⟩) = 0 := by
    have hmul : 4096 = 128 * 32 := by decide
    rw [hmul]
    have hblock : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n * 32), c ⟨(j.val + k) % 32, Nat.mod_lt _ (by decide)⟩) =
          (n : ZMod 2) * ∑ r ∈ Finset.range 32, c ⟨(j.val + r) % 32, Nat.mod_lt _ (by decide)⟩ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih]
        have hper : (∑ r ∈ Finset.range 32,
            c ⟨(j.val + (n * 32 + r)) % 32, Nat.mod_lt _ (by decide)⟩) =
            ∑ r ∈ Finset.range 32, c ⟨(j.val + r) % 32, Nat.mod_lt _ (by decide)⟩ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          ext
          dsimp only
          omega
        rw [hper]
        push_cast
        ring
    rw [hblock 128]
    have h128 : ((128 : ℕ) : ZMod 2) = 0 := by decide
    rw [h128, zero_mul]
  have hsplit : (∑ k ∈ Finset.range 4096, c ⟨(j.val + k) % 32, Nat.mod_lt _ (by decide)⟩) =
      (∑ k ∈ Finset.range 4095, c ⟨(j.val + k) % 32, Nat.mod_lt _ (by decide)⟩) +
        c ⟨(j.val + 4095) % 32, Nat.mod_lt _ (by decide)⟩ :=
    Finset.sum_range_succ _ 4095
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ c ⟨(j.val + k) % 32, Nat.mod_lt _ (by decide)⟩)]
  have hadd : (∑ k ∈ Finset.range 4095, c ⟨(j.val + k) % 32, Nat.mod_lt _ (by decide)⟩) +
      c ⟨(j.val + 4095) % 32, Nat.mod_lt _ (by decide)⟩ = 0 := by
    rw [← hsplit, h4096]
  have heq : (∑ k ∈ Finset.range 4095, c ⟨(j.val + k) % 32, Nat.mod_lt _ (by decide)⟩) =
      c ⟨(j.val + 4095) % 32, Nat.mod_lt _ (by decide)⟩ := by
    rw [← CharTwo.add_eq_zero]
    exact hadd
  rw [heq]
  exact congrArg c (Fin.ext (by dsimp only; omega))

/-- Constant-shift symmetry of Borg Buzhash: adding any constant 32-bit word `c` to every entry of
`x` shifts the rolling hash of *every* 4095-byte window by `s³¹(c)`. -/
theorem buzhashWindow_add_const {B : Type*} (x : B → BitWord) (c : BitWord) (w : Fin 4095 → B) :
    buzhashWindow (fun b ↦ x b + c) w = buzhashWindow x w + cyclicShift^[31] c := by
  unfold buzhashWindow
  simp_rw [cyclicShift_iterate_add, Finset.sum_add_distrib]
  rw [sum_cyclicShift_4095]

/-- Observational invariance under `s³¹`-zero-tail constant shifts: if `s³¹(c)` has 21 trailing
zeros, then XORing every byte entry of `x` with `c` produces the exact same Borg clashes on every
4095-byte window. -/
theorem buzhash_shift_invariant {B : Type*} (x : B → BitWord) {c : BitWord}
    (hc : IsBorgZeroTail (cyclicShift^[31] c)) (w : Fin 4095 → B) :
    IsBorgClash (fun b ↦ x b + c) w ↔ IsBorgClash x w := by
  unfold IsBorgClash IsBorgZeroTail
  rw [buzhashWindow_add_const]
  refine forall_congr' fun r ↦ ?_
  simp only [Pi.add_apply, hc r, add_zero]

/-- The linear embedding of the 11-dimensional space `Fin 11 → ZMod 2` into flattened Borg tables
`(Fin 256 × Fin 32) → ZMod 2`, sending top-11-bit vector `a` to the constant table with word
`c_j = a_{(j + 1) mod 32}` (whose `s³¹`-image is `(a₀, ..., a₁₀, 0, ..., 0)`). -/
def borgShiftEmbed : (Fin 11 → ZMod 2) →ₗ[ZMod 2] ((Fin 256 × Fin 32) → ZMod 2) where
  toFun a p :=
    if h : (p.2.val + 1) % 32 < 11 then a ⟨(p.2.val + 1) % 32, h⟩ else 0
  map_add' a₁ a₂ := by
    ext p
    dsimp only [Pi.add_apply]
    split_ifs with h <;> simp
  map_smul' c a := by
    ext p
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs with h <;> simp

/-- `borgShiftEmbed` is injective. -/
theorem borgShiftEmbed_injective : Function.Injective borgShiftEmbed := by
  intro a₁ a₂ h
  ext i
  have hp := congrFun h (0, ⟨(i.val + 31) % 32, Nat.mod_lt _ (by decide)⟩)
  have hidx : ((i.val + 31) % 32 + 1) % 32 = i.val := by omega
  change (if h' : ((i.val + 31) % 32 + 1) % 32 < 11 then a₁ ⟨_, h'⟩ else 0) =
    (if h' : ((i.val + 31) % 32 + 1) % 32 < 11 then a₂ ⟨_, h'⟩ else 0) at hp
  simp only [hidx, i.isLt, ↓reduceDIte] at hp
  exact hp

/-- The universal 11-dimensional subspace of chunk-invariant constant key shifts in
`(Fin 256 × Fin 32) → ZMod 2`. -/
def borgShiftSubspace : Submodule (ZMod 2) ((Fin 256 × Fin 32) → ZMod 2) :=
  LinearMap.range borgShiftEmbed

/-- The universal chunk-invariant shift subspace has exact `GF(2)`-dimension `11`. -/
theorem finrank_borgShiftSubspace :
    Module.finrank (ZMod 2) borgShiftSubspace = 11 := by
  unfold borgShiftSubspace
  rw [LinearMap.finrank_range_of_inj borgShiftEmbed_injective, Module.finrank_pi_fintype]
  simp

/-- Every vector in `borgShiftSubspace` is a constant table whose `s³¹`-image has 21 trailing
zeros. -/
theorem mem_borgShiftSubspace_iff (y : (Fin 256 × Fin 32) → ZMod 2) :
    y ∈ borgShiftSubspace ↔
      ∃ c : BitWord, IsBorgZeroTail (cyclicShift^[31] c) ∧ ∀ b j, y (b, j) = c j := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun j ↦ borgShiftEmbed a (0, j), ?_, ?_⟩
    · intro r
      rw [cyclicShift_iterate_apply]
      change (if h : ((11 + r.val + 31) % 32 + 1) % 32 < 11 then a ⟨_, h⟩ else 0) = 0
      have hge : ¬ (((11 + r.val + 31) % 32 + 1) % 32 < 11) := by omega
      simp only [hge, ↓reduceDIte]
    · intro b j
      rfl
  · rintro ⟨c, hc, hy⟩
    refine ⟨fun i ↦ (cyclicShift^[31] c) ⟨i.val, by omega⟩, ?_⟩
    ext ⟨b, j⟩
    rw [hy b j]
    change (if h : (j.val + 1) % 32 < 11 then
      (cyclicShift^[31] c) ⟨(j.val + 1) % 32, by omega⟩ else 0) = c j
    have hshift : (cyclicShift^[31] c) ⟨(j.val + 1) % 32, Nat.mod_lt _ (by decide)⟩ = c j := by
      rw [cyclicShift_iterate_apply]
      congr 1
      ext
      dsimp only
      omega
    by_cases hlt : (j.val + 1) % 32 < 11
    · simp only [hlt, ↓reduceDIte]
      have heq : (⟨(j.val + 1) % 32, by omega⟩ : Fin 32) =
          ⟨(j.val + 1) % 32, Nat.mod_lt _ (by decide)⟩ := rfl
      rw [heq, hshift]
    · simp only [hlt, ↓reduceDIte]
      let r : Fin 21 := ⟨(j.val + 1) % 32 - 11, by omega⟩
      have hr : (⟨11 + r.val, by omega⟩ : Fin 32) =
          ⟨(j.val + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
        ext
        dsimp only [r]
        omega
      have h0 := hc r
      rw [hr, hshift] at h0
      exact h0.symm

/-- Every vector in the 11-dimensional subspace `borgShiftSubspace` lies in
`ker (borgLinearSystem w)` for *every* collection of `m` Borg clashes `w`. -/
theorem borgShiftSubspace_le_ker {m : ℕ} (w : Fin m → Fin 4095 → Fin 256) :
    borgShiftSubspace ≤ LinearMap.ker (borgLinearSystem w) := by
  intro y hy
  obtain ⟨c, hc, hcy⟩ := (mem_borgShiftSubspace_iff y).mp hy
  have hy_eq : y = flattenBorgTable (fun _ ↦ c) := by
    ext ⟨b, j⟩
    exact hcy b j
  rw [hy_eq, mem_ker_borgLinearSystem_iff]
  intro i
  have hzero : IsBorgClash (fun _ : Fin 256 ↦ (0 : BitWord)) (w i) := by
    rw [isBorgClash_iff_bit_sum]
    intro r
    simp
  have hsh := (buzhash_shift_invariant (fun _ : Fin 256 ↦ (0 : BitWord)) hc (w i)).mpr hzero
  simpa using hsh

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Attack 3 Recovery Theorem (`\label{attack:borg-linear-algebra}`, `main.tex:273-288`):
if the `m`-clash linear system reaches generic minimal kernel dimension `12` (i.e. rank `8180`,
which is achievable with `390` clashes since `21 · 390 = 8190 ≥ 8180`, leaving the 11-dimensional
universal shift kernel plus the 1-dimensional line spanned by the true key `x ∉ K₀`), then *every*
solution `xRec` in `ker (borgLinearSystem w)` outside `borgShiftSubspace` produces the exact same
Borg clashes as `x` on every possible 4095-byte window. -/
theorem borg_attack3_recovery_of_finrank_eq {m : ℕ} (w : Fin m → Fin 4095 → Fin 256)
    (x xRec : Fin 256 → BitWord)
    (hx_clashes : ∀ c : Fin m, IsBorgClash x (w c))
    (hx_not_shift : flattenBorgTable x ∉ borgShiftSubspace)
    (hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (borgLinearSystem w)) = 12)
    (hrec_ker : flattenBorgTable xRec ∈ LinearMap.ker (borgLinearSystem w))
    (hrec_not_shift : flattenBorgTable xRec ∉ borgShiftSubspace) :
    ∀ u : Fin 4095 → Fin 256, IsBorgClash xRec u ↔ IsBorgClash x u := by
  have hx_ker : flattenBorgTable x ∈ LinearMap.ker (borgLinearSystem w) :=
    (mem_ker_borgLinearSystem_iff w x).mpr hx_clashes
  have hsub : borgShiftSubspace ⊔ Submodule.span (ZMod 2) {flattenBorgTable x} ≤
      LinearMap.ker (borgLinearSystem w) :=
    sup_le (borgShiftSubspace_le_ker w) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hx_ker)
  have hinf : borgShiftSubspace ⊓ Submodule.span (ZMod 2) {flattenBorgTable x} = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rcases hv with ⟨hv1, hv2⟩
    change v ∈ Submodule.span (ZMod 2) {flattenBorgTable x} at hv2
    rw [Submodule.mem_span_singleton] at hv2
    rcases hv2 with ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · simp only [one_smul] at hv1
      exact (hx_not_shift hv1).elim
  have hdim_sup :
      Module.finrank (ZMod 2)
        ↥(borgShiftSubspace ⊔ Submodule.span (ZMod 2) {flattenBorgTable x}) = 12 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq borgShiftSubspace
      (Submodule.span (ZMod 2) {flattenBorgTable x})
    rw [hinf, finrank_bot, add_zero, finrank_borgShiftSubspace] at hmod
    have hx_ne : flattenBorgTable x ≠ 0 := fun h0 ↦ hx_not_shift (h0 ▸ borgShiftSubspace.zero_mem)
    rw [finrank_span_singleton hx_ne] at hmod
    exact hmod
  have hker_eq : borgShiftSubspace ⊔ Submodule.span (ZMod 2) {flattenBorgTable x} =
      LinearMap.ker (borgLinearSystem w) :=
    Submodule.eq_of_le_of_finrank_eq hsub (by rw [hdim_sup, hker_dim])
  rw [← hker_eq, Submodule.mem_sup] at hrec_ker
  rcases hrec_ker with ⟨s, hs, t, ht, hst⟩
  rw [Submodule.mem_span_singleton] at ht
  rcases ht with ⟨c, rfl⟩
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · rw [zero_smul, add_zero] at hst
    exact (hrec_not_shift (hst ▸ hs)).elim
  · rw [one_smul] at hst
    obtain ⟨shift, hshift, hs_eq⟩ := (mem_borgShiftSubspace_iff s).mp hs
    have hxRec_eq : xRec = fun b ↦ x b + shift := by
      ext b j
      have hpt := congrFun hst (b, j)
      simp only [Pi.add_apply, flattenBorgTable_apply] at hpt
      rw [← hpt, hs_eq b j, add_comm]
      rfl
    intro u
    rw [hxRec_eq]
    exact buzhash_shift_invariant x hshift u

/-- Equation-count arithmetic for Attack 3 (`main.tex:281,287`): `390` clashes yield
`borgZeroBits * 390 = 8190` equations (strictly below `2¹³ = 8192`, yet at least the quotient
dimension minus one `8180` modulo the 11-dimensional shift kernel), while `391` clashes yield
`8211 > 2¹³`. -/
theorem borg_attack3_equation_counts :
    borgZeroBits * 389 < 2 ^ 13 - 11 - 1 ∧ 2 ^ 13 - 11 - 1 ≤ borgZeroBits * 390 ∧
      borgZeroBits * 390 < 2 ^ 13 ∧ 2 ^ 13 < borgZeroBits * 391 := by
  unfold borgZeroBits
  decide

/-! ### Algebraic Isomorphism to `GF(2)[X] / ⟨X³² - 1⟩` and Attack 4 -/

/-- Modulus polynomial `X³² - 1` over `GF(2)` (`main.tex:289`). -/
noncomputable def borgModulus : (ZMod 2)[X] :=
  X ^ 32 - 1

/-- `X³² - 1` is monic over `ZMod 2`. -/
theorem borgModulus_monic : borgModulus.Monic := by
  unfold borgModulus
  exact Polynomial.monic_X_pow_sub_C 1 (by decide)

/-- `natDegree (X³² - 1) = 32` over `ZMod 2`. -/
theorem borgModulus_natDegree : borgModulus.natDegree = 32 := by
  unfold borgModulus
  simpa using Polynomial.natDegree_X_pow_sub_C (n := 32) (a := (1 : ZMod 2))

/-- The quotient ring `R = GF(2)[X] / ⟨X³² - 1⟩` (`main.tex:289`), represented canonically via
Mathlib's `AdjoinRoot`. -/
abbrev BorgRing : Type := AdjoinRoot borgModulus

/-- The generator `X mod (X³² - 1)` in `BorgRing`. -/
noncomputable def borgX : BorgRing := AdjoinRoot.root borgModulus

/-- Fundamental relation `X³² = 1` in `BorgRing` (`main.tex:292`). -/
theorem borgX_pow_32 : borgX ^ 32 = 1 := by
  have h0 : AdjoinRoot.mk borgModulus borgModulus = 0 := AdjoinRoot.mk_self
  unfold borgModulus at h0
  rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h0
  exact sub_eq_zero.mp h0

/-- `BorgRing` has characteristic `2`. -/
theorem borgRing_charTwo (r : BorgRing) : r + r = 0 := by
  have h2 : ((2 : ℕ) : BorgRing) = 0 := by
    have h := congrArg (AdjoinRoot.of borgModulus) (show ((2 : ℕ) : ZMod 2) = 0 by decide)
    simpa only [map_natCast, map_zero] using h
  calc r + r = ((2 : ℕ) : BorgRing) * r := by simp [two_mul]
    _ = 0 := by rw [h2, zero_mul]

/-- In `BorgRing`, subtraction coincides with addition. -/
theorem borgRing_sub_eq_add (r s : BorgRing) : r - s = r + s := by
  have h : -s = s := neg_eq_iff_add_eq_zero.mpr (borgRing_charTwo s)
  rw [sub_eq_add_neg, h]

/-- Polynomial encoding `p₀(y₀, ..., y₃₁) = y₀ X³¹ + y₁ X³⁰ + ⋯ + y₃₁ ∈ GF(2)[X]`
(`main.tex:291`). -/
noncomputable def bitWordToPoly (v : BitWord) : (ZMod 2)[X] :=
  ∑ j : Fin 32, C (v j) * X ^ (31 - j.val)

/-- Coefficients of `bitWordToPoly v` for indices `k < 32` and `k ≥ 32`. -/
theorem bitWordToPoly_coeff (v : BitWord) (k : ℕ) :
    (bitWordToPoly v).coeff k = if h : k < 32 then v ⟨31 - k, by omega⟩ else 0 := by
  unfold bitWordToPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < 32
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨31 - k, by omega⟩ : Fin 32)]
    · have hsub : 31 - (31 - k) = k := by omega
      simp [hsub]
    · intro j _ hne
      have hne' : k ≠ 31 - j.val := by
        intro heq
        apply hne
        ext
        dsimp only
        omega
      simp [hne']
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : k ≠ 31 - j.val := by omega
    simp [hne]

/-- `degree (bitWordToPoly v) < degree borgModulus` (`= 32`). -/
theorem bitWordToPoly_degree_lt (v : BitWord) :
    (bitWordToPoly v).degree < borgModulus.degree := by
  rw [Polynomial.degree_eq_natDegree borgModulus_monic.ne_zero, borgModulus_natDegree]
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [bitWordToPoly_coeff]
  have hnot : ¬ k < 32 := by omega
  simp [hnot]

/-- Polynomial reconstruction from coefficients `0..31` for any polynomial of degree `< 32`. -/
private theorem bitWordToPoly_of_degree_lt {f : (ZMod 2)[X]} (hf : f.degree < borgModulus.degree) :
    bitWordToPoly (fun j : Fin 32 ↦ f.coeff (31 - j.val)) = f := by
  ext k
  rw [bitWordToPoly_coeff]
  by_cases hk : k < 32
  · simp only [hk, ↓reduceDIte]
    have hsub : 31 - (31 - k) = k := by omega
    rw [hsub]
  · simp only [hk, ↓reduceDIte]
    rw [Polynomial.degree_eq_natDegree borgModulus_monic.ne_zero, borgModulus_natDegree] at hf
    exact ((Polynomial.degree_lt_iff_coeff_zero f 32).mp hf k (by omega)).symm

/-- `GF(2)`-linear isomorphism `p : BitWord ≃ₗ[ZMod 2] BorgRing` sending
`(y₀, ..., y₃₁) ↦ y₀ X³¹ + y₁ X³⁰ + ⋯ + y₃₁ mod (X³² - 1)` (`main.tex:291-293`). -/
noncomputable def bitWordEquivBorgRing : BitWord ≃ₗ[ZMod 2] BorgRing where
  toFun v := AdjoinRoot.mk borgModulus (bitWordToPoly v)
  invFun r j := (AdjoinRoot.modByMonicHom borgModulus_monic r).coeff (31 - j.val)
  left_inv v := by
    ext j
    dsimp only
    rw [AdjoinRoot.modByMonicHom_mk,
      Polynomial.modByMonic_eq_self_iff borgModulus_monic |>.mpr (bitWordToPoly_degree_lt v),
      bitWordToPoly_coeff]
    have hlt : 31 - j.val < 32 := by omega
    simp only [hlt, ↓reduceDIte]
    congr 1
    ext
    dsimp only
    omega
  right_inv r := by
    dsimp only
    have hdeg : (AdjoinRoot.modByMonicHom borgModulus_monic r).degree < borgModulus.degree := by
      induction r using AdjoinRoot.induction_on with
      | ih f =>
        rw [AdjoinRoot.modByMonicHom_mk]
        exact Polynomial.degree_modByMonic_lt f borgModulus_monic
    rw [bitWordToPoly_of_degree_lt hdeg]
    exact AdjoinRoot.mk_leftInverse borgModulus_monic r
  map_add' u v := by
    have hadd : bitWordToPoly (u + v) = bitWordToPoly u + bitWordToPoly v := by
      ext k
      simp only [Polynomial.coeff_add, bitWordToPoly_coeff, Pi.add_apply]
      split_ifs <;> simp
    rw [hadd, map_add]
  map_smul' c v := by
    have hsmul : bitWordToPoly (c • v) = c • bitWordToPoly v := by
      ext k
      simp only [bitWordToPoly_coeff, Pi.smul_apply, smul_eq_mul,
        AddMonoidAlgebra.coeff_smul_apply]
      split_ifs <;> simp
    rw [hsmul, RingHom.id_apply, AdjoinRoot.smul_mk]

/-- Explicit expansion of `bitWordEquivBorgRing v` as `∑ j, (v j) • borgX ^ (31 - j)`. -/
theorem bitWordEquivBorgRing_apply (v : BitWord) :
    bitWordEquivBorgRing v = ∑ j : Fin 32, (v j) • borgX ^ (31 - j.val) := by
  change AdjoinRoot.mk borgModulus (bitWordToPoly v) = _
  unfold bitWordToPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  change AdjoinRoot.of borgModulus (v j) * borgX ^ (31 - j.val) = _
  rw [← AdjoinRoot.algebraMap_eq, Algebra.smul_def]

/-- Intertwining property (`main.tex:292`): cyclic bit shift `s` corresponds to multiplication by
`X` in `BorgRing`, i.e., `p(s(v)) = X · p(v)`. -/
theorem bitWordEquivBorgRing_cyclicShift (v : BitWord) :
    bitWordEquivBorgRing (cyclicShift v) = borgX * bitWordEquivBorgRing v := by
  rw [bitWordEquivBorgRing_apply, bitWordEquivBorgRing_apply, Finset.mul_sum]
  let e : Fin 32 ≃ Fin 32 :=
    { toFun := fun j ↦ ⟨(j.val + 1) % 32, Nat.mod_lt _ (by decide)⟩
      invFun := fun j ↦ ⟨(j.val + 31) % 32, Nat.mod_lt _ (by decide)⟩
      left_inv := fun j ↦ by ext; dsimp; omega
      right_inv := fun j ↦ by ext; dsimp; omega }
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  change (v (e j)) • borgX ^ (31 - j.val) = borgX * ((v (e j)) • borgX ^ (31 - (e j).val))
  rw [mul_smul_comm]
  congr 1
  by_cases hj : j.val = 31
  · have he : (e j).val = 0 := by simp [e, hj]
    rw [hj, he]
    simp only [Nat.sub_self, pow_zero, Nat.sub_zero]
    rw [← pow_succ', borgX_pow_32]
  · have he : (e j).val = j.val + 1 := by
      change (j.val + 1) % 32 = j.val + 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [he, ← pow_succ']
    congr 1
    omega

/-- Iterated cyclic shift corresponds to multiplication by `X^k` in `BorgRing`. -/
theorem bitWordEquivBorgRing_cyclicShift_iterate (k : ℕ) (v : BitWord) :
    bitWordEquivBorgRing (cyclicShift^[k] v) = borgX ^ k * bitWordEquivBorgRing v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', bitWordEquivBorgRing_cyclicShift, ih, pow_succ', mul_assoc]

/-- Image of `buzhashWindow x w` in `BorgRing` (`main.tex:299`):
`p(buzhashWindow x w) = ∑_{i=0}^{4094} X^i · p(x[w_i])`. -/
theorem bitWordEquivBorgRing_buzhashWindow {B : Type*} (x : B → BitWord) (w : Fin 4095 → B) :
    bitWordEquivBorgRing (buzhashWindow x w) =
      ∑ i : Fin 4095, borgX ^ i.val * bitWordEquivBorgRing (x (w i)) := by
  unfold buzhashWindow
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact bitWordEquivBorgRing_cyclicShift_iterate i.val (x (w i))

/-- Key summation identity in `BorgRing` (`main.tex:304`): `∑_{i=0}^{4095} X^i = 0` in
`GF(2)[X] / ⟨X³² - 1⟩`. -/
theorem sum_borgX_4096_eq_zero :
    (∑ i ∈ Finset.range 4096, borgX ^ i) = 0 := by
  have h4096 : 4096 = 128 * 32 := by decide
  rw [h4096]
  have hblock : ∀ n : ℕ,
      (∑ i ∈ Finset.range (n * 32), borgX ^ i) =
        (n : BorgRing) * ∑ r ∈ Finset.range 32, borgX ^ r := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hshift : (∑ r ∈ Finset.range 32, borgX ^ (n * 32 + r)) =
          ∑ r ∈ Finset.range 32, borgX ^ r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [pow_add, mul_comm n 32, pow_mul, borgX_pow_32, one_pow, one_mul]
      rw [hshift]
      push_cast
      ring
  rw [hblock 128]
  have h128 : ((128 : ℕ) : BorgRing) = 0 := by
    have h := congrArg (AdjoinRoot.of borgModulus) (show ((128 : ℕ) : ZMod 2) = 0 by decide)
    simpa only [map_natCast, map_zero] using h
  rw [h128, zero_mul]

private theorem sum_X_pow_ne_zero_poly (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, (X : (ZMod 2)[X]) ^ i) ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff (n - 1)) h
  rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_zero] at hcoeff
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_ite_eq (Finset.range n) (n - 1) (fun _ ↦ (1 : ZMod 2))] at hcoeff
  have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  simp only [hmem, ↓reduceIte] at hcoeff
  exact one_ne_zero hcoeff

/-- Formalization Note witness (`main.tex:304`): in the unquotiented polynomial ring `GF(2)[X]`,
the sum `∑_{i=0}^{4095} X^i` is *nonzero* (its coefficient of `X^4095` is `1`); the vanishing
identity holds specifically in the quotient ring `BorgRing = GF(2)[X] / ⟨X³² - 1⟩`
(`sum_borgX_4096_eq_zero`). -/
theorem sum_X_4096_ne_zero_poly :
    (∑ i ∈ Finset.range 4096, (X : (ZMod 2)[X]) ^ i) ≠ 0 :=
  sum_X_pow_ne_zero_poly 4096 (by omega)

/-- Exact 4095-term geometric sum in `BorgRing` (`main.tex:304`):
`∑_{i=0}^{4094} X^i = X⁴⁰⁹⁵ = X³¹`. -/
theorem sum_borgX_4095_eq :
    (∑ i : Fin 4095, borgX ^ i.val) = borgX ^ 31 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ borgX ^ i)]
  have hsplit := Finset.sum_range_succ (fun i ↦ borgX ^ i) 4095
  rw [sum_borgX_4096_eq_zero] at hsplit
  have heq : (∑ i ∈ Finset.range 4095, borgX ^ i) = borgX ^ 4095 := by
    have hadd : (∑ i ∈ Finset.range 4095, borgX ^ i) + borgX ^ 4095 = 0 := hsplit.symm
    calc (∑ i ∈ Finset.range 4095, borgX ^ i)
        = (∑ i ∈ Finset.range 4095, borgX ^ i) + (borgX ^ 4095 + borgX ^ 4095) := by
          rw [borgRing_charTwo, add_zero]
      _ = ((∑ i ∈ Finset.range 4095, borgX ^ i) + borgX ^ 4095) + borgX ^ 4095 := by ring
      _ = borgX ^ 4095 := by rw [hadd, zero_add]
  rw [heq]
  have hpow : borgX ^ 4095 = borgX ^ (32 * 127 + 31) := rfl
  rw [hpow, pow_add, pow_mul, borgX_pow_32, one_pow, one_mul]

/-- The 11-dimensional clash target subspace `V_{≥ 21} ⊂ BorgRing` spanned by
`X²¹, X²², ..., X³¹` (`main.tex:299,305`). -/
noncomputable def borgTargetSubspace : Submodule (ZMod 2) BorgRing where
  carrier := { r : BorgRing | IsBorgZeroTail (bitWordEquivBorgRing.symm r) }
  add_mem' {r s} hr hs j := by
    rw [map_add, Pi.add_apply, hr j, hs j, add_zero]
  zero_mem' j := by
    rw [map_zero]
    rfl
  smul_mem' c {r} hr j := by
    rw [map_smul, Pi.smul_apply, hr j, smul_zero]

/-- A window `w` clashes under table `x` iff its `BorgRing` image lies in `borgTargetSubspace`
(`main.tex:299`). -/
theorem isBorgClash_iff_mem_target {B : Type*} (x : B → BitWord) (w : Fin 4095 → B) :
    IsBorgClash x w ↔ bitWordEquivBorgRing (buzhashWindow x w) ∈ borgTargetSubspace := by
  change IsBorgZeroTail (buzhashWindow x w) ↔
    IsBorgZeroTail (bitWordEquivBorgRing.symm (bitWordEquivBorgRing (buzhashWindow x w)))
  rw [LinearEquiv.symm_apply_apply]

/-- Formalization Note witness (`main.tex:308,447`): the target subspace
`V_{≥ 21} = span {X²¹, ..., X³¹} ⊂ BorgRing` has `GF(2)`-dimension `11` (hence `2¹¹ = 2048`
elements, rather than `2¹⁰ = 1024`). -/
theorem finrank_borgTargetSubspace :
    Module.finrank (ZMod 2) borgTargetSubspace = 11 := by
  let e : (Fin 11 → ZMod 2) →ₗ[ZMod 2] borgTargetSubspace :=
    { toFun := fun a ↦
        ⟨bitWordEquivBorgRing (fun j : Fin 32 ↦ if h : j.val < 11 then a ⟨j.val, h⟩ else 0), by
          change IsBorgZeroTail _
          rw [LinearEquiv.symm_apply_apply]
          intro r
          have hnot : ¬ (11 + r.val < 11) := by omega
          simp [hnot]⟩
      map_add' := fun a₁ a₂ ↦ by
        apply Subtype.ext
        change bitWordEquivBorgRing _ = bitWordEquivBorgRing _ + bitWordEquivBorgRing _
        rw [← map_add]
        congr 1
        ext j
        dsimp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c a ↦ by
        apply Subtype.ext
        change bitWordEquivBorgRing _ = c • bitWordEquivBorgRing _
        rw [← map_smul]
        congr 1
        ext j
        dsimp only [Pi.smul_apply]
        split_ifs <;> simp }
  have hbij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · intro a₁ a₂ h
      have hv : (fun j : Fin 32 ↦ if h : j.val < 11 then a₁ ⟨j.val, h⟩ else 0) =
          (fun j : Fin 32 ↦ if h : j.val < 11 then a₂ ⟨j.val, h⟩ else 0) :=
        bitWordEquivBorgRing.injective (congrArg Subtype.val h)
      ext i
      have hi := congrFun hv ⟨i.val, by omega⟩
      simp only [i.isLt, ↓reduceDIte] at hi
      exact hi
    · intro ⟨r, hr⟩
      refine ⟨fun i ↦ bitWordEquivBorgRing.symm r ⟨i.val, by omega⟩, ?_⟩
      apply Subtype.ext
      change bitWordEquivBorgRing _ = r
      rw [← bitWordEquivBorgRing.apply_symm_apply r]
      congr 1
      ext j
      by_cases hj : j.val < 11
      · simp [hj]
      · simp only [hj, ↓reduceDIte]
        let t : Fin 21 := ⟨j.val - 11, by omega⟩
        have hjt : (⟨11 + t.val, by omega⟩ : Fin 32) = j := by
          ext; dsimp only [t]; omega
        have h0 : bitWordEquivBorgRing.symm r ⟨11 + t.val, by omega⟩ = 0 := hr t
        rw [hjt] at h0
        exact h0.symm
  rw [← (LinearEquiv.ofBijective e hbij).finrank_eq, Module.finrank_pi_fintype]
  simp

/-- Indicator polynomial `Q(w) = ∑_{w_i = b₁} X^i ∈ BorgRing` of the positions where a binary
4095-byte window takes value `b₁` (`main.tex:301-302`). -/
noncomputable def borgIndicatorPoly {B : Type*} [DecidableEq B] (b₁ : B)
    (w : Fin 4095 → B) : BorgRing :=
  ∑ i : Fin 4095, if w i = b₁ then borgX ^ i.val else 0

/-- Binary-Alphabet Borg Identity (`main.tex:305`): for any 4095-byte window `w` over `{b₀, b₁}`
(`b₀ ≠ b₁`), setting `P₀ = p(x[b₀])` and `P₁' = p(x[b₁]) - p(x[b₀])`, the `BorgRing` hash equals
`X³¹ · P₀ + Q(w) · P₁'`. -/
theorem borg_binary_clash_eq {B : Type*} [DecidableEq B] (x : B → BitWord) {b₀ b₁ : B}
    (hb : b₀ ≠ b₁) {w : Fin 4095 → B} (hbin : ∀ i : Fin 4095, w i = b₀ ∨ w i = b₁) :
    bitWordEquivBorgRing (buzhashWindow x w) =
      borgX ^ 31 * bitWordEquivBorgRing (x b₀) +
        borgIndicatorPoly b₁ w *
          (bitWordEquivBorgRing (x b₁) - bitWordEquivBorgRing (x b₀)) := by
  rw [bitWordEquivBorgRing_buzhashWindow, ← sum_borgX_4095_eq, borgIndicatorPoly,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hbin i with h0 | h1
  · rw [h0]
    simp only [hb, ↓reduceIte, zero_mul, add_zero]
  · rw [h1]
    simp only [↓reduceIte]
    ring

/-- Two-Clash Elimination Identity (`main.tex:306-307`): subtracting two binary clashes `w₁, w₂`
over `{b₀, b₁}` cancels `X³¹ · P₀` and leaves `(Q(w₁) - Q(w₂)) · P₁' ∈ V_{≥ 21}`. -/
theorem borg_two_clash_elim {B : Type*} [DecidableEq B] (x : B → BitWord) {b₀ b₁ : B}
    (hb : b₀ ≠ b₁) {w₁ w₂ : Fin 4095 → B}
    (hbin₁ : ∀ i, w₁ i = b₀ ∨ w₁ i = b₁) (hbin₂ : ∀ i, w₂ i = b₀ ∨ w₂ i = b₁)
    (hc₁ : IsBorgClash x w₁) (hc₂ : IsBorgClash x w₂) :
    (borgIndicatorPoly b₁ w₁ - borgIndicatorPoly b₁ w₂) *
        (bitWordEquivBorgRing (x b₁) - bitWordEquivBorgRing (x b₀)) ∈
      borgTargetSubspace := by
  have h1 : borgX ^ 31 * bitWordEquivBorgRing (x b₀) +
      borgIndicatorPoly b₁ w₁ *
        (bitWordEquivBorgRing (x b₁) - bitWordEquivBorgRing (x b₀)) ∈ borgTargetSubspace := by
    rw [← borg_binary_clash_eq x hb hbin₁]
    exact (isBorgClash_iff_mem_target x w₁).mp hc₁
  have h2 : borgX ^ 31 * bitWordEquivBorgRing (x b₀) +
      borgIndicatorPoly b₁ w₂ *
        (bitWordEquivBorgRing (x b₁) - bitWordEquivBorgRing (x b₀)) ∈ borgTargetSubspace := by
    rw [← borg_binary_clash_eq x hb hbin₂]
    exact (isBorgClash_iff_mem_target x w₂).mp hc₂
  have hdiff := borgTargetSubspace.sub_mem h1 h2
  convert hdiff using 1
  ring

/-- Ring homomorphism `eval₁ : BorgRing →+* ZMod 2` evaluating at `X = 1` (parity of Hamming
weight). -/
noncomputable def borgEval1 : BorgRing →+* ZMod 2 :=
  AdjoinRoot.lift (RingHom.id (ZMod 2)) (1 : ZMod 2) (by
    unfold borgModulus
    simp)

/-- `borgEval1 borgX = 1`. -/
@[simp]
theorem borgEval1_borgX : borgEval1 borgX = 1 := by
  unfold borgEval1 borgX
  exact AdjoinRoot.lift_root _

/-- `borgEval1 (AdjoinRoot.mk borgModulus f) = f.eval 1`. -/
theorem borgEval1_mk (f : (ZMod 2)[X]) :
    borgEval1 (AdjoinRoot.mk borgModulus f) = f.eval 1 := by
  unfold borgEval1
  simp [AdjoinRoot.lift_mk]

/-- `(X + 1)³² = 0` in `BorgRing` because `X³² - 1 = (X + 1)³²` over `GF(2)`. -/
theorem borgX_add_one_pow_32 : (borgX + 1) ^ 32 = 0 := by
  have hsq : ∀ a b : BorgRing, (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [borgRing_charTwo, add_zero]
  have h4 : (borgX + 1) ^ 4 = borgX ^ 4 + 1 := by
    calc (borgX + 1) ^ 4 = ((borgX + 1) ^ 2) ^ 2 := by ring
      _ = (borgX ^ 2 + 1 ^ 2) ^ 2 := by rw [hsq]
      _ = (borgX ^ 2) ^ 2 + (1 ^ 2) ^ 2 := by rw [hsq]
      _ = borgX ^ 4 + 1 := by ring
  have h8 : (borgX + 1) ^ 8 = borgX ^ 8 + 1 := by
    calc (borgX + 1) ^ 8 = ((borgX + 1) ^ 4) ^ 2 := by ring
      _ = (borgX ^ 4 + 1) ^ 2 := by rw [h4]
      _ = (borgX ^ 4) ^ 2 + 1 ^ 2 := by rw [hsq]
      _ = borgX ^ 8 + 1 := by ring
  have h16 : (borgX + 1) ^ 16 = borgX ^ 16 + 1 := by
    calc (borgX + 1) ^ 16 = ((borgX + 1) ^ 8) ^ 2 := by ring
      _ = (borgX ^ 8 + 1) ^ 2 := by rw [h8]
      _ = (borgX ^ 8) ^ 2 + 1 ^ 2 := by rw [hsq]
      _ = borgX ^ 16 + 1 := by ring
  calc (borgX + 1) ^ 32 = ((borgX + 1) ^ 16) ^ 2 := by ring
    _ = (borgX ^ 16 + 1) ^ 2 := by rw [h16]
    _ = (borgX ^ 16) ^ 2 + 1 ^ 2 := by rw [hsq]
    _ = borgX ^ 32 + 1 := by ring
    _ = 1 + 1 := by rw [borgX_pow_32]
    _ = 0 := borgRing_charTwo 1

/-- Explicit inverse formula `∑_{k=0}^{31} (q + 1)^k` in `BorgRing` (valid whenever
`borgEval1 q = 1`). -/
noncomputable def borgInv (q : BorgRing) : BorgRing :=
  ∑ k ∈ Finset.range 32, (q + 1) ^ k

/-- Whenever `borgEval1 q = 1`, `q + 1` is nilpotent of order dividing `32`, so `q * borgInv q = 1`
in `BorgRing`. -/
theorem mul_borgInv_eq_one {q : BorgRing} (hq : borgEval1 q = 1) :
    q * borgInv q = 1 := by
  have hnil : (q + 1) ^ 32 = 0 := by
    induction q using AdjoinRoot.induction_on with
    | ih f =>
      rw [borgEval1_mk] at hq
      have hroot : (f - C (1 : ZMod 2)).IsRoot 1 := by
        simp [Polynomial.IsRoot, hq]
      obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hsub : AdjoinRoot.mk borgModulus f + 1 =
          (borgX + 1) * AdjoinRoot.mk borgModulus g := by
        have hmk := congrArg (AdjoinRoot.mk borgModulus) hg
        rw [map_sub, map_mul, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_one,
          borgRing_sub_eq_add, borgRing_sub_eq_add] at hmk
        exact hmk
      rw [hsub, mul_pow, borgX_add_one_pow_32, zero_mul]
  have htele : (1 + (q + 1)) * borgInv q = 1 + (q + 1) ^ 32 := by
    unfold borgInv
    have hmul : (q + 1) * ∑ k ∈ Finset.range 32, (q + 1) ^ k =
        ∑ k ∈ Finset.range 32, (q + 1) ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    rw [add_mul, one_mul, hmul]
    have h1 := Finset.sum_range_succ' (fun k ↦ (q + 1) ^ k) 31
    have h2 := Finset.sum_range_succ (fun k ↦ (q + 1) ^ (k + 1)) 31
    rw [h1, h2]
    have hcancel : (∑ k ∈ Finset.range 31, (q + 1) ^ (k + 1)) +
        (∑ k ∈ Finset.range 31, (q + 1) ^ (k + 1)) = 0 := borgRing_charTwo _
    calc (∑ k ∈ Finset.range 31, (q + 1) ^ (k + 1)) + (q + 1) ^ 0 +
          ((∑ k ∈ Finset.range 31, (q + 1) ^ (k + 1)) + (q + 1) ^ (31 + 1))
        = ((∑ k ∈ Finset.range 31, (q + 1) ^ (k + 1)) +
            (∑ k ∈ Finset.range 31, (q + 1) ^ (k + 1))) + 1 + (q + 1) ^ 32 := by ring
      _ = 1 + (q + 1) ^ 32 := by rw [hcancel, zero_add]
  have hqeq : 1 + (q + 1) = q := by
    calc 1 + (q + 1) = (1 + 1) + q := by ring
      _ = q := by rw [borgRing_charTwo 1, zero_add]
  rw [hqeq, hnil, add_zero] at htele
  exact htele

/-- Exact unit characterization in `BorgRing = GF(2)[X] / ⟨X³² - 1⟩`: an element `q` is a unit
iff `borgEval1 q = 1` (i.e. odd Hamming weight). -/
theorem borg_isUnit_iff_eval1 (q : BorgRing) :
    IsUnit q ↔ borgEval1 q = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : IsUnit (borgEval1 u) := u.isUnit.map borgEval1
    have hne : borgEval1 u ≠ 0 := hu.ne_zero
    rcases zmod2_eq_zero_or_one (borgEval1 u) with h0 | h1
    · exact (hne h0).elim
    · exact h1
  · intro hq
    exact isUnit_iff_exists_inv.mpr ⟨borgInv q, mul_borgInv_eq_one hq⟩

/-- Attack 4 Polynomial Recovery Theorem (`\label{attack:borg-polynomials}`, `main.tex:312-329`):
1. Given two binary clashes `w₁, w₂` over `{0, 1}` with `borgEval1 (Q w₁ - Q w₂) = 1`, the true
   difference `P₁' = p(x[1]) - p(x[0])` is uniquely determined as `borgInv (Q w₁ - Q w₂) * α` for
   some `α ∈ V_{≥ 21}` (at most `2¹¹` candidates).
2. Given `P₁'` and a 3rd binary clash `w₃` over `{0, 1}`, *any* choice of `β ∈ V_{≥ 21}` yields a
   candidate `P0' = X · (β - Q w₃ · P₁')` whose shift `P0' - p(x[0])` satisfies `X³¹ · (P0' -
   p(x[0])) ∈ V_{≥ 21}` (so every `β ∈ V_{≥ 21}` passes the 4th clash consistency check).
3. Given `P0'` and, for each byte `b ≥ 2`, a binary clash `w_b` over `{0, b}` with
   `borgEval1 (Q w_b) = 1`, the difference `P_b' = p(x[b]) - p(x[0])` is uniquely determined as
   `borgInv (Q w_b) * (α_b - X³¹ · P0')` for some `α_b ∈ V_{≥ 21}`, and the resulting table
   `xRec` (`p(xRec[b]) = P0' + P_b'`) produces the exact same Borg clashes as `x` on every
   4095-byte window. -/
theorem borg_attack4_recovery (x : Fin 256 → BitWord)
    (w₁ w₂ w₃ : Fin 4095 → Fin 256)
    (hbin₁ : ∀ i, w₁ i = 0 ∨ w₁ i = 1)
    (hbin₂ : ∀ i, w₂ i = 0 ∨ w₂ i = 1)
    (hbin₃ : ∀ i, w₃ i = 0 ∨ w₃ i = 1)
    (hc₁ : IsBorgClash x w₁) (hc₂ : IsBorgClash x w₂) (hc₃ : IsBorgClash x w₃)
    (hunit₁₂ : borgEval1 (borgIndicatorPoly (1 : Fin 256) w₁ -
      borgIndicatorPoly (1 : Fin 256) w₂) = 1)
    (wb : Fin 256 → Fin 4095 → Fin 256)
    (hbinb : ∀ b : Fin 256, b ≠ 0 → ∀ i, wb b i = 0 ∨ wb b i = b)
    (hcb : ∀ b : Fin 256, b ≠ 0 → IsBorgClash x (wb b))
    (hunitb : ∀ b : Fin 256, b ≠ 0 → borgEval1 (borgIndicatorPoly b (wb b)) = 1)
    (β : BorgRing) (hβ : β ∈ borgTargetSubspace) :
    let P1' := bitWordEquivBorgRing (x 1) - bitWordEquivBorgRing (x 0)
    let P0' := borgX * (β - borgIndicatorPoly (1 : Fin 256) w₃ * P1')
    let xRec : Fin 256 → BitWord := fun b ↦
      bitWordEquivBorgRing.symm (P0' + (bitWordEquivBorgRing (x b) - bitWordEquivBorgRing (x 0)))
    (∃ α ∈ borgTargetSubspace,
      P1' = borgInv (borgIndicatorPoly (1 : Fin 256) w₁ -
        borgIndicatorPoly (1 : Fin 256) w₂) * α) ∧
    (∀ b : Fin 256, b ≠ 0 → ∃ α ∈ borgTargetSubspace,
      bitWordEquivBorgRing (x b) - bitWordEquivBorgRing (x 0) =
        borgInv (borgIndicatorPoly b (wb b)) * (α - borgX ^ 31 * P0')) ∧
    (∀ u : Fin 4095 → Fin 256, IsBorgClash xRec u ↔ IsBorgClash x u) := by
  intro P1' P0' xRec
  have h01 : (0 : Fin 256) ≠ 1 := Fin.ne_of_val_ne (by decide)
  have hQ₁₂_inv := mul_borgInv_eq_one hunit₁₂
  have h12 := borg_two_clash_elim x h01 hbin₁ hbin₂ hc₁ hc₂
  have hstep1 : ∃ α ∈ borgTargetSubspace,
      P1' = borgInv (borgIndicatorPoly (1 : Fin 256) w₁ -
        borgIndicatorPoly (1 : Fin 256) w₂) * α := by
    refine ⟨_, h12, ?_⟩
    dsimp only [P1']
    rw [← mul_assoc, mul_comm (borgInv _), hQ₁₂_inv, one_mul]
  have hX31 : borgX ^ 31 * borgX = 1 := by
    rw [← pow_succ, borgX_pow_32]
  have hshift_target : borgX ^ 31 * (P0' - bitWordEquivBorgRing (x 0)) ∈ borgTargetSubspace := by
    have h3 : borgX ^ 31 * bitWordEquivBorgRing (x 0) +
        borgIndicatorPoly (1 : Fin 256) w₃ * P1' ∈ borgTargetSubspace := by
      rw [← borg_binary_clash_eq x h01 hbin₃]
      exact (isBorgClash_iff_mem_target x w₃).mp hc₃
    have hsub : β - (borgX ^ 31 * bitWordEquivBorgRing (x 0) +
        borgIndicatorPoly (1 : Fin 256) w₃ * P1') ∈ borgTargetSubspace :=
      borgTargetSubspace.sub_mem hβ h3
    have heq : borgX ^ 31 * (P0' - bitWordEquivBorgRing (x 0)) =
        β - (borgX ^ 31 * bitWordEquivBorgRing (x 0) +
          borgIndicatorPoly (1 : Fin 256) w₃ * P1') := by
      have hP0 : borgX ^ 31 * P0' = β - borgIndicatorPoly (1 : Fin 256) w₃ * P1' := by
        dsimp only [P0']
        rw [← mul_assoc, hX31, one_mul]
      rw [mul_sub, hP0]
      ring
    rw [heq]
    exact hsub
  have hstep2 : ∀ b : Fin 256, b ≠ 0 → ∃ α ∈ borgTargetSubspace,
      bitWordEquivBorgRing (x b) - bitWordEquivBorgRing (x 0) =
        borgInv (borgIndicatorPoly b (wb b)) * (α - borgX ^ 31 * P0') := by
    intro b hb
    have hcb_mem : borgX ^ 31 * bitWordEquivBorgRing (x 0) +
        borgIndicatorPoly b (wb b) *
          (bitWordEquivBorgRing (x b) - bitWordEquivBorgRing (x 0)) ∈ borgTargetSubspace := by
      rw [← borg_binary_clash_eq x hb.symm (hbinb b hb)]
      exact (isBorgClash_iff_mem_target x (wb b)).mp (hcb b hb)
    have hα_mem := borgTargetSubspace.add_mem hcb_mem hshift_target
    refine ⟨_, hα_mem, ?_⟩
    have hdiff : ((borgX ^ 31 * bitWordEquivBorgRing (x 0) +
        borgIndicatorPoly b (wb b) *
          (bitWordEquivBorgRing (x b) - bitWordEquivBorgRing (x 0))) +
        borgX ^ 31 * (P0' - bitWordEquivBorgRing (x 0))) - borgX ^ 31 * P0' =
        borgIndicatorPoly b (wb b) *
          (bitWordEquivBorgRing (x b) - bitWordEquivBorgRing (x 0)) := by
      ring
    rw [hdiff, ← mul_assoc, mul_comm (borgInv _), mul_borgInv_eq_one (hunitb b hb), one_mul]
  refine ⟨hstep1, hstep2, ?_⟩
  intro u
  let shift : BitWord := bitWordEquivBorgRing.symm (P0' - bitWordEquivBorgRing (x 0))
  have hshift_zero : IsBorgZeroTail (cyclicShift^[31] shift) := by
    have himg : bitWordEquivBorgRing (cyclicShift^[31] shift) =
        borgX ^ 31 * (P0' - bitWordEquivBorgRing (x 0)) := by
      rw [bitWordEquivBorgRing_cyclicShift_iterate, LinearEquiv.apply_symm_apply]
    change IsBorgZeroTail _
    rw [← LinearEquiv.symm_apply_apply bitWordEquivBorgRing (cyclicShift^[31] shift), himg]
    exact hshift_target
  have hxRec_eq : xRec = fun b ↦ x b + shift := by
    ext b j
    dsimp only [xRec, shift]
    have hsum : P0' + (bitWordEquivBorgRing (x b) - bitWordEquivBorgRing (x 0)) =
        bitWordEquivBorgRing (x b) + (P0' - bitWordEquivBorgRing (x 0)) := by ring
    rw [hsum, map_add, LinearEquiv.symm_apply_apply]
  rw [hxRec_eq]
  exact buzhash_shift_invariant x hshift_zero u

/-- Concrete non-vacuity witness for the Borg algebraic isomorphism, unit inversion, and binary
clash identities on a nontrivial 256-entry Buzhash table. -/
theorem borg_algebra_nonvacuity :
    ∃ (x : Fin 256 → BitWord) (w₁ w₂ : Fin 4095 → Fin 256),
      x 0 ≠ x 1 ∧
      (∀ i, w₁ i = 0 ∨ w₁ i = 1) ∧
      (∀ i, w₂ i = 0 ∨ w₂ i = 1) ∧
      IsBorgClash x w₁ ∧ IsBorgClash x w₂ ∧
      IsUnit (borgIndicatorPoly (1 : Fin 256) w₁ - borgIndicatorPoly (1 : Fin 256) w₂) := by
  let x : Fin 256 → BitWord := fun b j ↦ if b = 1 ∧ j = 0 then 1 else 0
  let w₁ : Fin 4095 → Fin 256 := fun _ ↦ 0
  let w₂ : Fin 4095 → Fin 256 := fun i ↦ if i = 0 then 1 else 0
  have hne : x 0 ≠ x 1 := by
    intro h
    have h0 := congrFun h 0
    simp [x] at h0
  have hc₁ : IsBorgClash x w₁ := by
    rw [isBorgClash_iff_bit_sum]
    intro r
    simp [x, w₁]
  have hc₂ : IsBorgClash x w₂ := by
    rw [isBorgClash_iff_bit_sum]
    intro r
    rw [Finset.sum_eq_single (0 : Fin 4095)]
    · simp only [w₂, x, ↓reduceIte, Fin.val_zero, add_zero, true_and]
      have hne0 : (⟨(11 + r.val) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) ≠ 0 := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      simp only [hne0, ↓reduceIte]
    · intro k _ hk
      simp [w₂, x, hk]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hunit : IsUnit (borgIndicatorPoly (1 : Fin 256) w₁ -
      borgIndicatorPoly (1 : Fin 256) w₂) := by
    rw [borg_isUnit_iff_eval1, map_sub]
    have hQ1 : borgIndicatorPoly (1 : Fin 256) w₁ = 0 := by
      unfold borgIndicatorPoly
      simp [w₁]
    have hQ2 : borgIndicatorPoly (1 : Fin 256) w₂ = 1 := by
      unfold borgIndicatorPoly
      rw [Finset.sum_eq_single (0 : Fin 4095)]
      · simp [w₂]
      · intro k _ hk
        simp [w₂, hk]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hQ1, hQ2, map_zero, map_one]
    decide
  refine ⟨x, w₁, w₂, hne, fun _ ↦ Or.inl rfl, fun i ↦ ?_, hc₁, hc₂, hunit⟩
  by_cases hi : i = 0
  · exact Or.inr (by simp [w₂, hi])
  · exact Or.inl (by simp [w₂, hi])

end Papers.arxiv_2504_02095
