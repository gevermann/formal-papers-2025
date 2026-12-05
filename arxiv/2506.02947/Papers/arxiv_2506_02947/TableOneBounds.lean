module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarek Emmrich and Stefan Kunis, "Real and
   finite field versions of Chebotarev's theorem", arXiv:2506.02947 (version dated 2025-09-30),
   https://arxiv.org/abs/2506.02947. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02947.FiniteFieldChebotarev

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum.Prime

/-!
# Table 1 Bounds, Exact Witnesses, and Least-Prime Verification (`arXiv:2506.02947`)

This module formalizes the modular determinant engine, `zhangGamma` computations,
`maxSchurModDiff` bounds and witnesses, and Table 1 least-prime characterizations
(`\label{tab:my_label}`, `main.tex` lines `754–773`) for
`p ∈ {2, 3, 5, 7, 11, 13}`, proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without `native_decide`:

- **Exact `zhangGamma p` values (`p = 2, 3, 5, 7, 11, 13`)**: `1, 2, 8, 75, 105840, 11708928`
  with explicit maximal witnesses at `p = 7, 11, 13`, and exact `IsLeast` characterizations for
  all six Table 1 Zhang primes (`3, 5, 13, 89, 105871, 11709007`).
- **Exact `maxSchurModDiff p` values (`p = 2, 3, 5, 7`)**: `1, 2, 4, 8` and `IsLeast` least
  primes (`3, 5, 7, 17`), plus `fourierMatrix_seven_char_seventeen_all_minors_ne_zero`.
- **Table 1 Corollary `\label{FourierfiniteGreater}` witnesses & bounds (`p = 11, 13`)**:
  explicit witness lower bounds `186 ≤ maxSchurModDiff 11` (`A = {0,2,4,6,8}`, `B = {0,1,2,9,10}`,
  `m = 110`, `s_A(1) = 1024`), `isLeast_chebotarev_prime_eleven_above_witness` (`193`), and
  `1672 ≤ maxSchurModDiff 13` (`A = {0,2,4,6,8,10}`, `B = {4,5,6,7,8,9}`, `m = 2392`,
  `s_A(1) = 32768`, proving `¬ maxSchurModDiff 13 < 1619` and refuting Table 1's `q = 1619`
  entry for Corollary `\label{FourierfiniteGreater}`) alongside
  `isLeast_chebotarev_prime_thirteen_above_1672` (`1697`). Note that exhaustive finite-search
  upper bounds for `maxSchurModDiff 11` and `maxSchurModDiff 13` (`24,170` and `1.1e7` `≤ 11 × 11`
  minor evaluations) are omitted as too large for standard kernel reduction.
-/

public section

namespace Papers.arxiv_2506_02947

open Polynomial
open scoped Matrix

/-! ### 1. Kernel-friendly modular determinant, Vandermonde, and Zhang search helpers -/

section ModularDetEngine

/-- Strictly increasing identity property for order embeddings `Fin p ↪o Fin p`. -/
lemma orderEmb_fin_self_eq {p : ℕ} (a : Fin p ↪o Fin p) (i : Fin p) : a i = i := by
  have hbij : Function.Bijective a :=
    (Fintype.bijective_iff_injective_and_card a).mpr ⟨a.injective, rfl⟩
  let e : Fin p ≃o Fin p := RelIso.ofSurjective a hbij.2
  exact congrFun (congrArg DFunLike.coe (Subsingleton.elim e (OrderIso.refl _))) i

/-- Recursive sum over `Fin n → ℕ` for kernel-reducible computations. -/
@[expose] def finSum : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i ↦ f i.succ)

private lemma finSum_eq_sum : ∀ {n : ℕ} (f : Fin n → ℕ), finSum f = ∑ i : Fin n, f i
  | 0, _ => by simp [finSum]
  | _ + 1, f => by rw [finSum, Fin.sum_univ_succ, finSum_eq_sum]

/-- Recursive product over `Fin n → ℕ` for kernel-reducible computations. -/
@[expose] def finProd : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun i ↦ f i.succ)

private lemma finProd_eq_prod : ∀ {n : ℕ} (f : Fin n → ℕ), finProd f = ∏ i : Fin n, f i
  | 0, _ => by simp [finProd]
  | _ + 1, f => by rw [finProd, Fin.prod_univ_succ, finProd_eq_prod]

/-- Strictly upper-triangular product `∏_{i < j} g i j` over `Fin k → Fin k → ℕ`. -/
@[expose] def upperProd : ∀ {k : ℕ}, (Fin k → Fin k → ℕ) → ℕ
  | 0, _ => 1
  | _ + 1, g => finProd (fun j ↦ g 0 j.succ) * upperProd (fun i j ↦ g i.succ j.succ)

private lemma upperProd_eq_prod_Ioi :
    ∀ {k : ℕ} (g : Fin k → Fin k → ℕ),
      upperProd g = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, g i j
  | 0, _ => by simp [upperProd]
  | k + 1, g => by
    rw [upperProd, finProd_eq_prod, upperProd_eq_prod_Ioi, Fin.prod_univ_succ]
    congr 1
    · have hI0 : Finset.Ioi (0 : Fin (k + 1)) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        ext x; cases x using Fin.cases <;> simp
      rw [hI0, Finset.prod_map]; rfl
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hIi : Finset.Ioi i.succ = (Finset.Ioi i).map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        ext x; cases x using Fin.cases <;> simp
      rw [hIi, Finset.prod_map]; rfl

private def upperProdMod (Q : ℕ) : ∀ {k : ℕ}, (Fin k → Fin k → ℕ) → ℕ
  | 0, _ => 1 % Q
  | _ + 1, g =>
    ((finProd fun j ↦ g 0 j.succ % Q) % Q * upperProdMod Q (fun i j ↦ g i.succ j.succ)) % Q

private lemma upperProdMod_cast_eq {Q : ℕ} :
    ∀ {k : ℕ} (g : Fin k → Fin k → ℕ),
      (upperProdMod Q g : ZMod Q) = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (g i j : ZMod Q)
  | 0, _ => by simp [upperProdMod]
  | k + 1, g => by
    rw [upperProdMod, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, finProd_eq_prod,
      upperProdMod_cast_eq, Fin.prod_univ_succ, Nat.cast_prod]
    congr 1
    · have hI0 : Finset.Ioi (0 : Fin (k + 1)) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        ext x; cases x using Fin.cases <;> simp
      rw [hI0, Finset.prod_map]
      exact Finset.prod_congr rfl fun j _ ↦ ZMod.natCast_mod _ _
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hIi : Finset.Ioi i.succ = (Finset.Ioi i).map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        ext x; cases x using Fin.cases <;> simp
      rw [hIi, Finset.prod_map]; rfl

/-- First index `i : Fin n` satisfying `f i = true`, if any. -/
@[expose] def findPivot : ∀ {n : ℕ}, (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | _ + 1, f => if f 0 then some 0 else (findPivot (fun i ↦ f i.succ)).map Fin.succ

private lemma findPivot_eq_none :
    ∀ {n : ℕ} {f : Fin n → Bool}, findPivot f = none → ∀ i : Fin n, f i = false
  | 0, _, _, i => i.elim0
  | _ + 1, f, h, i => by
    rw [findPivot] at h
    cases hf0 : f 0 with
    | true => simp [hf0] at h
    | false =>
      rw [hf0] at h
      change Option.map Fin.succ (findPivot fun i ↦ f i.succ) = none at h
      rw [Option.map_eq_none_iff] at h
      cases i using Fin.cases with
      | zero => exact hf0
      | succ j => exact findPivot_eq_none h j

private lemma findPivot_eq_some :
    ∀ {n : ℕ} {f : Fin n → Bool} {p : Fin n}, findPivot f = some p → f p = true
  | 0, _, p, _ => p.elim0
  | _ + 1, f, p, h => by
    rw [findPivot] at h
    cases hf0 : f 0 with
    | true =>
      rw [hf0] at h; change some 0 = some p at h
      injection h with hp; exact hp ▸ hf0
    | false =>
      rw [hf0] at h
      change Option.map Fin.succ (findPivot fun i ↦ f i.succ) = some p at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨q, hq, rfl⟩ := h; exact @findPivot_eq_some _ (fun i ↦ f i.succ) q hq

/-- Transposition on `Fin n` swapping `a` and `b`. -/
@[expose] def swapFin {n : ℕ} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

private lemma swapFin_eq_swap {n : ℕ} (a b : Fin n) : swapFin a b = Equiv.swap a b := by
  ext i; simp [swapFin, Equiv.swap_apply_def]

/-- Fermat modular inverse `x ^ (Q - 2) % Q` for prime `Q`. -/
@[expose] def natInvMod (Q x : ℕ) : ℕ := (x ^ (Q - 2)) % Q

private lemma natInvMod_cast_eq_inv {Q : ℕ} [Fact Q.Prime] (x : ℕ)
    (hx : ((x : ℕ) : ZMod Q) ≠ 0) : (natInvMod Q x : ZMod Q) = ((x : ZMod Q))⁻¹ := by
  have hQ : Q.Prime := Fact.out
  rw [natInvMod, ZMod.natCast_mod, Nat.cast_pow]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, show Q - 2 + 1 = Q - 1 by have := hQ.two_le; omega]
  exact ZMod.pow_card_sub_one_eq_one hx

/-- Kernel-reducible determinant of a natural matrix modulo `Q` via Gaussian elimination. -/
@[expose] def natDetMod (Q : ℕ) : ∀ {k : ℕ}, (Fin k → Fin k → ℕ) → ℕ
  | 0, _ => 1 % Q
  | k + 1, M =>
    match findPivot (fun i : Fin (k + 1) ↦ M i 0 % Q != 0) with
    | none => 0
    | some p =>
      let M' : Fin (k + 1) → Fin (k + 1) → ℕ := fun i j ↦ M (swapFin 0 p i) j
      let piv : ℕ := M' 0 0 % Q
      let inv0 : ℕ := natInvMod Q piv
      let sub : Fin k → Fin k → ℕ := fun i j ↦
        (M' i.succ j.succ % Q + Q -
          (((M' i.succ 0 % Q) * inv0 % Q) * (M' 0 j.succ % Q)) % Q) % Q
      let prod : ℕ := piv * natDetMod Q sub % Q
      if p = 0 then prod else (Q - prod) % Q

lemma natDetMod_lt {Q : ℕ} (hQ : 0 < Q) :
    ∀ {k : ℕ} (M : Fin k → Fin k → ℕ), natDetMod Q M < Q
  | 0, _ => Nat.mod_lt 1 hQ
  | _ + 1, M => by
    rw [natDetMod]
    cases findPivot (fun i ↦ M i 0 % Q != 0) with
    | none => exact hQ
    | some _ => dsimp only; split_ifs <;> exact Nat.mod_lt _ hQ

private lemma zmod_cast_add_sub_mod {Q : ℕ} (hQ : 0 < Q) (a b : ℕ) :
    (((a % Q + Q - b % Q) % Q : ℕ) : ZMod Q) = (a : ZMod Q) - (b : ZMod Q) := by
  have hle : b % Q ≤ a % Q + Q := le_trans (Nat.le_of_lt (Nat.mod_lt b hQ)) (Nat.le_add_left _ _)
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

private def finOneSumEquiv (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with ⟨i, hi⟩ | _
    · obtain rfl : i = 0 := by omega
      rfl
    · simp
  right_inv i := by cases i using Fin.cases <;> rfl

private lemma det_fromBlocks_invertible {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin 1) (Fin 1) R) (B : Matrix (Fin 1) (Fin k) R)
    (C : Matrix (Fin k) (Fin 1) R) (D : Matrix (Fin k) (Fin k) R) [Invertible A] :
    (Matrix.fromBlocks A B C D).det = A 0 0 * (D - C * ⅟A * B).det := by
  rw [Matrix.det_fromBlocks₁₁, Matrix.det_fin_one]

/-- Soundness of `natDetMod` against Mathlib's `Matrix.det` over `ZMod Q` for prime `Q`. -/
lemma natDetMod_cast_eq_det {Q : ℕ} [Fact Q.Prime] :
    ∀ {k : ℕ} (M : Fin k → Fin k → ℕ),
      (natDetMod Q M : ZMod Q) = (Matrix.of fun i j ↦ (M i j : ZMod Q)).det
  | 0, _ => by simp [natDetMod]
  | k + 1, M => by
    have hQ : Q.Prime := Fact.out
    let MZ : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod Q) := Matrix.of fun i j ↦ (M i j : ZMod Q)
    rw [natDetMod]
    cases hfind : findPivot (fun i : Fin (k + 1) ↦ M i 0 % Q != 0) with
    | none =>
      rw [Nat.cast_zero]; symm
      refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ ?_
      have h0 : (M i 0 % Q != 0) = false := findPivot_eq_none hfind i
      exact (ZMod.natCast_eq_zero_iff (M i 0) Q).mpr
        (Nat.dvd_of_mod_eq_zero (bne_eq_false_iff_eq.mp h0))
    | some p =>
      dsimp only
      have hp_mod : M p 0 % Q ≠ 0 := bne_iff_ne.mp (findPivot_eq_some hfind)
      have hp_nz : (M p 0 : ZMod Q) ≠ 0 := fun h0 ↦
        hp_mod (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ Q).mp h0))
      let M' : Fin (k + 1) → Fin (k + 1) → ℕ := fun i j ↦ M (swapFin 0 p i) j
      let MZ' : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod Q) := MZ.submatrix (Equiv.swap 0 p) id
      have hpiv_eq : (M' 0 0 : ZMod Q) = MZ' 0 0 := by simp [M', MZ', swapFin_eq_swap, MZ]
      have hpiv_nz : MZ' 0 0 ≠ 0 := by simpa [MZ', MZ] using hp_nz
      have hinv : (natInvMod Q (M' 0 0 % Q) : ZMod Q) = (MZ' 0 0)⁻¹ := by
        rw [natInvMod_cast_eq_inv _ (by simpa [ZMod.natCast_mod, hpiv_eq] using hpiv_nz),
          ZMod.natCast_mod, hpiv_eq]
      let A : Matrix (Fin 1) (Fin 1) (ZMod Q) := Matrix.of fun _ _ ↦ MZ' 0 0
      let B : Matrix (Fin 1) (Fin k) (ZMod Q) := Matrix.of fun _ j ↦ MZ' 0 j.succ
      let C : Matrix (Fin k) (Fin 1) (ZMod Q) := Matrix.of fun i _ ↦ MZ' i.succ 0
      let D : Matrix (Fin k) (Fin k) (ZMod Q) := Matrix.of fun i j ↦ MZ' i.succ j.succ
      let invA : Invertible A :=
        ⟨Matrix.of fun _ _ ↦ (MZ' 0 0)⁻¹,
          by ext i j; fin_cases i; fin_cases j
             simp [A, Matrix.mul_apply, inv_mul_cancel₀ hpiv_nz],
          by ext i j; fin_cases i; fin_cases j
             simp [A, Matrix.mul_apply, mul_inv_cancel₀ hpiv_nz]⟩
      have hblk : MZ'.submatrix (finOneSumEquiv k) (finOneSumEquiv k) =
          Matrix.fromBlocks A B C D := by
        ext x y; rcases x with i | _ <;> rcases y with j | _
        · fin_cases i; fin_cases j; rfl
        · fin_cases i; rfl
        · fin_cases j; rfl
        · rfl
      have hMZ'_det : MZ'.det = MZ' 0 0 *
          (Matrix.of fun i j : Fin k ↦ MZ' i.succ j.succ -
            MZ' i.succ 0 * (MZ' 0 0)⁻¹ * MZ' 0 j.succ).det := by
        rw [← Matrix.det_submatrix_equiv_self (finOneSumEquiv k) MZ', hblk,
          @det_fromBlocks_invertible (ZMod Q) _ k A B C D invA]
        change MZ' 0 0 * (D - C * Matrix.of (fun _ _ : Fin 1 ↦ (MZ' 0 0)⁻¹) * B).det = _
        congr 2; ext i j
        simp [D, B, C, Matrix.mul_apply]
      let sub : Fin k → Fin k → ℕ := fun i j ↦
        (M' i.succ j.succ % Q + Q -
          (((M' i.succ 0 % Q) * natInvMod Q (M' 0 0 % Q) % Q) * (M' 0 j.succ % Q)) % Q) % Q
      have hsub_det : (natDetMod Q sub : ZMod Q) =
          (Matrix.of fun i j : Fin k ↦ MZ' i.succ j.succ -
            MZ' i.succ 0 * (MZ' 0 0)⁻¹ * MZ' 0 j.succ).det := by
        rw [natDetMod_cast_eq_det sub]; congr 1; ext i j
        simp only [Matrix.of_apply, sub]
        rw [zmod_cast_add_sub_mod hQ.pos, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
          ZMod.natCast_mod, ZMod.natCast_mod, hinv]
        simp [M', MZ', swapFin_eq_swap, MZ, mul_assoc]
      have hperm : MZ'.det = ((Equiv.Perm.sign (Equiv.swap 0 p) : ℤ) : ZMod Q) * MZ.det :=
        Matrix.det_permute (Equiv.swap 0 p) MZ
      have hprod_cast : ((M' 0 0 % Q * natDetMod Q sub % Q : ℕ) : ZMod Q) = MZ'.det := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, hpiv_eq, hsub_det, hMZ'_det]
      change ((if p = 0 then M' 0 0 % Q * natDetMod Q sub % Q
        else (Q - M' 0 0 % Q * natDetMod Q sub % Q) % Q : ℕ) : ZMod Q) = MZ.det
      split_ifs with hp0
      · rw [hprod_cast, hperm, hp0, Equiv.swap_self]; simp
      · have hle : M' 0 0 % Q * natDetMod Q sub % Q ≤ Q := Nat.le_of_lt (Nat.mod_lt _ hQ.pos)
        rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, hprod_cast, hperm,
          Equiv.Perm.sign_swap (Ne.symm hp0)]; simp

/-- Kernel-reducible Vandermonde determinant `∏_{i < j} (x j - x i)` modulo `Q`. -/
@[expose] def natVandermondeMod (Q : ℕ) {k : ℕ} (x : Fin k → ℕ) : ℕ :=
  upperProd fun i j : Fin k ↦ (x j % Q + Q - x i % Q) % Q

private lemma natVandermondeMod_cast_eq {Q k : ℕ} (hQ : 0 < Q) (x : Fin k → ℕ) :
    (natVandermondeMod Q x : ZMod Q) =
      (Matrix.vandermonde fun j : Fin k ↦ (x j : ZMod Q)).det := by
  rw [natVandermondeMod, upperProd_eq_prod_Ioi, Matrix.det_vandermonde, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_prod]
  exact Finset.prod_congr rfl fun j _ ↦ zmod_cast_add_sub_mod hQ (x j) (x i)

/-- Kernel-reducible `s_A(1, …, 1)` numerator-denominator quotient for ordered `a : Fin k → ℕ`. -/
@[expose] def natSchurEvalOne {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  (upperProd fun i j : Fin k ↦ a j - a i) / upperProd fun i j : Fin k ↦ (j : ℕ) - i

/-- Kernel-reducible `(det (F_p)_{a, l * b} / det V(w^{l * b})) mod Q` summand. -/
@[expose] def natSchurTermMod (p Q w : ℕ) {k : ℕ} (a b : Fin k → ℕ) (l : ℕ) : ℕ :=
  let detF := natDetMod Q (fun i j ↦ (w ^ (a i * ((l * b j) % p))) % Q)
  let detV := natVandermondeMod Q (fun j ↦ (w ^ ((l * b j) % p)) % Q)
  detF * natInvMod Q detV % Q

/-- Kernel-reducible `ZMod Q` reconstruction of `schurZeroModCount p a b`. -/
@[expose] def natSchurZeroModCount (p Q w : ℕ) {k : ℕ} (a b : Fin k → ℕ) : ℕ :=
  let sumVal : ℕ := (finSum fun t : Fin (p - 1) ↦ natSchurTermMod p Q w a b (t.1 + 1)) % Q
  ((sumVal + (natSchurEvalOne a) % Q) % Q * natInvMod Q p) % Q

private def natAbsDiff (x y : ℕ) : ℕ := if x ≤ y then y - x else x - y

private lemma natAbsDiff_eq_int_natAbs (x y : ℕ) :
    natAbsDiff x y = Int.natAbs ((x : ℤ) - (y : ℤ)) := by
  rw [natAbsDiff]; split_ifs <;> omega

/-- For every `a : Fin k ↪o Fin p` and `b : Fin k → Fin p`, `m_{a, b} ≤ s_a(1, …, 1)`. -/
theorem schurZeroModCount_le_eval_one {p k : ℕ} (a : Fin k ↪o Fin p) (b : Fin k → Fin p) :
    schurZeroModCount p a b ≤ MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) := by
  rw [schurZeroModCount_def]
  have hev : MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) =
      ∑ μ ∈ (schurOfOrderEmb ℕ a).support, (schurOfOrderEmb ℕ a).coeff μ := by
    conv_lhs => rw [(schurOfOrderEmb ℕ a).as_sum]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; simp
  rw [hev]
  exact Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]

/-- `ℤ`-evaluation of `schurOfOrderEmb ℤ a` at `1` equals the cast of its `ℕ`-evaluation. -/
lemma eval_one_schurOfOrderEmb_int_eq_natCast {p k : ℕ} (a : Fin k ↪o Fin p) :
    MvPolynomial.eval (1 : Fin k → ℤ) (schurOfOrderEmb ℤ a) =
      (MvPolynomial.eval (1 : Fin k → ℕ) (schurOfOrderEmb ℕ a) : ℤ) := by
  rw [← map_schurOfOrderEmb (Nat.castRingHom ℤ) a]
  conv_lhs => rw [MvPolynomial.as_sum (schurOfOrderEmb ℕ a)]
  conv_rhs => rw [MvPolynomial.as_sum (schurOfOrderEmb ℕ a)]
  rw [map_sum, map_sum, map_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [MvPolynomial.map_monomial, MvPolynomial.eval_monomial]

/-- Equivalence between `natSchurEvalOne` and `MvPolynomial.eval 1 (schurOfOrderEmb ℕ a)`. -/
lemma natSchurEvalOne_eq {p k : ℕ} (a : Fin k ↪o Fin p) :
    natSchurEvalOne (fun i ↦ (a i : ℕ)) = MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) := by
  rw [natSchurEvalOne, upperProd_eq_prod_Ioi, upperProd_eq_prod_Ioi]
  have hden : 0 < ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℕ) - i) :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
      Nat.sub_pos_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hj))
  rw [← prod_sub_mul_eval_one_schurOfOrderEmb_nat a, Nat.mul_div_cancel_left _ hden]

/-- Soundness of `natSchurZeroModCount` against `schurZeroModCount` when `zhangGamma p < Q`. -/
lemma natSchurZeroModCount_eq {p Q w k : ℕ} (hp : p.Prime) [Fact Q.Prime]
    (hpQ : p ≠ Q) (hgam : zhangGamma p < Q) (hw : IsPrimitiveRoot (w : ZMod Q) p)
    (a : Fin k ↪o Fin p) {b : Fin k → Fin p} (hb : Function.Injective b) :
    natSchurZeroModCount p Q w (fun i ↦ (a i : ℕ)) (fun j ↦ (b j : ℕ)) =
      schurZeroModCount p a b := by
  have hQ : Q.Prime := Fact.out
  have hp_nz : ((p : ℕ) : ZMod Q) ≠ 0 := fun h0 ↦ hpQ
    (((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p Q).mp h0)).resolve_left hQ.ne_one).symm
  have : NeZero (p : ZMod Q) := ⟨hp_nz⟩
  let φ : AdjoinRoot (cyclotomic p ℤ) →+* ZMod Q :=
    AdjoinRoot.lift (Int.castRingHom (ZMod Q)) (w : ZMod Q) (by
      rw [eval₂_eq_eval_map, map_cyclotomic]; exact (isRoot_cyclotomic_iff (n := p)).mpr hw)
  have hsum := congrArg φ (sum_Ico_mk_substPowAlgHom_schurOfOrderEmb hp a b)
  rw [map_sum, map_intCast, eval_one_schurOfOrderEmb_int_eq_natCast a] at hsum
  push_cast at hsum
  have hterm : ∀ l ∈ Finset.Ico 1 p,
      φ (AdjoinRoot.mk (cyclotomic p ℤ)
          (substPowAlgHom ℤ (fun j ↦ (scaleFin p l b j : ℕ)) (schurOfOrderEmb ℤ a))) =
        ((natDetMod Q (fun i j ↦ (w ^ ((a i : ℕ) * ((l * (b j : ℕ)) % p))) % Q) *
          natInvMod Q (natVandermondeMod Q (fun j ↦ (w ^ ((l * (b j : ℕ)) % p)) % Q)) % Q : ℕ) :
            ZMod Q) := fun l hl ↦ by
    have hl_ndvd : ¬ p ∣ l := fun hd ↦ by
      have := Nat.le_of_dvd (Finset.mem_Ico.mp hl).1 hd
      have := (Finset.mem_Ico.mp hl).2; omega
    have hbl_inj : Function.Injective (scaleFin p l b) := scaleFin_injective hp hl_ndvd hb
    have hv_nz : (Matrix.vandermonde fun j : Fin k ↦ (w : ZMod Q) ^ (scaleFin p l b j : ℕ)).det ≠
        0 := by
      rw [Matrix.det_vandermonde]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hj).ne (hbl_inj
          (Fin.ext (hw.pow_inj (scaleFin p l b j).isLt (scaleFin p l b i).isLt heq))).symm
    have hφ_eval : φ (AdjoinRoot.mk (cyclotomic p ℤ)
          (substPowAlgHom ℤ (fun j ↦ (scaleFin p l b j : ℕ)) (schurOfOrderEmb ℤ a))) =
        (substPowAlgHom (ZMod Q) (fun j ↦ (scaleFin p l b j : ℕ))
          (schurOfOrderEmb (ZMod Q) a)).eval (w : ZMod Q) := by
      rw [AdjoinRoot.lift_mk, eval₂_eq_eval_map, map_substPowAlgHom, map_schurOfOrderEmb]
    have hdetF :
        (natDetMod Q (fun i j ↦ (w ^ ((a i : ℕ) * ((l * (b j : ℕ)) % p))) % Q) : ZMod Q) =
          ((fourierMatrix p (w : ZMod Q)).submatrix a (scaleFin p l b)).det := by
      rw [natDetMod_cast_eq_det]; congr 1; ext i j; simp [ZMod.natCast_mod, scaleFin_apply]
    have hdetV : (natVandermondeMod Q (fun j ↦ (w ^ ((l * (b j : ℕ)) % p)) % Q) : ZMod Q) =
        (Matrix.vandermonde fun j : Fin k ↦ (w : ZMod Q) ^ (scaleFin p l b j : ℕ)).det := by
      rw [natVandermondeMod_cast_eq hQ.pos]; congr 2; ext j
      simp [ZMod.natCast_mod, scaleFin_apply]
    rw [hφ_eval, ZMod.natCast_mod, Nat.cast_mul, natInvMod_cast_eq_inv _ (hdetV ▸ hv_nz),
      hdetF, hdetV, det_submatrix_fourierMatrix_eq_vandermonde_mul_eval,
      mul_comm (Matrix.vandermonde _).det, mul_assoc, mul_inv_cancel₀ hv_nz, mul_one]
  have hterm' : ∀ l ∈ Finset.Ico 1 p,
      φ (AdjoinRoot.mk (cyclotomic p ℤ)
          (substPowAlgHom ℤ (fun j ↦ (scaleFin p l b j : ℕ)) (schurOfOrderEmb ℤ a))) =
        (natSchurTermMod p Q w (fun i ↦ (a i : ℕ)) (fun j ↦ (b j : ℕ)) l : ZMod Q) := hterm
  rw [Finset.sum_congr rfl hterm'] at hsum
  have hIco_eq : ∀ g : ℕ → ℕ, finSum (fun t : Fin (p - 1) ↦ g (t.1 + 1)) =
      ∑ l ∈ Finset.Ico 1 p, g l := fun g ↦ by
    rw [finSum_eq_sum, Fin.sum_univ_eq_sum_range (fun x ↦ g (x + 1)), Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ ↦ congrArg g (Nat.add_comm t 1)
  have hcast_eq : (natSchurZeroModCount p Q w (fun i ↦ (a i : ℕ)) (fun j ↦ (b j : ℕ)) : ZMod Q) =
      (schurZeroModCount p a b : ZMod Q) := by
    rw [natSchurZeroModCount, hIco_eq, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
      Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sum, hsum, natSchurEvalOne_eq a,
      natInvMod_cast_eq_inv p hp_nz, sub_add_cancel, mul_assoc, mul_inv_cancel₀ hp_nz, mul_one]
  have hlt1 : natSchurZeroModCount p Q w (fun i ↦ (a i : ℕ)) (fun j ↦ (b j : ℕ)) < Q :=
    Nat.mod_lt _ hQ.pos
  have hlt2 : schurZeroModCount p a b < Q :=
    lt_of_le_of_lt ((schurZeroModCount_le_eval_one a b).trans
      (eval_one_schurOfOrderEmb_le_zhangGamma a)) hgam
  have hval := congrArg ZMod.val hcast_eq
  rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval

/-- Ordered `k`-element strictly increasing sublists of `{lo, ..., lo + rem - 1}`. -/
@[expose] def sublistsFrom : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | _ + 1, _, 0 => []
  | k + 1, lo, rem + 1 =>
    (sublistsFrom k (lo + 1) rem).map (lo :: ·) ++ sublistsFrom (k + 1) (lo + 1) rem

private lemma ofFn_mem_sublistsFrom :
    ∀ (rem k lo : ℕ) (f : Fin k → ℕ), StrictMono f →
      (∀ i : Fin k, lo ≤ f i ∧ f i < lo + rem) → List.ofFn f ∈ sublistsFrom k lo rem
  | 0, 0, _, _, _, _ => by simp [sublistsFrom]
  | 0, _ + 1, _, f, _, hbnd => by have := hbnd 0; omega
  | _ + 1, 0, _, _, _, _ => by simp [sublistsFrom]
  | rem + 1, k + 1, lo, f, hmono, hbnd => by
    rw [sublistsFrom, List.mem_append]; have h0 := hbnd 0
    by_cases heq : f 0 = lo
    · left; rw [List.ofFn_succ, heq, List.mem_map]
      refine ⟨List.ofFn (fun i : Fin k ↦ f i.succ),
        ofFn_mem_sublistsFrom rem k (lo + 1) _ (hmono.comp (Fin.strictMono_succ)) fun i ↦ ?_, rfl⟩
      have hlt : lo < f i.succ := heq ▸ hmono (Fin.succ_pos i)
      have hi := hbnd i.succ; omega
    · right; refine ofFn_mem_sublistsFrom rem (k + 1) (lo + 1) f hmono fun i ↦ ?_
      have hle : f 0 ≤ f i :=
        if hi0 : i = 0 then hi0 ▸ le_rfl else (hmono (Fin.pos_of_ne_zero hi0)).le
      have hi := hbnd i; omega

/-- Every strictly monotone `Fin k ↪o Fin p` appears in `sublistsFrom k 0 p`. -/
lemma ofFn_mem_sublistsFrom_zero {k p : ℕ} (a : Fin k ↪o Fin p) :
    (List.ofFn fun i : Fin k ↦ (a i : ℕ)) ∈ sublistsFrom k 0 p :=
  ofFn_mem_sublistsFrom p k 0 _ (fun _ _ h ↦ a.strictMono h) fun _ ↦ ⟨Nat.zero_le _, by simp⟩

/-- Auxiliary prime-order primitive root `(2 : ZMod 7)` of order `3`. -/
lemma isPrimitiveRoot_two_zmod_seven : IsPrimitiveRoot (2 : ZMod 7) 3 := by
  have h1 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have h2 : (2 : ZMod 7) ≠ 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (orderOf_eq_prime h1 h2) ▸ IsPrimitiveRoot.orderOf (2 : ZMod 7)

private lemma isPrimitiveRoot_sixteen_zmod_113 : IsPrimitiveRoot (16 : ZMod 113) 7 := by
  have h1 : (16 : ZMod 113) ^ 7 = 1 := by decide
  have h2 : (16 : ZMod 113) ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (orderOf_eq_prime h1 h2) ▸ IsPrimitiveRoot.orderOf (16 : ZMod 113)

/-- Kernel-reducible check that `(q : ZMod p)` has multiplicative order `r`. -/
@[expose] def isOrderNatMod (p r q : ℕ) : Bool :=
  (q ^ r % p == 1 % p) && (List.range (r - 1)).all fun d ↦ q ^ (d + 1) % p != 1 % p

/-- Kernel-reducible characterization of `orderOf (q : ZMod p) = r`. -/
lemma orderOf_zmod_eq_iff_isOrderNatMod {p r q : ℕ} (hp : 1 < p) (hr : 0 < r) :
    orderOf (q : ZMod p) = r ↔ isOrderNatMod p r q = true := by
  have : NeZero p := ⟨by omega⟩
  have h1 : ∀ m : ℕ, ((q : ZMod p) ^ m = 1) ↔ q ^ m % p = 1 % p := fun m ↦ by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  rw [isOrderNatMod, Bool.and_eq_true_iff, beq_iff_eq, List.all_eq_true]
  refine ⟨fun hord ↦ ⟨(h1 r).mp (hord ▸ pow_orderOf_eq_one _), fun d hd ↦ bne_iff_ne.mpr
      fun heq ↦ ?_⟩, fun ⟨hpow, hmin⟩ ↦ ?_⟩
  · have hd_lt : d + 1 < r := by have := List.mem_range.mp hd; omega
    have := Nat.le_of_dvd (Nat.succ_pos d) (hord ▸ orderOf_dvd_of_pow_eq_one ((h1 _).mpr heq))
    omega
  · have hpow' : (q : ZMod p) ^ r = 1 := (h1 r).mpr hpow
    have hdvd := orderOf_dvd_of_pow_eq_one hpow'
    have hpos : 0 < orderOf (q : ZMod p) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, hpow'⟩)
    have hle := Nat.le_of_dvd hr hdvd
    by_contra hne
    have hmem : orderOf (q : ZMod p) - 1 ∈ List.range (r - 1) :=
      List.mem_range.mpr (by have := lt_of_le_of_ne hle hne; omega)
    have h1_ord : q ^ (orderOf (q : ZMod p) - 1 + 1) % p = 1 % p := by
      rw [Nat.sub_add_cancel hpos]
      exact (h1 (orderOf (q : ZMod p))).mp (pow_orderOf_eq_one (q : ZMod p))
    exact bne_iff_ne.mp (hmin _ hmem) h1_ord

private def checkLeastOrderPrime (p r bound q₀ : ℕ) : Bool :=
  decide (Nat.Prime q₀) && (p != q₀) && isOrderNatMod p r q₀ && decide (bound < q₀) &&
    (List.range (q₀ - (bound + 1))).all fun t ↦
      !(decide (Nat.Prime (t + (bound + 1))) && (p != t + (bound + 1)) &&
        isOrderNatMod p r (t + (bound + 1)))

private lemma isLeast_order_prime_of_check {p r bound q₀ : ℕ} (hp : 1 < p) (hr : 0 < r)
    (hchk : checkLeastOrderPrime p r bound q₀ = true) :
    IsLeast {q : ℕ | q.Prime ∧ p ≠ q ∧ orderOf (q : ZMod p) = r ∧ bound < q} q₀ := by
  obtain ⟨h1234, hnone⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨h123, hgt₀⟩ := Bool.and_eq_true_iff.mp h1234
  obtain ⟨h12, hord₀⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨hq₀, hpq₀⟩ := Bool.and_eq_true_iff.mp h12
  refine ⟨⟨of_decide_eq_true hq₀, bne_iff_ne.mp hpq₀,
      (orderOf_zmod_eq_iff_isOrderNatMod hp hr).mpr hord₀, of_decide_eq_true hgt₀⟩,
    fun q ⟨hq, hpq, hord, hgt⟩ ↦ ?_⟩
  by_contra hlt
  have ht := List.all_eq_true.mp hnone (q - (bound + 1)) (List.mem_range.mpr (by omega))
  rw [show q - (bound + 1) + (bound + 1) = q by omega, Bool.not_eq_true'] at ht
  rcases Bool.and_eq_false_iff.mp ht with h12f | hno
  · rcases Bool.and_eq_false_iff.mp h12f with hnp | heq
    · exact absurd hq (decide_eq_false_iff_not.mp hnp)
    · exact hpq (bne_eq_false_iff_eq.mp heq)
  · rw [(orderOf_zmod_eq_iff_isOrderNatMod hp hr).mp hord] at hno; cases hno

private def checkHasSmallFactor (n : ℕ) (facs : List ℕ) : Bool :=
  facs.any fun d ↦ decide (1 < d) && decide (d < n) && (n % d == 0)

private lemma not_prime_of_checkHasSmallFactor {n : ℕ} {facs : List ℕ}
    (h : checkHasSmallFactor n facs = true) : ¬ n.Prime := by
  obtain ⟨d, _, hd_b⟩ := List.any_eq_true.mp h
  obtain ⟨h12, hmod_b⟩ := Bool.and_eq_true_iff.mp hd_b
  obtain ⟨hd1_b, hdn_b⟩ := Bool.and_eq_true_iff.mp h12
  have hd1 : 1 < d := of_decide_eq_true hd1_b
  have hdn : d < n := of_decide_eq_true hdn_b
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod_b)
  exact fun hp ↦ by
    rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl <;> omega

private def checkIntervalNoOrderPrime (p r lo len : ℕ) (facs : List ℕ) : Bool :=
  (List.range len).all fun t ↦
    let n := lo + t
    !isOrderNatMod p r n || checkHasSmallFactor n facs

private lemma isLeast_order_prime_of_witness_factors {p r bound q₀ : ℕ} {facs : List ℕ}
    (hp : 1 < p) (hr : 0 < r) (hq₀ : q₀.Prime) (hpq₀ : p ≠ q₀) (hgt₀ : bound < q₀)
    (hord₀ : isOrderNatMod p r q₀ = true)
    (hnone : checkIntervalNoOrderPrime p r (bound + 1) (q₀ - (bound + 1)) facs = true) :
    IsLeast {q : ℕ | q.Prime ∧ p ≠ q ∧ orderOf (q : ZMod p) = r ∧ bound < q} q₀ := by
  refine ⟨⟨hq₀, hpq₀, (orderOf_zmod_eq_iff_isOrderNatMod hp hr).mpr hord₀, hgt₀⟩,
    fun q ⟨hq, _, hord, hgt⟩ ↦ ?_⟩
  by_contra hlt
  have ht := List.all_eq_true.mp hnone (q - (bound + 1)) (List.mem_range.mpr (by omega))
  rw [show bound + 1 + (q - (bound + 1)) = q by omega] at ht
  rcases Bool.or_eq_true_iff.mp ht with hno | hcomp
  · rw [(orderOf_zmod_eq_iff_isOrderNatMod hp hr).mp hord] at hno; cases hno
  · exact not_prime_of_checkHasSmallFactor hcomp hq

end ModularDetEngine

/-! ### 2. Exact `zhangGamma` values and least Zhang primes (`p = 2, 3, 5, 7, 11, 13`) -/

section ZhangBoundsAndPrimes

private def checkZhangGammaLe (p bound : ℕ) : Bool :=
  (List.range (p + 1)).all fun k ↦
    (sublistsFrom k 0 p).all fun A ↦
      natSchurEvalOne (fun i : Fin k ↦ A.getD i 0) <= bound

private lemma zhangGamma_le_of_check {p bound : ℕ} (hchk : checkZhangGammaLe p bound = true) :
    zhangGamma p ≤ bound := by
  rw [zhangGamma_def]; refine Finset.sup_le fun A _ ↦ ?_
  have hk_lt : A.card < p + 1 :=
    Nat.lt_succ_of_le ((Finset.card_le_univ A).trans_eq (by simp))
  let a : Fin A.card ↪o Fin p := A.orderEmbOfFin rfl
  have hA := ofFn_mem_sublistsFrom_zero a
  have hle := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp hchk _ (List.mem_range.mpr hk_lt)) _ hA)
  have hget : (fun i : Fin A.card ↦ (List.ofFn fun r : Fin A.card ↦ (a r : ℕ)).getD i 0) =
      fun i : Fin A.card ↦ (a i : ℕ) := by ext i; simp
  rwa [hget, natSchurEvalOne_eq a] at hle

private lemma eval_one_list_eq {k p : ℕ} (a : Fin k ↪o Fin p) (L : List ℕ)
    (hL : ∀ i : Fin k, (a i : ℕ) = L.getD i 0) :
    MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) = natSchurEvalOne (fun i : Fin k ↦ L.getD i 0) := by
  rw [← natSchurEvalOne_eq a]; congr 1; ext i; exact hL i

private def emptyOrderEmb (p : ℕ) : Fin 0 ↪o Fin p :=
  ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun {i} ↦ i.elim0⟩

private def factNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

private lemma factNat_eq_prod : ∀ m : ℕ, factNat m = ∏ i : Fin m, (m - (i : ℕ))
  | 0 => by simp [factNat]
  | m + 1 => by rw [factNat, factNat_eq_prod m, Fin.prod_univ_succ]; simp

private def superFact : ℕ → ℕ
  | 0 => 1
  | k + 1 => factNat (k + 1) * superFact k

private lemma superFact_eq_prod_Ioi :
    ∀ k : ℕ, superFact k = ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, ((j : ℕ) - i)
  | 0 => by simp [superFact]
  | k + 1 => by
    rw [superFact, superFact_eq_prod_Ioi k, factNat_eq_prod (k + 1)]
    symm
    rw [Fin.prod_univ_castSucc, show Finset.Ioi (Fin.last (k + 1)) = ∅ by
        ext x; simp [Fin.le_last],
      Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hI : Finset.Ioi (i.castSucc : Fin (k + 2)) =
        insert (Fin.last (k + 1))
          ((Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective (k + 1)⟩) := by
      ext x; cases x using Fin.lastCases with
      | last => simp [Fin.castSucc_lt_last]
      | cast y => simp [Fin.castSucc_lt_castSucc_iff]
    rw [hI, Finset.prod_insert (by simp), Finset.prod_map]; rfl

private def checkZhangGo (target : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _, prod => prod <= target
  | _ + 1, _, 0, _, _ => true
  | k + 1, lo, rem + 1, prev, prod =>
    let prod' := prev.foldl (fun acc x ↦ acc * (lo - x)) prod
    checkZhangGo target k (lo + 1) rem (lo :: prev) prod' &&
      checkZhangGo target (k + 1) (lo + 1) rem prev prod

private lemma foldl_mul_eq {α : Type*} (L : List α) (g : α → ℕ) (n : ℕ) :
    L.foldl (fun acc x ↦ acc * g x) n = n * (L.map g).prod := by
  induction L generalizing n with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]

private lemma checkZhangGo_sound {target : ℕ} :
    ∀ (r lo rem : ℕ) (prev : List ℕ) (prod : ℕ) (f : Fin r → ℕ),
      StrictMono f → (∀ j : Fin r, lo ≤ f j ∧ f j < lo + rem) →
      checkZhangGo target r lo rem prev prod = true →
      prod * (∏ j : Fin r, (prev.map fun x ↦ f j - x).prod) *
        (∏ j : Fin r, ∏ j' ∈ Finset.Ioi j, (f j' - f j)) ≤ target
  | 0, _, _, _, prod, _, _, _, hchk => by
    rw [checkZhangGo] at hchk
    simpa [Nat.le_of_ble_eq_true] using hchk
  | _ + 1, _, 0, _, _, f, _, hbnd, _ => by have := hbnd 0; omega
  | r + 1, lo, rem + 1, prev, prod, f, hmono, hbnd, hchk => by
    rw [checkZhangGo, Bool.and_eq_true_iff] at hchk
    obtain ⟨hleft, hright⟩ := hchk
    have h0 := hbnd 0
    by_cases heq : f 0 = lo
    · let f' : Fin r → ℕ := fun j ↦ f j.succ
      have hmono' : StrictMono f' := hmono.comp Fin.strictMono_succ
      have hbnd' : ∀ j : Fin r, lo + 1 ≤ f' j ∧ f' j < (lo + 1) + rem := fun j ↦ by
        have hlt : lo < f j.succ := heq ▸ hmono (Fin.succ_pos j)
        have hj := hbnd j.succ; dsimp [f']; omega
      have ih := checkZhangGo_sound r (lo + 1) rem (lo :: prev)
        (prev.foldl (fun acc x ↦ acc * (lo - x)) prod) f' hmono' hbnd' hleft
      rw [foldl_mul_eq] at ih
      have hprod1 : ∏ j : Fin (r + 1), (prev.map fun x ↦ f j - x).prod =
          (prev.map fun x ↦ lo - x).prod *
            ∏ j : Fin r, (prev.map fun x ↦ f' j - x).prod := by
        rw [Fin.prod_univ_succ, heq]
      have hprod2 : ∏ j : Fin (r + 1), ∏ j' ∈ Finset.Ioi j, (f j' - f j) =
          (∏ j : Fin r, (f' j - lo)) *
            ∏ j : Fin r, ∏ j' ∈ Finset.Ioi j, (f' j' - f' j) := by
        rw [Fin.prod_univ_succ, heq]
        congr 1
        · have hI0 : Finset.Ioi (0 : Fin (r + 1)) =
              Finset.univ.map ⟨Fin.succ, Fin.succ_injective r⟩ := by
            ext x; cases x using Fin.cases <;> simp
          rw [hI0, Finset.prod_map]; rfl
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hIj : Finset.Ioi j.succ = (Finset.Ioi j).map ⟨Fin.succ, Fin.succ_injective r⟩ := by
            ext x; cases x using Fin.cases <;> simp
          rw [hIj, Finset.prod_map]; rfl
      have hcons : ∏ j : Fin r, ((lo :: prev).map fun x ↦ f' j - x).prod =
          (∏ j : Fin r, (f' j - lo)) *
            ∏ j : Fin r, (prev.map fun x ↦ f' j - x).prod := by
        simp [List.map_cons, List.prod_cons, Finset.prod_mul_distrib]
      rw [hcons] at ih
      calc prod * (∏ j : Fin (r + 1), (prev.map fun x ↦ f j - x).prod) *
            (∏ j : Fin (r + 1), ∏ j' ∈ Finset.Ioi j, (f j' - f j))
          = prod * (prev.map fun x ↦ lo - x).prod *
              ((∏ j : Fin r, (f' j - lo)) * ∏ j : Fin r, (prev.map fun x ↦ f' j - x).prod) *
              (∏ j : Fin r, ∏ j' ∈ Finset.Ioi j, (f' j' - f' j)) := by
            rw [hprod1, hprod2]; ring
        _ ≤ target := ih
    · refine checkZhangGo_sound (r + 1) (lo + 1) rem prev prod f hmono (fun j ↦ ?_) hright
      have hle : f 0 ≤ f j :=
        if hj0 : j = 0 then hj0 ▸ le_rfl else (hmono (Fin.pos_of_ne_zero hj0)).le
      have hj := hbnd j; omega

private def checkZhang0Fast (p bound km1 : ℕ) : Bool :=
  checkZhangGo (bound * superFact km1) km1 1 (p - 1) [0] 1

private lemma eval_one_orderEmb_eq_of_eq {p n m : ℕ} (A : Finset (Fin p)) (hn : A.card = n)
    (hm : A.card = m) (hnm : n = m) :
    MvPolynomial.eval (1 : Fin n → ℕ) (schurOfOrderEmb ℕ (A.orderEmbOfFin hn)) =
      MvPolynomial.eval (1 : Fin m → ℕ) (schurOfOrderEmb ℕ (A.orderEmbOfFin hm)) := by
  subst hnm; rfl

private lemma zhangGamma_le_of_fast_checks {p bound : ℕ} (hb : 1 ≤ bound)
    (hchk : ∀ km1 < p, checkZhang0Fast p bound km1 = true) :
    zhangGamma p ≤ bound := by
  rw [zhangGamma_def]; refine Finset.sup_le fun A _ ↦ ?_
  rcases Nat.eq_zero_or_pos A.card with hk0 | hkpos
  · let a0 : Fin A.card ↪o Fin p := A.orderEmbOfFin rfl
    have hev : MvPolynomial.eval 1 (schurOfOrderEmb ℕ a0) = 1 := by
      have hden : ∏ i : Fin A.card, ∏ j ∈ Finset.Ioi i, ((j : ℕ) - i) = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ by exfalso; exact absurd i.isLt (by omega)
      have hnum : ∏ i : Fin A.card, ∏ j ∈ Finset.Ioi i, ((a0 j : ℕ) - a0 i) = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ by exfalso; exact absurd i.isLt (by omega)
      have hmul := prod_sub_mul_eval_one_schurOfOrderEmb_nat a0
      rw [hden, hnum, one_mul] at hmul; exact hmul
    exact hev.le.trans hb
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    let a : Fin (r + 1) ↪o Fin p := A.orderEmbOfFin hr
    have hr_lt : r < p := by
      have : A.card ≤ p := (Finset.card_le_univ A).trans_eq (by simp)
      omega
    let f : Fin r → ℕ := fun j ↦ (a j.succ : ℕ) - (a 0 : ℕ)
    have hmono : StrictMono f := fun j₁ j₂ hj ↦ by
      have hlt : (a j₁.succ : ℕ) < (a j₂.succ : ℕ) := a.strictMono (Fin.succ_lt_succ_iff.mpr hj)
      have hle : (a 0 : ℕ) ≤ (a j₁.succ : ℕ) := (a.strictMono (Fin.succ_pos j₁)).le
      dsimp [f]; omega
    have hbnd : ∀ j : Fin r, 1 ≤ f j ∧ f j < 1 + (p - 1) := fun j ↦ by
      have hpos : (a 0 : ℕ) < (a j.succ : ℕ) := a.strictMono (Fin.succ_pos j)
      have hltp : (a j.succ : ℕ) < p := (a j.succ).isLt
      dsimp [f]; omega
    have hgo := checkZhangGo_sound r 1 (p - 1) [0] 1 f hmono hbnd (hchk r hr_lt)
    simp only [one_mul, List.map_cons, List.map_nil, tsub_zero, List.prod_cons, List.prod_nil,
      mul_one] at hgo
    have hnum_eq : ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, ((a j : ℕ) - a i) =
        (∏ j : Fin r, f j) * ∏ j : Fin r, ∏ j' ∈ Finset.Ioi j, (f j' - f j) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · have hI0 : Finset.Ioi (0 : Fin (r + 1)) =
            Finset.univ.map ⟨Fin.succ, Fin.succ_injective r⟩ := by
          ext x; cases x using Fin.cases <;> simp
        rw [hI0, Finset.prod_map]; rfl
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hIj : Finset.Ioi j.succ = (Finset.Ioi j).map ⟨Fin.succ, Fin.succ_injective r⟩ := by
          ext x; cases x using Fin.cases <;> simp
        rw [hIj, Finset.prod_map]; simp only [Function.Embedding.coeFn_mk]
        refine Finset.prod_congr rfl fun j' hj' ↦ ?_
        have h0le : (a 0 : ℕ) ≤ (a j.succ : ℕ) := (a.strictMono (Fin.succ_pos j)).le
        have hjle : (a j.succ : ℕ) ≤ (a j'.succ : ℕ) :=
          (a.strictMono (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj'))).le
        dsimp [f]; omega
    have hmul := prod_sub_mul_eval_one_schurOfOrderEmb_nat a
    rw [← superFact_eq_prod_Ioi r, hnum_eq] at hmul
    have hsf_pos : 0 < superFact r := by
      rw [superFact_eq_prod_Ioi]
      exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
        Nat.sub_pos_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hj))
    have hle_mul : MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) * superFact r ≤
        bound * superFact r := by
      rw [mul_comm, hmul]; exact hgo
    rw [eval_one_orderEmb_eq_of_eq A rfl hr hr]
    exact Nat.le_of_mul_le_mul_right hle_mul hsf_pos

/-- `zhangGamma 2 = 1`. -/
theorem zhangGamma_two : zhangGamma 2 = 1 := by
  apply le_antisymm (zhangGamma_le_of_check (by decide))
  have h := eval_one_schurOfOrderEmb_le_zhangGamma (emptyOrderEmb 2)
  rwa [eval_one_list_eq (emptyOrderEmb 2) [] (fun i ↦ i.elim0),
    show natSchurEvalOne (fun i : Fin 0 ↦ [].getD i 0) = 1 by decide] at h

/-- `zhangGamma 3 = 2`. -/
theorem zhangGamma_three : zhangGamma 3 = 2 := by
  apply le_antisymm (zhangGamma_le_of_check (by decide))
  let a : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 2] (by decide)
  have h := eval_one_schurOfOrderEmb_le_zhangGamma a
  have ha : ∀ i : Fin 2, (a i : ℕ) = [0, 2].getD i 0 := fun i ↦ by fin_cases i <;> rfl
  rwa [eval_one_list_eq a [0, 2] ha, show natSchurEvalOne _ = 2 by decide] at h

/-- `zhangGamma 5 = 8`. -/
theorem zhangGamma_five : zhangGamma 5 = 8 := by
  apply le_antisymm (zhangGamma_le_of_check (by decide))
  let a : Fin 3 ↪o Fin 5 := OrderEmbedding.ofStrictMono ![0, 2, 4] (by decide)
  have h := eval_one_schurOfOrderEmb_le_zhangGamma a
  have ha : ∀ i : Fin 3, (a i : ℕ) = [0, 2, 4].getD i 0 := fun i ↦ by fin_cases i <;> rfl
  rwa [eval_one_list_eq a [0, 2, 4] ha, show natSchurEvalOne _ = 8 by decide] at h

/-- Explicit witness `A = {0, 1, 3, 5, 6} ⊆ Fin 7` attaining `s_A(1) = 75`. -/
theorem zhangGamma_seven_witness :
    let a : Fin 5 ↪o Fin 7 := OrderEmbedding.ofStrictMono ![0, 1, 3, 5, 6] (by decide)
    MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) = 75 := by
  intro a
  have ha : ∀ i : Fin 5, (a i : ℕ) = [0, 1, 3, 5, 6].getD i 0 := fun i ↦ by fin_cases i <;> rfl
  rw [eval_one_list_eq a [0, 1, 3, 5, 6] ha]; decide

/-- `zhangGamma 7 = 75` (`main.tex` line 759). -/
theorem zhangGamma_seven : zhangGamma 7 = 75 := by
  apply le_antisymm (zhangGamma_le_of_check (by decide))
  let a : Fin 5 ↪o Fin 7 := OrderEmbedding.ofStrictMono ![0, 1, 3, 5, 6] (by decide)
  have h := eval_one_schurOfOrderEmb_le_zhangGamma a
  rwa [show MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) = 75 from zhangGamma_seven_witness] at h

/-- Explicit witness `A = {0, 1, 3, 5, 7, 9, 10} ⊆ Fin 11` attaining `s_A(1) = 105840`. -/
theorem zhangGamma_eleven_witness :
    let a : Fin 7 ↪o Fin 11 :=
      OrderEmbedding.ofStrictMono ![0, 1, 3, 5, 7, 9, 10] (by decide)
    MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) = 105840 := by
  intro a
  have ha : ∀ i : Fin 7, (a i : ℕ) = [0, 1, 3, 5, 7, 9, 10].getD i 0 := fun i ↦ by
    fin_cases i <;> rfl
  rw [eval_one_list_eq a [0, 1, 3, 5, 7, 9, 10] ha]; decide

private lemma checkZhang11 : (List.range 11).all (checkZhang0Fast 11 105840) = true := by decide

/-- `zhangGamma 11 = 105840` (underlying Table 1 `q = 105871` for Zhang's Theorem A). -/
theorem zhangGamma_eleven : zhangGamma 11 = 105840 := by
  apply le_antisymm (zhangGamma_le_of_fast_checks (by decide) fun km1 hk ↦
    List.all_eq_true.mp checkZhang11 km1 (List.mem_range.mpr hk))
  let a : Fin 7 ↪o Fin 11 := OrderEmbedding.ofStrictMono ![0, 1, 3, 5, 7, 9, 10] (by decide)
  have h := eval_one_schurOfOrderEmb_le_zhangGamma a
  rwa [show MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) = 105840 from
    zhangGamma_eleven_witness] at h

/-- Explicit witness `A = {0, 1, 3, 5, 7, 9, 11, 12} ⊆ Fin 13` attaining `s_A(1) = 11708928`. -/
theorem zhangGamma_thirteen_witness :
    let a : Fin 8 ↪o Fin 13 :=
      OrderEmbedding.ofStrictMono ![0, 1, 3, 5, 7, 9, 11, 12] (by decide)
    MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) = 11708928 := by
  intro a
  have ha : ∀ i : Fin 8, (a i : ℕ) = [0, 1, 3, 5, 7, 9, 11, 12].getD i 0 := fun i ↦ by
    fin_cases i <;> rfl
  rw [eval_one_list_eq a [0, 1, 3, 5, 7, 9, 11, 12] ha]; decide

private lemma checkZhang13_small :
    (List.range 5).all (checkZhang0Fast 13 11708928) = true := by decide

private lemma checkZhang13_five : checkZhang0Fast 13 11708928 5 = true := by decide
private lemma checkZhang13_six : checkZhang0Fast 13 11708928 6 = true := by decide
private lemma checkZhang13_seven : checkZhang0Fast 13 11708928 7 = true := by decide

private lemma checkZhang13_large :
    ([8, 9, 10, 11, 12] : List ℕ).all (checkZhang0Fast 13 11708928) = true := by decide

/-- `zhangGamma 13 = 11708928` (underlying Table 1 `q = 11709007` for Zhang's Theorem A). -/
theorem zhangGamma_thirteen : zhangGamma 13 = 11708928 := by
  apply le_antisymm (zhangGamma_le_of_fast_checks (by decide) fun km1 hk ↦ ?_)
  · let a : Fin 8 ↪o Fin 13 :=
      OrderEmbedding.ofStrictMono ![0, 1, 3, 5, 7, 9, 11, 12] (by decide)
    have h := eval_one_schurOfOrderEmb_le_zhangGamma a
    rwa [show MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) = 11708928 from
      zhangGamma_thirteen_witness] at h
  · rcases lt_or_ge km1 5 with hlt5 | hge5
    · exact List.all_eq_true.mp checkZhang13_small km1 (List.mem_range.mpr hlt5)
    · interval_cases km1
      · exact checkZhang13_five
      · exact checkZhang13_six
      · exact checkZhang13_seven
      · exact List.all_eq_true.mp checkZhang13_large 8 (by decide)
      · exact List.all_eq_true.mp checkZhang13_large 9 (by decide)
      · exact List.all_eq_true.mp checkZhang13_large 10 (by decide)
      · exact List.all_eq_true.mp checkZhang13_large 11 (by decide)
      · exact List.all_eq_true.mp checkZhang13_large 12 (by decide)

/-- Table 1 (`p = 2`, Zhang's Theorem A): `3` is the least prime `q ≠ 2` with `ord_2(q) = 1` and
`zhangGamma 2 < q`. -/
theorem isLeast_zhang_prime_two :
    IsLeast {q : ℕ | q.Prime ∧ 2 ≠ q ∧ orderOf (q : ZMod 2) = 1 ∧ zhangGamma 2 < q} 3 := by
  rw [zhangGamma_two]; exact isLeast_order_prime_of_check (by decide) (by decide) (by decide)

/-- Table 1 (`p = 3`, Zhang's Theorem A): `5` is the least prime `q ≠ 3` with `ord_3(q) = 2` and
`zhangGamma 3 < q`. -/
theorem isLeast_zhang_prime_three :
    IsLeast {q : ℕ | q.Prime ∧ 3 ≠ q ∧ orderOf (q : ZMod 3) = 2 ∧ zhangGamma 3 < q} 5 := by
  rw [zhangGamma_three]; exact isLeast_order_prime_of_check (by decide) (by decide) (by decide)

/-- Table 1 (`p = 5`, Zhang's Theorem A): `13` is the least prime `q ≠ 5` with `ord_5(q) = 4` and
`zhangGamma 5 < q`. -/
theorem isLeast_zhang_prime_five :
    IsLeast {q : ℕ | q.Prime ∧ 5 ≠ q ∧ orderOf (q : ZMod 5) = 4 ∧ zhangGamma 5 < q} 13 := by
  rw [zhangGamma_five]; exact isLeast_order_prime_of_check (by decide) (by decide) (by decide)

/-- Table 1 (`p = 7`, Zhang's Theorem A): `89` is the least prime `q ≠ 7` with `ord_7(q) = 6` and
`zhangGamma 7 < q`. -/
theorem isLeast_zhang_prime_seven :
    IsLeast {q : ℕ | q.Prime ∧ 7 ≠ q ∧ orderOf (q : ZMod 7) = 6 ∧ zhangGamma 7 < q} 89 := by
  rw [zhangGamma_seven]; exact isLeast_order_prime_of_check (by decide) (by decide) (by decide)

/-- Table 1 (`p = 11`, Zhang's Theorem A): `105871` is the least prime `q ≠ 11` with
`ord_11(q) = 10` and `zhangGamma 11 < q`. -/
theorem isLeast_zhang_prime_eleven :
    IsLeast {q : ℕ | q.Prime ∧ 11 ≠ q ∧ orderOf (q : ZMod 11) = 10 ∧ zhangGamma 11 < q}
      105871 := by
  rw [zhangGamma_eleven]
  exact isLeast_order_prime_of_witness_factors (facs := [2, 3, 13])
    (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 (`p = 13`, Zhang's Theorem A): `11709007` is the least prime `q ≠ 13` with
`ord_13(q) = 12` and `zhangGamma 13 < q`. -/
theorem isLeast_zhang_prime_thirteen :
    IsLeast {q : ℕ | q.Prime ∧ 13 ≠ q ∧ orderOf (q : ZMod 13) = 12 ∧ zhangGamma 13 < q}
      11709007 := by
  rw [zhangGamma_thirteen]
  exact isLeast_order_prime_of_witness_factors (facs := [2, 3, 7, 19, 73, 89, 281, 443, 2633])
    (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)

end ZhangBoundsAndPrimes

/-! ### 3. Exact `maxSchurModDiff`, Table 1 Corollary 17 primes, and `p = 11, 13` witnesses -/

section ChebotarevBoundsAndTableOne

private lemma eval_one_eq_one_of_card_le_one {p k : ℕ} (hk : k ≤ 1) (a : Fin k ↪o Fin p) :
    MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) = 1 := by
  rw [← natSchurEvalOne_eq a, natSchurEvalOne]
  interval_cases k
  · simp [upperProd]
  · simp [upperProd, finProd]

/-- Universal lower bound `p - 1 ≤ maxSchurModDiff p` for `1 ≤ p` (from `A = B = ∅`). -/
theorem sub_one_le_maxSchurModDiff {p : ℕ} (hp : 1 ≤ p) : p - 1 ≤ maxSchurModDiff p := by
  let a0 : Fin 0 ↪o Fin p := emptyOrderEmb p
  have hev1 : MvPolynomial.eval 1 (schurOfOrderEmb ℕ a0) = 1 :=
    eval_one_eq_one_of_card_le_one (Nat.zero_le 1) a0
  have hm0 : schurZeroModCount p a0 a0 = 1 := by
    rw [schurZeroModCount_def, Finset.sum_congr rfl fun μ _ ↦
      show (if p ∣ ∑ j : Fin 0, μ j * (a0 j : ℕ) then (schurOfOrderEmb ℕ a0).coeff μ else 0) =
        (schurOfOrderEmb ℕ a0).coeff μ by simp]
    conv_rhs => rw [← hev1, (schurOfOrderEmb ℕ a0).as_sum, map_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; simp).symm
  have hev0 : MvPolynomial.eval 1 (schurOfOrderEmb ℤ a0) = 1 := by
    rw [eval_one_schurOfOrderEmb_int_eq_natCast, hev1, Nat.cast_one]
  have hle := natAbs_schurZeroModCount_mul_sub_eval_one_le_maxSchurModDiff a0 a0.injective
  rw [hm0, hev0] at hle; omega

private lemma natAbs_diff_le_sub_one_of_eval_eq_one {p k : ℕ} (hp : 2 ≤ p) (a : Fin k ↪o Fin p)
    (b : Fin k → Fin p) (hev : MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) = 1) :
    Int.natAbs ((schurZeroModCount p a b : ℤ) * p - MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) ≤
      p - 1 := by
  have hm := (schurZeroModCount_le_eval_one a b).trans_eq hev
  rw [eval_one_schurOfOrderEmb_int_eq_natCast, hev]
  interval_cases schurZeroModCount p a b <;> omega

private def checkOrbitCover (p k : ℕ) (reps : List (List ℕ)) : Bool :=
  (reps.all fun R ↦ (R.length == k) && R.all (· < p)) &&
    (sublistsFrom k 0 p).all fun B ↦
      reps.any fun R ↦ (List.range (p - 1)).any fun t ↦
        B.all fun x ↦ R.any fun y ↦ ((t + 1) * y) % p == x

private def checkOrbitDiffBound (p Q w k bound : ℕ) (reps : List (List ℕ)) : Bool :=
  (sublistsFrom k 0 p).all fun A ↦
    reps.all fun R ↦
      let m := natSchurZeroModCount p Q w (fun i : Fin k ↦ A.getD i 0)
        (fun j : Fin k ↦ R.getD j 0)
      let s1 := natSchurEvalOne (fun i : Fin k ↦ A.getD i 0)
      natAbsDiff (m * p) s1 <= bound

private lemma list_getD_lt_of_all {p k : ℕ} {R : List ℕ} (hlen : R.length = k)
    (hlt : ∀ y ∈ R, y < p) (j : Fin k) : R.getD j 0 < p := by
  have hj : (j : ℕ) < R.length := hlen ▸ j.isLt
  rw [List.getD_eq_getElem _ _ hj]; exact hlt _ (List.getElem_mem hj)

private lemma natAbs_diff_le_of_orbit_checks {p Q w k bound : ℕ} (hp : p.Prime) [Fact Q.Prime]
    (hpQ : p ≠ Q) (hgam : zhangGamma p < Q) (hw : IsPrimitiveRoot (w : ZMod Q) p)
    {reps : List (List ℕ)} (hcov : checkOrbitCover p k reps = true)
    (hbnd : checkOrbitDiffBound p Q w k bound reps = true) (a b : Fin k ↪o Fin p) :
    Int.natAbs ((schurZeroModCount p a b : ℤ) * p - MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) ≤
      bound := by
  obtain ⟨hreps_ok, hB_all⟩ := Bool.and_eq_true_iff.mp hcov
  obtain ⟨R, hR_mem, ht_any⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hB_all _ (ofFn_mem_sublistsFrom_zero b))
  obtain ⟨hR_len_b, hR_lt_b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hreps_ok R hR_mem)
  have hR_len : R.length = k := beq_iff_eq.mp hR_len_b
  have hR_lt : ∀ y ∈ R, y < p := fun y hy ↦ of_decide_eq_true (List.all_eq_true.mp hR_lt_b y hy)
  obtain ⟨t, ht_mem, hB_cov⟩ := List.any_eq_true.mp ht_any
  let l : ℕ := t + 1
  have hl_Ico : l ∈ Finset.Ico 1 p := by
    have := List.mem_range.mp ht_mem; have := hp.two_le; simp only [Finset.mem_Ico, l]; omega
  have hl_ndvd : ¬ p ∣ l := fun hd ↦ by
    have := Nat.le_of_dvd (Finset.mem_Ico.mp hl_Ico).1 hd
    have := (Finset.mem_Ico.mp hl_Ico).2; omega
  let r : Fin k → Fin p := fun j ↦ ⟨R.getD j 0, list_getD_lt_of_all hR_len hR_lt j⟩
  have hsub : Finset.univ.image b ⊆ Finset.univ.image (scaleFin p l r) := fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have hj_mem : (b j : ℕ) ∈ List.ofFn (fun i : Fin k ↦ (b i : ℕ)) := List.mem_ofFn.mpr ⟨j, rfl⟩
    obtain ⟨y, hyR, hly_b⟩ := List.any_eq_true.mp (List.all_eq_true.mp hB_cov _ hj_mem)
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hyR
    refine Finset.mem_image.mpr ⟨⟨idx, hR_len ▸ hidx_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
    simp only [scaleFin_apply, r, List.getD_eq_getElem _ _ hidx_lt]; exact beq_iff_eq.mp hly_b
  have hcard_b : (Finset.univ.image b).card = k := by
    rw [Finset.card_image_of_injective _ b.injective, Finset.card_univ, Fintype.card_fin]
  have hcard_le : (Finset.univ.image (scaleFin p l r)).card ≤ k :=
    Finset.card_image_le.trans_eq (by simp)
  have hcard_ge : k ≤ (Finset.univ.image (scaleFin p l r)).card :=
    hcard_b.symm.trans_le (Finset.card_le_card hsub)
  have hcard_eq : (Finset.univ.image (scaleFin p l r)).card = k := le_antisymm hcard_le hcard_ge
  have himg_eq : Finset.univ.image b = Finset.univ.image (scaleFin p l r) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hsr_inj : Function.Injective (scaleFin p l r) := by
    have hbij := Finset.card_image_iff.mp
      (hcard_eq.trans (by simp : k = (Finset.univ : Finset (Fin k)).card))
    exact fun _ _ h ↦ hbij (Finset.mem_univ _) (Finset.mem_univ _) h
  have hr_inj : Function.Injective r := fun _ _ h ↦
    hsr_inj (Fin.ext (by simp [scaleFin_apply, h]))
  have hm_eq : schurZeroModCount p a b = schurZeroModCount p a r := by
    let e₁ : Fin k ≃ Finset.univ.image b := Equiv.ofBijective
      (fun j ↦ ⟨b j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      ⟨fun _ _ h ↦ b.injective (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩
    let e₂ : Fin k ≃ Finset.univ.image b := Equiv.ofBijective
      (fun j ↦ ⟨scaleFin p l r j, himg_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      ⟨fun _ _ h ↦ hsr_inj (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
        rw [himg_eq] at hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩
    have hcomp : scaleFin p l r ∘ (e₁.trans e₂.symm) = b := by
      ext j; exact congrArg Fin.val (show (e₂ (e₂.symm (e₁ j)) : Fin p) = (e₁ j : Fin p) by
        rw [Equiv.apply_symm_apply])
    rw [← hcomp, schurZeroModCount_comp_perm, schurZeroModCount_scaleFin hp hl_ndvd]
  have hcheck := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp hbnd _ (ofFn_mem_sublistsFrom_zero a)) R hR_mem)
  have hgetA : (fun i : Fin k ↦ (List.ofFn fun u : Fin k ↦ (a u : ℕ)).getD i 0) =
      fun i : Fin k ↦ (a i : ℕ) := by ext i; simp
  have hgetR : (fun j : Fin k ↦ R.getD j 0) = fun j : Fin k ↦ (r j : ℕ) := rfl
  rwa [natAbsDiff_eq_int_natAbs, hgetA, hgetR, natSchurZeroModCount_eq hp hpQ hgam hw a hr_inj,
    natSchurEvalOne_eq a, Nat.cast_mul, ← eval_one_schurOfOrderEmb_int_eq_natCast a,
    ← hm_eq] at hcheck

private lemma maxSchurModDiff_le_of_interior {p bound : ℕ} (hp : 2 ≤ p) (hbp : p - 1 ≤ bound)
    (hint : ∀ {k : ℕ}, 2 ≤ k → k < p → ∀ a b : Fin k ↪o Fin p,
      Int.natAbs ((schurZeroModCount p a b : ℤ) * p -
        MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) ≤ bound) :
    maxSchurModDiff p ≤ bound := by
  rw [maxSchurModDiff_def]; refine Finset.sup_le fun AB _ ↦ ?_
  split_ifs with hAB
  · let a := AB.1.orderEmbOfFin rfl; let b := AB.2.orderEmbOfFin hAB.symm
    have hk : AB.1.card ≤ p := (Finset.card_le_univ AB.1).trans_eq (by simp)
    rcases lt_or_ge AB.1.card 2 with hk1 | hk2
    · exact (natAbs_diff_le_sub_one_of_eval_eq_one hp a b
        (eval_one_eq_one_of_card_le_one (by omega) a)).trans hbp
    · rcases lt_or_eq_of_le hk with hlt | heq
      · exact hint hk2 hlt a b
      · let e : Fin AB.1.card ≃o Fin p := Fin.castOrderIso heq
        have hev : MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) = 1 := by
          let a' : Fin p ↪o Fin p := e.symm.toOrderEmbedding.trans a
          rw [← natSchurEvalOne_eq a, natSchurEvalOne, upperProd_eq_prod_Ioi,
            upperProd_eq_prod_Ioi]
          have h1 : ∀ i : Fin AB.1.card, (a i : ℕ) = (i : ℕ) := fun i ↦ by
            have := congrArg Fin.val (orderEmb_fin_self_eq a' (e i)); simpa [a', e] using this
          simp_rw [h1]
          exact Nat.div_self (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
            Nat.sub_pos_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)))
        exact (natAbs_diff_le_sub_one_of_eval_eq_one hp a b hev).trans hbp
  · exact Nat.zero_le _

/-- `maxSchurModDiff 2 = 1`. -/
theorem maxSchurModDiff_two : maxSchurModDiff 2 = 1 :=
  le_antisymm (maxSchurModDiff_le_of_interior (by decide) (by decide) fun hk2 hlt ↦ by omega)
    (sub_one_le_maxSchurModDiff (p := 2) (by decide))

private lemma p3_k2_cov : checkOrbitCover 3 2 [[0, 1], [1, 2]] = true := by decide
private lemma p3_k2_bnd : checkOrbitDiffBound 3 7 2 2 2 [[0, 1], [1, 2]] = true := by decide

/-- `maxSchurModDiff 3 = 2`. -/
theorem maxSchurModDiff_three : maxSchurModDiff 3 = 2 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine le_antisymm (maxSchurModDiff_le_of_interior (by decide) (by decide)
    fun {k} hk2 hlt a b ↦ ?_) (sub_one_le_maxSchurModDiff (p := 3) (by decide))
  interval_cases k
  exact natAbs_diff_le_of_orbit_checks (by decide) (by decide)
    (by rw [zhangGamma_three]; decide) isPrimitiveRoot_two_zmod_seven p3_k2_cov p3_k2_bnd a b

private lemma p5_k2_cov : checkOrbitCover 5 2 [[0, 1], [1, 2], [1, 4]] = true := by decide
private lemma p5_k2_bnd :
    checkOrbitDiffBound 5 11 3 2 4 [[0, 1], [1, 2], [1, 4]] = true := by decide
private lemma p5_k3_cov :
    checkOrbitCover 5 3 [[0, 1, 2], [0, 1, 4], [1, 2, 3]] = true := by decide
private lemma p5_k3_bnd :
    checkOrbitDiffBound 5 11 3 3 4 [[0, 1, 2], [0, 1, 4], [1, 2, 3]] = true := by decide
private lemma p5_k4_cov : checkOrbitCover 5 4 [[0, 1, 2, 3], [1, 2, 3, 4]] = true := by decide
private lemma p5_k4_bnd :
    checkOrbitDiffBound 5 11 3 4 4 [[0, 1, 2, 3], [1, 2, 3, 4]] = true := by decide

private lemma isPrimitiveRoot_three_zmod_eleven_aux : IsPrimitiveRoot (3 : ZMod 11) 5 := by
  have h1 : (3 : ZMod 11) ^ 5 = 1 := by decide
  have h2 : (3 : ZMod 11) ≠ 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (orderOf_eq_prime h1 h2) ▸ IsPrimitiveRoot.orderOf (3 : ZMod 11)

/-- `maxSchurModDiff 5 = 4`. -/
theorem maxSchurModDiff_five : maxSchurModDiff 5 = 4 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hgam5 : zhangGamma 5 < 11 := by rw [zhangGamma_five]; decide
  refine le_antisymm (maxSchurModDiff_le_of_interior (by decide) (by decide)
    fun {k} hk2 hlt a b ↦ ?_) (sub_one_le_maxSchurModDiff (p := 5) (by decide))
  interval_cases k
  · exact natAbs_diff_le_of_orbit_checks (by decide) (by decide) hgam5
      isPrimitiveRoot_three_zmod_eleven_aux p5_k2_cov p5_k2_bnd a b
  · exact natAbs_diff_le_of_orbit_checks (by decide) (by decide) hgam5
      isPrimitiveRoot_three_zmod_eleven_aux p5_k3_cov p5_k3_bnd a b
  · exact natAbs_diff_le_of_orbit_checks (by decide) (by decide) hgam5
      isPrimitiveRoot_three_zmod_eleven_aux p5_k4_cov p5_k4_bnd a b

private def reps7k2 : List (List ℕ) := [[0, 1], [1, 2], [1, 3], [1, 6]]
private def reps7k3 : List (List ℕ) :=
  [[0, 1, 2], [0, 1, 3], [0, 1, 6], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6]]
private def reps7k4 : List (List ℕ) :=
  [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 6], [1, 2, 3, 4], [1, 2, 3, 5],
    [1, 2, 5, 6]]
private def reps7k5 : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 1, 2, 3, 5], [0, 1, 2, 5, 6], [1, 2, 3, 4, 5]]
private def reps7k6 : List (List ℕ) := [[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6]]

private lemma p7_k2_cov : checkOrbitCover 7 2 reps7k2 = true := by decide
private lemma p7_k2_bnd : checkOrbitDiffBound 7 113 16 2 8 reps7k2 = true := by decide
private lemma p7_k3_cov : checkOrbitCover 7 3 reps7k3 = true := by decide
private lemma p7_k3_bnd : checkOrbitDiffBound 7 113 16 3 8 reps7k3 = true := by decide
private lemma p7_k4_cov : checkOrbitCover 7 4 reps7k4 = true := by decide
private lemma p7_k4_bnd : checkOrbitDiffBound 7 113 16 4 8 reps7k4 = true := by decide
private lemma p7_k5_cov : checkOrbitCover 7 5 reps7k5 = true := by decide
private lemma p7_k5_bnd : checkOrbitDiffBound 7 113 16 5 8 reps7k5 = true := by decide
private lemma p7_k6_cov : checkOrbitCover 7 6 reps7k6 = true := by decide
private lemma p7_k6_bnd : checkOrbitDiffBound 7 113 16 6 8 reps7k6 = true := by decide

/-- Explicit witness `A = {0, 1, 4}, B = {0, 1, 6} ⊆ Fin 7` giving `m_{A, B} = 2`, `s_A(1) = 6`,
and `|2 * 7 - 6| = 8`. -/
theorem maxSchurModDiff_seven_witness :
    let a : Fin 3 ↪o Fin 7 := OrderEmbedding.ofStrictMono ![0, 1, 4] (by decide)
    let b : Fin 3 ↪o Fin 7 := OrderEmbedding.ofStrictMono ![0, 1, 6] (by decide)
    schurZeroModCount 7 a b = 2 ∧
      MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) = 6 ∧
      Int.natAbs ((schurZeroModCount 7 a b : ℤ) * 7 -
        MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) = 8 := by
  have : Fact (Nat.Prime 113) := ⟨by decide⟩
  intro a b
  have ha : (fun i : Fin 3 ↦ (a i : ℕ)) = fun i : Fin 3 ↦ [0, 1, 4].getD i 0 := by
    ext i; fin_cases i <;> rfl
  have hb : (fun j : Fin 3 ↦ (b j : ℕ)) = fun j : Fin 3 ↦ [0, 1, 6].getD j 0 := by
    ext j; fin_cases j <;> rfl
  have hm : schurZeroModCount 7 a b = 2 := by
    rw [← natSchurZeroModCount_eq (by decide) (by decide) (by rw [zhangGamma_seven]; decide)
      isPrimitiveRoot_sixteen_zmod_113 a b.injective, ha, hb]
    decide
  have hs : MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) = 6 := by
    rw [eval_one_schurOfOrderEmb_int_eq_natCast, ← natSchurEvalOne_eq a, ha]
    exact congrArg Nat.cast (by decide : natSchurEvalOne (fun i : Fin 3 ↦ [0, 1, 4].getD i 0) = 6)
  exact ⟨hm, hs, by rw [hm, hs]; decide⟩

/-- **Example `p = 7` (`main.tex` line 757)**: `maxSchurModDiff 7 = 8`. -/
theorem maxSchurModDiff_seven : maxSchurModDiff 7 = 8 := by
  have : Fact (Nat.Prime 113) := ⟨by decide⟩
  have hgam7 : zhangGamma 7 < 113 := by rw [zhangGamma_seven]; decide
  apply le_antisymm
  · refine maxSchurModDiff_le_of_interior (by decide) (by decide) fun {k} hk2 hlt a b ↦ ?_
    interval_cases k
    · exact natAbs_diff_le_of_orbit_checks (by decide) (by decide) hgam7
        isPrimitiveRoot_sixteen_zmod_113 p7_k2_cov p7_k2_bnd a b
    · exact natAbs_diff_le_of_orbit_checks (by decide) (by decide) hgam7
        isPrimitiveRoot_sixteen_zmod_113 p7_k3_cov p7_k3_bnd a b
    · exact natAbs_diff_le_of_orbit_checks (by decide) (by decide) hgam7
        isPrimitiveRoot_sixteen_zmod_113 p7_k4_cov p7_k4_bnd a b
    · exact natAbs_diff_le_of_orbit_checks (by decide) (by decide) hgam7
        isPrimitiveRoot_sixteen_zmod_113 p7_k5_cov p7_k5_bnd a b
    · exact natAbs_diff_le_of_orbit_checks (by decide) (by decide) hgam7
        isPrimitiveRoot_sixteen_zmod_113 p7_k6_cov p7_k6_bnd a b
  · obtain ⟨_, _, h8⟩ := maxSchurModDiff_seven_witness
    exact h8 ▸ natAbs_schurZeroModCount_mul_sub_eval_one_le_maxSchurModDiff
      (OrderEmbedding.ofStrictMono (![0, 1, 4] : Fin 3 → Fin 7) (by decide))
      (OrderEmbedding.ofStrictMono (![0, 1, 6] : Fin 3 → Fin 7) (by decide)).injective

/-- Table 1 (`p = 2`, Corollary `\label{FourierfiniteGreater}`): `3` is the least prime `q ≠ 2`
with `ord_2(q) = 1` and `maxSchurModDiff 2 < q`. -/
theorem isLeast_chebotarev_prime_two :
    IsLeast {q : ℕ | q.Prime ∧ 2 ≠ q ∧ orderOf (q : ZMod 2) = 1 ∧ maxSchurModDiff 2 < q} 3 := by
  rw [maxSchurModDiff_two]; exact isLeast_order_prime_of_check (by decide) (by decide) (by decide)

/-- Table 1 (`p = 3`, Corollary `\label{FourierfiniteGreater}`): `5` is the least prime `q ≠ 3`
with `ord_3(q) = 2` and `maxSchurModDiff 3 < q`. -/
theorem isLeast_chebotarev_prime_three :
    IsLeast {q : ℕ | q.Prime ∧ 3 ≠ q ∧ orderOf (q : ZMod 3) = 2 ∧ maxSchurModDiff 3 < q} 5 := by
  rw [maxSchurModDiff_three]
  exact isLeast_order_prime_of_check (by decide) (by decide) (by decide)

/-- Table 1 (`p = 5`, Corollary `\label{FourierfiniteGreater}`): `7` is the least prime `q ≠ 5`
with `ord_5(q) = 4` and `maxSchurModDiff 5 < q`. -/
theorem isLeast_chebotarev_prime_five :
    IsLeast {q : ℕ | q.Prime ∧ 5 ≠ q ∧ orderOf (q : ZMod 5) = 4 ∧ maxSchurModDiff 5 < q} 7 := by
  rw [maxSchurModDiff_five]
  exact isLeast_order_prime_of_check (by decide) (by decide) (by decide)

/-- Table 1 (`p = 7`, Corollary `\label{FourierfiniteGreater}`): `17` is the least prime `q ≠ 7`
with `ord_7(q) = 6` and `maxSchurModDiff 7 < q`. -/
theorem isLeast_chebotarev_prime_seven :
    IsLeast {q : ℕ | q.Prime ∧ 7 ≠ q ∧ orderOf (q : ZMod 7) = 6 ∧ maxSchurModDiff 7 < q} 17 := by
  rw [maxSchurModDiff_seven]
  exact isLeast_order_prime_of_check (by decide) (by decide) (by decide)

/-- **Example `p = 7, q = 17` (`main.tex` lines 758–766)**: every square minor of
`fourierMatrix 7 ω` for a primitive `7`-th root of unity `ω` in characteristic `17` is nonzero. -/
theorem fourierMatrix_seven_char_seventeen_all_minors_ne_zero {F : Type*} [Field F] [CharP F 17]
    {ω : F} (hω : IsPrimitiveRoot ω 7) {k : ℕ} {a b : Fin k → Fin 7}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ((fourierMatrix 7 ω).submatrix a b).det ≠ 0 := by
  obtain ⟨⟨hq17, hpq, hord, hlt⟩, _⟩ := isLeast_chebotarev_prime_seven
  exact det_submatrix_fourierMatrix_ne_zero_of_maxSchurModDiff_lt (by decide) hq17 hpq hord hlt
    hω ha hb

private lemma schurOfOrderEmb_double_eq_prod_add {k p : ℕ} (a : Fin k ↪o Fin p)
    (hdouble : ∀ i : Fin k, (a i : ℕ) = 2 * (i : ℕ)) :
    schurOfOrderEmb ℤ a =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j + MvPolynomial.X i) := by
  let x : Fin k → MvPolynomial (Fin k) ℤ := MvPolynomial.X
  have hdet := det_genVandermondeCols_eq_vandermonde_mul_schur a x
  have hgen : genVandermondeCols a x = (Matrix.vandermonde (fun j : Fin k ↦ x j ^ 2))ᵀ := by
    apply Matrix.ext; intro i j
    simp only [genVandermondeCols_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      hdouble i, pow_mul]
  have hsq : (Matrix.vandermonde (fun j : Fin k ↦ x j ^ 2)).det =
      (Matrix.vandermonde x).det *
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (x j + x i) := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hev : MvPolynomial.eval x (schurOfOrderEmb (MvPolynomial (Fin k) ℤ) a) =
      schurOfOrderEmb ℤ a := by
    rw [← map_schurOfOrderEmb (algebraMap ℤ (MvPolynomial (Fin k) ℤ)) a, MvPolynomial.eval_map]
    exact MvPolynomial.eval₂_eta (schurOfOrderEmb ℤ a)
  rw [hgen, Matrix.det_transpose, hsq, hev] at hdet
  have hv_nz : (Matrix.vandermonde x).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    intro hsub
    have heval := congrArg (MvPolynomial.eval (fun u : Fin k ↦ (u : ℤ))) (sub_eq_zero.mp hsub)
    simp only [x, MvPolynomial.eval_X] at heval
    have hij : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    omega
  exact mul_left_cancel₀ hv_nz hdet.symm

private def powModAux (Q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % Q else acc
      powModAux Q fuel ((b * b) % Q) (e / 2) acc'

private lemma powModAux_cast_eq {Q : ℕ} :
    ∀ (fuel b e acc : ℕ), e < 2 ^ fuel →
      (powModAux Q fuel b e acc : ZMod Q) = (acc : ZMod Q) * (b : ZMod Q) ^ e
  | 0, b, e, acc, he => by
    obtain rfl : e = 0 := by rw [pow_zero] at he; omega
    simp [powModAux]
  | fuel + 1, b, e, acc, he => by
    rw [powModAux]
    split_ifs with he0 hm1
    · simp [he0]
    · have he_lt : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at he; omega
      rw [powModAux_cast_eq fuel ((b * b) % Q) (e / 2) _ he_lt, ZMod.natCast_mod, Nat.cast_mul,
        ZMod.natCast_mod, Nat.cast_mul]
      have hdiv : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [hdiv, pow_add, pow_one, pow_mul, sq]
      ring
    · have he_lt : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at he; omega
      rw [powModAux_cast_eq fuel ((b * b) % Q) (e / 2) acc he_lt, ZMod.natCast_mod, Nat.cast_mul]
      have hdiv : e = 2 * (e / 2) := by omega
      conv_rhs => rw [hdiv, pow_mul, sq]

private def doubleSchurZeroModCount (p Q w : ℕ) {k : ℕ} (b : Fin k → ℕ) (s1 : ℕ) : ℕ :=
  let sumVal : ℕ := (finSum fun t : Fin (p - 1) ↦
    let l := t.1 + 1
    upperProdMod Q fun i j : Fin k ↦ w ^ ((l * b j) % p) + w ^ ((l * b i) % p)) % Q
  ((sumVal + s1 % Q) % Q * powModAux Q 20 (p % Q) (Q - 2) 1) % Q

private lemma doubleSchurZeroModCount_eq {p Q w k s1 : ℕ} (hp : p.Prime) [Fact Q.Prime]
    (hpQ : p ≠ Q) (hQ_lt : Q - 2 < 2 ^ 20) (hw : IsPrimitiveRoot (w : ZMod Q) p)
    (a : Fin k ↪o Fin p) (hdouble : ∀ i : Fin k, (a i : ℕ) = 2 * (i : ℕ)) (b : Fin k → Fin p)
    (hs1 : MvPolynomial.eval (1 : Fin k → ℕ) (schurOfOrderEmb ℕ a) = s1) (hs1_lt : s1 < Q) :
    doubleSchurZeroModCount p Q w (fun j ↦ (b j : ℕ)) s1 = schurZeroModCount p a b := by
  have hQ : Q.Prime := Fact.out
  have hp_nz : ((p : ℕ) : ZMod Q) ≠ 0 := fun h0 ↦ hpQ
    (((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p Q).mp h0)).resolve_left hQ.ne_one).symm
  have : NeZero (p : ZMod Q) := ⟨hp_nz⟩
  let φ : AdjoinRoot (cyclotomic p ℤ) →+* ZMod Q :=
    AdjoinRoot.lift (Int.castRingHom (ZMod Q)) (w : ZMod Q) (by
      rw [eval₂_eq_eval_map, map_cyclotomic]; exact (isRoot_cyclotomic_iff (n := p)).mpr hw)
  have hsum := congrArg φ (sum_Ico_mk_substPowAlgHom_schurOfOrderEmb hp a b)
  have hev_int : MvPolynomial.eval (1 : Fin k → ℤ) (schurOfOrderEmb ℤ a) = (s1 : ℤ) := by
    rw [eval_one_schurOfOrderEmb_int_eq_natCast a, hs1]
  rw [map_sum, hev_int] at hsum
  have hsub_eq : φ (↑(↑(schurZeroModCount p a b) * ↑p - (s1 : ℤ))) =
      ((schurZeroModCount p a b : ZMod Q) * (p : ZMod Q) - (s1 : ZMod Q)) := by simp
  rw [hsub_eq] at hsum
  have hterm : ∀ l ∈ Finset.Ico 1 p,
      φ (AdjoinRoot.mk (cyclotomic p ℤ)
          (substPowAlgHom ℤ (fun j ↦ (scaleFin p l b j : ℕ)) (schurOfOrderEmb ℤ a))) =
        (upperProdMod Q (fun i j : Fin k ↦
          w ^ ((l * (b j : ℕ)) % p) + w ^ ((l * (b i : ℕ)) % p)) : ZMod Q) := fun l _ ↦ by
    rw [AdjoinRoot.lift_mk, schurOfOrderEmb_double_eq_prod_add a hdouble, map_prod,
      eval₂_eq_eval_map, Polynomial.map_prod, Polynomial.eval_prod, upperProdMod_cast_eq]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod, Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [substPowAlgHom_X, scaleFin_apply]
  rw [Finset.sum_congr rfl hterm] at hsum
  have hIco_eq : finSum (fun t : Fin (p - 1) ↦
      upperProdMod Q fun i j : Fin k ↦
        w ^ (((t.1 + 1) * (b j : ℕ)) % p) + w ^ (((t.1 + 1) * (b i : ℕ)) % p)) =
      ∑ l ∈ Finset.Ico 1 p,
        upperProdMod Q fun i j : Fin k ↦
          w ^ ((l * (b j : ℕ)) % p) + w ^ ((l * (b i : ℕ)) % p) := by
    rw [finSum_eq_sum, Fin.sum_univ_eq_sum_range
      (fun x ↦ upperProdMod Q fun i j : Fin k ↦
        w ^ (((x + 1) * (b j : ℕ)) % p) + w ^ (((x + 1) * (b i : ℕ)) % p)),
      Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [Nat.add_comm t 1]
  have hinv_p : (powModAux Q 20 (p % Q) (Q - 2) 1 : ZMod Q) = ((p : ZMod Q))⁻¹ := by
    rw [powModAux_cast_eq 20 (p % Q) (Q - 2) 1 hQ_lt, Nat.cast_one, one_mul, ZMod.natCast_mod]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show Q - 2 + 1 = Q - 1 by have := hQ.two_le; omega]
    exact ZMod.pow_card_sub_one_eq_one hp_nz
  have hcast_eq :
      (doubleSchurZeroModCount p Q w (fun j ↦ (b j : ℕ)) s1 : ZMod Q) =
        (schurZeroModCount p a b : ZMod Q) := by
    rw [doubleSchurZeroModCount, hIco_eq, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
      Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sum, hsum, hinv_p,
      sub_add_cancel, mul_assoc, mul_inv_cancel₀ hp_nz, mul_one]
  have hlt1 : doubleSchurZeroModCount p Q w (fun j ↦ (b j : ℕ)) s1 < Q := Nat.mod_lt _ hQ.pos
  have hlt2 : schurZeroModCount p a b < Q :=
    lt_of_le_of_lt ((schurZeroModCount_le_eval_one a b).trans_eq hs1) hs1_lt
  have hval := congrArg ZMod.val hcast_eq
  rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval

private lemma isPrimitiveRoot_848_zmod_1123 : IsPrimitiveRoot (848 : ZMod 1123) 11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact (orderOf_eq_prime (by decide : (848 : ZMod 1123) ^ 11 = 1)
    (by decide : (848 : ZMod 1123) ≠ 1)) ▸ IsPrimitiveRoot.orderOf (848 : ZMod 1123)

private lemma isPrimitiveRoot_23677_zmod_32839 : IsPrimitiveRoot (23677 : ZMod 32839) 13 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact (orderOf_eq_prime (by decide : (23677 : ZMod 32839) ^ 13 = 1)
    (by decide : (23677 : ZMod 32839) ≠ 1)) ▸ IsPrimitiveRoot.orderOf (23677 : ZMod 32839)

/-- Explicit `p = 11` witness `A = {0, 2, 4, 6, 8}`, `B = {0, 1, 2, 9, 10}` giving `m_{A,B} = 110`,
`s_A(1) = 1024`, `|110 * 11 - 1024| = 186`, and `186 ≤ maxSchurModDiff 11`. -/
theorem maxSchurModDiff_eleven_witness :
    let a : Fin 5 ↪o Fin 11 := OrderEmbedding.ofStrictMono ![0, 2, 4, 6, 8] (by decide)
    let b : Fin 5 ↪o Fin 11 := OrderEmbedding.ofStrictMono ![0, 1, 2, 9, 10] (by decide)
    schurZeroModCount 11 a b = 110 ∧
      MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) = 1024 ∧
      Int.natAbs ((schurZeroModCount 11 a b : ℤ) * 11 -
        MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) = 186 ∧
      186 ≤ maxSchurModDiff 11 := by
  have : Fact (Nat.Prime 1123) := ⟨by norm_num⟩
  intro a b
  have ha_nat : MvPolynomial.eval (1 : Fin 5 → ℕ) (schurOfOrderEmb ℕ a) = 1024 := by
    have ha : ∀ i : Fin 5, (a i : ℕ) = [0, 2, 4, 6, 8].getD i 0 := fun i ↦ by
      fin_cases i <;> rfl
    rw [eval_one_list_eq a [0, 2, 4, 6, 8] ha]; decide
  have hm : schurZeroModCount 11 a b = 110 := by
    have hdouble : ∀ i : Fin 5, (a i : ℕ) = 2 * (i : ℕ) := fun i ↦ by fin_cases i <;> rfl
    have hb : (fun j : Fin 5 ↦ (b j : ℕ)) = fun j : Fin 5 ↦ [0, 1, 2, 9, 10].getD j 0 := by
      ext j; fin_cases j <;> rfl
    rw [← doubleSchurZeroModCount_eq (p := 11) (Q := 1123) (w := 848) (s1 := 1024)
      (by decide) (by decide) (by decide) isPrimitiveRoot_848_zmod_1123 a hdouble b ha_nat
      (by decide), hb]
    decide
  have hs : MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) = 1024 := by
    rw [eval_one_schurOfOrderEmb_int_eq_natCast, ha_nat]; norm_num
  have hdiff : Int.natAbs ((schurZeroModCount 11 a b : ℤ) * 11 -
      MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) = 186 := by
    rw [hm, hs]; decide
  exact ⟨hm, hs, hdiff, hdiff ▸ natAbs_schurZeroModCount_mul_sub_eval_one_le_maxSchurModDiff a
    b.injective⟩

/-- Table 1 (`p = 11`): `193` is the least prime `q ≠ 11` with `ord_11(q) = 10` and `186 < q`. -/
theorem isLeast_chebotarev_prime_eleven_above_witness :
    IsLeast {q : ℕ | q.Prime ∧ 11 ≠ q ∧ orderOf (q : ZMod 11) = 10 ∧ 186 < q} 193 :=
  isLeast_order_prime_of_witness_factors (facs := [2, 3, 7])
    (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Explicit `p = 13` witness `A = {0, 2, 4, 6, 8, 10}`, `B = {4, 5, 6, 7, 8, 9}` giving
`m_{A,B} = 2392`, `s_A(1) = 32768`, `|2392 * 13 - 32768| = 1672`, and
`1672 ≤ maxSchurModDiff 13`. -/
theorem maxSchurModDiff_thirteen_witness :
    let a : Fin 6 ↪o Fin 13 := OrderEmbedding.ofStrictMono ![0, 2, 4, 6, 8, 10] (by decide)
    let b : Fin 6 ↪o Fin 13 := OrderEmbedding.ofStrictMono ![4, 5, 6, 7, 8, 9] (by decide)
    schurZeroModCount 13 a b = 2392 ∧
      MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) = 32768 ∧
      Int.natAbs ((schurZeroModCount 13 a b : ℤ) * 13 -
        MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) = 1672 ∧
      1672 ≤ maxSchurModDiff 13 := by
  have : Fact (Nat.Prime 32839) := ⟨by norm_num⟩
  intro a b
  have ha_nat : MvPolynomial.eval (1 : Fin 6 → ℕ) (schurOfOrderEmb ℕ a) = 32768 := by
    have ha : ∀ i : Fin 6, (a i : ℕ) = [0, 2, 4, 6, 8, 10].getD i 0 := fun i ↦ by
      fin_cases i <;> rfl
    rw [eval_one_list_eq a [0, 2, 4, 6, 8, 10] ha]; decide
  have hm : schurZeroModCount 13 a b = 2392 := by
    have hdouble : ∀ i : Fin 6, (a i : ℕ) = 2 * (i : ℕ) := fun i ↦ by fin_cases i <;> rfl
    have hb : (fun j : Fin 6 ↦ (b j : ℕ)) = fun j : Fin 6 ↦ [4, 5, 6, 7, 8, 9].getD j 0 := by
      ext j; fin_cases j <;> rfl
    rw [← doubleSchurZeroModCount_eq (p := 13) (Q := 32839) (w := 23677) (s1 := 32768)
      (by decide) (by decide) (by decide) isPrimitiveRoot_23677_zmod_32839 a hdouble b ha_nat
      (by decide), hb]
    decide
  have hs : MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) = 32768 := by
    rw [eval_one_schurOfOrderEmb_int_eq_natCast, ha_nat]; norm_num
  have hdiff : Int.natAbs ((schurZeroModCount 13 a b : ℤ) * 13 -
      MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) = 1672 := by
    rw [hm, hs]; decide
  exact ⟨hm, hs, hdiff, hdiff ▸ natAbs_schurZeroModCount_mul_sub_eval_one_le_maxSchurModDiff a
    b.injective⟩

/-- Table 1 (`p = 13`): `1697` is the least prime `q ≠ 13` with `ord_13(q) = 12` and `1672 < q`. -/
theorem isLeast_chebotarev_prime_thirteen_above_1672 :
    IsLeast {q : ℕ | q.Prime ∧ 13 ≠ q ∧ orderOf (q : ZMod 13) = 12 ∧ 1672 < q} 1697 :=
  isLeast_order_prime_of_witness_factors (facs := [2, 3, 5, 23])
    (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)

end ChebotarevBoundsAndTableOne

end Papers.arxiv_2506_02947
