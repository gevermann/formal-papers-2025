module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Zhou, "Efficient Mod Approximation
   and Its Applications to CKKS Ciphertexts", arXiv:2512.19951,
   https://arxiv.org/abs/2512.19951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.QuotientRing
public import Papers.arxiv_2512_19951.BitStack
public import Papers.arxiv_2512_19951.Defs
public import Papers.arxiv_2512_19951.SlotPacking

import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `CRTStack` Packing and Combined Packing Pipelines (`arXiv:2512.19951` §5.5–5.6)

This module formalizes Section 5.5 (`CRTStack` Packing, Eqs. (18)–(21), `main.tex:537-587`) and
the combined packing-and-unpacking architecture in Section 5.6 and Figure 2
(`main.tex:581-586, 604-608`) of Yufei Zhou, *Efficient Mod Approximation and Its Applications
to CKKS Ciphertexts* (`arXiv:2512.19951`).

## Main definitions

* `Papers.arxiv_2512_19951.crtTotalMod`, `Papers.arxiv_2512_19951.crtPartialProd`,
  `Papers.arxiv_2512_19951.crtModInv`, and `Papers.arxiv_2512_19951.crtBasisWeight`:
  the moduli product `P = ∏ P_i`, partial products `P'_i = P / P_i`, modular inverses `m_i`,
  and precomputed basis weights `b_i = P'_i m_i mod P` (`main.tex:559-567`).
* `Papers.arxiv_2512_19951.crtStackPack` and `Papers.arxiv_2512_19951.crtStackPackPrecomp`:
  direct and precomputed inner-product `CRTStack` packing (Eqs. 19–20, `main.tex:561, 569`).
* `Papers.arxiv_2512_19951.combineCRTPack` and `Papers.arxiv_2512_19951.combineBitStackPack`:
  the three-stage `VecConcat` → `CRTStack`/`BitStack` → `ImgConcat` pipeline
  (`main.tex:584, 607`).

## Main results

* `Papers.arxiv_2512_19951.crtStackPack_eq_precomp`: equivalence of Eqs. (19) and (20).
* `Papers.arxiv_2512_19951.crtStackPack_modEq` and
  `Papers.arxiv_2512_19951.crtStackUnpack_crtStackPack`: exact solution of the congruence
  system Eq. (18) and parallel `ModP` unpacking Eq. (21) (`main.tex:549-578`).
* `Papers.arxiv_2512_19951.crtStackPack_eq_prodEquivPi_symm`: exact bridge to Mathlib's
  ring isomorphism `ZMod.prodEquivPi` (`main.tex:575`).
* `Papers.arxiv_2512_19951.crtStackUnpack_approx_error`: independent per-layer error bound
  with no inter-layer error propagation (`main.tex:601, 794`).
* `Papers.arxiv_2512_19951.combineCRT_roundtrip` and
  `Papers.arxiv_2512_19951.combineBitStack_roundtrip`: end-to-end exact invertibility of the
  combined packing/unpacking pipelines (`main.tex:607`).
-/

public section

namespace Papers.arxiv_2512_19951

/-! ### `CRTStack` Packing, Precomputation, and Parallel Unpacking (Eqs. 18–21) -/

/-- Total modulus `P = ∏_i P_i` (`main.tex:559`). -/
abbrev crtTotalMod {d : ℕ} (P : Fin d → ℕ) : ℕ :=
  ∏ i : Fin d, P i

/-- Partial product `P'_i = ∏_{j ≠ i} P_j` (`main.tex:559`). -/
def crtPartialProd {d : ℕ} (P : Fin d → ℕ) (i : Fin d) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, P j

/-- `crtPartialProd P i * P i = crtTotalMod P`. -/
theorem crtPartialProd_mul_self {d : ℕ} (P : Fin d → ℕ) (i : Fin d) :
    crtPartialProd P i * P i = crtTotalMod P := by
  unfold crtPartialProd crtTotalMod
  rw [mul_comm, Finset.mul_prod_erase Finset.univ P (Finset.mem_univ i)]

/-- Whenever `0 < P i`, `crtPartialProd P i = crtTotalMod P / P i` (`main.tex:559`). -/
theorem crtPartialProd_eq_div {d : ℕ} (P : Fin d → ℕ) (i : Fin d) (hPi : 0 < P i) :
    crtPartialProd P i = crtTotalMod P / P i := by
  rw [← crtPartialProd_mul_self P i, Nat.mul_div_cancel _ hPi]

/-- If `P_1, ..., P_d` are pairwise coprime, then `P'_i` is coprime to `P_i`. -/
theorem crtPartialProd_coprime {d : ℕ} {P : Fin d → ℕ}
    (hcop : Pairwise (Function.onFun Nat.Coprime P)) (i : Fin d) :
    Nat.Coprime (crtPartialProd P i) (P i) := by
  unfold crtPartialProd
  refine Nat.Coprime.prod_left fun j hj ↦ ?_
  exact hcop (Finset.ne_of_mem_erase hj)

/-- Canonical modular inverse `m_i ∈ [0, P_i)` of `P'_i` modulo `P_i` (`main.tex:559`). -/
def crtModInv {d : ℕ} (P : Fin d → ℕ) (i : Fin d) : ℕ :=
  ((crtPartialProd P i : ZMod (P i))⁻¹).val

/-- Precomputed basis weight `b_i = (P'_i * m_i) mod P` (`main.tex:567`). -/
def crtBasisWeight {d : ℕ} (P : Fin d → ℕ) (i : Fin d) : ℕ :=
  (crtPartialProd P i * crtModInv P i) % crtTotalMod P

/-- Direct `CRTStack` packing (Eq. 19, `main.tex:561`):
`x = (∑_i a_i * P'_i * m_i) mod P`. -/
def crtStackPack {d : ℕ} (P a : Fin d → ℕ) : ℕ :=
  (∑ i : Fin d, a i * crtPartialProd P i * crtModInv P i) % crtTotalMod P

/-- Precomputed inner-product `CRTStack` packing (Eq. 20, `main.tex:569`):
`x = (∑_i a_i * b_i) mod P`. -/
def crtStackPackPrecomp {d : ℕ} (P a : Fin d → ℕ) : ℕ :=
  (∑ i : Fin d, a i * crtBasisWeight P i) % crtTotalMod P

/-- Equivalence of direct and precomputed `CRTStack` packing (Eqs. 19–20, `main.tex:561-570`). -/
theorem crtStackPack_eq_precomp {d : ℕ} (P a : Fin d → ℕ) :
    crtStackPack P a = crtStackPackPrecomp P a := by
  unfold crtStackPack crtStackPackPrecomp crtBasisWeight
  change (∑ i : Fin d, a i * crtPartialProd P i * crtModInv P i) ≡
    ∑ i : Fin d, a i * ((crtPartialProd P i * crtModInv P i) % crtTotalMod P)
    [MOD crtTotalMod P]
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc]
  congr 1
  simp

/-- `crtTotalMod P` is positive whenever every `P i` is positive. -/
theorem crtTotalMod_pos {d : ℕ} {P : Fin d → ℕ} (hP : ∀ i, 0 < P i) :
    0 < crtTotalMod P := by
  exact Finset.prod_pos fun i _ ↦ hP i

/-- `crtStackPack P a < crtTotalMod P` whenever every `P i` is positive. -/
theorem crtStackPack_lt {d : ℕ} {P : Fin d → ℕ} (a : Fin d → ℕ) (hP : ∀ i, 0 < P i) :
    crtStackPack P a < crtTotalMod P :=
  Nat.mod_lt _ (crtTotalMod_pos hP)

/-- Modular inverse property (`main.tex:559`): under pairwise coprimality and `0 < P i`,
`P'_i * m_i ≡ 1 [MOD P_i]`. -/
theorem crtModInv_spec {d : ℕ} {P : Fin d → ℕ}
    (hcop : Pairwise (Function.onFun Nat.Coprime P)) (i : Fin d) (hPi : 0 < P i) :
    crtPartialProd P i * crtModInv P i ≡ 1 [MOD P i] := by
  have : NeZero (P i) := ⟨hPi.ne'⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  unfold crtModInv
  rw [ZMod.natCast_zmod_val]
  exact ZMod.coe_mul_inv_eq_one (crtPartialProd P i) (crtPartialProd_coprime hcop i)

/-- Every term `j ≠ i` in the CRT sum is divisible by `P_i`. -/
theorem dvd_crtPartialProd_of_ne {d : ℕ} (P : Fin d → ℕ) {i j : Fin d} (hij : i ≠ j) :
    P i ∣ crtPartialProd P j := by
  unfold crtPartialProd
  exact Finset.dvd_prod_of_mem P (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)

/-- Exact solution of the congruence system Eq. (18) (`main.tex:549-562`):
for pairwise coprime positive moduli `P`, `crtStackPack P a ≡ a i [MOD P i]` for every `i`. -/
theorem crtStackPack_modEq {d : ℕ} {P : Fin d → ℕ} (a : Fin d → ℕ)
    (hP : ∀ i, 0 < P i) (hcop : Pairwise (Function.onFun Nat.Coprime P)) (i : Fin d) :
    crtStackPack P a ≡ a i [MOD P i] := by
  have hdvd : P i ∣ crtTotalMod P := by
    rw [← crtPartialProd_mul_self P i]
    exact dvd_mul_left _ _
  have hmodP : crtStackPack P a ≡ ∑ j : Fin d, a j * crtPartialProd P j * crtModInv P j
      [MOD P i] :=
    (Nat.mod_modEq _ _).of_dvd hdvd
  have hsum : (∑ j : Fin d, a j * crtPartialProd P j * crtModInv P j) ≡ a i [MOD P i] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [Finset.sum_eq_single i]
    · have hinv : ((crtPartialProd P i * crtModInv P i : ℕ) : ZMod (P i)) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (crtModInv_spec hcop i (hP i))
      push_cast at hinv
      rw [mul_assoc, hinv, mul_one]
    · intro j _ hji
      have hdiv : P i ∣ crtPartialProd P j := dvd_crtPartialProd_of_ne P hji.symm
      have hzero : ((crtPartialProd P j : ℕ) : ZMod (P i)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      rw [hzero, mul_zero, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact hmodP.trans hsum

/-- Exact parallel unpacking of `CRTStack` via `ModP` (Eq. 21, `main.tex:577`):
when `P_1, ..., P_d` are pairwise coprime and `a i < P i`, `ModP(crtStackPack P a, P i) = a i`. -/
theorem crtStackUnpack_crtStackPack {d : ℕ} {P a : Fin d → ℕ}
    (hcop : Pairwise (Function.onFun Nat.Coprime P)) (ha : ∀ i, a i < P i) (i : Fin d) :
    modP (crtStackPack P a : ℤ) (P i) = (a i : ℤ) := by
  have hP : ∀ j, 0 < P j := fun j ↦ lt_of_le_of_lt (Nat.zero_le _) (ha j)
  rw [modP_natCast]
  have hme : crtStackPack P a % P i = a i % P i := crtStackPack_modEq a hP hcop i
  rw [hme, Nat.mod_eq_of_lt (ha i)]

/-- Uniqueness of the packed residue in `[0, crtTotalMod P)` solving Eq. (18). -/
theorem crtStackPack_unique {d : ℕ} {P a : Fin d → ℕ} {x : ℕ}
    (hP : ∀ i, 0 < P i) (hcop : Pairwise (Function.onFun Nat.Coprime P))
    (hxlt : x < crtTotalMod P) (hx : ∀ i : Fin d, x ≡ a i [MOD P i]) :
    x = crtStackPack P a := by
  have hmod_all : ∀ i : Fin d, x ≡ crtStackPack P a [MOD P i] := fun i ↦
    (hx i).trans (crtStackPack_modEq a hP hcop i).symm
  have hz : (x : ZMod (crtTotalMod P)) = (crtStackPack P a : ZMod (crtTotalMod P)) := by
    apply (ZMod.prodEquivPi P hcop).injective
    ext i
    rw [ZMod.prodEquivPi_apply, ZMod.prodEquivPi_apply]
    simp only [map_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod_all i)
  have hme : x % crtTotalMod P = crtStackPack P a % crtTotalMod P :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
  rwa [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt (crtStackPack_lt a hP)] at hme

/-- Exact bridge to Mathlib's CRT ring isomorphism `ZMod.prodEquivPi` (`main.tex:575`):
`crtStackPack P a` realizes the inverse of `ℤ_P ≃+* ∏_i ℤ_{P_i}`. -/
theorem crtStackPack_eq_prodEquivPi_symm {d : ℕ} {P : Fin d → ℕ} (a : Fin d → ℕ)
    (hP : ∀ i, 0 < P i) (hcop : Pairwise (Function.onFun Nat.Coprime P)) :
    (crtStackPack P a : ZMod (crtTotalMod P)) =
      (ZMod.prodEquivPi P hcop).symm (fun i ↦ (a i : ZMod (P i))) := by
  apply (ZMod.prodEquivPi P hcop).injective
  rw [RingEquiv.apply_symm_apply]
  ext i
  rw [ZMod.prodEquivPi_apply]
  simp only [map_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (crtStackPack_modEq a hP hcop i)

/-- Independent per-layer error bound for approximate `CRTStack` unpacking (`main.tex:601, 794`):
unpacking layer `i` with an `ε`-accurate approximation `approxMod` to `ModP(·, P_i)` incurs error
at most `ε`, completely independent of all other layers. -/
theorem crtStackUnpack_approx_error {d : ℕ} {P a : Fin d → ℕ}
    (hcop : Pairwise (Function.onFun Nat.Coprime P)) (ha : ∀ i, a i < P i)
    (i : Fin d) {approxMod ε : ℝ}
    (herr : |approxMod - (modP (crtStackPack P a : ℤ) (P i) : ℝ)| ≤ ε) :
    |approxMod - (a i : ℝ)| ≤ ε := by
  rw [crtStackUnpack_crtStackPack hcop ha i] at herr
  exact_mod_cast herr

/-! ### Combined Packing Pipelines (`VecConcat` → `CRTStack`/`BitStack` → `ImgConcat`, §5.6) -/

/-- Three-stage combined packing (`VecConcat` → `CRTStack` → `ImgConcat`, `main.tex:584, 607`):
for two complex-component halves (`side : Fin 2`), `d` CRT layers with moduli `P`, and `m` short
vectors per `(side, layer)` of lengths `lens`, packs all `2 * d * m` integer vectors into a single
`n`-slot complex vector in `Fin n → ℂ`. -/
def combineCRTPack {d m n : ℕ} (P : Fin d → ℕ) (lens : Fin 2 → Fin d → Fin m → ℕ)
    (vecs : (s : Fin 2) → (l : Fin d) → (k : Fin m) → Fin (lens s l k) → ℕ) : Fin n → ℂ :=
  let concatLayer (s : Fin 2) (l : Fin d) : Fin n → ℕ :=
    vecConcatPack (lens s l) (vecs s l)
  let stacked (s : Fin 2) : Fin n → ℝ :=
    fun j ↦ (crtStackPack P (fun l ↦ concatLayer s l j) : ℝ)
  imgConcatPack (stacked 0) (stacked 1)

/-- End-to-end exact invertibility of the combined `VecConcat` → `CRTStack` → `ImgConcat`
pipeline (`main.tex:584, 607`): unpacking in reverse order (`ImgConcat` unpack → `CRTStack` `ModP`
unpack → `VecConcat` unpack) recovers every original input vector entry identically. -/
theorem combineCRT_roundtrip {d m n : ℕ} {P : Fin d → ℕ}
    (hcop : Pairwise (Function.onFun Nat.Coprime P))
    (lens : Fin 2 → Fin d → Fin m → ℕ)
    (hfit : ∀ s l, ∑ k : Fin m, lens s l k ≤ n)
    (vecs : (s : Fin 2) → (l : Fin d) → (k : Fin m) → Fin (lens s l k) → ℕ)
    (hbound : ∀ s l k idx, vecs s l k idx < P l)
    (hP : ∀ l, 0 < P l) :
    let packed := combineCRTPack P lens vecs
    let halfVec : Fin 2 → Fin n → ℂ :=
      Fin.cases (imgConcatUnpackRe n packed) (fun _ ↦ imgConcatUnpackIm n packed)
    ∀ (s : Fin 2) (l : Fin d) (k : Fin m) (j : Fin n),
      let layerReal : Fin n → ℂ :=
        fun slot ↦ ((modP (⌊(halfVec s slot).re⌋) (P l) : ℤ) : ℂ)
      vecConcatUnpack (lens s l) layerReal k j =
        if hj : j.val < lens s l k then (vecs s l k ⟨j.val, hj⟩ : ℂ) else 0 := by
  intro packed halfVec s l k j layerReal
  have hconcat_lt : ∀ (s' : Fin 2) (l' : Fin d) (slot : Fin n),
      vecConcatPack (lens s' l') (vecs s' l') slot < P l' :=
    fun s' l' slot ↦ vecConcatPack_lt (lens s' l') (vecs s' l') (hP l') (hbound s' l') slot
  have hlayer : layerReal =
      vecConcatPack (lens s l) (fun k' idx ↦ (vecs s l k' idx : ℂ)) := by
    ext slot
    dsimp only [layerReal]
    have hre : (halfVec s slot).re =
        (crtStackPack P (fun l' ↦ vecConcatPack (lens s l') (vecs s l') slot) : ℝ) := by
      refine Fin.cases ?_ ?_ s
      · dsimp only [halfVec, packed, combineCRTPack]
        rw [Fin.cases_zero, imgConcatUnpackRe_pack, ite_eq_left slot.isLt]
        simp
      · intro s'
        have hs' : s' = 0 := Subsingleton.elim s' 0
        subst hs'
        dsimp only [halfVec, packed, combineCRTPack]
        rw [Fin.cases_succ, imgConcatUnpackIm_pack, ite_eq_left slot.isLt]
        simp
    rw [hre, Int.floor_natCast,
      crtStackUnpack_crtStackPack hcop (fun l' ↦ hconcat_lt s l' slot) l]
    simp only [Int.cast_natCast]
    exact vecConcatPack_map (Nat.castAddMonoidHom ℂ) (lens s l) (vecs s l) slot
  rw [hlayer]
  exact vecConcatUnpack_vecConcatPack (lens s l) (fun k' idx ↦ (vecs s l k' idx : ℂ))
    (hfit s l) k j

/-- Three-stage combined packing using `BitStack` (`VecConcat` → `BitStack` → `ImgConcat`,
`main.tex:607`). -/
def combineBitStackPack {d m n : ℕ} (bits : Fin d → ℕ) (lens : Fin 2 → Fin d → Fin m → ℕ)
    (vecs : (s : Fin 2) → (l : Fin d) → (k : Fin m) → Fin (lens s l k) → ℕ) : Fin n → ℂ :=
  let concatLayer (s : Fin 2) (l : Fin d) : Fin n → ℕ :=
    vecConcatPack (lens s l) (vecs s l)
  let stacked (s : Fin 2) : Fin n → ℝ :=
    fun j ↦ (bitStackPack bits (fun l ↦ concatLayer s l j) : ℝ)
  imgConcatPack (stacked 0) (stacked 1)

/-- End-to-end exact invertibility of the combined `VecConcat` → `BitStack` → `ImgConcat`
pipeline (`main.tex:607`). -/
theorem combineBitStack_roundtrip {d m n : ℕ} {bits : Fin d → ℕ}
    (lens : Fin 2 → Fin d → Fin m → ℕ)
    (hfit : ∀ s l, ∑ k : Fin m, lens s l k ≤ n)
    (vecs : (s : Fin 2) → (l : Fin d) → (k : Fin m) → Fin (lens s l k) → ℕ)
    (hbound : ∀ s l k idx, vecs s l k idx < 2 ^ bits l) :
    let packed := combineBitStackPack bits lens vecs
    let halfVec : Fin 2 → Fin n → ℂ :=
      Fin.cases (imgConcatUnpackRe n packed) (fun _ ↦ imgConcatUnpackIm n packed)
    ∀ (s : Fin 2) (l : Fin d) (k : Fin m) (j : Fin n),
      let layerReal : Fin n → ℂ :=
        fun slot ↦ ((bitStackUnpack bits (⌊(halfVec s slot).re⌋) l : ℤ) : ℂ)
      vecConcatUnpack (lens s l) layerReal k j =
        if hj : j.val < lens s l k then (vecs s l k ⟨j.val, hj⟩ : ℂ) else 0 := by
  intro packed halfVec s l k j layerReal
  have hconcat_lt : ∀ (s' : Fin 2) (l' : Fin d) (slot : Fin n),
      vecConcatPack (lens s' l') (vecs s' l') slot < 2 ^ bits l' :=
    fun s' l' slot ↦
      vecConcatPack_lt (lens s' l') (vecs s' l') (Nat.two_pow_pos (bits l')) (hbound s' l') slot
  have hlayer : layerReal =
      vecConcatPack (lens s l) (fun k' idx ↦ (vecs s l k' idx : ℂ)) := by
    ext slot
    dsimp only [layerReal]
    have hre : (halfVec s slot).re =
        (bitStackPack bits (fun l' ↦ vecConcatPack (lens s l') (vecs s l') slot) : ℝ) := by
      refine Fin.cases ?_ ?_ s
      · dsimp only [halfVec, packed, combineBitStackPack]
        rw [Fin.cases_zero, imgConcatUnpackRe_pack, ite_eq_left slot.isLt]
        simp
      · intro s'
        have hs' : s' = 0 := Subsingleton.elim s' 0
        subst hs'
        dsimp only [halfVec, packed, combineBitStackPack]
        rw [Fin.cases_succ, imgConcatUnpackIm_pack, ite_eq_left slot.isLt]
        simp
    rw [hre, Int.floor_natCast,
      bitStackUnpack_bitStackPack bits (fun l' ↦ vecConcatPack (lens s l') (vecs s l') slot)
        (fun l' ↦ hconcat_lt s l' slot) l]
    simp only [Int.cast_natCast]
    exact vecConcatPack_map (Nat.castAddMonoidHom ℂ) (lens s l) (vecs s l) slot
  rw [hlayer]
  exact vecConcatUnpack_vecConcatPack (lens s l) (fun k' idx ↦ (vecs s l k' idx : ℂ))
    (hfit s l) k j

end Papers.arxiv_2512_19951
