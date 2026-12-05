module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.LLPYDualBasis

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-!
# Constructive Polynomial-Time `k = 2` Linear-Algebraic Dual Decoder (Section 5)

This module defines the explicit `k = 2` Guruswami linear-algebraic folded Reed–Solomon dual
decoder `llpyDualDecode` for `dualBitCode n` and certifies `ComputableInPolyTime`. Algebraic
soundness and exact unique-decoding correctness up to fractional block-Hamming radius `13 / 25`
are proved in `Papers.arxiv_2504_19470.LLPYDecoderSpec`.

## Main definitions

* `Papers.arxiv_2504_19470.LLPY.llpyBlockDist`: block-Hamming distance on `llpyWordBits n`-bit
  strings partitioned into `n` blocks of `llpyBlockBits n` bits.
* `Papers.arxiv_2504_19470.LLPY.llpyDualDecode`: explicit polynomial-time `k = 2` Guruswami
  linear-algebraic decoder for `dualBitCode n`.

## Main results

* `Papers.arxiv_2504_19470.LLPY.computableInPolyTime_llpyDualDecode`: polynomial-time
  certificate for `llpyDualDecode`.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Turing.MultiTapeTM

/-! ### 1. List Index Lookup and Section 5 `k = 2` Interpolation Dimensions -/

/-- First index of `x` in `l`, computed via a single bounded `foldl`. -/
@[expose] def findPos (l : List ℕ) (x : ℕ) : Option ℕ :=
  (l.foldl (fun (st : ℕ × Option ℕ) v =>
    (st.1 + 1, match st.2 with
      | some r => some r
      | none => if v = x then some st.1 else none)) (0, none)).2

private theorem findPos_foldl_some (l : List ℕ) (x idx r : ℕ) :
    (l.foldl (fun (st : ℕ × Option ℕ) v =>
      (st.1 + 1, match st.2 with
        | some r => some r
        | none => if v = x then some st.1 else none)) (idx, some r)).2 = some r := by
  induction l generalizing idx with
  | nil => rfl
  | cons a l ih => exact ih (idx + 1)

theorem findPos_eq_none_iff (l : List ℕ) (x : ℕ) : findPos l x = none ↔ x ∉ l := by
  unfold findPos
  suffices ∀ (idx : ℕ),
      (l.foldl (fun (st : ℕ × Option ℕ) v =>
        (st.1 + 1, match st.2 with
          | some r => some r
          | none => if v = x then some st.1 else none)) (idx, none)).2 = none ↔ x ∉ l from
    this 0
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro idx
    simp only [List.foldl_cons, List.mem_cons, not_or]
    by_cases hax : a = x
    · rw [ite_eq_left hax, findPos_foldl_some]
      simp [hax.symm]
    · rw [ite_eq_right hax, ih (idx + 1)]
      simp [Ne.symm hax]

theorem findPos_eq_some_of_getElem {l : List ℕ} (hnd : l.Nodup) {r : ℕ} (hr : r < l.length) :
    findPos l l[r] = some r := by
  unfold findPos
  suffices ∀ (xs : List ℕ) (idx r : ℕ) (hr : r < xs.length), xs.Nodup →
      (xs.foldl (fun (st : ℕ × Option ℕ) v =>
        (st.1 + 1, match st.2 with
          | some r => some r
          | none => if v = xs[r] then some st.1 else none)) (idx, none)).2 = some (idx + r) by
    simpa using this l 0 r hr hnd
  intro xs
  induction xs with
  | nil => intro _ _ hr; simp at hr
  | cons a xs ih =>
    intro idx r hr hnd'
    rw [List.nodup_cons] at hnd'
    cases r with
    | zero =>
      simp only [List.foldl_cons, List.getElem_cons_zero, ↓reduceIte, add_zero]
      exact findPos_foldl_some xs a (idx + 1) idx
    | succ r =>
      simp only [List.foldl_cons, List.getElem_cons_succ]
      have hne : a ≠ xs[r]'(by simpa using hr) := fun h => hnd'.1 (h ▸ List.getElem_mem _)
      rw [ite_eq_right hne]
      have h1 := ih (idx + 1) r (by simpa using hr) hnd'.2
      simpa [add_assoc, add_comm 1 r] using h1

theorem findPos_eq_some_iff {l : List ℕ} (hnd : l.Nodup) {x r : ℕ} :
    findPos l x = some r ↔ ∃ hr : r < l.length, l[r] = x := by
  constructor
  · intro h
    have hmem : x ∈ l := by
      by_contra hnot
      rw [(findPos_eq_none_iff l x).mpr hnot] at h
      simp at h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have heq := findPos_eq_some_of_getElem hnd hi
    rw [heq] at h
    obtain rfl := Option.some.inj h
    exact ⟨hi, rfl⟩
  · rintro ⟨hr, rfl⟩
    exact findPos_eq_some_of_getElem hnd hr

/-- Interpolation degree parameter `D₁` for `k = 2` dual FRS decoding. -/
@[expose] def llpyIntD1 (n : ℕ) : ℕ :=
  ((llpyM n - 1) * n - llpyDualK n + 1) / 3 + 1
theorem llpyIntD1_eq (n : ℕ) : llpyIntD1 n = ((llpyM n - 1) * n - llpyDualK n + 1) / 3 + 1 := rfl

/-- Interpolation degree parameter `D₀ = D₁ + K_⊥ - 1` for `k = 2` dual FRS decoding. -/
@[expose] def llpyIntD0 (n : ℕ) : ℕ :=
  llpyIntD1 n + llpyDualK n - 1
theorem llpyIntD0_eq (n : ℕ) : llpyIntD0 n = llpyIntD1 n + llpyDualK n - 1 := rfl

/-- Number of interpolation equations `n * (m - 1)`. -/
@[expose] def llpyIntRows (n : ℕ) : ℕ :=
  n * (llpyM n - 1)
theorem llpyIntRows_eq (n : ℕ) : llpyIntRows n = n * (llpyM n - 1) := rfl

/-- Number of interpolation unknowns `D₀ + 2 * D₁`. -/
@[expose] def llpyIntCols (n : ℕ) : ℕ :=
  llpyIntD0 n + 2 * llpyIntD1 n

theorem llpyIntRows_lt_llpyIntCols {n : ℕ} (hn : 1 ≤ n) :
    llpyIntRows n < llpyIntCols n := by
  have hm := llpyM_ge n
  have hKb := llpyK_bounds hn
  have hKlt : llpyDualK n < (llpyM n - 1) * n := by
    have : 5 * llpyDualK n ≤ llpyM n * n := hKb.2.2.1
    have hadd : (llpyM n - 1) * n + n = llpyM n * n := by
      have hm1 : llpyM n - 1 + 1 = llpyM n := by omega
      nlinarith
    have hle : 11 * n ≤ (llpyM n - 1) * n := Nat.mul_le_mul_right n (by omega)
    omega
  set M := (llpyM n - 1) * n - llpyDualK n
  have hdiv : M + 1 < 3 * ((M + 1) / 3 + 1) := Nat.lt_mul_div_succ (M + 1) (by omega)
  have hMK : M + llpyDualK n = (llpyM n - 1) * n := Nat.sub_add_cancel hKlt.le
  unfold llpyIntRows llpyIntCols llpyIntD0 llpyIntD1
  have hcomm : n * (llpyM n - 1) = (llpyM n - 1) * n := mul_comm _ _
  omega

/-! ### 2. Computable `k = 2` Dual Decoder Pipeline -/

/-- Step 1: convert flat trace-dual received word `e` to unscaled `n × m` field matrix over
`llpyField n` (flat length `n * llpyM n * llpyT n`). -/
@[expose] def llpyUnscaleWord (n : ℕ) (e : List Bool) : List Bool :=
  let m := llpyM n
  let t := llpyT n
  let p := llpyIrredBits n
  matBuild n m fun i j =>
    gf2FieldMul p (llpyDualUnscaleBits n (i * m + j)) (llpyDualToPowerBits n (matSlice e m t i j))

/-- Step 2a: build the `llpyIntRows n × llpyIntCols n` `k = 2` interpolation matrix over
`llpyField n`. -/
@[expose] def llpyInterpMat (n : ℕ) (gFlat : List Bool) : List Bool :=
  let m := llpyM n
  let t := llpyT n
  let p := llpyIrredBits n
  let D₀ := llpyIntD0 n
  let D₁ := llpyIntD1 n
  let R := llpyIntRows n
  let C := llpyIntCols n
  matBuild R C fun row col =>
    let i := row / (m - 1)
    let j := row % (m - 1)
    let idx := i * m + j
    if col < D₀ then llpyGenPowBits n (idx * col)
    else if col < D₀ + D₁ then
      gf2FieldMul p (llpyGenPowBits n (idx * (col - D₀))) (matSlice gFlat m t i j)
    else
      gf2FieldMul p (llpyGenPowBits n (idx * (col - (D₀ + D₁)))) (matSlice gFlat m t i (j + 1))

/-- Step 2b: solve the homogeneous `k = 2` interpolation system via `bitsRref`, returning the flat
nonzero kernel vector `(A₀, A_0, A_1)` of length `llpyIntCols n * llpyT n`. -/
@[expose] def llpyInterpSol (n : ℕ) (gFlat : List Bool) : List Bool :=
  let t := llpyT n
  let p := llpyIrredBits n
  let R := llpyIntRows n
  let C := llpyIntCols n
  let res := bitsRref p R C C (llpyInterpMat n gFlat)
  let cStar := ((List.range C).find? fun c => !(findPos res.2 c).isSome).getD 0
  (List.range C).flatMap fun c =>
    if c = cStar then gf2One t
    else match findPos res.2 c with
    | some r => matSlice res.1 C t r cStar
    | none => gf2Zero t

theorem llpyInterpSol_eq (n : ℕ) (gFlat : List Bool) :
    llpyInterpSol n gFlat =
      (let t := llpyT n
      let p := llpyIrredBits n
      let R := llpyIntRows n
      let C := llpyIntCols n
      let res := bitsRref p R C C (llpyInterpMat n gFlat)
      let cStar := ((List.range C).find? fun c => !(findPos res.2 c).isSome).getD 0
      (List.range C).flatMap fun c =>
        if c = cStar then gf2One t
        else match findPos res.2 c with
        | some r => matSlice res.1 C t r cStar
        | none => gf2Zero t) := rfl

/-- Step 3a: build the `D₀ × (K_⊥ + 1)` augmented system `[B | A₀]` for
`A_0(X) f(X) + A_1(X) f(γ X) = A₀(X)` in characteristic `2`. -/
@[expose] def llpyRecMat (n : ℕ) (sol : List Bool) : List Bool :=
  let t := llpyT n
  let p := llpyIrredBits n
  let K := llpyDualK n
  let D₀ := llpyIntD0 n
  let D₁ := llpyIntD1 n
  matBuild D₀ (K + 1) fun r c =>
    if c < K then
      if c ≤ r ∧ r - c < D₁ then
        gf2Add (matSlice sol 1 t (D₀ + (r - c)) 0)
          (gf2FieldMul p (matSlice sol 1 t (D₀ + D₁ + (r - c)) 0) (llpyGenPowBits n c))
      else gf2Zero t
    else matSlice sol 1 t r 0

/-- Step 3b: solve `[B | A₀]` via `bitsRref`, returning `(f₀, h)` (each flat length `K_⊥ * t`)
generating the `≤ 1`-dimensional affine solution space `f₀ + α • h`. -/
@[expose] def llpyRecAffine (n : ℕ) (sol : List Bool) : List Bool × List Bool :=
  let t := llpyT n
  let p := llpyIrredBits n
  let K := llpyDualK n
  let D₀ := llpyIntD0 n
  let res := bitsRref p D₀ (K + 1) K (llpyRecMat n sol)
  let f0 := (List.range K).flatMap fun c =>
    match findPos res.2 c with
    | some r => matSlice res.1 (K + 1) t r K
    | none => gf2Zero t
  let h := match (List.range K).find? fun c => !(findPos res.2 c).isSome with
    | none => gf2Zero (K * t)
    | some c0 => (List.range K).flatMap fun c =>
        if c = c0 then gf2One t
        else match findPos res.2 c with
        | some r => matSlice res.1 (K + 1) t r c0
        | none => gf2Zero t
  (f0, h)

theorem llpyRecAffine_eq (n : ℕ) (sol : List Bool) :
    llpyRecAffine n sol =
      (let t := llpyT n
      let p := llpyIrredBits n
      let K := llpyDualK n
      let D₀ := llpyIntD0 n
      let res := bitsRref p D₀ (K + 1) K (llpyRecMat n sol)
      let f0 := (List.range K).flatMap fun c =>
        match findPos res.2 c with
        | some r => matSlice res.1 (K + 1) t r K
        | none => gf2Zero t
      let h := match (List.range K).find? fun c => !(findPos res.2 c).isSome with
        | none => gf2Zero (K * t)
        | some c0 => (List.range K).flatMap fun c =>
            if c = c0 then gf2One t
            else match findPos res.2 c with
            | some r => matSlice res.1 (K + 1) t r c0
            | none => gf2Zero t
      (f0, h)) := rfl

/-- Step 4a: encode a flat coefficient vector `fFlat` (`K_⊥ * t` bits) into its `dualBitCode n`
bit-string of length `llpyWordBits n`. -/
@[expose] def llpyEncodeDualPoly (n : ℕ) (fFlat : List Bool) : List Bool :=
  let t := llpyT n
  let m := llpyM n
  let K := llpyDualK n
  let p := llpyIrredBits n
  (List.range (n * m)).flatMap fun q =>
    let ev := (List.range K).foldl (fun acc d =>
      gf2Add acc (gf2FieldMul p (matSlice fFlat 1 t d 0) (llpyGenPowBits n (q * d)))) (gf2Zero t)
    gf2PowerToDualBits p (gf2FieldMul p (llpyDualScaleBits n q) ev)

theorem llpyEncodeDualPoly_eq (n : ℕ) (fFlat : List Bool) :
    llpyEncodeDualPoly n fFlat =
      (let t := llpyT n
      let m := llpyM n
      let K := llpyDualK n
      let p := llpyIrredBits n
      (List.range (n * m)).flatMap fun q =>
        let ev := (List.range K).foldl (fun acc d =>
          gf2Add acc (gf2FieldMul p (matSlice fFlat 1 t d 0) (llpyGenPowBits n (q * d))))
          (gf2Zero t)
        gf2PowerToDualBits p (gf2FieldMul p (llpyDualScaleBits n q) ev)) := rfl

/-- Step 4b: block-Hamming distance between two `llpyWordBits n`-bit strings (`n` blocks of
`llpyBlockBits n` bits). -/
@[expose] def llpyBlockDist (n : ℕ) (w1 w2 : List Bool) : ℕ :=
  let L := llpyBlockBits n
  (List.range n).foldl
    (fun acc i => if matSlice w1 1 L i 0 == matSlice w2 1 L i 0 then acc else acc + 1) 0

theorem llpyBlockDist_eq (n : ℕ) (w1 w2 : List Bool) :
    llpyBlockDist n w1 w2 =
      (List.range n).foldl
        (fun acc i => if matSlice w1 1 (llpyBlockBits n) i 0 ==
          matSlice w2 1 (llpyBlockBits n) i 0 then acc else acc + 1) 0 := rfl

/-- Constructive candidate word `cand(idx)` for scalar `α = bitsOfNat t idx`. -/
@[expose] def llpyCandWord (n : ℕ) (fh : List Bool × List Bool) (idx : ℕ) : List Bool :=
  let t := llpyT n
  let K := llpyDualK n
  let p := llpyIrredBits n
  let α := bitsOfNat t idx
  let fFlat := (List.range K).flatMap fun d =>
    gf2Add (matSlice fh.1 1 t d 0) (gf2FieldMul p α (matSlice fh.2 1 t d 0))
  llpyEncodeDualPoly n fFlat

theorem llpyCandWord_eq (n : ℕ) (fh : List Bool × List Bool) (idx : ℕ) :
    llpyCandWord n fh idx =
      llpyEncodeDualPoly n ((List.range (llpyDualK n)).flatMap fun d =>
        gf2Add (matSlice fh.1 1 (llpyT n) d 0)
          (gf2FieldMul (llpyIrredBits n) (bitsOfNat (llpyT n) idx)
            (matSlice fh.2 1 (llpyT n) d 0))) := rfl

/-- **Constructive polynomial-time `k = 2` dual list decoder for `dualBitCode n`**: returns the
first candidate in the `≤ 1`-dimensional affine solution space within fractional block-Hamming
distance `< 13 / 25` from `e` (or the all-zero word if none exists). -/
@[expose] def llpyDualDecode (n : ℕ) (e : List Bool) : List Bool :=
  if n = 0 then []
  else
    let q := llpyQ n
    let gFlat := llpyUnscaleWord n e
    let sol := llpyInterpSol n gFlat
    let fh := llpyRecAffine n sol
    match (List.range q).find? fun idx =>
        decide (25 * llpyBlockDist n (llpyCandWord n fh idx) e < 13 * n) with
    | some idx => llpyCandWord n fh idx
    | none => List.replicate (llpyWordBits n) false

theorem llpyDualDecode_eq (n : ℕ) (e : List Bool) :
    llpyDualDecode n e =
      (if n = 0 then []
      else
        let fh := llpyRecAffine n (llpyInterpSol n (llpyUnscaleWord n e))
        match (List.range (llpyQ n)).find? fun idx =>
            decide (25 * llpyBlockDist n (llpyCandWord n fh idx) e < 13 * n) with
        | some idx => llpyCandWord n fh idx
        | none => List.replicate (llpyWordBits n) false) := rfl

/-- Convert a binary vector `v : Fin N → ZMod 2` to its `List Bool` of length `N`. -/
@[expose] def bitsOfVec {N : ℕ} (v : Fin N → ZMod 2) : List Bool :=
  (List.range N).map fun k => if h : k < N then z2ToBit (v ⟨k, h⟩) else false

theorem bitsOfVec_eq {N : ℕ} (v : Fin N → ZMod 2) :
    bitsOfVec v = (List.range N).map fun k => if h : k < N then z2ToBit (v ⟨k, h⟩) else false :=
  rfl

/-- Convert a `List Bool` to a binary vector `Fin N → ZMod 2`. -/
@[expose] def vecOfBits (N : ℕ) (e : List Bool) : Fin N → ZMod 2 :=
  fun k => bitToZ2 (e.getD k.1 false)

theorem vecOfBits_apply (N : ℕ) (e : List Bool) (k : Fin N) :
    vecOfBits N e k = bitToZ2 (e.getD k.1 false) := rfl

theorem length_bitsOfVec {N : ℕ} (v : Fin N → ZMod 2) : (bitsOfVec v).length = N := by
  simp [bitsOfVec]

theorem vecOfBits_bitsOfVec {N : ℕ} (v : Fin N → ZMod 2) : vecOfBits N (bitsOfVec v) = v := by
  ext k
  simp [vecOfBits, bitsOfVec, List.getD_eq_getElem?_getD, k.2]

theorem bitsOfVec_vecOfBits {N : ℕ} {e : List Bool} (he : e.length = N) :
    bitsOfVec (vecOfBits N e) = e := by
  refine List.ext_getElem (by rw [length_bitsOfVec, he]) fun k hk1 hk2 => ?_
  have hkn : k < N := he ▸ hk2
  simp [bitsOfVec, vecOfBits, hkn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]


/-! ### 4. Polynomial-Time Certificates for `llpyDualDecode` -/

private def findPosBoolStep (q : List ℕ × ℕ) (st : ℕ × Bool) (v : ℕ) : ℕ × Bool :=
  if st.2 then st else if v = q.2 then (st.1, true) else (st.1 + 1, false)

private theorem findPosBoolStep_true (l : List ℕ) (q : List ℕ × ℕ) (k : ℕ) :
    l.foldl (findPosBoolStep q) (k, true) = (k, true) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

private theorem findPos_eq_boolFold (l : List ℕ) (x : ℕ) :
    findPos l x =
      let r := l.foldl (findPosBoolStep (l, x)) (0, false)
      if r.2 then some r.1 else none := by
  unfold findPos
  suffices ∀ (xs : List ℕ) (k : ℕ),
      (xs.foldl (fun (st : ℕ × Option ℕ) v =>
        (st.1 + 1, match st.2 with
          | some r => some r
          | none => if v = x then some st.1 else none)) (k, none)).2 =
      (let r := xs.foldl (findPosBoolStep (l, x)) (k, false)
       if r.2 then some r.1 else none) from this l 0
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons a xs ih =>
    intro k
    simp only [List.foldl_cons, findPosBoolStep, Bool.false_eq_true, ↓reduceIte]
    by_cases hax : a = x
    · rw [ite_eq_left hax, ite_eq_left hax, findPos_foldl_some, findPosBoolStep_true]
      rfl
    · rw [ite_eq_right hax, ite_eq_right hax]
      exact ih (k + 1)

theorem computableInPolyTime_findPos :
    ComputableInPolyTime (fun q : List ℕ × ℕ => findPos q.1 q.2)
      (encPair (encList encUnary) encUnary) (encOption encUnary) := by
  let encQ := encPair (encList encUnary) encUnary
  let encSt := encPair encUnary encBool
  let encS := encPair (encPair encQ encSt) encUnary
  have hstep : ComputableInPolyTime
      (fun s : ((List ℕ × ℕ) × (ℕ × Bool)) × ℕ => findPosBoolStep s.1.1 s.1.2 s.2)
      encS encSt := by
    have hs1 := ComputableInPolyTime.fst (encPair encQ encSt) encUnary
    have hv := ComputableInPolyTime.snd (encPair encQ encSt) encUnary
    have hpar := (ComputableInPolyTime.fst encQ encSt).comp hs1
    have hst := (ComputableInPolyTime.snd encQ encSt).comp hs1
    have hx := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp hpar
    have hidx := (ComputableInPolyTime.fst encUnary encBool).comp hst
    have hflg := (ComputableInPolyTime.snd encUnary encBool).comp hst
    have hidx1 := ComputableInPolyTime.unary_add.comp
      (hidx.prod (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 1))
    have heq := hv.decide_eq' hx
    have hfound := hidx.prod (ComputableInPolyTime.const (encIn := encS) (encOut := encBool) true)
    have hnext := hidx1.prod (ComputableInPolyTime.const (encIn := encS) (encOut := encBool) false)
    exact (hflg.ite' hst (heq.ite' hfound hnext)).of_enc_eq fun _ =>
      congrArg encSt (by simp only [Function.comp_def, decide_eq_true_eq, findPosBoolStep])
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encQ) (encP := encQ) (encA := encUnary) (encL := encList encUnary) (encB := encSt)
    (par := fun q => q) (list := fun q => q.1) (init := fun _ => (0, false))
    (step := findPosBoolStep)
    ComputableInPolyTime.id' (ComputableInPolyTime.fst (encList encUnary) encUnary)
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encSt) (0, false)) hstep
    (growth := fun _ => 2)
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 2).polyBounded
    (fun q st v _ => by
      simp only [encSt, findPosBoolStep, length_encPair, encUnary_apply, encBool_apply,
        List.length_replicate, List.length_singleton]
      split_ifs <;> omega)
  have hpos := (ComputableInPolyTime.fst encUnary encBool).comp hfold
  have hflg := (ComputableInPolyTime.snd encUnary encBool).comp hfold
  exact (hflg.ite' ((ComputableInPolyTime.optionSome encUnary).comp hpos)
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encOption encUnary) none)).of_enc_eq
    fun q => congrArg (encOption encUnary) (by
      rw [findPos_eq_boolFold]
      simp only [Function.comp_def])

theorem computableInPolyTime_llpyIntD1 : ComputableInPolyTime llpyIntD1 encUnary encUnary := by
  have hm := computableInPolyTime_llpyM
  have hdK := computableInPolyTime_llpyDualK
  unfold llpyIntD1; fun_prop

theorem computableInPolyTime_llpyIntD0 : ComputableInPolyTime llpyIntD0 encUnary encUnary := by
  have h1 := computableInPolyTime_llpyIntD1
  have hdK := computableInPolyTime_llpyDualK
  unfold llpyIntD0; fun_prop

theorem computableInPolyTime_llpyIntRows : ComputableInPolyTime llpyIntRows encUnary encUnary := by
  have hm := computableInPolyTime_llpyM
  unfold llpyIntRows; fun_prop

theorem computableInPolyTime_llpyIntCols : ComputableInPolyTime llpyIntCols encUnary encUnary := by
  have h0 := computableInPolyTime_llpyIntD0
  have h1 := computableInPolyTime_llpyIntD1
  unfold llpyIntCols; fun_prop

theorem computableInPolyTime_llpyUnscaleWord :
    ComputableInPolyTime (fun q : ℕ × List Bool => llpyUnscaleWord q.1 q.2)
      (encPair encUnary encBits) encBits := by
  unfold llpyUnscaleWord; simp only [matBuild_eq]
  let encQ := encPair encUnary encBits
  let encQI := encPair encQ encUnary
  let encQIJ := encPair encQI encUnary
  have hcell : ComputableInPolyTime
      (fun s : ((ℕ × List Bool) × ℕ) × ℕ =>
        gf2FieldMul (llpyIrredBits s.1.1.1)
          (llpyDualUnscaleBits s.1.1.1 (s.1.2 * llpyM s.1.1.1 + s.2))
          (llpyDualToPowerBits s.1.1.1
            (matSlice s.1.1.2 (llpyM s.1.1.1) (llpyT s.1.1.1) s.1.2 s.2)))
      encQIJ (encList encBool) := by
    have hs1 := ComputableInPolyTime.fst encQI encUnary
    have hj := ComputableInPolyTime.snd encQI encUnary
    have hq := (ComputableInPolyTime.fst encQ encUnary).comp hs1
    have hi := (ComputableInPolyTime.snd encQ encUnary).comp hs1
    have hn := (ComputableInPolyTime.fst encUnary encBits).comp hq
    have he := (ComputableInPolyTime.snd encUnary encBits).comp hq
    have hm := computableInPolyTime_llpyM.comp hn
    have ht := computableInPolyTime_llpyT.comp hn
    have hp := computableInPolyTime_llpyIrredBits.comp hn
    have hidx : ComputableInPolyTime (fun s : ((ℕ × List Bool) × ℕ) × ℕ =>
        s.1.2 * llpyM s.1.1.1 + s.2) encQIJ encUnary :=
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp (hi.prod hm)).prod hj)).of_enc_eq
        fun _ => congrArg encUnary (by simp only [Function.comp_def])
    have hunsc := computableInPolyTime_llpyDualUnscaleBits.comp (hn.prod hidx)
    have hsl := computableInPolyTime_matSlice he hm ht hi hj
    have hd2p := computableInPolyTime_llpyDualToPowerBits.comp (hn.prod hsl)
    have hmul := computableInPolyTime_gf2FieldMul.comp (hp.prod (hunsc.prod hd2p))
    exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hmul).of_enc_eq fun _ =>
      congrArg (encList encBool) (by simp only [Function.comp_def])
  have hmQI := computableInPolyTime_llpyM.comp
    ((ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst encQ encUnary))
  have hrow := ComputableInPolyTime.flatMapWith hcell ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hmQI)
  exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.flatMapWith hrow ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encBits)))).of_enc_eq
    fun _ => congrArg encBits (by simp only [Function.comp_def])

private def llpyInterpCell (s : ((ℕ × List Bool) × ℕ) × ℕ) : List Bool :=
  let n := s.1.1.1
  let m := llpyM n
  let t := llpyT n
  let p := llpyIrredBits n
  let D₀ := llpyIntD0 n
  let D₁ := llpyIntD1 n
  let i := s.1.2 / (m - 1)
  let j := s.1.2 % (m - 1)
  let idx := i * m + j
  if s.2 < D₀ then llpyGenPowBits n (idx * s.2)
  else if s.2 < D₀ + D₁ then
    gf2FieldMul p (llpyGenPowBits n (idx * (s.2 - D₀))) (matSlice s.1.1.2 m t i j)
  else
    gf2FieldMul p (llpyGenPowBits n (idx * (s.2 - (D₀ + D₁)))) (matSlice s.1.1.2 m t i (j + 1))

theorem computableInPolyTime_llpyInterpMat :
    ComputableInPolyTime (fun q : ℕ × List Bool => llpyInterpMat q.1 q.2)
      (encPair encUnary encBits) encBits := by
  unfold llpyInterpMat; simp only [matBuild_eq]
  let encQ := encPair encUnary encBits
  let encQR := encPair encQ encUnary
  let encQRC := encPair encQR encUnary
  have hcell : ComputableInPolyTime llpyInterpCell encQRC (encList encBool) := by
    have hs1 := ComputableInPolyTime.fst encQR encUnary
    have hc := ComputableInPolyTime.snd encQR encUnary
    have hq := (ComputableInPolyTime.fst encQ encUnary).comp hs1
    have hrow := (ComputableInPolyTime.snd encQ encUnary).comp hs1
    have hn := (ComputableInPolyTime.fst encUnary encBits).comp hq
    have hg := (ComputableInPolyTime.snd encUnary encBits).comp hq
    have hm := computableInPolyTime_llpyM.comp hn
    have ht := computableInPolyTime_llpyT.comp hn
    have hp := computableInPolyTime_llpyIrredBits.comp hn
    have hD0 := computableInPolyTime_llpyIntD0.comp hn
    have hD1 := computableInPolyTime_llpyIntD1.comp hn
    have hm1 := ComputableInPolyTime.unary_sub.comp
      (hm.prod (ComputableInPolyTime.const (encIn := encQRC) (encOut := encUnary) 1))
    have hi := ComputableInPolyTime.unary_div.comp (hrow.prod hm1)
    have hj := ComputableInPolyTime.unary_mod.comp (hrow.prod hm1)
    have hj1 := ComputableInPolyTime.unary_add.comp
      (hj.prod (ComputableInPolyTime.const (encIn := encQRC) (encOut := encUnary) 1))
    have hidx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (hi.prod hm)).prod hj)
    have hD01 := ComputableInPolyTime.unary_add.comp (hD0.prod hD1)
    have he0 := ComputableInPolyTime.unary_mul.comp (hidx.prod hc)
    have he1 := ComputableInPolyTime.unary_mul.comp
      (hidx.prod (ComputableInPolyTime.unary_sub.comp (hc.prod hD0)))
    have he2 := ComputableInPolyTime.unary_mul.comp
      (hidx.prod (ComputableInPolyTime.unary_sub.comp (hc.prod hD01)))
    have hb0 := computableInPolyTime_llpyGenPowBits.comp (hn.prod he0)
    have hb1 := computableInPolyTime_gf2FieldMul.comp
      (hp.prod ((computableInPolyTime_llpyGenPowBits.comp (hn.prod he1)).prod
        (computableInPolyTime_matSlice hg hm ht hi hj)))
    have hb2 := computableInPolyTime_gf2FieldMul.comp
      (hp.prod ((computableInPolyTime_llpyGenPowBits.comp (hn.prod he2)).prod
        (computableInPolyTime_matSlice hg hm ht hi hj1)))
    have hlt0 := ComputableInPolyTime.unary_lt.comp (hc.prod hD0)
    have hlt1 := ComputableInPolyTime.unary_lt.comp (hc.prod hD01)
    have hbits : ComputableInPolyTime llpyInterpCell encQRC encBits :=
      (hlt0.ite' hb0 (hlt1.ite' hb1 hb2)).of_enc_eq fun _ =>
        congrArg encBits (by simp only [Function.comp_def, decide_eq_true_eq, llpyInterpCell])
    exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hbits
  have hCQR := computableInPolyTime_llpyIntCols.comp
    ((ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst encQ encUnary))
  have hRQ := computableInPolyTime_llpyIntRows.comp (ComputableInPolyTime.fst encUnary encBits)
  have hrow := ComputableInPolyTime.flatMapWith hcell ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hCQR)
  exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.flatMapWith hrow ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hRQ))).of_enc_eq fun _ =>
    congrArg encBits (by simp only [Function.comp_def]; rfl)

private def llpyInterpSolItem (s : (ℕ × ((List Bool × List ℕ) × ℕ)) × ℕ) : List Bool :=
  if s.2 = s.1.2.2 then gf2One (llpyT s.1.1)
  else match findPos s.1.2.1.2 s.2 with
  | some r => matSlice s.1.2.1.1 (llpyIntCols s.1.1) (llpyT s.1.1) r s.1.2.2
  | none => gf2Zero (llpyT s.1.1)

theorem computableInPolyTime_llpyInterpSol :
    ComputableInPolyTime (fun q : ℕ × List Bool => llpyInterpSol q.1 q.2)
      (encPair encUnary encBits) encBits := by
  unfold llpyInterpSol
  let encQ := encPair encUnary encBits
  have hn := ComputableInPolyTime.fst encUnary encBits
  have hp := computableInPolyTime_llpyIrredBits.comp hn
  have hR := computableInPolyTime_llpyIntRows.comp hn
  have hC := computableInPolyTime_llpyIntCols.comp hn
  have hres := computableInPolyTime_bitsRref.comp
    ((((hp.prod (hR.prod hC)).prod hC)).prod computableInPolyTime_llpyInterpMat)
  have hpivs := (ComputableInPolyTime.snd encBits (encList encUnary)).comp hres
  have hfreePred : ComputableInPolyTime
      (fun s : (ℕ × List Bool) × ℕ =>
        !(findPos (bitsRref (llpyIrredBits s.1.1) (llpyIntRows s.1.1) (llpyIntCols s.1.1)
          (llpyIntCols s.1.1) (llpyInterpMat s.1.1 s.1.2)).2 s.2).isSome)
      (encPair encQ encUnary) encBool := by
    have hfp := computableInPolyTime_findPos.comp
      ((hpivs.comp (ComputableInPolyTime.fst encQ encUnary)).prod
        (ComputableInPolyTime.snd encQ encUnary))
    exact (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.optionIsSome hfp)).of_enc_eq fun _ =>
      congrArg encBool (by simp only [Function.comp_def])
  have hcStarOpt := computableInPolyTime_findFirst_range hC hfreePred
  have hcStar : ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        ((List.range (llpyIntCols q.1)).find? fun c =>
          !(findPos (bitsRref (llpyIrredBits q.1) (llpyIntRows q.1) (llpyIntCols q.1)
            (llpyIntCols q.1) (llpyInterpMat q.1 q.2)).2 c).isSome).getD 0)
      encQ encUnary :=
    (ComputableInPolyTime.optionElimWithInput
      (encA := encQ) (encB := encUnary) (encC := encUnary)
      (body := fun _ r => r) hcStarOpt
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 0)
      (ComputableInPolyTime.snd encQ encUnary)).of_enc_eq fun q =>
      congrArg encUnary (by
        dsimp only [Function.comp_def]
        cases (List.range (llpyIntCols q.1)).find? _ <;> rfl)
  let encPar := encPair encUnary (encPair (encPair encBits (encList encUnary)) encUnary)
  have hpar := hn.prod (hres.prod hcStar)
  have hitem :
      ComputableInPolyTime llpyInterpSolItem (encPair encPar encUnary) (encList encBool) := by
    let encS := encPair encPar encUnary
    have hs1 := ComputableInPolyTime.fst encPar encUnary
    have hc := ComputableInPolyTime.snd encPar encUnary
    have hn' := (ComputableInPolyTime.fst encUnary _).comp hs1
    have hr := (ComputableInPolyTime.snd encUnary _).comp hs1
    have hres' := (ComputableInPolyTime.fst (encPair encBits (encList encUnary)) encUnary).comp hr
    have hM' := (ComputableInPolyTime.fst encBits (encList encUnary)).comp hres'
    have hp' := (ComputableInPolyTime.snd encBits (encList encUnary)).comp hres'
    have hcS' := (ComputableInPolyTime.snd (encPair encBits (encList encUnary)) encUnary).comp hr
    have ht' := computableInPolyTime_llpyT.comp hn'
    have hC' := computableInPolyTime_llpyIntCols.comp hn'
    have heq := hc.decide_eq' hcS'
    have hone := computableInPolyTime_gf2One.comp ht'
    have hzero : ComputableInPolyTime (fun s : (ℕ × ((List Bool × List ℕ) × ℕ)) × ℕ =>
        gf2Zero (llpyT s.1.1)) encS encBits := by simp only [gf2Zero_eq]; fun_prop
    have hfp := computableInPolyTime_findPos.comp (hp'.prod hc)
    have hsome : ComputableInPolyTime
        (fun p : ((ℕ × ((List Bool × List ℕ) × ℕ)) × ℕ) × ℕ =>
          matSlice p.1.1.2.1.1 (llpyIntCols p.1.1.1) (llpyT p.1.1.1) p.2 p.1.1.2.2)
        (encPair encS encUnary) encBits :=
      (computableInPolyTime_matSlice
        (hM'.comp (ComputableInPolyTime.fst encS encUnary))
        (hC'.comp (ComputableInPolyTime.fst encS encUnary))
        (ht'.comp (ComputableInPolyTime.fst encS encUnary))
        (ComputableInPolyTime.snd encS encUnary)
        (hcS'.comp (ComputableInPolyTime.fst encS encUnary))).of_enc_eq fun _ =>
        congrArg encBits (by simp only [Function.comp_def])
    have hopt := ComputableInPolyTime.optionElimWithInput
      (encA := encS) (encB := encUnary) (encC := encBits)
      (body := fun s r => matSlice s.1.2.1.1 (llpyIntCols s.1.1) (llpyT s.1.1) r s.1.2.2)
      hfp hzero hsome
    exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp
      (heq.ite' hone hopt)).of_enc_eq fun s =>
      congrArg (encList encBool) (by
        simp only [Function.comp_def, decide_eq_true_eq, llpyInterpSolItem]
        split_ifs
        · rfl
        · cases findPos s.1.2.1.2 s.2 <;> rfl)
  exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.flatMapWith hitem hpar (ComputableInPolyTime.range.comp hC))).of_enc_eq
    fun _ => congrArg encBits (by simp only [Function.comp_def]; rfl)

private def llpyRecMatCell (s : ((ℕ × List Bool) × ℕ) × ℕ) : List Bool :=
  let n := s.1.1.1
  let t := llpyT n
  let p := llpyIrredBits n
  let K := llpyDualK n
  let D₀ := llpyIntD0 n
  let D₁ := llpyIntD1 n
  if s.2 < K then
    if s.2 ≤ s.1.2 ∧ s.1.2 - s.2 < D₁ then
      gf2Add (matSlice s.1.1.2 1 t (D₀ + (s.1.2 - s.2)) 0)
        (gf2FieldMul p (matSlice s.1.1.2 1 t (D₀ + D₁ + (s.1.2 - s.2)) 0)
          (llpyGenPowBits n s.2))
    else gf2Zero t
  else matSlice s.1.1.2 1 t s.1.2 0

theorem computableInPolyTime_llpyRecMat :
    ComputableInPolyTime (fun q : ℕ × List Bool => llpyRecMat q.1 q.2)
      (encPair encUnary encBits) encBits := by
  unfold llpyRecMat; simp only [matBuild_eq]
  let encQ := encPair encUnary encBits
  let encQR := encPair encQ encUnary
  let encQRC := encPair encQR encUnary
  have hcell : ComputableInPolyTime llpyRecMatCell encQRC (encList encBool) := by
    have hs1 := ComputableInPolyTime.fst encQR encUnary
    have hc := ComputableInPolyTime.snd encQR encUnary
    have hq := (ComputableInPolyTime.fst encQ encUnary).comp hs1
    have hr := (ComputableInPolyTime.snd encQ encUnary).comp hs1
    have hn := (ComputableInPolyTime.fst encUnary encBits).comp hq
    have hsol := (ComputableInPolyTime.snd encUnary encBits).comp hq
    have ht := computableInPolyTime_llpyT.comp hn
    have hp := computableInPolyTime_llpyIrredBits.comp hn
    have hK := computableInPolyTime_llpyDualK.comp hn
    have hD0 := computableInPolyTime_llpyIntD0.comp hn
    have hD1 := computableInPolyTime_llpyIntD1.comp hn
    have hltK := ComputableInPolyTime.unary_lt.comp (hc.prod hK)
    have hrc := ComputableInPolyTime.unary_sub.comp (hr.prod hc)
    have hcond := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.unary_le.comp (hc.prod hr)).prod
        (ComputableInPolyTime.unary_lt.comp (hrc.prod hD1)))
    have hi0 := ComputableInPolyTime.unary_add.comp (hD0.prod hrc)
    have hi1 := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (hD0.prod hD1)).prod hrc)
    have hs0 := computableInPolyTime_matSlice hsol
      (ComputableInPolyTime.const (encIn := encQRC) (encOut := encUnary) 1) ht hi0
      (ComputableInPolyTime.const (encIn := encQRC) (encOut := encUnary) 0)
    have hs1' := computableInPolyTime_matSlice hsol
      (ComputableInPolyTime.const (encIn := encQRC) (encOut := encUnary) 1) ht hi1
      (ComputableInPolyTime.const (encIn := encQRC) (encOut := encUnary) 0)
    have hsR := computableInPolyTime_matSlice hsol
      (ComputableInPolyTime.const (encIn := encQRC) (encOut := encUnary) 1) ht hr
      (ComputableInPolyTime.const (encIn := encQRC) (encOut := encUnary) 0)
    have hgp := computableInPolyTime_llpyGenPowBits.comp (hn.prod hc)
    have hval := computableInPolyTime_gf2Add.comp
      (hs0.prod (computableInPolyTime_gf2FieldMul.comp (hp.prod (hs1'.prod hgp))))
    have hz : ComputableInPolyTime (fun s : ((ℕ × List Bool) × ℕ) × ℕ => gf2Zero (llpyT s.1.1.1))
        encQRC encBits := by simp only [gf2Zero_eq]; fun_prop
    have hbits : ComputableInPolyTime llpyRecMatCell encQRC encBits :=
      (hltK.ite' (hcond.ite' hval hz) hsR).of_enc_eq fun _ =>
        congrArg encBits (by
          simp only [Function.comp_def, Bool.and_eq_true, decide_eq_true_eq, llpyRecMatCell])
    exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hbits
  have hKQR := computableInPolyTime_llpyDualK.comp
    ((ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst encQ encUnary))
  have hK1QR := ComputableInPolyTime.unary_add.comp
    (hKQR.prod (ComputableInPolyTime.const (encIn := encQR) (encOut := encUnary) 1))
  have hD0Q := computableInPolyTime_llpyIntD0.comp (ComputableInPolyTime.fst encUnary encBits)
  have hrow := ComputableInPolyTime.flatMapWith hcell ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hK1QR)
  exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.flatMapWith hrow ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hD0Q))).of_enc_eq fun _ =>
    congrArg encBits (by simp only [Function.comp_def]; rfl)

private def llpyRecF0Item (s : (ℕ × (List Bool × List ℕ)) × ℕ) : List Bool :=
  match findPos s.1.2.2 s.2 with
  | some r => matSlice s.1.2.1 (llpyDualK s.1.1 + 1) (llpyT s.1.1) r (llpyDualK s.1.1)
  | none => gf2Zero (llpyT s.1.1)

private def llpyRecHItem (s : (ℕ × ((List Bool × List ℕ) × ℕ)) × ℕ) : List Bool :=
  if s.2 = s.1.2.2 then gf2One (llpyT s.1.1)
  else match findPos s.1.2.1.2 s.2 with
  | some r => matSlice s.1.2.1.1 (llpyDualK s.1.1 + 1) (llpyT s.1.1) r s.1.2.2
  | none => gf2Zero (llpyT s.1.1)

private def llpyRecHBranch (q : ℕ × List Bool) (c0 : ℕ) : List Bool :=
  let res := bitsRref (llpyIrredBits q.1) (llpyIntD0 q.1) (llpyDualK q.1 + 1)
    (llpyDualK q.1) (llpyRecMat q.1 q.2)
  (List.range (llpyDualK q.1)).flatMap fun c =>
    if c = c0 then gf2One (llpyT q.1)
    else match findPos res.2 c with
    | some r => matSlice res.1 (llpyDualK q.1 + 1) (llpyT q.1) r c0
    | none => gf2Zero (llpyT q.1)

theorem computableInPolyTime_llpyRecAffine :
    ComputableInPolyTime (fun q : ℕ × List Bool => llpyRecAffine q.1 q.2)
      (encPair encUnary encBits) (encPair encBits encBits) := by
  unfold llpyRecAffine
  let encQ := encPair encUnary encBits
  have hn := ComputableInPolyTime.fst encUnary encBits
  have hp := computableInPolyTime_llpyIrredBits.comp hn
  have hD0 := computableInPolyTime_llpyIntD0.comp hn
  have hK := computableInPolyTime_llpyDualK.comp hn
  have hK1 : ComputableInPolyTime (fun q : ℕ × List Bool => llpyDualK q.1 + 1) encQ encUnary :=
    (ComputableInPolyTime.unary_add.comp
      (hK.prod (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 1))).of_enc_eq
      fun _ => congrArg encUnary (by simp only [Function.comp_def])
  have hres := computableInPolyTime_bitsRref.comp
    ((((hp.prod (hD0.prod hK1)).prod hK)).prod computableInPolyTime_llpyRecMat)
  have hpivs := (ComputableInPolyTime.snd encBits (encList encUnary)).comp hres
  let encPar1 := encPair encUnary (encPair encBits (encList encUnary))
  have hf0_item :
      ComputableInPolyTime llpyRecF0Item (encPair encPar1 encUnary) (encList encBool) := by
    let encS := encPair encPar1 encUnary
    have hs1 := ComputableInPolyTime.fst encPar1 encUnary
    have hc := ComputableInPolyTime.snd encPar1 encUnary
    have hn' := (ComputableInPolyTime.fst encUnary _).comp hs1
    have hres' := (ComputableInPolyTime.snd encUnary _).comp hs1
    have hM' := (ComputableInPolyTime.fst encBits (encList encUnary)).comp hres'
    have hp' := (ComputableInPolyTime.snd encBits (encList encUnary)).comp hres'
    have ht' := computableInPolyTime_llpyT.comp hn'
    have hK' := computableInPolyTime_llpyDualK.comp hn'
    have hK1' := ComputableInPolyTime.unary_add.comp
      (hK'.prod (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 1))
    have hz : ComputableInPolyTime (fun s : (ℕ × (List Bool × List ℕ)) × ℕ =>
        gf2Zero (llpyT s.1.1)) encS encBits := by simp only [gf2Zero_eq]; fun_prop
    have hfp := computableInPolyTime_findPos.comp (hp'.prod hc)
    have hsome : ComputableInPolyTime
        (fun p : ((ℕ × (List Bool × List ℕ)) × ℕ) × ℕ =>
          matSlice p.1.1.2.1 (llpyDualK p.1.1.1 + 1) (llpyT p.1.1.1) p.2 (llpyDualK p.1.1.1))
        (encPair encS encUnary) encBits :=
      (computableInPolyTime_matSlice
        (hM'.comp (ComputableInPolyTime.fst encS encUnary))
        (hK1'.comp (ComputableInPolyTime.fst encS encUnary))
        (ht'.comp (ComputableInPolyTime.fst encS encUnary))
        (ComputableInPolyTime.snd encS encUnary)
        (hK'.comp (ComputableInPolyTime.fst encS encUnary))).of_enc_eq fun _ =>
        congrArg encBits (by simp only [Function.comp_def])
    exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp
      (ComputableInPolyTime.optionElimWithInput
        (encA := encS) (encB := encUnary) (encC := encBits)
        (body := fun s r =>
          matSlice s.1.2.1 (llpyDualK s.1.1 + 1) (llpyT s.1.1) r (llpyDualK s.1.1))
        hfp hz hsome)).of_enc_eq fun s =>
      congrArg (encList encBool) (by
        dsimp only [Function.comp_def, llpyRecF0Item]
        cases findPos s.1.2.2 s.2 <;> rfl)
  have hf0 := (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.flatMapWith hf0_item (hn.prod hres) (ComputableInPolyTime.range.comp hK))
  have hfreePred : ComputableInPolyTime
      (fun s : (ℕ × List Bool) × ℕ =>
        !(findPos (bitsRref (llpyIrredBits s.1.1) (llpyIntD0 s.1.1) (llpyDualK s.1.1 + 1)
          (llpyDualK s.1.1) (llpyRecMat s.1.1 s.1.2)).2 s.2).isSome)
      (encPair encQ encUnary) encBool := by
    have hfp := computableInPolyTime_findPos.comp
      ((hpivs.comp (ComputableInPolyTime.fst encQ encUnary)).prod
        (ComputableInPolyTime.snd encQ encUnary))
    exact (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.optionIsSome hfp)).of_enc_eq fun _ =>
      congrArg encBool (by simp only [Function.comp_def])
  have hc0Opt := computableInPolyTime_findFirst_range hK hfreePred
  have hnoneH : ComputableInPolyTime (fun q : ℕ × List Bool => gf2Zero (llpyDualK q.1 * llpyT q.1))
      encQ encBits := by
    have ht := computableInPolyTime_llpyT.comp hn
    simp only [gf2Zero_eq]; fun_prop
  have hsomeH : ComputableInPolyTime
      (fun s : (ℕ × List Bool) × ℕ => llpyRecHBranch s.1 s.2)
      (encPair encQ encUnary) encBits := by
    let encPar2 := encPair encUnary (encPair (encPair encBits (encList encUnary)) encUnary)
    have hpar2 := (hn.comp (ComputableInPolyTime.fst encQ encUnary)).prod
      ((hres.comp (ComputableInPolyTime.fst encQ encUnary)).prod
        (ComputableInPolyTime.snd encQ encUnary))
    have hitem :
        ComputableInPolyTime llpyRecHItem (encPair encPar2 encUnary) (encList encBool) := by
      let encS := encPair encPar2 encUnary
      have hs1 := ComputableInPolyTime.fst encPar2 encUnary
      have hc := ComputableInPolyTime.snd encPar2 encUnary
      have hn' := (ComputableInPolyTime.fst encUnary _).comp hs1
      have hr := (ComputableInPolyTime.snd encUnary _).comp hs1
      have hres' := (ComputableInPolyTime.fst (encPair encBits (encList encUnary)) encUnary).comp hr
      have hM' := (ComputableInPolyTime.fst encBits (encList encUnary)).comp hres'
      have hp' := (ComputableInPolyTime.snd encBits (encList encUnary)).comp hres'
      have hc0' := (ComputableInPolyTime.snd (encPair encBits (encList encUnary)) encUnary).comp hr
      have ht' := computableInPolyTime_llpyT.comp hn'
      have hK' := computableInPolyTime_llpyDualK.comp hn'
      have hK1' := ComputableInPolyTime.unary_add.comp
        (hK'.prod (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 1))
      have heq := hc.decide_eq' hc0'
      have hone := computableInPolyTime_gf2One.comp ht'
      have hz : ComputableInPolyTime (fun s : (ℕ × ((List Bool × List ℕ) × ℕ)) × ℕ =>
          gf2Zero (llpyT s.1.1)) encS encBits := by simp only [gf2Zero_eq]; fun_prop
      have hfp := computableInPolyTime_findPos.comp (hp'.prod hc)
      have hsome : ComputableInPolyTime
          (fun p : ((ℕ × ((List Bool × List ℕ) × ℕ)) × ℕ) × ℕ =>
            matSlice p.1.1.2.1.1 (llpyDualK p.1.1.1 + 1) (llpyT p.1.1.1) p.2 p.1.1.2.2)
          (encPair encS encUnary) encBits :=
        (computableInPolyTime_matSlice
          (hM'.comp (ComputableInPolyTime.fst encS encUnary))
          (hK1'.comp (ComputableInPolyTime.fst encS encUnary))
          (ht'.comp (ComputableInPolyTime.fst encS encUnary))
          (ComputableInPolyTime.snd encS encUnary)
          (hc0'.comp (ComputableInPolyTime.fst encS encUnary))).of_enc_eq fun _ =>
          congrArg encBits (by simp only [Function.comp_def])
      have hopt := ComputableInPolyTime.optionElimWithInput
        (encA := encS) (encB := encUnary) (encC := encBits)
        (body := fun s r => matSlice s.1.2.1.1 (llpyDualK s.1.1 + 1) (llpyT s.1.1) r s.1.2.2)
        hfp hz hsome
      exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp
        (heq.ite' hone hopt)).of_enc_eq fun s =>
        congrArg (encList encBool) (by
          simp only [Function.comp_def, decide_eq_true_eq, llpyRecHItem]
          split_ifs
          · rfl
          · cases findPos s.1.2.1.2 s.2 <;> rfl)
    exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.flatMapWith hitem hpar2
        (ComputableInPolyTime.range.comp
          (hK.comp (ComputableInPolyTime.fst encQ encUnary))))).of_enc_eq fun _ =>
      congrArg encBits (by simp only [Function.comp_def]; rfl)
  have hh := ComputableInPolyTime.optionElimWithInput
    (encA := encQ) (encB := encUnary) (encC := encBits)
    (body := llpyRecHBranch) hc0Opt hnoneH hsomeH
  exact (hf0.prod hh).of_enc_eq fun q =>
    congrArg (encPair encBits encBits) (by
      dsimp only [Function.comp_def]
      cases (List.range (llpyDualK q.1)).find? _ <;> rfl)

private def llpyEncodeEvalStep (r : (ℕ × List Bool) × ℕ) (acc : List Bool) (d : ℕ) : List Bool :=
  gf2Add acc (gf2FieldMul (llpyIrredBits r.1.1) (matSlice r.1.2 1 (llpyT r.1.1) d 0)
    (llpyGenPowBits r.1.1 (r.2 * d)))

theorem computableInPolyTime_llpyEncodeDualPoly :
    ComputableInPolyTime (fun q : ℕ × List Bool => llpyEncodeDualPoly q.1 q.2)
      (encPair encUnary encBits) encBits := by
  unfold llpyEncodeDualPoly
  let encQ := encPair encUnary encBits
  let encQR := encPair encQ encUnary
  have hcell : ComputableInPolyTime
      (fun r : (ℕ × List Bool) × ℕ =>
        let ev :=
          (List.range (llpyDualK r.1.1)).foldl (llpyEncodeEvalStep r) (gf2Zero (llpyT r.1.1))
        gf2PowerToDualBits (llpyIrredBits r.1.1)
          (gf2FieldMul (llpyIrredBits r.1.1) (llpyDualScaleBits r.1.1 r.2) ev))
      encQR (encList encBool) := by
    have hr1 := ComputableInPolyTime.fst encQ encUnary
    have hq := ComputableInPolyTime.snd encQ encUnary
    have hn := (ComputableInPolyTime.fst encUnary encBits).comp hr1
    have hf := (ComputableInPolyTime.snd encUnary encBits).comp hr1
    have hp := computableInPolyTime_llpyIrredBits.comp hn
    have ht := computableInPolyTime_llpyT.comp hn
    have hK := computableInPolyTime_llpyDualK.comp hn
    let encS := encPair (encPair encQR encBits) encUnary
    have hstep : ComputableInPolyTime
        (fun s : (((ℕ × List Bool) × ℕ) × List Bool) × ℕ => llpyEncodeEvalStep s.1.1 s.1.2 s.2)
        encS encBits := by
      have hs1 := ComputableInPolyTime.fst (encPair encQR encBits) encUnary
      have hd := ComputableInPolyTime.snd (encPair encQR encBits) encUnary
      have hpar := (ComputableInPolyTime.fst encQR encBits).comp hs1
      have hacc := (ComputableInPolyTime.snd encQR encBits).comp hs1
      have hq' := hq.comp hpar
      have hexp := ComputableInPolyTime.unary_mul.comp (hq'.prod hd)
      have hsl := computableInPolyTime_matSlice (hf.comp hpar)
        (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 1)
        (ht.comp hpar) hd (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 0)
      have hgp := computableInPolyTime_llpyGenPowBits.comp ((hn.comp hpar).prod hexp)
      have hmul := computableInPolyTime_gf2FieldMul.comp ((hp.comp hpar).prod (hsl.prod hgp))
      exact (computableInPolyTime_gf2Add.comp (hacc.prod hmul)).of_enc_eq fun _ =>
        congrArg encBits (by simp only [Function.comp_def, llpyEncodeEvalStep])
    have hlist : ComputableInPolyTime (fun r : (ℕ × List Bool) × ℕ => List.range (llpyDualK r.1.1))
        encQR (encList encUnary) :=
      (ComputableInPolyTime.range.comp hK).of_enc_eq fun _ =>
        congrArg (encList encUnary) (by simp only [Function.comp_def])
    have hinit : ComputableInPolyTime (fun r : (ℕ × List Bool) × ℕ => gf2Zero (llpyT r.1.1))
        encQR encBits := by simp only [gf2Zero_eq]; fun_prop
    have hev := ComputableInPolyTime.foldlWith_of_bounded_growth
      (encIn := encQR) (encP := encQR) (encA := encUnary) (encL := encList encUnary)
      (encB := encBits)
      (par := fun r => r) (list := fun r => List.range (llpyDualK r.1.1))
      (init := fun r => gf2Zero (llpyT r.1.1))
      (step := llpyEncodeEvalStep)
      ComputableInPolyTime.id' hlist hinit hstep
      (growth := fun r => llpyT r.1.1) ht.polyBounded
      (fun _ _ _ _ => by
        simp only [encBits_apply, llpyEncodeEvalStep, length_gf2Add]
        omega)
    have hsc := computableInPolyTime_llpyDualScaleBits.comp (hn.prod hq)
    have hdu := computableInPolyTime_gf2PowerToDualBits.comp
      (hp.prod (computableInPolyTime_gf2FieldMul.comp (hp.prod (hsc.prod hev))))
    exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hdu).of_enc_eq fun _ =>
      congrArg (encList encBool) (by simp only [Function.comp_def])
  have hnQ := ComputableInPolyTime.fst encUnary encBits
  have hnm := ComputableInPolyTime.unary_mul.comp (hnQ.prod (computableInPolyTime_llpyM.comp hnQ))
  exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.flatMapWith hcell ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hnm))).of_enc_eq fun _ =>
    congrArg encBits (by simp only [Function.comp_def]; rfl)

private def llpyBlockDistStep (q : ℕ × (List Bool × List Bool)) (acc i : ℕ) : ℕ :=
  if matSlice q.2.1 1 (llpyBlockBits q.1) i 0 == matSlice q.2.2 1 (llpyBlockBits q.1) i 0
  then acc else acc + 1

theorem computableInPolyTime_llpyBlockDist :
    ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) => llpyBlockDist q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair encBits encBits)) encUnary := by
  unfold llpyBlockDist
  let encQ := encPair encUnary (encPair encBits encBits)
  let encS := encPair (encPair encQ encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun s : ((ℕ × (List Bool × List Bool)) × ℕ) × ℕ => llpyBlockDistStep s.1.1 s.1.2 s.2)
      encS encUnary := by
    have hs1 := ComputableInPolyTime.fst (encPair encQ encUnary) encUnary
    have hi := ComputableInPolyTime.snd (encPair encQ encUnary) encUnary
    have hpar := (ComputableInPolyTime.fst encQ encUnary).comp hs1
    have hacc := (ComputableInPolyTime.snd encQ encUnary).comp hs1
    have hn := (ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hpar
    have hw := (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hpar
    have hw1 := (ComputableInPolyTime.fst encBits encBits).comp hw
    have hw2 := (ComputableInPolyTime.snd encBits encBits).comp hw
    have hL := computableInPolyTime_llpyBlockBits.comp hn
    have hs1' := computableInPolyTime_matSlice hw1
      (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 1) hL hi
      (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 0)
    have hs2' := computableInPolyTime_matSlice hw2
      (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 1) hL hi
      (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 0)
    have hacc1 := ComputableInPolyTime.unary_add.comp
      (hacc.prod (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 1))
    exact ((hs1'.beq hs2').ite' hacc hacc1).of_enc_eq fun _ =>
      congrArg encUnary (by simp only [Function.comp_def, llpyBlockDistStep])
  have hlist : ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) => List.range q.1)
      encQ (encList encUnary) :=
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.fst encUnary (encPair encBits encBits))).of_enc_eq fun _ =>
      congrArg (encList encUnary) (by simp only [Function.comp_def])
  exact (ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encQ) (encP := encQ) (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (par := fun q => q) (list := fun q => List.range q.1) (init := fun _ => 0)
    (step := llpyBlockDistStep)
    ComputableInPolyTime.id' hlist
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 0) hstep
    (growth := fun _ => 1)
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 1).polyBounded
    (fun _ _ _ _ => by
      simp only [llpyBlockDistStep, encUnary_apply, List.length_replicate]
      split_ifs <;> omega)).of_enc_eq fun _ =>
    congrArg encUnary (by congr 1)

theorem computableInPolyTime_llpyCandWord :
    ComputableInPolyTime (fun q : (ℕ × (List Bool × List Bool)) × ℕ =>
        llpyCandWord q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encPair encBits encBits)) encUnary) encBits := by
  unfold llpyCandWord
  let encP := encPair encUnary (encPair encBits encBits)
  let encQ := encPair encP encUnary
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hidx := ComputableInPolyTime.snd encP encUnary
  have hn := (ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hq1
  have hfh := (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hq1
  have ht := computableInPolyTime_llpyT.comp hn
  have hK := computableInPolyTime_llpyDualK.comp hn
  have hα := computableInPolyTime_bitsOfNat.comp (ht.prod hidx)
  let encPar := encPair encP encBits
  have hitem : ComputableInPolyTime
      (fun s : ((ℕ × (List Bool × List Bool)) × List Bool) × ℕ =>
        gf2Add (matSlice s.1.1.2.1 1 (llpyT s.1.1.1) s.2 0)
          (gf2FieldMul (llpyIrredBits s.1.1.1) s.1.2 (matSlice s.1.1.2.2 1 (llpyT s.1.1.1) s.2 0)))
      (encPair encPar encUnary) (encList encBool) := by
    let encS := encPair encPar encUnary
    have hs1 := ComputableInPolyTime.fst encPar encUnary
    have hd := ComputableInPolyTime.snd encPar encUnary
    have hp0 := (ComputableInPolyTime.fst encP encBits).comp hs1
    have hα' := (ComputableInPolyTime.snd encP encBits).comp hs1
    have hn' := (ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hp0
    have hfh' := (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hp0
    have hf0 := (ComputableInPolyTime.fst encBits encBits).comp hfh'
    have hh := (ComputableInPolyTime.snd encBits encBits).comp hfh'
    have ht' := computableInPolyTime_llpyT.comp hn'
    have hpr' := computableInPolyTime_llpyIrredBits.comp hn'
    have hsl0 := computableInPolyTime_matSlice hf0
      (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 1) ht' hd
      (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 0)
    have hslh := computableInPolyTime_matSlice hh
      (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 1) ht' hd
      (ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 0)
    have hadd := computableInPolyTime_gf2Add.comp
      (hsl0.prod (computableInPolyTime_gf2FieldMul.comp (hpr'.prod (hα'.prod hslh))))
    exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hadd).of_enc_eq fun _ =>
      congrArg (encList encBool) (by simp only [Function.comp_def])
  have hfFlat := (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.flatMapWith hitem (hq1.prod hα) (ComputableInPolyTime.range.comp hK))
  exact (computableInPolyTime_llpyEncodeDualPoly.comp (hn.prod hfFlat)).of_enc_eq fun _ =>
    congrArg encBits (by simp only [Function.comp_def])

private def llpyDecodeCand (q : ℕ × List Bool) (idx : ℕ) : List Bool :=
  llpyCandWord q.1 (llpyRecAffine q.1 (llpyInterpSol q.1 (llpyUnscaleWord q.1 q.2))) idx

/-- **Polynomial-time certificate for `llpyDualDecode`**: the entire `k = 2` linear-algebraic dual
decoder runs in polynomial time in `(n, |e|)`. -/
theorem computableInPolyTime_llpyDualDecode :
    ComputableInPolyTime (fun q : ℕ × List Bool => llpyDualDecode q.1 q.2)
      (encPair encUnary encBits) encBits := by
  unfold llpyDualDecode
  let encQ := encPair encUnary encBits
  let encS := encPair encQ encUnary
  have hn := ComputableInPolyTime.fst encUnary encBits
  have he := ComputableInPolyTime.snd encUnary encBits
  have hq := computableInPolyTime_llpyQ.comp hn
  have hfh := computableInPolyTime_llpyRecAffine.comp
    (hn.prod (computableInPolyTime_llpyInterpSol.comp
      (hn.prod computableInPolyTime_llpyUnscaleWord)))
  have hcand : ComputableInPolyTime
      (fun s : (ℕ × List Bool) × ℕ => llpyDecodeCand s.1 s.2) encS encBits :=
    (computableInPolyTime_llpyCandWord.comp
      ((((hn.comp (ComputableInPolyTime.fst encQ encUnary)).prod
        (hfh.comp (ComputableInPolyTime.fst encQ encUnary)))).prod
        (ComputableInPolyTime.snd encQ encUnary))).of_enc_eq fun _ =>
      congrArg encBits (by simp only [Function.comp_def, llpyDecodeCand])
  have hpred : ComputableInPolyTime
      (fun s : (ℕ × List Bool) × ℕ =>
        decide (25 * llpyBlockDist s.1.1 (llpyDecodeCand s.1 s.2) s.1.2 < 13 * s.1.1))
      encS encBool := by
    have hnS := hn.comp (ComputableInPolyTime.fst encQ encUnary)
    have hdist := computableInPolyTime_llpyBlockDist.comp
      (hnS.prod (hcand.prod (he.comp (ComputableInPolyTime.fst encQ encUnary))))
    have hlhs := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 25).prod hdist)
    have hrhs := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encIn := encS) (encOut := encUnary) 13).prod hnS)
    exact (ComputableInPolyTime.unary_lt.comp (hlhs.prod hrhs)).of_enc_eq fun _ =>
      congrArg encBool (by simp only [Function.comp_def])
  have hfind := computableInPolyTime_findFirst_range hq hpred
  have hnone : ComputableInPolyTime (fun q : ℕ × List Bool =>
      List.replicate (llpyWordBits q.1) false) encQ encBits := by
    have hN := computableInPolyTime_llpyWordBits.comp hn
    fun_prop
  have hbody := ComputableInPolyTime.optionElimWithInput
    (encA := encQ) (encB := encUnary) (encC := encBits)
    (body := llpyDecodeCand) hfind hnone hcand
  have hz := hn.decide_eq' (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 0)
  exact (hz.ite' (ComputableInPolyTime.const (encIn := encQ) (encOut := encBits) [])
    hbody).of_enc_eq fun q =>
    congrArg encBits (by
      simp only [Function.comp_def, decide_eq_true_eq]
      split_ifs
      · rfl
      · change (match List.find?
            (fun j => decide (25 * llpyBlockDist q.1 (llpyDecodeCand q j) q.2 < 13 * q.1))
            (List.range (llpyQ q.1)) with
          | some idx => llpyDecodeCand q idx
          | none => List.replicate (llpyWordBits q.1) false) = _
        cases List.find?
            (fun j => decide (25 * llpyBlockDist q.1 (llpyDecodeCand q j) q.2 < 13 * q.1))
            (List.range (llpyQ q.1)) <;> rfl)

end LLPY

end Papers.arxiv_2504_19470
