module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "An optimization-based approach to ranking
   aggregation with weak order outputs", arXiv:2511.19345, https://arxiv.org/abs/2511.19345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2511_19345.BranchAndBound

/-!
# Running Example Matrix `C` and Verified Optimality Certificates

Defines the `8 × 8` running-example pair order matrix `ex1Mat` (`ex1C = scaledMatrix ex1Mat`)
from `arXiv:2511.19345`, proves pair-order validity (`ex1Mat_isNatPairOrder`,
`ex1C_isPairOrderMatrix`), and proves the decidable branch-and-bound and integer LP dual
certificates supporting Examples 1, 2, 3, and 6 in `RunningExample`.

## Main declarations

* `Papers.arxiv_2511_19345.ex1Mat`, `Papers.arxiv_2511_19345.ex1C`,
  `Papers.arxiv_2511_19345.ex1Mat_isNatPairOrder`,
  `Papers.arxiv_2511_19345.ex1C_isPairOrderMatrix`: integer-scaled and real pair order matrix.
* `Papers.arxiv_2511_19345.ex1StrictTrans`, `Papers.arxiv_2511_19345.ex1Expected`,
  `Papers.arxiv_2511_19345.ex1_checkDualStrict`, `Papers.arxiv_2511_19345.ex1_checkDual`:
  strict LP dual certificate for Example 1 (`ex:ejemplo_1`).
* `Papers.arxiv_2511_19345.ex2P2_checkBnB`, `Papers.arxiv_2511_19345.ex2P5_checkBnB`,
  `Papers.arxiv_2511_19345.ex2Eq24_checkSizes`, `Papers.arxiv_2511_19345.ex2Eq42_checkSizes`,
  `Papers.arxiv_2511_19345.ex2Q134_checkSizes`,
  `Papers.arxiv_2511_19345.ex2Q1223_checkSizes`: branch-and-bound certificates for Example 2.
* `Papers.arxiv_2511_19345.ex3K4Certs`, `Papers.arxiv_2511_19345.ex3K4_checkTCU`,
  `Papers.arxiv_2511_19345.ex3K7Certs`, `Papers.arxiv_2511_19345.ex3K7_checkTCU`:
  TCU-`k` submatrix dual certificates for Example 3 (`ex:ejemplo_6`).
* `Papers.arxiv_2511_19345.ex6_checkFairBnB`: half-proportion fairness uniqueness certificate
  for Example 6 (`ex:ejemplo_8`).

## Source correspondence

* `arXiv:2511.19345`, `main.tex`: Example 1 (`\label{ex:ejemplo_1}`, L462–482),
  Example 2 (`\label{ex:ejemplo_2}`, L647–671), Example 3 (`\label{ex:ejemplo_6}`, L714–722),
  and Example 6 (`\label{ex:ejemplo_8}`, L934–946).

## Formalization Notes

None in the certificates verified in this module.
-/

namespace Papers.arxiv_2511_19345

public section

/-! ### Running example pair order matrix `C` -/

/-- Integer-scaled (`×100`) `8 × 8` pair order matrix of the running example (`ex:ejemplo_1`). -/
@[expose] def ex1Mat (r s : Fin 8) : ℕ :=
  match r.1 with
  | 0 => match s.1 with
    | 0 => 50 | 1 => 52 | 2 => 46 | 3 => 72 | 4 => 60 | 5 => 70 | 6 => 82 | _ => 90
  | 1 => match s.1 with
    | 0 => 48 | 1 => 50 | 2 => 10 | 3 => 42 | 4 => 60 | 5 => 90 | 6 => 22 | _ => 78
  | 2 => match s.1 with
    | 0 => 54 | 1 => 90 | 2 => 50 | 3 => 76 | 4 => 98 | 5 => 85 | 6 => 82 | _ => 80
  | 3 => match s.1 with
    | 0 => 28 | 1 => 58 | 2 => 24 | 3 => 50 | 4 => 80 | 5 => 76 | 6 => 65 | _ => 80
  | 4 => match s.1 with
    | 0 => 40 | 1 => 40 | 2 =>  2 | 3 => 20 | 4 => 50 | 5 => 55 | 6 =>  0 | _ => 20
  | 5 => match s.1 with
    | 0 => 30 | 1 => 10 | 2 => 15 | 3 => 24 | 4 => 45 | 5 => 50 | 6 => 50 | _ =>  0
  | 6 => match s.1 with
    | 0 => 18 | 1 => 78 | 2 => 18 | 3 => 35 | 4 =>100 | 5 => 50 | 6 => 50 | _ => 90
  | _ => match s.1 with
    | 0 => 10 | 1 => 22 | 2 => 20 | 3 => 20 | 4 => 80 | 5 =>100 | 6 => 10 | _ => 50

/-- Real pair order matrix `C = ex1Mat / 100` of the running example (`ex:ejemplo_1`). -/
noncomputable def ex1C : Matrix (Fin 8) (Fin 8) ℝ := scaledMatrix ex1Mat

theorem ex1C_def : ex1C = scaledMatrix ex1Mat := by rfl

@[simp] theorem ex1C_apply (r s : Fin 8) : ex1C r s = (ex1Mat r s : ℝ) / 100 := by
  rw [ex1C_def, scaledMatrix_apply]

private lemma ex1Mat_isNatPairOrder_bool : isNatPairOrderB 8 ex1Mat = true := by decide

theorem ex1Mat_isNatPairOrder : IsNatPairOrder ex1Mat :=
  isNatPairOrder_of_bool ex1Mat_isNatPairOrder_bool

theorem ex1C_isPairOrderMatrix : IsPairOrderMatrix ex1C :=
  ex1Mat_isNatPairOrder.isPairOrderMatrix

/-! ### Balanced binary-tree submask helpers and unrolled `ex1Mat` evaluators -/

private def submasksAll : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, p => p 0
  | k + 1, rem, p =>
    submasksAll k rem p &&
      (if rem.testBit k then submasksAll k rem (fun m ↦ p (m + 2 ^ k)) else true)

private lemma submasksAll_eq (k rem : ℕ) (p : ℕ → Bool) :
    submasksAll k rem p = (submasksAux k rem).all p := by
  induction k generalizing p with
  | zero => simp [submasksAll, submasksAux_zero_def]
  | succ k ih =>
    rw [submasksAll, submasksAux_succ_def]
    by_cases hbit : rem.testBit k = true
    · simp [hbit, List.all_append, List.all_map, Function.comp_def, ih]
    · have hf : rem.testBit k = false := Bool.eq_false_iff.2 hbit
      simp [hf, ih]

private lemma submasks_all_eq (n rem : ℕ) (p : ℕ → Bool) :
    (submasks n rem).all p = submasksAll n rem p := by
  rw [submasks_def, ← submasksAll_eq]

private lemma submasksAll_of_exceptions (n rem : ℕ) (p : ℕ → Bool) (ex : List ℕ)
    (h1 : submasksAll n rem (fun m ↦ ex.any (m == ·) || p m) = true)
    (h2 : ∀ e ∈ ex, p e = true) : submasksAll n rem p = true := by
  rw [submasksAll_eq, List.all_eq_true] at h1 ⊢
  intro m hm
  have h := h1 m hm
  rw [Bool.or_eq_true] at h
  rcases h with hex | hp
  · rw [List.any_eq_true] at hex
    rcases hex with ⟨e, he, hme⟩
    rw [beq_iff_eq] at hme
    exact hme ▸ h2 e he
  · exact hp

private lemma foldl_pop_step (k : ℕ) (p : Fin k → Bool) (acc : ℕ) :
    Fin.foldl k (fun a i ↦ if p i then a + 1 else a) acc =
      acc + foldSum k (fun i ↦ if p i then 1 else 0) := by
  induction k generalizing acc with
  | zero => simp only [foldSum_def, Fin.foldl_zero, add_zero]
  | succ m ih =>
    rw [Fin.foldl_succ_last, ih]
    conv_rhs => rw [foldSum_def, Fin.foldl_succ_last, ← foldSum_def]
    cases p (Fin.last m) <;> simp [Nat.add_assoc]

private lemma prop_if_and_zero (a b : Prop) [Decidable a] [Decidable b] (w : ℕ) :
    (if a ∧ b then w else 0) = if a then (if b then w else 0) else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

private lemma prop_if_add_zero (a : Prop) [Decidable a] (x y : ℕ) :
    (if a then x else 0) + (if a then y else 0) = if a then x + y else 0 := by
  by_cases ha : a <;> simp [ha]

private lemma foldSum_eight (g : Fin 8 → ℕ) :
    foldSum 8 g =
      g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ +
      g ⟨4, by decide⟩ + g ⟨5, by decide⟩ + g ⟨6, by decide⟩ + g ⟨7, by decide⟩ := by
  simp only [foldSum_def, Fin.foldl_succ_last, Fin.foldl_zero, zero_add]
  rfl

private def fastPop8 (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0)

private lemma fastPop8_eq (m : ℕ) : fastPop8 m = maskPopcount 8 m := by
  rw [maskPopcount_def, foldl_pop_step, zero_add, foldSum_eight]
  rfl

private def fastInt8 (m : ℕ) : ℕ :=
  2 * (
    (if m.testBit 0 then
      (if m.testBit 1 then 2 else 0) + (if m.testBit 2 then 4 else 0) +
      (if m.testBit 3 then 22 else 0) + (if m.testBit 4 then 10 else 0) +
      (if m.testBit 5 then 20 else 0) + (if m.testBit 6 then 32 else 0) +
      (if m.testBit 7 then 40 else 0)
    else 0) +
    (if m.testBit 1 then
      (if m.testBit 2 then 40 else 0) + (if m.testBit 3 then 8 else 0) +
      (if m.testBit 4 then 10 else 0) + (if m.testBit 5 then 40 else 0) +
      (if m.testBit 6 then 28 else 0) + (if m.testBit 7 then 28 else 0)
    else 0) +
    (if m.testBit 2 then
      (if m.testBit 3 then 26 else 0) + (if m.testBit 4 then 48 else 0) +
      (if m.testBit 5 then 35 else 0) + (if m.testBit 6 then 32 else 0) +
      (if m.testBit 7 then 30 else 0)
    else 0) +
    (if m.testBit 3 then
      (if m.testBit 4 then 30 else 0) + (if m.testBit 5 then 26 else 0) +
      (if m.testBit 6 then 15 else 0) + (if m.testBit 7 then 30 else 0)
    else 0) +
    (if m.testBit 4 then
      (if m.testBit 5 then 5 else 0) + (if m.testBit 6 then 50 else 0) +
      (if m.testBit 7 then 30 else 0)
    else 0) +
    (if m.testBit 5 then (if m.testBit 7 then 50 else 0) else 0) +
    (if m.testBit 6 then (if m.testBit 7 then 40 else 0) else 0))

private lemma fastInt8_eq (m : ℕ) : fastInt8 m = maskInternal 8 ex1Mat m := by
  simp only [fastInt8, maskInternal_def, foldUpperSum_def, foldSum_eight, ex1Mat, natAbsDiff_def]
  norm_num
  simp only [prop_if_and_zero, prop_if_add_zero]

private def fastLB8 (m : ℕ) : ℕ :=
  2 * (
    (if m.testBit 0 then
      (if m.testBit 1 then 2 else 0) + (if m.testBit 2 then 4 else 0) +
      (if m.testBit 3 then 22 else 0) + (if m.testBit 4 then 10 else 0) +
      (if m.testBit 5 then 20 else 0) + (if m.testBit 6 then 18 else 0) +
      (if m.testBit 7 then 10 else 0)
    else 0) +
    (if m.testBit 1 then
      (if m.testBit 2 then 10 else 0) + (if m.testBit 3 then 8 else 0) +
      (if m.testBit 4 then 10 else 0) + (if m.testBit 5 then 10 else 0) +
      (if m.testBit 6 then 22 else 0) + (if m.testBit 7 then 22 else 0)
    else 0) +
    (if m.testBit 2 then
      (if m.testBit 3 then 24 else 0) + (if m.testBit 4 then 2 else 0) +
      (if m.testBit 5 then 15 else 0) + (if m.testBit 6 then 18 else 0) +
      (if m.testBit 7 then 20 else 0)
    else 0) +
    (if m.testBit 3 then
      (if m.testBit 4 then 20 else 0) + (if m.testBit 5 then 24 else 0) +
      (if m.testBit 6 then 15 else 0) + (if m.testBit 7 then 20 else 0)
    else 0) +
    (if m.testBit 4 then
      (if m.testBit 5 then 5 else 0) + (if m.testBit 7 then 20 else 0)
    else 0) +
    (if m.testBit 6 then (if m.testBit 7 then 10 else 0) else 0))

private lemma fastLB8_eq (m : ℕ) : fastLB8 m = maskPairLB 8 ex1Mat m := by
  simp only [fastLB8, maskPairLB_def, foldUpperSum_def, foldSum_eight, ex1Mat, natAbsDiff_def]
  norm_num
  simp only [prop_if_and_zero, prop_if_add_zero]

private def fastCross8 (p b : ℕ) : ℕ :=
  2 * (
    (if p.testBit 0 then
      (if b.testBit 0 then 50 else 0) + (if b.testBit 1 then 48 else 0) +
      (if b.testBit 2 then 54 else 0) + (if b.testBit 3 then 28 else 0) +
      (if b.testBit 4 then 40 else 0) + (if b.testBit 5 then 30 else 0) +
      (if b.testBit 6 then 18 else 0) + (if b.testBit 7 then 10 else 0)
    else 0) +
    (if p.testBit 1 then
      (if b.testBit 0 then 52 else 0) + (if b.testBit 1 then 50 else 0) +
      (if b.testBit 2 then 90 else 0) + (if b.testBit 3 then 58 else 0) +
      (if b.testBit 4 then 40 else 0) + (if b.testBit 5 then 10 else 0) +
      (if b.testBit 6 then 78 else 0) + (if b.testBit 7 then 22 else 0)
    else 0) +
    (if p.testBit 2 then
      (if b.testBit 0 then 46 else 0) + (if b.testBit 1 then 10 else 0) +
      (if b.testBit 2 then 50 else 0) + (if b.testBit 3 then 24 else 0) +
      (if b.testBit 4 then 2 else 0) + (if b.testBit 5 then 15 else 0) +
      (if b.testBit 6 then 18 else 0) + (if b.testBit 7 then 20 else 0)
    else 0) +
    (if p.testBit 3 then
      (if b.testBit 0 then 72 else 0) + (if b.testBit 1 then 42 else 0) +
      (if b.testBit 2 then 76 else 0) + (if b.testBit 3 then 50 else 0) +
      (if b.testBit 4 then 20 else 0) + (if b.testBit 5 then 24 else 0) +
      (if b.testBit 6 then 35 else 0) + (if b.testBit 7 then 20 else 0)
    else 0) +
    (if p.testBit 4 then
      (if b.testBit 0 then 60 else 0) + (if b.testBit 1 then 60 else 0) +
      (if b.testBit 2 then 98 else 0) + (if b.testBit 3 then 80 else 0) +
      (if b.testBit 4 then 50 else 0) + (if b.testBit 5 then 45 else 0) +
      (if b.testBit 6 then 100 else 0) + (if b.testBit 7 then 80 else 0)
    else 0) +
    (if p.testBit 5 then
      (if b.testBit 0 then 70 else 0) + (if b.testBit 1 then 90 else 0) +
      (if b.testBit 2 then 85 else 0) + (if b.testBit 3 then 76 else 0) +
      (if b.testBit 4 then 55 else 0) + (if b.testBit 5 then 50 else 0) +
      (if b.testBit 6 then 50 else 0) + (if b.testBit 7 then 100 else 0)
    else 0) +
    (if p.testBit 6 then
      (if b.testBit 0 then 82 else 0) + (if b.testBit 1 then 22 else 0) +
      (if b.testBit 2 then 82 else 0) + (if b.testBit 3 then 65 else 0) +
      (if b.testBit 5 then 50 else 0) + (if b.testBit 6 then 50 else 0) +
      (if b.testBit 7 then 10 else 0)
    else 0) +
    (if p.testBit 7 then
      (if b.testBit 0 then 90 else 0) + (if b.testBit 1 then 78 else 0) +
      (if b.testBit 2 then 80 else 0) + (if b.testBit 3 then 80 else 0) +
      (if b.testBit 4 then 20 else 0) + (if b.testBit 6 then 90 else 0) +
      (if b.testBit 7 then 50 else 0)
    else 0))

private lemma fastCross8_eq (p b : ℕ) : fastCross8 p b = maskCross 8 ex1Mat p b := by
  simp only [fastCross8, maskCross_def, foldSum_eight, ex1Mat]
  norm_num
  simp only [prop_if_and_zero, prop_if_add_zero]

private def fastIsPrefixHalfFair8 (g1Mask pref : ℕ) : Bool :=
  let t := fastPop8 pref
  let c := fastPop8 (pref &&& g1Mask)
  decide (2 * c ≤ t + 1 ∧ t ≤ 2 * c + 1)

private lemma fastIsPrefixHalfFair8_eq (g1Mask pref : ℕ) :
    fastIsPrefixHalfFair8 g1Mask pref = isPrefixHalfFair 8 g1Mask pref := by
  simp only [fastIsPrefixHalfFair8, isPrefixHalfFair_def, fastPop8_eq]

private def fastPBucketBnBAux8 (target : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, rem, _ => rem != 0
  | 1, pref, rem, cost =>
    if rem == 0 then true
    else decide (target ≤ cost + fastInt8 rem + fastCross8 pref rem)
  | remB + 2, pref, rem, cost =>
    if decide (target ≤ cost + fastCross8 pref rem + fastLB8 rem) then true
    else
      submasksAll 8 rem fun sub ↦
        if sub == 0 then true
        else
          let rem2 := rem - sub
          if fastPop8 rem2 < remB + 1 then true
          else
            let nc := cost + fastInt8 sub + fastCross8 pref sub
            if decide (target ≤ nc + fastCross8 (pref + sub) rem2 + fastLB8 rem2) then true
            else fastPBucketBnBAux8 target (remB + 1) (pref + sub) rem2 nc

private lemma fastPBucketBnBAux8_eq (target remB pref rem cost : ℕ) :
    fastPBucketBnBAux8 target remB pref rem cost =
      checkPBucketBnBAux 8 ex1Mat target remB pref rem cost := by
  induction remB generalizing pref rem cost with
  | zero => rw [fastPBucketBnBAux8, checkPBucketBnBAux_zero_def]
  | succ remB ih =>
    cases remB with
    | zero =>
      rw [fastPBucketBnBAux8, checkPBucketBnBAux_one_def, fastInt8_eq, fastCross8_eq]
    | succ m =>
      rw [fastPBucketBnBAux8, checkPBucketBnBAux_succ_succ_def, fastCross8_eq, fastLB8_eq]
      split_ifs
      · rfl
      · rw [← submasks_all_eq]
        refine congrArg (List.all (submasks 8 rem)) (funext fun sub ↦ ?_)
        simp only [fastPop8_eq, fastInt8_eq, fastCross8_eq, fastLB8_eq]
        split_ifs <;> first | rfl | exact ih _ _ _

private def fastSizesBnBAux8 (target : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, rem, _, [] => rem != 0
  | pref, rem, cost, [sz] =>
    if fastPop8 rem != sz then true
    else decide (target ≤ cost + fastInt8 rem + fastCross8 pref rem)
  | pref, rem, cost, sz :: sz2 :: rest =>
    if decide (target ≤ cost + fastCross8 pref rem + fastLB8 rem) then true
    else
      submasksAll 8 rem fun sub ↦
        if fastPop8 sub != sz then true
        else
          let rem2 := rem - sub
          let nc := cost + fastInt8 sub + fastCross8 pref sub
          if decide (target ≤ nc + fastCross8 (pref + sub) rem2 + fastLB8 rem2) then true
          else fastSizesBnBAux8 target (pref + sub) rem2 nc (sz2 :: rest)

private lemma fastSizesBnBAux8_eq (target pref rem cost : ℕ) (sizes : List ℕ) :
    fastSizesBnBAux8 target pref rem cost sizes =
      checkSizesBnBAux 8 ex1Mat target pref rem cost sizes := by
  induction sizes generalizing pref rem cost with
  | nil => rw [fastSizesBnBAux8, checkSizesBnBAux_nil_def]
  | cons sz rest ih =>
    cases rest with
    | nil =>
      rw [fastSizesBnBAux8, checkSizesBnBAux_singleton_def, fastPop8_eq, fastInt8_eq, fastCross8_eq]
    | cons sz2 rest2 =>
      rw [fastSizesBnBAux8, checkSizesBnBAux_cons_cons_def, fastCross8_eq, fastLB8_eq]
      split_ifs
      · rfl
      · rw [← submasks_all_eq]
        refine congrArg (List.all (submasks 8 rem)) (funext fun sub ↦ ?_)
        simp only [fastPop8_eq, fastInt8_eq, fastCross8_eq, fastLB8_eq]
        split_ifs <;> first | rfl | exact ih _ _ _

private def fastFairBnBAux8 (g1Mask target : ℕ) (expected : Option (List ℕ)) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, pref, rem, cost, revSeq =>
    if rem == 0 then
      match expected with
      | none => decide (target ≤ cost)
      | some expSeq =>
        if cost < target then false
        else if cost == target then revSeq.reverse == expSeq
        else true
    else
      if decide (target < cost + fastCross8 pref rem + fastLB8 rem) then true
      else if (expected == none) &&
          decide (target ≤ cost + fastCross8 pref rem + fastLB8 rem) then true
      else
        submasksAll 8 rem fun sub ↦
          if sub == 0 then true
          else
            let np := pref + sub
            if !fastIsPrefixHalfFair8 g1Mask np then true
            else
              let rem2 := rem - sub
              let nc := cost + fastInt8 sub + fastCross8 pref sub
              if decide (target < nc + fastCross8 np rem2 + fastLB8 rem2) then true
              else if (expected == none) &&
                  decide (target ≤ nc + fastCross8 np rem2 + fastLB8 rem2) then true
              else fastFairBnBAux8 g1Mask target expected fuel np rem2 nc (sub :: revSeq)

private lemma fastFairBnBAux8_succ_def (g1Mask target : ℕ) (expected : Option (List ℕ))
    (fuel pref rem cost : ℕ) (revSeq : List ℕ) :
    fastFairBnBAux8 g1Mask target expected (fuel + 1) pref rem cost revSeq =
      (if rem == 0 then
        match expected with
        | none => decide (target ≤ cost)
        | some expSeq =>
          if cost < target then false
          else if cost == target then revSeq.reverse == expSeq
          else true
      else
        if decide (target < cost + fastCross8 pref rem + fastLB8 rem) then true
        else if (expected == none) &&
            decide (target ≤ cost + fastCross8 pref rem + fastLB8 rem) then true
        else
          submasksAll 8 rem fun sub ↦
            if sub == 0 then true
            else
              let np := pref + sub
              if !fastIsPrefixHalfFair8 g1Mask np then true
              else
                let rem2 := rem - sub
                let nc := cost + fastInt8 sub + fastCross8 pref sub
                if decide (target < nc + fastCross8 np rem2 + fastLB8 rem2) then true
                else if (expected == none) &&
                    decide (target ≤ nc + fastCross8 np rem2 + fastLB8 rem2) then true
                else fastFairBnBAux8 g1Mask target expected fuel np rem2 nc (sub :: revSeq)) := by
  rfl

private lemma fastFairBnBAux8_eq (g1Mask target : ℕ) (expected : Option (List ℕ))
    (fuel pref rem cost : ℕ) (revSeq : List ℕ) :
    fastFairBnBAux8 g1Mask target expected fuel pref rem cost revSeq =
      checkFairBnBAux 8 ex1Mat g1Mask target expected fuel pref rem cost revSeq := by
  induction fuel generalizing pref rem cost revSeq with
  | zero => rw [fastFairBnBAux8, checkFairBnBAux_zero_def]
  | succ fuel ih =>
    rw [fastFairBnBAux8_succ_def, checkFairBnBAux_succ_def, fastCross8_eq, fastLB8_eq]
    by_cases hrem : (rem == 0) = true
    · simp only [hrem, ↓reduceIte]; rfl
    · simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · rfl
      · rfl
      · rw [← submasks_all_eq]
        refine congrArg (List.all (submasks 8 rem)) (funext fun sub ↦ ?_)
        simp only [fastIsPrefixHalfFair8_eq, fastInt8_eq, fastCross8_eq, fastLB8_eq]
        split_ifs <;> first | rfl | exact ih _ _ _ _

private def fastTCUBody8 (k : ℕ) (target : ℤ)
    (certs : List (ℕ × List (Fin k × Fin k × ℕ) × List (Fin k × Fin k × Fin k × ℕ)))
    (tmask : ℕ) : Bool :=
  if fastPop8 tmask != 8 - k then true
  else
    let rmask := (2 ^ 8 - 1) - tmask
    let base : ℤ := ((fastInt8 tmask + fastCross8 rmask tmask : ℕ) : ℤ)
    if decide (target ≤ base + (fastLB8 rmask : ℤ)) then true
    else
      let upperList := maskItems 8 rmask
      if hlen : upperList.length = k then
        let f : Fin k → Fin 8 := fun i ↦ upperList[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)
        match certs.find? fun e ↦ e.1 == tmask with
        | some (_, comps, ctrans) => checkDual (subMatrix ex1Mat f) comps ctrans (target - base)
        | none => false
      else false

private lemma fastTCUBody8_eq (k : ℕ) (target : ℤ)
    (certs : List (ℕ × List (Fin k × Fin k × ℕ) × List (Fin k × Fin k × Fin k × ℕ))) :
    submasksAll 8 (2 ^ 8 - 1) (fastTCUBody8 k target certs) =
      checkTCUTailsWithDuals ex1Mat target certs := by
  rw [checkTCUTailsWithDuals_def, submasks_all_eq]
  congr 1
  funext tmask
  simp only [fastTCUBody8, fastPop8_eq, fastInt8_eq, fastCross8_eq, fastLB8_eq]
  rfl

/-! ### Verified certificates for Examples 1, 2, 3, and 6 -/

/-- Exact integer LP transitivity dual multipliers for Example 1 (`ex:ejemplo_1`). -/
def ex1StrictTrans : List (Fin 8 × Fin 8 × Fin 8 × ℕ) :=
  [ (1, 0, 2, 76), (1, 3, 6, 13), (3, 0, 2, 3), (4, 0, 2, 4), (4, 0, 6, 57),
    (4, 1, 7, 19), (4, 5, 6, 42), (5, 0, 3, 3), (5, 4, 1, 42), (6, 1, 0, 17),
    (6, 1, 2, 17), (6, 3, 0, 10), (7, 5, 0, 18), (7, 5, 6, 59) ]

/-- Weak-order comparison predicate of `1 3 | 2 4 7 | 8 | 5 6` (`ex:ejemplo_1`). -/
@[expose] def ex1Expected (r s : Fin 8) : Bool :=
  let idx : Fin 8 → ℕ
    | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 1 | 7 => 2
  decide (idx r ≤ idx s)

theorem ex1Expected_iff (r s : Fin 8) :
    ex1Expected r s = true ↔
      (![0, 1, 0, 1, 3, 3, 1, 2] : Fin 8 → ℕ) r ≤
        (![0, 1, 0, 1, 3, 3, 1, 2] : Fin 8 → ℕ) s := by
  revert r s; decide

theorem ex1_checkDualStrict :
    checkDualStrict ex1Mat [] ex1StrictTrans 1078 ex1Expected [] = true := by decide

theorem ex1_checkDual :
    checkDual ex1Mat [] ex1StrictTrans 1078 = true :=
  checkDual_of_checkDualStrict ex1_checkDualStrict

theorem ex2P2_checkBnB : checkPBucketBnB ex1Mat 2 1214 = true := by
  rw [checkPBucketBnB_def, ← fastPBucketBnBAux8_eq]
  decide

theorem ex2P5_checkBnB : checkPBucketBnB ex1Mat 5 1134 = true := by
  rw [checkPBucketBnB_def, ← fastPBucketBnBAux8_eq]
  decide

theorem ex2Eq24_checkSizes : checkSizesBnB ex1Mat [4, 4] 1314 = true := by
  rw [checkSizesBnB_def, ← fastSizesBnBAux8_eq]
  decide

theorem ex2Eq42_checkSizes : checkSizesBnB ex1Mat [2, 2, 2, 2] 1146 = true := by
  rw [checkSizesBnB_def, ← fastSizesBnBAux8_eq]
  decide

theorem ex2Q134_checkSizes : checkSizesBnB ex1Mat [1, 3, 4] 1366 = true := by
  rw [checkSizesBnB_def, ← fastSizesBnBAux8_eq]
  decide

theorem ex2Q1223_checkSizes : checkSizesBnB ex1Mat [1, 2, 2, 3] 1378 = true := by
  rw [checkSizesBnB_def, ← fastSizesBnBAux8_eq]
  decide

/-- Tail-submatrix dual certificates for TCU-`4` (`ex:ejemplo_6`). -/
def ex3K4Certs :
    List (ℕ × List (Fin 4 × Fin 4 × ℕ) × List (Fin 4 × Fin 4 × Fin 4 × ℕ)) :=
  [ (178, [], [(3, 0, 1, 84), (3, 1, 0, 100), (3, 2, 0, 12), (3, 2, 1, 28)]) ]

theorem ex3K4_checkTCU : checkTCUTailsWithDuals ex1Mat 1266 ex3K4Certs = true := by
  rw [← fastTCUBody8_eq]
  decide

private def ex3K7Trans16 : List (Fin 7 × Fin 7 × Fin 7 × ℕ) :=
  [ (0, 2, 5, 8), (0, 3, 5, 84), (0, 3, 6, 16), (1, 0, 2, 32), (1, 3, 2, 12), (1, 3, 4, 24),
    (1, 3, 5, 12), (1, 6, 2, 16), (2, 0, 6, 100), (2, 3, 1, 100), (2, 5, 6, 92), (2, 6, 4, 8),
    (3, 0, 2, 16), (3, 5, 0, 4), (4, 0, 1, 52), (4, 2, 6, 16), (4, 3, 6, 84), (4, 5, 1, 8),
    (5, 0, 2, 28), (5, 1, 0, 60), (5, 3, 4, 40), (6, 1, 3, 20), (6, 4, 5, 92),
    (6, 5, 1, 32) ]

private def ex3K7Trans32 : List (Fin 7 × Fin 7 × Fin 7 × ℕ) :=
  [ (0, 2, 5, 8), (0, 3, 5, 8), (0, 3, 6, 92), (1, 0, 2, 36), (1, 3, 2, 8), (1, 3, 5, 32),
    (1, 6, 2, 16), (2, 0, 1, 100), (2, 3, 1, 100), (2, 5, 6, 92), (3, 0, 2, 12), (4, 1, 5, 20),
    (4, 3, 6, 8), (5, 0, 2, 28), (5, 1, 0, 56), (5, 3, 4, 40), (6, 1, 3, 28), (6, 3, 5, 60),
    (6, 4, 0, 60), (6, 4, 1, 40) ]

private def ex3K7Trans128 : List (Fin 7 × Fin 7 × Fin 7 × ℕ) :=
  [ (0, 1, 3, 6), (0, 3, 6, 82), (0, 4, 2, 4), (0, 6, 5, 158), (1, 0, 6, 24), (1, 3, 2, 44),
    (1, 6, 2, 12), (2, 0, 1, 94), (2, 3, 1, 100), (2, 6, 4, 100), (3, 0, 2, 48), (3, 5, 0, 36),
    (3, 6, 4, 14), (4, 0, 3, 20), (4, 5, 6, 100), (5, 0, 3, 4), (5, 0, 4, 20), (5, 4, 0, 40),
    (5, 4, 1, 60), (6, 0, 2, 40), (6, 1, 0, 68), (6, 1, 3, 18), (6, 1, 4, 14),
    (6, 3, 5, 58) ]

/-- Tail-submatrix dual certificates for TCU-`7` (`ex:ejemplo_6`). -/
def ex3K7Certs :
    List (ℕ × List (Fin 7 × Fin 7 × ℕ) × List (Fin 7 × Fin 7 × Fin 7 × ℕ)) :=
  [ (16, [], ex3K7Trans16), (32, [], ex3K7Trans32), (128, [], ex3K7Trans128) ]

private lemma fastTCUBody8_checkDual {k : ℕ} {target : ℤ}
    {certs : List (ℕ × List (Fin k × Fin k × ℕ) × List (Fin k × Fin k × Fin k × ℕ))}
    {tmask : ℕ} (f : Fin k → Fin 8)
    (comps : List (Fin k × Fin k × ℕ)) (ctrans : List (Fin k × Fin k × Fin k × ℕ))
    (hpop : (fastPop8 tmask != 8 - k) = false)
    (hlb : decide (target ≤
      ((fastInt8 tmask + fastCross8 ((2 ^ 8 - 1) - tmask) tmask : ℕ) : ℤ) +
      (fastLB8 ((2 ^ 8 - 1) - tmask) : ℤ)) = false)
    (hfind : certs.find? (fun e ↦ e.1 == tmask) = some (tmask, comps, ctrans))
    (hlist : maskItems 8 ((2 ^ 8 - 1) - tmask) = List.ofFn f)
    (hdual : checkDual (subMatrix ex1Mat f) comps ctrans
      (target - ((fastInt8 tmask + fastCross8 ((2 ^ 8 - 1) - tmask) tmask : ℕ) : ℤ)) = true) :
    fastTCUBody8 k target certs tmask = true := by
  dsimp only [fastTCUBody8]
  rw [hpop, ite_eq_right_iff.2 (fun h ↦ by cases h)]
  rw [hlb, ite_eq_right_iff.2 (fun h ↦ by cases h)]
  have hlen : (maskItems 8 ((2 ^ 8 - 1) - tmask)).length = k := by
    rw [hlist, List.length_ofFn]
  rw [dite_eq_left hlen, hfind]
  dsimp only
  have hf_eq : (fun i : Fin k ↦
      (maskItems 8 ((2 ^ 8 - 1) - tmask))[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)) = f := by
    funext i
    simp only [hlist, List.getElem_ofFn]
  rw [hf_eq]
  exact hdual

theorem ex3K7_checkTCU : checkTCUTailsWithDuals ex1Mat 1158 ex3K7Certs = true := by
  rw [← fastTCUBody8_eq]
  refine submasksAll_of_exceptions 8 (2 ^ 8 - 1) (fastTCUBody8 7 1158 ex3K7Certs) [16, 32, 128]
    (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact fastTCUBody8_checkDual ![0, 1, 2, 3, 5, 6, 7] [] ex3K7Trans16
      (by decide) (by decide) rfl (by decide) (by decide +kernel)
  · exact fastTCUBody8_checkDual ![0, 1, 2, 3, 4, 6, 7] [] ex3K7Trans32
      (by decide) (by decide) rfl (by decide) (by decide +kernel)
  · exact fastTCUBody8_checkDual ![0, 1, 2, 3, 4, 5, 6] [] ex3K7Trans128
      (by decide) (by decide) rfl (by decide) (by decide +kernel)

theorem ex6_checkFairBnB :
    checkFairBnB ex1Mat 141 1186 (some [4, 75, 144, 32]) = true := by
  rw [checkFairBnB_def, ← fastFairBnBAux8_eq]
  decide

end

end Papers.arxiv_2511_19345
