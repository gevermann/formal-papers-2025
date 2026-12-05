module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import Papers.arxiv_2503_09983.BinaryStream
public import Papers.arxiv_2503_09983.Encodings
public import Papers.arxiv_2503_09983.Languages

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_09983.BinaryPolyTime
import Papers.arxiv_2503_09983.ScalarNP

/-!
# Bounded Witness Bounds and Clamped Binary Matrix Primitives for Tropical $\mathrm{NP}$

This module develops the bounded-witness theorems (`kpMaxPlus_bounded_witness`,
`kpMaxTimes_bounded_witness`) and target-clamped polynomial-time binary matrix multiplication
combinators (`clampMaxPlus`, `clampMaxTimes`, `clampedMatMulState`,
`computableInPolyTime_clampedMatMulState`, `computableInPolyTime_binListEntry_getD`,
`computableInPolyTime_buildBinNatList`) needed to prove $\mathrm{NP}$ membership for all four
tropical matrix knapsack and subset-sum languages in `Papers.arxiv_2503_09983.TropicalNP3`,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_09983.kpMaxPlus_bounded_witness`,
  `Papers.arxiv_2503_09983.kpMaxTimes_bounded_witness`.
- `Papers.arxiv_2503_09983.clampMaxPlus`,
  `Papers.arxiv_2503_09983.clampMaxTimes`,
  `Papers.arxiv_2503_09983.clampMaxPlus_mulMaxPlus`,
  `Papers.arxiv_2503_09983.clampMaxTimes_mulMaxTimes`.
- `Papers.arxiv_2503_09983.clampedMatMulState`,
  `Papers.arxiv_2503_09983.clampedStep_mulMaxPlus`,
  `Papers.arxiv_2503_09983.clampedStep_maxTimes`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binListEntry_getD`,
  `Papers.arxiv_2503_09983.computableInPolyTime_buildBinNatList`,
  `Papers.arxiv_2503_09983.computableInPolyTime_clampedMatMulState`.

## Source correspondence

- Section 3, Lemmas 2--5 (`\label{Lemma11}`--`\label{Lemma14}`, lines 362--422):
  witness exponent bounds and target-clamped matrix arithmetic infrastructure.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability Turing

section LocalDSL

lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

lemma hBinRaw {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNat (f x)) :=
  hf.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)

lemma reencodeOutBin {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (h : ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNat (f x))) :
    ComputableInPolyTime ea encodeBinaryNat f := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun x ↦ M.outputsFun x }⟩

lemma list_range_add' (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append, List.map_singleton,
      List.append_assoc]

lemma list_range_succ_cons (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.range_succ, ih]
    conv_rhs => rw [List.range_succ]
    simp

lemma getD_flatMap_uniform {α β : Type*} (L : List α) (f : α → List β) (m : ℕ)
    (hm : ∀ a ∈ L, (f a).length = m) (q : ℕ) (hq : q < L.length) (r : ℕ) (hr : r < m) (d : β) :
    (L.flatMap f).getD (q * m + r) d = (f L[q]).getD r d := by
  induction L generalizing q with
  | nil => simp at hq
  | cons a L ih =>
    have ha_len : (f a).length = m := hm a (by simp)
    rw [List.flatMap_cons]
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        List.getD_eq_getElem?_getD]
    | succ q' =>
      have hq' : q' < L.length := by simpa using hq
      have hm' : ∀ x ∈ L, (f x).length = m := fun x hx ↦ hm x (by simp [hx])
      have hsub : (q' + 1) * m + r = m + (q' * m + r) := by ring
      rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ha_len,
        Nat.add_sub_cancel_left]
      simpa [List.getD_eq_getElem?_getD] using ih hm' q' hq'

end LocalDSL

/-! ### Bounded Witness Existence for Knapsack (Lemmas 4--5) -/

private lemma powMaxPlus_all_zero {k : ℕ} [NeZero k] (W : MaxPlusMat k) (x : ℕ) (hx : 1 ≤ x)
    (hW : ∀ i j : Fin k, W i j = 0) : powMaxPlus W x = W := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hx
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d + 1 + 1 = (d + 1) + 1 by omega, powMaxPlus_succ W (by omega), ih (by omega)]
    ext i j; rw [mulMaxPlus_apply]
    have h0 : ∀ l : Fin k, W i l + W l j = 0 := fun l ↦ by rw [hW i l, hW l j]
    simp [h0, hW i j]

private lemma powMaxPlus_ge_div_two_of_entry_pos {k : ℕ} [NeZero k] (W : MaxPlusMat k)
    (i₀ j₀ : Fin k) (hpos : 1 ≤ W i₀ j₀) :
    ∀ x : ℕ, 1 ≤ x → (x + 1) / 2 ≤ powMaxPlus W x i₀ j₀ := by
  intro x hx
  have hstep2 : ∀ M : MaxPlusMat k, M i₀ j₀ + 1 ≤ mulMaxPlus (mulMaxPlus M W) W i₀ j₀ := by
    intro M
    have h1 : M i₀ j₀ + W j₀ i₀ ≤ mulMaxPlus M W i₀ i₀ := by
      rw [mulMaxPlus_apply]
      exact Finset.le_sup' (fun l : Fin k ↦ M i₀ l + W l i₀) (Finset.mem_univ j₀)
    have h2 : mulMaxPlus M W i₀ i₀ + W i₀ j₀ ≤ mulMaxPlus (mulMaxPlus M W) W i₀ j₀ := by
      rw [mulMaxPlus_apply]
      exact Finset.le_sup' (fun l : Fin k ↦ mulMaxPlus M W i₀ l + W l j₀) (Finset.mem_univ i₀)
    omega
  have hodd : ∀ m : ℕ, m + 1 ≤ powMaxPlus W (2 * m + 1) i₀ j₀ := by
    intro m
    induction m with
    | zero => simpa using hpos
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
        powMaxPlus_succ W (by omega), powMaxPlus_succ W (by omega)]
      have h := hstep2 (powMaxPlus W (2 * m + 1))
      omega
  have hmono : ∀ a : ℕ, 1 ≤ a → ∀ i j : Fin k, powMaxPlus W a i j ≤ powMaxPlus W (a + 1) i j := by
    intro a ha i j
    rw [powMaxPlus_succ W ha]
    exact entry_le_mulMaxPlus_left (powMaxPlus W a) W i j
  rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · omega
    · have h2m : m + m = (2 * (m - 1) + 1) + 1 := by omega
      have hdiv : (m + m + 1) / 2 = m := by omega
      rw [hdiv, h2m]
      have h1 := hodd (m - 1)
      have h2 := hmono (2 * (m - 1) + 1) (by omega) i₀ j₀
      omega
  · have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv]
    exact hodd m

/-- Bounded witness existence for `kpMaxPlus k`: any solvable instance `I` has a witness with
every exponent at most `2 * maxEntryMaxPlus I.target + 1`. -/
theorem kpMaxPlus_bounded_witness {k : ℕ} [NeZero k] {I : TropInst (MaxPlusMat k)}
    (hI : I ∈ kpMaxPlus k) :
    ∃ exps : List ℕ, exps.length = I.weights.length ∧
      (∀ x ∈ exps, x ≤ 2 * maxEntryMaxPlus I.target + 1) ∧
      evalSubprod mulMaxPlus powMaxPlus I.weights exps = some I.target := by
  rw [mem_kpMaxPlus_iff] at hI
  rcases hI with ⟨exps, hlen, heval⟩
  let B := 2 * maxEntryMaxPlus I.target + 1
  have hmax_left : ∀ A C : MaxPlusMat k, maxEntryMaxPlus A ≤ maxEntryMaxPlus (mulMaxPlus A C) := by
    intro A C
    rw [maxEntryMaxPlus_le_iff]
    intro i j
    exact (entry_le_mulMaxPlus_left A C i j).trans (entry_le_maxEntryMaxPlus _ i j)
  have hmax_right : ∀ A C : MaxPlusMat k, maxEntryMaxPlus C ≤ maxEntryMaxPlus (mulMaxPlus A C) := by
    intro A C
    rw [maxEntryMaxPlus_le_iff]
    intro i j
    exact (entry_le_mulMaxPlus_right A C i j).trans (entry_le_maxEntryMaxPlus _ i j)
  have heval_none : ∀ (ws' : List (MaxPlusMat k)) (xs' : List ℕ),
      xs'.length = ws'.length →
      evalSubprod mulMaxPlus powMaxPlus ws' xs' = none →
      evalSubprod mulMaxPlus powMaxPlus ws'
        (List.zipWith (fun (_ : MaxPlusMat k) x ↦ if x ≤ B then x else 1) ws' xs') = none := by
    intro ws'
    induction ws' with
    | nil =>
      intro xs' hxs' _
      cases xs' <;> simp at hxs' ⊢
    | cons W' ws' ih' =>
      intro xs' hxs' hsub
      cases xs' with
      | nil => simp at hxs'
      | cons y ys =>
        cases y with
        | zero =>
          simp only [evalSubprod_cons_zero] at hsub
          simp only [List.zipWith_cons_cons, show (0 : ℕ) ≤ B by omega, ↓reduceIte,
            evalSubprod_cons_zero]
          exact ih' ys (by simpa using hxs') hsub
        | succ y' =>
          rw [evalSubprod_cons_succ] at hsub
          cases heq : evalSubprod mulMaxPlus powMaxPlus ws' ys with
          | none => simp [heq] at hsub
          | some _ => simp [heq] at hsub
  have hclamp : ∀ (ws : List (MaxPlusMat k)) (es : List ℕ) (P : MaxPlusMat k),
      es.length = ws.length →
      evalSubprod mulMaxPlus powMaxPlus ws es = some P →
      maxEntryMaxPlus P ≤ maxEntryMaxPlus I.target →
      evalSubprod mulMaxPlus powMaxPlus ws
        (List.zipWith (fun (_ : MaxPlusMat k) x ↦ if x ≤ B then x else 1) ws es) = some P := by
    intro ws
    induction ws with
    | nil =>
      intro es P hlen' hev _
      cases es with
      | nil => exact hev
      | cons _ _ => simp at hlen'
    | cons W ws ih =>
      intro es P hlen' hev hP
      cases es with
      | nil => simp at hlen'
      | cons x xs =>
        have hxs : xs.length = ws.length := by simpa using hlen'
        cases x with
        | zero =>
          simp only [List.zipWith_cons_cons, show (0 : ℕ) ≤ B by omega, ↓reduceIte,
            evalSubprod_cons_zero] at hev ⊢
          exact ih xs P hxs hev hP
        | succ x' =>
          have hxpos : 1 ≤ x' + 1 := by omega
          rw [evalSubprod_cons_succ] at hev
          have hreplace : maxEntryMaxPlus (powMaxPlus W (x' + 1)) ≤ maxEntryMaxPlus P →
              ¬ (x' + 1 ≤ B) → powMaxPlus W (x' + 1) = powMaxPlus W 1 := by
            intro hmax hgt
            have hzero : ∀ i j : Fin k, W i j = 0 := by
              intro i j
              by_contra hne
              have hpos : 1 ≤ W i j := Nat.pos_of_ne_zero hne
              have hlb := powMaxPlus_ge_div_two_of_entry_pos W i j hpos (x' + 1) hxpos
              have hub := entry_le_maxEntryMaxPlus (powMaxPlus W (x' + 1)) i j
              omega
            rw [powMaxPlus_all_zero W (x' + 1) hxpos hzero, powMaxPlus_one]
          cases hsub : evalSubprod mulMaxPlus powMaxPlus ws xs with
          | none =>
            rw [hsub] at hev
            simp only [Option.some.injEq] at hev
            have heval_nil := heval_none ws xs hxs hsub
            rw [List.zipWith_cons_cons]
            by_cases hle : x' + 1 ≤ B
            · simp only [hle, ↓reduceIte]
              rw [evalSubprod_cons_succ, heval_nil, hev]
            · simp only [hle, ↓reduceIte]
              rw [show (1 : ℕ) = 0 + 1 from rfl, evalSubprod_cons_succ, heval_nil]
              have h1 := hreplace (by rw [hev]) hle
              dsimp only
              rw [← h1, hev]
          | some R =>
            rw [hsub] at hev
            simp only [Option.some.injEq] at hev
            have hR_le : maxEntryMaxPlus R ≤ maxEntryMaxPlus P := by
              rw [← hev]; exact hmax_right (powMaxPlus W (x' + 1)) R
            have hpow_le : maxEntryMaxPlus (powMaxPlus W (x' + 1)) ≤ maxEntryMaxPlus P := by
              rw [← hev]; exact hmax_left (powMaxPlus W (x' + 1)) R
            have ihR := ih xs R hxs hsub (hR_le.trans hP)
            rw [List.zipWith_cons_cons]
            by_cases hle : x' + 1 ≤ B
            · simp only [hle, ↓reduceIte]
              rw [evalSubprod_cons_succ, ihR]
              exact congrArg some hev
            · simp only [hle, ↓reduceIte]
              rw [show (1 : ℕ) = 0 + 1 from rfl, evalSubprod_cons_succ, ihR]
              have h1 := hreplace hpow_le hle
              dsimp only
              rw [← h1]
              exact congrArg some hev
  refine ⟨List.zipWith (fun _ x ↦ if x ≤ B then x else 1) I.weights exps, by simp [hlen], ?_,
    hclamp I.weights exps I.target hlen heval le_rfl⟩
  intro x hx
  rw [List.mem_iff_get] at hx
  rcases hx with ⟨idx, rfl⟩
  simp only [List.get_eq_getElem, List.getElem_zipWith]
  split_ifs with h
  · exact h
  · omega

private lemma powMaxTimes_all_one {k : ℕ} [NeZero k] (W : MaxTimesMat k) (x : ℕ) (hx : 1 ≤ x)
    (hW : ∀ i j : Fin k, W i j = 1) : powMaxTimes W x = W := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hx
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d + 1 + 1 = (d + 1) + 1 by omega, powMaxTimes_succ W (by omega), ih (by omega)]
    ext i j; apply PNat.eq; rw [coe_mulMaxTimes_apply]
    have h1 : ∀ l : Fin k, (W i l : ℕ) * (W l j : ℕ) = 1 := fun l ↦ by
      rw [hW i l, hW l j]; rfl
    simp [h1, hW i j]

private lemma powMaxTimes_ge_two_pow_div_two_of_entry_gt_one {k : ℕ} [NeZero k] (W : MaxTimesMat k)
    (i₀ j₀ : Fin k) (hgt : 2 ≤ (W i₀ j₀ : ℕ)) :
    ∀ x : ℕ, 1 ≤ x → 2 ^ ((x + 1) / 2) ≤ (powMaxTimes W x i₀ j₀ : ℕ) := by
  intro x hx
  have hstep2 : ∀ M : MaxTimesMat k,
      2 * (M i₀ j₀ : ℕ) ≤ (mulMaxTimes (mulMaxTimes M W) W i₀ j₀ : ℕ) := by
    intro M
    have h1 : (M i₀ j₀ : ℕ) * (W j₀ i₀ : ℕ) ≤ (mulMaxTimes M W i₀ i₀ : ℕ) := by
      rw [coe_mulMaxTimes_apply]
      exact Finset.le_sup' (fun l : Fin k ↦ (M i₀ l : ℕ) * (W l i₀ : ℕ)) (Finset.mem_univ j₀)
    have h2 : (mulMaxTimes M W i₀ i₀ : ℕ) * (W i₀ j₀ : ℕ) ≤
        (mulMaxTimes (mulMaxTimes M W) W i₀ j₀ : ℕ) := by
      have h2' := coe_mulMaxTimes_apply (mulMaxTimes M W) W i₀ j₀
      rw [h2']
      exact Finset.le_sup' (fun l : Fin k ↦ (mulMaxTimes M W i₀ l : ℕ) * (W l j₀ : ℕ))
        (Finset.mem_univ i₀)
    have hw1 : 1 ≤ (W j₀ i₀ : ℕ) := (W j₀ i₀).2
    have hm1 : (M i₀ j₀ : ℕ) ≤ (mulMaxTimes M W i₀ i₀ : ℕ) :=
      (Nat.le_mul_of_pos_right _ hw1).trans h1
    have hm2 : 2 * (M i₀ j₀ : ℕ) ≤ (mulMaxTimes M W i₀ i₀ : ℕ) * (W i₀ j₀ : ℕ) := by
      rw [Nat.mul_comm 2 _]
      exact Nat.mul_le_mul hm1 hgt
    exact hm2.trans h2
  have hodd : ∀ m : ℕ, 2 ^ (m + 1) ≤ (powMaxTimes W (2 * m + 1) i₀ j₀ : ℕ) := by
    intro m
    induction m with
    | zero => simpa using hgt
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
        powMaxTimes_succ W (by omega), powMaxTimes_succ W (by omega), pow_succ']
      exact (Nat.mul_le_mul_left 2 ih).trans (hstep2 (powMaxTimes W (2 * m + 1)))
  have hmono : ∀ a : ℕ, 1 ≤ a →
      (powMaxTimes W a i₀ j₀ : ℕ) ≤ (powMaxTimes W (a + 1) i₀ j₀ : ℕ) := by
    intro a ha
    rw [powMaxTimes_succ W ha]
    exact entry_le_mulMaxTimes_left (powMaxTimes W a) W i₀ j₀
  rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · omega
    · have h2m : m + m = (2 * (m - 1) + 1) + 1 := by omega
      have hdiv : (m + m + 1) / 2 = m := by omega
      rw [hdiv, h2m, show m = (m - 1) + 1 by omega]
      exact (hodd (m - 1)).trans (hmono (2 * (m - 1) + 1) (by omega))
  · have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv]
    exact hodd m

/-- Bounded witness existence for `kpMaxTimes k`: any solvable instance `I` has a witness with
every exponent at most `2 * size2Nat (maxEntryMaxTimes I.target) + 1`. -/
theorem kpMaxTimes_bounded_witness {k : ℕ} [NeZero k] {I : TropInst (MaxTimesMat k)}
    (hI : I ∈ kpMaxTimes k) :
    ∃ exps : List ℕ, exps.length = I.weights.length ∧
      (∀ x ∈ exps, x ≤ 2 * size2Nat (maxEntryMaxTimes I.target) + 1) ∧
      evalSubprod mulMaxTimes powMaxTimes I.weights exps = some I.target := by
  rw [mem_kpMaxTimes_iff] at hI
  rcases hI with ⟨exps, hlen, heval⟩
  let B := 2 * size2Nat (maxEntryMaxTimes I.target) + 1
  have hmax_left : ∀ A C : MaxTimesMat k,
      maxEntryMaxTimes A ≤ maxEntryMaxTimes (mulMaxTimes A C) := by
    intro A C
    rw [maxEntryMaxTimes_le_iff]
    intro i j
    exact Nat.le_trans (entry_le_mulMaxTimes_left A C i j)
      (entry_le_maxEntryMaxTimes (mulMaxTimes A C) i j)
  have hmax_right : ∀ A C : MaxTimesMat k,
      maxEntryMaxTimes C ≤ maxEntryMaxTimes (mulMaxTimes A C) := by
    intro A C
    rw [maxEntryMaxTimes_le_iff]
    intro i j
    exact Nat.le_trans (entry_le_mulMaxTimes_right A C i j)
      (entry_le_maxEntryMaxTimes (mulMaxTimes A C) i j)
  have heval_none : ∀ (ws' : List (MaxTimesMat k)) (xs' : List ℕ),
      xs'.length = ws'.length →
      evalSubprod mulMaxTimes powMaxTimes ws' xs' = none →
      evalSubprod mulMaxTimes powMaxTimes ws'
        (List.zipWith (fun (_ : MaxTimesMat k) x ↦ if x ≤ B then x else 1) ws' xs') = none := by
    intro ws'
    induction ws' with
    | nil =>
      intro xs' hxs' _
      cases xs' <;> simp at hxs' ⊢
    | cons W' ws' ih' =>
      intro xs' hxs' hsub
      cases xs' with
      | nil => simp at hxs'
      | cons y ys =>
        cases y with
        | zero =>
          simp only [evalSubprod_cons_zero] at hsub
          simp only [List.zipWith_cons_cons, show (0 : ℕ) ≤ B by omega, ↓reduceIte,
            evalSubprod_cons_zero]
          exact ih' ys (by simpa using hxs') hsub
        | succ y' =>
          rw [evalSubprod_cons_succ] at hsub
          cases heq : evalSubprod mulMaxTimes powMaxTimes ws' ys with
          | none => simp [heq] at hsub
          | some _ => simp [heq] at hsub
  have hclamp : ∀ (ws : List (MaxTimesMat k)) (es : List ℕ) (P : MaxTimesMat k),
      es.length = ws.length →
      evalSubprod mulMaxTimes powMaxTimes ws es = some P →
      maxEntryMaxTimes P ≤ maxEntryMaxTimes I.target →
      evalSubprod mulMaxTimes powMaxTimes ws
        (List.zipWith (fun (_ : MaxTimesMat k) x ↦ if x ≤ B then x else 1) ws es) = some P := by
    intro ws
    induction ws with
    | nil =>
      intro es P hlen' hev _
      cases es with
      | nil => exact hev
      | cons _ _ => simp at hlen'
    | cons W ws ih =>
      intro es P hlen' hev hP
      cases es with
      | nil => simp at hlen'
      | cons x xs =>
        have hxs : xs.length = ws.length := by simpa using hlen'
        cases x with
        | zero =>
          simp only [List.zipWith_cons_cons, show (0 : ℕ) ≤ B by omega, ↓reduceIte,
            evalSubprod_cons_zero] at hev ⊢
          exact ih xs P hxs hev hP
        | succ x' =>
          have hxpos : 1 ≤ x' + 1 := by omega
          rw [evalSubprod_cons_succ] at hev
          have hreplace : maxEntryMaxTimes (powMaxTimes W (x' + 1)) ≤ maxEntryMaxTimes P →
              ¬ (x' + 1 ≤ B) → powMaxTimes W (x' + 1) = powMaxTimes W 1 := by
            intro hmax hgt
            have hone : ∀ i j : Fin k, W i j = 1 := by
              intro i j
              by_contra hne
              have hgt1 : 2 ≤ (W i j : ℕ) := by
                have hpos : 1 ≤ (W i j : ℕ) := (W i j).2
                have hne1 : (W i j : ℕ) ≠ 1 := fun h ↦ hne (PNat.coe_inj.mp h)
                omega
              have hlb :=
                powMaxTimes_ge_two_pow_div_two_of_entry_gt_one W i j hgt1 (x' + 1) hxpos
              have hub := entry_le_maxEntryMaxTimes (powMaxTimes W (x' + 1)) i j
              have hlt : maxEntryMaxTimes I.target <
                  2 ^ size2Nat (maxEntryMaxTimes I.target) := by
                rw [← length_encodeBinaryNat_eq_size2Nat]
                exact lt_two_pow_length_encodeBinaryNat _
              have hexp : size2Nat (maxEntryMaxTimes I.target) ≤ (x' + 1 + 1) / 2 := by omega
              have hpow_le : 2 ^ size2Nat (maxEntryMaxTimes I.target) ≤
                  2 ^ ((x' + 1 + 1) / 2) :=
                Nat.pow_le_pow_right (by decide) hexp
              exact absurd ((hpow_le.trans hlb).trans (hub.trans (hmax.trans hP)))
                (not_le_of_gt hlt)
            rw [powMaxTimes_all_one W (x' + 1) hxpos hone, powMaxTimes_one]
          cases hsub : evalSubprod mulMaxTimes powMaxTimes ws xs with
          | none =>
            rw [hsub] at hev
            simp only [Option.some.injEq] at hev
            have heval_nil := heval_none ws xs hxs hsub
            rw [List.zipWith_cons_cons]
            by_cases hle : x' + 1 ≤ B
            · simp only [hle, ↓reduceIte]
              rw [evalSubprod_cons_succ, heval_nil, hev]
            · simp only [hle, ↓reduceIte]
              rw [show (1 : ℕ) = 0 + 1 from rfl, evalSubprod_cons_succ, heval_nil]
              have h1 := hreplace (by rw [hev]) hle
              dsimp only
              rw [← h1, hev]
          | some R =>
            rw [hsub] at hev
            simp only [Option.some.injEq] at hev
            have hR_le : maxEntryMaxTimes R ≤ maxEntryMaxTimes P := by
              rw [← hev]; exact hmax_right (powMaxTimes W (x' + 1)) R
            have hpow_le : maxEntryMaxTimes (powMaxTimes W (x' + 1)) ≤ maxEntryMaxTimes P := by
              rw [← hev]; exact hmax_left (powMaxTimes W (x' + 1)) R
            have ihR := ih xs R hxs hsub (hR_le.trans hP)
            rw [List.zipWith_cons_cons]
            by_cases hle : x' + 1 ≤ B
            · simp only [hle, ↓reduceIte]
              rw [evalSubprod_cons_succ, ihR]
              exact congrArg some hev
            · simp only [hle, ↓reduceIte]
              rw [show (1 : ℕ) = 0 + 1 from rfl, evalSubprod_cons_succ, ihR]
              have h1 := hreplace hpow_le hle
              dsimp only
              rw [← h1]
              exact congrArg some hev
  refine ⟨List.zipWith (fun _ x ↦ if x ≤ B then x else 1) I.weights exps, by simp [hlen], ?_,
    hclamp I.weights exps I.target hlen heval le_rfl⟩
  intro x hx
  rw [List.mem_iff_get] at hx
  rcases hx with ⟨idx, rfl⟩
  simp only [List.get_eq_getElem, List.getElem_zipWith]
  split_ifs with h
  · exact h
  · omega

/-! ### Target-Clamped Binary Matrix Operations and Repeated Squaring (Lemmas 2--5) -/

private lemma foldl_max_eq_fin_sup' {k : ℕ} [NeZero k] (f : Fin k → ℕ) :
    (List.range k).foldl (fun acc l ↦ max acc (f ⟨l % k, Nat.mod_lt l (NeZero.pos k)⟩)) 0 =
      Finset.univ.sup' Finset.univ_nonempty f := by
  have hgen : ∀ n : ℕ, n ≤ k →
      (List.range n).foldl (fun acc l ↦ max acc (f ⟨l % k, Nat.mod_lt l (NeZero.pos k)⟩)) 0 =
        if hn : n = 0 then 0 else
          (Finset.filter (fun l : Fin k ↦ l.1 < n) Finset.univ).sup'
            ⟨⟨0, NeZero.pos k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hn⟩⟩
            f := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hn)]
      have hfin : (⟨n % k, Nat.mod_lt n (NeZero.pos k)⟩ : Fin k) = ⟨n, hn⟩ := by
        ext; exact Nat.mod_eq_of_lt hn
      rw [hfin]
      by_cases hn0 : n = 0
      · subst hn0
        have hun : Finset.filter (fun l : Fin k ↦ l.1 < 1) Finset.univ = {⟨0, hn⟩} := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        have hmem0 : (⟨0, hn⟩ : Fin k) ∈ Finset.filter (fun l : Fin k ↦ l.1 < 1) Finset.univ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩
        have hsup : (Finset.filter (fun l : Fin k ↦ l.1 < 1) Finset.univ).sup'
            ⟨⟨0, NeZero.pos k⟩, hmem0⟩ f = f ⟨0, hn⟩ := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun l hl ↦ ?_
            rw [hun, Finset.mem_singleton] at hl; subst hl; exact le_rfl
          · exact Finset.le_sup' f hmem0
        rw [dite_eq_left rfl, dite_eq_right (Nat.succ_ne_zero 0), hsup]
        exact Nat.zero_max _
      · have hne_n : (Finset.filter (fun l : Fin k ↦ l.1 < n) Finset.univ).Nonempty :=
          ⟨⟨0, NeZero.pos k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hn0⟩⟩
        rw [dite_eq_right hn0, dite_eq_right (Nat.succ_ne_zero n)]
        have hflt : Finset.filter (fun l : Fin k ↦ l.1 < n + 1) Finset.univ =
            insert ⟨n, hn⟩ (Finset.filter (fun l : Fin k ↦ l.1 < n) Finset.univ) := by
          ext l; simp [Fin.ext_iff]; omega
        have hsup : (Finset.filter (fun l : Fin k ↦ l.1 < n + 1) Finset.univ).sup'
            ⟨⟨0, NeZero.pos k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_succ n⟩⟩ f =
            max ((Finset.filter (fun l : Fin k ↦ l.1 < n) Finset.univ).sup' hne_n f)
              (f ⟨n, hn⟩) := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun l hl ↦ ?_
            rw [hflt, Finset.mem_insert] at hl
            rcases hl with rfl | hl
            · exact le_max_right _ _
            · exact le_max_of_le_left (Finset.le_sup' f hl)
          · refine max_le (Finset.sup'_le _ _ fun l hl ↦ ?_) ?_
            · exact Finset.le_sup' f (by rw [hflt, Finset.mem_insert]; exact Or.inr hl)
            · exact Finset.le_sup' f (by rw [hflt, Finset.mem_insert]; exact Or.inl rfl)
        exact hsup.symm
  have hk0 : k ≠ 0 := NeZero.ne k
  rw [hgen k le_rfl, dite_eq_right hk0]
  congr 1
  ext l
  simp

private lemma min_bound_sup'_eq {k : ℕ} [NeZero k] (B : ℕ) (f : Fin k → ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun l ↦ min (B + 1) (f l)) =
      min (B + 1) (Finset.univ.sup' Finset.univ_nonempty f) := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (Finset.le_sup' f (Finset.mem_univ l)))
  · obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    rw [hl]
    exact Finset.le_sup' (fun l' : Fin k ↦ min (B + 1) (f l')) (Finset.mem_univ l)

/-- Clamps every entry of `A : MaxPlusMat k` above at `B + 1`. -/
def clampMaxPlus {k : ℕ} (B : ℕ) (A : MaxPlusMat k) : MaxPlusMat k :=
  fun i j ↦ min (B + 1) (A i j)

/-- Clamps every entry of `A : MaxTimesMat k` above at `B + 1` as a `MaxPlusMat k`. -/
def clampMaxTimes {k : ℕ} (B : ℕ) (A : MaxTimesMat k) : MaxPlusMat k :=
  fun i j ↦ min (B + 1) (A i j : ℕ)

lemma clampMaxPlus_mulMaxPlus {k : ℕ} [NeZero k] (B : ℕ) (A C : MaxPlusMat k) :
    clampMaxPlus B (mulMaxPlus A C) =
      clampMaxPlus B (mulMaxPlus (clampMaxPlus B A) (clampMaxPlus B C)) := by
  ext i j
  simp only [clampMaxPlus, mulMaxPlus_apply]
  rw [← min_bound_sup'_eq, ← min_bound_sup'_eq]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    refine le_trans ?_ (Finset.le_sup' (fun l' : Fin k ↦
      min (B + 1) (min (B + 1) (A i l') + min (B + 1) (C l' j))) (Finset.mem_univ l))
    omega
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    refine le_trans ?_ (Finset.le_sup' (fun l' : Fin k ↦
      min (B + 1) (A i l' + C l' j)) (Finset.mem_univ l))
    omega

lemma clampMaxTimes_mulMaxTimes {k : ℕ} [NeZero k] (B : ℕ)
    (A C : MaxTimesMat k) :
    clampMaxTimes B (mulMaxTimes A C) =
      (fun i j : Fin k ↦
        min (B + 1) (Finset.univ.sup' Finset.univ_nonempty
          fun l ↦ clampMaxTimes B A i l * clampMaxTimes B C l j)) := by
  ext i j
  simp only [clampMaxTimes]
  rw [coe_mulMaxTimes_apply, ← min_bound_sup'_eq, ← min_bound_sup'_eq]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    refine le_trans ?_ (Finset.le_sup' (fun l' : Fin k ↦
      min (B + 1) (min (B + 1) (A i l' : ℕ) * min (B + 1) (C l' j : ℕ))) (Finset.mem_univ l))
    by_cases hA : (A i l : ℕ) ≤ B + 1 <;> by_cases hC : (C l j : ℕ) ≤ B + 1
    · simp [min_eq_right hA, min_eq_right hC]
    · have ha1 : 1 ≤ (A i l : ℕ) := (A i l).2
      have hcgt : B + 1 < (C l j : ℕ) := by omega
      have hprod : B + 1 ≤ (A i l : ℕ) * (B + 1) := Nat.le_mul_of_pos_left _ ha1
      have hprod2 : B + 1 ≤ (A i l : ℕ) * (C l j : ℕ) :=
        hprod.trans (Nat.mul_le_mul_left _ hcgt.le)
      rw [min_eq_left hprod2, min_eq_right hA, min_eq_left hcgt.le, min_eq_left hprod]
    · have hc1 : 1 ≤ (C l j : ℕ) := (C l j).2
      have hagt : B + 1 < (A i l : ℕ) := by omega
      have hprod : B + 1 ≤ (B + 1) * (C l j : ℕ) := Nat.le_mul_of_pos_right _ hc1
      have hprod2 : B + 1 ≤ (A i l : ℕ) * (C l j : ℕ) :=
        hprod.trans (Nat.mul_le_mul_right _ hagt.le)
      rw [min_eq_left hprod2, min_eq_left hagt.le, min_eq_right hC, min_eq_left hprod]
    · have hagt : B + 1 < (A i l : ℕ) := by omega
      have hcgt : B + 1 < (C l j : ℕ) := by omega
      have hprod : B + 1 ≤ (B + 1) * (B + 1) := Nat.le_mul_self _
      have hprod2 : B + 1 ≤ (A i l : ℕ) * (C l j : ℕ) :=
        hprod.trans (Nat.mul_le_mul hagt.le hcgt.le)
      rw [min_eq_left hprod2, min_eq_left hagt.le, min_eq_left hcgt.le, min_eq_left hprod]
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    refine le_trans ?_ (Finset.le_sup' (fun l' : Fin k ↦
      min (B + 1) ((A i l' : ℕ) * (C l' j : ℕ))) (Finset.mem_univ l))
    exact min_le_min_left _ (Nat.mul_le_mul (min_le_right _ _) (min_le_right _ _))

/-- Row-major flat-list state update for target-clamped max-plus (`isPlus = true`) or max-times
(`isPlus = false`) matrix multiplication at threshold `B + 1`. -/
def clampedMatMulState (isPlus : Bool) (k B : ℕ) (A L : List ℕ) : List ℕ :=
  (List.range k).flatMap fun i ↦
    (List.range k).map fun j ↦
      (List.range k).foldl
        (fun acc l ↦
          let x := A.getD (i * k + l) 0
          let y := L.getD (l * k + j) 0
          let val := if isPlus then x + y else x * y
          max acc (min (B + 1) val))
        0

lemma length_clampedMatMulState (isPlus : Bool) (k B : ℕ) (A L : List ℕ) :
    (clampedMatMulState isPlus k B A L).length = k ^ 2 := by
  simp [clampedMatMulState, List.length_flatMap, List.map_const', sq]

lemma clampedMatMulState_getD {isPlus : Bool} {k B : ℕ} (A L : List ℕ) {i j : ℕ}
    (hi : i < k) (hj : j < k) :
    (clampedMatMulState isPlus k B A L).getD (i * k + j) 0 =
      (List.range k).foldl
        (fun acc l ↦
          let x := A.getD (i * k + l) 0
          let y := L.getD (l * k + j) 0
          let val := if isPlus then x + y else x * y
          max acc (min (B + 1) val))
        0 := by
  have hlen : ∀ r ∈ List.range k,
      ((List.range k).map fun c ↦
        (List.range k).foldl
          (fun acc l ↦
            let x := A.getD (r * k + l) 0
            let y := L.getD (l * k + c) 0
            let val := if isPlus then x + y else x * y
            max acc (min (B + 1) val))
          0).length = k := fun _ _ ↦ by simp
  rw [clampedMatMulState, getD_flatMap_uniform (List.range k) _ k hlen i (by simp [hi]) j hj 0,
    List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

/-- Flattens a `k × k` matrix `A` into a row-major list of length `k ^ 2`. -/
def rowMajorList {k : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin k) α) : List α :=
  (List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦ A i j

lemma rowMajorList_eq_matRowMajorList {k : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin k) α) :
    rowMajorList A = matRowMajorList A := rfl

lemma length_rowMajorList {k : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin k) α) :
    (rowMajorList A).length = k ^ 2 := by
  simp [rowMajorList, List.length_flatMap, List.map_const', sq]

lemma getD_rowMajorList {k : ℕ} {α : Type*} [Inhabited α]
    (A : Matrix (Fin k) (Fin k) α) (i j : Fin k) :
    (rowMajorList A).getD (i.1 * k + j.1) default = A i j := by
  have hrow : ∀ r ∈ List.finRange k, ((List.finRange k).map fun c ↦ A r c).length = k :=
    fun _ _ ↦ by simp
  rw [rowMajorList, getD_flatMap_uniform (List.finRange k) _ k hrow i.1 (by simp)
    j.1 j.2 default]
  simp [List.getD_eq_getElem?_getD, j.2]

private lemma list_foldl_congr {α β : Type*} {l : List α} {f g : β → α → β} {b : β}
    (h : ∀ acc, ∀ a ∈ l, f acc a = g acc a) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h b x List.mem_cons_self]
    exact ih (fun acc a ha ↦ h acc a (List.mem_cons_of_mem _ ha))

lemma clampedStep_mulMaxPlus {k : ℕ} [NeZero k] (B : ℕ) (A C : MaxPlusMat k) :
    clampedMatMulState true k B (rowMajorList (clampMaxPlus B A))
        (rowMajorList (clampMaxPlus B C)) =
      rowMajorList (clampMaxPlus B (mulMaxPlus A C)) := by
  have hlenR : (rowMajorList (clampMaxPlus B (mulMaxPlus A C))).length = k ^ 2 :=
    length_rowMajorList _
  apply List.ext_getElem (by rw [length_clampedMatMulState, hlenR])
  intro idx h1 _
  rw [length_clampedMatMulState] at h1
  have hkpos : 0 < k := NeZero.pos k
  have hi : idx / k < k := by rw [sq] at h1; exact Nat.div_lt_of_lt_mul h1
  have hj : idx % k < k := Nat.mod_lt idx hkpos
  have hidx : idx = (idx / k) * k + (idx % k) := (Nat.div_add_mod' idx k).symm
  rw [← List.getD_eq_getElem _ 0 (by rw [length_clampedMatMulState]; exact h1),
    ← List.getD_eq_getElem _ 0 (by rw [hlenR]; exact h1)]
  conv_lhs => rw [hidx]
  rw [clampedMatMulState_getD _ _ hi hj]
  have hrhs := getD_rowMajorList (clampMaxPlus B (mulMaxPlus A C)) ⟨idx / k, hi⟩ ⟨idx % k, hj⟩
  change (rowMajorList (clampMaxPlus B (mulMaxPlus A C))).getD ((idx / k) * k + (idx % k)) 0 =
    clampMaxPlus B (mulMaxPlus A C) ⟨idx / k, hi⟩ ⟨idx % k, hj⟩ at hrhs
  rw [hidx, hrhs]
  have hdiv : ((idx / k) * k + (idx % k)) / k = idx / k := by rw [← hidx]
  have hmodk : ((idx / k) * k + (idx % k)) % k = idx % k := by rw [← hidx]
  have hfold : (List.range k).foldl
      (fun acc l ↦ max acc (min (B + 1)
        (if True then
          (rowMajorList (clampMaxPlus B A)).getD ((idx / k) * k + l) 0 +
            (rowMajorList (clampMaxPlus B C)).getD (l * k + idx % k) 0
        else
          (rowMajorList (clampMaxPlus B A)).getD ((idx / k) * k + l) 0 *
            (rowMajorList (clampMaxPlus B C)).getD (l * k + idx % k) 0))) 0 =
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin k ↦ min (B + 1)
          (clampMaxPlus B A ⟨idx / k, hi⟩ l + clampMaxPlus B C l ⟨idx % k, hj⟩)) := by
    have hsub : (List.range k).foldl
        (fun acc l ↦ max acc (min (B + 1)
          (if True then
            (rowMajorList (clampMaxPlus B A)).getD ((idx / k) * k + l) 0 +
              (rowMajorList (clampMaxPlus B C)).getD (l * k + idx % k) 0
          else
            (rowMajorList (clampMaxPlus B A)).getD ((idx / k) * k + l) 0 *
              (rowMajorList (clampMaxPlus B C)).getD (l * k + idx % k) 0))) 0 =
        (List.range k).foldl
          (fun acc l ↦ max acc (min (B + 1)
            (clampMaxPlus B A ⟨idx / k, hi⟩ ⟨l % k, Nat.mod_lt l hkpos⟩ +
              clampMaxPlus B C ⟨l % k, Nat.mod_lt l hkpos⟩ ⟨idx % k, hj⟩))) 0 := by
      refine list_foldl_congr fun acc l hl ↦ ?_
      have hlk := List.mem_range.mp hl
      have hmod : (⟨l % k, Nat.mod_lt l hkpos⟩ : Fin k) = ⟨l, hlk⟩ := by
        ext; exact Nat.mod_eq_of_lt hlk
      rw [hmod]
      have hA := getD_rowMajorList (clampMaxPlus B A) ⟨idx / k, hi⟩ ⟨l, hlk⟩
      have hC := getD_rowMajorList (clampMaxPlus B C) ⟨l, hlk⟩ ⟨idx % k, hj⟩
      change (rowMajorList (clampMaxPlus B A)).getD ((idx / k) * k + l) 0 = _ at hA
      change (rowMajorList (clampMaxPlus B C)).getD (l * k + idx % k) 0 = _ at hC
      rw [hA, hC]
      simp
    rw [hsub]
    exact foldl_max_eq_fin_sup'
      (fun l : Fin k ↦ min (B + 1)
        (clampMaxPlus B A ⟨idx / k, hi⟩ l + clampMaxPlus B C l ⟨idx % k, hj⟩))
  have heq := congrFun (congrFun (clampMaxPlus_mulMaxPlus B A C) ⟨idx / k, hi⟩) ⟨idx % k, hj⟩
  simp only [clampMaxPlus, mulMaxPlus_apply] at heq hfold ⊢
  rw [min_bound_sup'_eq] at hfold
  change _ = min (B + 1) (Finset.univ.sup' Finset.univ_nonempty
    fun l : Fin k ↦ clampMaxPlus B A ⟨idx / k, hi⟩ l + clampMaxPlus B C l ⟨idx % k, hj⟩) at hfold
  change min (B + 1) (Finset.univ.sup' Finset.univ_nonempty
      fun l ↦ A ⟨idx / k, hi⟩ l + C l ⟨idx % k, hj⟩) =
    min (B + 1) (Finset.univ.sup' Finset.univ_nonempty
      fun l ↦ clampMaxPlus B A ⟨idx / k, hi⟩ l + clampMaxPlus B C l ⟨idx % k, hj⟩) at heq
  simpa only [hdiv, hmodk] using hfold.trans heq.symm

lemma clampedStep_maxTimes {k : ℕ} [NeZero k] (B : ℕ) (M : MaxPlusMat k)
    (C : MaxTimesMat k) :
    clampedMatMulState false k B (rowMajorList M) (rowMajorList (clampMaxTimes B C)) =
      rowMajorList (fun i j : Fin k ↦
        min (B + 1) (Finset.univ.sup' Finset.univ_nonempty
          fun l ↦ M i l * clampMaxTimes B C l j)) := by
  have hlenR : (rowMajorList (fun i j : Fin k ↦
      min (B + 1) (Finset.univ.sup' Finset.univ_nonempty
        fun l ↦ M i l * clampMaxTimes B C l j))).length = k ^ 2 :=
    length_rowMajorList _
  apply List.ext_getElem (by rw [length_clampedMatMulState, hlenR])
  intro idx h1 _
  rw [length_clampedMatMulState] at h1
  have hkpos : 0 < k := NeZero.pos k
  have hi : idx / k < k := by rw [sq] at h1; exact Nat.div_lt_of_lt_mul h1
  have hj : idx % k < k := Nat.mod_lt idx hkpos
  have hidx : idx = (idx / k) * k + (idx % k) := (Nat.div_add_mod' idx k).symm
  rw [← List.getD_eq_getElem _ 0 (by rw [length_clampedMatMulState]; exact h1),
    ← List.getD_eq_getElem _ 0 (by rw [hlenR]; exact h1)]
  conv_lhs => rw [hidx]
  rw [clampedMatMulState_getD _ _ hi hj]
  have hrhs := getD_rowMajorList
    (fun i j : Fin k ↦
      min (B + 1) (Finset.univ.sup' Finset.univ_nonempty
        fun l ↦ M i l * clampMaxTimes B C l j))
    ⟨idx / k, hi⟩ ⟨idx % k, hj⟩
  change (rowMajorList _).getD ((idx / k) * k + (idx % k)) 0 = _ at hrhs
  rw [hidx, hrhs]
  have hdiv : ((idx / k) * k + (idx % k)) / k = idx / k := by rw [← hidx]
  have hmodk : ((idx / k) * k + (idx % k)) % k = idx % k := by rw [← hidx]
  have hfold : (List.range k).foldl
      (fun acc l ↦ max acc (min (B + 1)
        (if false = true then
          (rowMajorList M).getD ((idx / k) * k + l) 0 +
            (rowMajorList (clampMaxTimes B C)).getD (l * k + idx % k) 0
        else
          (rowMajorList M).getD ((idx / k) * k + l) 0 *
            (rowMajorList (clampMaxTimes B C)).getD (l * k + idx % k) 0))) 0 =
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin k ↦ min (B + 1) (M ⟨idx / k, hi⟩ l * clampMaxTimes B C l ⟨idx % k, hj⟩)) := by
    have hsub : (List.range k).foldl
        (fun acc l ↦ max acc (min (B + 1)
          (if false = true then
            (rowMajorList M).getD ((idx / k) * k + l) 0 +
              (rowMajorList (clampMaxTimes B C)).getD (l * k + idx % k) 0
          else
            (rowMajorList M).getD ((idx / k) * k + l) 0 *
              (rowMajorList (clampMaxTimes B C)).getD (l * k + idx % k) 0))) 0 =
        (List.range k).foldl
          (fun acc l ↦ max acc (min (B + 1)
            (M ⟨idx / k, hi⟩ ⟨l % k, Nat.mod_lt l hkpos⟩ *
              clampMaxTimes B C ⟨l % k, Nat.mod_lt l hkpos⟩ ⟨idx % k, hj⟩))) 0 := by
      refine list_foldl_congr fun acc l hl ↦ ?_
      have hlk := List.mem_range.mp hl
      have hmod : (⟨l % k, Nat.mod_lt l hkpos⟩ : Fin k) = ⟨l, hlk⟩ := by
        ext; exact Nat.mod_eq_of_lt hlk
      rw [hmod]
      have hM : (rowMajorList M).getD ((idx / k) * k + l) 0 =
          M ⟨idx / k, hi⟩ ⟨l, hlk⟩ :=
        getD_rowMajorList M ⟨idx / k, hi⟩ ⟨l, hlk⟩
      have hC : (rowMajorList (clampMaxTimes B C)).getD (l * k + idx % k) 0 =
          clampMaxTimes B C ⟨l, hlk⟩ ⟨idx % k, hj⟩ :=
        getD_rowMajorList (clampMaxTimes B C) ⟨l, hlk⟩ ⟨idx % k, hj⟩
      rw [ite_eq_right (by decide), hM, hC]
    rw [hsub]
    exact foldl_max_eq_fin_sup'
      (fun l : Fin k ↦ min (B + 1) (M ⟨idx / k, hi⟩ l * clampMaxTimes B C l ⟨idx % k, hj⟩))
  simpa only [hdiv, hmodk, min_bound_sup'_eq] using hfold

lemma encodeBinaryNatList_eq_flatMap (xs : List ℕ) :
    encodeBinaryNatList xs =
      xs.flatMap fun n ↦ (encodeBinaryNat n).flatMap (fun b ↦ [true, b]) ++ [false, false] := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [encodeBinaryNatList_cons, List.flatMap_cons, ih]

private lemma pairDecode_encodeBinaryNatList_eq (xs : List ℕ) :
    pairDecode (encodeBinaryNatList xs) =
      xs.flatMap fun n ↦ (encodeBinaryNat n).map Sum.inl ++ [Sum.inr false] := by
  have hchunk : ∀ (bs r : List Bool),
      pairDecode (bs.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r) =
        bs.map Sum.inl ++ Sum.inr false :: pairDecode r := fun bs r ↦ by
    induction bs with
    | nil => simp
    | cons _ _ ih => simpa [List.append_assoc] using ih
  induction xs with
  | nil => simp
  | cons x xs ih => rw [encodeBinaryNatList_cons, hchunk, ih]; simp [List.append_assoc]

private lemma countSep_append_left (pre post : List (Bool ⊕ Bool)) (p : ℕ)
    (hp : p ≤ pre.length) :
    ((List.range p).filter fun q ↦ decide ((pre ++ post)[q]? = some (.inr false))).length =
      ((List.range p).filter fun q ↦ decide (pre[q]? = some (.inr false))).length := by
  congr 1
  refine List.filter_congr fun q hq ↦ ?_
  have hqp : q < p := List.mem_range.mp hq
  rw [List.getElem?_append_left (by omega)]

private lemma countSep_append_right (pre post : List (Bool ⊕ Bool)) (j : ℕ) :
    ((List.range (pre.length + j)).filter
        fun q ↦ decide ((pre ++ post)[q]? = some (.inr false))).length =
      ((List.range pre.length).filter
        fun q ↦ decide (pre[q]? = some (.inr false))).length +
      ((List.range j).filter
        fun q ↦ decide (post[q]? = some (.inr false))).length := by
  rw [list_range_add' pre.length j, List.filter_append, List.length_append]
  congr 1
  · exact countSep_append_left pre post pre.length le_rfl
  · rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun q _ ↦ ?_
    simp [List.getElem?_append_right]

private lemma countSep_eq_zero_of_no_sep {u : List (Bool ⊕ Bool)}
    (hno : ∀ t ∈ u, t ≠ Sum.inr false) (i : ℕ) :
    ((List.range i).filter fun q ↦ decide (u[q]? = some (.inr false))).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q _
  simp only [decide_eq_true_eq]
  intro hq
  by_cases hql : q < u.length
  · rw [List.getElem?_eq_getElem hql, Option.some.injEq] at hq
    exact hno u[q] (List.getElem_mem hql) hq
  · rw [List.getElem?_eq_none (by omega)] at hq
    cases hq

private lemma flatMap_filter_countSep_zero (ys : List ℕ) (m : ℕ) :
    let countSep := fun (ts : List (Bool ⊕ Bool)) (i : ℕ) ↦
      ((List.range i).filter fun p ↦ decide (ts[p]? = some (.inr false))).length
    let ts := ys.flatMap fun n ↦ (encodeBinaryNat n).map Sum.inl ++ [Sum.inr false]
    (List.range ts.length).flatMap (fun p ↦
      if decide (countSep ts p = m) &&
          (match ts[p]? with | some (.inl _) => true | _ => false) then
        [match ts[p]? with | some (.inl true) => true | _ => false]
      else []) =
      encodeBinaryNat (ys.getD m 0) := by
  induction ys generalizing m with
  | nil => simp
  | cons y ys ih =>
    let countSep := fun (ts : List (Bool ⊕ Bool)) (i : ℕ) ↦
      ((List.range i).filter fun p ↦ decide (ts[p]? = some (.inr false))).length
    let hd := (encodeBinaryNat y).map Sum.inl ++ [Sum.inr false]
    let tl := ys.flatMap fun n ↦ (encodeBinaryNat n).map Sum.inl ++ [Sum.inr false]
    have hts_eq : (y :: ys).flatMap (fun n ↦ (encodeBinaryNat n).map Sum.inl ++ [Sum.inr false]) =
        hd ++ tl := by
      simp [hd, tl]
    change (List.range _).flatMap _ = _
    simp_rw [hts_eq]
    have hhd_len : hd.length = (encodeBinaryNat y).length + 1 := by simp [hd]
    have hpre_no : ∀ t ∈ (encodeBinaryNat y).map (Sum.inl : Bool → Bool ⊕ Bool),
        t ≠ Sum.inr false := by
      intro t ht; simp only [List.mem_map] at ht; rcases ht with ⟨_, _, rfl⟩; simp
    have hcnt_hd : ∀ p ≤ (encodeBinaryNat y).length,
        countSep (hd ++ tl) p = 0 := fun p hp ↦ by
      dsimp only [countSep]
      rw [show hd ++ tl = (encodeBinaryNat y).map Sum.inl ++ (Sum.inr false :: tl) by
        simp [hd, List.append_assoc]]
      rw [countSep_append_left _ _ p (by simp [hp])]
      exact countSep_eq_zero_of_no_sep hpre_no p
    have hcnt_sep : ((List.range hd.length).filter
        fun q ↦ decide (hd[q]? = some (.inr false))).length = 1 := by
      rw [show hd = (encodeBinaryNat y).map Sum.inl ++ [Sum.inr false] from rfl,
        show hd.length = ((encodeBinaryNat y).map (Sum.inl : Bool → Bool ⊕ Bool)).length + 1 by
          simp [hd],
        countSep_append_right, countSep_eq_zero_of_no_sep hpre_no]
      simp
    have hcnt_tl : ∀ q : ℕ, countSep (hd ++ tl) (hd.length + q) = 1 + countSep tl q := by
      intro q
      dsimp only [countSep]
      rw [countSep_append_right, hcnt_sep]
    have hsplit : List.range (hd ++ tl).length =
        (List.range (encodeBinaryNat y).length ++ [(encodeBinaryNat y).length]) ++
          (List.range tl.length).map (hd.length + ·) := by
      rw [List.length_append, list_range_add' hd.length tl.length, hhd_len, List.range_succ]
    rw [hsplit, List.flatMap_append, List.flatMap_append]
    have hpart1 : ((List.range (encodeBinaryNat y).length).flatMap fun p ↦
        if decide (countSep (hd ++ tl) p = m) &&
            (match (hd ++ tl)[p]? with | some (.inl _) => true | _ => false) then
          [match (hd ++ tl)[p]? with | some (.inl true) => true | _ => false]
        else []) =
        if m = 0 then encodeBinaryNat y else [] := by
      by_cases hm : m = 0
      · subst hm
        rw [ite_eq_left rfl]
        have hcongr : ((List.range (encodeBinaryNat y).length).flatMap fun p ↦
            if decide (countSep (hd ++ tl) p = 0) &&
                (match (hd ++ tl)[p]? with | some (.inl _) => true | _ => false) then
              [match (hd ++ tl)[p]? with | some (.inl true) => true | _ => false]
            else []) =
            (List.range (encodeBinaryNat y).length).flatMap
              (fun p ↦ [(encodeBinaryNat y)[p]?.getD false]) := by
          refine List.flatMap_congr fun p hp ↦ ?_
          have hplt : p < (encodeBinaryNat y).length := List.mem_range.mp hp
          have hp_hd : p < ((encodeBinaryNat y).map (Sum.inl : Bool → Bool ⊕ Bool)).length := by
            simpa using hplt
          have hget : (hd ++ tl)[p]? = some (.inl ((encodeBinaryNat y)[p]'hplt)) := by
            rw [show hd ++ tl = (encodeBinaryNat y).map Sum.inl ++ (Sum.inr false :: tl) by
              simp [hd, List.append_assoc]]
            rw [List.getElem?_append_left hp_hd, List.getElem?_map,
              List.getElem?_eq_getElem hplt, Option.map_some]
          rw [hcnt_hd p hplt.le, hget]
          cases hbit : (encodeBinaryNat y)[p] <;> simp [List.getElem?_eq_getElem hplt, hbit]
        rw [hcongr]
        clear hcongr hcnt_hd hcnt_tl hsplit hcnt_sep hpre_no
        induction (encodeBinaryNat y) with
        | nil => rfl
        | cons b bs ihb =>
          rw [List.length_cons, list_range_succ_cons, List.flatMap_cons, List.flatMap_map]
          have hrest : (List.range bs.length).flatMap (fun a ↦ [(b :: bs)[a + 1]?.getD false]) =
              bs := by simpa using ihb
          change [(b :: bs)[0]?.getD false] ++
              (List.range bs.length).flatMap (fun a ↦ [(b :: bs)[a + 1]?.getD false]) = b :: bs
          rw [hrest]
          simp
      · rw [ite_eq_right hm, List.flatMap_eq_nil_iff]
        intro p hp
        have hplt : p < (encodeBinaryNat y).length := List.mem_range.mp hp
        rw [hcnt_hd p hplt.le, decide_eq_false (by omega)]
        rfl
    have hpart2 : ([(encodeBinaryNat y).length].flatMap fun p ↦
        if decide (countSep (hd ++ tl) p = m) &&
            (match (hd ++ tl)[p]? with | some (.inl _) => true | _ => false) then
          [match (hd ++ tl)[p]? with | some (.inl true) => true | _ => false]
        else []) = [] := by
      have hget : (hd ++ tl)[(encodeBinaryNat y).length]? = some (.inr false) := by
        rw [show hd ++ tl = (encodeBinaryNat y).map Sum.inl ++ (Sum.inr false :: tl) by
          simp [hd, List.append_assoc]]
        rw [List.getElem?_append_right (by simp), show (encodeBinaryNat y).length -
          ((encodeBinaryNat y).map (Sum.inl : Bool → Bool ⊕ Bool)).length = 0 by simp]
        rfl
      simp [hget]
    have hpart3 : (((List.range tl.length).map (hd.length + ·)).flatMap fun p ↦
        if decide (countSep (hd ++ tl) p = m) &&
            (match (hd ++ tl)[p]? with | some (.inl _) => true | _ => false) then
          [match (hd ++ tl)[p]? with | some (.inl true) => true | _ => false]
        else []) =
        if m = 0 then [] else encodeBinaryNat (ys.getD (m - 1) 0) := by
      rw [List.flatMap_map]
      by_cases hm : m = 0
      · subst hm
        rw [ite_eq_left rfl, List.flatMap_eq_nil_iff]
        intro q _
        rw [hcnt_tl q, decide_eq_false (by omega)]
        rfl
      · rw [ite_eq_right hm]
        have hrec := ih (m - 1)
        change (List.range tl.length).flatMap (fun p ↦
          if decide (countSep tl p = m - 1) &&
              (match tl[p]? with | some (.inl _) => true | _ => false) then
            [match tl[p]? with | some (.inl true) => true | _ => false]
          else []) = _ at hrec
        rw [← hrec]
        refine List.flatMap_congr fun q _ ↦ ?_
        change (if decide (countSep (hd ++ tl) (hd.length + q) = m) &&
            (match (hd ++ tl)[hd.length + q]? with | some (.inl _) => true | _ => false) then
          [match (hd ++ tl)[hd.length + q]? with | some (.inl true) => true | _ => false]
          else []) = _
        rw [hcnt_tl q, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        by_cases hcntq : countSep tl q = m - 1
        · have hdec : decide (1 + countSep tl q = m) = true := decide_eq_true (by omega)
          have hdec2 : decide (countSep tl q = m - 1) = true := decide_eq_true hcntq
          rw [hdec, hdec2]
        · have hdec : decide (1 + countSep tl q = m) = false := decide_eq_false (by omega)
          have hdec2 : decide (countSep tl q = m - 1) = false := decide_eq_false hcntq
          rw [hdec, hdec2]
    change _ = _ at hpart1 hpart2 hpart3
    rw [hpart1, hpart2, List.append_nil, hpart3]
    cases m with
    | zero => simp
    | succ m' => simp

/-- Extracts the `idx`-th natural-number entry from a raw `List Bool` encoding, returning
`L.getD idx 0` whenever `bs = encodeBinaryNatList L`. -/
def decodeBinListEntryAt (bs : List Bool) (idx : ℕ) : ℕ :=
  let ts := pairDecode bs
  let countSep := fun (i : ℕ) ↦
    ((List.range i).filter fun p ↦ decide (ts[p]? = some (.inr false))).length
  decodeBits ((List.range ts.length).flatMap fun p ↦
    if decide (countSep p = idx) &&
        (match ts[p]? with | some (.inl _) => true | _ => false) then
      [match ts[p]? with | some (.inl true) => true | _ => false]
    else [])

lemma decodeBinListEntryAt_encodeBinaryNatList (xs : List ℕ) (idx : ℕ) :
    decodeBinListEntryAt (encodeBinaryNatList xs) idx = xs.getD idx 0 := by
  have hspec := congrArg decodeBits (flatMap_filter_countSep_zero xs idx)
  dsimp only at hspec
  rw [decodeBits_encodeBinaryNat] at hspec
  simp only [decodeBinListEntryAt, pairDecode_encodeBinaryNatList_eq]
  rw [← hspec]
  rfl

lemma computableInPolyTime_decodeBinListEntryAt :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBinaryNat
      (fun q : List Bool × ℕ ↦ decodeBinListEntryAt q.1 q.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have htoks : ComputableInPolyTime enc (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))
      (fun q : List Bool × ℕ ↦ pairDecode q.1) :=
    pfst.comp computableInPolyTime_pairDecode
  have htokLen : ComputableInPolyTime enc unaryUnit
      (fun q : List Bool × ℕ ↦ (pairDecode q.1).length) :=
    htoks.comp (computableInPolyTime_length id)
  let tokBits : List (Bool ⊕ Bool) → List Bool × List Bool :=
    fun ts ↦ (ts.map fun | .inl _ => false | .inr _ => true,
              ts.map fun | .inl b => b | .inr b => b)
  have htb : ComputableInPolyTime (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)) tokBits :=
    (computableInPolyTime_map (fun t : Bool ⊕ Bool ↦ match t with
        | .inl _ => false | .inr _ => true)).prodMk
      (computableInPolyTime_map (fun t : Bool ⊕ Bool ↦ match t with
        | .inl b => b | .inr b => b))
  let encTI := encodeProdList (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool)) unaryUnit
  let encTI2 := encodeProdList encTI unaryUnit
  have hsepPos : ComputableInPolyTime encTI encodeBool (fun p : List (Bool ⊕ Bool) × ℕ ↦
      match p.1[p.2]? with | some (.inr false) => true | _ => false) := by
    refine (((pfst.comp htb).prodMk psnd).comp
      ((pgetD (pfst.comp pfst) psnd).and (pgetD (pfst.comp psnd) psnd).not)).of_eq
      fun p ↦ ?_
    rcases p with ⟨ts, idx⟩
    simp only [Function.comp_apply, tokBits]
    by_cases hi : idx < ts.length
    · rw [List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some]
      cases ts[idx] with
      | inl b => cases b <;> rfl
      | inr b => cases b <;> rfl
    · rw [List.getElem?_eq_none (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega)]
      rfl
  let countSep := fun (ts : List (Bool ⊕ Bool)) (i : ℕ) ↦
    ((List.range i).filter fun p ↦ decide (ts[p]? = some (.inr false))).length
  have hsepPred : ComputableInPolyTime encTI2 encodeBool
      (fun w : (List (Bool ⊕ Bool) × ℕ) × ℕ ↦ decide (w.1.1[w.2]? = some (.inr false))) :=
    (((pfst.comp pfst).prodMk psnd).comp hsepPos).of_eq fun w ↦ by
      simp only [Function.comp_apply]
      cases w.1.1[w.2]? with
      | none => rfl
      | some t => cases t with | inl _ => rfl | inr b => cases b <;> rfl
  have hcnt : ComputableInPolyTime encTI unaryUnit
      (fun q : List (Bool ⊕ Bool) × ℕ ↦ countSep q.1 q.2) :=
    (psnd.count_lt hsepPred).of_eq fun ⟨_, _⟩ ↦ rfl
  have hbitAt : ComputableInPolyTime encTI encodeBool
      (fun q : List (Bool ⊕ Bool) × ℕ ↦
        match q.1[q.2]? with | some (.inl true) => true | _ => false) := by
    refine (((pfst.comp htb).prodMk psnd).comp
      ((pgetD (pfst.comp pfst) psnd).not.and (pgetD (pfst.comp psnd) psnd))).of_eq
      fun q ↦ ?_
    rcases q with ⟨ts, idx⟩
    simp only [Function.comp_apply, tokBits]
    by_cases hi : idx < ts.length
    · rw [List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some]
      cases ts[idx] with
      | inl b => cases b <;> rfl
      | inr b => cases b <;> rfl
    · rw [List.getElem?_eq_none (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega)]
      rfl
  have hkeepAll : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun w : (List Bool × ℕ) × ℕ ↦
        let ts := pairDecode w.1.1
        decide (countSep ts w.2 = w.1.2) &&
          match ts[w.2]? with | some (.inl _) => true | _ => false) := by
    have hinl : ComputableInPolyTime encTI encodeBool
        (fun q : List (Bool ⊕ Bool) × ℕ ↦
          match q.1[q.2]? with | some (.inl _) => true | _ => false) := by
      refine (((pfst.comp htb).prodMk psnd).comp
        (((pgetD (pfst.comp pfst) psnd).not).and
          (plt psnd ((pfst.comp pfst).comp (computableInPolyTime_length id))))).of_eq
        fun q ↦ ?_
      rcases q with ⟨ts, idx⟩
      simp only [Function.comp_apply, tokBits]
      by_cases hi : idx < ts.length
      · rw [List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
        cases ts[idx] with
        | inl b => cases b <;> simp [hi]
        | inr b => cases b <;> simp [hi]
      · rw [List.getElem?_eq_none (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega)]
        simp [hi]
    exact ((peq ((((pfst.comp htoks).prodMk psnd).comp hcnt)) (pfst.comp psnd)).and
      ((((pfst.comp htoks).prodMk psnd).comp hinl))).of_eq fun _ ↦ rfl
  have hbitsRaw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : List Bool × ℕ ↦
        let ts := pairDecode q.1
        (List.range ts.length).flatMap fun p ↦
          if decide (countSep ts p = q.2) &&
              (match ts[p]? with | some (.inl _) => true | _ => false) then
            [match ts[p]? with | some (.inl true) => true | _ => false]
          else []) :=
    htokLen.build_flatMap_bool
      (ComputableInPolyTime.ite hkeepAll
        (((((pfst.comp htoks).prodMk psnd).comp hbitAt).prodMk (pconst [])).comp
          computableInPolyTime_list_cons)
        (pconst []))
  exact reencodeOutBin ((hbitsRaw.comp computableInPolyTime_binNormalize).of_eq fun _ ↦ rfl)

lemma computableInPolyTime_binListEntry_getD :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ q.1.getD q.2 0) := by
  have hraw : ComputableInPolyTime
      (encodeProdList encodeBinaryNatList unaryUnit)
      (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (fun q : List ℕ × ℕ ↦ (encodeBinaryNatList q.1, q.2)) :=
    (pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)).prodMk
      psnd
  exact (hraw.comp computableInPolyTime_decodeBinListEntryAt).of_eq fun ⟨xs, idx⟩ ↦
    decodeBinListEntryAt_encodeBinaryNatList xs idx

lemma computableInPolyTime_buildBinNatList {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (M : ℕ) {g : α × ℕ → ℕ}
    (hg : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNatList
      (fun x ↦ (List.range M).map fun i ↦ g (x, i)) := by
  let encL := encodeProdList ea unaryUnit
  have hraw : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNat (g q)) := hBinRaw hg
  have hbits : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun q ↦ (encodeBinaryNat (g q)).flatMap fun b ↦ [true, b]) := by
    have hlen : ComputableInPolyTime encL unaryUnit (fun q ↦ (encodeBinaryNat (g q)).length) :=
      hraw.comp (computableInPolyTime_length id)
    have htok : ComputableInPolyTime (encodeProdList encL unaryUnit) (id : List Bool → List Bool)
        (fun w : (α × ℕ) × ℕ ↦ [true, (encodeBinaryNat (g w.1)).getD w.2 false]) :=
      ((pconst true).prodMk
        (((pgetD (pfst.comp hraw) psnd).prodMk (pconst [])).comp
          computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
    refine (hlen.build_flatMap_bool htok).of_eq fun q ↦ ?_
    clear htok hlen hraw hg
    have hlist : encodeBinaryNat (g q) =
        (List.range (encodeBinaryNat (g q)).length).map
          (fun i ↦ (encodeBinaryNat (g q)).getD i false) := by
      apply List.ext_getElem (by simp)
      intro i h1 _
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ false h1]
    conv_rhs => rw [hlist, List.flatMap_map]
  have hchunk : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun q ↦ (encodeBinaryNat (g q)).flatMap (fun b ↦ [true, b]) ++ [false, false]) :=
    (hbits.prodMk (pconst [false, false])).comp computableInPolyTime_list_append
  rcases computableInPolyTime_iff.mp ((pconst M).build_flatMap_bool hchunk) with ⟨TM⟩
  refine computableInPolyTime_iff.mpr ⟨{ TM with outputsFun := fun x ↦ ?_ }⟩
  have hout := TM.outputsFun x
  rw [encodeBinaryNatList_eq_flatMap, List.flatMap_map]
  exact hout

lemma computableInPolyTime_clampedMatMulState (isPlus : Bool) (k : ℕ) :
    ComputableInPolyTime
      (encodeProdList encodeBinaryNat
        (encodeProdList encodeBinaryNatList encodeBinaryNatList))
      encodeBinaryNatList
      (fun q : ℕ × (List ℕ × List ℕ) ↦ clampedMatMulState isPlus k q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeBinaryNat
    (encodeProdList encodeBinaryNatList encodeBinaryNatList)
  let encIdx := encodeProdList enc unaryUnit
  let encIdxL := encodeProdList encIdx unaryUnit
  let encStep := encodeProdList encIdxL (id : List Bool → List Bool)
  let bnd : ComputableInPolyTime enc encodeBinaryNat (fun q ↦ q.1) := pfst
  let matA : ComputableInPolyTime enc encodeBinaryNatList (fun q ↦ q.2.1) := psnd.comp pfst
  let matL : ComputableInPolyTime enc encodeBinaryNatList (fun q ↦ q.2.2) := psnd.comp psnd
  let stepFn : (((ℕ × (List ℕ × List ℕ)) × ℕ) × ℕ) × List Bool → List Bool :=
    fun w ↦
      let B := w.1.1.1.1
      let A := w.1.1.1.2.1
      let L := w.1.1.1.2.2
      let idx := w.1.1.2
      let l := w.1.2
      let acc := decodeBits w.2
      let x := A.getD ((idx / k) * k + l) 0
      let y := L.getD (l * k + idx % k) 0
      let val := if isPlus then x + y else x * y
      encodeBinaryNat (max acc (min (B + 1) val))
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) stepFn := by
    have hB_in : ComputableInPolyTime encStep encodeBinaryNat (fun w ↦ w.1.1.1.1) :=
      ((pfst.comp pfst).comp pfst).comp bnd
    have hB1 : ComputableInPolyTime encStep encodeBinaryNat (fun w ↦ w.1.1.1.1 + 1) :=
      (hB_in.prodMk (pconst 1)).comp computableInPolyTime_binAdd
    have hacc : ComputableInPolyTime encStep encodeBinaryNat (fun w ↦ decodeBits w.2) :=
      reencodeOutBin (psnd.comp computableInPolyTime_binNormalize)
    have hidxU : ComputableInPolyTime encStep unaryUnit (fun w ↦ w.1.1.2) :=
      (pfst.comp pfst).comp psnd
    have hlU : ComputableInPolyTime encStep unaryUnit (fun w ↦ w.1.2) := pfst.comp psnd
    have hiU : ComputableInPolyTime encStep unaryUnit (fun w ↦ (w.1.1.2 / k) * k + w.1.2) :=
      padd (pmul (pdiv hidxU (pconst k)) (pconst k)) hlU
    have hjU : ComputableInPolyTime encStep unaryUnit (fun w ↦ w.1.2 * k + w.1.1.2 % k) :=
      padd (pmul hlU (pconst k)) (pmod hidxU (pconst k))
    have hA_in : ComputableInPolyTime encStep encodeBinaryNatList (fun w ↦ w.1.1.1.2.1) :=
      ((pfst.comp pfst).comp pfst).comp matA
    have hL_in : ComputableInPolyTime encStep encodeBinaryNatList (fun w ↦ w.1.1.1.2.2) :=
      ((pfst.comp pfst).comp pfst).comp matL
    have hxB : ComputableInPolyTime encStep encodeBinaryNat
        (fun w ↦ w.1.1.1.2.1.getD ((w.1.1.2 / k) * k + w.1.2) 0) :=
      (hA_in.prodMk hiU).comp computableInPolyTime_binListEntry_getD
    have hyB : ComputableInPolyTime encStep encodeBinaryNat
        (fun w ↦ w.1.1.1.2.2.getD (w.1.2 * k + w.1.1.2 % k) 0) :=
      (hL_in.prodMk hjU).comp computableInPolyTime_binListEntry_getD
    have hvalB : ComputableInPolyTime encStep encodeBinaryNat
        (fun w ↦ if isPlus then
            w.1.1.1.2.1.getD ((w.1.1.2 / k) * k + w.1.2) 0 +
              w.1.1.1.2.2.getD (w.1.2 * k + w.1.1.2 % k) 0
          else
            w.1.1.1.2.1.getD ((w.1.1.2 / k) * k + w.1.2) 0 *
              w.1.1.1.2.2.getD (w.1.2 * k + w.1.1.2 % k) 0) :=
      if hp : isPlus then
        ((hxB.prodMk hyB).comp computableInPolyTime_binAdd).of_eq fun _ ↦ by simp [hp]
      else
        ((hxB.prodMk hyB).comp computableInPolyTime_binMul).of_eq fun _ ↦ by simp [hp]
    have hnext : ComputableInPolyTime encStep encodeBinaryNat
        (fun w ↦ max (decodeBits w.2) (min (w.1.1.1.1 + 1) _)) :=
      (hacc.prodMk ((hB1.prodMk hvalB).comp computableInPolyTime_binMin)).comp
        computableInPolyTime_binMax
    exact hBinRaw hnext
  have hinv : ∀ (q : ℕ × (List ℕ × List ℕ)) (idx m : ℕ),
      iterUnary stepFn (fun _ ↦ []) (q, idx) m =
        encodeBinaryNat ((List.range m).foldl
          (fun acc l ↦
            let x := q.2.1.getD ((idx / k) * k + l) 0
            let y := q.2.2.getD (l * k + idx % k) 0
            let val := if isPlus then x + y else x * y
            max acc (min (q.1 + 1) val))
          0) := fun q idx m ↦ by
    induction m with
    | zero => simp [iterUnary_zero]
    | succ m ih =>
      rw [iterUnary_succ, ih]
      simp only [stepFn, decodeBits_encodeBinaryNat]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hiter := ((pconst k).iterate_unary (pconst []) hstep
    (Polynomial.X + Polynomial.C 1) fun ⟨q, idx⟩ j _ ↦ by
      rw [hinv q idx j]
      have hfold_le : ∀ n : ℕ, (List.range n).foldl
          (fun acc l ↦
            let x := q.2.1.getD ((idx / k) * k + l) 0
            let y := q.2.2.getD (l * k + idx % k) 0
            let val := if isPlus then x + y else x * y
            max acc (min (q.1 + 1) val)) 0 ≤ q.1 + 1 := fun n ↦ by
        clear hstep hinv
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact max_le ihn (min_le_left _ _)
      have hblen : (encodeBinaryNat ((List.range j).foldl (fun acc l ↦
          let x := q.2.1.getD ((idx / k) * k + l) 0
          let y := q.2.2.getD (l * k + idx % k) 0
          let val := if isPlus then x + y else x * y
          max acc (min (q.1 + 1) val)) 0)).length ≤ (encodeBinaryNat (q.1 + 1)).length := by
        rw [length_encodeBinaryNat_eq_size2Nat, length_encodeBinaryNat_eq_size2Nat]
        exact size2Nat_mono (hfold_le j)
      have hle_b : (encodeBinaryNat q.1).length ≤ (enc q).length := by
        dsimp only [enc]
        rw [length_encodeProdList]
        exact Nat.le_add_right _ _
      have hsucc : (encodeBinaryNat (q.1 + 1)).length ≤ (encodeBinaryNat q.1).length + 1 := by
        rw [length_encodeBinaryNat_eq_size2Nat, length_encodeBinaryNat_eq_size2Nat]
        by_cases hq : q.1 = 0
        · simp [hq]
        · rw [size2Nat_of_pos (Nat.pos_of_ne_zero hq), size2Nat_of_pos (Nat.succ_pos _)]
          have h1 : q.1 + 1 ≤ q.1 * 2 := by omega
          have hlog : Nat.log 2 (q.1 + 1) ≤ Nat.log 2 (q.1 * 2) := Nat.log_mono_right h1
          rw [Nat.log_mul_base (by decide) hq] at hlog
          change Nat.log 2 (q.1 + 1) + 1 ≤ Nat.log 2 q.1 + 1 + 1
          omega
      have hlen_enc : (enc q).length ≤ (encIdx (q, idx)).length :=
        (Nat.le_add_right (enc q).length (unaryUnit idx).length).trans_eq
          (length_encodeProdList (ea := enc) (eb := unaryUnit) (q, idx)).symm
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact hblen.trans (hsucc.trans (by omega)))
  have hentry : ComputableInPolyTime encIdx encodeBinaryNat
      (fun p : (ℕ × (List ℕ × List ℕ)) × ℕ ↦
        (List.range k).foldl
          (fun acc l ↦
            let x := p.1.2.1.getD ((p.2 / k) * k + l) 0
            let y := p.1.2.2.getD (l * k + p.2 % k) 0
            let val := if isPlus then x + y else x * y
            max acc (min (p.1.1 + 1) val))
          0) :=
    reencodeOutBin (hiter.of_eq fun ⟨q, idx⟩ ↦ hinv q idx k)
  refine (computableInPolyTime_buildBinNatList (k ^ 2) hentry).of_eq fun ⟨B, A, L⟩ ↦ ?_
  apply List.ext_getElem
  · simp [length_clampedMatMulState]
  · intro idx h1 h2
    simp only [List.length_map, List.length_range] at h1
    have hkpos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; simp at h1
    have hi : idx / k < k := by rw [sq] at h1; exact Nat.div_lt_of_lt_mul h1
    have hj : idx % k < k := Nat.mod_lt idx hkpos
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    conv_rhs => rw [(Nat.div_add_mod' idx k).symm]
    rw [clampedMatMulState_getD _ _ hi hj]

end Papers.arxiv_2503_09983
