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
public import Papers.arxiv_2503_09983.TropicalNP
public import Papers.arxiv_2503_09983.TropicalNP2
public import Papers.arxiv_2503_09983.TropicalNPBase

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_09983.BinaryPolyTime
import Papers.arxiv_2503_09983.ScalarNP

/-!
# $\mathrm{NP}$ Membership of Tropical Matrix Knapsack and Subset-Sum Problems

This module proves unconditional $\mathrm{NP}$ membership (`Computability.InNP`) for all four
tropical matrix decision problems over fixed dimension `k ≥ 1` from Section 3 of Buchinskiy,
Kotov, and Treier, *On tropical knapsack-type problems* (`arXiv:2503.09983`), in Lean with standard
axioms:

- `sspMaxPlus_inNP`: $\mathbf{SSP}(\mathcal{M}_{\max,+}^k) \in \mathrm{NP}$ (Lemma 2),
- `sspMaxTimes_inNP`: $\mathbf{SSP}(\mathcal{M}_{\max,\times}^k) \in \mathrm{NP}$ (Lemma 3),
- `kpMaxPlus_inNP`: $\mathbf{KP}(\mathcal{M}_{\max,+}^k) \in \mathrm{NP}$ (Lemma 4),
- `kpMaxTimes_inNP`: $\mathbf{KP}(\mathcal{M}_{\max,\times}^k) \in \mathrm{NP}$ (Lemma 5).

## Main declarations

- `Papers.arxiv_2503_09983.sspMaxPlus_inNP`,
  `Papers.arxiv_2503_09983.sspMaxTimes_inNP`,
  `Papers.arxiv_2503_09983.kpMaxPlus_inNP`,
  `Papers.arxiv_2503_09983.kpMaxTimes_inNP`.

## Source correspondence

- Section 3, Lemmas 2--5 (`\label{Lemma11}`--`\label{Lemma14}`, lines 362--422):
  `sspMaxPlus_inNP`, `sspMaxTimes_inNP`, `kpMaxPlus_inNP`, `kpMaxTimes_inNP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability Turing

section LocalDSL

private lemma np3_pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma np3_psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma np3_pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma np3_ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma np3_pbinAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd
private lemma np3_pbinMin {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ min (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMin
private lemma np3_pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe
private lemma np3_pbinEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binEq

end LocalDSL

/-! ### Target Size Bounds and Clamped Subproduct Evaluators (Lemmas 2--5) -/

private lemma maxEntryMaxPlus_sz_le {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    (encodeBinaryNat (maxEntryMaxPlus I.target)).length ≤ size2InstMaxPlus I := by
  rw [length_encodeBinaryNat_eq_size2Nat]
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : Fin k, maxEntryMaxPlus I.target = I.target i₀ j₀ := by
    simp only [maxEntryMaxPlus_def]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ I.target i j))
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j ↦ I.target i₀ j)
    exact ⟨i₀, j₀, hi₀.trans hj₀⟩
  rw [hij, size2InstMaxPlus_def, size2MatMaxPlus_def]
  have hs1 : size2Nat (I.target i₀ j₀) ≤ ∑ j : Fin k, size2Nat (I.target i₀ j) :=
    Finset.single_le_sum (f := fun j ↦ size2Nat (I.target i₀ j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
  have hs2 : (∑ j : Fin k, size2Nat (I.target i₀ j)) ≤
      ∑ i : Fin k, ∑ j : Fin k, size2Nat (I.target i j) :=
    Finset.single_le_sum (f := fun i ↦ ∑ j : Fin k, size2Nat (I.target i j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have hk2 : 1 ≤ k ^ 2 := by have hk := NeZero.pos k; nlinarith
  omega

private lemma maxEntryMaxTimes_sz_le {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    (encodeBinaryNat (maxEntryMaxTimes I.target)).length ≤ size2InstMaxTimes I := by
  rw [length_encodeBinaryNat_eq_size2Nat]
  obtain ⟨i₀, j₀, hij⟩ :
      ∃ i₀ j₀ : Fin k, maxEntryMaxTimes I.target = (I.target i₀ j₀ : ℕ) := by
    simp only [maxEntryMaxTimes_def]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (I.target i j : ℕ)))
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j ↦ (I.target i₀ j : ℕ))
    exact ⟨i₀, j₀, hi₀.trans hj₀⟩
  rw [hij, size2InstMaxTimes_def, size2MatMaxTimes_def]
  have hs1 : size2Nat (I.target i₀ j₀ : ℕ) ≤ ∑ j : Fin k, size2Nat (I.target i₀ j : ℕ) :=
    Finset.single_le_sum (f := fun j ↦ size2Nat (I.target i₀ j : ℕ))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
  have hs2 : (∑ j : Fin k, size2Nat (I.target i₀ j : ℕ)) ≤
      ∑ i : Fin k, ∑ j : Fin k, size2Nat (I.target i j : ℕ) :=
    Finset.single_le_sum (f := fun i ↦ ∑ j : Fin k, size2Nat (I.target i j : ℕ))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have hk2 : 1 ≤ k ^ 2 := by have hk := NeZero.pos k; nlinarith
  omega

private lemma evalSubprod_append_single {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    (assoc : ∀ a b c : S, mul (mul a b) c = mul a (mul b c))
    (ws : List S) (xs : List ℕ) (w : S) (x : ℕ) (hlen : xs.length = ws.length) :
    evalSubprod mul powPos (ws ++ [w]) (xs ++ [x]) =
      if x = 0 then evalSubprod mul powPos ws xs
      else some (Option.elim (evalSubprod mul powPos ws xs) (powPos w x)
        (fun A ↦ mul A (powPos w x))) := by
  induction ws generalizing xs with
  | nil =>
    cases xs with
    | nil =>
      simp only [List.nil_append]
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx, evalSubprod_cons_pos mul powPos _ _ (Nat.pos_of_ne_zero hx)]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases xs with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : ys.length = as.length := by simpa using hlen
      rw [List.cons_append, List.cons_append]
      cases y with
      | zero =>
        simp only [evalSubprod_cons_zero]
        exact ih ys hlen'
      | succ y' =>
        rw [evalSubprod_cons_succ, evalSubprod_cons_succ, ih ys hlen']
        by_cases hx : x = 0
        · simp only [hx, ↓reduceIte]
        · simp only [hx, ↓reduceIte]
          cases evalSubprod mul powPos as ys <;> simp [assoc]

private lemma rowMajorList_clampMaxPlus_eq {k : ℕ} [NeZero k] (B : ℕ) (A : MaxPlusMat k) :
    ((List.range (k ^ 2)).map fun r ↦ min (B + 1) ((rowMajorList A).getD r 0)) =
      rowMajorList (clampMaxPlus B A) := by
  apply List.ext_getElem (by simp [length_rowMajorList])
  intro r hr hr2
  simp only [List.length_map, List.length_range] at hr
  simp only [List.getElem_map, List.getElem_range]
  have hkpos : 0 < k := NeZero.pos k
  have hi : r / k < k := by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr
  have hj : r % k < k := Nat.mod_lt r hkpos
  have h1 := getD_rowMajorList A ⟨r / k, hi⟩ ⟨r % k, hj⟩
  have h2 := getD_rowMajorList (clampMaxPlus B A) ⟨r / k, hi⟩ ⟨r % k, hj⟩
  change (rowMajorList A).getD ((r / k) * k + r % k) 0 = A ⟨r / k, hi⟩ ⟨r % k, hj⟩ at h1
  change (rowMajorList (clampMaxPlus B A)).getD ((r / k) * k + r % k) 0 =
    clampMaxPlus B A ⟨r / k, hi⟩ ⟨r % k, hj⟩ at h2
  rw [Nat.div_add_mod'] at h1 h2
  rw [h1, ← List.getD_eq_getElem _ 0 hr2, h2]
  rfl

private lemma rowMajorList_clampMaxTimes_eq {k : ℕ} [NeZero k] (B : ℕ) (A : MaxTimesMat k) :
    ((List.range (k ^ 2)).map fun r ↦ min (B + 1) (((rowMajorList A).map PNat.val).getD r 0)) =
      rowMajorList (clampMaxTimes B A) := by
  apply List.ext_getElem (by simp [length_rowMajorList])
  intro r hr hr2
  simp only [List.length_map, List.length_range] at hr
  simp only [List.getElem_map, List.getElem_range]
  have hkpos : 0 < k := NeZero.pos k
  have hi : r / k < k := by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr
  have hj : r % k < k := Nat.mod_lt r hkpos
  have h1 := getD_rowMajorList A ⟨r / k, hi⟩ ⟨r % k, hj⟩
  have h2 := getD_rowMajorList (clampMaxTimes B A) ⟨r / k, hi⟩ ⟨r % k, hj⟩
  have hmap_get : ((rowMajorList A).map PNat.val).getD r 0 = (A ⟨r / k, hi⟩ ⟨r % k, hj⟩ : ℕ) := by
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_map, length_rowMajorList]; exact hr),
      List.getElem_map]
    have hm_len : r < (rowMajorList A).length := by rw [length_rowMajorList]; exact hr
    have h0 : (rowMajorList A)[r]'hm_len = A ⟨r / k, hi⟩ ⟨r % k, hj⟩ := by
      rw [← List.getD_eq_getElem _ 1 hm_len]
      conv_lhs => rw [← Nat.div_add_mod' r k]
      exact h1
    rw [h0]
  change (rowMajorList (clampMaxTimes B A)).getD ((r / k) * k + r % k) 0 =
    clampMaxTimes B A ⟨r / k, hi⟩ ⟨r % k, hj⟩ at h2
  rw [Nat.div_add_mod'] at h2
  rw [hmap_get, ← List.getD_eq_getElem _ 0 hr2, h2]
  rfl

private def clampedSubprodMaxPlusStep (k : ℕ) [NeZero k] (I : TropInst (MaxPlusMat k))
    (w : List Bool) (j : ℕ) (acc : List Bool) : List Bool :=
  let B := maxEntryMaxPlus I.target
  let W := (encodeBinaryNat (B + 1)).length
  let x := binWitExp w (encodeBinMaxPlusInst k I).length j
  if x = 0 then acc
  else
    let matW := matBitsPack W ((List.range (k ^ 2)).map fun r ↦
      min (B + 1) ((rowMajorList ((I.weights ++ [I.target]).getD j I.target)).getD r 0))
    let fac := clampedPowBits true k B W matW x
    if acc = [] then fac else clampedMatMulBits true k B W acc fac

private lemma clampedSubprodMaxPlusStep_inv (k : ℕ) [NeZero k] (I : TropInst (MaxPlusMat k))
    (w : List Bool) :
    ∀ m ≤ I.weights.length,
      iterUnary (fun q ↦ clampedSubprodMaxPlusStep k q.1.1.1 q.1.1.2 q.1.2 q.2)
          (fun _ ↦ []) (I, w) m =
        Option.elim
          (evalSubprod mulMaxPlus powMaxPlus (I.weights.take m)
            ((List.range m).map (binWitExp w (encodeBinMaxPlusInst k I).length)))
          []
          (fun P ↦ matBitsPack (encodeBinaryNat (maxEntryMaxPlus I.target + 1)).length
            (rowMajorList (clampMaxPlus (maxEntryMaxPlus I.target) P))) := by
  intro m hm
  let B := maxEntryMaxPlus I.target
  let W := (encodeBinaryNat (B + 1)).length
  let V := (encodeBinMaxPlusInst k I).length
  induction m with
  | zero => simp [iterUnary_zero]
  | succ m ih =>
    have hm_lt : m < I.weights.length := by omega
    rw [iterUnary_succ, ih (by omega), List.take_succ_eq_append_getElem hm_lt,
      List.range_succ, List.map_append, List.map_singleton]
    dsimp only [clampedSubprodMaxPlusStep]
    have hgetm : (I.weights ++ [I.target]).getD m I.target = I.weights[m]'hm_lt := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hm_lt]
    have hmatW : matBitsPack W ((List.range (k ^ 2)).map fun r ↦
        min (B + 1) ((rowMajorList ((I.weights ++ [I.target]).getD m I.target)).getD r 0)) =
        matBitsPack W (rowMajorList (clampMaxPlus B (I.weights[m]'hm_lt))) := by
      rw [hgetm, rowMajorList_clampMaxPlus_eq]
    have hev := evalSubprod_append_single mulMaxPlus powMaxPlus mulMaxPlus_assoc
      (I.weights.take m) ((List.range m).map (binWitExp w V)) (I.weights[m]'hm_lt)
      (binWitExp w V m) (by simp [hm_lt.le])
    rw [hev]
    by_cases hx : binWitExp w V m = 0
    · change (if binWitExp w V m = 0 then _ else _) =
        Option.elim (if binWitExp w V m = 0 then _ else _) [] _
      rw [ite_eq_left hx, ite_eq_left hx]
    · have hxpos : 1 ≤ binWitExp w V m := Nat.pos_of_ne_zero hx
      change (if binWitExp w V m = 0 then _ else _) =
        Option.elim (if binWitExp w V m = 0 then _ else _) [] _
      rw [ite_eq_right hx, ite_eq_right hx]
      have hpow := clampedPowBits_maxPlus_spec B W (I.weights[m]'hm_lt) le_rfl hxpos
      rw [hmatW, hpow]
      cases hprev : evalSubprod mulMaxPlus powMaxPlus (I.weights.take m)
          ((List.range m).map (binWitExp w V)) with
      | none =>
        dsimp only [B, W]
        simp only [Option.elim_none, ↓reduceIte, Option.elim_some]
      | some P =>
        have hne : matBitsPack W (rowMajorList (clampMaxPlus B P)) ≠ [] := by
          intro h
          have := congrArg List.length h
          rw [matBitsPack_length, length_rowMajorList, List.length_nil] at this
          have hWpos : 0 < W := length_encodeBinaryNat_pos (Nat.succ_pos B)
          have hkpos : 0 < k := NeZero.pos k
          nlinarith
        have hP_len : (rowMajorList (clampMaxPlus B P)).length = k ^ 2 := length_rowMajorList _
        have hP_mem := clampMaxPlus_mem_len B W P le_rfl
        have hf_len : (rowMajorList (clampMaxPlus B (powMaxPlus (I.weights[m]'hm_lt)
            (binWitExp w V m)))).length = k ^ 2 := length_rowMajorList _
        have hf_mem := clampMaxPlus_mem_len B W
          (powMaxPlus (I.weights[m]'hm_lt) (binWitExp w V m)) le_rfl
        split_ifs with hif
        · exact absurd hif hne
        · dsimp only [B, W] at hP_len hP_mem hf_len hf_mem ⊢
          simp only [Option.elim_some]
          rw [matBitsPack_clampedMatMulState _ _ hP_mem hf_mem hP_len hf_len (NeZero.pos k),
            clampedStep_mulMaxPlus]

private def clampedSubprodMaxTimesStep (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k))
    (w : List Bool) (j : ℕ) (acc : List Bool) : List Bool :=
  let B := maxEntryMaxTimes I.target
  let W := (encodeBinaryNat (B + 1)).length
  let x := binWitExp w (encodeBinMaxTimesInst k I).length j
  if x = 0 then acc
  else
    let matW := matBitsPack W ((List.range (k ^ 2)).map fun r ↦
      min (B + 1) (((rowMajorList ((I.weights ++ [I.target]).getD j I.target)).map
        PNat.val).getD r 0))
    let fac := clampedPowBits false k B W matW x
    if acc = [] then fac else clampedMatMulBits false k B W acc fac

private lemma clampedSubprodMaxTimesStep_inv (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k))
    (w : List Bool) :
    ∀ m ≤ I.weights.length,
      iterUnary (fun q ↦ clampedSubprodMaxTimesStep k q.1.1.1 q.1.1.2 q.1.2 q.2)
          (fun _ ↦ []) (I, w) m =
        Option.elim
          (evalSubprod mulMaxTimes powMaxTimes (I.weights.take m)
            ((List.range m).map (binWitExp w (encodeBinMaxTimesInst k I).length)))
          []
          (fun P ↦ matBitsPack (encodeBinaryNat (maxEntryMaxTimes I.target + 1)).length
            (rowMajorList (clampMaxTimes (maxEntryMaxTimes I.target) P))) := by
  intro m hm
  let B := maxEntryMaxTimes I.target
  let W := (encodeBinaryNat (B + 1)).length
  let V := (encodeBinMaxTimesInst k I).length
  induction m with
  | zero => simp [iterUnary_zero]
  | succ m ih =>
    have hm_lt : m < I.weights.length := by omega
    rw [iterUnary_succ, ih (by omega), List.take_succ_eq_append_getElem hm_lt,
      List.range_succ, List.map_append, List.map_singleton]
    dsimp only [clampedSubprodMaxTimesStep]
    have hgetm : (I.weights ++ [I.target]).getD m I.target = I.weights[m]'hm_lt := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hm_lt]
    have hmatW : matBitsPack W ((List.range (k ^ 2)).map fun r ↦
        min (B + 1) (((rowMajorList ((I.weights ++ [I.target]).getD m I.target)).map
          PNat.val).getD r 0)) =
        matBitsPack W (rowMajorList (clampMaxTimes B (I.weights[m]'hm_lt))) := by
      rw [hgetm, rowMajorList_clampMaxTimes_eq]
    have hev := evalSubprod_append_single mulMaxTimes powMaxTimes mulMaxTimes_assoc
      (I.weights.take m) ((List.range m).map (binWitExp w V)) (I.weights[m]'hm_lt)
      (binWitExp w V m) (by simp [hm_lt.le])
    rw [hev]
    by_cases hx : binWitExp w V m = 0
    · change (if binWitExp w V m = 0 then _ else _) =
        Option.elim (if binWitExp w V m = 0 then _ else _) [] _
      rw [ite_eq_left hx, ite_eq_left hx]
    · have hxpos : 1 ≤ binWitExp w V m := Nat.pos_of_ne_zero hx
      change (if binWitExp w V m = 0 then _ else _) =
        Option.elim (if binWitExp w V m = 0 then _ else _) [] _
      rw [ite_eq_right hx, ite_eq_right hx]
      have hpow := clampedPowBits_maxTimes_spec B W (I.weights[m]'hm_lt) le_rfl hxpos
      rw [hmatW, hpow]
      cases hprev : evalSubprod mulMaxTimes powMaxTimes (I.weights.take m)
          ((List.range m).map (binWitExp w V)) with
      | none =>
        dsimp only [B, W]
        simp only [Option.elim_none, ↓reduceIte, Option.elim_some]
      | some P =>
        have hne : matBitsPack W (rowMajorList (clampMaxTimes B P)) ≠ [] := by
          intro h
          have := congrArg List.length h
          rw [matBitsPack_length, length_rowMajorList, List.length_nil] at this
          have hWpos : 0 < W := length_encodeBinaryNat_pos (Nat.succ_pos B)
          have hkpos : 0 < k := NeZero.pos k
          nlinarith
        have hP_len : (rowMajorList (clampMaxTimes B P)).length = k ^ 2 := length_rowMajorList _
        have hP_mem := clampMaxTimes_mem_len B W P le_rfl
        have hf_len : (rowMajorList (clampMaxTimes B (powMaxTimes (I.weights[m]'hm_lt)
            (binWitExp w V m)))).length = k ^ 2 := length_rowMajorList _
        have hf_mem := clampMaxTimes_mem_len B W
          (powMaxTimes (I.weights[m]'hm_lt) (binWitExp w V m)) le_rfl
        split_ifs with hif
        · exact absurd hif hne
        · dsimp only [B, W] at hP_len hP_mem hf_len hf_mem ⊢
          simp only [Option.elim_some]
          rw [matBitsPack_clampedMatMulState _ _ hP_mem hf_mem hP_len hf_len (NeZero.pos k),
            clampedStep_maxTimes, ← clampMaxTimes_mulMaxTimes]

private lemma computableInPolyTime_clampedSubprodMaxPlus (k : ℕ) [NeZero k] :
    ComputableInPolyTime
      (encodeProdList (encodeBinMaxPlusInst k) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p : TropInst (MaxPlusMat k) × List Bool ↦
        iterUnary (fun q ↦ clampedSubprodMaxPlusStep k q.1.1.1 q.1.1.2 q.1.2 q.2)
          (fun _ ↦ []) p p.1.weights.length) := by
  let enc := encodeProdList (encodeBinMaxPlusInst k) (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.weights.length) :=
    np3_pfst.comp (tropInstMatCount_maxPlus k)
  have hB : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ maxEntryMaxPlus q.1.1.1.target) :=
    ((np3_pfst.comp np3_pfst).comp np3_pfst).comp (computableInPolyTime_maxEntryMaxPlus k)
  have hB1 : ComputableInPolyTime encS encodeBinaryNat
      (fun q ↦ maxEntryMaxPlus q.1.1.1.target + 1) :=
    np3_pbinAdd hB (np3_pconst 1)
  have hW : ComputableInPolyTime encS unaryUnit
      (fun q ↦ (encodeBinaryNat (maxEntryMaxPlus q.1.1.1.target + 1)).length) :=
    (hB1.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)).comp
      (computableInPolyTime_length id)
  have hx : ComputableInPolyTime encS encodeBinaryNat
      (fun q ↦ binWitExp q.1.1.2 (encodeBinMaxPlusInst k q.1.1.1).length q.1.2) :=
    np3_pfst.comp (computableInPolyTime_binWitExp_of (ea := encodeBinMaxPlusInst k))
  have hx0 : ComputableInPolyTime encS encodeBool
      (fun q ↦ decide (binWitExp q.1.1.2 (encodeBinMaxPlusInst k q.1.1.1).length q.1.2 = 0)) :=
    np3_pbinEq hx (np3_pconst 0)
  have hmatEntry : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBinaryNat
      (fun w : (((TropInst (MaxPlusMat k) × List Bool) × ℕ) × List Bool) × ℕ ↦
        min (maxEntryMaxPlus w.1.1.1.1.target + 1)
          ((rowMajorList ((w.1.1.1.1.weights ++ [w.1.1.1.1.target]).getD w.1.1.2
            w.1.1.1.1.target)).getD w.2 0)) := by
    have hraw : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBinaryNat
        (fun w : (((TropInst (MaxPlusMat k) × List Bool) × ℕ) × List Bool) × ℕ ↦
          if w.1.1.2 ≤ w.1.1.1.1.weights.length then
            (rowMajorList ((w.1.1.1.1.weights ++ [w.1.1.1.1.target]).getD w.1.1.2
              w.1.1.1.1.target)).getD w.2 0
          else 0) :=
      ((((np3_pfst.comp np3_pfst).comp np3_pfst).comp np3_pfst).prodMk
        ((np3_pfst.comp np3_pfst).comp np3_psnd)).prodMk np3_psnd |>.comp
          (computableInPolyTime_matEntry_maxPlus k)
    have hent : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBinaryNat
        (fun w : (((TropInst (MaxPlusMat k) × List Bool) × ℕ) × List Bool) × ℕ ↦
          (rowMajorList ((w.1.1.1.1.weights ++ [w.1.1.1.1.target]).getD w.1.1.2
            w.1.1.1.1.target)).getD w.2 0) := by
      have hlen_w : ComputableInPolyTime (encodeProdList encS unaryUnit) unaryUnit
          (fun w ↦ w.1.1.1.1.weights.length) :=
        (((np3_pfst.comp np3_pfst).comp np3_pfst).comp np3_pfst).comp (tropInstMatCount_maxPlus k)
      have hle_w : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBool
          (fun w ↦ decide (w.1.1.2 ≤ w.1.1.1.1.weights.length)) :=
        np3_ple ((np3_pfst.comp np3_pfst).comp np3_psnd) hlen_w
      have hfallback : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBinaryNat
          (fun w ↦ (rowMajorList w.1.1.1.1.target).getD w.2 0) :=
        ((((((np3_pfst.comp np3_pfst).comp np3_pfst).comp np3_pfst).prodMk hlen_w).prodMk
          np3_psnd).comp (computableInPolyTime_matEntry_maxPlus k)).of_eq fun w ↦ by
            simp [List.getD_eq_getElem?_getD]
      refine (ComputableInPolyTime.ite hle_w hraw hfallback).of_eq fun w ↦ ?_
      by_cases hm : w.1.1.2 ≤ w.1.1.1.1.weights.length
      · simp [hm]
      · have hdec : decide (w.1.1.2 ≤ w.1.1.1.1.weights.length) = false := decide_eq_false hm
        rw [ite_eq_right (by simp [hdec])]
        have hnone : (w.1.1.1.1.weights ++ [w.1.1.1.1.target]).getD w.1.1.2 w.1.1.1.1.target =
            w.1.1.1.1.target := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
        rw [hnone]
    exact np3_pbinMin (np3_pfst.comp hB1) hent
  have hmatW : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ matBitsPack (encodeBinaryNat (maxEntryMaxPlus q.1.1.1.target + 1)).length
        ((List.range (k ^ 2)).map fun r ↦
          min (maxEntryMaxPlus q.1.1.1.target + 1)
            ((rowMajorList ((q.1.1.1.weights ++ [q.1.1.1.target]).getD q.1.2
              q.1.1.1.target)).getD r 0))) :=
    computableInPolyTime_buildMatBitsPack (k ^ 2) hW hmatEntry
  have hfac := (((hB.prodMk hW).prodMk hmatW).prodMk hx).comp
    (computableInPolyTime_clampedPowBits true k)
  have haccNil : ComputableInPolyTime encS encodeBool (fun q ↦ decide (q.2 = [])) :=
    np3_ple (np3_psnd.comp (computableInPolyTime_length id)) (np3_pconst 0) |>.of_eq fun q ↦ by
      simp [List.length_eq_zero_iff]
  have hmul := ((hB.prodMk hW).prodMk (np3_psnd.prodMk hfac)).comp
    (computableInPolyTime_clampedMatMulBits true k)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ clampedSubprodMaxPlusStep k q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    (ComputableInPolyTime.ite hx0 np3_psnd (ComputableInPolyTime.ite haccNil hfac hmul)).of_eq
      fun q ↦ by dsimp only [clampedSubprodMaxPlusStep]; split_ifs <;> simp_all
  let P : Polynomial ℕ := Polynomial.C (k ^ 2) * (Polynomial.X + Polynomial.C 1)
  refine hn.iterate_unary (np3_pconst []) hstep P fun ⟨I, w⟩ j hj ↦ ?_
  rw [clampedSubprodMaxPlusStep_inv k I w j hj]
  have hW_le : (encodeBinaryNat (maxEntryMaxPlus I.target + 1)).length ≤
      (enc (I, w)).length + 1 := by
    dsimp only [enc]
    simp only [length_encodeProdList, id_eq, length_encodeBinMaxPlusInst]
    have hsucc := encodeBinaryNat_succ_length_le (maxEntryMaxPlus I.target)
    have hmax_le := maxEntryMaxPlus_sz_le I
    omega
  cases evalSubprod mulMaxPlus powMaxPlus (I.weights.take j)
      ((List.range j).map (binWitExp w (encodeBinMaxPlusInst k I).length)) with
  | none => simp
  | some Pmat =>
    simp only [Option.elim_some, matBitsPack_length, length_rowMajorList, P, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.mul_le_mul_left (k ^ 2) hW_le

private lemma computableInPolyTime_clampedSubprodMaxTimes (k : ℕ) [NeZero k] :
    ComputableInPolyTime
      (encodeProdList (encodeBinMaxTimesInst k) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p : TropInst (MaxTimesMat k) × List Bool ↦
        iterUnary (fun q ↦ clampedSubprodMaxTimesStep k q.1.1.1 q.1.1.2 q.1.2 q.2)
          (fun _ ↦ []) p p.1.weights.length) := by
  let enc := encodeProdList (encodeBinMaxTimesInst k) (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.weights.length) :=
    np3_pfst.comp (tropInstMatCount_maxTimes k)
  have hB : ComputableInPolyTime encS encodeBinaryNat
      (fun q ↦ maxEntryMaxTimes q.1.1.1.target) :=
    ((np3_pfst.comp np3_pfst).comp np3_pfst).comp (computableInPolyTime_maxEntryMaxTimes k)
  have hB1 : ComputableInPolyTime encS encodeBinaryNat
      (fun q ↦ maxEntryMaxTimes q.1.1.1.target + 1) :=
    np3_pbinAdd hB (np3_pconst 1)
  have hW : ComputableInPolyTime encS unaryUnit
      (fun q ↦ (encodeBinaryNat (maxEntryMaxTimes q.1.1.1.target + 1)).length) :=
    (hB1.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)).comp
      (computableInPolyTime_length id)
  have hx : ComputableInPolyTime encS encodeBinaryNat
      (fun q ↦ binWitExp q.1.1.2 (encodeBinMaxTimesInst k q.1.1.1).length q.1.2) :=
    np3_pfst.comp (computableInPolyTime_binWitExp_of (ea := encodeBinMaxTimesInst k))
  have hx0 : ComputableInPolyTime encS encodeBool
      (fun q ↦ decide (binWitExp q.1.1.2 (encodeBinMaxTimesInst k q.1.1.1).length q.1.2 = 0)) :=
    np3_pbinEq hx (np3_pconst 0)
  have hmatEntry : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBinaryNat
      (fun w : (((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool) × ℕ ↦
        min (maxEntryMaxTimes w.1.1.1.1.target + 1)
          (((rowMajorList ((w.1.1.1.1.weights ++ [w.1.1.1.1.target]).getD w.1.1.2
            w.1.1.1.1.target)).map PNat.val).getD w.2 0)) := by
    have hraw : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBinaryNat
        (fun w : (((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool) × ℕ ↦
          if w.1.1.2 ≤ w.1.1.1.1.weights.length then
            ((rowMajorList ((w.1.1.1.1.weights ++ [w.1.1.1.1.target]).getD w.1.1.2
              w.1.1.1.1.target)).map PNat.val).getD w.2 0
          else 0) :=
      ((((np3_pfst.comp np3_pfst).comp np3_pfst).comp np3_pfst).prodMk
        ((np3_pfst.comp np3_pfst).comp np3_psnd)).prodMk np3_psnd |>.comp
          (computableInPolyTime_matEntry_maxTimes k)
    have hent : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBinaryNat
        (fun w : (((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool) × ℕ ↦
          ((rowMajorList ((w.1.1.1.1.weights ++ [w.1.1.1.1.target]).getD w.1.1.2
            w.1.1.1.1.target)).map PNat.val).getD w.2 0) := by
      have hlen_w : ComputableInPolyTime (encodeProdList encS unaryUnit) unaryUnit
          (fun w ↦ w.1.1.1.1.weights.length) :=
        (((np3_pfst.comp np3_pfst).comp np3_pfst).comp np3_pfst).comp (tropInstMatCount_maxTimes k)
      have hle_w : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBool
          (fun w ↦ decide (w.1.1.2 ≤ w.1.1.1.1.weights.length)) :=
        np3_ple ((np3_pfst.comp np3_pfst).comp np3_psnd) hlen_w
      have hfallback : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBinaryNat
          (fun w ↦ ((rowMajorList w.1.1.1.1.target).map PNat.val).getD w.2 0) :=
        ((((((np3_pfst.comp np3_pfst).comp np3_pfst).comp np3_pfst).prodMk hlen_w).prodMk
          np3_psnd).comp (computableInPolyTime_matEntry_maxTimes k)).of_eq fun w ↦ by
            simp [List.getD_eq_getElem?_getD]
      refine (ComputableInPolyTime.ite hle_w hraw hfallback).of_eq fun w ↦ ?_
      by_cases hm : w.1.1.2 ≤ w.1.1.1.1.weights.length
      · simp [hm]
      · have hdec : decide (w.1.1.2 ≤ w.1.1.1.1.weights.length) = false := decide_eq_false hm
        rw [ite_eq_right (by simp [hdec])]
        have hnone : (w.1.1.1.1.weights ++ [w.1.1.1.1.target]).getD w.1.1.2 w.1.1.1.1.target =
            w.1.1.1.1.target := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
        rw [hnone]
    exact np3_pbinMin (np3_pfst.comp hB1) hent
  have hmatW : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ matBitsPack (encodeBinaryNat (maxEntryMaxTimes q.1.1.1.target + 1)).length
        ((List.range (k ^ 2)).map fun r ↦
          min (maxEntryMaxTimes q.1.1.1.target + 1)
            (((rowMajorList ((q.1.1.1.weights ++ [q.1.1.1.target]).getD q.1.2
              q.1.1.1.target)).map PNat.val).getD r 0))) :=
    computableInPolyTime_buildMatBitsPack (k ^ 2) hW hmatEntry
  have hfac := (((hB.prodMk hW).prodMk hmatW).prodMk hx).comp
    (computableInPolyTime_clampedPowBits false k)
  have haccNil : ComputableInPolyTime encS encodeBool (fun q ↦ decide (q.2 = [])) :=
    np3_ple (np3_psnd.comp (computableInPolyTime_length id)) (np3_pconst 0) |>.of_eq fun q ↦ by
      simp [List.length_eq_zero_iff]
  have hmul := ((hB.prodMk hW).prodMk (np3_psnd.prodMk hfac)).comp
    (computableInPolyTime_clampedMatMulBits false k)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ clampedSubprodMaxTimesStep k q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    (ComputableInPolyTime.ite hx0 np3_psnd (ComputableInPolyTime.ite haccNil hfac hmul)).of_eq
      fun q ↦ by dsimp only [clampedSubprodMaxTimesStep]; split_ifs <;> simp_all
  let P : Polynomial ℕ := Polynomial.C (k ^ 2) * (Polynomial.X + Polynomial.C 1)
  refine hn.iterate_unary (np3_pconst []) hstep P fun ⟨I, w⟩ j hj ↦ ?_
  rw [clampedSubprodMaxTimesStep_inv k I w j hj]
  have hW_le : (encodeBinaryNat (maxEntryMaxTimes I.target + 1)).length ≤
      (enc (I, w)).length + 1 := by
    dsimp only [enc]
    simp only [length_encodeProdList, id_eq, length_encodeBinMaxTimesInst]
    have hsucc := encodeBinaryNat_succ_length_le (maxEntryMaxTimes I.target)
    have hmax_le := maxEntryMaxTimes_sz_le I
    omega
  cases evalSubprod mulMaxTimes powMaxTimes (I.weights.take j)
      ((List.range j).map (binWitExp w (encodeBinMaxTimesInst k I).length)) with
  | none => simp
  | some Pmat =>
    simp only [Option.elim_some, matBitsPack_length, length_rowMajorList, P, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.mul_le_mul_left (k ^ 2) hW_le

private lemma size2Nat_two_mul_add_one_le (n : ℕ) : size2Nat (2 * n + 1) ≤ size2Nat n + 1 := by
  rw [size2Nat_of_pos (Nat.succ_pos _)]
  have hlt : 2 * n + 1 < 2 ^ (size2Nat n + 1) := by
    have h1 : n < 2 ^ size2Nat n := by
      rw [← length_encodeBinaryNat_eq_size2Nat]
      exact lt_two_pow_length_encodeBinaryNat n
    rw [pow_succ']
    omega
  have hlog := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hlt
  omega

private lemma maxPlus_inNP_core (k : ℕ) [NeZero k] (isSSP : Bool) :
    InNP (encodeBinMaxPlusInst k)
      {I : TropInst (MaxPlusMat k) |
        ∃ exps : List ℕ, exps.length = I.weights.length ∧
          (if isSSP then ∀ x ∈ exps, x ≤ 1 else True) ∧
          evalSubprod mulMaxPlus powMaxPlus I.weights exps = some I.target} := by
  let enc := encodeProdList (encodeBinMaxPlusInst k) (id : List Bool → List Bool)
  have hB : ComputableInPolyTime enc encodeBinaryNat (fun p ↦ maxEntryMaxPlus p.1.target) :=
    np3_pfst.comp (computableInPolyTime_maxEntryMaxPlus k)
  have hW : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (encodeBinaryNat (maxEntryMaxPlus p.1.target + 1)).length) :=
    ((np3_pbinAdd hB (np3_pconst 1)).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)).comp
        (computableInPolyTime_length id)
  have hlen : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.weights.length) :=
    np3_pfst.comp (tropInstMatCount_maxPlus k)
  have htargetEnt : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBinaryNat
      (fun w ↦ (rowMajorList w.1.1.target).getD w.2 0) := by
    refine (((np3_pfst.comp np3_pfst).prodMk (np3_pfst.comp hlen)).prodMk np3_psnd |>.comp
      (computableInPolyTime_matEntry_maxPlus k)).of_eq fun ⟨⟨I, _⟩, r⟩ ↦ ?_
    simp [List.getD_eq_getElem?_getD]
  have htargetBits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ matBitsPack (encodeBinaryNat (maxEntryMaxPlus p.1.target + 1)).length
        ((List.range (k ^ 2)).map fun r ↦ (rowMajorList p.1.target).getD r 0)) :=
    computableInPolyTime_buildMatBitsPack (k ^ 2) hW htargetEnt
  have hexp : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBinaryNat
      (fun q ↦ binWitExp q.1.2 (encodeBinMaxPlusInst k q.1.1).length q.2) :=
    computableInPolyTime_binWitExp_of
  have hchk : ComputableInPolyTime enc encodeBool
      (fun p ↦ if isSSP then
        (List.range p.1.weights.length).all fun i ↦
          decide (binWitExp p.2 (encodeBinMaxPlusInst k p.1).length i ≤ 1)
        else true) :=
    if hs : isSSP then (hlen.forall_lt (np3_pbinLe hexp (np3_pconst 1))).of_eq fun _ ↦ by simp [hs]
    else (np3_pconst true).of_eq fun _ ↦ by simp [hs]
  have heqBits : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide (iterUnary (fun q ↦ clampedSubprodMaxPlusStep k q.1.1.1 q.1.1.2 q.1.2 q.2)
          (fun _ ↦ []) p p.1.weights.length =
        matBitsPack (encodeBinaryNat (maxEntryMaxPlus p.1.target + 1)).length
          ((List.range (k ^ 2)).map fun r ↦ (rowMajorList p.1.target).getD r 0))) :=
    ((computableInPolyTime_clampedSubprodMaxPlus k).prodMk htargetBits).comp
      computableInPolyTime_boolList_eq
  have hV := heqBits.and hchk
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2, _, hV, fun I ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq]
  let V := (encodeBinMaxPlusInst k I).length
  let B := maxEntryMaxPlus I.target
  let W := (encodeBinaryNat (B + 1)).length
  have htarget_eq : ((List.range (k ^ 2)).map fun r ↦ (rowMajorList I.target).getD r 0) =
      rowMajorList (clampMaxPlus B I.target) := by
    rw [← rowMajorList_clampMaxPlus_eq B I.target]
    refine List.map_congr_left fun r hr ↦ ?_
    rw [List.mem_range] at hr
    have hkpos : 0 < k := NeZero.pos k
    have hi : r / k < k := by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr
    have hj : r % k < k := Nat.mod_lt r hkpos
    have h1 := getD_rowMajorList I.target ⟨r / k, hi⟩ ⟨r % k, hj⟩
    change (rowMajorList I.target).getD ((r / k) * k + r % k) 0 = I.target ⟨r / k, hi⟩ ⟨r % k, hj⟩
      at h1
    rw [Nat.div_add_mod'] at h1
    rw [h1]
    exact (min_eq_right (Nat.le_succ_of_le
      (entry_le_maxEntryMaxPlus I.target ⟨r / k, hi⟩ ⟨r % k, hj⟩))).symm
  have hinv_I : ∀ w,
      (iterUnary (fun q ↦ clampedSubprodMaxPlusStep k q.1.1.1 q.1.1.2 q.1.2 q.2)
          (fun _ ↦ []) (I, w) I.weights.length =
        matBitsPack W ((List.range (k ^ 2)).map fun r ↦ (rowMajorList I.target).getD r 0)) ↔
        evalSubprod mulMaxPlus powMaxPlus I.weights ((List.range I.weights.length).map
          (binWitExp w V)) = some I.target := by
    intro w
    rw [clampedSubprodMaxPlusStep_inv k I w I.weights.length le_rfl, List.take_length, htarget_eq]
    cases hev : evalSubprod mulMaxPlus powMaxPlus I.weights
        ((List.range I.weights.length).map (binWitExp w V)) with
    | none =>
      simp only [Option.elim_none]
      constructor
      · intro h
        have hlen := congrArg List.length h
        rw [List.length_nil, matBitsPack_length, length_rowMajorList] at hlen
        have hWpos : 0 < W := length_encodeBinaryNat_pos (Nat.succ_pos B)
        have hkpos : 0 < k := NeZero.pos k
        exfalso; nlinarith
      · intro h; cases h
    | some Pmat =>
      simp only [Option.elim_some, Option.some.injEq]
      constructor
      · intro h
        have hlist := matBitsPack_injective (by simp [length_rowMajorList])
          (clampMaxPlus_mem_len B W Pmat le_rfl) (clampMaxPlus_mem_len B W I.target le_rfl) h
        exact (clampMaxPlus_eq_iff B Pmat I.target (fun i j ↦ entry_le_maxEntryMaxPlus _ i j)).mp
          (rowMajorList_injective hlist)
      · intro h; subst h; rfl
  constructor
  · rintro ⟨exps, hlen, hssp, heval⟩
    obtain ⟨exps', hlen', hssp', heval', hbnd⟩ : ∃ exps' : List ℕ,
        exps'.length = I.weights.length ∧ (if isSSP then ∀ x ∈ exps', x ≤ 1 else True) ∧
          evalSubprod mulMaxPlus powMaxPlus I.weights exps' = some I.target ∧
          ∀ x ∈ exps', x ≤ 2 * B + 1 := by
      by_cases hs : isSSP
      · simp only [hs] at hssp ⊢
        refine ⟨exps, hlen, hssp, heval, fun x hx ↦ (hssp x hx).trans (by omega)⟩
      · simp only [hs] at ⊢
        obtain ⟨exps', hlen', hb, hev'⟩ :=
          kpMaxPlus_bounded_witness (mem_kpMaxPlus_iff.mpr ⟨exps, hlen, heval⟩)
        exact ⟨exps', hlen', trivial, hev', hb⟩
    have hbnd_bin : ∀ y ∈ exps', (encodeBinaryNat y).length ≤ V := fun y hy ↦ by
      rw [length_encodeBinaryNat_eq_size2Nat]
      have hlen_ge : 1 ≤ I.weights.length := by
        by_contra h0
        have hnil : I.weights.length = 0 := by omega
        rw [hnil] at hlen'
        have := List.eq_nil_of_length_eq_zero hlen'; subst this; cases hy
      have hsz_t : size2MatMaxPlus I.target + 1 ≤ size2InstMaxPlus I := by
        rw [size2InstMaxPlus_def]; omega
      have h1 : size2Nat y ≤ size2Nat (2 * B + 1) := size2Nat_mono (hbnd y hy)
      have h2 := size2Nat_two_mul_add_one_le B
      have h4 : size2Nat B ≤ size2MatMaxPlus I.target := by
        obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : Fin k, B = I.target i₀ j₀ := by
          simp only [B, maxEntryMaxPlus_def]
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ I.target i j))
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun j ↦ I.target i₀ j)
          exact ⟨i₀, j₀, hi₀.trans hj₀⟩
        rw [hij, size2MatMaxPlus_def]
        have hs1 := Finset.single_le_sum (f := fun j ↦ size2Nat (I.target i₀ j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
        have hs2 := Finset.single_le_sum (f := fun i ↦ ∑ j : Fin k, size2Nat (I.target i j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        have hk2 : 1 ≤ k ^ 2 := by have := NeZero.pos k; nlinarith
        have h12 := hs1.trans hs2
        omega
      dsimp only [V]; rw [length_encodeBinMaxPlusInst]
      omega
    have hpad := binWitExp_pad exps' V hbnd_bin
    let w := exps'.flatMap fun x ↦
      encodeBinaryNat x ++ List.replicate (V - (encodeBinaryNat x).length) false
    have hexps_eq : (List.range I.weights.length).map (binWitExp w V) = exps' :=
      List.ext_getElem (by simp [hlen']) fun i _ h2 ↦ by
        simp only [List.getElem_map, List.getElem_range]; exact hpad.2 i h2
    refine ⟨w, ?_, ?_, ?_⟩
    · have hnV : I.weights.length ≤ V := by
        dsimp only [V]; rw [length_encodeBinMaxPlusInst, size2InstMaxPlus_def]; omega
      rw [hpad.1, hlen', sq]; exact Nat.mul_le_mul_right V hnV
    · rw [hinv_I w, hexps_eq]; exact heval'
    · by_cases hs : isSSP
      · simp only [hs, ↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hssp' ⊢
        intro i hi
        have hmem : binWitExp w V i ∈ exps' := by
          rw [← hexps_eq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
        exact hssp' _ hmem
      · simp [hs]
  · rintro ⟨w, _, hVw, hcw⟩
    refine ⟨(List.range I.weights.length).map (binWitExp w V), by simp, ?_, (hinv_I w).mp hVw⟩
    by_cases hs : isSSP
    · simp only [hs, ↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq,
        List.mem_map] at hcw ⊢
      rintro x ⟨i, hi, rfl⟩; exact hcw i hi
    · simp [hs]

private lemma maxTimes_inNP_core (k : ℕ) [NeZero k] (isSSP : Bool) :
    InNP (encodeBinMaxTimesInst k)
      {I : TropInst (MaxTimesMat k) |
        ∃ exps : List ℕ, exps.length = I.weights.length ∧
          (if isSSP then ∀ x ∈ exps, x ≤ 1 else True) ∧
          evalSubprod mulMaxTimes powMaxTimes I.weights exps = some I.target} := by
  let enc := encodeProdList (encodeBinMaxTimesInst k) (id : List Bool → List Bool)
  have hB : ComputableInPolyTime enc encodeBinaryNat (fun p ↦ maxEntryMaxTimes p.1.target) :=
    np3_pfst.comp (computableInPolyTime_maxEntryMaxTimes k)
  have hW : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (encodeBinaryNat (maxEntryMaxTimes p.1.target + 1)).length) :=
    ((np3_pbinAdd hB (np3_pconst 1)).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)).comp
        (computableInPolyTime_length id)
  have hlen : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.weights.length) :=
    np3_pfst.comp (tropInstMatCount_maxTimes k)
  have htargetEnt : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBinaryNat
      (fun w ↦ ((rowMajorList w.1.1.target).map PNat.val).getD w.2 0) := by
    refine (((np3_pfst.comp np3_pfst).prodMk (np3_pfst.comp hlen)).prodMk np3_psnd |>.comp
      (computableInPolyTime_matEntry_maxTimes k)).of_eq fun ⟨⟨I, _⟩, r⟩ ↦ ?_
    simp [List.getD_eq_getElem?_getD]
  have htargetBits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ matBitsPack (encodeBinaryNat (maxEntryMaxTimes p.1.target + 1)).length
        ((List.range (k ^ 2)).map fun r ↦
          ((rowMajorList p.1.target).map PNat.val).getD r 0)) :=
    computableInPolyTime_buildMatBitsPack (k ^ 2) hW htargetEnt
  have hexp : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBinaryNat
      (fun q ↦ binWitExp q.1.2 (encodeBinMaxTimesInst k q.1.1).length q.2) :=
    computableInPolyTime_binWitExp_of
  have hchk : ComputableInPolyTime enc encodeBool
      (fun p ↦ if isSSP then
        (List.range p.1.weights.length).all fun i ↦
          decide (binWitExp p.2 (encodeBinMaxTimesInst k p.1).length i ≤ 1)
        else true) :=
    if hs : isSSP then (hlen.forall_lt (np3_pbinLe hexp (np3_pconst 1))).of_eq fun _ ↦ by simp [hs]
    else (np3_pconst true).of_eq fun _ ↦ by simp [hs]
  have heqBits : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide (iterUnary (fun q ↦ clampedSubprodMaxTimesStep k q.1.1.1 q.1.1.2 q.1.2 q.2)
          (fun _ ↦ []) p p.1.weights.length =
        matBitsPack (encodeBinaryNat (maxEntryMaxTimes p.1.target + 1)).length
          ((List.range (k ^ 2)).map fun r ↦
            ((rowMajorList p.1.target).map PNat.val).getD r 0))) :=
    ((computableInPolyTime_clampedSubprodMaxTimes k).prodMk htargetBits).comp
      computableInPolyTime_boolList_eq
  have hV := heqBits.and hchk
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2, _, hV, fun I ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq]
  let V := (encodeBinMaxTimesInst k I).length
  let B := maxEntryMaxTimes I.target
  let W := (encodeBinaryNat (B + 1)).length
  have htarget_eq : ((List.range (k ^ 2)).map fun r ↦
      ((rowMajorList I.target).map PNat.val).getD r 0) =
      rowMajorList (clampMaxTimes B I.target) := by
    rw [← rowMajorList_clampMaxTimes_eq B I.target]
    refine List.map_congr_left fun r hr ↦ ?_
    rw [List.mem_range] at hr
    have hkpos : 0 < k := NeZero.pos k
    have hi : r / k < k := by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr
    have hj : r % k < k := Nat.mod_lt r hkpos
    have h1 := getD_rowMajorList I.target ⟨r / k, hi⟩ ⟨r % k, hj⟩
    have hmap_get : ((rowMajorList I.target).map PNat.val).getD r 0 =
        (I.target ⟨r / k, hi⟩ ⟨r % k, hj⟩ : ℕ) := by
      rw [List.getD_eq_getElem _ 0 (by rw [List.length_map, length_rowMajorList]; exact hr),
        List.getElem_map]
      have hm_len : r < (rowMajorList I.target).length := by rw [length_rowMajorList]; exact hr
      have h0 : (rowMajorList I.target)[r]'hm_len = I.target ⟨r / k, hi⟩ ⟨r % k, hj⟩ := by
        rw [← List.getD_eq_getElem _ 1 hm_len]
        conv_lhs => rw [← Nat.div_add_mod' r k]
        exact h1
      rw [h0]
    rw [hmap_get]
    exact (min_eq_right (Nat.le_succ_of_le
      (entry_le_maxEntryMaxTimes I.target ⟨r / k, hi⟩ ⟨r % k, hj⟩))).symm
  have hinv_I : ∀ w,
      (iterUnary (fun q ↦ clampedSubprodMaxTimesStep k q.1.1.1 q.1.1.2 q.1.2 q.2)
          (fun _ ↦ []) (I, w) I.weights.length =
        matBitsPack W ((List.range (k ^ 2)).map fun r ↦
          ((rowMajorList I.target).map PNat.val).getD r 0)) ↔
        evalSubprod mulMaxTimes powMaxTimes I.weights ((List.range I.weights.length).map
          (binWitExp w V)) = some I.target := by
    intro w
    rw [clampedSubprodMaxTimesStep_inv k I w I.weights.length le_rfl, List.take_length, htarget_eq]
    cases hev : evalSubprod mulMaxTimes powMaxTimes I.weights
        ((List.range I.weights.length).map (binWitExp w V)) with
    | none =>
      simp only [Option.elim_none]
      constructor
      · intro h
        have hlen := congrArg List.length h
        rw [List.length_nil, matBitsPack_length, length_rowMajorList] at hlen
        have hWpos : 0 < W := length_encodeBinaryNat_pos (Nat.succ_pos B)
        have hkpos : 0 < k := NeZero.pos k
        exfalso; nlinarith
      · intro h; cases h
    | some Pmat =>
      simp only [Option.elim_some, Option.some.injEq]
      constructor
      · intro h
        have hlist := matBitsPack_injective (by simp [length_rowMajorList])
          (clampMaxTimes_mem_len B W Pmat le_rfl) (clampMaxTimes_mem_len B W I.target le_rfl) h
        exact (clampMaxTimes_eq_iff B Pmat I.target (fun i j ↦ entry_le_maxEntryMaxTimes _ i j)).mp
          (rowMajorList_injective hlist)
      · intro h; subst h; rfl
  constructor
  · rintro ⟨exps, hlen, hssp, heval⟩
    obtain ⟨exps', hlen', hssp', heval', hbnd⟩ : ∃ exps' : List ℕ,
        exps'.length = I.weights.length ∧ (if isSSP then ∀ x ∈ exps', x ≤ 1 else True) ∧
          evalSubprod mulMaxTimes powMaxTimes I.weights exps' = some I.target ∧
          ∀ x ∈ exps', x ≤ 2 * size2Nat B + 1 := by
      by_cases hs : isSSP
      · simp only [hs] at hssp ⊢
        have h1 : 1 ≤ 2 * size2Nat B + 1 := by omega
        exact ⟨exps, hlen, hssp, heval, fun x hx ↦ (hssp x hx).trans h1⟩
      · simp only [hs] at ⊢
        obtain ⟨exps', hlen', hb, hev'⟩ :=
          kpMaxTimes_bounded_witness (mem_kpMaxTimes_iff.mpr ⟨exps, hlen, heval⟩)
        exact ⟨exps', hlen', trivial, hev', hb⟩
    have hbnd_bin : ∀ y ∈ exps', (encodeBinaryNat y).length ≤ V := fun y hy ↦ by
      rw [length_encodeBinaryNat_eq_size2Nat]
      have hlen_ge : 1 ≤ I.weights.length := by
        by_contra h0
        have hnil : I.weights.length = 0 := by omega
        rw [hnil] at hlen'
        have := List.eq_nil_of_length_eq_zero hlen'; subst this; cases hy
      have hsz_t : size2MatMaxTimes I.target + 1 ≤ size2InstMaxTimes I := by
        rw [size2InstMaxTimes_def]; omega
      have h1 : size2Nat y ≤ size2Nat (2 * size2Nat B + 1) := size2Nat_mono (hbnd y hy)
      have h2 := size2Nat_two_mul_add_one_le (size2Nat B)
      have hB_le_sz : size2Nat (size2Nat B) ≤ size2Nat B := size2Nat_le_self (size2Nat B)
      have h4 : size2Nat B ≤ size2MatMaxTimes I.target := by
        obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : Fin k, B = (I.target i₀ j₀ : ℕ) := by
          simp only [B, maxEntryMaxTimes_def]
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (I.target i j : ℕ)))
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun j ↦ (I.target i₀ j : ℕ))
          exact ⟨i₀, j₀, hi₀.trans hj₀⟩
        rw [hij, size2MatMaxTimes_def]
        have hs1 := Finset.single_le_sum (f := fun j ↦ size2Nat (I.target i₀ j : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
        have hs2 := Finset.single_le_sum (f := fun i ↦ ∑ j : Fin k, size2Nat (I.target i j : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        have hk2 : 1 ≤ k ^ 2 := by have := NeZero.pos k; nlinarith
        have h12 := hs1.trans hs2
        omega
      dsimp only [V]; rw [length_encodeBinMaxTimesInst]
      omega
    have hpad := binWitExp_pad exps' V hbnd_bin
    let w := exps'.flatMap fun x ↦
      encodeBinaryNat x ++ List.replicate (V - (encodeBinaryNat x).length) false
    have hexps_eq : (List.range I.weights.length).map (binWitExp w V) = exps' :=
      List.ext_getElem (by simp [hlen']) fun i _ h2 ↦ by
        simp only [List.getElem_map, List.getElem_range]; exact hpad.2 i h2
    refine ⟨w, ?_, ?_, ?_⟩
    · have hnV : I.weights.length ≤ V := by
        dsimp only [V]; rw [length_encodeBinMaxTimesInst, size2InstMaxTimes_def]; omega
      rw [hpad.1, hlen', sq]; exact Nat.mul_le_mul_right V hnV
    · rw [hinv_I w, hexps_eq]; exact heval'
    · by_cases hs : isSSP
      · simp only [hs, ↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hssp' ⊢
        intro i hi
        have hmem : binWitExp w V i ∈ exps' := by
          rw [← hexps_eq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
        exact hssp' _ hmem
      · simp [hs]
  · rintro ⟨w, _, hVw, hcw⟩
    refine ⟨(List.range I.weights.length).map (binWitExp w V), by simp, ?_, (hinv_I w).mp hVw⟩
    by_cases hs : isSSP
    · simp only [hs, ↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq,
        List.mem_map] at hcw ⊢
      rintro x ⟨i, hi, rfl⟩; exact hcw i hi
    · simp [hs]

/-- For every `k ≥ 1`, $\mathbf{SSP}(\mathcal{M}_{\max,+}^k) \in \mathrm{NP}$
under the binary encoding `encodeBinMaxPlusInst k`. -/
theorem sspMaxPlus_inNP (k : ℕ) [NeZero k] :
    InNP (encodeBinMaxPlusInst k) (sspMaxPlus k) := by
  have h := maxPlus_inNP_core k true
  rwa [show {I : TropInst (MaxPlusMat k) |
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        (if true then ∀ x ∈ exps, x ≤ 1 else True) ∧
        evalSubprod mulMaxPlus powMaxPlus I.weights exps = some I.target} =
      sspMaxPlus k from Set.ext fun I ↦ by simp [sspMaxPlus_def, semigroupSSP_def]] at h

/-- For every `k ≥ 1`, $\mathbf{SSP}(\mathcal{M}_{\max,\times}^k) \in \mathrm{NP}$
under the binary encoding `encodeBinMaxTimesInst k`. -/
theorem sspMaxTimes_inNP (k : ℕ) [NeZero k] :
    InNP (encodeBinMaxTimesInst k) (sspMaxTimes k) := by
  have h := maxTimes_inNP_core k true
  rwa [show {I : TropInst (MaxTimesMat k) |
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        (if true then ∀ x ∈ exps, x ≤ 1 else True) ∧
        evalSubprod mulMaxTimes powMaxTimes I.weights exps = some I.target} =
      sspMaxTimes k from Set.ext fun I ↦ by simp [sspMaxTimes_def, semigroupSSP_def]] at h

/-- For every `k ≥ 1`, $\mathbf{KP}(\mathcal{M}_{\max,+}^k) \in \mathrm{NP}$
under the binary encoding `encodeBinMaxPlusInst k`. -/
theorem kpMaxPlus_inNP (k : ℕ) [NeZero k] :
    InNP (encodeBinMaxPlusInst k) (kpMaxPlus k) := by
  have h := maxPlus_inNP_core k false
  rwa [show {I : TropInst (MaxPlusMat k) |
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        (if false then ∀ x ∈ exps, x ≤ 1 else True) ∧
        evalSubprod mulMaxPlus powMaxPlus I.weights exps = some I.target} =
      kpMaxPlus k from Set.ext fun I ↦ by simp [kpMaxPlus_def, semigroupKP_def]] at h

/-- For every `k ≥ 1`, $\mathbf{KP}(\mathcal{M}_{\max,\times}^k) \in \mathrm{NP}$
under the binary encoding `encodeBinMaxTimesInst k`. -/
theorem kpMaxTimes_inNP (k : ℕ) [NeZero k] :
    InNP (encodeBinMaxTimesInst k) (kpMaxTimes k) := by
  have h := maxTimes_inNP_core k false
  rwa [show {I : TropInst (MaxTimesMat k) |
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        (if false then ∀ x ∈ exps, x ≤ 1 else True) ∧
        evalSubprod mulMaxTimes powMaxTimes I.weights exps = some I.target} =
      kpMaxTimes k from Set.ext fun I ↦ by simp [kpMaxTimes_def, semigroupKP_def]] at h

end Papers.arxiv_2503_09983
