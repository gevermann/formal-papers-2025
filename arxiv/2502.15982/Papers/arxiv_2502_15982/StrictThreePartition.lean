module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.ThreePartition.Defs

import Papers.arxiv_2502_15982.PolyHelpers
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.ThreePartition.PolyTime
import Mathlib.Tactic.FinCases

/-!
# Strict List-Based 3-Partition Reduction (`arXiv:2502.15982`, Section 4.1)

Provides the strict list-based 3-Partition carrier `StrictThreePartitionInstance`, bin-size
equivalence (`hasSumPartition_iff_hasListThreePartition`), and polynomial-time Karp reduction from
`Computability.threePartitionLanguage` to `strictThreePartitionLanguage` used in Proposition 4.1.
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

/-- List-based weight-sequence carrier for strict $3$-Partition (`ws.length = 3 * m`,
`ws.sum = m * β`, `β / 4 < a < β / 2`). -/
abbrev StrictThreePartitionInstance : Type := List ℕ

/-- Well-formedness of a strict $3$-Partition weight list `ws`: there exist `m ≥ 1` and `β` such
that `ws.length = 3 * m`, `ws.sum = m * β`, and every weight `a ∈ ws` satisfies `0 < a`,
`β < 4 * a`, and `2 * a < β`. -/
def IsStrictThreePartitionInstance (ws : StrictThreePartitionInstance) : Prop :=
  ∃ m β : ℕ, 1 ≤ m ∧ ws.length = 3 * m ∧ ws.sum = m * β ∧
    ∀ a ∈ ws, 0 < a ∧ β < 4 * a ∧ 2 * a < β

lemma isStrictThreePartitionInstance_def (ws : StrictThreePartitionInstance) :
    IsStrictThreePartitionInstance ws =
      (∃ m β : ℕ, 1 ≤ m ∧ ws.length = 3 * m ∧ ws.sum = m * β ∧
        ∀ a ∈ ws, 0 < a ∧ β < 4 * a ∧ 2 * a < β) := by rfl

@[simp, grind =]
lemma isStrictThreePartitionInstance_iff {ws : StrictThreePartitionInstance} :
    IsStrictThreePartitionInstance ws ↔
      ∃ m β : ℕ, 1 ≤ m ∧ ws.length = 3 * m ∧ ws.sum = m * β ∧
        ∀ a ∈ ws, 0 < a ∧ β < 4 * a ∧ 2 * a < β := Iff.rfl

lemma isStrictThreePartitionInstance_pos_bounds {ws : StrictThreePartitionInstance}
    (h : IsStrictThreePartitionInstance ws) :
    (∀ a ∈ ws, 1 ≤ a) ∧
      ∃ m β : ℕ, 1 ≤ m ∧ 3 ≤ β ∧ ws.length = 3 * m ∧ ws.sum = m * β := by
  rcases h with ⟨m, β, hm, hlen, hsum, hbounds⟩
  have hne : ws ≠ [] := fun h0 ↦ by simp [h0] at hlen; omega
  obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil ws hne
  obtain ⟨_, _, _⟩ := hbounds a₀ ha₀
  exact ⟨fun a ha ↦ (hbounds a ha).1, m, β, hm, by omega, hlen, hsum⟩

lemma isStrictThreePartitionInstance_iff_canonical (ws : StrictThreePartitionInstance) :
    IsStrictThreePartitionInstance ws ↔
      let m := ws.length / 3
      let β := ws.sum / m
      1 ≤ m ∧ ws.length = 3 * m ∧ ws.sum = m * β ∧
        ∀ a ∈ ws, 0 < a ∧ β < 4 * a ∧ 2 * a < β := by
  constructor
  · rintro ⟨m, β, hm, hlen, hsum, hbounds⟩
    have hmEq : ws.length / 3 = m := by omega
    have hβEq : ws.sum / m = β := by rw [hsum, Nat.mul_div_cancel_left _ hm]
    dsimp only
    rw [hmEq, hβEq]
    exact ⟨hm, hlen, hsum, hbounds⟩
  · intro ⟨hm, hlen, hsum, hbounds⟩
    exact ⟨ws.length / 3, ws.sum / (ws.length / 3), hm, hlen, hsum, hbounds⟩

instance instDecidableIsStrictThreePartitionInstance (ws : StrictThreePartitionInstance) :
    Decidable (IsStrictThreePartitionInstance ws) :=
  decidable_of_iff _ (isStrictThreePartitionInstance_iff_canonical ws).symm

/-- Existence of a strict $3$-partition of weight list `ws` into `m` bins of cardinality `3` and
sum `β`. -/
def HasListThreePartition (ws : StrictThreePartitionInstance) : Prop :=
  ∃ (m β : ℕ) (p : Fin ws.length → Fin m),
    1 ≤ m ∧ ws.length = 3 * m ∧ ws.sum = m * β ∧
    ∀ j : Fin m,
      (Finset.univ.filter (fun i : Fin ws.length ↦ p i = j)).card = 3 ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ p i = j), ws[i]) = β

lemma hasListThreePartition_def (ws : StrictThreePartitionInstance) :
    HasListThreePartition ws =
      (∃ (m β : ℕ) (p : Fin ws.length → Fin m),
        1 ≤ m ∧ ws.length = 3 * m ∧ ws.sum = m * β ∧
        ∀ j : Fin m,
          (Finset.univ.filter (fun i : Fin ws.length ↦ p i = j)).card = 3 ∧
          (∑ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ p i = j), ws[i]) = β) := by rfl

@[simp, grind =]
lemma hasListThreePartition_iff {ws : StrictThreePartitionInstance} :
    HasListThreePartition ws ↔
      ∃ (m β : ℕ) (p : Fin ws.length → Fin m),
        1 ≤ m ∧ ws.length = 3 * m ∧ ws.sum = m * β ∧
        ∀ j : Fin m,
          (Finset.univ.filter (fun i : Fin ws.length ↦ p i = j)).card = 3 ∧
          (∑ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ p i = j), ws[i]) = β := Iff.rfl

/-- Existence of a partition of `ws` into `m` bins each summing to `β`. -/
def HasSumPartition (ws : StrictThreePartitionInstance) : Prop :=
  ∃ (m β : ℕ) (p : Fin ws.length → Fin m),
    1 ≤ m ∧ ws.length = 3 * m ∧ ws.sum = m * β ∧
    ∀ j : Fin m,
      (∑ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ p i = j), ws[i]) = β

lemma hasSumPartition_def (ws : StrictThreePartitionInstance) :
    HasSumPartition ws =
      (∃ (m β : ℕ) (p : Fin ws.length → Fin m),
        1 ≤ m ∧ ws.length = 3 * m ∧ ws.sum = m * β ∧
        ∀ j : Fin m,
          (∑ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ p i = j), ws[i]) = β) := by rfl

@[simp, grind =]
lemma hasSumPartition_iff {ws : StrictThreePartitionInstance} :
    HasSumPartition ws ↔
      ∃ (m β : ℕ) (p : Fin ws.length → Fin m),
        1 ≤ m ∧ ws.length = 3 * m ∧ ws.sum = m * β ∧
        ∀ j : Fin m,
          (∑ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ p i = j), ws[i]) = β := Iff.rfl

/-- Under `IsStrictThreePartitionInstance ws`, every bin summing to `β` has cardinality `3`, so
`HasSumPartition ws ↔ HasListThreePartition ws`. -/
theorem hasSumPartition_iff_hasListThreePartition {ws : StrictThreePartitionInstance}
    (hstrict : IsStrictThreePartitionInstance ws) :
    HasSumPartition ws ↔ HasListThreePartition ws := by
  constructor
  · rintro ⟨m', β', p, hm', hlen', hsum', hbins⟩
    rcases isStrictThreePartitionInstance_iff.mp hstrict with
      ⟨m0, β0, hm0, hlen0, hsum0, hbounds⟩
    have hmEq : m' = m0 := by omega
    have hβEq : β' = β0 := Nat.mul_left_cancel hm0 (by
      calc m0 * β' = m' * β' := by rw [hmEq]
        _ = ws.sum := hsum'.symm
        _ = m0 * β0 := hsum0)
    have hne : ws ≠ [] := fun h0 ↦ by simp [h0] at hlen0; omega
    obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil ws hne
    have _ := hbounds a₀ ha₀
    refine ⟨m', β', p, hm', hlen', hsum', fun j ↦ ⟨?_, hbins j⟩⟩
    let S := Finset.univ.filter fun i : Fin ws.length ↦ p i = j
    have hSsum : ∑ i ∈ S, ws[i] = β0 := (hbins j).trans hβEq
    change S.card = 3
    by_contra hneCard
    rcases (by omega : S.card ≤ 2 ∨ 4 ≤ S.card) with hle2 | hge4
    · have hub : ∑ i ∈ S, 2 * ws[i] ≤ ∑ _ ∈ S, (β0 - 1) :=
        Finset.sum_le_sum fun i _ ↦ by
          have := hbounds ws[i] (List.getElem_mem i.2); omega
      rw [← Finset.mul_sum, hSsum, Finset.sum_const, smul_eq_mul] at hub
      have : 2 * β0 ≤ 2 * (β0 - 1) := hub.trans (Nat.mul_le_mul_right _ hle2)
      omega
    · have hlb : ∑ _ ∈ S, (β0 + 1) ≤ ∑ i ∈ S, 4 * ws[i] :=
        Finset.sum_le_sum fun i _ ↦ by
          have := hbounds ws[i] (List.getElem_mem i.2); omega
      rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hSsum] at hlb
      have : 4 * (β0 + 1) ≤ 4 * β0 := (Nat.mul_le_mul_right _ hge4).trans hlb
      omega
  · rintro ⟨m, β, p, hm, hlen, hsum, hbins⟩
    exact ⟨m, β, p, hm, hlen, hsum, fun j ↦ (hbins j).2⟩

/-- Decision language of strict list-based $3$-Partition instances. -/
def strictThreePartitionLanguage : Set StrictThreePartitionInstance :=
  {ws | IsStrictThreePartitionInstance ws ∧ HasListThreePartition ws}

lemma strictThreePartitionLanguage_def :
    strictThreePartitionLanguage =
      {ws : StrictThreePartitionInstance |
        IsStrictThreePartitionInstance ws ∧ HasListThreePartition ws} := by rfl

@[simp, grind =]
lemma mem_strictThreePartitionLanguage_iff {ws : StrictThreePartitionInstance} :
    ws ∈ strictThreePartitionLanguage ↔
      IsStrictThreePartitionInstance ws ∧ HasListThreePartition ws := Iff.rfl

lemma isStrictThreePartitionInstance_222 : IsStrictThreePartitionInstance [2, 2, 2] := by
  rw [isStrictThreePartitionInstance_iff]
  refine ⟨1, 6, by decide, rfl, rfl, fun a ha ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> decide

private lemma mem_strictThreePartitionLanguage_222 :
    ([2, 2, 2] : StrictThreePartitionInstance) ∈ strictThreePartitionLanguage := by
  rw [mem_strictThreePartitionLanguage_iff, hasListThreePartition_iff]
  refine ⟨isStrictThreePartitionInstance_222, 1, 6, fun _ ↦ 0, by decide, rfl, rfl, fun j ↦ ?_⟩
  fin_cases j; decide

/-- Karp reduction from `Computability.threePartitionLanguage` to `strictThreePartitionLanguage`,
mapping trivial well-formed `numTriples = 0` instances to `[2, 2, 2]`, nontrivial well-formed
instances to `I.items`, and malformed instances to `[]`. -/
def threePartitionToStrict (I : Computability.ThreePartitionInstance) :
    StrictThreePartitionInstance :=
  if I.IsWellFormed then if I.numTriples = 0 then [2, 2, 2] else I.items else []

/-- Exact correctness of `threePartitionToStrict`: `threePartitionToStrict I ∈
strictThreePartitionLanguage ↔ I ∈ threePartitionLanguage`. -/
theorem threePartitionToStrict_mem_iff (I : Computability.ThreePartitionInstance) :
    threePartitionToStrict I ∈ strictThreePartitionLanguage ↔ I ∈ threePartitionLanguage := by
  rw [mem_threePartitionLanguage_iff]
  by_cases hwf : I.IsWellFormed
  · by_cases hm0 : I.numTriples = 0
    · have hnil : I.items.length = 0 := by have := hwf.1; omega
      have hhas : I.HasThreePartition :=
        ⟨fun i ↦ Fin.elim0 (Fin.cast hnil i), fun j ↦ Fin.elim0 (Fin.cast hm0 j)⟩
      have hL : threePartitionToStrict I ∈ strictThreePartitionLanguage := by
        simp only [threePartitionToStrict, hwf, hm0, ↓reduceIte]
        exact mem_strictThreePartitionLanguage_222
      exact ⟨fun _ ↦ ⟨hwf, hhas⟩, fun _ ↦ hL⟩
    · have hm1 : 1 ≤ I.numTriples := Nat.pos_of_ne_zero hm0
      have hstrict : IsStrictThreePartitionInstance I.items :=
        ⟨I.numTriples, I.bound, hm1, hwf.1, hwf.2.2, hwf.2.1⟩
      simp only [threePartitionToStrict, hwf, hm0, ↓reduceIte,
        mem_strictThreePartitionLanguage_iff, hstrict, true_and]
      constructor
      · rintro ⟨m', β', p, _, hlen', hsum', hbins⟩
        have hmEq : m' = I.numTriples := by have := hwf.1; omega
        have hβEq : β' = I.bound := Nat.mul_left_cancel hm1 (by
          calc I.numTriples * β' = m' * β' := by rw [hmEq]
            _ = I.items.sum := hsum'.symm
            _ = I.numTriples * I.bound := hwf.2.2)
        refine ⟨fun i ↦ Fin.cast hmEq (p i), fun j ↦ ?_⟩
        have hfib : Finset.univ.filter (fun i : Fin I.items.length ↦ Fin.cast hmEq (p i) = j) =
            Finset.univ.filter (fun i : Fin I.items.length ↦ p i = Fin.cast hmEq.symm j) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_cast]
        rw [hfib]
        simpa [hβEq] using hbins (Fin.cast hmEq.symm j)
      · rintro ⟨g, hg⟩
        exact ⟨I.numTriples, I.bound, g, hm1, hwf.1, hwf.2.2, fun j ↦ by simpa using hg j⟩
  · have hno : ([] : StrictThreePartitionInstance) ∉ strictThreePartitionLanguage := by
      rintro ⟨⟨m, _, hm, hlen, _⟩, _⟩; simp at hlen; omega
    have h1 : threePartitionToStrict I = [] := ite_eq_right_iff.mpr fun h ↦ (hwf h).elim
    rw [h1]
    exact ⟨fun h ↦ (hno h).elim, fun h ↦ (hwf h.1).elim⟩

lemma computableInPolyTime_sum_unaryNatList :
    ComputableInPolyTime encodeUnaryNatList unaryUnit List.sum :=
  (psub (computableInPolyTime_length encodeUnaryNatList)
    computableInPolyTime_length_unaryNatList).of_eq fun ds ↦ by
      rw [length_encodeUnaryNatList]; omega

lemma computableInPolyTime_isStrictThreePartitionInstance :
    ComputableInPolyTime encodeUnaryNatList encodeBool
      (fun ws ↦ decide (IsStrictThreePartitionInstance ws)) := by
  let enc1 := encodeProdList encodeUnaryNatList unaryUnit
  let hlen : ComputableInPolyTime encodeUnaryNatList unaryUnit List.length :=
    computableInPolyTime_length_unaryNatList
  let hsum : ComputableInPolyTime encodeUnaryNatList unaryUnit List.sum :=
    computableInPolyTime_sum_unaryNatList
  let hm := pdiv hlen (pconst 3)
  let hβ := pdiv hsum hm
  let ha : ComputableInPolyTime enc1 unaryUnit (fun p : List ℕ × ℕ ↦ p.1.getD p.2 0) :=
    computableInPolyTime_getD_unaryNatList
  let hβ1 := (pfst (ea := encodeUnaryNatList) (eb := unaryUnit)).comp hβ
  let hitem := ((plt (pconst 0) ha).and (plt hβ1 (pmul (pconst 4) ha))).and
    (plt (pmul (pconst 2) ha) hβ1)
  let hcond := (ple (pconst 1) hm).and ((peq hlen (pmul (pconst 3) hm)).and
    ((peq hsum (pmul hm hβ)).and (hlen.forall_lt hitem)))
  refine hcond.of_eq fun ws ↦ Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq, isStrictThreePartitionInstance_iff_canonical]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Function.comp_apply]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun a ha' ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun i hi ↦ ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha'
    have hg : ws.getD i 0 = ws[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have h4i := h4 i hi
    exact ⟨hg ▸ h4i.1.1, hg ▸ h4i.1.2, hg ▸ h4i.2⟩
  · have hmem : ws.getD i 0 ∈ ws := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact ⟨⟨(h4 _ hmem).1, (h4 _ hmem).2.1⟩, (h4 _ hmem).2.2⟩

private lemma list_flatMap_range_getD {α β : Type*} (L : List α) (d : α) (f : α → List β) :
    (List.range L.length).flatMap (fun i ↦ f (L.getD i d)) = L.flatMap f := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simpa [Function.comp_def] using ih

theorem computableInPolyTime_threePartitionToStrict :
    ComputableInPolyTime encodeUnaryThreePartition encodeUnaryNatList threePartitionToStrict := by
  let enc1 := encodeProdList encodeUnaryNatList unaryUnit
  let hm : ComputableInPolyTime encodeUnaryNatList unaryUnit (fun L ↦ L.getD 0 0) :=
    ((computableInPolyTime_id _).prodMk (pconst 0)).comp computableInPolyTime_getD_unaryNatList
  let hb : ComputableInPolyTime encodeUnaryNatList unaryUnit (fun L ↦ L.getD 1 0) :=
    ((computableInPolyTime_id _).prodMk (pconst 1)).comp computableInPolyTime_getD_unaryNatList
  let hlen : ComputableInPolyTime encodeUnaryNatList unaryUnit (fun L ↦ L.length - 2) :=
    psub computableInPolyTime_length_unaryNatList (pconst 2)
  let hsum : ComputableInPolyTime encodeUnaryNatList unaryUnit
      (fun L ↦ L.sum - (L.getD 0 0 + L.getD 1 0)) :=
    psub computableInPolyTime_sum_unaryNatList (padd hm hb)
  let ha : ComputableInPolyTime enc1 unaryUnit (fun p : List ℕ × ℕ ↦ p.1.getD (p.2 + 2) 0) :=
    (pfst.prodMk (padd psnd (pconst 2))).comp computableInPolyTime_getD_unaryNatList
  let hb1 := (pfst (eb := unaryUnit)).comp hb
  let hitem := ((plt (pconst 0) ha).and (plt hb1 (pmul (pconst 4) ha))).and
    (plt (pmul (pconst 2) ha) hb1)
  let hwf := (peq hlen (pmul (pconst 3) hm)).and
    ((peq hsum (pmul hm hb)).and (hlen.forall_lt hitem))
  let hbits := hlen.build_flatMap_bool (ha.comp computableInPolyTime_encodeUnaryNat)
  let hout := ComputableInPolyTime.ite hwf
    (ComputableInPolyTime.ite (peq hm (pconst 0)) (pconst (encodeUnaryNatList [2, 2, 2])) hbits)
    (pconst [])
  have hcomp := polyTime_comp_encode (g := ThreePartitionInstance.toNatList)
    encodeUnaryThreePartition_def hout
  refine polyTime_map_eq hcomp fun I ↦ ?_
  have h0 : I.toNatList.getD 0 0 = I.numTriples := rfl
  have h1 : I.toNatList.getD 1 0 = I.bound := rfl
  have hl : I.toNatList.length - 2 = I.items.length := by
    simp [ThreePartitionInstance.toNatList_def]
  have hs : I.toNatList.sum - (I.numTriples + I.bound) = I.items.sum := by
    simp [ThreePartitionInstance.toNatList_def]; omega
  have hg : ∀ i, I.toNatList.getD (i + 2) 0 = I.items.getD i 0 := fun i ↦ by
    simp [ThreePartitionInstance.toNatList_def, List.getD_eq_getElem?_getD]
  have hwf_eq :
      (decide (I.items.length = 3 * I.numTriples) &&
        (decide (I.items.sum = I.numTriples * I.bound) &&
        (List.range I.items.length).all fun i ↦
          decide (0 < I.items.getD i 0) && decide (I.bound < 4 * I.items.getD i 0) &&
            decide (2 * I.items.getD i 0 < I.bound))) = decide I.IsWellFormed := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    rw [ThreePartitionInstance.isWellFormed_iff]
    refine ⟨fun ⟨hA, hC, hB⟩ ↦ ⟨hA, fun a ha ↦ ?_, hC⟩,
      fun ⟨hA, hB, hC⟩ ↦ ⟨hA, hC, fun i hi ↦ ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      have hg' : I.items.getD i 0 = I.items[i] := by simp [List.getD_eq_getElem?_getD, hi]
      have hBi := hB i hi
      exact ⟨hg' ▸ hBi.1.1, hg' ▸ hBi.1.2, hg' ▸ hBi.2⟩
    · have hmem : I.items.getD i 0 ∈ I.items := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      exact ⟨⟨(hB _ hmem).1, (hB _ hmem).2.1⟩, (hB _ hmem).2.2⟩
  simp only [Function.comp_apply, h0, h1, hl, hs, hg]
  rw [hwf_eq, threePartitionToStrict]
  by_cases hI : I.IsWellFormed
  · by_cases hm0 : I.numTriples = 0
    · simp only [hI, hm0, decide_true, ↓reduceIte]
    · simp only [hI, hm0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (list_flatMap_range_getD I.items 0 encodeUnaryNat).symm
  · simp only [hI, decide_false, Bool.false_eq_true, ↓reduceIte, encodeUnaryNatList_def,
      List.flatMap_nil]

/-- Polynomial-time many-one reduction from `Computability.threePartitionLanguage` to
`strictThreePartitionLanguage`. -/
theorem polyTimeManyOneReducible_threePartition_strictThreePartition :
    PolyTimeManyOneReducible encodeUnaryThreePartition encodeUnaryNatList
      threePartitionLanguage strictThreePartitionLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨threePartitionToStrict,
    computableInPolyTime_threePartitionToStrict,
    fun I ↦ (threePartitionToStrict_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`strictThreePartitionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_strictThreePartition :
    PolyTimeManyOneReducible encodeThreeSAT encodeUnaryNatList
      threeSATLanguage strictThreePartitionLanguage :=
  polyTimeManyOneReducible_threeSAT_threePartition.trans
    polyTimeManyOneReducible_threePartition_strictThreePartition

end Papers.arxiv_2502_15982
