module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.IPHardness
public import Papers.arxiv_2503_13398.ThreeSATNormalForm
public import Papers.arxiv_2503_13398.PolyTimeBinary
public import PaperLib.Computability.Complexity.CookLevin.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Computability and NP-Hardness of the IP Problem (Section 2)

Completes the proof of Theorem `thm:ip` (`main.tex`, lines 256–406)
of De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`, "Deciding if a DAG is
Interesting is Hard"):

1. **Polynomial-time construction of $G^*_f$ and $t$**: `computableInPolyTime_ipReduction`
   showing that `ipReduction` is computable in polynomial time from `Computability.encodeThreeSAT`
   to `encodeIPInstance`, and `computableInPolyTime_ipReduction_normalizeThreeSAT` composing it with
   `normalizeThreeSAT`.
2. **Many-one reduction from 3-SAT and NP-hardness of IP**:
   `polyTimeManyOneReducible_threeSAT_ip` and `ipLanguage_isNPHard`.

## Main declarations

- `Papers.arxiv_2503_13398.computableInPolyTime_ipReduction`
- `Papers.arxiv_2503_13398.computableInPolyTime_ipReduction_normalizeThreeSAT`
- `Papers.arxiv_2503_13398.polyTimeManyOneReducible_threeSAT_ip`
- `Papers.arxiv_2503_13398.ipLanguage_isNPHard`

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{thm:ip}`, lines 256–258 and polynomial-time runtime analysis at line 405):
    `computableInPolyTime_ipReduction_normalizeThreeSAT`, `polyTimeManyOneReducible_threeSAT_ip`,
    and `ipLanguage_isNPHard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

private lemma clauseLit_def {n : ℕ} (c : ThreeSATClause n) (p : Fin 3) :
    clauseLit c p = match p with | ⟨0, _⟩ => c.1 | ⟨1, _⟩ => c.2.1 | ⟨2, _⟩ => c.2.2 := rfl

private lemma allSlots_def (m : ℕ) :
    allSlots m = (List.finRange m).flatMap fun j ↦ (List.finRange 3).map fun p ↦ (j, p) := rfl

private lemma varSlots_def (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    varSlots Φ i = (allSlots Φ.clauses.length).filter fun s ↦ (slotLit Φ s).1 == i := rfl

private lemma ipVarOccCount_def (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    ipVarOccCount Φ i = (varSlots Φ i).length := rfl

private lemma ipAdj_def (Φ : ThreeSATInstance) (u v : IPVert Φ) :
    ipAdj Φ u v =
      match u, v with
      | .s i, .t1 i' _ => i = i'
      | .t1 i r, .t2 i' r' => i = i' ∧ r.1 = r'.1
      | .t2 i r, .v i' r' => i = i' ∧ r.1 = r'.1
      | .v i r, .y i' r' => i = i' ∧ r.1 = r'.1
      | .v i r, .ybar i' r' => i = i' ∧ r.1 = r'.1
      | .y i r, .u i' r' => i = i' ∧ r.1 = r'.1
      | .ybar i r, .u i' r' => i = i' ∧ r'.1 = (r.1 + 1) % ipVarOccCount Φ i
      | .u i _, .t i' => i = i'
      | .z0 j, .z1 j' => j = j'
      | .z1 j, .z2 j' => j = j'
      | .z2 j, .y i r => (ipOccSlot Φ i r).1 = j ∧ (slotLit Φ (ipOccSlot Φ i r)).2 = true
      | .z2 j, .ybar i r => (ipOccSlot Φ i r).1 = j ∧ (slotLit Φ (ipOccSlot Φ i r)).2 = false
      | _, _ => False := by
  cases u <;> cases v <;> rfl

private lemma ipWeight_def (Φ : ThreeSATInstance) (u v : IPVert Φ) :
    ipWeight Φ u v =
      match u, v with
      | .u _ _, .t _ => 29 * Φ.clauses.length
      | _, _ => 1 := by
  cases u <;> cases v <;> rfl

private lemma ipVertList_def (Φ : ThreeSATInstance) :
    ipVertList Φ =
      (List.finRange Φ.numVars).map .s ++
      (List.finRange Φ.numVars).map .t ++
      ((List.finRange Φ.numVars).flatMap fun i ↦ (List.finRange (ipVarOccCount Φ i)).map (.t1 i)) ++
      ((List.finRange Φ.numVars).flatMap fun i ↦ (List.finRange (ipVarOccCount Φ i)).map (.t2 i)) ++
      ((List.finRange Φ.numVars).flatMap fun i ↦ (List.finRange (ipVarOccCount Φ i)).map (.v i)) ++
      ((List.finRange Φ.numVars).flatMap fun i ↦ (List.finRange (ipVarOccCount Φ i)).map (.y i)) ++
      ((List.finRange Φ.numVars).flatMap fun i ↦
        (List.finRange (ipVarOccCount Φ i)).map (.ybar i)) ++
      ((List.finRange Φ.numVars).flatMap fun i ↦ (List.finRange (ipVarOccCount Φ i)).map (.u i)) ++
      (List.finRange Φ.clauses.length).map .z0 ++
      (List.finRange Φ.clauses.length).map .z1 ++
      (List.finRange Φ.clauses.length).map .z2 := rfl

private lemma ipReductionGraph_numVerts_eq (Φ : ThreeSATInstance) :
    (ipReductionGraph Φ).numVerts = Fintype.card (IPVert Φ) := rfl

private lemma ipReductionGraph_adj_eq (Φ : ThreeSATInstance)
    (a b : Fin (ipReductionGraph Φ).numVerts) :
    (ipReductionGraph Φ).digraph.Adj a b =
      ipAdj Φ ((ipVertEquivFin Φ).symm a) ((ipVertEquivFin Φ).symm b) := rfl

private lemma ipReductionGraph_weight_eq' (Φ : ThreeSATInstance)
    (a b : Fin (ipReductionGraph Φ).numVerts) :
    (ipReductionGraph Φ).weight a b =
      ipWeight Φ ((ipVertEquivFin Φ).symm a) ((ipVertEquivFin Φ).symm b) := rfl

private lemma ipReduction_def (Φ : ThreeSATInstance) :
    ipReduction Φ = ⟨ipReductionGraph Φ, ipReductionTarget Φ⟩ := rfl

private lemma occCount_def (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    occCount Φ i =
      (Φ.clauses.filter fun c ↦ decide (c.1.1 = i ∨ c.2.1.1 = i ∨ c.2.2.1 = i)).length := rfl

private lemma weightedDigraphAdjBits_def (G : WeightedFinDigraph) :
    weightedDigraphAdjBits G =
      by
        classical
        exact (List.finRange G.numVerts).flatMap fun u ↦
          (List.finRange G.numVerts).map fun v ↦ decide (G.digraph.Adj u v) := rfl

private lemma weightedDigraphWeightList_def (G : WeightedFinDigraph) :
    weightedDigraphWeightList G =
      by
        classical
        exact (List.finRange G.numVerts).flatMap fun u ↦
          (List.finRange G.numVerts).map fun v ↦
            if G.digraph.Adj u v then G.weight u v else 0 := rfl

private lemma encodeBinaryNatToken_def (bs : List Bool) :
    encodeBinaryNatToken bs = bs.flatMap (fun b ↦ [true, b]) ++ [false, false] := rfl

/-! ### Section 1: Clause Slot Lookup and Occurrence Indexing in Natural-Number Coordinates -/

/-- Variable index of clause `j`, literal slot `p ∈ {0, 1, 2}` of `Φ`. -/
def slotVarNat (Φ : ThreeSATInstance) (j p : ℕ) : ℕ :=
  if p = 0 then clauseLit1Var Φ j
  else if p = 1 then clauseLit2Var Φ j
  else clauseLit3Var Φ j

/-- Polarity of clause `j`, literal slot `p ∈ {0, 1, 2}` of `Φ`. -/
def slotPolNat (Φ : ThreeSATInstance) (j p : ℕ) : Bool :=
  if p = 0 then clauseLit1Pol Φ j
  else if p = 1 then clauseLit2Pol Φ j
  else clauseLit3Pol Φ j

/-- Number of literal occurrences of variable `i` in `Φ`, computed over flat slot indices
`0..3m-1`. -/
def ipVarOccCountNat (Φ : ThreeSATInstance) (i : ℕ) : ℕ :=
  ((List.range (3 * Φ.clauses.length)).filter
    fun s ↦ decide (slotVarNat Φ (s / 3) (s % 3) = i)).length

/-- Number of literal occurrences of variable `i` strictly preceding flat slot `s`. -/
def occRankBefore (Φ : ThreeSATInstance) (i s : ℕ) : ℕ :=
  ((List.range s).filter fun s' ↦ decide (slotVarNat Φ (s' / 3) (s' % 3) = i)).length

private lemma slotVarNat_eq_of_lt {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    {p : ℕ} (hp : p < 3) :
    slotVarNat Φ j p = (slotLit Φ (⟨j, hj⟩, ⟨p, hp⟩)).1.1 := by
  dsimp only [slotVarNat]; rw [slotLit_def]
  interval_cases p
  · simp [clauseLit_def, clauseLit1Var_of_lt hj]
  · simp [clauseLit_def, clauseLit2Var_of_lt hj]
  · simp [clauseLit_def, clauseLit3Var_of_lt hj]

private lemma slotPolNat_eq_of_lt {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    {p : ℕ} (hp : p < 3) :
    slotPolNat Φ j p = (slotLit Φ (⟨j, hj⟩, ⟨p, hp⟩)).2 := by
  dsimp only [slotPolNat]; rw [slotLit_def]
  interval_cases p
  · simp [clauseLit_def, clauseLit1Pol_of_lt hj]
  · simp [clauseLit_def, clauseLit2Pol_of_lt hj]
  · simp [clauseLit_def, clauseLit3Pol_of_lt hj]

private lemma allSlots_getElem (m s : ℕ) (hs : s < 3 * m) :
    (allSlots m)[s]'(by rw [allSlots_length]; exact hs) =
      (⟨s / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨s % 3, Nat.mod_lt s (by decide)⟩) := by
  have hlen : ∀ j : Fin m, ((List.finRange 3).map fun p ↦ (j, p)).length = 3 := fun _ ↦ by simp
  have haux : ∀ (L : List (Fin m)) (k : ℕ) (hk : k < L.length) (r : ℕ) (hr : r < 3),
      (L.flatMap fun j ↦ (List.finRange 3).map fun p ↦ (j, p))[k * 3 + r]'(by
        rw [List.length_flatMap, List.map_congr_left (fun u _ ↦ hlen u), List.map_const',
          List.sum_replicate, smul_eq_mul]; omega) =
      (L[k]'hk, ⟨r, hr⟩) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk r hr
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact hr)]
        simp
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; omega)]
        have hsub : (k + 1) * 3 + r - 3 = k * 3 + r := by omega
        simp only [hlen, hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk) r hr
  have hdiv : s / 3 < (List.finRange m).length := by
    rw [List.length_finRange]; exact Nat.div_lt_of_lt_mul (by omega)
  have hmod : s % 3 < 3 := Nat.mod_lt s (by decide)
  have hsplit : (s / 3) * 3 + s % 3 = s := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod s 3
  have h0 := haux (List.finRange m) (s / 3) hdiv (s % 3) hmod
  have h1 : (allSlots m)[s]'(by rw [allSlots_length]; exact hs) =
      ((List.finRange m)[s / 3]'hdiv, ⟨s % 3, hmod⟩) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem]
    conv_lhs => rw [← hsplit]
    rw [← h0, allSlots_def]
    exact List.getElem?_eq_getElem _
  rw [h1]
  ext <;> simp

private lemma filter_length_range_eq {α : Type*} (L : List α) (P : α → Bool) (Q : ℕ → Bool)
    (hPQ : ∀ k (hk : k < L.length), P (L[k]'hk) = Q k) :
    (L.filter P).length = ((List.range L.length).filter Q).length := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, List.filter_append, List.range_succ,
      List.filter_append]
    simp only [List.length_append, List.filter_cons, List.filter_nil]
    have hlast := hPQ xs.length (by simp)
    simp only [List.getElem_append_right (le_refl xs.length), Nat.sub_self,
      List.getElem_singleton] at hlast
    rw [ih fun k hk ↦ by
      have h := hPQ k (by simp; omega)
      rwa [List.getElem_append_left hk] at h, hlast]
    cases Q xs.length <;> simp

private lemma filter_getElem?_range_eq {α : Type*} (L : List α) (P : α → Bool) (Q : ℕ → Bool)
    (hPQ : ∀ k (hk : k < L.length), P (L[k]'hk) = Q k) (r : ℕ) :
    (L.filter P)[r]? = (((List.range L.length).filter Q)[r]?).bind fun s ↦ L[s]? := by
  induction L using List.reverseRecOn generalizing r with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, List.filter_append, List.range_succ,
      List.filter_append]
    have hlast := hPQ xs.length (by simp)
    simp only [List.getElem_append_right (le_refl xs.length), Nat.sub_self,
      List.getElem_singleton] at hlast
    have ih' := ih (fun k hk ↦ by
      have h := hPQ k (by simp; omega)
      rwa [List.getElem_append_left hk] at h) r
    have hlen_eq : (xs.filter P).length = ((List.range xs.length).filter Q).length :=
      filter_length_range_eq xs P Q fun k hk ↦ by
        have h := hPQ k (by simp; omega)
        rwa [List.getElem_append_left hk] at h
    by_cases hr : r < (xs.filter P).length
    · have hr' : r < ((List.range xs.length).filter Q).length := hlen_eq ▸ hr
      rw [List.getElem?_append_left hr, List.getElem?_append_left hr', ih']
      cases hq : ((List.range xs.length).filter Q)[r]? with
      | none => rfl
      | some s =>
        have hs_mem : s ∈ List.range xs.length :=
          (List.mem_filter.mp (List.mem_of_getElem? hq)).1
        have hs_lt : s < xs.length := List.mem_range.mp hs_mem
        simp [List.getElem?_eq_getElem hs_lt,
          List.getElem?_eq_getElem (by simp; omega : s < (xs ++ [x]).length),
          List.getElem_append_left hs_lt]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen_eq]
      simp only [List.filter_cons, List.filter_nil, hlast]
      cases Q xs.length with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        cases hsub : r - ((List.range xs.length).filter Q).length <;> simp

private lemma filter_range_getElem?_eq_iff {Q : ℕ → Bool} {B r s : ℕ}
    (hs : s < B) (hQs : Q s = true) :
    ((List.range B).filter Q)[r]? = some s ↔ ((List.range s).filter Q).length = r := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hlt : s < B
    · have hnot : some s ∉ ((List.filter Q [B]).map some) := by
        simp only [List.filter_cons, List.filter_nil]
        split_ifs <;> simp; omega
      by_cases hr : r < ((List.range B).filter Q).length
      · rw [List.getElem?_append_left hr, ih hlt]
      · rw [List.getElem?_append_right (by omega)]
        have hnone : ((List.range B).filter Q)[r]? = none := List.getElem?_eq_none (by omega)
        have hne_len : ((List.range s).filter Q).length ≠ r := fun heq ↦ by
          rw [← ih hlt, hnone] at heq; cases heq
        constructor
        · intro h
          exfalso
          apply hnot
          rw [List.mem_map]
          have hmem := List.mem_of_getElem? h
          exact ⟨s, hmem, rfl⟩
        · intro hr_eq
          exact absurd hr_eq hne_len
    · have hseq : s = B := by omega
      subst hseq
      simp only [List.filter_cons_of_pos hQs, List.filter_nil]
      by_cases hr : r < ((List.range s).filter Q).length
      · rw [List.getElem?_append_left hr]
        constructor
        · intro h
          have hmem := List.mem_of_getElem? h
          have hlt' := List.mem_range.mp (List.mem_filter.mp hmem).1
          omega
        · intro hr_eq; omega
      · rw [List.getElem?_append_right (by omega)]
        cases hsub : r - ((List.range s).filter Q).length with
        | zero =>
          simp only [List.getElem?_cons_zero, true_iff]
          omega
        | succ d =>
          simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq, false_iff]
          omega

private lemma ipVarOccCountNat_eq (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    ipVarOccCountNat Φ i.1 = ipVarOccCount Φ i := by
  symm
  dsimp only [ipVarOccCountNat]; rw [ipVarOccCount_def, varSlots_def]
  rw [filter_length_range_eq _ _ (fun s ↦ decide (slotVarNat Φ (s / 3) (s % 3) = i.1))
    (fun k hk ↦ by
      rw [allSlots_length] at hk
      rw [allSlots_getElem Φ.clauses.length k hk,
        slotVarNat_eq_of_lt (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt k (by decide))]
      exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (Fin.ext_iff.trans decide_eq_true_iff.symm))),
    allSlots_length]

private lemma ipOccSlot_eq_iff (Φ : ThreeSATInstance) (i : Fin Φ.numVars)
    (r : Fin (ipVarOccCount Φ i)) (j : Fin Φ.clauses.length) (pol : Bool) :
    ((ipOccSlot Φ i r).1 = j ∧ (slotLit Φ (ipOccSlot Φ i r)).2 = pol) ↔
      ∃ s < 3 * Φ.clauses.length, s / 3 = j.1 ∧
        slotVarNat Φ (s / 3) (s % 3) = i.1 ∧
        slotPolNat Φ (s / 3) (s % 3) = pol ∧
        occRankBefore Φ i.1 s = r.1 := by
  let Q : ℕ → Bool := fun s ↦ decide (slotVarNat Φ (s / 3) (s % 3) = i.1)
  have hQ : ∀ k (hk : k < (allSlots Φ.clauses.length).length),
      ((slotLit Φ ((allSlots Φ.clauses.length)[k]'hk)).1 == i) = Q k := by
    intro k hk
    dsimp only [Q]
    rw [allSlots_length] at hk
    rw [allSlots_getElem Φ.clauses.length k hk,
      slotVarNat_eq_of_lt (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt k (by decide))]
    exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (Fin.ext_iff.trans decide_eq_true_iff.symm))
  have hget : some (ipOccSlot Φ i r) =
      (((List.range (3 * Φ.clauses.length)).filter Q)[r.1]?).bind
        fun s ↦ (allSlots Φ.clauses.length)[s]? := by
    have h1 : some (ipOccSlot Φ i r) = (varSlots Φ i)[r.1]? := by
      rw [List.getElem?_eq_getElem r.2]; rfl
    rw [h1, varSlots_def, filter_getElem?_range_eq _ _ Q hQ r.1, allSlots_length]
  constructor
  · rintro ⟨hj_eq, hpol_eq⟩
    cases hq : ((List.range (3 * Φ.clauses.length)).filter Q)[r.1]? with
    | none => rw [hq] at hget; simp at hget
    | some s =>
      rw [hq, Option.bind_some] at hget
      have hs_mem := List.mem_of_getElem? hq
      have hs_lt : s < 3 * Φ.clauses.length := List.mem_range.mp (List.mem_filter.mp hs_mem).1
      have hQs : Q s = true := (List.mem_filter.mp hs_mem).2
      rw [List.getElem?_eq_getElem (by rw [allSlots_length]; exact hs_lt),
        Option.some.injEq] at hget
      have hslot_eq : ipOccSlot Φ i r =
          (⟨s / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨s % 3, Nat.mod_lt s (by decide)⟩) := by
        rw [hget, allSlots_getElem Φ.clauses.length s hs_lt]
      refine ⟨s, hs_lt, ?_, ?_, ?_, ?_⟩
      · have := congrArg (fun p : Fin Φ.clauses.length × Fin 3 ↦ p.1.1) hslot_eq
        simpa [hj_eq] using this.symm
      · exact of_decide_eq_true hQs
      · rw [slotPolNat_eq_of_lt (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt s (by decide)),
          ← hslot_eq, hpol_eq]
      · exact (filter_range_getElem?_eq_iff hs_lt hQs).mp hq
  · rintro ⟨s, hs_lt, hs_div, hs_var, hs_pol, hs_rank⟩
    have hQs : Q s = true := decide_eq_true hs_var
    have hq : ((List.range (3 * Φ.clauses.length)).filter Q)[r.1]? = some s :=
      (filter_range_getElem?_eq_iff hs_lt hQs).mpr hs_rank
    rw [hq, Option.bind_some, List.getElem?_eq_getElem (by rw [allSlots_length]; exact hs_lt),
      Option.some.injEq] at hget
    have hslot_eq : ipOccSlot Φ i r =
        (⟨s / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨s % 3, Nat.mod_lt s (by decide)⟩) := by
      rw [hget, allSlots_getElem Φ.clauses.length s hs_lt]
    refine ⟨?_, ?_⟩
    · ext; rw [hslot_eq]; exact hs_div
    · rw [hslot_eq,
        ← slotPolNat_eq_of_lt (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt s (by decide)),
        hs_pol]

/-! ### Section 2: Vertex Coordinates and Adjacency/Weight Predicates -/

/-- Coordinate encoding of `IPVert Φ` as `(tag, idx1, idx2) : ℕ × ℕ × ℕ`. -/
def ipVertCode {Φ : ThreeSATInstance} : IPVert Φ → ℕ × ℕ × ℕ
  | .s i => (0, i.1, 0)
  | .t i => (1, i.1, 0)
  | .t1 i r => (2, i.1, r.1)
  | .t2 i r => (3, i.1, r.1)
  | .v i r => (4, i.1, r.1)
  | .y i r => (5, i.1, r.1)
  | .ybar i r => (6, i.1, r.1)
  | .u i r => (7, i.1, r.1)
  | .z0 j => (8, j.1, 0)
  | .z1 j => (9, j.1, 0)
  | .z2 j => (10, j.1, 0)

/-- Flat coordinate list `(ipVertList Φ).map ipVertCode`. -/
def ipVertCodeList (Φ : ThreeSATInstance) : List (ℕ × ℕ × ℕ) :=
  (ipVertList Φ).map ipVertCode

/-- Boolean adjacency predicate on `(tag, idx1, idx2)` vertex coordinates of $G^*_f$. -/
def ipAdjCode (Φ : ThreeSATInstance) (u v : ℕ × ℕ × ℕ) : Bool :=
  let (t1, a1, b1) := u
  let (t2, a2, b2) := v
  (decide (t1 = 0 ∧ t2 = 2) && decide (a1 = a2)) ||
  (decide (t1 = 2 ∧ t2 = 3) && decide (a1 = a2 ∧ b1 = b2)) ||
  (decide (t1 = 3 ∧ t2 = 4) && decide (a1 = a2 ∧ b1 = b2)) ||
  (decide (t1 = 4 ∧ t2 = 5) && decide (a1 = a2 ∧ b1 = b2)) ||
  (decide (t1 = 4 ∧ t2 = 6) && decide (a1 = a2 ∧ b1 = b2)) ||
  (decide (t1 = 5 ∧ t2 = 7) && decide (a1 = a2 ∧ b1 = b2)) ||
  (decide (t1 = 6 ∧ t2 = 7) && decide (a1 = a2 ∧ b2 = (b1 + 1) % ipVarOccCountNat Φ a1)) ||
  (decide (t1 = 7 ∧ t2 = 1) && decide (a1 = a2)) ||
  (decide (t1 = 8 ∧ t2 = 9) && decide (a1 = a2)) ||
  (decide (t1 = 9 ∧ t2 = 10) && decide (a1 = a2)) ||
  (decide (t1 = 10 ∧ (t2 = 5 ∨ t2 = 6)) &&
    ((List.range (3 * Φ.clauses.length)).any fun s ↦
      decide (s / 3 = a1) && decide (slotVarNat Φ (s / 3) (s % 3) = a2) &&
        decide (slotPolNat Φ (s / 3) (s % 3) = decide (t2 = 5)) &&
        decide (occRankBefore Φ a2 s = b2)))

private lemma ipAdjCode_eq_decide (Φ : ThreeSATInstance) (u v : IPVert Φ) :
    ipAdjCode Φ (ipVertCode u) (ipVertCode v) =
      by classical exact decide (ipAdj Φ u v) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, ipAdj_def]
  cases u <;> cases v <;> dsimp [ipVertCode, ipAdjCode]
  case z2.y j i r =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range]
    have h := (ipOccSlot_eq_iff Φ i r j true).symm
    constructor
    · rintro (_ | ⟨_, ⟨s, hs_lt, ⟨⟨h1, h2⟩, h3⟩, h4⟩⟩)
      · omega
      · exact h.mp ⟨s, hs_lt, h1, h2, h3, h4⟩
    · intro hrhs
      obtain ⟨s, hs_lt, h1, h2, h3, h4⟩ := h.mpr hrhs
      exact Or.inr ⟨⟨trivial, Or.inl trivial⟩, s, hs_lt, ⟨⟨h1, h2⟩, h3⟩, h4⟩
  case z2.ybar j i r =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range]
    have h := (ipOccSlot_eq_iff Φ i r j false).symm
    constructor
    · rintro (_ | ⟨_, ⟨s, hs_lt, ⟨⟨h1, h2⟩, h3⟩, h4⟩⟩)
      · omega
      · exact h.mp ⟨s, hs_lt, h1, h2, h3, h4⟩
    · intro hrhs
      obtain ⟨s, hs_lt, h1, h2, h3, h4⟩ := h.mpr hrhs
      exact Or.inr ⟨⟨trivial, Or.inr trivial⟩, s, hs_lt, ⟨⟨h1, h2⟩, h3⟩, h4⟩
  all_goals
    repeat' rw [ipVarOccCountNat_eq]
    repeat' rw [Fin.ext_iff]
    simp

private lemma ipVertList_length_eq (Φ : ThreeSATInstance) :
    (ipVertList Φ).length = 2 * Φ.numVars + 21 * Φ.clauses.length := by
  have hvar : ∀ (ctor : (i : Fin Φ.numVars) → Fin (ipVarOccCount Φ i) → IPVert Φ),
      ((List.finRange Φ.numVars).flatMap fun i ↦
        (List.finRange (ipVarOccCount Φ i)).map (ctor i)).length =
      3 * Φ.clauses.length := by
    intro ctor
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_finRange]
    rw [← Fin.sum_univ_def]
    exact sum_ipVarOccCount Φ
  rw [ipVertList_def]
  simp only [List.length_append, List.length_map, List.length_finRange, hvar]
  omega

private lemma ipVertCodeList_eq (Φ : ThreeSATInstance) :
    ipVertCodeList Φ =
      (List.range Φ.numVars).map (fun i ↦ (0, i, 0)) ++
      (List.range Φ.numVars).map (fun i ↦ (1, i, 0)) ++
      ((List.range Φ.numVars).flatMap fun i ↦
        (List.range (ipVarOccCountNat Φ i)).map fun r ↦ (2, i, r)) ++
      ((List.range Φ.numVars).flatMap fun i ↦
        (List.range (ipVarOccCountNat Φ i)).map fun r ↦ (3, i, r)) ++
      ((List.range Φ.numVars).flatMap fun i ↦
        (List.range (ipVarOccCountNat Φ i)).map fun r ↦ (4, i, r)) ++
      ((List.range Φ.numVars).flatMap fun i ↦
        (List.range (ipVarOccCountNat Φ i)).map fun r ↦ (5, i, r)) ++
      ((List.range Φ.numVars).flatMap fun i ↦
        (List.range (ipVarOccCountNat Φ i)).map fun r ↦ (6, i, r)) ++
      ((List.range Φ.numVars).flatMap fun i ↦
        (List.range (ipVarOccCountNat Φ i)).map fun r ↦ (7, i, r)) ++
      (List.range Φ.clauses.length).map (fun j ↦ (8, j, 0)) ++
      (List.range Φ.clauses.length).map (fun j ↦ (9, j, 0)) ++
      (List.range Φ.clauses.length).map (fun j ↦ (10, j, 0)) := by
  have hfin : ∀ m : ℕ, (List.finRange m).map Fin.val = List.range m := fun m ↦
    List.ext_getElem (by simp) fun k hk _ ↦ by simp
  have hocc : ∀ (tag : ℕ) (ctor : (i : Fin Φ.numVars) → Fin (ipVarOccCount Φ i) → IPVert Φ),
      (∀ i r, ipVertCode (ctor i r) = (tag, i.1, r.1)) →
      (((List.finRange Φ.numVars).flatMap fun i ↦
        (List.finRange (ipVarOccCount Φ i)).map (ctor i)).map ipVertCode) =
      ((List.range Φ.numVars).flatMap fun i ↦
        (List.range (ipVarOccCountNat Φ i)).map fun r ↦ (tag, i, r)) := by
    intro tag ctor hctor
    rw [List.map_flatMap, ← hfin Φ.numVars, List.flatMap_map]
    refine List.flatMap_congr fun i _ ↦ ?_
    calc ((List.finRange (ipVarOccCount Φ i)).map (ctor i)).map ipVertCode
      _ = (List.finRange (ipVarOccCount Φ i)).map (fun r ↦ (tag, i.1, r.1)) := by
          rw [List.map_map]
          exact List.map_congr_left fun r _ ↦ hctor i r
      _ = ((List.finRange (ipVarOccCount Φ i)).map Fin.val).map (fun r ↦ (tag, i.1, r)) := by
          rw [List.map_map]; rfl
      _ = (List.range (ipVarOccCountNat Φ i.1)).map (fun r ↦ (tag, i.1, r)) := by
          rw [hfin, ipVarOccCountNat_eq]
  dsimp only [ipVertCodeList]; rw [ipVertList_def]
  simp only [List.map_append]
  rw [hocc 2 _ (fun _ _ ↦ rfl), hocc 3 _ (fun _ _ ↦ rfl), hocc 4 _ (fun _ _ ↦ rfl),
    hocc 5 _ (fun _ _ ↦ rfl), hocc 6 _ (fun _ _ ↦ rfl), hocc 7 _ (fun _ _ ↦ rfl)]
  simp only [← hfin, List.map_map]
  rfl

private lemma weightedDigraphAdjBits_ipReductionGraph (Φ : ThreeSATInstance) :
    weightedDigraphAdjBits (ipReductionGraph Φ) =
      (ipVertCodeList Φ).flatMap fun u ↦
        (ipVertCodeList Φ).flatMap fun v ↦ [ipAdjCode Φ u v] := by
  classical
  let e : Fin (ipReductionGraph Φ).numVerts → IPVert Φ :=
    fun x ↦ (ipVertEquivFin Φ).symm (Fin.cast (ipReductionGraph_numVerts_eq Φ) x)
  have hlist : (List.finRange (ipReductionGraph Φ).numVerts).map e = ipVertList Φ := by
    refine List.ext_getElem
      (by rw [List.length_map, List.length_finRange, ipReductionGraph_numVerts_eq,
        ipVertList_length]) fun k hk _ ↦ ?_
    rw [List.getElem_map, List.getElem_finRange]
    rw [List.length_map, List.length_finRange, ipReductionGraph_numVerts_eq] at hk
    exact ipVertEquivFin_symm_apply Φ ⟨k, hk⟩
  rw [weightedDigraphAdjBits_def]
  dsimp only [ipVertCodeList]
  rw [← hlist]
  simp only [List.flatMap_map, List.map_map]
  have hsingle : ∀ (L : List (Fin (ipReductionGraph Φ).numVerts))
      (g : Fin (ipReductionGraph Φ).numVerts → Bool),
      L.map g = L.flatMap fun v ↦ [g v] := fun L g ↦ by
    induction L with
    | nil => rfl
    | cons x xs ih => simp [ih]
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [hsingle]
  refine List.flatMap_congr fun v _ ↦ ?_
  have hadj : (ipReductionGraph Φ).digraph.Adj u v = ipAdj Φ (e u) (e v) := rfl
  simp [hadj, Function.comp_apply, ipAdjCode_eq_decide]

private lemma ipWeight_token_eq (Φ : ThreeSATInstance) (a b : IPVert Φ) :
    encodeBinaryNatToken (encodeBinaryNat (ipWeight Φ a b)) =
      if (decide ((ipVertCode a).1 = 7) && decide ((ipVertCode b).1 = 1)) = true then
        encodeBinaryNatToken (encodeBinaryNat (29 * Φ.clauses.length))
      else
        [true, true, false, false] := by
  have hone : encodeBinaryNatToken (encodeBinaryNat 1) = [true, true, false, false] := by
    simp [encodeBinaryNatToken_def, encodeBinaryNat_def, Nat.one_bits]
  rw [ipWeight_def]
  cases a <;> cases b <;> dsimp [ipVertCode] <;> exact hone

private lemma weightedDigraphWeightTokens_ipReductionGraph (Φ : ThreeSATInstance) :
    encodeBinaryNatList (weightedDigraphWeightList (ipReductionGraph Φ)) =
      (ipVertCodeList Φ).flatMap fun u ↦
        (ipVertCodeList Φ).flatMap fun v ↦
          if ipAdjCode Φ u v then
            if decide (u.1 = 7) && decide (v.1 = 1) then
              encodeBinaryNatToken (encodeBinaryNat (29 * Φ.clauses.length))
            else
              [true, true, false, false]
          else
            [false, false] := by
  classical
  let e : Fin (ipReductionGraph Φ).numVerts → IPVert Φ :=
    fun x ↦ (ipVertEquivFin Φ).symm (Fin.cast (ipReductionGraph_numVerts_eq Φ) x)
  have hlist : (List.finRange (ipReductionGraph Φ).numVerts).map e = ipVertList Φ := by
    refine List.ext_getElem
      (by rw [List.length_map, List.length_finRange, ipReductionGraph_numVerts_eq,
        ipVertList_length]) fun k hk _ ↦ ?_
    rw [List.getElem_map, List.getElem_finRange]
    rw [List.length_map, List.length_finRange, ipReductionGraph_numVerts_eq] at hk
    exact ipVertEquivFin_symm_apply Φ ⟨k, hk⟩
  have hflat : ∀ (ds : List ℕ),
      encodeBinaryNatList ds =
        ds.flatMap fun d ↦ encodeBinaryNatToken (encodeBinaryNat d) :=
    fun ds ↦ encodeBinaryNatList_def ds
  rw [hflat, weightedDigraphWeightList_def, List.flatMap_assoc]
  dsimp only [ipVertCodeList]
  rw [← hlist]
  simp only [List.flatMap_map, List.map_map, Function.comp_apply]
  refine List.flatMap_congr fun u _ ↦ List.flatMap_congr fun v _ ↦ ?_
  have hadj : (ipReductionGraph Φ).digraph.Adj u v = ipAdj Φ (e u) (e v) := rfl
  have hwt : (ipReductionGraph Φ).weight u v = ipWeight Φ (e u) (e v) := rfl
  rw [hadj, hwt, ipAdjCode_eq_decide]
  by_cases h : ipAdj Φ (e u) (e v)
  · simp only [h, decide_true, ↓reduceIte]
    exact ipWeight_token_eq Φ (e u) (e v)
  · simp [h, encodeBinaryNatToken_def, encodeBinaryNat_def]

/-! ### Section 3: Polynomial-Time Computability of `ipReduction` -/

private abbrev encodeTripleNat : ℕ × ℕ × ℕ → List (Unit ⊕ (Unit ⊕ Unit)) :=
  encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)

private lemma poly_slotVarNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fp : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (fp_poly : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ slotVarNat (fΦ x) (fj x) (fp x)) := by
  have h0 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Var
  have h1 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Var
  have h2 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Var
  exact (ComputableInPolyTime.ite (peq fp_poly (pconst 0)) h0
    (ComputableInPolyTime.ite (peq fp_poly (pconst 1)) h1 h2)).of_eq fun x ↦ by
      dsimp only [slotVarNat, Function.comp_apply]
      simp only [decide_eq_true_eq]

private lemma poly_slotPolNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fp : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (fp_poly : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea encodeBool (fun x ↦ slotPolNat (fΦ x) (fj x) (fp x)) := by
  have h0 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Pol
  have h1 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Pol
  have h2 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Pol
  exact (ComputableInPolyTime.ite (peq fp_poly (pconst 0)) h0
    (ComputableInPolyTime.ite (peq fp_poly (pconst 1)) h1 h2)).of_eq fun x ↦ by
      dsimp only [slotPolNat, Function.comp_apply]
      simp only [decide_eq_true_eq]

private lemma poly_ipVarOccCountNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fi : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ ipVarOccCountNat (fΦ x) (fi x)) := by
  have hbound : ComputableInPolyTime ea unaryUnit (fun x ↦ 3 * (fΦ x).clauses.length) :=
    pmul (pconst 3) (hΦ.comp computableInPolyTime_numClauses_threeSAT)
  have hpred : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p ↦ decide (slotVarNat (fΦ p.1) (p.2 / 3) (p.2 % 3) = fi p.1)) :=
    peq (poly_slotVarNat (pfst.comp hΦ) (pdiv psnd (pconst 3)) (pmod psnd (pconst 3)))
      (pfst.comp hi)
  exact (hbound.count_lt hpred).of_eq fun _ ↦ rfl

private lemma poly_occRankBefore {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fi fs : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hi : ComputableInPolyTime ea unaryUnit fi)
    (hs : ComputableInPolyTime ea unaryUnit fs) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ occRankBefore (fΦ x) (fi x) (fs x)) := by
  have hpred : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p ↦ decide (slotVarNat (fΦ p.1) (p.2 / 3) (p.2 % 3) = fi p.1)) :=
    peq (poly_slotVarNat (pfst.comp hΦ) (pdiv psnd (pconst 3)) (pmod psnd (pconst 3)))
      (pfst.comp hi)
  exact (hs.count_lt hpred).of_eq fun _ ↦ rfl

private lemma poly_ipAdjCode :
    ComputableInPolyTime
      (encodeProdList encodeThreeSAT (encodeProdList encodeTripleNat encodeTripleNat))
      encodeBool
      (fun p ↦ ipAdjCode p.1 p.2.1 p.2.2) := by
  let encPair := encodeProdList encodeTripleNat encodeTripleNat
  let enc := encodeProdList encodeThreeSAT encPair
  have hΦ : ComputableInPolyTime enc encodeThreeSAT Prod.fst := pfst
  have huv : ComputableInPolyTime enc encPair Prod.snd := psnd
  have hu : ComputableInPolyTime enc encodeTripleNat (fun p ↦ p.2.1) := huv.comp pfst
  have hv : ComputableInPolyTime enc encodeTripleNat (fun p ↦ p.2.2) := huv.comp psnd
  have ht1 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.1.1) := hu.comp pfst
  have ha1 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.1.2.1) := (hu.comp psnd).comp pfst
  have hb1 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.1.2.2) := (hu.comp psnd).comp psnd
  have ht2 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.2.1) := hv.comp pfst
  have ha2 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.2.2.1) := (hv.comp psnd).comp pfst
  have hb2 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.2.2.2) := (hv.comp psnd).comp psnd
  have ha_eq := peq ha1 ha2
  have hb_eq := peq hb1 hb2
  have hab_eq := ha_eq.and hb_eq
  have hocc := poly_ipVarOccCountNat hΦ ha1
  have hybar := ha_eq.and (peq hb2 (pmod (padd hb1 (pconst 1)) hocc))
  have hm3 : ComputableInPolyTime enc unaryUnit (fun p ↦ 3 * p.1.clauses.length) :=
    pmul (pconst 3) (hΦ.comp computableInPolyTime_numClauses_threeSAT)
  have hex_pred : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q ↦ decide (q.2 / 3 = q.1.2.1.2.1) &&
        decide (slotVarNat q.1.1 (q.2 / 3) (q.2 % 3) = q.1.2.2.2.1) &&
        decide (slotPolNat q.1.1 (q.2 / 3) (q.2 % 3) = decide (q.1.2.2.1 = 5)) &&
        decide (occRankBefore q.1.1 q.1.2.2.2.1 q.2 = q.1.2.2.2.2)) := by
    let encS := encodeProdList enc unaryUnit
    have hq : ComputableInPolyTime encS enc Prod.fst := pfst
    have hs : ComputableInPolyTime encS unaryUnit Prod.snd := psnd
    have hqΦ : ComputableInPolyTime encS encodeThreeSAT (fun q ↦ q.1.1) := hq.comp pfst
    have hquv : ComputableInPolyTime encS encPair (fun q ↦ q.1.2) := hq.comp psnd
    have hqu : ComputableInPolyTime encS encodeTripleNat (fun q ↦ q.1.2.1) := hquv.comp pfst
    have hqv : ComputableInPolyTime encS encodeTripleNat (fun q ↦ q.1.2.2) := hquv.comp psnd
    have hqa1 : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2.1.2.1) :=
      (hqu.comp psnd).comp pfst
    have hqt2 : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2.2.1) := hqv.comp pfst
    have hqa2 : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2.2.2.1) :=
      (hqv.comp psnd).comp pfst
    have hqb2 : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2.2.2.2) :=
      (hqv.comp psnd).comp psnd
    have c1 := peq (pdiv hs (pconst 3)) hqa1
    have c2 := peq (poly_slotVarNat hqΦ (pdiv hs (pconst 3)) (pmod hs (pconst 3))) hqa2
    have c3 := (poly_slotPolNat hqΦ (pdiv hs (pconst 3)) (pmod hs (pconst 3))).beq_bool
      (peq hqt2 (pconst 5))
    have c4 := peq (poly_occRankBefore hqΦ hqa2 hs) hqb2
    exact ((c1.and c2).and c3).and c4
  have hclause := ((peq ht1 (pconst 10)).and ((peq ht2 (pconst 5)).or (peq ht2 (pconst 6)))).and
    (hm3.exists_lt hex_pred)
  have h0 := ((peq ht1 (pconst 0)).and (peq ht2 (pconst 2))).and ha_eq
  have h1 := ((peq ht1 (pconst 2)).and (peq ht2 (pconst 3))).and hab_eq
  have h2 := ((peq ht1 (pconst 3)).and (peq ht2 (pconst 4))).and hab_eq
  have h3 := ((peq ht1 (pconst 4)).and (peq ht2 (pconst 5))).and hab_eq
  have h4 := ((peq ht1 (pconst 4)).and (peq ht2 (pconst 6))).and hab_eq
  have h5 := ((peq ht1 (pconst 5)).and (peq ht2 (pconst 7))).and hab_eq
  have h6 := ((peq ht1 (pconst 6)).and (peq ht2 (pconst 7))).and hybar
  have h7 := ((peq ht1 (pconst 7)).and (peq ht2 (pconst 1))).and ha_eq
  have h8 := ((peq ht1 (pconst 8)).and (peq ht2 (pconst 9))).and ha_eq
  have h9 := ((peq ht1 (pconst 9)).and (peq ht2 (pconst 10))).and ha_eq
  exact ((((((((((h0.or h1).or h2).or h3).or h4).or h5).or h6).or h7).or h8).or h9).or
    hclause).of_eq fun p ↦ by
      dsimp only [ipAdjCode, Function.comp_apply]
      simp only [Bool.decide_and, Bool.decide_or, Bool.or_assoc, Bool.and_assoc]

private lemma poly_flatMap_ipVert {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {f : α → ℕ × ℕ × ℕ → List Bool}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hf : ComputableInPolyTime (encodeProdList ea encodeTripleNat)
      (id : List Bool → List Bool) (fun p ↦ f p.1 p.2)) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (ipVertCodeList (fΦ x)).flatMap (f x)) := by
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (fΦ x).numVars) :=
    hΦ.comp computableInPolyTime_numVars_threeSAT
  have hm : ComputableInPolyTime ea unaryUnit (fun x ↦ (fΦ x).clauses.length) :=
    hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hvarBlock (tag : ℕ) :
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ ((List.range (fΦ x).numVars).map fun i ↦ (tag, i, 0)).flatMap (f x)) := by
    have hitem : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
        (fun q ↦ f q.1 (tag, q.2, 0)) :=
      (pfst.prodMk ((pconst tag).prodMk (psnd.prodMk (pconst 0)))).comp hf
    refine (hn.build_flatMap_bool hitem).of_eq fun x ↦ ?_
    rw [List.flatMap_map]
  have hclauseBlock (tag : ℕ) :
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ ((List.range (fΦ x).clauses.length).map fun j ↦ (tag, j, 0)).flatMap (f x)) := by
    have hitem : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
        (fun q ↦ f q.1 (tag, q.2, 0)) :=
      (pfst.prodMk ((pconst tag).prodMk (psnd.prodMk (pconst 0)))).comp hf
    refine (hm.build_flatMap_bool hitem).of_eq fun x ↦ ?_
    rw [List.flatMap_map]
  have hoccBlock (tag : ℕ) :
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (((List.range (fΦ x).numVars).flatMap fun i ↦
          (List.range (ipVarOccCountNat (fΦ x) i)).map fun r ↦ (tag, i, r)).flatMap (f x))) := by
    let encI := encodeProdList ea unaryUnit
    have hboundR : ComputableInPolyTime encI unaryUnit
        (fun q : α × ℕ ↦ ipVarOccCountNat (fΦ q.1) q.2) :=
      poly_ipVarOccCountNat (pfst.comp hΦ) psnd
    have hitemR : ComputableInPolyTime (encodeProdList encI unaryUnit) (id : List Bool → List Bool)
        (fun w : (α × ℕ) × ℕ ↦ f w.1.1 (tag, w.1.2, w.2)) :=
      ((pfst.comp pfst).prodMk ((pconst tag).prodMk ((pfst.comp psnd).prodMk psnd))).comp hf
    have hinner := hboundR.build_flatMap_bool hitemR
    refine (hn.build_flatMap_bool hinner).of_eq fun x ↦ ?_
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun i _ ↦ ?_
    rw [List.flatMap_map]
  have hall := papp (papp (papp (papp (papp (papp (papp (papp (papp (papp
    (hvarBlock 0) (hvarBlock 1)) (hoccBlock 2)) (hoccBlock 3)) (hoccBlock 4))
    (hoccBlock 5)) (hoccBlock 6)) (hoccBlock 7)) (hclauseBlock 8)) (hclauseBlock 9))
    (hclauseBlock 10)
  refine hall.of_eq fun x ↦ ?_
  rw [ipVertCodeList_eq (fΦ x)]
  simp only [List.flatMap_append, List.append_assoc]

private lemma poly_ipReductionTarget_bits :
    ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ encodeBinaryNat (ipReductionTarget Φ)) := by
  let C₁ : ℕ := 2 ^ 5 * 3 ^ 2 * Nat.factorial 5 * (Nat.factorial 6) ^ 3
  let C₂ : ℕ := 7 ^ 87
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hm := computableInPolyTime_numClauses_threeSAT
  have hm2 := pmul hm hm
  have hb1 : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ encodeBinaryNat (C₁ ^ Φ.clauses.length)) :=
    hm.comp (computableInPolyTime_binaryPowConst C₁)
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeThreeSAT unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ binaryMulConst C₂ p.2) :=
    psnd.comp (computableInPolyTime_binaryMulConst C₂)
  have hrec : ∀ (Φ : ThreeSATInstance) (s : ℕ),
      iterUnary (fun p ↦ binaryMulConst C₂ p.2)
        (fun Ψ ↦ encodeBinaryNat (C₁ ^ Ψ.clauses.length)) Φ s =
        encodeBinaryNat (C₁ ^ Φ.clauses.length * C₂ ^ s) := by
    intro Φ s
    induction s with
    | zero => rw [iterUnary_zero]; simp
    | succ s ihs =>
      rw [iterUnary_succ, ihs, binaryMulConst_encodeBinaryNat, pow_succ']
      congr 1; ring
  have hiter := ComputableInPolyTime.iterate_unary hm2 hb1 hstep
    (Polynomial.C (Nat.log 2 C₂ + 1) * Polynomial.X ^ 2 +
      Polynomial.C (Nat.log 2 C₁ + 1) * Polynomial.X + Polynomial.C 2)
    fun Φ k hk ↦ by
      rw [hrec Φ k]
      have hlen := length_encodeBinaryNat_le (C₁ ^ Φ.clauses.length * C₂ ^ k)
      have hlog : Nat.log 2 (C₁ ^ Φ.clauses.length * C₂ ^ k) ≤
          Φ.clauses.length * (Nat.log 2 C₁ + 1) + k * (Nat.log 2 C₂ + 1) := by
        have hpos : C₁ ^ Φ.clauses.length * C₂ ^ k ≠ 0 :=
          Nat.mul_ne_zero (pow_ne_zero _ hC₁_pos.ne') (pow_ne_zero _ hC₂_pos.ne')
        have hlt : Nat.log 2 (C₁ ^ Φ.clauses.length * C₂ ^ k) <
            Φ.clauses.length * (Nat.log 2 C₁ + 1) + k * (Nat.log 2 C₂ + 1) + 1 := by
          refine (Nat.log_lt_iff_lt_pow (by decide) hpos).mpr ?_
          have hb1_lt : C₁ < 2 ^ (Nat.log 2 C₁ + 1) := Nat.lt_pow_succ_log_self (by decide) C₁
          have hb2_lt : C₂ < 2 ^ (Nat.log 2 C₂ + 1) := Nat.lt_pow_succ_log_self (by decide) C₂
          have hp1 : C₁ ^ Φ.clauses.length ≤ (2 ^ (Nat.log 2 C₁ + 1)) ^ Φ.clauses.length :=
            Nat.pow_le_pow_left hb1_lt.le _
          have hp2 : C₂ ^ k ≤ (2 ^ (Nat.log 2 C₂ + 1)) ^ k :=
            Nat.pow_le_pow_left hb2_lt.le _
          have hmul : C₁ ^ Φ.clauses.length * C₂ ^ k ≤
              2 ^ (Φ.clauses.length * (Nat.log 2 C₁ + 1) + k * (Nat.log 2 C₂ + 1)) := by
            calc C₁ ^ Φ.clauses.length * C₂ ^ k
              _ ≤ (2 ^ (Nat.log 2 C₁ + 1)) ^ Φ.clauses.length * (2 ^ (Nat.log 2 C₂ + 1)) ^ k :=
                  Nat.mul_le_mul hp1 hp2
              _ = 2 ^ ((Nat.log 2 C₁ + 1) * Φ.clauses.length + (Nat.log 2 C₂ + 1) * k) := by
                  rw [← pow_mul, ← pow_mul, ← pow_add]
              _ = 2 ^ (Φ.clauses.length * (Nat.log 2 C₁ + 1) + k * (Nat.log 2 C₂ + 1)) := by
                  ring_nf
          exact lt_of_le_of_lt hmul (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
        omega
      have hm_le : Φ.clauses.length ≤ (encodeThreeSAT Φ).length := by
        have h1 := one_add_six_mul_clauses_le_length_encodeThreeSAT Φ
        omega
      have hk_le : k ≤ (encodeThreeSAT Φ).length ^ 2 := by
        have hsq : Φ.clauses.length * Φ.clauses.length ≤
            (encodeThreeSAT Φ).length * (encodeThreeSAT Φ).length :=
          Nat.mul_le_mul hm_le hm_le
        nlinarith
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      nlinarith
  exact hiter.of_eq fun Φ ↦ hrec Φ (Φ.clauses.length * Φ.clauses.length)

/-- `ipReduction` is computable in polynomial time from `encodeThreeSAT` to `encodeIPInstance`. -/
theorem computableInPolyTime_ipReduction :
    ComputableInPolyTime encodeThreeSAT encodeIPInstance ipReduction := by
  have hn := computableInPolyTime_numVars_threeSAT
  have hm := computableInPolyTime_numClauses_threeSAT
  have hN : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ (ipReductionGraph Φ).numVerts) :=
    (padd (pmul (pconst 2) hn) (pmul (pconst 21) hm)).of_eq fun Φ ↦ by
      rw [ipReductionGraph_numVerts_eq, ← ipVertList_length, ipVertList_length_eq]
  have hadjCell : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeThreeSAT encodeTripleNat) encodeTripleNat)
      (id : List Bool → List Bool)
      (fun w ↦ [ipAdjCode w.1.1 w.1.2 w.2]) := by
    have hpred : ComputableInPolyTime
        (encodeProdList (encodeProdList encodeThreeSAT encodeTripleNat) encodeTripleNat)
        encodeBool (fun w ↦ ipAdjCode w.1.1 w.1.2 w.2) :=
      ((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp poly_ipAdjCode
    exact hpred.comp computableInPolyTime_list_encodeBool_to_list
  have hfstU : ComputableInPolyTime (encodeProdList encodeThreeSAT encodeTripleNat)
      encodeThreeSAT Prod.fst := pfst
  have hadjRow := poly_flatMap_ipVert (f := fun u v ↦ [ipAdjCode u.1 u.2 v]) hfstU hadjCell
  have hadjBits : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ weightedDigraphAdjBits (ipReductionGraph Φ)) :=
    (poly_flatMap_ipVert
      (f := fun Φ u ↦ (ipVertCodeList Φ).flatMap fun v ↦ [ipAdjCode Φ u v])
      (computableInPolyTime_id encodeThreeSAT) hadjRow).of_eq fun Φ ↦
        (weightedDigraphAdjBits_ipReductionGraph Φ).symm
  have htok29m : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ encodeBinaryNatToken (encodeBinaryNat (29 * Φ.clauses.length))) :=
    (((hm.comp computableInPolyTime_unaryToBinary).comp
      (computableInPolyTime_binaryMulConst 29)).comp
      computableInPolyTime_encodeBinaryNatToken).of_eq fun Φ ↦ by
        dsimp only [Function.comp_apply]
        rw [binaryMulConst_encodeBinaryNat]
  let wtCell (Φ : ThreeSATInstance) (u v : ℕ × ℕ × ℕ) : List Bool :=
    if ipAdjCode Φ u v then
      if decide (u.1 = 7) && decide (v.1 = 1) then
        encodeBinaryNatToken (encodeBinaryNat (29 * Φ.clauses.length))
      else
        [true, true, false, false]
    else
      [false, false]
  have hwtCell : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeThreeSAT encodeTripleNat) encodeTripleNat)
      (id : List Bool → List Bool)
      (fun w ↦ wtCell w.1.1 w.1.2 w.2) := by
    let encW := encodeProdList (encodeProdList encodeThreeSAT encodeTripleNat) encodeTripleNat
    have hpred : ComputableInPolyTime encW encodeBool (fun w ↦ ipAdjCode w.1.1 w.1.2 w.2) :=
      ((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp poly_ipAdjCode
    have htypeT : ComputableInPolyTime encW encodeBool
        (fun w ↦ decide (w.1.2.1 = 7) && decide (w.2.1 = 1)) :=
      (peq ((pfst.comp psnd).comp pfst) (pconst 7)).and (peq (psnd.comp pfst) (pconst 1))
    exact ComputableInPolyTime.ite hpred
      (ComputableInPolyTime.ite htypeT ((pfst.comp pfst).comp htok29m)
        (pconst [true, true, false, false]))
      (pconst [false, false])
  have hwtRow := poly_flatMap_ipVert
    (f := fun (u : ThreeSATInstance × (ℕ × ℕ × ℕ)) (v : ℕ × ℕ × ℕ) ↦ wtCell u.1 u.2 v)
    hfstU hwtCell
  have hwtList : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ encodeBinaryNatList (weightedDigraphWeightList (ipReductionGraph Φ))) :=
    (poly_flatMap_ipVert
      (f := fun (Φ : ThreeSATInstance) (u : ℕ × ℕ × ℕ) ↦
        (ipVertCodeList Φ).flatMap fun v ↦ wtCell Φ u v)
      (computableInPolyTime_id encodeThreeSAT) hwtRow).of_eq fun Φ ↦
        (weightedDigraphWeightTokens_ipReductionGraph Φ).symm
  have hfull := (((hN.prodMk hadjBits).prodMk hwtList).prodMk poly_ipReductionTarget_bits)
  have hraw_enc : ∀ I : IPInstance,
      encodeProdList
        (encodeProdList
          (encodeProdList unaryUnit (id : List Bool → List Bool))
          (id : List Bool → List Bool))
        (id : List Bool → List Bool)
        (((I.graph.numVerts, weightedDigraphAdjBits I.graph),
          encodeBinaryNatList (weightedDigraphWeightList I.graph)),
          encodeBinaryNat I.target) =
        encodeIPInstance I := fun I ↦ by
    simp [encodeIPInstance_def, encodeWeightedFinDigraph_def, encodeProdList_apply]
  rcases computableInPolyTime_iff.mp hfull with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun Φ ↦ ?_ }⟩
  have hM := M.outputsFun Φ
  have heq :
      encodeProdList
        (encodeProdList
          (encodeProdList unaryUnit (id : List Bool → List Bool))
          (id : List Bool → List Bool))
        (id : List Bool → List Bool)
        ((((ipReductionGraph Φ).numVerts, weightedDigraphAdjBits (ipReductionGraph Φ)),
          encodeBinaryNatList (weightedDigraphWeightList (ipReductionGraph Φ))),
          encodeBinaryNat (ipReductionTarget Φ)) =
        encodeIPInstance (ipReduction Φ) :=
    hraw_enc (ipReduction Φ)
  rw [← heq]
  exact hM

/-- Composed polynomial-time reduction map `ipReduction ∘ normalizeThreeSAT`. -/
theorem computableInPolyTime_ipReduction_normalizeThreeSAT :
    ComputableInPolyTime encodeThreeSAT encodeIPInstance
      (fun Φ ↦ ipReduction (normalizeThreeSAT Φ)) :=
  computableInPolyTime_normalizeThreeSAT.comp computableInPolyTime_ipReduction

/-! ### Section 4: NP-Hardness of the IP Problem (`thm:ip`) -/

private lemma occCount_le_ipVarOccCount (Ψ : ThreeSATInstance) (i : Fin Ψ.numVars) :
    occCount Ψ i ≤ ipVarOccCount Ψ i := by
  rw [occCount_def, ipVarOccCount_def, varSlots_def, allSlots_def]
  rw [List.filter_flatMap, List.length_flatMap]
  have hcl : Ψ.clauses = (List.finRange Ψ.clauses.length).map (fun j ↦ Ψ.clauses[j]) :=
    List.ext_getElem (by simp) fun k hk _ ↦ by simp
  conv_lhs => rw [hcl, List.filter_map, List.length_map]
  have hsum_ge : ∀ L : List (Fin Ψ.clauses.length),
      (L.filter (fun j ↦
        decide ((Ψ.clauses[j]).1.1 = i ∨ (Ψ.clauses[j]).2.1.1 = i ∨
          (Ψ.clauses[j]).2.2.1 = i))).length ≤
      (L.map fun j ↦ (((List.finRange 3).map fun p ↦ (j, p)).filter
        fun s ↦ (slotLit Ψ s).1 == i).length).sum := by
    intro L
    induction L with
    | nil => simp
    | cons j js ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hj : (Ψ.clauses[j]).1.1 = i ∨ (Ψ.clauses[j]).2.1.1 = i ∨ (Ψ.clauses[j]).2.2.1 = i
      · have hpos : 1 ≤ (((List.finRange 3).map fun p ↦ (j, p)).filter
            fun s ↦ (slotLit Ψ s).1 == i).length := by
          rcases hj with h0 | h1 | h2
          · exact List.length_pos_of_mem (List.mem_filter.mpr
              ⟨List.mem_map.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, rfl⟩, beq_iff_eq.mpr h0⟩)
          · exact List.length_pos_of_mem (List.mem_filter.mpr
              ⟨List.mem_map.mpr ⟨⟨1, by decide⟩, List.mem_finRange _, rfl⟩, beq_iff_eq.mpr h1⟩)
          · exact List.length_pos_of_mem (List.mem_filter.mpr
              ⟨List.mem_map.mpr ⟨⟨2, by decide⟩, List.mem_finRange _, rfl⟩, beq_iff_eq.mpr h2⟩)
        simp only [hj, decide_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
  exact hsum_ge (List.finRange Ψ.clauses.length)

/-- Every normalized 3-SAT instance produced by `normalizeThreeSAT` satisfies `IsIPReadyThreeSAT`.
-/
theorem isIPReadyThreeSAT_normalizeThreeSAT (Φ : ThreeSATInstance) :
    IsIPReadyThreeSAT (normalizeThreeSAT Φ) := by
  have hnorm := normalizeThreeSAT_isNormalized Φ
  exact ⟨hnorm.1, hnorm.2.1, fun i ↦
    (hnorm.2.2 i).trans (occCount_le_ipVarOccCount (normalizeThreeSAT Φ) i)⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `ipLanguage`
via the normalized 7-layer weighted gadget DAG construction. -/
theorem polyTimeManyOneReducible_threeSAT_ip :
    PolyTimeManyOneReducible encodeThreeSAT encodeIPInstance threeSATLanguage ipLanguage := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun Φ ↦ ipReduction (normalizeThreeSAT Φ), computableInPolyTime_ipReduction_normalizeThreeSAT,
      fun Φ ↦ ?_⟩
  rw [threeSATLanguage_def, Set.mem_ofPred_eq,
    ipReduction_mem_ipLanguage_iff (isIPReadyThreeSAT_normalizeThreeSAT Φ),
    normalizeThreeSAT_isSatisfiable_iff]

/-- The IP decision problem on directed acyclic graphs is NP-hard. -/
theorem ipLanguage_isNPHard : IsNPHard encodeIPInstance ipLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_ip

/-- Non-vacuity witness for `IsIPReadyThreeSAT` and `ipReduction_mem_ipLanguage_iff`: there exist
multi-variable, multi-clause IP-ready 3-SAT instances on both the satisfiable (`∈ ipLanguage`) and
unsatisfiable (`∉ ipLanguage`) sides of the Section 2 reduction. -/
theorem exists_isIPReadyThreeSAT_sat_and_unsat :
    ∃ Φ_yes Φ_no : ThreeSATInstance,
      IsIPReadyThreeSAT Φ_yes ∧ Φ_yes.IsSatisfiable ∧ ipReduction Φ_yes ∈ ipLanguage ∧
      IsIPReadyThreeSAT Φ_no ∧ ¬ Φ_no.IsSatisfiable ∧ ipReduction Φ_no ∉ ipLanguage := by
  let raw_yes : ThreeSATInstance := ⟨0, []⟩
  let raw_no : ThreeSATInstance :=
    ⟨1, [((0, true), (0, true), (0, true)), ((0, false), (0, false), (0, false))]⟩
  have hyes : raw_yes.IsSatisfiable := ⟨Fin.elim0, fun _ hc ↦ nomatch hc⟩
  have hno : ¬ raw_no.IsSatisfiable := by
    rintro ⟨τ, hτ⟩
    have h1 := ThreeSATClause.satisfies_iff.mp (hτ _ (List.mem_cons_self ..))
    have h2 := ThreeSATClause.satisfies_iff.mp
      (hτ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    cases h : τ 0 <;> simp [h] at h1 h2
  have hyes' : (normalizeThreeSAT raw_yes).IsSatisfiable :=
    (normalizeThreeSAT_isSatisfiable_iff raw_yes).mpr hyes
  have hno' : ¬ (normalizeThreeSAT raw_no).IsSatisfiable :=
    fun hc ↦ hno ((normalizeThreeSAT_isSatisfiable_iff raw_no).mp hc)
  exact ⟨normalizeThreeSAT raw_yes, normalizeThreeSAT raw_no,
    isIPReadyThreeSAT_normalizeThreeSAT raw_yes, hyes',
    (ipReduction_mem_ipLanguage_iff (isIPReadyThreeSAT_normalizeThreeSAT raw_yes)).mpr hyes',
    isIPReadyThreeSAT_normalizeThreeSAT raw_no, hno',
    fun hm ↦ hno'
      ((ipReduction_mem_ipLanguage_iff (isIPReadyThreeSAT_normalizeThreeSAT raw_no)).mp hm)⟩

end Papers.arxiv_2503_13398
