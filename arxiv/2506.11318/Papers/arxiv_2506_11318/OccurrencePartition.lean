module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Monteiro, Vinicius dos Santos,
   "String Matching with a Dynamic Pattern", arXiv:2506.11318, https://arxiv.org/abs/2506.11318.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11318.PatternSearch
import Mathlib.Tactic.IntervalCases

/-!
# Occurrence Partitions and Maintaining Maximality Under Edits

Formalizes Section 4 of Monteiro & dos Santos, *"String Matching with a Dynamic Pattern"*
(`arXiv:2506.11318`, `main.tex:463-516`):

* **Lemma 7** (`lem:partition_oc`, `main.tex:482-489`): assuming all characters of `P` occur in `T`
  (for nonempty `P`), `P` occurs in `T` if and only if any occurrence partition of `P` has size 1,
  together with the exact occurrence-count readout formula (`occurrenceCount_of_front_maximal`).
* **Algebraic Seam Operations** (`joinPartitions`, `splitPartition`): joining two maximal
  range-annotated occurrence partitions requires at most 1 concatenation (`concatRangeFull`), and
  splitting a maximal range-annotated occurrence partition at any character index requires at most
  2 concatenations.
* **Lemma 8** (`lem:fix_maximality`, `main.tex:497-504`): restoring an occurrence partition after
  a character insertion uses at most 4 concatenations (`editPartitionInsert`), and after a
  character deletion uses at most 3 concatenations (`editPartitionDelete`).
* **Section 4 Worked Witnesses** (`main.tex:480`, `main.tex:506`): a non-minimum occurrence
  partition (`non_minimal_partition_example`) and a tight 4-concatenation character insertion
  (`four_concatenations_tight_example`).
-/

public section

namespace Papers.arxiv_2506_11318

/-! ## Lemma 7: Occurrence Characterization and Count Readout (`lem:partition_oc`) -/

section Lemma7

variable {α : Type*}

/-- **Lemma 7** (`lem:partition_oc`, `main.tex:482-489`):
assuming `P` is nonempty and every character of `P` occurs in `T`, `P` occurs in `T` if and only
if any occurrence partition `parts` of `P` with respect to `T` has size `1`. -/
theorem occurs_iff_partition_length_eq_one {T P : List α} {parts : List (List α)}
    (hPne : P ≠ []) (hchars : ∀ c ∈ P, Occurs [c] T)
    (hp : IsOccurrencePartition T P parts) :
    Occurs P T ↔ parts.length = 1 := by
  constructor
  · intro hocc
    rcases parts with _ | ⟨Q₁, rest⟩
    · have := hp.flatten_eq
      simp only [List.flatten_nil] at this
      exact (hPne this.symm).elim
    · rcases rest with _ | ⟨Q₂, tail⟩
      · rfl
      · exfalso
        have hpre : Q₁ ++ Q₂ <+: P := by
          rw [← hp.flatten_eq]
          refine ⟨tail.flatten, ?_⟩
          simp [List.append_assoc]
        have hocc12 : Occurs (Q₁ ++ Q₂) T := hocc.of_prefix hpre
        exact hp.maximal 0 (by simp) hocc12
  · intro hlen
    rcases parts with _ | ⟨Q, rest⟩
    · simp at hlen
    · rcases rest with _ | ⟨Q₂, tail⟩
      · have hQP : Q = P := by
          have := hp.flatten_eq
          simpa using this
        rcases hp.occurs_or_single Q List.mem_cons_self with hocc | ⟨hQ1, hnot⟩
        · rwa [← hQP]
        · rcases Q with _ | ⟨c, cs⟩
          · simp at hQ1
          · rcases cs with _ | ⟨_, _⟩
            · exfalso
              apply hnot
              apply hchars c
              rw [← hQP]
              exact List.mem_cons_self
            · simp at hQ1
      · simp at hlen

/-- **Lemma 7 (minimum-size corollary)** (`lem:partition_oc`, `main.tex:482-489`):
for nonempty `P` whose characters all occur in `T`, `P` occurs in `T` iff `|P|_T = 1`. -/
theorem occurs_iff_minPartitionSize_eq_one {T P : List α}
    (hPne : P ≠ []) (hchars : ∀ c ∈ P, Occurs [c] T) :
    Occurs P T ↔ minPartitionSize T P = 1 := by
  obtain ⟨parts, hp, hlen⟩ := exists_minPartitionSize T P
  rw [← hlen]
  exact occurs_iff_partition_length_eq_one hPne hchars hp

/-- Occurrence-count readout function for a piece list `parts` (`main.tex:491`). -/
def partitionCount [LinearOrder α] (T : List α) (parts : List (List α)) : ℕ :=
  match parts with
  | [] => T.length
  | [Q] => (suffixRange T Q).2 - (suffixRange T Q).1
  | _ :: _ :: _ => 0

@[simp]
theorem partitionCount_nil [LinearOrder α] (T : List α) :
    partitionCount T [] = T.length := by rfl

@[simp]
theorem partitionCount_singleton [LinearOrder α] (T Q : List α) :
    partitionCount T [Q] = (suffixRange T Q).2 - (suffixRange T Q).1 := by rfl

@[simp]
theorem partitionCount_cons_cons [LinearOrder α] (T Q₁ Q₂ : List α) (rest : List (List α)) :
    partitionCount T (Q₁ :: Q₂ :: rest) = 0 := by rfl

/-- General occurrence-count readout (`main.tex:491`, also used by Section 7's lazy front-merge
representation): for any weak occurrence partition whose first two pieces cannot merge, the
occurrence count of `P` in `T` is `|T|` if empty, `r - l` of the sole piece's suffix range if
length `1`, and `0` if length `≥ 2`. -/
theorem occurrenceCount_of_front_maximal [LinearOrder α] {T P : List α}
    {parts : List (List α)} (hw : IsWeakOccurrencePartition T P parts)
    (hfront : ∀ h : 2 ≤ parts.length, ¬ Occurs (parts[0] ++ parts[1]) T) :
    occurrenceCount P T = partitionCount T parts := by
  rcases parts with _ | ⟨Q₁, rest⟩
  · have hP : P = [] := hw.flatten_eq.symm
    subst hP
    dsimp only [partitionCount]
    rw [← suffixRange_len_eq_occurrenceCount, suffixRange_nil]
    simp
  · rcases rest with _ | ⟨Q₂, tail⟩
    · have hQP : Q₁ = P := by simpa using hw.flatten_eq
      dsimp only [partitionCount]
      rw [hQP, suffixRange_len_eq_occurrenceCount]
    · have hnot : ¬ Occurs P T := by
        intro hocc
        have hpre : Q₁ ++ Q₂ <+: P := by
          rw [← hw.flatten_eq]
          exact ⟨tail.flatten, by simp [List.append_assoc]⟩
        exact hfront (by simp) (hocc.of_prefix hpre)
      dsimp only [partitionCount]
      rw [← suffixRange_len_eq_occurrenceCount, suffixRange_eq_zero_of_not_occurs hnot]
      rfl

/-- Exact occurrence-count readout for any occurrence partition (`main.tex:491`). -/
theorem occurrenceCount_of_isOccurrencePartition [LinearOrder α] {T P : List α}
    {parts : List (List α)} (hp : IsOccurrencePartition T P parts) :
    occurrenceCount P T = partitionCount T parts :=
  occurrenceCount_of_front_maximal hp.toIsWeakOccurrencePartition (fun h => hp.maximal 0 h)

end Lemma7

/-! ## Range-Annotated Occurrence Partitions -/

section RangePartitions

variable {α : Type*} [LinearOrder α]

/-- A list of `(piece, suffixRange)` pairs forming a weak occurrence partition of `P` in `T`
with exact stored suffix ranges. -/
structure IsWeakRangePartition (T P : List α)
    (entries : List (List α × (ℕ × ℕ))) : Prop where
  /-- The pieces form a weak occurrence partition of `P` in `T`. -/
  weak : IsWeakOccurrencePartition T P (entries.map Prod.fst)
  /-- Every entry stores the exact suffix range of its piece in `T`. -/
  ranges : ∀ e ∈ entries, e.2 = suffixRange T e.1

/-- A list of `(piece, suffixRange)` pairs forming a maximal occurrence partition of `P` in `T`
with exact stored suffix ranges. -/
structure IsRangePartition (T P : List α)
    (entries : List (List α × (ℕ × ℕ))) : Prop where
  /-- The pieces form an occurrence partition of `P` in `T`. -/
  partition : IsOccurrencePartition T P (entries.map Prod.fst)
  /-- Every entry stores the exact suffix range of its piece in `T`. -/
  ranges : ∀ e ∈ entries, e.2 = suffixRange T e.1

/-- Every `IsRangePartition` is in particular an `IsWeakRangePartition`. -/
theorem IsRangePartition.toWeak {T P : List α} {entries : List (List α × (ℕ × ℕ))}
    (h : IsRangePartition T P entries) : IsWeakRangePartition T P entries :=
  ⟨h.partition.toIsWeakOccurrencePartition, h.ranges⟩

/-- The empty entry list is a range partition of the empty pattern. -/
theorem isRangePartition_nil (T : List α) : IsRangePartition T [] [] :=
  ⟨{ nonempty := fun _ h => nomatch h
     flatten_eq := rfl
     occurs_or_single := fun _ h => nomatch h
     maximal := fun _ hi => by simp at hi }, fun _ h => nomatch h⟩

/-- Any occurring nonempty piece forms a singleton range partition. -/
theorem isRangePartition_singleton_occurs (T Q : List α) (hQne : Q ≠ []) (hQocc : Occurs Q T) :
    IsRangePartition T Q [(Q, suffixRange T Q)] :=
  ⟨{ nonempty := fun R hR => by
       simp only [List.map_cons, List.map_nil, List.mem_singleton] at hR
       exact hR ▸ hQne
     flatten_eq := by simp
     occurs_or_single := fun R hR => by
       simp only [List.map_cons, List.map_nil, List.mem_singleton] at hR
       exact Or.inl (hR ▸ hQocc)
     maximal := fun _ hi => by simp at hi },
   fun e he => by
     simp only [List.mem_singleton] at he
     rw [he]⟩

/-- Any single character forms a singleton range partition with `charSuffixRange`. -/
theorem isRangePartition_singleton_char (T : List α) (c : α) :
    IsRangePartition T [c] [([c], charSuffixRange T c)] := by
  refine ⟨{
    nonempty := fun R hR => by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hR
      rw [hR]; exact List.cons_ne_nil c []
    flatten_eq := by simp
    occurs_or_single := fun R hR => by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hR
      rw [hR]
      by_cases hocc : Occurs [c] T
      · exact Or.inl hocc
      · exact Or.inr ⟨rfl, hocc⟩
    maximal := fun _ hi => by simp at hi
  }, fun e he => by
    simp only [List.mem_singleton] at he
    rw [he]
    exact charSuffixRange_eq_suffixRange T c⟩

/-- Any contiguous sublist split `L ++ R` of a maximal range partition yields maximal range
partitions for the left and right segments. -/
theorem isRangePartition_append_split {T P : List α}
    {L R : List (List α × (ℕ × ℕ))} (h : IsRangePartition T P (L ++ R)) :
    IsRangePartition T (L.map Prod.fst).flatten L ∧
      IsRangePartition T (R.map Prod.fst).flatten R := by
  have hmap : (L ++ R).map Prod.fst = L.map Prod.fst ++ R.map Prod.fst := List.map_append
  constructor
  · refine ⟨{
      nonempty := fun Q hQ =>
        h.partition.nonempty Q (by rw [hmap]; exact List.mem_append_left _ hQ)
      flatten_eq := rfl
      occurs_or_single := fun Q hQ =>
        h.partition.occurs_or_single Q (by rw [hmap]; exact List.mem_append_left _ hQ)
      maximal := fun i hi => by
        have hi' : i + 1 < ((L ++ R).map Prod.fst).length := by
          simp only [List.length_map, List.length_append] at hi ⊢; omega
        have hmax := h.partition.maximal i hi'
        have hget1 : ((L ++ R).map Prod.fst)[i] = (L.map Prod.fst)[i]'(by omega) := by
          simp only [hmap]
          exact List.getElem_append_left (by omega)
        have hget2 : ((L ++ R).map Prod.fst)[i + 1] = (L.map Prod.fst)[i + 1]'hi := by
          simp only [hmap]
          exact List.getElem_append_left hi
        rwa [hget1, hget2] at hmax
    }, fun e he => h.ranges e (List.mem_append_left _ he)⟩
  · refine ⟨{
      nonempty := fun Q hQ =>
        h.partition.nonempty Q (by rw [hmap]; exact List.mem_append_right _ hQ)
      flatten_eq := rfl
      occurs_or_single := fun Q hQ =>
        h.partition.occurs_or_single Q (by rw [hmap]; exact List.mem_append_right _ hQ)
      maximal := fun i hi => by
        have hi' : (L.length + i) + 1 < ((L ++ R).map Prod.fst).length := by
          simp only [List.length_map, List.length_append] at hi ⊢; omega
        have hmax := h.partition.maximal (L.length + i) hi'
        have hget1 : ((L ++ R).map Prod.fst)[L.length + i] = (R.map Prod.fst)[i]'(by omega) := by
          simp only [hmap]
          rw [List.getElem_append_right (by simp)]
          simp
        have hget2 :
            ((L ++ R).map Prod.fst)[L.length + i + 1] = (R.map Prod.fst)[i + 1]'hi := by
          simp only [hmap]
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map]
          congr 1
          omega
        rwa [hget1, hget2] at hmax
    }, fun e he => h.ranges e (List.mem_append_right _ he)⟩

omit [LinearOrder α] in
/-- Helper: in any `IsOccurrencePartition`, non-occurrence propagates from a prefix to a
superstring. -/
private theorem not_occurs_of_not_occurs_prefix {T A B : List α} (hpre : A <+: B)
    (hnot : ¬ Occurs A T) : ¬ Occurs B T :=
  fun hocc => hnot (hocc.of_prefix hpre)

/-! ## Algebraic Seam Operations: `joinPartitions` (`≤ 1` concat) and `splitPartition` (`≤ 2`) -/

/-- Join two maximal range partitions `L` and `R` into a maximal range partition of their
concatenation, performing at most `1` `concatRangeFull` call and returning `(entries, concats)`. -/
def joinPartitions (T : List α)
    (L R : List (List α × (ℕ × ℕ))) : List (List α × (ℕ × ℕ)) × ℕ :=
  match L.reverse with
  | [] => (R, 0)
  | (Q₁, sr₁) :: Lrev =>
    match R with
    | [] => (L, 0)
    | (Q₂, sr₂) :: Rtail =>
      let sr := concatRangeFull T Q₁.length Q₂.length sr₁ sr₂
      if sr.1 < sr.2 then
        (Lrev.reverse ++ (Q₁ ++ Q₂, sr) :: Rtail, 1)
      else
        (L ++ R, 1)

/-- Reduction equation for `joinPartitions` when both inputs are nonempty. -/
theorem joinPartitions_append_cons (T : List α) (Linit Rtail : List (List α × (ℕ × ℕ)))
    (Q₁ Q₂ : List α) (sr₁ sr₂ : ℕ × ℕ) :
    joinPartitions T (Linit ++ [(Q₁, sr₁)]) ((Q₂, sr₂) :: Rtail) =
      let sr := concatRangeFull T Q₁.length Q₂.length sr₁ sr₂
      if sr.1 < sr.2 then
        (Linit ++ (Q₁ ++ Q₂, sr) :: Rtail, 1)
      else
        ((Linit ++ [(Q₁, sr₁)]) ++ (Q₂, sr₂) :: Rtail, 1) := by
  simp [joinPartitions]

/-- Seam-joining correctness and `≤ 1` concatenation bound: joining any two maximal range
partitions of `A` and `B` yields a maximal range partition of `A ++ B` using at most `1`
`concatRangeFull` call. -/
theorem joinPartitions_spec {T A B : List α} {L R : List (List α × (ℕ × ℕ))}
    (hL : IsRangePartition T A L) (hR : IsRangePartition T B R) :
    IsRangePartition T (A ++ B) (joinPartitions T L R).1 ∧
      (joinPartitions T L R).2 ≤ 1 := by
  dsimp only [joinPartitions]
  cases hLrev : L.reverse with
  | nil =>
    have hLnil : L = [] := List.reverse_eq_nil_iff.mp hLrev
    have hAnil : A = [] := by
      have := hL.partition.flatten_eq
      rw [hLnil] at this
      exact this.symm
    subst hAnil
    dsimp only
    rw [List.nil_append]
    exact ⟨hR, Nat.zero_le 1⟩
  | cons lastL Lrev =>
    rcases lastL with ⟨Q₁, sr₁⟩
    have hLeq : L = Lrev.reverse ++ [(Q₁, sr₁)] := by
      have h1 := congrArg List.reverse hLrev
      simpa using h1
    cases R with
    | nil =>
      have hBnil : B = [] := by
        have := hR.partition.flatten_eq
        simpa using this.symm
      subst hBnil
      dsimp only
      rw [List.append_nil]
      exact ⟨hL, Nat.zero_le 1⟩
    | cons firstR Rtail =>
      rcases firstR with ⟨Q₂, sr₂⟩
      have hsr₁ : sr₁ = suffixRange T Q₁ :=
        hL.ranges (Q₁, sr₁) (by rw [hLeq]; exact List.mem_append_right _ List.mem_cons_self)
      have hsr₂ : sr₂ = suffixRange T Q₂ := hR.ranges (Q₂, sr₂) List.mem_cons_self
      have hsr : concatRangeFull T Q₁.length Q₂.length sr₁ sr₂ = suffixRange T (Q₁ ++ Q₂) := by
        rw [hsr₁, hsr₂]
        exact concatRangeFull_eq_suffixRange T Q₁ Q₂
      set sr := concatRangeFull T Q₁.length Q₂.length sr₁ sr₂
      have hQ₁_ne : Q₁ ≠ [] :=
        hL.partition.nonempty Q₁ (by rw [hLeq]; simp)
      have hQ₂_ne : Q₂ ≠ [] := hR.partition.nonempty Q₂ List.mem_cons_self
      have hLinit_part : IsRangePartition T (Lrev.reverse.map Prod.fst).flatten Lrev.reverse :=
        (isRangePartition_append_split (hLeq ▸ hL)).1
      have hRtail_part : IsRangePartition T (Rtail.map Prod.fst).flatten Rtail := by
        have hR' : IsRangePartition T B ([(Q₂, sr₂)] ++ Rtail) := hR
        exact (isRangePartition_append_split hR').2
      have hA_eq : (Lrev.reverse.map Prod.fst).flatten ++ Q₁ = A := by
        have := hL.partition.flatten_eq
        rw [hLeq] at this
        simpa [List.flatten_append] using this
      have hB_eq : Q₂ ++ (Rtail.map Prod.fst).flatten = B := by
        have := hR.partition.flatten_eq
        simpa using this
      dsimp only
      split_ifs with hlt
      · refine ⟨⟨{
          nonempty := fun Q hQ => by
            simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hQ
            rcases hQ with hQ | rfl | hQ
            · exact hLinit_part.partition.nonempty Q hQ
            · exact List.append_ne_nil_of_left_ne_nil hQ₁_ne Q₂
            · exact hRtail_part.partition.nonempty Q hQ
          flatten_eq := by
            simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
            rw [← hA_eq, ← hB_eq]
            simp [List.append_assoc]
          occurs_or_single := fun Q hQ => by
            simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hQ
            rcases hQ with hQ | rfl | hQ
            · exact hLinit_part.partition.occurs_or_single Q hQ
            · exact Or.inl ((occurs_iff_suffixRange_lt T (Q₁ ++ Q₂)).mpr (hsr ▸ hlt))
            · exact hRtail_part.partition.occurs_or_single Q hQ
          maximal := fun i hi => by
            dsimp only at hi ⊢
            set P_L := Lrev.reverse.map Prod.fst
            set P_R := Rtail.map Prod.fst
            have hmap :
                (Lrev.reverse ++
                    (Q₁ ++ Q₂, concatRangeFull T Q₁.length Q₂.length sr₁ sr₂) :: Rtail).map
                  Prod.fst = P_L ++ (Q₁ ++ Q₂) :: P_R := by
              simp [P_L, P_R]
            simp only [hmap] at hi ⊢
            have hi_len : i + 1 < P_L.length + (P_R.length + 1) := by
              simpa [List.length_append] using hi
            by_cases h1 : i + 1 < P_L.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
              exact hLinit_part.partition.maximal i h1
            · by_cases h2 : i + 1 = P_L.length
              · have hi_lt : i < P_L.length := by omega
                rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
                have hidx0 : i + 1 - P_L.length = 0 := by omega
                simp only [hidx0, List.getElem_cons_zero]
                have hLmax := hL.partition.maximal i (by
                  rw [hLeq]; simp [P_L] at hi_lt ⊢; omega)
                have hLget1 : (L.map Prod.fst)[i]'(by rw [hLeq]; simp [P_L] at hi_lt ⊢; omega) =
                    P_L[i] := by
                  simp only [hLeq, List.map_append, List.map_cons]
                  exact List.getElem_append_left hi_lt
                have hLget2 :
                    (L.map Prod.fst)[i + 1]'(by rw [hLeq]; simp [P_L] at hi_lt ⊢; omega) = Q₁ := by
                  have hPL_len : P_L.length = Lrev.length := by simp [P_L]
                  simp only [hLeq, List.map_append, List.map_cons]
                  rw [List.getElem_append_right (by simp; omega)]
                  have hsub0 : i + 1 - Lrev.length = 0 := by omega
                  simp [hsub0]
                rw [hLget1, hLget2] at hLmax
                have hpre : P_L[i] ++ Q₁ <+: P_L[i] ++ (Q₁ ++ Q₂) := by
                  rw [← List.append_assoc]
                  exact List.prefix_append _ _
                exact not_occurs_of_not_occurs_prefix hpre hLmax
              · by_cases h3 : i = P_L.length
                · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                  have hidx0 : i - P_L.length = 0 := by omega
                  have hidx1 : i + 1 - P_L.length = 1 := by omega
                  simp only [hidx0, hidx1, List.getElem_cons_zero, List.getElem_cons_succ]
                  have hRpos : 0 < P_R.length := by omega
                  have hRmax := hR.partition.maximal 0 (by simp [P_R] at hRpos ⊢; omega)
                  simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hRmax
                  have hsuf : Q₂ ++ P_R[0] <:+ (Q₁ ++ Q₂) ++ P_R[0] := by
                    rw [List.append_assoc]
                    exact List.suffix_append Q₁ _
                  intro hocc
                  exact hRmax (hocc.of_suffix (List.append_ne_nil_of_left_ne_nil hQ₂_ne _) hsuf)
                · have hge : P_L.length < i := by omega
                  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                  set j := i - P_L.length - 1
                  have hj1 : i - P_L.length = j + 1 := by omega
                  have hj2 : i + 1 - P_L.length = j + 2 := by omega
                  simp only [hj1, hj2, List.getElem_cons_succ]
                  exact hRtail_part.partition.maximal j (show j + 1 < P_R.length by omega)
        }, fun e he => by
          simp only [List.mem_append, List.mem_cons] at he
          rcases he with he | rfl | he
          · exact hLinit_part.ranges e he
          · exact hsr
          · exact hRtail_part.ranges e he⟩, le_rfl⟩
      · have hnot12 : ¬ Occurs (Q₁ ++ Q₂) T := by
          intro hocc
          have := (occurs_iff_suffixRange_lt T (Q₁ ++ Q₂)).mp hocc
          rw [← hsr] at this
          exact hlt this
        refine ⟨⟨{
          nonempty := fun Q hQ => by
            simp only [List.map_append, List.mem_append] at hQ
            rcases hQ with hQ | hQ
            · exact hL.partition.nonempty Q hQ
            · exact hR.partition.nonempty Q hQ
          flatten_eq := by
            simp only [List.map_append, List.flatten_append,
              hL.partition.flatten_eq, hR.partition.flatten_eq]
          occurs_or_single := fun Q hQ => by
            simp only [List.map_append, List.mem_append] at hQ
            rcases hQ with hQ | hQ
            · exact hL.partition.occurs_or_single Q hQ
            · exact hR.partition.occurs_or_single Q hQ
          maximal := fun i hi => by
            dsimp only at hi ⊢
            set P_L := L.map Prod.fst
            set P_R := ((Q₂, sr₂) :: Rtail).map Prod.fst
            have hmap : (L ++ (Q₂, sr₂) :: Rtail).map Prod.fst = P_L ++ P_R := List.map_append
            simp only [hmap] at hi ⊢
            by_cases h1 : i + 1 < P_L.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
              exact hL.partition.maximal i h1
            · by_cases h2 : i + 1 = P_L.length
              · have hi_lt : i < P_L.length := by omega
                rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
                have hidx0 : i + 1 - P_L.length = 0 := by omega
                have hget1 : P_L[i] = Q₁ := by
                  have hPL_len : P_L.length = Lrev.length + 1 := by
                    simp [P_L, hLeq]
                  simp only [P_L, hLeq, List.map_append, List.map_cons]
                  rw [List.getElem_append_right (by simp; omega)]
                  have hsub0 : i - Lrev.length = 0 := by omega
                  simp [hsub0]
                have hget2 : P_R[i + 1 - P_L.length]'(by
                    simp only [List.length_append] at hi; omega) = Q₂ := by
                  simp [P_R, hidx0]
                rw [hget1, hget2]
                exact hnot12
              · have hge : P_L.length ≤ i := by omega
                rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
                have hidx : i + 1 - P_L.length = (i - P_L.length) + 1 := by omega
                simp only [hidx]
                exact hR.partition.maximal (i - P_L.length) (by
                  simp only [P_R, List.length_append] at hi ⊢; omega)
        }, fun e he => by
          rcases List.mem_append.mp he with he | he
          · exact hL.ranges e he
          · exact hR.ranges e he⟩, le_rfl⟩

/-- Tail-recursive accumulator helper for `splitRangePartition`: splits `entries` at `pos` while
accumulating the reversed prefix of intact left pieces in `accRev`. Performs at most `2`
`concatRangeFull` calls in total (at most `1` on the left seam and `1` on the right seam). -/
def splitPartitionAcc (T : List α)
    (accRev : List (List α × (ℕ × ℕ)))
    (entries : List (List α × (ℕ × ℕ))) (pos : ℕ) :
    List (List α × (ℕ × ℕ)) × List (List α × (ℕ × ℕ)) × ℕ :=
  match entries with
  | [] => (accRev.reverse, [], 0)
  | (Q, sr) :: rest =>
    if pos = 0 then
      (accRev.reverse, (Q, sr) :: rest, 0)
    else if pos < Q.length then
      let Q₁ := Q.take pos
      let Q₂ := Q.drop pos
      let sr₁ := removeSuffixRange T sr Q.length (Q.length - pos)
      let sr₂ := removePrefixRange T sr Q.length pos
      let (L', c₁) := joinPartitions T accRev.reverse [(Q₁, sr₁)]
      let (R', c₂) := joinPartitions T [(Q₂, sr₂)] rest
      (L', R', c₁ + c₂)
    else if pos = Q.length then
      (((Q, sr) :: accRev).reverse, rest, 0)
    else
      splitPartitionAcc T ((Q, sr) :: accRev) rest (pos - Q.length)

/-- Split a maximal range partition `entries` of `P` at character index `pos ≤ |P|` into maximal
range partitions of `P.take pos` and `P.drop pos`, performing at most `2` `concatRangeFull`
calls. -/
def splitRangePartition (T : List α) (entries : List (List α × (ℕ × ℕ))) (pos : ℕ) :
    List (List α × (ℕ × ℕ)) × List (List α × (ℕ × ℕ)) × ℕ :=
  splitPartitionAcc T [] entries pos

private theorem splitPartitionAcc_spec (T : List α)
    (accRev entries : List (List α × (ℕ × ℕ))) (pos : ℕ)
    (hpart : IsRangePartition T ((accRev.reverse ++ entries).map Prod.fst).flatten
      (accRev.reverse ++ entries))
    (hpos : pos ≤ (entries.map Prod.fst).flatten.length) :
    let res := splitPartitionAcc T accRev entries pos
    IsRangePartition T
      ((accRev.reverse.map Prod.fst).flatten ++ (entries.map Prod.fst).flatten.take pos) res.1 ∧
      IsRangePartition T ((entries.map Prod.fst).flatten.drop pos) res.2.1 ∧
      res.2.2 ≤ 2 := by
  induction entries generalizing accRev pos with
  | nil =>
    have hpos0 : pos = 0 := by simpa using hpos
    subst hpos0
    simp only [splitPartitionAcc, List.append_nil, List.map_nil, List.flatten_nil,
      List.take_nil, List.drop_nil] at hpart ⊢
    exact ⟨hpart, isRangePartition_nil T, Nat.zero_le 2⟩
  | cons hd rest ih =>
    rcases hd with ⟨Q, sr⟩
    have hflat_cons : (((Q, sr) :: rest).map Prod.fst).flatten =
        Q ++ (rest.map Prod.fst).flatten := by simp
    dsimp only [splitPartitionAcc]
    split_ifs with h0 hlt heq
    · subst h0
      have ⟨hL, hR⟩ := isRangePartition_append_split hpart
      dsimp only
      rw [List.take_zero, List.append_nil, List.drop_zero]
      exact ⟨hL, hR, Nat.zero_le 2⟩
    · have hQpos : 0 < pos := Nat.pos_of_ne_zero h0
      have hQlen2 : 2 ≤ Q.length := by omega
      have hsplit1 := isRangePartition_append_split hpart
      have hLpart : IsRangePartition T (accRev.reverse.map Prod.fst).flatten accRev.reverse :=
        hsplit1.1
      have hQRpart : IsRangePartition T (Q ++ (rest.map Prod.fst).flatten) ((Q, sr) :: rest) := by
        simpa [hflat_cons] using hsplit1.2
      have hRpart : IsRangePartition T (rest.map Prod.fst).flatten rest :=
        (isRangePartition_append_split (L := [(Q, sr)]) (R := rest) hQRpart).2
      have hQocc : Occurs Q T := by
        rcases hQRpart.partition.occurs_or_single Q List.mem_cons_self with hocc | ⟨hQ1, _⟩
        · exact hocc
        · omega
      have hsrQ : sr = suffixRange T Q := hQRpart.ranges (Q, sr) List.mem_cons_self
      have hQ₁_ne : Q.take pos ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        rw [List.length_take_of_le hlt.le, List.length_nil] at this
        omega
      have hQ₂_ne : Q.drop pos ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        rw [List.length_drop, List.length_nil] at this
        omega
      have hQ₁_occ : Occurs (Q.take pos) T := hQocc.of_prefix (List.take_prefix pos Q)
      have hQ₂_occ : Occurs (Q.drop pos) T := hQocc.of_suffix hQ₂_ne (List.drop_suffix pos Q)
      have hsr₁ : removeSuffixRange T sr Q.length (Q.length - pos) =
          suffixRange T (Q.take pos) := by
        rw [hsrQ]
        have h := removeSuffixRange_eq T Q hQocc (k := Q.length - pos) (by omega)
        have hsub : Q.length - (Q.length - pos) = pos := by omega
        rwa [hsub] at h
      have hsr₂ : removePrefixRange T sr Q.length pos = suffixRange T (Q.drop pos) := by
        rw [hsrQ]
        exact removePrefixRange_eq T Q hQocc hlt
      have hP₁ : IsRangePartition T (Q.take pos)
          [(Q.take pos, removeSuffixRange T sr Q.length (Q.length - pos))] := by
        rw [hsr₁]; exact isRangePartition_singleton_occurs T (Q.take pos) hQ₁_ne hQ₁_occ
      have hP₂ : IsRangePartition T (Q.drop pos)
          [(Q.drop pos, removePrefixRange T sr Q.length pos)] := by
        rw [hsr₂]; exact isRangePartition_singleton_occurs T (Q.drop pos) hQ₂_ne hQ₂_occ
      have hJ₁ := joinPartitions_spec hLpart hP₁
      have hJ₂ := joinPartitions_spec hP₂ hRpart
      have htake : (Q ++ (rest.map Prod.fst).flatten).take pos = Q.take pos := by
        rw [List.take_append_of_le_length hlt.le]
      have hdrop : (Q ++ (rest.map Prod.fst).flatten).drop pos =
          Q.drop pos ++ (rest.map Prod.fst).flatten := by
        rw [List.drop_append_of_le_length hlt.le]
      rw [hflat_cons, htake, hdrop]
      dsimp only
      exact ⟨hJ₁.1, hJ₂.1, by omega⟩
    · subst heq
      have heq_list : ((Q, sr) :: accRev).reverse ++ rest =
          accRev.reverse ++ (Q, sr) :: rest := by
        simp [List.append_assoc]
      have hpart' :
          IsRangePartition T ((((Q, sr) :: accRev).reverse ++ rest).map Prod.fst).flatten
            (((Q, sr) :: accRev).reverse ++ rest) := by
        rwa [heq_list]
      have ⟨hL, hR⟩ := isRangePartition_append_split hpart'
      have hLflat : (((Q, sr) :: accRev).reverse.map Prod.fst).flatten =
          (accRev.reverse.map Prod.fst).flatten ++ Q := by
        simp [List.flatten_append]
      rw [hLflat] at hL
      rw [hflat_cons, List.take_append_of_le_length le_rfl, List.take_length,
        List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
      exact ⟨hL, hR, Nat.zero_le 2⟩
    · have hgt : Q.length < pos := by omega
      have hpos' : pos - Q.length ≤ (rest.map Prod.fst).flatten.length := by
        rw [hflat_cons, List.length_append] at hpos; omega
      have heq_list : ((Q, sr) :: accRev).reverse ++ rest =
          accRev.reverse ++ (Q, sr) :: rest := by
        simp [List.append_assoc]
      have hpart' :
          IsRangePartition T ((((Q, sr) :: accRev).reverse ++ rest).map Prod.fst).flatten
            (((Q, sr) :: accRev).reverse ++ rest) := by
        rwa [heq_list]
      have hrec := ih ((Q, sr) :: accRev) (pos - Q.length) hpart' hpos'
      have hLflat : (((Q, sr) :: accRev).reverse.map Prod.fst).flatten =
          (accRev.reverse.map Prod.fst).flatten ++ Q := by
        simp [List.flatten_append]
      rw [hLflat] at hrec
      have htake : (Q ++ (rest.map Prod.fst).flatten).take pos =
          Q ++ (rest.map Prod.fst).flatten.take (pos - Q.length) := by
        rw [List.take_append]
        have hQtake : Q.take pos = Q := List.take_of_length_le hgt.le
        rw [hQtake]
      have hdrop : (Q ++ (rest.map Prod.fst).flatten).drop pos =
          (rest.map Prod.fst).flatten.drop (pos - Q.length) := by
        rw [List.drop_append]
        have hQdrop : Q.drop pos = [] := List.drop_eq_nil_of_le hgt.le
        rw [hQdrop, List.nil_append]
      rw [hflat_cons, htake, hdrop, ← List.append_assoc]
      exact hrec

/-- Splitting a maximal range partition of `P` at any `pos ≤ |P|` produces maximal range
partitions of `P.take pos` and `P.drop pos` using at most `2` `concatRangeFull` calls. -/
theorem splitRangePartition_spec {T P : List α} {entries : List (List α × (ℕ × ℕ))}
    (h : IsRangePartition T P entries) {pos : ℕ} (hpos : pos ≤ P.length) :
    let res := splitRangePartition T entries pos
    IsRangePartition T (P.take pos) res.1 ∧
      IsRangePartition T (P.drop pos) res.2.1 ∧
      res.2.2 ≤ 2 := by
  have hflat : (entries.map Prod.fst).flatten = P := h.partition.flatten_eq
  have hpart : IsRangePartition T (([].reverse ++ entries).map Prod.fst).flatten
      ([].reverse ++ entries) := by
    simpa [hflat] using h
  have hres := splitPartitionAcc_spec T [] entries pos hpart (hflat ▸ hpos)
  simpa [splitRangePartition, hflat] using hres

/-! ## Lemma 8: Restoring Maximality After a Character Edit (`lem:fix_maximality`) -/

/-- Update a maximal range partition of `P` after inserting character `c` at position `i ≤ |P|`
(`lem:fix_maximality`, `main.tex:497-504`). Returns `(entries', concats)` with `concats ≤ 4`. -/
def editPartitionInsert (T : List α) (entries : List (List α × (ℕ × ℕ)))
    (i : ℕ) (c : α) : List (List α × (ℕ × ℕ)) × ℕ :=
  let (L, R, c_split) := splitRangePartition T entries i
  let (M, c₁) := joinPartitions T L [([c], charSuffixRange T c)]
  let (res, c₂) := joinPartitions T M R
  (res, c_split + c₁ + c₂)

/-- **Lemma 8 (character insertion)** (`lem:fix_maximality`, `main.tex:497-504`):
after inserting character `c` at `i ≤ |P|`, `editPartitionInsert` produces a valid maximal
range partition of `P.take i ++ [c] ++ P.drop i` using at most `4` `concatRangeFull` calls. -/
theorem editPartitionInsert_spec {T P : List α} {entries : List (List α × (ℕ × ℕ))}
    (h : IsRangePartition T P entries) {i : ℕ} (hi : i ≤ P.length) (c : α) :
    IsRangePartition T (applyPatternOp P (.insertChar i c))
      (editPartitionInsert T entries i c).1 ∧
      (editPartitionInsert T entries i c).2 ≤ 4 := by
  rw [applyPatternOp_insertChar]
  dsimp only [editPartitionInsert]
  obtain ⟨hL, hR, hc_split⟩ := splitRangePartition_spec h hi
  obtain ⟨hM, hc₁⟩ := joinPartitions_spec hL (isRangePartition_singleton_char T c)
  obtain ⟨hRes, hc₂⟩ := joinPartitions_spec hM hR
  exact ⟨hRes, Nat.add_le_add (Nat.add_le_add hc_split hc₁) hc₂⟩

/-- Accumulator helper for deleting the character at position `pos` in a maximal range partition
using at most `3` `concatRangeFull` calls. -/
def deleteCharPartitionAcc (T : List α)
    (accRev : List (List α × (ℕ × ℕ)))
    (entries : List (List α × (ℕ × ℕ))) (pos : ℕ) :
    List (List α × (ℕ × ℕ)) × ℕ :=
  match entries with
  | [] => (accRev.reverse, 0)
  | (Q, sr) :: rest =>
    if pos < Q.length then
      if Q.length = 1 then
        joinPartitions T accRev.reverse rest
      else if pos = 0 then
        let Q' := Q.drop 1
        let sr' := removePrefixRange T sr Q.length 1
        let (M, c₁) := joinPartitions T accRev.reverse [(Q', sr')]
        let (res, c₂) := joinPartitions T M rest
        (res, c₁ + c₂)
      else if pos + 1 = Q.length then
        let Q' := Q.take pos
        let sr' := removeSuffixRange T sr Q.length 1
        let (M, c₁) := joinPartitions T accRev.reverse [(Q', sr')]
        let (res, c₂) := joinPartitions T M rest
        (res, c₁ + c₂)
      else
        let Q₁ := Q.take pos
        let Q₂ := Q.drop (pos + 1)
        let sr₁ := removeSuffixRange T sr Q.length (Q.length - pos)
        let sr₂ := removePrefixRange T sr Q.length (pos + 1)
        let (L', c₁) := joinPartitions T accRev.reverse [(Q₁, sr₁)]
        let (R', c₂) := joinPartitions T [(Q₂, sr₂)] rest
        let (res, c₃) := joinPartitions T L' R'
        (res, c₁ + c₂ + c₃)
    else
      deleteCharPartitionAcc T ((Q, sr) :: accRev) rest (pos - Q.length)

/-- Update a maximal range partition of `P` after deleting the character at position `i < |P|`
(`lem:fix_maximality`, `main.tex:497-504`). Returns `(entries', concats)` with `concats ≤ 3`. -/
def editPartitionDelete (T : List α) (entries : List (List α × (ℕ × ℕ)))
    (i : ℕ) : List (List α × (ℕ × ℕ)) × ℕ :=
  deleteCharPartitionAcc T [] entries i

private theorem deleteCharPartitionAcc_spec (T : List α)
    (accRev entries : List (List α × (ℕ × ℕ))) (pos : ℕ)
    (hpart : IsRangePartition T ((accRev.reverse ++ entries).map Prod.fst).flatten
      (accRev.reverse ++ entries))
    (hpos : pos < (entries.map Prod.fst).flatten.length) :
    let res := deleteCharPartitionAcc T accRev entries pos
    IsRangePartition T
      ((accRev.reverse.map Prod.fst).flatten ++
        ((entries.map Prod.fst).flatten.take pos ++
          (entries.map Prod.fst).flatten.drop (pos + 1))) res.1 ∧
      res.2 ≤ 3 := by
  induction entries generalizing accRev pos with
  | nil => simp at hpos
  | cons hd rest ih =>
    rcases hd with ⟨Q, sr⟩
    have hflat_cons : (((Q, sr) :: rest).map Prod.fst).flatten =
        Q ++ (rest.map Prod.fst).flatten := by simp
    dsimp only [deleteCharPartitionAcc]
    split_ifs with hlt hlen1 hpos0 hlast
    · have hsplit1 := isRangePartition_append_split hpart
      have hLpart : IsRangePartition T (accRev.reverse.map Prod.fst).flatten accRev.reverse :=
        hsplit1.1
      have hQRpart : IsRangePartition T (Q ++ (rest.map Prod.fst).flatten) ((Q, sr) :: rest) := by
        simpa [hflat_cons] using hsplit1.2
      have hRpart : IsRangePartition T (rest.map Prod.fst).flatten rest :=
        (isRangePartition_append_split (L := [(Q, sr)]) (R := rest) hQRpart).2
      have hpos_eq0 : pos = 0 := by omega
      subst hpos_eq0
      have hJ := joinPartitions_spec hLpart hRpart
      have hdrop1 : (Q ++ (rest.map Prod.fst).flatten).drop 1 = (rest.map Prod.fst).flatten := by
        rw [List.drop_append]
        have hQdrop : Q.drop 1 = [] := List.drop_eq_nil_of_le (by omega)
        have hsub : 1 - Q.length = 0 := by omega
        simp [hQdrop, hsub]
      rw [hflat_cons, List.take_zero, List.nil_append, hdrop1]
      exact ⟨hJ.1, by omega⟩
    · subst hpos0
      have hQlen2 : 2 ≤ Q.length := by omega
      have hsplit1 := isRangePartition_append_split hpart
      have hLpart : IsRangePartition T (accRev.reverse.map Prod.fst).flatten accRev.reverse :=
        hsplit1.1
      have hQRpart : IsRangePartition T (Q ++ (rest.map Prod.fst).flatten) ((Q, sr) :: rest) := by
        simpa [hflat_cons] using hsplit1.2
      have hRpart : IsRangePartition T (rest.map Prod.fst).flatten rest :=
        (isRangePartition_append_split (L := [(Q, sr)]) (R := rest) hQRpart).2
      have hQocc : Occurs Q T := by
        rcases hQRpart.partition.occurs_or_single Q List.mem_cons_self with hocc | ⟨hQ1, _⟩
        · exact hocc
        · omega
      have hsrQ : sr = suffixRange T Q := hQRpart.ranges (Q, sr) List.mem_cons_self
      have hQ'_ne : Q.drop 1 ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_drop, List.length_nil] at this; omega
      have hQ'_occ : Occurs (Q.drop 1) T := hQocc.of_suffix hQ'_ne (List.drop_suffix 1 Q)
      have hsr' : removePrefixRange T sr Q.length 1 = suffixRange T (Q.drop 1) := by
        rw [hsrQ]; exact removePrefixRange_eq T Q hQocc (by omega)
      have hP' : IsRangePartition T (Q.drop 1)
          [(Q.drop 1, removePrefixRange T sr Q.length 1)] := by
        rw [hsr']; exact isRangePartition_singleton_occurs T (Q.drop 1) hQ'_ne hQ'_occ
      have hJ₁ := joinPartitions_spec hLpart hP'
      have hJ₂ := joinPartitions_spec hJ₁.1 hRpart
      have hdrop1 : (Q ++ (rest.map Prod.fst).flatten).drop 1 =
          Q.drop 1 ++ (rest.map Prod.fst).flatten :=
        List.drop_append_of_le_length (by omega)
      rw [hflat_cons, List.take_zero, List.nil_append, hdrop1, ← List.append_assoc]
      dsimp only
      exact ⟨hJ₂.1, by omega⟩
    · have hQlen2 : 2 ≤ Q.length := by omega
      have hsplit1 := isRangePartition_append_split hpart
      have hLpart : IsRangePartition T (accRev.reverse.map Prod.fst).flatten accRev.reverse :=
        hsplit1.1
      have hQRpart : IsRangePartition T (Q ++ (rest.map Prod.fst).flatten) ((Q, sr) :: rest) := by
        simpa [hflat_cons] using hsplit1.2
      have hRpart : IsRangePartition T (rest.map Prod.fst).flatten rest :=
        (isRangePartition_append_split (L := [(Q, sr)]) (R := rest) hQRpart).2
      have hQocc : Occurs Q T := by
        rcases hQRpart.partition.occurs_or_single Q List.mem_cons_self with hocc | ⟨hQ1, _⟩
        · exact hocc
        · omega
      have hsrQ : sr = suffixRange T Q := hQRpart.ranges (Q, sr) List.mem_cons_self
      have hQ'_ne : Q.take pos ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_take_of_le hlt.le, List.length_nil] at this; omega
      have hQ'_occ : Occurs (Q.take pos) T := hQocc.of_prefix (List.take_prefix pos Q)
      have hsr' : removeSuffixRange T sr Q.length 1 = suffixRange T (Q.take pos) := by
        rw [hsrQ]
        have h := removeSuffixRange_eq T Q hQocc (k := 1) (by omega)
        have hsub : Q.length - 1 = pos := by omega
        rwa [hsub] at h
      have hP' : IsRangePartition T (Q.take pos)
          [(Q.take pos, removeSuffixRange T sr Q.length 1)] := by
        rw [hsr']; exact isRangePartition_singleton_occurs T (Q.take pos) hQ'_ne hQ'_occ
      have hJ₁ := joinPartitions_spec hLpart hP'
      have hJ₂ := joinPartitions_spec hJ₁.1 hRpart
      have htake : (Q ++ (rest.map Prod.fst).flatten).take pos = Q.take pos :=
        List.take_append_of_le_length hlt.le
      have hdrop : (Q ++ (rest.map Prod.fst).flatten).drop (pos + 1) =
          (rest.map Prod.fst).flatten := by
        rw [hlast, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
      rw [hflat_cons, htake, hdrop, ← List.append_assoc]
      dsimp only
      exact ⟨hJ₂.1, by omega⟩
    · have hQlen3 : 3 ≤ Q.length := by omega
      have hsplit1 := isRangePartition_append_split hpart
      have hLpart : IsRangePartition T (accRev.reverse.map Prod.fst).flatten accRev.reverse :=
        hsplit1.1
      have hQRpart : IsRangePartition T (Q ++ (rest.map Prod.fst).flatten) ((Q, sr) :: rest) := by
        simpa [hflat_cons] using hsplit1.2
      have hRpart : IsRangePartition T (rest.map Prod.fst).flatten rest :=
        (isRangePartition_append_split (L := [(Q, sr)]) (R := rest) hQRpart).2
      have hQocc : Occurs Q T := by
        rcases hQRpart.partition.occurs_or_single Q List.mem_cons_self with hocc | ⟨hQ1, _⟩
        · exact hocc
        · omega
      have hsrQ : sr = suffixRange T Q := hQRpart.ranges (Q, sr) List.mem_cons_self
      have hQ₁_ne : Q.take pos ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_take_of_le hlt.le, List.length_nil] at this; omega
      have hQ₂_ne : Q.drop (pos + 1) ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_drop, List.length_nil] at this; omega
      have hQ₁_occ : Occurs (Q.take pos) T := hQocc.of_prefix (List.take_prefix pos Q)
      have hQ₂_occ : Occurs (Q.drop (pos + 1)) T :=
        hQocc.of_suffix hQ₂_ne (List.drop_suffix (pos + 1) Q)
      have hsr₁ : removeSuffixRange T sr Q.length (Q.length - pos) =
          suffixRange T (Q.take pos) := by
        rw [hsrQ]
        have h := removeSuffixRange_eq T Q hQocc (k := Q.length - pos) (by omega)
        have hsub : Q.length - (Q.length - pos) = pos := by omega
        rwa [hsub] at h
      have hsr₂ : removePrefixRange T sr Q.length (pos + 1) =
          suffixRange T (Q.drop (pos + 1)) := by
        rw [hsrQ]; exact removePrefixRange_eq T Q hQocc (by omega)
      have hP₁ : IsRangePartition T (Q.take pos)
          [(Q.take pos, removeSuffixRange T sr Q.length (Q.length - pos))] := by
        rw [hsr₁]; exact isRangePartition_singleton_occurs T (Q.take pos) hQ₁_ne hQ₁_occ
      have hP₂ : IsRangePartition T (Q.drop (pos + 1))
          [(Q.drop (pos + 1), removePrefixRange T sr Q.length (pos + 1))] := by
        rw [hsr₂]; exact isRangePartition_singleton_occurs T (Q.drop (pos + 1)) hQ₂_ne hQ₂_occ
      have hJ₁ := joinPartitions_spec hLpart hP₁
      have hJ₂ := joinPartitions_spec hP₂ hRpart
      have hJ₃ := joinPartitions_spec hJ₁.1 hJ₂.1
      have htake : (Q ++ (rest.map Prod.fst).flatten).take pos = Q.take pos :=
        List.take_append_of_le_length hlt.le
      have hdrop : (Q ++ (rest.map Prod.fst).flatten).drop (pos + 1) =
          Q.drop (pos + 1) ++ (rest.map Prod.fst).flatten :=
        List.drop_append_of_le_length (by omega)
      rw [hflat_cons, htake, hdrop]
      have hassoc :
          (accRev.reverse.map Prod.fst).flatten ++
              (Q.take pos ++ (Q.drop (pos + 1) ++ (rest.map Prod.fst).flatten)) =
            ((accRev.reverse.map Prod.fst).flatten ++ Q.take pos) ++
              (Q.drop (pos + 1) ++ (rest.map Prod.fst).flatten) := by
        simp [List.append_assoc]
      rw [hassoc]
      dsimp only
      exact ⟨hJ₃.1, by omega⟩
    · have hge : Q.length ≤ pos := not_lt.mp hlt
      have hpos' : pos - Q.length < (rest.map Prod.fst).flatten.length := by
        rw [hflat_cons, List.length_append] at hpos; omega
      have heq_list : ((Q, sr) :: accRev).reverse ++ rest =
          accRev.reverse ++ (Q, sr) :: rest := by
        simp [List.append_assoc]
      have hpart' :
          IsRangePartition T ((((Q, sr) :: accRev).reverse ++ rest).map Prod.fst).flatten
            (((Q, sr) :: accRev).reverse ++ rest) := by
        rwa [heq_list]
      have hrec := ih ((Q, sr) :: accRev) (pos - Q.length) hpart' hpos'
      have hLflat : (((Q, sr) :: accRev).reverse.map Prod.fst).flatten =
          (accRev.reverse.map Prod.fst).flatten ++ Q := by
        simp [List.flatten_append]
      rw [hLflat] at hrec
      have htake : (Q ++ (rest.map Prod.fst).flatten).take pos =
          Q ++ (rest.map Prod.fst).flatten.take (pos - Q.length) := by
        rw [List.take_append, List.take_of_length_le hge]
      have hdrop : (Q ++ (rest.map Prod.fst).flatten).drop (pos + 1) =
          (rest.map Prod.fst).flatten.drop (pos - Q.length + 1) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
        congr 1; omega
      rw [hflat_cons, htake, hdrop]
      simpa [List.append_assoc] using hrec

/-- **Lemma 8 (character deletion)** (`lem:fix_maximality`, `main.tex:497-504`):
after deleting character `i < |P|`, `editPartitionDelete` produces a valid maximal range
partition of `P.take i ++ P.drop (i + 1)` using at most `3` `concatRangeFull` calls. -/
theorem editPartitionDelete_spec {T P : List α} {entries : List (List α × (ℕ × ℕ))}
    (h : IsRangePartition T P entries) {i : ℕ} (hi : i < P.length) :
    IsRangePartition T (applyPatternOp P (.deleteChar i))
      (editPartitionDelete T entries i).1 ∧
      (editPartitionDelete T entries i).2 ≤ 3 := by
  rw [applyPatternOp_deleteChar]
  have hflat : (entries.map Prod.fst).flatten = P := h.partition.flatten_eq
  have hpart : IsRangePartition T (([].reverse ++ entries).map Prod.fst).flatten
      ([].reverse ++ entries) := by
    simpa [hflat] using h
  have hres := deleteCharPartitionAcc_spec T [] entries i hpart (hflat ▸ hi)
  simpa [editPartitionDelete, hflat] using hres

/-- **Lemma 8 (unified statement)** (`lem:fix_maximality`, `main.tex:497-504`):
after either a character insertion or a character deletion in `P`, an updated maximal range
partition can be computed using at most `4` concatenations (`concatRangeFull`). -/
theorem lemma8_fix_maximality {T P : List α} {entries : List (List α × (ℕ × ℕ))}
    (h : IsRangePartition T P entries) :
    (∀ i ≤ P.length, ∀ c : α,
      IsRangePartition T (applyPatternOp P (.insertChar i c))
        (editPartitionInsert T entries i c).1 ∧
        (editPartitionInsert T entries i c).2 ≤ 4) ∧
    (∀ i < P.length,
      IsRangePartition T (applyPatternOp P (.deleteChar i))
        (editPartitionDelete T entries i).1 ∧
        (editPartitionDelete T entries i).2 ≤ 4) :=
  ⟨fun _ hi c => editPartitionInsert_spec h hi c,
   fun _ hi =>
     let ⟨hpart, hc⟩ := editPartitionDelete_spec h hi
     ⟨hpart, by omega⟩⟩

end RangePartitions

/-! ## Worked Witnesses from Section 4 (`main.tex:480` and `main.tex:506`) -/

section Section4Examples

/-- Worked example from `main.tex:480`: for `T = "aabcaba"` (`[0, 0, 1, 2, 0, 1, 0]`) and
`P = "abaaba"` (`[0, 1, 0, 0, 1, 0]`), both `("ab", "aab", "a")` (size `3`) and `("aba", "aba")`
(size `2`) are valid occurrence partitions, showing that not every occurrence partition is minimum
(`|P|_T ≤ 2 < 3`). -/
theorem non_minimal_partition_example :
    let T : List ℕ := [0, 0, 1, 2, 0, 1, 0]
    let P : List ℕ := [0, 1, 0, 0, 1, 0]
    IsOccurrencePartition T P [[0, 1], [0, 0, 1], [0]] ∧
      IsOccurrencePartition T P [[0, 1, 0], [0, 1, 0]] ∧
      minPartitionSize T P ≤ 2 := by
  dsimp only
  have h1 : IsOccurrencePartition [0, 0, 1, 2, 0, 1, 0] [0, 1, 0, 0, 1, 0]
      [[0, 1], [0, 0, 1], [0]] :=
    { nonempty := by decide
      flatten_eq := rfl
      occurs_or_single := fun Q hQ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl
        · exact Or.inl (occurs_iff.mpr ⟨1, by decide, by decide⟩)
        · exact Or.inl (occurs_iff.mpr ⟨0, by decide, by decide⟩)
        · exact Or.inl (occurs_iff.mpr ⟨0, by decide, by decide⟩)
      maximal := fun i hi => by
        have hcases : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases hcases with rfl | rfl <;>
        · intro hocc
          obtain ⟨j, hj, hpre⟩ := occurs_iff.mp hocc
          have : j < 7 := hj
          interval_cases j <;> simp at hpre }
  have h2 : IsOccurrencePartition [0, 0, 1, 2, 0, 1, 0] [0, 1, 0, 0, 1, 0]
      [[0, 1, 0], [0, 1, 0]] :=
    { nonempty := by decide
      flatten_eq := rfl
      occurs_or_single := fun Q hQ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl
        · exact Or.inl (occurs_iff.mpr ⟨4, by decide, by decide⟩)
        · exact Or.inl (occurs_iff.mpr ⟨4, by decide, by decide⟩)
      maximal := fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        intro hocc
        obtain ⟨j, hj, hpre⟩ := occurs_iff.mp hocc
        have : j < 7 := hj
        interval_cases j <;> simp at hpre }
  exact ⟨h1, h2, minPartitionSize_le h2⟩

/-- Worked tight-bound example from `main.tex:506`: for `T = "cababaa"` (`[2, 0, 1, 0, 1, 0, 0]`)
and `P = "abcaabb"` (`[0, 1, 2, 0, 0, 1, 1]`), `("ab", "c", "aa", "b", "b")` is a valid
occurrence partition, and inserting `'b'` (`1`) at index `4` via `editPartitionInsert` performs
exactly `4` concatenations and produces `("ab", "cabab", "b")`. -/
theorem four_concatenations_tight_example :
    let T : List ℕ := [2, 0, 1, 0, 1, 0, 0]
    let P : List ℕ := [0, 1, 2, 0, 0, 1, 1]
    let entries : List (List ℕ × (ℕ × ℕ)) :=
      [([0, 1], suffixRange T [0, 1]),
       ([2], suffixRange T [2]),
       ([0, 0], suffixRange T [0, 0]),
       ([1], suffixRange T [1]),
       ([1], suffixRange T [1])]
    IsRangePartition T P entries ∧
      (editPartitionInsert T entries 4 1).1.map Prod.fst = [[0, 1], [2, 0, 1, 0, 1], [1]] ∧
      (editPartitionInsert T entries 4 1).2 = 4 := by
  dsimp only
  set T : List ℕ := [2, 0, 1, 0, 1, 0, 0]
  have hpart : IsOccurrencePartition T [0, 1, 2, 0, 0, 1, 1]
      [[0, 1], [2], [0, 0], [1], [1]] :=
    { nonempty := by decide
      flatten_eq := rfl
      occurs_or_single := fun Q hQ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (occurs_iff.mpr ⟨1, by decide, by decide⟩)
        · exact Or.inl (occurs_iff.mpr ⟨0, by decide, by decide⟩)
        · exact Or.inl (occurs_iff.mpr ⟨5, by decide, by decide⟩)
        · exact Or.inl (occurs_iff.mpr ⟨2, by decide, by decide⟩)
        · exact Or.inl (occurs_iff.mpr ⟨2, by decide, by decide⟩)
      maximal := fun i hi => by
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
        rcases hcases with rfl | rfl | rfl | rfl <;>
        · intro hocc
          obtain ⟨j, hj, hpre⟩ := occurs_iff.mp hocc
          have : j < 7 := hj
          interval_cases j <;> simp [T] at hpre }
  have hRP : IsRangePartition T [0, 1, 2, 0, 0, 1, 1]
      [([0, 1], suffixRange T [0, 1]),
       ([2], suffixRange T [2]),
       ([0, 0], suffixRange T [0, 0]),
       ([1], suffixRange T [1]),
       ([1], suffixRange T [1])] :=
    ⟨hpart, fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl⟩
  have hOcc_ca : Occurs ([2] ++ [0]) T := occurs_iff.mpr ⟨0, by decide, by decide⟩
  have hOcc_ab : Occurs ([0] ++ [1]) T := occurs_iff.mpr ⟨1, by decide, by decide⟩
  have hOcc_cab : Occurs ([2, 0] ++ [1]) T := occurs_iff.mpr ⟨0, by decide, by decide⟩
  have hOcc_cabab : Occurs ([2, 0, 1] ++ [0, 1]) T := occurs_iff.mpr ⟨0, by decide, by decide⟩
  have hsr_00 : Occurs [0, 0] T := occurs_iff.mpr ⟨5, by decide, by decide⟩
  have hrem_suf : removeSuffixRange T (suffixRange T [0, 0]) 2 1 = suffixRange T [0] := by
    simpa using removeSuffixRange_eq T [0, 0] hsr_00 (k := 1) (by decide)
  have hrem_pre : removePrefixRange T (suffixRange T [0, 0]) 2 1 = suffixRange T [0] := by
    simpa using removePrefixRange_eq T [0, 0] hsr_00 (k := 1) (by decide)
  have hlt_ca : (suffixRange T [2, 0]).1 < (suffixRange T [2, 0]).2 :=
    (occurs_iff_suffixRange_lt T [2, 0]).mp hOcc_ca
  have hlt_ab : (suffixRange T [0, 1]).1 < (suffixRange T [0, 1]).2 :=
    (occurs_iff_suffixRange_lt T [0, 1]).mp hOcc_ab
  have hlt_cab : (suffixRange T [2, 0, 1]).1 < (suffixRange T [2, 0, 1]).2 :=
    (occurs_iff_suffixRange_lt T [2, 0, 1]).mp hOcc_cab
  have hlt_cabab : (suffixRange T [2, 0, 1, 0, 1]).1 < (suffixRange T [2, 0, 1, 0, 1]).2 :=
    (occurs_iff_suffixRange_lt T [2, 0, 1, 0, 1]).mp hOcc_cabab
  have hc1 : concatRangeFull T 1 1 (suffixRange T [2]) (suffixRange T [0]) =
      suffixRange T [2, 0] := concatRangeFull_eq_suffixRange T [2] [0]
  have hc2 : concatRangeFull T 1 1 (suffixRange T [0]) (suffixRange T [1]) =
      suffixRange T [0, 1] := concatRangeFull_eq_suffixRange T [0] [1]
  have hc3 : concatRangeFull T 2 1 (suffixRange T [2, 0]) (suffixRange T [1]) =
      suffixRange T [2, 0, 1] := concatRangeFull_eq_suffixRange T [2, 0] [1]
  have hc4 : concatRangeFull T 3 2 (suffixRange T [2, 0, 1]) (suffixRange T [0, 1]) =
      suffixRange T [2, 0, 1, 0, 1] := concatRangeFull_eq_suffixRange T [2, 0, 1] [0, 1]
  have hrun :
      editPartitionInsert T
        [([0, 1], suffixRange T [0, 1]),
         ([2], suffixRange T [2]),
         ([0, 0], suffixRange T [0, 0]),
         ([1], suffixRange T [1]),
         ([1], suffixRange T [1])] 4 1 =
      ([([0, 1], suffixRange T [0, 1]),
        ([2, 0, 1, 0, 1], suffixRange T [2, 0, 1, 0, 1]),
        ([1], suffixRange T [1])], 4) := by
    simp only [editPartitionInsert, splitRangePartition, splitPartitionAcc,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
      Nat.reduceEqDiff, ite_false, ite_true, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, hrem_suf, hrem_pre, joinPartitions,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      charSuffixRange_eq_suffixRange, hc1, hc2, hlt_ca, hlt_ab]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, hc3, hlt_cab, ite_true]
    simp only [Nat.reduceAdd, hc4, hlt_cabab, ite_true]
  refine ⟨hRP, ?_, ?_⟩
  · rw [hrun]; rfl
  · rw [hrun]

end Section4Examples

end Papers.arxiv_2506_11318

end
