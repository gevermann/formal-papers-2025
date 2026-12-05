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

public import Papers.arxiv_2503_13398.Basic
public import PaperLib.Computability.Complexity.ThreeSAT

/-!
# Section 2 Gadget DAG Construction and Acyclicity for IP Hardness

Constructs the polynomial-time 3-SAT-to-IP reduction graph $G^*_f$ and threshold $t$ of Section 2
(`thm:ip` at `main.tex:256-300`, illustrated in `figs/pic2.pdf`)
from De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`, "Deciding if a DAG
is Interesting is Hard"):

1. **IP-ready 3-SAT instances and occurrence indexing**: `IsIPReadyThreeSAT`, `ipVarOccCount`,
   `ipOccSlot`, `ipSlotOcc`, mutual-inverse bijection with clause literal slots, and the total
   occurrence count identity $\sum_{i=1}^n \ell_i = 3m$.
2. **Gadget vertex carrier and topological rank**: `IPVert`, explicit equivalence
   `ipVertEquivFin : IPVert Φ ≃ Fin (ipReductionGraph Φ).numVerts`, rank function `ipRank` taking
   values in `0..6`, and strict rank increment along every directed edge.
3. **Weighted gadget DAG and IP reduction instance**: `ipReductionGraph`, `ipReductionTarget`,
   `ipReduction`, acyclicity theorem `ipReductionGraph_isDAG`, and exact arc enumeration `ipAllArcs`
   partitioned into the 6 rank layers (`3m + 4m + 4m + 9m + 6m + 3m = 29m` arcs).

## Main declarations

- `Papers.arxiv_2503_13398.ipVarOccCount`, `Papers.arxiv_2503_13398.IsIPReadyThreeSAT`,
  `Papers.arxiv_2503_13398.sum_ipVarOccCount`
- `Papers.arxiv_2503_13398.IPVert`, `Papers.arxiv_2503_13398.ipVertEquivFin`,
  `Papers.arxiv_2503_13398.ipRank`
- `Papers.arxiv_2503_13398.ipReductionGraph`, `Papers.arxiv_2503_13398.ipReductionTarget`,
  `Papers.arxiv_2503_13398.ipReduction`, `Papers.arxiv_2503_13398.ipReductionGraph_isDAG`

## Source correspondence

- `main.tex` (`\label{thm:ip}`, lines 260–294, and
  `figs/pic2.pdf`): `IsIPReadyThreeSAT`, `ipVarOccCount`, `IPVert`, `ipReductionGraph`,
  `ipReductionTarget`, `ipReduction`, `ipReductionGraph_isDAG`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

/-! ### Section 1: Clause Literal Slots, Variable Occurrence Indexing, and `IsIPReadyThreeSAT` -/

/-- Access the `p`-th literal (`p ∈ {0, 1, 2}`) of a 3-SAT clause `c`. -/
def clauseLit {n : ℕ} (c : ThreeSATClause n) : Fin 3 → ThreeSATLiteral n
  | ⟨0, _⟩ => c.1
  | ⟨1, _⟩ => c.2.1
  | ⟨2, _⟩ => c.2.2

/-- Lexicographically ordered list of all `(clauseIndex, literalSlot)` pairs for `m` clauses. -/
def allSlots (m : ℕ) : List (Fin m × Fin 3) :=
  (List.finRange m).flatMap fun j ↦ (List.finRange 3).map fun p ↦ (j, p)

lemma allSlots_nodup (m : ℕ) : (allSlots m).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun j _ ↦ ?_, ?_⟩
  · exact (List.nodup_finRange 3).map fun a b h ↦ (Prod.mk.inj h).2
  · refine (List.nodup_finRange m).imp_of_mem fun {j₁} _ {j₂} _ hne ↦ ?_
    intro s hs₁ hs₂
    obtain ⟨p₁, _, rfl⟩ := List.mem_map.mp hs₁
    obtain ⟨p₂, _, heq⟩ := List.mem_map.mp hs₂
    exact hne (Prod.mk.inj heq).1.symm

lemma mem_allSlots {m : ℕ} (s : Fin m × Fin 3) : s ∈ allSlots m := by
  refine List.mem_flatMap.mpr ⟨s.1, List.mem_finRange s.1, ?_⟩
  exact List.mem_map.mpr ⟨s.2, List.mem_finRange s.2, rfl⟩

lemma allSlots_length (m : ℕ) : (allSlots m).length = 3 * m := by
  simp [allSlots, List.length_flatMap, Nat.mul_comm]

/-- The literal of `Φ` at `(clauseIndex, literalSlot)` pair `s`. -/
def slotLit (Φ : ThreeSATInstance) (s : Fin Φ.clauses.length × Fin 3) :
    ThreeSATLiteral Φ.numVars :=
  clauseLit (Φ.clauses[s.1]) s.2

/-- Ordered list of `(clauseIndex, literalSlot)` pairs where variable `i` appears in `Φ`. -/
def varSlots (Φ : ThreeSATInstance) (i : Fin Φ.numVars) : List (Fin Φ.clauses.length × Fin 3) :=
  (allSlots Φ.clauses.length).filter fun s ↦ (slotLit Φ s).1 == i

lemma varSlots_nodup (Φ : ThreeSATInstance) (i : Fin Φ.numVars) : (varSlots Φ i).Nodup :=
  (allSlots_nodup Φ.clauses.length).filter _

lemma mem_varSlots_iff {Φ : ThreeSATInstance} {i : Fin Φ.numVars}
    {s : Fin Φ.clauses.length × Fin 3} :
    s ∈ varSlots Φ i ↔ (slotLit Φ s).1 = i := by
  simp [varSlots, mem_allSlots s]

/-- Number of literal occurrences $\ell_i$ of variable `i` in `Φ`. -/
def ipVarOccCount (Φ : ThreeSATInstance) (i : Fin Φ.numVars) : ℕ :=
  (varSlots Φ i).length

/-- The `(clauseIndex, literalSlot)` pair of the `r`-th occurrence of variable `i` in `Φ`. -/
def ipOccSlot (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)) :
    Fin Φ.clauses.length × Fin 3 :=
  (varSlots Φ i)[r]

lemma ipOccSlot_mem_varSlots (Φ : ThreeSATInstance) (i : Fin Φ.numVars)
    (r : Fin (ipVarOccCount Φ i)) :
    ipOccSlot Φ i r ∈ varSlots Φ i :=
  List.getElem_mem r.2

lemma ipOccSlot_var (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)) :
    (slotLit Φ (ipOccSlot Φ i r)).1 = i :=
  mem_varSlots_iff.mp (ipOccSlot_mem_varSlots Φ i r)

lemma ipOccSlot_injective (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    Function.Injective (ipOccSlot Φ i) := by
  intro r₁ r₂ h
  exact (List.nodup_iff_injective_getElem.mp (varSlots_nodup Φ i)) h

/-- Map a clause slot `(j, p)` to its variable `i` and occurrence index
`r : Fin (ipVarOccCount Φ i)`. -/
def ipSlotOcc (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (p : Fin 3) :
    Σ i : Fin Φ.numVars, Fin (ipVarOccCount Φ i) :=
  let i := (slotLit Φ (j, p)).1
  have hmem : (j, p) ∈ varSlots Φ i := mem_varSlots_iff.mpr rfl
  ⟨i, ⟨(varSlots Φ i).idxOf (j, p), List.idxOf_lt_length_iff.mpr hmem⟩⟩

@[simp]
lemma ipSlotOcc_fst (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (p : Fin 3) :
    (ipSlotOcc Φ j p).1 = (slotLit Φ (j, p)).1 := rfl

lemma ipOccSlot_ipSlotOcc (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (p : Fin 3) :
    ipOccSlot Φ (ipSlotOcc Φ j p).1 (ipSlotOcc Φ j p).2 = (j, p) := by
  dsimp only [ipOccSlot, ipSlotOcc]
  exact List.getElem_idxOf _

private lemma ipOccSlot_heq {Φ : ThreeSATInstance} {i₁ i₂ : Fin Φ.numVars}
    (hi : i₁ = i₂) {r₁ : Fin (ipVarOccCount Φ i₁)} {r₂ : Fin (ipVarOccCount Φ i₂)}
    (h : ipOccSlot Φ i₁ r₁ = ipOccSlot Φ i₂ r₂) : HEq r₁ r₂ := by
  subst hi
  exact heq_of_eq (ipOccSlot_injective Φ i₁ h)

@[simp]
lemma ipSlotOcc_ipOccSlot (Φ : ThreeSATInstance) (i : Fin Φ.numVars)
    (r : Fin (ipVarOccCount Φ i)) :
    ipSlotOcc Φ (ipOccSlot Φ i r).1 (ipOccSlot Φ i r).2 = ⟨i, r⟩ :=
  Sigma.ext (ipOccSlot_var Φ i r)
    (ipOccSlot_heq (ipOccSlot_var Φ i r) (ipOccSlot_ipSlotOcc Φ _ _))

private lemma sum_filter_eq_length {α : Type*} {n : ℕ} (f : α → Fin n) (L : List α) :
    ∑ i : Fin n, (L.filter fun x ↦ f x == i).length = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    have hsplit : (∑ i : Fin n, (if (f x == i) = true then x :: xs.filter (fun y ↦ f y == i)
        else xs.filter (fun y ↦ f y == i)).length) =
        (∑ i : Fin n, if f x = i then 1 else 0) +
          ∑ i : Fin n, (xs.filter fun y ↦ f y == i).length := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : f x = i <;> simp [h, Nat.add_comm]
    rw [hsplit, Finset.sum_ite_eq Finset.univ (f x), ite_eq_left_iff.mpr (by simp),
      ih, Nat.add_comm]

/-- Total literal occurrences across all variables equals `3 * Φ.clauses.length`. -/
theorem sum_ipVarOccCount (Φ : ThreeSATInstance) :
    ∑ i : Fin Φ.numVars, ipVarOccCount Φ i = 3 * Φ.clauses.length := by
  simpa [ipVarOccCount, varSlots, allSlots_length] using
    sum_filter_eq_length (fun s ↦ (slotLit Φ s).1) (allSlots Φ.clauses.length)

/-- Normalization predicate on `Φ : ThreeSATInstance` required by the Section 2 IP reduction:
at least one variable, three pairwise distinct variables in every clause, and every variable
appearing in at least one clause. -/
def IsIPReadyThreeSAT (Φ : ThreeSATInstance) : Prop :=
  1 ≤ Φ.numVars ∧
    (∀ c ∈ Φ.clauses, c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1) ∧
    (∀ i : Fin Φ.numVars, 1 ≤ ipVarOccCount Φ i)

/-- Definitional unfolding of `IsIPReadyThreeSAT`. -/
lemma isIPReadyThreeSAT_def (Φ : ThreeSATInstance) :
    IsIPReadyThreeSAT Φ =
      (1 ≤ Φ.numVars ∧
        (∀ c ∈ Φ.clauses, c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1) ∧
        (∀ i : Fin Φ.numVars, 1 ≤ ipVarOccCount Φ i)) := rfl

/-- Characterization of `IsIPReadyThreeSAT`. -/
@[simp, grind =]
lemma isIPReadyThreeSAT_iff {Φ : ThreeSATInstance} :
    IsIPReadyThreeSAT Φ ↔
      1 ≤ Φ.numVars ∧
        (∀ c ∈ Φ.clauses, c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1) ∧
        (∀ i : Fin Φ.numVars, 1 ≤ ipVarOccCount Φ i) := Iff.rfl

/-- Every IP-ready 3-SAT instance has at least one clause. -/
theorem IsIPReadyThreeSAT.one_le_numClauses {Φ : ThreeSATInstance} (hΦ : IsIPReadyThreeSAT Φ) :
    1 ≤ Φ.clauses.length := by
  let i₀ : Fin Φ.numVars := ⟨0, hΦ.1⟩
  have h1 : 1 ≤ ipVarOccCount Φ i₀ := hΦ.2.2 i₀
  have hle : ipVarOccCount Φ i₀ ≤ ∑ i : Fin Φ.numVars, ipVarOccCount Φ i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have hsum := sum_ipVarOccCount Φ
  omega

/-- Distinct slots within the same clause of an IP-ready 3-SAT instance have distinct variables. -/
theorem IsIPReadyThreeSAT.slot_var_ne {Φ : ThreeSATInstance} (hΦ : IsIPReadyThreeSAT Φ)
    (j : Fin Φ.clauses.length) {p₁ p₂ : Fin 3} (hp : p₁ ≠ p₂) :
    (slotLit Φ (j, p₁)).1 ≠ (slotLit Φ (j, p₂)).1 := by
  have hc := hΦ.2.1 (Φ.clauses[j]) (List.getElem_mem j.2)
  fin_cases p₁ <;> fin_cases p₂ <;> simp_all [slotLit, clauseLit, Ne.symm]

/-! ### Section 2: Gadget Vertices, Adjacency, Topological Rank, and Reduction Instance -/

/-- Disjoint union of all vertices in the Section 2 IP reduction graph $G^*_f$. -/
inductive IPVert (Φ : ThreeSATInstance) where
  | s (i : Fin Φ.numVars)
  | t (i : Fin Φ.numVars)
  | t1 (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i))
  | t2 (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i))
  | v (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i))
  | y (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i))
  | ybar (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i))
  | u (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i))
  | z0 (j : Fin Φ.clauses.length)
  | z1 (j : Fin Φ.clauses.length)
  | z2 (j : Fin Φ.clauses.length)
  deriving DecidableEq

/-- Explicit equivalence between `IPVert Φ` and a finite sum-product carrier. -/
def ipVertEquivSum (Φ : ThreeSATInstance) :
    IPVert Φ ≃
      (Fin Φ.numVars ⊕ Fin Φ.numVars) ⊕
        ((Σ i : Fin Φ.numVars, Fin 6 × Fin (ipVarOccCount Φ i)) ⊕
          (Fin Φ.clauses.length × Fin 3)) where
  toFun
    | .s i => .inl (.inl i)
    | .t i => .inl (.inr i)
    | .t1 i r => .inr (.inl ⟨i, ⟨0, by decide⟩, r⟩)
    | .t2 i r => .inr (.inl ⟨i, ⟨1, by decide⟩, r⟩)
    | .v i r => .inr (.inl ⟨i, ⟨2, by decide⟩, r⟩)
    | .y i r => .inr (.inl ⟨i, ⟨3, by decide⟩, r⟩)
    | .ybar i r => .inr (.inl ⟨i, ⟨4, by decide⟩, r⟩)
    | .u i r => .inr (.inl ⟨i, ⟨5, by decide⟩, r⟩)
    | .z0 j => .inr (.inr (j, ⟨0, by decide⟩))
    | .z1 j => .inr (.inr (j, ⟨1, by decide⟩))
    | .z2 j => .inr (.inr (j, ⟨2, by decide⟩))
  invFun
    | .inl (.inl i) => .s i
    | .inl (.inr i) => .t i
    | .inr (.inl ⟨i, ⟨0, _⟩, r⟩) => .t1 i r
    | .inr (.inl ⟨i, ⟨1, _⟩, r⟩) => .t2 i r
    | .inr (.inl ⟨i, ⟨2, _⟩, r⟩) => .v i r
    | .inr (.inl ⟨i, ⟨3, _⟩, r⟩) => .y i r
    | .inr (.inl ⟨i, ⟨4, _⟩, r⟩) => .ybar i r
    | .inr (.inl ⟨i, ⟨5, _⟩, r⟩) => .u i r
    | .inr (.inr (j, ⟨0, _⟩)) => .z0 j
    | .inr (.inr (j, ⟨1, _⟩)) => .z1 j
    | .inr (.inr (j, ⟨2, _⟩)) => .z2 j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (i | i) | (⟨i, ⟨k, hk⟩, r⟩ | ⟨j, ⟨k, hk⟩⟩)
    · rfl
    · rfl
    · interval_cases k <;> rfl
    · interval_cases k <;> rfl

instance instFintypeIPVert (Φ : ThreeSATInstance) : Fintype (IPVert Φ) :=
  Fintype.ofEquiv _ (ipVertEquivSum Φ).symm

/-- Canonical list enumeration of all vertices in `IPVert Φ`. -/
def ipVertList (Φ : ThreeSATInstance) : List (IPVert Φ) :=
  (List.finRange Φ.numVars).map .s ++
  (List.finRange Φ.numVars).map .t ++
  ((List.finRange Φ.numVars).flatMap fun i ↦ (List.finRange (ipVarOccCount Φ i)).map (.t1 i)) ++
  ((List.finRange Φ.numVars).flatMap fun i ↦ (List.finRange (ipVarOccCount Φ i)).map (.t2 i)) ++
  ((List.finRange Φ.numVars).flatMap fun i ↦ (List.finRange (ipVarOccCount Φ i)).map (.v i)) ++
  ((List.finRange Φ.numVars).flatMap fun i ↦ (List.finRange (ipVarOccCount Φ i)).map (.y i)) ++
  ((List.finRange Φ.numVars).flatMap fun i ↦ (List.finRange (ipVarOccCount Φ i)).map (.ybar i)) ++
  ((List.finRange Φ.numVars).flatMap fun i ↦ (List.finRange (ipVarOccCount Φ i)).map (.u i)) ++
  (List.finRange Φ.clauses.length).map .z0 ++
  (List.finRange Φ.clauses.length).map .z1 ++
  (List.finRange Φ.clauses.length).map .z2

private lemma nodup_flatMap_varOcc {Φ : ThreeSATInstance}
    (ctor : (i : Fin Φ.numVars) → Fin (ipVarOccCount Φ i) → IPVert Φ)
    (hinj : ∀ {i₁ r₁ i₂ r₂}, ctor i₁ r₁ = ctor i₂ r₂ → i₁ = i₂ ∧ HEq r₁ r₂) :
    ((List.finRange Φ.numVars).flatMap fun i ↦
      (List.finRange (ipVarOccCount Φ i)).map (ctor i)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
  · exact (List.nodup_finRange _).map fun r₁ r₂ h ↦ eq_of_heq (hinj h).2
  · refine (List.nodup_finRange _).imp_of_mem fun {i₁} _ {i₂} _ hne x hx₁ hx₂ ↦ ?_
    obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨r₂, _, heq⟩ := List.mem_map.mp hx₂
    exact hne (hinj heq).1.symm

private def ipVertTag {Φ : ThreeSATInstance} : IPVert Φ → ℕ
  | .s _ => 0 | .t _ => 1 | .t1 _ _ => 2 | .t2 _ _ => 3 | .v _ _ => 4
  | .y _ _ => 5 | .ybar _ _ => 6 | .u _ _ => 7 | .z0 _ => 8 | .z1 _ => 9 | .z2 _ => 10

lemma ipVertList_nodup (Φ : ThreeSATInstance) : (ipVertList Φ).Nodup := by
  have h1 : ∀ (k : ℕ) (f : Fin Φ.numVars → IPVert Φ),
      (∀ i, ipVertTag (f i) = k) → Function.Injective f →
      ((List.finRange Φ.numVars).map f).Nodup ∧
        ∀ x ∈ (List.finRange Φ.numVars).map f, ipVertTag x = k := by
    intro k f hf hinj
    refine ⟨(List.nodup_finRange _).map hinj, fun x hx ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hf i
  have h2 : ∀ (k : ℕ) (f : Fin Φ.clauses.length → IPVert Φ),
      (∀ j, ipVertTag (f j) = k) → Function.Injective f →
      ((List.finRange Φ.clauses.length).map f).Nodup ∧
        ∀ x ∈ (List.finRange Φ.clauses.length).map f, ipVertTag x = k := by
    intro k f hf hinj
    refine ⟨(List.nodup_finRange _).map hinj, fun x hx ↦ ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact hf j
  have h3 : ∀ (k : ℕ) (ctor : (i : Fin Φ.numVars) → Fin (ipVarOccCount Φ i) → IPVert Φ),
      (∀ i r, ipVertTag (ctor i r) = k) →
      (∀ {i₁ r₁ i₂ r₂}, ctor i₁ r₁ = ctor i₂ r₂ → i₁ = i₂ ∧ HEq r₁ r₂) →
      ((List.finRange Φ.numVars).flatMap fun i ↦
        (List.finRange (ipVarOccCount Φ i)).map (ctor i)).Nodup ∧
      ∀ x ∈ ((List.finRange Φ.numVars).flatMap fun i ↦
        (List.finRange (ipVarOccCount Φ i)).map (ctor i)), ipVertTag x = k := by
    intro k ctor hf hinj
    refine ⟨nodup_flatMap_varOcc ctor hinj, fun x hx ↦ ?_⟩
    obtain ⟨i, _, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx'
    exact hf i r
  have mrg : ∀ {L₁ L₂ : List (IPVert Φ)} {S : Set ℕ},
      (L₁.Nodup ∧ ∀ x ∈ L₁, ipVertTag x ∈ S) →
      (L₂.Nodup ∧ ∀ x ∈ L₂, ipVertTag x ∉ S) →
      (L₁ ++ L₂).Nodup := by
    intro L₁ L₂ S ⟨nd1, ht1⟩ ⟨nd2, ht2⟩
    exact List.nodup_append.mpr ⟨nd1, nd2, fun x hx₁ y hy₂ hxy ↦ ht2 y hy₂ (hxy ▸ ht1 x hx₁)⟩
  have b0 := h1 0 .s (fun _ ↦ rfl) (fun _ _ h ↦ by injection h)
  have b1 := h1 1 .t (fun _ ↦ rfl) (fun _ _ h ↦ by injection h)
  have b2 := h3 2 .t1 (fun _ _ ↦ rfl) (fun h ↦ by injection h with h1 h2; exact ⟨h1, h2⟩)
  have b3 := h3 3 .t2 (fun _ _ ↦ rfl) (fun h ↦ by injection h with h1 h2; exact ⟨h1, h2⟩)
  have b4 := h3 4 .v (fun _ _ ↦ rfl) (fun h ↦ by injection h with h1 h2; exact ⟨h1, h2⟩)
  have b5 := h3 5 .y (fun _ _ ↦ rfl) (fun h ↦ by injection h with h1 h2; exact ⟨h1, h2⟩)
  have b6 := h3 6 .ybar (fun _ _ ↦ rfl) (fun h ↦ by injection h with h1 h2; exact ⟨h1, h2⟩)
  have b7 := h3 7 .u (fun _ _ ↦ rfl) (fun h ↦ by injection h with h1 h2; exact ⟨h1, h2⟩)
  have b8 := h2 8 .z0 (fun _ ↦ rfl) (fun _ _ h ↦ by injection h)
  have b9 := h2 9 .z1 (fun _ ↦ rfl) (fun _ _ h ↦ by injection h)
  have b10 := h2 10 .z2 (fun _ ↦ rfl) (fun _ _ h ↦ by injection h)
  dsimp only [ipVertList]
  refine mrg (S := {k | k ≤ 9})
    ⟨mrg (S := {k | k ≤ 8})
      ⟨mrg (S := {k | k ≤ 7})
        ⟨mrg (S := {k | k ≤ 6})
          ⟨mrg (S := {k | k ≤ 5})
            ⟨mrg (S := {k | k ≤ 4})
              ⟨mrg (S := {k | k ≤ 3})
                ⟨mrg (S := {k | k ≤ 2})
                  ⟨mrg (S := {k | k ≤ 1})
                    ⟨mrg (S := {k | k ≤ 0})
                      ⟨b0.1, fun x hx ↦ by simp [b0.2 x hx]⟩
                      ⟨b1.1, fun x hx ↦ by simp [b1.2 x hx]⟩,
                      fun x hx ↦ by
                        rcases List.mem_append.mp hx with h | h <;> simp [b0.2, b1.2, h]⟩
                    ⟨b2.1, fun x hx ↦ by simp [b2.2 x hx]⟩,
                    fun x hx ↦ by
                      simp only [List.mem_append] at hx
                      rcases hx with (h | h) | h <;> simp [b0.2, b1.2, b2.2, h]⟩
                  ⟨b3.1, fun x hx ↦ by simp [b3.2 x hx]⟩,
                  fun x hx ↦ by
                    simp only [List.mem_append] at hx
                    rcases hx with ((h | h) | h) | h <;> simp [b0.2, b1.2, b2.2, b3.2, h]⟩
                ⟨b4.1, fun x hx ↦ by simp [b4.2 x hx]⟩,
                fun x hx ↦ by
                  simp only [List.mem_append] at hx
                  rcases hx with (((h | h) | h) | h) | h <;>
                    simp [b0.2, b1.2, b2.2, b3.2, b4.2, h]⟩
              ⟨b5.1, fun x hx ↦ by simp [b5.2 x hx]⟩,
              fun x hx ↦ by
                simp only [List.mem_append] at hx
                rcases hx with ((((h | h) | h) | h) | h) | h <;>
                  simp [b0.2, b1.2, b2.2, b3.2, b4.2, b5.2, h]⟩
            ⟨b6.1, fun x hx ↦ by simp [b6.2 x hx]⟩,
            fun x hx ↦ by
              simp only [List.mem_append] at hx
              rcases hx with (((((h | h) | h) | h) | h) | h) | h <;>
                simp [b0.2, b1.2, b2.2, b3.2, b4.2, b5.2, b6.2, h]⟩
          ⟨b7.1, fun x hx ↦ by simp [b7.2 x hx]⟩,
          fun x hx ↦ by
            simp only [List.mem_append] at hx
            rcases hx with ((((((h | h) | h) | h) | h) | h) | h) | h <;>
              simp [b0.2, b1.2, b2.2, b3.2, b4.2, b5.2, b6.2, b7.2, h]⟩
        ⟨b8.1, fun x hx ↦ by simp [b8.2 x hx]⟩,
        fun x hx ↦ by
          simp only [List.mem_append] at hx
          rcases hx with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;>
            simp [b0.2, b1.2, b2.2, b3.2, b4.2, b5.2, b6.2, b7.2, b8.2, h]⟩
      ⟨b9.1, fun x hx ↦ by simp [b9.2 x hx]⟩,
      fun x hx ↦ by
        simp only [List.mem_append] at hx
        rcases hx with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
          simp [b0.2, b1.2, b2.2, b3.2, b4.2, b5.2, b6.2, b7.2, b8.2, b9.2, h]⟩
    ⟨b10.1, fun x hx ↦ by simp [b10.2 x hx]⟩

lemma mem_ipVertList (Φ : ThreeSATInstance) (x : IPVert Φ) : x ∈ ipVertList Φ := by
  cases x <;>
    simp [ipVertList]

lemma ipVertList_length (Φ : ThreeSATInstance) :
    (ipVertList Φ).length = Fintype.card (IPVert Φ) := by
  have huniv : (ipVertList Φ).toFinset = Finset.univ := by
    ext x; simp [mem_ipVertList]
  rw [← Finset.card_univ, ← huniv, List.toFinset_card_of_nodup (ipVertList_nodup Φ)]

/-- Canonical constructive equivalence `IPVert Φ ≃ Fin (Fintype.card (IPVert Φ))`. -/
def ipVertEquivFin (Φ : ThreeSATInstance) :
    IPVert Φ ≃ Fin (Fintype.card (IPVert Φ)) :=
  ((ipVertList_nodup Φ).getEquivOfForallMemList (ipVertList Φ) (mem_ipVertList Φ)).symm.trans
    (finCongr (ipVertList_length Φ))

lemma ipVertEquivFin_symm_apply (Φ : ThreeSATInstance) (k : Fin (Fintype.card (IPVert Φ))) :
    (ipVertEquivFin Φ).symm k = (ipVertList Φ)[k.1]'(by rw [ipVertList_length]; exact k.2) := rfl

/-- Directed adjacency relation on `IPVert Φ`. -/
def ipAdj (Φ : ThreeSATInstance) : IPVert Φ → IPVert Φ → Prop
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
  | _, _ => False

/-- Arc weight function on `IPVert Φ`: `29 * m` on type-T edges `(u_{i,r}, t_i)` and `1` elsewhere.
-/
def ipWeight (Φ : ThreeSATInstance) : IPVert Φ → IPVert Φ → ℕ
  | .u _ _, .t _ => 29 * Φ.clauses.length
  | _, _ => 1

/-- Topological rank (`0..6`) of each vertex in `IPVert Φ`. -/
def ipRank {Φ : ThreeSATInstance} : IPVert Φ → ℕ
  | .s _ => 0
  | .t1 _ _ => 1
  | .z0 _ => 1
  | .t2 _ _ => 2
  | .z1 _ => 2
  | .v _ _ => 3
  | .z2 _ => 3
  | .y _ _ => 4
  | .ybar _ _ => 4
  | .u _ _ => 5
  | .t _ => 6

lemma ipRank_le_six {Φ : ThreeSATInstance} (x : IPVert Φ) : ipRank x ≤ 6 := by
  cases x <;> simp [ipRank]

lemma ipRank_succ_of_ipAdj {Φ : ThreeSATInstance} {a b : IPVert Φ} (h : ipAdj Φ a b) :
    ipRank b = ipRank a + 1 := by
  cases a <;> cases b <;> simp [ipAdj] at h <;> rfl

lemma ipRank_lt_of_ipAdj {Φ : ThreeSATInstance} {a b : IPVert Φ} (h : ipAdj Φ a b) :
    ipRank a < ipRank b := by
  have := ipRank_succ_of_ipAdj h
  omega

/-- The Section 2 weighted gadget DAG $G^*_f$ on `Fin (Fintype.card (IPVert Φ))`. -/
noncomputable def ipReductionGraph (Φ : ThreeSATInstance) : WeightedFinDigraph where
  numVerts := Fintype.card (IPVert Φ)
  digraph :=
    { Adj := fun a b ↦
        ipAdj Φ ((ipVertEquivFin Φ).symm a) ((ipVertEquivFin Φ).symm b) }
  weight := fun a b ↦
    ipWeight Φ ((ipVertEquivFin Φ).symm a) ((ipVertEquivFin Φ).symm b)

/-- Threshold parameter $t = (2^5 \cdot 3^2 \cdot 5! \cdot (6!)^3)^m \cdot (7^{87})^{m^2}$ of
the Section 2 reduction. -/
def ipReductionTarget (Φ : ThreeSATInstance) : ℕ :=
  (2 ^ 5 * 3 ^ 2 * Nat.factorial 5 * (Nat.factorial 6) ^ 3) ^ Φ.clauses.length *
    (7 ^ 87) ^ (Φ.clauses.length * Φ.clauses.length)

lemma ipReductionTarget_pos (Φ : ThreeSATInstance) : 0 < ipReductionTarget Φ := by
  unfold ipReductionTarget
  positivity

/-- The Section 2 IP instance `(ipReductionGraph Φ, ipReductionTarget Φ)` produced from `Φ`. -/
noncomputable def ipReduction (Φ : ThreeSATInstance) : IPInstance :=
  ⟨ipReductionGraph Φ, ipReductionTarget Φ⟩

lemma ipReductionGraph_adj_iff {Φ : ThreeSATInstance} (a b : IPVert Φ) :
    (ipReductionGraph Φ).digraph.Adj (ipVertEquivFin Φ a) (ipVertEquivFin Φ b) ↔
      ipAdj Φ a b := by
  simp [ipReductionGraph]

lemma ipReductionGraph_weight_eq {Φ : ThreeSATInstance} (a b : IPVert Φ) :
    (ipReductionGraph Φ).weight (ipVertEquivFin Φ a) (ipVertEquivFin Φ b) =
      ipWeight Φ a b := by
  simp [ipReductionGraph]

/-- Acyclicity of `ipReductionGraph Φ` witnessed by the topological rank function `ipRank`. -/
theorem ipReductionGraph_isDAG (Φ : ThreeSATInstance) : (ipReductionGraph Φ).IsDAG := by
  rw [WeightedFinDigraph.isDAG_iff]
  intro u hu
  have hlt : ∀ x y : Fin (ipReductionGraph Φ).numVerts,
      Relation.TransGen (ipReductionGraph Φ).digraph.Adj x y →
        ipRank ((ipVertEquivFin Φ).symm x) < ipRank ((ipVertEquivFin Φ).symm y) := by
    intro x y hxy
    induction hxy with
    | single h => exact ipRank_lt_of_ipAdj h
    | tail _ h ih => exact lt_trans ih (ipRank_lt_of_ipAdj h)
  exact lt_irrefl _ (hlt u u hu)

/-! ### Section 3: Exact Enumeration of All `29m` Directed Arcs by Rank -/

/-- Ordered list of all `(i, r)` variable occurrence pairs in `Φ`. -/
def allOccPairs (Φ : ThreeSATInstance) : List (Σ i : Fin Φ.numVars, Fin (ipVarOccCount Φ i)) :=
  (List.finRange Φ.numVars).flatMap fun i ↦
    (List.finRange (ipVarOccCount Φ i)).map fun r ↦ ⟨i, r⟩

lemma allOccPairs_nodup (Φ : ThreeSATInstance) : (allOccPairs Φ).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
  · exact (List.nodup_finRange _).map fun r₁ r₂ h ↦
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
  · refine (List.nodup_finRange _).imp_of_mem fun {i₁} _ {i₂} _ hne ↦ ?_
    intro p hp₁ hp₂
    obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨r₂, _, heq⟩ := List.mem_map.mp hp₂
    exact hne (Sigma.mk.inj_iff.mp heq).1.symm

lemma mem_allOccPairs {Φ : ThreeSATInstance}
    (p : Σ i : Fin Φ.numVars, Fin (ipVarOccCount Φ i)) :
    p ∈ allOccPairs Φ := by
  refine List.mem_flatMap.mpr ⟨p.1, List.mem_finRange p.1, ?_⟩
  exact List.mem_map.mpr ⟨p.2, List.mem_finRange p.2, rfl⟩

lemma allOccPairs_length (Φ : ThreeSATInstance) :
    (allOccPairs Φ).length = 3 * Φ.clauses.length := by
  rw [allOccPairs, List.length_flatMap, ← Fin.sum_univ_def]
  simp only [List.length_map, List.length_finRange]
  exact sum_ipVarOccCount Φ

/-- Cyclic successor `r + 1 mod ℓ_i` in `Fin (ipVarOccCount Φ i)`. -/
def nextOcc {Φ : ThreeSATInstance} {i : Fin Φ.numVars} (r : Fin (ipVarOccCount Φ i)) :
    Fin (ipVarOccCount Φ i) :=
  ⟨(r.1 + 1) % ipVarOccCount Φ i, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos r).ne')⟩

lemma nextOcc_injective {Φ : ThreeSATInstance} (i : Fin Φ.numVars) :
    Function.Injective (nextOcc (Φ := Φ) (i := i)) := by
  intro r₁ r₂ h
  have heq : (r₁.1 + 1) % ipVarOccCount Φ i = (r₂.1 + 1) % ipVarOccCount Φ i := Fin.mk.inj h
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt r₁.2) with h1 | h1 <;>
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt r₂.2) with h2 | h2
  · exact Fin.ext (by omega)
  · rw [show r₁.1 + 1 = ipVarOccCount Φ i from h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq
    omega
  · rw [show r₂.1 + 1 = ipVarOccCount Φ i from h2, Nat.mod_self, Nat.mod_eq_of_lt h1] at heq
    omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
    exact Fin.ext (by omega)

/-- The `3m` arcs of `IPVert Φ` with tail at rank `0`. -/
def ipArcsRank0 (Φ : ThreeSATInstance) : List (IPVert Φ × IPVert Φ) :=
  (allOccPairs Φ).map fun p ↦ (.s p.1, .t1 p.1 p.2)

/-- The `4m` arcs of `IPVert Φ` with tail at rank `1`. -/
def ipArcsRank1 (Φ : ThreeSATInstance) : List (IPVert Φ × IPVert Φ) :=
  ((allOccPairs Φ).map fun p ↦ (.t1 p.1 p.2, .t2 p.1 p.2)) ++
    ((List.finRange Φ.clauses.length).map fun j ↦ (.z0 j, .z1 j))

/-- The `4m` arcs of `IPVert Φ` with tail at rank `2`. -/
def ipArcsRank2 (Φ : ThreeSATInstance) : List (IPVert Φ × IPVert Φ) :=
  ((allOccPairs Φ).map fun p ↦ (.t2 p.1 p.2, .v p.1 p.2)) ++
    ((List.finRange Φ.clauses.length).map fun j ↦ (.z1 j, .z2 j))

/-- The `9m` arcs of `IPVert Φ` with tail at rank `3`. -/
def ipArcsRank3 (Φ : ThreeSATInstance) : List (IPVert Φ × IPVert Φ) :=
  ((allOccPairs Φ).map fun p ↦ (.v p.1 p.2, .y p.1 p.2)) ++
    ((allOccPairs Φ).map fun p ↦ (.v p.1 p.2, .ybar p.1 p.2)) ++
    ((allOccPairs Φ).map fun p ↦
      (.z2 (ipOccSlot Φ p.1 p.2).1,
        if (slotLit Φ (ipOccSlot Φ p.1 p.2)).2 then .y p.1 p.2 else .ybar p.1 p.2))

/-- The `6m` type-U arcs of `IPVert Φ` with tail at rank `4`. -/
def ipArcsRank4 (Φ : ThreeSATInstance) : List (IPVert Φ × IPVert Φ) :=
  ((allOccPairs Φ).map fun p ↦ (.y p.1 p.2, .u p.1 p.2)) ++
    ((allOccPairs Φ).map fun p ↦ (.ybar p.1 p.2, .u p.1 (nextOcc p.2)))

/-- The `3m` type-T arcs of `IPVert Φ` with tail at rank `5`. -/
def ipArcsRank5 (Φ : ThreeSATInstance) : List (IPVert Φ × IPVert Φ) :=
  (allOccPairs Φ).map fun p ↦ (.u p.1 p.2, .t p.1)

/-- The arcs of `IPVert Φ` whose tail has topological rank `k : Fin 6`. -/
def ipArcsOfRank (Φ : ThreeSATInstance) : Fin 6 → List (IPVert Φ × IPVert Φ)
  | ⟨0, _⟩ => ipArcsRank0 Φ
  | ⟨1, _⟩ => ipArcsRank1 Φ
  | ⟨2, _⟩ => ipArcsRank2 Φ
  | ⟨3, _⟩ => ipArcsRank3 Φ
  | ⟨4, _⟩ => ipArcsRank4 Φ
  | ⟨5, _⟩ => ipArcsRank5 Φ

/-- Complete enumeration of all `29m` directed arcs of `IPVert Φ`. -/
def ipAllArcs (Φ : ThreeSATInstance) : List (IPVert Φ × IPVert Φ) :=
  (List.finRange 6).flatMap (ipArcsOfRank Φ)

lemma ipArcsRank0_length (Φ : ThreeSATInstance) :
    (ipArcsRank0 Φ).length = 3 * Φ.clauses.length := by
  simp [ipArcsRank0, allOccPairs_length]

lemma ipArcsRank1_length (Φ : ThreeSATInstance) :
    (ipArcsRank1 Φ).length = 4 * Φ.clauses.length := by
  simp [ipArcsRank1, allOccPairs_length]; omega

lemma ipArcsRank2_length (Φ : ThreeSATInstance) :
    (ipArcsRank2 Φ).length = 4 * Φ.clauses.length := by
  simp [ipArcsRank2, allOccPairs_length]; omega

lemma ipArcsRank3_length (Φ : ThreeSATInstance) :
    (ipArcsRank3 Φ).length = 9 * Φ.clauses.length := by
  simp [ipArcsRank3, allOccPairs_length]; omega

lemma ipArcsRank4_length (Φ : ThreeSATInstance) :
    (ipArcsRank4 Φ).length = 6 * Φ.clauses.length := by
  simp [ipArcsRank4, allOccPairs_length]; omega

lemma ipArcsRank5_length (Φ : ThreeSATInstance) :
    (ipArcsRank5 Φ).length = 3 * Φ.clauses.length := by
  simp [ipArcsRank5, allOccPairs_length]

lemma ipAllArcs_length (Φ : ThreeSATInstance) :
    (ipAllArcs Φ).length = 29 * Φ.clauses.length := by
  simp [ipAllArcs, List.finRange_succ, ipArcsOfRank, ipArcsRank0_length, ipArcsRank1_length,
    ipArcsRank2_length, ipArcsRank3_length, ipArcsRank4_length, ipArcsRank5_length]
  omega

lemma ipRank_of_mem_ipArcsOfRank {Φ : ThreeSATInstance} {k : Fin 6}
    {e : IPVert Φ × IPVert Φ} (he : e ∈ ipArcsOfRank Φ k) :
    ipRank e.1 = k.1 := by
  fin_cases k <;>
    simp only [ipArcsOfRank, ipArcsRank0, ipArcsRank1, ipArcsRank2, ipArcsRank3,
      ipArcsRank4, ipArcsRank5, List.mem_append, List.mem_map] at he
  · rcases he with ⟨p, _, rfl⟩; rfl
  · rcases he with ⟨p, _, rfl⟩ | ⟨j, _, rfl⟩ <;> rfl
  · rcases he with ⟨p, _, rfl⟩ | ⟨j, _, rfl⟩ <;> rfl
  · rcases he with (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩ <;> rfl
  · rcases he with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ <;> rfl
  · rcases he with ⟨p, _, rfl⟩; rfl

lemma ipArcsOfRank_nodup (Φ : ThreeSATInstance) (k : Fin 6) :
    (ipArcsOfRank Φ k).Nodup := by
  have hocc := allOccPairs_nodup Φ
  have hcl := List.nodup_finRange Φ.clauses.length
  fin_cases k
  · exact hocc.map fun a b h ↦ by
      cases a; cases b; simp only [Prod.mk.injEq, IPVert.s.injEq, IPVert.t1.injEq] at h
      rcases h with ⟨rfl, _, h2⟩; cases h2; rfl
  · refine List.nodup_append.mpr ⟨hocc.map fun a b h ↦ by
      cases a; cases b; simp only [Prod.mk.injEq, IPVert.t1.injEq] at h
      rcases h with ⟨⟨rfl, h2⟩, _⟩; cases h2; rfl,
      hcl.map fun a b h ↦ by simp only [Prod.mk.injEq, IPVert.z0.injEq] at h; exact h.1, ?_⟩
    intro x hx y hy; simp only [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; simp
  · refine List.nodup_append.mpr ⟨hocc.map fun a b h ↦ by
      cases a; cases b; simp only [Prod.mk.injEq, IPVert.t2.injEq] at h
      rcases h with ⟨⟨rfl, h2⟩, _⟩; cases h2; rfl,
      hcl.map fun a b h ↦ by simp only [Prod.mk.injEq, IPVert.z1.injEq] at h; exact h.1, ?_⟩
    intro x hx y hy; simp only [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; simp
  · have h3a : ((allOccPairs Φ).map fun p ↦ (IPVert.v p.1 p.2, IPVert.y p.1 p.2)).Nodup :=
      hocc.map fun a b h ↦ by
        cases a; cases b; simp only [Prod.mk.injEq, IPVert.v.injEq] at h
        rcases h with ⟨⟨rfl, h2⟩, _⟩; cases h2; rfl
    have h3b : ((allOccPairs Φ).map fun p ↦ (IPVert.v p.1 p.2, IPVert.ybar p.1 p.2)).Nodup :=
      hocc.map fun a b h ↦ by
        cases a; cases b; simp only [Prod.mk.injEq, IPVert.v.injEq] at h
        rcases h with ⟨⟨rfl, h2⟩, _⟩; cases h2; rfl
    have h3c : ((allOccPairs Φ).map fun p ↦
        (IPVert.z2 (ipOccSlot Φ p.1 p.2).1,
          if (slotLit Φ (ipOccSlot Φ p.1 p.2)).2 then IPVert.y p.1 p.2
          else IPVert.ybar p.1 p.2)).Nodup :=
      hocc.map fun a b h ↦ by
        cases a with | mk i₁ r₁ => cases b with | mk i₂ r₂ =>
        simp only [Prod.mk.injEq] at h
        split_ifs at h with hb₁ hb₂ hb₂
        · simp only [IPVert.y.injEq] at h; rcases h with ⟨_, rfl, h2⟩; cases h2; rfl
        · simp at h
        · simp at h
        · simp only [IPVert.ybar.injEq] at h; rcases h with ⟨_, rfl, h2⟩; cases h2; rfl
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h3a, h3b, ?_⟩, h3c, ?_⟩
    · intro x hx y hy; simp only [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; simp
    · intro x hx y hy; simp only [List.mem_append, List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        rcases hy with ⟨_, _, rfl⟩ <;> simp
  · refine List.nodup_append.mpr ⟨hocc.map fun a b h ↦ by
      cases a; cases b; simp only [Prod.mk.injEq, IPVert.y.injEq] at h
      rcases h with ⟨⟨rfl, h2⟩, _⟩; cases h2; rfl,
      hocc.map fun a b h ↦ by
        cases a; cases b; simp only [Prod.mk.injEq, IPVert.ybar.injEq] at h
        rcases h with ⟨⟨rfl, h2⟩, _⟩; cases h2; rfl, ?_⟩
    intro x hx y hy; simp only [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; simp
  · exact hocc.map fun a b h ↦ by
      cases a; cases b; simp only [Prod.mk.injEq, IPVert.u.injEq] at h
      rcases h with ⟨⟨rfl, h2⟩, _⟩; cases h2; rfl

lemma ipAllArcs_nodup (Φ : ThreeSATInstance) : (ipAllArcs Φ).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun k _ ↦ ipArcsOfRank_nodup Φ k, ?_⟩
  refine (List.nodup_finRange 6).imp_of_mem fun {k₁} _ {k₂} _ hne ↦ ?_
  intro e he₁ he₂
  have h1 := ipRank_of_mem_ipArcsOfRank he₁
  have h2 := ipRank_of_mem_ipArcsOfRank he₂
  exact hne (Fin.ext (h1.symm.trans h2))

lemma mem_ipAllArcs_iff {Φ : ThreeSATInstance} (e : IPVert Φ × IPVert Φ) :
    e ∈ ipAllArcs Φ ↔ ipAdj Φ e.1 e.2 := by
  rcases e with ⟨a, b⟩
  simp only [ipAllArcs, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k <;>
      simp only [ipArcsOfRank, ipArcsRank0, ipArcsRank1, ipArcsRank2, ipArcsRank3,
        ipArcsRank4, ipArcsRank5, List.mem_append, List.mem_map] at hk
    · rcases hk with ⟨p, _, he⟩; cases he; simp [ipAdj]
    · rcases hk with ⟨p, _, he⟩ | ⟨j, _, he⟩ <;> [cases he; cases he] <;> simp [ipAdj]
    · rcases hk with ⟨p, _, he⟩ | ⟨j, _, he⟩ <;> [cases he; cases he] <;> simp [ipAdj]
    · rcases hk with (⟨p, _, he⟩ | ⟨p, _, he⟩) | ⟨p, _, he⟩
      · cases he; simp [ipAdj]
      · cases he; simp [ipAdj]
      · cases he; split_ifs with hb <;> simp [ipAdj, hb]
    · rcases hk with ⟨p, _, he⟩ | ⟨p, _, he⟩
      · cases he; simp [ipAdj]
      · cases he; simp [ipAdj, nextOcc]
    · rcases hk with ⟨p, _, he⟩; cases he; simp [ipAdj]
  · intro hadj
    cases a <;> cases b <;> simp only [ipAdj] at hadj
    · subst hadj
      exact ⟨⟨0, by decide⟩, by simp [ipArcsOfRank, ipArcsRank0, mem_allOccPairs]⟩
    · rcases hadj with ⟨rfl, hr⟩
      have hreq : _ = _ := Fin.ext hr; subst hreq
      exact ⟨⟨1, by decide⟩, by simp [ipArcsOfRank, ipArcsRank1, mem_allOccPairs]⟩
    · rcases hadj with ⟨rfl, hr⟩
      have hreq : _ = _ := Fin.ext hr; subst hreq
      exact ⟨⟨2, by decide⟩, by simp [ipArcsOfRank, ipArcsRank2, mem_allOccPairs]⟩
    · rcases hadj with ⟨rfl, hr⟩
      have hreq : _ = _ := Fin.ext hr; subst hreq
      exact ⟨⟨3, by decide⟩, by simp [ipArcsOfRank, ipArcsRank3, mem_allOccPairs]⟩
    · rcases hadj with ⟨rfl, hr⟩
      have hreq : _ = _ := Fin.ext hr; subst hreq
      exact ⟨⟨3, by decide⟩, by simp [ipArcsOfRank, ipArcsRank3, mem_allOccPairs]⟩
    · rcases hadj with ⟨rfl, hr⟩
      have hreq : _ = _ := Fin.ext hr; subst hreq
      exact ⟨⟨4, by decide⟩, by simp [ipArcsOfRank, ipArcsRank4, mem_allOccPairs]⟩
    · rcases hadj with ⟨rfl, hr⟩
      have hreq : _ = nextOcc _ := Fin.ext hr; subst hreq
      refine ⟨⟨4, by decide⟩, ?_⟩
      simp only [ipArcsOfRank, ipArcsRank4, List.mem_append, List.mem_map]
      exact Or.inr ⟨⟨_, _⟩, mem_allOccPairs _, rfl⟩
    · subst hadj
      exact ⟨⟨5, by decide⟩, by simp [ipArcsOfRank, ipArcsRank5, mem_allOccPairs]⟩
    · subst hadj
      exact ⟨⟨1, by decide⟩, by simp [ipArcsOfRank, ipArcsRank1, List.mem_finRange]⟩
    · subst hadj
      exact ⟨⟨2, by decide⟩, by simp [ipArcsOfRank, ipArcsRank2, List.mem_finRange]⟩
    · rcases hadj with ⟨rfl, hb⟩
      rename_i i r
      refine ⟨⟨3, by decide⟩, ?_⟩
      simp only [ipArcsOfRank, ipArcsRank3, List.mem_append, List.mem_map]
      exact Or.inr ⟨⟨i, r⟩, mem_allOccPairs _, by simp [hb]⟩
    · rcases hadj with ⟨rfl, hb⟩
      rename_i i r
      refine ⟨⟨3, by decide⟩, ?_⟩
      simp only [ipArcsOfRank, ipArcsRank3, List.mem_append, List.mem_map]
      exact Or.inr ⟨⟨i, r⟩, mem_allOccPairs _, by simp [hb]⟩

lemma ipWeight_eq_one_of_ipRank_lt_five {Φ : ThreeSATInstance} {a b : IPVert Φ}
    (hr : ipRank a < 5) : ipWeight Φ a b = 1 := by
  cases a <;> simp [ipRank] at hr <;> rfl

lemma ipReductionTarget_def (Φ : ThreeSATInstance) :
    ipReductionTarget Φ =
      (2 ^ 5 * 3 ^ 2 * Nat.factorial 5 * (Nat.factorial 6) ^ 3) ^ Φ.clauses.length *
        (7 ^ 87) ^ (Φ.clauses.length * Φ.clauses.length) :=
  rfl

lemma ipAdj_apply {Φ : ThreeSATInstance} (a b : IPVert Φ) :
    ipAdj Φ a b =
      match a, b with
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
  cases a <;> cases b <;> rfl

@[simp] lemma ipRank_s {Φ : ThreeSATInstance} (i : Fin Φ.numVars) :
    ipRank (Φ := Φ) (.s i) = 0 := rfl
@[simp] lemma ipRank_t1 {Φ : ThreeSATInstance} (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)) :
    ipRank (Φ := Φ) (.t1 i r) = 1 := rfl
@[simp] lemma ipRank_z0 {Φ : ThreeSATInstance} (j : Fin Φ.clauses.length) :
    ipRank (Φ := Φ) (.z0 j) = 1 := rfl
@[simp] lemma ipRank_t2 {Φ : ThreeSATInstance} (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)) :
    ipRank (Φ := Φ) (.t2 i r) = 2 := rfl
@[simp] lemma ipRank_z1 {Φ : ThreeSATInstance} (j : Fin Φ.clauses.length) :
    ipRank (Φ := Φ) (.z1 j) = 2 := rfl
@[simp] lemma ipRank_v {Φ : ThreeSATInstance} (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)) :
    ipRank (Φ := Φ) (.v i r) = 3 := rfl
@[simp] lemma ipRank_z2 {Φ : ThreeSATInstance} (j : Fin Φ.clauses.length) :
    ipRank (Φ := Φ) (.z2 j) = 3 := rfl
@[simp] lemma ipRank_y {Φ : ThreeSATInstance} (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)) :
    ipRank (Φ := Φ) (.y i r) = 4 := rfl
@[simp] lemma ipRank_ybar {Φ : ThreeSATInstance} (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)) :
    ipRank (Φ := Φ) (.ybar i r) = 4 := rfl
@[simp] lemma ipRank_u {Φ : ThreeSATInstance} (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)) :
    ipRank (Φ := Φ) (.u i r) = 5 := rfl
@[simp] lemma ipRank_t {Φ : ThreeSATInstance} (i : Fin Φ.numVars) :
    ipRank (Φ := Φ) (.t i) = 6 := rfl

lemma nextOcc_def {Φ : ThreeSATInstance} {i : Fin Φ.numVars} (r : Fin (ipVarOccCount Φ i)) :
    nextOcc r =
      ⟨(r.1 + 1) % ipVarOccCount Φ i, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos r).ne')⟩ :=
  rfl

lemma slotLit_def (Φ : ThreeSATInstance) (s : Fin Φ.clauses.length × Fin 3) :
    slotLit Φ s = clauseLit (Φ.clauses[s.1]) s.2 :=
  rfl

lemma clauseLit_apply {n : ℕ} (c : ThreeSATClause n) (p : Fin 3) :
    clauseLit c p = match p with | ⟨0, _⟩ => c.1 | ⟨1, _⟩ => c.2.1 | ⟨2, _⟩ => c.2.2 := by
  fin_cases p <;> rfl

lemma ipWeight_apply (Φ : ThreeSATInstance) (a b : IPVert Φ) :
    ipWeight Φ a b = match a, b with | .u _ _, .t _ => 29 * Φ.clauses.length | _, _ => 1 :=
  rfl

lemma ipAllArcs_filter_counts (Φ : ThreeSATInstance) :
    ((ipAllArcs Φ).filter fun e ↦ decide (ipRank e.1 < 5)).length = 26 * Φ.clauses.length ∧
    ((ipAllArcs Φ).filter fun e ↦ decide (¬ ipRank e.1 < 5)).length = 3 * Φ.clauses.length ∧
    ((ipAllArcs Φ).filter fun e ↦ decide (ipRank e.1 = 0)).length = 3 * Φ.clauses.length := by
  refine ⟨by
    simp [ipAllArcs, List.finRange_succ, ipArcsOfRank, ipArcsRank0, ipArcsRank1, ipArcsRank2,
      ipArcsRank3, ipArcsRank4, ipArcsRank5, ipRank, List.filter_append, List.filter_map,
      Function.comp_def, allOccPairs_length]
    omega, by
    simp [ipAllArcs, List.finRange_succ, ipArcsOfRank, ipArcsRank0, ipArcsRank1, ipArcsRank2,
      ipArcsRank3, ipArcsRank4, ipArcsRank5, ipRank, List.filter_append, List.filter_map,
      Function.comp_def, allOccPairs_length], by
    simp [ipAllArcs, List.finRange_succ, ipArcsOfRank, ipArcsRank0, ipArcsRank1, ipArcsRank2,
      ipArcsRank3, ipArcsRank4, ipArcsRank5, ipRank, List.filter_append, List.filter_map,
      Function.comp_def, allOccPairs_length]⟩

lemma ipAllArcs_filter_rank4_count (Φ : ThreeSATInstance) :
    ((ipAllArcs Φ).filter fun e ↦ decide (ipRank e.1 = 4)).length = 6 * Φ.clauses.length := by
  simp [ipAllArcs, List.finRange_succ, ipArcsOfRank, ipArcsRank0, ipArcsRank1, ipArcsRank2,
    ipArcsRank3, ipArcsRank4, ipArcsRank5, ipRank, List.filter_append, List.filter_map,
    Function.comp_def, allOccPairs_length]
  omega

lemma ipAllArcs_filter_rank_counts (Φ : ThreeSATInstance) :
    ((ipAllArcs Φ).filter fun e ↦ decide (ipRank e.1 ≤ 1)).length = 7 * Φ.clauses.length ∧
    ((ipAllArcs Φ).filter fun e ↦ decide (ipRank e.1 ≤ 2)).length = 11 * Φ.clauses.length ∧
    ((ipAllArcs Φ).filter fun e ↦ decide (ipRank e.1 = 3 ∨ ipRank e.1 = 4)).length =
      15 * Φ.clauses.length := by
  refine ⟨by
    simp [ipAllArcs, List.finRange_succ, ipArcsOfRank, ipArcsRank0, ipArcsRank1, ipArcsRank2,
      ipArcsRank3, ipArcsRank4, ipArcsRank5, ipRank, List.filter_append, List.filter_map,
      Function.comp_def, allOccPairs_length]; omega, by
    simp [ipAllArcs, List.finRange_succ, ipArcsOfRank, ipArcsRank0, ipArcsRank1, ipArcsRank2,
      ipArcsRank3, ipArcsRank4, ipArcsRank5, ipRank, List.filter_append, List.filter_map,
      Function.comp_def, allOccPairs_length]; omega, by
    simp [ipAllArcs, List.finRange_succ, ipArcsOfRank, ipArcsRank0, ipArcsRank1, ipArcsRank2,
      ipArcsRank3, ipArcsRank4, ipArcsRank5, ipRank, List.filter_append, List.filter_map,
      Function.comp_def, allOccPairs_length]; omega⟩

end Papers.arxiv_2503_13398
