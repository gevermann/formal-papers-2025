module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayaz Daraby, Asghar Rahimi, Hasan
   Haddadzadeh, "A New Class of Fuzzy Inner Products and Fuzzy Norms over Ordered Intervals",
   arXiv:2512.22253 (v1), https://arxiv.org/abs/2512.22253. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2512_22253.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ordered Intervals on the Real Line

Building on `orderedInterval`, `OrderedInterval`, `OrderedInterval.crisp`, and
`OrderedInterval.ge` from `Defs`, this module establishes the `[min a b, max a b]` and
`Set.uIcc` characterizations of ordered intervals `[a, b]_o`, the subset inclusion criterion,
properties of the partial order `⪰` on `O(ℝ)`, absolute value, scalar multiplication,
endpoint-pair arithmetic operations with additive-subtractive cancellation, a worked subtraction
example, and counterexamples showing why binary endpointwise arithmetic is well-defined on
endpoint pairs `(a, b) ∈ ℝ × ℝ` rather than on the set quotient `O(ℝ) ⊆ Set ℝ`.

## Main declarations

- `Papers.«arxiv-2512.22253».orderedInterval_eq_Icc_min_max`, `mem_orderedInterval_iff`,
  `orderedInterval_comm`, `orderedInterval_self`: `[a, b]_o = [min a b, max a b]` and basic
  membership/symmetry/crisp identities.
- `Papers.«arxiv-2512.22253».orderedInterval_eq_uIcc`: `[a, b]_o = Set.uIcc a b`.
- `Papers.«arxiv-2512.22253».orderedInterval_subset_iff`: characterization of `[a, b]_o ⊆ [c, d]_o`.
- `Papers.«arxiv-2512.22253».OrderedInterval.smul`: scalar multiplication `k [a, b]_o = [ka, kb]_o`.
- `Papers.«arxiv-2512.22253».OrderedInterval.ge_isPartialOrder`,
  `OrderedInterval.instPartialOrder`, `OrderedInterval.le_iff_ge`:
  partial order structure `[a, b]_o ⪰ [c, d]_o` on `O(ℝ)`.
- `Papers.«arxiv-2512.22253».endpointPairAdd_sub_cancel`: cancellation
  `([a, b]_o ⊕ [c, d]_o) ⊖ [c, d]_o = [a, b]_o` on ordered endpoint pairs.
- `Papers.«arxiv-2512.22253».example_endpointPairSub`: worked subtraction example
  `[3, 4]_o ⊖ [2, 10]_o = [1, -6]_o`.
- `Papers.«arxiv-2512.22253».orderedInterval_add_not_wellDefined`: counterexample showing `[0, 1]_o`
  and `[1, 0]_o` coincide as sets in `O(ℝ)` while `[0 + 0, 1 + 2]_o ≠ [1 + 0, 0 + 2]_o`.

## Source correspondence

- Section 1 (`ASLY.tex`, lines 99--103, 121): cancellation `(p ⊕ q) ⊖ q = p` on ordered endpoint
  pairs and scalar multiplication `k [a, b]_o = [k a, k b]_o`.
- Section 3 (`ASLY.tex`, lines 262--340): `\label{def:Orderedinterval}`,
  `\label{eq:Transformationintervalsorderedintervals}`, worked subtraction example,
  `\label{eq:Subsetsorderedintervals}`, and the partial order lemma on `O(ℝ)`.

## Formalization notes

- Definition 3.1 (`ASLY.tex`, lines 292--298) defines binary operations `⊕, ⊖, ⊙` on `O(ℝ)` via
  endpoint formulas `[a, b]_o ⊕ [c, d]_o = [a + c, b + d]_o`, etc. Because `[a, b]_o = [b, a]_o`
  as subsets of `ℝ`, these binary operations are well-defined on ordered endpoint pairs
  `(a, b) ∈ ℝ × ℝ` rather than on the set `O(ℝ) ⊆ Set ℝ` (see
  `orderedInterval_add_not_wellDefined`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22253

/-- Any ordered interval `[a, b]_o` equals the closed interval `[min a b, max a b]`. -/
@[simp]
theorem orderedInterval_eq_Icc_min_max (a b : ℝ) :
    orderedInterval a b = Set.Icc (min a b) (max a b) := by
  rw [orderedInterval_def]
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h]
  · have hlt : b < a := lt_of_not_ge h
    rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]

/-- Any ordered interval `[a, b]_o` coincides with Mathlib's unordered closed interval
`Set.uIcc a b`. -/
theorem orderedInterval_eq_uIcc (a b : ℝ) :
    orderedInterval a b = Set.uIcc a b := by
  rw [orderedInterval_eq_Icc_min_max]
  rfl

lemma mem_orderedInterval_iff (a b x : ℝ) :
    x ∈ orderedInterval a b ↔ min a b ≤ x ∧ x ≤ max a b := by
  rw [orderedInterval_eq_Icc_min_max, Set.mem_Icc]

/-- Symmetry of ordered intervals as subsets of `ℝ`: `[a, b]_o = [b, a]_o`. -/
lemma orderedInterval_comm (a b : ℝ) :
    orderedInterval a b = orderedInterval b a := by
  rw [orderedInterval_eq_Icc_min_max, orderedInterval_eq_Icc_min_max, min_comm, max_comm]

/-- A crisp interval `[a, a]_o = {a}`. -/
lemma orderedInterval_self (a : ℝ) :
    orderedInterval a a = {a} := by
  rw [orderedInterval_eq_Icc_min_max, min_self, max_self, Set.Icc_self]

/-- Characterization of inclusion between ordered intervals:
`[a, b]_o ⊆ [c, d]_o ↔ min d c ≤ min a b ∧ max a b ≤ max c d`. -/
theorem orderedInterval_subset_iff (a b c d : ℝ) :
    orderedInterval a b ⊆ orderedInterval c d ↔ min d c ≤ min a b ∧ max a b ≤ max c d := by
  rw [orderedInterval_eq_Icc_min_max, orderedInterval_eq_Icc_min_max, Set.Icc_subset_Icc_iff]
  · rw [min_comm d c]
  · exact min_le_max

namespace OrderedInterval

/-- Symmetry in `O(ℝ)`: `mkOfEndpoints a b = mkOfEndpoints b a`. -/
lemma mkOfEndpoints_comm (a b : ℝ) :
    mkOfEndpoints a b = mkOfEndpoints b a := by
  ext x
  simp only [mkOfEndpoints_carrier]
  rw [orderedInterval_comm]

@[simp]
lemma crisp_carrier (a : ℝ) :
    (crisp a).carrier = {a} := by
  simp [crisp, mkOfEndpoints_carrier]

/-- Absolute value of an ordered interval: `|[a, b]_o| = [|a|, |b|]_o`. -/
def abs (I : OrderedInterval) : OrderedInterval :=
  mkOfEndpoints |sInf I.carrier| |sSup I.carrier|

lemma abs_mkOfEndpoints (a b : ℝ) :
    abs (mkOfEndpoints a b) = mkOfEndpoints |a| |b| := by
  have hI : (mkOfEndpoints a b).carrier = Set.Icc (min a b) (max a b) := by
    rw [mkOfEndpoints_carrier, orderedInterval_eq_Icc_min_max]
  have hle : min a b ≤ max a b := min_le_max
  have hinf : sInf (mkOfEndpoints a b).carrier = min a b := by
    rw [hI, csInf_Icc hle]
  have hsup : sSup (mkOfEndpoints a b).carrier = max a b := by
    rw [hI, csSup_Icc hle]
  ext x
  simp only [abs, mkOfEndpoints_carrier, mem_orderedInterval_iff]
  rw [← mkOfEndpoints_carrier a b, hinf, hsup]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
  · rw [min_eq_right hba, max_eq_left hba, min_comm |b| |a|, max_comm |b| |a|]

/-- Scalar multiplication of an ordered interval: `k [a, b]_o = [k a, k b]_o`. -/
def smul (k : ℝ) (I : OrderedInterval) : OrderedInterval :=
  mkOfEndpoints (k * sInf I.carrier) (k * sSup I.carrier)

/-- Scalar multiplication is well-defined on `O(ℝ)`: for every `k, a, b ∈ ℝ`,
`k [a, b]_o = [k a, k b]_o`. -/
theorem smul_mkOfEndpoints (k a b : ℝ) :
    smul k (mkOfEndpoints a b) = mkOfEndpoints (k * a) (k * b) := by
  have hI : (mkOfEndpoints a b).carrier = Set.Icc (min a b) (max a b) := by
    rw [mkOfEndpoints_carrier, orderedInterval_eq_Icc_min_max]
  have hle : min a b ≤ max a b := min_le_max
  have hinf : sInf (mkOfEndpoints a b).carrier = min a b := by
    rw [hI, csInf_Icc hle]
  have hsup : sSup (mkOfEndpoints a b).carrier = max a b := by
    rw [hI, csSup_Icc hle]
  rw [smul, hinf, hsup]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
  · rw [min_eq_right hba, max_eq_left hba, mkOfEndpoints_comm]

@[simp]
lemma ge_mkOfEndpoints_iff (a b c d : ℝ) :
    ge (mkOfEndpoints a b) (mkOfEndpoints c d) ↔ min c d ≤ min a b ∧ max c d ≤ max a b := by
  have h1 : (mkOfEndpoints a b).carrier = Set.Icc (min a b) (max a b) := by
    rw [mkOfEndpoints_carrier, orderedInterval_eq_Icc_min_max]
  have h2 : (mkOfEndpoints c d).carrier = Set.Icc (min c d) (max c d) := by
    rw [mkOfEndpoints_carrier, orderedInterval_eq_Icc_min_max]
  rw [ge_def, h1, h2, csInf_Icc min_le_max, csInf_Icc min_le_max,
    csSup_Icc min_le_max, csSup_Icc min_le_max]

/-- The relation `ge` (`⪰`) is a partial order on `O(ℝ)`. -/
theorem ge_isPartialOrder : IsPartialOrder OrderedInterval ge where
  refl I := ⟨le_rfl, le_rfl⟩
  trans I J K hIJ hJK := ⟨le_trans hJK.1 hIJ.1, le_trans hJK.2 hIJ.2⟩
  antisymm I J hIJ hJI := by
    rcases I.exists_endpoints with ⟨a, b, ha⟩
    rcases J.exists_endpoints with ⟨c, d, hc⟩
    have hI : I = mkOfEndpoints a b := by ext x; simp [ha, mkOfEndpoints_carrier]
    have hJ : J = mkOfEndpoints c d := by ext x; simp [hc, mkOfEndpoints_carrier]
    subst hI hJ
    rw [ge_mkOfEndpoints_iff] at hIJ hJI
    ext x
    simp only [mkOfEndpoints_carrier, mem_orderedInterval_iff]
    have hmin : min a b = min c d := le_antisymm hJI.1 hIJ.1
    have hmax : max a b = max c d := le_antisymm hJI.2 hIJ.2
    rw [hmin, hmax]

instance instPartialOrder : PartialOrder OrderedInterval where
  le I J := ge J I
  le_refl I := ge_isPartialOrder.refl I
  le_trans I J K hIJ hJK := ge_isPartialOrder.trans K J I hJK hIJ
  le_antisymm I J hIJ hJI := ge_isPartialOrder.antisymm I J hJI hIJ

lemma le_iff_ge (I J : OrderedInterval) :
    I ≤ J ↔ ge J I :=
  Iff.rfl

/-- Non-degenerate witness for the partial order `ge` on `O(ℝ)`:
`[2, 5]_o ⪰ [1, 3]_o` and `[2, 5]_o ≠ [1, 3]_o`. -/
theorem ge_nondegenerate_witness :
    ge (mkOfEndpoints 2 5) (mkOfEndpoints 1 3) ∧ mkOfEndpoints 2 5 ≠ mkOfEndpoints 1 3 := by
  refine ⟨?_, ?_⟩
  · rw [ge_mkOfEndpoints_iff]
    norm_num
  · intro h
    have hmem : (5 : ℝ) ∈ (mkOfEndpoints 2 5).carrier := by
      simp [mkOfEndpoints_carrier]
    rw [h] at hmem
    simp [mkOfEndpoints_carrier] at hmem
    linarith

end OrderedInterval

/-- Endpoint-pair addition `(a, b) ⊕ (c, d) = (a + c, b + d)` on `ℝ × ℝ`. -/
def endpointPairAdd (p q : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + q.1, p.2 + q.2)

/-- Endpoint-pair subtraction `(a, b) ⊖ (c, d) = (a - c, b - d)` on `ℝ × ℝ`. -/
def endpointPairSub (p q : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - q.1, p.2 - q.2)

/-- Endpoint-pair multiplication `(a, b) ⊙ (c, d) = (a * c, b * d)` on `ℝ × ℝ`. -/
def endpointPairMul (p q : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * q.1, p.2 * q.2)

/-- Cancellation of endpoint-pair addition and subtraction:
`([a, b]_o ⊕ [c, d]_o) ⊖ [c, d]_o = [a, b]_o` on ordered endpoint pairs `(a, b), (c, d) ∈ ℝ × ℝ`.
-/
theorem endpointPairAdd_sub_cancel (p q : ℝ × ℝ) :
    endpointPairSub (endpointPairAdd p q) q = p := by
  ext <;> simp [endpointPairAdd, endpointPairSub]

/-- Worked subtraction example for endpoint pairs: for `A = [3, 4]_o` and `B = [2, 10]_o`,
`A ⊖ B = [1, -6]_o = [-6, 1]`. -/
theorem example_endpointPairSub :
    endpointPairSub (3, 4) (2, 10) = (1, -6) ∧
      orderedInterval (endpointPairSub (3, 4) (2, 10)).1
        (endpointPairSub (3, 4) (2, 10)).2 = Set.Icc (-6) 1 := by
  have hsub : endpointPairSub (3, 4) (2, 10) = (1, -6) := by
    simp only [endpointPairSub]
    norm_num
  refine ⟨hsub, ?_⟩
  rw [hsub, orderedInterval_eq_Icc_min_max]
  norm_num

/-- Counterexample showing that endpointwise binary addition `⊕` is not well-defined on the set
quotient `O(ℝ)`: `[0, 1]_o = [1, 0]_o` in `O(ℝ)`, whereas
`[0 + 0, 1 + 2]_o ≠ [1 + 0, 0 + 2]_o`. -/
theorem orderedInterval_add_not_wellDefined :
    OrderedInterval.mkOfEndpoints 0 1 = OrderedInterval.mkOfEndpoints 1 0 ∧
      OrderedInterval.mkOfEndpoints (endpointPairAdd (0, 1) (0, 2)).1
        (endpointPairAdd (0, 1) (0, 2)).2 ≠
      OrderedInterval.mkOfEndpoints (endpointPairAdd (1, 0) (0, 2)).1
        (endpointPairAdd (1, 0) (0, 2)).2 := by
  refine ⟨OrderedInterval.mkOfEndpoints_comm 0 1, ?_⟩
  intro h
  have hmem : (0 : ℝ) ∈ (OrderedInterval.mkOfEndpoints 0 3).carrier := by
    simp [OrderedInterval.mkOfEndpoints_carrier]
  have h' : OrderedInterval.mkOfEndpoints 0 3 = OrderedInterval.mkOfEndpoints 1 2 := by
    convert h using 2 <;> norm_num [endpointPairAdd]
  rw [h'] at hmem
  simp [OrderedInterval.mkOfEndpoints_carrier] at hmem
  linarith

/-- Counterexample showing that endpointwise binary subtraction `⊖` is not well-defined on `O(ℝ)`:
`[0, 1]_o = [1, 0]_o`, whereas `[0 - 0, 1 - 2]_o ≠ [1 - 0, 0 - 2]_o`. -/
theorem orderedInterval_sub_not_wellDefined :
    OrderedInterval.mkOfEndpoints 0 1 = OrderedInterval.mkOfEndpoints 1 0 ∧
      OrderedInterval.mkOfEndpoints (endpointPairSub (0, 1) (0, 2)).1
        (endpointPairSub (0, 1) (0, 2)).2 ≠
      OrderedInterval.mkOfEndpoints (endpointPairSub (1, 0) (0, 2)).1
        (endpointPairSub (1, 0) (0, 2)).2 := by
  refine ⟨OrderedInterval.mkOfEndpoints_comm 0 1, ?_⟩
  intro h
  have hmem : (-2 : ℝ) ∈ (OrderedInterval.mkOfEndpoints 1 (-2)).carrier := by
    simp [OrderedInterval.mkOfEndpoints_carrier]
  have h' : OrderedInterval.mkOfEndpoints 0 (-1) = OrderedInterval.mkOfEndpoints 1 (-2) := by
    convert h using 2 <;> norm_num [endpointPairSub]
  rw [← h'] at hmem
  simp [OrderedInterval.mkOfEndpoints_carrier] at hmem

/-- Counterexample showing that endpointwise binary multiplication `⊙` is not well-defined on
`O(ℝ)`: `[0, 1]_o = [1, 0]_o`, whereas `[0 * 1, 1 * 2]_o ≠ [1 * 1, 0 * 2]_o`. -/
theorem orderedInterval_mul_not_wellDefined :
    OrderedInterval.mkOfEndpoints 0 1 = OrderedInterval.mkOfEndpoints 1 0 ∧
      OrderedInterval.mkOfEndpoints (endpointPairMul (0, 1) (1, 2)).1
        (endpointPairMul (0, 1) (1, 2)).2 ≠
      OrderedInterval.mkOfEndpoints (endpointPairMul (1, 0) (1, 2)).1
        (endpointPairMul (1, 0) (1, 2)).2 := by
  refine ⟨OrderedInterval.mkOfEndpoints_comm 0 1, ?_⟩
  intro h
  have hmem : (2 : ℝ) ∈ (OrderedInterval.mkOfEndpoints 0 2).carrier := by
    simp [OrderedInterval.mkOfEndpoints_carrier]
  have h' : OrderedInterval.mkOfEndpoints 0 2 = OrderedInterval.mkOfEndpoints 1 0 := by
    convert h using 2 <;> norm_num [endpointPairMul]
  rw [h'] at hmem
  simp [OrderedInterval.mkOfEndpoints_carrier] at hmem

end Papers.arxiv_2512_22253
