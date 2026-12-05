module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Bridoux, Christophe Crespelle, Thi
   Ha Duong Phan, Adrien Richard, "Dividing sums of cycles in the semiring of functional
   digraphs", arXiv:2504.11943, https://arxiv.org/abs/2504.11943, DOI:
   https://doi.org/10.1007/s11047-026-10065-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11943.CycleSemiring

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Sparse Cycle Lists and Cost-Instrumented Operations

Canonical sparse list representation `CycleSum.CycleList` of elements of $\mathbb{S}$, round-trip
conversions with `CycleSum`, length bounds, and computable cost-instrumented primitives (`gcdCost`,
`lcmCost`, `minFacCost`, `cycleSizeCost`, `cycleSizeBoundedCost`, `cycleListEqCost`,
`cycleListMemSupportCost`, `cycleListInsertCost`, `cycleListAddCost`, `cycleListSubCost`,
`cycleListLeCost`, `cycleListMulCost`).

## Main declarations

- **Representation**: `CycleSum.CycleList`, `CycleSum.IsCanonCycleList`, `CycleSum.toCycleSum`,
  `CycleSum.ofCycleSum`, `CycleSum.isCanonCycleList_ofCycleSum`, `CycleSum.toCycleSum_ofCycleSum`,
  `CycleSum.ofCycleSum_toCycleSum`, `CycleSum.toCycleSum_injective_on_isCanonCycleList`,
  `CycleSum.coeff_toCycleSum`, `CycleSum.mem_support_toCycleSum_iff`, `CycleSum.size_toCycleSum`,
  `CycleSum.length_mul_succ_le_two_mul_size`, `CycleSum.length_sq_le_two_mul_size`,
  `CycleSum.length_le_sqrt_two_mul_size`, `CycleSum.toCycleSum_nil`, `CycleSum.toCycleSum_cons`.
- **Number theory**: `CycleSum.gcdCost`, `CycleSum.gcdCost_fst`, `CycleSum.gcdCost_snd_le`,
  `CycleSum.lcmCost`, `CycleSum.lcmCost_fst`, `CycleSum.lcmCost_snd_le`, `CycleSum.minFacCost`,
  `CycleSum.minFacCost_fst`, `CycleSum.minFacCost_snd_le`.
- **Operations**: `CycleSum.cycleSizeCost`, `CycleSum.cycleSizeBoundedCost`,
  `CycleSum.cycleListEqCost`, `CycleSum.cycleListMemSupportCost`, `CycleSum.cycleListInsertCost`,
  `CycleSum.cycleListAddCost`, `CycleSum.cycleListSubCost`, `CycleSum.cycleListLeCost`,
  `CycleSum.cycleListMulCost`, `CycleSum.cycleListMulCost_snd_le_of_mul_size_le`.

## Source correspondence

- `2026-01-07_div_R1.tex` (Sections 2–5, `lines 403-446`): sparse
  representation $A = \sum_{\ell \ge 1} A(\ell) C_\ell$ and polynomial-time arithmetic/list
  primitives.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_11943

namespace CycleSum

/-! ### Section 1: Canonical Sparse Cycle-List Representation -/

/-- Sparse list representation of a sum of cycles as `(length, multiplicity)` pairs. -/
abbrev CycleList : Type := List (ℕ × ℕ)

/-- Predicate stating that a `CycleList` has strictly increasing positive cycle lengths and
positive multiplicities. -/
def IsCanonCycleList (L : CycleList) : Prop :=
  L.IsChain (fun p q ↦ p.1 < q.1) ∧ ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2

theorem isCanonCycleList_def (L : CycleList) : IsCanonCycleList L =
    (L.IsChain (fun p q ↦ p.1 < q.1) ∧ ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2) := rfl

theorem isCanonCycleList_iff {L : CycleList} : IsCanonCycleList L ↔
    L.IsChain (fun p q ↦ p.1 < q.1) ∧ ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2 := Iff.rfl

/-- Decidability of `IsCanonCycleList`. -/
instance instDecidablePredIsCanonCycleList : DecidablePred IsCanonCycleList := fun L ↦
  inferInstanceAs (Decidable (L.IsChain (fun p q ↦ p.1 < q.1) ∧ ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2))

private def IsCanonFrom (prev : ℕ) (L : CycleList) : Prop :=
  L.IsChain (fun p q ↦ p.1 < q.1) ∧ ∀ p ∈ L, prev < p.1 ∧ 0 < p.2

private lemma isCanonFrom_mono {m n : ℕ} (hmn : m ≤ n) {L : CycleList} (hL : IsCanonFrom n L) :
    IsCanonFrom m L := ⟨hL.1, fun p hp ↦ ⟨lt_of_le_of_lt hmn (hL.2 p hp).1, (hL.2 p hp).2⟩⟩

private lemma isCanonFrom_cons {prev : ℕ} {p : ℕ × ℕ} {L : CycleList} :
    IsCanonFrom prev (p :: L) ↔ (prev < p.1 ∧ 0 < p.2) ∧ IsCanonFrom p.1 L := by
  constructor
  · rintro ⟨hc, hp⟩
    exact ⟨hp p List.mem_cons_self, hc.tail, fun q hq ↦
      ⟨(List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hc)).1 q hq,
        (hp q (List.mem_cons_of_mem p hq)).2⟩⟩
  · rintro ⟨⟨hpl, hpc⟩, hc, hp⟩
    refine ⟨List.isChain_cons.mpr ⟨fun q hq ↦ (hp q (List.mem_of_mem_head? hq)).1, hc⟩, ?_⟩
    intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hpl, hpc⟩
    · exact ⟨lt_trans hpl (hp q hq').1, (hp q hq').2⟩

@[simp] theorem isCanonCycleList_nil : IsCanonCycleList [] :=
  ⟨List.isChain_nil, fun _ h ↦ False.elim (List.not_mem_nil h)⟩

theorem isCanonCycleList_cons {p : ℕ × ℕ} {L : CycleList} : IsCanonCycleList (p :: L) ↔
    (0 < p.1 ∧ 0 < p.2) ∧ IsCanonCycleList L ∧ ∀ q ∈ L, p.1 < q.1 := by
  change IsCanonFrom 0 (p :: L) ↔ _; rw [isCanonFrom_cons]
  exact ⟨fun ⟨hp, hL⟩ ↦ ⟨hp, isCanonFrom_mono (Nat.zero_le p.1) hL, fun q hq ↦ (hL.2 q hq).1⟩,
    fun ⟨hp, hL, hgt⟩ ↦ ⟨hp, hL.1, fun q hq ↦ ⟨hgt q hq, (hL.2 q hq).2⟩⟩⟩

theorem IsCanonCycleList.pos_of_mem {L : CycleList} (hL : IsCanonCycleList L) {p : ℕ × ℕ}
    (hp : p ∈ L) : 0 < p.1 ∧ 0 < p.2 := hL.2 p hp

/-- Convert a `CycleList` into the corresponding `CycleSum`. -/
noncomputable def toCycleSum (L : CycleList) : CycleSum := (L.map fun p ↦ p.2 • cycle p.1).sum

theorem toCycleSum_def (L : CycleList) :
    toCycleSum L = (L.map fun p ↦ p.2 • cycle p.1).sum := rfl
@[simp] theorem toCycleSum_nil : toCycleSum [] = 0 := rfl
@[simp] theorem toCycleSum_cons (p : ℕ × ℕ) (L : CycleList) :
    toCycleSum (p :: L) = p.2 • cycle p.1 + toCycleSum L := rfl

/-- Convert a `CycleSum` into its canonical `CycleList`. -/
noncomputable def ofCycleSum (A : CycleSum) : CycleList :=
  (A.support.sort (· ≤ ·)).map fun l ↦ (l, A.coeff l)

theorem ofCycleSum_def (A : CycleSum) :
    ofCycleSum A = (A.support.sort (· ≤ ·)).map fun l ↦ (l, A.coeff l) := rfl

/-- `ofCycleSum A` is always a canonical cycle list. -/
theorem isCanonCycleList_ofCycleSum (A : CycleSum) : IsCanonCycleList (ofCycleSum A) := by
  rw [isCanonCycleList_iff, ofCycleSum_def]
  refine ⟨(List.isChain_map _).mpr A.support.sortedLT_sort.pairwise.isChain, fun p hmem ↦ ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hmem; rw [Finset.mem_sort] at hl
  exact ⟨pos_of_mem_support hl, mem_support_iff.mp hl⟩

/-- Round-trip property: `toCycleSum (ofCycleSum A) = A`. -/
@[simp] theorem toCycleSum_ofCycleSum (A : CycleSum) : toCycleSum (ofCycleSum A) = A := by
  classical
  have hcoeff : ∀ (s : Finset ℕ) (f : ℕ → CycleSum) (l : ℕ),
      (∑ i ∈ s, f i).coeff l = ∑ i ∈ s, (f i).coeff l := fun s f l ↦ by
    induction s using Finset.induction with
    | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hsum : toCycleSum (ofCycleSum A) = ∑ l ∈ A.support, A.coeff l • cycle l := by
    rw [toCycleSum_def, ofCycleSum_def, List.map_map]; dsimp only [Function.comp_def]
    rw [← Multiset.sum_coe]
    have hcoe : (↑((A.support.sort (· ≤ ·)).map fun l ↦ A.coeff l • cycle l) :
        Multiset CycleSum) = A.support.1.map fun l ↦ A.coeff l • cycle l := by
      rw [← Multiset.map_coe, Finset.sort_eq]
    rw [hcoe]; rfl
  rw [hsum]; apply ext_coeff; intro l hl; rw [hcoeff]
  by_cases hmem : l ∈ A.support
  · rw [Finset.sum_eq_single l (fun k _ hkl ↦ by rw [coeff_nsmul, coeff_cycle]; simp [hkl.symm])
      (fun h ↦ False.elim (h hmem)), coeff_nsmul, coeff_cycle_self (Nat.pos_of_ne_zero hl), mul_one]
  · rw [coeff_eq_zero_of_notMem_support hmem]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [coeff_nsmul, coeff_cycle]; simp [show l ≠ k from fun h ↦ hmem (h ▸ hk)]

/-- Cycle multiplicity of `toCycleSum L` at length `l`. -/
theorem coeff_toCycleSum (L : CycleList) (l : ℕ) :
    (toCycleSum L).coeff l = (L.map fun p ↦ if p.1 ≠ 0 ∧ l = p.1 then p.2 else 0).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [toCycleSum_cons, coeff_add, coeff_nsmul, coeff_cycle, ih, List.map_cons, List.sum_cons]
    split_ifs <;> simp

/-- Cycle multiplicity vanishes at lengths absent from `L`. -/
theorem coeff_toCycleSum_eq_zero {L : CycleList} {l : ℕ} (hl : ∀ p ∈ L, p.1 ≠ l) :
    (toCycleSum L).coeff l = 0 := by
  rw [coeff_toCycleSum]; refine List.sum_eq_zero_iff.mpr fun x hx ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  by_cases hcond : p.1 ≠ 0 ∧ l = p.1
  · exact False.elim (hl p hp hcond.2.symm)
  · simp [hcond]

private lemma mem_le_list_sum {a : ℕ} {L : List ℕ} (ha : a ∈ L) : a ≤ L.sum := by
  induction L with
  | nil => simp at ha
  | cons b t ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · simp
    · exact (ih ht).trans (by simp)

/-- In a canonical cycle list, `(l, c) ∈ L` implies `(toCycleSum L).coeff l = c`. -/
theorem IsCanonCycleList.coeff_toCycleSum_of_mem {L : CycleList} (hL : IsCanonCycleList L)
    {l c : ℕ} (hlc : (l, c) ∈ L) : (toCycleSum L).coeff l = c := by
  induction L with
  | nil => simp at hlc
  | cons p L ih =>
    obtain ⟨hp, hL', hgt⟩ := isCanonCycleList_cons.mp hL
    rcases List.mem_cons.mp hlc with rfl | hmem
    · rw [toCycleSum_cons, coeff_add, coeff_nsmul, coeff_cycle_self hp.1, mul_one,
        coeff_toCycleSum_eq_zero fun q hq ↦ (hgt q hq).ne', add_zero]
    · rw [toCycleSum_cons, coeff_add, coeff_nsmul, coeff_cycle]
      simp [(hgt (l, c) hmem).ne', ih hL' hmem]

/-- Membership characterization for `(toCycleSum L).support`. -/
theorem mem_support_toCycleSum_iff (L : CycleList) (l : ℕ) :
    l ∈ (toCycleSum L).support ↔ ∃ p ∈ L, p.1 = l ∧ 0 < p.1 ∧ 0 < p.2 := by
  rw [mem_support_iff, coeff_toCycleSum]; constructor
  · intro hpos
    have hex : ∃ x ∈ L.map (fun p ↦ if p.1 ≠ 0 ∧ l = p.1 then p.2 else 0), 0 < x := by
      by_contra hnone; push Not at hnone
      have h0 : (L.map fun p ↦ if p.1 ≠ 0 ∧ l = p.1 then p.2 else 0).sum = 0 :=
        List.sum_eq_zero_iff.mpr fun x hx ↦ Nat.eq_zero_of_le_zero (hnone x hx)
      omega
    obtain ⟨x, hx, hxpos⟩ := hex; obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hx
    split_ifs at hpx with hcond
    · exact ⟨p, hp, hcond.2.symm, Nat.pos_of_ne_zero hcond.1, hpx ▸ hxpos⟩
    · omega
  · rintro ⟨p, hp, rfl, hp1, hp2⟩
    exact lt_of_lt_of_le hp2 (mem_le_list_sum (List.mem_map.mpr ⟨p, hp, by simp [hp1.ne']⟩))

theorem IsCanonCycleList.mem_support_toCycleSum_iff {L : CycleList} (hL : IsCanonCycleList L)
    {l : ℕ} : l ∈ (toCycleSum L).support ↔ ∃ c, (l, c) ∈ L := by
  rw [CycleSum.mem_support_toCycleSum_iff]
  exact ⟨fun ⟨⟨_, c⟩, h, rfl, _, _⟩ ↦ ⟨c, h⟩,
    fun ⟨c, h⟩ ↦ ⟨(l, c), h, rfl, (hL.pos_of_mem h).1, (hL.pos_of_mem h).2⟩⟩

private lemma eq_of_isChain_lt_of_mem_iff {L₁ L₂ : CycleList}
    (h₁ : L₁.IsChain (fun p q ↦ p.1 < q.1)) (h₂ : L₂.IsChain (fun p q ↦ p.1 < q.1))
    (hmem : ∀ p, p ∈ L₁ ↔ p ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons q _ => exact False.elim ((hmem q).mpr List.mem_cons_self |> List.not_mem_nil)
  | cons p L₁' ih =>
    cases L₂ with
    | nil => exact False.elim ((hmem p).mp List.mem_cons_self |> List.not_mem_nil)
    | cons q L₂' =>
      have hpq : p = q := by
        rcases List.mem_cons.mp ((hmem p).mp List.mem_cons_self) with rfl | hp2; · rfl
        rcases List.mem_cons.mp ((hmem q).mpr List.mem_cons_self) with rfl | hq1; · rfl
        have h1 := h₁.rel_cons hq1; have h2 := h₂.rel_cons hp2; omega
      subst hpq; congr 1; refine ih h₁.tail h₂.tail fun r ↦ ?_
      by_cases hrp : r = p
      · subst hrp; exact ⟨fun h ↦ False.elim (lt_irrefl r.1 (h₁.rel_cons h)),
          fun h ↦ False.elim (lt_irrefl r.1 (h₂.rel_cons h))⟩
      · have hiff := hmem r; simp only [List.mem_cons, hrp, false_or] at hiff; exact hiff

/-- Round-trip property on canonical lists: `ofCycleSum (toCycleSum L) = L`. -/
theorem ofCycleSum_toCycleSum {L : CycleList} (hL : IsCanonCycleList L) :
    ofCycleSum (toCycleSum L) = L := by
  refine eq_of_isChain_lt_of_mem_iff (isCanonCycleList_ofCycleSum (toCycleSum L)).1 hL.1 fun p ↦ ?_
  rw [ofCycleSum_def, List.mem_map]; constructor
  · rintro ⟨l, hl, rfl⟩; rw [Finset.mem_sort] at hl
    obtain ⟨c, hmem⟩ := hL.mem_support_toCycleSum_iff.mp hl; rwa [hL.coeff_toCycleSum_of_mem hmem]
  · intro hp
    refine ⟨p.1, (Finset.mem_sort (· ≤ ·)).mpr (hL.mem_support_toCycleSum_iff.mpr ⟨p.2, hp⟩), ?_⟩
    ext <;> simp [hL.coeff_toCycleSum_of_mem hp]

/-- Injectivity of `toCycleSum` on canonical cycle lists. -/
theorem toCycleSum_injective_on_isCanonCycleList {L₁ L₂ : CycleList}
    (h₁ : IsCanonCycleList L₁) (h₂ : IsCanonCycleList L₂) (h : toCycleSum L₁ = toCycleSum L₂) :
    L₁ = L₂ := by rw [← ofCycleSum_toCycleSum h₁, ← ofCycleSum_toCycleSum h₂, h]

/-- Vertex count of `toCycleSum L` equals the sum of `p.1 * p.2` over `L`. -/
theorem size_toCycleSum (L : CycleList) : (toCycleSum L).size = (L.map fun p ↦ p.1 * p.2).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [toCycleSum_cons, size.map_add, map_nsmul, smul_eq_mul, size_cycle, mul_comm p.2 p.1, ih,
      List.map_cons, List.sum_cons]

private lemma size_toCycleSum_cons (p : ℕ × ℕ) (L : CycleList) :
    (toCycleSum (p :: L)).size = p.1 * p.2 + (toCycleSum L).size := by
  rw [size_toCycleSum, List.map_cons, List.sum_cons, ← size_toCycleSum]

private lemma length_bound_from {m : ℕ} {L : CycleList} (hL : IsCanonFrom m L) :
    2 * m * L.length + L.length * (L.length + 1) ≤ 2 * (toCycleSum L).size := by
  induction L generalizing m with
  | nil => simp
  | cons p L ih =>
    obtain ⟨⟨hm, hc⟩, hL'⟩ := isCanonFrom_cons.mp hL; have hih := ih hL'
    rw [List.length_cons, size_toCycleSum_cons]
    have hmp : m + 1 ≤ p.1 := hm; have hpc : p.1 ≤ p.1 * p.2 := Nat.le_mul_of_pos_right p.1 hc
    nlinarith only [hih, hmp, hpc]

/-- Triangular length bound: `L.length * (L.length + 1) ≤ 2 * (toCycleSum L).size`. -/
theorem length_mul_succ_le_two_mul_size {L : CycleList} (hL : IsCanonCycleList L) :
    L.length * (L.length + 1) ≤ 2 * (toCycleSum L).size := by simpa using length_bound_from hL

/-- Quadratic length bound: `L.length ^ 2 ≤ 2 * (toCycleSum L).size`. -/
theorem length_sq_le_two_mul_size {L : CycleList} (hL : IsCanonCycleList L) :
    L.length ^ 2 ≤ 2 * (toCycleSum L).size := by
  have h := length_mul_succ_le_two_mul_size hL; nlinarith only [h]

/-- Square-root length bound: `L.length ≤ Nat.sqrt (2 * (toCycleSum L).size)`. -/
theorem length_le_sqrt_two_mul_size {L : CycleList} (hL : IsCanonCycleList L) :
    L.length ≤ Nat.sqrt (2 * (toCycleSum L).size) :=
  Nat.le_sqrt.mpr (by simpa [sq] using length_sq_le_two_mul_size hL)

/-! ### Section 2: Computable Cost-Instrumented Number Theory Primitives -/

/-- Fuel-bounded structural Euclidean recursion used by `gcdCost`. -/
def gcdFuel : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, _ => (a, 1)
  | f + 1, a, b => if b = 0 then (a, 1) else let (g, c) := gcdFuel f b (a % b); (g, c + 1)

/-- Cost-instrumented Euclidean algorithm computing `(Nat.gcd a b, cost)`. -/
def gcdCost (a b : ℕ) : ℕ × ℕ := gcdFuel b a b

private lemma gcdFuel_eq_of_le {f₁ f₂ a b : ℕ} (h₁ : b ≤ f₁) (h₂ : b ≤ f₂) :
    gcdFuel f₁ a b = gcdFuel f₂ a b := by
  induction b using Nat.strong_induction_on generalizing f₁ f₂ a with
  | ind b ih =>
    rcases eq_or_ne b 0 with rfl | hb0; · cases f₁ <;> cases f₂ <;> simp [gcdFuel]
    cases f₁ with
    | zero => omega
    | succ k₁ =>
      cases f₂ with
      | zero => omega
      | succ k₂ =>
        have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
        have heq := ih (a % b) hlt (f₁ := k₁) (f₂ := k₂) (a := b)
          (Nat.le_of_lt_succ (hlt.trans_le h₁)) (Nat.le_of_lt_succ (hlt.trans_le h₂))
        simp [gcdFuel, hb0, heq]

private lemma gcdCost_pos {a b : ℕ} (hb : 0 < b) :
    gcdCost a b = let (g, c) := gcdCost b (a % b); (g, c + 1) := by
  cases b with
  | zero => omega
  | succ k =>
    rw [gcdCost]; simp only [gcdFuel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have heq := gcdFuel_eq_of_le (a := k + 1) (b := a % (k + 1))
      (Nat.le_of_lt_succ (Nat.mod_lt a (Nat.succ_pos k))) le_rfl
    change (let (g, c) := gcdFuel k (k + 1) (a % (k + 1)); (g, c + 1)) = _; rw [heq]; rfl

/-- Correctness of `gcdCost`. -/
theorem gcdCost_fst (a b : ℕ) : (gcdCost a b).1 = Nat.gcd a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rcases eq_or_ne b 0 with rfl | hb0; · simp [gcdCost, gcdFuel]
    rw [gcdCost_pos (Nat.pos_of_ne_zero hb0), ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero hb0)) b,
      Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]

private lemma gcdCost_snd_le_of_le {b a : ℕ} (hba : b ≤ a) :
    (gcdCost a b).2 ≤ 2 * Nat.log 2 (a + b + 1) + 2 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rcases eq_or_ne b 0 with rfl | hb0; · change 1 ≤ _; omega
    have hbpos : 0 < b := Nat.pos_of_ne_zero hb0; rw [gcdCost_pos hbpos]; dsimp only
    by_cases hr₁ : a % b = 0; · simp [hr₁, gcdCost, gcdFuel]
    have hr1_pos : 0 < a % b := Nat.pos_of_ne_zero hr₁
    have hr1_lt : a % b < b := Nat.mod_lt a hbpos; rw [gcdCost_pos hr1_pos]; dsimp only
    have hr2_lt : b % (a % b) < a % b := Nat.mod_lt b hr1_pos
    have hih := ih (b % (a % b)) (hr2_lt.trans hr1_lt) hr2_lt.le
    have hdiv_mul : a % b + b % (a % b) ≤ b := by
      have hdm := Nat.div_add_mod b (a % b)
      have hm : (a % b) * 1 ≤ (a % b) * (b / (a % b)) :=
        Nat.mul_le_mul_left _ (Nat.div_pos hr1_lt.le hr1_pos); omega
    have hba_lt : b < a := lt_of_le_of_ne hba fun heq ↦ by subst heq; simp at hr₁
    have hlog : Nat.log 2 (a % b + b % (a % b) + 1) + 1 ≤ Nat.log 2 (a + b + 1) := by
      rw [← Nat.log_mul_base (by decide : 1 < 2) (by omega)]; exact Nat.log_mono_right (by omega)
    omega

/-- Logarithmic step bound for `gcdCost`: `(gcdCost a b).2 ≤ 2 * Nat.log 2 (a + b + 1) + 3`. -/
theorem gcdCost_snd_le (a b : ℕ) : (gcdCost a b).2 ≤ 2 * Nat.log 2 (a + b + 1) + 3 := by
  by_cases hba : b ≤ a
  · exact (gcdCost_snd_le_of_le hba).trans (by omega)
  have hab : a < b := lt_of_not_ge hba
  rw [gcdCost_pos (by omega), Nat.mod_eq_of_lt hab]; dsimp only
  have h := gcdCost_snd_le_of_le hab.le; rw [Nat.add_comm b a] at h; omega

/-- Cost-instrumented least common multiple computing `(Nat.lcm a b, cost)`. -/
def lcmCost (a b : ℕ) : ℕ × ℕ := let (g, c) := gcdCost a b; (a / g * b, c + 2)

/-- Correctness of `lcmCost`. -/
theorem lcmCost_fst (a b : ℕ) : (lcmCost a b).1 = Nat.lcm a b := by
  simp only [lcmCost, gcdCost_fst]
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha))
  calc Nat.gcd a b * (a / Nat.gcd a b * b) = (Nat.gcd a b * (a / Nat.gcd a b)) * b := by ring
    _ = a * b := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
    _ = Nat.gcd a b * Nat.lcm a b := (Nat.gcd_mul_lcm a b).symm

/-- Exact step count of `lcmCost` relative to `gcdCost`. -/
theorem lcmCost_snd_eq (a b : ℕ) : (lcmCost a b).2 = (gcdCost a b).2 + 2 := rfl

/-- Logarithmic step bound for `lcmCost`: `(lcmCost a b).2 ≤ 2 * Nat.log 2 (a + b + 1) + 5`. -/
theorem lcmCost_snd_le (a b : ℕ) : (lcmCost a b).2 ≤ 2 * Nat.log 2 (a + b + 1) + 5 := by
  rw [lcmCost_snd_eq]; have := gcdCost_snd_le a b; omega

/-- Fuel-bounded structural trial-division recursion used by `minFacCost`. -/
def minFacAuxFuel : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, _ => (n, 1)
  | f + 1, n, k =>
    if n < k * k then (n, 1) else if n % k = 0 then (k, 1)
    else let (r, c) := minFacAuxFuel f n (k + 2); (r, c + 1)

/-- Cost-instrumented trial division computing `(n.minFac, cost)`. -/
def minFacCost (n : ℕ) : ℕ × ℕ :=
  if n % 2 = 0 then (2, 1) else let (r, c) := minFacAuxFuel (n + 1) n 3; (r, c + 1)

private lemma prime_of_lt_sq_of_nodvd {n k : ℕ} (hn : 2 ≤ n) (hlt : n < k * k)
    (hnodvd : ∀ d : ℕ, 2 ≤ d → d < k → ¬ d ∣ n) : n.Prime :=
  Nat.prime_def_le_sqrt.mpr ⟨hn, fun d hd2 hdsq hdn ↦ hnodvd d hd2
    (Nat.mul_self_lt_mul_self_iff.mp ((Nat.le_sqrt.mp hdsq).trans_lt hlt)) hdn⟩

private lemma minFacAuxFuel_fst_eq {n : ℕ} (hn3 : 3 ≤ n) (hn_odd : n % 2 ≠ 0) :
    ∀ f k : ℕ, n + 1 - k ≤ f → 3 ≤ k → k % 2 = 1 →
      (∀ d : ℕ, 2 ≤ d → d < k → ¬ d ∣ n) → (minFacAuxFuel f n k).1 = n.minFac := by
  intro f; induction f with
  | zero =>
    intro k hf hk3 _ hnodvd
    have hlt : n < k * k := by
      by_contra hle; have : k ≤ n := Nat.le_trans (Nat.le_mul_self k) (not_lt.mp hle); omega
    simp [minFacAuxFuel, (prime_of_lt_sq_of_nodvd (by omega) hlt hnodvd).minFac_eq]
  | succ f ih =>
    intro k hf hk3 hk_odd hnodvd; rw [minFacAuxFuel]; split_ifs with hlt hdvd
    · exact (prime_of_lt_sq_of_nodvd (by omega) hlt hnodvd).minFac_eq.symm
    · have hmf_ge : k ≤ n.minFac := by
        by_contra hlt_mf; exact hnodvd n.minFac (Nat.minFac_prime (by omega)).two_le
          (lt_of_not_ge hlt_mf) (Nat.minFac_dvd n)
      exact le_antisymm hmf_ge (Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdvd))
    · have hkn : k ≤ n := Nat.le_trans (Nat.le_mul_self k) (not_lt.mp hlt)
      refine ih (k + 2) (by omega) (by omega) (by omega) fun d hd2 hdk2 hdn ↦ ?_
      rcases lt_trichotomy d k with hdk | rfl | hdk
      · exact hnodvd d hd2 hdk hdn
      · exact hdvd (Nat.mod_eq_zero_of_dvd hdn)
      · have heq : d = k + 1 := by omega
        subst heq
        exact hn_odd (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨(k + 1) / 2, by omega⟩ hdn))

/-- Correctness of `minFacCost`. -/
theorem minFacCost_fst (n : ℕ) : (minFacCost n).1 = n.minFac := by
  rw [minFacCost]; split_ifs with h2
  · rcases eq_or_ne n 0 with rfl | hn0; · simp
    exact le_antisymm (Nat.minFac_le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h2))
      (Nat.minFac_prime (fun h1 ↦ by subst h1; omega)).two_le |>.symm
  · rcases le_or_gt n 2 with hn2 | hn3
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [minFacAuxFuel]
    · refine minFacAuxFuel_fst_eq hn3 h2 (n + 1) 3 (by omega) (le_refl 3) rfl ?_
      intro d hd2 hd3 hdn
      have hd2' : d = 2 := by omega
      subst hd2'
      exact h2 (Nat.mod_eq_zero_of_dvd hdn)

private lemma minFacAuxFuel_snd_le (n : ℕ) :
    ∀ m f k : ℕ, Nat.sqrt n + 2 - k = m → (minFacAuxFuel f n k).2 ≤ Nat.sqrt n + 2 - k + 1 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro f k hm; cases f with
    | zero => simp [minFacAuxFuel]
    | succ f =>
      rw [minFacAuxFuel]; split_ifs with hlt hdvd <;> dsimp only
      · omega
      · omega
      · have hk : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr (not_lt.mp hlt)
        have hsub := ih (Nat.sqrt n + 2 - (k + 2)) (by omega) f (k + 2) rfl; omega

/-- Trial-division step bound for `minFacCost`: `(minFacCost n).2 ≤ Nat.sqrt n + 3`. -/
theorem minFacCost_snd_le (n : ℕ) : (minFacCost n).2 ≤ Nat.sqrt n + 3 := by
  rw [minFacCost]; split_ifs <;> dsimp only
  · omega
  · have h := minFacAuxFuel_snd_le n (Nat.sqrt n + 2 - 3) (n + 1) 3 rfl; omega

/-! ### Section 3: Computable Cost-Instrumented `CycleList` Operations -/

/-- Cost-instrumented total vertex count of a `CycleList`. -/
def cycleSizeCost : CycleList → ℕ × ℕ
  | [] => (0, 1) | p :: L => let (s, c) := cycleSizeCost L; (p.1 * p.2 + s, c + 1)

/-- Correctness of `cycleSizeCost`. -/
theorem cycleSizeCost_fst (L : CycleList) : (cycleSizeCost L).1 = (toCycleSum L).size := by
  induction L with
  | nil => simp [cycleSizeCost]
  | cons p L ih => rw [cycleSizeCost]; dsimp only; rw [ih, size_toCycleSum_cons]

/-- Exact step count of `cycleSizeCost`: `L.length + 1`. -/
theorem cycleSizeCost_snd (L : CycleList) : (cycleSizeCost L).2 = L.length + 1 := by
  induction L with | nil => rfl | cons p L ih => simp [cycleSizeCost, ih]

/-- Recursive helper for `cycleSizeBoundedCost`. -/
def cycleSizeBoundedAux (prev acc limit : ℕ) : CycleList → Option ℕ × ℕ
  | [] => (some acc, 1)
  | (l, c) :: rest =>
    if prev < l ∧ 0 < c then
      if acc + l * c ≤ limit then
        let (res, cost) := cycleSizeBoundedAux l (acc + l * c) limit rest; (res, cost + 1)
      else (none, 1)
    else (none, 1)

/-- Cost-instrumented bounded vertex count verifying canonicity and `size ≤ limit`, aborting early
when the accumulated size exceeds `limit` or canonicity fails. -/
def cycleSizeBoundedCost (L : CycleList) (limit : ℕ) : Option ℕ × ℕ :=
  cycleSizeBoundedAux 0 0 limit L

private lemma cycleSizeBoundedAux_fst_eq (prev acc limit : ℕ) (hacc : acc ≤ limit)
    (L : CycleList) :
    (cycleSizeBoundedAux prev acc limit L).1 =
      @ite _ (IsCanonFrom prev L ∧ acc + (toCycleSum L).size ≤ limit)
        (Classical.propDecidable _) (some (acc + (toCycleSum L).size)) none := by
  classical
  induction L generalizing prev acc with
  | nil => simp [cycleSizeBoundedAux, hacc]; exact ⟨List.isChain_nil, fun _ h ↦ by simp at h⟩
  | cons p rest ih =>
    rcases p with ⟨l, c⟩; rw [cycleSizeBoundedAux]
    by_cases hp : prev < l ∧ 0 < c
    · rw [ite_eq_left hp]
      by_cases hlim : acc + l * c ≤ limit
      · rw [ite_eq_left hlim, ih l (acc + l * c) hlim, size_toCycleSum_cons]
        have hcanon : IsCanonFrom prev ((l, c) :: rest) ↔ IsCanonFrom l rest := by
          rw [isCanonFrom_cons]; exact and_iff_right hp
        simp [hcanon, Nat.add_assoc]
      · rw [ite_eq_right hlim, size_toCycleSum_cons]; dsimp only
        exact (ite_eq_right fun h ↦ hlim (by omega)).symm
    · rw [ite_eq_right hp]
      have hnot : ¬ IsCanonFrom prev ((l, c) :: rest) := by
        rw [isCanonFrom_cons]; exact fun h ↦ hp h.1
      exact (ite_eq_right fun h ↦ hnot h.1).symm

/-- Exact output characterization of `cycleSizeBoundedCost`. -/
theorem cycleSizeBoundedCost_fst_eq (L : CycleList) (limit : ℕ) :
    (cycleSizeBoundedCost L limit).1 =
      if IsCanonCycleList L ∧ (toCycleSum L).size ≤ limit
      then some (toCycleSum L).size else none := by
  classical
  simpa [cycleSizeBoundedCost, IsCanonCycleList, IsCanonFrom] using
    cycleSizeBoundedAux_fst_eq 0 0 limit (Nat.zero_le limit) L

theorem cycleSizeBoundedCost_fst_eq_some_iff (L : CycleList) (limit : ℕ) :
    (cycleSizeBoundedCost L limit).1 = some (toCycleSum L).size ↔
      IsCanonCycleList L ∧ (toCycleSum L).size ≤ limit := by
  rw [cycleSizeBoundedCost_fst_eq]; split_ifs with h <;> simp [h]

private lemma cycleSizeBoundedAux_snd_le (prev acc limit : ℕ) (L : CycleList) :
    (cycleSizeBoundedAux prev acc limit L).2 ≤ min L.length (limit - acc + 1) + 1 := by
  induction L generalizing prev acc with
  | nil => simp [cycleSizeBoundedAux]
  | cons p rest ih =>
    rcases p with ⟨l, c⟩; rw [cycleSizeBoundedAux]
    by_cases hp : prev < l ∧ 0 < c
    · rw [ite_eq_left hp]; dsimp only
      by_cases hlim : acc + l * c ≤ limit
      · rw [ite_eq_left hlim]; dsimp only
        have hlc : 1 ≤ l * c := Nat.mul_pos (Nat.zero_lt_of_lt hp.1) hp.2
        have hih := ih l (acc + l * c)
        have hmin : min rest.length (limit - (acc + l * c) + 1) ≤ min rest.length (limit - acc) :=
          min_le_min le_rfl (by omega)
        rw [List.length_cons]; omega
      · rw [ite_eq_right hlim]; simp
    · rw [ite_eq_right hp]; simp

/-- Early-abort step bound for `cycleSizeBoundedCost`: at most `min L.length (limit + 1) + 1`. -/
theorem cycleSizeBoundedCost_snd_le (L : CycleList) (limit : ℕ) :
    (cycleSizeBoundedCost L limit).2 ≤ min L.length (limit + 1) + 1 := by
  simpa [cycleSizeBoundedCost] using cycleSizeBoundedAux_snd_le 0 0 limit L

/-- Size-independent step bound for `cycleSizeBoundedCost`: at most `limit + 2`. -/
theorem cycleSizeBoundedCost_snd_le_add_two (L : CycleList) (limit : ℕ) :
    (cycleSizeBoundedCost L limit).2 ≤ limit + 2 :=
  (cycleSizeBoundedCost_snd_le L limit).trans (by omega)

/-- Cost-instrumented equality test on `CycleList`. -/
def cycleListEqCost : CycleList → CycleList → Bool × ℕ
  | [], [] => (true, 1)
  | [], _ :: _ => (false, 1)
  | _ :: _, [] => (false, 1)
  | (a, ca) :: A, (b, cb) :: B =>
    if a = b ∧ ca = cb then let (res, c) := cycleListEqCost A B; (res, c + 1) else (false, 1)

/-- Step bound for `cycleListEqCost`: at most `min A.length B.length + 1`. -/
theorem cycleListEqCost_snd_le (A B : CycleList) :
    (cycleListEqCost A B).2 ≤ min A.length B.length + 1 := by
  match A, B with
  | [], [] | [], _ :: _ | _ :: _, [] => simp [cycleListEqCost]
  | (a, ca) :: A', (b, cb) :: B' =>
    rw [cycleListEqCost]; split_ifs
    · dsimp only; have := cycleListEqCost_snd_le A' B'
      rw [List.length_cons, List.length_cons]; omega
    · simp

theorem cycleListEqCost_fst_eq_true_iff (A B : CycleList) :
    (cycleListEqCost A B).1 = true ↔ A = B := by
  match A, B with
  | [], [] | [], _ :: _ | _ :: _, [] => simp [cycleListEqCost]
  | (a, ca) :: A', (b, cb) :: B' =>
    rw [cycleListEqCost]; split_ifs with h
    · simp [cycleListEqCost_fst_eq_true_iff A' B', h.1, h.2]
    · simp [Prod.ext_iff, h]

/-- For canonical cycle lists, `cycleListEqCost A B` tests equality in `CycleSum`. -/
theorem cycleListEqCost_fst_eq_true_iff_toCycleSum {A B : CycleList}
    (hA : IsCanonCycleList A) (hB : IsCanonCycleList B) :
    (cycleListEqCost A B).1 = true ↔ toCycleSum A = toCycleSum B := by
  rw [cycleListEqCost_fst_eq_true_iff]
  exact ⟨fun h ↦ h ▸ rfl, toCycleSum_injective_on_isCanonCycleList hA hB⟩

/-- Cost-instrumented support membership test on a sorted `CycleList`. -/
def cycleListMemSupportCost (l : ℕ) : CycleList → Bool × ℕ
  | [] => (false, 1)
  | (a, _) :: L =>
    if l = a then (true, 1) else if l < a then (false, 1)
    else let (res, c) := cycleListMemSupportCost l L; (res, c + 1)

/-- Step bound for `cycleListMemSupportCost`: at most `L.length + 1`. -/
theorem cycleListMemSupportCost_snd_le (l : ℕ) (L : CycleList) :
    (cycleListMemSupportCost l L).2 ≤ L.length + 1 := by
  induction L with
  | nil => simp [cycleListMemSupportCost]
  | cons p L ih => rcases p with ⟨a, ca⟩; rw [cycleListMemSupportCost]; split_ifs <;> simp; omega

/-- For canonical `L`, `cycleListMemSupportCost l L` decides `l ∈ (toCycleSum L).support`. -/
theorem cycleListMemSupportCost_fst_eq_true_iff {l : ℕ} {L : CycleList} (hL : IsCanonCycleList L) :
    (cycleListMemSupportCost l L).1 = true ↔ l ∈ (toCycleSum L).support := by
  rw [hL.mem_support_toCycleSum_iff]
  induction L with
  | nil => simp [cycleListMemSupportCost]
  | cons p L ih =>
    rcases p with ⟨a, ca⟩; obtain ⟨_, hL', hgt⟩ := isCanonCycleList_cons.mp hL
    rw [cycleListMemSupportCost]; split_ifs with heq hlt
    · subst heq; exact iff_of_true rfl ⟨ca, List.mem_cons_self⟩
    · simp only [false_iff, not_exists]; intro c hc
      rcases List.mem_cons.mp hc with h1 | h2
      · cases h1; exact Nat.lt_irrefl l hlt
      · exact absurd (hgt (l, c) h2) (by dsimp; omega)
    · rw [ih hL']; constructor
      · exact fun ⟨c, hc⟩ ↦ ⟨c, List.mem_cons_of_mem _ hc⟩
      · rintro ⟨c, hc⟩; rcases List.mem_cons.mp hc with h1 | h2
        · cases h1; exact False.elim (heq rfl)
        · exact ⟨c, h2⟩

/-- Recursive helper for `cycleListInsertCost`. -/
def cycleListInsertAux (l c : ℕ) : CycleList → CycleList × ℕ
  | [] => ([(l, c)], 1)
  | (a, ca) :: L =>
    if l < a then ((l, c) :: (a, ca) :: L, 1) else if l = a then ((a, ca + c) :: L, 1)
    else let (L', cost) := cycleListInsertAux l c L; ((a, ca) :: L', cost + 1)

/-- Cost-instrumented sorted insertion/merging of `c • cycle l` into a `CycleList`. -/
def cycleListInsertCost (l c : ℕ) (L : CycleList) : CycleList × ℕ :=
  if l = 0 ∨ c = 0 then (L, 1) else cycleListInsertAux l c L

/-- Step bound for `cycleListInsertCost`: at most `L.length + 1`. -/
theorem cycleListInsertCost_snd_le (l c : ℕ) (L : CycleList) :
    (cycleListInsertCost l c L).2 ≤ L.length + 1 := by
  rw [cycleListInsertCost]; split_ifs; · simp
  induction L with
  | nil => simp [cycleListInsertAux]
  | cons p L ih => rcases p with ⟨a, ca⟩; rw [cycleListInsertAux]; split_ifs <;> simp; omega

/-- Output length bound for `cycleListInsertCost`: at most `L.length + 1`. -/
theorem cycleListInsertCost_length_le (l c : ℕ) (L : CycleList) :
    (cycleListInsertCost l c L).1.length ≤ L.length + 1 := by
  rw [cycleListInsertCost]; split_ifs; · simp
  induction L with
  | nil => simp [cycleListInsertAux]
  | cons p L ih => rcases p with ⟨a, ca⟩; rw [cycleListInsertAux]; split_ifs <;> simp; omega

private lemma isCanonFrom_cycleListInsertAux {prev l c : ℕ} (hl : prev < l) (hc : 0 < c)
    {L : CycleList} (hL : IsCanonFrom prev L) : IsCanonFrom prev (cycleListInsertAux l c L).1 := by
  induction L generalizing prev with
  | nil =>
    rw [cycleListInsertAux, isCanonFrom_cons]
    exact ⟨⟨hl, hc⟩, List.isChain_nil, fun _ h ↦ by simp at h⟩
  | cons p L ih =>
    rcases p with ⟨a, ca⟩; obtain ⟨⟨hpa, hca⟩, hL'⟩ := isCanonFrom_cons.mp hL
    rw [cycleListInsertAux]; split_ifs with hlt heq
    · rw [isCanonFrom_cons, isCanonFrom_cons]; exact ⟨⟨hl, hc⟩, ⟨hlt, hca⟩, hL'⟩
    · subst heq; rw [isCanonFrom_cons]; exact ⟨⟨hpa, Nat.add_pos_left hca c⟩, hL'⟩
    · rw [isCanonFrom_cons]; exact ⟨⟨hpa, hca⟩, ih (by omega) hL'⟩

/-- `cycleListInsertCost` preserves `IsCanonCycleList`. -/
theorem isCanonCycleList_cycleListInsertCost (l c : ℕ) {L : CycleList}
    (hL : IsCanonCycleList L) : IsCanonCycleList (cycleListInsertCost l c L).1 := by
  rw [cycleListInsertCost]; split_ifs with h0; · exact hL
  rw [not_or] at h0
  exact isCanonFrom_cycleListInsertAux (Nat.pos_of_ne_zero h0.1) (Nat.pos_of_ne_zero h0.2) hL

/-- Algebraic correctness of `cycleListInsertCost`. -/
theorem toCycleSum_cycleListInsertCost (l c : ℕ) (L : CycleList) :
    toCycleSum (cycleListInsertCost l c L).1 = toCycleSum L + c • cycle l := by
  rw [cycleListInsertCost]; split_ifs with h0
  · rcases h0 with rfl | rfl <;> simp
  · induction L with
    | nil => simp [cycleListInsertAux]
    | cons p L ih =>
      rcases p with ⟨a, ca⟩; rw [cycleListInsertAux]; split_ifs with hlt heq
      · simp only [toCycleSum_cons]; ac_rfl
      · subst heq; simp only [toCycleSum_cons, add_nsmul]; ac_rfl
      · simp only [toCycleSum_cons, ih]; ac_rfl

/-- Inner structural step for `cycleListAddCost`. -/
def cycleListAddStep (a ca : ℕ) (rest : CycleList)
    (goRest : CycleList → CycleList × ℕ) : CycleList → CycleList × ℕ
  | [] => ((a, ca) :: rest, 1)
  | (b, cb) :: B' =>
    if a < b then let (L, c) := goRest ((b, cb) :: B'); ((a, ca) :: L, c + 1)
    else if b < a then let (L, c) := cycleListAddStep a ca rest goRest B'; ((b, cb) :: L, c + 1)
    else let (L, c) := goRest B'; ((a, ca + cb) :: L, c + 1)

/-- Cost-instrumented sorted merge adding two `CycleList`s. -/
def cycleListAddCost : CycleList → CycleList → CycleList × ℕ
  | [], B => (B, 1)
  | (a, ca) :: A', B => cycleListAddStep a ca A' (cycleListAddCost A') B

private lemma cycleListAddStep_snd_le (a ca : ℕ) (rest : CycleList)
    (goRest : CycleList → CycleList × ℕ) (hgo : ∀ B, (goRest B).2 ≤ rest.length + B.length + 1) :
    ∀ B, (cycleListAddStep a ca rest goRest B).2 ≤ (rest.length + 1) + B.length + 1
  | [] => by simp [cycleListAddStep]
  | (b, cb) :: B' => by
    have ih := cycleListAddStep_snd_le a ca rest goRest hgo B'
    rw [cycleListAddStep]; split_ifs <;> dsimp only
    · have := hgo ((b, cb) :: B'); simp only [List.length_cons] at this ⊢; omega
    · simp only [List.length_cons] at ih ⊢; omega
    · have := hgo B'; simp only [List.length_cons]; omega

/-- Step bound for `cycleListAddCost`: at most `A.length + B.length + 1`. -/
theorem cycleListAddCost_snd_le (A B : CycleList) :
    (cycleListAddCost A B).2 ≤ A.length + B.length + 1 := by
  induction A generalizing B with
  | nil => simp [cycleListAddCost]
  | cons p A' ih => exact cycleListAddStep_snd_le p.1 p.2 A' (cycleListAddCost A') ih B

/-- `cycleListAddCost` preserves `IsCanonCycleList`. -/
theorem isCanonCycleList_cycleListAddCost {A B : CycleList}
    (hA : IsCanonCycleList A) (hB : IsCanonCycleList B) :
    IsCanonCycleList (cycleListAddCost A B).1 := by
  suffices h : ∀ prev A B, IsCanonFrom prev A → IsCanonFrom prev B →
      IsCanonFrom prev (cycleListAddCost A B).1 from h 0 A B hA hB
  intro prev A; induction A generalizing prev with
  | nil => intro B _ hB; simpa [cycleListAddCost] using hB
  | cons p A' ih =>
    rcases p with ⟨a, ca⟩; intro B hA' hB'; induction B generalizing prev with
    | nil => simpa [cycleListAddCost, cycleListAddStep] using hA'
    | cons q B' ihB =>
      rcases q with ⟨b, cb⟩; obtain ⟨⟨hpa, hca⟩, hA''⟩ := isCanonFrom_cons.mp hA'
      obtain ⟨⟨hpb, hcb⟩, hB''⟩ := isCanonFrom_cons.mp hB'; dsimp only at hA'' hB''
      rw [cycleListAddCost, cycleListAddStep]; split_ifs with hab hba
      · rw [isCanonFrom_cons]
        exact ⟨⟨hpa, hca⟩, ih a _ hA'' (isCanonFrom_cons.mpr ⟨⟨hab, hcb⟩, hB''⟩)⟩
      · rw [isCanonFrom_cons]
        exact ⟨⟨hpb, hcb⟩, ihB b (isCanonFrom_cons.mpr ⟨⟨hba, hca⟩, hA''⟩) hB''⟩
      · rcases (by omega : a = b) with rfl
        rw [isCanonFrom_cons]; exact ⟨⟨hpa, Nat.add_pos_left hca cb⟩, ih a B' hA'' hB''⟩

/-- Algebraic correctness of `cycleListAddCost`. -/
theorem toCycleSum_cycleListAddCost (A B : CycleList) :
    toCycleSum (cycleListAddCost A B).1 = toCycleSum A + toCycleSum B := by
  induction A generalizing B with
  | nil => simp [cycleListAddCost]
  | cons p A' ih =>
    rcases p with ⟨a, ca⟩; induction B with
    | nil => simp [cycleListAddCost, cycleListAddStep]
    | cons q B' ihB =>
      rcases q with ⟨b, cb⟩; rw [cycleListAddCost, cycleListAddStep]; split_ifs with hab hba
      · simp only [toCycleSum_cons, ih ((b, cb) :: B')]; ac_rfl
      · change toCycleSum ((b, cb) :: (cycleListAddCost ((a, ca) :: A') B').1) = _
        rw [toCycleSum_cons, ihB]; simp only [toCycleSum_cons]; ac_rfl
      · rcases (by omega : a = b) with rfl
        simp only [toCycleSum_cons, add_nsmul, ih B']; ac_rfl

/-- Inner structural step for `cycleListSubCost`. -/
def cycleListSubStep (a ca : ℕ) (goTail : CycleList → CycleList × ℕ) : CycleList → CycleList × ℕ
  | [] => ([], 1)
  | (b, cb) :: B' =>
    if a < b then let (L, c) := goTail ((b, cb) :: B'); (L, c + 1)
    else if b < a then let (L, c) := cycleListSubStep a ca goTail B'; ((b, cb) :: L, c + 1)
    else let (L, c) := goTail B'; if ca < cb then ((b, cb - ca) :: L, c + 1) else (L, c + 1)

/-- Cost-instrumented sorted subtraction computing `B - A` on canonical `CycleList`s. -/
def cycleListSubCost : CycleList → CycleList → CycleList × ℕ
  | [], B => (B, 1)
  | (a, ca) :: A', B => cycleListSubStep a ca (cycleListSubCost A') B

private lemma cycleListSubStep_snd_le (a ca : ℕ) (rest : CycleList)
    (goTail : CycleList → CycleList × ℕ) (hgo : ∀ B, (goTail B).2 ≤ rest.length + B.length + 1) :
    ∀ B, (cycleListSubStep a ca goTail B).2 ≤ (rest.length + 1) + B.length + 1
  | [] => by simp [cycleListSubStep]
  | (b, cb) :: B' => by
    have ih := cycleListSubStep_snd_le a ca rest goTail hgo B'
    rw [cycleListSubStep]; split_ifs <;> dsimp only
    · have := hgo ((b, cb) :: B'); simp only [List.length_cons] at this ⊢; omega
    · simp only [List.length_cons] at ih ⊢; omega
    · have := hgo B'; simp only [List.length_cons]; omega
    · have := hgo B'; simp only [List.length_cons]; omega

/-- Step bound for `cycleListSubCost`: at most `A.length + B.length + 1`. -/
theorem cycleListSubCost_snd_le (A B : CycleList) :
    (cycleListSubCost A B).2 ≤ A.length + B.length + 1 := by
  induction A generalizing B with
  | nil => simp [cycleListSubCost]
  | cons p A' ih => exact cycleListSubStep_snd_le p.1 p.2 A' (cycleListSubCost A') ih B

/-- `cycleListSubCost A B` preserves `IsCanonCycleList`. -/
theorem isCanonCycleList_cycleListSubCost (A : CycleList) {B : CycleList}
    (hB : IsCanonCycleList B) : IsCanonCycleList (cycleListSubCost A B).1 := by
  suffices h : ∀ prev A B, IsCanonFrom prev B → IsCanonFrom prev (cycleListSubCost A B).1 from
    h 0 A B hB
  intro prev A; induction A generalizing prev with
  | nil => intro B hB; simpa [cycleListSubCost] using hB
  | cons p A' ih =>
    rcases p with ⟨a, ca⟩; intro B hB'; induction B generalizing prev with
    | nil =>
      simpa [cycleListSubCost, cycleListSubStep] using ⟨List.isChain_nil, fun _ h ↦ by simp at h⟩
    | cons q B' ihB =>
      rcases q with ⟨b, cb⟩; obtain ⟨⟨hpb, hcb⟩, hB''⟩ := isCanonFrom_cons.mp hB'
      dsimp only at hB''; rw [cycleListSubCost, cycleListSubStep]; split_ifs with hab hba hca
      · exact ih prev _ hB'
      · rw [isCanonFrom_cons]; exact ⟨⟨hpb, hcb⟩, ihB b hB''⟩
      · rw [isCanonFrom_cons]; exact ⟨⟨hpb, Nat.sub_pos_of_lt hca⟩, ih b B' hB''⟩
      · exact isCanonFrom_mono hpb.le (ih b B' hB'')

private lemma coeff_cons_of_isCanonFrom {m : ℕ} {p : ℕ × ℕ} {L : CycleList}
    (hL : IsCanonFrom m (p :: L)) (l : ℕ) :
    (toCycleSum (p :: L)).coeff l = if l = p.1 then p.2 else (toCycleSum L).coeff l := by
  obtain ⟨⟨hmp, _⟩, hL'⟩ := isCanonFrom_cons.mp hL
  have hp0 : p.1 ≠ 0 := by omega
  have h0 : (toCycleSum L).coeff p.1 = 0 := coeff_toCycleSum_eq_zero fun q hq ↦ (hL'.2 q hq).1.ne'
  rw [toCycleSum_cons, coeff_add, coeff_nsmul, coeff_cycle]
  by_cases hlp : l = p.1 <;> simp [hlp, hp0, h0]

private lemma coeff_eq_zero_of_isCanonFrom {m : ℕ} {L : CycleList}
    (hL : IsCanonFrom m L) {l : ℕ} (hl : l ≤ m) : (toCycleSum L).coeff l = 0 :=
  coeff_toCycleSum_eq_zero fun p hp ↦ (lt_of_le_of_lt hl (hL.2 p hp).1).ne'

/-- Correctness of `cycleListSubCost`: `toCycleSum (cycleListSubCost A B).1 = toCycleSum B -
toCycleSum A` for canonical `A` and `B`. -/
theorem toCycleSum_cycleListSubCost {A B : CycleList}
    (hA : IsCanonCycleList A) (hB : IsCanonCycleList B) :
    toCycleSum (cycleListSubCost A B).1 = toCycleSum B - toCycleSum A := by
  suffices h : ∀ prev A B, IsCanonFrom prev A → IsCanonFrom prev B →
      toCycleSum (cycleListSubCost A B).1 = toCycleSum B - toCycleSum A from h 0 A B hA hB
  intro prev A; induction A generalizing prev with
  | nil => intros; simp [cycleListSubCost]
  | cons p A' ih =>
    rcases p with ⟨a, ca⟩; intro B hA' hB'; induction B generalizing prev with
    | nil => apply ext_coeff_all; intro l; simp [cycleListSubCost, cycleListSubStep, coeff_tsub]
    | cons q B' ihB =>
      rcases q with ⟨b, cb⟩; obtain ⟨⟨hpa, hca⟩, hA''⟩ := isCanonFrom_cons.mp hA'
      obtain ⟨⟨hpb, hcb⟩, hB''⟩ := isCanonFrom_cons.mp hB'; dsimp only at hA'' hB''
      rw [cycleListSubCost, cycleListSubStep]; split_ifs with hab hba hca_lt
      · rw [ih a _ hA'' (isCanonFrom_cons.mpr ⟨⟨hab, hcb⟩, hB''⟩)]; apply ext_coeff_all; intro l
        simp only [coeff_tsub, coeff_cons_of_isCanonFrom hA', coeff_cons_of_isCanonFrom hB']
        by_cases hla : l = a <;> simp [hla, hab.ne, coeff_eq_zero_of_isCanonFrom hA'' le_rfl,
          coeff_eq_zero_of_isCanonFrom hB'' hab.le]
      · change toCycleSum ((b, cb) :: (cycleListSubCost ((a, ca) :: A') B').1) = _
        rw [toCycleSum_cons, ihB b (isCanonFrom_cons.mpr ⟨⟨hba, hca⟩, hA''⟩) hB'']
        apply ext_coeff_all; intro l
        simp only [coeff_add, coeff_nsmul, coeff_cycle, coeff_tsub,
          coeff_cons_of_isCanonFrom hA', coeff_cons_of_isCanonFrom hB']
        by_cases hlb : l = b <;> simp [hlb, show b ≠ 0 by omega, hba.ne,
          coeff_eq_zero_of_isCanonFrom hA'' hba.le, coeff_eq_zero_of_isCanonFrom hB'' le_rfl]
      · rcases (by omega : a = b) with rfl; rw [toCycleSum_cons, ih a B' hA'' hB'']
        apply ext_coeff_all; intro l
        simp only [coeff_add, coeff_nsmul, coeff_cycle, coeff_tsub,
          coeff_cons_of_isCanonFrom hA', coeff_cons_of_isCanonFrom hB']
        by_cases hla : l = a <;> simp [hla, show a ≠ 0 by omega,
          coeff_eq_zero_of_isCanonFrom hA'' le_rfl, coeff_eq_zero_of_isCanonFrom hB'' le_rfl]
      · rcases (by omega : a = b) with rfl; rw [ih a B' hA'' hB'']
        apply ext_coeff_all; intro l
        simp only [coeff_tsub, coeff_cons_of_isCanonFrom hA', coeff_cons_of_isCanonFrom hB']
        by_cases hla : l = a <;> simp [hla, coeff_eq_zero_of_isCanonFrom hA'' le_rfl,
          coeff_eq_zero_of_isCanonFrom hB'' le_rfl]
        omega

/-- Inner structural step for `cycleListLeCost`. -/
def cycleListLeStep (a ca : ℕ) (goTail : CycleList → Bool × ℕ) : CycleList → Bool × ℕ
  | [] => (false, 1)
  | (b, cb) :: B' =>
    if a < b then (false, 1)
    else if b < a then let (res, cost) := cycleListLeStep a ca goTail B'; (res, cost + 1)
    else if ca ≤ cb then let (res, cost) := goTail B'; (res, cost + 1) else (false, 1)

/-- Cost-instrumented coefficientwise comparison `A ≤ B` on canonical `CycleList`s. -/
def cycleListLeCost : CycleList → CycleList → Bool × ℕ
  | [], _ => (true, 1)
  | (a, ca) :: A', B => cycleListLeStep a ca (cycleListLeCost A') B

private lemma cycleListLeStep_snd_le (a ca : ℕ) (rest : CycleList)
    (goTail : CycleList → Bool × ℕ) (hgo : ∀ B, (goTail B).2 ≤ rest.length + B.length + 1) :
    ∀ B, (cycleListLeStep a ca goTail B).2 ≤ (rest.length + 1) + B.length + 1
  | [] => by simp [cycleListLeStep]
  | (b, cb) :: B' => by
    have ih := cycleListLeStep_snd_le a ca rest goTail hgo B'
    rw [cycleListLeStep]; split_ifs
    · simp
    · dsimp only; simp only [List.length_cons] at ih ⊢; omega
    · dsimp only; have := hgo B'; simp only [List.length_cons]; omega
    · simp

/-- Step bound for `cycleListLeCost`: at most `A.length + B.length + 1`. -/
theorem cycleListLeCost_snd_le (A B : CycleList) :
    (cycleListLeCost A B).2 ≤ A.length + B.length + 1 := by
  induction A generalizing B with
  | nil => simp [cycleListLeCost]
  | cons p A' ih => exact cycleListLeStep_snd_le p.1 p.2 A' (cycleListLeCost A') ih B

/-- For canonical `A` and `B`, `cycleListLeCost A B` decides `toCycleSum A ≤ toCycleSum B`. -/
theorem cycleListLeCost_fst_eq_true_iff {A B : CycleList}
    (hA : IsCanonCycleList A) (hB : IsCanonCycleList B) :
    (cycleListLeCost A B).1 = true ↔ toCycleSum A ≤ toCycleSum B := by
  suffices h : ∀ prev A B, IsCanonFrom prev A → IsCanonFrom prev B →
      ((cycleListLeCost A B).1 = true ↔ toCycleSum A ≤ toCycleSum B) from h 0 A B hA hB
  intro prev A; induction A generalizing prev with
  | nil => intro B _ _; simp [cycleListLeCost, le_iff_coeff]
  | cons p A' ih =>
    rcases p with ⟨a, ca⟩; intro B hA' hB'; induction B generalizing prev with
    | nil =>
      obtain ⟨⟨_, _⟩, _⟩ := isCanonFrom_cons.mp hA'; rw [cycleListLeCost, cycleListLeStep]
      refine iff_of_false (by decide) fun hle ↦ ?_
      have hc := le_iff_coeff.mp hle a; rw [coeff_cons_of_isCanonFrom hA'] at hc; simp at hc; omega
    | cons q B' ihB =>
      rcases q with ⟨b, cb⟩; obtain ⟨⟨hpa, hca⟩, hA''⟩ := isCanonFrom_cons.mp hA'
      obtain ⟨⟨hpb, hcb⟩, hB''⟩ := isCanonFrom_cons.mp hB'; dsimp only at hA'' hB''
      rw [cycleListLeCost, cycleListLeStep]; split_ifs with hab hba hca_le
      · refine iff_of_false (by decide) fun hle ↦ ?_
        have hc := le_iff_coeff.mp hle a
        rw [coeff_cons_of_isCanonFrom hA', coeff_cons_of_isCanonFrom hB'] at hc
        simp [hab.ne, coeff_eq_zero_of_isCanonFrom hB'' hab.le] at hc; omega
      · change (cycleListLeCost ((a, ca) :: A') B').1 = true ↔ _
        rw [ihB b (isCanonFrom_cons.mpr ⟨⟨hba, hca⟩, hA''⟩) hB'', le_iff_coeff, le_iff_coeff]
        refine forall_congr' fun l ↦ ?_; rw [coeff_cons_of_isCanonFrom hB']
        by_cases hlb : l = b
        · subst hlb; rw [coeff_cons_of_isCanonFrom hA']
          simp [hba.ne, coeff_eq_zero_of_isCanonFrom hA'' hba.le]
        · simp [hlb]
      · rcases (by omega : a = b) with rfl
        rw [ih a B' hA'' hB'', le_iff_coeff, le_iff_coeff]
        refine forall_congr' fun l ↦ ?_
        rw [coeff_cons_of_isCanonFrom hA', coeff_cons_of_isCanonFrom hB']
        by_cases hla : l = a <;> simp [hla, hca_le, coeff_eq_zero_of_isCanonFrom hA'' le_rfl,
          coeff_eq_zero_of_isCanonFrom hB'' le_rfl]
      · rcases (by omega : a = b) with rfl
        refine iff_of_false (by decide) fun hle ↦ ?_
        have hc := le_iff_coeff.mp hle a
        rw [coeff_cons_of_isCanonFrom hA', coeff_cons_of_isCanonFrom hB'] at hc; simp at hc; omega

/-- Inner row loop for `cycleListMulCost`. -/
def cycleListMulRowCost (a ca : ℕ) : CycleList → CycleList → CycleList × ℕ
  | [], acc => (acc, 1)
  | (x, cx) :: X', acc =>
    let (m, c₁) := lcmCost a x; let (g, c₂) := gcdCost a x
    let (acc', c₃) := cycleListInsertCost m (g * ca * cx) acc
    let (res, c₄) := cycleListMulRowCost a ca X' acc'; (res, c₁ + c₂ + c₃ + c₄ + 1)

/-- Outer loop helper for `cycleListMulCost`. -/
def cycleListMulAux : CycleList → CycleList → CycleList × ℕ
  | [], _ => ([], 1)
  | (a, ca) :: A', X =>
    let (acc, c₁) := cycleListMulAux A' X
    let (res, c₂) := cycleListMulRowCost a ca X acc; (res, c₁ + c₂ + 1)

/-- Cost-instrumented multiplication of two `CycleList`s. -/
def cycleListMulCost (A X : CycleList) : CycleList × ℕ :=
  match A, X with | [], _ => ([], 1) | _, [] => ([], 1) | _ :: _, _ :: _ => cycleListMulAux A X

private lemma isCanonCycleList_cycleListMulRowCost (a ca : ℕ) (X acc : CycleList)
    (hacc : IsCanonCycleList acc) : IsCanonCycleList (cycleListMulRowCost a ca X acc).1 := by
  induction X generalizing acc with
  | nil => simpa [cycleListMulRowCost] using hacc
  | cons p X' ih =>
    rw [cycleListMulRowCost]; exact ih _ (isCanonCycleList_cycleListInsertCost _ _ hacc)

/-- The output of `cycleListMulCost` is always a canonical cycle list. -/
theorem isCanonCycleList_cycleListMulCost (A X : CycleList) :
    IsCanonCycleList (cycleListMulCost A X).1 := by
  cases A with
  | nil => simp [cycleListMulCost]
  | cons p A' =>
    cases X with
    | nil => simp [cycleListMulCost]
    | cons q X' =>
      change IsCanonCycleList (cycleListMulAux (p :: A') (q :: X')).1
      induction p :: A' with
      | nil => simp [cycleListMulAux]
      | cons r B ih =>
        rw [cycleListMulAux]; exact isCanonCycleList_cycleListMulRowCost r.1 r.2 (q :: X') _ ih

private lemma nsmul_cycle_mul_nsmul_cycle (a ca x cx : ℕ) :
    (ca • cycle a) * (cx • cycle x) = (Nat.gcd a x * ca * cx) • cycle (Nat.lcm a x) := by
  by_cases ha : 0 < a
  · by_cases hx : 0 < x
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, cycle_mul_cycle ha hx, smul_smul]; congr 1; ring
    · have hx0 : x = 0 := Nat.eq_zero_of_not_pos hx; subst hx0; simp
  · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha; subst ha0; simp

private lemma toCycleSum_cycleListMulRowCost (a ca : ℕ) (X acc : CycleList) :
    toCycleSum (cycleListMulRowCost a ca X acc).1 =
      toCycleSum acc + (ca • cycle a) * toCycleSum X := by
  induction X generalizing acc with
  | nil => simp [cycleListMulRowCost]
  | cons p X' ih =>
    rcases p with ⟨x, cx⟩
    rw [cycleListMulRowCost, ih, toCycleSum_cycleListInsertCost, lcmCost_fst, gcdCost_fst,
      toCycleSum_cons, left_distrib, ← nsmul_cycle_mul_nsmul_cycle]; ac_rfl

/-- Algebraic correctness of `cycleListMulCost`: `toCycleSum (cycleListMulCost A X).1 =
toCycleSum A * toCycleSum X`. -/
theorem toCycleSum_cycleListMulCost (A X : CycleList) :
    toCycleSum (cycleListMulCost A X).1 = toCycleSum A * toCycleSum X := by
  cases A with
  | nil => simp [cycleListMulCost]
  | cons p A' =>
    cases X with
    | nil => simp [cycleListMulCost]
    | cons q X' =>
      change toCycleSum (cycleListMulAux (p :: A') (q :: X')).1 =
        toCycleSum (p :: A') * toCycleSum (q :: X')
      induction p :: A' with
      | nil => simp [cycleListMulAux]
      | cons r B ih =>
        rw [cycleListMulAux, toCycleSum_cycleListMulRowCost, ih, toCycleSum_cons r B, right_distrib]
        ac_rfl

private lemma cycleListMulRowCost_length_le (a ca : ℕ) (X acc : CycleList) :
    (cycleListMulRowCost a ca X acc).1.length ≤ acc.length + X.length := by
  induction X generalizing acc with
  | nil => simp [cycleListMulRowCost]
  | cons p X' ih =>
    rcases p with ⟨x, cx⟩; rw [cycleListMulRowCost]; dsimp only
    have h1 := ih (cycleListInsertCost (lcmCost a x).1 ((gcdCost a x).1 * ca * cx) acc).1
    have h2 := cycleListInsertCost_length_le (lcmCost a x).1 ((gcdCost a x).1 * ca * cx) acc
    rw [List.length_cons]; omega

private lemma cycleListMulAux_length_le (A X : CycleList) :
    (cycleListMulAux A X).1.length ≤ A.length * X.length := by
  induction A with
  | nil => simp [cycleListMulAux]
  | cons p A' ih =>
    rw [cycleListMulAux]; dsimp only
    have h := cycleListMulRowCost_length_le p.1 p.2 X (cycleListMulAux A' X).1
    rw [List.length_cons, Nat.add_one_mul]; omega

private lemma cycleListMulRowCost_snd_le (a ca : ℕ) (X acc : CycleList) (mX : ℕ)
    (hmX : ∀ p ∈ X, p.1 ≤ mX) :
    (cycleListMulRowCost a ca X acc).2 ≤
      X.length * (4 * Nat.log 2 (a + mX + 1) + acc.length + X.length + 10) + 1 := by
  induction X generalizing acc with
  | nil => simp [cycleListMulRowCost]
  | cons p X' ih =>
    rcases p with ⟨x, cx⟩; have hx : x ≤ mX := hmX (x, cx) List.mem_cons_self
    rw [cycleListMulRowCost]; dsimp only
    have hlog := Nat.log_mono_right (b := 2) (by omega : a + x + 1 ≤ a + mX + 1)
    have hc1 : (lcmCost a x).2 ≤ 2 * Nat.log 2 (a + mX + 1) + 5 :=
      (lcmCost_snd_le a x).trans (by omega)
    have hc2 : (gcdCost a x).2 ≤ 2 * Nat.log 2 (a + mX + 1) + 3 :=
      (gcdCost_snd_le a x).trans (by omega)
    have hc3 := cycleListInsertCost_snd_le (lcmCost a x).1 ((gcdCost a x).1 * ca * cx) acc
    have hlen := cycleListInsertCost_length_le (lcmCost a x).1 ((gcdCost a x).1 * ca * cx) acc
    have hc4 := ih (cycleListInsertCost (lcmCost a x).1 ((gcdCost a x).1 * ca * cx) acc).1
      fun q hq ↦ hmX q (List.mem_cons_of_mem _ hq)
    have hK' : 4 * Nat.log 2 (a + mX + 1) +
        (cycleListInsertCost (lcmCost a x).1 ((gcdCost a x).1 * ca * cx) acc).1.length +
        X'.length + 10 ≤ 4 * Nat.log 2 (a + mX + 1) + acc.length + X'.length + 11 := by omega
    have h2 : (cycleListMulRowCost a ca X'
        (cycleListInsertCost (lcmCost a x).1 ((gcdCost a x).1 * ca * cx) acc).1).2 ≤
        X'.length * (4 * Nat.log 2 (a + mX + 1) + acc.length + X'.length + 11) + 1 :=
      hc4.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hK') 1)
    have hsum : 4 * Nat.log 2 (a + mX + 1) + acc.length + (X'.length + 1) + 10 =
        4 * Nat.log 2 (a + mX + 1) + acc.length + X'.length + 11 := by omega
    rw [List.length_cons, hsum, Nat.add_one_mul]; omega

private lemma cycleListMulAux_snd_le (A X : CycleList) (mA mX : ℕ)
    (hmA : ∀ p ∈ A, p.1 ≤ mA) (hmX : ∀ p ∈ X, p.1 ≤ mX) :
    (cycleListMulAux A X).2 ≤
      A.length * X.length * (4 * Nat.log 2 (mA + mX + 1) + A.length * X.length + 10) +
        2 * A.length + 1 := by
  induction A with
  | nil => simp [cycleListMulAux]
  | cons p A' ih =>
    rcases p with ⟨a, ca⟩; have ha : a ≤ mA := hmA (a, ca) List.mem_cons_self
    have hc1 := ih fun q hq ↦ hmA q (List.mem_cons_of_mem _ hq)
    rw [cycleListMulAux]; dsimp only
    have hc2 := cycleListMulRowCost_snd_le a ca X (cycleListMulAux A' X).1 mX hmX
    have hlog : Nat.log 2 (a + mX + 1) ≤ Nat.log 2 (mA + mX + 1) := Nat.log_mono_right (by omega)
    have hlen := cycleListMulAux_length_le A' X
    have hadd_eq : (A'.length + 1) * X.length = A'.length * X.length + X.length := by ring
    have hK1 : 4 * Nat.log 2 (mA + mX + 1) + A'.length * X.length + 10 ≤
        4 * Nat.log 2 (mA + mX + 1) + (A'.length + 1) * X.length + 10 := by rw [hadd_eq]; omega
    have hK2 : 4 * Nat.log 2 (a + mX + 1) + (cycleListMulAux A' X).1.length + X.length + 10 ≤
        4 * Nat.log 2 (mA + mX + 1) + (A'.length + 1) * X.length + 10 := by rw [hadd_eq]; omega
    have hm1 := Nat.mul_le_mul_left (A'.length * X.length) hK1
    have hm2 := Nat.mul_le_mul_left X.length hK2
    have hmul_split : (A'.length + 1) * X.length *
        (4 * Nat.log 2 (mA + mX + 1) + (A'.length + 1) * X.length + 10) =
        A'.length * X.length * (4 * Nat.log 2 (mA + mX + 1) + (A'.length + 1) * X.length + 10) +
        X.length * (4 * Nat.log 2 (mA + mX + 1) + (A'.length + 1) * X.length + 10) := by
      rw [Nat.add_one_mul, add_mul]
    rw [List.length_cons, hmul_split]; omega

/-- Explicit polynomial operation-count bound for `cycleListMulCost` in terms of list lengths and
maximum cycle lengths `mA`, `mX`. -/
theorem cycleListMulCost_snd_le_of_key_le {A X : CycleList} {mA mX : ℕ}
    (hmA : ∀ p ∈ A, p.1 ≤ mA) (hmX : ∀ p ∈ X, p.1 ≤ mX) :
    (cycleListMulCost A X).2 ≤
      A.length * X.length * (4 * Nat.log 2 (mA + mX + 1) + A.length * X.length + 10) +
        2 * A.length + 1 := by
  cases A with
  | nil => simp [cycleListMulCost]
  | cons p A' =>
    cases X with
    | nil => simp [cycleListMulCost]
    | cons q X' => exact cycleListMulAux_snd_le (p :: A') (q :: X') mA mX hmA hmX

private lemma key_le_size_of_isCanon {L : CycleList} (hL : IsCanonCycleList L)
    {p : ℕ × ℕ} (hp : p ∈ L) : p.1 ≤ (toCycleSum L).size := by
  rw [size_toCycleSum]
  exact Nat.le_trans (Nat.le_mul_of_pos_right p.1 (hL.pos_of_mem hp).2)
    (mem_le_list_sum (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-- Explicit polynomial operation-count bound for `cycleListMulCost` on canonical cycle lists. -/
theorem cycleListMulCost_snd_le {A X : CycleList}
    (hA : IsCanonCycleList A) (hX : IsCanonCycleList X) :
    (cycleListMulCost A X).2 ≤
      A.length * X.length *
        (4 * Nat.log 2 ((toCycleSum A).size + (toCycleSum X).size + 1) + A.length * X.length + 10) +
        2 * A.length + 1 :=
  cycleListMulCost_snd_le_of_key_le
    (fun _ hp ↦ key_le_size_of_isCanon hA hp) (fun _ hp ↦ key_le_size_of_isCanon hX hp)

private lemma log_two_sq_le_two_mul (n : ℕ) : (Nat.log 2 n) ^ 2 ≤ 2 * n := by
  have hpow : ∀ k : ℕ, k ^ 2 ≤ 2 * 2 ^ k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | _ | k <;> try decide
      have hih := ih (k + 3) (by omega)
      calc (k + 4) ^ 2 = k ^ 2 + 8 * k + 16 := by ring
        _ ≤ 2 * k ^ 2 + 12 * k + 18 := by omega
        _ = 2 * (k + 3) ^ 2 := by ring
        _ ≤ 2 * (2 * 2 ^ (k + 3)) := Nat.mul_le_mul_left 2 hih
        _ = 2 * 2 ^ (k + 4) := by
          change 2 * (2 * 2 ^ (k + 3)) = 2 * 2 ^ (k + 3 + 1); rw [← pow_succ' 2 (k + 3)]
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  exact (hpow (Nat.log 2 n)).trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn0))

/-- Linear-in-`Bsz` operation-count bound for `cycleListMulCost` on canonical cycle lists whose
product size is at most `Bsz ≥ 1`. -/
theorem cycleListMulCost_snd_le_of_mul_size_le {A X : CycleList} {Bsz : ℕ}
    (hA : IsCanonCycleList A) (hX : IsCanonCycleList X)
    (hB : (toCycleSum A).size * (toCycleSum X).size ≤ Bsz) (hB1 : 1 ≤ Bsz) :
    (cycleListMulCost A X).2 ≤ 73 * Bsz := by
  cases A with
  | nil => simp [cycleListMulCost]; omega
  | cons p A' =>
    cases X with
    | nil => simp [cycleListMulCost]; omega
    | cons q X' =>
      set k₁ := (p :: A').length; set k₂ := (q :: X').length
      set s₁ := (toCycleSum (p :: A')).size; set s₂ := (toCycleSum (q :: X')).size
      have hp := hA.pos_of_mem List.mem_cons_self; have hq := hX.pos_of_mem List.mem_cons_self
      have hSA : 1 ≤ s₁ := by
        change 1 ≤ (toCycleSum (p :: A')).size; rw [size_toCycleSum_cons]
        exact Nat.le_trans (Nat.mul_pos hp.1 hp.2) (Nat.le_add_right _ _)
      have hSX : 1 ≤ s₂ := by
        change 1 ≤ (toCycleSum (q :: X')).size; rw [size_toCycleSum_cons]
        exact Nat.le_trans (Nat.mul_pos hq.1 hq.2) (Nat.le_add_right _ _)
      have hlen_sq : (k₁ * k₂) ^ 2 ≤ 4 * Bsz := by
        rw [mul_pow]; have hk1 := length_sq_le_two_mul_size hA
        have hk2 := length_sq_le_two_mul_size hX
        calc k₁ ^ 2 * k₂ ^ 2 ≤ (2 * s₁) * (2 * s₂) := Nat.mul_le_mul hk1 hk2
          _ = 4 * (s₁ * s₂) := by ring
          _ ≤ 4 * Bsz := Nat.mul_le_mul_left 4 hB
      have hlen_le : k₁ * k₂ ≤ 4 * Bsz := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hlen_sq
      have hA_le : k₁ ≤ 4 * Bsz := (Nat.le_mul_of_pos_right _ (by simp [k₂])).trans hlen_le
      have hs1_le : s₁ ≤ Bsz := (Nat.le_mul_of_pos_right _ hSX).trans hB
      have hs2_le : s₂ ≤ Bsz := (Nat.le_mul_of_pos_left _ hSA).trans hB
      have hlog_sq : (Nat.log 2 (s₁ + s₂ + 1)) ^ 2 ≤ 6 * Bsz :=
        (log_two_sq_le_two_mul _).trans (by omega)
      have hmul_log : k₁ * k₂ * Nat.log 2 (s₁ + s₂ + 1) ≤ 5 * Bsz := by
        refine (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_
        rw [mul_pow]; calc (k₁ * k₂) ^ 2 * (Nat.log 2 (s₁ + s₂ + 1)) ^ 2
            ≤ (4 * Bsz) * (6 * Bsz) := Nat.mul_le_mul hlen_sq hlog_sq
          _ = 24 * Bsz ^ 2 := by ring
          _ ≤ 25 * Bsz ^ 2 := Nat.mul_le_mul_right _ (by decide)
          _ = (5 * Bsz) ^ 2 := by ring
      have hmain := cycleListMulCost_snd_le hA hX
      have hexpand : k₁ * k₂ * (4 * Nat.log 2 (s₁ + s₂ + 1) + k₁ * k₂ + 10) + 2 * k₁ + 1 =
          4 * (k₁ * k₂ * Nat.log 2 (s₁ + s₂ + 1)) + (k₁ * k₂) ^ 2 + 10 * (k₁ * k₂) + 2 * k₁ +
            1 := by ring
      change (cycleListMulCost (p :: A') (q :: X')).2 ≤ _
      rw [show (toCycleSum (p :: A')).size = s₁ from rfl,
        show (toCycleSum (q :: X')).size = s₂ from rfl,
        show (p :: A').length = k₁ from rfl, show (q :: X').length = k₂ from rfl] at hmain
      rw [hexpand] at hmain; omega

section Examples

/-- Concrete evaluation verifying computability and correctness of `CycleList` and number theory
primitives. -/
theorem cycleList_computable_examples :
    (cycleListMulCost [(2, 1), (3, 1)] [(2, 1), (6, 2)]).1 = [(2, 2), (6, 11)] ∧
      0 < (cycleListMulCost [(2, 1), (3, 1)] [(2, 1), (6, 2)]).2 ∧
      (cycleListAddCost [(1, 2), (3, 1)] [(2, 1), (3, 4)]).1 = [(1, 2), (2, 1), (3, 5)] ∧
      (cycleListSubCost [(1, 1), (3, 2)] [(1, 3), (2, 1), (3, 2)]).1 = [(1, 2), (2, 1)] ∧
      (cycleListLeCost [(1, 2), (3, 1)] [(1, 3), (2, 1), (3, 1)]).1 = true ∧
      (gcdCost 48 18).1 = 6 ∧ (lcmCost 6 15).1 = 30 ∧ (minFacCost 91).1 = 7 ∧
      (cycleSizeBoundedCost [(2, 1), (3, 2)] 8).1 = some 8 ∧
      (cycleSizeBoundedCost [(2, 1), (3, 2)] 7).1 = none := by
  decide

end Examples

end CycleSum

end Papers.arxiv_2504_11943
