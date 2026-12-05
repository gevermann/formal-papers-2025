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

public import Papers.arxiv_2504_11943.CycleList
public import Papers.arxiv_2504_11943.SupportTheory

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brute Force Approach on the Instance Support

Formalization of the computable Section 3 algorithms and running-time bounds from
`2026-01-07_div_R1.tex`: computing the instance support $L(A, B)$ in
$O(|B|^2)$, deciding consistency in $O(|B|^2)$, enumerating canonical cycle lists supported in a
sorted support list with exact or bounded vertex size, and computing $\mathrm{Sol}(A, B)$ and
$\mathrm{sol}(A, B)$ in $O(|B|^2 (|B| / |A|)^{|L(A, B)|})$.

## Main declarations

- `CycleSum.instanceSupportMemTestCost`, `CycleSum.instanceSupportListCost`,
  `CycleSum.mem_instanceSupportListCost_iff`, `CycleSum.isChain_lt_instanceSupportListCost`,
  `CycleSum.toFinset_instanceSupportListCost`, `CycleSum.instanceSupportListCost_snd_le_of_pos`,
  `CycleSum.instanceSupportListCost_snd_le`: $O(|B|^2)$ computation of $L(A, B)$.
- `CycleSum.isConsistentListCost`, `CycleSum.isConsistentListCost_fst_eq_true_iff`,
  `CycleSum.isConsistentListCost_snd_le_of_pos`, `CycleSum.isConsistentListCost_snd_le`:
  $O(|B|^2)$ decision procedure for `IsConsistent`.
- `CycleSum.enumRestrictedCyclesAuxCost`, `CycleSum.enumRestrictedCyclesAuxCost_spec`,
  `CycleSum.enumRestrictedCyclesAuxCost_length_le`,
  `CycleSum.enumRestrictedCyclesAuxCost_snd_le`: canonical partition-box enumeration on a sorted
  support list.
- `CycleSum.filterSolCyclesCost`, `CycleSum.filterSolCyclesCost_spec`,
  `CycleSum.filterSolCyclesCost_snd_le`: linear-per-candidate $O(|B|)$ solution filtering.
- `CycleSum.bruteSupportSolveCost`, `CycleSum.bruteSupportSolveCost_spec`,
  `CycleSum.bruteSupportSolveCost_length`, `CycleSum.bruteSupportSolveCost_snd_le_of_size_le`,
  `CycleSum.bruteSupportSolveCost_snd_le_of_pos`, `CycleSum.bruteSupportSolveCost_snd_le`:
  computable brute-force solver on $L(A, B)$.

## Source correspondence

- Section 3 (`lines 486-497`):
  `CycleSum.instanceSupportListCost`, `CycleSum.enumRestrictedCyclesAuxCost`,
  `CycleSum.bruteSupportSolveCost`.
- Section 4 (`line 659`): `CycleSum.isConsistentListCost`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_11943

namespace CycleSum

/-! ### Canonical Size and Length Bounds -/

private lemma length_le_size_of_isCanon {L : CycleList} (hL : IsCanonCycleList L) :
    L.length ≤ (toCycleSum L).size := by
  have h := length_mul_succ_le_two_mul_size hL
  nlinarith

private lemma key_le_size_of_isCanon' {L : CycleList} (hL : IsCanonCycleList L)
    {p : ℕ × ℕ} (hp : p ∈ L) : p.1 ≤ (toCycleSum L).size := by
  induction L with
  | nil => simp at hp
  | cons q rest ih =>
    obtain ⟨hq, hrest, _⟩ := isCanonCycleList_cons.mp hL
    rw [toCycleSum_cons, size.map_add, map_nsmul, smul_eq_mul, size_cycle]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Nat.le_trans (Nat.le_mul_of_pos_left p.1 hq.2) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ih hrest hmem) (Nat.le_add_left _ _)

private lemma log_two_sq_le_two_mul' (n : ℕ) : (Nat.log 2 n) ^ 2 ≤ 2 * n := by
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
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact (hpow (Nat.log 2 n)).trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn0))

private lemma mul_log_le_of_sq_le {k n m : ℕ} (hk : k ^ 2 ≤ 2 * n) (hnm : n ≤ m)
    (hm1 : 1 ≤ m) : k * Nat.log 2 (2 * m + 1) ≤ 4 * m := by
  refine (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_
  rw [mul_pow]
  have hlog : (Nat.log 2 (2 * m + 1)) ^ 2 ≤ 2 * (2 * m + 1) := log_two_sq_le_two_mul' _
  calc k ^ 2 * (Nat.log 2 (2 * m + 1)) ^ 2
      ≤ (2 * m) * (2 * (2 * m + 1)) := Nat.mul_le_mul (hk.trans (Nat.mul_le_mul_left 2 hnm)) hlog
    _ ≤ 16 * m ^ 2 := by nlinarith
    _ = (4 * m) ^ 2 := by ring

/-! ### Section 3: Computing the Instance Support $L(A, B)$ -/

/-- Cost-instrumented test checking whether `lcm a x ∈ (toCycleSum B).support` for all
`(a, _) ∈ A`. -/
def instanceSupportMemTestCost : CycleList → CycleList → ℕ → Bool × ℕ
  | [], _, _ => (true, 1)
  | (a, _) :: A', B, x =>
    let (m, c₁) := lcmCost a x
    let (mem, c₂) := cycleListMemSupportCost m B
    if mem then
      let (res, c₃) := instanceSupportMemTestCost A' B x
      (res, c₁ + c₂ + c₃ + 1)
    else (false, c₁ + c₂ + 1)

private lemma lcmFinset_singleton_subset_support_iff {A B : CycleSum} {x : ℕ} :
    lcmFinset A.support {x} ⊆ B.support ↔ ∀ a ∈ A.support, Nat.lcm a x ∈ B.support := by
  constructor
  · intro h a ha
    exact h (mem_lcmFinset.mpr ⟨a, ha, x, Finset.mem_singleton_self x, rfl⟩)
  · intro h m hm
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_lcmFinset.mp hm
    rw [Finset.mem_singleton.mp hy]
    exact h a ha

/-- Correctness of `instanceSupportMemTestCost` on canonical cycle lists. -/
theorem instanceSupportMemTestCost_fst_eq_true_iff {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (x : ℕ) :
    (instanceSupportMemTestCost A B x).1 = true ↔
      lcmFinset (toCycleSum A).support {x} ⊆ (toCycleSum B).support := by
  rw [lcmFinset_singleton_subset_support_iff]
  induction A with
  | nil => simp [instanceSupportMemTestCost]
  | cons p A' ih =>
    rcases p with ⟨a, ca⟩
    obtain ⟨_, hA', _⟩ := isCanonCycleList_cons.mp hA
    rw [instanceSupportMemTestCost]
    dsimp only
    rw [lcmCost_fst]
    by_cases hmem : (cycleListMemSupportCost (Nat.lcm a x) B).1 = true
    · rw [hmem, ite_eq_left rfl]
      dsimp only
      rw [ih hA']
      have haB : Nat.lcm a x ∈ (toCycleSum B).support :=
        (cycleListMemSupportCost_fst_eq_true_iff hB).mp hmem
      constructor
      · intro h' l hl
        rw [hA.mem_support_toCycleSum_iff] at hl
        obtain ⟨c, hc⟩ := hl
        rcases List.mem_cons.mp hc with h1 | h2
        · cases h1; exact haB
        · exact h' l (hA'.mem_support_toCycleSum_iff.mpr ⟨c, h2⟩)
      · intro h' l hl
        rw [hA'.mem_support_toCycleSum_iff] at hl
        obtain ⟨c, hc⟩ := hl
        exact h' l (hA.mem_support_toCycleSum_iff.mpr ⟨c, List.mem_cons_of_mem _ hc⟩)
    · have hfalse : (cycleListMemSupportCost (Nat.lcm a x) B).1 = false := by
        cases h : (cycleListMemSupportCost (Nat.lcm a x) B).1 <;> simp_all
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
      refine ⟨a, hA.mem_support_toCycleSum_iff.mpr ⟨ca, List.mem_cons_self⟩, ?_⟩
      rwa [← cycleListMemSupportCost_fst_eq_true_iff hB]

private lemma instanceSupportMemTestCost_snd_le_aux (A B : CycleList) {x Bsz : ℕ}
    (hx : x ≤ Bsz) (hAmax : ∀ p ∈ A, p.1 ≤ Bsz) :
    (instanceSupportMemTestCost A B x).2 ≤
      A.length * (2 * Nat.log 2 (2 * Bsz + 1) + B.length + 7) + 1 := by
  induction A with
  | nil => simp [instanceSupportMemTestCost]
  | cons p A' ih =>
    rcases p with ⟨a, ca⟩
    have ha : a ≤ Bsz := hAmax (a, ca) List.mem_cons_self
    have hc1 : (lcmCost a x).2 ≤ 2 * Nat.log 2 (2 * Bsz + 1) + 5 :=
      (lcmCost_snd_le a x).trans (by
        have := Nat.log_mono_right (b := 2) (by omega : a + x + 1 ≤ 2 * Bsz + 1); omega)
    have hc2 : (cycleListMemSupportCost (lcmCost a x).1 B).2 ≤ B.length + 1 :=
      cycleListMemSupportCost_snd_le _ B
    have hc3 := ih fun q hq ↦ hAmax q (List.mem_cons_of_mem _ hq)
    rw [instanceSupportMemTestCost]
    dsimp only
    split_ifs <;> dsimp only <;> rw [List.length_cons, Nat.add_one_mul] <;> omega

/-- Linear-in-`|B|` operation-count bound for `instanceSupportMemTestCost` when `|A| ≤ |B|` and
`x ≤ |B|`. -/
theorem instanceSupportMemTestCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hAB : (toCycleSum A).size ≤ (toCycleSum B).size)
    (hBpos : 1 ≤ (toCycleSum B).size) {x : ℕ} (hx : x ≤ (toCycleSum B).size) :
    (instanceSupportMemTestCost A B x).2 ≤ 18 * (toCycleSum B).size := by
  set Bsz := (toCycleSum B).size
  have h1 := instanceSupportMemTestCost_snd_le_aux A B hx
    fun _ hp ↦ (key_le_size_of_isCanon' hA hp).trans hAB
  have hlog : A.length * Nat.log 2 (2 * Bsz + 1) ≤ 4 * Bsz :=
    mul_log_le_of_sq_le (length_sq_le_two_mul_size hA) hAB hBpos
  have hlen : A.length * B.length ≤ 2 * Bsz := by
    refine (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_
    rw [mul_pow]
    calc A.length ^ 2 * B.length ^ 2
        ≤ (2 * (toCycleSum A).size) * (2 * Bsz) :=
          Nat.mul_le_mul (length_sq_le_two_mul_size hA) (length_sq_le_two_mul_size hB)
      _ ≤ (2 * Bsz) * (2 * Bsz) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hAB)
      _ = (2 * Bsz) ^ 2 := by ring
  have hAlen : A.length ≤ Bsz := (length_le_size_of_isCanon hA).trans hAB
  have hexp : A.length * (2 * Nat.log 2 (2 * Bsz + 1) + B.length + 7) =
      2 * (A.length * Nat.log 2 (2 * Bsz + 1)) + A.length * B.length + 7 * A.length := by ring
  rw [hexp] at h1
  omega

/-- Ascending loop scanning `x, x + 1, ..., x + k - 1` to build sorted `L(A, B)`. -/
def instanceSupportListAux (A B : CycleList) (x : ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([], 1)
  | k + 1 =>
    let (ok, c₁) := instanceSupportMemTestCost A B x
    let (rest, c₂) := instanceSupportListAux A B (x + 1) k
    ((if ok then x :: rest else rest), c₁ + c₂ + 1)

/-- Cost-instrumented algorithm computing the sorted instance support `L(A, B)`. -/
def instanceSupportListCost (A B : CycleList) : List ℕ × ℕ :=
  let (Bsz, cB) := cycleSizeCost B
  match cycleSizeBoundedCost A Bsz with
  | (none, cA) => ([], cB + cA + 1)
  | (some Asz, cA) =>
    if Asz = 0 ∨ Bsz = 0 then ([], cB + cA + 1)
    else
      let n := Bsz / Asz
      let (L, cL) := instanceSupportListAux A B 1 n
      (L, cB + cA + cL + 1)

private lemma mem_instanceSupportListAux {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (x k y : ℕ) :
    y ∈ (instanceSupportListAux A B x k).1 ↔
      x ≤ y ∧ y < x + k ∧ lcmFinset (toCycleSum A).support {y} ⊆ (toCycleSum B).support := by
  induction k generalizing x with
  | zero => simp [instanceSupportListAux]; omega
  | succ k ih =>
    rw [instanceSupportListAux]
    dsimp only
    by_cases hok : (instanceSupportMemTestCost A B x).1 = true
    · rw [ite_eq_left hok, List.mem_cons, ih (x + 1)]
      have hsub := (instanceSupportMemTestCost_fst_eq_true_iff hA hB x).mp hok
      constructor
      · rintro (rfl | ⟨hx1, hlt, hs⟩)
        · exact ⟨le_rfl, by omega, hsub⟩
        · exact ⟨by omega, by omega, hs⟩
      · rintro ⟨hxy, hlt, hs⟩
        rcases eq_or_lt_of_le hxy with rfl | hlt'
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt', by omega, hs⟩
    · have hfalse : (instanceSupportMemTestCost A B x).1 = false := by
        cases h : (instanceSupportMemTestCost A B x).1 <;> simp_all
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte, ih (x + 1)]
      have hnot : ¬ lcmFinset (toCycleSum A).support {x} ⊆ (toCycleSum B).support :=
        fun hs ↦ hok ((instanceSupportMemTestCost_fst_eq_true_iff hA hB x).mpr hs)
      constructor
      · rintro ⟨hx1, hlt, hs⟩; exact ⟨by omega, by omega, hs⟩
      · rintro ⟨hxy, hlt, hs⟩
        have hne : x ≠ y := fun h ↦ hnot (h ▸ hs)
        exact ⟨by omega, by omega, hs⟩

private lemma isChain_lt_instanceSupportListAux (A B : CycleList) (x k : ℕ) :
    (instanceSupportListAux A B x k).1.IsChain (· < ·) ∧
      ∀ y ∈ (instanceSupportListAux A B x k).1, x ≤ y ∧ y < x + k := by
  induction k generalizing x with
  | zero => simp [instanceSupportListAux]
  | succ k ih =>
    obtain ⟨hc, hbd⟩ := ih (x + 1)
    rw [instanceSupportListAux]
    dsimp only
    split_ifs with hok
    · refine ⟨List.isChain_cons.mpr ⟨fun y hy ↦ ?_, hc⟩, fun y hy ↦ ?_⟩
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x)
          (hbd y (List.mem_of_mem_head? hy)).1
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨le_rfl, by omega⟩
        · exact ⟨by have := (hbd y hy').1; omega, by have := (hbd y hy').2; omega⟩
    · exact ⟨hc, fun y hy ↦ ⟨by have := (hbd y hy).1; omega, by have := (hbd y hy).2; omega⟩⟩

/-- Every list returned by `instanceSupportListCost` is strictly increasing. -/
theorem isChain_lt_instanceSupportListCost (A B : CycleList) :
    (instanceSupportListCost A B).1.IsChain (· < ·) := by
  rw [instanceSupportListCost]
  dsimp only
  rcases cycleSizeBoundedCost A (cycleSizeCost B).1 with ⟨_ | Asz, cA⟩
  · exact List.isChain_nil
  · dsimp only
    split_ifs
    · exact List.isChain_nil
    · exact (isChain_lt_instanceSupportListAux A B 1 _).1

/-- Membership characterization of `(instanceSupportListCost A B).1`: equals
`instanceSupport (toCycleSum A) (toCycleSum B)` for canonical `A, B`. -/
theorem mem_instanceSupportListCost_iff {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (y : ℕ) :
    y ∈ (instanceSupportListCost A B).1 ↔ y ∈ instanceSupport (toCycleSum A) (toCycleSum B) := by
  rw [instanceSupportListCost]; dsimp only
  rw [cycleSizeCost_fst, ← Prod.mk.eta (p := cycleSizeBoundedCost A (toCycleSum B).size)]
  rw [mem_instanceSupport]
  set Asz := (toCycleSum A).size; set Bsz := (toCycleSum B).size
  by_cases hlt : Bsz < Asz
  · rw [cycleSizeBoundedCost_fst_eq, ite_eq_right (fun h ↦ absurd h.2 (not_le_of_gt hlt))]
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hy1 hyle _
    rw [Nat.div_eq_of_lt hlt] at hyle; omega
  · rw [cycleSizeBoundedCost_fst_eq, ite_eq_left ⟨hA, not_lt.mp hlt⟩]; dsimp only
    by_cases h0 : Asz = 0 ∨ Bsz = 0
    · rw [ite_eq_left h0]
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hy1 hyle _
      rcases h0 with hA0 | hB0
      · rw [hA0, Nat.div_zero] at hyle; omega
      · rw [hB0, Nat.zero_div] at hyle; omega
    · rw [ite_eq_right h0]
      push Not at h0
      rw [← Prod.mk.eta (p := instanceSupportListAux A B 1 (Bsz / Asz))]
      dsimp only
      rw [mem_instanceSupportListAux hA hB 1 (Bsz / Asz)]
      exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ by omega

/-- Length and `toFinset` bridge for `instanceSupportListCost`. -/
theorem toFinset_instanceSupportListCost {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) :
    (instanceSupportListCost A B).1.toFinset = instanceSupport (toCycleSum A) (toCycleSum B) ∧
      (instanceSupportListCost A B).1.Nodup ∧
      (instanceSupportListCost A B).1.length =
        (instanceSupport (toCycleSum A) (toCycleSum B)).card := by
  have hnodup : (instanceSupportListCost A B).1.Nodup :=
    (isChain_lt_instanceSupportListCost A B).pairwise.nodup
  have hset : (instanceSupportListCost A B).1.toFinset =
      instanceSupport (toCycleSum A) (toCycleSum B) := by
    ext x; rw [List.mem_toFinset, mem_instanceSupportListCost_iff hA hB x]
  refine ⟨hset, hnodup, ?_⟩
  rw [← List.toFinset_card_of_nodup hnodup, hset]

private lemma instanceSupportListAux_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hAB : (toCycleSum A).size ≤ (toCycleSum B).size)
    (hBpos : 1 ≤ (toCycleSum B).size) (x k : ℕ) (hx : x + k ≤ (toCycleSum B).size + 1) :
    (instanceSupportListAux A B x k).2 ≤ k * (18 * (toCycleSum B).size + 1) + 1 := by
  induction k generalizing x with
  | zero => simp [instanceSupportListAux]
  | succ k ih =>
    rw [instanceSupportListAux]
    dsimp only
    have hc1 := instanceSupportMemTestCost_snd_le hA hB hAB hBpos (x := x) (by omega)
    have hc2 := ih (x + 1) (by omega)
    rw [Nat.add_one_mul]
    omega

/-- Quadratic $O(|B|^2)$ step bound for `instanceSupportListCost` on canonical lists with
`1 ≤ |B|`, independent of `|A|`. -/
theorem instanceSupportListCost_snd_le_of_pos {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hBpos : 1 ≤ (toCycleSum B).size) :
    (instanceSupportListCost A B).2 ≤ 25 * (toCycleSum B).size ^ 2 := by
  rw [instanceSupportListCost]; dsimp only
  rw [cycleSizeCost_fst, ← Prod.mk.eta (p := cycleSizeBoundedCost A (toCycleSum B).size)]
  set Asz := (toCycleSum A).size; set Bsz := (toCycleSum B).size
  have hcB : (cycleSizeCost B).2 ≤ Bsz + 1 := by
    rw [cycleSizeCost_snd]; exact Nat.add_le_add_right (length_le_size_of_isCanon hB) 1
  by_cases hlt : Bsz < Asz
  · rw [cycleSizeBoundedCost_fst_eq, ite_eq_right (fun h ↦ absurd h.2 (not_le_of_gt hlt))]
    dsimp only
    have hcA := cycleSizeBoundedCost_snd_le_add_two A Bsz
    nlinarith
  · have hAB : Asz ≤ Bsz := not_lt.mp hlt
    rw [cycleSizeBoundedCost_fst_eq, ite_eq_left ⟨hA, hAB⟩]; dsimp only
    have hcA : (cycleSizeBoundedCost A Bsz).2 ≤ Bsz + 1 := by
      have hlen := (length_le_size_of_isCanon hA).trans hAB
      exact (cycleSizeBoundedCost_snd_le A Bsz).trans (by omega)
    by_cases h0 : Asz = 0 ∨ Bsz = 0
    · rw [ite_eq_left h0]; dsimp only; nlinarith
    · rw [ite_eq_right h0]; dsimp only
      have hdiv_le : Bsz / Asz ≤ Bsz := Nat.div_le_self Bsz Asz
      rw [← Prod.mk.eta (p := instanceSupportListAux A B 1 (Bsz / Asz))]; dsimp only
      have haux := instanceSupportListAux_snd_le hA hB hAB hBpos 1 (Bsz / Asz) (by omega)
      have hle : (Bsz / Asz) * (18 * Bsz + 1) ≤ Bsz * (18 * Bsz + 1) :=
        Nat.mul_le_mul_right _ hdiv_le
      nlinarith

/-- Unconditional quadratic $O((|B| + 1)^2)$ step bound for `instanceSupportListCost` on arbitrary
canonical cycle lists, independent of `|A|`. -/
theorem instanceSupportListCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) :
    (instanceSupportListCost A B).2 ≤ 22 * ((toCycleSum B).size + 1) ^ 2 := by
  rw [instanceSupportListCost]; dsimp only
  rw [cycleSizeCost_fst, ← Prod.mk.eta (p := cycleSizeBoundedCost A (toCycleSum B).size)]
  set Asz := (toCycleSum A).size; set Bsz := (toCycleSum B).size
  have hcB : (cycleSizeCost B).2 ≤ Bsz + 1 := by
    rw [cycleSizeCost_snd]; exact Nat.add_le_add_right (length_le_size_of_isCanon hB) 1
  have hcA := cycleSizeBoundedCost_snd_le_add_two A Bsz
  by_cases hlt : Bsz < Asz
  · rw [cycleSizeBoundedCost_fst_eq, ite_eq_right (fun h ↦ absurd h.2 (not_le_of_gt hlt))]
    dsimp only; nlinarith
  · have hAB : Asz ≤ Bsz := not_lt.mp hlt
    rw [cycleSizeBoundedCost_fst_eq, ite_eq_left ⟨hA, hAB⟩]; dsimp only
    by_cases h0 : Asz = 0 ∨ Bsz = 0
    · rw [ite_eq_left h0]; dsimp only; nlinarith
    · rw [ite_eq_right h0]; dsimp only
      push Not at h0
      have hBpos : 1 ≤ Bsz := Nat.pos_of_ne_zero h0.2
      have hdiv_le : Bsz / Asz ≤ Bsz := Nat.div_le_self Bsz Asz
      rw [← Prod.mk.eta (p := instanceSupportListAux A B 1 (Bsz / Asz))]; dsimp only
      have haux := instanceSupportListAux_snd_le hA hB hAB hBpos 1 (Bsz / Asz) (by omega)
      have hle : (Bsz / Asz) * (18 * Bsz + 1) ≤ Bsz * (18 * Bsz + 1) :=
        Nat.mul_le_mul_right _ hdiv_le
      nlinarith

/-! ### Deciding Consistency in $O(|B|^2)$ -/

/-- Check whether `b = lcm a x` for some `x ∈ L`. -/
def existsLcmEqInListCost (a b : ℕ) : List ℕ → Bool × ℕ
  | [] => (false, 1)
  | x :: rest =>
    let (m, c₁) := lcmCost a x
    if m = b then (true, c₁ + 1)
    else let (res, c₂) := existsLcmEqInListCost a b rest; (res, c₁ + c₂ + 1)

/-- Check whether `b ∈ L(A) ∨ L` for a sorted list `L`. -/
def memLcmSupportListCost : CycleList → List ℕ → ℕ → Bool × ℕ
  | [], _, _ => (false, 1)
  | (a, _) :: A', L, b =>
    let (ok, c₁) := existsLcmEqInListCost a b L
    if ok then (true, c₁ + 1)
    else let (res, c₂) := memLcmSupportListCost A' L b; (res, c₁ + c₂ + 1)

/-- Check whether `(toCycleSum B).support ⊆ L(A) ∨ L`. -/
def allMemLcmSupportListCost (A : CycleList) (L : List ℕ) : CycleList → Bool × ℕ
  | [] => (true, 1)
  | (b, _) :: B' =>
    let (ok, c₁) := memLcmSupportListCost A L b
    if ok then let (res, c₂) := allMemLcmSupportListCost A L B'; (res, c₁ + c₂ + 1)
    else (false, c₁ + 1)

/-- Cost-instrumented $O(|B|^2)$ decision procedure for `IsConsistent (toCycleSum A)
(toCycleSum B)`. -/
def isConsistentListCost (A B : CycleList) : Bool × ℕ :=
  if A.isEmpty || B.isEmpty then (false, 1)
  else
    let (L, cL) := instanceSupportListCost A B
    if L.isEmpty then (false, cL + 1)
    else
      let (ok, cCheck) := allMemLcmSupportListCost A L B
      (ok, cL + cCheck + 1)

private lemma existsLcmEqInListCost_fst_iff (a b : ℕ) (L : List ℕ) :
    (existsLcmEqInListCost a b L).1 = true ↔ ∃ x ∈ L, Nat.lcm a x = b := by
  induction L with
  | nil => simp [existsLcmEqInListCost]
  | cons x rest ih =>
    rw [existsLcmEqInListCost]; dsimp only; rw [lcmCost_fst]
    split_ifs with heq
    · subst heq; exact iff_of_true rfl ⟨x, List.mem_cons_self, rfl⟩
    · rw [ih]; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
      · rintro ⟨y, hy, hyb⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact False.elim (heq hyb)
        · exact ⟨y, hy', hyb⟩

private lemma memLcmSupportListCost_fst_iff {A : CycleList} (hA : IsCanonCycleList A)
    (L : List ℕ) (b : ℕ) :
    (memLcmSupportListCost A L b).1 = true ↔
      ∃ a ∈ (toCycleSum A).support, ∃ x ∈ L, Nat.lcm a x = b := by
  induction A with
  | nil => simp [memLcmSupportListCost]
  | cons p A' ih =>
    rcases p with ⟨a, ca⟩; obtain ⟨_, hA', _⟩ := isCanonCycleList_cons.mp hA
    rw [memLcmSupportListCost]; dsimp only
    by_cases hok : (existsLcmEqInListCost a b L).1 = true
    · rw [ite_eq_left hok]
      obtain ⟨x, hx, hax⟩ := (existsLcmEqInListCost_fst_iff a b L).mp hok
      exact iff_of_true rfl
        ⟨a, hA.mem_support_toCycleSum_iff.mpr ⟨ca, List.mem_cons_self⟩, x, hx, hax⟩
    · have hfalse : (existsLcmEqInListCost a b L).1 = false := by
        cases h : (existsLcmEqInListCost a b L).1 <;> simp_all
      rw [hfalse, ite_eq_right Bool.false_ne_true, ih hA']
      constructor
      · rintro ⟨a', ha', x, hx, heq⟩
        obtain ⟨c, hc⟩ := hA'.mem_support_toCycleSum_iff.mp ha'
        exact ⟨a', hA.mem_support_toCycleSum_iff.mpr ⟨c, List.mem_cons_of_mem _ hc⟩, x, hx, heq⟩
      · rintro ⟨a', ha', x, hx, heq⟩
        obtain ⟨c, hc⟩ := hA.mem_support_toCycleSum_iff.mp ha'
        rcases List.mem_cons.mp hc with h1 | h2
        · cases h1
          exact False.elim (hok ((existsLcmEqInListCost_fst_iff a b L).mpr ⟨x, hx, heq⟩))
        · exact ⟨a', hA'.mem_support_toCycleSum_iff.mpr ⟨c, h2⟩, x, hx, heq⟩

private lemma allMemLcmSupportListCost_fst_iff {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (L : List ℕ) :
    (allMemLcmSupportListCost A L B).1 = true ↔
      (toCycleSum B).support ⊆ lcmFinset (toCycleSum A).support L.toFinset := by
  induction B with
  | nil => simp [allMemLcmSupportListCost]
  | cons q B' ih =>
    rcases q with ⟨b, cb⟩; obtain ⟨_, hB', _⟩ := isCanonCycleList_cons.mp hB
    rw [allMemLcmSupportListCost]; dsimp only
    by_cases hok : (memLcmSupportListCost A L b).1 = true
    · rw [ite_eq_left hok]; dsimp only; rw [ih hB']
      obtain ⟨a, ha, x, hx, rfl⟩ := (memLcmSupportListCost_fst_iff hA L b).mp hok
      have hbmem : Nat.lcm a x ∈ lcmFinset (toCycleSum A).support L.toFinset :=
        mem_lcmFinset.mpr ⟨a, ha, x, List.mem_toFinset.mpr hx, rfl⟩
      constructor
      · intro h' l hl
        obtain ⟨c, hc⟩ := hB.mem_support_toCycleSum_iff.mp hl
        rcases List.mem_cons.mp hc with h1 | h2
        · cases h1; exact hbmem
        · exact h' (hB'.mem_support_toCycleSum_iff.mpr ⟨c, h2⟩)
      · intro h' l hl
        obtain ⟨c, hc⟩ := hB'.mem_support_toCycleSum_iff.mp hl
        exact h' (hB.mem_support_toCycleSum_iff.mpr ⟨c, List.mem_cons_of_mem _ hc⟩)
    · have hfalse : (memLcmSupportListCost A L b).1 = false := by
        cases h : (memLcmSupportListCost A L b).1 <;> simp_all
      rw [hfalse, ite_eq_right Bool.false_ne_true]
      refine iff_of_false Bool.false_ne_true fun hsub ↦ ?_
      have hb_supp : b ∈ (toCycleSum ((b, cb) :: B')).support :=
        hB.mem_support_toCycleSum_iff.mpr ⟨cb, List.mem_cons_self⟩
      obtain ⟨a, ha, x, hx, hax⟩ := mem_lcmFinset.mp (hsub hb_supp)
      exact hok ((memLcmSupportListCost_fst_iff hA L b).mpr
        ⟨a, ha, x, List.mem_toFinset.mp hx, hax⟩)

/-- Correctness of `isConsistentListCost` on canonical cycle lists. -/
theorem isConsistentListCost_fst_eq_true_iff {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) :
    (isConsistentListCost A B).1 = true ↔ IsConsistent (toCycleSum A) (toCycleSum B) := by
  rw [isConsistentListCost, isConsistent_iff]
  have hne_iff : ∀ L : CycleList, IsCanonCycleList L → (L.isEmpty = false ↔ toCycleSum L ≠ 0) :=
    fun L hL ↦ by
      cases L with
      | nil => simp
      | cons p rest =>
        simp only [List.isEmpty_cons, ne_eq, true_iff]
        intro h0
        have hp : p.1 ∈ (toCycleSum (p :: rest)).support :=
          hL.mem_support_toCycleSum_iff.mpr ⟨p.2, List.mem_cons_self⟩
        rw [h0, support_zero] at hp
        exact Finset.notMem_empty _ hp
  by_cases hempty : A.isEmpty = true ∨ B.isEmpty = true
  · have hcond : (A.isEmpty || B.isEmpty) = true := by
      rcases hempty with h | h <;> simp [h]
    rw [ite_eq_left hcond]; refine iff_of_false Bool.false_ne_true fun ⟨hinst, _⟩ ↦ ?_
    obtain ⟨hA0, hB0⟩ := isInstance_iff.mp hinst
    rcases hempty with h1 | h2
    · exact absurd ((hne_iff A hA).mpr hA0) (by simp [h1])
    · exact absurd ((hne_iff B hB).mpr hB0) (by simp [h2])
  · push Not at hempty
    have hA_f : A.isEmpty = false := Bool.eq_false_iff.mpr hempty.1
    have hB_f : B.isEmpty = false := Bool.eq_false_iff.mpr hempty.2
    rw [show (A.isEmpty || B.isEmpty) = false by simp [hA_f, hB_f],
      ite_eq_right Bool.false_ne_true, ← Prod.mk.eta (p := instanceSupportListCost A B)]
    dsimp only
    have hA0 : toCycleSum A ≠ 0 := (hne_iff A hA).mp hA_f
    have hB0 : toCycleSum B ≠ 0 := (hne_iff B hB).mp hB_f
    have hinst : IsInstance (toCycleSum A) (toCycleSum B) := isInstance_iff.mpr ⟨hA0, hB0⟩
    set L := (instanceSupportListCost A B).1
    have hLset : L.toFinset = instanceSupport (toCycleSum A) (toCycleSum B) :=
      (toFinset_instanceSupportListCost hA hB).1
    by_cases hLe : L.isEmpty = true
    · rw [ite_eq_left hLe]
      refine iff_of_false Bool.false_ne_true fun ⟨_, heq⟩ ↦ ?_
      have hLnil : L = [] := List.isEmpty_iff.mp hLe
      have hsup : instanceSupport (toCycleSum A) (toCycleSum B) = ∅ := by
        rw [← hLset, hLnil]; rfl
      obtain ⟨b, hb⟩ := nonempty_support_of_ne_zero hB0
      rw [← heq, hsup, mem_lcmFinset] at hb
      obtain ⟨_, _, _, h0, _⟩ := hb
      exact Finset.notMem_empty _ h0
    · rw [ite_eq_right hLe, ← Prod.mk.eta (p := allMemLcmSupportListCost A L B)]; dsimp only
      rw [allMemLcmSupportListCost_fst_iff hA hB L, hLset]
      exact ⟨fun hsub ↦ ⟨hinst,
        Finset.Subset.antisymm (lcmFinset_support_instanceSupport_subset _ _) hsub⟩,
        fun ⟨_, heq⟩ ↦ heq.symm.subset⟩

private lemma existsLcmEqInListCost_snd_le (a b : ℕ) (L : List ℕ) {M : ℕ}
    (ha : a ≤ M) (hL : ∀ x ∈ L, x ≤ M) :
    (existsLcmEqInListCost a b L).2 ≤ L.length * (2 * Nat.log 2 (2 * M + 1) + 7) + 1 := by
  induction L with
  | nil => simp [existsLcmEqInListCost]
  | cons x rest ih =>
    have hx : x ≤ M := hL x List.mem_cons_self
    have hc1 : (lcmCost a x).2 ≤ 2 * Nat.log 2 (2 * M + 1) + 5 :=
      (lcmCost_snd_le a x).trans (by
        have := Nat.log_mono_right (b := 2) (by omega : a + x + 1 ≤ 2 * M + 1); omega)
    have hc2 := ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
    rw [existsLcmEqInListCost]; dsimp only
    split_ifs <;> rw [List.length_cons, Nat.add_one_mul] <;> omega

private lemma memLcmSupportListCost_snd_le (A : CycleList) (L : List ℕ) (b M : ℕ)
    (hA : ∀ p ∈ A, p.1 ≤ M) (hL : ∀ x ∈ L, x ≤ M) :
    (memLcmSupportListCost A L b).2 ≤
      A.length * (L.length * (2 * Nat.log 2 (2 * M + 1) + 7) + 3) + 1 := by
  induction A with
  | nil => simp [memLcmSupportListCost]
  | cons p A' ih =>
    have hc1 := existsLcmEqInListCost_snd_le p.1 b L (hA p List.mem_cons_self) hL
    have hc2 := ih fun q hq ↦ hA q (List.mem_cons_of_mem _ hq)
    rw [memLcmSupportListCost]; dsimp only
    split_ifs <;> rw [List.length_cons, Nat.add_one_mul] <;> omega

private lemma allMemLcmSupportListCost_snd_le (A B : CycleList) (L : List ℕ) (M : ℕ)
    (hA : ∀ p ∈ A, p.1 ≤ M) (hL : ∀ x ∈ L, x ≤ M) :
    (allMemLcmSupportListCost A L B).2 ≤
      B.length * (A.length * (L.length * (2 * Nat.log 2 (2 * M + 1) + 7) + 3) + 3) + 1 := by
  induction B with
  | nil => simp [allMemLcmSupportListCost]
  | cons q B' ih =>
    have hc1 := memLcmSupportListCost_snd_le A L q.1 M hA hL
    have hc2 := ih
    rw [allMemLcmSupportListCost]; dsimp only
    split_ifs <;> rw [List.length_cons, Nat.add_one_mul] <;> omega

/-- Quadratic $O(|B|^2)$ step bound for `isConsistentListCost` on canonical lists with `1 ≤ |B|`,
independent of `|A|`. -/
theorem isConsistentListCost_snd_le_of_pos {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hBpos : 1 ≤ (toCycleSum B).size) :
    (isConsistentListCost A B).2 ≤ 48 * (toCycleSum B).size ^ 2 := by
  set Asz := (toCycleSum A).size; set Bsz := (toCycleSum B).size
  have h1_le : 1 ≤ Bsz ^ 2 := Nat.one_le_pow 2 _ hBpos
  rw [isConsistentListCost]
  by_cases h1 : (A.isEmpty || B.isEmpty) = true
  · rw [ite_eq_left h1]; dsimp only; omega
  · rw [ite_eq_right h1, ← Prod.mk.eta (p := instanceSupportListCost A B)]; dsimp only
    have hcL := instanceSupportListCost_snd_le_of_pos hA hB hBpos
    set L := (instanceSupportListCost A B).1
    by_cases h2 : L.isEmpty = true
    · rw [ite_eq_left h2]; dsimp only
      change (instanceSupportListCost A B).2 + 1 ≤ 48 * (toCycleSum B).size ^ 2
      linarith [hcL, h1_le]
    · rw [ite_eq_right h2, ← Prod.mk.eta (p := allMemLcmSupportListCost A L B)]; dsimp only
      have hLempty : L ≠ [] := fun h ↦ by simp [h] at h2
      obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil L hLempty
      have hx₀' := (mem_instanceSupportListCost_iff hA hB x₀).mp hx₀
      have hApos : 0 < Asz := by
        by_contra h0; have h0' : Asz = 0 := by omega
        have hle := (mem_instanceSupport.mp hx₀').2.1
        rw [show (toCycleSum A).size = 0 from h0', Nat.div_zero] at hle
        have := (mem_instanceSupport.mp hx₀').1; omega
      have hAB : Asz ≤ Bsz := by
        simpa using (Nat.le_div_iff_mul_le hApos).mp
          (le_trans (mem_instanceSupport.mp hx₀').1 (mem_instanceSupport.mp hx₀').2.1)
      have hLmax : ∀ x ∈ L, x ≤ Bsz := fun x hx ↦
        ((mem_instanceSupport.mp ((mem_instanceSupportListCost_iff hA hB x).mp hx)).2.1).trans
          (Nat.div_le_self Bsz Asz)
      have hLlen : L.length ≤ Bsz / Asz := by
        rw [(toFinset_instanceSupportListCost hA hB).2.2]
        calc (instanceSupport (toCycleSum A) (toCycleSum B)).card
            ≤ (Finset.Icc 1 (Bsz / Asz)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = Bsz / Asz := by simp [Nat.card_Icc]
      have hA_len : A.length ≤ Asz := length_le_size_of_isCanon hA
      have hB_len : B.length ≤ Bsz := length_le_size_of_isCanon hB
      have hAL_le : A.length * L.length ≤ Bsz :=
        (Nat.mul_le_mul hA_len hLlen).trans (Nat.mul_div_le Bsz Asz)
      have hBlog : B.length * Nat.log 2 (2 * Bsz + 1) ≤ 4 * Bsz :=
        mul_log_le_of_sq_le (length_sq_le_two_mul_size hB) le_rfl hBpos
      have hchk := allMemLcmSupportListCost_snd_le A B L Bsz
        (fun _ hp ↦ (key_le_size_of_isCanon' hA hp).trans hAB) hLmax
      have hexp :
          B.length * (A.length * (L.length * (2 * Nat.log 2 (2 * Bsz + 1) + 7) + 3) + 3) =
            2 * (A.length * L.length) * (B.length * Nat.log 2 (2 * Bsz + 1)) +
              7 * (A.length * L.length) * B.length + 3 * B.length * A.length +
              3 * B.length := by ring
      rw [hexp] at hchk
      have ht1 : A.length * L.length * (B.length * Nat.log 2 (2 * Bsz + 1)) ≤ Bsz * (4 * Bsz) :=
        Nat.mul_le_mul hAL_le hBlog
      have ht2 : A.length * L.length * B.length ≤ Bsz * Bsz := Nat.mul_le_mul hAL_le hB_len
      have ht3 : B.length * A.length ≤ Bsz * Bsz := Nat.mul_le_mul hB_len (hA_len.trans hAB)
      nlinarith

/-- Unconditional quadratic $O((|B| + 1)^2)$ step bound for `isConsistentListCost`, independent of
`|A|`. -/
theorem isConsistentListCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) :
    (isConsistentListCost A B).2 ≤ 48 * ((toCycleSum B).size + 1) ^ 2 := by
  by_cases hBpos : 1 ≤ (toCycleSum B).size
  · exact (isConsistentListCost_snd_le_of_pos hA hB hBpos).trans
      (Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left (Nat.le_succ _) 2))
  · have hBnil : B = [] := by
      cases B with
      | nil => rfl
      | cons q rest =>
        have hpos := (hB.pos_of_mem List.mem_cons_self).1
        have hkey := key_le_size_of_isCanon' hB (List.mem_cons_self (a := q))
        omega
    simp [isConsistentListCost, hBnil]

/-! ### Enumerating Restricted Canonical Cycle Lists and Brute Force on $L(A, B)$ -/

mutual
/-- Recursive enumerator producing `(cands, cost)` for canonical `CycleList`s supported in `L`
with total size equal to `rem` (if `exact = true`) or at most `rem` (if `exact = false`). -/
def enumRestrictedCyclesAuxCost (exact : Bool) : List ℕ → ℕ → List CycleList × ℕ
  | [], rem =>
    if exact then if rem = 0 then ([[]], 1) else ([], 1) else ([[]], 1)
  | x :: rest, rem =>
    if x = 0 then ([], 1) else enumRestrictedBranchCost exact x rest rem (rem / x)

/-- Branch helper iterating `c = 0 .. k` in `enumRestrictedCyclesAuxCost`. -/
def enumRestrictedBranchCost (exact : Bool) (x : ℕ) (rest : List ℕ) (rem : ℕ) :
    ℕ → List CycleList × ℕ
  | 0 =>
    let (res, c₁) := enumRestrictedCyclesAuxCost exact rest rem
    (res, c₁ + 1)
  | k + 1 =>
    let (prev, c₁) := enumRestrictedBranchCost exact x rest rem k
    let (sub, c₂) := enumRestrictedCyclesAuxCost exact rest (rem - x * (k + 1))
    let mapped := sub.map fun tail ↦ (x, k + 1) :: tail
    (mapped ++ prev, c₁ + c₂ + sub.length + 1)
end

private lemma coeff_head_le_of_branch {exact : Bool} {x : ℕ} (hx : 0 < x) {rest : List ℕ}
    (hrest : ∀ y ∈ rest, x < y) (rem k : ℕ)
    (hsub : ∀ r : ℕ, ∀ L ∈ (enumRestrictedCyclesAuxCost exact rest r).1,
      IsCanonCycleList L ∧ ∀ y ∈ L, y.1 ∈ rest) :
    ∀ L ∈ (enumRestrictedBranchCost exact x rest rem k).1,
      (toCycleSum L).coeff x ≤ k := by
  intro L hmem
  induction k generalizing L with
  | zero =>
    rw [enumRestrictedBranchCost] at hmem; dsimp only at hmem
    have h0 : (toCycleSum L).coeff x = 0 := coeff_toCycleSum_eq_zero fun y hy ↦
      (hrest y.1 ((hsub rem L hmem).2 y hy)).ne'
    omega
  | succ k ih =>
    rw [enumRestrictedBranchCost] at hmem; dsimp only at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp h1
      obtain ⟨ht_c, ht_y⟩ := hsub (rem - x * (k + 1)) tail htail
      have hcan : IsCanonCycleList ((x, k + 1) :: tail) :=
        isCanonCycleList_cons.mpr ⟨⟨hx, Nat.succ_pos k⟩, ht_c, fun q hq ↦ hrest q.1 (ht_y q hq)⟩
      rw [hcan.coeff_toCycleSum_of_mem List.mem_cons_self]
    · exact Nat.le_trans (ih L h2) (Nat.le_succ k)

private lemma enumRestrictedBranchCost_spec (exact : Bool) {x : ℕ} (hx : 0 < x) {rest : List ℕ}
    (hrest_gt : ∀ y ∈ rest, x < y)
    (ih : ∀ r : ℕ,
      (∀ L ∈ (enumRestrictedCyclesAuxCost exact rest r).1,
        IsCanonCycleList L ∧ (∀ y ∈ L, y.1 ∈ rest) ∧
          (if exact then (toCycleSum L).size = r else (toCycleSum L).size ≤ r)) ∧
      (enumRestrictedCyclesAuxCost exact rest r).1.Nodup ∧
      ∀ X : CycleSum, X.support ⊆ rest.toFinset →
        (if exact then X.size = r else X.size ≤ r) →
        ∃ L ∈ (enumRestrictedCyclesAuxCost exact rest r).1, toCycleSum L = X) :
    ∀ rem k : ℕ, x * k ≤ rem →
      (∀ L ∈ (enumRestrictedBranchCost exact x rest rem k).1,
        IsCanonCycleList L ∧ (∀ y ∈ L, y.1 ∈ x :: rest) ∧
          (if exact then (toCycleSum L).size = rem else (toCycleSum L).size ≤ rem)) ∧
      (enumRestrictedBranchCost exact x rest rem k).1.Nodup ∧
      ∀ X : CycleSum, X.support ⊆ (x :: rest).toFinset → X.coeff x ≤ k →
        (if exact then X.size = rem else X.size ≤ rem) →
        ∃ L ∈ (enumRestrictedBranchCost exact x rest rem k).1, toCycleSum L = X := by
  intro rem k hk
  induction k with
  | zero =>
    obtain ⟨hL, hnd, hcov⟩ := ih rem
    rw [enumRestrictedBranchCost]; dsimp only
    refine ⟨fun L hmem ↦ ?_, hnd, fun X hsupp hcx hsz ↦ ?_⟩
    · obtain ⟨hLc, hLy, hLsz⟩ := hL L hmem
      exact ⟨hLc, fun y hy ↦ List.mem_cons_of_mem _ (hLy y hy), hLsz⟩
    · have hx0 : X.coeff x = 0 := by omega
      have hsupp' : X.support ⊆ rest.toFinset := fun y hy ↦ by
        have hy' := List.mem_toFinset.mp (hsupp hy)
        rcases List.mem_cons.mp hy' with rfl | hyr
        · exact absurd (mem_support_iff.mp hy) (by omega)
        · exact List.mem_toFinset.mpr hyr
      exact hcov X hsupp' hsz
  | succ k ihk =>
    obtain ⟨hprev_L, hprev_nd, hprev_cov⟩ :=
      ihk (Nat.le_trans (Nat.mul_le_mul_left x (Nat.le_succ k)) hk)
    obtain ⟨hsub_L, hsub_nd, hsub_cov⟩ := ih (rem - x * (k + 1))
    rw [enumRestrictedBranchCost]; dsimp only
    have hmap_L : ∀ L ∈ (enumRestrictedCyclesAuxCost exact rest (rem - x * (k + 1))).1.map
        (fun tail ↦ (x, k + 1) :: tail),
        IsCanonCycleList L ∧ (∀ y ∈ L, y.1 ∈ x :: rest) ∧
          (if exact then (toCycleSum L).size = rem else (toCycleSum L).size ≤ rem) := by
      rintro L' hL'
      obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hL'
      obtain ⟨ht_c, ht_y, ht_sz⟩ := hsub_L tail htail
      refine ⟨isCanonCycleList_cons.mpr ⟨⟨hx, Nat.succ_pos k⟩, ht_c, fun q hq ↦
        hrest_gt q.1 (ht_y q hq)⟩, fun y hy ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ht_y y hy')
      · rw [toCycleSum_cons, size.map_add, map_nsmul, smul_eq_mul, size_cycle, mul_comm (k + 1) x]
        cases exact <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht_sz ⊢ <;> omega
    refine ⟨fun L hmem ↦ ?_, ?_, fun X hsupp hcx hsz ↦ ?_⟩
    · rcases List.mem_append.mp hmem with h1 | h2
      · exact hmap_L L h1
      · exact hprev_L L h2
    · refine List.nodup_append.mpr ⟨hsub_nd.map fun _ _ h ↦ (List.cons.inj h).2, hprev_nd, ?_⟩
      rintro L₁ hL1 L₂ hL2 heq
      obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hL1
      have hk1 : (toCycleSum ((x, k + 1) :: tail)).coeff x = k + 1 :=
        (hmap_L _ (List.mem_map_of_mem htail)).1.coeff_toCycleSum_of_mem List.mem_cons_self
      have hle := coeff_head_le_of_branch hx hrest_gt rem k
        (fun r L hmem ↦ ⟨(ih r).1 L hmem |>.1, (ih r).1 L hmem |>.2.1⟩) L₂ hL2
      rw [heq] at hk1
      omega
    · by_cases hxk : X.coeff x ≤ k
      · obtain ⟨L, hLmem, hLeq⟩ := hprev_cov X hsupp hxk hsz
        exact ⟨L, List.mem_append_right _ hLmem, hLeq⟩
      · have hceq : X.coeff x = k + 1 := by omega
        have hle_X : (k + 1) • cycle x ≤ X := hceq ▸ nsmul_cycle_le_of_le_coeff le_rfl
        set X' := X - (k + 1) • cycle x
        have hX'add : (k + 1) • cycle x + X' = X := add_tsub_cancel_of_le hle_X
        have hX'supp : X'.support ⊆ rest.toFinset := fun y hy ↦ by
          have hyX : y ∈ X.support := support_tsub_subset ((k + 1) • cycle x) X hy
          rcases List.mem_cons.mp (List.mem_toFinset.mp (hsupp hyX)) with rfl | hyr
          · have hc0 := mem_support_iff.mp hy
            rw [coeff_tsub, coeff_nsmul, coeff_cycle_self hx, mul_one, hceq, Nat.sub_self] at hc0
            omega
          · exact List.mem_toFinset.mpr hyr
        have hX'sz : (if exact then X'.size = rem - x * (k + 1)
            else X'.size ≤ rem - x * (k + 1)) := by
          have haddsz : x * (k + 1) + X'.size = X.size := by
            have := congrArg size hX'add
            rw [size.map_add, map_nsmul, smul_eq_mul, size_cycle, mul_comm (k + 1) x] at this
            exact this
          cases exact <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsz ⊢ <;> omega
        obtain ⟨tail, htail, hteq⟩ := hsub_cov X' hX'supp hX'sz
        refine ⟨(x, k + 1) :: tail, List.mem_append_left _ (List.mem_map_of_mem htail), ?_⟩
        rw [toCycleSum_cons, hteq, hX'add]

/-- Correctness and uniqueness specification for `enumRestrictedCyclesAuxCost`. -/
theorem enumRestrictedCyclesAuxCost_spec (exact : Bool) :
    ∀ (L : List ℕ), L.IsChain (· < ·) → (∀ y ∈ L, 0 < y) → ∀ r : ℕ,
      (∀ C ∈ (enumRestrictedCyclesAuxCost exact L r).1,
        IsCanonCycleList C ∧ (∀ y ∈ C, y.1 ∈ L) ∧
          (if exact then (toCycleSum C).size = r else (toCycleSum C).size ≤ r)) ∧
      (enumRestrictedCyclesAuxCost exact L r).1.Nodup ∧
      ∀ X : CycleSum, X.support ⊆ L.toFinset →
        (if exact then X.size = r else X.size ≤ r) →
        ∃ C ∈ (enumRestrictedCyclesAuxCost exact L r).1, toCycleSum C = X := by
  intro L
  induction L with
  | nil =>
    intro _ _ r
    rw [enumRestrictedCyclesAuxCost]
    cases exact
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.nodup_singleton,
        List.toFinset_nil, Finset.subset_empty, support_eq_empty_iff]
      refine ⟨fun C hC ↦ ?_, trivial, fun X hX _ ↦ ⟨[], rfl, by simp [hX]⟩⟩
      subst hC; exact ⟨isCanonCycleList_nil, fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩
    · simp only [↓reduceIte, List.toFinset_nil, Finset.subset_empty, support_eq_empty_iff]
      by_cases hr : r = 0
      · subst hr; simp only [↓reduceIte, List.mem_singleton, List.nodup_singleton]
        refine ⟨fun C hC ↦ ?_, trivial, fun X hX _ ↦ ⟨[], rfl, by simp [hX]⟩⟩
        subst hC; exact ⟨isCanonCycleList_nil, fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩
      · simp only [hr, ↓reduceIte]
        refine ⟨fun _ h ↦ False.elim (List.not_mem_nil h), List.nodup_nil, fun X hX0 hXsz ↦ ?_⟩
        subst hX0; simp at hXsz; exact False.elim (hr hXsz.symm)
  | cons x rest ih =>
    intro hchain hpos r
    have hx : 0 < x := hpos x List.mem_cons_self
    have hrest_gt : ∀ y ∈ rest, x < y := (List.pairwise_cons.mp hchain.pairwise).1
    have ih' := ih hchain.tail fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy)
    rw [enumRestrictedCyclesAuxCost, ite_eq_right hx.ne']
    obtain ⟨hL, hnd, hcov⟩ := enumRestrictedBranchCost_spec exact hx hrest_gt ih' r (r / x)
      (Nat.mul_div_le r x)
    refine ⟨hL, hnd, fun X hsupp hsz ↦ hcov X hsupp ?_ hsz⟩
    have hmul_le := mul_coeff_le_size X x
    have hXle : X.size ≤ r := by
      cases exact <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsz <;> omega
    exact (Nat.le_div_iff_mul_le hx).mpr (by rw [mul_comm]; exact hmul_le.trans hXle)

private def boxProd (L : List ℕ) (cap : ℕ) : ℕ :=
  (L.map fun x ↦ cap / x + 1).prod

private lemma one_le_boxProd (L : List ℕ) (cap : ℕ) : 1 ≤ boxProd L cap := by
  induction L with
  | nil => simp [boxProd]
  | cons x rest ih =>
    rw [boxProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (Nat.succ_pos _) ih

private lemma enumRestrictedBranchCost_bounds (exact : Bool) {x : ℕ} (_hx : 0 < x)
    {rest : List ℕ} {cap : ℕ}
    (ih : ∀ r, r ≤ cap →
      (enumRestrictedCyclesAuxCost exact rest r).1.length ≤ boxProd rest cap ∧
        (enumRestrictedCyclesAuxCost exact rest r).2 ≤
          5 * (rest.length + 1) * boxProd rest cap) :
    ∀ rem k : ℕ, rem ≤ cap → x * k ≤ rem →
      (enumRestrictedBranchCost exact x rest rem k).1.length ≤ (k + 1) * boxProd rest cap ∧
        (enumRestrictedBranchCost exact x rest rem k).2 ≤
          (k + 1) * (5 * (rest.length + 1) + 2) * boxProd rest cap := by
  intro rem k hrem hxk
  induction k with
  | zero =>
    obtain ⟨hlen, hcost⟩ := ih rem hrem
    have hbp := one_le_boxProd rest cap
    rw [enumRestrictedBranchCost]; dsimp only
    have hmul : 5 * (rest.length + 1) * boxProd rest cap + 1 ≤
        (0 + 1) * (5 * (rest.length + 1) + 2) * boxProd rest cap := by
      calc 5 * (rest.length + 1) * boxProd rest cap + 1
          ≤ 5 * (rest.length + 1) * boxProd rest cap + 2 * boxProd rest cap := by omega
        _ = (0 + 1) * (5 * (rest.length + 1) + 2) * boxProd rest cap := by ring
    exact ⟨hlen.trans (by omega), Nat.le_trans (by omega) hmul⟩
  | succ k ihk =>
    obtain ⟨hplen, hpcost⟩ :=
      ihk (Nat.le_trans (Nat.mul_le_mul_left x (Nat.le_succ k)) hxk)
    obtain ⟨hslen, hscost⟩ := ih (rem - x * (k + 1)) (Nat.le_trans (Nat.sub_le _ _) hrem)
    have hbp := one_le_boxProd rest cap
    rw [enumRestrictedBranchCost]; dsimp only
    rw [List.length_append, List.length_map]
    constructor
    · rw [Nat.add_one_mul (k + 1)]; omega
    · have hexp1 : (k + 1 + 1) * (5 * (rest.length + 1) + 2) * boxProd rest cap =
          (k + 1) * (5 * (rest.length + 1) + 2) * boxProd rest cap +
            (5 * (rest.length + 1) + 2) * boxProd rest cap := by ring
      have hexp2 : (5 * (rest.length + 1) + 2) * boxProd rest cap =
          5 * (rest.length + 1) * boxProd rest cap + 2 * boxProd rest cap := by ring
      omega

private lemma enumRestrictedCyclesAuxCost_boxProd_bounds (exact : Bool) (cap : ℕ) :
    ∀ (L : List ℕ), (∀ y ∈ L, 0 < y) → ∀ rem, rem ≤ cap →
      (enumRestrictedCyclesAuxCost exact L rem).1.length ≤ boxProd L cap ∧
        (enumRestrictedCyclesAuxCost exact L rem).2 ≤ 5 * (L.length + 1) * boxProd L cap := by
  intro L
  induction L with
  | nil =>
    intro _ rem _
    rw [enumRestrictedCyclesAuxCost, boxProd]
    cases exact <;> split_ifs <;> simp
  | cons x rest ih =>
    intro hpos rem hrem
    have hx := hpos x List.mem_cons_self
    have ih' := ih fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy)
    rw [enumRestrictedCyclesAuxCost, ite_eq_right hx.ne']
    obtain ⟨hlen, hcost⟩ := enumRestrictedBranchCost_bounds exact hx ih' rem (rem / x) hrem
      (Nat.mul_div_le rem x)
    have hdiv : rem / x + 1 ≤ cap / x + 1 := Nat.add_le_add_right (Nat.div_le_div_right hrem) 1
    have hbp : boxProd (x :: rest) cap = (cap / x + 1) * boxProd rest cap := by
      simp [boxProd]
    rw [hbp]
    constructor
    · exact hlen.trans (Nat.mul_le_mul_right _ hdiv)
    · have h5 : 5 * (rest.length + 1) + 2 ≤ 5 * ((x :: rest).length + 1) := by
        rw [List.length_cons]; omega
      calc (enumRestrictedBranchCost exact x rest rem (rem / x)).2
          ≤ (rem / x + 1) * (5 * (rest.length + 1) + 2) * boxProd rest cap := hcost
        _ ≤ (cap / x + 1) * (5 * ((x :: rest).length + 1)) * boxProd rest cap :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hdiv h5)
        _ = 5 * ((x :: rest).length + 1) * ((cap / x + 1) * boxProd rest cap) := by ring

private lemma boxProd_le_of_two_le (rest : List ℕ) (hrest : ∀ y ∈ rest, 2 ≤ y)
    {cap : ℕ} (hcap : 1 ≤ cap) : boxProd rest cap ≤ cap ^ rest.length := by
  induction rest with
  | nil => simp [boxProd]
  | cons y rest' ih =>
    have hy := hrest y List.mem_cons_self
    have hfac : cap / y + 1 ≤ cap := by
      rcases eq_or_lt_of_le hcap with rfl | hcap2
      · rw [Nat.div_eq_of_lt (by omega)]
      · have : cap / y ≤ cap / 2 := Nat.div_le_div_left hy (by decide)
        omega
    rw [boxProd, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul hfac (ih fun z hz ↦ hrest z (List.mem_cons_of_mem _ hz))

private lemma boxProd_le_two_mul_pow (L : List ℕ) (hchain : L.IsChain (· < ·))
    (hpos : ∀ y ∈ L, 0 < y) {cap : ℕ} (hcap : 1 ≤ cap) :
    boxProd L cap ≤ 2 * cap ^ L.length := by
  cases L with
  | nil => simp [boxProd]
  | cons x rest =>
    have hx : cap / x + 1 ≤ 2 * cap := by
      have := Nat.div_le_self cap x; omega
    have hrest : ∀ y ∈ rest, 2 ≤ y := fun y hy ↦ by
      have h1 := hpos x List.mem_cons_self
      have h2 := (List.pairwise_cons.mp hchain.pairwise).1 y hy
      omega
    rw [boxProd, List.map_cons, List.prod_cons, List.length_cons, pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul hx (boxProd_le_of_two_le rest hrest hcap)

/-- Output-length bound for `enumRestrictedCyclesAuxCost`: at most `2 * cap ^ L.length`. -/
theorem enumRestrictedCyclesAuxCost_length_le (exact : Bool) (L : List ℕ)
    (hchain : L.IsChain (· < ·)) (hpos : ∀ y ∈ L, 0 < y) {rem cap : ℕ}
    (hrem : rem ≤ cap) (hcap : 1 ≤ cap) :
    (enumRestrictedCyclesAuxCost exact L rem).1.length ≤ 2 * cap ^ L.length :=
  (enumRestrictedCyclesAuxCost_boxProd_bounds exact cap L hpos rem hrem).1.trans
    (boxProd_le_two_mul_pow L hchain hpos hcap)

/-- Step-count bound for `enumRestrictedCyclesAuxCost`: at most
`10 * (L.length + 1) * cap ^ L.length`. -/
theorem enumRestrictedCyclesAuxCost_snd_le (exact : Bool) (L : List ℕ)
    (hchain : L.IsChain (· < ·)) (hpos : ∀ y ∈ L, 0 < y) {rem cap : ℕ}
    (hrem : rem ≤ cap) (hcap : 1 ≤ cap) :
    (enumRestrictedCyclesAuxCost exact L rem).2 ≤ 10 * (L.length + 1) * cap ^ L.length := by
  have h1 := (enumRestrictedCyclesAuxCost_boxProd_bounds exact cap L hpos rem hrem).2
  have h2 := boxProd_le_two_mul_pow L hchain hpos hcap
  calc (enumRestrictedCyclesAuxCost exact L rem).2
      ≤ 5 * (L.length + 1) * boxProd L cap := h1
    _ ≤ 5 * (L.length + 1) * (2 * cap ^ L.length) := Nat.mul_le_mul_left _ h2
    _ = 10 * (L.length + 1) * cap ^ L.length := by ring

/-- Filter candidate canonical lists `cands` for those satisfying `A * X = B`. -/
def filterSolCyclesCost (A B : CycleList) : List CycleList → List CycleList × ℕ
  | [] => ([], 1)
  | X :: rest =>
    let (AX, c₁) := cycleListMulCost A X
    let (ok, c₂) := cycleListEqCost AX B
    let (tail, c₃) := filterSolCyclesCost A B rest
    ((if ok then X :: tail else tail), c₁ + c₂ + c₃ + 1)

/-- Correctness, duplicate-preservation, and completeness of `filterSolCyclesCost`. -/
theorem filterSolCyclesCost_spec {A B : CycleList} (_hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (cands : List CycleList)
    (hcands : ∀ X ∈ cands, IsCanonCycleList X) :
    (∀ X ∈ (filterSolCyclesCost A B cands).1,
      X ∈ cands ∧ IsCanonCycleList X ∧ toCycleSum A * toCycleSum X = toCycleSum B) ∧
    (cands.Nodup → (filterSolCyclesCost A B cands).1.Nodup) ∧
    (∀ X ∈ cands, toCycleSum A * toCycleSum X = toCycleSum B →
      X ∈ (filterSolCyclesCost A B cands).1) := by
  induction cands with
  | nil => simp [filterSolCyclesCost]
  | cons X rest ih =>
    have hX := hcands X List.mem_cons_self
    obtain ⟨hmem_ih, hnd_ih, hcov_ih⟩ := ih fun Y hY ↦ hcands Y (List.mem_cons_of_mem _ hY)
    rw [filterSolCyclesCost]; dsimp only
    have hAX_can : IsCanonCycleList (cycleListMulCost A X).1 :=
      isCanonCycleList_cycleListMulCost A X
    have hAX_eq : toCycleSum (cycleListMulCost A X).1 = toCycleSum A * toCycleSum X :=
      toCycleSum_cycleListMulCost A X
    have heq_iff : (cycleListEqCost (cycleListMulCost A X).1 B).1 = true ↔
        toCycleSum A * toCycleSum X = toCycleSum B := by
      rw [cycleListEqCost_fst_eq_true_iff_toCycleSum hAX_can hB, hAX_eq]
    by_cases hok : (cycleListEqCost (cycleListMulCost A X).1 B).1 = true
    · rw [ite_eq_left hok]
      refine ⟨fun Y hY ↦ ?_, fun hnd ↦ ?_, fun Y hY heq ↦ ?_⟩
      · rcases List.mem_cons.mp hY with rfl | hY'
        · exact ⟨List.mem_cons_self, hX, heq_iff.mp hok⟩
        · obtain ⟨hm, hc, he⟩ := hmem_ih Y hY'
          exact ⟨List.mem_cons_of_mem _ hm, hc, he⟩
      · obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        exact List.nodup_cons.mpr ⟨fun hmem ↦ hnot (hmem_ih X hmem).1, hnd_ih hnd'⟩
      · rcases List.mem_cons.mp hY with rfl | hY'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hcov_ih Y hY' heq)
    · have hfalse : (cycleListEqCost (cycleListMulCost A X).1 B).1 = false := by
        cases h : (cycleListEqCost (cycleListMulCost A X).1 B).1 <;> simp_all
      rw [hfalse, ite_eq_right Bool.false_ne_true]
      refine ⟨fun Y hY ↦ ?_, fun hnd ↦ hnd_ih (List.nodup_cons.mp hnd).2, fun Y hY heq ↦ ?_⟩
      · obtain ⟨hm, hc, he⟩ := hmem_ih Y hY
        exact ⟨List.mem_cons_of_mem _ hm, hc, he⟩
      · rcases List.mem_cons.mp hY with rfl | hY'
        · exact False.elim (hok (heq_iff.mpr heq))
        · exact hcov_ih Y hY' heq

/-- Linear-per-candidate $O(|B|)$ step bound for `filterSolCyclesCost` when each candidate `X`
satisfies `|A| * |X| ≤ |B|`. -/
theorem filterSolCyclesCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hBpos : 1 ≤ (toCycleSum B).size) (cands : List CycleList)
    (hcands : ∀ X ∈ cands, IsCanonCycleList X ∧ (toCycleSum A).size * (toCycleSum X).size ≤
      (toCycleSum B).size) :
    (filterSolCyclesCost A B cands).2 ≤ cands.length * (76 * (toCycleSum B).size) + 1 := by
  induction cands with
  | nil => simp [filterSolCyclesCost]
  | cons X rest ih =>
    obtain ⟨hX, hmul⟩ := hcands X List.mem_cons_self
    have hc1 := cycleListMulCost_snd_le_of_mul_size_le hA hX hmul hBpos
    have hc2 : (cycleListEqCost (cycleListMulCost A X).1 B).2 ≤ (toCycleSum B).size + 1 :=
      (cycleListEqCost_snd_le _ B).trans (by
        have := length_le_size_of_isCanon hB; omega)
    have hc3 := ih fun Y hY ↦ hcands Y (List.mem_cons_of_mem _ hY)
    rw [filterSolCyclesCost]; dsimp only
    rw [List.length_cons, Nat.add_one_mul]
    omega

/-- Computable brute-force solver on the instance support $L(A, B)$. Returns `(sols, cost)` where
`sols` lists all canonical `CycleList` solutions to `toCycleSum A * toCycleSum X = toCycleSum B`. -/
def bruteSupportSolveCost (A B : CycleList) : List CycleList × ℕ :=
  let (Bsz, cB) := cycleSizeCost B
  match cycleSizeBoundedCost A Bsz with
  | (none, cA) => (if Bsz = 0 then [[]] else [], cB + cA + 1)
  | (some Asz, cA) =>
    if Asz = 0 then ([], cB + cA + 1)
    else if Bsz = 0 then ([[]], cB + cA + 1)
    else if Bsz < Asz ∨ Bsz % Asz ≠ 0 then ([], cB + cA + 1)
    else
      let (L, cL) := instanceSupportListCost A B
      let n := Bsz / Asz
      let (cands, cEnum) := enumRestrictedCyclesAuxCost true L n
      let (sols, cFilt) := filterSolCyclesCost A B cands
      (sols, cB + cA + cL + cEnum + cFilt + 1)

/-- Correctness specification for `bruteSupportSolveCost`. -/
theorem bruteSupportSolveCost_spec {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) :
    (∀ X ∈ (bruteSupportSolveCost A B).1, IsCanonCycleList X) ∧
      ((bruteSupportSolveCost A B).1.map toCycleSum).Nodup ∧
      ((bruteSupportSolveCost A B).1.map toCycleSum).toFinset =
        solutions (toCycleSum A) (toCycleSum B) := by
  rw [bruteSupportSolveCost]; dsimp only
  rw [cycleSizeCost_fst, ← Prod.mk.eta (p := cycleSizeBoundedCost A (toCycleSum B).size)]
  set Asz := (toCycleSum A).size; set Bsz := (toCycleSum B).size
  by_cases hlt : Bsz < Asz
  · rw [cycleSizeBoundedCost_fst_eq, ite_eq_right (fun h ↦ absurd h.2 (not_le_of_gt hlt))]
    dsimp only
    have hA0 : toCycleSum A ≠ 0 := fun h ↦ by simp [Asz, h] at hlt
    by_cases hB0 : Bsz = 0
    · rw [ite_eq_left hB0]
      have hBzero : toCycleSum B = 0 := size_eq_zero_iff.mp hB0
      refine ⟨fun X hX ↦ (List.mem_singleton.mp hX) ▸ isCanonCycleList_nil, by simp, ?_⟩
      ext X
      simp only [List.map_cons, List.map_nil, toCycleSum_nil, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.mem_singleton, mem_solutions_iff hA0, hBzero]
      exact ⟨fun h ↦ by simp [h],
        fun h ↦ (eq_zero_or_eq_zero_of_mul_eq_zero h).resolve_left hA0⟩
    · rw [ite_eq_right hB0]
      have hBpos : 0 < Bsz := Nat.pos_of_ne_zero hB0
      refine ⟨fun _ h ↦ False.elim (List.not_mem_nil h), List.nodup_nil, ?_⟩
      symm
      rw [List.map_nil, List.toFinset_nil, Finset.eq_empty_iff_forall_notMem]
      intro X hX
      exact absurd (Nat.le_of_dvd hBpos (size_eq_div_of_mem_solutions hA0 hX).2) (by omega)
  · rw [cycleSizeBoundedCost_fst_eq, ite_eq_left ⟨hA, not_lt.mp hlt⟩]; dsimp only
    by_cases hA0_sz : Asz = 0
    · rw [ite_eq_left hA0_sz]
      have hAzero : toCycleSum A = 0 := size_eq_zero_iff.mp hA0_sz
      refine ⟨fun _ h ↦ False.elim (List.not_mem_nil h), List.nodup_nil, ?_⟩
      rw [List.map_nil, List.toFinset_nil, hAzero]
      change (∅ : Finset CycleSum) = if (0 : CycleSum) = 0 then ∅ else _
      exact (ite_eq_left rfl).symm
    · have hA0 : toCycleSum A ≠ 0 := fun h ↦ hA0_sz (by simp [Asz, h])
      rw [ite_eq_right hA0_sz, ite_eq_right (by omega : Bsz ≠ 0)]
      have hBpos : 0 < Bsz := by omega
      by_cases hmod : Bsz % Asz ≠ 0
      · rw [ite_eq_left (Or.inr hmod)]
        refine ⟨fun _ h ↦ False.elim (List.not_mem_nil h), List.nodup_nil, ?_⟩
        symm
        rw [List.map_nil, List.toFinset_nil, Finset.eq_empty_iff_forall_notMem]
        intro X hX
        exact hmod (Nat.mod_eq_zero_of_dvd (size_eq_div_of_mem_solutions hA0 hX).2)
      · rw [ite_eq_right (not_or.mpr ⟨hlt, hmod⟩),
          ← Prod.mk.eta (p := instanceSupportListCost A B)]; dsimp only
        rw [← Prod.mk.eta (p := enumRestrictedCyclesAuxCost true (instanceSupportListCost A B).1
            (Bsz / Asz))]; dsimp only
        rw [← Prod.mk.eta (p := filterSolCyclesCost A B
            (enumRestrictedCyclesAuxCost true (instanceSupportListCost A B).1 (Bsz / Asz)).1)]
        dsimp only
        set L := (instanceSupportListCost A B).1
        have hLchain : L.IsChain (· < ·) := isChain_lt_instanceSupportListCost A B
        have hLpos : ∀ y ∈ L, 0 < y := fun y hy ↦
          pos_of_mem_instanceSupport ((mem_instanceSupportListCost_iff hA hB y).mp hy)
        have hLset : L.toFinset = instanceSupport (toCycleSum A) (toCycleSum B) :=
          (toFinset_instanceSupportListCost hA hB).1
        obtain ⟨hE_L, hE_nd, hE_cov⟩ :=
          enumRestrictedCyclesAuxCost_spec true L hLchain hLpos (Bsz / Asz)
        set cands := (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).1
        obtain ⟨hF_mem, hF_nd, hF_cov⟩ :=
          filterSolCyclesCost_spec hA hB cands fun X hX ↦ (hE_L X hX).1
        refine ⟨fun X hX ↦ (hF_mem X hX).2.1, ?_, ?_⟩
        · exact (hF_nd hE_nd).map_on fun X hX Y hY ↦
            toCycleSum_injective_on_isCanonCycleList (hF_mem X hX).2.1 (hF_mem Y hY).2.1
        · ext S
          rw [List.mem_toFinset, List.mem_map, mem_solutions_iff hA0]
          constructor
          · rintro ⟨X, hX, rfl⟩
            exact (hF_mem X hX).2.2
          · intro hmul
            have hSmem : S ∈ solutions (toCycleSum A) (toCycleSum B) :=
              (mem_solutions_iff hA0).mpr hmul
            have hSsupp : S.support ⊆ L.toFinset := by
              rw [hLset]; exact support_subset_instanceSupport_of_mem_solutions hA0 hSmem
            have hSsz : S.size = Bsz / Asz := (size_eq_div_of_mem_solutions hA0 hSmem).1
            obtain ⟨X, hX, hXeq⟩ := hE_cov S hSsupp hSsz
            exact ⟨X, hF_cov X hX (hXeq.symm ▸ hmul), hXeq⟩

/-- Exact solution-count equality for `bruteSupportSolveCost`. -/
theorem bruteSupportSolveCost_length {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) :
    (bruteSupportSolveCost A B).1.length = solCount (toCycleSum A) (toCycleSum B) := by
  obtain ⟨_, hnd, hset⟩ := bruteSupportSolveCost_spec hA hB
  rw [solCount_def, ← hset, List.toFinset_card_of_nodup hnd, List.length_map]

private lemma bruteSupportSolveCost_early_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B)
    (he : (toCycleSum B).size < (toCycleSum A).size ∨ (toCycleSum A).size = 0) :
    (bruteSupportSolveCost A B).2 ≤ 2 * (toCycleSum B).size + 4 := by
  have hcB := (cycleSizeCost_snd B).trans_le (Nat.add_le_add_right (length_le_size_of_isCanon hB) 1)
  have hcA := cycleSizeBoundedCost_snd_le_add_two A (toCycleSum B).size
  rw [bruteSupportSolveCost]; dsimp only
  rw [cycleSizeCost_fst, ← Prod.mk.eta (p := cycleSizeBoundedCost A (toCycleSum B).size)]
  rcases he with hlt | hA0
  · rw [cycleSizeBoundedCost_fst_eq,
      ite_eq_right (fun h ↦ absurd h.2 (not_le_of_gt hlt))]; dsimp only; omega
  · rw [cycleSizeBoundedCost_fst_eq, ite_eq_left ⟨hA, by omega⟩]; dsimp only
    rw [ite_eq_left hA0]; dsimp only; omega

/-- Direct running-time bound $O(|B|^2 (|B| / |A|)^{|L(A, B)|})$ for `bruteSupportSolveCost` when
`1 ≤ |A| ≤ |B|`. -/
theorem bruteSupportSolveCost_snd_le_of_size_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hApos : 1 ≤ (toCycleSum A).size)
    (hAB : (toCycleSum A).size ≤ (toCycleSum B).size) :
    (bruteSupportSolveCost A B).2 ≤
      210 * (toCycleSum B).size ^ 2 *
        ((toCycleSum B).size / (toCycleSum A).size) ^
          (instanceSupport (toCycleSum A) (toCycleSum B)).card := by
  set Asz := (toCycleSum A).size; set Bsz := (toCycleSum B).size
  have hBpos : 1 ≤ Bsz := hApos.trans hAB
  have hdiv_pos : 1 ≤ Bsz / Asz := (Nat.le_div_iff_mul_le hApos).mpr (by simpa using hAB)
  have hpow_pos : 1 ≤ (Bsz / Asz) ^ (instanceSupport (toCycleSum A) (toCycleSum B)).card :=
    Nat.one_le_pow _ _ hdiv_pos
  have hcA : (cycleSizeBoundedCost A Bsz).2 ≤ Bsz + 1 := by
    have hlen := (length_le_size_of_isCanon hA).trans hAB
    exact (cycleSizeBoundedCost_snd_le A Bsz).trans (by omega)
  have hcB : (cycleSizeCost B).2 ≤ Bsz + 1 := by
    rw [cycleSizeCost_snd]; exact Nat.add_le_add_right (length_le_size_of_isCanon hB) 1
  rw [bruteSupportSolveCost]; dsimp only
  rw [cycleSizeCost_fst, ← Prod.mk.eta (p := cycleSizeBoundedCost A Bsz),
    cycleSizeBoundedCost_fst_eq, ite_eq_left ⟨hA, hAB⟩]; dsimp only
  rw [ite_eq_right (by omega : Asz ≠ 0), ite_eq_right (by omega : Bsz ≠ 0)]
  by_cases hmod : Bsz % Asz ≠ 0
  · rw [ite_eq_left (Or.inr hmod)]; dsimp only
    calc (cycleSizeCost B).2 + (cycleSizeBoundedCost A Bsz).2 + 1
        ≤ 2 * Bsz + 3 := by omega
      _ ≤ 5 * Bsz ^ 2 := by nlinarith
      _ ≤ 210 * Bsz ^ 2 * (Bsz / Asz) ^ (instanceSupport (toCycleSum A) (toCycleSum B)).card := by
        nlinarith
  · rw [ite_eq_right (not_or.mpr ⟨not_lt.mpr hAB, hmod⟩),
      ← Prod.mk.eta (p := instanceSupportListCost A B)]; dsimp only
    rw [← Prod.mk.eta (p := enumRestrictedCyclesAuxCost true (instanceSupportListCost A B).1
        (Bsz / Asz))]; dsimp only
    rw [← Prod.mk.eta (p := filterSolCyclesCost A B
        (enumRestrictedCyclesAuxCost true (instanceSupportListCost A B).1 (Bsz / Asz)).1)]
    dsimp only
    set L := (instanceSupportListCost A B).1
    have hLchain : L.IsChain (· < ·) := isChain_lt_instanceSupportListCost A B
    have hLpos : ∀ y ∈ L, 0 < y := fun y hy ↦
      pos_of_mem_instanceSupport ((mem_instanceSupportListCost_iff hA hB y).mp hy)
    have hLlen_eq : L.length = (instanceSupport (toCycleSum A) (toCycleSum B)).card :=
      (toFinset_instanceSupportListCost hA hB).2.2
    have hLlen_le : L.length ≤ Bsz := by
      rw [hLlen_eq]
      calc (instanceSupport (toCycleSum A) (toCycleSum B)).card
          ≤ (Finset.Icc 1 (Bsz / Asz)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Bsz / Asz := by simp [Nat.card_Icc]
        _ ≤ Bsz := Nat.div_le_self Bsz Asz
    have hcL := instanceSupportListCost_snd_le_of_pos hA hB hBpos
    have hcEnum := enumRestrictedCyclesAuxCost_snd_le true L hLchain hLpos le_rfl hdiv_pos
    have hclen := enumRestrictedCyclesAuxCost_length_le true L hLchain hLpos le_rfl hdiv_pos
    have hE_L := (enumRestrictedCyclesAuxCost_spec true L hLchain hLpos (Bsz / Asz)).1
    have hcFilt := filterSolCyclesCost_snd_le hA hB hBpos
      (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).1 fun X hX ↦ by
        obtain ⟨hXc, _, hXsz⟩ := hE_L X hX
        simp only [↓reduceIte] at hXsz
        exact ⟨hXc, by rw [hXsz]; exact Nat.mul_div_le Bsz Asz⟩
    set P := (Bsz / Asz) ^ (instanceSupport (toCycleSum A) (toCycleSum B)).card
    have hcEnum' : (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).2 ≤ 20 * Bsz * P := by
      calc (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).2
          ≤ 10 * (L.length + 1) * P := by dsimp only [P]; rw [← hLlen_eq]; exact hcEnum
        _ ≤ 10 * (2 * Bsz) * P := Nat.mul_le_mul_right P (by omega)
        _ = 20 * Bsz * P := by ring
    have hcFilt' : (filterSolCyclesCost A B
        (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).1).2 ≤ 152 * Bsz * P + 1 := by
      have hclen' : (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).1.length ≤ 2 * P := by
        dsimp only [P]; rw [← hLlen_eq]; exact hclen
      calc (filterSolCyclesCost A B
            (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).1).2
          ≤ (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).1.length * (76 * Bsz) + 1 := hcFilt
        _ ≤ (2 * P) * (76 * Bsz) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hclen') 1
        _ = 152 * Bsz * P + 1 := by ring
    have hB_le_B2 : Bsz ≤ Bsz ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) Bsz
    have hBP : Bsz * P ≤ Bsz ^ 2 * P := Nat.mul_le_mul_right P hB_le_B2
    have hP_le : 1 ≤ Bsz ^ 2 * P := Nat.mul_pos (pow_pos hBpos 2) hpow_pos
    have hB_le_BP : Bsz ≤ Bsz ^ 2 * P := hB_le_B2.trans (Nat.le_mul_of_pos_right _ hpow_pos)
    have hcEnum'' : (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).2 ≤ 20 * (Bsz ^ 2 * P) :=
      hcEnum'.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 20 hBP)
    have hcFilt'' : (filterSolCyclesCost A B
        (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).1).2 ≤ 152 * (Bsz ^ 2 * P) + 1 :=
      hcFilt'.trans (Nat.add_le_add_right (by rw [mul_assoc]; exact Nat.mul_le_mul_left 152 hBP) 1)
    have hcL' : (instanceSupportListCost A B).2 ≤ 25 * (Bsz ^ 2 * P) := by
      rw [← mul_assoc]; exact hcL.trans (Nat.le_mul_of_pos_right _ hpow_pos)
    have hcA' : (cycleSizeBoundedCost A Bsz).2 ≤ Bsz ^ 2 * P + 1 :=
      hcA.trans (Nat.add_le_add_right hB_le_BP 1)
    have hcB' : (cycleSizeCost B).2 ≤ Bsz ^ 2 * P + 1 := hcB.trans (Nat.add_le_add_right hB_le_BP 1)
    have hsum : (cycleSizeCost B).2 + (cycleSizeBoundedCost A Bsz).2 +
        (instanceSupportListCost A B).2 +
        (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).2 +
        (filterSolCyclesCost A B (enumRestrictedCyclesAuxCost true L (Bsz / Asz)).1).2 + 1 ≤
        210 * (Bsz ^ 2 * P) := by omega
    exact hsum.trans_eq (by ring)

/-- Running-time bound $O(|B|^2 \max(1, |B| / |A|)^{|L(A, B)|})$ for `bruteSupportSolveCost` on all
non-empty canonical cycle lists `A, B` (`1 ≤ |A|`, `1 ≤ |B|`). -/
theorem bruteSupportSolveCost_snd_le_of_pos {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hApos : 1 ≤ (toCycleSum A).size)
    (hBpos : 1 ≤ (toCycleSum B).size) :
    (bruteSupportSolveCost A B).2 ≤
      210 * (toCycleSum B).size ^ 2 *
        (max 1 ((toCycleSum B).size / (toCycleSum A).size)) ^
          (instanceSupport (toCycleSum A) (toCycleSum B)).card := by
  set Asz := (toCycleSum A).size; set Bsz := (toCycleSum B).size
  have hpow : 1 ≤ (max 1 (Bsz / Asz)) ^ (instanceSupport (toCycleSum A) (toCycleSum B)).card :=
    Nat.one_le_pow _ _ (le_max_left 1 _)
  by_cases hAB : Asz ≤ Bsz
  · rw [max_eq_right ((Nat.le_div_iff_mul_le hApos).mpr (by simpa using hAB))]
    exact bruteSupportSolveCost_snd_le_of_size_le hA hB hApos hAB
  · have he := bruteSupportSolveCost_early_snd_le hA hB (Or.inl (not_le.mp hAB))
    have hB2 : Bsz ≤ Bsz ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) Bsz
    have h1_le : 1 ≤ Bsz ^ 2 := Nat.one_le_pow 2 _ hBpos
    exact (he.trans (by omega : 2 * Bsz + 4 ≤ 210 * Bsz ^ 2)).trans
      (Nat.le_mul_of_pos_right _ hpow)

/-- Unconditional $O((|B| + 1)^2 \cdot \max(1, |B| / |A|)^{|L(A, B)|})$ step bound for
`bruteSupportSolveCost` on arbitrary canonical lists, independent of `|A|` in the polynomial
prefactor. -/
theorem bruteSupportSolveCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) :
    (bruteSupportSolveCost A B).2 ≤
      210 * ((toCycleSum B).size + 1) ^ 2 *
        (max 1 ((toCycleSum B).size / (toCycleSum A).size)) ^
          (instanceSupport (toCycleSum A) (toCycleSum B)).card := by
  set Asz := (toCycleSum A).size; set Bsz := (toCycleSum B).size
  have hpow : 1 ≤ (max 1 (Bsz / Asz)) ^ (instanceSupport (toCycleSum A) (toCycleSum B)).card :=
    Nat.one_le_pow _ _ (le_max_left 1 _)
  by_cases hOK : 1 ≤ Asz ∧ Asz ≤ Bsz
  · rw [max_eq_right ((Nat.le_div_iff_mul_le hOK.1).mpr (by simpa using hOK.2))]
    exact (bruteSupportSolveCost_snd_le_of_size_le hA hB hOK.1 hOK.2).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 210 (Nat.pow_le_pow_left (by omega) 2)))
  · have he := bruteSupportSolveCost_early_snd_le hA hB (by omega)
    have hB2 := Nat.le_self_pow (by decide : 2 ≠ 0) (Bsz + 1)
    exact (he.trans (by omega : 2 * Bsz + 4 ≤ 210 * (Bsz + 1) ^ 2)).trans
      (Nat.le_mul_of_pos_right _ hpow)

end CycleSum

end Papers.arxiv_2504_11943
