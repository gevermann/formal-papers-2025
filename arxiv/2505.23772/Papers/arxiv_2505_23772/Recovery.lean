module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William J Buchanan, Jamie Gilchrist,
   "Anamorphic Cryptography using Baby-Step Giant-Step Recovery", arXiv:2505.23772,
   https://arxiv.org/abs/2505.23772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.GenericGroup.BabyStepGiantStep
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2505_23772.Scheme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brute-Force and Baby-Step Giant-Step Covert Message Recovery

This module formalizes Algorithm 3 (Covert Decryption by Alice, `main.tex:244-254`), the
public-point compromise analysis (`main.tex:175-209`, `main.tex:266-274`), and the four recovery
variants compared in Section 4 (`main.tex:276-337`) of
*Anamorphic Cryptography using Baby-Step Giant-Step Recovery* (`arXiv:2505.23772`):

* `ECC-DLP-Vanilla` (`bruteForceRecover`, `aliceDecryptBruteForce`): linear additive-group search.
* `ECCDLP-BSGS` (`bsgsRecover`, `bsgsRecoverBound`, `aliceDecryptBSGS`): bounded-range
  Baby-Step Giant-Step recovery in an additive group (such as an elliptic curve group).
* `Vanilla-DLP` (`bruteForceRecoverMul`) and `BSGS-DLP` (`bsgsRecoverBoundMul`): multiplicative
  discrete-logarithm counterparts over any commutative group.
* Generic-group oracle query-complexity certificates (`boundedBSGSOracle`, `bruteForceOracle`)
  over `Cslib.Crypto.GenericGroup.GroupOracleSpec`, proving the quadratic separation
  `2 * ⌊√(B - 1)⌋ + 1` vs `B - 1` group operations, together with upstream recalls of
  `Cslib.Crypto.GenericGroup.babyStepGiantStep` and `Cslib.Crypto.GenericGroup.subgroupDlog`.

## Main definitions

* `Papers.arxiv_2505_23772.bruteForceRecover`: bounded linear discrete-logarithm search in an
  additive commutative group.
* `Papers.arxiv_2505_23772.bsgsRecover`, `Papers.arxiv_2505_23772.bsgsStepSize`,
  `Papers.arxiv_2505_23772.bsgsRecoverBound`: computable bounded Baby-Step Giant-Step recovery.
* `Papers.arxiv_2505_23772.aliceDecryptBruteForce`, `Papers.arxiv_2505_23772.aliceDecryptBSGS`,
  `Papers.arxiv_2505_23772.aliceDecryptFromPublicPoint`: end-to-end Algorithm 3 recovery using
  Alice's scalar key `t` or only her public point `tc = t • G`.
* `Papers.arxiv_2505_23772.bruteForceRecoverMul`, `Papers.arxiv_2505_23772.bsgsRecoverBoundMul`:
  multiplicative DLP variants (`Vanilla-DLP`, `BSGS-DLP`).
* `Papers.arxiv_2505_23772.boundedBSGSOracle`, `Papers.arxiv_2505_23772.bruteForceOracle`,
  `Papers.arxiv_2505_23772.bsgsQueryBound`: generic-group oracle programs and query count bound.

## Main results

* `Papers.arxiv_2505_23772.bruteForceRecover_sound`,
  `Papers.arxiv_2505_23772.bruteForceRecover_complete`: soundness and completeness of linear
  search.
* `Papers.arxiv_2505_23772.bsgsRecover_sound`, `Papers.arxiv_2505_23772.bsgsRecover_complete`,
  `Papers.arxiv_2505_23772.bsgsRecoverBound_complete`: soundness and completeness of bounded
  BSGS recovery under the sharp order hypothesis `addOrderOf G = 0 ∨ cm < addOrderOf G`.
* `Papers.arxiv_2505_23772.aliceDecryptBSGS_anamorphicEncrypt`,
  `Papers.arxiv_2505_23772.aliceDecryptFromPublicPoint_anamorphicEncrypt`: end-to-end covert
  decryption and public-point compromise theorems.
* `Papers.arxiv_2505_23772.evalPure_groupAnswer_boundedBSGSOracle`,
  `Papers.arxiv_2505_23772.isQueryBounded_boundedBSGSOracle`,
  `Papers.arxiv_2505_23772.bsgsQueryBound_lt_bruteForce`: correctness and `O(√B)` vs `O(B)`
  generic-group query-complexity separation.
-/

public section

namespace Papers.arxiv_2505_23772

open Cslib (OracleComp)
open Cslib.Crypto.GenericGroup

/-! ### Private Helpers on `List.idxOf` and Additive Element Order -/

private theorem getElem_idxOf_aux {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hx : x ∈ l) : l[l.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)

private theorem lt_idxOf_ne {α : Type*} [DecidableEq α] {l : List α} {x : α} {k : ℕ}
    (hk : k < l.length) (hkl : k < l.idxOf x) : l[k] ≠ x := by
  induction l generalizing k with
  | nil => cases hk
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax
      simp [List.idxOf_cons_self] at hkl
    · cases k with
      | zero => exact hax
      | succ k =>
        rw [List.idxOf_cons_ne t (by simp [hax])] at hkl
        exact ih (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hkl)

private theorem idxOf_le_of_getElem_aux {α : Type*} [DecidableEq α] {l : List α} {k : ℕ}
    (hk : k < l.length) : l.idxOf l[k] ≤ k := by
  by_contra hlt
  exact lt_idxOf_ne hk (Nat.lt_of_not_ge hlt) rfl

private theorem nsmul_ne_of_lt {E : Type*} [AddCommGroup E] {G : E} {j cm : ℕ}
    (hord : addOrderOf G = 0 ∨ cm < addOrderOf G) (hjl : j < cm) : j • G ≠ cm • G := by
  intro heq
  rcases hord with h0 | hcm
  · have hsub : (cm - j) • G = 0 := by
      have hdecomp : cm = j + (cm - j) := by omega
      have h1 : j • G + 0 = j • G + (cm - j) • G := by
        rw [add_zero, ← add_nsmul, ← hdecomp, heq]
      exact (add_left_cancel h1).symm
    exact addOrderOf_eq_zero_iff'.mp h0 (cm - j) (by omega) hsub
  · exact hjl.ne (nsmul_injOn_Iio_addOrderOf (hjl.trans hcm) hcm heq)

/-! ### Bounded Brute-Force Discrete-Logarithm Search (`ECC-DLP-Vanilla`) -/

section BruteForce

variable {E : Type*} [AddCommGroup E] [DecidableEq E]

private def bruteForceAux (G target : E) : ℕ → ℕ → E → Option ℕ
  | 0, _, _ => none
  | rem + 1, k, cur =>
    if cur = target then some k else bruteForceAux G target rem (k + 1) (cur + G)

/-- Bounded brute-force discrete-logarithm recovery in an additive group (`main.tex:251`,
`main.tex:283`): iteratively checks `0 • G, 1 • G, …, (bound - 1) • G` against `target` by
repeated addition and returns the smallest matching index below `bound`, or `none`. -/
def bruteForceRecover (G target : E) (bound : ℕ) : Option ℕ :=
  bruteForceAux G target bound 0 0

private theorem bruteForceAux_eq_some_iff (G target : E) (rem k r : ℕ) :
    bruteForceAux G target rem k (k • G) = some r ↔
      k ≤ r ∧ r < k + rem ∧ r • G = target ∧ ∀ j, k ≤ j → j < r → j • G ≠ target := by
  induction rem generalizing k with
  | zero =>
    simp only [bruteForceAux, reduceCtorEq, false_iff, not_and]
    intro h1 h2
    omega
  | succ rem ih =>
    unfold bruteForceAux
    by_cases hkt : k • G = target
    · rw [ite_eq_left hkt]
      constructor
      · intro h
        have hr : r = k := (Option.some.inj h).symm
        subst hr
        exact ⟨le_rfl, by omega, hkt, fun j h1 h2 => by omega⟩
      · rintro ⟨hkr, _, _, hmin⟩
        have hrk : r = k := by
          by_contra hne
          exact hmin k le_rfl (lt_of_le_of_ne hkr (Ne.symm hne)) hkt
        simp [hrk]
    · rw [ite_eq_right hkt, ← succ_nsmul, ih (k + 1)]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, by omega, h3, fun j hkj hjr => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          exact hkt
        · exact h4 j (by omega) hjr
      · rintro ⟨h1, h2, h3, h4⟩
        have hkr : k < r := lt_of_le_of_ne h1 (fun heq => hkt (heq ▸ h3))
        exact ⟨by omega, by omega, h3, fun j hj1 hjr => h4 j (by omega) hjr⟩

/-- Exact characterization of `bruteForceRecover`: returns `some r` iff `r < bound` is the least
natural number with `r • G = target`. -/
theorem bruteForceRecover_eq_some_iff (G target : E) (bound r : ℕ) :
    bruteForceRecover G target bound = some r ↔
      r < bound ∧ r • G = target ∧ ∀ j < r, j • G ≠ target := by
  have h := bruteForceAux_eq_some_iff G target bound 0 r
  simpa only [bruteForceRecover, zero_nsmul, Nat.zero_le, Nat.zero_add, true_and,
    forall_const] using h

/-- **Soundness of brute-force recovery**: any returned index `r` satisfies `r < bound` and
`r • G = target`. -/
theorem bruteForceRecover_sound {G target : E} {bound r : ℕ}
    (h : bruteForceRecover G target bound = some r) :
    r < bound ∧ r • G = target :=
  let ⟨h1, h2, _⟩ := (bruteForceRecover_eq_some_iff G target bound r).mp h
  ⟨h1, h2⟩

/-- **Completeness of brute-force recovery** (`main.tex:251`, `main.tex:283`): whenever
`cm < bound` and `G` has infinite order or order exceeding `cm`, `bruteForceRecover G (cm • G)
bound` returns `some cm`. -/
theorem bruteForceRecover_complete {G : E} {bound cm : ℕ} (hcm : cm < bound)
    (hord : addOrderOf G = 0 ∨ cm < addOrderOf G) :
    bruteForceRecover G (cm • G) bound = some cm :=
  (bruteForceRecover_eq_some_iff G (cm • G) bound cm).mpr
    ⟨hcm, rfl, fun _ hj => nsmul_ne_of_lt hord hj⟩

end BruteForce

/-! ### Bounded Baby-Step Giant-Step Recovery (`ECCDLP-BSGS`) -/

section BoundedBSGS

variable {E : Type*} [AddCommGroup E]

private def babyWalk (G : E) : ℕ → E → List E
  | 0, _ => []
  | k + 1, cur => cur :: babyWalk G k (cur + G)

/-- The baby-step table `[0 • G, 1 • G, …, (m - 1) • G]`, computed incrementally by repeated
addition (`m - 1` group additions for `m ≥ 1`). -/
def babyTable (m : ℕ) (G : E) : List E :=
  babyWalk G m 0

private theorem babyWalk_eq_map_range (G : E) (m k : ℕ) :
    babyWalk G m (k • G) = (List.range m).map fun j : ℕ ↦ (k + j) • G := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [babyWalk, ← succ_nsmul, ih (k + 1), List.range_succ_eq_map, List.map_cons,
      List.map_map, add_zero, List.cons.injEq, true_and]
    exact List.map_congr_left fun j _ => by
      simp only [Function.comp_apply]
      congr 1
      omega

/-- Closed-form characterization of `babyTable m G`. -/
theorem babyTable_eq_map_range (m : ℕ) (G : E) :
    babyTable m G = (List.range m).map fun j : ℕ ↦ j • G := by
  simpa only [babyTable, zero_nsmul, Nat.zero_add] using babyWalk_eq_map_range G m 0

/-- The baby-step table `babyTable m G` has length `m`. -/
@[simp] theorem length_babyTable (m : ℕ) (G : E) : (babyTable m G).length = m := by
  rw [babyTable_eq_map_range, List.length_map, List.length_range]

private def giantSearch [DecidableEq E] (baby : List E) (step : E) (m : ℕ) :
    ℕ → ℕ → E → Option ℕ
  | 0, _, _ => none
  | rem + 1, i, cur =>
    if cur ∈ baby then some (i * m + baby.idxOf cur)
    else giantSearch baby step m rem (i + 1) (cur - step)

/-- Bounded Baby-Step Giant-Step discrete-logarithm recovery (`main.tex:194-209`,
`main.tex:251`, `main.tex:285`): tabulates `m` baby steps `0 • G, …, (m - 1) • G`, then tests
up to `n` giant steps `target - i • (m • G)` (`0 ≤ i < n`), returning `some (i * m + j)` on the
first collision `target - i • (m • G) = j • G`. -/
def bsgsRecover [DecidableEq E] (m n : ℕ) (G target : E) : Option ℕ :=
  giantSearch (babyTable m G) (m • G) m n 0 target

/-- Optimal square-root step size `⌈√bound⌉ = Nat.sqrt (bound - 1) + 1` for searching `[0, bound)`
in `O(√bound)` group operations. -/
def bsgsStepSize (bound : ℕ) : ℕ :=
  Nat.sqrt (bound - 1) + 1

/-- `bsgsStepSize bound` is always positive. -/
theorem bsgsStepSize_pos (bound : ℕ) : 0 < bsgsStepSize bound :=
  Nat.succ_pos _

/-- For every `bound > 0`, the square `(bsgsStepSize bound)^2` covers `[0, bound)`. -/
theorem le_bsgsStepSize_sq {bound : ℕ} (hb : 0 < bound) :
    bound ≤ bsgsStepSize bound * bsgsStepSize bound := by
  have h := Nat.lt_succ_sqrt (bound - 1)
  rw [bsgsStepSize, Nat.succ_eq_add_one] at *
  omega

/-- Bounded Baby-Step Giant-Step recovery on `[0, bound)` with balanced table size
`m = n = bsgsStepSize bound = ⌈√bound⌉`. -/
def bsgsRecoverBound [DecidableEq E] (bound : ℕ) (G target : E) : Option ℕ :=
  bsgsRecover (bsgsStepSize bound) (bsgsStepSize bound) G target

private theorem giantSearch_eq_some_iff [DecidableEq E] (m : ℕ) (G target : E) (rem i r : ℕ) :
    giantSearch (babyTable m G) (m • G) m rem i (target - i • (m • G)) = some r ↔
      ∃ q, i ≤ q ∧ q < i + rem ∧
        (target - q • (m • G)) ∈ babyTable m G ∧
        (∀ q', i ≤ q' → q' < q → (target - q' • (m • G)) ∉ babyTable m G) ∧
        r = q * m + (babyTable m G).idxOf (target - q • (m • G)) := by
  induction rem generalizing i with
  | zero =>
    simp only [giantSearch, reduceCtorEq, false_iff, not_exists]
    intro q ⟨h1, h2, _⟩
    omega
  | succ rem ih =>
    unfold giantSearch
    by_cases hmem : (target - i • (m • G)) ∈ babyTable m G
    · rw [ite_eq_left hmem]
      constructor
      · intro h
        exact ⟨i, le_rfl, by omega, hmem, fun q' h1 h2 => by omega, (Option.some.inj h).symm⟩
      · rintro ⟨q, hiq, _, _, hmin, rfl⟩
        have hqi : q = i := by
          by_contra hne
          exact hmin i le_rfl (lt_of_le_of_ne hiq (Ne.symm hne)) hmem
        subst hqi
        rfl
    · rw [ite_eq_right hmem]
      have hstep : target - i • (m • G) - m • G = target - (i + 1) • (m • G) := by
        rw [sub_sub, succ_nsmul]
      rw [hstep, ih (i + 1)]
      constructor
      · rintro ⟨q, h1, h2, h3, h4, h5⟩
        refine ⟨q, by omega, by omega, h3, fun q' hq1 hq2 => ?_, h5⟩
        by_cases hqi : q' = i
        · subst hqi
          exact hmem
        · exact h4 q' (by omega) hq2
      · rintro ⟨q, h1, h2, h3, h4, h5⟩
        have hiq : i < q := lt_of_le_of_ne h1 (fun heq => hmem (heq ▸ h3))
        exact ⟨q, by omega, by omega, h3, fun q' hq1 hq2 => h4 q' (by omega) hq2, h5⟩

/-- **Soundness of bounded BSGS recovery**: any returned index `r` satisfies `r < m * n` and
`r • G = target`. -/
theorem bsgsRecover_sound [DecidableEq E] {m n : ℕ} {G target : E} {r : ℕ}
    (h : bsgsRecover m n G target = some r) :
    r < m * n ∧ r • G = target := by
  have h' : giantSearch (babyTable m G) (m • G) m n 0 (target - 0 • (m • G)) = some r := by
    simpa only [bsgsRecover, zero_nsmul, sub_zero] using h
  obtain ⟨q, _, hqn, hmem, _, rfl⟩ := (giantSearch_eq_some_iff m G target n 0 r).mp h'
  rw [Nat.zero_add] at hqn
  set j := (babyTable m G).idxOf (target - q • (m • G))
  have hjlt_len : j < (babyTable m G).length := List.idxOf_lt_length_of_mem hmem
  have hjlt : j < m := by simpa only [length_babyTable] using hjlt_len
  have hget : (babyTable m G)[j]'hjlt_len = target - q • (m • G) := getElem_idxOf_aux hmem
  have hget' : (babyTable m G)[j]'hjlt_len = j • G := by
    simp [babyTable_eq_map_range]
  have hmul : (q * m + j) • G = target := by
    rw [add_nsmul, mul_nsmul', ← hget', hget, add_sub_cancel]
  refine ⟨?_, hmul⟩
  calc
    q * m + j < q * m + m := Nat.add_lt_add_left hjlt (q * m)
    _ = (q + 1) * m := by ring
    _ ≤ n * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hqn)
    _ = m * n := Nat.mul_comm n m

/-- **Completeness of bounded BSGS recovery** (`main.tex:194-209`, `main.tex:251`,
`main.tex:285`): for any positive baby-table size `m`, any `cm < m * n`, and any base point `G`
with `addOrderOf G = 0` or `cm < addOrderOf G`, `bsgsRecover m n G (cm • G)` returns `some cm`. -/
theorem bsgsRecover_complete [DecidableEq E] {m n cm : ℕ} {G : E}
    (hm : 0 < m) (hcm : cm < m * n) (hord : addOrderOf G = 0 ∨ cm < addOrderOf G) :
    bsgsRecover m n G (cm • G) = some cm := by
  have hgoal : giantSearch (babyTable m G) (m • G) m n 0 (cm • G - 0 • (m • G)) = some cm := by
    rw [giantSearch_eq_some_iff]
    refine ⟨cm / m, Nat.zero_le _, ?_, ?_, ?_, ?_⟩
    · rw [Nat.zero_add]
      exact (Nat.div_lt_iff_lt_mul hm).mpr (by simpa only [Nat.mul_comm] using hcm)
    · have hsub : cm • G - (cm / m) • (m • G) = (cm % m) • G := by
        have hdiv : m * (cm / m) + cm % m = cm := Nat.div_add_mod cm m
        rw [← mul_nsmul, sub_eq_iff_eq_add', ← add_nsmul, hdiv]
      rw [hsub, babyTable_eq_map_range]
      exact List.mem_map_of_mem (List.mem_range.mpr (Nat.mod_lt cm hm))
    · intro q' _ hq' hmem
      rw [babyTable_eq_map_range, List.mem_map] at hmem
      obtain ⟨j', hj'mem, hj'eq⟩ := hmem
      have hj'lt : j' < m := List.mem_range.mp hj'mem
      have heq : (q' * m + j') • G = cm • G := by
        rw [add_nsmul, mul_nsmul', hj'eq, add_sub_cancel]
      have hlt : q' * m + j' < cm := by
        have h1 : (q' + 1) * m ≤ (cm / m) * m :=
          Nat.mul_le_mul_right m (Nat.succ_le_of_lt hq')
        have h2 : (cm / m) * m ≤ cm := by
          rw [Nat.mul_comm]
          exact Nat.mul_div_le cm m
        nlinarith
      exact nsmul_ne_of_lt hord hlt heq
    · have hsub : cm • G - (cm / m) • (m • G) = (cm % m) • G := by
        have hdiv : m * (cm / m) + cm % m = cm := Nat.div_add_mod cm m
        rw [← mul_nsmul, sub_eq_iff_eq_add', ← add_nsmul, hdiv]
      rw [hsub]
      have hrem_lt : cm % m < m := Nat.mod_lt cm hm
      have hrem_len : cm % m < (babyTable m G).length := by
        simpa only [length_babyTable] using hrem_lt
      have hget_rem : (babyTable m G)[cm % m]'hrem_len = (cm % m) • G := by
        simp [babyTable_eq_map_range]
      have hidx_le : (babyTable m G).idxOf ((cm % m) • G) ≤ cm % m := by
        rw [← hget_rem]
        exact idxOf_le_of_getElem_aux hrem_len
      have hmem_rem : (cm % m) • G ∈ babyTable m G := by
        rw [babyTable_eq_map_range]
        exact List.mem_map_of_mem (List.mem_range.mpr hrem_lt)
      have hidx_eq : (babyTable m G).idxOf ((cm % m) • G) = cm % m := by
        by_contra hne
        have hlt : (babyTable m G).idxOf ((cm % m) • G) < cm % m :=
          lt_of_le_of_ne hidx_le hne
        have hlen_idx : (babyTable m G).idxOf ((cm % m) • G) < (babyTable m G).length :=
          List.idxOf_lt_length_of_mem hmem_rem
        have hsmul : ((babyTable m G).idxOf ((cm % m) • G)) • G = (cm % m) • G := by
          have h1 := getElem_idxOf_aux hmem_rem
          simpa only [babyTable_eq_map_range, List.getElem_map, List.getElem_range] using h1
        have hord_rem : addOrderOf G = 0 ∨ cm % m < addOrderOf G :=
          hord.imp_right fun hlt_ord => lt_of_le_of_lt (Nat.mod_le cm m) hlt_ord
        exact nsmul_ne_of_lt hord_rem hlt hsmul
      rw [hidx_eq, Nat.mul_comm (cm / m) m, Nat.div_add_mod]
  simpa only [bsgsRecover, zero_nsmul, sub_zero] using hgoal

/-- **Completeness of `bsgsRecoverBound` on `[0, bound)`**: for every `cm < bound` with
`addOrderOf G = 0 ∨ cm < addOrderOf G`, balanced BSGS with step size `⌈√bound⌉` returns
`some cm`. -/
theorem bsgsRecoverBound_complete [DecidableEq E] {bound cm : ℕ} {G : E}
    (hcm : cm < bound) (hord : addOrderOf G = 0 ∨ cm < addOrderOf G) :
    bsgsRecoverBound bound G (cm • G) = some cm :=
  bsgsRecover_complete (bsgsStepSize_pos bound)
    (lt_of_lt_of_le hcm (le_bsgsStepSize_sq (Nat.zero_lt_of_lt hcm))) hord

/-- **Soundness of `bsgsRecoverBound`**: any returned `r` satisfies
`r < (bsgsStepSize bound)^2` and `r • G = target`. -/
theorem bsgsRecoverBound_sound [DecidableEq E] {bound r : ℕ} {G target : E}
    (h : bsgsRecoverBound bound G target = some r) :
    r < bsgsStepSize bound * bsgsStepSize bound ∧ r • G = target :=
  bsgsRecover_sound h

/-- Exact formula for `bsgsStepSize bound`. -/
theorem bsgsStepSize_eq_sqrt_succ (bound : ℕ) :
    bsgsStepSize bound = Nat.sqrt (bound - 1) + 1 := by rfl

end BoundedBSGS

/-! ### Algorithm 3: End-to-End Covert Decryption & Public-Point Compromise -/

section Algorithm3

variable {E M : Type*} [AddCommGroup E] [DecidableEq E] [AddCommGroup M]

/-- **Algorithm 3 (Brute-Force Variant, `ECC-DLP-Vanilla`)** (`main.tex:244-254`, `main.tex:283`):
Alice computes `res = c₁ - t • G` and runs bounded brute-force search over `[0, bound)`. -/
def aliceDecryptBruteForce (bound : ℕ) (G : E) (t : ℤ) (c₁ : E) : Option ℕ :=
  bruteForceRecover G (aliceRecoverPoint G t c₁) bound

/-- **Algorithm 3 (BSGS Variant, `ECCDLP-BSGS`)** (`main.tex:244-254`, `main.tex:285`):
Alice computes `res = c₁ - t • G` and runs bounded Baby-Step Giant-Step recovery on `[0, bound)`. -/
def aliceDecryptBSGS (bound : ℕ) (G : E) (t : ℤ) (c₁ : E) : Option ℕ :=
  bsgsRecoverBound bound G (aliceRecoverPoint G t c₁)

/-- **Public-Point Attack Recovery** (`main.tex:175-187`, `main.tex:198-209`, `main.tex:266-274`):
any party given Alice's public curve point `tc = t • G` (without knowing her scalar key `t`)
computes `c₁ - tc` and runs the exact same BSGS search over `[0, bound)`. -/
def aliceDecryptFromPublicPoint (bound : ℕ) (G tc c₁ : E) : Option ℕ :=
  bsgsRecoverBound bound G (recoverPointFromPublicPoint tc c₁)

/-- Algorithm 3 with BSGS depends on Alice's secret scalar `t` solely through her public point
`tc = t • G` (`main.tex:175-187`, `main.tex:266-274`). -/
theorem aliceDecryptFromPublicPoint_eq_aliceDecryptBSGS (bound : ℕ) (G : E) (t : ℤ) (c₁ : E) :
    aliceDecryptFromPublicPoint bound G (t • G) c₁ = aliceDecryptBSGS bound G t c₁ := by
  simp only [aliceDecryptFromPublicPoint, aliceDecryptBSGS,
    aliceRecoverPoint_eq_recoverPointFromPublicPoint]

/-- **End-to-End Correctness of Algorithm 3 (Brute-Force)** (`main.tex:244-254`):
for every covert message `cm < bound` with `addOrderOf G = 0 ∨ cm < addOrderOf G`, brute-force
covert decryption of Algorithm 1's ciphertext recovers `some cm`. -/
theorem aliceDecryptBruteForce_anamorphicEncrypt {bound cm : ℕ} (G : E) (intEnc : E → M)
    (pk : E) (m₀ : M) (t : ℤ) (hcm : cm < bound)
    (hord : addOrderOf G = 0 ∨ cm < addOrderOf G) :
    aliceDecryptBruteForce bound G t
      (anamorphicEncrypt G intEnc pk m₀ (cm : ℤ) t).2 = some cm := by
  simp only [aliceDecryptBruteForce, aliceRecoverPoint_anamorphicEncrypt, natCast_zsmul]
  exact bruteForceRecover_complete hcm hord

/-- **End-to-End Correctness of Algorithm 3 (BSGS)** (`main.tex:194-209`, `main.tex:244-254`):
for every covert message `cm < bound` with `addOrderOf G = 0 ∨ cm < addOrderOf G`, BSGS covert
decryption of Algorithm 1's ciphertext recovers `some cm`. -/
theorem aliceDecryptBSGS_anamorphicEncrypt {bound cm : ℕ} (G : E) (intEnc : E → M)
    (pk : E) (m₀ : M) (t : ℤ) (hcm : cm < bound)
    (hord : addOrderOf G = 0 ∨ cm < addOrderOf G) :
    aliceDecryptBSGS bound G t
      (anamorphicEncrypt G intEnc pk m₀ (cm : ℤ) t).2 = some cm := by
  simp only [aliceDecryptBSGS, aliceRecoverPoint_anamorphicEncrypt, natCast_zsmul]
  exact bsgsRecoverBound_complete hcm hord

/-- **Secrecy of Alice's Public Point `tc = t • G`** (`main.tex:175-187`, `main.tex:198-209`,
`main.tex:266-274`): if an adversary obtains Alice's public point `tc = t • G` together with
ciphertext component `c₁`, the adversary recovers `some cm` via bounded BSGS without knowing `t`. -/
theorem aliceDecryptFromPublicPoint_anamorphicEncrypt {bound cm : ℕ} (G : E) (intEnc : E → M)
    (pk : E) (m₀ : M) (t : ℤ) (hcm : cm < bound)
    (hord : addOrderOf G = 0 ∨ cm < addOrderOf G) :
    aliceDecryptFromPublicPoint bound G (t • G)
      (anamorphicEncrypt G intEnc pk m₀ (cm : ℤ) t).2 = some cm := by
  rw [aliceDecryptFromPublicPoint_eq_aliceDecryptBSGS]
  exact aliceDecryptBSGS_anamorphicEncrypt G intEnc pk m₀ t hcm hord

end Algorithm3

/-! ### Multiplicative DLP Variants (`Vanilla-DLP` and `BSGS-DLP`, Section 4) -/

section MultiplicativeDLP

variable {Γ : Type*} [CommGroup Γ] [DecidableEq Γ]

/-- Bounded brute-force discrete-logarithm search in a multiplicative commutative group
(`Vanilla-DLP`, `main.tex:282`), searching for `k < bound` with `g ^ k = target`. -/
def bruteForceRecoverMul (g target : Γ) (bound : ℕ) : Option ℕ :=
  bruteForceRecover (Additive.ofMul g) (Additive.ofMul target) bound

/-- Bounded Baby-Step Giant-Step recovery in a multiplicative commutative group
(`BSGS-DLP`, `main.tex:284`), searching for `k < bound` with `g ^ k = target`. -/
def bsgsRecoverBoundMul (bound : ℕ) (g target : Γ) : Option ℕ :=
  bsgsRecoverBound bound (Additive.ofMul g) (Additive.ofMul target)

/-- **Soundness of `bruteForceRecoverMul`**: any returned `r` satisfies `r < bound` and
`g ^ r = target`. -/
theorem bruteForceRecoverMul_sound {g target : Γ} {bound r : ℕ}
    (h : bruteForceRecoverMul g target bound = some r) :
    r < bound ∧ g ^ r = target := by
  obtain ⟨h1, h2⟩ := bruteForceRecover_sound h
  exact ⟨h1, by simpa [ofMul_pow] using congrArg Additive.toMul h2⟩

/-- **Completeness of `bruteForceRecoverMul`** (`Vanilla-DLP`, `main.tex:282`):
recovers `cm < bound` from `g ^ cm` whenever `orderOf g = 0 ∨ cm < orderOf g`. -/
theorem bruteForceRecoverMul_complete {g : Γ} {bound cm : ℕ} (hcm : cm < bound)
    (hord : orderOf g = 0 ∨ cm < orderOf g) :
    bruteForceRecoverMul g (g ^ cm) bound = some cm := by
  have hord' : addOrderOf (Additive.ofMul g) = 0 ∨ cm < addOrderOf (Additive.ofMul g) := by
    simpa only [addOrderOf_ofMul_eq_orderOf] using hord
  simpa only [bruteForceRecoverMul, ofMul_pow] using bruteForceRecover_complete hcm hord'

/-- **Soundness of `bsgsRecoverBoundMul`**: any returned `r` satisfies `g ^ r = target`. -/
theorem bsgsRecoverBoundMul_sound {g target : Γ} {bound r : ℕ}
    (h : bsgsRecoverBoundMul bound g target = some r) :
    g ^ r = target := by
  have h2 := (bsgsRecoverBound_sound h).2
  simpa [ofMul_pow] using congrArg Additive.toMul h2

/-- **Completeness of `bsgsRecoverBoundMul`** (`BSGS-DLP`, `main.tex:284`):
recovers `cm < bound` from `g ^ cm` whenever `orderOf g = 0 ∨ cm < orderOf g`. -/
theorem bsgsRecoverBoundMul_complete {g : Γ} {bound cm : ℕ} (hcm : cm < bound)
    (hord : orderOf g = 0 ∨ cm < orderOf g) :
    bsgsRecoverBoundMul bound g (g ^ cm) = some cm := by
  have hord' : addOrderOf (Additive.ofMul g) = 0 ∨ cm < addOrderOf (Additive.ofMul g) := by
    simpa only [addOrderOf_ofMul_eq_orderOf] using hord
  simpa only [bsgsRecoverBoundMul, ofMul_pow] using bsgsRecoverBound_complete hcm hord'

end MultiplicativeDLP

/-! ### Generic-Group Oracle Model & `O(√B)` vs `O(B)` Query-Complexity Separation -/

section GenericGroupOracle

variable {q : ℕ} {S : Type}

/-- Additive oracle walk computing `start, start + step, …, start + k • step` in `k` queries. -/
private def walkAdd (step : S) : S → ℕ → OracleComp (GroupOracleSpec q S) (List S)
  | start, 0 => pure [start]
  | start, k + 1 => do
    match (← OracleComp.query (spec := GroupOracleSpec q S) (.op start step 1 1) : Option S) with
    | some next => (start :: ·) <$> walkAdd step next k
    | none => pure [start]

/-- Subtractive oracle walk computing `start, start - step, …, start - k • step` in `k` queries. -/
private def walkSub (step : S) : S → ℕ → OracleComp (GroupOracleSpec q S) (List S)
  | start, 0 => pure [start]
  | start, k + 1 => do
    match (← OracleComp.query (spec := GroupOracleSpec q S) (.op start step 1 (-1)) : Option S) with
    | some next => (start :: ·) <$> walkSub step next k
    | none => pure [start]

private def firstMatchIdx [DecidableEq S] (baby giant : List S) (m : ℕ) : Option ℕ :=
  giant.zipIdx.findSome? fun (ℓ, i) ↦ if ℓ ∈ baby then some (i * m + baby.idxOf ℓ) else none

/-- Bounded Baby-Step Giant-Step as an explicit oracle program over
`Cslib.Crypto.GenericGroup.GroupOracleSpec q S` (`main.tex:194-209`, `main.tex:251`,
`main.tex:285`). For `m, n ≥ 1`, queries `label 0`, builds `m` baby labels `0•g, …, (m-1)•g` and
the giant step `m•g` in `m - 1` additions, and walks `n` giant labels `u - i•(m•g)` in `n - 1`
subtractions — using at most `m + n - 1` group oracle queries in total. -/
def boundedBSGSOracle [DecidableEq S] (m n : ℕ) (g u : S) :
    OracleComp (GroupOracleSpec q S) (Option ℕ) :=
  if m = 0 ∨ n = 0 then pure none
  else do
    let zero ← OracleComp.query (spec := GroupOracleSpec q S) (.label 0)
    let pos ← walkAdd g g (m - 1)
    let baby := zero :: pos.take (m - 1)
    let step := pos.getLastD g
    let giant ← walkSub step u (n - 1)
    return firstMatchIdx baby giant m

/-- Balanced bounded BSGS oracle program searching `[0, bound)` with `m = n = ⌈√bound⌉`. -/
def boundedBSGSOracleBound [DecidableEq S] (bound : ℕ) (g u : S) :
    OracleComp (GroupOracleSpec q S) (Option ℕ) :=
  boundedBSGSOracle (bsgsStepSize bound) (bsgsStepSize bound) g u

/-- Bounded brute-force discrete-logarithm search as an oracle program over
`Cslib.Crypto.GenericGroup.GroupOracleSpec q S` (`main.tex:282-283`), using `bound - 1` queries
for `bound ≥ 2` (and `1` query for `bound = 1`). -/
def bruteForceOracle [DecidableEq S] (bound : ℕ) (g u : S) :
    OracleComp (GroupOracleSpec q S) (Option ℕ) :=
  match bound with
  | 0 => pure none
  | 1 => do
    let zero ← OracleComp.query (spec := GroupOracleSpec q S) (.label 0)
    return if u = zero then some 0 else none
  | k + 2 => do
    let zero ← OracleComp.query (spec := GroupOracleSpec q S) (.label 0)
    let pos ← walkAdd g g k
    let tab := zero :: pos
    return if u ∈ tab then some (tab.idxOf u) else none

/-- Worst-case oracle query bound `2 * Nat.sqrt (bound - 1) + 1` of `boundedBSGSOracleBound` on
`[0, bound)`. -/
def bsgsQueryBound (bound : ℕ) : ℕ :=
  2 * Nat.sqrt (bound - 1) + 1

private theorem isQueryBounded_walkAdd (step : S) (k : ℕ) (start : S) :
    OracleComp.IsQueryBounded (walkAdd (q := q) step start k) k := by
  induction k generalizing start with
  | zero => exact .pure _ _
  | succ k ih =>
    refine (OracleComp.IsCostBounded.bind (.query _) fun x => ?_).mono (Nat.add_comm 1 k).le
    cases x with
    | none => exact .pure _ _
    | some next => exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ih next)

private theorem isQueryBounded_walkSub (step : S) (k : ℕ) (start : S) :
    OracleComp.IsQueryBounded (walkSub (q := q) step start k) k := by
  induction k generalizing start with
  | zero => exact .pure _ _
  | succ k ih =>
    refine (OracleComp.IsCostBounded.bind (.query _) fun x => ?_).mono (Nat.add_comm 1 k).le
    cases x with
    | none => exact .pure _ _
    | some next => exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ih next)

/-- **Query-complexity certificate for bounded BSGS**: `boundedBSGSOracle m n g u` makes at most
`m + n - 1` group oracle queries on every execution path. -/
theorem isQueryBounded_boundedBSGSOracle [DecidableEq S] (m n : ℕ) (g u : S) :
    OracleComp.IsQueryBounded (boundedBSGSOracle (q := q) m n g u) (m + n - 1) := by
  unfold boundedBSGSOracle
  split_ifs with h
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  · obtain ⟨hm0, hn0⟩ := not_or.mp h
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    refine (OracleComp.IsCostBounded.bind (.query _) fun _ =>
      OracleComp.IsCostBounded.bind (isQueryBounded_walkAdd _ _ _) fun _ =>
      OracleComp.IsCostBounded.bind (isQueryBounded_walkSub _ _ _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono ?_
    omega

/-- **Square-root query-complexity certificate** (`main.tex:194-209`, `main.tex:276-337`):
`boundedBSGSOracleBound bound g u` makes at most `bsgsQueryBound bound = 2 * ⌊√(bound - 1)⌋ + 1`
group oracle queries on every execution path. -/
theorem isQueryBounded_boundedBSGSOracleBound [DecidableEq S] (bound : ℕ) (g u : S) :
    OracleComp.IsQueryBounded (boundedBSGSOracleBound (q := q) bound g u)
      (bsgsQueryBound bound) := by
  refine (isQueryBounded_boundedBSGSOracle (bsgsStepSize bound) (bsgsStepSize bound) g u).mono ?_
  unfold bsgsStepSize bsgsQueryBound
  omega

/-- **Query-complexity certificate for brute-force search**: `bruteForceOracle bound g u` makes at
most `bound` group oracle queries (and at most `bound - 1` for `bound ≥ 2`). -/
theorem isQueryBounded_bruteForceOracle [DecidableEq S] (bound : ℕ) (g u : S) :
    OracleComp.IsQueryBounded (bruteForceOracle (q := q) bound g u) bound := by
  unfold bruteForceOracle
  match bound with
  | 0 => exact OracleComp.IsCostBounded.pure _ 0
  | 1 =>
    refine (OracleComp.IsCostBounded.bind (.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | k + 2 =>
    refine (OracleComp.IsCostBounded.bind (.query _) fun _ =>
      OracleComp.IsCostBounded.bind (isQueryBounded_walkAdd _ _ _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- **Strict quadratic speedup of BSGS over brute-force** (`main.tex:276-337`):
1. `(bsgsQueryBound bound - 1)^2 ≤ 4 * (bound - 1)`, certifying `O(√bound)` group operations;
2. for every `bound ≥ 7`, `bsgsQueryBound bound < bound - 1` (strictly fewer oracle calls than
   brute-force search). -/
theorem bsgsQueryBound_sq_le (bound : ℕ) :
    (bsgsQueryBound bound - 1) ^ 2 ≤ 4 * (bound - 1) := by
  unfold bsgsQueryBound
  have hsq : Nat.sqrt (bound - 1) * Nat.sqrt (bound - 1) ≤ bound - 1 := Nat.sqrt_le (bound - 1)
  have h1 : 2 * Nat.sqrt (bound - 1) + 1 - 1 = 2 * Nat.sqrt (bound - 1) := by omega
  rw [h1]
  nlinarith

/-- Exact formula for `bsgsQueryBound bound`. -/
theorem bsgsQueryBound_eq_two_mul_sqrt_add_one (bound : ℕ) :
    bsgsQueryBound bound = 2 * Nat.sqrt (bound - 1) + 1 := by rfl

/-- For every `bound ≥ 7`, `bsgsQueryBound bound` is strictly less than `bound - 1`. -/
theorem bsgsQueryBound_lt_bruteForce {bound : ℕ} (hb : 7 ≤ bound) :
    bsgsQueryBound bound < bound - 1 := by
  unfold bsgsQueryBound
  have hsq : Nat.sqrt (bound - 1) * Nat.sqrt (bound - 1) ≤ bound - 1 := Nat.sqrt_le (bound - 1)
  have hcases : Nat.sqrt (bound - 1) ≤ 2 ∨ 3 ≤ Nat.sqrt (bound - 1) := by omega
  rcases hcases with hle | hge
  · omega
  · nlinarith

/-! ### Correctness of `boundedBSGSOracle` and `bruteForceOracle` on `groupAnswer q g` -/

section GroupAnswerCorrectness

variable {G : Type} [AddCommGroup G] [Module (ZMod q) G]

private theorem evalPure_walkAdd_groupAnswer (g : G) (s β : ZMod q) (k : ℕ) :
    (walkAdd (q := q) (s • g) (β • g) k).evalPure (groupAnswer q g) =
      (List.range (k + 1)).map fun i : ℕ ↦ (β + (i : ZMod q) * s) • g := by
  induction k generalizing β with
  | zero => simp [walkAdd]
  | succ k ih =>
    have hstep : (1 : ZMod q) • (β • g) + (1 : ZMod q) • (s • g) = (β + s) • g := by
      simp [add_smul]
    simp only [walkAdd, OracleComp.evalPure_bind, OracleComp.evalPure_query, groupAnswer,
      hstep, OracleComp.evalPure_map, ih (β + s), List.range_succ_eq_map (n := k + 1),
      List.map_cons, List.map_map, Nat.cast_zero, zero_mul, add_zero, List.cons.injEq, true_and]
    exact List.map_congr_left fun i _ => by
      simp only [Function.comp_apply]
      congr 1
      push_cast
      ring

private theorem evalPure_walkSub_groupAnswer (g : G) (s β : ZMod q) (k : ℕ) :
    (walkSub (q := q) (s • g) (β • g) k).evalPure (groupAnswer q g) =
      (List.range (k + 1)).map fun i : ℕ ↦ (β - (i : ZMod q) * s) • g := by
  induction k generalizing β with
  | zero => simp [walkSub]
  | succ k ih =>
    have hstep : (1 : ZMod q) • (β • g) + (-1 : ZMod q) • (s • g) = (β - s) • g := by
      simp [sub_eq_add_neg, add_smul]
    simp only [walkSub, OracleComp.evalPure_bind, OracleComp.evalPure_query, groupAnswer,
      hstep, OracleComp.evalPure_map, ih (β - s), List.range_succ_eq_map (n := k + 1),
      List.map_cons, List.map_map, Nat.cast_zero, zero_mul, sub_zero, List.cons.injEq, true_and]
    exact List.map_congr_left fun i _ => by
      simp only [Function.comp_apply]
      congr 1
      push_cast
      ring

private theorem findSome?_zipIdx_eq_some_aux {α β : Type*} {f : α × ℕ → Option β} {b : β}
    (l : List α) (i start : ℕ) (hi : i < l.length) (hmatch : f (l[i], start + i) = some b)
    (hmin : ∀ k (hk : k < i), f (l[k]'(hk.trans hi), start + k) = none) :
    (l.zipIdx start).findSome? f = some b := by
  induction l generalizing i start with
  | nil => cases hi
  | cons a t ih =>
    cases i with
    | zero =>
      rw [List.zipIdx_cons, List.findSome?_cons]
      have h0 : f (a, start) = some b := by
        simpa only [List.getElem_cons_zero, Nat.add_zero] using hmatch
      rw [h0]
    | succ i =>
      have h0 : f (a, start) = none := by
        simpa only [List.getElem_cons_zero, Nat.add_zero] using hmin 0 (Nat.succ_pos i)
      rw [List.zipIdx_cons, List.findSome?_cons, h0]
      refine ih i (start + 1) (Nat.lt_of_succ_lt_succ hi) ?_ ?_
      · simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 i] using hmatch
      · intro k hk
        have h := hmin (k + 1) (Nat.succ_lt_succ hk)
        simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using h

private theorem findSome?_zipIdx_eq_some {α β : Type*} {l : List α} {f : α × ℕ → Option β}
    {i : ℕ} {b : β} (hi : i < l.length) (hmatch : f (l[i], i) = some b)
    (hmin : ∀ k (hk : k < i), f (l[k]'(hk.trans hi), k) = none) :
    l.zipIdx.findSome? f = some b :=
  findSome?_zipIdx_eq_some_aux l i 0 hi (by simpa only [Nat.zero_add] using hmatch)
    (fun k hk => by simpa only [Nat.zero_add] using hmin k hk)

private theorem natCast_zmod_ne_of_lt {a b : ℕ} (hab : a < b) (hbq : b < q) :
    (a : ZMod q) ≠ (b : ZMod q) := by
  intro heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (hab.trans hbq), ZMod.val_natCast_of_lt hbq] at hv
  exact hab.ne hv

/-- **Correctness of `boundedBSGSOracle` in a `ZMod q`-module** (`main.tex:194-209`,
`main.tex:251`, `main.tex:285`): for a generator `g` of order `q` (`β ↦ β • g` injective), table
sizes `m, n` with `0 < m` and `cm < m * n`, and `cm < q`, running `boundedBSGSOracle m n g
((cm : ZMod q) • g)` against `groupAnswer q g` returns `some cm`. -/
theorem evalPure_groupAnswer_boundedBSGSOracle [DecidableEq G] {g : G}
    (hg : Function.Injective fun β : ZMod q ↦ β • g) {m n cm : ℕ}
    (hm : 0 < m) (hcm : cm < m * n) (hcmq : cm < q) :
    (boundedBSGSOracle (q := q) m n g ((cm : ZMod q) • g)).evalPure (groupAnswer q g) =
      some cm := by
  have hn : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hcm)
  have hpos : (walkAdd (q := q) g g (m - 1)).evalPure (groupAnswer q g) =
      (List.range m).map fun i : ℕ ↦ ((i + 1 : ℕ) : ZMod q) • g := by
    have h1 := evalPure_walkAdd_groupAnswer (q := q) g 1 1 (m - 1)
    rw [one_smul, Nat.sub_add_cancel hm] at h1
    rw [h1]
    exact List.map_congr_left fun i _ => by
      congr 1
      push_cast
      ring
  have hbaby : (0 : ZMod q) • g ::
      ((List.range m).map fun i : ℕ ↦ ((i + 1 : ℕ) : ZMod q) • g).take (m - 1) =
      (List.range m).map fun j : ℕ ↦ (j : ZMod q) • g := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
    cases i with
    | zero => simp
    | succ i => simp
  have hstep : (((List.range m).map fun i : ℕ ↦ ((i + 1 : ℕ) : ZMod q) • g).getLastD g) =
      (m : ZMod q) • g := by
    rw [List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_range, ite_eq_right hm.ne',
      Option.map_some, Option.getD_some, Nat.sub_add_cancel hm]
  have hgiant :
      (walkSub (q := q) ((m : ZMod q) • g) ((cm : ZMod q) • g) (n - 1)).evalPure
          (groupAnswer q g) =
        (List.range n).map fun i : ℕ ↦ ((cm : ZMod q) - (i : ZMod q) * (m : ZMod q)) • g := by
    have h1 := evalPure_walkSub_groupAnswer (q := q) g (m : ZMod q) (cm : ZMod q) (n - 1)
    rwa [Nat.sub_add_cancel hn] at h1
  unfold boundedBSGSOracle
  rw [ite_eq_right (by omega)]
  simp only [OracleComp.evalPure_bind, OracleComp.evalPure_query, OracleComp.evalPure_pure,
    groupAnswer, hpos, hbaby, hstep, hgiant]
  set baby := (List.range m).map fun j : ℕ ↦ (j : ZMod q) • g
  set giant := (List.range n).map fun i : ℕ ↦ ((cm : ZMod q) - (i : ZMod q) * (m : ZMod q)) • g
  have hq_lt : cm / m < giant.length := by
    simp only [giant, List.length_map, List.length_range]
    exact (Nat.div_lt_iff_lt_mul hm).mpr (by simpa only [Nat.mul_comm] using hcm)
  have hrem_lt : cm % m < m := Nat.mod_lt cm hm
  have hrem_mem : ((cm % m : ℕ) : ZMod q) • g ∈ baby :=
    List.mem_map_of_mem (List.mem_range.mpr hrem_lt)
  have hgiant_q : giant[cm / m]'hq_lt = ((cm % m : ℕ) : ZMod q) • g := by
    simp only [giant, List.getElem_map, List.getElem_range]
    congr 1
    have hdiv : (cm / m) * m + cm % m = cm := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod cm m
    have hcast : (((cm / m) * m + cm % m : ℕ) : ZMod q) = (cm : ZMod q) := by rw [hdiv]
    push_cast at hcast
    linear_combination -hcast
  have hidx_eq : baby.idxOf (((cm % m : ℕ) : ZMod q) • g) = cm % m := by
    have hlen : cm % m < baby.length := by simp [baby, hrem_lt]
    have hget : baby[cm % m]'hlen = ((cm % m : ℕ) : ZMod q) • g := by simp [baby]
    have hle : baby.idxOf (((cm % m : ℕ) : ZMod q) • g) ≤ cm % m := by
      rw [← hget]
      exact idxOf_le_of_getElem_aux hlen
    by_contra hne
    have hlt : baby.idxOf (((cm % m : ℕ) : ZMod q) • g) < cm % m := lt_of_le_of_ne hle hne
    have hsmul : ((baby.idxOf (((cm % m : ℕ) : ZMod q) • g) : ℕ) : ZMod q) • g =
        ((cm % m : ℕ) : ZMod q) • g := by
      have h1 := getElem_idxOf_aux hrem_mem
      simpa only [baby, List.getElem_map, List.getElem_range] using h1
    exact natCast_zmod_ne_of_lt hlt (lt_of_le_of_lt (Nat.mod_le cm m) hcmq) (hg hsmul)
  unfold firstMatchIdx
  refine findSome?_zipIdx_eq_some hq_lt ?_ ?_
  · dsimp only
    rw [hgiant_q, ite_eq_left hrem_mem, hidx_eq, Nat.mul_comm (cm / m) m, Nat.div_add_mod]
  · intro k hk
    have hnotmem : giant[k]'(hk.trans hq_lt) ∉ baby := by
      intro hmem
      simp only [giant, List.getElem_map, List.getElem_range] at hmem
      rw [List.mem_map] at hmem
      obtain ⟨j, hjmem, hjeq⟩ := hmem
      have hjlt : j < m := List.mem_range.mp hjmem
      have hzeq : ((k * m + j : ℕ) : ZMod q) = (cm : ZMod q) := by
        have h1 := hg hjeq
        push_cast
        linear_combination h1
      have hlt : k * m + j < cm := by
        have h1 : (k + 1) * m ≤ (cm / m) * m :=
          Nat.mul_le_mul_right m (Nat.succ_le_of_lt hk)
        have h2 : (cm / m) * m ≤ cm := by
          rw [Nat.mul_comm]
          exact Nat.mul_div_le cm m
        nlinarith
      exact natCast_zmod_ne_of_lt hlt hcmq hzeq
    simp [hnotmem]

/-- **Correctness of balanced `boundedBSGSOracleBound` in a `ZMod q`-module**: for `cm < bound`
and `cm < q`, `boundedBSGSOracleBound bound g ((cm : ZMod q) • g)` returns `some cm` using at
most `2 * Nat.sqrt (bound - 1) + 1` oracle queries. -/
theorem evalPure_groupAnswer_boundedBSGSOracleBound [DecidableEq G] {g : G}
    (hg : Function.Injective fun β : ZMod q ↦ β • g) {bound cm : ℕ}
    (hcm : cm < bound) (hcmq : cm < q) :
    (boundedBSGSOracleBound (q := q) bound g ((cm : ZMod q) • g)).evalPure (groupAnswer q g) =
      some cm :=
  evalPure_groupAnswer_boundedBSGSOracle hg (bsgsStepSize_pos bound)
    (lt_of_lt_of_le hcm (le_bsgsStepSize_sq (Nat.zero_lt_of_lt hcm))) hcmq

/-- **Correctness of `bruteForceOracle` in a `ZMod q`-module**: for `cm < bound` and `cm < q`,
`bruteForceOracle bound g ((cm : ZMod q) • g)` returns `some cm`. -/
theorem evalPure_groupAnswer_bruteForceOracle [DecidableEq G] {g : G}
    (hg : Function.Injective fun β : ZMod q ↦ β • g) {bound cm : ℕ}
    (hcm : cm < bound) (hcmq : cm < q) :
    (bruteForceOracle (q := q) bound g ((cm : ZMod q) • g)).evalPure (groupAnswer q g) =
      some cm := by
  match bound with
  | 0 => cases hcm
  | 1 =>
    have h0 : cm = 0 := by omega
    subst h0
    simp [bruteForceOracle, groupAnswer]
  | k + 2 =>
    have hpos : (walkAdd (q := q) g g k).evalPure (groupAnswer q g) =
        (List.range (k + 1)).map fun i : ℕ ↦ ((i + 1 : ℕ) : ZMod q) • g := by
      have h1 := evalPure_walkAdd_groupAnswer (q := q) g 1 1 k
      rw [one_smul] at h1
      rw [h1]
      exact List.map_congr_left fun i _ => by
        congr 1
        push_cast
        ring
    have htab : (0 : ZMod q) • g ::
        ((List.range (k + 1)).map fun i : ℕ ↦ ((i + 1 : ℕ) : ZMod q) • g) =
        (List.range (k + 2)).map fun j : ℕ ↦ (j : ZMod q) • g := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      cases i with
      | zero => simp
      | succ i => simp
    simp only [bruteForceOracle, OracleComp.evalPure_bind, OracleComp.evalPure_query,
      OracleComp.evalPure_pure, groupAnswer, hpos, htab]
    set tab := (List.range (k + 2)).map fun j : ℕ ↦ (j : ZMod q) • g
    have hmem : ((cm : ZMod q) • g) ∈ tab :=
      List.mem_map_of_mem (List.mem_range.mpr hcm)
    rw [ite_eq_left hmem]
    have hlen : cm < tab.length := by simp [tab, hcm]
    have hget : tab[cm]'hlen = (cm : ZMod q) • g := by simp [tab]
    have hle : tab.idxOf ((cm : ZMod q) • g) ≤ cm := by
      rw [← hget]
      exact idxOf_le_of_getElem_aux hlen
    have hidx : tab.idxOf ((cm : ZMod q) • g) = cm := by
      by_contra hne
      have hlt : tab.idxOf ((cm : ZMod q) • g) < cm := lt_of_le_of_ne hle hne
      have hsmul : ((tab.idxOf ((cm : ZMod q) • g) : ℕ) : ZMod q) • g = (cm : ZMod q) • g := by
        have h1 := getElem_idxOf_aux hmem
        simpa only [tab, List.getElem_map, List.getElem_range] using h1
      exact natCast_zmod_ne_of_lt hlt hcmq (hg hsmul)
    rw [hidx]

end GroupAnswerCorrectness

/-! ### Upstream `CslibFrontier` Full-Group and Subgroup BSGS Recalls -/

/-- Upstream recall of full-group Baby-Step Giant-Step correctness and query bound from
`CslibFrontier.Crypto.Computational.GenericGroup.BabyStepGiantStep` when searching the full
cyclic group of order `q`. -/
theorem fullGroupBSGS_correct_and_bounded [NeZero q] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {g : G}
    (hg : Function.Injective fun β : ZMod q ↦ β • g) (α : ZMod q) :
    (babyStepGiantStep (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g (α • g)).evalPure
        (groupAnswer q g) = α ∧
      OracleComp.IsQueryBounded
        (babyStepGiantStep (q := q) (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g (α • g))
        (2 * Nat.sqrt (q - 1)) := by
  have hsq : q ≤ (Nat.sqrt (q - 1) + 1) * (Nat.sqrt (q - 1) + 1) := by
    have h := Nat.lt_succ_sqrt (q - 1)
    have hq := NeZero.ne q
    rw [Nat.succ_eq_add_one] at h
    omega
  refine ⟨evalPure_groupAnswer_babyStepGiantStep hg hsq α, ?_⟩
  simpa only [Nat.add_sub_cancel, two_mul] using
    isQueryBounded_babyStepGiantStep (q := q)
      (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g (α • g)

/-- Upstream recall of subgroup Baby-Step Giant-Step correctness and query bound from
`CslibFrontier.Crypto.Computational.GenericGroup.BabyStepGiantStep`. -/
theorem subgroupBSGS_correct_and_bounded [NeZero q] [DecidableEq S] {L : ZMod q → S}
    (hL : Function.Injective L) {w : ℕ} {t : ZMod q} (ht : addOrderOf t = w)
    {a : ℕ} (ha : a < w) :
    (subgroupDlog w (L t) (L (a * t))).evalPure (answer L) = a ∧
      OracleComp.IsQueryBounded (subgroupDlog (q := q) w (L t) (L (a * t)))
        (2 * Nat.sqrt (w - 1)) :=
  ⟨evalPure_subgroupDlog hL (fun β₁ β₂ => by rw [answer_op_label hL, one_mul, one_mul]) ht ha,
    isQueryBounded_subgroupDlog w (L t) (L (a * t))⟩

end GenericGroupOracle

end Papers.arxiv_2505_23772
