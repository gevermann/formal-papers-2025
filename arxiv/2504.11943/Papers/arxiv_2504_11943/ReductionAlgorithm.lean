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

public import Papers.arxiv_2504_11943.BruteForceAlgorithm
public import Papers.arxiv_2504_11943.DecompositionTheory

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Instance Reduction, Valuation Splitting, and Non-Basic Witness Search

Section 4 computable building blocks from `2026-01-07_div_R1.tex`: `listGcdCost`,
`cycleListDivCost`, `cycleListContractPrimeCost`,
`cycleListContractCost`, `reduceInstanceListCost`, `padicValCost`, `stripFactorCost`,
`filterByPadicValListCost`, and `findNonBasicWitnessCost`. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2504_11943

namespace CycleSum

/-! ### Private Arithmetic and Length Helpers -/

private lemma length_le_size_of_isCanon {L : CycleList} (hL : IsCanonCycleList L) :
    L.length ≤ (toCycleSum L).size := by have := length_mul_succ_le_two_mul_size hL; nlinarith

private lemma key_le_size_of_isCanon' {L : CycleList} (hL : IsCanonCycleList L)
    {p : ℕ × ℕ} (hp : p ∈ L) : p.1 ≤ (toCycleSum L).size :=
  le_size_of_mem_support (hL.mem_support_toCycleSum_iff.mpr ⟨p.2, hp⟩)

private lemma log_two_le_self (n : ℕ) : Nat.log 2 n ≤ n := by
  rcases eq_or_ne n 0 with rfl | h; · simp
  exact (Nat.lt_pow_self (by decide : 1 < 2)).le.trans (Nat.pow_log_le_self 2 h)

private lemma log_two_sq_le_two_mul' (n : ℕ) : (Nat.log 2 n) ^ 2 ≤ 2 * n := by
  have hpow : ∀ k : ℕ, k ^ 2 ≤ 2 * 2 ^ k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | _ | k <;> try decide
      have hih := ih (k + 3) (by omega)
      have hsq : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
        rw [show (k + 4) ^ 2 = k ^ 2 + 8 * k + 16 by ring,
          show 2 * (k + 3) ^ 2 = 2 * k ^ 2 + 12 * k + 18 by ring]; omega
      calc (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := hsq
        _ ≤ 2 * (2 * 2 ^ (k + 3)) := Nat.mul_le_mul_left 2 hih
        _ = 2 * 2 ^ (k + 4) := by rw [Nat.pow_succ']; ring
  rcases eq_or_ne n 0 with rfl | h; · simp
  exact (hpow (Nat.log 2 n)).trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 h))

private lemma log_two_add_one_le {a n : ℕ} (ha : 0 < a) (h2a : 2 * a ≤ n) :
    Nat.log 2 a + 1 ≤ Nat.log 2 n := by
  rw [← Nat.log_mul_base (by decide : 1 < 2) ha.ne', mul_comm]; exact Nat.log_mono_right h2a

private lemma log_two_div_add_one {p n : ℕ} (hp : 2 ≤ p) (hmod : n % p = 0) (hn : 0 < n) :
    Nat.log 2 (n / p) + 1 ≤ Nat.log 2 n ∧ n / p < n :=
  ⟨log_two_add_one_le (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hmod)) (by omega))
    ((Nat.mul_le_mul_right _ hp).trans (Nat.mul_div_le n p)), Nat.div_lt_self hn (by omega)⟩

/-! ### Computable List GCD (`listGcdCost`) -/

/-- Cost-instrumented GCD over a list of natural numbers (returning `(0, 1)` on `[]`). -/
def listGcdCost : List ℕ → ℕ × ℕ
  | [] => (0, 1)
  | x :: r => let (g, c₁) := listGcdCost r; let (g', c₂) := gcdCost x g; (g', c₁ + c₂ + 1)

private lemma dvd_listGcdCost_fst_iff (L : List ℕ) (d : ℕ) :
    d ∣ (listGcdCost L).1 ↔ ∀ x ∈ L, d ∣ x := by induction L with
  | nil => simp [listGcdCost]
  | cons x rest ih =>
    rw [listGcdCost]; dsimp only; rw [gcdCost_fst, Nat.dvd_gcd_iff, ih]
    exact ⟨fun ⟨hx, hr⟩ y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hx) (hr y),
      fun h ↦ ⟨h x List.mem_cons_self, fun y hy ↦ h y (List.mem_cons_of_mem _ hy)⟩⟩

/-- Correctness of `listGcdCost` matching `finsetGcd`. -/
theorem listGcdCost_fst (L : List ℕ) : (listGcdCost L).1 = finsetGcd L.toFinset :=
  Nat.dvd_antisymm
    (dvd_finsetGcd_iff.mpr fun _ hx ↦
      (dvd_listGcdCost_fst_iff L _).mp dvd_rfl _ (List.mem_toFinset.mp hx))
    ((dvd_listGcdCost_fst_iff L _).mpr fun _ hx ↦ finsetGcd_dvd (List.mem_toFinset.mpr hx))

private lemma listGcdCost_fst_le (L : List ℕ) {M : ℕ} (hM : ∀ x ∈ L, x ≤ M) :
    (listGcdCost L).1 ≤ M := by induction L with
  | nil => simp [listGcdCost]
  | cons x rest ih =>
    rw [listGcdCost]; dsimp only; rw [gcdCost_fst]
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simpa using ih fun y hy ↦ hM y (List.mem_cons_of_mem _ hy)
    · exact (Nat.gcd_le_left _ hx).trans (hM x List.mem_cons_self)

/-- Logarithmic-per-element step bound for `listGcdCost`. -/
theorem listGcdCost_snd_le (L : List ℕ) {M : ℕ} (hM : ∀ x ∈ L, x ≤ M) :
    (listGcdCost L).2 ≤ L.length * (2 * Nat.log 2 (2 * M + 1) + 4) + 1 := by induction L with
  | nil => simp [listGcdCost]
  | cons x rest ih =>
    have hm := fun y hy ↦ hM y (List.mem_cons_of_mem _ hy)
    have := hM x List.mem_cons_self; have := listGcdCost_fst_le rest hm; have := ih hm
    have : Nat.log 2 (x + (listGcdCost rest).1 + 1) ≤ Nat.log 2 (2 * M + 1) :=
      Nat.log_mono_right (by omega)
    have := gcdCost_snd_le x (listGcdCost rest).1
    rw [listGcdCost]; dsimp only; rw [List.length_cons, Nat.add_one_mul]; omega

/-! ### Computable Cycle-Length Division (`cycleListDivCost`) -/

/-- Auxiliary recursion for `cycleListDivCost` with positive divisor `d`. -/
def cycleListDivAux (d : ℕ) : CycleList → CycleList × ℕ
  | [] => ([], 1)
  | (b, cb) :: rest =>
    let (res, c) := cycleListDivAux d rest
    if b % d = 0 then ((b / d, cb) :: res, c + 1) else (res, c + 1)

/-- Cost-instrumented cycle-length division `B ⊘ d` on `CycleList`. -/
def cycleListDivCost (B : CycleList) (d : ℕ) : CycleList × ℕ :=
  if d = 0 then ([], 1) else cycleListDivAux d B

private lemma mem_cycleListDivAux_iff {d : ℕ} (hd : 0 < d) {B : CycleList} {l c : ℕ} :
    (l, c) ∈ (cycleListDivAux d B).1 ↔ (d * l, c) ∈ B := by induction B with
  | nil => simp [cycleListDivAux]
  | cons q _ ih =>
    rcases q with ⟨b, cb⟩; rw [cycleListDivAux]; dsimp only; split_ifs with hmod
    · rw [List.mem_cons, List.mem_cons, Prod.mk.injEq, Prod.mk.injEq, ih]; constructor
      · rintro (⟨rfl, rfl⟩ | h)
        exacts [Or.inl ⟨Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod), rfl⟩, Or.inr h]
      · rintro (⟨hbl, rfl⟩ | h)
        exacts [Or.inl ⟨by rw [← hbl, Nat.mul_div_right l hd], rfl⟩, Or.inr h]
    · rw [List.mem_cons, Prod.mk.injEq, ih]; exact ⟨Or.inr, fun h ↦ h.elim
        (fun ⟨hbl, _⟩ ↦ False.elim (hmod (by rw [← hbl, Nat.mul_mod_right]))) id⟩

private lemma isCanonCycleList_cycleListDivAux {d : ℕ} (hd : 0 < d) :
    ∀ {B : CycleList}, IsCanonCycleList B → IsCanonCycleList (cycleListDivAux d B).1
  | [], _ => by simp [cycleListDivAux]
  | (b, cb) :: rest, hB => by
    obtain ⟨⟨hb, hcb⟩, hrest, hgt⟩ := isCanonCycleList_cons.mp hB
    rw [cycleListDivAux]; dsimp only; split_ifs with hmod
    · refine isCanonCycleList_cons.mpr ⟨⟨Nat.div_pos (Nat.le_of_dvd hb
        (Nat.dvd_of_mod_eq_zero hmod)) hd, hcb⟩, isCanonCycleList_cycleListDivAux hd hrest,
        fun r hr ↦ Nat.lt_of_mul_lt_mul_left (by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)]
          exact hgt (d * r.1, r.2) ((mem_cycleListDivAux_iff hd).mp hr))⟩
    · exact isCanonCycleList_cycleListDivAux hd hrest

/-- `cycleListDivCost` preserves `IsCanonCycleList`. -/
theorem isCanonCycleList_cycleListDivCost {B : CycleList} (hB : IsCanonCycleList B) (d : ℕ) :
    IsCanonCycleList (cycleListDivCost B d).1 := by
  rw [cycleListDivCost]; split_ifs with hd0
  exacts [isCanonCycleList_nil, isCanonCycleList_cycleListDivAux (Nat.pos_of_ne_zero hd0) hB]

/-- Algebraic correctness of `cycleListDivCost` on canonical lists. -/
theorem toCycleSum_cycleListDivCost {B : CycleList} (hB : IsCanonCycleList B) (d : ℕ) :
    toCycleSum (cycleListDivCost B d).1 = cycleDiv (toCycleSum B) d := by
  rw [cycleListDivCost]; split_ifs with hd0; · subst hd0; simp
  have hd := Nat.pos_of_ne_zero hd0; have hB' := isCanonCycleList_cycleListDivAux hd hB
  apply ext_coeff; intro l _; rw [coeff_cycleDiv]
  by_cases hl : l ∈ (toCycleSum (cycleListDivAux d B).1).support
  · obtain ⟨c, hc⟩ := hB'.mem_support_toCycleSum_iff.mp hl
    rw [hB'.coeff_toCycleSum_of_mem hc,
      hB.coeff_toCycleSum_of_mem ((mem_cycleListDivAux_iff hd).mp hc)]
  · have hdl : d * l ∉ (toCycleSum B).support := fun hm ↦ by
      obtain ⟨c, hc⟩ := hB.mem_support_toCycleSum_iff.mp hm
      exact hl (hB'.mem_support_toCycleSum_iff.mpr ⟨c, (mem_cycleListDivAux_iff hd).mpr hc⟩)
    rw [coeff_eq_zero_of_notMem_support hl, coeff_eq_zero_of_notMem_support hdl]

/-- Linear step bound for `cycleListDivCost`: at most `B.length + 1`. -/
theorem cycleListDivCost_snd_le (B : CycleList) (d : ℕ) :
    (cycleListDivCost B d).2 ≤ B.length + 1 := by
  rw [cycleListDivCost]; split_ifs; · simp
  induction B with
  | nil => simp [cycleListDivAux]
  | cons _ _ _ =>
    rw [cycleListDivAux]; dsimp only; split_ifs <;> dsimp only <;> rw [List.length_cons] <;> omega

/-! ### Computable Contraction (`cycleListContractPrimeCost`, `cycleListContractCost`) -/

/-- Auxiliary recursion for `cycleListContractPrimeCost` with positive step `p`. -/
def cycleListContractPrimeAux (p : ℕ) : CycleList → CycleList × ℕ
  | [] => ([], 1)
  | (a, ca) :: rest =>
    let (acc, c₁) := cycleListContractPrimeAux p rest
    let (res, c₂) :=
      if a % p = 0 then cycleListInsertCost (a / p) (p * ca) acc else cycleListInsertCost a ca acc
    (res, c₁ + c₂ + 1)

/-- Cost-instrumented single-step contraction `A ⊠ p` on `CycleList`. -/
def cycleListContractPrimeCost (A : CycleList) (p : ℕ) : CycleList × ℕ :=
  if p = 0 then ([], 1) else cycleListContractPrimeAux p A

private lemma isCanonCycleList_cycleListContractPrimeAux (p : ℕ) (A : CycleList) :
    IsCanonCycleList (cycleListContractPrimeAux p A).1 := by
  induction A with
  | nil => simp [cycleListContractPrimeAux]
  | cons _ _ ih => rw [cycleListContractPrimeAux]; dsimp only; split_ifs <;>
      exact isCanonCycleList_cycleListInsertCost _ _ ih

/-- The output of `cycleListContractPrimeCost` is always a canonical cycle list. -/
theorem isCanonCycleList_cycleListContractPrimeCost (A : CycleList) (p : ℕ) :
    IsCanonCycleList (cycleListContractPrimeCost A p).1 := by
  rw [cycleListContractPrimeCost]; split_ifs
  exacts [isCanonCycleList_nil, isCanonCycleList_cycleListContractPrimeAux p A]

/-- Algebraic correctness of `cycleListContractPrimeCost`. -/
theorem toCycleSum_cycleListContractPrimeCost (A : CycleList) (p : ℕ) :
    toCycleSum (cycleListContractPrimeCost A p).1 = cycleContractPrime (toCycleSum A) p := by
  rw [cycleListContractPrimeCost]; split_ifs with hp0; · subst hp0; simp
  have hp := Nat.pos_of_ne_zero hp0
  induction A with
  | nil => simp [cycleListContractPrimeAux]
  | cons q _ ih =>
    rcases q with ⟨a, ca⟩; rw [cycleListContractPrimeAux]; dsimp only
    rw [toCycleSum_cons, cycleContractPrime_add, cycleContractPrime_nsmul,
      cycleContractPrime_cycle a p hp]
    by_cases hmod : a % p = 0
    · rw [ite_eq_left hmod, ite_eq_left (Nat.dvd_of_mod_eq_zero hmod),
        toCycleSum_cycleListInsertCost, ih, smul_smul, mul_comm p ca]; ac_rfl
    · rw [ite_eq_right hmod, ite_eq_right fun hd ↦ hmod (Nat.mod_eq_zero_of_dvd hd),
        toCycleSum_cycleListInsertCost, ih]; ac_rfl

private lemma cycleListContractPrimeAux_bounds (p : ℕ) (A : CycleList) :
    (cycleListContractPrimeAux p A).1.length ≤ A.length ∧
      2 * (cycleListContractPrimeAux p A).2 ≤ A.length * (A.length + 3) + 2 := by
  induction A with
  | nil => simp [cycleListContractPrimeAux]
  | cons q rest ih =>
    rcases q with ⟨a, ca⟩; obtain ⟨hlen, hcost⟩ := ih
    set acc := (cycleListContractPrimeAux p rest).1
    rw [cycleListContractPrimeAux]; dsimp only; split_ifs <;> rw [List.length_cons]
    · have := cycleListInsertCost_length_le (a / p) (p * ca) acc
      have := cycleListInsertCost_snd_le (a / p) (p * ca) acc; constructor <;> nlinarith
    · have := cycleListInsertCost_length_le a ca acc
      have := cycleListInsertCost_snd_le a ca acc; constructor <;> nlinarith

/-- Linear-in-`|A|` step bound for `cycleListContractPrimeCost` on canonical lists. -/
theorem cycleListContractPrimeCost_snd_le {A : CycleList} (hA : IsCanonCycleList A) (p : ℕ) :
    (cycleListContractPrimeCost A p).2 ≤ 5 * (toCycleSum A).size + 1 := by
  rw [cycleListContractPrimeCost]; split_ifs; · simp
  have := (cycleListContractPrimeAux_bounds p A).2
  have := length_mul_succ_le_two_mul_size hA; have := length_le_size_of_isCanon hA; nlinarith

/-- Fuel-bounded structural contraction recursion `A ⊠ d` on `CycleList`. -/
def cycleListContractFuel (A : CycleList) : ℕ → ℕ → CycleList × ℕ
  | 0, _ => ([], 1)
  | f + 1, d =>
    if d = 0 then ([], 1) else if d = 1 then (A, 1)
    else
      let (p, c₁) := minFacCost d; let (A', c₂) := cycleListContractFuel A f (d / p)
      let (A'', c₃) := cycleListContractPrimeCost A' p; (A'', c₁ + c₂ + c₃ + 1)

/-- Cost-instrumented general contraction `A ⊠ d` on `CycleList`. -/
def cycleListContractCost (A : CycleList) (d : ℕ) : CycleList × ℕ :=
  cycleListContractFuel A (d + 1) d

private lemma isCanonCycleList_cycleListContractFuel {A : CycleList} (hA : IsCanonCycleList A) :
    ∀ f d : ℕ, IsCanonCycleList (cycleListContractFuel A f d).1
  | 0, _ => isCanonCycleList_nil
  | f + 1, d => by
    rw [cycleListContractFuel]; split_ifs
    exacts [isCanonCycleList_nil, hA, isCanonCycleList_cycleListContractPrimeCost _ _]

/-- `cycleListContractCost` preserves `IsCanonCycleList`. -/
theorem isCanonCycleList_cycleListContractCost {A : CycleList} (hA : IsCanonCycleList A)
    (d : ℕ) : IsCanonCycleList (cycleListContractCost A d).1 :=
  isCanonCycleList_cycleListContractFuel hA (d + 1) d

private lemma toCycleSum_cycleListContractFuel (A : CycleList) :
    ∀ f d : ℕ, d + 1 ≤ f →
      toCycleSum (cycleListContractFuel A f d).1 = cycleContract (toCycleSum A) d
  | 0, _, hf => by omega
  | f + 1, d, hf => by
    rw [cycleListContractFuel]
    by_cases hd0 : d = 0; · subst hd0; simp
    by_cases hd1 : d = 1; · subst hd1; simp
    rw [ite_eq_right hd0, ite_eq_right hd1]; dsimp only; rw [minFacCost_fst]
    set p := d.minFac; have hp : p.Prime := Nat.minFac_prime hd1; have hpd := Nat.minFac_dvd d
    have hqp_pos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
    have hqp_lt : d / p < d := Nat.div_lt_self (by omega) hp.one_lt
    rw [toCycleSum_cycleListContractPrimeCost, toCycleSum_cycleListContractFuel A f (d / p)
      (by omega), ← cycleContract_prime _ hp, cycleContract_mul _ hqp_pos hp.pos,
      Nat.div_mul_cancel hpd]

/-- Algebraic correctness of `cycleListContractCost`. -/
theorem toCycleSum_cycleListContractCost (A : CycleList) (d : ℕ) :
    toCycleSum (cycleListContractCost A d).1 = cycleContract (toCycleSum A) d :=
  toCycleSum_cycleListContractFuel A (d + 1) d le_rfl

private lemma cycleListContractFuel_snd_le {A : CycleList} (hA : IsCanonCycleList A)
    {Bsz : ℕ} (hAB : (toCycleSum A).size ≤ Bsz) :
    ∀ f d : ℕ, d + 1 ≤ f → d ≤ Bsz →
      (cycleListContractFuel A f d).2 ≤ Nat.log 2 d * (6 * Bsz + 5) + 1
  | 0, _, hf, _ => by omega
  | f + 1, d, hf, hd => by
    rw [cycleListContractFuel]
    by_cases hd0 : d = 0; · subst hd0; simp
    by_cases hd1 : d = 1; · subst hd1; simp
    rw [ite_eq_right hd0, ite_eq_right hd1]; dsimp only; rw [minFacCost_fst]
    set p := d.minFac; have hp : p.Prime := Nat.minFac_prime hd1; have hpd := Nat.minFac_dvd d
    have hqp_pos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
    have hqp_lt : d / p < d := Nat.div_lt_self (by omega) hp.one_lt
    have := (minFacCost_snd_le d).trans (Nat.add_le_add_right ((Nat.sqrt_le_self d).trans hd) 3)
    have := cycleListContractFuel_snd_le hA hAB f (d / p) (by omega) (by omega)
    have := cycleListContractPrimeCost_snd_le
      (isCanonCycleList_cycleListContractFuel hA f (d / p)) p
    rw [toCycleSum_cycleListContractFuel A f (d / p) (by omega),
      size_cycleContract _ hqp_pos] at this
    have hmul := Nat.mul_le_mul_right (6 * Bsz + 5)
      (log_two_add_one_le hqp_pos ((Nat.mul_le_mul_right _ hp.two_le).trans (Nat.mul_div_le d p)))
    rw [Nat.add_one_mul] at hmul; omega

/-- Quadratic step bound for `cycleListContractCost` when `d ≤ Bsz`, `|A| ≤ Bsz`, and `1 ≤ Bsz`. -/
theorem cycleListContractCost_snd_le_of_le {A : CycleList} (hA : IsCanonCycleList A)
    {d Bsz : ℕ} (hd : d ≤ Bsz) (hAB : (toCycleSum A).size ≤ Bsz) (hBpos : 1 ≤ Bsz) :
    (cycleListContractCost A d).2 ≤ 24 * Bsz ^ 2 := by
  have := cycleListContractFuel_snd_le hA hAB (d + 1) d le_rfl hd
  have := Nat.mul_le_mul_right (6 * Bsz + 5) ((log_two_le_self d).trans hd)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) Bsz; rw [cycleListContractCost]; nlinarith

/-! ### Computable Instance Reduction (`reduceInstanceListCost`) -/

/-- Cost-instrumented computable instance reduction returning `((A', B', d), cost)` where
`d = gcd L(A, B)`, `A' = A ⊠ d`, and `B' = B ⊘ d`. -/
def reduceInstanceListCost (A B : CycleList) : (CycleList × CycleList × ℕ) × ℕ :=
  let rL := instanceSupportListCost A B; let rd := listGcdCost rL.1
  let rA := cycleListContractCost A rd.1; let rB := cycleListDivCost B rd.1
  ((rA.1, rB.1, rd.1), rL.2 + rd.2 + rA.2 + rB.2 + 1)

/-- Correctness specification for `reduceInstanceListCost` on consistent canonical instances. -/
theorem reduceInstanceListCost_spec {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hc : IsConsistent (toCycleSum A) (toCycleSum B)) :
    let A' := (reduceInstanceListCost A B).1.1; let B' := (reduceInstanceListCost A B).1.2.1
    let d := (reduceInstanceListCost A B).1.2.2
    IsCanonCycleList A' ∧ IsCanonCycleList B' ∧ 0 < d ∧
      d = finsetGcd (instanceSupport (toCycleSum A) (toCycleSum B)) ∧
      toCycleSum A' = (reduceInstance (toCycleSum A) (toCycleSum B)).1 ∧
      toCycleSum B' = (reduceInstance (toCycleSum A) (toCycleSum B)).2 := by
  rw [reduceInstanceListCost]; dsimp only
  have hd : (listGcdCost (instanceSupportListCost A B).1).1 =
      finsetGcd (instanceSupport (toCycleSum A) (toCycleSum B)) := by
    rw [listGcdCost_fst, (toFinset_instanceSupportListCost hA hB).1]
  exact ⟨isCanonCycleList_cycleListContractCost hA _, isCanonCycleList_cycleListDivCost hB _,
    hd ▸ (reduceInstance_spec hc).1, hd,
    by rw [toCycleSum_cycleListContractCost, hd, reduceInstance_def],
    by rw [toCycleSum_cycleListDivCost hB, hd, reduceInstance_def]⟩

/-- Quadratic $O(|B|^2)$ step bound for `reduceInstanceListCost` when `|A| ≤ |B|` and `1 ≤ |B|`. -/
theorem reduceInstanceListCost_snd_le_of_size_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hAB : (toCycleSum A).size ≤ (toCycleSum B).size)
    (hBpos : 1 ≤ (toCycleSum B).size) :
    (reduceInstanceListCost A B).2 ≤ 65 * (toCycleSum B).size ^ 2 := by
  set Bsz := (toCycleSum B).size; rw [reduceInstanceListCost]; dsimp only
  set L := (instanceSupportListCost A B).1
  have hLmax : ∀ x ∈ L, x ≤ Bsz := fun x hx ↦ ((mem_instanceSupport.mp
    ((mem_instanceSupportListCost_iff hA hB x).mp hx)).2.1).trans (Nat.div_le_self Bsz _)
  have hLlen : L.length ≤ Bsz := (toFinset_instanceSupportListCost hA hB).2.2 ▸
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (by simpa [Nat.card_Icc] using Nat.div_le_self Bsz (toCycleSum A).size)
  have hd := listGcdCost_fst_le L hLmax
  have := instanceSupportListCost_snd_le_of_pos hA hB hBpos
  have := (listGcdCost_snd_le L hLmax).trans (Nat.add_le_add_right
    (Nat.mul_le_mul hLlen (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (log_two_le_self (2 * Bsz + 1))) 4)) 1)
  have := cycleListContractCost_snd_le_of_le hA hd hAB hBpos
  have := (cycleListDivCost_snd_le B (listGcdCost L).1).trans
    (Nat.add_le_add_right (length_le_size_of_isCanon hB) 1)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) Bsz; nlinarith

/-! ### Computable `p`-adic Valuation, Factor Stripping, and Splitting -/

/-- Fuel-bounded structural recursion stripping all factors of `p` from `n`, returning
`((k, m), cost)` with `p ^ k * m = n` and `¬ p ∣ m`. -/
def stripFactorFuel (p : ℕ) : ℕ → ℕ → (ℕ × ℕ) × ℕ
  | 0, n => ((0, n), 1)
  | f + 1, n =>
    if p ≤ 1 ∨ n = 0 then ((0, n), 1)
    else if n % p = 0 then let km := stripFactorFuel p f (n / p); ((km.1.1 + 1, km.1.2), km.2 + 1)
    else ((0, n), 1)

/-- Cost-instrumented stripping of all powers of `p` dividing `n`. -/
def stripFactorCost (p n : ℕ) : (ℕ × ℕ) × ℕ := stripFactorFuel p (n + 1) n

/-- Fuel-bounded structural recursion computing `(padicValNat p n, cost)`. -/
def padicValFuel (p f n : ℕ) : ℕ × ℕ := ((stripFactorFuel p f n).1.1, (stripFactorFuel p f n).2)

/-- Cost-instrumented computation of `padicValNat p n`. -/
def padicValCost (p n : ℕ) : ℕ × ℕ := padicValFuel p (n + 1) n

private lemma stripFactorFuel_fst (p : ℕ) :
    ∀ f n : ℕ, n + 1 ≤ f → (stripFactorFuel p f n).1.1 = padicValNat p n
  | 0, _, hf => by omega
  | f + 1, n, hf => by
    rw [stripFactorFuel]; split_ifs with hbad hmod
    · rcases hbad with hp1 | rfl
      · by_cases hn0 : n = 0 <;> rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
          simp [Nat.padicValNat_def, hn0, multiplicity_eq_zero_of_not_dvd]
      · simp [Nat.padicValNat_def]
    · dsimp only
      have hp : 1 < p := by omega
      have hpd := Nat.dvd_of_mod_eq_zero hmod
      have hq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) (by omega)
      have hlt : n / p < n := Nat.div_lt_self (by omega) hp
      rw [stripFactorFuel_fst p f (n / p) (by omega), Nat.padicValNat_def, Nat.padicValNat_def]
      conv_rhs => rw [← Nat.mul_div_cancel' hpd]
      rw [multiplicity_base_mul hp hq.ne']
    · rw [Nat.padicValNat_def,
        multiplicity_eq_zero_of_not_dvd fun h ↦ hmod (Nat.mod_eq_zero_of_dvd h)]

/-- Correctness of `padicValCost` matching `padicValNat`. -/
theorem padicValCost_fst (p n : ℕ) : (padicValCost p n).1 = padicValNat p n :=
  stripFactorFuel_fst p (n + 1) n le_rfl

private lemma stripFactorFuel_spec {p : ℕ} (hp : 1 < p) :
    ∀ f n : ℕ, n + 1 ≤ f → 0 < n →
      let k := (stripFactorFuel p f n).1.1; let m := (stripFactorFuel p f n).1.2
      p ^ k * m = n ∧ ¬ p ∣ m ∧ 0 < m ∧ m ≤ n
  | 0, _, hf, _ => by omega
  | f + 1, n, hf, hn => by
    rw [stripFactorFuel]; split_ifs with hbad hmod; · omega
    · dsimp only; have hpd := Nat.dvd_of_mod_eq_zero hmod
      have hq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpd) (by omega)
      have hlt : n / p < n := Nat.div_lt_self hn hp
      obtain ⟨heq, hndvd, hmpos, hmle⟩ := stripFactorFuel_spec hp f (n / p) (by omega) hq
      exact ⟨by rw [pow_succ', mul_assoc, heq, Nat.mul_div_cancel' hpd],
        hndvd, hmpos, hmle.trans (Nat.div_le_self n p)⟩
    · exact ⟨by simp, fun h ↦ hmod (Nat.mod_eq_zero_of_dvd h), hn, le_rfl⟩

/-- Correctness specification for `stripFactorCost` when `1 < p` and `0 < n`. -/
theorem stripFactorCost_spec {p n : ℕ} (hp : 1 < p) (hn : 0 < n) :
    let k := (stripFactorCost p n).1.1; let m := (stripFactorCost p n).1.2
    p ^ k * m = n ∧ ¬ p ∣ m ∧ 0 < m ∧ m ≤ n := stripFactorFuel_spec hp (n + 1) n le_rfl hn

private lemma stripFactorFuel_snd_le (p : ℕ) :
    ∀ f n : ℕ, n + 1 ≤ f → (stripFactorFuel p f n).2 ≤ Nat.log 2 n + 2
  | 0, _, hf => by omega
  | f + 1, n, hf => by
    rw [stripFactorFuel]; split_ifs with hbad hmod <;> dsimp only; · omega
    · obtain ⟨_, _⟩ := log_two_div_add_one (by omega : 2 ≤ p) hmod (by omega)
      have := stripFactorFuel_snd_le p f (n / p) (by omega); omega
    · omega

/-- Logarithmic step bound for `stripFactorCost`: at most `Nat.log 2 n + 2`. -/
theorem stripFactorCost_snd_le (p n : ℕ) : (stripFactorCost p n).2 ≤ Nat.log 2 n + 2 :=
  stripFactorFuel_snd_le p (n + 1) n le_rfl

/-- Logarithmic step bound for `padicValCost`: at most `Nat.log 2 n + 2`. -/
theorem padicValCost_snd_le (p n : ℕ) : (padicValCost p n).2 ≤ Nat.log 2 n + 2 :=
  stripFactorCost_snd_le p n

/-- Cost-instrumented partition of `B` into `(B₁, B₂)` retaining cycles with `padicValNat p b = v`
in `B₁` and the remaining cycles in `B₂`. -/
def filterByPadicValListCost (B : CycleList) (p v : ℕ) : (CycleList × CycleList) × ℕ :=
  match B with
  | [] => (([], []), 1)
  | (b, cb) :: rest =>
    let vp := padicValCost p b; let sub := filterByPadicValListCost rest p v
    if vp.1 = v then (((b, cb) :: sub.1.1, sub.1.2), vp.2 + sub.2 + 1)
    else ((sub.1.1, (b, cb) :: sub.1.2), vp.2 + sub.2 + 1)

private lemma filterByPadicValListCost_canon_and_mem {B : CycleList} (hB : IsCanonCycleList B)
    (p v : ℕ) :
    IsCanonCycleList (filterByPadicValListCost B p v).1.1 ∧
      IsCanonCycleList (filterByPadicValListCost B p v).1.2 ∧
      (∀ q ∈ (filterByPadicValListCost B p v).1.1, q ∈ B) ∧
      (∀ q ∈ (filterByPadicValListCost B p v).1.2, q ∈ B) := by induction B with
  | nil => simp [filterByPadicValListCost]
  | cons r _ ih =>
    rcases r with ⟨b, cb⟩; obtain ⟨hb, hrest, hgt⟩ := isCanonCycleList_cons.mp hB
    obtain ⟨hB₁, hB₂, hm₁, hm₂⟩ := ih hrest; rw [filterByPadicValListCost]; split_ifs
    · exact ⟨isCanonCycleList_cons.mpr ⟨hb, hB₁, fun q hq ↦ hgt q (hm₁ q hq)⟩, hB₂,
        fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ List.mem_cons_self)
          (fun h ↦ List.mem_cons_of_mem _ (hm₁ q h)), fun q hq ↦ List.mem_cons_of_mem _ (hm₂ q hq)⟩
    · exact ⟨hB₁, isCanonCycleList_cons.mpr ⟨hb, hB₂, fun q hq ↦ hgt q (hm₂ q hq)⟩,
        fun q hq ↦ List.mem_cons_of_mem _ (hm₁ q hq), fun q hq ↦ (List.mem_cons.mp hq).elim
          (· ▸ List.mem_cons_self) (fun h ↦ List.mem_cons_of_mem _ (hm₂ q h))⟩

private lemma filterByPadicValListCost_coeff (B : CycleList) (p v l : ℕ) :
    (toCycleSum (filterByPadicValListCost B p v).1.1).coeff l =
        (if padicValNat p l = v then (toCycleSum B).coeff l else 0) ∧
      (toCycleSum (filterByPadicValListCost B p v).1.1).coeff l +
        (toCycleSum (filterByPadicValListCost B p v).1.2).coeff l = (toCycleSum B).coeff l := by
  induction B with
  | nil => simp [filterByPadicValListCost]
  | cons r rest ih =>
    rcases r with ⟨b, cb⟩; obtain ⟨ih1, ih2⟩ := ih
    rw [filterByPadicValListCost, padicValCost_fst, toCycleSum_cons, coeff_add]; dsimp only
    have hc0 : l ≠ b → (cb • cycle b).coeff l = 0 := fun hlb ↦ by
      rw [coeff_nsmul, coeff_cycle, ite_eq_right fun h ↦ hlb h.2, mul_zero]
    by_cases hv : padicValNat p b = v
    · rw [ite_eq_left hv]; dsimp only; rw [toCycleSum_cons, coeff_add]; dsimp only
      by_cases hlb : l = b
      · subst hlb; exact ⟨by rw [ih1, ite_eq_left hv, ite_eq_left hv], by omega⟩
      · exact ⟨by rw [hc0 hlb, zero_add, zero_add, ih1], by rw [hc0 hlb]; omega⟩
    · rw [ite_eq_right hv]; dsimp only; rw [toCycleSum_cons, coeff_add]; dsimp only
      by_cases hlb : l = b
      · subst hlb; exact ⟨by rw [ih1, ite_eq_right hv, ite_eq_right hv], by omega⟩
      · exact ⟨by rw [hc0 hlb, zero_add, ih1], by rw [hc0 hlb]; omega⟩

/-- Correctness specification for `filterByPadicValListCost`. -/
theorem filterByPadicValListCost_spec {B : CycleList} (hB : IsCanonCycleList B) (p v : ℕ) :
    let B₁ := (filterByPadicValListCost B p v).1.1; let B₂ := (filterByPadicValListCost B p v).1.2
    IsCanonCycleList B₁ ∧ IsCanonCycleList B₂ ∧
      toCycleSum B₁ = filterByPadicVal (toCycleSum B) p v ∧
      toCycleSum B₂ = toCycleSum B - filterByPadicVal (toCycleSum B) p v := by
  obtain ⟨hB₁, hB₂, _, _⟩ := filterByPadicValListCost_canon_and_mem hB p v
  refine ⟨hB₁, hB₂, ext_coeff_all fun l ↦ ?_, ext_coeff_all fun l ↦ ?_⟩
  · rw [coeff_filterByPadicVal, (filterByPadicValListCost_coeff B p v l).1]
  · obtain ⟨h1, h2⟩ := filterByPadicValListCost_coeff B p v l
    rw [coeff_tsub, coeff_filterByPadicVal, ← h1, ← h2, Nat.add_sub_cancel_left]

/-- Linear step bound for `filterByPadicValListCost`: at most `8 * (toCycleSum B).size + 1`. -/
theorem filterByPadicValListCost_snd_le {B : CycleList} (hB : IsCanonCycleList B) (p v : ℕ) :
    (filterByPadicValListCost B p v).2 ≤ 8 * (toCycleSum B).size + 1 := by induction B with
  | nil => simp [filterByPadicValListCost]
  | cons r _ ih =>
    rcases r with ⟨b, cb⟩; obtain ⟨⟨hb, hcb⟩, hrest, _⟩ := isCanonCycleList_cons.mp hB
    have := ih hrest; rw [filterByPadicValListCost]
    have := (padicValCost_snd_le p b).trans (Nat.add_le_add_right (log_two_le_self b) 2)
    rw [toCycleSum_cons, size.map_add, map_nsmul, smul_eq_mul, size_cycle]
    split_ifs <;> dsimp only <;> nlinarith

/-! ### Computable Non-Basic Witness Search (`findNonBasicWitnessCost`) -/

/-- Check whether some cycle length `a` in `A` satisfies `v ≤ padicValNat p a`. -/
def anyPadicValGeCost (A : CycleList) (p v : ℕ) : Bool × ℕ :=
  match A with
  | [] => (false, 1)
  | (a, _) :: rest =>
    let (va, c₁) := padicValCost p a
    if v ≤ va then (true, c₁ + 1)
    else let (res, c₂) := anyPadicValGeCost rest p v; (res, c₁ + c₂ + 1)

private lemma anyPadicValGeCost_fst_eq_true_iff {A : CycleList} (hA : IsCanonCycleList A)
    (p v : ℕ) :
    (anyPadicValGeCost A p v).1 = true ↔ ∃ a ∈ (toCycleSum A).support, v ≤ padicValNat p a := by
  induction A with
  | nil => simp [anyPadicValGeCost]
  | cons q _ ih =>
    rcases q with ⟨a, ca⟩; obtain ⟨_, hrest, _⟩ := isCanonCycleList_cons.mp hA
    rw [anyPadicValGeCost, ← Prod.mk.eta (p := padicValCost p a)]; dsimp only; rw [padicValCost_fst]
    by_cases hle : v ≤ padicValNat p a
    · rw [ite_eq_left hle]
      exact iff_of_true rfl ⟨a, hA.mem_support_toCycleSum_iff.mpr ⟨ca, List.mem_cons_self⟩, hle⟩
    · rw [ite_eq_right hle, ih hrest]
      refine ⟨fun ⟨a', ha', h⟩ ↦ ?_, fun ⟨a', ha', h⟩ ↦ ?_⟩
      · obtain ⟨c, hc⟩ := hrest.mem_support_toCycleSum_iff.mp ha'
        exact ⟨a', hA.mem_support_toCycleSum_iff.mpr ⟨c, List.mem_cons_of_mem _ hc⟩, h⟩
      · obtain ⟨c, hc⟩ := hA.mem_support_toCycleSum_iff.mp ha'
        rcases List.mem_cons.mp hc with h1 | h2
        exacts [False.elim (hle (by cases h1; exact h)),
          ⟨a', hrest.mem_support_toCycleSum_iff.mpr ⟨c, h2⟩, h⟩]

private lemma anyPadicValGeCost_snd_le (A : CycleList) (p v : ℕ) {Bsz : ℕ}
    (hAmax : ∀ q ∈ A, q.1 ≤ Bsz) :
    (anyPadicValGeCost A p v).2 ≤ A.length * (Nat.log 2 Bsz + 3) + 1 := by induction A with
  | nil => simp [anyPadicValGeCost]
  | cons q _ ih =>
    rcases q with ⟨a, ca⟩
    have := (padicValCost_snd_le p a).trans
      (Nat.add_le_add_right (Nat.log_mono_right (hAmax (a, ca) List.mem_cons_self)) 2)
    have := ih fun r hr ↦ hAmax r (List.mem_cons_of_mem _ hr)
    rw [anyPadicValGeCost]; dsimp only
    split_ifs <;> dsimp only <;> rw [List.length_cons, Nat.add_one_mul] <;> omega

/-- Search prime factors of `m` (with `m ∣ b`) for a prime `p` witnessing
`∀ a ∈ (toCycleSum A).support, padicValNat p a < padicValNat p b`. -/
def findWitnessForBFuel (A : CycleList) (b : ℕ) : ℕ → ℕ → Option ℕ × ℕ
  | 0, _ => (none, 1)
  | f + 1, m =>
    if m ≤ 1 then (none, 1)
    else
      let (p, c₁) := minFacCost m; let (vb, c₂) := padicValCost p b
      let (ge, c₃) := anyPadicValGeCost A p vb
      if ge then
        let (km, c₄) := stripFactorCost p m; let (res, c₅) := findWitnessForBFuel A b f km.2
        (res, c₁ + c₂ + c₃ + c₄ + c₅ + 1)
      else (some p, c₁ + c₂ + c₃ + 1)

private lemma findWitnessForBFuel_some {A : CycleList} (hA : IsCanonCycleList A) {b : ℕ} :
    ∀ f m p : ℕ, m + 1 ≤ f → (findWitnessForBFuel A b f m).1 = some p →
      p.Prime ∧ ∀ a ∈ (toCycleSum A).support, padicValNat p a < padicValNat p b
  | 0, _, _, hf, _ => by omega
  | f + 1, m, p, hf, hw => by
    rw [findWitnessForBFuel] at hw; dsimp only at hw
    by_cases hm1 : m ≤ 1; · rw [ite_eq_left hm1] at hw; simp at hw
    rw [ite_eq_right hm1, minFacCost_fst] at hw
    set q := m.minFac; have hq := Nat.minFac_prime (by omega : m ≠ 1); rw [padicValCost_fst] at hw
    by_cases hge : (anyPadicValGeCost A q (padicValNat q b)).1 = true
    · rw [ite_eq_left hge] at hw; dsimp only at hw
      obtain ⟨_, hndvd, _, hm'le⟩ := stripFactorCost_spec hq.one_lt (by omega : 0 < m)
      have hlt : (stripFactorCost q m).1.2 < m :=
        lt_of_le_of_ne hm'le fun heq ↦ hndvd (by rw [heq]; exact Nat.minFac_dvd m)
      exact findWitnessForBFuel_some hA f (stripFactorCost q m).1.2 p (by omega) hw
    · rw [ite_eq_right hge] at hw; simp only [Option.some.injEq] at hw; subst hw
      exact ⟨hq, fun a ha ↦ by_contra fun hle ↦ hge
        ((anyPadicValGeCost_fst_eq_true_iff hA q (padicValNat q b)).mpr ⟨a, ha, by omega⟩)⟩

private lemma findWitnessForBFuel_none {A : CycleList} (hA : IsCanonCycleList A) {b : ℕ} :
    ∀ f m : ℕ, m + 1 ≤ f → 0 < m → (findWitnessForBFuel A b f m).1 = none →
      ∀ p : ℕ, p.Prime → p ∣ m → ∃ a ∈ (toCycleSum A).support, padicValNat p b ≤ padicValNat p a
  | 0, _, hf, _, _ => by omega
  | f + 1, m, hf, hmpos, hw => fun p hp hpm ↦ by
    rw [findWitnessForBFuel] at hw; dsimp only at hw
    by_cases hm1 : m ≤ 1
    · rw [show m = 1 by omega] at hpm; exact absurd (Nat.dvd_one.mp hpm) hp.ne_one
    rw [ite_eq_right hm1, minFacCost_fst] at hw
    set q := m.minFac; have hq := Nat.minFac_prime (by omega : m ≠ 1); rw [padicValCost_fst] at hw
    by_cases hge : (anyPadicValGeCost A q (padicValNat q b)).1 = true
    · rw [ite_eq_left hge] at hw; dsimp only at hw
      obtain ⟨hpow, hndvd, hm'pos, hm'le⟩ := stripFactorCost_spec hq.one_lt hmpos
      set m' := (stripFactorCost q m).1.2
      have hm'lt : m' < m :=
        lt_of_le_of_ne hm'le fun heq ↦ hndvd (by rw [heq]; exact Nat.minFac_dvd m)
      rw [← hpow] at hpm; rcases hp.dvd_mul.mp hpm with hpow_dvd | hm'_dvd
      · rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpow_dvd)]
        exact (anyPadicValGeCost_fst_eq_true_iff hA q (padicValNat q b)).mp hge
      · exact findWitnessForBFuel_none hA f m' (by omega) hm'pos hw p hp hm'_dvd
    · rw [ite_eq_right hge] at hw; simp at hw

private lemma findWitnessForBFuel_snd_le {A : CycleList} (hA : IsCanonCycleList A)
    {b Bsz : ℕ} (hb : b ≤ Bsz) (hAB : (toCycleSum A).size ≤ Bsz) :
    ∀ f m : ℕ, m + 1 ≤ f → m ≤ b → (findWitnessForBFuel A b f m).2 ≤ Nat.log 2 m * (13 * Bsz) + 1
  | 0, _, hf, _ => by omega
  | f + 1, m, hf, hm => by
    rw [findWitnessForBFuel]; dsimp only
    by_cases hm1 : m ≤ 1; · rw [ite_eq_left hm1]; dsimp only; omega
    rw [ite_eq_right hm1, minFacCost_fst]; set q := m.minFac
    have hq := Nat.minFac_prime (by omega : m ≠ 1); rw [padicValCost_fst]
    have hA_log : A.length * Nat.log 2 Bsz ≤ 2 * Bsz :=
      (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp <| by
        rw [mul_pow]; exact (Nat.mul_le_mul (length_sq_le_two_mul_size hA)
          (log_two_sq_le_two_mul' Bsz)).trans (by nlinarith)
    have := (minFacCost_snd_le m).trans (Nat.add_le_add_right (Nat.sqrt_le_self m) 3)
    have := (padicValCost_snd_le q b).trans (Nat.add_le_add_right (log_two_le_self b) 2)
    have := (stripFactorCost_snd_le q m).trans (Nat.add_le_add_right (log_two_le_self m) 2)
    have h3 := anyPadicValGeCost_snd_le A q (padicValNat q b)
      fun _ hmem ↦ (key_le_size_of_isCanon' hA hmem).trans hAB
    have hc3 : (anyPadicValGeCost A q (padicValNat q b)).2 ≤ 5 * Bsz + 1 := by
      have := (length_le_size_of_isCanon hA).trans hAB; rw [mul_add] at h3; omega
    by_cases hge : (anyPadicValGeCost A q (padicValNat q b)).1 = true
    · rw [ite_eq_left hge]; dsimp only
      obtain ⟨hpow, hndvd, hm'pos, hm'le⟩ := stripFactorCost_spec hq.one_lt (by omega : 0 < m)
      set k := (stripFactorCost q m).1.1; set m' := (stripFactorCost q m).1.2
      have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦
        hndvd (by rw [hk0, pow_zero, one_mul] at hpow; exact hpow ▸ Nat.minFac_dvd m)
      have h2m' : 2 * m' ≤ m := (Nat.mul_le_mul_right m'
        (hq.two_le.trans (Nat.le_self_pow (by omega) q))).trans hpow.le
      have := findWitnessForBFuel_snd_le hA hb hAB f m' (by omega) (by omega)
      have hmul := Nat.mul_le_mul_right (13 * Bsz) (log_two_add_one_le hm'pos h2m')
      rw [Nat.add_one_mul] at hmul; omega
    · rw [ite_eq_right hge]; dsimp only
      have := Nat.le_mul_of_pos_left (13 * Bsz) (Nat.log_pos (by decide) (by omega : 2 ≤ m)); omega

/-- Cost-instrumented search for a non-basic witness `(b, p)` with `b ∈ (toCycleSum B).support`,
`p.Prime`, and `padicValNat p a < padicValNat p b` for all `a ∈ (toCycleSum A).support`. -/
def findNonBasicWitnessCost (A : CycleList) : CycleList → Option (ℕ × ℕ) × ℕ
  | [] => (none, 1)
  | (b, _) :: rest =>
    let (w, c₁) := findWitnessForBFuel A b (b + 1) b
    match w with
    | some p => (some (b, p), c₁ + 1)
    | none => let (res, c₂) := findNonBasicWitnessCost A rest; (res, c₁ + c₂ + 1)

/-- Soundness of `findNonBasicWitnessCost` when returning `some (b, p)`. -/
theorem findNonBasicWitnessCost_some {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) {b p : ℕ} (hw : (findNonBasicWitnessCost A B).1 = some (b, p)) :
    b ∈ (toCycleSum B).support ∧ p.Prime ∧
      ∀ a ∈ (toCycleSum A).support, padicValNat p a < padicValNat p b := by induction B with
  | nil => simp [findNonBasicWitnessCost] at hw
  | cons r _ ih =>
    rcases r with ⟨b₀, cb₀⟩; obtain ⟨_, hrest, _⟩ := isCanonCycleList_cons.mp hB
    rw [findNonBasicWitnessCost] at hw; dsimp only at hw
    cases hfw : (findWitnessForBFuel A b₀ (b₀ + 1) b₀).1 with
    | some q =>
      rw [hfw] at hw; simp only [Option.some.injEq, Prod.mk.injEq] at hw; obtain ⟨rfl, rfl⟩ := hw
      exact ⟨hB.mem_support_toCycleSum_iff.mpr ⟨cb₀, List.mem_cons_self⟩,
        findWitnessForBFuel_some hA (b₀ + 1) b₀ q le_rfl hfw⟩
    | none =>
      rw [hfw] at hw; dsimp only at hw
      obtain ⟨hb_supp, hp, hlt⟩ := ih hrest hw
      obtain ⟨cb, hcb⟩ := hrest.mem_support_toCycleSum_iff.mp hb_supp
      exact ⟨hB.mem_support_toCycleSum_iff.mpr ⟨cb, List.mem_cons_of_mem _ hcb⟩, hp, hlt⟩

/-- Completeness of `findNonBasicWitnessCost`: returning `none` on an instance implies `IsBasic`. -/
theorem findNonBasicWitnessCost_none {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hinst : IsInstance (toCycleSum A) (toCycleSum B))
    (hw : (findNonBasicWitnessCost A B).1 = none) :
    IsBasic (toCycleSum A) (toCycleSum B) := by
  have hAne := (isInstance_iff.mp hinst).1; refine isBasic_iff_padicValNat.mpr ⟨hinst, ?_⟩
  clear hinst; intro p hp b hb
  induction B with
  | nil => simp at hb
  | cons r _ ih =>
    rcases r with ⟨b₀, _⟩; obtain ⟨⟨hb₀, _⟩, hrest, _⟩ := isCanonCycleList_cons.mp hB
    rw [findNonBasicWitnessCost] at hw; dsimp only at hw
    cases hfw : (findWitnessForBFuel A b₀ (b₀ + 1) b₀).1 with
    | some _ => rw [hfw] at hw; simp at hw
    | none =>
      rw [hfw] at hw; dsimp only at hw
      obtain ⟨cb, hcb⟩ := hB.mem_support_toCycleSum_iff.mp hb
      rcases List.mem_cons.mp hcb with hhead | htail
      · injection hhead with hbb _; subst hbb; by_cases hpb : p ∣ b
        · exact findWitnessForBFuel_none hA (b + 1) b le_rfl hb₀ hfw p hp hpb
        · obtain ⟨a, ha⟩ := nonempty_support_of_ne_zero hAne
          exact ⟨a, ha, by rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hpb]; omega⟩
      · exact ih hrest hw (hrest.mem_support_toCycleSum_iff.mpr ⟨cb, htail⟩)

private lemma findNonBasicWitnessCost_snd_le_aux {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) {Bsz : ℕ} (hAB : (toCycleSum A).size ≤ Bsz)
    (hBB : (toCycleSum B).size ≤ Bsz) :
    (findNonBasicWitnessCost A B).2 ≤ (toCycleSum B).size * (13 * Bsz) + 2 * B.length + 1 := by
  induction B with
  | nil => simp [findNonBasicWitnessCost]
  | cons r rest ih =>
    rcases r with ⟨b, cb⟩; obtain ⟨⟨_, hcb⟩, hrest, _⟩ := isCanonCycleList_cons.mp hB
    have hBsz : (toCycleSum ((b, cb) :: rest)).size = cb * b + (toCycleSum rest).size := by
      rw [toCycleSum_cons, size.map_add, map_nsmul, smul_eq_mul, size_cycle]
    have hble : b ≤ cb * b := Nat.le_mul_of_pos_left b hcb
    have := (findWitnessForBFuel_snd_le hA (by omega) hAB (b + 1) b le_rfl le_rfl).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (log_two_le_self b)) 1)
    rw [findNonBasicWitnessCost]; dsimp only
    cases (findWitnessForBFuel A b (b + 1) b).1 <;> dsimp only <;> rw [List.length_cons]
    · have := ih hrest (by omega)
      have hmul := Nat.mul_le_mul_right (13 * Bsz)
        (by omega : b + (toCycleSum rest).size ≤ (toCycleSum ((b, cb) :: rest)).size)
      rw [add_mul] at hmul; omega
    · have := Nat.mul_le_mul_right (13 * Bsz)
        (by omega : b ≤ (toCycleSum ((b, cb) :: rest)).size); omega

/-- Quadratic $O(|B|^2)$ step bound for `findNonBasicWitnessCost` when `|A| ≤ |B|` and
`1 ≤ |B|`. -/
theorem findNonBasicWitnessCost_snd_le_of_size_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hAB : (toCycleSum A).size ≤ (toCycleSum B).size)
    (hBpos : 1 ≤ (toCycleSum B).size) :
    (findNonBasicWitnessCost A B).2 ≤ 25 * (toCycleSum B).size ^ 2 := by
  have := findNonBasicWitnessCost_snd_le_aux hA hB hAB le_rfl
  have := length_le_size_of_isCanon hB
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (toCycleSum B).size; nlinarith

end CycleSum

end Papers.arxiv_2504_11943
