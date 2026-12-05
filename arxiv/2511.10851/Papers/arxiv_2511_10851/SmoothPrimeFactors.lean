module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.SmallRDDF

/-!
# Degree-Smooth Prime Extraction (`Õ(d * bitLen m)`)

This module provides `degreeSmoothPrimeFactorsProg`, an algorithmic building block for Theorem 4.9
of Chris Umans and Siki Wang, `arXiv:2511.10851`, proved under standard Lean axioms:

* `Papers.arxiv_2511_10851.degreeSmoothPrimeFactorsProg`: extracts the multiset `R` of all prime
  factors `p ≤ d` of a positive integer `m` (with multiplicity) in `Õ(d * bitLen (d + m))` bit
  operations using binary lifting for `p`-adic valuations.
* `Papers.arxiv_2511_10851.degreeSmoothPrimeFactorsProg_spec`: correctness and dynamic bit-cost
  bound `≤ 512 * (d + 1) * bitLen (d + m + 4) * (bitLen (bitLen (d + m + 4))) ^ 4`.
-/

noncomputable section

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

section SmoothPrimeFactors

private def clampedPow (m p : ℕ) : ℕ → ℕ
  | 0 => p
  | j + 1 =>
    let x := clampedPow m p j
    if m < x * x then m + 1 else x * x

private lemma clampedPow_spec {m p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p) :
    ∀ j : ℕ, clampedPow m p j ≤ max p (m + 1) ∧
      ((clampedPow m p j = p ^ (2 ^ j) ∧ p ^ (2 ^ j) ≤ m) ∨
        (clampedPow m p j = m + 1 ∧ m < p ^ (2 ^ j)) ∨
        (j = 0 ∧ clampedPow m p j = p)) := by
  intro j
  induction j with
  | zero =>
    exact ⟨le_max_left _ _, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  | succ j ih =>
    dsimp only [clampedPow]
    set x := clampedPow m p j
    have hpow_mul : p ^ (2 ^ j) * p ^ (2 ^ j) = p ^ (2 ^ (j + 1)) := by
      rw [← pow_add, ← two_mul, pow_succ']
    split_ifs with hlt
    · refine ⟨le_max_right _ _, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
      rcases ih.2 with ⟨hx, _⟩ | ⟨_, hgt⟩ | ⟨hj0, hx⟩
      · rwa [hx, hpow_mul] at hlt
      · exact hgt.trans_le (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))
      · subst hj0; simpa [hx, pow_one, sq] using hlt
    · have hle : x * x ≤ m := Nat.le_of_not_lt hlt
      refine ⟨hle.trans ((Nat.le_succ m).trans (le_max_right _ _)), Or.inl ⟨?_, ?_⟩⟩
      · rcases ih.2 with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hj0, hx⟩
        · rw [hx, hpow_mul]
        · exfalso; rw [hx] at hle; nlinarith
        · subst hj0; rw [hx]; simp [pow_succ]
      · rcases ih.2 with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hj0, hx⟩
        · rwa [hx, hpow_mul] at hle
        · exfalso; rw [hx] at hle; nlinarith
        · subst hj0; simpa [hx, pow_succ, sq] using hle

private lemma clampedPow_dvd_iff {m p c : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p)
    (hc1 : 1 ≤ c) (hcm : c ≤ m) (j : ℕ) :
    clampedPow m p j ∣ c ↔ p ^ (2 ^ j) ∣ c := by
  rcases (clampedPow_spec hm hp j).2 with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨hj0, heq⟩
  · rw [heq]
  · rw [heq]
    exact ⟨fun hd ↦ absurd (Nat.le_of_dvd hc1 hd) (by omega),
      fun hd ↦ absurd (Nat.le_of_dvd hc1 hd) (by omega)⟩
  · subst hj0; simp [heq]

private def stripPrimeStepSem (p : ℕ) (ca : ℕ × List ℕ) (mc : ℕ × ℕ) : ℕ × List ℕ :=
  if ca.1 % mc.2 = 0 then (ca.1 / mc.2, List.replicate mc.1 p ++ ca.2) else ca

private lemma stripPrimeFold_spec {m p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p) :
    ∀ (K : ℕ) {c : ℕ} {acc : List ℕ},
      1 ≤ c → c ≤ m → ¬ (p ^ (2 ^ K) ∣ c) →
      let out := (((List.range K).map fun j ↦ (2 ^ j, clampedPow m p j)).reverse).foldl
        (stripPrimeStepSem p) (c, acc)
      1 ≤ out.1 ∧ out.1 ≤ c ∧ ¬ (p ∣ out.1) ∧
        out.2.prod * out.1 = acc.prod * c ∧
        (∀ r ∈ out.2, r = p ∨ r ∈ acc) := by
  intro K
  induction K with
  | zero =>
    intro c acc hc1 _ hnd
    simp only [List.range_zero, List.map_nil, List.reverse_nil, List.foldl_nil]
    refine ⟨hc1, le_rfl, by simpa using hnd, trivial, fun r hr ↦ Or.inr hr⟩
  | succ K ih =>
    intro c acc hc1 hcm hnd
    rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.foldl_cons]
    dsimp only [stripPrimeStepSem]
    by_cases hmod : c % clampedPow m p K = 0
    · simp only [hmod, ↓reduceIte]
      have hdvd_cp : clampedPow m p K ∣ c := Nat.dvd_of_mod_eq_zero hmod
      have hdvd_pow : p ^ (2 ^ K) ∣ c := (clampedPow_dvd_iff hm hp hc1 hcm K).mp hdvd_cp
      have hcp_eq : clampedPow m p K = p ^ (2 ^ K) := by
        rcases (clampedPow_spec hm hp K).2 with ⟨heq, _⟩ | ⟨_, _⟩ | ⟨hj0, heq⟩
        · exact heq
        · exact absurd (Nat.le_of_dvd hc1 hdvd_pow) (by omega)
        · subst hj0; simp [heq]
      rw [hcp_eq]
      set c' := c / p ^ (2 ^ K)
      have hpow_pos : 0 < p ^ (2 ^ K) := pow_pos (by omega) _
      have hmul_c : p ^ (2 ^ K) * c' = c := Nat.mul_div_cancel' hdvd_pow
      have hc'1 : 1 ≤ c' := by
        rcases Nat.eq_zero_or_pos c' with h0 | hpos
        · rw [h0, mul_zero] at hmul_c; omega
        · exact hpos
      have hc'_le : c' ≤ c := Nat.div_le_self _ _
      have hnd' : ¬ (p ^ (2 ^ K) ∣ c') := fun hd2 ↦ hnd <| by
        obtain ⟨u, hu⟩ := hd2
        refine ⟨u, ?_⟩
        calc c = p ^ (2 ^ K) * (p ^ (2 ^ K) * u) := by rw [← hu, hmul_c]
          _ = p ^ (2 ^ (K + 1)) * u := by rw [← mul_assoc, ← pow_add, ← two_mul, pow_succ']
      obtain ⟨ho1, hoc', hnp, hprod, hmem⟩ := ih hc'1 (hc'_le.trans hcm) hnd'
      refine ⟨ho1, hoc'.trans hc'_le, hnp, ?_, fun r hr ↦ ?_⟩
      · rw [hprod, List.prod_append, List.prod_replicate]
        calc (p ^ 2 ^ K * acc.prod) * c' = acc.prod * (p ^ 2 ^ K * c') := by ring
          _ = acc.prod * c := by rw [hmul_c]
      · rcases hmem r hr with rfl | hr'
        · exact Or.inl rfl
        · rcases List.mem_append.mp hr' with hrep | hacc
          · exact Or.inl (List.eq_of_mem_replicate hrep)
          · exact Or.inr hacc
    · simp only [hmod, ↓reduceIte]
      have hnd_cp : ¬ (clampedPow m p K ∣ c) := fun hd ↦ hmod (Nat.mod_eq_zero_of_dvd hd)
      have hnd' : ¬ (p ^ (2 ^ K) ∣ c) := fun hd ↦
        hnd_cp ((clampedPow_dvd_iff hm hp hc1 hcm K).mpr hd)
      exact ih hc1 hcm hnd'

private def buildPowStepExpr {V : Computability.ValTy → Type u}
    (m m1 : V .nat) (_j : V .nat)
    (st : V (.prod (.prod .nat .nat) (.list (.prod .nat .nat)))) :
    Computability.AlgExpr V (.prod (.prod .nat .nat) (.list (.prod .nat .nat))) :=
  .letBind (.fst st) fun mc ↦
  .letBind (.snd st) fun ps ↦
  .letBind (.fst mc) fun mult ↦
  .letBind (.snd mc) fun cp ↦
  .letBind (.cons mc ps) fun ps' ↦
  .letBind (.natAdd mult mult) fun mult' ↦
  .letBind (.natMul cp cp) fun sq ↦
  .letBind (.natLt m sq) fun isGt ↦
  .letBind (.ite isGt (.var m1) (.var sq)) fun cp' ↦
  .letBind (.pair mult' cp') fun mc' ↦
  .pair mc' ps'

private def stripPrimeFoldStepExpr {V : Computability.ValTy → Type u}
    (p z : V .nat) (ca : V (.prod .nat (.list .nat)))
    (mc : V (.prod .nat .nat)) : Computability.AlgExpr V (.prod .nat (.list .nat)) :=
  .letBind (.fst ca) fun c ↦
  .letBind (.snd ca) fun acc ↦
  .letBind (.fst mc) fun mult ↦
  .letBind (.snd mc) fun cp ↦
  .letBind (.natMod c cp) fun rem ↦
  .letBind (.natEq rem z) fun isDiv ↦
  .ite isDiv
    (.letBind (.natDiv c cp) fun c' ↦
     .letBind (.natIter mult acc fun _ xs ↦ .cons p xs) fun acc' ↦
     .pair c' acc')
    (.var ca)

private def smoothOuterStepExpr {V : Computability.ValTy → Type u}
    (m m1 K z two : V .nat) (k : V .nat)
    (ca : V (.prod .nat (.list .nat))) : Computability.AlgExpr V (.prod .nat (.list .nat)) :=
  .letBind (.fst ca) fun cur ↦
  .letBind (.natAdd k two) fun p ↦
  .letBind (.natMod cur p) fun rem0 ↦
  .letBind (.natEq rem0 z) fun divides ↦
  .ite divides
    (.letBind (.natLit 1) fun one ↦
     .letBind (.pair one p) fun mc0 ↦
     .letBind .nil fun empPs ↦
     .letBind (.pair mc0 empPs) fun initTab ↦
     .letBind (.natIter K initTab (buildPowStepExpr m m1)) fun finTab ↦
     .letBind (.snd finTab) fun pows ↦
     .listFoldl pows ca (stripPrimeFoldStepExpr p z))
    (.var ca)

/-- Structured `AlgProg` extracting the list `R` of all prime factors `p ≤ d` (with multiplicity)
of `m` on input `(d, m)`. -/
def degreeSmoothPrimeFactorsProg :
    Computability.AlgProg.{u} (.prod .nat .nat) (.list .nat) where
  expr inp :=
    .letBind (.fst inp) fun d ↦
    .letBind (.snd inp) fun m ↦
    .letBind (.natLit 0) fun z ↦
    .letBind (.natEq m z) fun hm0 ↦
    .ite hm0 .nil
      (.letBind (.natLit 2) fun two ↦
       .letBind (.natLt d two) fun hdSmall ↦
       .ite hdSmall .nil
         (.letBind (.natLit 1) fun one ↦
          .letBind (.natAdd m one) fun m1 ↦
          .letBind (.natLog2 m) fun logm ↦
          .letBind (.natAdd logm one) fun bm ↦
          .letBind (.natLog2 bm) fun logbm ↦
          .letBind (.natAdd logbm one) fun K ↦
          .letBind (.natSub d one) fun numP ↦
          .letBind .nil fun empR ↦
          .letBind (.pair m empR) fun initCA ↦
          .letBind (.natIter numP initCA (smoothOuterStepExpr m m1 K z two)) fun finCA ↦
          .snd finCA))

private lemma iter_cons_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ) (mult p : ℕ)
    (acc : Computability.ValTy.Sem F (.list .nat)) :
    Computability.evalExpr F
        (.natIter (s := .list .nat) (ULift.up mult) acc
          fun _ xs ↦ .cons (a := .nat) (ULift.up p) xs) =
      (List.replicate mult p).map ULift.up ++ acc ∧
      Computability.bitCostExpr F mc
        (.natIter (s := .list .nat) (ULift.up mult) acc
          fun _ xs ↦ .cons (a := .nat) (ULift.up p) xs) ≤ 1 + 2 * mult := by
  refine ⟨?_, ?_⟩
  · rw [evalExpr_natIter]
    induction mult with
    | zero => rfl
    | succ n ih =>
      change ULift.up p :: Computability.natIterVal n acc _ = _
      rw [ih, List.replicate_succ, List.map_cons, List.cons_append]
  · rw [bitCostExpr_natIter]
    dsimp only
    induction mult with
    | zero => rw [natIterCost_zero]
    | succ n ih =>
      rw [natIterCost_succ, bitCostExpr_cons]
      omega

private lemma map_down_map_up (xs : List ℕ) :
    (xs.map (ULift.up.{u})).map ULift.down = xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih => exact congrArg (x :: ·) ih

private lemma two_pow_length_le_prod : ∀ {xs : List ℕ}, (∀ r ∈ xs, 2 ≤ r) → 2 ^ xs.length ≤ xs.prod
  | [], _ => by simp
  | x :: tl, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h x List.mem_cons_self)
      (two_pow_length_le_prod fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private lemma buildPowTab_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    {d m p : ℕ} (hm1 : 1 ≤ m) (hp2 : 2 ≤ p) (hpd : p ≤ d) :
    let B := Computability.bitLen (d + m + 4)
    let BB := Computability.bitLen B
    let K := Computability.bitLen (Computability.bitLen m)
    let tabE := Computability.AlgExpr.natIter (ULift.up K)
      ((ULift.up 1, ULift.up p), ([] : List (ULift.{u} ℕ × ULift.{u} ℕ)))
      (buildPowStepExpr (ULift.up m) (ULift.up (m + 1)))
    Computability.evalExpr F tabE =
      ((ULift.up (2 ^ K), ULift.up (clampedPow m p K)),
        (((List.range K).map fun j ↦ (2 ^ j, clampedPow m p j)).reverse).map
          fun x ↦ (ULift.up x.1, ULift.up x.2)) ∧
      Computability.bitCostExpr F mc tabE ≤ 1 + 14 * K * B * BB ^ 2 := by
  set M0 := d + m + 4
  set B := Computability.bitLen M0
  set BB := Computability.bitLen B
  set bm := Computability.bitLen m
  set K := Computability.bitLen bm
  have hB3 : 3 ≤ B :=
    (by decide : Computability.bitLen 4 = 3) ▸ Computability.bitLen_mono (by omega : 4 ≤ M0)
  have hBB2 : 2 ≤ BB :=
    (by decide : Computability.bitLen 3 = 2) ▸ Computability.bitLen_mono hB3
  have hBB2_sq : 4 ≤ BB ^ 2 := Nat.pow_le_pow_left hBB2 2
  have hBB_le_B : BB ≤ B := bitLen_le_self (by omega : 1 ≤ B)
  have hbm_le_B : bm ≤ B := Computability.bitLen_mono (by omega)
  have hK_le_BB : K ≤ BB := Computability.bitLen_mono hbm_le_B
  have hit := Computability.natIter_invariant_and_bitCost_le F mc K (13 * B * BB ^ 2)
    ((ULift.up 1, ULift.up p), ([] : List (ULift.{u} ℕ × ULift.{u} ℕ)))
    (buildPowStepExpr (ULift.up m) (ULift.up (m + 1)))
    (fun j st ↦ st = ((ULift.up (2 ^ j), ULift.up (clampedPow m p j)),
      (((List.range j).map fun i ↦ (2 ^ i, clampedPow m p i)).reverse).map
        fun x ↦ (ULift.up x.1, ULift.up x.2)))
    (by simp [clampedPow])
    (fun j hj st hst ↦ by
      subst hst
      have hcp_le : clampedPow m p j ≤ M0 :=
        ((clampedPow_spec hm1 hp2 j).1).trans (max_le (by omega) (by omega))
      refine ⟨?_, ?_⟩
      · dsimp only [buildPowStepExpr]
        simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_cons,
          evalExpr_natAdd, evalExpr_natMul, evalExpr_natLt, evalExpr_ite, evalExpr_var,
          evalExpr_pair, decide_eq_true_eq]
        refine Prod.ext ?_ ?_
        · dsimp only [clampedPow]
          split_ifs <;> simp [pow_succ, mul_two]
        · rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
            List.reverse_singleton, List.singleton_append, List.map_cons]
      · dsimp only [buildPowStepExpr]
        simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_cons,
          bitCostExpr_natAdd, bitCostExpr_natMul, bitCostExpr_natLt, bitCostExpr_ite,
          bitCostExpr_var, bitCostExpr_pair, evalExpr_fst, evalExpr_snd, evalExpr_cons,
          evalExpr_natAdd, evalExpr_natMul, evalExpr_natLt]
        have hbl_mult : max (Computability.bitLen (2 ^ j)) (Computability.bitLen (2 ^ j)) ≤
            2 * B := by
          rw [max_self, bitLen_two_pow]
          omega
        have hfi_cp : Computability.fastIntOpCost (clampedPow m p j) (clampedPow m p j) ≤
            B * BB ^ 2 := by
          have := fastIntOpCost_le_of_le hcp_le hcp_le
          simpa [Computability.fastIntOpCost_def, B, BB] using this
        have hsq_bl : Computability.bitLen (clampedPow m p j * clampedPow m p j) ≤ 2 * B :=
          (bitLen_mul_le _ _).trans (by have := Computability.bitLen_mono hcp_le; omega)
        have hm_bl : max (Computability.bitLen m)
            (Computability.bitLen (clampedPow m p j * clampedPow m p j)) ≤ 2 * B :=
          max_le (hbm_le_B.trans (by omega)) hsq_bl
        simp only [ite_self]
        nlinarith)
  refine ⟨hit.1, hit.2.trans ?_⟩
  have : 1 + 13 * B * BB ^ 2 ≤ 14 * B * BB ^ 2 := by nlinarith
  calc 1 + K * (1 + 13 * B * BB ^ 2) ≤ 1 + K * (14 * B * BB ^ 2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left K this) 1
    _ = 1 + 14 * K * B * BB ^ 2 := by ring

private lemma stripPrimeFoldExpr_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    {d m p cur : ℕ} (acc : List ℕ) (hm1 : 1 ≤ m) (hp2 : 2 ≤ p) (hpd : p ≤ d)
    (hcur1 : 1 ≤ cur) (hcur_m : cur ≤ m) :
    let B := Computability.bitLen (d + m + 4)
    let BB := Computability.bitLen B
    let K := Computability.bitLen (Computability.bitLen m)
    let powsL := ((List.range K).map fun j ↦ (2 ^ j, clampedPow m p j)).reverse
    let powsU : Computability.ValTy.Sem F (.list (.prod .nat .nat)) :=
      powsL.map fun x ↦ (ULift.up x.1, ULift.up x.2)
    let outSem := powsL.foldl (stripPrimeStepSem p) (cur, acc)
    Computability.evalExpr F
      (.listFoldl (a := .prod .nat .nat) (s := .prod .nat (.list .nat)) powsU
        (ULift.up cur, acc.map ULift.up)
        (stripPrimeFoldStepExpr (ULift.up p) (ULift.up 0))) =
      (ULift.up outSem.1, outSem.2.map ULift.up) ∧
    Computability.bitCostExpr F mc
      (.listFoldl (a := .prod .nat .nat) (s := .prod .nat (.list .nat)) powsU
        (ULift.up cur, acc.map ULift.up)
        (stripPrimeFoldStepExpr (ULift.up p) (ULift.up 0))) ≤
      1 + 10 * K * B * BB ^ 2 := by
  intro B BB K powsL powsU outSem
  set M0 := d + m + 4
  set bm := Computability.bitLen m
  have hB3 : 3 ≤ B :=
    (by decide : Computability.bitLen 4 = 3) ▸ Computability.bitLen_mono (by omega : 4 ≤ M0)
  have hBB2 : 2 ≤ BB :=
    (by decide : Computability.bitLen 3 = 2) ▸ Computability.bitLen_mono hB3
  have hBB2_sq : 4 ≤ BB ^ 2 := Nat.pow_le_pow_left hBB2 2
  have hbm_le_B : bm ≤ B := Computability.bitLen_mono (by omega)
  have hm_in : ∀ x ∈ powsU, ∃ j < K, x = (ULift.up (2 ^ j), ULift.up (clampedPow m p j)) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp (List.mem_reverse.mp hy) with ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.mp hj, rfl⟩
  let stepCostFn : Computability.ValTy.Sem F (.prod .nat .nat) → ℕ := fun _ ↦ 9 * B * BB ^ 2
  have hfold := listFoldl_invariant_sum_cost (R := F) (a := .prod .nat .nat)
    (s := .prod .nat (.list .nat)) mc powsU stepCostFn
    (ULift.up cur, acc.map ULift.up)
    (stripPrimeFoldStepExpr (ULift.up p) (ULift.up 0))
    (fun ca ↦ 1 ≤ ca.1.down ∧ ca.1.down ≤ m)
    ⟨hcur1, hcur_m⟩
    (fun x hx ca ⟨hc1, hcm⟩ ↦ by
      obtain ⟨j, _, rfl⟩ := hm_in x hx
      rcases ca with ⟨⟨c⟩, accU⟩
      dsimp only at hc1 hcm
      set cp := clampedPow m p j
      have hcp_le : cp ≤ M0 :=
        ((clampedPow_spec hm1 hp2 j).1).trans (max_le (by omega) (by omega))
      have hfi_c : Computability.fastIntOpCost c cp ≤ B * BB ^ 2 := by
        have := fastIntOpCost_le_of_le (by omega : c ≤ M0) hcp_le
        simpa [Computability.fastIntOpCost_def, B, BB] using this
      dsimp only [stripPrimeFoldStepExpr, stepCostFn]
      by_cases hdiv : c % cp = 0
      · have hdvd_cp : cp ∣ c := Nat.dvd_of_mod_eq_zero hdiv
        have hdvd_pow : p ^ (2 ^ j) ∣ c := (clampedPow_dvd_iff hm1 hp2 hc1 hcm j).mp hdvd_cp
        have h2j_lt : 2 ^ j < bm := by
          have hle1 : 2 ^ (2 ^ j) ≤ p ^ (2 ^ j) := Nat.pow_le_pow_left hp2 _
          have hle2 : p ^ (2 ^ j) ≤ m := (Nat.le_of_dvd hc1 hdvd_pow).trans hcm
          have hlt3 : m < 2 ^ bm := bitLen_lt_two_pow m
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
            (lt_of_le_of_lt (hle1.trans hle2) hlt3)
        have h2j_B : 2 ^ j ≤ B := h2j_lt.le.trans hbm_le_B
        have hc'_pos : 1 ≤ c / cp := by
          have hcp_pos : 0 < cp := by
            by_contra h0; simp only [not_lt, Nat.le_zero] at h0
            rw [h0, zero_dvd_iff] at hdvd_cp; omega
          exact Nat.div_pos (Nat.le_of_dvd hc1 hdvd_cp) hcp_pos
        refine ⟨?_, ?_⟩
        · rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
            evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
            evalExpr_letBind, evalExpr_natMod, evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
          dsimp -zeta only
          simp only [hdiv, decide_true, ↓reduceIte, evalExpr_letBind, evalExpr_natDiv,
            evalExpr_pair]
          exact ⟨hc'_pos, (Nat.div_le_self _ _).trans hcm⟩
        · rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
            bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
            bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
            bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
            bitCostExpr_letBind, bitCostExpr_natMod, evalExpr_natMod,
            bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq, bitCostExpr_ite]
          dsimp -zeta only
          simp only [hdiv, decide_true, ↓reduceIte, bitCostExpr_letBind, bitCostExpr_natDiv,
            evalExpr_natDiv, bitCostExpr_pair, Computability.bitLen_zero, max_self]
          have hcons_c := (iter_cons_spec (F := F) mc (2 ^ j) p accU).2
          nlinarith
      · refine ⟨?_, ?_⟩
        · rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
            evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
            evalExpr_letBind, evalExpr_natMod, evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
          dsimp -zeta only
          simp only [show decide (c % cp = 0) = false by simp [hdiv], Bool.false_eq_true,
            ↓reduceIte, evalExpr_var]
          exact ⟨hc1, hcm⟩
        · rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
            bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
            bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
            bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
            bitCostExpr_letBind, bitCostExpr_natMod, evalExpr_natMod,
            bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq, bitCostExpr_ite]
          dsimp -zeta only
          simp only [show decide (c % cp = 0) = false by simp [hdiv],
            Bool.false_eq_true, ↓reduceIte, bitCostExpr_var, Computability.bitLen_zero]
          have hbl_rem : max (Computability.bitLen (c % cp)) 1 ≤ B :=
            max_le (Computability.bitLen_mono ((Nat.mod_le c cp).trans (by omega : c ≤ M0)))
              (by omega)
          nlinarith)
  refine ⟨?_, ?_⟩
  · clear hfold
    suffices haux : ∀ (xs : List (ℕ × ℕ)) (c0 : ℕ) (a0 : List ℕ),
        Computability.evalExpr F
          (.listFoldl (a := .prod .nat .nat) (s := .prod .nat (.list .nat))
            (xs.map fun x ↦ (ULift.up x.1, ULift.up x.2))
            (ULift.up c0, a0.map ULift.up)
            (stripPrimeFoldStepExpr (ULift.up p) (ULift.up 0))) =
          let r := xs.foldl (stripPrimeStepSem p) (c0, a0)
          (ULift.up r.1, r.2.map ULift.up) from haux powsL cur acc
    intro xs; induction xs with
    | nil => intro c0 a0; rfl
    | cons mc_x tl ih =>
      intro c0 a0
      dsimp only
      rw [List.map_cons, evalExpr_listFoldl, List.foldl_cons, List.foldl_cons,
        ← evalExpr_listFoldl]
      dsimp only [stripPrimeFoldStepExpr, stripPrimeStepSem]
      by_cases h0 : c0 % mc_x.2 = 0
      · rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
          evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
          evalExpr_letBind, evalExpr_natMod, evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
        dsimp -zeta only
        simp only [h0, decide_true, ↓reduceIte, evalExpr_letBind, evalExpr_natDiv, evalExpr_pair]
        rw [(iter_cons_spec (F := F) mc mc_x.1 p (a0.map ULift.up)).1,
          ← List.map_append]
        exact ih _ _
      · rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
          evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
          evalExpr_letBind, evalExpr_natMod, evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
        dsimp -zeta only
        simp only [show decide (c0 % mc_x.2 = 0) = false by simp [h0],
          Bool.false_eq_true, ↓reduceIte, evalExpr_var]
        simp only [h0, ↓reduceIte]
        exact ih _ _
  · have hlen_U : powsU.length = K := by simp [powsU, powsL]
    have hmap_sum : (powsU.map fun x ↦ 1 + stepCostFn x).sum = K * (1 + 9 * B * BB ^ 2) := by
      dsimp only [stepCostFn]
      rw [List.map_const', List.sum_replicate, hlen_U, smul_eq_mul]
    refine hfold.2.trans ?_
    rw [hmap_sum]
    have : 1 + 9 * B * BB ^ 2 ≤ 10 * B * BB ^ 2 := by nlinarith
    calc 1 + K * (1 + 9 * B * BB ^ 2) ≤ 1 + K * (10 * B * BB ^ 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left K this) 1
      _ = 1 + 10 * K * B * BB ^ 2 := by ring

private lemma smoothOuterIter_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    {d m : ℕ} (hm1 : 1 ≤ m) :
    let B := Computability.bitLen (d + m + 4)
    let BB := Computability.bitLen B
    let K := Computability.bitLen (Computability.bitLen m)
    let finCA := Computability.evalExpr F
      (.natIter (ULift.up (d - 1)) (ULift.up m, ([] : List (ULift.{u} ℕ)))
        (smoothOuterStepExpr (ULift.up m) (ULift.up (m + 1)) (ULift.up K) (ULift.up 0)
          (ULift.up 2)))
    (1 ≤ finCA.1.down ∧ finCA.1.down ≤ m ∧
      (finCA.2.map ULift.down).prod * finCA.1.down = m ∧
      (∀ r ∈ finCA.2.map ULift.down, r.Prime ∧ r ≤ (d - 1) + 1) ∧
      (∀ q : ℕ, 2 ≤ q → q < (d - 1) + 2 → ¬ (q ∣ finCA.1.down))) ∧
    Computability.bitCostExpr F mc
      (.natIter (ULift.up (d - 1)) (ULift.up m, ([] : List (ULift.{u} ℕ)))
        (smoothOuterStepExpr (ULift.up m) (ULift.up (m + 1)) (ULift.up K) (ULift.up 0)
          (ULift.up 2))) ≤
      1 + (d - 1) * (1 + 32 * B * BB ^ 3) := by
  set M0 := d + m + 4
  set B := Computability.bitLen M0
  set BB := Computability.bitLen B
  set bm := Computability.bitLen m
  set K := Computability.bitLen bm
  have hB3 : 3 ≤ B :=
    (by decide : Computability.bitLen 4 = 3) ▸ Computability.bitLen_mono (by omega : 4 ≤ M0)
  have hBB2 : 2 ≤ BB :=
    (by decide : Computability.bitLen 3 = 2) ▸ Computability.bitLen_mono hB3
  have hBB3_ge : 8 ≤ BB ^ 3 := Nat.pow_le_pow_left hBB2 3
  have hbm_le_B : bm ≤ B := Computability.bitLen_mono (by omega)
  have hK_le_BB : K ≤ BB := Computability.bitLen_mono hbm_le_B
  let OuterInv : ℕ → ULift.{u} ℕ × List (ULift.{u} ℕ) → Prop := fun k ca ↦
    let cur := ca.1.down
    let R := ca.2.map ULift.down
    1 ≤ cur ∧ cur ≤ m ∧ R.prod * cur = m ∧
      (∀ r ∈ R, r.Prime ∧ r ≤ k + 1) ∧
      (∀ q : ℕ, 2 ≤ q → q < k + 2 → ¬ (q ∣ cur))
  have hinit_inv : OuterInv 0 (ULift.up m, []) :=
    ⟨hm1, le_rfl, by simp, fun _ h ↦ by simp at h, fun _ h1 h2 ↦ by omega⟩
  exact Computability.natIter_invariant_and_bitCost_le F mc (d - 1)
    (32 * B * BB ^ 3) (ULift.up m, ([] : List (ULift.{u} ℕ)))
    (smoothOuterStepExpr (ULift.up m) (ULift.up (m + 1)) (ULift.up K) (ULift.up 0) (ULift.up 2))
    OuterInv hinit_inv
    (fun k hk ca ⟨hcur1, hcur_m, hprod_eq, hR_pr, hno_div⟩ ↦ by
      set cur := ca.1.down
      set R_cur := ca.2.map ULift.down
      have hca_eq : ca = (ULift.up cur, R_cur.map ULift.up) := by
        rcases ca with ⟨c, l⟩; simp [cur, R_cur, Function.comp_def]
      set p := k + 2
      have hp2 : 2 ≤ p := by omega
      have hpd : p ≤ d := by omega
      have hbl_k2 : max (Computability.bitLen k) (Computability.bitLen 2) ≤ B :=
        max_le (Computability.bitLen_mono (by omega : k ≤ M0))
          (by rw [show Computability.bitLen 2 = 2 by decide]; omega)
      have hfi_cp : Computability.fastIntOpCost cur p ≤ B * BB ^ 2 := by
        have := fastIntOpCost_le_of_le (by omega : cur ≤ M0) (by omega : p ≤ M0)
        simpa [Computability.fastIntOpCost_def, B, BB] using this
      by_cases hrem : cur % p = 0
      · have hp_dvd : p ∣ cur := Nat.dvd_of_mod_eq_zero hrem
        have hp_prime : p.Prime := by
          refine Nat.prime_def_lt'.mpr ⟨hp2, fun q hq2 hq_lt hdq ↦ ?_⟩
          exact hno_div q hq2 hq_lt (hdq.trans hp_dvd)
        have hnot_powK : ¬ (p ^ (2 ^ K) ∣ cur) := by
          intro hpow
          have hle1 : 2 ^ (2 ^ K) ≤ p ^ (2 ^ K) := Nat.pow_le_pow_left hp2 _
          have hle2 : p ^ (2 ^ K) ≤ m := (Nat.le_of_dvd hcur1 hpow).trans hcur_m
          have hlt3 : m < 2 ^ bm := bitLen_lt_two_pow m
          have hlt4 : bm < 2 ^ K := bitLen_lt_two_pow bm
          have hlt5 : 2 ^ bm < 2 ^ (2 ^ K) := Nat.pow_lt_pow_right (by decide) hlt4
          omega
        obtain ⟨ho1, hoc_le, hnp_out, hprod_out, hmem_out⟩ :=
          stripPrimeFold_spec hm1 hp2 K hcur1 hcur_m hnot_powK
        obtain ⟨htab_ev, htab_c⟩ := buildPowTab_spec (F := F) mc hm1 hp2 hpd
        obtain ⟨hstr_ev, hstr_c⟩ := stripPrimeFoldExpr_spec (F :=
          F) mc R_cur hm1 hp2 hpd hcur1 hcur_m
        refine ⟨?_, ?_⟩
        · rw [hca_eq]; dsimp only [smoothOuterStepExpr]
          rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_natAdd,
            evalExpr_letBind, evalExpr_natMod, evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
          dsimp -zeta only
          simp only [show k + 2 = p from rfl, hrem, decide_true, ↓reduceIte,
            evalExpr_letBind, evalExpr_natLit, evalExpr_pair, evalExpr_nil]
          rw [htab_ev]
          simp only [evalExpr_snd]
          rw [hstr_ev]
          dsimp only [OuterInv]
          rw [map_down_map_up]
          refine ⟨ho1, hoc_le.trans hcur_m, hprod_out.trans hprod_eq, fun r hr ↦ ?_,
            fun q hq2 hq_lt hq_out ↦ ?_⟩
          · rcases hmem_out r hr with rfl | hprev
            · exact ⟨hp_prime, by omega⟩
            · obtain ⟨hrp, hrk⟩ := hR_pr r hprev
              exact ⟨hrp, by omega⟩
          · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq_lt) with hlt | rfl
            · have hd_c : q ∣ cur := by
                clear * - hq_out
                suffices hdvd_step : ∀ (xs : List (ℕ × ℕ)) (ca : ℕ × List ℕ),
                    (xs.foldl (stripPrimeStepSem p) ca).1 ∣ ca.1 from
                  hq_out.trans (hdvd_step _ (cur, R_cur))
                intro xs; induction xs with
                | nil => intro _; exact dvd_rfl
                | cons x tl ih =>
                  intro ca; rw [List.foldl_cons]
                  refine (ih (stripPrimeStepSem p ca x)).trans ?_
                  dsimp only [stripPrimeStepSem]
                  split_ifs with h0
                  · exact ⟨x.2, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)).symm⟩
                  · exact dvd_rfl
              exact hno_div q hq2 hlt hd_c
            · exact hnp_out hq_out
        · rw [hca_eq]; dsimp only [smoothOuterStepExpr]
          rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
            bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
            bitCostExpr_letBind, bitCostExpr_natMod, evalExpr_natMod,
            bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq, bitCostExpr_ite]
          dsimp -zeta only
          simp only [show k + 2 = p from rfl, hrem, decide_true, ↓reduceIte,
            bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
            bitCostExpr_pair, evalExpr_pair, bitCostExpr_nil, evalExpr_nil,
            Computability.bitLen_zero, Computability.bitLen_one, max_self]
          rw [htab_ev]
          simp only [bitCostExpr_snd, evalExpr_snd]
          have htc : Computability.bitCostExpr F mc
              (.natIter (ULift.up K)
                ((ULift.up 1, ULift.up p), ([] : List (ULift.{u} ℕ × ULift.{u} ℕ)))
                (buildPowStepExpr (ULift.up m) (ULift.up (m + 1)))) ≤
              1 + 14 * K * B * BB ^ 2 := htab_c
          have hsc : Computability.bitCostExpr F mc
              (.listFoldl (a := .prod .nat .nat) (s := .prod .nat (.list .nat))
                ((((List.range K).map fun j ↦ (2 ^ j, clampedPow m p j)).reverse).map
                  fun x ↦ (ULift.up x.1, ULift.up x.2))
                (ULift.up cur, R_cur.map ULift.up)
                (stripPrimeFoldStepExpr (ULift.up p) (ULift.up 0))) ≤
              1 + 10 * K * B * BB ^ 2 := hstr_c
          have hK14 : 14 * K * B * BB ^ 2 ≤ 14 * B * BB ^ 3 := by
            calc 14 * K * B * BB ^ 2 ≤ 14 * BB * B * BB ^ 2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 14 hK_le_BB))
              _ = 14 * B * BB ^ 3 := by ring
          have hK10 : 10 * K * B * BB ^ 2 ≤ 10 * B * BB ^ 3 := by
            calc 10 * K * B * BB ^ 2 ≤ 10 * BB * B * BB ^ 2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 10 hK_le_BB))
              _ = 10 * B * BB ^ 3 := by ring
          have hB_BB : B * BB ^ 2 ≤ B * BB ^ 3 :=
            Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
          nlinarith
      · have hnp : ¬ (p ∣ cur) := fun hd ↦ hrem (Nat.mod_eq_zero_of_dvd hd)
        refine ⟨?_, ?_⟩
        · rw [hca_eq]; dsimp only [smoothOuterStepExpr]
          rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_natAdd,
            evalExpr_letBind, evalExpr_natMod, evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
          dsimp -zeta only
          simp only [show k + 2 = p from rfl,
            show decide (cur % p = 0) = false by simp [hrem], Bool.false_eq_true,
            ↓reduceIte, evalExpr_var]
          dsimp only [OuterInv]
          rw [map_down_map_up]
          refine ⟨hcur1, hcur_m, hprod_eq,
            fun r hr ↦ ⟨(hR_pr r hr).1, (hR_pr r hr).2.trans (by omega)⟩,
            fun q hq2 hq_lt ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq_lt) with hlt | rfl
          · exact hno_div q hq2 hlt
          · exact hnp
        · rw [hca_eq]; dsimp only [smoothOuterStepExpr]
          rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
            bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
            bitCostExpr_letBind, bitCostExpr_natMod, evalExpr_natMod,
            bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq, bitCostExpr_ite]
          dsimp -zeta only
          simp only [show k + 2 = p from rfl,
            show decide (cur % p = 0) = false by simp [hrem], Bool.false_eq_true, ↓reduceIte,
            bitCostExpr_var, Computability.bitLen_zero]
          have hbl_rem : max (Computability.bitLen (cur % p)) 1 ≤ B :=
            max_le (Computability.bitLen_mono ((Nat.mod_le cur p).trans (by omega : cur ≤ M0)))
              (by omega)
          have hB_BB : B * BB ^ 2 ≤ B * BB ^ 3 :=
            Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
          nlinarith)

/-- Correctness and `Õ(d * bitLen (d + m))` bit-cost specification for
`degreeSmoothPrimeFactorsProg`. -/
theorem degreeSmoothPrimeFactorsProg_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ) (d m : ℕ) :
    let R := degreeSmoothPrimeFactorsProg.eval F (d, m)
    (1 ≤ m →
      (∀ r ∈ R, r.Prime ∧ r ≤ d) ∧
      R.prod ∣ m ∧
      R.length ≤ Computability.bitLen m ∧
      (∀ u : ℕ, 1 ≤ u → u ∣ m → (∀ q : ℕ, q.Prime → q ∣ u → q ≤ d) → u ∣ R.prod)) ∧
    degreeSmoothPrimeFactorsProg.bitCost F mc (d, m) ≤
      512 * (d + 1) * Computability.bitLen (d + m + 4) *
        (Computability.bitLen (Computability.bitLen (d + m + 4))) ^ 4 := by
  set M0 := d + m + 4
  set B := Computability.bitLen M0
  set BB := Computability.bitLen B
  have hB3 : 3 ≤ B :=
    (by decide : Computability.bitLen 4 = 3) ▸ Computability.bitLen_mono (by omega : 4 ≤ M0)
  have hBB2 : 2 ≤ BB :=
    (by decide : Computability.bitLen 3 = 2) ▸ Computability.bitLen_mono hB3
  have hBB3_ge : 8 ≤ BB ^ 3 := Nat.pow_le_pow_left hBB2 3
  have hBB4 : 16 ≤ BB ^ 4 := Nat.pow_le_pow_left hBB2 4
  have hB_d4 : B ≤ (d + 1) * B * BB ^ 4 := by
    calc B = 1 * B * 1 := by ring
      _ ≤ (d + 1) * B * BB ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
  have h1_d4 : 1 ≤ (d + 1) * B * BB ^ 4 := (by omega : 1 ≤ B).trans hB_d4
  have hto : Computability.AlgType.toSem (R := F) (t := .prod .nat .nat) (d, m) =
      (ULift.up d, ULift.up m) := rfl
  have hsymm : ∀ xs : List ℕ,
      (Computability.AlgType.toSem (R := F) (t := .list .nat)).symm (xs.map ULift.up) = xs := by
    intro xs; rw [Computability.AlgType.toSem_list, Computability.listMapEquiv_symm_apply]
    simp [Function.comp_def]
  by_cases hm0 : m = 0
  · subst hm0
    dsimp only
    refine ⟨fun hm ↦ absurd hm (by decide), ?_⟩
    rw [algProg_bitCost_eq, hto]; dsimp only [degreeSmoothPrimeFactorsProg]
    simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_natLit,
      bitCostExpr_natEq, bitCostExpr_ite, evalExpr_fst, evalExpr_snd, evalExpr_natLit,
      evalExpr_natEq, decide_true, ↓reduceIte, bitCostExpr_nil, Computability.bitLen_zero,
      max_self]
    linarith [h1_d4]
  have hm1 : 1 ≤ m := by omega
  by_cases hd2 : d < 2
  · have hnil : degreeSmoothPrimeFactorsProg.eval F (d, m) = [] := by
      rw [algProg_eval_eq, hto]; dsimp only [degreeSmoothPrimeFactorsProg]
      simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_natLit, evalExpr_natEq,
        evalExpr_ite, show decide (m = 0) = false by simp [hm0], Bool.false_eq_true, ↓reduceIte,
        evalExpr_natLt, show decide (d < 2) = true by simp [hd2], evalExpr_nil]
      exact hsymm []
    dsimp only
    refine ⟨fun _ ↦ ?_, ?_⟩
    · rw [hnil]
      refine ⟨(fun _ h ↦ nomatch h), one_dvd m, Nat.zero_le _, fun u _ _ hsm ↦ ?_⟩
      by_cases hu_eq1 : u = 1
      · simp [hu_eq1]
      · obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hu_eq1
        have := hqp.two_le; have := hsm q hqp hqd; omega
    · rw [algProg_bitCost_eq, hto]; dsimp only [degreeSmoothPrimeFactorsProg]
      simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_natLit,
        bitCostExpr_natEq, bitCostExpr_ite, evalExpr_fst, evalExpr_snd, evalExpr_natLit,
        evalExpr_natEq, show decide (m = 0) = false by simp [hm0], Bool.false_eq_true, ↓reduceIte,
        bitCostExpr_natLt, evalExpr_natLt, show decide (d < 2) = true by simp [hd2],
        bitCostExpr_nil, Computability.bitLen_zero]
      have hbm : max (Computability.bitLen m) 1 ≤ B :=
        max_le (Computability.bitLen_mono (by omega)) (by omega)
      have hbl2 : Computability.bitLen 2 = 2 := by decide
      have hbd2 : max (Computability.bitLen d) 2 ≤ B :=
        max_le (Computability.bitLen_mono (by omega)) (by omega)
      rw [hbl2]
      linarith [hB_d4, h1_d4]
  have hd_ge2 : 2 ≤ d := by omega
  set bm := Computability.bitLen m
  set K := Computability.bitLen bm
  have hbm_le_B : bm ≤ B := Computability.bitLen_mono (by omega)
  obtain ⟨hfin_inv, hfin_c⟩ := smoothOuterIter_spec (F := F) (d := d) mc hm1
  set finCA := Computability.evalExpr F
    (.natIter (ULift.up (d - 1)) (ULift.up m, ([] : List (ULift.{u} ℕ)))
      (smoothOuterStepExpr (ULift.up m) (ULift.up (m + 1)) (ULift.up K) (ULift.up 0)
        (ULift.up 2)))
  obtain ⟨_, _, hfin_prod, hfin_pr, hfin_nodiv⟩ := hfin_inv
  have hev_R : degreeSmoothPrimeFactorsProg.eval F (d, m) = finCA.2.map ULift.down := by
    rw [algProg_eval_eq, hto]; dsimp only [degreeSmoothPrimeFactorsProg]
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_natLit, evalExpr_natEq,
      evalExpr_ite, show decide (m = 0) = false by simp [hm0], Bool.false_eq_true, ↓reduceIte,
      evalExpr_natLt, show decide (d < 2) = false by simp [hd2], evalExpr_natAdd,
      evalExpr_natLog2, evalExpr_natSub, evalExpr_nil, evalExpr_pair, evalExpr_snd,
      ← Computability.bitLen_def]
    change (Computability.AlgType.toSem (R := F) (t := .list .nat)).symm finCA.2 = _
    have hmap : finCA.2 = (finCA.2.map ULift.down).map ULift.up := by
      simp [Function.comp_def]
    conv_lhs => rw [hmap]
    exact hsymm _
  dsimp only
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [hev_R]
    set R := finCA.2.map ULift.down
    have hR_pr' : ∀ r ∈ R, r.Prime ∧ r ≤ d := fun r hr ↦ by
      obtain ⟨hp, hle⟩ := hfin_pr r hr
      exact ⟨hp, by omega⟩
    have hR_dvd : R.prod ∣ m := ⟨finCA.1.down, hfin_prod.symm⟩
    have hR_len : R.length ≤ Computability.bitLen m := by
      have h2pow : 2 ^ R.length ≤ R.prod :=
        two_pow_length_le_prod fun r hr ↦ (hR_pr' r hr).1.two_le
      have hlt : 2 ^ R.length < 2 ^ Computability.bitLen m :=
        lt_of_le_of_lt (h2pow.trans (Nat.le_of_dvd hm1 hR_dvd)) (bitLen_lt_two_pow m)
      exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt).le
    refine ⟨hR_pr', hR_dvd, hR_len, fun u _ hu_dvd hu_sm ↦ ?_⟩
    have hcop : Nat.Coprime u finCA.1.down := by
      refine Nat.coprime_of_dvd fun q hqp hqu hqc ↦ ?_
      have hqd := hu_sm q hqp hqu
      exact hfin_nodiv q hqp.two_le (by omega) hqc
    exact hcop.dvd_of_dvd_mul_right (hfin_prod.symm ▸ hu_dvd)
  · rw [algProg_bitCost_eq, hto]; dsimp only [degreeSmoothPrimeFactorsProg]
    rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq, bitCostExpr_ite]
    dsimp -zeta only
    simp only [show decide (m = 0) = false by simp [hm0], Bool.false_eq_true, ↓reduceIte]
    rw [bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natLt, evalExpr_natLt, bitCostExpr_ite]
    dsimp -zeta only
    simp only [show decide (d < 2) = false by simp [hd2], Bool.false_eq_true, ↓reduceIte]
    rw [bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
      bitCostExpr_letBind, bitCostExpr_natLog2, evalExpr_natLog2,
      bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
      bitCostExpr_letBind, bitCostExpr_natLog2, evalExpr_natLog2,
      bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
      bitCostExpr_letBind, bitCostExpr_natSub, evalExpr_natSub,
      bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
      bitCostExpr_letBind, bitCostExpr_snd]
    dsimp -zeta only
    simp only [Computability.bitLen_zero, Computability.bitLen_one, ← Computability.bitLen_def]
    have h1 : Computability.bitLen 2 = 2 := by decide
    have hbd2 : max (Computability.bitLen d) 2 ≤ B :=
      max_le (Computability.bitLen_mono (by omega : d ≤ M0)) (by omega)
    have hbm1 : max (Computability.bitLen m) 1 ≤ B := max_le hbm_le_B (by omega)
    have hbm_M0 : Computability.bitLen m ≤ M0 :=
      (bitLen_le_self hm1).trans (by omega)
    have hfi_m : Computability.fastIntOpCost m m ≤ B * BB ^ 2 := by
      have := fastIntOpCost_le_of_le (by omega : m ≤ M0) (by omega : m ≤ M0)
      simpa [Computability.fastIntOpCost_def, B, BB] using this
    have hfi_bm : Computability.fastIntOpCost (Computability.bitLen m)
        (Computability.bitLen m) ≤ B * BB ^ 2 := by
      have := fastIntOpCost_le_of_le hbm_M0 hbm_M0
      simpa [Computability.fastIntOpCost_def, B, BB] using this
    have hbl_logm : max (Computability.bitLen (Nat.log 2 m)) 1 ≤ B :=
      max_le (Computability.bitLen_mono ((Nat.log_le_self 2 m).trans (by omega))) (by omega)
    have hbl_logbm : max (Computability.bitLen (Nat.log 2 (Computability.bitLen m))) 1 ≤ B :=
      max_le (Computability.bitLen_mono ((Nat.log_le_self 2 _).trans hbm_M0)) (by omega)
    have hbd1 : max (Computability.bitLen d) 1 ≤ B :=
      max_le (Computability.bitLen_mono (by omega : d ≤ M0)) (by omega)
    have hfc : Computability.bitCostExpr F mc
        (.natIter (ULift.up (d - 1)) (ULift.up m, ([] : List (ULift.{u} ℕ)))
          (smoothOuterStepExpr (ULift.up m) (ULift.up (m + 1))
            (ULift.up (Computability.bitLen (Computability.bitLen m)))
            (ULift.up 0) (ULift.up 2))) ≤
        1 + (d - 1) * (1 + 32 * B * BB ^ 3) := hfin_c
    have hloop_le : 1 + (d - 1) * (1 + 32 * B * BB ^ 3) ≤ 34 * (d + 1) * B * BB ^ 3 := by
      have : 1 + 32 * B * BB ^ 3 ≤ 33 * B * BB ^ 3 := by nlinarith
      calc 1 + (d - 1) * (1 + 32 * B * BB ^ 3)
          ≤ 1 + d * (33 * B * BB ^ 3) :=
            Nat.add_le_add_left (Nat.mul_le_mul (by omega) this) 1
        _ ≤ 34 * (d + 1) * B * BB ^ 3 := by nlinarith
    have hBB3_4 : (d + 1) * B * BB ^ 3 ≤ (d + 1) * B * BB ^ 4 :=
      Nat.mul_le_mul_left ((d + 1) * B)
        (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
    have hBB2_4 : B * BB ^ 2 ≤ (d + 1) * B * BB ^ 4 :=
      (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))).trans
        (by calc B * BB ^ 4 = 1 * (B * BB ^ 4) := (one_mul _).symm
              _ ≤ (d + 1) * (B * BB ^ 4) := Nat.mul_le_mul_right _ (by omega)
              _ = (d + 1) * B * BB ^ 4 := by ring)
    rw [h1]
    linarith [hB_d4, h1_d4, hbd2, hbm1, hfi_m, hfi_bm, hbl_logm, hbl_logbm, hbd1,
      hfc, hloop_le, hBB3_4, hBB2_4]

end SmoothPrimeFactors

end Papers.arxiv_2511_10851
