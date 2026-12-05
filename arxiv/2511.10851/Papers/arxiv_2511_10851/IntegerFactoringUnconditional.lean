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

public import Papers.arxiv_2511_10851.IntegerFactoringMain

/-!
# Unconditional Quarter-Exponent Integer Factoring and Concrete Witnesses

This module proves unconditional satisfaction of `StrongPrefactoredDivisorConjecture α (1 / 2)` for
all `α ≥ 1 / 2` (`strongPrefactoredDivisorConjecture_half`) via deterministic trial division
(`trialDivSqrtProg`), deduces the unconditional `O(N^(1/4 + ε))` deterministic integer factoring
corollary (`unconditional_quarter_exponent_int_factoring`) of Theorem 5.5 from Chris Umans and Siki
Wang, `arXiv:2511.10851`, and verifies concrete end-to-end executions factoring `N = 21` and
`N = 15`, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_10851

open PaperLib Papers.arxiv_2511_10851.Computability

private theorem bitLen_mul_le (a b : ℕ) : bitLen (a * b) ≤ bitLen a + bitLen b := by
  by_cases ha : a = 0
  · subst ha; have := bitLen_pos b; rw [Nat.zero_mul, bitLen_zero]; omega
  · by_cases hb : b = 0
    · subst hb; have := bitLen_pos a; rw [Nat.mul_zero, bitLen_zero]; omega
    · have hlt : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) :=
        (Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self (by omega : 1 < 2) a)
          (Nat.lt_pow_succ_log_self (by omega : 1 < 2) b)).trans_eq
          (by rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← pow_add]; ring_nf)
      have hlog := (Nat.log_lt_iff_lt_pow (by omega)
        (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)).ne').2 hlt
      rw [bitLen_def, bitLen_def, bitLen_def]; omega


private theorem exp_one_lt : Real.exp 1 < 11 / 4 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by omega)
  have hs : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 8 / 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  rw [hs] at hb; have := (abs_le.1 hb).2; norm_num at this ⊢; linarith

private theorem one_le_log_add_two {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Real.log ((n : ℝ) + 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (by linarith [exp_one_lt])


/-! ## Unconditional `β = 1 / 2` Non-Vacuity (`trialDivSqrtProg`) and Concrete Witnesses -/

private def tdStep (st : ℕ × ℕ × List ℕ) : ℕ × ℕ × List ℕ :=
  if st.1 * st.1 ≤ st.2.1 then
    if st.2.1 % st.1 = 0 then (st.1, st.2.1 / st.1, st.1 :: st.2.2) else (st.1 + 1, st.2.1, st.2.2)
  else st

private theorem tdStep_inv {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    let st := tdStep^[k] (2, m, [])
    2 ≤ st.1 ∧ 2 ≤ st.2.1 ∧ st.2.1 ≤ m ∧ st.1 ≤ m.sqrt + 1 ∧
      (∀ p ∈ st.2.1.primeFactorsList, st.1 ≤ p) ∧
      st.2.2.reverse ++ st.2.1.primeFactorsList = m.primeFactorsList ∧
      (st.2.1 < st.1 * st.1 ∨
        Nat.log 2 st.2.1 + (m.sqrt + 1 - st.1) + k ≤ Nat.log 2 m + m.sqrt) := by
  induction k with
  | zero =>
      dsimp only [Function.iterate_zero, id_eq]
      refine ⟨le_rfl, hm, le_rfl, ?_, fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le,
        rfl, Or.inr (by omega)⟩
      have : 1 ≤ m.sqrt := Nat.le_sqrt.2 (by omega); omega
  | succ k ih =>
      rcases ih with ⟨hd2, hrem2, hremM, hdSqrt, hP, hFac, hPot⟩
      rw [Function.iterate_succ_apply']
      rcases hst : tdStep^[k] (2, m, []) with ⟨d, rem, revFs⟩
      rw [hst] at hd2 hrem2 hremM hdSqrt hP hFac hPot
      dsimp only at hd2 hrem2 hremM hdSqrt hP hFac hPot; dsimp only [tdStep]
      by_cases hle : d * d ≤ rem
      · simp only [hle, ↓reduceIte]
        by_cases hmod : rem % d = 0
        · simp only [hmod, ↓reduceIte]
          have hdvd : d ∣ rem := Nat.dvd_of_mod_eq_zero hmod
          have hq_ge : d ≤ rem / d := by
            by_contra hlt
            have := Nat.mul_lt_mul_of_pos_left (by omega : rem / d < d) (by omega : 0 < d)
            have := Nat.mul_div_cancel' hdvd; omega
          have hdPrime : d.Prime := by
            have hmf : d.minFac ∈ rem.primeFactorsList :=
              (Nat.mem_primeFactorsList (by omega)).2
                ⟨Nat.minFac_prime (by omega), dvd_trans (Nat.minFac_dvd d) hdvd⟩
            have h1 := hP d.minFac hmf; have h2 := Nat.minFac_le (by omega : 0 < d)
            rw [show d = d.minFac by omega]; exact Nat.minFac_prime (by omega)
          have hP' : ∀ p ∈ (rem / d).primeFactorsList, d ≤ p := fun p hp =>
            hP p ((Nat.mem_primeFactorsList (by omega)).2 ⟨Nat.prime_of_mem_primeFactorsList hp,
              dvd_trans (Nat.dvd_of_mem_primeFactorsList hp) (Nat.div_dvd_of_dvd hdvd)⟩)
          have hFac' : (d :: revFs).reverse ++ (rem / d).primeFactorsList = m.primeFactorsList := by
            have hperm : (d :: (rem / d).primeFactorsList).Perm rem.primeFactorsList := by
              have hmEq : d * (rem / d) = rem := Nat.mul_div_cancel' hdvd
              have hp1 := Nat.perm_primeFactorsList_mul (by omega : d ≠ 0) (by omega : rem / d ≠ 0)
              rw [hmEq, Nat.primeFactorsList_prime hdPrime] at hp1; exact hp1.symm
            have hpair1 : (d :: (rem / d).primeFactorsList).Pairwise (· ≤ ·) :=
              List.pairwise_cons.2 ⟨hP', (Nat.primeFactorsList_sorted (rem / d)).pairwise⟩
            have heq := List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
              hpair1 (Nat.primeFactorsList_sorted rem).pairwise hperm
            rw [List.reverse_cons, List.append_assoc, List.singleton_append, heq, hFac]
          have hPot0 : Nat.log 2 rem + (m.sqrt + 1 - d) + k ≤ Nat.log 2 m + m.sqrt :=
            Or.elim hPot (fun h => absurd h (not_lt.2 hle)) id
          have hlogDrop : Nat.log 2 (rem / d) + 1 ≤ Nat.log 2 rem := by
            apply Nat.le_log_of_pow_le (by omega)
            calc 2 ^ (Nat.log 2 (rem / d) + 1) = 2 * 2 ^ Nat.log 2 (rem / d) := by
                  rw [pow_succ, Nat.mul_comm]
              _ ≤ 2 * (rem / d) := Nat.mul_le_mul_left 2
                  (Nat.pow_log_le_self 2 (by omega : rem / d ≠ 0))
              _ ≤ d * (rem / d) := Nat.mul_le_mul_right _ hd2
              _ = rem := Nat.mul_div_cancel' hdvd
          exact ⟨hd2, le_trans hd2 hq_ge, le_trans (Nat.div_le_self _ _) hremM, hdSqrt, hP',
            hFac', Or.inr (by omega)⟩
        · simp only [hmod, ↓reduceIte]
          have hdSqrt' : d + 1 ≤ m.sqrt + 1 := Nat.succ_le_succ (Nat.le_sqrt.2 (by omega))
          have hP' : ∀ p ∈ rem.primeFactorsList, d + 1 ≤ p := fun p hp => by
            have h1 := hP p hp; have h2 := Nat.dvd_of_mem_primeFactorsList hp
            have hne : p ≠ d := by intro heq; subst heq; exact hmod (Nat.mod_eq_zero_of_dvd h2)
            omega
          have hPot0 : Nat.log 2 rem + (m.sqrt + 1 - d) + k ≤ Nat.log 2 m + m.sqrt :=
            Or.elim hPot (fun h => absurd h (not_lt.2 hle)) id
          exact ⟨by omega, hrem2, hremM, hdSqrt', hP', hFac, Or.inr (by omega)⟩
      · simp only [hle, ↓reduceIte]
        exact ⟨hd2, hrem2, hremM, hdSqrt, hP, hFac, Or.inl (by omega)⟩

private theorem list_prod_ge_two_pow_length (l : List ℕ) (h : ∀ p ∈ l, 2 ≤ p) :
    2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp only [List.length_nil, pow_zero, List.prod_nil, le_refl]
  | cons x xs ih =>
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private def tdStepExpr {V : ValTy → Type*} (_ : V .nat)
    (st : V (.prod .nat (.prod .nat (.list .nat)))) :
    AlgExpr V (.prod .nat (.prod .nat (.list .nat))) :=
  .letBind (.fst st) fun d => .letBind (.snd st) fun rr =>
  .letBind (.fst rr) fun rem => .letBind (.snd rr) fun revFs =>
  .letBind (.natMul d d) fun d2 => .letBind (.natLe d2 rem) fun leCond =>
  .ite leCond
    (.letBind (.natMod rem d) fun rmod => .letBind (.natLit 0) fun zero =>
     .letBind (.natEq rmod zero) fun eqCond =>
     .ite eqCond
       (.letBind (.natDiv rem d) fun rem' => .letBind (.cons d revFs) fun revFs' =>
        .letBind (.pair rem' revFs') fun rr' => .pair d rr')
       (.letBind (.natLit 1) fun one' => .letBind (.natAdd d one') fun d' =>
        .letBind (.pair rem revFs) fun rr' => .pair d' rr'))
    (.letBind (.pair rem revFs) fun rr' => .pair d rr')

private theorem tdStepExpr_evalAndCost {m i : ℕ} (hm2 : 2 ≤ m)
    {accSem : ValTy.Sem ℚ (.prod .nat (.prod .nat (.list .nat)))}
    (hInv : let st := tdStep^[i] (2, m, [])
      accSem = ({ down := st.1 }, ({ down := st.2.1 }, st.2.2.map fun a => { down := a }))) :
    ∃ accSem',
      (let st := tdStep^[i + 1] (2, m, [])
       accSem' = ({ down := st.1 }, ({ down := st.2.1 }, st.2.2.map fun a => { down := a }))) ∧
      intEvalAndCost (tdStepExpr { down := i } accSem) accSem' (16 * bitLen (m + 2) ^ 3) := by
  let L := bitLen (m + 2)
  have hbl2 : bitLen 2 = 2 := by rw [bitLen_def]; decide
  have hL2 : 2 ≤ L := le_trans (by omega : 2 ≤ bitLen 2) (bitLen_mono (by omega : 2 ≤ m + 2))
  have hL8 : 8 ≤ L ^ 3 := by nlinarith [Nat.pow_le_pow_left hL2 3]
  have h2L3 : 2 * L ≤ L ^ 3 := by
    calc 2 * L = L * 2 := mul_comm 2 L
      _ ≤ L * (2 ^ 2) := Nat.mul_le_mul_left L (by decide)
      _ ≤ L * L ^ 2 := Nat.mul_le_mul_left L (Nat.pow_le_pow_left hL2 2)
      _ = L ^ 3 := by ring
  rcases tdStep_inv hm2 i with ⟨hd2, hrem2, hremM, hdSqrt, _, _, _⟩
  rcases hst : tdStep^[i] (2, m, []) with ⟨d, rem, revFs⟩
  dsimp only at hInv; rw [hst] at hd2 hrem2 hremM hdSqrt hInv; dsimp only at hd2 hrem2 hremM hdSqrt
  have hdL : d ≤ m + 2 := by have := Nat.sqrt_le_self m; omega
  have hremL : rem ≤ m + 2 := by omega
  have hFstDD : fastIntOpCost d d ≤ L ^ 3 :=
    le_trans (int_fastIntOpCost_mono hdL hdL) (int_fastIntOpCost_le_cube le_rfl le_rfl)
  have hFstRD : fastIntOpCost rem d ≤ L ^ 3 :=
    le_trans (int_fastIntOpCost_mono hremL hdL) (int_fastIntOpCost_le_cube le_rfl le_rfl)
  have hblDD : bitLen (d * d) ≤ 2 * L :=
    le_trans (bitLen_mul_le d d) (by have := bitLen_mono hdL; omega)
  have hblR := bitLen_mono hremL; have hblD := bitLen_mono hdL
  have hblMod : bitLen (rem % d) ≤ L := bitLen_mono (le_trans (Nat.mod_le rem d) hremL)
  have hbl0 : bitLen 0 = 1 := bitLen_zero; have hbl1 : bitLen 1 = 1 := bitLen_one
  rw [hInv]
  refine ⟨({ down := (tdStep (d, rem, revFs)).1 }, ({ down := (tdStep (d, rem, revFs)).2.1 },
    (tdStep (d, rem, revFs)).2.2.map fun a => { down := a })), ?_, ?_⟩
  · dsimp only; rw [Function.iterate_succ_apply', hst]
  · change intEvalAndCost _ _ (16 * L ^ 3); dsimp only [tdStepExpr, tdStep]
    by_cases hle : d * d ≤ rem
    · simp only [hle, ↓reduceIte]
      by_cases hmod : rem % d = 0
      · simp only [hmod, ↓reduceIte]; apply intEvalAndCost.mono
        · apply intEvalAndCost_let_fst; apply intEvalAndCost_let_snd
          apply intEvalAndCost_let_fst; apply intEvalAndCost_let_snd
          apply intEvalAndCost_let_natMul; apply intEvalAndCost_let_natLe
          apply intEvalAndCost_ite_pos hle; apply intEvalAndCost_let_natMod
          apply intEvalAndCost_let_natLit; apply intEvalAndCost_let_natEq
          apply intEvalAndCost_ite_pos hmod; apply intEvalAndCost_let_natDiv
          apply intEvalAndCost_let_cons; apply intEvalAndCost_let_pair
          exact intEvalAndCost_pair _ _
        · omega
      · simp only [hmod, ↓reduceIte]; apply intEvalAndCost.mono
        · apply intEvalAndCost_let_fst; apply intEvalAndCost_let_snd
          apply intEvalAndCost_let_fst; apply intEvalAndCost_let_snd
          apply intEvalAndCost_let_natMul; apply intEvalAndCost_let_natLe
          apply intEvalAndCost_ite_pos hle; apply intEvalAndCost_let_natMod
          apply intEvalAndCost_let_natLit; apply intEvalAndCost_let_natEq
          apply intEvalAndCost_ite_neg hmod; apply intEvalAndCost_let_natLit
          apply intEvalAndCost_let_natAdd; apply intEvalAndCost_let_pair
          exact intEvalAndCost_pair _ _
        · omega
    · simp only [hle, ↓reduceIte]; apply intEvalAndCost.mono
      · apply intEvalAndCost_let_fst; apply intEvalAndCost_let_snd
        apply intEvalAndCost_let_fst; apply intEvalAndCost_let_snd
        apply intEvalAndCost_let_natMul; apply intEvalAndCost_let_natLe
        apply intEvalAndCost_ite_neg hle; apply intEvalAndCost_let_pair
        exact intEvalAndCost_pair _ _
      · omega

/-- Deterministic trial-division factoring program up to `√m` with bit-cost `Õ(√m)`. -/
public def trialDivSqrtProg :
    Computability.IntAlgProg (.prod .nat .nat) (.list .nat) where
  expr x :=
    .letBind (.snd x) fun m => .letBind (.natLit 1) fun one =>
    .letBind (.natLt one m) fun ok => .ite ok
      (.letBind (.natLog2 m) fun lm => .letBind (.natSqrt m) fun sm =>
       .letBind (.natAdd lm sm) fun steps => .letBind (.natLit 2) fun two =>
       .letBind (.nil (a := .nat)) fun empty => .letBind (.pair m empty) fun mEmpty =>
       .letBind (.pair two mEmpty) fun init =>
       .letBind (.natIter steps init tdStepExpr) fun fin =>
       .letBind (.snd fin) fun rrFin => .letBind (.fst rrFin) fun remFin =>
       .letBind (.snd rrFin) fun revFin => .letBind (.cons remFin revFin) fun allRev =>
       .listReverse allRev)
      (.nil (a := .nat))

/-- Correctness and bit-cost bound for `trialDivSqrtProg`. -/
public theorem trialDivSqrtProg_spec (n m : ℕ) :
    trialDivSqrtProg.evalInt (n, m) = m.primeFactorsList ∧
      (trialDivSqrtProg.bitCostInt (n, m) : ℝ) ≤
        200 * ((m.sqrt : ℝ) + 1) * (bitLen (m + 2) : ℝ) ^ 4 := by
  let L := bitLen (m + 2)
  have hbl2 : bitLen 2 = 2 := by rw [bitLen_def]; decide
  have hL2 : 2 ≤ L := le_trans (by omega : 2 ≤ bitLen 2) (bitLen_mono (by omega : 2 ≤ m + 2))
  have hL8 : 8 ≤ L ^ 3 := by nlinarith [Nat.pow_le_pow_left hL2 3]
  have hL16 : 16 ≤ L ^ 4 := Nat.pow_le_pow_left hL2 4
  by_cases hm : 1 < m
  · have hm2 : 2 ≤ m := hm
    let steps := Nat.log 2 m + m.sqrt; let Bstep := 16 * L ^ 3
    let Inv : ℕ → ValTy.Sem ℚ (.prod .nat (.prod .nat (.list .nat))) → Prop := fun i stSem =>
      let st := tdStep^[i] (2, m, [])
      stSem = ({ down := st.1 }, ({ down := st.2.1 }, st.2.2.map fun a => { down := a }))
    have hInv0 : Inv 0 ({ down := 2 }, ({ down := m }, ([] : List (ValTy.Sem ℚ .nat)))) := by
      dsimp only [Inv, Function.iterate_zero, id_eq]; rfl
    rcases intEvalAndCost_natIter steps Bstep
        ({ down := 2 }, ({ down := m }, ([] : List (ValTy.Sem ℚ .nat))))
        tdStepExpr Inv hInv0 (fun i _ _ hInv => tdStepExpr_evalAndCost hm2 hInv) with
      ⟨finSem, hInvF, hIterEC⟩
    rcases hstF : tdStep^[steps] (2, m, []) with ⟨dFin, remFin, revFin⟩
    rcases tdStep_inv hm2 steps with ⟨hd2F, hrem2F, hremMF, _, hPF, hFacF, hPotF⟩
    dsimp only [Inv] at hInvF; rw [hstF] at hd2F hrem2F hremMF hPF hFacF hPotF hInvF
    dsimp only at hd2F hrem2F hremMF hPF hFacF hPotF
    have hltDD : remFin < dFin * dFin := by
      rcases hPotF with h | h; · exact h
      · by_contra hge
        have h4 : 4 ≤ remFin := by nlinarith
        have hlog2 : 2 ≤ Nat.log 2 remFin := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
        omega
    have hRemPrime : remFin.Prime := by
      by_contra hnp
      have hmf := Nat.minFac_prime (by omega : remFin ≠ 1)
      have hmem := (Nat.mem_primeFactorsList (by omega)).2 ⟨hmf, Nat.minFac_dvd remFin⟩
      have hdm := hPF remFin.minFac hmem
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < remFin) hnp; nlinarith
    have hFacFinal : (remFin :: revFin).reverse = m.primeFactorsList := by
      rw [List.reverse_cons, ← Nat.primeFactorsList_prime hRemPrime, hFacF]
    have hLogL : Nat.log 2 m ≤ L := by
      dsimp only [L]; rw [bitLen_def]; exact le_trans (Nat.log_mono_right (by omega))
        (Nat.le_succ _)
    have hLenFinal : (remFin :: revFin).length ≤ L := by
      have hpow : 2 ^ m.primeFactorsList.length ≤ m :=
        (list_prod_ge_two_pow_length _ fun p hp =>
          (Nat.prime_of_mem_primeFactorsList hp).two_le).trans_eq
            (Nat.prod_primeFactorsList (by omega))
      have hlogLen := Nat.le_log_of_pow_le (by omega : 1 < 2) hpow
      have hEqLen : (remFin :: revFin).length = m.primeFactorsList.length := by
        rw [← hFacFinal, List.length_reverse]
      omega
    have hbl1 : bitLen 1 = 1 := bitLen_one; have hblm : bitLen m ≤ L := bitLen_mono (by omega)
    have hblLog : bitLen (Nat.log 2 m) ≤ L :=
      bitLen_mono (le_trans (Nat.log_le_self 2 m) (by omega))
    have hblSqrt : bitLen m.sqrt ≤ L := bitLen_mono (le_trans (Nat.sqrt_le_self m) (by omega))
    have hFstMM : fastIntOpCost m m ≤ L ^ 3 :=
      le_trans (int_fastIntOpCost_mono (by omega) (by omega))
        (int_fastIntOpCost_le_cube le_rfl le_rfl)
    let Btail := 1 + (1 + (1 + (1 + ((remFin :: revFin).length + 1))))
    let Bmain := 1 + (bitLen 1 + (max (bitLen 1) (bitLen m) + (1 + (fastIntOpCost m m +
      (fastIntOpCost m m + (max (bitLen (Nat.log 2 m)) (bitLen m.sqrt) +
        (bitLen 2 + (1 + (1 + (1 + ((1 + steps * (1 + Bstep)) + Btail)))))))))))
    have hTailEC : intEvalAndCost
        (.letBind (.snd finSem) fun rrFin => .letBind (.fst rrFin) fun remFin =>
         .letBind (.snd rrFin) fun revFin => .letBind (.cons remFin revFin) fun allRev =>
         .listReverse allRev)
        (m.primeFactorsList.map fun a => ({ down := a } : ValTy.Sem ℚ .nat)) Btail := by
      rw [hInvF]; dsimp only [Btail]
      apply intEvalAndCost_let_snd; apply intEvalAndCost_let_fst
      apply intEvalAndCost_let_snd; apply intEvalAndCost_let_cons; rw [← hFacFinal]
      exact intEvalAndCost_listReverse_nat (remFin :: revFin)
    have hMainEC : intEvalAndCost (trialDivSqrtProg.expr ({ down := n }, { down := m }))
        (m.primeFactorsList.map fun a => ({ down := a } : ValTy.Sem ℚ .nat)) Bmain := by
      dsimp only [trialDivSqrtProg, Bmain]
      apply intEvalAndCost_let_snd; apply intEvalAndCost_let_natLit
      apply intEvalAndCost_let_natLt; apply intEvalAndCost_ite_pos hm
      apply intEvalAndCost_let_natLog2; apply intEvalAndCost_let_natSqrt
      apply intEvalAndCost_let_natAdd; apply intEvalAndCost_let_natLit
      apply intEvalAndCost_let_nil; apply intEvalAndCost_let_pair
      apply intEvalAndCost_let_pair; exact intEvalAndCost_letBind hIterEC hTailEC
    have hProg := int_prog_of_evalAndCost trialDivSqrtProg (n, m) m.primeFactorsList Bmain hMainEC
    refine ⟨hProg.1, ?_⟩
    have hStepsLe : steps ≤ (m.sqrt + 1) * L := by
      dsimp only [steps]; nlinarith [show 1 ≤ L by omega]
    have hMul : steps * (1 + Bstep) ≤ (m.sqrt + 1) * L * (1 + 16 * L ^ 3) :=
      Nat.mul_le_mul hStepsLe le_rfl
    have hmax1 : max (bitLen 1) (bitLen m) ≤ L := max_le (by omega) hblm
    have hmax2 : max (bitLen (Nat.log 2 m)) (bitLen m.sqrt) ≤ L := max_le hblLog hblSqrt
    have hBbd : Bmain ≤ 200 * (m.sqrt + 1) * L ^ 4 := by
      dsimp only [Bmain, Btail, Bstep]; nlinarith
    exact_mod_cast le_trans hProg.2 hBbd
  · have hm01 : m.primeFactorsList = [] := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : m ≤ 1) with rfl | rfl <;>
        simp only [Nat.primeFactorsList_zero, Nat.primeFactorsList_one]
    let B0 := 1 + (bitLen 1 + (max (bitLen 1) (bitLen m) + (1 + 1)))
    have hEC0 : intEvalAndCost (trialDivSqrtProg.expr ({ down := n }, { down := m }))
        (([] : List ℕ).map fun a => ({ down := a } : ValTy.Sem ℚ .nat)) B0 := by
      dsimp only [trialDivSqrtProg, B0]
      apply intEvalAndCost_let_snd; apply intEvalAndCost_let_natLit
      apply intEvalAndCost_let_natLt; apply intEvalAndCost_ite_neg (by omega : ¬ 1 < m)
      exact intEvalAndCost_nil
    have hProg := int_prog_of_evalAndCost trialDivSqrtProg (n, m) ([] : List ℕ) B0 hEC0
    refine ⟨by rw [hProg.1, hm01], ?_⟩
    have hbl1 : bitLen 1 = 1 := bitLen_one; have hblm : bitLen m ≤ L := bitLen_mono (by omega)
    have hmax : max (bitLen 1) (bitLen m) ≤ L := max_le (by omega) hblm
    have : 1 ≤ m.sqrt + 1 := by omega
    have hB0bd : B0 ≤ 200 * (m.sqrt + 1) * L ^ 4 := by dsimp only [B0]; nlinarith
    exact_mod_cast le_trans hProg.2 hB0bd

private theorem ap_single_mem_toFinset (a b c x : ℕ) :
    x ∈ (⟨[⟨a, b, c⟩]⟩ : Nat.GeneralizedAP).toFinset ↔ ∃ i ≤ c, x = a + i * b := by
  rw [Nat.GeneralizedAP.toFinset_eq_toList_toFinset, List.mem_toFinset,
    Nat.GeneralizedAP.toList_eq_listSum,
    Nat.GeneralizedAP.listSum_cons, Nat.GeneralizedAP.listSum_nil,
    Nat.ArithProg.toList_eq_map_range, List.mem_flatMap]
  constructor
  · rintro ⟨u, hu, hux⟩
    rw [List.mem_map] at hu; rcases hu with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    rw [List.map_cons, List.map_nil, List.mem_singleton, Nat.add_zero] at hux
    exact ⟨i, by dsimp only at hi; omega, hux⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨a + i * b, List.mem_map.2 ⟨i, List.mem_range.2 (by dsimp only; omega), rfl⟩,
      by rw [List.map_cons, List.map_nil, List.mem_singleton, Nat.add_zero]⟩

/-- Explicit `k^2` arithmetic progression split realizing every integer in `[1, k^2]`. -/
public theorem sq_arithProg_isStrongDivisorPair {k : ℕ} (hk : 2 ≤ k) {α δ : ℝ}
    (hα : 1 / 2 ≤ α) (hδ : 0 ≤ δ) :
    IsStrongDivisorPair (k ^ 2) α (1 / 2) δ ⟨[⟨1 + k, k, k - 1⟩]⟩ ⟨[⟨1, 1, k - 1⟩]⟩ := by
  have hn1 : (1 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ k ^ 2)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkExp : (k : ℝ) ^ 2 + 1 ≤ Real.exp (k : ℝ) := by
    have h4 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ k) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h4
    have hsq : 0 ≤ (k : ℝ) * ((k : ℝ) - 3 / 2) ^ 2 := by positivity
    nlinarith
  have hhalf : (k : ℝ) = ((k ^ 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    push_cast; rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hkPow : (k : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) ^ α := hhalf ▸ Real.rpow_le_rpow_of_exponent_le hn1 hα
  have hkExpα : (k : ℝ) ^ 2 + 1 ≤ Real.exp (((k ^ 2 : ℕ) : ℝ) ^ α) :=
    le_trans hkExp (Real.exp_le_exp.2 hkPow)
  have hkEq : (k - 1) * k + k = k ^ 2 := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k (by omega)), sq]
  rw [isStrongDivisorPair_iff]
  refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.GeneralizedAP.dim_eq_length]; simp only [List.length_singleton, Nat.cast_one]
    exact Real.one_le_rpow hn1 hδ
  · rw [Nat.GeneralizedAP.dim_eq_length]; simp only [List.length_singleton, Nat.cast_one]
    exact Real.one_le_rpow hn1 hδ
  · intro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨by dsimp only; omega, le_trans (by push_cast; nlinarith) hkExpα,
      le_trans (by push_cast; nlinarith) hkExpα⟩
  · intro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨by dsimp only; omega, le_trans (by push_cast; nlinarith) hkExpα,
      le_trans (by push_cast; nlinarith) hkExpα⟩
  · intro s hs; rcases (ap_single_mem_toFinset (1 + k) k (k - 1) s).1 hs with ⟨i, hi, rfl⟩
    have h1 : 1 + k + i * k ≤ k ^ 2 + 1 := by have := Nat.mul_le_mul_right k hi; omega
    exact ⟨by omega, le_trans (by exact_mod_cast h1 : _ ≤ (k : ℝ) ^ 2 + 1) hkExpα⟩
  · intro t ht; rcases (ap_single_mem_toFinset 1 1 (k - 1) t).1 ht with ⟨j, hj, rfl⟩
    have h1 : 1 + j * 1 ≤ k ^ 2 + 1 := by have hjk : j ≤ k ^ 2 := (by nlinarith); omega
    exact ⟨by omega, le_trans (by exact_mod_cast h1 : _ ≤ (k : ℝ) ^ 2 + 1) hkExpα⟩
  · rw [Nat.GeneralizedAP.prodSize_cons, Nat.GeneralizedAP.prodSize_nil,
      show (k - 1 + 1) * 1 = k by omega]; exact hhalf.le
  · rw [Nat.GeneralizedAP.prodSize_cons, Nat.GeneralizedAP.prodSize_nil,
      show (k - 1 + 1) * 1 = k by omega]; exact hhalf.le
  · rw [hasDivisorProperty_iff]
    refine ⟨?_, fun d hd1 hdn => ?_⟩
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      rcases (ap_single_mem_toFinset (1 + k) k (k - 1) s).1 hs with ⟨i, _, rfl⟩
      rcases (ap_single_mem_toFinset 1 1 (k - 1) t).1 ht with ⟨j, hj, rfl⟩; omega
    · have hk0 : 0 < k := by omega
      have hdlt : d - 1 < k * k := by rw [← sq]; omega
      have hdm : (d - 1) / k * k + (d - 1) % k = d - 1 := by
        rw [Nat.mul_comm ((d - 1) / k) k]; exact Nat.div_add_mod (d - 1) k
      have hm_lt : (d - 1) % k < k := Nat.mod_lt _ hk0
      refine ⟨(d : ℤ), ⟨1 + k + ((d - 1) / k) * k,
        (ap_single_mem_toFinset (1 + k) k (k - 1) _).2
          ⟨_, Nat.le_pred_of_lt (Nat.div_lt_of_lt_mul hdlt), rfl⟩,
        1 + (k - 1 - (d - 1) % k) * 1,
        (ap_single_mem_toFinset 1 1 (k - 1) _).2 ⟨_, by omega, rfl⟩, ?_⟩, dvd_rfl⟩
      omega

/-- Bit-cost of `trialDivSqrtProg` on inputs `m ≤ n` when `1/2 ≤ α`. -/
public theorem trialDivSqrtProg_cost_strong_pair {n m : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hα : 1 / 2 ≤ α) (hm1 : 1 ≤ m) (hm2 : m ≤ n) :
    trialDivSqrtProg.evalInt (n, m) = m.primeFactorsList ∧
      (trialDivSqrtProg.bitCostInt (n, m) : ℝ) ≤
        10000000 * (n : ℝ) ^ α * (Real.log ((n : ℝ) + 2)) ^ 4 := by
  rcases trialDivSqrtProg_spec n m with ⟨hEval, hCost⟩; refine ⟨hEval, ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 := one_le_log_add_two hn
  have hsqrt1 : (m.sqrt : ℝ) + 1 ≤ 2 * (n : ℝ) ^ α := by
    have hms : (m.sqrt : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have : (m.sqrt : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast le_trans (Nat.sqrt_le' m) hm2
      rw [← Real.sqrt_sq (Nat.cast_nonneg m.sqrt), Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (by positivity) this (by norm_num)
    have hna := Real.rpow_le_rpow_of_exponent_le hn1 hα
    have h1na := Real.one_le_rpow hn1 (by linarith : 0 ≤ α); linarith
  have hbl : (bitLen (m + 2) : ℝ) ≤ 12 * Real.log ((n : ℝ) + 2) := by
    have h1 := int_bitLen_le_four_mul_log_add_two (m + 2)
    have hm2_le : ((m + 2 : ℕ) : ℝ) + 2 ≤ 3 * ((n : ℝ) + 2) := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm2
      push_cast; linarith
    have h2 : Real.log (((m + 2 : ℕ) : ℝ) + 2) ≤ 3 * Real.log ((n : ℝ) + 2) := by
      have h3 := Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : (n : ℝ) + 2 ≠ 0)
      have hlog3 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc Real.log (((m + 2 : ℕ) : ℝ) + 2) ≤ Real.log (3 * ((n : ℝ) + 2)) :=
            Real.log_le_log (by positivity) hm2_le
        _ ≤ 2 + Real.log ((n : ℝ) + 2) := by linarith
        _ ≤ 3 * Real.log ((n : ℝ) + 2) := by linarith
    linarith
  have hbl4 : (bitLen (m + 2) : ℝ) ^ 4 ≤ 20736 * Real.log ((n : ℝ) + 2) ^ 4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hbl 4).trans_eq (by ring)
  have hnn1 : 0 ≤ (m.sqrt : ℝ) + 1 := by positivity
  have hnn2 : 0 ≤ (bitLen (m + 2) : ℝ) ^ 4 := by positivity
  calc (trialDivSqrtProg.bitCostInt (n, m) : ℝ) ≤ 200 * ((m.sqrt : ℝ) + 1) *
        (bitLen (m + 2) : ℝ) ^ 4 := hCost
    _ ≤ 200 * (2 * (n : ℝ) ^ α) * (20736 * Real.log ((n : ℝ) + 2) ^ 4) := by gcongr
    _ ≤ 10000000 * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) ^ 4 := by
        have : 0 ≤ (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) ^ 4 := by positivity
        linarith

/-- Unconditional verification of `StrongPrefactoredDivisorConjecture α (1 / 2)` for `α ≥ 1 / 2`. -/
public theorem strongPrefactoredDivisorConjecture_half {α : ℝ} (hα : 1 / 2 ≤ α) :
    StrongPrefactoredDivisorConjecture α (1 / 2) := by
  rw [strongPrefactoredDivisorConjecture_iff]
  refine ⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds, trialDivSqrtProg, 10000000, 4,
    fun N => ?_⟩
  let k := max N 2; have hk2 : 2 ≤ k := le_max_right N 2
  refine ⟨k ^ 2, le_trans (le_max_left N 2) (by nlinarith : k ≤ k ^ 2),
    ⟨[⟨1 + k, k, k - 1⟩]⟩, ⟨[⟨1, 1, k - 1⟩]⟩,
    sq_arithProg_isStrongDivisorPair hk2 hα le_rfl, fun s hs t ht => ?_⟩
  rcases (ap_single_mem_toFinset (1 + k) k (k - 1) s).1 hs with ⟨i, hi, rfl⟩
  rcases (ap_single_mem_toFinset 1 1 (k - 1) t).1 ht with ⟨j, hj, rfl⟩
  have hkEq : (k - 1) * k + k = k ^ 2 := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k (by omega)), sq]
  have hS_le : 1 + k + i * k ≤ k ^ 2 + 1 := by have := Nat.mul_le_mul_right k hi; omega
  have hm1 : 1 ≤ ((↑(1 + k + i * k) : ℤ) - (↑(1 + j * 1) : ℤ)).toNat := by omega
  have hm2 : ((↑(1 + k + i * k) : ℤ) - (↑(1 + j * 1) : ℤ)).toNat ≤ k ^ 2 := by omega
  have hc := trialDivSqrtProg_cost_strong_pair (by nlinarith : 1 ≤ k ^ 2) hα hm1 hm2
  rw [show ((10000000 : ℕ) : ℝ) = 10000000 by norm_num]; exact hc

/-- Unconditional `O(N^(1/4 + ε))` deterministic integer factoring via `β = 1 / 2`. -/
public theorem unconditional_quarter_exponent_int_factoring :
    ∀ ε > 0, ∃ C : ℝ, ∀ N₀ : ℕ, ∃ n ≥ N₀,
      ∃ Alg : Computability.IntAlgProg .nat (.list .nat), ∀ N : ℕ, Nat.sqrt N = n →
        Alg.evalInt N = N.primeFactorsList ∧
        (Alg.bitCostInt N : ℝ) ≤ C * (N : ℝ) ^ ((1 / 4 : ℝ) + ε) := by
  have := integer_factoring_of_strongPrefactoredDivisorConjecture_rpow
    (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num)
    (strongPrefactoredDivisorConjecture_half le_rfl)
  simpa only [max_self, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using this

private theorem primeFactorsList_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p * q).primeFactorsList = [p, q] := by
  have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at hperm
  have hpair : ([p, q] : List ℕ).Pairwise (· ≤ ·) :=
    List.pairwise_cons.2 ⟨fun _ hx => (List.mem_singleton.1 hx) ▸ hpq, List.pairwise_singleton _ _⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Nat.primeFactorsList_sorted (p * q)).pairwise hpair hperm

/-- Concrete witness for `intFactorMainProg` factoring `N = 21` (`Nat.sqrt 21 = 4 = 2^2`). -/
public theorem intFactorMainProg_witness_21 :
    let S : Nat.GeneralizedAP := ⟨[⟨3, 2, 1⟩]⟩; let T : Nat.GeneralizedAP := ⟨[⟨1, 1, 1⟩]⟩
    (intFactorMainProg trialDivSqrtProg 4 S T).evalInt 21 = [3, 7] := by
  intro S T
  have hPair : IsStrongDivisorPair 4 (1 / 2) (1 / 2) 0 S T :=
    sq_arithProg_isStrongDivisorPair (k := 2) le_rfl le_rfl le_rfl
  have hSqrt : Nat.sqrt 21 = 4 :=
    le_antisymm (Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 (by norm_num))) (Nat.le_sqrt.2 (by norm_num))
  have hP : ∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
      let m : ℕ := ((s : ℤ) - (t : ℤ)).toNat
      trialDivSqrtProg.evalInt (4, m) = m.primeFactorsList ∧
      (trialDivSqrtProg.bitCostInt (4, m) : ℝ) ≤
        10000000 * (4 : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((4 : ℝ) + 2)) ^ 4 := by
    intro s hs t ht
    rcases (ap_single_mem_toFinset 3 2 1 s).1 hs with ⟨i, hi, rfl⟩
    rcases (ap_single_mem_toFinset 1 1 1 t).1 ht with ⟨j, hj, rfl⟩
    exact trialDivSqrtProg_cost_strong_pair (n := 4) (by omega) le_rfl (by omega) (by omega)
  have h21 : (21 : ℕ).primeFactorsList = [3, 7] :=
    primeFactorsList_mul_primes Nat.prime_three (by decide : Nat.Prime 7) (by omega)
  rw [← h21]
  exact (intFactorMainProg_spec_fixed (by omega) (by norm_num) (by norm_num) le_rfl
    (by norm_num) hPair hSqrt hP).1

/-- Concrete witness for `intFactorMainProg` factoring `N = 15`. -/
public theorem intFactorMainProg_witness_15 :
    let S : Nat.GeneralizedAP := ⟨[⟨3, 2, 1⟩]⟩; let T : Nat.GeneralizedAP := ⟨[⟨1, 1, 1⟩]⟩
    (intFactorMainProg trialDivSqrtProg 4 S T).evalInt 15 = [3, 5] := by
  intro S T
  have hPair : IsStrongDivisorPair 4 (1 / 2) (1 / 2) 0 S T :=
    sq_arithProg_isStrongDivisorPair (k := 2) le_rfl le_rfl le_rfl
  have hSqrt : Nat.sqrt 15 ≤ 4 := Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 (by norm_num))
  have h4sq : ((4 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h4sq0 : ((4 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + 0) = 2 := by rw [add_zero]; exact h4sq
  have hlog : Real.log (((4 : ℕ) : ℝ) + 2) ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 + 2)
    norm_num at this ⊢; linarith
  have hlog1 : 1 ≤ Real.log (((4 : ℕ) : ℝ) + 2) := by
    have := one_le_log_add_two (by omega : 1 ≤ 4); norm_num at this ⊢; exact this
  have hlog3 : Real.log (((4 : ℕ) : ℝ) + 2) ^ 3 ≤ 6 ^ 3 :=
    pow_le_pow_left₀ (by linarith) hlog 3
  have hc1 : ⌈(1 / 2 : ℝ)⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)).2 ⟨by norm_num, by norm_num⟩
  have hc2 : ⌈2 * (1 / 2 : ℝ)⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)).2 ⟨by norm_num, by norm_num⟩
  have hprod : S.prodSize * T.prodSize = 4 := by
    dsimp only [S, T]
    rw [Nat.GeneralizedAP.prodSize_cons, Nat.GeneralizedAP.prodSize_nil,
      Nat.GeneralizedAP.prodSize_cons, Nat.GeneralizedAP.prodSize_nil]
    norm_num
  have hRec := recur_split_int (gapIntIntervalProg S T) (factorDiffProg trialDivSqrtProg 4 S T)
    (intDiffSeq1 S.toList T.toList) (N := 15) (k := 4) (M_bits := 4) (B := 10 ^ 11)
    (by omega) (by omega) (fun m hm1 hmn =>
      hprod ▸ strongDivisorPair_dvd_prod_intDiffSeq1 hPair hm1 (le_trans hmn hSqrt))
    (fun i hi => by
      rcases (strongDivisorPair_intDiffSeq1_bounds hPair).2 i (hprod.symm ▸ hi) with ⟨h1, h2⟩
      have hlt8 : intDiffSeq1 S.toList T.toList i ≤ 7 := by
        by_contra hgt
        have h8 : (8 : ℝ) ≤ Real.exp 2 := by
          rw [h4sq] at h2; exact le_trans (by exact_mod_cast (by omega : 8 ≤ _)) h2
        have hlt : Real.exp 2 < 8 := by
          have hmul := mul_lt_mul' exp_one_lt.le exp_one_lt (Real.exp_pos 1).le (by norm_num)
          rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at hmul; linarith
        linarith
      exact ⟨h1, le_trans (bitLen_mono hlt8) (by rw [bitLen_def]; decide : bitLen 7 ≤ 4)⟩)
    (fun d a b hd hdN ha hab hb => by
      rcases gapIntIntervalProg_spec (by omega) (by omega : 1 ≤ d) (by norm_num) (by norm_num)
        le_rfl hPair ha hab (hprod.symm ▸ hb) with ⟨he, hc⟩
      refine ⟨he, ?_⟩
      have hbd : (bitLen d : ℝ) ≤ 4 := by
        have h15 : bitLen 15 = 4 := by rw [bitLen_def]; decide
        exact_mod_cast le_trans (bitLen_mono hdN) h15.le
      have hbd1 : (1 : ℝ) ≤ (bitLen d : ℝ) := by exact_mod_cast bitLen_pos d
      have hbd2 : (bitLen d : ℝ) ^ 2 ≤ (bitLen d : ℝ) * 4 := by nlinarith
      rw [hc1, hc2, Nat.cast_one, h4sq0, h4sq] at hc
      have hbd_nn : 0 ≤ (bitLen d : ℝ) := by linarith
      have hlog_nn : 0 ≤ Real.log (((4 : ℕ) : ℝ) + 2) ^ 3 := by positivity
      have hbd2_nn : 0 ≤ (bitLen d : ℝ) ^ 2 := by positivity
      have hR : ((gapIntIntervalProg S T).bitCostInt (d, a, b) : ℝ) ≤
          (bitLen d : ℝ) * 10 ^ 11 := by
        calc ((gapIntIntervalProg S T).bitCostInt (d, a, b) : ℝ)
            ≤ 400000 * ((1 : ℝ) + 1 + 2) ^ 3 * (bitLen d : ℝ) ^ 2 * ((2 : ℝ) + 2) *
                Real.log (((4 : ℕ) : ℝ) + 2) ^ 3 := hc
          _ ≤ 400000 * ((1 : ℝ) + 1 + 2) ^ 3 * ((bitLen d : ℝ) * 4) * ((2 : ℝ) + 2) *
                6 ^ 3 := by gcongr
          _ ≤ (bitLen d : ℝ) * 10 ^ 11 := by nlinarith
      exact_mod_cast hR)
    (fun i hi => by
      rcases Finset.mem_Icc.1 hi with ⟨hi1, hi2⟩
      have hP : ∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
          let m : ℕ := ((s : ℤ) - (t : ℤ)).toNat
          trialDivSqrtProg.evalInt (4, m) = m.primeFactorsList ∧
          (trialDivSqrtProg.bitCostInt (4, m) : ℝ) ≤ 10 ^ 8 := fun s hs t ht => by
        rcases (ap_single_mem_toFinset 3 2 1 s).1 hs with ⟨u, hu, rfl⟩
        rcases (ap_single_mem_toFinset 1 1 1 t).1 ht with ⟨v, hv, rfl⟩
        let m : ℕ := ((↑(3 + u * 2) : ℤ) - (↑(1 + v * 1) : ℤ)).toNat
        rcases trialDivSqrtProg_spec 4 m with ⟨he, hc⟩
        refine ⟨he, ?_⟩
        have hm4 : m ≤ 4 := by dsimp only [m]; omega
        have hsq : (m.sqrt : ℝ) ≤ 2 := by
          exact_mod_cast (Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 (by norm_num; omega)) : m.sqrt ≤ 2)
        have hbl : bitLen (m + 2) ≤ 4 :=
          le_trans (bitLen_mono (by omega : m + 2 ≤ 7)) (by rw [bitLen_def]; decide : bitLen 7 ≤ 4)
        have hblR := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hbl : (_ : ℝ) ≤ 4) 4
        nlinarith
      rcases factorDiffProg_spec (by omega) (by norm_num) (by norm_num) le_rfl hPair hi1
        (hprod.symm ▸ hi2) hP with ⟨he, hc⟩
      refine ⟨he, ?_⟩
      rw [hc1, hc2, Nat.cast_one, h4sq0, h4sq] at hc
      have hR : ((factorDiffProg trialDivSqrtProg 4 S T).bitCostInt i : ℝ) ≤ (10 ^ 11 : ℝ) :=
        calc ((factorDiffProg trialDivSqrtProg 4 S T).bitCostInt i : ℝ)
            ≤ 80000 * ((1 : ℝ) + 1 + 6) ^ 3 * (2 + 2) *
                Real.log (((4 : ℕ) : ℝ) + 2) ^ 3 + 10 ^ 8 := hc
          _ ≤ 80000 * ((1 : ℝ) + 1 + 6) ^ 3 * (2 + 2) * 6 ^ 3 + 10 ^ 8 := by
              have : 0 ≤ Real.log (((4 : ℕ) : ℝ) + 2) ^ 3 := by positivity
              gcongr
          _ ≤ 10 ^ 11 := by norm_num
      exact_mod_cast hR)
  have h15 : (15 : ℕ).primeFactorsList = [3, 5] :=
    primeFactorsList_mul_primes Nat.prime_three (by decide : Nat.Prime 5) (by omega)
  rw [intFactorMainProg_evalInt_eq, hprod, hRec.1, h15]

end Papers.arxiv_2511_10851
