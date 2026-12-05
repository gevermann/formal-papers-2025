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

public import Papers.arxiv_2511_10851.IntegerIntervals

/-!
# Deterministic Integer Factorization from Prefactored Divisor-Covering Differences

This module formalizes Section 5.1 (Theorem 5.2) of Chris Umans and
Siki Wang, `arXiv:2511.10851`, constructing the deterministic structured recursive-splitting
integer factorization program `recurSplitIntProg` and proving both parametric and real-exponent
complexity bounds under standard Lean axioms, building on
`Papers.arxiv_2511_10851.IntegerIntervals`.

## Main declarations

* `Papers.arxiv_2511_10851.dvd_div_gcd_of_dvd_mul`: squarefree-free cofactor divisibility
  `d / Nat.gcd X d ∣ Y` when `0 < d` and `d ∣ X * Y`.
* `Papers.arxiv_2511_10851.recurSplitIntProg`, `Papers.arxiv_2511_10851.recur_split_int`,
  `Papers.arxiv_2511_10851.recur_split_int_rpow`: deterministic recursive-splitting integer
  factorization program and complexity bounds.

## Source correspondence

* `distinct_degree_factor.tex` (`arXiv:2511.10851`):
  * Theorem 5.2 (`\label{recur-split-int}`, lines 453–492):
    `recurSplitIntProg`, `recur_split_int`, `recur_split_int_rpow`.

-/

public section

namespace Papers.arxiv_2511_10851

open PaperLib Papers.arxiv_2511_10851.Computability ULift
open scoped BigOperators List

/-! ### Section 1: Arithmetic and Prime-Factorization Helpers -/

private abbrev evalAndCost := @intEvalAndCost
private abbrev evalAndCost_letBind := @intEvalAndCost_letBind
private abbrev evalAndCost_prog := @intEvalAndCost_prog
private abbrev prog_of_evalAndCost := @int_prog_of_evalAndCost
private abbrev evalAndCost_listFoldl := @intEvalAndCost_listFoldl
private abbrev evalAndCost_listFoldl_const := @intEvalAndCost_listFoldl_const
private abbrev evalAndCost_natIter := @intEvalAndCost_natIter
private abbrev clog_two_le_bitLen := @int_clog_two_le_bitLen
private abbrev bitLen_two_mul_le := @int_bitLen_two_mul_le
private abbrev bitLen_le_self_of_pos := @int_bitLen_le_self_of_pos
private abbrev bitLen_le_cube := @int_bitLen_le_cube
private abbrev fastIntOpCost_le_cube := @int_fastIntOpCost_le_cube
private abbrev half_le_log_two := @int_half_le_log_two
private abbrev bitLen_le_four_mul_log_add_two := @int_bitLen_le_four_mul_log_add_two
private abbrev bitLen_le_of_le_exp := @int_bitLen_le_of_le_exp

private lemma evalAndCost_step {a b : ValTy} (e : AlgExpr (ValTy.Sem ℚ) a)
    (k : ValTy.Sem ℚ a → AlgExpr (ValTy.Sem ℚ) b) {w : ValTy.Sem ℚ b} {B : ℕ}
    (hk : evalAndCost (k (evalExpr ℚ e)) w B) :
    evalAndCost (.letBind e k) w (bitCostExpr ℚ quasiLinearMcCost e + B) :=
  evalAndCost_letBind ⟨rfl, le_rfl⟩ hk

section AlgSimp
local notation "SemQ" => ValTy.Sem ℚ
local notation "ExprQ" => AlgExpr (ValTy.Sem ℚ)
private lemma ev_var {t} (v : SemQ t) : evalExpr ℚ (.var v) = v := by rfl
private lemma ev_let {a b} (e : ExprQ a) (k : SemQ a → ExprQ b) :
    evalExpr ℚ (.letBind e k) = evalExpr ℚ (k (evalExpr ℚ e)) := by rfl
private lemma ev_ite {t} (c : ULift Bool) (eT eF : ExprQ t) :
    evalExpr ℚ (.ite c eT eF) = if c.down then evalExpr ℚ eT else evalExpr ℚ eF := by rfl
private lemma ev_fst {a b} (p : SemQ (.prod a b)) : evalExpr ℚ (.fst p) = p.1 := by rfl
private lemma ev_snd {a b} (p : SemQ (.prod a b)) : evalExpr ℚ (.snd p) = p.2 := by rfl
private lemma ev_pair {a b} (x : SemQ a) (y : SemQ b) :
    evalExpr ℚ (.pair x y) = (x, y) := by rfl
private lemma ev_nil {a} : evalExpr ℚ (.nil (a := a)) = [] := by rfl
private lemma ev_cons {a} (x : SemQ a) (xs : List (SemQ a)) :
    evalExpr ℚ (.cons x xs) = x :: xs := by rfl
private lemma ev_boolLit (b : Bool) : evalExpr ℚ (.boolLit b) = up b := by rfl
private lemma ev_natLit (n : ℕ) : evalExpr ℚ (.natLit n) = up n := by rfl
private lemma ev_natAdd (a b : ULift ℕ) : evalExpr ℚ (.natAdd a b) = up (a.down + b.down) := by rfl
private lemma ev_natEq (a b : ULift ℕ) :
    evalExpr ℚ (.natEq a b) = up (decide (a.down = b.down)) := by rfl
private lemma ev_natLt (a b : ULift ℕ) :
    evalExpr ℚ (.natLt a b) = up (decide (a.down < b.down)) := by rfl
private lemma ev_natLe (a b : ULift ℕ) :
    evalExpr ℚ (.natLe a b) = up (decide (a.down ≤ b.down)) := by rfl
private lemma ev_natDiv (a b : ULift ℕ) : evalExpr ℚ (.natDiv a b) = up (a.down / b.down) := by rfl
private lemma ev_natMod (a b : ULift ℕ) : evalExpr ℚ (.natMod a b) = up (a.down % b.down) := by rfl
private lemma ev_natGcd (a b : ULift ℕ) :
    evalExpr ℚ (.natGcd a b) = up (Nat.gcd a.down b.down) := by rfl
private lemma ev_natLog2 (a : ULift ℕ) : evalExpr ℚ (.natLog2 a) = up (Nat.log 2 a.down) := by rfl
private lemma ev_natClog2 (a : ULift ℕ) : evalExpr ℚ (.natClog2 a) = up (Nat.clog 2 a.down) := by
  rfl
private lemma ev_natSqrt (a : ULift ℕ) : evalExpr ℚ (.natSqrt a) = up (Nat.sqrt a.down) := by rfl
private lemma bc_var {t} (v : SemQ t) : bitCostExpr ℚ quasiLinearMcCost (.var v) = 0 := by rfl
private lemma bc_let {a b} (e : ExprQ a) (k : SemQ a → ExprQ b) :
    bitCostExpr ℚ quasiLinearMcCost (.letBind e k) =
      bitCostExpr ℚ quasiLinearMcCost e + bitCostExpr ℚ quasiLinearMcCost (k (evalExpr ℚ e)) := by
        rfl
private lemma bc_ite {t} (c : ULift Bool) (eT eF : ExprQ t) :
    bitCostExpr ℚ quasiLinearMcCost (.ite c eT eF) =
      1 + if c.down then bitCostExpr ℚ quasiLinearMcCost eT
        else bitCostExpr ℚ quasiLinearMcCost eF := by rfl
private lemma bc_fst {a b} (p : SemQ (.prod a b)) :
    bitCostExpr ℚ quasiLinearMcCost (.fst p) = 1 := by rfl
private lemma bc_snd {a b} (p : SemQ (.prod a b)) :
    bitCostExpr ℚ quasiLinearMcCost (.snd p) = 1 := by rfl
private lemma bc_pair {a b} (x : SemQ a) (y : SemQ b) :
    bitCostExpr ℚ quasiLinearMcCost (.pair x y) = 1 := by rfl
private lemma bc_nil {a} : bitCostExpr ℚ quasiLinearMcCost (.nil (a := a)) = 1 := by rfl
private lemma bc_cons {a} (x : SemQ a) (xs : List (SemQ a)) :
    bitCostExpr ℚ quasiLinearMcCost (.cons x xs) = 1 := by rfl
private lemma bc_boolLit (b : Bool) : bitCostExpr ℚ quasiLinearMcCost (.boolLit b) = 1 := by rfl
private lemma bc_natLit (n : ℕ) :
    bitCostExpr ℚ quasiLinearMcCost (.natLit n) = bitLen n := by rfl
private lemma bc_natAdd (a b : ULift ℕ) :
    bitCostExpr ℚ quasiLinearMcCost (.natAdd a b) = max (bitLen a.down) (bitLen b.down) := by rfl
private lemma bc_natEq (a b : ULift ℕ) :
    bitCostExpr ℚ quasiLinearMcCost (.natEq a b) = max (bitLen a.down) (bitLen b.down) := by rfl
private lemma bc_natLt (a b : ULift ℕ) :
    bitCostExpr ℚ quasiLinearMcCost (.natLt a b) = max (bitLen a.down) (bitLen b.down) := by rfl
private lemma bc_natLe (a b : ULift ℕ) :
    bitCostExpr ℚ quasiLinearMcCost (.natLe a b) = max (bitLen a.down) (bitLen b.down) := by rfl
private lemma bc_natDiv (a b : ULift ℕ) :
    bitCostExpr ℚ quasiLinearMcCost (.natDiv a b) = fastIntOpCost a.down b.down := by rfl
private lemma bc_natMod (a b : ULift ℕ) :
    bitCostExpr ℚ quasiLinearMcCost (.natMod a b) = fastIntOpCost a.down b.down := by rfl
private lemma bc_natGcd (a b : ULift ℕ) :
    bitCostExpr ℚ quasiLinearMcCost (.natGcd a b) = fastIntOpCost a.down b.down := by rfl
private lemma bc_natLog2 (a : ULift ℕ) :
    bitCostExpr ℚ quasiLinearMcCost (.natLog2 a) = fastIntOpCost a.down a.down := by rfl
private lemma bc_natClog2 (a : ULift ℕ) :
    bitCostExpr ℚ quasiLinearMcCost (.natClog2 a) = fastIntOpCost a.down a.down := by rfl
private lemma bc_natSqrt (a : ULift ℕ) :
    bitCostExpr ℚ quasiLinearMcCost (.natSqrt a) = fastIntOpCost a.down a.down := by rfl
private lemma bc_listTake {a} (k : ULift ℕ) (xs : List (SemQ a)) :
    bitCostExpr ℚ quasiLinearMcCost (.listTake k xs) = min k.down xs.length + 1 := by rfl
private lemma bc_listDrop {a} (k : ULift ℕ) (xs : List (SemQ a)) :
    bitCostExpr ℚ quasiLinearMcCost (.listDrop k xs) = min k.down xs.length + 1 := by rfl
private lemma bc_listAppend {a} (xs ys : List (SemQ a)) :
    bitCostExpr ℚ quasiLinearMcCost (.listAppend xs ys) = xs.length + ys.length + 1 := by rfl
private lemma ev_listTake {a} (k : ULift ℕ) (xs : List (SemQ a)) :
    evalExpr ℚ (.listTake k xs) = xs.take k.down := by rfl
private lemma ev_listDrop {a} (k : ULift ℕ) (xs : List (SemQ a)) :
    evalExpr ℚ (.listDrop k xs) = xs.drop k.down := by rfl
end AlgSimp

/-- If `0 < d` and `d ∣ X * Y`, then dividing `d` by `g = Nat.gcd X d` yields a divisor of `Y`
(without requiring `d` to be squarefree). -/
theorem dvd_div_gcd_of_dvd_mul {d X Y : ℕ} (hd : 0 < d) (hdvd : d ∣ X * Y) :
    d / Nat.gcd X d ∣ Y := by
  set g := Nat.gcd X d; have hg : 0 < g := Nat.gcd_pos_of_pos_right X hd
  have hmul : g * (d / g) ∣ g * ((X / g) * Y) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right X d), ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left X d)]; exact hdvd
  exact (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul_iff_left hg).mp hmul)

private lemma gcd_mod_left (x y : ℕ) : Nat.gcd (x % y) y = Nat.gcd x y := by
  rw [← Nat.gcd_rec y x, Nat.gcd_comm]

private lemma head_le_of_isChain_le {x : ℕ} {xs : List ℕ} (h : (x :: xs).IsChain (· ≤ ·)) :
    ∀ y ∈ xs, x ≤ y := by
  induction xs generalizing x with
  | nil => intro _ hy; cases hy
  | cons z zs ih =>
    rw [List.isChain_cons_cons] at h
    exact fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ h.1) fun hm ↦ h.1.trans (ih h.2 y hm)

private lemma tail_isChain_le {x : ℕ} {xs : List ℕ} (h : (x :: xs).IsChain (· ≤ ·)) :
    xs.IsChain (· ≤ ·) := by
  cases xs with | nil => simp | cons _ _ => exact (List.isChain_cons_cons.mp h).2

private lemma eq_of_perm_of_isChain_le {l₁ l₂ : List ℕ} (hp : l₁ ~ l₂)
    (h₁ : l₁.IsChain (· ≤ ·)) (h₂ : l₂.IsChain (· ≤ ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons x xs ih =>
    cases l₂ with
    | nil => cases hp.symm.nil_eq
    | cons z zs =>
      have hzx := (List.mem_cons.mp (hp.subset List.mem_cons_self)).elim
        (fun e ↦ e.symm.le) (head_le_of_isChain_le h₂ x)
      have hxz := (List.mem_cons.mp (hp.symm.subset List.mem_cons_self)).elim
        (fun e ↦ e.symm.le) (head_le_of_isChain_le h₁ z)
      obtain rfl : x = z := le_antisymm hxz hzx
      exact congrArg (x :: ·) (ih hp.cons_inv (tail_isChain_le h₁) (tail_isChain_le h₂))

private lemma eq_primeFactorsList_of_prod_of_prime_of_isChain {N : ℕ} {l : List ℕ}
    (hprod : l.prod = N) (hprime : ∀ p ∈ l, p.Prime) (hchain : l.IsChain (· ≤ ·)) :
    l = N.primeFactorsList :=
  eq_of_perm_of_isChain_le (Nat.primeFactorsList_unique hprod hprime) hchain
    (Nat.isChain_primeFactorsList N)

private lemma prime_of_two_le_of_forall_prime_le_sqrt_not_dvd {m : ℕ} (hm : 2 ≤ m)
    (hnd : ∀ p : ℕ, p.Prime → p ≤ Nat.sqrt m → ¬ p ∣ m) : m.Prime := by
  by_contra hnp; have hmin_pr : m.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  have hk_ne1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; exact hnp (hk.symm ▸ hmin_pr)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega
  have hk_dvd : k.minFac ∣ m := (Nat.minFac_dvd k).trans ⟨m.minFac, hk.trans (mul_comm _ _)⟩
  have hk_ge := (Nat.minFac_le_of_dvd (Nat.minFac_prime hk_ne1).two_le hk_dvd).trans
    (Nat.minFac_le hk_pos)
  exact hnd m.minFac hmin_pr
    (Nat.le_sqrt.mpr (by nlinarith [Nat.mul_le_mul_left m.minFac hk_ge])) (Nat.minFac_dvd m)

private lemma pow_two_sum_log_le_prod :
    ∀ {ds : List ℕ}, (∀ d ∈ ds, 1 ≤ d) → 2 ^ ((ds.map (Nat.log 2)).sum) ≤ ds.prod
  | [], _ => by simp
  | d :: ds, h => by
    rw [List.map_cons, List.sum_cons, pow_add, List.prod_cons]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by have := h d List.mem_cons_self; omega))
      (pow_two_sum_log_le_prod fun x hx ↦ h x (List.mem_cons_of_mem d hx))

private lemma length_and_sum_bitLen_le_log_prod {ds : List ℕ} (h : ∀ d ∈ ds, 2 ≤ d) :
    ds.length ≤ Nat.log 2 ds.prod ∧ (ds.map bitLen).sum ≤ 2 * Nat.log 2 ds.prod := by
  have hs : ds.length ≤ (ds.map (Nat.log 2)).sum ∧
      (ds.map bitLen).sum ≤ 2 * (ds.map (Nat.log 2)).sum := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have hd := Nat.le_log_of_pow_le (by decide)
        (by have := h d List.mem_cons_self; omega : 2 ^ 1 ≤ d)
      obtain ⟨ihl, ihb⟩ := ih fun x hx ↦ h x (List.mem_cons_of_mem d hx)
      simp only [List.length_cons, List.map_cons, List.sum_cons, bitLen_def]; omega
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (pow_two_sum_log_le_prod fun d hd ↦ by have := h d hd; omega)
  omega

/-! ### Section 2: Deterministic Integer Factoring via Recursive Splitting -/

private def countLeStepExpr {V : ValTy → Type} (x c y : V .nat) : AlgExpr V .nat :=
  .letBind (.natLe y x) fun b ↦ .ite b (.letBind (.natLit 1) fun one ↦ .natAdd c one) (.var c)

private def insertSortedExpr {V : ValTy → Type} (x : V .nat) (xs : V (.list .nat)) :
    AlgExpr V (.list .nat) :=
  .letBind (.natLit 0) fun z ↦ .letBind (.listFoldl xs z (countLeStepExpr x)) fun cnt ↦
  .letBind (.listTake cnt xs) fun lo ↦ .letBind (.listDrop cnt xs) fun hi ↦
  .letBind (.cons x hi) fun xHi ↦ .listAppend lo xHi

private def insertionSortExpr {V : ValTy → Type} (xs : V (.list .nat)) : AlgExpr V (.list .nat) :=
  .letBind .nil fun emptyL ↦ .listFoldl xs emptyL fun sorted x ↦ insertSortedExpr x sorted

private def stripPrimeStepExpr {V : ValTy → Type} (p : V .nat)
    (cur : V (.prod .nat (.list .nat))) : AlgExpr V (.prod .nat (.list .nat)) :=
  .letBind (.fst cur) fun r ↦ .letBind (.snd cur) fun fs ↦ .letBind (.natLit 0) fun zero ↦
  .letBind (.natMod r p) fun rem ↦ .letBind (.natEq rem zero) fun divB ↦ .ite divB
    (.letBind (.natDiv r p) fun r' ↦ .letBind (.cons p fs) fun fs' ↦ .pair r' fs') (.var cur)

private def stripPrimeExpr {V : ValTy → Type} (L p : V .nat)
    (rf : V (.prod .nat (.list .nat))) : AlgExpr V (.prod .nat (.list .nat)) :=
  .natIter L rf fun _ cur ↦ stripPrimeStepExpr p cur

private def leafPrimeFoldStepExpr {V : ValTy → Type} (n L : V .nat)
    (st : V (.prod .bool (.prod .nat (.list .nat)))) (p : V .nat) :
    AlgExpr V (.prod .bool (.prod .nat (.list .nat))) :=
  .letBind (.fst st) fun stopped ↦ .ite stopped (.var st)
    (.letBind (.snd st) fun curRf ↦ .letBind (.natLt n p) fun gtN ↦
     .ite gtN (.letBind (.boolLit true) fun bT ↦ .pair bT curRf)
       (.letBind (.fst curRf) fun r ↦ .letBind (.natLit 0) fun zero ↦
        .letBind (.natMod r p) fun rem ↦ .letBind (.natEq rem zero) fun divB ↦
        .ite divB (.letBind (stripPrimeExpr L p curRf) fun nextRf ↦
          .letBind (.boolLit false) fun bF ↦ .pair bF nextRf) (.var st)))

private def processLeafExpr {V : ValTy → Type} (fP : IntAlgProg .nat (.list .nat)) (n L : V .nat)
    (rf : V (.prod .nat (.list .nat))) (leaf : V (.prod .nat .nat)) :
    AlgExpr V (.prod .nat (.list .nat)) :=
  .letBind (.snd leaf) fun ir ↦ .letBind (fP.expr ir) fun ps ↦ .letBind (.boolLit false) fun bF ↦
  .letBind (.pair bF rf) fun initSt ↦
  .letBind (.listFoldl ps initSt (leafPrimeFoldStepExpr n L)) fun finalSt ↦ .snd finalSt

private def splitItemTailExpr {V : ValTy → Type}
    (nextAct : V (.list (.prod .nat (.prod .nat .nat)))) (lvs : V (.list (.prod .nat .nat)))
    (d : V .nat) (ac c1b : V (.prod .nat .nat)) (pMod : V .nat) :
    AlgExpr V (.prod (.list (.prod .nat (.prod .nat .nat))) (.list (.prod .nat .nat))) :=
  .letBind (.natLit 1) fun one ↦ .letBind (.natGcd pMod d) fun dLo ↦
  .letBind (.natEq dLo one) fun isOne ↦ .ite isOne
    (.letBind (.pair d c1b) fun rIt ↦ .letBind (.cons rIt nextAct) fun nA ↦ .pair nA lvs)
    (.letBind (.natEq dLo d) fun isFull ↦ .ite isFull
       (.letBind (.pair d ac) fun lIt ↦ .letBind (.cons lIt nextAct) fun nA ↦ .pair nA lvs)
       (.letBind (.natDiv d dLo) fun dHi ↦ .letBind (.pair dLo ac) fun lIt ↦
        .letBind (.pair dHi c1b) fun rIt ↦ .letBind (.cons rIt nextAct) fun nA1 ↦
        .letBind (.cons lIt nA1) fun nA2 ↦ .pair nA2 lvs))

private def splitItemCallExpr {V : ValTy → Type}
    (iP : IntAlgProg (.prod .nat (.prod .nat .nat)) .nat)
    (nextAct : V (.list (.prod .nat (.prod .nat .nat)))) (lvs : V (.list (.prod .nat .nat)))
    (d : V .nat) (ac c1b : V (.prod .nat .nat)) (dac : V (.prod .nat (.prod .nat .nat))) :
    AlgExpr V (.prod (.list (.prod .nat (.prod .nat .nat))) (.list (.prod .nat .nat))) :=
  .letBind (iP.expr dac) (splitItemTailExpr nextAct lvs d ac c1b)

private def splitItemExpr {V : ValTy → Type} (iP : IntAlgProg (.prod .nat (.prod .nat .nat)) .nat)
    (acc : V (.prod (.list (.prod .nat (.prod .nat .nat))) (.list (.prod .nat .nat))))
    (item : V (.prod .nat (.prod .nat .nat))) :
    AlgExpr V (.prod (.list (.prod .nat (.prod .nat .nat))) (.list (.prod .nat .nat))) :=
  .letBind (.fst acc) fun nextAct ↦ .letBind (.snd acc) fun lvs ↦
  .letBind (.fst item) fun d ↦ .letBind (.snd item) fun ab ↦
  .letBind (.fst ab) fun a ↦ .letBind (.snd ab) fun b ↦ .letBind (.natLe b a) fun isLeaf ↦
  .ite isLeaf (.letBind (.pair d a) fun da ↦ .letBind (.cons da lvs) fun lvs' ↦ .pair nextAct lvs')
    (.letBind (.natLit 1) fun one ↦ .letBind (.natLit 2) fun two ↦
     .letBind (.natAdd a b) fun abSum ↦ .letBind (.natDiv abSum two) fun c ↦
     .letBind (.natAdd c one) fun c1 ↦ .letBind (.pair a c) fun ac ↦
     .letBind (.pair c1 b) fun c1b ↦ .letBind (.pair d ac) fun dac ↦
     splitItemCallExpr iP nextAct lvs d ac c1b dac)

private def splitRoundExpr {V : ValTy → Type} (iP : IntAlgProg (.prod .nat (.prod .nat .nat)) .nat)
    (st : V (.prod (.list (.prod .nat (.prod .nat .nat))) (.list (.prod .nat .nat)))) :
    AlgExpr V (.prod (.list (.prod .nat (.prod .nat .nat))) (.list (.prod .nat .nat))) :=
  .letBind (.fst st) fun act ↦ .letBind (.snd st) fun lvs ↦
  .letBind .nil fun emptyAct ↦ .letBind (.pair emptyAct lvs) fun initAcc ↦
  .listFoldl act initAcc (splitItemExpr iP)

private def recurSplitFinishExpr {V : ValTy → Type} (afterLeaves : V (.prod .nat (.list .nat))) :
    AlgExpr V (.list .nat) :=
  .letBind (.natLit 1) fun one ↦ .letBind (.fst afterLeaves) fun remN ↦
  .letBind (.snd afterLeaves) fun unsortedFs ↦ .letBind (.natLt one remN) fun hasLargePrime ↦
  .letBind (.ite hasLargePrime (.cons remN unsortedFs) (.var unsortedFs)) insertionSortExpr

private def leavesFoldAndFinishExpr {V : ValTy → Type} (fP : IntAlgProg .nat (.list .nat))
    (n bitN : V .nat) (leaves : V (.list (.prod .nat .nat)))
    (initRf : V (.prod .nat (.list .nat))) : AlgExpr V (.list .nat) :=
  .letBind (.listFoldl leaves initRf (processLeafExpr fP n bitN)) recurSplitFinishExpr

private def recurSplitAfterRoundsExpr {V : ValTy → Type} (fP : IntAlgProg .nat (.list .nat))
    (N n : V .nat)
    (finalSplit : V (.prod (.list (.prod .nat (.prod .nat .nat))) (.list (.prod .nat .nat)))) :
    AlgExpr V (.list .nat) :=
  .letBind (.natLit 1) fun one ↦ .letBind (.snd finalSplit) fun leaves ↦
  .letBind (.natLog2 N) fun logN ↦ .letBind (.natAdd logN one) fun bitN ↦
  .letBind .nil fun emptyFs ↦ .letBind (.pair N emptyFs) fun initRf ↦
  leavesFoldAndFinishExpr fP n bitN leaves initRf

private def roundsIterAndAfterExpr {V : ValTy → Type}
    (iP : IntAlgProg (.prod .nat (.prod .nat .nat)) .nat) (fP : IntAlgProg .nat (.list .nat))
    (N n rounds : V .nat)
    (initSplit : V (.prod (.list (.prod .nat (.prod .nat .nat))) (.list (.prod .nat .nat)))) :
    AlgExpr V (.list .nat) :=
  .letBind (.natIter rounds initSplit fun _ st ↦ splitRoundExpr iP st)
    (recurSplitAfterRoundsExpr fP N n)

private def recurSplitAfterPAllExpr {V : ValTy → Type}
    (iP : IntAlgProg (.prod .nat (.prod .nat .nat)) .nat) (fP : IntAlgProg .nat (.list .nat))
    (N k n : V .nat) (oneK : V (.prod .nat .nat)) (pAll : V .nat) : AlgExpr V (.list .nat) :=
  .letBind (.natLit 1) fun one ↦ .letBind (.natGcd pAll N) fun N0 ↦
  .letBind (.natEq N0 one) fun n0One ↦ .ite n0One (.letBind .nil fun emptyL ↦ .cons N emptyL)
    (.letBind (.natClog2 k) fun ck ↦ .letBind (.natAdd ck one) fun rounds ↦
     .letBind (.pair N0 oneK) fun rootItem ↦ .letBind .nil fun emptyAct ↦
     .letBind (.cons rootItem emptyAct) fun initAct ↦ .letBind .nil fun emptyLvs ↦
     .letBind (.pair initAct emptyLvs) fun initSplit ↦
     roundsIterAndAfterExpr iP fP N n rounds initSplit)

private def pAllCallAndAfterExpr {V : ValTy → Type}
    (iP : IntAlgProg (.prod .nat (.prod .nat .nat)) .nat) (fP : IntAlgProg .nat (.list .nat))
    (N k n : V .nat) (oneK : V (.prod .nat .nat)) (nOneK : V (.prod .nat (.prod .nat .nat))) :
    AlgExpr V (.list .nat) :=
  .letBind (iP.expr nOneK) (recurSplitAfterPAllExpr iP fP N k n oneK)

/-- Deterministic structured integer factorization program implementing the recursive-splitting
framework: given `intervalModProg` computing `(∏_{i=a}^b A_i) % d` on `(d, (a, b))` and
`factorProg` computing `(A_i).primeFactorsList` on `i`, outputs `N.primeFactorsList` on `(N, k)`. -/
def recurSplitIntProg (intervalModProg : IntAlgProg (.prod .nat (.prod .nat .nat)) .nat)
    (factorProg : IntAlgProg .nat (.list .nat)) : IntAlgProg (.prod .nat .nat) (.list .nat) where
  expr nk :=
    .letBind (.fst nk) fun N ↦ .letBind (.snd nk) fun k ↦
    .letBind (.natLit 0) fun zero ↦ .letBind (.natLit 1) fun one ↦
    .letBind (.natLe N one) fun leOne ↦ .ite leOne .nil
      (.letBind (.natEq k zero) fun kZero ↦ .ite kZero (.letBind .nil fun emptyL ↦ .cons N emptyL)
         (.letBind (.natSqrt N) fun n ↦ .letBind (.pair one k) fun oneK ↦
          .letBind (.pair N oneK) fun nOneK ↦
          pAllCallAndAfterExpr intervalModProg factorProg N k n oneK nOneK))

private abbrev leafCostB (N M_bits B : ℕ) : ℕ :=
  B + M_bits * (bitLen N * (4 * (bitLen N) ^ 3 + 20) + 30)

private abbrev roundCostB (N k B : ℕ) : ℕ :=
  10 + bitLen N * (2 * B + 16 * (bitLen (max N k)) ^ 3 + 36)

private abbrev sortCostB (N : ℕ) : ℕ := bitLen N * (18 + (bitLen N + 1) * (2 * bitLen N + 8))

private lemma isChain_insertAt_countLe (x : ℕ) : ∀ {xs : List ℕ}, xs.IsChain (· ≤ ·) →
    (xs.take (xs.filter (· ≤ x)).length ++ x :: xs.drop (xs.filter (· ≤ x)).length).IsChain
      (· ≤ ·)
  | [], _ => by simp
  | y :: ys, hch => by
    have hys := tail_isChain_le hch; have hy_le := head_le_of_isChain_le hch
    by_cases hyx : y ≤ x
    · simp only [List.filter_cons, decide_eq_true hyx, ↓reduceIte, List.length_cons,
        List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      have ih := isChain_insertAt_countLe x hys
      cases htake : ys.take (ys.filter (· ≤ x)).length with
      | nil => rw [htake, List.nil_append] at ih; exact List.isChain_cons_cons.mpr ⟨hyx, ih⟩
      | cons z zs =>
        rw [htake, List.cons_append] at ih
        exact List.isChain_cons_cons.mpr
          ⟨hy_le z (List.mem_of_mem_take (htake ▸ List.mem_cons_self)), ih⟩
    · have hf : (y :: ys).filter (· ≤ x) = [] := List.filter_eq_nil_iff.mpr fun w hw ↦ by
        simp only [decide_eq_true_eq]
        exact (List.mem_cons.mp hw).elim (· ▸ hyx) fun hw' hwx ↦ hyx ((hy_le w hw').trans hwx)
      rw [hf]; simp only [List.length_nil, List.take_zero, List.drop_zero, List.nil_append]
      exact List.isChain_cons_cons.mpr ⟨le_of_lt (not_le.mp hyx), hch⟩

private lemma insertSortedExpr_spec {N x : ℕ} {xs : List ℕ} (hx : x ≤ N)
    (hxs : ∀ y ∈ xs, y ≤ N) (hch : xs.IsChain (· ≤ ·)) (hlen : xs.length ≤ N) :
    ∃ out : List ℕ, out ~ x :: xs ∧ out.IsChain (· ≤ ·) ∧
      evalAndCost (insertSortedExpr (up x) (xs.map up)) (out.map up)
        (16 + (xs.length + 1) * (2 * bitLen N + 8)) := by
  obtain ⟨_, hcnt_eq, hcnt_ec⟩ := evalAndCost_listFoldl_const (xs.map up) (2 * bitLen N + 4)
    (up 0) (countLeStepExpr (up x))
    (fun pref sem ↦ sem = up ((pref.map down).filter (· ≤ x)).length) (by simp)
    fun pref y _ acc hsplit hacc ↦ by
      subst hacc
      have hy_mem : y.down ∈ xs := by
        rcases List.mem_map.mp (hsplit ▸ List.mem_append_right _ List.mem_cons_self) with
          ⟨v, hv, rfl⟩; exact hv
      have hc_le : ((pref.map down).filter (· ≤ x)).length ≤ N := by
        have h1 : ((pref.map down).filter (· ≤ x)).length ≤ pref.length := by
          simpa using List.length_filter_le (· ≤ x) (pref.map down)
        have h2 := congrArg List.length hsplit; simp at h2; omega
      have hm1 := max_le (bitLen_mono (hxs _ hy_mem)) (bitLen_mono hx)
      have hm2 := max_le (bitLen_mono hc_le) (bitLen_pos N)
      by_cases hyx : y.down ≤ x
      · refine ⟨up (((pref.map down).filter (· ≤ x)).length + 1), by simp [List.filter_append, hyx],
          by simp [countLeStepExpr, hyx], ?_⟩
        simp only [countLeStepExpr, ev_natLe, ev_natLit, bc_let, bc_natLe, bc_ite,
          bc_natLit, bc_natAdd, decide_eq_true_eq, hyx, ↓reduceIte, bitLen_one]; omega
      · refine ⟨up ((pref.map down).filter (· ≤ x)).length, by simp [List.filter_append, hyx],
          by simp [countLeStepExpr, hyx], ?_⟩
        simp only [countLeStepExpr, ev_natLe, bc_let, bc_natLe, bc_ite, bc_var,
          decide_eq_true_eq, hyx, ↓reduceIte]; omega
  simp only [List.map_map, Function.comp_def, List.map_id'] at hcnt_eq; subst hcnt_eq
  set cnt := (xs.filter (· ≤ x)).length; have hcnt_le : cnt ≤ xs.length := List.length_filter_le _ _
  let out := xs.take cnt ++ x :: xs.drop cnt
  refine ⟨out, (List.perm_middle (l₁ := xs.take cnt) (l₂ := xs.drop cnt) (a := x)).trans
    (List.Perm.cons x (by rw [List.take_append_drop])), isChain_insertAt_countLe x hch, ?_⟩
  have htail_ec : evalAndCost (t := .list .nat)
      (.letBind (.listTake (up cnt) (xs.map up)) fun lo ↦
       .letBind (.listDrop (up cnt) (xs.map up)) fun hi ↦
       .letBind (.cons (up x) hi) fun xHi ↦ .listAppend lo xHi) (out.map up) (3 * xs.length + 5) :=
    ⟨by simp [out, List.map_take, List.map_drop, List.map_append], by
      simp only [ev_listTake, ev_listDrop, ev_cons, bc_let, bc_listTake, bc_listDrop, bc_cons,
        bc_listAppend, List.length_map, List.length_take, List.length_drop, List.length_cons,
        Nat.min_eq_left hcnt_le]
      omega⟩
  refine (evalAndCost_step _ _ (evalAndCost_letBind hcnt_ec htail_ec)).mono ?_
  simp only [bc_natLit, bitLen_zero, List.length_map]; nlinarith [bitLen_pos N]

private lemma insertionSortExpr_spec {N : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, x ≤ N) (hlen : xs.length ≤ N) :
    ∃ out : List ℕ, out ~ xs ∧ out.IsChain (· ≤ ·) ∧
      evalAndCost (insertionSortExpr (xs.map up)) (out.map up)
        (2 + xs.length * (17 + (xs.length + 1) * (2 * bitLen N + 8))) := by
  obtain ⟨_, ⟨out, hout_eq, hout_perm, hout_ch⟩, hfold_ec⟩ :=
    evalAndCost_listFoldl_const (xs.map up) (16 + (xs.length + 1) * (2 * bitLen N + 8)) []
      (fun s x ↦ insertSortedExpr x s)
      (fun pref sem ↦ ∃ s : List ℕ,
        sem = s.map up ∧ s ~ (pref.map down).reverse ∧ s.IsChain (· ≤ ·))
      ⟨[], rfl, List.Perm.refl _, by simp⟩
      fun pref x _ _ hsplit ⟨s, hs_eq, hs_perm, hs_ch⟩ ↦ by
        subst hs_eq
        have hx_mem : x.down ∈ xs := by
          rcases List.mem_map.mp (hsplit ▸ List.mem_append_right _ List.mem_cons_self) with
            ⟨v, hv, rfl⟩; exact hv
        have hs_sub : ∀ y ∈ s, y ≤ N := fun y hy ↦ by
          rcases List.mem_map.mp (List.mem_reverse.mp (hs_perm.subset hy)) with ⟨u, hu, rfl⟩
          rcases List.mem_map.mp (hsplit ▸ List.mem_append_left _ hu) with ⟨w, hw, rfl⟩
          exact hxs w hw
        have hs_len : s.length ≤ xs.length := by
          have h1 : s.length = pref.length := by simpa using hs_perm.length_eq
          have h2 := congrArg List.length hsplit; simp at h2; omega
        obtain ⟨s', hs'_perm, hs'_ch, hs'_ec⟩ :=
          insertSortedExpr_spec (hxs _ hx_mem) hs_sub hs_ch (hs_len.trans hlen)
        refine ⟨s'.map up, ⟨s', rfl, ?_, hs'_ch⟩, hs'_ec.mono
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right hs_len 1)) 16)⟩
        rw [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
          List.reverse_singleton, List.singleton_append]
        exact hs'_perm.trans (List.Perm.cons x.down hs_perm)
  subst hout_eq
  simp only [List.map_map, Function.comp_def, List.map_id', List.length_map] at hout_perm hfold_ec
  refine ⟨out, hout_perm.trans (List.reverse_perm xs), hout_ch,
    (evalAndCost_step _ _ hfold_ec).mono ?_⟩
  simp only [bc_nil]; exact le_of_eq (by ring)

private lemma finishFactorsExpr_spec {N remN : ℕ} {unsFs : List ℕ}
    (hN : 2 ≤ N) (hrem_p : 1 ≤ remN) (hrem_prod : remN * unsFs.prod = N)
    (huns_pr : ∀ q ∈ unsFs, q.Prime) (hrem_pr : 1 < remN → remN.Prime) :
    evalAndCost (recurSplitFinishExpr (up remN, unsFs.map up)) (N.primeFactorsList.map up)
      (max 1 (bitLen remN) + 7 + sortCostB N) := by
  let allFs : List ℕ := if 1 < remN then remN :: unsFs else unsFs
  have hall_prod : allFs.prod = N := by
    dsimp only [allFs]; split_ifs with h1r
    · simpa [List.prod_cons] using hrem_prod
    · rw [show remN = 1 by omega, one_mul] at hrem_prod; exact hrem_prod
  have hall_pr : ∀ q ∈ allFs, q.Prime := fun q hq ↦ by
    dsimp only [allFs] at hq; split_ifs at hq with h1r
    · exact (List.mem_cons.mp hq).elim (fun e ↦ e ▸ hrem_pr h1r) (huns_pr q)
    · exact huns_pr q hq
  have hall_le_N : ∀ q ∈ allFs, q ≤ N :=
    fun q hq ↦ Nat.le_of_dvd (by omega) (hall_prod ▸ List.dvd_prod hq)
  have hall_len : allFs.length ≤ bitLen N := by
    obtain ⟨hl, _⟩ := length_and_sum_bitLen_le_log_prod (ds := allFs)
      fun q hq ↦ (hall_pr q hq).two_le
    rw [hall_prod] at hl; rw [bitLen_def]; omega
  obtain ⟨sortedFs, hSort_perm, hSort_ch, hSort_ec⟩ := insertionSortExpr_spec hall_le_N
    (hall_len.trans (bitLen_le_self_of_pos (by omega : 1 ≤ N)))
  have hsorted_eq : sortedFs = N.primeFactorsList :=
    eq_primeFactorsList_of_prod_of_prime_of_isChain (hSort_perm.prod_eq.trans hall_prod)
      (fun q hq ↦ hall_pr q (hSort_perm.subset hq)) hSort_ch
  subst hsorted_eq
  have hall_ec : evalAndCost (t := .list .nat)
      (.ite (up (decide (1 < remN))) (.cons (up remN) (unsFs.map up)) (.var (unsFs.map up)))
      (allFs.map up) 2 := by
    by_cases h1r : 1 < remN <;> [exact ⟨by simp [allFs, h1r], by simp [h1r]⟩;
      exact ⟨by simp [allFs, h1r], by simp [h1r]⟩]
  refine (evalAndCost_step _ _ (evalAndCost_step _ _ (evalAndCost_step _ _
    (evalAndCost_step _ _ (evalAndCost_letBind hall_ec hSort_ec))))).mono ?_
  simp only [ev_natLit, ev_fst, bc_natLit, bc_fst, bc_snd, bc_natLt, bitLen_one]
  have hsm : allFs.length * (17 + (allFs.length + 1) * (2 * bitLen N + 8)) ≤ sortCostB N :=
    (Nat.mul_le_mul hall_len (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hall_len 1)) 17)).trans
      (Nat.mul_le_mul_left _ (by omega))
  dsimp only [sortCostB] at hsm ⊢; linarith

private lemma stripPrimeExpr_spec {N p r₀ : ℕ} {fs₀ : List ℕ}
    (hN : 1 ≤ N) (hp : p.Prime) (hpN : p ≤ N) (hr₀_pos : 1 ≤ r₀) (hr₀_prod : r₀ * fs₀.prod = N) :
    ∃ r₁ : ℕ, ∃ fs₁ : List ℕ,
      1 ≤ r₁ ∧ r₁ ∣ r₀ ∧ r₁ * fs₁.prod = N ∧ ¬ p ∣ r₁ ∧ (∀ q ∈ fs₁, q = p ∨ q ∈ fs₀) ∧
      evalAndCost (stripPrimeExpr (up (bitLen N)) (up p) (up r₀, fs₀.map up))
        (up r₁, fs₁.map up) (1 + bitLen N * (3 * (bitLen N) ^ 3 + 12)) := by
  obtain ⟨_, ⟨r₁, fs₁, hsem, hr₁_p, hr₁_d, hr₁_m, hfs₁_m, hnd_or⟩, hec⟩ :=
    evalAndCost_natIter (bitLen N) (3 * (bitLen N) ^ 3 + 11) (up r₀, fs₀.map up)
      (fun _ cur ↦ stripPrimeStepExpr (up p) cur)
      (fun t sem ↦ ∃ r fs, sem = (up r, fs.map up) ∧ 1 ≤ r ∧ r ∣ r₀ ∧
        r * fs.prod = N ∧ (∀ q ∈ fs, q = p ∨ q ∈ fs₀) ∧ (¬ p ∣ r ∨ p ^ t * r ≤ r₀))
      ⟨r₀, fs₀, rfl, hr₀_pos, dvd_rfl, hr₀_prod, fun _ hq ↦ Or.inr hq, Or.inr (by simp)⟩
      fun t _ _ ⟨r, fs, hsem, hr_pos, hr_dvd, hr_prod, hfs_m, hpow⟩ ↦ by
        subst hsem; have hr_le : r ≤ N := Nat.le_of_dvd hN ⟨fs.prod, hr_prod.symm⟩
        have hc1 : fastIntOpCost r p ≤ (bitLen N) ^ 3 := fastIntOpCost_le_cube hr_le hpN
        have hm1 : max (bitLen (r % p)) 1 ≤ (bitLen N) ^ 3 :=
          max_le ((bitLen_mono ((Nat.mod_lt r hp.pos).le.trans hpN)).trans (bitLen_le_cube N))
            (pow_pos (bitLen_pos N) 3)
        by_cases hdiv : r % p = 0
        · have hp_r : p ∣ r := Nat.dvd_of_mod_eq_zero hdiv
          have hr'_mul : (r / p) * p = r := Nat.div_mul_cancel hp_r
          refine ⟨(up (r / p), (p :: fs).map up),
            ⟨r / p, p :: fs, rfl, Nat.div_pos (Nat.le_of_dvd hr_pos hp_r) hp.pos,
              dvd_trans ⟨p, hr'_mul.symm⟩ hr_dvd,
              by rw [List.prod_cons, ← mul_assoc, hr'_mul, hr_prod],
              fun q hq ↦ (List.mem_cons.mp hq).elim Or.inl (hfs_m q),
              Or.inr (by calc p ^ (t + 1) * (r / p) = p ^ t * ((r / p) * p) := by ring
                _ ≤ r₀ := hr'_mul.symm ▸ hpow.resolve_left (not_not.mpr hp_r))⟩,
            by simp [stripPrimeStepExpr, hdiv], ?_⟩
          simp only [stripPrimeStepExpr, ev_fst, ev_snd, ev_natLit, ev_natMod, ev_natEq,
            ev_natDiv, ev_cons, bc_let, bc_fst, bc_snd, bc_natLit, bc_natMod, bc_natEq,
            bc_ite, bc_natDiv, bc_cons, bc_pair, bitLen_zero, decide_eq_true_eq, hdiv, ↓reduceIte]
          omega
        · refine ⟨(up r, fs.map up), ⟨r, fs, rfl, hr_pos, hr_dvd, hr_prod, hfs_m,
            Or.inl fun hd ↦ hdiv (Nat.mod_eq_zero_of_dvd hd)⟩,
            by simp [stripPrimeStepExpr, hdiv], ?_⟩
          simp only [stripPrimeStepExpr, ev_fst, ev_natLit, ev_natMod, ev_natEq,
            bc_let, bc_fst, bc_snd, bc_natLit, bc_natMod, bc_natEq, bc_ite, bc_var, bitLen_zero,
            decide_eq_true_eq, hdiv, ↓reduceIte]; omega
  subst hsem
  have hnd : ¬ p ∣ r₁ := hnd_or.resolve_right fun hpow ↦ by
    have hr₀_le : r₀ ≤ N := Nat.le_of_dvd hN ⟨fs₀.prod, hr₀_prod.symm⟩
    exact not_le.mpr (Nat.lt_pow_succ_log_self (by decide) N)
      ((Nat.pow_le_pow_left hp.two_le _).trans
        ((Nat.le_mul_of_pos_right _ hr₁_p).trans (hpow.trans hr₀_le)))
  exact ⟨r₁, fs₁, hr₁_p, hr₁_d, hr₁_m, hnd, hfs₁_m, hec.mono (by ring_nf; rfl)⟩

private lemma lt_of_mem_prefix_isChain {n p : ℕ} {l r : List ℕ}
    (hch : (l ++ p :: r).IsChain (· ≤ ·)) (hex : ∃ q ∈ l, n < q) : n < p := by
  rcases hex with ⟨q, hq, hnq⟩; induction l with
  | nil => cases hq
  | cons u tl ih =>
    rw [List.cons_append] at hch
    exact (List.mem_cons.mp hq).elim (fun e ↦ lt_of_lt_of_le (e ▸ hnq)
      (head_le_of_isChain_le hch p (List.mem_append_right _ List.mem_cons_self)))
      (ih (tail_isChain_le hch))

private lemma processLeafExpr_spec {fP : IntAlgProg .nat (.list .nat)}
    {N n M_bits B r₀ d_r i_r : ℕ} {A : ℕ → ℕ} {fs₀ : List ℕ}
    (hN : 1 ≤ N) (hn : n = Nat.sqrt N) (hM : 1 ≤ M_bits) (hAi_pos : 1 ≤ A i_r)
    (hAi_bits : bitLen (A i_r) ≤ M_bits) (hf_eval : fP.evalInt i_r = (A i_r).primeFactorsList)
    (hf_cost : fP.bitCostInt i_r ≤ B) (hdr_dvd : d_r ∣ A i_r)
    (hr₀_pos : 1 ≤ r₀) (hr₀_prod : r₀ * fs₀.prod = N) (hfs₀_pr : ∀ q ∈ fs₀, q.Prime ∧ q ≤ n) :
    ∃ r₁ : ℕ, ∃ fs₁ : List ℕ,
      1 ≤ r₁ ∧ r₁ ∣ r₀ ∧ r₁ * fs₁.prod = N ∧ (∀ q ∈ fs₁, q.Prime ∧ q ≤ n) ∧
      (∀ p : ℕ, p.Prime → p ≤ n → p ∣ d_r → ¬ p ∣ r₁) ∧
      evalAndCost (processLeafExpr fP (up n) (up (bitLen N)) (up r₀, fs₀.map up) (up d_r, up i_r))
        (up r₁, fs₁.map up) (leafCostB N M_bits B) := by
  set ps := (A i_r).primeFactorsList
  have hps_pr : ∀ p ∈ ps, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactorsList hp
  have hn_le_N : n ≤ N := hn ▸ Nat.sqrt_le_self N
  obtain ⟨hps_len_log, hps_sum_log⟩ := length_and_sum_bitLen_le_log_prod (ds := ps)
    fun p hp ↦ (hps_pr p hp).two_le
  rw [Nat.prod_primeFactorsList (by omega)] at hps_len_log hps_sum_log
  have hlogA : Nat.log 2 (A i_r) < M_bits := by rw [bitLen_def] at hAi_bits; omega
  let stepW : ULift ℕ → ℕ := fun p ↦ bitLen p.down + bitLen N * (4 * (bitLen N) ^ 3 + 16) + 16
  obtain ⟨_, ⟨_, r₁, fs₁, hsem, hr₁_p, hr₁_d, hr₁_m, hfs₁_p, _, hnd_all⟩, hfold_ec⟩ :=
    evalAndCost_listFoldl (ps.map up) stepW (up false, (up r₀, fs₀.map up))
      (leafPrimeFoldStepExpr (up n) (up (bitLen N)))
      (fun pref sem ↦ ∃ stop : Bool, ∃ r fs,
        sem = (up stop, (up r, fs.map up)) ∧ 1 ≤ r ∧ r ∣ r₀ ∧ r * fs.prod = N ∧
        (∀ q ∈ fs, q.Prime ∧ q ≤ n) ∧ (stop = true → ∃ q ∈ pref.map down, n < q) ∧
        (∀ q ∈ pref.map down, q ≤ n → ¬ q ∣ r))
      ⟨false, r₀, fs₀, rfl, hr₀_pos, dvd_rfl, hr₀_prod, hfs₀_pr, by simp, by simp⟩
      fun pref pU suf _ hsplit ⟨stop, r, fs, hsem, hr_p, hr_d, hr_m, hfs_p, hstop, hnd_pref⟩ ↦ by
        subst hsem; set p := pU.down
        have hp_pr : p.Prime := hps_pr p (by
          rcases List.mem_map.mp (hsplit ▸ List.mem_append_right _ List.mem_cons_self) with
            ⟨v, hv, rfl⟩; exact hv)
        have hbN1 : 1 ≤ bitLen N := bitLen_pos N
        have hbN4 : (bitLen N) ^ 3 ≤ bitLen N * (bitLen N) ^ 3 := Nat.le_mul_of_pos_left _ hbN1
        have hmem_snoc : ∀ {q : ℕ}, q ∈ (pref ++ [pU]).map down → q ∈ pref.map down ∨ q = p :=
          fun hq ↦ by simpa [List.map_append, p] using hq
        cases stop
        · by_cases hgt : n < p
          · refine ⟨(up true, (up r, fs.map up)), ⟨true, r, fs, rfl, hr_p, hr_d, hr_m, hfs_p,
              fun _ ↦ ⟨p, by simp [List.map_append, p], hgt⟩,
              fun q hq hqn ↦ (hmem_snoc hq).elim (fun h ↦ hnd_pref q h hqn) fun _ ↦ by omega⟩,
              by simp [leafPrimeFoldStepExpr, p, hgt], ?_⟩
            simp only [leafPrimeFoldStepExpr, ev_fst, ev_snd, ev_natLt,
              bc_let, bc_fst, bc_snd, bc_ite, bc_natLt, bc_boolLit, bc_pair, Bool.false_eq_true,
              ↓reduceIte, decide_eq_true_eq, p, hgt]
            have : max (bitLen n) (bitLen pU.down) ≤ bitLen N + bitLen pU.down := by
              have := bitLen_mono hn_le_N; omega
            dsimp only [stepW]; nlinarith [pow_pos (bitLen_pos N) 3]
          · have hpn : p ≤ n := le_of_not_gt hgt; have hpN : p ≤ N := hpn.trans hn_le_N
            have hr_le : r ≤ N := Nat.le_of_dvd hN ⟨fs.prod, hr_m.symm⟩
            have hm1 := max_le (bitLen_mono hn_le_N) (bitLen_mono hpN)
            have hcm : fastIntOpCost r p ≤ (bitLen N) ^ 3 := fastIntOpCost_le_cube hr_le hpN
            have hm2 := max_le (bitLen_mono ((Nat.mod_lt r hp_pr.pos).le.trans hpN)) hbN1
            by_cases hdiv : r % p = 0
            · obtain ⟨r', fs', hr'_p, hr'_d, hr'_m, hnd_p, hfs'_m, hstrip_ec⟩ :=
                stripPrimeExpr_spec hN hp_pr hpN hr_p hr_m
              have hbr := evalAndCost_letBind hstrip_ec
                (k := fun nextRf ↦ .letBind (.boolLit false) fun bF ↦ .pair bF nextRf) ⟨rfl, le_rfl⟩
              refine ⟨(up false, (up r', fs'.map up)),
                ⟨false, r', fs', rfl, hr'_p, hr'_d.trans hr_d, hr'_m,
                  fun q hq ↦ (hfs'_m q hq).elim (fun e ↦ ⟨e ▸ hp_pr, e ▸ hpn⟩) (hfs_p q),
                  by simp, fun q hq hqn hd ↦ (hmem_snoc hq).elim
                    (fun h ↦ hnd_pref q h hqn (hd.trans hr'_d)) (fun e ↦ hnd_p (e ▸ hd))⟩,
                by simp only [leafPrimeFoldStepExpr, ev_let, ev_fst, ev_snd, ev_ite, ev_natLt,
                    ev_natLit, ev_natMod, ev_natEq, Bool.false_eq_true, ↓reduceIte,
                    decide_eq_true_eq, p, hgt, hdiv]
                   exact hbr.1, ?_⟩
              simp only [leafPrimeFoldStepExpr, ev_fst, ev_snd, ev_natLt,
                ev_natLit, ev_natMod, ev_natEq, ev_boolLit, bc_let, bc_fst, bc_snd, bc_ite,
                bc_natLt, bc_natLit, bc_natMod, bc_natEq, bc_boolLit, bc_pair,
                Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, p, hgt, hdiv, bitLen_zero,
                max_self]
              have hbc := hbr.2
              simp only [bc_let, bc_boolLit, bc_pair] at hbc
              dsimp only [stepW]; nlinarith
            · refine ⟨(up false, (up r, fs.map up)),
                ⟨false, r, fs, rfl, hr_p, hr_d, hr_m, hfs_p, by simp, fun q hq hqn hd ↦
                  (hmem_snoc hq).elim (fun h ↦ hnd_pref q h hqn hd)
                    (fun e ↦ hdiv (Nat.mod_eq_zero_of_dvd (e ▸ hd)))⟩,
                by simp [leafPrimeFoldStepExpr, p, hgt, hdiv], ?_⟩
              simp only [leafPrimeFoldStepExpr, ev_fst, ev_snd, ev_natLt,
                ev_natLit, ev_natMod, ev_natEq, bc_let, bc_fst, bc_snd, bc_ite, bc_natLt,
                bc_natLit, bc_natMod, bc_natEq, bc_var, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq, p, hgt, hdiv, bitLen_zero]
              dsimp only [stepW]; nlinarith
        · obtain ⟨q₀, hq₀_pref, hq₀_gt⟩ := hstop rfl
          have hch_all : (pref.map down ++ p :: suf.map down).IsChain (· ≤ ·) := by
            have hps_eq : ps = pref.map down ++ p :: suf.map down := by
              simpa [List.map_append, Function.comp_def, p] using congrArg (List.map down) hsplit
            exact hps_eq ▸ Nat.isChain_primeFactorsList _
          have hgt_p : n < p := lt_of_mem_prefix_isChain hch_all ⟨q₀, hq₀_pref, hq₀_gt⟩
          refine ⟨(up true, (up r, fs.map up)), ⟨true, r, fs, rfl, hr_p, hr_d, hr_m, hfs_p,
            fun _ ↦ ⟨q₀, by simp only [List.map_append]; exact List.mem_append_left _ hq₀_pref,
              hq₀_gt⟩,
            fun q hq hqn ↦ (hmem_snoc hq).elim (fun h ↦ hnd_pref q h hqn) fun _ ↦ by omega⟩,
            by simp [leafPrimeFoldStepExpr], ?_⟩
          simp only [leafPrimeFoldStepExpr, ev_fst, bc_let, bc_fst, bc_ite, bc_var,
            ↓reduceIte]
          dsimp only [stepW]; omega
  subst hsem; simp only [List.map_map, Function.comp_def, List.map_id'] at hnd_all
  have hfac_ec := evalAndCost_prog fP i_r ps B hf_eval hf_cost
  change evalAndCost (fP.expr (up i_r)) (ps.map up) B at hfac_ec
  have hsum_le : ((ps.map up).map fun x ↦ 1 + stepW x).sum ≤
      2 * M_bits + M_bits * (bitLen N * (4 * (bitLen N) ^ 3 + 16) + 17) := by
    have hmap : ((ps.map up).map fun x ↦ 1 + stepW x) =
        ps.map fun p ↦ bitLen p + (bitLen N * (4 * (bitLen N) ^ 3 + 16) + 17) := by
      rw [List.map_map]; refine List.map_congr_left fun p _ ↦ ?_
      dsimp only [Function.comp_def, stepW]; omega
    have hsum_add : ∀ l : List ℕ, ∀ K : ℕ, (l.map fun p ↦ bitLen p + K).sum =
        (l.map bitLen).sum + l.length * K := by
      intro l K; induction l with | nil => simp | cons _ _ ih => simp [ih]; ring
    rw [hmap, hsum_add]
    have := Nat.mul_le_mul_right (bitLen N * (4 * (bitLen N) ^ 3 + 16) + 17)
      (by omega : ps.length ≤ M_bits)
    omega
  refine ⟨r₁, fs₁, hr₁_p, hr₁_d, hr₁_m, hfs₁_p, fun p hp hpn hp_dr ↦
    hnd_all p ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hp, hp_dr.trans hdr_dvd⟩) hpn, ?_⟩
  refine (evalAndCost_step _ _ (evalAndCost_letBind hfac_ec (evalAndCost_step _ _
    (evalAndCost_step _ _ (evalAndCost_letBind hfold_ec ⟨rfl, le_rfl⟩))))).mono ?_
  simp only [bc_snd, bc_boolLit, bc_pair]
  dsimp only [leafCostB]
  have hroom : 2 * M_bits + M_bits * (bitLen N * (4 * (bitLen N) ^ 3 + 16) + 17) + 6 ≤
      M_bits * (bitLen N * (4 * (bitLen N) ^ 3 + 20) + 30) :=
    (by nlinarith : 2 * M_bits + M_bits * (bitLen N * (4 * (bitLen N) ^ 3 + 16) + 17) + 6 ≤
      M_bits * (bitLen N * (4 * (bitLen N) ^ 3 + 16) + 25)).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by decide)))
  linarith

private def ActItemOk (k remExp : ℕ) (A : ℕ → ℕ) (x : ℕ × (ℕ × ℕ)) : Prop :=
  2 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ k ∧
    x.2.2 - x.2.1 < 2 ^ remExp ∧ x.1 ∣ ∏ i ∈ Finset.Icc x.2.1 x.2.2, A i

private def LeafItemOk (k : ℕ) (A : ℕ → ℕ) (y : ℕ × ℕ) : Prop :=
  2 ≤ y.1 ∧ 1 ≤ y.2 ∧ y.2 ≤ k ∧ y.1 ∣ A y.2

private def SplitStateInv (N₀ k : ℕ) (A : ℕ → ℕ) (remExp : ℕ)
    (act : List (ℕ × (ℕ × ℕ))) (lvs : List (ℕ × ℕ)) : Prop :=
  (act.map Prod.fst).prod * (lvs.map Prod.fst).prod = N₀ ∧
  (∀ x ∈ act, ActItemOk k remExp A x) ∧ (∀ y ∈ lvs, LeafItemOk k A y)

private abbrev toActSem (xs : List (ℕ × (ℕ × ℕ))) :
    ValTy.Sem ℚ (.list (.prod .nat (.prod .nat .nat))) :=
  xs.map fun x ↦ (up x.1, (up x.2.1, up x.2.2))

private abbrev toLvsSem (ys : List (ℕ × ℕ)) : ValTy.Sem ℚ (.list (.prod .nat .nat)) :=
  ys.map fun y ↦ (up y.1, up y.2)

private lemma splitItemExpr_spec {iP : IntAlgProg (.prod .nat (.prod .nat .nat)) .nat}
    {N k B remExp d a b : ℕ} {A : ℕ → ℕ} {nextAct : List (ℕ × (ℕ × ℕ))} {curLvs : List (ℕ × ℕ)}
    (hitem : ActItemOk k remExp A (d, (a, b))) (hdN : d ≤ N)
    (hInt : ∀ d' a' b', 2 ≤ d' → d' ≤ N → 1 ≤ a' → a' ≤ b' → b' ≤ k →
      iP.evalInt (d', (a', b')) = (∏ i ∈ Finset.Icc a' b', A i) % d' ∧
      iP.bitCostInt (d', (a', b')) ≤ bitLen d' * B) :
    ∃ nextAct' curLvs',
      (nextAct'.map Prod.fst).prod * (curLvs'.map Prod.fst).prod =
        d * (nextAct.map Prod.fst).prod * (curLvs.map Prod.fst).prod ∧
      (∀ x ∈ nextAct', x ∈ nextAct ∨ ActItemOk k (remExp - 1) A x) ∧
      (∀ y ∈ curLvs', y ∈ curLvs ∨ LeafItemOk k A y) ∧ (remExp = 0 → nextAct' = nextAct) ∧
      evalAndCost (splitItemExpr iP (toActSem nextAct, toLvsSem curLvs) (up d, (up a, up b)))
        (toActSem nextAct', toLvsSem curLvs')
        (bitLen d * B + 16 * (bitLen (max N k)) ^ 3 + 35) := by
  obtain ⟨hd2, ha1, hab, hbk, hspan, hd_dvd⟩ := hitem
  dsimp only at hd2 ha1 hab hbk hspan hd_dvd
  let M := max N k; have hdM : d ≤ M := hdN.trans (le_max_left N k)
  have hbM : b ≤ M := hbk.trans (le_max_right N k); have haM : a ≤ M := hab.trans hbM
  have h1c : 1 ≤ (bitLen M) ^ 3 := pow_pos (bitLen_pos M) 3
  by_cases hba : b ≤ a
  · obtain rfl : a = b := le_antisymm hab hba
    refine ⟨nextAct, (d, a) :: curLvs, by simp only [List.map_cons, List.prod_cons]; ring,
      fun _ hx ↦ Or.inl hx, fun y hy ↦ (List.mem_cons.mp hy).elim
        (fun e ↦ Or.inr (e ▸ ⟨hd2, ha1, hbk, by simpa using hd_dvd⟩)) Or.inl,
      fun _ ↦ rfl, ⟨by simp [splitItemExpr, toActSem, toLvsSem], ?_⟩⟩
    simp only [splitItemExpr, ev_fst, ev_snd, ev_natLe, bc_let, bc_fst, bc_snd,
      bc_natLe, bc_ite, bc_pair, bc_cons, le_rfl, decide_true, ↓reduceIte, max_self]
    have := (bitLen_mono haM).trans (bitLen_le_cube M); dsimp only [M] at this; omega
  · have hrem_pos : 0 < remExp := by
      rcases eq_or_ne remExp 0 with rfl | _; · simp at hspan; omega
      · omega
    have hpow_eq : 2 ^ remExp = 2 * 2 ^ (remExp - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hrem_pos, pow_succ']
    set c := (a + b) / 2
    have hac : a ≤ c := by omega
    have hc1b : c + 1 ≤ b := by omega
    have hck : c ≤ k := by omega
    have hspan_l : c - a < 2 ^ (remExp - 1) := by omega
    have hspan_r : b - (c + 1) < 2 ^ (remExp - 1) := by omega
    have hp_ec := evalAndCost_prog iP (d, (a, c)) ((∏ i ∈ Finset.Icc a c, A i) % d)
      (bitLen d * B) (hInt d a c hd2 hdN ha1 hac hck).1 (hInt d a c hd2 hdN ha1 hac hck).2
    change evalAndCost (iP.expr (up d, (up a, up c)))
      (up ((∏ i ∈ Finset.Icc a c, A i) % d)) (bitLen d * B) at hp_ec
    set pModVal := (∏ i ∈ Finset.Icc a c, A i) % d; set dLo := Nat.gcd pModVal d
    have hdLo_eq : dLo = Nat.gcd (∏ i ∈ Finset.Icc a c, A i) d := gcd_mod_left _ _
    have hdLo_dvd_d : dLo ∣ d := Nat.gcd_dvd_right _ _
    have hdLo_dvd_L : dLo ∣ ∏ i ∈ Finset.Icc a c, A i := hdLo_eq ▸ Nat.gcd_dvd_left _ _
    have hdLo_pos : 1 ≤ dLo := Nat.gcd_pos_of_pos_right _ (by omega)
    have hdLo_le_d : dLo ≤ d := Nat.le_of_dvd (by omega) hdLo_dvd_d
    have hd_mul : d ∣ (∏ i ∈ Finset.Icc a c, A i) * (∏ i ∈ Finset.Icc (c + 1) b, A i) := by
      have hdisj : Disjoint (Finset.Icc a c) (Finset.Icc (c + 1) b) :=
        Finset.disjoint_iff_ne.mpr fun x hx y hy ↦ by rw [Finset.mem_Icc] at hx hy; omega
      have hun : Finset.Icc a c ∪ Finset.Icc (c + 1) b = Finset.Icc a b := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rwa [← hun, Finset.prod_union hdisj] at hd_dvd
    have hpre_cost : max (bitLen b) (bitLen a) + max (bitLen a) (bitLen b) +
        fastIntOpCost (a + b) 2 + max (bitLen c) 1 ≤ 11 * (bitLen M) ^ 3 := by
      have h1 := (max_le (bitLen_mono hbM) (bitLen_mono haM)).trans (bitLen_le_cube M)
      have h2 := (max_le (bitLen_mono haM) (bitLen_mono hbM)).trans (bitLen_le_cube M)
      have h3 : fastIntOpCost (a + b) 2 ≤ 8 * (bitLen M) ^ 3 :=
        (fastIntOpCost_le_cube (by omega : a + b ≤ 2 * M) (by omega : 2 ≤ 2 * M)).trans
          ((Nat.pow_le_pow_left (bitLen_two_mul_le M) 3).trans_eq (by ring))
      have h4 := (max_le (bitLen_mono (hck.trans (le_max_right N k)))
        (bitLen_pos M)).trans (bitLen_le_cube M)
      linarith
    have hc_gcd : fastIntOpCost pModVal d ≤ (bitLen M) ^ 3 :=
      fastIntOpCost_le_cube ((Nat.mod_lt _ (by omega)).le.trans hdM) hdM
    have hc_ddiv : fastIntOpCost d dLo ≤ (bitLen M) ^ 3 :=
      fastIntOpCost_le_cube hdM (hdLo_le_d.trans hdM)
    have hbd : bitLen d ≤ (bitLen M) ^ 3 := (bitLen_mono hdM).trans (bitLen_le_cube M)
    have hbm4 := (max_le (bitLen_mono (hdLo_le_d.trans hdM)) (bitLen_pos M)).trans
      (bitLen_le_cube M)
    have hbm5 := (max_le (bitLen_mono (hdLo_le_d.trans hdM)) (bitLen_mono hdM)).trans
      (bitLen_le_cube M)
    have stepPre : ∀ {outSem},
        evalAndCost (splitItemTailExpr (toActSem nextAct) (toLvsSem curLvs) (up d)
          (up a, up c) (up (c + 1), up b) (up pModVal)) outSem (4 * (bitLen M) ^ 3 + 16) →
        evalAndCost (splitItemExpr iP (toActSem nextAct, toLvsSem curLvs) (up d, (up a, up b)))
          outSem (bitLen d * B + 16 * (bitLen M) ^ 3 + 35) := by
      intro outSem htail
      have hcomb := evalAndCost_letBind hp_ec htail
      change evalAndCost (splitItemCallExpr iP (toActSem nextAct) (toLvsSem curLvs)
        (up d) (up a, up c) (up (c + 1), up b) (up d, (up a, up c))) outSem _ at hcomb
      refine ⟨by simp only [splitItemExpr, ev_let, ev_fst, ev_snd, ev_natLe, ev_ite, ev_natLit,
          ev_natAdd, ev_natDiv, ev_pair, decide_eq_true_eq, hba, ↓reduceIte]; exact hcomb.1, ?_⟩
      simp only [splitItemExpr, ev_fst, ev_snd, ev_natLe, ev_natLit, ev_natAdd,
        ev_natDiv, ev_pair, bc_let, bc_fst, bc_snd, bc_natLe, bc_ite, bc_natLit, bc_natAdd,
        bc_natDiv, bc_pair, decide_eq_true_eq, hba, ↓reduceIte, bitLen_one]
      have hc := hcomb.2; have hb2 : bitLen 2 = 2 := by decide
      change _ ≤ _ at hc; linarith
    by_cases hd1 : dLo = 1
    · have hcop : Nat.Coprime (∏ i ∈ Finset.Icc a c, A i) d := hdLo_eq.symm.trans hd1
      refine ⟨(d, (c + 1, b)) :: nextAct, curLvs, by simp only [List.map_cons, List.prod_cons],
        fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ Or.inr (e ▸ ⟨hd2, Nat.succ_pos c, hc1b,
          hbk, hspan_r, hcop.symm.dvd_of_dvd_mul_left hd_mul⟩)) Or.inl,
        fun _ hy ↦ Or.inl hy, fun hr0 ↦ absurd hr0 hrem_pos.ne', stepPre ?_⟩
      refine ⟨by simp [splitItemTailExpr, show Nat.gcd pModVal d = dLo from rfl, hd1, toActSem], ?_⟩
      simp only [splitItemTailExpr, ev_natLit, ev_natGcd, ev_natEq, bc_let,
        bc_natLit, bc_natGcd, bc_natEq, bc_ite, bc_pair, bc_cons,
        show Nat.gcd pModVal d = dLo from rfl, decide_eq_true_eq, hd1, ↓reduceIte, bitLen_one,
        max_self]; linarith
    · by_cases hdd : dLo = d
      · have hd_ne1 : d ≠ 1 := by omega
        refine ⟨(d, (a, c)) :: nextAct, curLvs, by simp only [List.map_cons, List.prod_cons],
          fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ Or.inr (e ▸ ⟨hd2, ha1, hac, hck, hspan_l,
            hdd ▸ hdLo_dvd_L⟩)) Or.inl,
          fun _ hy ↦ Or.inl hy, fun hr0 ↦ absurd hr0 hrem_pos.ne', stepPre ?_⟩
        refine ⟨by simp [splitItemTailExpr, show Nat.gcd pModVal d = dLo from rfl, hdd, hd_ne1,
          toActSem], ?_⟩
        simp only [splitItemTailExpr, ev_natLit, ev_natGcd, ev_natEq, bc_let,
          bc_natLit, bc_natGcd, bc_natEq, bc_ite, bc_pair, bc_cons,
          show Nat.gcd pModVal d = dLo from rfl, decide_eq_true_eq, ↓reduceIte, bitLen_one, hdd,
          hd_ne1, max_self]
        have hbd1 : max (bitLen d) 1 ≤ (bitLen M) ^ 3 := max_le hbd h1c; linarith
      · have hdLo2 : 2 ≤ dLo := Nat.lt_of_le_of_ne hdLo_pos (Ne.symm hd1)
        set dHi := d / dLo; have hd_eq : dLo * dHi = d := Nat.mul_div_cancel' hdLo_dvd_d
        have hdHi2 : 2 ≤ dHi := by
          rcases dHi with _ | _ | n
          · rw [mul_zero] at hd_eq; omega
          · simp only [zero_add, mul_one] at hd_eq; exact absurd hd_eq hdd
          · exact Nat.le_add_left 2 n
        have hdHi_R : dHi ∣ ∏ i ∈ Finset.Icc (c + 1) b, A i := by
          rw [show dHi = d / Nat.gcd (∏ i ∈ Finset.Icc a c, A i) d from congrArg (d / ·) hdLo_eq]
          exact dvd_div_gcd_of_dvd_mul (by omega) hd_mul
        refine ⟨(dLo, (a, c)) :: (dHi, (c + 1, b)) :: nextAct, curLvs,
          by simp only [List.map_cons, List.prod_cons]; rw [← mul_assoc dLo dHi, hd_eq],
          fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ Or.inr (e ▸ ⟨hdLo2, ha1, hac, hck,
            hspan_l, hdLo_dvd_L⟩)) fun hx1 ↦ (List.mem_cons.mp hx1).elim
              (fun e ↦ Or.inr (e ▸ ⟨hdHi2, Nat.succ_pos c, hc1b, hbk, hspan_r, hdHi_R⟩)) Or.inl,
          fun _ hy ↦ Or.inl hy, fun hr0 ↦ absurd hr0 hrem_pos.ne', stepPre ?_⟩
        refine ⟨by simp [splitItemTailExpr, show Nat.gcd pModVal d = dLo from rfl,
          show d / dLo = dHi from rfl, hd1, hdd, toActSem], ?_⟩
        simp only [splitItemTailExpr, ev_natLit, ev_natGcd, ev_natEq, ev_natDiv,
          bc_let, bc_natLit, bc_natGcd, bc_natEq, bc_ite, bc_natDiv, bc_pair, bc_cons,
          show Nat.gcd pModVal d = dLo from rfl, decide_eq_true_eq, hd1, hdd, ↓reduceIte,
          bitLen_one]; linarith

private lemma splitRoundExpr_spec {iP : IntAlgProg (.prod .nat (.prod .nat .nat)) .nat}
    {N N₀ k B remExp : ℕ} {A : ℕ → ℕ} (hN₀_le : N₀ ≤ N) (hN₀_ge : 2 ≤ N₀)
    (hInt : ∀ d a b, 2 ≤ d → d ≤ N → 1 ≤ a → a ≤ b → b ≤ k →
      iP.evalInt (d, (a, b)) = (∏ i ∈ Finset.Icc a b, A i) % d ∧
      iP.bitCostInt (d, (a, b)) ≤ bitLen d * B)
    {act : List (ℕ × (ℕ × ℕ))} {lvs : List (ℕ × ℕ)} (hInv : SplitStateInv N₀ k A remExp act lvs) :
    ∃ act' lvs', SplitStateInv N₀ k A (remExp - 1) act' lvs' ∧ (remExp = 0 → act' = []) ∧
      evalAndCost (splitRoundExpr iP (toActSem act, toLvsSem lvs))
        (toActSem act', toLvsSem lvs') (roundCostB N k B) := by
  obtain ⟨hprod_init, hact_inv, hlvs_inv⟩ := hInv
  let itemW : ValTy.Sem ℚ (.prod .nat (.prod .nat .nat)) → ℕ :=
    fun it ↦ bitLen it.1.down * B + 16 * (bitLen (max N k)) ^ 3 + 35
  obtain ⟨_, ⟨act', lvs', hsem, hp_f, hact', hlvs', hr1'⟩, hfold_ec⟩ :=
    evalAndCost_listFoldl (toActSem act) itemW ([], toLvsSem lvs) (splitItemExpr iP)
      (fun pref sem ↦ ∃ nextAct curLvs, sem = (toActSem nextAct, toLvsSem curLvs) ∧
        (nextAct.map Prod.fst).prod * (curLvs.map Prod.fst).prod =
          ((pref.map fun u ↦ u.1.down)).prod * (lvs.map Prod.fst).prod ∧
        (∀ x ∈ nextAct, ActItemOk k (remExp - 1) A x) ∧
        (∀ y ∈ curLvs, LeafItemOk k A y) ∧ (remExp = 0 → nextAct = []))
      ⟨[], lvs, rfl, by simp, by simp, hlvs_inv, fun _ ↦ rfl⟩
      fun pref it _ _ hsplit ⟨nA, cL, hsem, hp_acc, hnA, hcL, hr1⟩ ↦ by
        subst hsem
        have hit_mem : (it.1.down, (it.2.1.down, it.2.2.down)) ∈ act := by
          rcases List.mem_map.mp (hsplit ▸ List.mem_append_right _ List.mem_cons_self) with
            ⟨x, hx, rfl⟩; exact hx
        have hdN : it.1.down ≤ N := (Nat.le_of_dvd (by omega)
          (hprod_init ▸ (List.dvd_prod (List.mem_map_of_mem hit_mem)).trans
            (dvd_mul_right _ _))).trans hN₀_le
        obtain ⟨nA', cL', hp', hnA', hcL', hr1', hec⟩ :=
          splitItemExpr_spec (nextAct := nA) (curLvs := cL) (hact_inv _ hit_mem) hdN hInt
        refine ⟨(toActSem nA', toLvsSem cL'), ⟨nA', cL', rfl, ?_,
          fun x hx ↦ (hnA' x hx).elim (hnA x) id, fun y hy ↦ (hcL' y hy).elim (hcL y) id,
          fun h ↦ (hr1' h).trans (hr1 h)⟩, hec⟩
        rw [hp', List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, mul_assoc, hp_acc]; ring
  subst hsem
  have hp_map : ((toActSem act).map fun u ↦ u.1.down) = act.map Prod.fst := by
    simp [toActSem, List.map_map, Function.comp_def]
  rw [hp_map, hprod_init] at hp_f
  obtain ⟨hlen_act, hsum_act⟩ := length_and_sum_bitLen_le_log_prod (ds := act.map Prod.fst)
    fun d hd ↦ by rcases List.mem_map.mp hd with ⟨x, hx, rfl⟩; exact (hact_inv x hx).1
  have hprod_le_N : (act.map Prod.fst).prod ≤ N :=
    (Nat.le_of_dvd (by omega) ⟨(lvs.map Prod.fst).prod, hprod_init.symm⟩).trans hN₀_le
  have hlog_le : Nat.log 2 (act.map Prod.fst).prod < bitLen N := by
    have := Nat.log_mono_right (b := 2) hprod_le_N; rw [bitLen_def]; omega
  have hact_len : act.length ≤ bitLen N := by simp at hlen_act; omega
  have hsum_w : ((toActSem act).map fun x ↦ 1 + itemW x).sum ≤
      bitLen N * (2 * B + 16 * (bitLen (max N k)) ^ 3 + 36) := by
    have hmap : ((toActSem act).map fun x ↦ 1 + itemW x) =
        (act.map Prod.fst).map fun d ↦ bitLen d * B + (16 * (bitLen (max N k)) ^ 3 + 36) := by
      rw [toActSem, List.map_map, List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_; dsimp only [Function.comp_def, itemW]; omega
    have hsum_lin : ∀ ds : List ℕ, ∀ K : ℕ, (ds.map fun d ↦ bitLen d * B + K).sum =
        (ds.map bitLen).sum * B + ds.length * K := by
      intro ds K; induction ds with | nil => simp | cons _ _ ih => simp [ih]; ring
    rw [hmap, hsum_lin, List.length_map]
    exact (Nat.add_le_add (Nat.mul_le_mul_right B (by omega : (act.map Prod.fst |>.map bitLen).sum
      ≤ 2 * bitLen N)) (Nat.mul_le_mul_right _ hact_len)).trans_eq (by ring)
  refine ⟨act', lvs', ⟨hp_f, hact', hlvs'⟩, hr1', by simpa [splitRoundExpr] using hfold_ec.1, ?_⟩
  simp only [splitRoundExpr, ev_fst, ev_snd, ev_nil, ev_pair, bc_let, bc_fst, bc_snd,
    bc_nil, bc_pair, roundCostB]
  have hc := hfold_ec.2; linarith

/-- Explicit parametric correctness and bit-cost theorem for `recurSplitIntProg`: if every
`m ∈ [1, ⌊√N⌋]` divides `∏_{i=1}^k A_i`, `intervalModProg(d, (a, b))` computes `(∏_{i=a}^b A_i) % d`
in bit cost `≤ bitLen d * B`, and `factorProg(i)` computes `(A_i).primeFactorsList` in bit cost
`≤ B` with `1 ≤ A_i` and `bitLen (A_i) ≤ M_bits`, then `recurSplitIntProg` outputs
`N.primeFactorsList` deterministically. -/
theorem recur_split_int (intervalModProg : IntAlgProg (.prod .nat (.prod .nat .nat)) .nat)
    (factorProg : IntAlgProg .nat (.list .nat)) (A : ℕ → ℕ) {N k M_bits B : ℕ}
    (hN : 2 ≤ N) (hM : 1 ≤ M_bits)
    (hDiv : ∀ m : ℕ, 1 ≤ m → m ≤ Nat.sqrt N → m ∣ ∏ i ∈ Finset.Icc 1 k, A i)
    (hA_bounds : ∀ i ∈ Finset.Icc 1 k, 1 ≤ A i ∧ bitLen (A i) ≤ M_bits)
    (hInt : ∀ d a b : ℕ, 2 ≤ d → d ≤ N → 1 ≤ a → a ≤ b → b ≤ k →
      intervalModProg.evalInt (d, (a, b)) = (∏ i ∈ Finset.Icc a b, A i) % d ∧
      intervalModProg.bitCostInt (d, (a, b)) ≤ bitLen d * B)
    (hFac : ∀ i ∈ Finset.Icc 1 k,
      factorProg.evalInt i = (A i).primeFactorsList ∧ factorProg.bitCostInt i ≤ B) :
    (recurSplitIntProg intervalModProg factorProg).evalInt (N, k) = N.primeFactorsList ∧
    (recurSplitIntProg intervalModProg factorProg).bitCostInt (N, k) ≤
      160 * (Nat.clog 2 k + 2) * (B + 1) * (bitLen (max N k)) ^ 4 +
      160 * (B + M_bits + 1) * (bitLen N) ^ 5 := by
  apply prog_of_evalAndCost
  rw [Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
    Computability.AlgType.toSem_nat, Computability.AlgType.toSem_list,
    Computability.listMapEquiv_apply]
  change evalAndCost ((recurSplitIntProg intervalModProg factorProg).expr (up N, up k))
    (N.primeFactorsList.map up) _
  suffices hraw : evalAndCost
      ((recurSplitIntProg intervalModProg factorProg).expr (up N, up k))
      (N.primeFactorsList.map up)
      ((Nat.clog 2 k + 2) * bitLen N * (2 * B + 20 * (bitLen (max N k)) ^ 3 + 50) +
        bitLen N * (leafCostB N M_bits B + 1) + sortCostB N + 60) by
    refine hraw.mono ?_
    rw [add_assoc, add_assoc]
    set L := bitLen (max N k); set bN := bitLen N
    have hbN1 : 1 ≤ bN := bitLen_pos N; have hbNL : bN ≤ L := bitLen_mono (le_max_left N k)
    have hL1 : 1 ≤ L ^ 3 := one_le_pow₀ (hbN1.trans hbNL)
    have hbN2 : 1 ≤ bN ^ 2 := one_le_pow₀ hbN1; have hbN3 : 1 ≤ bN ^ 3 := one_le_pow₀ hbN1
    have hbN4 : 1 ≤ bN ^ 4 := one_le_pow₀ hbN1
    have ht1 : (Nat.clog 2 k + 2) * bN * (2 * B + 20 * L ^ 3 + 50) ≤
        160 * (Nat.clog 2 k + 2) * (B + 1) * L ^ 4 := by
      have h2B : 2 * B + 20 * L ^ 3 + 50 ≤ 160 * (B + 1) * L ^ 3 := calc
        2 * B + 20 * L ^ 3 + 50 ≤ 2 * B + 70 * L ^ 3 := by omega
        _ ≤ 2 * (B + 1) * L ^ 3 + 70 * (B + 1) * L ^ 3 :=
            Nat.add_le_add
              ((Nat.le_mul_of_pos_right (2 * B) hL1).trans
                (Nat.mul_le_mul_right (L ^ 3) (by omega : 2 * B ≤ 2 * (B + 1))))
              (Nat.mul_le_mul_right (L ^ 3) (by omega : 70 ≤ 70 * (B + 1)))
        _ = 72 * (B + 1) * L ^ 3 := by ring
        _ ≤ 160 * (B + 1) * L ^ 3 :=
            Nat.mul_le_mul_right (L ^ 3) (Nat.mul_le_mul_right (B + 1) (by decide))
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbNL) h2B).trans_eq (by ring)
    have ht2 : bN * (leafCostB N M_bits B + 1) + sortCostB N + 60 ≤
        160 * (B + M_bits + 1) * bN ^ 5 := by
      dsimp only [leafCostB, sortCostB]
      have h1 : bN * (4 * bN ^ 3 + 20) + 30 ≤ 54 * bN ^ 4 := by
        have : bN * (4 * bN ^ 3 + 20) + 30 = 4 * bN ^ 4 + 20 * bN + 30 := by ring
        have ha : bN ≤ bN ^ 4 := le_self_pow₀ hbN1 (by decide)
        have hb : 1 ≤ bN ^ 4 := hbN4
        omega
      have h2 : bN * (B + M_bits * (bN * (4 * bN ^ 3 + 20) + 30) + 1) ≤
          54 * (B + M_bits + 1) * bN ^ 5 := by
        have hstep : B + M_bits * (bN * (4 * bN ^ 3 + 20) + 30) + 1 ≤
            (B + M_bits + 1) * (54 * bN ^ 4) := calc
          B + M_bits * (bN * (4 * bN ^ 3 + 20) + 30) + 1
              ≤ B + M_bits * (54 * bN ^ 4) + 1 :=
                Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) B) 1
          _ ≤ B * (54 * bN ^ 4) + M_bits * (54 * bN ^ 4) + 1 * (54 * bN ^ 4) := by
                have hb4p : 1 ≤ 54 * bN ^ 4 := Nat.mul_pos (by decide) hbN4
                exact Nat.add_le_add (Nat.add_le_add_right (Nat.le_mul_of_pos_right B hb4p) _)
                  (by simpa using hb4p)
          _ = (B + M_bits + 1) * (54 * bN ^ 4) := by ring
        exact (Nat.mul_le_mul_left bN hstep).trans_eq (by ring)
      have h3 : bN * (18 + (bN + 1) * (2 * bN + 8)) + 60 ≤
          98 * (B + M_bits + 1) * bN ^ 5 := by
        have hb35 : bN ^ 3 ≤ bN ^ 5 := Nat.pow_le_pow_right hbN1 (by decide)
        have hb25 : bN ^ 2 ≤ bN ^ 5 := Nat.pow_le_pow_right hbN1 (by decide)
        have hb15 : bN ≤ bN ^ 5 := le_self_pow₀ hbN1 (by decide)
        have h5p : 1 ≤ bN ^ 5 := one_le_pow₀ hbN1
        have h3a : bN * (18 + (bN + 1) * (2 * bN + 8)) + 60 ≤ 98 * bN ^ 5 := by
          have heq : bN * (18 + (bN + 1) * (2 * bN + 8)) + 60 =
              2 * bN ^ 3 + 10 * bN ^ 2 + 26 * bN + 60 := by ring
          omega
        have h3b : 98 * bN ^ 5 ≤ 98 * (B + M_bits + 1) * bN ^ 5 :=
          Nat.mul_le_mul_right (bN ^ 5)
            (Nat.le_mul_of_pos_right 98 (by omega : 0 < B + M_bits + 1))
        exact h3a.trans h3b
      rw [add_assoc]
      calc bN * (B + M_bits * (bN * (4 * bN ^ 3 + 20) + 30) + 1) +
              (bN * (18 + (bN + 1) * (2 * bN + 8)) + 60)
          ≤ 54 * (B + M_bits + 1) * bN ^ 5 + 98 * (B + M_bits + 1) * bN ^ 5 :=
            Nat.add_le_add h2 h3
        _ ≤ 160 * (B + M_bits + 1) * bN ^ 5 := by
            have := Nat.mul_le_mul_right ((B + M_bits + 1) * bN ^ 5) (by decide : 54 + 98 ≤ 160)
            linarith
    exact Nat.add_le_add ht1 ht2
  have hN_not_le1 : ¬ N ≤ 1 := by omega
  let M := max N k; have hNM : N ≤ M := le_max_left N k; have hkM : k ≤ M := le_max_right N k
  have hmN1 : max (bitLen N) 1 ≤ (bitLen M) ^ 3 :=
    (max_le (bitLen_mono hNM) (bitLen_pos M)).trans (bitLen_le_cube M)
  rcases eq_or_ne k 0 with rfl | hk0
  · have hpr : N.Prime := prime_of_two_le_of_forall_prime_le_sqrt_not_dvd hN fun p hp hps _ ↦
      hp.not_dvd_one (by simpa using hDiv p hp.pos hps)
    refine ⟨by simp [recurSplitIntProg, hN_not_le1, Nat.primeFactorsList_prime hpr], ?_⟩
    simp only [recurSplitIntProg, ev_fst, ev_snd, ev_natLit, ev_natLe, ev_natEq,
      bc_let, bc_fst, bc_snd, bc_natLit, bc_natLe, bc_ite, bc_natEq, bc_nil, bc_cons,
      decide_eq_true_eq, hN_not_le1, ↓reduceIte, bitLen_zero, bitLen_one, max_self]
    have hM_le : (bitLen M) ^ 3 ≤
        (Nat.clog 2 0 + 2) * bitLen N * (2 * B + 20 * (bitLen (max N 0)) ^ 3 + 50) := by
      dsimp only [M]
      calc (bitLen (max N 0)) ^ 3 ≤ 1 * 1 * (2 * B + 20 * (bitLen (max N 0)) ^ 3 + 50) := by
            simp; omega
        _ ≤ (Nat.clog 2 0 + 2) * bitLen N * (2 * B + 20 * (bitLen (max N 0)) ^ 3 + 50) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (bitLen_pos N)) le_rfl
    omega
  · have hk1 : 1 ≤ k := by omega
    have hpAll_ec := evalAndCost_prog intervalModProg (N, (1, k)) ((∏ i ∈ Finset.Icc 1 k, A i) % N)
      (bitLen N * B) (hInt N 1 k hN le_rfl le_rfl hk1 le_rfl).1
      (hInt N 1 k hN le_rfl le_rfl hk1 le_rfl).2
    change evalAndCost (intervalModProg.expr (up N, (up 1, up k)))
      (up ((∏ i ∈ Finset.Icc 1 k, A i) % N)) (bitLen N * B) at hpAll_ec
    set pAllVal := (∏ i ∈ Finset.Icc 1 k, A i) % N; set N₀ := Nat.gcd pAllVal N
    have hN₀_eq : N₀ = Nat.gcd (∏ i ∈ Finset.Icc 1 k, A i) N := gcd_mod_left _ _
    have hN₀_le : N₀ ≤ N := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    have hc_sq : fastIntOpCost N N ≤ (bitLen M) ^ 3 := fastIntOpCost_le_cube hNM hNM
    have hc_g0 : fastIntOpCost pAllVal N ≤ (bitLen M) ^ 3 :=
      fastIntOpCost_le_cube ((Nat.mod_lt _ (by omega)).le.trans hNM) hNM
    have hmk1 := (max_le (bitLen_mono hkM) (bitLen_pos M)).trans (bitLen_le_cube M)
    have hm_n0 := (max_le (bitLen_mono (hN₀_le.trans hNM)) (bitLen_pos M)).trans (bitLen_le_cube M)
    have hAfterPAll : evalAndCost
        (recurSplitAfterPAllExpr intervalModProg factorProg (up N) (up k) (up (Nat.sqrt N))
          (up 1, up k) (up pAllVal)) (N.primeFactorsList.map up)
        (10 * (bitLen M) ^ 3 + 20 + (Nat.clog 2 k + 1) * (1 + roundCostB N k B) +
          bitLen N * (leafCostB N M_bits B + 1) + sortCostB N + 15) := by
      by_cases hN₀_one : N₀ = 1
      · have hpr : N.Prime := prime_of_two_le_of_forall_prime_le_sqrt_not_dvd hN fun p hp hps hpN ↦
          hp.not_dvd_one (hN₀_one ▸ hN₀_eq ▸ Nat.dvd_gcd (hDiv p hp.pos hps) hpN)
        refine ⟨by simp [recurSplitAfterPAllExpr, show Nat.gcd pAllVal N = N₀ from rfl, hN₀_one,
          Nat.primeFactorsList_prime hpr], ?_⟩
        simp only [recurSplitAfterPAllExpr, ev_natLit, ev_natGcd, ev_natEq, bc_let,
          bc_natLit, bc_natGcd, bc_natEq, bc_ite, bc_nil, bc_cons,
          show Nat.gcd pAllVal N = N₀ from rfl, decide_eq_true_eq, hN₀_one, ↓reduceIte, bitLen_one]
        omega
      · have hN₀_ge2 : 2 ≤ N₀ := by
          have := Nat.gcd_pos_of_pos_right pAllVal (by omega : 0 < N); omega
        set K := Nat.clog 2 k
        have hk_le_pow : k - 1 < 2 ^ K := by
          have h := Nat.le_pow_clog (by decide : 1 < 2) k; change k ≤ 2 ^ K at h; omega
        obtain ⟨_, ⟨actF, lvsF, hsemS, ⟨hprodF, _, hlvsF_inv⟩, hactF_nil⟩, hSplit_ec⟩ :=
          evalAndCost_natIter (K + 1) (roundCostB N k B) (toActSem [(N₀, (1, k))], toLvsSem [])
            (fun _ st ↦ splitRoundExpr intervalModProg st)
            (fun t sem ↦ ∃ act lvs, sem = (toActSem act, toLvsSem lvs) ∧
              SplitStateInv N₀ k A (K - t) act lvs ∧ (K < t → act = []))
            ⟨[(N₀, (1, k))], [], rfl, ⟨by simp, fun x hx ↦ by
              simp only [List.mem_singleton] at hx; subst hx
              exact ⟨hN₀_ge2, le_rfl, hk1, le_rfl, by simpa using hk_le_pow,
                hN₀_eq ▸ Nat.gcd_dvd_left _ _⟩, by simp⟩, fun _ ↦ by omega⟩
            fun t _ _ ⟨act, lvs, hsem, hinv, _⟩ ↦ by
              subst hsem
              obtain ⟨act', lvs', hinv', hr0, hec⟩ := splitRoundExpr_spec hN₀_le hN₀_ge2 hInt hinv
              rw [Nat.sub_sub] at hinv'
              exact ⟨(toActSem act', toLvsSem lvs'), ⟨act', lvs', rfl, hinv',
                fun _ ↦ hr0 (by omega)⟩, hec⟩
        subst hsemS; rw [hactF_nil (Nat.lt_succ_self K)] at hprodF
        simp only [List.map_nil, List.prod_nil, one_mul] at hprodF
        have hlvsF_len : lvsF.length ≤ bitLen N := by
          obtain ⟨hl, _⟩ := length_and_sum_bitLen_le_log_prod (ds := lvsF.map Prod.fst)
            fun d hd ↦ by rcases List.mem_map.mp hd with ⟨y, hy, rfl⟩; exact (hlvsF_inv y hy).1
          have := Nat.log_mono_right (b := 2) (hprodF ▸ hN₀_le)
          simp only [List.length_map] at hl; rw [bitLen_def]; omega
        obtain ⟨_, ⟨remN, unsFs, hsemL, hrem_p, hrem_prod, huns_pr, hnd_lvs⟩, hLeaves_ec⟩ :=
          evalAndCost_listFoldl_const (toLvsSem lvsF) (leafCostB N M_bits B)
            (up N, ([] : List (ULift ℕ)))
            (processLeafExpr factorProg (up (Nat.sqrt N)) (up (bitLen N)))
            (fun pref sem ↦ ∃ r fs, sem = (up r, fs.map up) ∧
              1 ≤ r ∧ r * fs.prod = N ∧ (∀ q ∈ fs, q.Prime ∧ q ≤ Nat.sqrt N) ∧
              (∀ y ∈ pref.map (fun u ↦ (u.1.down, u.2.down)),
                ∀ p : ℕ, p.Prime → p ≤ Nat.sqrt N → p ∣ y.1 → ¬ p ∣ r))
            ⟨N, [], rfl, by omega, by simp, by simp, by simp⟩
            fun pref lf _ _ hsplit ⟨r, fs, hsemL, hr_p, hr_m, hfs_p, hnd_pref⟩ ↦ by
              subst hsemL
              have hlf_mem : (lf.1.down, lf.2.down) ∈ lvsF := by
                rcases List.mem_map.mp (hsplit ▸ List.mem_append_right _ List.mem_cons_self) with
                  ⟨y, hy, rfl⟩; exact hy
              obtain ⟨_, hi1, hik, hdr_dvd⟩ := hlvsF_inv _ hlf_mem
              have himem : lf.2.down ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hi1, hik⟩
              obtain ⟨r', fs', hr'_p, hr'_d, hr'_m, hfs'_p, hnd1, hec⟩ :=
                processLeafExpr_spec (by omega) rfl hM (hA_bounds _ himem).1 (hA_bounds _ himem).2
                  (hFac _ himem).1 (hFac _ himem).2 hdr_dvd hr_p hr_m hfs_p
              refine ⟨(up r', fs'.map up), ⟨r', fs', rfl, hr'_p, hr'_m, hfs'_p,
                fun y hy p hp hpn hpy hd ↦ by
                  simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
                    List.mem_singleton] at hy
                  exact hy.elim (fun h ↦ hnd_pref y h p hp hpn hpy (hd.trans hr'_d))
                    fun e ↦ hnd1 p hp hpn (e ▸ hpy) hd⟩, hec⟩
        subst hsemL
        have hmap_lvs : (toLvsSem lvsF).map (fun u ↦ (u.1.down, u.2.down)) = lvsF := by
          simp [toLvsSem, List.map_map, Function.comp_def]
        rw [hmap_lvs] at hnd_lvs
        have hFin_ec : evalAndCost (recurSplitFinishExpr (up remN, unsFs.map up))
            (N.primeFactorsList.map up) (max 1 (bitLen remN) + 7 + sortCostB N) :=
          finishFactorsExpr_spec hN hrem_p hrem_prod (fun q hq ↦ (huns_pr q hq).1) fun h1r ↦
            prime_of_two_le_of_forall_prime_le_sqrt_not_dvd (by omega) fun p hp hps hp_r ↦ by
              have hpn : p ≤ Nat.sqrt N := hps.trans (Nat.sqrt_le_sqrt
                (Nat.le_of_dvd (by omega) ⟨unsFs.prod, hrem_prod.symm⟩))
              have hp_N₀ : p ∣ (lvsF.map Prod.fst).prod := hprodF.symm ▸ hN₀_eq ▸
                Nat.dvd_gcd (hDiv p hp.pos hpn) (hp_r.trans ⟨unsFs.prod, hrem_prod.symm⟩)
              have hex : ∀ xs : List (ℕ × ℕ), p ∣ (xs.map Prod.fst).prod → ∃ y ∈ xs, p ∣ y.1 := by
                intro xs hxs; induction xs with
                | nil => exact absurd (by simpa using hxs) hp.not_dvd_one
                | cons y tl ih =>
                  simp only [List.map_cons, List.prod_cons] at hxs
                  exact (hp.dvd_mul.mp hxs).elim (⟨y, List.mem_cons_self, ·⟩)
                    fun h ↦ let ⟨z, hz, hpz⟩ := ih h; ⟨z, List.mem_cons_of_mem y hz, hpz⟩
              obtain ⟨y, hy, hpy⟩ := hex lvsF hp_N₀; exact hnd_lvs y hy p hp hpn hpy hp_r
        have hAfterRounds_ec : evalAndCost
            (recurSplitAfterRoundsExpr factorProg (up N) (up (Nat.sqrt N))
              (toActSem actF, toLvsSem lvsF)) (N.primeFactorsList.map up)
            (2 * (bitLen M) ^ 3 + max 1 (bitLen remN) + 14 +
              bitLen N * (leafCostB N M_bits B + 1) + sortCostB N) := by
          have h2 := evalAndCost_letBind hLeaves_ec hFin_ec
          change evalAndCost (leavesFoldAndFinishExpr factorProg (up (Nat.sqrt N))
            (up (Nat.log 2 N + 1)) (toLvsSem lvsF) (up N, [])) (N.primeFactorsList.map up) _ at h2
          refine ⟨by simp only [recurSplitAfterRoundsExpr, ev_let, ev_natLit, ev_snd, ev_natLog2,
              ev_natAdd, ev_nil, ev_pair]; exact h2.1, ?_⟩
          simp only [recurSplitAfterRoundsExpr, ev_natLit, ev_snd, ev_natLog2, ev_natAdd,
            ev_nil, ev_pair, bc_let, bc_natLit, bc_snd, bc_natLog2, bc_natAdd, bc_nil, bc_pair,
            bitLen_one]
          have hc2 := h2.2; change bitCostExpr _ _ (leavesFoldAndFinishExpr _ _ _ _ _) ≤ _ at hc2
          simp only [List.length_map] at hc2
          have hm_ln : max (bitLen (Nat.log 2 N)) 1 ≤ (bitLen M) ^ 3 :=
            (max_le (bitLen_mono ((Nat.log_le_self 2 N).trans hNM)) (bitLen_pos M)).trans
              (bitLen_le_cube M)
          have hlvs_mul : lvsF.length * (1 + leafCostB N M_bits B) ≤
              bitLen N * (leafCostB N M_bits B + 1) :=
            (Nat.mul_le_mul_right _ hlvsF_len).trans_eq (by ring)
          linarith
        have h3 := evalAndCost_letBind hSplit_ec hAfterRounds_ec
        change evalAndCost (roundsIterAndAfterExpr intervalModProg factorProg (up N)
          (up (Nat.sqrt N)) (up (Nat.clog 2 k + 1)) ([(up N₀, (up 1, up k))], []))
          (N.primeFactorsList.map up) _ at h3
        refine ⟨by simp only [recurSplitAfterPAllExpr, ev_let, ev_natLit, ev_natGcd, ev_natEq,
            ev_ite, ev_natClog2, ev_natAdd, ev_pair, ev_nil, ev_cons,
            show Nat.gcd pAllVal N = N₀ from rfl, decide_eq_true_eq, hN₀_one, ↓reduceIte]
                   exact h3.1, ?_⟩
        simp only [recurSplitAfterPAllExpr, ev_natLit, ev_natGcd, ev_natEq,
          ev_natClog2, ev_natAdd, ev_pair, ev_nil, ev_cons, bc_let, bc_natLit, bc_natGcd,
          bc_natEq, bc_ite, bc_natClog2, bc_natAdd, bc_pair, bc_nil, bc_cons,
          show Nat.gcd pAllVal N = N₀ from rfl, decide_eq_true_eq, hN₀_one, ↓reduceIte, bitLen_one]
        have hc3 := h3.2; change bitCostExpr _ _ (roundsIterAndAfterExpr _ _ _ _ _ _) ≤ _ at hc3
        have hc_cl : fastIntOpCost k k ≤ (bitLen M) ^ 3 := fastIntOpCost_le_cube hkM hkM
        have hm_ck := (max_le ((bitLen_mono (clog_two_le_bitLen k)).trans
          ((bitLen_le_self_of_pos (bitLen_pos k)).trans (bitLen_mono hkM)))
          (bitLen_pos M)).trans (bitLen_le_cube M)
        have hrem_le : remN ≤ N := Nat.le_of_dvd (by omega) ⟨unsFs.prod, hrem_prod.symm⟩
        have hm_1r : max 1 (bitLen remN) ≤ (bitLen M) ^ 3 :=
          (max_le (bitLen_pos M) (bitLen_mono (hrem_le.trans hNM))).trans (bitLen_le_cube M)
        dsimp only [K] at hc3; linarith
    have hTop := evalAndCost_letBind hpAll_ec hAfterPAll
    change evalAndCost (pAllCallAndAfterExpr intervalModProg factorProg (up N) (up k)
      (up (Nat.sqrt N)) (up 1, up k) (up N, (up 1, up k))) (N.primeFactorsList.map up) _ at hTop
    refine ⟨by simp only [recurSplitIntProg, ev_let, ev_fst, ev_snd, ev_natLit, ev_natLe, ev_ite,
        ev_natEq, ev_natSqrt, ev_pair, decide_eq_true_eq, hN_not_le1, hk0, ↓reduceIte]
               exact hTop.1, ?_⟩
    simp only [recurSplitIntProg, ev_fst, ev_snd, ev_natLit, ev_natLe, ev_natEq,
      ev_natSqrt, ev_pair, bc_let, bc_fst, bc_snd, bc_natLit, bc_natLe, bc_ite, bc_natEq,
      bc_natSqrt, bc_pair, decide_eq_true_eq, hN_not_le1, hk0, ↓reduceIte, bitLen_zero, bitLen_one]
    have hcTop := hTop.2; change bitCostExpr _ _ (pAllCallAndAfterExpr _ _ _ _ _ _ _) ≤ _ at hcTop
    have hmain : bitLen N * B + 14 * (bitLen M) ^ 3 + 30 +
        (Nat.clog 2 k + 1) * (1 + roundCostB N k B) ≤
        (Nat.clog 2 k + 2) * bitLen N * (2 * B + 20 * (bitLen M) ^ 3 + 50) := by
      have hbN1 : 1 ≤ bitLen N := bitLen_pos N; dsimp only [roundCostB, M]
      exact (Nat.add_le_add (by nlinarith : bitLen N * B + 14 * (bitLen (max N k)) ^ 3 + 30 ≤
          bitLen N * (2 * B + 20 * (bitLen (max N k)) ^ 3 + 50))
        (Nat.mul_le_mul_left _ (by nlinarith :
          1 + (10 + bitLen N * (2 * B + 16 * (bitLen (max N k)) ^ 3 + 36)) ≤
          bitLen N * (2 * B + 20 * (bitLen (max N k)) ^ 3 + 50)))).trans_eq (by ring)
    dsimp only [M] at hmain hmN1 hmk1 hc_sq hcTop; linarith

/-- Real-exponent recursive-splitting integer factoring theorem:
for `0 ≤ γ` and `2 ≤ N` with `n = ⌊√N⌋`, if every `m ∈ [1, n]` divides `∏_{i=1}^k A_i`, each
`1 ≤ A_i ≤ exp(n ^ γ)`, `intervalModProg(d, (a, b))` computes `(∏_{i=a}^b A_i) % d` in time
`O((log d) · n ^ γ · (log (N + 2)) ^ c₁)`, and `factorProg(i)` outputs `(A_i).primeFactorsList`
in time `O(n ^ γ · (log (N + 2)) ^ c₂)`, then `recurSplitIntProg` computes `N.primeFactorsList`
in deterministic time `O(N ^ (γ / 2) · (log (k + 2)) ^ 5 · (log (N + 2)) ^ (max c₁ c₂ + 5))`. -/
theorem recur_split_int_rpow (intervalModProg : IntAlgProg (.prod .nat (.prod .nat .nat)) .nat)
    (factorProg : IntAlgProg .nat (.list .nat)) (A : ℕ → ℕ) {γ C₁ C₂ : ℝ} {c₁ c₂ N k : ℕ}
    (hγ : 0 ≤ γ) (hN : 2 ≤ N)
    (hDiv : ∀ m : ℕ, 1 ≤ m → m ≤ Nat.sqrt N → m ∣ ∏ i ∈ Finset.Icc 1 k, A i)
    (hA_mag : ∀ i ∈ Finset.Icc 1 k, 1 ≤ A i ∧ (A i : ℝ) ≤ Real.exp ((Nat.sqrt N : ℝ) ^ γ))
    (hInt : ∀ d a b : ℕ, 2 ≤ d → d ≤ N → 1 ≤ a → a ≤ b → b ≤ k →
      intervalModProg.evalInt (d, (a, b)) = (∏ i ∈ Finset.Icc a b, A i) % d ∧
      (intervalModProg.bitCostInt (d, (a, b)) : ℝ) ≤
        C₁ * (bitLen d : ℝ) * (Nat.sqrt N : ℝ) ^ γ * (Real.log ((N : ℝ) + 2)) ^ c₁)
    (hFac : ∀ i ∈ Finset.Icc 1 k, factorProg.evalInt i = (A i).primeFactorsList ∧
      (factorProg.bitCostInt i : ℝ) ≤ C₂ * (Nat.sqrt N : ℝ) ^ γ * (Real.log ((N : ℝ) + 2)) ^ c₂) :
    (recurSplitIntProg intervalModProg factorProg).evalInt (N, k) = N.primeFactorsList ∧
    ((recurSplitIntProg intervalModProg factorProg).bitCostInt (N, k) : ℝ) ≤
      (2 : ℝ) ^ 28 * max 1 (max C₁ C₂) * (N : ℝ) ^ (γ / 2) *
        (Real.log ((k : ℝ) + 2)) ^ 5 * (Real.log ((N : ℝ) + 2)) ^ (max c₁ c₂ + 5) := by
  let n := Nat.sqrt N; let L_N := Real.log ((N : ℝ) + 2); let L_k := 2 * Real.log ((k : ℝ) + 2)
  let C := max 1 (max C₁ C₂); let c := max c₁ c₂
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hC₁_le : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right 1 _)
  have hC₂_le : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_right 1 _)
  have hLN1 : 1 ≤ L_N := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [half_le_log_two]
    exact hlog4.trans (Real.log_le_log (by positivity) (by linarith))
  have hLk1 : 1 ≤ L_k := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have := half_le_log_two.trans (Real.log_le_log (by positivity) (by linarith : (2 : ℝ) ≤ k + 2))
    dsimp only [L_k]; linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ γ :=
    Real.one_le_rpow (by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)) hγ
  have hn_N : (n : ℝ) ^ γ ≤ (N : ℝ) ^ (γ / 2) := by
    have hsq : (n : ℝ) ^ 2 ≤ (N : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le N
    calc (n : ℝ) ^ γ ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ γ := Real.rpow_le_rpow (by positivity)
          (by rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hsq) hγ
      _ = (N : ℝ) ^ (γ / 2) := by rw [← Real.rpow_mul (by positivity)]; ring_nf
  let M_bits : ℕ := ⌈2 * (n : ℝ) ^ γ + 1⌉₊; let B : ℕ := ⌈C * (n : ℝ) ^ γ * L_N ^ c⌉₊
  have hA_b : ∀ i ∈ Finset.Icc 1 k, 1 ≤ A i ∧ bitLen (A i) ≤ M_bits := fun i hi ↦
    ⟨(hA_mag i hi).1, Nat.cast_le.mp
      ((bitLen_le_of_le_exp (hA_mag i hi).1 (hA_mag i hi).2).trans (Nat.le_ceil _))⟩
  have hInt_b : ∀ d a b, 2 ≤ d → d ≤ N → 1 ≤ a → a ≤ b → b ≤ k →
      intervalModProg.evalInt (d, (a, b)) = (∏ i ∈ Finset.Icc a b, A i) % d ∧
      intervalModProg.bitCostInt (d, (a, b)) ≤ bitLen d * B := fun d a b hd2 hdN ha1 hab hbk ↦
    ⟨(hInt d a b hd2 hdN ha1 hab hbk).1, Nat.cast_le.mp
      ((hInt d a b hd2 hdN ha1 hab hbk).2.trans (by
        have h1 : C₁ * (bitLen d : ℝ) * (n : ℝ) ^ γ * L_N ^ c₁ ≤
            (bitLen d : ℝ) * (C * (n : ℝ) ^ γ * L_N ^ c) :=
          (mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC₁_le (by positivity)) (by positivity))
            (pow_le_pow_right₀ hLN1 (le_max_left _ _)) (by positivity) (by positivity)).trans_eq
            (by ring)
        simpa using h1.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))))⟩
  have hFac_b : ∀ i ∈ Finset.Icc 1 k,
      factorProg.evalInt i = (A i).primeFactorsList ∧ factorProg.bitCostInt i ≤ B := fun i hi ↦
    ⟨(hFac i hi).1, Nat.cast_le.mp ((hFac i hi).2.trans
      ((mul_le_mul (mul_le_mul_of_nonneg_right hC₂_le (by positivity))
        (pow_le_pow_right₀ hLN1 (le_max_right _ _)) (by positivity) (by positivity)).trans
        (Nat.le_ceil _)))⟩
  obtain ⟨hev_m, hco_m⟩ := recur_split_int intervalModProg factorProg A hN
    (Nat.ceil_pos.mpr (by positivity)) hDiv hA_b hInt_b hFac_b
  refine ⟨hev_m, ?_⟩
  let X : ℝ := C * (N : ℝ) ^ (γ / 2) * L_N ^ c
  have hB1 : ((B : ℝ) + 1) ≤ 3 * X := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C * (n : ℝ) ^ γ * L_N ^ c)).le
    have h2 : C * (n : ℝ) ^ γ * L_N ^ c ≤ X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_N (by positivity)) (by positivity)
    have hX1 : 1 ≤ X := (mul_one (1 : ℝ)) ▸ mul_le_mul
      ((mul_one (1 : ℝ)) ▸ mul_le_mul hC1 (hn1.trans hn_N) zero_le_one (by positivity))
      (one_le_pow₀ hLN1) zero_le_one (by positivity)
    linarith
  have hBM1 : ((B : ℝ) + (M_bits : ℝ) + 1) ≤ 7 * X := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (n : ℝ) ^ γ + 1)).le
    have h2 : (n : ℝ) ^ γ ≤ X := hn_N.trans (by
      calc (N : ℝ) ^ (γ / 2) = 1 * (N : ℝ) ^ (γ / 2) * 1 := by ring
        _ ≤ C * (N : ℝ) ^ (γ / 2) * L_N ^ c := mul_le_mul
            (mul_le_mul_of_nonneg_right hC1 (by positivity))
            (one_le_pow₀ hLN1) zero_le_one (by positivity))
    linarith
  have hbN : (bitLen N : ℝ) ≤ 4 * L_N := bitLen_le_four_mul_log_add_two N
  have hbk : (bitLen k : ℝ) ≤ 2 * L_k := by
    have := bitLen_le_four_mul_log_add_two k; dsimp only [L_k]; linarith
  have hcl : ((Nat.clog 2 k + 2 : ℕ) : ℝ) ≤ 4 * L_k := by
    have : (Nat.clog 2 k : ℝ) ≤ (bitLen k : ℝ) := by exact_mod_cast clog_two_le_bitLen k
    push_cast; linarith
  have hbM4 : (bitLen (max N k) : ℝ) ^ 4 ≤ 1296 * L_N ^ 5 * L_k ^ 4 := by
    have h1 : (bitLen (max N k) : ℝ) ≤ 6 * L_N * L_k := by
      have hm : (bitLen (max N k) : ℝ) ≤ (bitLen N : ℝ) + (bitLen k : ℝ) := by
        rcases le_total N k with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]]
        · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
        · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      calc (bitLen (max N k) : ℝ) ≤ (bitLen N : ℝ) + (bitLen k : ℝ) := hm
        _ ≤ 4 * L_N + 2 * L_k := add_le_add hbN hbk
        _ ≤ 4 * (L_N * L_k) + 2 * (L_N * L_k) := add_le_add
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hLk1) (by norm_num))
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hLN1) (by norm_num))
        _ = 6 * L_N * L_k := by ring
    calc (bitLen (max N k) : ℝ) ^ 4 ≤ (6 * L_N * L_k) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
      _ = 1296 * L_N ^ 4 * L_k ^ 4 := by ring
      _ ≤ 1296 * L_N ^ 5 * L_k ^ 4 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLN1 (by decide)) (by positivity))
          (by positivity)
  have hbN5 : (bitLen N : ℝ) ^ 5 ≤ 1024 * L_N ^ 5 * L_k ^ 5 := by
    calc (bitLen N : ℝ) ^ 5 ≤ (4 * L_N) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbN 5
      _ = 1024 * L_N ^ 5 * 1 := by ring
      _ ≤ 1024 * L_N ^ 5 * L_k ^ 5 := mul_le_mul_of_nonneg_left (one_le_pow₀ hLk1) (by positivity)
  have hcast : ((recurSplitIntProg intervalModProg factorProg).bitCostInt (N, k) : ℝ) ≤
      160 * ((Nat.clog 2 k + 2 : ℕ) : ℝ) * ((B : ℝ) + 1) * (bitLen (max N k) : ℝ) ^ 4 +
      160 * ((B : ℝ) + (M_bits : ℝ) + 1) * (bitLen N : ℝ) ^ 5 := by exact_mod_cast hco_m
  have hterm1 : 160 * ((Nat.clog 2 k + 2 : ℕ) : ℝ) * ((B : ℝ) + 1) * (bitLen (max N k) : ℝ) ^ 4 ≤
      (160 * (4 * L_k) * (3 * X) * (1296 * L_N ^ 5 * L_k ^ 4)) := by gcongr
  have hterm2 : 160 * ((B : ℝ) + (M_bits : ℝ) + 1) * (bitLen N : ℝ) ^ 5 ≤
      160 * (7 * X) * (1024 * L_N ^ 5 * L_k ^ 5) := by gcongr
  have hlogk0 : 0 ≤ Real.log ((k : ℝ) + 2) := by dsimp only [L_k] at hLk1; linarith
  calc ((recurSplitIntProg intervalModProg factorProg).bitCostInt (N, k) : ℝ)
      ≤ 3635200 * X * L_k ^ 5 * L_N ^ 5 :=
        hcast.trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
    _ = 116326400 * X * (Real.log ((k : ℝ) + 2)) ^ 5 * L_N ^ 5 := by dsimp only [L_k]; ring
    _ ≤ (2 : ℝ) ^ 28 * X * (Real.log ((k : ℝ) + 2)) ^ 5 * L_N ^ 5 := by gcongr; norm_num
    _ = (2 : ℝ) ^ 28 * max 1 (max C₁ C₂) * (N : ℝ) ^ (γ / 2) *
          (Real.log ((k : ℝ) + 2)) ^ 5 * (Real.log ((N : ℝ) + 2)) ^ (max c₁ c₂ + 5) := by
      dsimp only [X, C, c, L_N]; rw [pow_add]; ring

end Papers.arxiv_2511_10851
