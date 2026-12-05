module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Thapen, "On the consistency of
   stronger lower bounds for NEXP", arXiv:2504.03320, https://arxiv.org/abs/2504.03320, DOI:
   https://doi.org/10.46298/lmcs-21(4:23)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03320.PHP
public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Universal Turing machine computations and $\mathrm{Exp}$ in $V^0_2$

This module formalizes the universal deterministic Turing machine computation predicate
`compFormula` ($\mathrm{comp}(e, t, W)$) encoding the $t$-step tableau of the upstream
universal single-tape Turing machine `Turing.TM0.Universal.M₀'` from `CslibFrontier`, together
with `expAxiom` ($\mathrm{Exp} \in \forall\tilde\Sigma^{1,b}_1(\mathbb{N})$),
`accExpFormula`, `alphaExpPoly`, and `v02_comp_unique_accepts`.
-/

public section

namespace Papers.arxiv_2504_03320

open Turing

private theorem fin_cons_one {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    (Fin.cons a f : Fin (n + 2) → α) 1 = f 0 := rfl
private theorem fin_cons_two {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 2) → α) :
    (Fin.cons a f : Fin (n + 3) → α) 2 = f 1 := rfl
private theorem fin_cons_three {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 3) → α) :
    (Fin.cons a f : Fin (n + 4) → α) 3 = f 2 := rfl
private theorem fin_cons_four {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 4) → α) :
    (Fin.cons a f : Fin (n + 5) → α) 4 = f 3 := rfl

private theorem stdModel_zero : StdModel.zero = 0 := rfl
private theorem stdModel_one : StdModel.one = 1 := rfl
private theorem stdModel_add (a b : ℕ) : StdModel.add a b = a + b := rfl
private theorem stdModel_mul (a b : ℕ) : StdModel.mul a b = a * b := rfl
private theorem stdModel_smash (a b : ℕ) : StdModel.smash a b = 2 ^ (a.size * b.size) := rfl
private theorem stdModel_len (a : ℕ) : StdModel.len a = a.size := rfl
private theorem stdModel_le (a b : ℕ) : StdModel.le a b ↔ a ≤ b := Iff.rfl
private theorem stdModel_mem (a : ℕ) (S : BddSet) : StdModel.mem a S ↔ a ∈ S.1 := Iff.rfl

/-! ## Universal deterministic Turing machine `comp(e, t, W)` and $\mathrm{Exp}$ -/

/-- The finite tape alphabet of the upstream universal single-tape Turing machine
`Turing.TM0.Universal.M₀'`. -/
public abbrev UAlpha := TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ'

/-- The finite reachable state set of `Turing.TM0.Universal.M₀'`. -/
@[expose] noncomputable def UState := (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁))

noncomputable instance : Fintype UState :=
  inferInstanceAs (Fintype (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁)))

noncomputable instance : Inhabited UState :=
  inferInstanceAs (Inhabited (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁)))

/-- Cardinality of the tape alphabet of `M₀'`. -/
@[expose] noncomputable def uAlphaCard : ℕ :=
  Fintype.card UAlpha

/-- Cardinality of the state set of `M₀'`. -/
@[expose] noncomputable def uStateCard : ℕ :=
  Fintype.card UState

/-- Enumeration of `UAlpha` as `Fin uAlphaCard`. -/
@[expose] noncomputable def equivUAlpha : UAlpha ≃ Fin uAlphaCard :=
  Fintype.equivFin UAlpha

/-- Enumeration of `UState` as `Fin uStateCard`. -/
@[expose] noncomputable def equivUState : UState ≃ Fin uStateCard :=
  Fintype.equivFin UState

/-- Index of the blank tape symbol of `M₀'`. -/
@[expose] noncomputable def uBlank : ℕ := (equivUAlpha default).1

/-- Index of the initial state of `M₀'`. -/
@[expose] noncomputable def uInitState : ℕ := (equivUState default).1

/-- Index of the `cons` delimiter symbol used by `Turing.TM0.Universal.input e`. -/
@[expose] noncomputable def uSymCons : ℕ :=
  (equivUAlpha (true, Function.update (fun _ => none) PartrecToTM2.K'.main
    (some PartrecToTM2.Γ'.cons))).1

/-- Index of the `bit0` tape symbol used by `Turing.TM0.Universal.input e`. -/
@[expose] noncomputable def uSymBit0 : ℕ :=
  (equivUAlpha (false, Function.update (fun _ => none) PartrecToTM2.K'.main
    (some PartrecToTM2.Γ'.bit0))).1

/-- Index of the `bit1` tape symbol used by `Turing.TM0.Universal.input e`. -/
@[expose] noncomputable def uSymBit1 : ℕ :=
  (equivUAlpha (false, Function.update (fun _ => none) PartrecToTM2.K'.main
    (some PartrecToTM2.Γ'.bit1))).1

/-- Encoded transition function of `Turing.TM0.Universal.M₀'`. -/
@[expose] noncomputable def uTrans (q : Fin uStateCard) (a : Fin uAlphaCard) :
    Option (Fin uStateCard × TM0.Stmt (Fin uAlphaCard)) :=
  (TM0.Universal.M₀' (equivUState.symm q) (equivUAlpha.symm a)).map fun ⟨q', st⟩ =>
    (equivUState q', match st with
      | TM0.Stmt.move d => TM0.Stmt.move d
      | TM0.Stmt.write b => TM0.Stmt.write (equivUAlpha b))

/-- Helper: $\Sigma^b_\infty$ formula expressing that the `k`-th binary bit of `e` is `1`
(free number variables: `e`, `k` supplied as terms). -/
@[expose] def bitIsOne {n m : ℕ} (e k : BATerm n) : Formula n m :=
  -- ∃ p ≤ e, (∃ y ≤ p, |y| = k ∧ p = y # 1) ∧ (∃ q ≤ e, ∃ r < p, e = (2*q + 1) * p + r)
  Formula.bExLe e
    (Formula.and
      (Formula.bExLe (BATerm.var 0)
        (Formula.and
          (Formula.eq (BATerm.len (BATerm.var 0)) k.weaken.weaken)
          (Formula.eq (BATerm.var 1) (BATerm.smash (BATerm.var 0) BATerm.one))))
      (Formula.bExLe e.weaken
        (Formula.bExNum (BATerm.var 1)
          (Formula.eq e.weaken.weaken.weaken
            (BATerm.add
              (BATerm.mul
                (BATerm.add (BATerm.mul (BATerm.natConst 2) (BATerm.var 1)) BATerm.one)
                (BATerm.var 2))
              (BATerm.var 0))))))

theorem isSigma1b0_bitIsOne {n m : ℕ} (e k : BATerm n) : IsSigma1b0 (bitIsOne (m := m) e k) :=
  IsSigma1b0.bExLe _
    ((IsSigma1b0.bExLe _ ((IsSigma1b0.eq _ _).and (IsSigma1b0.eq _ _))).and
      (IsSigma1b0.bExLe _ (IsSigma1b0.bExNum _ (IsSigma1b0.eq _ _))))

private theorem realize_bitIsOne_std {n m : ℕ} (v : Fin n → ℕ) (V : Fin m → BddSet)
    (e k : BATerm n) (hk : k.eval StdModel v < (e.eval StdModel v).size) :
    (bitIsOne (m := m) e k).Realize StdModel v V ↔
      (e.eval StdModel v).testBit (k.eval StdModel v) = true := by
  simp only [bitIsOne, Formula.realize_bExLe, Formula.realize_bExNum, Formula.realize_and,
    Formula.realize_eq, BATerm.eval_var, BATerm.eval_one, BATerm.eval_add, BATerm.eval_mul,
    BATerm.eval_smash, BATerm.eval_len, BATerm.eval_weaken, eval_natConst_std, Fin.cons_zero,
    fin_cons_one, fin_cons_two, stdModel_one, stdModel_add, stdModel_mul,
    stdModel_smash, stdModel_len, stdModel_le]
  set E := e.eval StdModel v
  set K := k.eval StdModel v
  have hpow_le : 2 ^ K ≤ E := by
    have hE0 : E ≠ 0 := by intro h0; simp [h0] at hk
    have h3 : 2 ^ (E.size - 1) ≤ E := Nat.lt_size.mp (by omega)
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h3
  constructor
  · rintro ⟨p, _, ⟨y, _, hyK, rfl⟩, ⟨q, _, r, hr, hEq⟩⟩
    have hEq' : E = (2 * q + 1) * 2 ^ K + r := by
      simpa [hyK] using hEq
    have hr' : r < 2 ^ K := by
      have : r ≤ 2 ^ K ∧ r ≠ 2 ^ K := by simpa [hyK] using hr
      exact Nat.lt_of_le_of_ne this.1 this.2
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hEq', Nat.add_comm ((2 * q + 1) * 2 ^ K) r,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos K), Nat.div_eq_of_lt hr', Nat.zero_add,
      Nat.and_comm, Nat.and_one_is_mod]
    simp
  · intro htb
    refine ⟨2 ^ K, ⟨by omega, by omega⟩, ?_, ?_⟩
    · cases hK : K with
      | zero =>
        refine ⟨0, ⟨by omega, by omega⟩, by simp, by simp⟩
      | succ K' =>
        refine ⟨2 ^ K', ⟨Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.le_succ _), Nat.ne_of_lt (Nat.lt_succ_of_le
            (Nat.pow_le_pow_right (by omega) (by omega)))⟩, ?_, ?_⟩
        · simp [Nat.size_pow]
        · simp [Nat.size_pow]
    · set Q := E / 2 ^ K
      set R := E % 2 ^ K
      have hQodd : Q % 2 = 1 := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at htb
        change (Q % 2 != 0) = true at htb
        have hlt : Q % 2 < 2 := Nat.mod_lt Q (by omega)
        simp only [bne_iff_ne, ne_eq] at htb
        omega
      have hdiv : E = Q * 2 ^ K + R := (Nat.div_add_mod' E (2 ^ K)).symm
      have hQle : Q ≤ E := Nat.div_le_self E (2 ^ K)
      have hQ2le : Q / 2 ≤ Q := Nat.div_le_self Q 2
      have hRlt : R < 2 ^ K := Nat.mod_lt E (Nat.two_pow_pos K)
      refine ⟨Q / 2, ⟨by omega, by omega⟩, R, ⟨le_of_lt hRlt, Nat.ne_of_lt hRlt⟩, ?_⟩
      have hQeq : 2 * (Q / 2) + 1 = Q := by omega
      rw [hQeq]
      exact hdiv

/-- Tableau atom asserting that cell `(i, j)` holds symbol `a` in set variable `w`. -/
@[expose] def cellAtom {n m : ℕ} (i j a : BATerm n) (w : Fin m) : Formula n m :=
  Formula.mem (BATerm.pair (BATerm.natConst 0) (BATerm.pair i (BATerm.pair j a))) w

/-- Tableau atom asserting that the head at time `i` is at position `h` in set variable `w`. -/
@[expose] def headAtom {n m : ℕ} (i h : BATerm n) (w : Fin m) : Formula n m :=
  Formula.mem (BATerm.pair (BATerm.natConst 1) (BATerm.pair i h)) w

/-- Tableau atom asserting that the state at time `i` is `q` in set variable `w`. -/
@[expose] def stateAtom {n m : ℕ} (i q : BATerm n) (w : Fin m) : Formula n m :=
  Formula.mem (BATerm.pair (BATerm.natConst 2) (BATerm.pair i q)) w

/-- Tableau atom asserting that the halted flag at time `i` is `b` in set variable `w`. -/
@[expose] def haltAtom {n m : ℕ} (i b : BATerm n) (w : Fin m) : Formula n m :=
  Formula.mem (BATerm.pair (BATerm.natConst 3) (BATerm.pair i b)) w

/-- Grid width term `2 * t + |e|` (with free vars `e, t` supplied as terms). -/
@[expose] def gridMax {n : ℕ} (e t : BATerm n) : BATerm n :=
  BATerm.add (BATerm.add t t) (BATerm.len e)

/-- Well-formedness conjunct of `compFormula`: unique cell symbol, head, state, and halt bit
at every time step `i ≤ t`. -/
@[expose] noncomputable def compWfFormula : Formula 2 1 :=
  let t2 : BATerm 2 := BATerm.var 1
  let αN {n} : BATerm n := BATerm.natConst uAlphaCard
  let qN {n} : BATerm n := BATerm.natConst uStateCard
  Formula.bAllLe t2
    (let w := gridMax (BATerm.var (n := 3) 1) (BATerm.var 2)
     let uniqCell :=
       Formula.bAllLe w
         (Formula.and
           (Formula.bExNum αN (cellAtom (BATerm.var 2) (BATerm.var 1) (BATerm.var 0) 0))
           (Formula.bAllNum αN
             (Formula.bAllNum αN
               (Formula.imp
                 (Formula.and
                   (cellAtom (BATerm.var 3) (BATerm.var 2) (BATerm.var 1) 0)
                   (cellAtom (BATerm.var 3) (BATerm.var 2) (BATerm.var 0) 0))
                 (Formula.eq (BATerm.var 1) (BATerm.var 0))))))
     let uniqHead :=
       Formula.and
         (Formula.bExLe w (headAtom (BATerm.var 1) (BATerm.var 0) 0))
         (Formula.bAllLe w
           (Formula.bAllLe w.weaken
             (Formula.imp
               (Formula.and
                 (headAtom (BATerm.var 2) (BATerm.var 1) 0)
                 (headAtom (BATerm.var 2) (BATerm.var 0) 0))
               (Formula.eq (BATerm.var 1) (BATerm.var 0)))))
     let uniqState :=
       Formula.and
         (Formula.bExNum qN (stateAtom (BATerm.var 1) (BATerm.var 0) 0))
         (Formula.bAllNum qN
           (Formula.bAllNum qN
             (Formula.imp
               (Formula.and
                 (stateAtom (BATerm.var 2) (BATerm.var 1) 0)
                 (stateAtom (BATerm.var 2) (BATerm.var 0) 0))
               (Formula.eq (BATerm.var 1) (BATerm.var 0)))))
     let uniqHalt :=
       Formula.and
         (Formula.bExNum (BATerm.natConst 2) (haltAtom (BATerm.var 1) (BATerm.var 0) 0))
         (Formula.bAllNum (BATerm.natConst 2)
           (Formula.bAllNum (BATerm.natConst 2)
             (Formula.imp
               (Formula.and
                 (haltAtom (BATerm.var 2) (BATerm.var 1) 0)
                 (haltAtom (BATerm.var 2) (BATerm.var 0) 0))
               (Formula.eq (BATerm.var 1) (BATerm.var 0)))))
     Formula.and uniqCell (Formula.and uniqHead (Formula.and uniqState uniqHalt)))

/-- The $\Sigma^b_\infty(W)$ formula `compFormula` ($\mathrm{comp}(e, t, W)$, num var `0 = e`,
num var `1 = t`, set var `0 = W`) expressing that `W` is the `t`-step computation tableau of
the universal deterministic Turing machine `Turing.TM0.Universal.M₀'` on `TM0.Universal.input e`. -/
@[expose] noncomputable def compFormula : Formula 2 1 :=
  let e2 : BATerm 2 := BATerm.var 0
  let t2 : BATerm 2 := BATerm.var 1
  let w2 : BATerm 2 := gridMax e2 t2
  let αN {n} : BATerm n := BATerm.natConst uAlphaCard
  let qN {n} : BATerm n := BATerm.natConst uStateCard
  -- 1. Well-formedness at every step i ≤ t
  let wfStep : Formula 2 1 := compWfFormula
  -- 2. Initial configuration at i = 0 (head = t, state = uInitState, halt = 0, input e)
  let initCfg : Formula 2 1 :=
    let initHead := headAtom BATerm.zero t2 0
    let initState := stateAtom BATerm.zero (BATerm.natConst uInitState) 0
    let initHalt := haltAtom BATerm.zero BATerm.zero 0
    let initTape :=
      Formula.bAllLe w2
        -- 0 = j, 1 = e, 2 = t
        (let j := BATerm.var (n := 3) 0
         let e := BATerm.var (n := 3) 1
         let t := BATerm.var (n := 3) 2
         let atT :=
           Formula.imp (Formula.eq j t)
             (cellAtom BATerm.zero j (BATerm.natConst uSymCons) 0)
         let inInput :=
           Formula.bAllNum (BATerm.len e)
             -- 0 = k, 1 = j, 2 = e, 3 = t
             (Formula.imp
               (Formula.eq (BATerm.add (BATerm.var 1) (BATerm.var 0))
                 (BATerm.add (BATerm.var 3) (BATerm.len (BATerm.var 2))))
               (Formula.and
                 (Formula.imp (bitIsOne (BATerm.var 2) (BATerm.var 0))
                   (cellAtom BATerm.zero (BATerm.var 1) (BATerm.natConst uSymBit1) 0))
                 (Formula.imp (bitIsOne (BATerm.var 2) (BATerm.var 0)).not
                   (cellAtom BATerm.zero (BATerm.var 1) (BATerm.natConst uSymBit0) 0))))
         let outside :=
           Formula.imp
             (Formula.or (Formula.lt j t) (Formula.lt (BATerm.add t (BATerm.len e)) j))
             (cellAtom BATerm.zero j (BATerm.natConst uBlank) 0)
         Formula.and atT (Formula.and inInput outside))
    Formula.and initHead (Formula.and initState (Formula.and initHalt initTape))
  -- 3. Deterministic transitions for all i < t
  let transStep : Formula 2 1 :=
    Formula.bAllNum t2
      -- 0 = i, 1 = e, 2 = t
      (let i := BATerm.var (n := 3) 0
       let i1 := BATerm.add i BATerm.one
       let w := gridMax (BATerm.var 1) (BATerm.var 2)
       -- Preserve all cells / head / state / halt when halted = 1
       let freeze : Formula 3 1 :=
         Formula.imp (haltAtom i BATerm.one 0)
           (Formula.and (haltAtom i1 BATerm.one 0)
             (Formula.and
               (Formula.bAllLe w
                 (Formula.imp (headAtom (BATerm.var 1) (BATerm.var 0) 0)
                   (headAtom (BATerm.add (BATerm.var 1) BATerm.one) (BATerm.var 0) 0)))
               (Formula.and
                 (Formula.bAllNum qN
                   (Formula.imp (stateAtom (BATerm.var 1) (BATerm.var 0) 0)
                     (stateAtom (BATerm.add (BATerm.var 1) BATerm.one) (BATerm.var 0) 0)))
                 (Formula.bAllLe w
                   (Formula.bAllNum αN
                     (Formula.imp (cellAtom (BATerm.var 2) (BATerm.var 1) (BATerm.var 0) 0)
                       (cellAtom (BATerm.add (BATerm.var 2) BATerm.one)
                         (BATerm.var 1) (BATerm.var 0) 0)))))))
       -- Active step when halt = 0: for each head h ≤ w and each (q, a) in transition table
       let pairList : List (Fin uStateCard × Fin uAlphaCard) :=
         (List.finRange uStateCard).flatMap fun q =>
           (List.finRange uAlphaCard).map fun a => (q, a)
       let activeFor (qa : Fin uStateCard × Fin uAlphaCard) : Formula 4 1 :=
         -- 0 = h, 1 = i, 2 = e, 3 = t
         let h := BATerm.var (n := 4) 0
         let ii := BATerm.var (n := 4) 1
         let ii1 := BATerm.add ii BATerm.one
         let ww := gridMax (BATerm.var 2) (BATerm.var 3)
         let guard :=
           Formula.and (haltAtom ii BATerm.zero 0)
             (Formula.and (headAtom ii h 0)
               (Formula.and (stateAtom ii (BATerm.natConst qa.1.1) 0)
                 (cellAtom ii h (BATerm.natConst qa.2.1) 0)))
         let keepAllCells : Formula 4 1 :=
           Formula.bAllLe ww
             (Formula.bAllNum αN
               (Formula.imp (cellAtom (BATerm.var 3) (BATerm.var 1) (BATerm.var 0) 0)
                 (cellAtom (BATerm.add (BATerm.var 3) BATerm.one)
                   (BATerm.var 1) (BATerm.var 0) 0)))
         let keepOtherCells : Formula 4 1 :=
           Formula.bAllLe ww
             (Formula.imp (Formula.eq (BATerm.var 0) (BATerm.var 1)).not
               (Formula.bAllNum αN
                 (Formula.imp (cellAtom (BATerm.var 3) (BATerm.var 1) (BATerm.var 0) 0)
                   (cellAtom (BATerm.add (BATerm.var 3) BATerm.one)
                     (BATerm.var 1) (BATerm.var 0) 0))))
         let effect : Formula 4 1 :=
           match uTrans qa.1 qa.2 with
           | none =>
             Formula.and (haltAtom ii1 BATerm.one 0)
               (Formula.and (headAtom ii1 h 0)
                 (Formula.and (stateAtom ii1 (BATerm.natConst qa.1.1) 0) keepAllCells))
           | some (q', TM0.Stmt.write b') =>
             Formula.and (haltAtom ii1 BATerm.zero 0)
               (Formula.and (headAtom ii1 h 0)
                 (Formula.and (stateAtom ii1 (BATerm.natConst q'.1) 0)
                   (Formula.and (cellAtom ii1 h (BATerm.natConst b'.1) 0) keepOtherCells)))
           | some (q', TM0.Stmt.move Dir.left) =>
             let nextHead :=
               Formula.and
                 (Formula.imp (Formula.eq h BATerm.zero) (headAtom ii1 BATerm.zero 0))
                 (Formula.bAllLe ww
                   (Formula.imp (Formula.eq (BATerm.add (BATerm.var 0) BATerm.one) (BATerm.var 1))
                     (headAtom (BATerm.add (BATerm.var 2) BATerm.one) (BATerm.var 0) 0)))
             Formula.and (haltAtom ii1 BATerm.zero 0)
               (Formula.and nextHead
                 (Formula.and (stateAtom ii1 (BATerm.natConst q'.1) 0) keepAllCells))
           | some (q', TM0.Stmt.move Dir.right) =>
             let nextHead :=
               Formula.and
                 (Formula.imp (Formula.eq h ww) (headAtom ii1 ww 0))
                 (Formula.imp (Formula.lt h ww) (headAtom ii1 (BATerm.add h BATerm.one) 0))
             Formula.and (haltAtom ii1 BATerm.zero 0)
               (Formula.and nextHead
                 (Formula.and (stateAtom ii1 (BATerm.natConst q'.1) 0) keepAllCells))
         Formula.imp guard effect
       let active := Formula.bAllLe w (bigAnd (pairList.map activeFor))
       Formula.and freeze active)
  Formula.and wfStep (Formula.and initCfg transStep)

/-- Output acceptance bit at time `t` of computation `W` (`halted = 1` at time `t`). -/
@[expose] def acceptsFormula : Formula 1 1 :=
  haltAtom (BATerm.var 0) BATerm.one 0

/-- The axiom $\mathrm{Exp} := \forall e \forall t \exists W \, \mathrm{comp}(e, t, W)$. -/
@[expose] noncomputable def expAxiom : Sentence :=
  Formula.allNum (Formula.allNum (Formula.exSet compFormula))

/-- The formula $\mathrm{acc}_{\mathsf{EXP}}(e, t) := \exists W, \mathrm{comp}(e, t, W) \wedge
\mathrm{accepts}(t, W)$ (num var `0 = e`, num var `1 = t`). -/
@[expose] noncomputable def accExpFormula : Formula 2 0 :=
  Formula.exSet
    (Formula.and compFormula
      (acceptsFormula.relabel (fun _ => (1 : Fin 2)) id))

/-- The sentence $\alpha^c_\phi$ expressing that $\phi(x)$ is in $\mathsf{EXP}/\mathsf{poly}$
with exponent $c$:
`∀ n ∀ y, n = |y| → ∃ e < 2^{n^c}, ∀ x < 2^n, acc_EXP(⟨e, x⟩, 2^{n^c}) ↔ φ(x)`. -/
@[expose] noncomputable def alphaExpPoly (c : ℕ) (φ : Formula 1 0) : Sentence :=
  -- Outer quantifiers: 0 = y, 1 = n (so ∀ n ∀ y, n = |y| → ...)
  -- Inside bExNum (e < pow2 c y): 0 = e, 1 = y, 2 = n
  -- Inside bAllNum (x < pow2 1 y): 0 = x, 1 = e, 2 = y, 3 = n
  Formula.allNum
    (Formula.allNum
      (Formula.imp
        (Formula.eq (BATerm.var 1) (BATerm.len (BATerm.var 0)))
        (Formula.bExNum (BATerm.pow2 c (BATerm.var 0))
          (Formula.bAllNum (BATerm.pow2 1 (BATerm.var 1))
            (Formula.iff
              (accExpFormula.substNum
                (Fin.cases (BATerm.pair (BATerm.var 1) (BATerm.var 0))
                  (fun _ => BATerm.pow2 c (BATerm.var 2))))
              (φ.relabel (fun _ => (0 : Fin 4)) id))))))

theorem isSigma1b0_acceptsFormula : IsSigma1b0 acceptsFormula :=
  IsSigma1b0.mem _ _

theorem isSigma1b0_compFormula : IsSigma1b0 compFormula := by
  unfold compFormula compWfFormula
  refine IsSigma1b0.and ?_ (IsSigma1b0.and ?_ ?_)
  · refine IsSigma1b0.bAllLe _ (IsSigma1b0.and ?_ (IsSigma1b0.and ?_ (IsSigma1b0.and ?_ ?_)))
    · exact IsSigma1b0.bAllLe _
        ((IsSigma1b0.bExNum _ (IsSigma1b0.mem _ _)).and
          (IsSigma1b0.bAllNum _ (IsSigma1b0.bAllNum _
            (IsSigma1b0.imp ((IsSigma1b0.mem _ _).and (IsSigma1b0.mem _ _)) (IsSigma1b0.eq _ _)))))
    · exact (IsSigma1b0.bExLe _ (IsSigma1b0.mem _ _)).and
        (IsSigma1b0.bAllLe _ (IsSigma1b0.bAllLe _
          (IsSigma1b0.imp ((IsSigma1b0.mem _ _).and (IsSigma1b0.mem _ _)) (IsSigma1b0.eq _ _))))
    · exact (IsSigma1b0.bExNum _ (IsSigma1b0.mem _ _)).and
        (IsSigma1b0.bAllNum _ (IsSigma1b0.bAllNum _
          (IsSigma1b0.imp ((IsSigma1b0.mem _ _).and (IsSigma1b0.mem _ _)) (IsSigma1b0.eq _ _))))
    · exact (IsSigma1b0.bExNum _ (IsSigma1b0.mem _ _)).and
        (IsSigma1b0.bAllNum _ (IsSigma1b0.bAllNum _
          (IsSigma1b0.imp ((IsSigma1b0.mem _ _).and (IsSigma1b0.mem _ _)) (IsSigma1b0.eq _ _))))
  · refine IsSigma1b0.and (IsSigma1b0.mem _ _)
      (IsSigma1b0.and (IsSigma1b0.mem _ _) (IsSigma1b0.and (IsSigma1b0.mem _ _) ?_))
    refine IsSigma1b0.bAllLe _ (IsSigma1b0.and ?_ (IsSigma1b0.and ?_ ?_))
    · exact IsSigma1b0.imp (IsSigma1b0.eq _ _) (IsSigma1b0.mem _ _)
    · exact IsSigma1b0.bAllNum _
        (IsSigma1b0.imp (IsSigma1b0.eq _ _)
          ((IsSigma1b0.imp (isSigma1b0_bitIsOne _ _) (IsSigma1b0.mem _ _)).and
            (IsSigma1b0.imp (isSigma1b0_bitIsOne _ _).not (IsSigma1b0.mem _ _))))
    · exact IsSigma1b0.imp ((IsSigma1b0.lt _ _).or (IsSigma1b0.lt _ _)) (IsSigma1b0.mem _ _)
  · refine IsSigma1b0.bAllNum _ (IsSigma1b0.and ?_ ?_)
    · exact IsSigma1b0.imp (IsSigma1b0.mem _ _)
        ((IsSigma1b0.mem _ _).and
          ((IsSigma1b0.bAllLe _ (IsSigma1b0.imp (IsSigma1b0.mem _ _) (IsSigma1b0.mem _ _))).and
            ((IsSigma1b0.bAllNum _ (IsSigma1b0.imp (IsSigma1b0.mem _ _) (IsSigma1b0.mem _ _))).and
              (IsSigma1b0.bAllLe _ (IsSigma1b0.bAllNum _
                (IsSigma1b0.imp (IsSigma1b0.mem _ _) (IsSigma1b0.mem _ _)))))))
    · refine IsSigma1b0.bAllLe _ (isSigma1b0_bigAnd ?_)
      intro φ hφ
      rw [List.mem_map] at hφ
      rcases hφ with ⟨qa, _, rfl⟩
      refine IsSigma1b0.imp
        ((IsSigma1b0.mem _ _).and ((IsSigma1b0.mem _ _).and
          ((IsSigma1b0.mem _ _).and (IsSigma1b0.mem _ _)))) ?_
      cases uTrans qa.1 qa.2 with
      | none =>
        exact (IsSigma1b0.mem _ _).and ((IsSigma1b0.mem _ _).and
          ((IsSigma1b0.mem _ _).and
            (IsSigma1b0.bAllLe _ (IsSigma1b0.bAllNum _
              (IsSigma1b0.imp (IsSigma1b0.mem _ _) (IsSigma1b0.mem _ _))))))
      | some p =>
        rcases p with ⟨q', st⟩
        cases st with
        | write b' =>
          exact (IsSigma1b0.mem _ _).and ((IsSigma1b0.mem _ _).and
            ((IsSigma1b0.mem _ _).and ((IsSigma1b0.mem _ _).and
              (IsSigma1b0.bAllLe _ (IsSigma1b0.imp (IsSigma1b0.eq _ _).not
                (IsSigma1b0.bAllNum _
                  (IsSigma1b0.imp (IsSigma1b0.mem _ _) (IsSigma1b0.mem _ _))))))))
        | move d =>
          cases d with
          | left =>
            exact (IsSigma1b0.mem _ _).and
              (((IsSigma1b0.imp (IsSigma1b0.eq _ _) (IsSigma1b0.mem _ _)).and
                (IsSigma1b0.bAllLe _ (IsSigma1b0.imp (IsSigma1b0.eq _ _) (IsSigma1b0.mem _ _)))).and
                ((IsSigma1b0.mem _ _).and
                  (IsSigma1b0.bAllLe _ (IsSigma1b0.bAllNum _
                    (IsSigma1b0.imp (IsSigma1b0.mem _ _) (IsSigma1b0.mem _ _))))))
          | right =>
            exact (IsSigma1b0.mem _ _).and
              (((IsSigma1b0.imp (IsSigma1b0.eq _ _) (IsSigma1b0.mem _ _)).and
                (IsSigma1b0.imp (IsSigma1b0.lt _ _) (IsSigma1b0.mem _ _))).and
                ((IsSigma1b0.mem _ _).and
                  (IsSigma1b0.bAllLe _ (IsSigma1b0.bAllNum _
                    (IsSigma1b0.imp (IsSigma1b0.mem _ _) (IsSigma1b0.mem _ _))))))

theorem isForallSigmaTilde1b1_expAxiom : IsForallSigmaTilde1b1 expAxiom :=
  ⟨2, 1, compFormula, isSigma1b0_compFormula, rfl⟩

/-- Semantic characterization of `acceptsFormula` in any structure `M`. -/
theorem realize_acceptsFormula {N S : Type*} (M : TwoSortedStruct N S) (t : N) (W : S) :
    acceptsFormula.Realize M ![t] ![W] ↔
      M.mem (pairVal M ((BATerm.natConst (n := 1) 3).eval M ![t]) (pairVal M t M.one)) W := by
  simp only [acceptsFormula, haltAtom, Formula.realize_mem, pairVal_eq_eval, BATerm.eval_var,
    BATerm.eval_one, Matrix.cons_val_zero]

/-- Semantic characterization of `accExpFormula` in any structure `M`. -/
theorem realize_accExpFormula {N S : Type*} (M : TwoSortedStruct N S) (e t : N) :
    accExpFormula.Realize M ![e, t] Fin.elim0 ↔
      ∃ W : S, compFormula.Realize M ![e, t] ![W] ∧ acceptsFormula.Realize M ![t] ![W] := by
  rw [accExpFormula, Formula.realize_exSet]
  refine exists_congr fun W => ?_
  rw [Formula.realize_and, Formula.realize_relabel]
  have h1 : Fin.cons W Fin.elim0 = ![W] := by ext i; fin_cases i; rfl
  have h2 : (![e, t] ∘ fun _ : Fin 1 => (1 : Fin 2)) = ![t] := by ext i; fin_cases i; rfl
  rw [h1, h2]
  rfl

/-- Semantic characterization of `alphaExpPoly` in any structure `M`. -/
theorem realize_alphaExpPoly {N S : Type*} (M : TwoSortedStruct N S) (c : ℕ) (φ : Formula 1 0) :
    (alphaExpPoly c φ).Realize M Fin.elim0 Fin.elim0 ↔
      ∀ (n y : N), n = M.len y →
        ∃ e : N,
          (M.le e ((BATerm.pow2 c (BATerm.var 0)).eval M (Fin.cons y (Fin.cons n Fin.elim0))) ∧
            e ≠ (BATerm.pow2 c (BATerm.var 0)).eval M (Fin.cons y (Fin.cons n Fin.elim0))) ∧
          ∀ x : N,
            (M.le x ((BATerm.pow2 1 (BATerm.var 1)).eval M
                (Fin.cons e (Fin.cons y (Fin.cons n Fin.elim0)))) ∧
              x ≠ (BATerm.pow2 1 (BATerm.var 1)).eval M
                (Fin.cons e (Fin.cons y (Fin.cons n Fin.elim0)))) →
            (accExpFormula.Realize M
              (fun i => (Fin.cases (motive := fun _ => BATerm 4)
                (BATerm.pair (BATerm.var 1) (BATerm.var 0))
                (fun _ => BATerm.pow2 c (BATerm.var 2)) i).eval M
                (Fin.cons x (Fin.cons e (Fin.cons y (Fin.cons n Fin.elim0))))) Fin.elim0 ↔
              φ.Realize M
                ((Fin.cons x (Fin.cons e (Fin.cons y (Fin.cons n Fin.elim0)))) ∘
                  fun _ => (0 : Fin 4)) (Fin.elim0 ∘ id)) := by
  unfold alphaExpPoly
  simp only [Formula.realize_allNum, Formula.realize_imp, Formula.realize_eq,
    Formula.realize_bExNum, Formula.realize_bAllNum, Formula.realize_iff, Formula.realize_substNum,
    Formula.realize_relabel, BATerm.eval_var, BATerm.eval_len, Fin.cons_zero, Fin.cons_one]

/-! ### Standard execution of `M₀'` and `StdModel ⊨ Exp` -/

/-- State of the bounded-grid simulation of `Turing.TM0.Universal.M₀'` on input `e` with grid
width `W = 2 * t + |e|`. -/
structure GridCfg where
  /-- Tape contents indexed by grid position. -/
  tape : ℕ → Fin uAlphaCard
  /-- Current tape head position. -/
  head : ℕ
  /-- Current machine control state. -/
  state : Fin uStateCard
  /-- Whether the machine has halted. -/
  halted : Bool

/-- Initial grid configuration for input `e` and time bound `t`. -/
noncomputable def initGridCfg (e t : ℕ) : GridCfg where
  tape := fun j =>
    if j = t then ⟨uSymCons, (equivUAlpha _).2⟩
    else if t < j ∧ j ≤ t + e.size then
      if e.testBit (t + e.size - j) then ⟨uSymBit1, (equivUAlpha _).2⟩
      else ⟨uSymBit0, (equivUAlpha _).2⟩
    else ⟨uBlank, (equivUAlpha _).2⟩
  head := t
  state := ⟨uInitState, (equivUState _).2⟩
  halted := false

/-- Single deterministic step of `M₀'` on the bounded grid `[0, w]`. -/
noncomputable def stepGridCfg (w : ℕ) (cfg : GridCfg) : GridCfg :=
  if cfg.halted then cfg
  else
    match uTrans cfg.state (cfg.tape cfg.head) with
    | none => { cfg with halted := true }
    | some (q', TM0.Stmt.write b') =>
      { cfg with
        state := q'
        tape := fun j => if j = cfg.head then b' else cfg.tape j }
    | some (q', TM0.Stmt.move Dir.left) =>
      { cfg with state := q', head := cfg.head - 1 }
    | some (q', TM0.Stmt.move Dir.right) =>
      { cfg with state := q', head := if cfg.head < w then cfg.head + 1 else w }

private theorem stepGridCfg_head_le (w : ℕ) (cfg : GridCfg) (h : cfg.head ≤ w) :
    (stepGridCfg w cfg).head ≤ w := by
  unfold stepGridCfg
  split
  · exact h
  · split
    · exact h
    · exact h
    · exact Nat.le_trans (Nat.sub_le _ _) h
    · dsimp only
      split <;> omega

/-- The `i`-th configuration of `M₀'` on input `e` with time bound `t`. -/
noncomputable def runGridCfg (e t : ℕ) : ℕ → GridCfg
  | 0 => initGridCfg e t
  | i + 1 => stepGridCfg (2 * t + e.size) (runGridCfg e t i)

private theorem runGridCfg_head_le (e t i : ℕ) :
    (runGridCfg e t i).head ≤ 2 * t + e.size := by
  induction i with
  | zero => simp [runGridCfg, initGridCfg]; omega
  | succ i ih => exact stepGridCfg_head_le _ _ ih

/-- The bounded subset of `ℕ` encoding the `t`-step computation tableau of `M₀'` on `(e, t)`. -/
noncomputable def stdCompSet (e t : ℕ) : BddSet :=
  let w := 2 * t + e.size
  let S : Set ℕ :=
    { u | ∃ i ≤ t,
        (∃ j ≤ w, u = cantorPair 0 (cantorPair i (cantorPair j ((runGridCfg e t i).tape j).1))) ∨
        (u = cantorPair 1 (cantorPair i (runGridCfg e t i).head)) ∨
        (u = cantorPair 2 (cantorPair i (runGridCfg e t i).state.1)) ∨
        (u = cantorPair 3 (cantorPair i (if (runGridCfg e t i).halted then 1 else 0))) }
  ⟨S,
    cantorPair 4 (cantorPair (t + 1) (cantorPair (w + 1) (uAlphaCard + uStateCard + 2))) + 1, by
    have hmono : ∀ a₁ b₁ a₂ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → cantorPair a₁ b₁ ≤ cantorPair a₂ b₂ := by
      intro a₁ b₁ a₂ b₂ h1 h2
      rw [cantorPair_eq]
      have hsum : a₁ + b₁ ≤ a₂ + b₂ := Nat.add_le_add h1 h2
      have hmul : (a₁ + b₁) * (a₁ + b₁ + 1) ≤ (a₂ + b₂) * (a₂ + b₂ + 1) :=
        Nat.mul_le_mul hsum (Nat.add_le_add_right hsum 1)
      exact Nat.add_le_add (Nat.div_le_div_right hmul) h2
    have hle_right : ∀ a b, b ≤ cantorPair a b := fun a b => by
      rw [cantorPair_eq]; omega
    intro u hu
    rcases hu with ⟨i, hi, ⟨j, hj, rfl⟩ | rfl | rfl | rfl⟩
    · apply Nat.lt_succ_of_le
      refine hmono _ _ _ _ (by omega) (hmono _ _ _ _ (by omega) (hmono _ _ _ _ (by omega) ?_))
      have := ((runGridCfg e t i).tape j).2; omega
    · apply Nat.lt_succ_of_le
      refine hmono _ _ _ _ (by omega) (hmono _ _ _ _ (by omega) ?_)
      have hh := runGridCfg_head_le e t i
      exact le_trans (le_trans hh (by omega))
        (le_trans (by omega : w + 1 ≤ (w + 1) + (uAlphaCard + uStateCard + 2)) (by
          rw [cantorPair_eq]
          have : (w + 1) + (uAlphaCard + uStateCard + 2) ≤
              ((w + 1) + (uAlphaCard + uStateCard + 2)) *
                ((w + 1) + (uAlphaCard + uStateCard + 2) + 1) / 2 := by
            set s := (w + 1) + (uAlphaCard + uStateCard + 2)
            have h1 : 2 * s ≤ s * (s + 1) := by
              have : 2 ≤ s + 1 := by omega
              nlinarith
            omega
          omega))
    · apply Nat.lt_succ_of_le
      refine hmono _ _ _ _ (by omega) (hmono _ _ _ _ (by omega) ?_)
      have hs := (runGridCfg e t i).state.2
      exact le_trans (by omega) (hle_right (w + 1) _)
    · apply Nat.lt_succ_of_le
      refine hmono _ _ _ _ (by omega) (hmono _ _ _ _ (by omega) ?_)
      have hb : (if (runGridCfg e t i).halted then 1 else 0) ≤ uAlphaCard + uStateCard + 2 := by
        split <;> omega
      exact le_trans hb (hle_right (w + 1) _)⟩

private theorem mem_stdCompSet_cell (e t i j a : ℕ) (hi : i ≤ t) (hj : j ≤ 2 * t + e.size) :
    cantorPair 0 (cantorPair i (cantorPair j a)) ∈ (stdCompSet e t).1 ↔
      a = ((runGridCfg e t i).tape j).1 := by
  constructor
  · rintro ⟨i', _, ⟨j', _, heq⟩ | heq | heq | heq⟩
    · obtain ⟨_, h1⟩ := cantorPair_injective heq
      obtain ⟨hii, h2⟩ := cantorPair_injective h1
      obtain ⟨hjj, haa⟩ := cantorPair_injective h2
      subst hii; subst hjj; exact haa
    · exact absurd (cantorPair_injective heq).1 (by omega)
    · exact absurd (cantorPair_injective heq).1 (by omega)
    · exact absurd (cantorPair_injective heq).1 (by omega)
  · intro ha; subst ha
    exact ⟨i, hi, Or.inl ⟨j, hj, rfl⟩⟩

private theorem mem_stdCompSet_head (e t i h : ℕ) (hi : i ≤ t) :
    cantorPair 1 (cantorPair i h) ∈ (stdCompSet e t).1 ↔ h = (runGridCfg e t i).head := by
  constructor
  · rintro ⟨i', _, ⟨_, _, heq⟩ | heq | heq | heq⟩
    · exact absurd (cantorPair_injective heq).1 (by omega)
    · obtain ⟨_, h1⟩ := cantorPair_injective heq
      obtain ⟨hii, hhh⟩ := cantorPair_injective h1
      subst hii; exact hhh
    · exact absurd (cantorPair_injective heq).1 (by omega)
    · exact absurd (cantorPair_injective heq).1 (by omega)
  · intro hh; subst hh
    exact ⟨i, hi, Or.inr (Or.inl rfl)⟩

private theorem mem_stdCompSet_state (e t i q : ℕ) (hi : i ≤ t) :
    cantorPair 2 (cantorPair i q) ∈ (stdCompSet e t).1 ↔ q = (runGridCfg e t i).state.1 := by
  constructor
  · rintro ⟨i', _, ⟨_, _, heq⟩ | heq | heq | heq⟩
    · exact absurd (cantorPair_injective heq).1 (by omega)
    · exact absurd (cantorPair_injective heq).1 (by omega)
    · obtain ⟨_, h1⟩ := cantorPair_injective heq
      obtain ⟨hii, hqq⟩ := cantorPair_injective h1
      subst hii; exact hqq
    · exact absurd (cantorPair_injective heq).1 (by omega)
  · intro hq; subst hq
    exact ⟨i, hi, Or.inr (Or.inr (Or.inl rfl))⟩

private theorem mem_stdCompSet_halt (e t i b : ℕ) (hi : i ≤ t) :
    cantorPair 3 (cantorPair i b) ∈ (stdCompSet e t).1 ↔
      b = (if (runGridCfg e t i).halted then 1 else 0) := by
  constructor
  · rintro ⟨i', _, ⟨_, _, heq⟩ | heq | heq | heq⟩
    · exact absurd (cantorPair_injective heq).1 (by omega)
    · exact absurd (cantorPair_injective heq).1 (by omega)
    · exact absurd (cantorPair_injective heq).1 (by omega)
    · obtain ⟨_, h1⟩ := cantorPair_injective heq
      obtain ⟨hii, hbb⟩ := cantorPair_injective h1
      subst hii; exact hbb
  · intro hb; subst hb
    exact ⟨i, hi, Or.inr (Or.inr (Or.inr rfl))⟩

/-- `stdCompSet e t` satisfies `compFormula(e, t, stdCompSet e t)` in `StdModel`. -/
theorem stdModel_comp_stdCompSet (e t : ℕ) :
    compFormula.Realize StdModel ![e, t] ![stdCompSet e t] := by
  unfold compFormula
  rw [Formula.realize_and, Formula.realize_and]
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Well-formedness
    unfold compWfFormula
    rw [Formula.realize_bAllLe]
    intro i hi
    have hi_le : i ≤ t := by
      have : i ≤ t + 1 ∧ i ≠ t + 1 := hi
      omega
    simp only [Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bExLe,
      Formula.realize_bAllNum,
      Formula.realize_bExNum, Formula.realize_eq, Formula.realize_mem,
        Formula.realize_imp, cellAtom, headAtom, stateAtom, haltAtom,
      BATerm.eval_var, BATerm.eval_add,
        BATerm.eval_len, eval_natConst_std, eval_pair_std, Fin.cons_zero, fin_cons_one,
          fin_cons_two,
      fin_cons_three, Matrix.cons_val_zero, Matrix.cons_val_one, gridMax,
      stdModel_one, stdModel_add, stdModel_len, stdModel_le, stdModel_mem]
    refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro j hj
      have hj_le : j ≤ 2 * t + e.size := by omega
      refine ⟨⟨((runGridCfg e t i).tape j).1, ⟨le_of_lt ((runGridCfg e t i).tape j).2,
        Nat.ne_of_lt ((runGridCfg e t i).tape j).2⟩,
        (mem_stdCompSet_cell e t i j _ hi_le hj_le).mpr rfl⟩, ?_⟩
      intro a₁ _ a₂ _ ⟨h1, h2⟩
      rw [mem_stdCompSet_cell e t i j a₁ hi_le hj_le] at h1
      rw [mem_stdCompSet_cell e t i j a₂ hi_le hj_le] at h2
      omega
    · refine ⟨(runGridCfg e t i).head, ?_, (mem_stdCompSet_head e t i _ hi_le).mpr rfl⟩
      have := runGridCfg_head_le e t i; omega
    · intro h₁ _ h₂ _ ⟨h1, h2⟩
      rw [mem_stdCompSet_head e t i h₁ hi_le] at h1
      rw [mem_stdCompSet_head e t i h₂ hi_le] at h2
      omega
    · refine ⟨(runGridCfg e t i).state.1,
        ⟨le_of_lt (runGridCfg e t i).state.2, Nat.ne_of_lt (runGridCfg e t i).state.2⟩,
        (mem_stdCompSet_state e t i _ hi_le).mpr rfl⟩
    · intro q₁ _ q₂ _ ⟨h1, h2⟩
      rw [mem_stdCompSet_state e t i q₁ hi_le] at h1
      rw [mem_stdCompSet_state e t i q₂ hi_le] at h2
      omega
    · refine ⟨if (runGridCfg e t i).halted then 1 else 0, ?_,
        (mem_stdCompSet_halt e t i _ hi_le).mpr rfl⟩
      cases (runGridCfg e t i).halted <;> simp
    · intro b₁ _ b₂ _ ⟨h1, h2⟩
      rw [mem_stdCompSet_halt e t i b₁ hi_le] at h1
      rw [mem_stdCompSet_halt e t i b₂ hi_le] at h2
      omega
  · -- 2. Initial configuration
    simp only [Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
      Formula.realize_eq, Formula.realize_mem, Formula.realize_imp,
      Formula.realize_or, Formula.realize_lt, Formula.realize_not,
      cellAtom, headAtom, stateAtom, haltAtom, BATerm.eval_var, BATerm.eval_zero,
        BATerm.eval_add, BATerm.eval_len, eval_natConst_std, eval_pair_std,
      Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, gridMax, stdModel_zero, stdModel_one, stdModel_add, stdModel_len,
      stdModel_le, stdModel_mem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (mem_stdCompSet_head e t 0 t (Nat.zero_le t)).mpr rfl
    · exact (mem_stdCompSet_state e t 0 uInitState (Nat.zero_le t)).mpr rfl
    · exact (mem_stdCompSet_halt e t 0 0 (Nat.zero_le t)).mpr rfl
    · intro j hj
      have hj_le : j ≤ 2 * t + e.size := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro hjt
        rw [mem_stdCompSet_cell e t 0 j uSymCons (Nat.zero_le t) hj_le]
        simp [runGridCfg, initGridCfg, hjt]
      · intro k hk hjk
        have hk_lt : k < e.size := Nat.lt_of_le_of_ne hk.1 hk.2
        have hjt : j ≠ t := by omega
        have hj_in : t < j ∧ j ≤ t + e.size := by omega
        have hk_eq : t + e.size - j = k := by omega
        have hbit : (bitIsOne (m := 1) (BATerm.var (n := 4) 2) (BATerm.var 0)).Realize StdModel
            (Fin.cons k (Fin.cons j ![e, t])) ![stdCompSet e t] ↔ e.testBit k = true := by
          simpa [BATerm.eval_var, BATerm.eval_zero, BATerm.eval_one, BATerm.eval_add,
            BATerm.eval_mul, BATerm.eval_len, Fin.cons_zero, fin_cons_one,
              fin_cons_two] using realize_bitIsOne_std
            (Fin.cons k (Fin.cons j ![e, t])) ![stdCompSet e t] (BATerm.var 2) (BATerm.var 0) hk_lt
        constructor
        · intro hb1
          have htb : e.testBit k = true := hbit.mp hb1
          rw [mem_stdCompSet_cell e t 0 j uSymBit1 (Nat.zero_le t) hj_le]
          simp [runGridCfg, initGridCfg, hjt, hj_in, hk_eq, htb]
        · intro hb0
          have htb : e.testBit k = false := by
            cases h : e.testBit k
            · rfl
            · exact False.elim (hb0 (hbit.mpr h))
          rw [mem_stdCompSet_cell e t 0 j uSymBit0 (Nat.zero_le t) hj_le]
          simp [runGridCfg, initGridCfg, hjt, hj_in, hk_eq, htb]
      · intro hout
        have hjt : j ≠ t := by omega
        have hnot : ¬ (t < j ∧ j ≤ t + e.size) := by omega
        rw [mem_stdCompSet_cell e t 0 j uBlank (Nat.zero_le t) hj_le]
        simp [runGridCfg, initGridCfg, hjt, hnot]
  · -- 3. Transitions
    rw [Formula.realize_bAllNum]
    intro i hi
    have hi_lt : i < t := Nat.lt_of_le_of_ne hi.1 hi.2
    have hi_le : i ≤ t := le_of_lt hi_lt
    have hi1_le : i + 1 ≤ t := hi_lt
    rw [Formula.realize_and]
    constructor
    · -- Freeze when halted = 1
      intro hh
      have hhalt : (runGridCfg e t i).halted = true := by
        have h1 : 1 = if (runGridCfg e t i).halted then 1 else 0 :=
          (mem_stdCompSet_halt e t i 1 hi_le).mp hh
        cases h : (runGridCfg e t i).halted <;> simp [h] at h1 ⊢
      have hstep : runGridCfg e t (i + 1) = runGridCfg e t i := by
        simp [runGridCfg, stepGridCfg, hhalt]
      simp only [Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
        Formula.realize_mem, Formula.realize_imp,
        cellAtom, headAtom, stateAtom, haltAtom, BATerm.eval_var, BATerm.eval_one,
          BATerm.eval_add, BATerm.eval_len, eval_natConst_std, eval_pair_std,
        Fin.cons_zero, fin_cons_one, fin_cons_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        gridMax, stdModel_one, stdModel_add, stdModel_len, stdModel_le, stdModel_mem]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (mem_stdCompSet_halt e t (i + 1) 1 hi1_le).mpr (by rw [hstep, hhalt]; rfl)
      · intro h _ hmem
        rw [mem_stdCompSet_head e t i h hi_le] at hmem
        exact (mem_stdCompSet_head e t (i + 1) h hi1_le).mpr (by rw [hstep]; exact hmem)
      · intro q _ hmem
        rw [mem_stdCompSet_state e t i q hi_le] at hmem
        exact (mem_stdCompSet_state e t (i + 1) q hi1_le).mpr (by rw [hstep]; exact hmem)
      · intro j hj a _ hmem
        have hj_le : j ≤ 2 * t + e.size := by omega
        rw [mem_stdCompSet_cell e t i j a hi_le hj_le] at hmem
        exact (mem_stdCompSet_cell e t (i + 1) j a hi1_le hj_le).mpr (by rw [hstep]; exact hmem)
    · -- Active step
      rw [Formula.realize_bAllLe]
      intro h hh
      have hh_le : h ≤ 2 * t + e.size := by
        change h ≤ (t + t + e.size) + 1 ∧ h ≠ (t + t + e.size) + 1 at hh; omega
      rw [realize_bigAnd]
      intro ψ hψ
      rw [List.mem_map] at hψ
      rcases hψ with ⟨⟨q, a⟩, _, rfl⟩
      intro hguard
      simp only [Formula.realize_and, Formula.realize_mem,
        cellAtom, headAtom, stateAtom, haltAtom,
        BATerm.eval_var, BATerm.eval_zero,
          eval_natConst_std, eval_pair_std, Fin.cons_zero, fin_cons_one,
        Matrix.cons_val_zero, stdModel_zero, stdModel_mem] at hguard
      rcases hguard with ⟨hhalt0, hhead, hstate, hcell⟩
      have hhalt : (runGridCfg e t i).halted = false := by
        have h0 := (mem_stdCompSet_halt e t i 0 hi_le).mp hhalt0
        cases hc : (runGridCfg e t i).halted <;> simp [hc] at h0 ⊢
      have hhead_eq : h = (runGridCfg e t i).head := (mem_stdCompSet_head e t i h hi_le).mp hhead
      have hstate_eq : q = (runGridCfg e t i).state :=
        Fin.ext ((mem_stdCompSet_state e t i q.1 hi_le).mp hstate)
      have hcell_eq : a = (runGridCfg e t i).tape h :=
        Fin.ext ((mem_stdCompSet_cell e t i h a.1 hi_le hh_le).mp hcell)
      have hrun : runGridCfg e t (i + 1) = stepGridCfg (2 * t + e.size) (runGridCfg e t i) := rfl
      cases hut : uTrans q a with
      | none =>
        have hnext : runGridCfg e t (i + 1) = { runGridCfg e t i with halted := true } := by
          simp only [hrun, stepGridCfg, hhalt, Bool.false_eq_true, ↓reduceIte, ← hstate_eq,
            ← hhead_eq, ← hcell_eq, hut]
        simp only [Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
          Formula.realize_mem, Formula.realize_imp,
          cellAtom, headAtom, stateAtom, haltAtom, BATerm.eval_var,
            BATerm.eval_one, BATerm.eval_add, BATerm.eval_len, eval_natConst_std,
              eval_pair_std,
          Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, gridMax, stdModel_one, stdModel_add, stdModel_len, stdModel_le,
          stdModel_mem]
        refine ⟨(mem_stdCompSet_halt e t (i + 1) 1 hi1_le).mpr (by rw [hnext]; rfl),
          (mem_stdCompSet_head e t (i + 1) h hi1_le).mpr (by rw [hnext]; exact hhead_eq),
          (mem_stdCompSet_state e t (i + 1) q.1 hi1_le).mpr
            (by rw [hnext]; exact congrArg Fin.val hstate_eq), ?_⟩
        intro j hj b _ hmem
        have hj_le : j ≤ 2 * t + e.size := by omega
        rw [mem_stdCompSet_cell e t i j b hi_le hj_le] at hmem
        exact (mem_stdCompSet_cell e t (i + 1) j b hi1_le hj_le).mpr (by rw [hnext]; exact hmem)
      | some p =>
        rcases p with ⟨q', st⟩
        cases st with
        | write b' =>
          have hnext : runGridCfg e t (i + 1) =
              { runGridCfg e t i with
                state := q'
                tape := fun j => if j = (runGridCfg e t i).head then b'
                  else (runGridCfg e t i).tape j } := by
            simp only [hrun, stepGridCfg, hhalt, Bool.false_eq_true, ↓reduceIte, ← hstate_eq,
              ← hhead_eq, ← hcell_eq, hut]
          simp only [Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
            Formula.realize_eq, Formula.realize_mem, Formula.realize_imp,
            Formula.realize_not, cellAtom, headAtom, stateAtom, haltAtom, BATerm.eval_var,
              BATerm.eval_zero, BATerm.eval_one, BATerm.eval_add, BATerm.eval_len,
            eval_natConst_std, eval_pair_std, Fin.cons_zero, fin_cons_one, fin_cons_two,
            fin_cons_three, Matrix.cons_val_zero, Matrix.cons_val_one, gridMax,
            stdModel_zero, stdModel_one, stdModel_add, stdModel_len, stdModel_le, stdModel_mem]
          refine ⟨(mem_stdCompSet_halt e t (i + 1) 0 hi1_le).mpr (by rw [hnext]; simp [hhalt]),
            (mem_stdCompSet_head e t (i + 1) h hi1_le).mpr (by rw [hnext]; exact hhead_eq),
            (mem_stdCompSet_state e t (i + 1) q'.1 hi1_le).mpr (by rw [hnext]),
            (mem_stdCompSet_cell e t (i + 1) h b'.1 hi1_le hh_le).mpr
              (by rw [hnext]; simp [hhead_eq]), ?_⟩
          intro j hj hjne b _ hmem
          have hj_le : j ≤ 2 * t + e.size := by omega
          rw [mem_stdCompSet_cell e t i j b hi_le hj_le] at hmem
          exact (mem_stdCompSet_cell e t (i + 1) j b hi1_le hj_le).mpr
            (by rw [hnext]; simp [← hhead_eq, hjne, hmem])
        | move d =>
          cases d with
          | left =>
            have hnext : runGridCfg e t (i + 1) =
                { runGridCfg e t i with state := q', head := (runGridCfg e t i).head - 1 } := by
              simp only [hrun, stepGridCfg, hhalt, Bool.false_eq_true, ↓reduceIte, ← hstate_eq,
                ← hhead_eq, ← hcell_eq, hut]
            simp only [Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
              Formula.realize_eq, Formula.realize_mem, Formula.realize_imp,
                cellAtom, headAtom, stateAtom, haltAtom, BATerm.eval_var, BATerm.eval_zero,
                  BATerm.eval_one, BATerm.eval_add, BATerm.eval_len,
              eval_natConst_std, eval_pair_std, Fin.cons_zero, fin_cons_one, fin_cons_two,
              fin_cons_three, Matrix.cons_val_zero, Matrix.cons_val_one, gridMax, stdModel_zero,
              stdModel_one, stdModel_add, stdModel_len, stdModel_le, stdModel_mem]
            refine ⟨(mem_stdCompSet_halt e t (i + 1) 0 hi1_le).mpr (by rw [hnext]; simp [hhalt]),
              ⟨fun hh0 => (mem_stdCompSet_head e t (i + 1) 0 hi1_le).mpr
                  (by rw [hnext, ← hhead_eq, hh0]),
                fun h' _ hh' => (mem_stdCompSet_head e t (i + 1) h' hi1_le).mpr
                  (by simp only [hnext]; rw [← hhead_eq]; omega)⟩,
              (mem_stdCompSet_state e t (i + 1) q'.1 hi1_le).mpr (by rw [hnext]), ?_⟩
            intro j hj b _ hmem
            have hj_le : j ≤ 2 * t + e.size := by omega
            rw [mem_stdCompSet_cell e t i j b hi_le hj_le] at hmem
            exact (mem_stdCompSet_cell e t (i + 1) j b hi1_le hj_le).mpr
              (by rw [hnext]; exact hmem)
          | right =>
            have hnext : runGridCfg e t (i + 1) =
                { runGridCfg e t i with
                  state := q'
                  head := if (runGridCfg e t i).head < 2 * t + e.size
                    then (runGridCfg e t i).head + 1 else 2 * t + e.size } := by
              simp only [hrun, stepGridCfg, hhalt, Bool.false_eq_true, ↓reduceIte, ← hstate_eq,
                ← hhead_eq, ← hcell_eq, hut]
            simp only [Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
              Formula.realize_eq, Formula.realize_mem, Formula.realize_imp,
                Formula.realize_lt, cellAtom, headAtom, stateAtom, haltAtom,
              BATerm.eval_var, BATerm.eval_zero, BATerm.eval_one, BATerm.eval_add,
                BATerm.eval_len, eval_natConst_std, eval_pair_std, Fin.cons_zero, fin_cons_one,
              fin_cons_two, fin_cons_three, Matrix.cons_val_zero, Matrix.cons_val_one, gridMax,
              stdModel_zero, stdModel_one, stdModel_add, stdModel_len, stdModel_le, stdModel_mem]
            refine ⟨(mem_stdCompSet_halt e t (i + 1) 0 hi1_le).mpr (by rw [hnext]; simp [hhalt]),
              ⟨fun hhw => (mem_stdCompSet_head e t (i + 1) (t + t + e.size) hi1_le).mpr
                  (by simp only [hnext]; rw [← hhead_eq, hhw]; split <;> omega),
                fun hltw => (mem_stdCompSet_head e t (i + 1) (h + 1) hi1_le).mpr
                  (by simp only [hnext]; rw [← hhead_eq]; split <;> omega)⟩,
              (mem_stdCompSet_state e t (i + 1) q'.1 hi1_le).mpr (by rw [hnext]), ?_⟩
            intro j hj b _ hmem
            have hj_le : j ≤ 2 * t + e.size := by omega
            rw [mem_stdCompSet_cell e t i j b hi_le hj_le] at hmem
            exact (mem_stdCompSet_cell e t (i + 1) j b hi1_le hj_le).mpr
              (by rw [hnext]; exact hmem)

/-- The axiom `Exp` holds in `StdModel`, hence belongs to
$\forall\tilde\Sigma^{1,b}_1(\mathbb{N})$. -/
theorem stdModel_models_expAxiom : expAxiom.Realize StdModel Fin.elim0 Fin.elim0 := by
  intro t e
  rw [Formula.realize_exSet]
  refine ⟨stdCompSet e t, ?_⟩
  have h := stdModel_comp_stdCompSet e t
  convert h using 1
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i; rfl

theorem expAxiom_mem_forallSigmaTilde1b1True : expAxiom ∈ ForallSigmaTilde1b1True :=
  ⟨isForallSigmaTilde1b1_expAxiom, stdModel_models_expAxiom⟩

/-! ### Uniqueness of computation in $V^0_2$ -/

/-- In any model of $V^0_2$, any two computations `W₁, W₂` satisfying `comp(e, t, W)` agree on
their acceptance bit at time `t` (proved by $\Sigma^{1,b}_0$-IND on time step `i ≤ t`). -/
theorem v02_comp_unique_accepts {N S : Type*} (M : TwoSortedStruct N S) (hM : M.Models V02)
    (e t : N) (W₁ W₂ : S)
    (h1 : compFormula.Realize M ![e, t] ![W₁])
    (h2 : compFormula.Realize M ![e, t] ![W₂]) :
    acceptsFormula.Realize M ![t] ![W₁] ↔ acceptsFormula.Realize M ![t] ![W₂] := by
  have hB : M.Models BASIC := fun σ hσ => hM σ (Or.inl (Or.inl hσ))
  -- Inductive Σ^{1,b}_0 formula agree(i, e, t; W₁, W₂)
  -- Num vars: 0 = i, 1 = e, 2 = t; Set vars: 0 = W₁, 1 = W₂
  let w3 : BATerm 3 := gridMax (BATerm.var 1) (BATerm.var 2)
  let αN {n} : BATerm n := BATerm.natConst uAlphaCard
  let qN {n} : BATerm n := BATerm.natConst uStateCard
  let agreeForm : Formula 3 2 :=
    Formula.and
      (Formula.bAllLe w3
        (Formula.bAllNum αN
          (Formula.iff
            (cellAtom (BATerm.var 2) (BATerm.var 1) (BATerm.var 0) 0)
            (cellAtom (BATerm.var 2) (BATerm.var 1) (BATerm.var 0) 1))))
      (Formula.and
        (Formula.bAllLe w3
          (Formula.iff
            (headAtom (BATerm.var 1) (BATerm.var 0) 0)
            (headAtom (BATerm.var 1) (BATerm.var 0) 1)))
        (Formula.and
          (Formula.bAllNum qN
            (Formula.iff
              (stateAtom (BATerm.var 1) (BATerm.var 0) 0)
              (stateAtom (BATerm.var 1) (BATerm.var 0) 1)))
          (Formula.bAllNum (BATerm.natConst 2)
            (Formula.iff
              (haltAtom (BATerm.var 1) (BATerm.var 0) 0)
              (haltAtom (BATerm.var 1) (BATerm.var 0) 1)))))
  have hAgreeSig : IsSigma1b0 agreeForm :=
    (IsSigma1b0.bAllLe _ (IsSigma1b0.bAllNum _ ((IsSigma1b0.mem _ _).iff (IsSigma1b0.mem _ _)))).and
      ((IsSigma1b0.bAllLe _ ((IsSigma1b0.mem _ _).iff (IsSigma1b0.mem _ _))).and
        ((IsSigma1b0.bAllNum _ ((IsSigma1b0.mem _ _).iff (IsSigma1b0.mem _ _))).and
          (IsSigma1b0.bAllNum _ ((IsSigma1b0.mem _ _).iff (IsSigma1b0.mem _ _)))))
  have hInd := hM (IndAxiom agreeForm) (Or.inl (Or.inr ⟨2, 2, agreeForm, hAgreeSig, rfl⟩))
  rw [realize_indAxiom] at hInd
  -- Unpack h1 and h2
  unfold compFormula at h1 h2
  rw [Formula.realize_and, Formula.realize_and] at h1 h2
  rcases h1 with ⟨hwf1, hinit1, htr1⟩
  rcases h2 with ⟨hwf2, hinit2, htr2⟩
  let W : N := M.add (M.add t t) (M.len e)
  have hle_W : ∀ a, (M.le a (M.add W M.one) ∧ a ≠ M.add W M.one) ↔ M.le a W :=
    fun a => basic_lt_add_one_iff M hB a W
  have hle_t : ∀ a, (M.le a (M.add t M.one) ∧ a ≠ M.add t M.one) ↔ M.le a t :=
    fun a => basic_lt_add_one_iff M hB a t
  -- Helper notation for atoms
  let cellM (s : S) (i j a : N) : Prop :=
    M.mem (pairVal M (numVal M 0) (pairVal M i (pairVal M j a))) s
  let headM (s : S) (i h : N) : Prop :=
    M.mem (pairVal M (numVal M 1) (pairVal M i h)) s
  let stateM (s : S) (i q : N) : Prop :=
    M.mem (pairVal M (numVal M 2) (pairVal M i q)) s
  let haltM (s : S) (i b : N) : Prop :=
    M.mem (pairVal M (numVal M 3) (pairVal M i b)) s
  -- Helper: from uniqueness in W₁ and W₂, if both hold for the same unique value then they agree
  have hEqOfUniq : ∀ {P₁ P₂ : N → Prop} (Bnd : N → Prop),
      (∀ x, Bnd x → ∀ y, Bnd y → P₁ x → P₁ y → x = y) →
      (∀ x, Bnd x → ∀ y, Bnd y → P₂ x → P₂ y → x = y) →
      (∃ v, Bnd v ∧ P₁ v ∧ P₂ v) →
      ∀ x, Bnd x → (P₁ x ↔ P₂ x) := by
    rintro P₁ P₂ Bnd hu1 hu2 ⟨v, hv, h1v, h2v⟩ x hx
    exact ⟨fun h1x => by rwa [hu1 x hx v hv h1x h1v],
      fun h2x => by rwa [hu2 x hx v hv h2x h2v]⟩
  -- Unpack wf for any i ≤ t
  have hwf_at : ∀ {s : S},
      compWfFormula.Realize M ![e, t] ![s] →
      ∀ i, M.le i t →
        (∀ j, M.le j W →
          (∃ a, (M.le a (numVal M uAlphaCard) ∧ a ≠ numVal M uAlphaCard) ∧ cellM s i j a) ∧
          (∀ a₁, (M.le a₁ (numVal M uAlphaCard) ∧ a₁ ≠ numVal M uAlphaCard) →
           ∀ a₂, (M.le a₂ (numVal M uAlphaCard) ∧ a₂ ≠ numVal M uAlphaCard) →
           cellM s i j a₁ → cellM s i j a₂ → a₁ = a₂)) ∧
        ((∃ h, M.le h W ∧ headM s i h) ∧
          (∀ h₁, M.le h₁ W → ∀ h₂, M.le h₂ W → headM s i h₁ → headM s i h₂ → h₁ = h₂)) ∧
        ((∃ q, (M.le q (numVal M uStateCard) ∧ q ≠ numVal M uStateCard) ∧ stateM s i q) ∧
          (∀ q₁, (M.le q₁ (numVal M uStateCard) ∧ q₁ ≠ numVal M uStateCard) →
           ∀ q₂, (M.le q₂ (numVal M uStateCard) ∧ q₂ ≠ numVal M uStateCard) →
           stateM s i q₁ → stateM s i q₂ → q₁ = q₂)) ∧
        ((∃ b, (M.le b (numVal M 2) ∧ b ≠ numVal M 2) ∧ haltM s i b) ∧
          (∀ b₁, (M.le b₁ (numVal M 2) ∧ b₁ ≠ numVal M 2) →
           ∀ b₂, (M.le b₂ (numVal M 2) ∧ b₂ ≠ numVal M 2) →
           haltM s i b₁ → haltM s i b₂ → b₁ = b₂)) := by
    intro s hwf i hi
    unfold compWfFormula at hwf
    rw [Formula.realize_bAllLe] at hwf
    have hi' := hwf i ((hle_t i).mpr hi)
    simp only [Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bExLe,
      Formula.realize_bAllNum,
      Formula.realize_bExNum, Formula.realize_eq, Formula.realize_mem,
        Formula.realize_imp, cellAtom, headAtom, stateAtom, haltAtom,
      BATerm.eval_var, BATerm.eval_add,
        BATerm.eval_len, numVal_eq_eval, pairVal_eq_eval, Fin.cons_zero, fin_cons_one, fin_cons_two,
      fin_cons_three, Matrix.cons_val_zero, Matrix.cons_val_one, gridMax,
      basic_lt_add_one_iff M hB] at hi'
    rcases hi' with ⟨hc, ⟨hh1, hh2⟩, ⟨hq1, hq2⟩, ⟨hb1, hb2⟩⟩
    exact ⟨fun j hj => ⟨(hc j hj).1,
        fun a₁ ha₁ a₂ ha₂ h1a h2a => (hc j hj).2 a₁ ha₁ a₂ ha₂ ⟨h1a, h2a⟩⟩,
      ⟨hh1, fun h₁ hh₁ h₂ hh₂ h1h h2h => hh2 h₁ hh₁ h₂ hh₂ ⟨h1h, h2h⟩⟩,
      ⟨hq1, fun q₁ hq₁ q₂ hq₂ h1q h2q => hq2 q₁ hq₁ q₂ hq₂ ⟨h1q, h2q⟩⟩,
      ⟨hb1, fun b₁ hb₁ b₂ hb₂ h1b h2b => hb2 b₁ hb₁ b₂ hb₂ ⟨h1b, h2b⟩⟩⟩
  -- Semantic form of agreeForm at step i
  have hAgree_iff : ∀ i, agreeForm.Realize M (Fin.cons i ![e, t]) ![W₁, W₂] ↔
      (∀ j, M.le j W → ∀ a, (M.le a (numVal M uAlphaCard) ∧ a ≠ numVal M uAlphaCard) →
        (cellM W₁ i j a ↔ cellM W₂ i j a)) ∧
      (∀ h, M.le h W → (headM W₁ i h ↔ headM W₂ i h)) ∧
      (∀ q, (M.le q (numVal M uStateCard) ∧ q ≠ numVal M uStateCard) →
        (stateM W₁ i q ↔ stateM W₂ i q)) ∧
      (∀ b, (M.le b (numVal M 2) ∧ b ≠ numVal M 2) → (haltM W₁ i b ↔ haltM W₂ i b)) := by
    intro i
    simp only [agreeForm, w3, αN, qN, Formula.realize_and, Formula.realize_bAllLe,
      Formula.realize_bAllNum,
      Formula.realize_iff, cellAtom, headAtom, stateAtom, haltAtom,
        Formula.realize_mem,
      BATerm.eval_var, BATerm.eval_add,
        BATerm.eval_len, numVal_eq_eval, pairVal_eq_eval, Fin.cons_zero, fin_cons_one, fin_cons_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, gridMax, basic_lt_add_one_iff M hB]
    rfl
  -- Apply induction to get agreeForm at step t
  have hAgreeT : agreeForm.Realize M (Fin.cons t ![e, t]) ![W₁, W₂] := by
    refine hInd ![e, t] ![W₁, W₂] t ?_ ?_
    · -- Base case i = 0
      rw [hAgree_iff]
      have h0le : M.le M.zero t := basic_zero_le M hB t
      rcases hwf_at hwf1 M.zero h0le with ⟨hc1, ⟨_, hh1u⟩, ⟨_, hq1u⟩, ⟨_, hb1u⟩⟩
      rcases hwf_at hwf2 M.zero h0le with ⟨hc2, ⟨_, hh2u⟩, ⟨_, hq2u⟩, ⟨_, hb2u⟩⟩
      simp only [Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
        Formula.realize_eq, Formula.realize_mem, Formula.realize_imp,
        Formula.realize_or, Formula.realize_lt, Formula.realize_not,
        cellAtom, headAtom, stateAtom, haltAtom, BATerm.eval_var, BATerm.eval_zero,
          BATerm.eval_add, BATerm.eval_len, numVal_eq_eval, pairVal_eq_eval,
        Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, gridMax, basic_lt_add_one_iff M hB] at hinit1 hinit2
      rcases hinit1 with ⟨hiH1, hiS1, hiB1, hiT1⟩
      rcases hinit2 with ⟨hiH2, hiS2, hiB2, hiT2⟩
      have htW : M.le t W :=
        basic_le_trans M hB (basic_le_add_right M hB t t) (basic_le_add_right M hB _ _)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        refine hEqOfUniq (fun a => M.le a (numVal M uAlphaCard) ∧ a ≠ numVal M uAlphaCard)
          (hc1 j hj).2 (hc2 j hj).2 ?_
        -- Determine which symbol cell (0, j) has
        by_cases hjt : j = t
        · exact ⟨numVal M uSymCons, numVal_lt_of_lt M hB (equivUAlpha _).2,
            (hiT1 j hj).1 hjt, (hiT2 j hj).1 hjt⟩
        · rcases basic_le_total M hB j t with hjle | htle
          · exact ⟨numVal M uBlank, numVal_lt_of_lt M hB (equivUAlpha _).2,
              (hiT1 j hj).2.2 (Or.inl ⟨hjle, hjt⟩), (hiT2 j hj).2.2 (Or.inl ⟨hjle, hjt⟩)⟩
          · rcases basic_le_total M hB j (M.add t (M.len e)) with hjin | hjout
            · have hsub : ∀ z a, M.le a z → ∃ d, M.le d z ∧ M.add a d = z := by
                let subForm : Formula 1 0 :=
                  Formula.bAllLe (BATerm.var 0)
                    (Formula.bExLe (BATerm.var 1)
                      (Formula.eq (BATerm.add (BATerm.var 1) (BATerm.var 0)) (BATerm.var 2)))
                have hsubSig : IsSigma1b0 subForm :=
                  IsSigma1b0.bAllLe _ (IsSigma1b0.bExLe _ (IsSigma1b0.eq _ _))
                have hsubInd := hM (IndAxiom subForm)
                  (Or.inl (Or.inr ⟨0, 0, subForm, hsubSig, rfl⟩))
                rw [realize_indAxiom] at hsubInd
                intro z
                have hz := hsubInd Fin.elim0 Fin.elim0 z ?_ ?_
                · simp only [subForm, Formula.realize_bAllLe, Formula.realize_bExLe,
                    Formula.realize_eq, BATerm.eval_var, BATerm.eval_add, Fin.cons_zero,
                    fin_cons_one, fin_cons_two, basic_lt_add_one_iff M hB] at hz
                  exact hz
                · simp only [subForm, Formula.realize_bAllLe, Formula.realize_bExLe,
                    Formula.realize_eq, BATerm.eval_var, BATerm.eval_add, Fin.cons_zero,
                    fin_cons_one, fin_cons_two, basic_lt_add_one_iff M hB]
                  intro a ha
                  have ha0 : a = M.zero := basic_le_antisymm M hB ha (basic_zero_le M hB a)
                  exact ⟨M.zero, basic_le_refl M hB _, by rw [ha0, basic_add_zero M hB]⟩
                · intro y _ hy
                  simp only [subForm, Formula.realize_bAllLe, Formula.realize_bExLe,
                    Formula.realize_eq, BATerm.eval_var, BATerm.eval_add, Fin.cons_zero,
                    fin_cons_one, fin_cons_two, basic_lt_add_one_iff M hB] at hy ⊢
                  intro a ha
                  rcases (basic_le_add_one_iff M hB a y).mp ha with hale | haeq
                  · obtain ⟨d, hd, hadd⟩ := hy a hale
                    refine ⟨M.add d M.one, (basic_add_le_add_right_iff M hB d y M.one).mp hd, ?_⟩
                    rw [← basic_add_assoc M hB, hadd]
                  · exact ⟨M.zero, basic_zero_le M hB _, by rw [haeq, basic_add_zero M hB]⟩
              obtain ⟨k, _, hjk⟩ := hsub (M.add t (M.len e)) j hjin
              have hk_lt : M.le k (M.len e) ∧ k ≠ M.len e := by
                have hk_le : M.le k (M.len e) := by
                  have h1 : M.le (M.add t k) (M.add j k) :=
                    (basic_add_le_add_right_iff M hB t j k).mp htle
                  rw [hjk, basic_add_comm M hB t k, basic_add_comm M hB t (M.len e)] at h1
                  exact (basic_add_le_add_right_iff M hB k (M.len e) t).mpr h1
                refine ⟨hk_le, fun hkeq => hjt ?_⟩
                rw [hkeq] at hjk
                exact basic_add_right_cancel M hB hjk
              by_cases hb : (bitIsOne (m := 1) (BATerm.var (n := 4) 2) (BATerm.var 0)).Realize M
                  (Fin.cons k (Fin.cons j ![e, t])) ![W₁]
              · have hb2 : (bitIsOne (m := 1) (BATerm.var (n := 4) 2) (BATerm.var 0)).Realize M
                    (Fin.cons k (Fin.cons j ![e, t])) ![W₂] := by
                  simpa [bitIsOne, Formula.realize_bExLe, Formula.realize_bExNum,
                    Formula.realize_and,
                    Formula.realize_eq, Formula.realize_le, Formula.realize_mem,
                      Formula.realize_imp] using hb
                exact ⟨numVal M uSymBit1, numVal_lt_of_lt M hB (equivUAlpha _).2,
                  ((hiT1 j hj).2.1 k hk_lt hjk).1 hb, ((hiT2 j hj).2.1 k hk_lt hjk).1 hb2⟩
              · have hb2 : ¬ (bitIsOne (m := 1) (BATerm.var (n := 4) 2) (BATerm.var 0)).Realize M
                    (Fin.cons k (Fin.cons j ![e, t])) ![W₂] := by
                  intro h2b
                  exact hb (by simpa [bitIsOne, Formula.realize_bExLe, Formula.realize_bExNum,
                    Formula.realize_and, Formula.realize_eq, Formula.realize_le,
                      Formula.realize_mem, Formula.realize_imp] using h2b)
                exact ⟨numVal M uSymBit0, numVal_lt_of_lt M hB (equivUAlpha _).2,
                  ((hiT1 j hj).2.1 k hk_lt hjk).2 hb, ((hiT2 j hj).2.1 k hk_lt hjk).2 hb2⟩
            · by_cases hjeq : j = M.add t (M.len e)
              · -- j = t + |e|, k = 0 < |e| (since j ≠ t, |e| ≠ 0)
                have hlen0 : M.len e ≠ M.zero := by
                  intro h0; rw [h0, basic_add_zero M hB] at hjeq; exact hjt hjeq
                have hk_lt : M.le M.zero (M.len e) ∧ M.zero ≠ M.len e :=
                  ⟨basic_zero_le M hB _, hlen0.symm⟩
                have hjk : M.add j M.zero = M.add t (M.len e) := by
                  rw [basic_add_zero M hB, hjeq]
                by_cases hb : (bitIsOne (m := 1) (BATerm.var (n := 4) 2) (BATerm.var 0)).Realize M
                    (Fin.cons M.zero (Fin.cons j ![e, t])) ![W₁]
                · have hb2 : (bitIsOne (m := 1) (BATerm.var (n := 4) 2) (BATerm.var 0)).Realize M
                      (Fin.cons M.zero (Fin.cons j ![e, t])) ![W₂] := by
                    simpa [bitIsOne, Formula.realize_bExLe, Formula.realize_bExNum,
                      Formula.realize_and,
                      Formula.realize_eq, Formula.realize_le, Formula.realize_mem,
                        Formula.realize_imp] using hb
                  exact ⟨numVal M uSymBit1, numVal_lt_of_lt M hB (equivUAlpha _).2,
                    ((hiT1 j hj).2.1 M.zero hk_lt hjk).1 hb,
                    ((hiT2 j hj).2.1 M.zero hk_lt hjk).1 hb2⟩
                · have hb2 : ¬ (bitIsOne (m := 1) (BATerm.var (n := 4) 2) (BATerm.var 0)).Realize M
                      (Fin.cons M.zero (Fin.cons j ![e, t])) ![W₂] := by
                    intro h2b
                    exact hb (by simpa [bitIsOne, Formula.realize_bExLe, Formula.realize_bExNum,
                      Formula.realize_and, Formula.realize_eq, Formula.realize_le,
                        Formula.realize_mem, Formula.realize_imp] using h2b)
                  exact ⟨numVal M uSymBit0, numVal_lt_of_lt M hB (equivUAlpha _).2,
                    ((hiT1 j hj).2.1 M.zero hk_lt hjk).2 hb,
                    ((hiT2 j hj).2.1 M.zero hk_lt hjk).2 hb2⟩
              · exact ⟨numVal M uBlank, numVal_lt_of_lt M hB (equivUAlpha _).2,
                  (hiT1 j hj).2.2 (Or.inr ⟨hjout, fun h => hjeq h.symm⟩),
                  (hiT2 j hj).2.2 (Or.inr ⟨hjout, fun h => hjeq h.symm⟩)⟩
      · exact hEqOfUniq (fun h => M.le h W) hh1u hh2u ⟨t, htW, hiH1, hiH2⟩
      · exact hEqOfUniq (fun q => M.le q (numVal M uStateCard) ∧ q ≠ numVal M uStateCard)
          hq1u hq2u ⟨numVal M uInitState, numVal_lt_of_lt M hB (equivUState _).2, hiS1, hiS2⟩
      · exact hEqOfUniq (fun b => M.le b (numVal M 2) ∧ b ≠ numVal M 2)
          hb1u hb2u ⟨M.zero, numVal_lt_of_lt M hB (by omega : 0 < 2), hiB1, hiB2⟩
    · -- Induction step i → i + 1 (for i < t)
      intro i hi hAg
      rw [hAgree_iff] at hAg ⊢
      rcases hAg with ⟨hAgC, hAgH, hAgS, hAgB⟩
      have hi1_le : M.le (M.add i M.one) t := (basic_lt_iff_add_one_le M hB i t).mp hi
      rcases hwf_at hwf1 i hi.1 with ⟨hc1i, ⟨⟨h, hhW, hh1⟩, _⟩, ⟨⟨q, hqlt, hq1⟩, _⟩,
        ⟨⟨b, hblt, hb1⟩, _⟩⟩
      rcases hwf_at hwf1 (M.add i M.one) hi1_le with ⟨hc1n, ⟨_, hh1nu⟩, ⟨_, hq1nu⟩, ⟨_, hb1nu⟩⟩
      rcases hwf_at hwf2 (M.add i M.one) hi1_le with ⟨hc2n, ⟨_, hh2nu⟩, ⟨_, hq2nu⟩, ⟨_, hb2nu⟩⟩
      have hh2 : headM W₂ i h := (hAgH h hhW).mp hh1
      have hq2 : stateM W₂ i q := (hAgS q hqlt).mp hq1
      have hb2 : haltM W₂ i b := (hAgB b hblt).mp hb1
      obtain ⟨⟨bj, hbj⟩, rfl⟩ := basic_lt_numVal M hB hblt
      rw [Formula.realize_bAllNum] at htr1 htr2
      have htr1i := htr1 i hi
      have htr2i := htr2 i hi
      rw [Formula.realize_and] at htr1i htr2i
      have h0lt2 : M.le (numVal M 0) (numVal M 2) ∧ numVal M 0 ≠ numVal M 2 :=
        numVal_lt_of_lt M hB (by omega : 0 < 2)
      have h1lt2 : M.le (numVal M 1) (numVal M 2) ∧ numVal M 1 ≠ numVal M 2 :=
        numVal_lt_of_lt M hB (by omega : 1 < 2)
      match bj, hbj with
      | 1, _ =>
        -- Halted: both freeze
        have hf1 := htr1i.1 hb1
        have hf2 := htr2i.1 hb2
        simp only [Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
          Formula.realize_mem, Formula.realize_imp,
          cellAtom, headAtom, stateAtom, haltAtom, BATerm.eval_var,
            BATerm.eval_one, BATerm.eval_add, BATerm.eval_len, numVal_eq_eval,
              pairVal_eq_eval,
          Fin.cons_zero, fin_cons_one, fin_cons_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          gridMax, basic_lt_add_one_iff M hB] at hf1 hf2
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j hj
          obtain ⟨a, haltA, ha1⟩ := (hc1i j hj).1
          have ha2 : cellM W₂ i j a := (hAgC j hj a haltA).mp ha1
          exact hEqOfUniq (fun a => M.le a (numVal M uAlphaCard) ∧ a ≠ numVal M uAlphaCard)
            (hc1n j hj).2 (hc2n j hj).2
            ⟨a, haltA, hf1.2.2.2 j hj a haltA ha1, hf2.2.2.2 j hj a haltA ha2⟩
        · exact hEqOfUniq (fun x => M.le x W) hh1nu hh2nu
            ⟨h, hhW, hf1.2.1 h hhW hh1, hf2.2.1 h hhW hh2⟩
        · exact hEqOfUniq (fun x => M.le x (numVal M uStateCard) ∧ x ≠ numVal M uStateCard)
            hq1nu hq2nu ⟨q, hqlt, hf1.2.2.1 q hqlt hq1, hf2.2.2.1 q hqlt hq2⟩
        · exact hEqOfUniq (fun x => M.le x (numVal M 2) ∧ x ≠ numVal M 2)
            hb1nu hb2nu ⟨M.one, h1lt2, hf1.1, hf2.1⟩
      | 0, _ =>
        -- Active step
        obtain ⟨a, haltA, ha1⟩ := (hc1i h hhW).1
        have ha2 : cellM W₂ i h a := (hAgC h hhW a haltA).mp ha1
        obtain ⟨qf, rfl⟩ := basic_lt_numVal M hB hqlt
        obtain ⟨af, rfl⟩ := basic_lt_numVal M hB haltA
        have hact1 := htr1i.2
        have hact2 := htr2i.2
        rw [Formula.realize_bAllLe] at hact1 hact2
        have hact1h := hact1 h ((hle_W h).mpr hhW)
        have hact2h := hact2 h ((hle_W h).mpr hhW)
        rw [realize_bigAnd] at hact1h hact2h
        have hmem_pair : (qf, af) ∈ (List.finRange uStateCard).flatMap (fun q =>
            (List.finRange uAlphaCard).map fun a => (q, a)) := by
          simp [List.mem_flatMap, List.mem_map, List.mem_finRange]
        have heff1 := hact1h _ (List.mem_map.mpr ⟨(qf, af), hmem_pair, rfl⟩)
        have heff2 := hact2h _ (List.mem_map.mpr ⟨(qf, af), hmem_pair, rfl⟩)
        have hguard1 : haltM W₁ i M.zero ∧ headM W₁ i h ∧
            stateM W₁ i (numVal M qf.1) ∧ cellM W₁ i h (numVal M af.1) := ⟨hb1, hh1, hq1, ha1⟩
        have hguard2 : haltM W₂ i M.zero ∧ headM W₂ i h ∧
            stateM W₂ i (numVal M qf.1) ∧ cellM W₂ i h (numVal M af.1) := ⟨hb2, hh2, hq2, ha2⟩
        have hE1 := heff1 (by
          simp only [Formula.realize_and,
            Formula.realize_mem, cellAtom, headAtom, stateAtom, haltAtom,
            BATerm.eval_var, BATerm.eval_zero,
              numVal_eq_eval, pairVal_eq_eval, Fin.cons_zero, fin_cons_one,
            Matrix.cons_val_zero]
          exact hguard1)
        have hE2 := heff2 (by
          simp only [Formula.realize_and,
            Formula.realize_mem, cellAtom, headAtom, stateAtom, haltAtom,
            BATerm.eval_var, BATerm.eval_zero,
              numVal_eq_eval, pairVal_eq_eval, Fin.cons_zero, fin_cons_one,
            Matrix.cons_val_zero]
          exact hguard2)
        cases hut : uTrans qf af with
        | none =>
          simp only [hut, Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
            Formula.realize_mem, Formula.realize_imp,
              cellAtom, headAtom, stateAtom, haltAtom, BATerm.eval_var,
                BATerm.eval_one, BATerm.eval_add, BATerm.eval_len, numVal_eq_eval,
            pairVal_eq_eval, Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, gridMax,
            basic_lt_add_one_iff M hB] at hE1 hE2
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro j hj
            obtain ⟨c, hclt, hc1j⟩ := (hc1i j hj).1
            have hc2j : cellM W₂ i j c := (hAgC j hj c hclt).mp hc1j
            exact hEqOfUniq (fun x => M.le x (numVal M uAlphaCard) ∧ x ≠ numVal M uAlphaCard)
              (hc1n j hj).2 (hc2n j hj).2
              ⟨c, hclt, hE1.2.2.2 j hj c hclt hc1j, hE2.2.2.2 j hj c hclt hc2j⟩
          · exact hEqOfUniq (fun x => M.le x W) hh1nu hh2nu ⟨h, hhW, hE1.2.1, hE2.2.1⟩
          · exact hEqOfUniq (fun x => M.le x (numVal M uStateCard) ∧ x ≠ numVal M uStateCard)
              hq1nu hq2nu ⟨numVal M qf.1, hqlt, hE1.2.2.1, hE2.2.2.1⟩
          · exact hEqOfUniq (fun x => M.le x (numVal M 2) ∧ x ≠ numVal M 2)
              hb1nu hb2nu ⟨M.one, h1lt2, hE1.1, hE2.1⟩
        | some p =>
          rcases p with ⟨q', st⟩
          cases st with
          | write b' =>
            simp only [hut, Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
              Formula.realize_eq, Formula.realize_mem, Formula.realize_imp,
                Formula.realize_not, cellAtom, headAtom, stateAtom, haltAtom,
              BATerm.eval_var, BATerm.eval_zero, BATerm.eval_one, BATerm.eval_add,
                BATerm.eval_len, numVal_eq_eval, pairVal_eq_eval, Fin.cons_zero, fin_cons_one,
              fin_cons_two, fin_cons_three, Matrix.cons_val_zero,
              Matrix.cons_val_one, gridMax, basic_lt_add_one_iff M hB] at hE1 hE2
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro j hj
              by_cases hjh : j = h
              · subst hjh
                exact hEqOfUniq (fun x => M.le x (numVal M uAlphaCard) ∧ x ≠ numVal M uAlphaCard)
                  (hc1n j hj).2 (hc2n j hj).2
                  ⟨numVal M b'.1, numVal_lt_of_lt M hB b'.2, hE1.2.2.2.1, hE2.2.2.2.1⟩
              · obtain ⟨c, hclt, hc1j⟩ := (hc1i j hj).1
                have hc2j : cellM W₂ i j c := (hAgC j hj c hclt).mp hc1j
                exact hEqOfUniq (fun x => M.le x (numVal M uAlphaCard) ∧ x ≠ numVal M uAlphaCard)
                  (hc1n j hj).2 (hc2n j hj).2
                  ⟨c, hclt, hE1.2.2.2.2 j hj hjh c hclt hc1j, hE2.2.2.2.2 j hj hjh c hclt hc2j⟩
            · exact hEqOfUniq (fun x => M.le x W) hh1nu hh2nu ⟨h, hhW, hE1.2.1, hE2.2.1⟩
            · exact hEqOfUniq (fun x => M.le x (numVal M uStateCard) ∧ x ≠ numVal M uStateCard)
                hq1nu hq2nu ⟨numVal M q'.1, numVal_lt_of_lt M hB q'.2, hE1.2.2.1, hE2.2.2.1⟩
            · exact hEqOfUniq (fun x => M.le x (numVal M 2) ∧ x ≠ numVal M 2)
                hb1nu hb2nu ⟨M.zero, h0lt2, hE1.1, hE2.1⟩
          | move d =>
            cases d with
            | left =>
              simp only [hut, Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
                Formula.realize_eq, Formula.realize_mem, Formula.realize_imp,
                  cellAtom, headAtom, stateAtom, haltAtom, BATerm.eval_var, BATerm.eval_zero,
                    BATerm.eval_one, BATerm.eval_add, BATerm.eval_len,
                numVal_eq_eval, pairVal_eq_eval, Fin.cons_zero, fin_cons_one, fin_cons_two,
                fin_cons_three, Matrix.cons_val_zero, Matrix.cons_val_one, gridMax,
                basic_lt_add_one_iff M hB] at hE1 hE2
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro j hj
                obtain ⟨c, hclt, hc1j⟩ := (hc1i j hj).1
                have hc2j : cellM W₂ i j c := (hAgC j hj c hclt).mp hc1j
                exact hEqOfUniq (fun x => M.le x (numVal M uAlphaCard) ∧ x ≠ numVal M uAlphaCard)
                  (hc1n j hj).2 (hc2n j hj).2
                  ⟨c, hclt, hE1.2.2.2 j hj c hclt hc1j, hE2.2.2.2 j hj c hclt hc2j⟩
              · rcases basic_zero_or_succ M hB h with hh0 | ⟨h', hh'lt, hh'eq⟩
                · exact hEqOfUniq (fun x => M.le x W) hh1nu hh2nu
                    ⟨M.zero, basic_zero_le M hB W, hE1.2.1.1 hh0, hE2.2.1.1 hh0⟩
                · have hh'W : M.le h' W := basic_le_trans M hB hh'lt.1 hhW
                  exact hEqOfUniq (fun x => M.le x W) hh1nu hh2nu
                    ⟨h', hh'W, hE1.2.1.2 h' hh'W hh'eq, hE2.2.1.2 h' hh'W hh'eq⟩
              · exact hEqOfUniq (fun x => M.le x (numVal M uStateCard) ∧ x ≠ numVal M uStateCard)
                  hq1nu hq2nu ⟨numVal M q'.1, numVal_lt_of_lt M hB q'.2, hE1.2.2.1, hE2.2.2.1⟩
              · exact hEqOfUniq (fun x => M.le x (numVal M 2) ∧ x ≠ numVal M 2)
                  hb1nu hb2nu ⟨M.zero, h0lt2, hE1.1, hE2.1⟩
            | right =>
              simp only [hut, Formula.realize_and, Formula.realize_bAllLe, Formula.realize_bAllNum,
                Formula.realize_eq, Formula.realize_mem, Formula.realize_imp,
                  Formula.realize_lt, cellAtom, headAtom, stateAtom, haltAtom,
                BATerm.eval_var, BATerm.eval_zero, BATerm.eval_one, BATerm.eval_add,
                  BATerm.eval_len, numVal_eq_eval, pairVal_eq_eval, Fin.cons_zero,
                    fin_cons_one,
                fin_cons_two, fin_cons_three, Matrix.cons_val_zero,
                Matrix.cons_val_one, gridMax, basic_lt_add_one_iff M hB] at hE1 hE2
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro j hj
                obtain ⟨c, hclt, hc1j⟩ := (hc1i j hj).1
                have hc2j : cellM W₂ i j c := (hAgC j hj c hclt).mp hc1j
                exact hEqOfUniq (fun x => M.le x (numVal M uAlphaCard) ∧ x ≠ numVal M uAlphaCard)
                  (hc1n j hj).2 (hc2n j hj).2
                  ⟨c, hclt, hE1.2.2.2 j hj c hclt hc1j, hE2.2.2.2 j hj c hclt hc2j⟩
              · by_cases hhw : h = W
                · exact hEqOfUniq (fun x => M.le x W) hh1nu hh2nu
                    ⟨W, basic_le_refl M hB W, hE1.2.1.1 hhw, hE2.2.1.1 hhw⟩
                · have hltw : M.le h W ∧ h ≠ W := ⟨hhW, hhw⟩
                  have h1W : M.le (M.add h M.one) W := (basic_lt_iff_add_one_le M hB h W).mp hltw
                  exact hEqOfUniq (fun x => M.le x W) hh1nu hh2nu
                    ⟨M.add h M.one, h1W, hE1.2.1.2 hltw, hE2.2.1.2 hltw⟩
              · exact hEqOfUniq (fun x => M.le x (numVal M uStateCard) ∧ x ≠ numVal M uStateCard)
                  hq1nu hq2nu ⟨numVal M q'.1, numVal_lt_of_lt M hB q'.2, hE1.2.2.1, hE2.2.2.1⟩
              · exact hEqOfUniq (fun x => M.le x (numVal M 2) ∧ x ≠ numVal M 2)
                  hb1nu hb2nu ⟨M.zero, h0lt2, hE1.1, hE2.1⟩
  -- Extract acceptance agreement at step t
  rw [hAgree_iff] at hAgreeT
  have h1lt2 : M.le M.one (numVal M 2) ∧ M.one ≠ numVal M 2 :=
    numVal_lt_of_lt M hB (by omega : 1 < 2)
  exact hAgreeT.2.2.2 M.one h1lt2

end Papers.arxiv_2504_03320
