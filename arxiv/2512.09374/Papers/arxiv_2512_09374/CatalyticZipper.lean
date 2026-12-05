module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CatalyticCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Space Combinators, Additional Catalytic Wrappers, and Zipper Tape Simulation

Provides reusable `ComputableInSpace` combinators (`budget_evalPoly`, `nat_log2_mono`,
`budget_natLog2`, `budget_getD_const`, `budget_listOfFn`), additional `CatalyticOracleQueryMachine`
wrappers (`compile_CTISPFunWithOracle`, `compile_CSPACEFunWithOracle`, `compile_CSPACEFun`), and
zipper work-tape simulation helpers for black-box native `CatalyticTM` simulation.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### Reusable `ComputableInSpace` Combinators -/

namespace ComputableInSpace

open Turing.MultiTapeTM.ComputableInSpace

/-- Evaluating any fixed `p : Polynomial ℕ` is `ComputableInSpace` in any budget `Bs`. -/
theorem budget_evalPoly {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (p : Polynomial ℕ) {a : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x => p.eval (a x)) encIn encNat Bs := by
  refine Polynomial.induction_on' p (fun p q hp hq => ?_) (fun n c => ?_)
  · exact (budget_natAdd hp hq).of_enc_eq fun x => by simp
  · exact (budget_natMul (budget_const c) (budget_natPow ha n)).of_enc_eq fun x => by simp

/-- Monotonicity of `Nat.log2`. -/
theorem nat_log2_mono {m n : ℕ} (h : m ≤ n) : Nat.log2 m ≤ Nat.log2 n := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right h

private def log2Step (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 ≤ 1 then p else (p.1 / 2, p.2 + 1)

private theorem log2Step_iterate_le (m k j : ℕ) :
    (log2Step^[j] (m, k)).1 ≤ m ∧ (log2Step^[j] (m, k)).2 ≤ k + j := by
  induction j with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    set p := log2Step^[j] (m, k)
    dsimp only [log2Step]
    split_ifs
    · exact ⟨ih.1, by omega⟩
    · exact ⟨(Nat.div_le_self _ 2).trans ih.1, by omega⟩

private theorem log2Step_iterate_snd_le (m k j : ℕ) :
    (log2Step^[j] (m, k)).2 ≤ k + m := by
  induction j generalizing m k with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    dsimp only [log2Step]
    split_ifs with h
    · exact (ih m k).trans (by omega)
    · exact (ih (m / 2) (k + 1)).trans (by omega)

private theorem log2Step_iterate_eq : ∀ (n j k : ℕ), n ≤ j →
    (log2Step^[j] (n, k)).2 = k + Nat.log2 n := by
  intro n
  refine Nat.strongRecOn n fun n ih j k hnj => ?_
  by_cases h1 : n ≤ 1
  · have hfix : ∀ t, log2Step^[t] (n, k) = (n, k) := fun t => by
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [Function.iterate_succ_apply', iht, log2Step]
        simp only [h1, ↓reduceIte]
    rw [hfix j]
    have hlog : Nat.log2 n = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;> simp
    omega
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply, log2Step]
    simp only [h1, ↓reduceIte]
    have hdiv : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
    have hle : n / 2 ≤ j' := by omega
    have hrec := ih (n / 2) hdiv j' (k + 1) hle
    have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
      rw [Nat.log2_def]
      simp only [show 2 ≤ n by omega, ↓reduceIte]
    omega

/-- `Nat.log2` is `ComputableInSpace` in any budget `Bs` given `a` in budget `Bs`. -/
theorem budget_natLog2 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x => Nat.log2 (a x)) encIn encNat Bs := by
  have hstep : ComputableInSpace log2Step (encPair encNat encNat) (encPair encNat encNat)
      (fun p => (encPair encNat encNat p).length) := by
    have hp1 := ComputableInSpace.fst encNat encNat
    have hp2 := ComputableInSpace.snd encNat encNat
    have hle1 : ComputableInSpace (fun p : ℕ × ℕ => decide (p.1 < 2))
        (encPair encNat encNat) encBool (fun p => (encPair encNat encNat p).length) :=
      budget_natLt hp1 (budget_const 2)
    refine (budget_ite hle1 (budget_prod hp1 hp2)
      (budget_prod (budget_natDiv hp1 (budget_const 2)) (budget_natSucc hp2))).of_enc_eq fun p => ?_
    unfold log2Step
    by_cases h : p.1 ≤ 1
    · simp [h, show p.1 < 2 by omega]
    · simp [h, show ¬ p.1 < 2 by omega]
  have hB : (fun x => 4 * (encNat (a x)).length + 8) ≼ Bs := by
    obtain ⟨_, cA, _, hcA⟩ := ha
    exact ⟨4 * cA + 8, fun x => by have := hcA x; dsimp only; nlinarith⟩
  have hlen_mono : ∀ {m n : ℕ}, m ≤ n → (encNat m).length ≤ (encNat n).length + 1 := by
    intro m n hmn
    have hlt : n < 2 ^ (encNat n).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self n
    exact (length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hmn hlt)).trans (Nat.le_succ _)
  have hiter : ComputableInSpace (fun x => log2Step^[a x] (a x, 0)) encIn (encPair encNat encNat)
      Bs :=
    budget_iterate ha (budget_prod ha (budget_const 0)) hstep (fun x k _ => by
      have h1 := (log2Step_iterate_le (a x) 0 k).1
      have h2 := log2Step_iterate_snd_le (a x) 0 k
      rw [zero_add] at h2
      have hl1 := hlen_mono h1
      have hl2 := hlen_mono h2
      rw [length_encPair]; omega) hB
  exact (ComputableInSpace.snd' hiter).of_enc_eq fun x => by
    have := log2Step_iterate_eq (a x) (a x) 0 le_rfl
    simpa using congrArg encNat this.symm

/-- Constant-index `List.getD` for any encoded element type `ε`. -/
theorem budget_getD_const {α ε : Type} {encIn : α ↪ List Bool} {enc : ε ↪ List Bool}
    {Bs : α → ℕ} (d : ε) :
    ∀ (m : ℕ) {l : α → List ε},
      ComputableInSpace l encIn (encList enc) Bs →
      ComputableInSpace (fun x => (l x).getD m d) encIn enc Bs
  | 0, l, hl => (budget_headD d hl).of_enc_eq fun x => by cases l x <;> rfl
  | m + 1, l, hl =>
    (budget_getD_const d m (budget_tail hl)).of_enc_eq fun x => by cases l x <;> rfl

/-- Fixed-length `List.ofFn` for any encoded element type `ε`. -/
theorem budget_listOfFn {α ε : Type} {encIn : α ↪ List Bool} {enc : ε ↪ List Bool}
    {Bs : α → ℕ} :
    ∀ {m : ℕ} (f : Fin m → α → ε),
      (∀ i, ComputableInSpace (f i) encIn enc Bs) →
      ComputableInSpace (fun x => List.ofFn fun i => f i x) encIn (encList enc) Bs
  | 0, _, _ => by
    simpa [List.ofFn_zero] using budget_const (encB := encList enc) []
  | m + 1, f, hf =>
    (budget_cons (hf 0)
      (budget_listOfFn (fun i : Fin m => f i.succ) (fun i => hf i.succ))).of_enc_eq fun x => by
      simp [List.ofFn_succ]

end ComputableInSpace

/-! ### Additional High-Level Compiler Wrappers (`CTISP^A`, `CSPACE^A`, `CSPACE`) -/

namespace CatalyticOracleQueryMachine

/-- Compile a `CatalyticOracleQueryMachine` into `CTISPFunWithOracle`. -/
theorem compile_CTISPFunWithOracle {α β σ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {A : Set (List Bool)} {f : α → β} {tB sB cB : ℕ → ℕ}
    (M : CatalyticOracleQueryMachine σ)
    (hact : ComputableInSpace M.action encS encCatOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (cS : ℕ) (Tmax PosMax : ℕ → ℕ)
    (hrun : ∀ (a : α) (τ : Fin (cB (enc a).length) → Bool),
      ∃ T ≤ Tmax (enc a).length,
        M.halted (M.run A (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run A (enc a) τ j).state = false) ∧
        (M.run A (enc a) τ T).output = encOut (f a) ∧
        (M.run A (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run A (enc a) τ j).state).length ≤ cS * (sB (enc a).length + 1)) ∧
        (∀ j < T, (M.action (M.run A (enc a) τ j).state).scanPos ≤ PosMax (enc a).length))
    (htime : ∀ C D : ℕ, ∃ Kt, ∀ n,
      (Tmax n + 1) * (2 ^ (D * (cS * (sB n + 1) + 1)) +
        (PosMax n + 1) * (C * (cS * (sB n + 1) + 1)) + C * n + cB n + C) ≤ Kt * tB n + Kt) :
    CTISPFunWithOracle A f enc encOut tB sB cB := by
  obtain ⟨K, State, hFin, TM, C, D, _, hcomp⟩ := M.compile_core true hact hnext hhalted
  obtain ⟨Kt, hKt⟩ := htime C D
  refine ⟨K, State, hFin, TM, Kt, Kt, C * cS, C * (cS + 1), 1, 0, fun a τ => ?_⟩
  have hcat_eq : 1 * cB (enc a).length + 0 = cB (enc a).length := by omega
  let τ' : Fin (cB (enc a).length) → Bool := fun i => τ ⟨i.val, by omega⟩
  obtain ⟨T, hT_le, hhalt, hpre, hout, hcat, hSmax, hpos⟩ := hrun a τ'
  obtain ⟨steps, hsteps, hs_h, hs_o, hs_c, hs_w⟩ := hcomp A (enc a) (cB (enc a).length) τ'
    T (cS * (sB (enc a).length + 1)) (PosMax (enc a).length) (Or.inl rfl) hhalt hpre hSmax hpos
  have hsteps_le : steps ≤ Kt * tB (enc a).length + Kt :=
    hsteps.trans ((Nat.mul_le_mul_right _ (by omega)).trans (hKt (enc a).length))
  have hws_le : C * (cS * (sB (enc a).length + 1) + 1) ≤
      C * cS * sB (enc a).length + C * (cS + 1) := by ring_nf; omega
  have hfin_mono : ∀ {cLen : ℕ} (hEq : cLen = cB (enc a).length) (τ0 : Fin cLen → Bool),
      (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      (TM.run A (enc a) τ0 (Kt * tB (enc a).length + Kt)).base.tapes.state = none ∧
      (TM.run A (enc a) τ0 (Kt * tB (enc a).length + Kt)).base.tapes.output = encOut (f a) ∧
      (TM.run A (enc a) τ0 (Kt * tB (enc a).length + Kt)).base.catTape = τ0 ∧
      TM.workSpace A (TM.initCfg (enc a) τ0) (Kt * tB (enc a).length + Kt) ≤
        C * cS * sB (enc a).length + C * (cS + 1) := by
    intro cLen hEq τ0 hτ0
    subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
    have heq : TM.run A (enc a) τ' (Kt * tB (enc a).length + Kt) = TM.run A (enc a) τ' steps :=
      TM.runFrom_eq_of_halted A (TM.initCfg (enc a) τ') hsteps_le hs_h
    refine ⟨heq.symm ▸ hs_h, heq.symm ▸ (hs_o.trans hout), heq.symm ▸ (hs_c.trans hcat), ?_⟩
    rw [TM.workSpace_eq_of_halted A (TM.initCfg (enc a) τ') hsteps_le hs_h]
    exact hs_w.trans hws_le
  exact hfin_mono hcat_eq τ fun _ => rfl

/-- Compile a `CatalyticOracleQueryMachine` into `CSPACEFunWithOracle`. -/
theorem compile_CSPACEFunWithOracle {α β σ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {A : Set (List Bool)} {f : α → β} {sB cB : ℕ → ℕ}
    (M : CatalyticOracleQueryMachine σ)
    (hact : ComputableInSpace M.action encS encCatOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (cS : ℕ)
    (hrun : ∀ (a : α) (τ : Fin (cB (enc a).length) → Bool),
      ∃ T : ℕ,
        M.halted (M.run A (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run A (enc a) τ j).state = false) ∧
        (M.run A (enc a) τ T).output = encOut (f a) ∧
        (M.run A (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run A (enc a) τ j).state).length ≤ cS * (sB (enc a).length + 1))) :
    CSPACEFunWithOracle A f enc encOut sB cB := by
  classical
  obtain ⟨K, State, hFin, TM, C, D, _, hcomp⟩ := M.compile_core true hact hnext hhalted
  have hsteps_ex : ∀ (a : α), ∃ t_a : ℕ,
      TM.ComputesCatalyticallyWithOracle A (enc a) (1 * cB (enc a).length + 0)
        (encOut (f a)) t_a (C * cS * sB (enc a).length + C * (cS + 1)) := by
    intro a
    have hcat_eq : 1 * cB (enc a).length + 0 = cB (enc a).length := by omega
    have hper : ∀ τ : Fin (1 * cB (enc a).length + 0) → Bool,
        ∃ s_τ : ℕ,
          (TM.run A (enc a) τ s_τ).base.tapes.state = none ∧
          (TM.run A (enc a) τ s_τ).base.tapes.output = encOut (f a) ∧
          (TM.run A (enc a) τ s_τ).base.catTape = τ ∧
          TM.workSpace A (TM.initCfg (enc a) τ) s_τ ≤
            C * cS * sB (enc a).length + C * (cS + 1) := by
      intro τ
      let τ' : Fin (cB (enc a).length) → Bool := fun i => τ ⟨i.val, by omega⟩
      obtain ⟨T, hhalt, hpre, hout, hcat, hSmax⟩ := hrun a τ'
      let posMax := (Finset.range T).sup fun j => (M.action (M.run A (enc a) τ' j).state).scanPos
      obtain ⟨steps, _, hs_h, hs_o, hs_c, hs_w⟩ := hcomp A (enc a) (cB (enc a).length) τ'
        T (cS * (sB (enc a).length + 1)) posMax (Or.inl rfl) hhalt hpre hSmax
        (fun j hj => Finset.le_sup (f := fun j => (M.action (M.run A (enc a) τ' j).state).scanPos)
          (Finset.mem_range.mpr hj))
      have hws_le : C * (cS * (sB (enc a).length + 1) + 1) ≤
          C * cS * sB (enc a).length + C * (cS + 1) := by ring_nf; omega
      have htrans : ∀ {cLen : ℕ} (hEq : cLen = cB (enc a).length) (τ0 : Fin cLen → Bool),
          (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
          ∃ s_τ : ℕ,
            (TM.run A (enc a) τ0 s_τ).base.tapes.state = none ∧
            (TM.run A (enc a) τ0 s_τ).base.tapes.output = encOut (f a) ∧
            (TM.run A (enc a) τ0 s_τ).base.catTape = τ0 ∧
            TM.workSpace A (TM.initCfg (enc a) τ0) s_τ ≤
              C * cS * sB (enc a).length + C * (cS + 1) := by
        intro cLen hEq τ0 hτ0
        subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
        exact ⟨steps, hs_h, hs_o.trans hout, hs_c.trans hcat, hs_w.trans hws_le⟩
      exact htrans hcat_eq τ fun _ => rfl
    choose s_fn hs_h hs_o hs_c hs_w using hper
    refine ⟨Finset.univ.sup s_fn, fun τ => ?_⟩
    have hle : s_fn τ ≤ Finset.univ.sup s_fn := Finset.le_sup (Finset.mem_univ τ)
    have heq : TM.run A (enc a) τ (Finset.univ.sup s_fn) = TM.run A (enc a) τ (s_fn τ) :=
      TM.runFrom_eq_of_halted A (TM.initCfg (enc a) τ) hle (hs_h τ)
    refine ⟨heq.symm ▸ hs_h τ, heq.symm ▸ hs_o τ, heq.symm ▸ hs_c τ, ?_⟩
    rw [TM.workSpace_eq_of_halted A (TM.initCfg (enc a) τ) hle (hs_h τ)]
    exact hs_w τ
  choose t_fn ht_fn using hsteps_ex
  exact ⟨K, State, hFin, TM, C * cS, C * (cS + 1), 1, 0, t_fn, ht_fn⟩

/-- Compile an oracle-free `CatalyticOracleQueryMachine` into `CSPACEFun`. -/
theorem compile_CSPACEFun {α β σ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {f : α → β} {sB cB : ℕ → ℕ}
    (M : CatalyticOracleQueryMachine σ)
    (hact : ComputableInSpace M.action encS encCatOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (cS : ℕ)
    (hrun : ∀ (a : α) (τ : Fin (cB (enc a).length) → Bool),
      ∃ T : ℕ,
        (∀ j < T, (M.action (M.run ∅ (enc a) τ j).state).IsOracleFree) ∧
        M.halted (M.run ∅ (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run ∅ (enc a) τ j).state = false) ∧
        (M.run ∅ (enc a) τ T).output = encOut (f a) ∧
        (M.run ∅ (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run ∅ (enc a) τ j).state).length ≤ cS * (sB (enc a).length + 1))) :
    CSPACEFun f enc encOut sB cB := by
  classical
  obtain ⟨K, State, hFin, TM, C, D, hfree_fn, hcomp⟩ := M.compile_core false hact hnext hhalted
  have hfree : TM.IsOracleFree := hfree_fn rfl
  have hsteps_ex : ∀ (a : α), ∃ t_a : ℕ,
      TM.toCatalyticTM.ComputesCatalytically (enc a) (1 * cB (enc a).length + 0)
        (encOut (f a)) t_a (C * cS * sB (enc a).length + C * (cS + 1)) := by
    intro a
    have hcat_eq : 1 * cB (enc a).length + 0 = cB (enc a).length := by omega
    have hper : ∀ τ : Fin (1 * cB (enc a).length + 0) → Bool,
        ∃ s_τ : ℕ,
          (TM.run ∅ (enc a) τ s_τ).base.tapes.state = none ∧
          (TM.run ∅ (enc a) τ s_τ).base.tapes.output = encOut (f a) ∧
          (TM.run ∅ (enc a) τ s_τ).base.catTape = τ ∧
          TM.workSpace ∅ (TM.initCfg (enc a) τ) s_τ ≤
            C * cS * sB (enc a).length + C * (cS + 1) := by
      intro τ
      let τ' : Fin (cB (enc a).length) → Bool := fun i => τ ⟨i.val, by omega⟩
      obtain ⟨T, hof, hhalt, hpre, hout, hcat, hSmax⟩ := hrun a τ'
      let posMax := (Finset.range T).sup fun j => (M.action (M.run ∅ (enc a) τ' j).state).scanPos
      obtain ⟨steps, _, hs_h, hs_o, hs_c, hs_w⟩ := hcomp ∅ (enc a) (cB (enc a).length) τ'
        T (cS * (sB (enc a).length + 1)) posMax (Or.inr hof) hhalt hpre hSmax
        (fun j hj => Finset.le_sup (f := fun j => (M.action (M.run ∅ (enc a) τ' j).state).scanPos)
          (Finset.mem_range.mpr hj))
      have hws_le : C * (cS * (sB (enc a).length + 1) + 1) ≤
          C * cS * sB (enc a).length + C * (cS + 1) := by ring_nf; omega
      have htrans : ∀ {cLen : ℕ} (hEq : cLen = cB (enc a).length) (τ0 : Fin cLen → Bool),
          (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
          ∃ s_τ : ℕ,
            (TM.run ∅ (enc a) τ0 s_τ).base.tapes.state = none ∧
            (TM.run ∅ (enc a) τ0 s_τ).base.tapes.output = encOut (f a) ∧
            (TM.run ∅ (enc a) τ0 s_τ).base.catTape = τ0 ∧
            TM.workSpace ∅ (TM.initCfg (enc a) τ0) s_τ ≤
              C * cS * sB (enc a).length + C * (cS + 1) := by
        intro cLen hEq τ0 hτ0
        subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
        exact ⟨steps, hs_h, hs_o.trans hout, hs_c.trans hcat, hs_w.trans hws_le⟩
      exact htrans hcat_eq τ fun _ => rfl
    choose s_fn hs_h hs_o hs_c hs_w using hper
    refine ⟨Finset.univ.sup s_fn, TM.toCatalyticTM_computes hfree fun τ => ?_⟩
    have hle : s_fn τ ≤ Finset.univ.sup s_fn := Finset.le_sup (Finset.mem_univ τ)
    have heq : TM.run ∅ (enc a) τ (Finset.univ.sup s_fn) = TM.run ∅ (enc a) τ (s_fn τ) :=
      TM.runFrom_eq_of_halted ∅ (TM.initCfg (enc a) τ) hle (hs_h τ)
    refine ⟨heq.symm ▸ hs_h τ, heq.symm ▸ hs_o τ, heq.symm ▸ hs_c τ, ?_⟩
    rw [TM.workSpace_eq_of_halted ∅ (TM.initCfg (enc a) τ) hle (hs_h τ)]
    exact hs_w τ
  choose t_fn ht_fn using hsteps_ex
  exact ⟨K, State, hFin, TM.toCatalyticTM, C * cS, C * (cS + 1), 1, 0, t_fn, ht_fn⟩

end CatalyticOracleQueryMachine

/-! ### Zipper Representation for Black-Box Work Tapes -/

section ZipSimulation

/-- Two-stack zipper representation of a doubly-infinite Turing work tape. -/
abbrev ZipTape := List (Option Bool) × List (Option Bool)
/-- Binary encoding of a single optional Boolean tape cell. -/
abbrev encCell : Option Bool ↪ List Bool := encOption encBool
/-- Binary encoding of a single zipper work tape. -/
abbrev encZipTape : ZipTape ↪ List Bool := encPair (encList encCell) (encList encCell)
/-- Binary encoding of a list of zipper work tapes. -/
abbrev encZipTapes : List ZipTape ↪ List Bool := encList encZipTape
/-- Binary encoding of `Fin n` via its underlying natural number. -/
@[expose] def encFinNat {n : ℕ} : Fin n ↪ List Bool := Fin.valEmbedding.trans encNat

/-- Read the symbol currently under the zipper tape head. -/
@[expose] def zipRead (tp : ZipTape) : Option Bool := tp.2.headD none

/-- Optionally overwrite the symbol currently under the zipper tape head. -/
@[expose] def zipWrite (tp : ZipTape) (w : Option (Option Bool)) : ZipTape :=
  match w with | none => tp | some o => (tp.1, o :: tp.2.tail)

/-- Move the zipper tape head one cell left, stay, or right. -/
@[expose] def zipMove (tp : ZipTape) (m : SignType) : ZipTape :=
  match m with
  | 0 => tp
  | -1 => if tp.1.isEmpty then ([], none :: tp.2) else (tp.1.tail, tp.1.headD none :: tp.2)
  | 1 => if tp.2.isEmpty then (none :: tp.1, []) else (tp.2.headD none :: tp.1, tp.2.tail)

/-- Apply a write-and-move work-tape action to a zipper tape. -/
@[expose] def zipApply (tp : ZipTape) (act : Option (Option Bool) × SignType) : ZipTape :=
  zipMove (zipWrite tp act.1) act.2

/-- Read the symbol at integer coordinate `z` from a zipper centered at `head`. -/
@[expose] def zipCell (tp : ZipTape) (head z : ℤ) : Option Bool :=
  if z < head then tp.1.getD (head - 1 - z).toNat none else tp.2.getD (z - head).toNat none

/-- Invariant stating that zipper `tp` centered at `head` matches `tape`. -/
structure ZipRepresents (tp : ZipTape) (head : ℤ) (tape : ℤ → Option Bool)
    (V : Finset ℤ) : Prop where
  eval : ∀ z, zipCell tp head z = tape z
  left_cov : ∀ j < tp.1.length, head - 1 - j ∈ V
  right_cov : ∀ j < tp.2.length, head + j ∈ V

theorem zipRepresents_blank :
    ZipRepresents ([], []) 0 (fun _ => none) ({0} : Finset ℤ) where
  eval z := by unfold zipCell; split_ifs <;> simp
  left_cov j hj := by simp at hj
  right_cov j hj := by simp at hj

theorem zipRepresents_mono {tp : ZipTape} {head : ℤ} {tape : ℤ → Option Bool}
    {V W : Finset ℤ} (h : ZipRepresents tp head tape V) (hVW : V ⊆ W) :
    ZipRepresents tp head tape W :=
  ⟨h.eval, fun j hj => hVW (h.left_cov j hj), fun j hj => hVW (h.right_cov j hj)⟩

theorem zipRepresents_length_le {tp : ZipTape} {head : ℤ} {tape : ℤ → Option Bool}
    {V : Finset ℤ} (h : ZipRepresents tp head tape V) :
    tp.1.length + tp.2.length ≤ V.card := by
  let g : ℕ → ℤ := fun j =>
    if j < tp.1.length then head - 1 - j else head + (j - tp.1.length : ℕ)
  simpa using Finset.card_le_card_of_injOn g
    (s := Finset.range (tp.1.length + tp.2.length)) (t := V)
    (fun j hj => by
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      simp only [Finset.mem_coe, g]
      split_ifs with hlt
      · exact h.left_cov j hlt
      · exact h.right_cov _ (by omega))
    (fun a ha b hb hab => by
      simp only [Finset.coe_range, Set.mem_Iio, g] at ha hb hab
      split_ifs at hab <;> omega)

theorem zipRead_eq {tp : ZipTape} {head : ℤ} {tape : ℤ → Option Bool} {V : Finset ℤ}
    (h : ZipRepresents tp head tape V) : zipRead tp = tape head := by
  have he := h.eval head
  unfold zipCell at he
  simp only [lt_self_iff_false, ↓reduceIte, sub_self, Int.toNat_zero] at he
  rw [← he, zipRead]; cases tp.2 <;> rfl

theorem zipRepresents_write {tp : ZipTape} {head : ℤ} {tape : ℤ → Option Bool}
    {V : Finset ℤ} (h : ZipRepresents tp head tape V) (hh : head ∈ V)
    (w : Option (Option Bool)) :
    ZipRepresents (zipWrite tp w) head
      (match w with | none => tape | some o => Function.update tape head o) V := by
  cases w with
  | none => exact h
  | some o =>
    refine ⟨fun z => ?_, h.left_cov, fun j hj => ?_⟩
    · unfold zipCell zipWrite
      by_cases hz : z = head
      · subst hz; simp
      · by_cases hlt : z < head
        · have he := h.eval z; unfold zipCell at he
          simp only [hlt, ↓reduceIte] at he ⊢; rw [Function.update_of_ne hz]; exact he
        · have hgt : head < z := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hz)
          have he := h.eval z; unfold zipCell at he
          simp only [hlt, ↓reduceIte] at he ⊢; rw [Function.update_of_ne hz]
          cases hr : tp.2 with
          | nil =>
            rw [hr] at he; cases hm : (z - head).toNat with | zero => omega | succ m => simp [← he]
          | cons a as =>
            rw [hr] at he
            cases hm : (z - head).toNat with
            | zero => omega
            | succ m => simpa [hm] using he
    · cases j with
      | zero => simpa using hh
      | succ j =>
        simp only [zipWrite, List.length_cons, List.length_tail] at hj
        exact h.right_cov (j + 1) (by omega)

theorem zipRepresents_apply {tp : ZipTape} {head : ℤ} {tape : ℤ → Option Bool}
    {V : Finset ℤ} (h : ZipRepresents tp head tape V) (hh : head ∈ V)
    (act : Option (Option Bool) × SignType) (hh' : head + (act.2.cast : ℤ) ∈ V) :
    ZipRepresents (zipApply tp act) (head + (act.2.cast : ℤ))
      (match act.1 with | none => tape | some o => Function.update tape head o) V := by
  have hw := zipRepresents_write h hh act.1
  set u := zipWrite tp act.1
  set tape' := match act.1 with | none => tape | some o => Function.update tape head o
  change ZipRepresents (zipMove u act.2) (head + (act.2.cast : ℤ)) tape' V
  cases hm : act.2 with
  | zero => simpa [zipMove, SignType.cast] using hw
  | neg =>
    have hh1 : head - 1 ∈ V := by rw [hm] at hh'; simpa [SignType.cast, sub_eq_add_neg] using hh'
    simp only [SignType.cast]; rw [show head + (-1 : ℤ) = head - 1 by omega]
    cases hl : u.1 with
    | nil =>
      refine ⟨fun z => ?_, fun j hj => by simp [zipMove, hl] at hj, fun j hj => ?_⟩
      · have he := hw.eval z; unfold zipCell at he ⊢
        simp only [zipMove, hl, List.isEmpty_nil, ↓reduceIte]
        by_cases hz : z < head - 1
        · simp only [hz, ↓reduceIte]; simp only [show z < head by omega, ↓reduceIte, hl] at he
          simpa using he
        · simp only [hz, ↓reduceIte]
          by_cases hzh : z = head - 1
          · subst hzh
            simp only [show head - 1 < head by omega, ↓reduceIte, hl] at he
            simpa using he
          · simp only [show ¬ z < head by omega, ↓reduceIte] at he
            have hidx : (z - (head - 1)).toNat = (z - head).toNat + 1 := by omega
            simpa [hidx] using he
      · cases j with
        | zero => simpa using hh1
        | succ j =>
          simp only [zipMove, hl, List.isEmpty_nil, ↓reduceIte, List.length_cons] at hj
          have := hw.right_cov j (by omega)
          rwa [show head - 1 + ((j + 1 : ℕ) : ℤ) = head + (j : ℤ) by push_cast; omega]
    | cons a as =>
      refine ⟨fun z => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have he := hw.eval z; unfold zipCell at he ⊢
        simp only [zipMove, hl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, List.headD_cons]
        by_cases hz : z < head - 1
        · simp only [hz, ↓reduceIte]; simp only [show z < head by omega, ↓reduceIte, hl] at he
          have hidx : (head - 1 - z).toNat = (head - 1 - 1 - z).toNat + 1 := by omega
          simpa [hidx] using he
        · simp only [hz, ↓reduceIte]
          by_cases hzh : z = head - 1
          · subst hzh
            simp only [show head - 1 < head by omega, ↓reduceIte, hl] at he
            simpa using he
          · simp only [show ¬ z < head by omega, ↓reduceIte] at he
            have hidx : (z - (head - 1)).toNat = (z - head).toNat + 1 := by omega
            simpa [hidx] using he
      · simp only [zipMove, hl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons] at hj
        have := hw.left_cov (j + 1) (by rw [hl]; simp; omega)
        rwa [show head - 1 - 1 - (j : ℤ) = head - 1 - ((j + 1 : ℕ) : ℤ) by push_cast; omega]
      · cases j with
        | zero => simpa using hh1
        | succ j =>
          simp only [zipMove, hl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at hj
          have := hw.right_cov j (by omega)
          rwa [show head - 1 + ((j + 1 : ℕ) : ℤ) = head + (j : ℤ) by push_cast; omega]
  | pos =>
    simp only [SignType.cast]
    cases hr : u.2 with
    | nil =>
      refine ⟨fun z => ?_, fun j hj => ?_, fun j hj => by simp [zipMove, hr] at hj⟩
      · have he := hw.eval z; unfold zipCell at he ⊢
        simp only [zipMove, hr, List.isEmpty_nil, ↓reduceIte]
        by_cases hz : z < head + 1
        · simp only [hz, ↓reduceIte]
          by_cases hzh : z = head
          · subst hzh; simp only [lt_self_iff_false, ↓reduceIte, hr] at he; simpa using he
          · simp only [show z < head by omega, ↓reduceIte] at he
            have hidx : (head + 1 - 1 - z).toNat = (head - 1 - z).toNat + 1 := by omega
            rw [hidx]; simpa using he
        · simp only [hz, ↓reduceIte]; simp only [show ¬ z < head by omega, ↓reduceIte, hr] at he
          simpa using he
      · cases j with
        | zero => simpa using hh
        | succ j =>
          simp only [zipMove, hr, List.isEmpty_nil, ↓reduceIte, List.length_cons] at hj
          have := hw.left_cov j (by omega)
          rwa [show head + 1 - 1 - ((j + 1 : ℕ) : ℤ) = head - 1 - (j : ℤ) by push_cast; omega]
    | cons b bs =>
      refine ⟨fun z => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have he := hw.eval z; unfold zipCell at he ⊢
        simp only [zipMove, hr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons]
        by_cases hz : z < head + 1
        · simp only [hz, ↓reduceIte]
          by_cases hzh : z = head
          · subst hzh; simp only [lt_self_iff_false, ↓reduceIte, hr] at he; simpa using he
          · simp only [show z < head by omega, ↓reduceIte] at he
            have hidx : (head + 1 - 1 - z).toNat = (head - 1 - z).toNat + 1 := by omega
            rw [hidx]; simpa using he
        · simp only [hz, ↓reduceIte]; simp only [show ¬ z < head by omega, ↓reduceIte] at he
          have hidx : (z - head).toNat = (z - (head + 1)).toNat + 1 := by omega
          rw [hr, hidx] at he; simpa using he
      · cases j with
        | zero => simpa using hh
        | succ j =>
          simp only [zipMove, hr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at hj
          have := hw.left_cov j (by omega)
          rwa [show head + 1 - 1 - ((j + 1 : ℕ) : ℤ) = head - 1 - (j : ℤ) by push_cast; omega]
      · simp only [zipMove, hr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons] at hj
        have := hw.right_cov (j + 1) (by rw [hr]; simp; omega)
        rwa [show head + 1 + (j : ℤ) = head + ((j + 1 : ℕ) : ℤ) by push_cast; omega]

theorem length_encZipTape_le (tp : ZipTape) :
    (encZipTape tp).length ≤ 10 * (tp.1.length + tp.2.length) + 1 := by
  have hlist : ∀ l : List (Option Bool), (encList encCell l).length ≤ 5 * l.length := fun l => by
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [encList_cons, List.length_append, length_frame, List.length_cons]
      have : (encCell a).length ≤ 2 := by cases a <;> simp [encCell]
      omega
  have h1 := hlist tp.1; have h2 := hlist tp.2; rw [length_encPair]; omega

theorem length_encZipTapes_le (tps : List ZipTape) :
    (encZipTapes tps).length ≤
      20 * (tps.map fun tp => tp.1.length + tp.2.length).sum + 3 * tps.length := by
  induction tps with
  | nil => simp
  | cons tp rest ih =>
    rw [encZipTapes, encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons,
      List.length_cons]
    have h1 := length_encZipTape_le tp
    change (encList encZipTape rest).length ≤ _ at ih
    omega

theorem budget_zipApply {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {tp : α → ZipTape} {act : α → Option (Option Bool) × SignType}
    (htp : ComputableInSpace tp encIn encZipTape Bs)
    (hact : ComputableInSpace act encIn
      (encPair (encOption (encOption encBool))
        ((Fintype.equivFin SignType).toEmbedding.trans encFinNat)) Bs) :
    ComputableInSpace (fun x => zipApply (tp x) (act x)) encIn encZipTape Bs := by
  open Turing.MultiTapeTM.ComputableInSpace in
  have h1 := ComputableInSpace.fst' htp
  have h2 := ComputableInSpace.snd' htp
  have hw := ComputableInSpace.fst' hact
  have hm := ComputableInSpace.snd' hact
  have hwritten : ComputableInSpace (fun x => zipWrite (tp x) (act x).1) encIn encZipTape Bs :=
    (ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hw)
      (ComputableInSpace.budget_prod h1
        (ComputableInSpace.budget_cons (ComputableInSpace.budget_optionGetD none hw)
          (ComputableInSpace.budget_tail h2))) htp).of_enc_eq fun x => by cases (act x).1 <;> rfl
  have hw1 := ComputableInSpace.fst' hwritten
  have hw2 := ComputableInSpace.snd' hwritten
  have hneg := (ComputableInSpace.budget_ite (ComputableInSpace.budget_isEmpty hw1)
    (ComputableInSpace.budget_prod (ComputableInSpace.budget_const (encB := encList encCell) [])
      (ComputableInSpace.budget_cons (ComputableInSpace.budget_const (encB := encCell) none) hw2))
    (ComputableInSpace.budget_prod (ComputableInSpace.budget_tail hw1)
      (ComputableInSpace.budget_cons (ComputableInSpace.budget_headD none hw1) hw2))).of_enc_eq
      (g := fun x => zipMove (zipWrite (tp x) (act x).1) (-1)) fun _ => rfl
  have hpos := (ComputableInSpace.budget_ite (ComputableInSpace.budget_isEmpty hw2)
    (ComputableInSpace.budget_prod
      (ComputableInSpace.budget_cons (ComputableInSpace.budget_const (encB := encCell) none) hw1)
      (ComputableInSpace.budget_const (encB := encList encCell) []))
    (ComputableInSpace.budget_prod
      (ComputableInSpace.budget_cons (ComputableInSpace.budget_headD none hw2) hw1)
      (ComputableInSpace.budget_tail hw2))).of_enc_eq
      (g := fun x => zipMove (zipWrite (tp x) (act x).1) 1) fun _ => rfl
  refine (ComputableInSpace.budget_ite
    (ComputableInSpace.budget_finite (encC := encBool) (fun s : SignType => decide (s = 0)) hm)
    hwritten
    (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_finite (encC := encBool) (fun s : SignType => decide (s = -1)) hm)
      hneg hpos)).of_enc_eq fun x => by cases h : (act x).2 <;> simp [zipApply, zipMove, h]

/-- Clamp-move a head position on `0 .. len + 1` by a `SignType` direction. -/
@[expose] def stepPos (len pos : ℕ) (m : SignType) : ℕ :=
  min (len + 1) (match m with | 0 => pos | -1 => pos - 1 | 1 => pos + 1)

theorem stepPos_eq_moveInputPos {len : ℕ} (p : Fin (len + 2)) (m : SignType) :
    (Turing.moveInputPos p m).val = stepPos len p.val m := by
  have hv := Turing.val_moveInputPos_eq p m
  have hp := p.isLt
  unfold stepPos
  cases m <;> simp [SignType.cast] at hv ⊢ <;> omega

theorem budget_stepPos {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {len pos : α → ℕ} {m : α → SignType}
    (hlen : ComputableInSpace len encIn encNat Bs)
    (hpos : ComputableInSpace pos encIn encNat Bs)
    (hm : ComputableInSpace m encIn
      ((Fintype.equivFin SignType).toEmbedding.trans encFinNat) Bs) :
    ComputableInSpace (fun x => stepPos (len x) (pos x) (m x)) encIn encNat Bs := by
  have hmoved : ComputableInSpace
      (fun x => match m x with | 0 => pos x | -1 => pos x - 1 | 1 => pos x + 1)
      encIn encNat Bs :=
    (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_finite (encC := encBool) (fun s : SignType => decide (s = 0)) hm)
      hpos
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_finite (encC := encBool) (fun s : SignType => decide (s = -1)) hm)
        (ComputableInSpace.budget_natPred hpos)
        (ComputableInSpace.budget_natSucc hpos))).of_enc_eq fun x => by cases m x <;> simp
  have hlen1 := ComputableInSpace.budget_natSucc hlen
  exact (ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt hlen1 hmoved)
    hlen1 hmoved).of_enc_eq fun x => by
    unfold stepPos
    by_cases hlt : len x + 1 < match m x with | 0 => pos x | -1 => pos x - 1 | 1 => pos x + 1
    · simp [hlt, min_eq_left (le_of_lt hlt)]
    · simp [hlt, min_eq_right (not_lt.mp hlt)]

end ZipSimulation

/-! ### Semantic API Lemmas -/

theorem encZipTapes_eq : encZipTapes = encList encZipTape := rfl

theorem encFinNat_eq {n : ℕ} : (encFinNat (n := n)) = Fin.valEmbedding.trans encNat := rfl

end Papers.arxiv_2512_09374
