module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Caires, "Thread and Memory-Safe
   Programming with CLASS", arXiv:2505.20848, https://arxiv.org/abs/2505.20848, DOI:
   https://doi.org/10.4204/EPTCS.420.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20848.CoreProgress

/-!
# Basic CLASS Programs: Sections 1.1, 1.2, 1.3, and 1.6

This module directly encodes the introductory, linear-session, replicated-session, and
shared-mutable-state programs of `arXiv:2505.20848` (§1.1, §1.2, §1.3, and §1.6) as concrete
`Process` terms in the core CLASS calculus, proves that every program is well-typed (`Typing`)
and `FirstOrderExp`, derives deadlock freedom, strong normalization, and leak-free termination
directly from the core metatheory (`CoreSemantics`, `CoreProgress`), and proves exact reachable
observable print traces in `classLTS.MTr`.

## Main definitions

- `Papers.arxiv_2505_20848.tracePrints`: Observable printed strings extracted from a `classLTS`
  label trace.
- `Papers.arxiv_2505_20848.helloWorldProc`: §1.1 Hello World (`main.tex:460–461`).
- `Papers.arxiv_2505_20848.menuProc`, `alice0Proc`, `bob0Proc`, `main0Proc`, `main1Proc`:
  §1.2 arithmetic server and clients (`main.tex:518–556`).
- `Papers.arxiv_2505_20848.rserverProc`, `aliceProc`, `bobProc`, `mainRepProc`:
  §1.3 replicated arithmetic server (`main.tex:577–599`).
- `Papers.arxiv_2505_20848.main0mProc`, `main1mProc`, `senderProc`, `receiverProc`, `passProc`:
  §1.6 linear cells, shared concurrent cells, and higher-order cell handover
  (`main.tex:767–833`).

## Main results

- `Papers.arxiv_2505_20848.helloWorldProc_trace`, `helloWorldProc_unique_complete_trace`:
  `helloWorldProc` prints `["hello world 6"]` and terminates at `Process.zero`.
- `Papers.arxiv_2505_20848.main0Proc_trace`, `main1Proc_trace`: `main0` prints `"alice got 4"`
  and `main1` prints `"bob got 7"`, terminating cleanly at `Process.zero`.
- `Papers.arxiv_2505_20848.mainRepProc_trace_alice_bob`,
  `Papers.arxiv_2505_20848.mainRepProc_trace_bob_alice`: Both concurrent interleavings of
  `alice` and `bob` calling `rserver` reach `Process.zero`.
- `Papers.arxiv_2505_20848.main0mProc_trace`: `main0m` prints `["42"]` and terminates cleanly.
- `Papers.arxiv_2505_20848.main1mProc_trace_2_3`, `main1mProc_trace_2_1`: Both
  nondeterministic shared-cell schedules of `main1m` (`["2", "3"]` and `["2", "1"]`) reach
  `Process.zero`.
- `Papers.arxiv_2505_20848.passProc_trace_2`, `passProc_trace_3`: Higher-order cell handover
  `pass` can observe either `2` or `3` and terminates at `Process.zero` with zero leaks.
- `Papers.arxiv_2505_20848.linear_session_cll_proof_witness`: Non-degenerate witness erasing a
  pure linear CLASS server-client session directly to `Cslib.Logic.CLL.Proof`.
-/

public section

namespace Papers.arxiv_2505_20848

open Cslib

/-- Extract observable printed lines from a `classLTS` transition label sequence. -/
@[expose] def tracePrints : List StepLabel → List String
  | [] => []
  | .tau :: rest => tracePrints rest
  | .print s :: rest => s :: tracePrints rest

private theorem tracePrints_append (l₁ l₂ : List StepLabel) :
    tracePrints (l₁ ++ l₂) = tracePrints l₁ ++ tracePrints l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [tracePrints, ih]

private theorem mtr_parL {p₁ p₂ q : Process} {μs : List StepLabel}
    (h : classLTS.MTr p₁ μs p₂) :
    classLTS.MTr (.par p₁ q) μs (.par p₂ q) := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih => exact .stepL (.parL hstep) ih

private theorem mtr_parR {p q₁ q₂ : Process} {μs : List StepLabel}
    (h : classLTS.MTr q₁ μs q₂) :
    classLTS.MTr (.par p q₁) μs (.par p q₂) := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih => exact .stepL (.parR hstep) ih

private theorem mtr_trans {p q r : Process} {μs₁ μs₂ : List StepLabel}
    (h1 : classLTS.MTr p μs₁ q) (h2 : classLTS.MTr q μs₂ r) :
    classLTS.MTr p (μs₁ ++ μs₂) r := by
  induction h1 with
  | refl => exact h2
  | stepL hstep _ ih => exact .stepL hstep (ih h2)

private theorem mtr_perm (σ : Equiv.Perm Chan) {p q : Process} {μs : List StepLabel}
    (h : classLTS.MTr p μs q) :
    classLTS.MTr (p.perm σ) μs (q.perm σ) := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih => exact .stepL (step_perm σ hstep) ih

private theorem step_top_cut {x : Chan} {a : SessTy} {p q r : Process}
    (hr : PrincipalRedex x a p q r) :
    classLTS.Tr (.cut x a p q) .tau r :=
  .cutPrincipal (.hole p) (.hole q) (by simp) (by simp) hr

private theorem step_top_cell_take {c y z w : Chan} {a : SessTy} {C Q : Process}
    (hwc : w ≠ c) (hwy : w ≠ y) (hwz : w ≠ z)
    (hwC : w ∉ C.freeChans) (hwQ : w ∉ Q.freeChans) :
    classLTS.Tr (.cut c (.state a) (.cell c y C) (.take c z Q)) .tau
      (.cut c (.stateL a) (.empty c)
        (.cut w a (C.perm (Equiv.swap y w)) (Q.perm (Equiv.swap z w)))) :=
  .cutCellTakeL (w := w) (.hole _) (.base (.hole _))
    (by simp) (by simp) hwc hwy hwz hwC hwQ

private theorem step_top_cell_put {c y : Chan} {a : SessTy} {C Q : Process} :
    classLTS.Tr (.cut c (.stateL a) (.empty c) (.put c y C Q)) .tau
      (.cut c (.state a) (.cell c y C) Q) :=
  .cutCellPutL (.hole _) (.base (.hole _)) (by simp) (by simp)

private theorem mtr_top_cell_put_print_drop
    {c y z p w : Chan} {e₀ e : IntExpr}
    (hwc : w ≠ c) (hwy : w ≠ y) (hwz : w ≠ z) (hwp : w ≠ p)
    (hcz : c ≠ z) (hpz : p ≠ z) :
    classLTS.MTr
      (.cut c mintTy (.cell c y (.affine y [] (.valInt y e₀)))
        (.take c z (.use z (.letInt z 0
          (.put c p (.affine p [] (.valInt p e))
            (.println (.showInt (.var 0)) (.drop c)))))))
      [.tau, .tau, .tau, .tau, .print (intToDecimal e₀.eval), .tau, .tau] .zero := by
  refine .stepL (step_top_cell_take (w := w) hwc hwy hwz (by simp [hwy])
    (by simp [hwc, hwz])) ?_
  have h1 : Equiv.swap y w y = w := Equiv.swap_apply_left y w
  have h2 : Equiv.swap z w z = w := Equiv.swap_apply_left z w
  have h3 : Equiv.swap z w c = c := Equiv.swap_apply_of_ne_of_ne hcz hwc.symm
  have h4 : Equiv.swap z w p = p := Equiv.swap_apply_of_ne_of_ne hpz hwp.symm
  have hperm :
      Process.cut c (.stateL (.affine lintTy)) (.empty c)
        (.cut w (.affine lintTy)
          ((Process.affine y [] (.valInt y e₀)).perm (Equiv.swap y w))
          ((Process.use z (.letInt z 0
            (.put c p (.affine p [] (.valInt p e))
              (.println (.showInt (.var 0)) (.drop c))))).perm (Equiv.swap z w))) =
      .cut c (.stateL (.affine lintTy)) (.empty c)
        (.cut w (.affine lintTy)
          (.affine w [] (.valInt w e₀))
          (.use w (.letInt w 0
            (.put c p (.affine p [] (.valInt p e))
              (.println (.showInt (.var 0)) (.drop c)))))) := by
    simp [h1, h2, h3, h4]
  rw [hperm]
  refine .stepL (.cutR (step_top_cut .affineUse)) ?_
  refine .stepL (.cutR (step_top_cut .valInt)) ?_
  have hsub :
      (Process.put c p (.affine p [] (.valInt p e))
        (.println (.showInt (.var 0)) (.drop c))).substInt 0 e₀.eval =
      .put c p (.affine p [] (.valInt p (e.subst 0 e₀.eval)))
        (.println (.showInt (.lit e₀.eval)) (.drop c)) := by
    simp
  rw [hsub]
  refine .stepL step_top_cell_put ?_
  refine .stepL (.cutR (.println _ _)) ?_
  refine .stepL (step_top_cut (.cellDrop mint_payload_disposable)) ?_
  exact .stepL (step_top_cut .affineDiscard) .refl

/-! ### Section 1.1: Hello World (`main.tex:460–461`) -/

/-- §1.1 (`main.tex:460–461`): `proc main() { println("hello world " + (2 * 3)); [] }`. -/
@[expose] def helloWorldProc : Process :=
  .println (.append (.lit "hello world ") (.showInt (.mul (.lit 2) (.lit 3)))) .zero

/-- `helloWorldProc` is closed and well-typed (`0 ⊢ helloWorldProc`). -/
theorem helloWorldProc_typing : Typing 0 helloWorldProc :=
  .println .zero

/-- `helloWorldProc` belongs to the terminating `FirstOrderExp` fragment. -/
theorem helloWorldProc_firstOrder : helloWorldProc.FirstOrderExp :=
  trivial

/-- §1.1 (`main.tex:465–466`): `helloWorldProc` prints `"hello world 6"` and terminates at
`Process.zero`. -/
theorem helloWorldProc_trace :
    classLTS.MTr helloWorldProc [.print "hello world 6"] .zero := by
  have h1 : classLTS.Tr helloWorldProc (.print "hello world 6") .zero :=
    .println (.append (.lit "hello world ") (.showInt (.mul (.lit 2) (.lit 3)))) .zero
  exact .stepL h1 .refl

/-- Every complete execution of `helloWorldProc` terminates at `Process.zero` with observable
output `["hello world 6"]`. -/
theorem helloWorldProc_unique_complete_trace {μs : List StepLabel} {q : Process}
    (hmtr : classLTS.MTr helloWorldProc μs q) (hterm : classLTS.IsTerminal q) :
    q = .zero ∧ tracePrints μs = ["hello world 6"] := by
  cases hmtr with
  | refl =>
    have h1 : classLTS.Tr helloWorldProc (.print "hello world 6") .zero :=
      .println (.append (.lit "hello world ") (.showInt (.mul (.lit 2) (.lit 3)))) .zero
    exact absurd h1 (hterm _ _)
  | stepL hstep hrest =>
    cases hstep with
    | println _ _ =>
      cases hrest with
      | refl => exact ⟨rfl, rfl⟩
      | stepL hstep2 _ => cases hstep2

/-! ### Section 1.2: Basic Linear Session Programming (`main.tex:518–556`) -/

/-- §1.2 (`main.tex:518–528`): Arithmetic server `proc menu(m : tmenu)` offering `#Dup` (returns
`2 * n`) and `#Add` (returns `n1 + n2`). -/
@[expose] def menuProc (m : Chan) : Process :=
  .offer m [
    ("Dup", .recv m (m + 1) (.letInt (m + 1) 0
      (.send m (m + 2) (.valInt (m + 2) (.mul (.lit 2) (.var 0))) (.wait m .zero)))),
    ("Add", .recv m (m + 1) (.letInt (m + 1) 0
      (.recv m (m + 2) (.letInt (m + 2) 1
        (.send m (m + 3) (.valInt (m + 3) (.add (.var 0) (.var 1))) (.wait m .zero))))))
  ]

/-- §1.2 (`main.tex:532–536`): Client `proc alice0(c : ~tmenu)` invoking `#Dup` with `2` and
printing `"alice got " + m`. -/
@[expose] def alice0Proc (c : Chan) : Process :=
  .select c "Dup"
    (.send c (c + 1) (.valInt (c + 1) (.lit 2))
      (.recv c (c + 2) (.letInt (c + 2) 0
        (.println (.append (.lit "alice got ") (.showInt (.var 0))) (.close c)))))

/-- §1.2 (`main.tex:546–551`): Client `proc bob0(c : ~tmenu)` invoking `#Add` with `4` and `3`,
printing `"bob got " + m`. -/
@[expose] def bob0Proc (c : Chan) : Process :=
  .select c "Add"
    (.send c (c + 1) (.valInt (c + 1) (.lit 4))
      (.send c (c + 2) (.valInt (c + 2) (.lit 3))
        (.recv c (c + 3) (.letInt (c + 3) 0
          (.println (.append (.lit "bob got ") (.showInt (.var 0))) (.close c))))))

/-- §1.2 (`main.tex:538–542`): `proc main0() { cut { menu(s) | s : ~tmenu | alice0(s) } }`. -/
@[expose] def main0Proc : Process :=
  .cut 0 tmenuTy (menuProc 0) (alice0Proc 0)

/-- §1.2 (`main.tex:553–556`): `proc main1() { letc s : tmenu { menu(s) }; bob0(s) }`. -/
@[expose] def main1Proc : Process :=
  Process.letc 0 tmenuTy (menuProc 0) (bob0Proc 0)

/-- `menuProc m` has session type `m : tmenu`. -/
theorem menuProc_typing (m : ℕ) : Typing ((m, tmenuTy) ::ₘ 0) (menuProc m) := by
  refine .offer (by simp) (by simp) (by simp) ?_ (by simp)
  intro lbl a q hlook hqlook
  simp only [List.lookup] at hlook hqlook
  by_cases h1 : lbl == "Dup"
  · simp only [h1, Option.some.injEq] at hlook hqlook
    subst hlook; subst hqlook
    refine .recv ?_ (Nat.ne_of_lt (by omega)) (by simp) (by simp)
    refine .letInt ?_ (by simp)
    have hsend := Typing.send (Γ₁ := 0) (Γ₂ := 0) (x := m) (y := m + 2)
      (a := lintTy) (b := .wait) (.valInt (e := .mul (.lit 2) (.var 0))) (.wait .zero (by simp))
      (by simp) (by simp) (by simp) (LCtx.disjoint_zero_left _)
    simpa using hsend
  · simp only [h1] at hlook hqlook
    by_cases h2 : lbl == "Add"
    · simp only [h2, Option.some.injEq] at hlook hqlook
      subst hlook; subst hqlook
      refine .recv ?_ (Nat.ne_of_lt (by omega)) (by simp) (by simp)
      refine .letInt ?_ (by simp)
      refine .recv ?_ (Nat.ne_of_lt (by omega)) (by simp) (by simp)
      refine .letInt ?_ (by simp)
      have hsend := Typing.send (Γ₁ := 0) (Γ₂ := 0) (x := m) (y := m + 3)
        (a := lintTy) (b := .wait) (.valInt (e := .add (.var 0) (.var 1))) (.wait .zero (by simp))
        (by simp) (by simp) (by simp) (LCtx.disjoint_zero_left _)
      simpa using hsend
    · simp [h2] at hlook

/-- `alice0Proc c` has session type `c : ~tmenu` (`dtmenu`). -/
theorem alice0Proc_typing (c : ℕ) : Typing ((c, tmenuTy.dual) ::ₘ 0) (alice0Proc c) := by
  rw [tmenuTy_dual]
  refine .select (lbl := "Dup") (a := .send lintTy (.recv lintTy.dual .close)) rfl ?_ (by simp)
  have hrecv : Typing ((c, .recv lintTy.dual .close) ::ₘ 0)
      (.recv c (c + 2) (.letInt (c + 2) 0
        (.println (.append (.lit "alice got ") (.showInt (.var 0))) (.close c)))) := by
    refine .recv ?_ (Nat.ne_of_lt (by omega)) (by simp) (by simp)
    refine .letInt (.println .close) (by simp)
  have hsend := Typing.send (Γ₁ := 0) (Γ₂ := 0) (x := c) (y := c + 1)
    (.valInt (e := .lit 2)) hrecv (by simp) (by simp) (by simp) (LCtx.disjoint_zero_left _)
  simpa using hsend

/-- `bob0Proc c` has session type `c : ~tmenu` (`dtmenu`). -/
theorem bob0Proc_typing (c : ℕ) : Typing ((c, tmenuTy.dual) ::ₘ 0) (bob0Proc c) := by
  rw [tmenuTy_dual]
  refine .select (lbl := "Add")
    (a := .send lintTy (.send lintTy (.recv lintTy.dual .close))) rfl ?_ (by simp)
  have hrecv : Typing ((c, .recv lintTy.dual .close) ::ₘ 0)
      (.recv c (c + 3) (.letInt (c + 3) 0
        (.println (.append (.lit "bob got ") (.showInt (.var 0))) (.close c)))) := by
    refine .recv ?_ (Nat.ne_of_lt (by omega)) (by simp) (by simp)
    refine .letInt (.println .close) (by simp)
  have hsend2 := Typing.send (Γ₁ := 0) (Γ₂ := 0) (x := c) (y := c + 2)
    (.valInt (e := .lit 3)) hrecv (by simp) (by simp) (by simp) (LCtx.disjoint_zero_left _)
  have hsend1 := Typing.send (Γ₁ := 0) (Γ₂ := 0) (x := c) (y := c + 1)
    (.valInt (e := .lit 4)) (by simpa using hsend2)
    (by simp) (by simp) (by simp) (LCtx.disjoint_zero_left _)
  simpa using hsend1

/-- `main0Proc` is closed and well-typed (`0 ⊢ main0Proc`). -/
theorem main0Proc_typing : Typing 0 main0Proc := by
  simpa [main0Proc] using Typing.cut (menuProc_typing 0) (alice0Proc_typing 0)
    (by simp) (by simp) (LCtx.disjoint_zero_left _)

/-- `main1Proc` is closed and well-typed (`0 ⊢ main1Proc`). -/
theorem main1Proc_typing : Typing 0 main1Proc := by
  simpa [main1Proc] using Typing.cut (menuProc_typing 0) (bob0Proc_typing 0)
    (by simp) (by simp) (LCtx.disjoint_zero_left _)

/-- `main0Proc` is `FirstOrderExp`. -/
theorem main0Proc_firstOrder : main0Proc.FirstOrderExp := by
  simp [main0Proc, menuProc, alice0Proc, Process.FirstOrderExp.firstOrderExpBranches]

/-- `main1Proc` is `FirstOrderExp`. -/
theorem main1Proc_firstOrder : main1Proc.FirstOrderExp := by
  simp [main1Proc, menuProc, bob0Proc, Process.FirstOrderExp.firstOrderExpBranches]

/-- `main0Proc` is strongly normalizing in `classLTS`. -/
theorem main0Proc_terminating : Relation.SN classLTS.UnlabelledTr main0Proc :=
  strong_normalization main0Proc_typing main0Proc_firstOrder

/-- `main1Proc` is strongly normalizing in `classLTS`. -/
theorem main1Proc_terminating : Relation.SN classLTS.UnlabelledTr main1Proc :=
  strong_normalization main1Proc_typing main1Proc_firstOrder

/-- §1.2 (`main.tex:538–542`): `main0Proc` prints `"alice got 4"` and terminates at
`Process.zero`. -/
theorem main0Proc_trace :
    ∃ μs : List StepLabel, classLTS.MTr main0Proc μs .zero ∧
      tracePrints μs = ["alice got 4"] := by
  refine ⟨[.tau, .tau, .tau, .tau, .tau, .print "alice got 4", .tau], ?_, rfl⟩
  refine .stepL (step_top_cut (.symm (a := tmenuTy) (.selectOffer (lbl := "Dup") rfl rfl))) ?_
  refine .stepL (step_top_cut (.sendRecv (w := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide))) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (step_top_cut .valInt)) ?_
  conv => arg 2; simp
  refine .stepL (step_top_cut (.symm (a := .recv lintTy.dual .close)
    (.sendRecv (w := 11) (by decide) (by decide) (by decide) (by decide) (by decide)))) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (step_top_cut .valInt)) ?_
  conv => arg 2; simp
  refine .stepL (.cutR (.println _ (.close 0))) ?_
  exact .stepL (step_top_cut (.symm .closeWait)) .refl

/-- §1.2 (`main.tex:553–556`): `main1Proc` prints `"bob got 7"` and terminates at
`Process.zero`. -/
theorem main1Proc_trace :
    ∃ μs : List StepLabel, classLTS.MTr main1Proc μs .zero ∧
      tracePrints μs = ["bob got 7"] := by
  refine ⟨[.tau, .tau, .tau, .tau, .tau, .tau, .tau, .print "bob got 7", .tau], ?_, rfl⟩
  refine .stepL (step_top_cut (.symm (a := tmenuTy) (.selectOffer (lbl := "Add") rfl rfl))) ?_
  refine .stepL (step_top_cut (.sendRecv (w := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide))) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (step_top_cut .valInt)) ?_
  conv => arg 2; simp
  refine .stepL (step_top_cut (.sendRecv (w := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide))) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (step_top_cut .valInt)) ?_
  conv => arg 2; simp
  refine .stepL (step_top_cut (.symm (a := .recv lintTy.dual .close)
    (.sendRecv (w := 12) (by decide) (by decide) (by decide) (by decide) (by decide)))) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (step_top_cut .valInt)) ?_
  conv => arg 2; simp
  refine .stepL (.cutR (.println _ (.close 0))) ?_
  exact .stepL (step_top_cut (.symm .closeWait)) .refl

/-! ### Pure Linear Propositions-as-Types Witness (`Cslib.Logic.CLL.Proof`) -/

/-- Pure linear server-client session demonstrating direct erasure from CLASS typing to a
sequent calculus derivation in `Cslib.Logic.CLL.Proof`. -/
theorem linear_session_cll_proof_witness :
    Nonempty (Cslib.Logic.CLL.Proof
      (LCtx.toCLL ((0, SessTy.offer [("Dup", .wait), ("Add", .wait)]) ::ₘ (1, .close) ::ₘ 0))) := by
  have hp : PureCLLTyping
      ((0, SessTy.offer [("Dup", .wait), ("Add", .wait)]) ::ₘ (1, .close) ::ₘ 0)
      (.offer 0 [("Dup", .wait 0 (.close 1)), ("Add", .wait 0 (.close 1))]) := by
    refine .offer2 (by decide) ?_ ?_ (by simp)
    · exact .wait .close (by simp)
    · exact .wait .close (by simp)
  exact typing_to_cll_proof hp

/-! ### Section 1.3: Replicated Session Programming (`main.tex:577–599`) -/

/-- §1.3 (`main.tex:577–579`): `proc rserver(sm : !tmenu) { !sm(m); menu(m) }`. -/
@[expose] def rserverProc (sm : Chan) : Process :=
  .bang sm (sm + 10) (menuProc (sm + 10))

/-- §1.3 (`main.tex:587–589`): `proc alice(; rs : ~tmenu) { call rs(a); alice0(a) }`. -/
@[expose] def aliceProc (rs : Chan) : Process :=
  .call rs (rs + 10) (alice0Proc (rs + 10))

/-- §1.3 (`main.tex:583–585`): `proc bob(; rs : ~tmenu) { call rs(b); bob0(b) }`. -/
@[expose] def bobProc (rs : Chan) : Process :=
  .call rs (rs + 10) (bob0Proc (rs + 10))

/-- §1.3 (`main.tex:593–599`): `proc main() { letc s : !tmenu { rserver(s) }; par { alice(;s) ||
bob(;s) } }` (with explicit exponential contraction `shareExp s`). -/
@[expose] def mainRepProc : Process :=
  Process.letc 0 (.bang tmenuTy) (rserverProc 0)
    (.shareExp 0 (aliceProc 0) (bobProc 0))

/-- `rserverProc sm` has replicated session type `sm : !tmenu`. -/
theorem rserverProc_typing (sm : Chan) :
    Typing ((sm, .bang tmenuTy) ::ₘ 0) (rserverProc sm) :=
  .bang (menuProc_typing (sm + 10))

/-- `aliceProc rs` has exponential client type `rs : ?~tmenu`. -/
theorem aliceProc_typing (rs : Chan) :
    Typing ((rs, .quest tmenuTy.dual) ::ₘ 0) (aliceProc rs) :=
  .call (alice0Proc_typing (rs + 10)) (by simp) (by simp)

/-- `bobProc rs` has exponential client type `rs : ?~tmenu`. -/
theorem bobProc_typing (rs : Chan) :
    Typing ((rs, .quest tmenuTy.dual) ::ₘ 0) (bobProc rs) :=
  .call (bob0Proc_typing (rs + 10)) (by simp) (by simp)

/-- `mainRepProc` is closed and well-typed (`0 ⊢ mainRepProc`). -/
theorem mainRepProc_typing : Typing 0 mainRepProc := by
  have hsh : Typing ((0, .quest tmenuTy.dual) ::ₘ 0)
      (.shareExp 0 (aliceProc 0) (bobProc 0)) := by
    simpa using Typing.shareExp (aliceProc_typing 0) (bobProc_typing 0)
      (by simp) (by simp) (LCtx.disjoint_zero_left _)
  simpa [mainRepProc] using Typing.cut (rserverProc_typing 0) hsh
    (by simp) (by simp) (LCtx.disjoint_zero_left _)

/-- `mainRepProc` is `FirstOrderExp` (`menuProc` is exponential-free). -/
theorem mainRepProc_firstOrder : mainRepProc.FirstOrderExp := by
  simp [mainRepProc, rserverProc, aliceProc, bobProc, menuProc, alice0Proc, bob0Proc,
    Process.FirstOrderExp.firstOrderExpBranches, Process.expUses.expUsesBranches]

/-- `mainRepProc` is strongly normalizing in `classLTS`. -/
theorem mainRepProc_terminating : Relation.SN classLTS.UnlabelledTr mainRepProc :=
  strong_normalization mainRepProc_typing mainRepProc_firstOrder

private def shift10Perm : Equiv.Perm Chan :=
  Equiv.swap 0 10 * Equiv.swap 1 11 * Equiv.swap 2 12 * Equiv.swap 3 13

private theorem mainRepProc_spawns_par :
    ∃ μs : List StepLabel,
      classLTS.MTr mainRepProc μs
        (.par
          (main0Proc.perm (Equiv.swap 10 40 * shift10Perm))
          (main1Proc.perm (Equiv.swap 10 50 * shift10Perm))) ∧
      tracePrints μs = [] := by
  have s1 : classLTS.Tr mainRepProc .tau
      (.par
        (.cut 0 (.bang tmenuTy) (rserverProc 0) (aliceProc 0))
        (.cut 0 (.bang tmenuTy) (rserverProc 0) (bobProc 0))) :=
    step_top_cut .bangShare
  have s2 : classLTS.Tr
      (.cut 0 (.bang tmenuTy) (rserverProc 0) (aliceProc 0)) .tau
      (.cut 40 tmenuTy ((menuProc 10).perm (Equiv.swap 10 40))
        ((alice0Proc 10).perm (Equiv.swap 10 40))) :=
    step_top_cut (.bangCall (w := 40)
      (by decide) (by decide) (by decide) (by decide) (by decide))
  have s3 : classLTS.Tr
      (.cut 0 (.bang tmenuTy) (rserverProc 0) (bobProc 0)) .tau
      (.cut 50 tmenuTy ((menuProc 10).perm (Equiv.swap 10 50))
        ((bob0Proc 10).perm (Equiv.swap 10 50))) :=
    step_top_cut (.bangCall (w := 50)
      (by decide) (by decide) (by decide) (by decide) (by decide))
  have hL : main0Proc.perm (Equiv.swap 10 40 * shift10Perm) =
      .cut 40 tmenuTy ((menuProc 10).perm (Equiv.swap 10 40))
        ((alice0Proc 10).perm (Equiv.swap 10 40)) := by
    simp [main0Proc, menuProc, alice0Proc, Process.perm.permBranches, shift10Perm,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hR : main1Proc.perm (Equiv.swap 10 50 * shift10Perm) =
      .cut 50 tmenuTy ((menuProc 10).perm (Equiv.swap 10 50))
        ((bob0Proc 10).perm (Equiv.swap 10 50)) := by
    simp [main1Proc, menuProc, bob0Proc, Process.perm.permBranches, shift10Perm,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [hL, hR]
  exact ⟨[.tau, .tau, .tau],
    .stepL s1 (.stepL (.parL s2) (.stepL (.parR s3) .refl)), rfl⟩

/-- §1.3 (`main.tex:593–599`): `mainRepProc` can schedule Alice before Bob, printing
`["alice got 4", "bob got 7"]` and terminating at `Process.zero`. -/
theorem mainRepProc_trace_alice_bob :
    ∃ μs : List StepLabel, classLTS.MTr mainRepProc μs .zero ∧
      tracePrints μs = ["alice got 4", "bob got 7"] := by
  obtain ⟨μ₀, h0, hp0⟩ := mainRepProc_spawns_par
  obtain ⟨μ₁, h1, hp1⟩ := main0Proc_trace
  obtain ⟨μ₂, h2, hp2⟩ := main1Proc_trace
  have h1' := mtr_perm (Equiv.swap 10 40 * shift10Perm) h1
  have h2' := mtr_perm (Equiv.swap 10 50 * shift10Perm) h2
  have hcomb : classLTS.MTr mainRepProc (μ₀ ++ μ₁ ++ (.tau :: μ₂)) .zero := by
    have hstep1 := mtr_trans h0 (mtr_parL h1')
    have hstep2 : classLTS.MTr (.par .zero (main1Proc.perm (Equiv.swap 10 50 * shift10Perm)))
        (.tau :: μ₂) .zero :=
      .stepL (.parZeroL _) h2'
    simpa [List.append_assoc] using mtr_trans hstep1 hstep2
  exact ⟨μ₀ ++ μ₁ ++ (.tau :: μ₂), hcomb, by
    simp [tracePrints_append, tracePrints, hp0, hp1, hp2]⟩

/-- §1.3 (`main.tex:593–599`): `mainRepProc` can also schedule Bob before Alice, printing
`["bob got 7", "alice got 4"]` and terminating at `Process.zero`. -/
theorem mainRepProc_trace_bob_alice :
    ∃ μs : List StepLabel, classLTS.MTr mainRepProc μs .zero ∧
      tracePrints μs = ["bob got 7", "alice got 4"] := by
  obtain ⟨μ₀, h0, hp0⟩ := mainRepProc_spawns_par
  obtain ⟨μ₁, h1, hp1⟩ := main0Proc_trace
  obtain ⟨μ₂, h2, hp2⟩ := main1Proc_trace
  have h1' := mtr_perm (Equiv.swap 10 40 * shift10Perm) h1
  have h2' := mtr_perm (Equiv.swap 10 50 * shift10Perm) h2
  have hcomb : classLTS.MTr mainRepProc (μ₀ ++ μ₂ ++ (.tau :: μ₁)) .zero := by
    have hstep1 := mtr_trans h0 (mtr_parR h2')
    have hstep2 : classLTS.MTr (.par (main0Proc.perm (Equiv.swap 10 40 * shift10Perm)) .zero)
        (.tau :: μ₁) .zero :=
      .stepL (.parZeroR _) h1'
    simpa [List.append_assoc] using mtr_trans hstep1 hstep2
  exact ⟨μ₀ ++ μ₂ ++ (.tau :: μ₁), hcomb, by
    simp [tracePrints_append, tracePrints, hp0, hp1, hp2]⟩

/-! ### Section 1.6: Shared Mutable State (`main.tex:767–833`) -/

/-- Helper constructing an affine integer cell value `affine y; valInt y e`. -/
@[expose] def affIntProc (y : Chan) (e : IntExpr) : Process :=
  .affine y [] (.valInt y e)

private theorem affIntProc_typing (y : Chan) (e : IntExpr) :
    Typing ((y, .affine lintTy) ::ₘ 0) (affIntProc y e) :=
  .affine .nil .valInt (by simp)

/-- §1.6 (`main.tex:767–775`): Linear reference cell example `main0m`. -/
@[expose] def main0mProc : Process :=
  Process.letc 0 mintTy
    (.cell 0 1 (affIntProc 1 (.lit 42)))
    (.take 0 2 (.use 2 (.letInt 2 0
      (.println (.showInt (.var 0))
        (.put 0 3 (affIntProc 3 (.var 0)) (.drop 0))))))

/-- `main0mProc` is closed and well-typed (`0 ⊢ main0mProc`). -/
theorem main0mProc_typing : Typing 0 main0mProc := by
  have hcell : Typing ((0, mintTy) ::ₘ 0) (.cell 0 1 (affIntProc 1 (.lit 42))) :=
    .cell mint_payload_disposable (affIntProc_typing 1 (.lit 42)) (by simp) (by simp)
  have hput : Typing ((0, .usageL (SessTy.affine lintTy).dual) ::ₘ 0)
      (.put 0 3 (affIntProc 3 (.var 0)) (.drop 0)) := by
    simpa using Typing.put mint_payload_disposable (affIntProc_typing 3 (.var 0))
      (.drop mint_payload_disposable) (by simp) (by simp) (by simp) (LCtx.disjoint_zero_left _)
  have htake : Typing ((0, mintTy.dual) ::ₘ 0)
      (.take 0 2 (.use 2 (.letInt 2 0
        (.println (.showInt (.var 0)) (.put 0 3 (affIntProc 3 (.var 0)) (.drop 0)))))) := by
    refine .take mint_payload_disposable ?_ (by decide) (by simp) (by simp)
    refine .use ?_ (by simp)
    refine .letInt (.println hput) (by simp)
  simpa [main0mProc] using Typing.cut hcell htake
    (by simp) (by simp) (LCtx.disjoint_zero_left _)

/-- `main0mProc` is `FirstOrderExp`. -/
theorem main0mProc_firstOrder : main0mProc.FirstOrderExp := by
  simp [main0mProc, affIntProc]

/-- `main0mProc` is strongly normalizing in `classLTS`. -/
theorem main0mProc_terminating : Relation.SN classLTS.UnlabelledTr main0mProc :=
  strong_normalization main0mProc_typing main0mProc_firstOrder

/-- §1.6 (`main.tex:767–775`): `main0mProc` prints `["42"]` and terminates at `Process.zero`. -/
theorem main0mProc_trace :
    ∃ μs : List StepLabel, classLTS.MTr main0mProc μs .zero ∧
      tracePrints μs = ["42"] := by
  refine ⟨[.tau, .tau, .tau, .print "42", .tau, .tau, .tau], ?_, rfl⟩
  dsimp only [main0mProc, affIntProc]
  refine .stepL (step_top_cell_take (w := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (step_top_cut .affineUse)) ?_
  refine .stepL (.cutR (step_top_cut .valInt)) ?_
  conv => arg 2; simp
  refine .stepL (.cutR (.println _ _)) ?_
  refine .stepL step_top_cell_put ?_
  refine .stepL (step_top_cut (.cellDrop mint_payload_disposable)) ?_
  exact .stepL (step_top_cut .affineDiscard) .refl

/-- §1.6 (`main.tex:780–789`): Increment thread of `main1m`:
`take m(x); put m(x + 1); println(x); drop m`. -/
@[expose] def main1mInc (m : Chan) : Process :=
  .take m (m + 1) (.use (m + 1) (.letInt (m + 1) 0
    (.put m (m + 2) (affIntProc (m + 2) (.add (.var 0) (.lit 1)))
      (.println (.showInt (.var 0)) (.drop m)))))

/-- §1.6 (`main.tex:780–789`): Decrement thread of `main1m`:
`take m(x); put m(x - 1); println(x); drop m`. -/
@[expose] def main1mDec (m : Chan) : Process :=
  .take m (m + 1) (.use (m + 1) (.letInt (m + 1) 0
    (.put m (m + 2) (affIntProc (m + 2) (.sub (.var 0) (.lit 1)))
      (.println (.showInt (.var 0)) (.drop m)))))

/-- §1.6 (`main.tex:780–789`): Shared mutable cell example `main1m` with two concurrent threads
sharing cell `m` initialized to `2`. -/
@[expose] def main1mProc : Process :=
  Process.letc 0 mintTy
    (.cell 0 1 (affIntProc 1 (.lit 2)))
    (.share .both 0 (main1mInc 0) (main1mDec 0))

private theorem main1mInc_typing (m : ℕ) :
    Typing ((m, mintTy.dual) ::ₘ 0) (main1mInc m) := by
  have hput : Typing ((m, .usageL (SessTy.affine lintTy).dual) ::ₘ 0)
      (.put m (m + 2) (affIntProc (m + 2) (.add (.var 0) (.lit 1)))
        (.println (.showInt (.var 0)) (.drop m))) := by
    simpa using Typing.put mint_payload_disposable (affIntProc_typing (m + 2) _)
      (.println (.drop mint_payload_disposable))
      (by simp) (by simp) (by simp) (LCtx.disjoint_zero_left _)
  refine .take mint_payload_disposable ?_ (Nat.ne_of_lt (by omega)) (by simp) (by simp)
  refine .use ?_ (by simp)
  exact .letInt hput (by simp)

private theorem main1mDec_typing (m : ℕ) :
    Typing ((m, mintTy.dual) ::ₘ 0) (main1mDec m) := by
  have hput : Typing ((m, .usageL (SessTy.affine lintTy).dual) ::ₘ 0)
      (.put m (m + 2) (affIntProc (m + 2) (.sub (.var 0) (.lit 1)))
        (.println (.showInt (.var 0)) (.drop m))) := by
    simpa using Typing.put mint_payload_disposable (affIntProc_typing (m + 2) _)
      (.println (.drop mint_payload_disposable))
      (by simp) (by simp) (by simp) (LCtx.disjoint_zero_left _)
  refine .take mint_payload_disposable ?_ (Nat.ne_of_lt (by omega)) (by simp) (by simp)
  refine .use ?_ (by simp)
  exact .letInt hput (by simp)

/-- `main1mProc` is closed and well-typed (`0 ⊢ main1mProc`). -/
theorem main1mProc_typing : Typing 0 main1mProc := by
  have hcell : Typing ((0, mintTy) ::ₘ 0) (.cell 0 1 (affIntProc 1 (.lit 2))) :=
    .cell mint_payload_disposable (affIntProc_typing 1 (.lit 2)) (by simp) (by simp)
  have hsh : Typing ((0, mintTy.dual) ::ₘ 0) (.share .both 0 (main1mInc 0) (main1mDec 0)) := by
    simpa using Typing.shareBoth mint_payload_disposable
      (main1mInc_typing 0) (main1mDec_typing 0) (by simp) (by simp) (LCtx.disjoint_zero_left _)
  simpa [main1mProc] using Typing.cut hcell hsh
    (by simp) (by simp) (LCtx.disjoint_zero_left _)

/-- `main1mProc` is `FirstOrderExp`. -/
theorem main1mProc_firstOrder : main1mProc.FirstOrderExp := by
  simp [main1mProc, main1mInc, main1mDec, affIntProc]

/-- `main1mProc` is strongly normalizing in `classLTS`. -/
theorem main1mProc_terminating : Relation.SN classLTS.UnlabelledTr main1mProc :=
  strong_normalization main1mProc_typing main1mProc_firstOrder

/-- §1.6 (`main.tex:793`): Schedule 1 of `main1m` (increment thread takes first): prints
`["2", "3"]` and terminates cleanly at `Process.zero`. -/
theorem main1mProc_trace_2_3 :
    ∃ μs : List StepLabel, classLTS.MTr main1mProc μs .zero ∧
      tracePrints μs = ["2", "3"] := by
  refine ⟨[.tau, .tau, .tau, .tau, .print "2", .tau, .tau, .tau, .tau, .tau,
    .print "3", .tau, .tau], ?_, rfl⟩
  dsimp only [main1mProc, main1mInc, affIntProc]
  refine .stepL (Step.cutCellTakeL (w := 10) (.hole _)
    (.shareSameL (.base (.hole _)) (by simp))
    (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (.shareL (step_top_cut .affineUse))) ?_
  refine .stepL (.cutR (.shareL (step_top_cut .valInt))) ?_
  conv => arg 2; simp
  refine .stepL (Step.cutCellPutL (.hole _)
    (.shareSameL (.base (.hole _)) (by simp))
    (by simp) (by simp)) ?_
  conv => arg 2; simp
  refine .stepL (.cutR (.shareL (.println _ _))) ?_
  refine .stepL (.cutR (.shareDropL (.hole _) (by simp))) ?_
  conv => arg 2; simp; dsimp only [main1mDec, affIntProc]
  exact mtr_top_cell_put_print_drop (w := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- §1.6 (`main.tex:793`): Schedule 2 of `main1m` (decrement thread takes first): prints
`["2", "1"]` and terminates cleanly at `Process.zero`. -/
theorem main1mProc_trace_2_1 :
    ∃ μs : List StepLabel, classLTS.MTr main1mProc μs .zero ∧
      tracePrints μs = ["2", "1"] := by
  refine ⟨[.tau, .tau, .tau, .tau, .print "2", .tau, .tau, .tau, .tau, .tau,
    .print "1", .tau, .tau], ?_, rfl⟩
  dsimp only [main1mProc, main1mDec, affIntProc]
  refine .stepL (Step.cutCellTakeL (w := 10) (.hole _)
    (.shareSameR (.base (.hole _)) (by simp))
    (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (.shareR (step_top_cut .affineUse))) ?_
  refine .stepL (.cutR (.shareR (step_top_cut .valInt))) ?_
  conv => arg 2; simp
  refine .stepL (Step.cutCellPutL (.hole _)
    (.shareSameR (.base (.hole _)) (by simp))
    (by simp) (by simp)) ?_
  conv => arg 2; simp
  refine .stepL (.cutR (.shareR (.println _ _))) ?_
  refine .stepL (.cutR (.shareDropR (.hole _) (by simp))) ?_
  conv => arg 2; simp; dsimp only [main1mInc, affIntProc]
  exact mtr_top_cell_put_print_drop (w := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- §1.6 (`main.tex:806–813`): Higher-order cell sender `proc sender(s : HO)`:
allocates cell `m` holding `2`, shares `m` between sending an alias along `s` (desugared via
`send s y (fwd y m) (wait s zero)`) and incrementing `m` concurrently before dropping `m`. -/
@[expose] def senderProc (s : Chan) : Process :=
  Process.letc (s + 1) mintTy
    (.cell (s + 1) (s + 2) (affIntProc (s + 2) (.lit 2)))
    (.share .both (s + 1)
      (.send s (s + 3) (.fwd (s + 3) (s + 1)) (.wait s .zero))
      (.take (s + 1) (s + 4) (.use (s + 4) (.letInt (s + 4) 0
        (.put (s + 1) (s + 5) (affIntProc (s + 5) (.add (.var 0) (.lit 1)))
          (.drop (s + 1)))))))

/-- §1.6 (`main.tex:817–824`): Higher-order cell receiver `proc receiver(s : ~HO)`:
receives shared cell alias `c`, reads and prints its contents, resets it to `0`, drops `c`, and
closes `s`. -/
@[expose] def receiverProc (s : Chan) : Process :=
  .recv s (s + 6)
    (.take (s + 6) (s + 7) (.use (s + 7) (.letInt (s + 7) 0
      (.println (.showInt (.var 0))
        (.put (s + 6) (s + 8) (affIntProc (s + 8) (.lit 0))
          (.par (.drop (s + 6)) (.close s)))))))

/-- §1.6 (`main.tex:828–833`): `proc pass() { letc s : HO { sender(s) }; receiver(s) }`. -/
@[expose] def passProc : Process :=
  Process.letc 0 hoTy (senderProc 0) (receiverProc 0)

/-- `senderProc s` has session type `s : HO`. -/
theorem senderProc_typing (s : ℕ) : Typing ((s, hoTy) ::ₘ 0) (senderProc s) := by
  have hcell : Typing ((s + 1, mintTy) ::ₘ 0)
      (.cell (s + 1) (s + 2) (affIntProc (s + 2) (.lit 2))) :=
    .cell mint_payload_disposable (affIntProc_typing (s + 2) (.lit 2)) (by simp) (by simp)
  have hfwd : Typing ((s + 3, mintTy) ::ₘ (s + 1, mintTy.dual) ::ₘ 0) (.fwd (s + 3) (s + 1)) :=
    .fwd (Nat.ne_of_gt (by omega))
  have hsend : Typing ((s, hoTy) ::ₘ (s + 1, mintTy.dual) ::ₘ 0)
      (.send s (s + 3) (.fwd (s + 3) (s + 1)) (.wait s .zero)) := by
    have h0 := Typing.send (Γ₁ := (s + 1, mintTy.dual) ::ₘ 0) (Γ₂ := 0) (x := s)
      hfwd (.wait .zero (by simp))
      (by simp)
      (by simp)
      (by simp) (LCtx.disjoint_zero_right _)
    simpa using h0
  have hsend' : Typing ((s + 1, mintTy.dual) ::ₘ (s, hoTy) ::ₘ 0)
      (.send s (s + 3) (.fwd (s + 3) (s + 1)) (.wait s .zero)) := by
    rwa [Multiset.cons_swap]
  have hput : Typing ((s + 1, .usageL (SessTy.affine lintTy).dual) ::ₘ 0)
      (.put (s + 1) (s + 5) (affIntProc (s + 5) (.add (.var 0) (.lit 1))) (.drop (s + 1))) := by
    simpa using Typing.put mint_payload_disposable (affIntProc_typing (s + 5) _)
      (.drop mint_payload_disposable) (by simp) (by simp) (by simp) (LCtx.disjoint_zero_left _)
  have hinc : Typing ((s + 1, mintTy.dual) ::ₘ 0)
      (.take (s + 1) (s + 4) (.use (s + 4) (.letInt (s + 4) 0
        (.put (s + 1) (s + 5) (affIntProc (s + 5) (.add (.var 0) (.lit 1)))
          (.drop (s + 1)))))) := by
    refine .take mint_payload_disposable ?_ (Nat.ne_of_lt (by omega)) (by simp) (by simp)
    refine .use ?_ (by simp)
    exact .letInt hput (by simp)
  have hsh : Typing ((s + 1, mintTy.dual) ::ₘ (s, hoTy) ::ₘ 0)
      (.share .both (s + 1)
        (.send s (s + 3) (.fwd (s + 3) (s + 1)) (.wait s .zero))
        (.take (s + 1) (s + 4) (.use (s + 4) (.letInt (s + 4) 0
          (.put (s + 1) (s + 5) (affIntProc (s + 5) (.add (.var 0) (.lit 1)))
            (.drop (s + 1))))))) := by
    simpa using Typing.shareBoth mint_payload_disposable hsend' hinc
      (by simp) (by simp) (LCtx.disjoint_zero_right _)
  simpa [senderProc] using Typing.cut hcell hsh
    (by simp) (by simp) (LCtx.disjoint_zero_left _)

/-- `receiverProc s` has session type `s : ~HO`. -/
theorem receiverProc_typing (s : ℕ) : Typing ((s, hoTy.dual) ::ₘ 0) (receiverProc s) := by
  have hpar : Typing ((s + 6, mintTy.dual) ::ₘ (s, .close) ::ₘ 0)
      (.par (.drop (s + 6)) (.close s)) := by
    have h0 := Typing.par (Γ₁ := (s + 6, mintTy.dual) ::ₘ 0) (Γ₂ := (s, .close) ::ₘ 0)
      (.drop mint_payload_disposable) .close
      (LCtx.Disjoint.mk (fun u hu hm ↦ by
        simp only [LCtx.chans_cons, LCtx.chans_zero, Multiset.mem_cons,
          Multiset.notMem_zero, or_false] at hu hm
        exact Nat.ne_of_gt (by omega) (hu.symm.trans hm)))
    simpa using h0
  have hput : Typing ((s + 6, .usageL (SessTy.affine lintTy).dual) ::ₘ (s, .close) ::ₘ 0)
      (.put (s + 6) (s + 8) (affIntProc (s + 8) (.lit 0))
        (.par (.drop (s + 6)) (.close s))) := by
    simpa using Typing.put mint_payload_disposable (affIntProc_typing (s + 8) (.lit 0)) hpar
      (by simp) (by simp) (by simp) (LCtx.disjoint_zero_left _)
  refine .recv ?_ (Nat.ne_of_lt (by omega)) (by simp) (by simp)
  refine .take mint_payload_disposable ?_ (Nat.ne_of_lt (by omega))
    (by simp) (by simp)
  refine .use ?_ (by simp)
  exact .letInt (.println hput) (by simp)

/-- `passProc` is closed and well-typed (`0 ⊢ passProc`). -/
theorem passProc_typing : Typing 0 passProc := by
  simpa [passProc] using Typing.cut (senderProc_typing 0) (receiverProc_typing 0)
    (by simp) (by simp) (LCtx.disjoint_zero_left _)

/-- `passProc` is `FirstOrderExp`. -/
theorem passProc_firstOrder : passProc.FirstOrderExp := by
  simp [passProc, senderProc, receiverProc, affIntProc]

/-- `passProc` is strongly normalizing and terminates leak-free at `Process.zero`. -/
theorem passProc_terminating : Relation.SN classLTS.UnlabelledTr passProc :=
  strong_normalization passProc_typing passProc_firstOrder

private theorem passProc_handover :
    classLTS.MTr passProc [.tau, .tau]
      (.cut 1 mintTy (.cell 1 2 (affIntProc 2 (.lit 2)))
        (.share .both 1
          (.cut 0 .wait (.wait 0 .zero)
            (.take 1 7 (.use 7 (.letInt 7 0
              (.println (.showInt (.var 0))
                (.put 1 8 (affIntProc 8 (.lit 0)) (.par (.drop 1) (.close 0))))))))
          (.take 1 4 (.use 4 (.letInt 4 0
            (.put 1 5 (affIntProc 5 (.add (.var 0) (.lit 1))) (.drop 1))))))) := by
  dsimp only [passProc, senderProc, receiverProc, affIntProc]
  refine .stepL (Step.cutPrincipal
    (.cutR (by decide) (by decide) (.shareL (by decide) (by decide) (.hole _)))
    (.hole _)
    (by simp)
    (by simp)
    (.sendRecv (w := 20) (by decide) (by decide) (by decide) (by decide) (by decide))) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (.shareL (.cutR (step_top_cut (.fwdL (by decide) (by decide)))))) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  exact .refl

/-- §1.6 (`main.tex:828–838`): Schedule 1 of `pass` (receiver takes before sender increments):
prints `["2"]` and terminates at `Process.zero` with zero leaked cells or dangling references. -/
theorem passProc_trace_2 :
    ∃ μs : List StepLabel, classLTS.MTr passProc μs .zero ∧
      tracePrints μs = ["2"] := by
  refine ⟨_, mtr_trans passProc_handover (μs₂ :=
      [.tau, .tau, .tau, .print "2", .tau, .tau, .tau, .tau, .tau, .tau, .tau, .tau, .tau, .tau])
      ?_, rfl⟩
  dsimp only [affIntProc]
  refine .stepL (Step.cutCellTakeL (w := 10) (.hole _)
    (.shareSameL (.base (.cutR (by decide) (by decide) (.hole _)))
      (by simp))
    (by simp)
    (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (.cutR (.shareL (step_top_cut .affineUse)))) ?_
  refine .stepL (.cutR (.cutR (.shareL (step_top_cut .valInt)))) ?_
  conv => arg 2; simp
  refine .stepL (.cutR (.cutR (.shareL (.println _ _)))) ?_
  refine .stepL (.cutR (Step.cutCellPutL (.hole _)
    (.shareSameL (.base (.hole _)) (by simp))
    (by simp) (by simp))) ?_
  conv => arg 2; simp
  refine .stepL (.cutR (.cutR (.shareDropL (.parL (by decide) (.hole _))
    (by simp)))) ?_
  conv => arg 2; simp
  refine .stepL (Step.cutPrincipal (.hole _)
    (.cutR (by decide) (by decide) (.parR (by decide) (.hole _)))
    (by simp)
    (by simp)
    (.symm .closeWait)) ?_
  conv => arg 2; simp
  refine .stepL (.cutR (.parZeroR _)) ?_
  refine .stepL (step_top_cell_take (w := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (step_top_cut .affineUse)) ?_
  refine .stepL (.cutR (step_top_cut .valInt)) ?_
  conv => arg 2; simp
  refine .stepL step_top_cell_put ?_
  refine .stepL (step_top_cut (.cellDrop mint_payload_disposable)) ?_
  exact .stepL (step_top_cut .affineDiscard) .refl

/-- §1.6 (`main.tex:828–838`): Schedule 2 of `pass` (sender increments `2 ↦ 3` before receiver
takes): prints `["3"]` and terminates at `Process.zero` with zero leaks or dangling references. -/
theorem passProc_trace_3 :
    ∃ μs : List StepLabel, classLTS.MTr passProc μs .zero ∧
      tracePrints μs = ["3"] := by
  refine ⟨_, mtr_trans passProc_handover (μs₂ :=
      [.tau, .tau, .tau, .tau, .tau, .tau, .tau, .tau, .print "3", .tau, .tau, .tau, .tau, .tau])
      ?_, rfl⟩
  dsimp only [affIntProc]
  refine .stepL (Step.cutCellTakeL (w := 10) (.hole _)
    (.shareSameR (.base (.hole _)) (by simp))
    (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (.shareR (step_top_cut .affineUse))) ?_
  refine .stepL (.cutR (.shareR (step_top_cut .valInt))) ?_
  conv => arg 2; simp
  refine .stepL (Step.cutCellPutL (.hole _)
    (.shareSameR (.base (.hole _)) (by simp))
    (by simp) (by simp)) ?_
  conv => arg 2; simp
  refine .stepL (.cutR (.shareDropR (.hole _) (by simp))) ?_
  conv => arg 2; simp
  refine .stepL (Step.cutCellTakeL (w := 11) (.hole _)
    (.base (.cutR (by decide) (by decide) (.hole _)))
    (by simp)
    (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  conv => arg 2; simp [Equiv.swap_apply_def]
  refine .stepL (.cutR (.cutR (step_top_cut .affineUse))) ?_
  refine .stepL (.cutR (.cutR (step_top_cut .valInt))) ?_
  conv => arg 2; simp
  refine .stepL (.cutR (.cutR (.println _ _))) ?_
  refine .stepL (.cutR (Step.cutCellPutL (.hole _) (.base (.hole _))
    (by simp) (by simp))) ?_
  conv => arg 2; simp
  refine .stepL (Step.cutPrincipal (.hole _)
    (.cutR (by decide) (by decide) (.parR (by decide) (.hole _)))
    (by simp)
    (by simp)
    (.symm .closeWait)) ?_
  conv => arg 2; simp
  refine .stepL (.cutR (.parZeroR _)) ?_
  refine .stepL (step_top_cut (.cellDrop mint_payload_disposable)) ?_
  exact .stepL (step_top_cut .affineDiscard) .refl

end Papers.arxiv_2505_20848
