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

public import Papers.arxiv_2505_20848.CoreContexts
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Core CLASS Operational Semantics (`Cslib.LTS`), Subject Reduction, and Strong Normalization

This module defines the labelled transition system `classLTS : Cslib.LTS Process StepLabel` for
the core CLASS calculus (`arXiv:2505.20848`, Abstract & §1), using the linear and cell-sharing
evaluation contexts from `CoreContexts` to model linear session synchronizations, affine disposal,
shared mutable reference-cell `take`/`put`/`drop`/`share` operations, and replicated calls.

## Main definitions

- `Papers.arxiv_2505_20848.StepLabel`: Observable transition labels (`tau` and `print msg`).
- `Papers.arxiv_2505_20848.disposePayload`: Canonical disposal process for a disposable cell
  payload (`discard` for `affine`, `drop` for `state`).
- `Papers.arxiv_2505_20848.PrincipalRedex`: Principal cut synchronization redexes.
- `Papers.arxiv_2505_20848.Step`: Single-step operational semantics of CLASS.
- `Papers.arxiv_2505_20848.classLTS`: `Cslib.LTS Process StepLabel` instance for CLASS.
- `Papers.arxiv_2505_20848.TypedFirstOrderProc`,
  `Papers.arxiv_2505_20848.firstOrderClassLTS`: Restricted `Cslib.LTS` of well-typed
  first-order exponential CLASS processes.

## Main results

- `Papers.arxiv_2505_20848.subject_reduction`: Every step in `classLTS` preserves `Typing Γ`.
- `Papers.arxiv_2505_20848.subject_reduction_trInv`,
  `Papers.arxiv_2505_20848.subject_reduction_mtrInv`: Single-step and multi-step `Cslib.LTS`
  invariants for CLASS typing.
- `Papers.arxiv_2505_20848.step_decreases_measure`: Every step preserves `FirstOrderExp` and
  strictly decreases `termMeasure` in `Prod.Lex (· < ·) (· < ·)`.
- `Papers.arxiv_2505_20848.strong_normalization`: Every well-typed `FirstOrderExp` CLASS
  process is strongly normalizing (`Relation.SN classLTS.UnlabelledTr`).
- `Papers.arxiv_2505_20848.firstOrderClassLTS_terminating`: `Cslib.LTS.Terminating` instance
  for `firstOrderClassLTS Γ`.
-/

public section

namespace Papers.arxiv_2505_20848

open Cslib

/-- Observable labels of the CLASS labelled transition system. -/
inductive StepLabel : Type where
  /-- Silent internal session or shared-cell synchronization step `τ`. -/
  | tau
  /-- Observable `println` output event. -/
  | print (msg : String)
deriving DecidableEq, Repr

/-! ### Principal Cut Redexes and Single-Step Operational Semantics -/

/-- Canonical disposal process for a disposable cell payload type (`affine` or `state`). -/
@[expose] def disposePayload (y : Chan) : SessTy → Process
  | .affine _ => .discard y
  | .state _ => .drop y
  | _ => .zero

/-- `disposePayload` is well-typed at `a.dual` whenever `a.IsDisposable`. -/
theorem disposePayload_typing {y : Chan} {a : SessTy} (h : a.IsDisposable) :
    Typing ((y, a.dual) ::ₘ 0) (disposePayload y a) := by
  cases h with
  | affine _ => exact .discard
  | state hdisp => exact .drop hdisp

/-- Principal synchronization redexes on a cut channel `x : a`. -/
inductive PrincipalRedex (x : Chan) : SessTy → Process → Process → Process → Prop where
  /-- Left forwarder `fwd x y` renames `x ↦ y` in `q`. -/
  | fwdL {y : Chan} {a : SessTy} {q : Process} :
      x ≠ y → y ∉ q.freeChans → PrincipalRedex x a (.fwd x y) q (q.perm (Equiv.swap x y))
  /-- Left forwarder (flipped args) `fwd y x` renames `x ↦ y` in `q`. -/
  | fwdL' {y : Chan} {a : SessTy} {q : Process} :
      x ≠ y → y ∉ q.freeChans → PrincipalRedex x a (.fwd y x) q (q.perm (Equiv.swap x y))
  /-- `close x` meets `wait x; q`. -/
  | closeWait {q : Process} :
      PrincipalRedex x .close (.close x) (.wait x q) q
  /-- Integer value exchange `valInt x e` meets `letInt x v q`. -/
  | valInt {e : IntExpr} {v : VVar} {q : Process} :
      PrincipalRedex x lintTy (.valInt x e) (.letInt x v q) (q.substInt v e.eval)
  /-- String value exchange `valStr x e` meets `letStr x v q`. -/
  | valStr {e : StrExpr} {v : VVar} {q : Process} :
      PrincipalRedex x lstringTy (.valStr x e) (.letStr x v q) (q.substStr v e.eval)
  /-- Session send/recv synchronization (`⊗` / `⅋`). -/
  | sendRecv {y z w : Chan} {a b : SessTy} {p₁ p₂ q : Process} :
      w ≠ x → w ≠ y → w ≠ z → w ∉ p₁.freeChans → w ∉ q.freeChans →
      PrincipalRedex x (.send a b) (.send x y p₁ p₂) (.recv x z q)
        (.cut x b p₂ (.cut w a (p₁.perm (Equiv.swap y w)) (q.perm (Equiv.swap z w))))
  /-- Internal choice meets external offer (`⊕` / `&`). -/
  | selectOffer {lbl : String} {a' : SessTy} {bs : List (String × SessTy)}
      {p q : Process} {ps : List (String × Process)} :
      bs.lookup lbl = some a' → ps.lookup lbl = some q →
      PrincipalRedex x (.choice bs) (.select x lbl p) (.offer x ps) (.cut x a' p q)
  /-- Affine session used linearly (`affine` / `use`). -/
  | affineUse {env : List (Chan × Bool)} {a : SessTy} {p q : Process} :
      PrincipalRedex x (.affine a) (.affine x env p) (.use x q) (.cut x a p q)
  /-- Affine session discarded (`affine` / `discard`) disposes its ambient `env`. -/
  | affineDiscard {env : List (Chan × Bool)} {a : SessTy} {p : Process} :
      PrincipalRedex x (.affine a) (.affine x env p) (.discard x) (disposeEnv env)
  /-- Last reference to cell dropped (`cell` / `drop`) deallocates cell and disposes payload. -/
  | cellDrop {y : Chan} {a : SessTy} {p : Process} :
      a.IsDisposable →
      PrincipalRedex x (.state a) (.cell x y p) (.drop x) (.cut y a p (disposePayload y a))
  /-- Replicated server called (`!` / `call`). -/
  | bangCall {y z w : Chan} {a : SessTy} {p q : Process} :
      w ≠ x → w ≠ y → w ≠ z → w ∉ p.freeChans → w ∉ q.freeChans →
      PrincipalRedex x (.bang a) (.bang x y p) (.call x z q)
        (.cut w a (p.perm (Equiv.swap y w)) (q.perm (Equiv.swap z w)))
  /-- Replicated server weakened (`!` / `weaken`). -/
  | bangWeaken {y : Chan} {a : SessTy} {p q : Process} :
      PrincipalRedex x (.bang a) (.bang x y p) (.weaken x q) q
  /-- Replicated server duplicated (`!` / `shareExp`). -/
  | bangShare {y : Chan} {a : SessTy} {p q₁ q₂ : Process} :
      PrincipalRedex x (.bang a) (.bang x y p) (.shareExp x q₁ q₂)
        (.par (.cut x (.bang a) (.bang x y p) q₁) (.cut x (.bang a) (.bang x y p) q₂))
  /-- Symmetric cut orientation (swaps left and right operands with dual type `a.dual`). -/
  | symm {a : SessTy} {p q r : Process} :
      PrincipalRedex x a.dual q p r → PrincipalRedex x a p q r

/-- Single-step operational semantics of the core CLASS calculus. -/
inductive Step : Process → StepLabel → Process → Prop where
  /-- Observable `println` step emitting `msg.eval`. -/
  | println (msg : StrExpr) (p : Process) : Step (.println msg p) (.print msg.eval) p
  /-- Left inaction cleanup `par { 0 || P } → P`. -/
  | parZeroL (p : Process) : Step (.par .zero p) .tau p
  /-- Right inaction cleanup `par { P || 0 } → P`. -/
  | parZeroR (p : Process) : Step (.par p .zero) .tau p
  /-- Left congruence under `par`. -/
  | parL {p p' q : Process} {μ : StepLabel} : Step p μ p' → Step (.par p q) μ (.par p' q)
  /-- Right congruence under `par`. -/
  | parR {p q q' : Process} {μ : StepLabel} : Step q μ q' → Step (.par p q) μ (.par p q')
  /-- Left congruence under `cut`. -/
  | cutL {x : Chan} {a : SessTy} {p p' q : Process} {μ : StepLabel} :
      Step p μ p' → Step (.cut x a p q) μ (.cut x a p' q)
  /-- Right congruence under `cut`. -/
  | cutR {x : Chan} {a : SessTy} {p q q' : Process} {μ : StepLabel} :
      Step q μ q' → Step (.cut x a p q) μ (.cut x a p q')
  /-- Left congruence under `share`. -/
  | shareL {m : ShareMode} {c : Chan} {p p' q : Process} {μ : StepLabel} :
      Step p μ p' → Step (.share m c p q) μ (.share m c p' q)
  /-- Right congruence under `share`. -/
  | shareR {m : ShareMode} {c : Chan} {p q q' : Process} {μ : StepLabel} :
      Step q μ q' → Step (.share m c p q) μ (.share m c p q')
  /-- Left congruence under `shareExp`. -/
  | shareExpL {c : Chan} {p p' q : Process} {μ : StepLabel} :
      Step p μ p' → Step (.shareExp c p q) μ (.shareExp c p' q)
  /-- Right congruence under `shareExp`. -/
  | shareExpR {c : Chan} {p q q' : Process} {μ : StepLabel} :
      Step q μ q' → Step (.shareExp c p q) μ (.shareExp c p q')
  /-- Local cell reference release on left branch of `share .both` (refcount decrements). -/
  | shareDropL {c : Chan} {p q : Process} {E : LinearCtx} :
      ExtractLinear c p E (.drop c) →
      (∀ y ∈ LinearCtx.spineCuts E, y ∉ q.freeChans) →
      Step (.share .both c p q) .tau (LinearCtx.fill E q)
  /-- Local cell reference release on right branch of `share .both` (refcount decrements). -/
  | shareDropR {c : Chan} {p q : Process} {E : LinearCtx} :
      ExtractLinear c q E (.drop c) →
      (∀ y ∈ LinearCtx.spineCuts E, y ∉ p.freeChans) →
      Step (.share .both c p q) .tau (LinearCtx.fill E p)
  /-- Principal cut synchronization across linear evaluation contexts `E₁, E₂`. -/
  | cutPrincipal {x : Chan} {a : SessTy} {p q act₁ act₂ body : Process} {E₁ E₂ : LinearCtx} :
      ExtractLinear x p E₁ act₁ → ExtractLinear x q E₂ act₂ →
      (∀ y ∈ LinearCtx.spineCuts E₁, y ∉ q.freeChans) →
      (∀ y ∈ LinearCtx.spineCuts E₂, y ∉ act₁.freeChans) →
      PrincipalRedex x a act₁ act₂ body →
      Step (.cut x a p q) .tau (LinearCtx.fill E₁ (LinearCtx.fill E₂ body))
  /-- Shared cell `take` (cell on left): locks `S` into `left`/`right` and moves payload `C`. -/
  | cutCellTakeL {c y z w : Chan} {a : SessTy} {p q C Q : Process}
      {E₁ E₂ : LinearCtx} {S : PureShareCtx} :
      ExtractLinear c p E₁ (.cell c y C) → ExtractShare c false q E₂ S (.take c z Q) →
      (∀ u ∈ LinearCtx.spineCuts E₁, u ∉ q.freeChans) →
      (∀ u ∈ LinearCtx.spineCuts E₂, u ∉ (Process.cell c y C).freeChans) →
      w ≠ c → w ≠ y → w ≠ z → w ∉ C.freeChans → w ∉ Q.freeChans →
      Step (.cut c (.state a) p q) .tau
        (LinearCtx.fill E₁ (LinearCtx.fill E₂
          (.cut c (.stateL a) (.empty c)
            (PureShareCtx.fill c true S
              (.cut w a (C.perm (Equiv.swap y w)) (Q.perm (Equiv.swap z w)))))))
  /-- Shared cell `take` (cell on right). -/
  | cutCellTakeR {c y z w : Chan} {a : SessTy} {p q C Q : Process}
      {E₁ E₂ : LinearCtx} {S : PureShareCtx} :
      ExtractShare c false p E₁ S (.take c z Q) → ExtractLinear c q E₂ (.cell c y C) →
      (∀ u ∈ LinearCtx.spineCuts E₂, u ∉ p.freeChans) →
      (∀ u ∈ LinearCtx.spineCuts E₁, u ∉ (Process.cell c y C).freeChans) →
      w ≠ c → w ≠ y → w ≠ z → w ∉ C.freeChans → w ∉ Q.freeChans →
      Step (.cut c (.usage a.dual) p q) .tau
        (LinearCtx.fill E₂ (LinearCtx.fill E₁
          (.cut c (.stateL a) (.empty c)
            (PureShareCtx.fill c true S
              (.cut w a (C.perm (Equiv.swap y w)) (Q.perm (Equiv.swap z w)))))))
  /-- Shared cell `put` (empty cell on left): unlocks `S` back to `both` and stores payload `C`. -/
  | cutCellPutL {c y : Chan} {a : SessTy} {p q C Q : Process}
      {E₁ E₂ : LinearCtx} {S : PureShareCtx} :
      ExtractLinear c p E₁ (.empty c) → ExtractShare c true q E₂ S (.put c y C Q) →
      (∀ u ∈ LinearCtx.spineCuts E₁, u ∉ q.freeChans) →
      (∀ u ∈ LinearCtx.spineCuts E₂, u ∉ (Process.empty c).freeChans) →
      Step (.cut c (.stateL a) p q) .tau
        (LinearCtx.fill E₁ (LinearCtx.fill E₂
          (.cut c (.state a) (.cell c y C) (PureShareCtx.fill c false S Q))))
  /-- Shared cell `put` (empty cell on right). -/
  | cutCellPutR {c y : Chan} {a : SessTy} {p q C Q : Process}
      {E₁ E₂ : LinearCtx} {S : PureShareCtx} :
      ExtractShare c true p E₁ S (.put c y C Q) → ExtractLinear c q E₂ (.empty c) →
      (∀ u ∈ LinearCtx.spineCuts E₂, u ∉ p.freeChans) →
      (∀ u ∈ LinearCtx.spineCuts E₁, u ∉ (Process.empty c).freeChans) →
      Step (.cut c (.usageL a.dual) p q) .tau
        (LinearCtx.fill E₂ (LinearCtx.fill E₁
          (.cut c (.state a) (.cell c y C) (PureShareCtx.fill c false S Q))))

/-- The `Cslib.LTS` labelled transition system for core CLASS processes. -/
@[expose] def classLTS : LTS Process StepLabel where
  Tr := Step

/-! ### Subject Reduction (Type Preservation) -/

private theorem principalRedex_typing {x : Chan} {a : SessTy} {Γ₁ Γ₂ : LCtx} {p q r : Process}
    (hred : PrincipalRedex x a p q r)
    (hp : Typing ((x, a) ::ₘ Γ₁) p) (hq : Typing ((x, a.dual) ::ₘ Γ₂) q)
    (hx₁ : x ∉ Γ₁.chans) (hx₂ : x ∉ Γ₂.chans) (hdisj : LCtx.Disjoint Γ₁ Γ₂) :
    Typing (Γ₁ + Γ₂) r := by
  induction hred generalizing Γ₁ Γ₂ with
  | @fwdL y' a' q' hne hyq =>
    generalize hΔ : ((x, a') ::ₘ Γ₁ : LCtx) = Δ at hp
    cases hp with
    | @fwd _ _ b hne' =>
      have hmem : (x, a') ∈ ((x, b) ::ₘ (y', b.dual) ::ₘ 0 : LCtx) := by rw [← hΔ]; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩ | ⟨hxy, _⟩
      · have hΓ₁ : Γ₁ = (y', a'.dual) ::ₘ 0 := Multiset.cons_inj_right _ |>.mp hΔ
        subst hΓ₁
        have hy₂ : y' ∉ Γ₂.chans := fun hm ↦ hyq (hq.mem_freeChans y' (by simp [hm]))
        have hq' := hq.perm (Equiv.swap x y')
        rw [LCtx.mapChans_cons, Equiv.swap_apply_left,
            LCtx.mapChans_swap_of_not_mem hx₂ hy₂] at hq'
        simpa using hq'
      · exact absurd hxy hne'
  | @fwdL' y' a' q' hne hyq =>
    generalize hΔ : ((x, a') ::ₘ Γ₁ : LCtx) = Δ at hp
    cases hp with
    | @fwd _ _ b hne' =>
      have hmem : (x, a') ∈ ((y', b) ::ₘ (x, b.dual) ::ₘ 0 : LCtx) := by rw [← hΔ]; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨hxy, _⟩ | ⟨_, rfl⟩
      · exact absurd hxy.symm hne'
      · rw [Multiset.cons_swap] at hΔ
        have hΓ₁ : Γ₁ = (y', b) ::ₘ 0 := Multiset.cons_inj_right _ |>.mp hΔ
        subst hΓ₁
        rw [SessTy.dual_involutive] at hq
        have hy₂ : y' ∉ Γ₂.chans := fun hm ↦ hyq (hq.mem_freeChans y' (by simp [hm]))
        have hq' := hq.perm (Equiv.swap x y')
        rw [LCtx.mapChans_cons, Equiv.swap_apply_left,
            LCtx.mapChans_swap_of_not_mem hx₂ hy₂] at hq'
        simpa using hq'
  | @closeWait q' =>
    generalize hΔ₁ : ((x, SessTy.close) ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | close =>
      have hΓ₁ : Γ₁ = 0 := Multiset.cons_inj_right _ |>.mp hΔ₁
      subst hΓ₁
      change Typing ((x, SessTy.wait) ::ₘ Γ₂) _ at hq
      generalize hΔ₂ : ((x, SessTy.wait) ::ₘ Γ₂ : LCtx) = Δ₂ at hq
      cases hq with
      | @wait Γ₂' _ _ hq' hx₂' =>
        obtain ⟨_, rfl⟩ := lctx_cons_cancel hΔ₂ hx₂'
        simpa using hq'
  | @valInt e v q' =>
    generalize hΔ₁ : ((x, lintTy) ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | valInt =>
      have hΓ₁ : Γ₁ = 0 := Multiset.cons_inj_right _ |>.mp hΔ₁
      subst hΓ₁
      generalize hΔ₂ : ((x, lintTy.dual) ::ₘ Γ₂ : LCtx) = Δ₂ at hq
      cases hq with
      | @letInt Γ₂' _ _ _ hq' hx₂' =>
        obtain ⟨_, rfl⟩ := lctx_cons_cancel hΔ₂ hx₂'
        simpa using hq'.substInt v e.eval
  | @valStr e v q' =>
    generalize hΔ₁ : ((x, lstringTy) ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | valStr =>
      have hΓ₁ : Γ₁ = 0 := Multiset.cons_inj_right _ |>.mp hΔ₁
      subst hΓ₁
      generalize hΔ₂ : ((x, lstringTy.dual) ::ₘ Γ₂ : LCtx) = Δ₂ at hq
      cases hq with
      | @letStr Γ₂' _ _ _ hq' hx₂' =>
        obtain ⟨_, rfl⟩ := lctx_cons_cancel hΔ₂ hx₂'
        simpa using hq'.substStr v e.eval
  | @sendRecv y' z' w' a' b' p₁ p₂ q' hwx hwy hwz hwp₁ hwq =>
    generalize hΔ₁ : ((x, SessTy.send a' b') ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | @send Γ₁a Γ₁b _ _ a₁ b₁ _ _ hp₁ hp₂ hy₁a hx₁a hx₁b hdisj₁ =>
      have hx₁ab : x ∉ (Γ₁a + Γ₁b).chans := by
        rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hx₁a hx₁b
      obtain ⟨hty₁, rfl⟩ := lctx_cons_cancel hΔ₁ hx₁ab
      cases hty₁
      change Typing ((x, SessTy.recv a'.dual b'.dual) ::ₘ Γ₂) _ at hq
      generalize hΔ₂ : ((x, SessTy.recv a'.dual b'.dual) ::ₘ Γ₂ : LCtx) = Δ₂ at hq
      cases hq with
      | @recv Γ₂' _ _ a₂ b₂ _ hq' hxz hz₂ hx₂' =>
        obtain ⟨hty₂, rfl⟩ := lctx_cons_cancel hΔ₂ hx₂'
        cases hty₂
        have hw₁a : w' ∉ Γ₁a.chans := fun hm ↦ hwp₁ (hp₁.mem_freeChans w' (by simp [hm]))
        have hw₂ : w' ∉ LCtx.chans ((x, b'.dual) ::ₘ Γ₂) := by
          rw [LCtx.chans_cons, Multiset.mem_cons]
          exact fun h ↦ h.elim hwx (fun hm ↦ hwq (hq'.mem_freeChans w' (by simp [hm])))
        have hz₂_ext : z' ∉ LCtx.chans ((x, b'.dual) ::ₘ Γ₂) := by
          rw [LCtx.chans_cons, Multiset.mem_cons]
          exact fun h ↦ h.elim hxz.symm hz₂
        have hp₁' := hp₁.perm (Equiv.swap y' w')
        rw [LCtx.mapChans_cons, Equiv.swap_apply_left,
            LCtx.mapChans_swap_of_not_mem hy₁a hw₁a] at hp₁'
        have hq'' := hq'.perm (Equiv.swap z' w')
        rw [LCtx.mapChans_cons, Equiv.swap_apply_left,
            LCtx.mapChans_swap_of_not_mem hz₂_ext hw₂] at hq''
        rw [LCtx.disjoint_add_left] at hdisj
        have hdisj_1a_x2 : LCtx.Disjoint Γ₁a ((x, b'.dual) ::ₘ Γ₂) :=
          LCtx.Disjoint.mk (fun c hc hm ↦ by
            rw [LCtx.chans_cons, Multiset.mem_cons] at hm
            rcases hm with rfl | hm
            · exact hx₁a hc
            · exact hdisj.1.not_mem_right hc hm)
        have hinner : Typing (Γ₁a + ((x, b'.dual) ::ₘ Γ₂))
            (.cut w' a' (p₁.perm (Equiv.swap y' w')) (q'.perm (Equiv.swap z' w'))) :=
          .cut hp₁' hq'' hw₁a hw₂ hdisj_1a_x2
        rw [Multiset.add_cons] at hinner
        have hcomm : Γ₁a + Γ₁b + Γ₂ = Γ₁b + (Γ₁a + Γ₂) := by ac_rfl
        rw [hcomm]
        refine .cut hp₂ hinner hx₁b ?_ (LCtx.disjoint_add_right.mpr ⟨hdisj₁.symm, hdisj.2⟩)
        rw [LCtx.chans_add, Multiset.mem_add]
        exact fun h ↦ h.elim hx₁a hx₂'
  | @selectOffer lbl a' bs p' q' ps hlook hqlook =>
    generalize hΔ₁ : ((x, SessTy.choice bs) ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | @select Γ₁' _ _ a₁ bs₁ _ hlook₁ hp' hx₁' =>
      obtain ⟨hty₁, rfl⟩ := lctx_cons_cancel hΔ₁ hx₁'
      cases hty₁
      rw [hlook] at hlook₁
      cases hlook₁
      generalize hΔ₂ : ((x, (SessTy.choice bs).dual) ::ₘ Γ₂ : LCtx) = Δ₂ at hq
      cases hq with
      | @offer Γ₂' _ bs₂ _ _ _ _ hbr hx₂' =>
        obtain ⟨hty₂, rfl⟩ := lctx_cons_cancel hΔ₂ hx₂'
        cases hty₂
        have hlook_dual : (SessTy.dual.dualBranches bs).lookup lbl = some a'.dual := by
          rw [SessTy.dualBranches_eq_map, lookup_map_snd, hlook]
          rfl
        have hq' := hbr lbl a'.dual q' hlook_dual hqlook
        exact .cut hp' hq' hx₁' hx₂' hdisj
  | @affineUse env a' p' q' =>
    generalize hΔ₁ : ((x, SessTy.affine a') ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | @affine Γ₁' _ _ _ _ _ hp' hx₁' =>
      obtain ⟨hty₁, rfl⟩ := lctx_cons_cancel hΔ₁ hx₁'
      cases hty₁
      change Typing ((x, SessTy.coaffine a'.dual) ::ₘ Γ₂) _ at hq
      generalize hΔ₂ : ((x, SessTy.coaffine a'.dual) ::ₘ Γ₂ : LCtx) = Δ₂ at hq
      cases hq with
      | @use Γ₂' _ _ _ hq' hx₂' =>
        obtain ⟨hty₂, rfl⟩ := lctx_cons_cancel hΔ₂ hx₂'
        cases hty₂
        exact .cut hp' hq' hx₁' hx₂' hdisj
  | @affineDiscard env a' p' =>
    generalize hΔ₁ : ((x, SessTy.affine a') ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | @affine Γ₁' _ _ _ _ henv _ hx₁' =>
      obtain ⟨hty₁, rfl⟩ := lctx_cons_cancel hΔ₁ hx₁'
      cases hty₁
      change Typing ((x, SessTy.coaffine a'.dual) ::ₘ Γ₂) _ at hq
      generalize hΔ₂ : ((x, SessTy.coaffine a'.dual) ::ₘ Γ₂ : LCtx) = Δ₂ at hq
      cases hq with
      | discard =>
        obtain ⟨_, rfl⟩ := lctx_cons_cancel hΔ₂ (by simp)
        simpa using disposeEnv_typing henv
  | @cellDrop y' a' p' hdisp =>
    generalize hΔ₁ : ((x, SessTy.state a') ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | @cell Γ₁' _ _ a₁ _ _ hp' hy₁' hx₁' =>
      obtain ⟨hty₁, rfl⟩ := lctx_cons_cancel hΔ₁ hx₁'
      cases hty₁
      change Typing ((x, SessTy.usage a'.dual) ::ₘ Γ₂) _ at hq
      generalize hΔ₂ : ((x, SessTy.usage a'.dual) ::ₘ Γ₂ : LCtx) = Δ₂ at hq
      cases hq with
      | drop =>
        obtain ⟨_, rfl⟩ := lctx_cons_cancel hΔ₂ (by simp)
        exact .cut hp' (disposePayload_typing hdisp) hy₁' (by simp) (LCtx.disjoint_zero_right _)
  | @bangCall y' z' w' a' p' q' hwx hwy hwz hwp' hwq' =>
    generalize hΔ₁ : ((x, SessTy.bang a') ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | @bang _ _ a₁ _ hp' =>
      obtain ⟨hty₁, rfl⟩ := lctx_cons_cancel hΔ₁ (by simp)
      cases hty₁
      change Typing ((x, SessTy.quest a'.dual) ::ₘ Γ₂) _ at hq
      generalize hΔ₂ : ((x, SessTy.quest a'.dual) ::ₘ Γ₂ : LCtx) = Δ₂ at hq
      cases hq with
      | @call Γ₂' _ _ a₂ _ hq' hz₂ hx₂' =>
        obtain ⟨hty₂, rfl⟩ := lctx_cons_cancel hΔ₂ hx₂'
        cases hty₂
        have hw₂ : w' ∉ Γ₂.chans := fun hm ↦ hwq' (hq'.mem_freeChans w' (by simp [hm]))
        have hp'' := hp'.perm (Equiv.swap y' w')
        rw [LCtx.mapChans_cons, LCtx.mapChans_zero, Equiv.swap_apply_left] at hp''
        have hq'' := hq'.perm (Equiv.swap z' w')
        rw [LCtx.mapChans_cons, Equiv.swap_apply_left,
            LCtx.mapChans_swap_of_not_mem hz₂ hw₂] at hq''
        exact .cut hp'' hq'' (by simp) hw₂ (LCtx.disjoint_zero_left _)
  | @bangWeaken y' a' p' q' =>
    generalize hΔ₁ : ((x, SessTy.bang a') ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | bang _ =>
      obtain ⟨hty₁, rfl⟩ := lctx_cons_cancel hΔ₁ (by simp)
      cases hty₁
      change Typing ((x, SessTy.quest a'.dual) ::ₘ Γ₂) _ at hq
      generalize hΔ₂ : ((x, SessTy.quest a'.dual) ::ₘ Γ₂ : LCtx) = Δ₂ at hq
      cases hq with
      | @weaken Γ₂' _ _ _ hq' hx₂' =>
        obtain ⟨_, rfl⟩ := lctx_cons_cancel hΔ₂ hx₂'
        simpa using hq'
  | @bangShare y' a' p' q₁ q₂ =>
    generalize hΔ₁ : ((x, SessTy.bang a') ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | @bang _ _ a₁ _ hp' =>
      obtain ⟨hty₁, rfl⟩ := lctx_cons_cancel hΔ₁ (by simp)
      cases hty₁
      change Typing ((x, SessTy.quest a'.dual) ::ₘ Γ₂) _ at hq
      generalize hΔ₂ : ((x, SessTy.quest a'.dual) ::ₘ Γ₂ : LCtx) = Δ₂ at hq
      cases hq with
      | @shareExp Γ₂a Γ₂b _ a₂ _ _ hq₁ hq₂ hx₂a hx₂b hdisj₂ =>
        have hx₂ab : x ∉ (Γ₂a + Γ₂b).chans := by
          rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hx₂a hx₂b
        obtain ⟨hty₂, rfl⟩ := lctx_cons_cancel hΔ₂ hx₂ab
        cases hty₂
        have hc₁ : Typing (0 + Γ₂a) (.cut x (.bang a') (.bang x y' p') q₁) :=
          .cut (.bang hp') hq₁ (by simp) hx₂a (LCtx.disjoint_zero_left _)
        have hc₂ : Typing (0 + Γ₂b) (.cut x (.bang a') (.bang x y' p') q₂) :=
          .cut (.bang hp') hq₂ (by simp) hx₂b (LCtx.disjoint_zero_left _)
        simp only [zero_add] at hc₁ hc₂ ⊢
        exact .par hc₁ hc₂ hdisj₂
  | @symm a' p' q' r' _ ih =>
    rw [add_comm]
    have hp' : Typing ((x, a'.dual.dual) ::ₘ Γ₁) p' := by rwa [SessTy.dual_involutive]
    exact ih hq hp' hx₂ hx₁ hdisj.symm

/-- **Subject Reduction (`arXiv:2505.20848`, Abstract & §1)**:
Every operational transition in `classLTS` preserves the CLASS typing context `Γ`. -/
theorem subject_reduction {Γ : LCtx} {p q : Process} {μ : StepLabel}
    (htyp : Typing Γ p) (hstep : Step p μ q) :
    Typing Γ q := by
  induction hstep generalizing Γ with
  | println _ _ =>
    cases htyp with
    | println hp => exact hp
  | parZeroL _ =>
    cases htyp with
    | par h0 hq _ =>
      cases h0
      simpa using hq
  | parZeroR _ =>
    cases htyp with
    | par hp h0 _ =>
      cases h0
      simpa using hp
  | parL _ ih =>
    cases htyp with
    | par hp hq hdisj => exact .par (ih hp) hq hdisj
  | parR _ ih =>
    cases htyp with
    | par hp hq hdisj => exact .par hp (ih hq) hdisj
  | cutL _ ih =>
    cases htyp with
    | cut hp hq hx₁ hx₂ hdisj => exact .cut (ih hp) hq hx₁ hx₂ hdisj
  | cutR _ ih =>
    cases htyp with
    | cut hp hq hx₁ hx₂ hdisj => exact .cut hp (ih hq) hx₁ hx₂ hdisj
  | shareL _ ih =>
    cases htyp with
    | shareBoth hdisp hp hq hc₁ hc₂ hdisj => exact .shareBoth hdisp (ih hp) hq hc₁ hc₂ hdisj
    | shareLeft hdisp hp hq hc₁ hc₂ hdisj => exact .shareLeft hdisp (ih hp) hq hc₁ hc₂ hdisj
    | shareRight hdisp hp hq hc₁ hc₂ hdisj => exact .shareRight hdisp (ih hp) hq hc₁ hc₂ hdisj
  | shareR _ ih =>
    cases htyp with
    | shareBoth hdisp hp hq hc₁ hc₂ hdisj => exact .shareBoth hdisp hp (ih hq) hc₁ hc₂ hdisj
    | shareLeft hdisp hp hq hc₁ hc₂ hdisj => exact .shareLeft hdisp hp (ih hq) hc₁ hc₂ hdisj
    | shareRight hdisp hp hq hc₁ hc₂ hdisj => exact .shareRight hdisp hp (ih hq) hc₁ hc₂ hdisj
  | shareExpL _ ih =>
    cases htyp with
    | shareExp hp hq hc₁ hc₂ hdisj => exact .shareExp (ih hp) hq hc₁ hc₂ hdisj
  | shareExpR _ ih =>
    cases htyp with
    | shareExp hp hq hc₁ hc₂ hdisj => exact .shareExp hp (ih hq) hc₁ hc₂ hdisj
  | @shareDropL c p₀ q₀ E hex hsp =>
    cases htyp with
    | @shareBoth Γ₁ Γ₂ _ a _ _ _ hp hq hc₁ hc₂ hdisj =>
      obtain ⟨Γ_h, hE, hact, _⟩ := hex.typing_split hp hc₁
      generalize hΔ : ((c, SessTy.usage a.dual) ::ₘ Γ_h : LCtx) = Δ at hact
      cases hact with
      | drop =>
        obtain ⟨_, rfl⟩ := lctx_cons_cancel hΔ (by simp)
        have hdisj' : LCtx.Disjoint ((c, .usage a.dual) ::ₘ Γ₂) Γ₁ :=
          LCtx.Disjoint.mk (fun z hz h1 ↦ by
            rw [LCtx.chans_cons, Multiset.mem_cons] at hz
            rcases hz with rfl | hz
            · exact hc₁ h1
            · exact hdisj.not_mem_right h1 hz)
        have hsp' : ∀ y ∈ LinearCtx.spineCuts E,
            y ∉ LCtx.chans ((c, SessTy.usage a.dual) ::ₘ Γ₂) :=
          fun y hy hm ↦ hsp y hy (hq.mem_freeChans y hm)
        have hres := hE.plug (Θ := (c, .usage a.dual) ::ₘ Γ₂) (by simpa using hq) hdisj' hsp'
        rw [Multiset.cons_add, add_comm Γ₂ Γ₁] at hres
        exact hres
  | @shareDropR c p₀ q₀ E hex hsp =>
    cases htyp with
    | @shareBoth Γ₁ Γ₂ _ a _ _ _ hp hq hc₁ hc₂ hdisj =>
      obtain ⟨Γ_h, hE, hact, _⟩ := hex.typing_split hq hc₂
      generalize hΔ : ((c, SessTy.usage a.dual) ::ₘ Γ_h : LCtx) = Δ at hact
      cases hact with
      | drop =>
        obtain ⟨_, rfl⟩ := lctx_cons_cancel hΔ (by simp)
        have hdisj' : LCtx.Disjoint ((c, .usage a.dual) ::ₘ Γ₁) Γ₂ :=
          LCtx.Disjoint.mk (fun z hz h2 ↦ by
            rw [LCtx.chans_cons, Multiset.mem_cons] at hz
            rcases hz with rfl | hz
            · exact hc₂ h2
            · exact hdisj.not_mem_right hz h2)
        have hsp' : ∀ y ∈ LinearCtx.spineCuts E,
            y ∉ LCtx.chans ((c, SessTy.usage a.dual) ::ₘ Γ₁) :=
          fun y hy hm ↦ hsp y hy (hp.mem_freeChans y hm)
        have hres := hE.plug (Θ := (c, .usage a.dual) ::ₘ Γ₁) (by simpa using hp) hdisj' hsp'
        rwa [Multiset.cons_add] at hres
  | @cutPrincipal x a p₀ q₀ act₁ act₂ body E₁ E₂ hex₁ hex₂ hsp₁ hsp₂ hred =>
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hx₁ hx₂ hdisj =>
      obtain ⟨Γ₁h, hE₁, hact₁, hx₁h⟩ := hex₁.typing_split hp hx₁
      obtain ⟨Γ₂h, hE₂, hact₂, hx₂h⟩ := hex₂.typing_split hq hx₂
      have hdisj_1h_2 : LCtx.Disjoint Γ₁h Γ₂ := LCtx.Disjoint.mk (fun z hz h2 ↦ by
        rcases hE₁.mem_hole_chans z hz with h1 | hysp
        · exact hdisj.not_mem_right h1 h2
        · exact hsp₁ z hysp (hq.mem_freeChans z (by simp [h2])))
      have hdisj_h : LCtx.Disjoint Γ₁h Γ₂h := LCtx.Disjoint.mk (fun z h1 h2 ↦ by
        rcases hE₂.mem_hole_chans z h2 with hm₂ | hysp
        · exact hdisj_1h_2.not_mem_right h1 hm₂
        · exact hsp₂ z hysp (hact₁.mem_freeChans z (by simp [h1])))
      have hbody : Typing (Γ₁h + Γ₂h) body :=
        principalRedex_typing hred hact₁ hact₂ hx₁h hx₂h hdisj_h
      have hplug₂ : Typing (Γ₁h + Γ₂) (LinearCtx.fill E₂ body) :=
        hE₂.plug hbody hdisj_1h_2 (fun y hy hm ↦ hsp₂ y hy (hact₁.mem_freeChans y (by simp [hm])))
      rw [add_comm Γ₁h Γ₂] at hplug₂
      have hplug₁ : Typing (Γ₂ + Γ₁) (LinearCtx.fill E₁ (LinearCtx.fill E₂ body)) :=
        hE₁.plug hplug₂ hdisj.symm (fun y hy hm ↦ hsp₁ y hy (hq.mem_freeChans y (by simp [hm])))
      rwa [add_comm] at hplug₁
  | @cutCellTakeL c y z w a p₀ q₀ C Q E₁ E₂ S hex₁ hex₂ hsp₁ hsp₂ hwc hwy hwz hwC hwQ =>
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hc₁ hc₂ hdisj =>
      obtain ⟨Γ₁h, hE₁, hcell, hc₁h⟩ := hex₁.typing_split hp hc₁
      obtain ⟨Γ₂h, Δ_s, hE₂, hS, htake, hc₂h, hdisj_2hs⟩ := hex₂.typing_split hq hc₂
      simp only [Bool.false_eq_true, ↓reduceIte] at htake
      generalize hΔc : ((c, SessTy.state a) ::ₘ Γ₁h : LCtx) = Δc at hcell
      cases hcell with
      | @cell Γ_C _ _ a₁ _ hdisp hC hyC hcC =>
        obtain ⟨htyC, rfl⟩ := lctx_cons_cancel hΔc hcC
        cases htyC
        have hcell_orig : Typing ((c, SessTy.state a) ::ₘ Γ₁h) (.cell c y C) :=
          .cell hdisp hC hyC hcC
        generalize hΔt : ((c, SessTy.usage a.dual) ::ₘ Γ₂h : LCtx) = Δt at htake
        cases htake with
        | @take Γ_Q _ _ a₂ _ _ hQ hcz hzQ hcQ =>
          obtain ⟨htyQ, rfl⟩ := lctx_cons_cancel hΔt hcQ
          injection htyQ with hdual
          have haeq : a₂ = a := SessTy.dual_injective hdual.symm
          subst a₂
          have hdisj_C_2 : LCtx.Disjoint Γ₁h Γ₂ := LCtx.Disjoint.mk (fun u hu h2 ↦ by
            rcases hE₁.mem_hole_chans u hu with h1 | hysp
            · exact hdisj.not_mem_right h1 h2
            · exact hsp₁ u hysp (hq.mem_freeChans u (by simp [h2])))
          have hdisj_C_Qs : LCtx.Disjoint Γ₁h (Γ₂h + Δ_s) := LCtx.Disjoint.mk (fun u hu h2 ↦ by
            rcases hE₂.mem_hole_chans u h2 with hm₂ | hysp
            · exact hdisj_C_2.not_mem_right hu hm₂
            · exact hsp₂ u hysp (hcell_orig.mem_freeChans u (by simp [hu])))
          rw [LCtx.disjoint_add_right] at hdisj_C_Qs
          have hwC' : w ∉ Γ₁h.chans := fun hm ↦ hwC (hC.mem_freeChans w (by simp [hm]))
          have hwQ' : w ∉ LCtx.chans ((c, SessTy.usageL a.dual) ::ₘ Γ₂h) := by
            rw [LCtx.chans_cons, Multiset.mem_cons]
            exact fun h ↦ h.elim hwc (fun hm ↦ hwQ (hQ.mem_freeChans w (by simp [hm])))
          have hzQ' : z ∉ LCtx.chans ((c, SessTy.usageL a.dual) ::ₘ Γ₂h) := by
            rw [LCtx.chans_cons, Multiset.mem_cons]
            exact fun h ↦ h.elim hcz.symm hzQ
          have hC' := hC.perm (Equiv.swap y w)
          rw [LCtx.mapChans_cons, Equiv.swap_apply_left,
              LCtx.mapChans_swap_of_not_mem hyC hwC'] at hC'
          have hQ' := hQ.perm (Equiv.swap z w)
          rw [LCtx.mapChans_cons, Equiv.swap_apply_left,
              LCtx.mapChans_swap_of_not_mem hzQ' hwQ'] at hQ'
          have hdisj_C_cQ : LCtx.Disjoint Γ₁h ((c, SessTy.usageL a.dual) ::ₘ Γ₂h) :=
            LCtx.Disjoint.mk (fun u hu hm ↦ by
              rw [LCtx.chans_cons, Multiset.mem_cons] at hm
              rcases hm with rfl | hm
              · exact hcC hu
              · exact hdisj_C_Qs.1.not_mem_right hu hm)
          have hcutw : Typing ((c, SessTy.usageL a.dual) ::ₘ (Γ₁h + Γ₂h))
              (.cut w a (C.perm (Equiv.swap y w)) (Q.perm (Equiv.swap z w))) := by
            rw [← Multiset.add_cons]
            exact .cut hC' hQ' hwC' hwQ' hdisj_C_cQ
          have hc_CQ : c ∉ (Γ₁h + Γ₂h).chans := by
            rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcC hcQ
          have hfillS := hS.plug (locked := true) hdisp hcutw hc_CQ
            (LCtx.disjoint_add_left.mpr ⟨hdisj_C_Qs.2, hdisj_2hs⟩)
          have hc_CQs : c ∉ (Γ₁h + Γ₂h + Δ_s).chans := by
            rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hc_CQ hS.not_mem_chans
          have hcutc : Typing (Γ₁h + (Γ₂h + Δ_s))
              (.cut c (.stateL a) (.empty c)
                (PureShareCtx.fill c true S
                  (.cut w a (C.perm (Equiv.swap y w)) (Q.perm (Equiv.swap z w))))) := by
            have h0 := Typing.cut (.empty hdisp) hfillS (by simp) hc_CQs
              (LCtx.disjoint_zero_left _)
            simpa [add_assoc] using h0
          have hplug₂ : Typing (Γ₁h + Γ₂) _ :=
            hE₂.plug hcutc hdisj_C_2
              (fun u hu hm ↦ hsp₂ u hu (hcell_orig.mem_freeChans u (by simp [hm])))
          rw [add_comm Γ₁h Γ₂] at hplug₂
          have hplug₁ : Typing (Γ₂ + Γ₁) _ :=
            hE₁.plug hplug₂ hdisj.symm
              (fun u hu hm ↦ hsp₁ u hu (hq.mem_freeChans u (by simp [hm])))
          rwa [add_comm] at hplug₁
  | @cutCellTakeR c y z w a p₀ q₀ C Q E₁ E₂ S hex₁ hex₂ hsp₂ hsp₁ hwc hwy hwz hwC hwQ =>
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hc₁ hc₂ hdisj =>
      have hq : Typing ((c, .state a) ::ₘ Γ₂) q₀ := by simpa using hq
      obtain ⟨Γ₂h, hE₂, hcell, hc₂h⟩ := hex₂.typing_split hq hc₂
      obtain ⟨Γ₁h, Δ_s, hE₁, hS, htake, hc₁h, hdisj_1hs⟩ := hex₁.typing_split hp hc₁
      simp only [Bool.false_eq_true, ↓reduceIte] at htake
      generalize hΔc : ((c, SessTy.state a) ::ₘ Γ₂h : LCtx) = Δc at hcell
      cases hcell with
      | @cell Γ_C _ _ a₁ _ hdisp hC hyC hcC =>
        obtain ⟨htyC, rfl⟩ := lctx_cons_cancel hΔc hcC
        cases htyC
        have hcell_orig : Typing ((c, SessTy.state a) ::ₘ Γ₂h) (.cell c y C) :=
          .cell hdisp hC hyC hcC
        generalize hΔt : ((c, SessTy.usage a.dual) ::ₘ Γ₁h : LCtx) = Δt at htake
        cases htake with
        | @take Γ_Q _ _ a₂ _ _ hQ hcz hzQ hcQ =>
          obtain ⟨htyQ, rfl⟩ := lctx_cons_cancel hΔt hcQ
          injection htyQ with hdual
          have haeq : a₂ = a := SessTy.dual_injective hdual.symm
          subst a₂
          have hdisj_C_1 : LCtx.Disjoint Γ₂h Γ₁ := LCtx.Disjoint.mk (fun u hu h1 ↦ by
            rcases hE₂.mem_hole_chans u hu with h2 | hysp
            · exact hdisj.not_mem_right h1 h2
            · exact hsp₂ u hysp (hp.mem_freeChans u (by simp [h1])))
          have hdisj_C_Qs : LCtx.Disjoint Γ₂h (Γ₁h + Δ_s) := LCtx.Disjoint.mk (fun u hu h1 ↦ by
            rcases hE₁.mem_hole_chans u h1 with hm₁ | hysp
            · exact hdisj_C_1.not_mem_right hu hm₁
            · exact hsp₁ u hysp (hcell_orig.mem_freeChans u (by simp [hu])))
          rw [LCtx.disjoint_add_right] at hdisj_C_Qs
          have hwC' : w ∉ Γ₂h.chans := fun hm ↦ hwC (hC.mem_freeChans w (by simp [hm]))
          have hwQ' : w ∉ LCtx.chans ((c, SessTy.usageL a.dual) ::ₘ Γ₁h) := by
            rw [LCtx.chans_cons, Multiset.mem_cons]
            exact fun h ↦ h.elim hwc (fun hm ↦ hwQ (hQ.mem_freeChans w (by simp [hm])))
          have hzQ' : z ∉ LCtx.chans ((c, SessTy.usageL a.dual) ::ₘ Γ₁h) := by
            rw [LCtx.chans_cons, Multiset.mem_cons]
            exact fun h ↦ h.elim hcz.symm hzQ
          have hC' := hC.perm (Equiv.swap y w)
          rw [LCtx.mapChans_cons, Equiv.swap_apply_left,
              LCtx.mapChans_swap_of_not_mem hyC hwC'] at hC'
          have hQ' := hQ.perm (Equiv.swap z w)
          rw [LCtx.mapChans_cons, Equiv.swap_apply_left,
              LCtx.mapChans_swap_of_not_mem hzQ' hwQ'] at hQ'
          have hdisj_C_cQ : LCtx.Disjoint Γ₂h ((c, SessTy.usageL a.dual) ::ₘ Γ₁h) :=
            LCtx.Disjoint.mk (fun u hu hm ↦ by
              rw [LCtx.chans_cons, Multiset.mem_cons] at hm
              rcases hm with rfl | hm
              · exact hcC hu
              · exact hdisj_C_Qs.1.not_mem_right hu hm)
          have hcutw : Typing ((c, SessTy.usageL a.dual) ::ₘ (Γ₂h + Γ₁h))
              (.cut w a (C.perm (Equiv.swap y w)) (Q.perm (Equiv.swap z w))) := by
            rw [← Multiset.add_cons]
            exact .cut hC' hQ' hwC' hwQ' hdisj_C_cQ
          have hc_CQ : c ∉ (Γ₂h + Γ₁h).chans := by
            rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcC hcQ
          have hfillS := hS.plug (locked := true) hdisp hcutw hc_CQ
            (LCtx.disjoint_add_left.mpr ⟨hdisj_C_Qs.2, hdisj_1hs⟩)
          have hc_CQs : c ∉ (Γ₂h + Γ₁h + Δ_s).chans := by
            rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hc_CQ hS.not_mem_chans
          have hcutc : Typing (Γ₂h + (Γ₁h + Δ_s))
              (.cut c (.stateL a) (.empty c)
                (PureShareCtx.fill c true S
                  (.cut w a (C.perm (Equiv.swap y w)) (Q.perm (Equiv.swap z w))))) := by
            have h0 := Typing.cut (.empty hdisp) hfillS (by simp) hc_CQs
              (LCtx.disjoint_zero_left _)
            simpa [add_assoc] using h0
          have hplug₁ : Typing (Γ₂h + Γ₁) _ :=
            hE₁.plug hcutc hdisj_C_1
              (fun u hu hm ↦ hsp₁ u hu (hcell_orig.mem_freeChans u (by simp [hm])))
          rw [add_comm Γ₂h Γ₁] at hplug₁
          exact hE₂.plug hplug₁ hdisj
            (fun u hu hm ↦ hsp₂ u hu (hp.mem_freeChans u (by simp [hm])))
  | @cutCellPutL c y a p₀ q₀ C Q E₁ E₂ S hex₁ hex₂ hsp₁ hsp₂ =>
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hc₁ hc₂ hdisj =>
      obtain ⟨Γ₁h, hE₁, hemp, hc₁h⟩ := hex₁.typing_split hp hc₁
      obtain ⟨Γ₂h, Δ_s, hE₂, hS, hput, hc₂h, hdisj_2hs⟩ := hex₂.typing_split hq hc₂
      simp only [↓reduceIte] at hput
      generalize hΔe : ((c, SessTy.stateL a) ::ₘ Γ₁h : LCtx) = Δe at hemp
      cases hemp with
      | @empty _ a₁ hdisp =>
        obtain ⟨htyE, rfl⟩ := lctx_cons_cancel hΔe (by simp)
        cases htyE
        generalize hΔp : ((c, SessTy.usageL a.dual) ::ₘ Γ₂h : LCtx) = Δp at hput
        cases hput with
        | @put Γ_C Γ_Q _ _ a₂ _ _ _ hC hQ hyC hcC hcQ hdisj_CQ =>
          have hc_CQ : c ∉ (Γ_C + Γ_Q).chans := by
            rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcC hcQ
          obtain ⟨htyP, rfl⟩ := lctx_cons_cancel hΔp hc_CQ
          injection htyP with hdual
          have haeq : a₂ = a := SessTy.dual_injective hdual.symm
          subst a₂
          rw [LCtx.disjoint_add_left] at hdisj_2hs
          have hfillS := hS.plug (locked := false) hdisp hQ hcQ hdisj_2hs.2
          have hc_Qs : c ∉ (Γ_Q + Δ_s).chans := by
            rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcQ hS.not_mem_chans
          have hcutc : Typing (0 + (Γ_C + Γ_Q + Δ_s))
              (.cut c (.state a) (.cell c y C) (PureShareCtx.fill c false S Q)) := by
            have h0 := Typing.cut (.cell hdisp hC hyC hcC) hfillS hcC hc_Qs
              (LCtx.disjoint_add_right.mpr ⟨hdisj_CQ, hdisj_2hs.1⟩)
            simpa [add_assoc] using h0
          have hplug₂ : Typing (0 + Γ₂) _ :=
            hE₂.plug hcutc (LCtx.disjoint_zero_left _) (by simp)
          simp only [zero_add] at hplug₂
          have hplug₁ : Typing (Γ₂ + Γ₁) _ :=
            hE₁.plug (by simpa using hplug₂) hdisj.symm
              (fun u hu hm ↦ hsp₁ u hu (hq.mem_freeChans u (by simp [hm])))
          rwa [add_comm] at hplug₁
  | @cutCellPutR c y a p₀ q₀ C Q E₁ E₂ S hex₁ hex₂ hsp₂ hsp₁ =>
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hc₁ hc₂ hdisj =>
      have hq : Typing ((c, .stateL a) ::ₘ Γ₂) q₀ := by simpa using hq
      obtain ⟨Γ₂h, hE₂, hemp, hc₂h⟩ := hex₂.typing_split hq hc₂
      obtain ⟨Γ₁h, Δ_s, hE₁, hS, hput, hc₁h, hdisj_1hs⟩ := hex₁.typing_split hp hc₁
      simp only [↓reduceIte] at hput
      generalize hΔe : ((c, SessTy.stateL a) ::ₘ Γ₂h : LCtx) = Δe at hemp
      cases hemp with
      | @empty _ a₁ hdisp =>
        obtain ⟨htyE, rfl⟩ := lctx_cons_cancel hΔe (by simp)
        cases htyE
        generalize hΔp : ((c, SessTy.usageL a.dual) ::ₘ Γ₁h : LCtx) = Δp at hput
        cases hput with
        | @put Γ_C Γ_Q _ _ a₂ _ _ _ hC hQ hyC hcC hcQ hdisj_CQ =>
          have hc_CQ : c ∉ (Γ_C + Γ_Q).chans := by
            rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcC hcQ
          obtain ⟨htyP, rfl⟩ := lctx_cons_cancel hΔp hc_CQ
          injection htyP with hdual
          have haeq : a₂ = a := SessTy.dual_injective hdual.symm
          subst a₂
          rw [LCtx.disjoint_add_left] at hdisj_1hs
          have hfillS := hS.plug (locked := false) hdisp hQ hcQ hdisj_1hs.2
          have hc_Qs : c ∉ (Γ_Q + Δ_s).chans := by
            rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcQ hS.not_mem_chans
          have hcutc : Typing (0 + (Γ_C + Γ_Q + Δ_s))
              (.cut c (.state a) (.cell c y C) (PureShareCtx.fill c false S Q)) := by
            have h0 := Typing.cut (.cell hdisp hC hyC hcC) hfillS hcC hc_Qs
              (LCtx.disjoint_add_right.mpr ⟨hdisj_CQ, hdisj_1hs.1⟩)
            simpa [add_assoc] using h0
          have hplug₁ : Typing (0 + Γ₁) _ :=
            hE₁.plug hcutc (LCtx.disjoint_zero_left _) (by simp)
          simp only [zero_add] at hplug₁
          exact hE₂.plug (by simpa using hplug₁) hdisj
            (fun u hu hm ↦ hsp₂ u hu (hp.mem_freeChans u (by simp [hm])))

/-- Single-step `Cslib.LTS.TrInv` form of Subject Reduction. -/
theorem subject_reduction_trInv (Γ : LCtx) :
    classLTS.TrInv (fun p ↦ Typing Γ p) :=
  fun _ _ _ hstep htyp ↦ subject_reduction htyp hstep

/-- Multi-step `Cslib.LTS.MTrInv` form of Subject Reduction. -/
theorem subject_reduction_mtrInv (Γ : LCtx) :
    classLTS.MTrInv (fun p ↦ Typing Γ p) :=
  LTS.mtrInv_of_trInv (subject_reduction_trInv Γ)

/-! ### Strong Normalization / Termination (`Relation.SN`, `Cslib.LTS.Terminating`) -/

/-- Lexicographic termination measure `(expUses, weight)` for `FirstOrderExp` CLASS processes. -/
def termMeasure (p : Process) : ℕ × ℕ :=
  (p.expUses, p.weight)

private theorem weight_le_weightBranches {lbl : String} {q : Process}
    {ps : List (String × Process)} (h : ps.lookup lbl = some q) :
    q.weight ≤ Process.weight.weightBranches ps :=
  Process.weight_le_weightBranches_of_mem (mem_of_lookup_eq_some h)

private theorem expUses_le_expUsesBranches {lbl : String} {q : Process}
    {ps : List (String × Process)} (h : ps.lookup lbl = some q) :
    q.expUses ≤ Process.expUses.expUsesBranches ps :=
  Process.expUses_le_expUsesBranches_of_mem (mem_of_lookup_eq_some h)

private theorem firstOrderExp_of_lookup {lbl : String} {q : Process}
    {ps : List (String × Process)} (h : ps.lookup lbl = some q)
    (hfo : Process.FirstOrderExp.firstOrderExpBranches ps) :
    q.FirstOrderExp :=
  Process.firstOrderExp_of_mem_branches (mem_of_lookup_eq_some h) hfo

private theorem principalRedex_measure_and_fo {x : Chan} {a : SessTy} {Γ₁ Γ₂ : LCtx}
    {p q r : Process}
    (hred : PrincipalRedex x a p q r)
    (hp : Typing ((x, a) ::ₘ Γ₁) p) (hq : Typing ((x, a.dual) ::ₘ Γ₂) q)
    (hx₁ : x ∉ Γ₁.chans) (hx₂ : x ∉ Γ₂.chans)
    (hfop : p.FirstOrderExp) (hfoq : q.FirstOrderExp) :
    r.FirstOrderExp ∧
      (r.expUses < p.expUses + q.expUses ∨
        (r.expUses = p.expUses + q.expUses ∧ r.weight < 1 + p.weight + q.weight)) := by
  induction hred generalizing Γ₁ Γ₂ with
  | fwdL _ _ | fwdL' _ _ =>
    refine ⟨hfoq.perm _, Or.inr ⟨?_, ?_⟩⟩
    · simp
    · simp
  | closeWait =>
    refine ⟨hfoq, Or.inr ⟨?_, ?_⟩⟩
    · simp
    · simp; omega
  | @valInt e v q' =>
    have hfoq' : q'.FirstOrderExp := hfoq
    refine ⟨hfoq'.substInt v e.eval, Or.inr ⟨?_, ?_⟩⟩
    · simp
    · simp; omega
  | @valStr e v q' =>
    have hfoq' : q'.FirstOrderExp := hfoq
    refine ⟨hfoq'.substStr v e.eval, Or.inr ⟨?_, ?_⟩⟩
    · simp
    · simp; omega
  | sendRecv _ _ _ _ _ =>
    refine ⟨⟨hfop.2, ⟨hfop.1.perm _, hfoq.perm _⟩⟩, Or.inr ⟨?_, ?_⟩⟩
    · simp; omega
    · simp; omega
  | @selectOffer _ _ _ _ q' ps _ hqlook =>
    have hfo_q := firstOrderExp_of_lookup hqlook hfoq
    have hex_le := expUses_le_expUsesBranches hqlook
    have hw_le := weight_le_weightBranches hqlook
    refine ⟨⟨hfop, hfo_q⟩, ?_⟩
    by_cases heq : q'.expUses < Process.expUses.expUsesBranches ps
    · left
      simp
      omega
    · right
      constructor
      · simp; omega
      · simp; omega
  | affineUse =>
    refine ⟨⟨hfop, hfoq⟩, Or.inr ⟨?_, ?_⟩⟩
    · simp
    · simp; omega
  | @affineDiscard env a' p' =>
    generalize hΔ₁ : ((x, SessTy.affine a') ::ₘ Γ₁ : LCtx) = Δ₁ at hp
    cases hp with
    | @affine Γ₁' _ _ _ _ henv hp' hx₁' =>
      obtain ⟨hty₁, rfl⟩ := lctx_cons_cancel hΔ₁ hx₁'
      cases hty₁
      have hlen : env.length = Multiset.card Γ₁ := henv.length_eq_card
      have hw_p := hp'.weight_ge_three_card
      rw [Multiset.card_cons] at hw_p
      have hw_d := disposeEnv_weight env
      refine ⟨disposeEnv_firstOrderExp env, ?_⟩
      by_cases h0 : p'.expUses = 0
      · right
        constructor
        · simp [h0]
        · simp
          omega
      · left
        simp [disposeEnv_expUses]
        omega
  | @cellDrop y' a' p' hdisp =>
    refine ⟨⟨hfop, ?_⟩, Or.inr ⟨?_, ?_⟩⟩
    · cases hdisp <;> trivial
    · have hd0 : (disposePayload y' a').expUses = 0 := by cases hdisp <;> rfl
      simp [hd0]
    · have hdw : (disposePayload y' a').weight = 3 := by cases hdisp <;> rfl
      simp [hdw]
  | bangCall _ _ _ _ _ =>
    refine ⟨⟨hfop.2.perm _, hfoq.perm _⟩, Or.inl ?_⟩
    simp [hfop.1]
  | bangWeaken =>
    refine ⟨hfoq, Or.inl ?_⟩
    simp
    omega
  | @bangShare _ _ p' _ _ =>
    refine ⟨⟨⟨hfop, hfoq.1⟩, ⟨hfop, hfoq.2⟩⟩, Or.inl ?_⟩
    simp
    have h0 : p'.expUses = 0 := hfop.1
    omega
  | @symm a' p' q' r' _ ih =>
    have hp' : Typing ((x, a'.dual.dual) ::ₘ Γ₁) p' := by rwa [SessTy.dual_involutive]
    have ⟨hfo, hdec⟩ := ih hq hp' hx₂ hx₁ hfoq hfop
    refine ⟨hfo, ?_⟩
    rcases hdec with hlt | ⟨heq, hw⟩
    · left; omega
    · right; constructor <;> omega

private theorem prod_lex_add_right {a b c d e f : ℕ}
    (h : Prod.Lex (· < ·) (· < ·) (a, b) (c, d)) :
    Prod.Lex (· < ·) (· < ·) (a + e, b + f) (c + e, d + f) := by
  rcases Prod.lex_iff.mp h with hlt | ⟨rfl, hlt⟩
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

private theorem prod_lex_add_left {a b c d e f : ℕ}
    (h : Prod.Lex (· < ·) (· < ·) (a, b) (c, d)) :
    Prod.Lex (· < ·) (· < ·) (e + a, f + b) (e + c, f + d) := by
  rcases Prod.lex_iff.mp h with hlt | ⟨rfl, hlt⟩
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

private theorem prod_lex_add_const_right {a b c d k₁ k₂ e f : ℕ}
    (h : Prod.Lex (· < ·) (· < ·) (a, b) (c, d)) :
    Prod.Lex (· < ·) (· < ·) (k₁ + a + e, k₂ + b + f) (k₁ + c + e, k₂ + d + f) := by
  rcases Prod.lex_iff.mp h with hlt | ⟨rfl, hlt⟩
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

private theorem prod_lex_add_const_left {a b c d k₁ k₂ e f : ℕ}
    (h : Prod.Lex (· < ·) (· < ·) (a, b) (c, d)) :
    Prod.Lex (· < ·) (· < ·) (k₁ + e + a, k₂ + f + b) (k₁ + e + c, k₂ + f + d) := by
  rcases Prod.lex_iff.mp h with hlt | ⟨rfl, hlt⟩
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- Every step from a well-typed `FirstOrderExp` process preserves `FirstOrderExp` and strictly
decreases `termMeasure` in `Prod.Lex (· < ·) (· < ·)`. -/
theorem step_decreases_measure {Γ : LCtx} {p q : Process} {μ : StepLabel}
    (htyp : Typing Γ p) (hfo : p.FirstOrderExp) (hstep : Step p μ q) :
    q.FirstOrderExp ∧ Prod.Lex (· < ·) (· < ·) (termMeasure q) (termMeasure p) := by
  induction hstep generalizing Γ with
  | println _ _ =>
    refine ⟨hfo, ?_⟩
    simpa [termMeasure] using Prod.Lex.right _ (by simp)
  | parZeroL _ =>
    refine ⟨hfo.2, ?_⟩
    simpa [termMeasure] using Prod.Lex.right _ (by simp)
  | parZeroR _ =>
    refine ⟨hfo.1, ?_⟩
    simpa [termMeasure] using Prod.Lex.right _ (by simp)
  | parL _ ih =>
    cases htyp with
    | par hp _ _ =>
      have ⟨hfo', hlex⟩ := ih hp hfo.1
      exact ⟨⟨hfo', hfo.2⟩,
        by simpa [termMeasure] using prod_lex_add_right hlex⟩
  | parR _ ih =>
    cases htyp with
    | par _ hq _ =>
      have ⟨hfo', hlex⟩ := ih hq hfo.2
      exact ⟨⟨hfo.1, hfo'⟩,
        by simpa [termMeasure] using prod_lex_add_left hlex⟩
  | cutL _ ih =>
    cases htyp with
    | cut hp _ _ _ _ =>
      have ⟨hfo', hlex⟩ := ih hp hfo.1
      exact ⟨⟨hfo', hfo.2⟩,
        by simpa [termMeasure] using
          prod_lex_add_const_right (k₁ := 0) (k₂ := 1) hlex⟩
  | cutR _ ih =>
    cases htyp with
    | cut _ hq _ _ _ =>
      have ⟨hfo', hlex⟩ := ih hq hfo.2
      exact ⟨⟨hfo.1, hfo'⟩,
        by simpa [termMeasure] using
          prod_lex_add_const_left (k₁ := 0) (k₂ := 1) hlex⟩
  | @shareL m c p₀ p' q₀ μ _ ih =>
    have hp_sub : ∀ h : Typing Γ (.share m c p₀ q₀), ∃ Γ₁, Typing Γ₁ p₀ := by
      intro h; cases h with
      | shareBoth _ hp _ _ _ _ | shareLeft _ hp _ _ _ _ | shareRight _ hp _ _ _ _ => exact ⟨_, hp⟩
    obtain ⟨_, hp⟩ := hp_sub htyp
    have ⟨hfo', hlex⟩ := ih hp hfo.1
    exact ⟨⟨hfo', hfo.2⟩,
      by simpa [termMeasure] using
        prod_lex_add_const_right (k₁ := 0) (k₂ := 3) hlex⟩
  | @shareR m c p₀ q₀ q' μ _ ih =>
    have hq_sub : ∀ h : Typing Γ (.share m c p₀ q₀), ∃ Γ₂, Typing Γ₂ q₀ := by
      intro h; cases h with
      | shareBoth _ _ hq _ _ _ | shareLeft _ _ hq _ _ _ | shareRight _ _ hq _ _ _ => exact ⟨_, hq⟩
    obtain ⟨_, hq⟩ := hq_sub htyp
    have ⟨hfo', hlex⟩ := ih hq hfo.2
    exact ⟨⟨hfo.1, hfo'⟩,
      by simpa [termMeasure] using
        prod_lex_add_const_left (k₁ := 0) (k₂ := 3) hlex⟩
  | shareExpL _ ih =>
    cases htyp with
    | shareExp hp _ _ _ _ =>
      have ⟨hfo', hlex⟩ := ih hp hfo.1
      exact ⟨⟨hfo', hfo.2⟩,
        by simpa [termMeasure] using
          prod_lex_add_const_right (k₁ := 1) (k₂ := 3) hlex⟩
  | shareExpR _ ih =>
    cases htyp with
    | shareExp _ hq _ _ _ =>
      have ⟨hfo', hlex⟩ := ih hq hfo.2
      exact ⟨⟨hfo.1, hfo'⟩,
        by simpa [termMeasure] using
          prod_lex_add_const_left (k₁ := 1) (k₂ := 3) hlex⟩
  | @shareDropL c p₀ q₀ E hex _ =>
    have ⟨hfoE, _⟩ := hex.firstOrderExp hfo.1
    have hw := hex.weight_eq
    have hexp := hex.expUses_eq
    refine ⟨(LinearCtx.firstOrderExp_fill_iff E q₀).mpr ⟨hfoE, hfo.2⟩, ?_⟩
    have heq : (LinearCtx.fill E q₀).expUses = (Process.share .both c p₀ q₀).expUses := by
      simp [LinearCtx.expUses_fill] at hexp ⊢; omega
    unfold termMeasure
    rw [heq]
    exact Prod.Lex.right _ (by simp [LinearCtx.weight_fill] at hw ⊢; omega)
  | @shareDropR c p₀ q₀ E hex _ =>
    have ⟨hfoE, _⟩ := hex.firstOrderExp hfo.2
    have hw := hex.weight_eq
    have hexp := hex.expUses_eq
    refine ⟨(LinearCtx.firstOrderExp_fill_iff E p₀).mpr ⟨hfoE, hfo.1⟩, ?_⟩
    have heq : (LinearCtx.fill E p₀).expUses = (Process.share .both c p₀ q₀).expUses := by
      simp [LinearCtx.expUses_fill] at hexp ⊢; omega
    unfold termMeasure
    rw [heq]
    exact Prod.Lex.right _ (by simp [LinearCtx.weight_fill] at hw ⊢; omega)
  | @cutPrincipal x a p₀ q₀ act₁ act₂ body E₁ E₂ hex₁ hex₂ _ _ hred =>
    cases htyp with
    | cut hp hq hx₁ hx₂ _ =>
      obtain ⟨_, _, hact₁, hx₁h⟩ := hex₁.typing_split hp hx₁
      obtain ⟨_, _, hact₂, hx₂h⟩ := hex₂.typing_split hq hx₂
      have ⟨hfoE₁, hfoa₁⟩ := hex₁.firstOrderExp hfo.1
      have ⟨hfoE₂, hfoa₂⟩ := hex₂.firstOrderExp hfo.2
      have ⟨hfob, hdec⟩ :=
        principalRedex_measure_and_fo hred hact₁ hact₂ hx₁h hx₂h hfoa₁ hfoa₂
      have hw₁ := hex₁.weight_eq
      have hw₂ := hex₂.weight_eq
      have he₁ := hex₁.expUses_eq
      have he₂ := hex₂.expUses_eq
      refine ⟨(LinearCtx.firstOrderExp_fill_iff _ _).mpr
        ⟨hfoE₁, (LinearCtx.firstOrderExp_fill_iff _ _).mpr ⟨hfoE₂, hfob⟩⟩, ?_⟩
      unfold termMeasure
      rcases hdec with hlt | ⟨heq, hw⟩
      · exact Prod.Lex.left _ _ (by
          simp [LinearCtx.expUses_fill] at he₁ he₂ ⊢; omega)
      · have he_eq : (LinearCtx.fill E₁ (LinearCtx.fill E₂ body)).expUses =
            (Process.cut x a p₀ q₀).expUses := by
          simp [LinearCtx.expUses_fill] at he₁ he₂ ⊢; omega
        rw [he_eq]
        exact Prod.Lex.right _ (by
          simp [LinearCtx.weight_fill] at hw₁ hw₂ ⊢; omega)
  | @cutCellTakeL c y z w a p₀ q₀ C Q E₁ E₂ S hex₁ hex₂ _ _ _ _ _ _ _ =>
    have ⟨hfoE₁, hfoC⟩ := hex₁.firstOrderExp hfo.1
    have ⟨hfoE₂, hfoS, hfoQ⟩ := hex₂.firstOrderExp hfo.2
    have hw₁ := hex₁.weight_eq
    have hw₂ := hex₂.weight_eq
    have he₁ := hex₁.expUses_eq
    have he₂ := hex₂.expUses_eq
    refine ⟨(LinearCtx.firstOrderExp_fill_iff _ _).mpr ⟨hfoE₁,
      (LinearCtx.firstOrderExp_fill_iff _ _).mpr ⟨hfoE₂,
        ⟨trivial, (PureShareCtx.firstOrderExp_fill_iff _ _ _ _).mpr
          ⟨hfoS, ⟨hfoC.perm _, hfoQ.perm _⟩⟩⟩⟩⟩, ?_⟩
    unfold termMeasure
    have he_eq :
        (LinearCtx.fill E₁ (LinearCtx.fill E₂
          (.cut c (.stateL a) (.empty c)
            (PureShareCtx.fill c true S
              (.cut w a (C.perm (Equiv.swap y w)) (Q.perm (Equiv.swap z w))))))).expUses =
        (Process.cut c (.state a) p₀ q₀).expUses := by
      simp at he₁ he₂ ⊢; omega
    rw [he_eq]
    exact Prod.Lex.right _ (by simp at hw₁ hw₂ ⊢; omega)
  | @cutCellTakeR c y z w a p₀ q₀ C Q E₁ E₂ S hex₁ hex₂ _ _ _ _ _ _ _ =>
    have ⟨hfoE₁, hfoS, hfoQ⟩ := hex₁.firstOrderExp hfo.1
    have ⟨hfoE₂, hfoC⟩ := hex₂.firstOrderExp hfo.2
    have hw₁ := hex₁.weight_eq
    have hw₂ := hex₂.weight_eq
    have he₁ := hex₁.expUses_eq
    have he₂ := hex₂.expUses_eq
    refine ⟨(LinearCtx.firstOrderExp_fill_iff _ _).mpr ⟨hfoE₂,
      (LinearCtx.firstOrderExp_fill_iff _ _).mpr ⟨hfoE₁,
        ⟨trivial, (PureShareCtx.firstOrderExp_fill_iff _ _ _ _).mpr
          ⟨hfoS, ⟨hfoC.perm _, hfoQ.perm _⟩⟩⟩⟩⟩, ?_⟩
    unfold termMeasure
    have he_eq :
        (LinearCtx.fill E₂ (LinearCtx.fill E₁
          (.cut c (.stateL a) (.empty c)
            (PureShareCtx.fill c true S
              (.cut w a (C.perm (Equiv.swap y w)) (Q.perm (Equiv.swap z w))))))).expUses =
        (Process.cut c (.usage a.dual) p₀ q₀).expUses := by
      simp at he₁ he₂ ⊢; omega
    rw [he_eq]
    exact Prod.Lex.right _ (by simp at hw₁ hw₂ ⊢; omega)
  | @cutCellPutL c y a p₀ q₀ C Q E₁ E₂ S hex₁ hex₂ _ _ =>
    have ⟨hfoE₁, _⟩ := hex₁.firstOrderExp hfo.1
    have ⟨hfoE₂, hfoS, hfoPQ⟩ := hex₂.firstOrderExp hfo.2
    have hw₁ := hex₁.weight_eq
    have hw₂ := hex₂.weight_eq
    have he₁ := hex₁.expUses_eq
    have he₂ := hex₂.expUses_eq
    refine ⟨(LinearCtx.firstOrderExp_fill_iff _ _).mpr ⟨hfoE₁,
      (LinearCtx.firstOrderExp_fill_iff _ _).mpr ⟨hfoE₂,
        ⟨hfoPQ.1, (PureShareCtx.firstOrderExp_fill_iff _ _ _ _).mpr ⟨hfoS, hfoPQ.2⟩⟩⟩⟩, ?_⟩
    unfold termMeasure
    have he_eq :
        (LinearCtx.fill E₁ (LinearCtx.fill E₂
          (.cut c (.state a) (.cell c y C) (PureShareCtx.fill c false S Q)))).expUses =
        (Process.cut c (.stateL a) p₀ q₀).expUses := by
      simp [LinearCtx.expUses_fill, PureShareCtx.expUses_fill] at he₁ he₂ ⊢
      omega
    rw [he_eq]
    exact Prod.Lex.right _ (by
      simp [LinearCtx.weight_fill, PureShareCtx.weight_fill] at hw₁ hw₂ ⊢
      omega)
  | @cutCellPutR c y a p₀ q₀ C Q E₁ E₂ S hex₁ hex₂ _ _ =>
    have ⟨hfoE₁, hfoS, hfoPQ⟩ := hex₁.firstOrderExp hfo.1
    have ⟨hfoE₂, _⟩ := hex₂.firstOrderExp hfo.2
    have hw₁ := hex₁.weight_eq
    have hw₂ := hex₂.weight_eq
    have he₁ := hex₁.expUses_eq
    have he₂ := hex₂.expUses_eq
    refine ⟨(LinearCtx.firstOrderExp_fill_iff _ _).mpr ⟨hfoE₂,
      (LinearCtx.firstOrderExp_fill_iff _ _).mpr ⟨hfoE₁,
        ⟨hfoPQ.1, (PureShareCtx.firstOrderExp_fill_iff _ _ _ _).mpr ⟨hfoS, hfoPQ.2⟩⟩⟩⟩, ?_⟩
    unfold termMeasure
    have he_eq :
        (LinearCtx.fill E₂ (LinearCtx.fill E₁
          (.cut c (.state a) (.cell c y C) (PureShareCtx.fill c false S Q)))).expUses =
        (Process.cut c (.usageL a.dual) p₀ q₀).expUses := by
      simp [LinearCtx.expUses_fill, PureShareCtx.expUses_fill] at he₁ he₂ ⊢
      omega
    rw [he_eq]
    exact Prod.Lex.right _ (by
      simp [LinearCtx.weight_fill, PureShareCtx.weight_fill] at hw₁ hw₂ ⊢
      omega)

/-- **Strong Normalization / Termination (`arXiv:2505.20848`, Abstract & §1)**:
Every well-typed `FirstOrderExp` CLASS process (covering all linear, affine, shared-mutable-state,
and first-order replicated programs) is strongly normalizing (`Relation.SN classLTS.UnlabelledTr`),
meaning every reduction path terminates in finitely many steps. -/
theorem strong_normalization {Γ : LCtx} {p : Process}
    (htyp : Typing Γ p) (hfo : p.FirstOrderExp) :
    Relation.SN classLTS.UnlabelledTr p := by
  have hwf : WellFounded (Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  suffices h : ∀ m : ℕ × ℕ, ∀ q : Process, termMeasure q = m →
      Typing Γ q → q.FirstOrderExp → Relation.SN classLTS.UnlabelledTr q from
    h (termMeasure p) p rfl htyp hfo
  intro m
  refine hwf.induction
    (C := fun m ↦ ∀ q : Process, termMeasure q = m →
      Typing Γ q → q.FirstOrderExp → Relation.SN classLTS.UnlabelledTr q) m ?_
  intro m ih q hm hq hfoq
  refine Acc.intro q ?_
  rintro q' ⟨μ, hstep⟩
  have hq' := subject_reduction hq hstep
  have ⟨hfoq', hdec⟩ := step_decreases_measure hq hfoq hstep
  rw [hm] at hdec
  exact ih (termMeasure q') hdec q' rfl hq' hfoq'

/-- Subtype of well-typed `FirstOrderExp` CLASS processes at context `Γ`. -/
structure TypedFirstOrderProc (Γ : LCtx) : Type where
  /-- Underlying CLASS process. -/
  proc : Process
  /-- Typing derivation `Γ ⊢ proc`. -/
  typing : Typing Γ proc
  /-- First-order exponential condition ensuring termination. -/
  firstOrder : proc.FirstOrderExp

/-- Restricted `Cslib.LTS` on well-typed `FirstOrderExp` CLASS processes at context `Γ`. -/
def firstOrderClassLTS (Γ : LCtx) : LTS (TypedFirstOrderProc Γ) StepLabel where
  Tr s₁ μ s₂ := classLTS.Tr s₁.proc μ s₂.proc

/-- The restricted `Cslib.LTS` of well-typed `FirstOrderExp` CLASS processes satisfies
`Cslib.LTS.Terminating`. -/
theorem firstOrderClassLTS_terminating (Γ : LCtx) :
    (firstOrderClassLTS Γ).Terminating := by
  refine ⟨⟨fun s ↦ ?_⟩⟩
  have hsn : Relation.SN classLTS.UnlabelledTr s.proc :=
    strong_normalization s.typing s.firstOrder
  generalize hp : s.proc = p at hsn
  induction hsn generalizing s with
  | intro p _ ih =>
    refine Acc.intro s ?_
    rintro s' ⟨μ, htr⟩
    subst hp
    exact ih s'.proc ⟨μ, htr⟩ s' rfl

end Papers.arxiv_2505_20848
