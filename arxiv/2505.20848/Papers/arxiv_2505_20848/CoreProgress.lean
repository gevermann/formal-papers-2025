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

public import Papers.arxiv_2505_20848.CoreEquiv

/-!
# Deadlock Freedom and Memory Safety on Termination for Core CLASS

This module establishes the static progress and memory-safety guarantees of the core CLASS
calculus (`arXiv:2505.20848`, Abstract & §1):

- **Deadlock freedom** (`deadlock_freedom`): every closed well-typed CLASS process (`Typing 0 P`)
  is either `Process.zero` or can make a transition in `classLTS`.
- **Memory safety on termination** (`memory_safety_termination`,
  `closed_firstOrder_reaches_zero`): every reachable terminal state of a closed well-typed CLASS
  process is `Process.zero` (zero leaked cells, zero dangling references, zero lingering threads),
  and every closed well-typed `FirstOrderExp` process terminates at `Process.zero`.

## Main definitions

- `Papers.arxiv_2505_20848.IsHeadAction`: Principal non-forwarding action on `(x, a)`.

## Main results

- `Papers.arxiv_2505_20848.deadlock_freedom`: Every closed well-typed CLASS process is `zero`
  or steps in `classLTS`.
- `Papers.arxiv_2505_20848.memory_safety_termination`: Every reachable terminal state of a
  closed well-typed CLASS process is `Process.zero`.
- `Papers.arxiv_2505_20848.closed_firstOrder_reaches_zero`: Every closed well-typed
  `FirstOrderExp` process reduces in finitely many steps to `Process.zero`.
-/

public section

namespace Papers.arxiv_2505_20848

open Cslib

/-! ### Active-Channel Canonical Forms and Deadlock Freedom -/

/-- Principal non-forwarding action on `(x, a)` (matching the typing rule for `a`). -/
inductive IsHeadAction (x : Chan) : SessTy → Process → Prop where
  /-- `close x : close`. -/
  | close : IsHeadAction x .close (.close x)
  /-- `wait x; q : wait`. -/
  | wait (q : Process) : IsHeadAction x .wait (.wait x q)
  /-- `valInt x e : lint`. -/
  | valInt (e : IntExpr) : IsHeadAction x lintTy (.valInt x e)
  /-- `letInt x v q : ~lint`. -/
  | letInt (v : VVar) (q : Process) : IsHeadAction x lintTy.dual (.letInt x v q)
  /-- `valStr x e : lstring`. -/
  | valStr (e : StrExpr) : IsHeadAction x lstringTy (.valStr x e)
  /-- `letStr x v q : ~lstring`. -/
  | letStr (v : VVar) (q : Process) : IsHeadAction x lstringTy.dual (.letStr x v q)
  /-- `send x y p₁ p₂ : send a b`. -/
  | send {a b : SessTy} (y : Chan) (p₁ p₂ : Process) :
      IsHeadAction x (.send a b) (.send x y p₁ p₂)
  /-- `recv x z q : recv a b`. -/
  | recv {a b : SessTy} (z : Chan) (q : Process) :
      IsHeadAction x (.recv a b) (.recv x z q)
  /-- `select x lbl p : choice bs` with `bs.lookup lbl = some a'`. -/
  | select {bs : List (String × SessTy)} {lbl : String} {a' : SessTy} (p : Process) :
      bs.lookup lbl = some a' → IsHeadAction x (.choice bs) (.select x lbl p)
  /-- `offer x ps : offer bs` with matching label keys. -/
  | offer {bs : List (String × SessTy)} {ps : List (String × Process)} :
      ps.map Prod.fst = bs.map Prod.fst → IsHeadAction x (.offer bs) (.offer x ps)
  /-- `affine x env p : affine a`. -/
  | affine {a : SessTy} (env : List (Chan × Bool)) (p : Process) :
      IsHeadAction x (.affine a) (.affine x env p)
  /-- `use x q : coaffine a`. -/
  | use {a : SessTy} (q : Process) : IsHeadAction x (.coaffine a) (.use x q)
  /-- `discard x : coaffine a`. -/
  | discard {a : SessTy} : IsHeadAction x (.coaffine a) (.discard x)
  /-- `cell x y C : state a` (`a.IsDisposable`). -/
  | cell {a : SessTy} (y : Chan) (C : Process) :
      a.IsDisposable → IsHeadAction x (.state a) (.cell x y C)
  /-- `empty x : stateL a` (`a.IsDisposable`). -/
  | empty {a : SessTy} : a.IsDisposable → IsHeadAction x (.stateL a) (.empty x)
  /-- `take x z Q : usage a.dual`. -/
  | take {a : SessTy} (z : Chan) (Q : Process) :
      a.IsDisposable → IsHeadAction x (.usage a.dual) (.take x z Q)
  /-- `put x y C Q : usageL a.dual`. -/
  | put {a : SessTy} (y : Chan) (C Q : Process) :
      a.IsDisposable → IsHeadAction x (.usageL a.dual) (.put x y C Q)
  /-- `drop x : usage a.dual`. -/
  | drop {a : SessTy} : a.IsDisposable → IsHeadAction x (.usage a.dual) (.drop x)
  /-- `bang x y p : bang a`. -/
  | bang {a : SessTy} (y : Chan) (p : Process) : IsHeadAction x (.bang a) (.bang x y p)
  /-- `call x z q : quest a`. -/
  | call {a : SessTy} (z : Chan) (q : Process) : IsHeadAction x (.quest a) (.call x z q)
  /-- `weaken x q : quest a`. -/
  | weaken {a : SessTy} (q : Process) : IsHeadAction x (.quest a) (.weaken x q)
  /-- `shareExp x q₁ q₂ : quest a`. -/
  | shareExp {a : SessTy} (q₁ q₂ : Process) : IsHeadAction x (.quest a) (.shareExp x q₁ q₂)

private theorem IsHeadAction.perm {x : Chan} {a : SessTy} {act : Process}
    (h : IsHeadAction x a act) {σ : Equiv.Perm Chan} (hσ : σ x = x) :
    IsHeadAction x a (act.perm σ) := by
  cases h with
  | close => simpa [hσ] using IsHeadAction.close
  | wait q => simpa [hσ] using IsHeadAction.wait (q.perm σ)
  | valInt e => simpa [hσ] using IsHeadAction.valInt e
  | letInt v q => simpa [hσ] using IsHeadAction.letInt v (q.perm σ)
  | valStr e => simpa [hσ] using IsHeadAction.valStr e
  | letStr v q => simpa [hσ] using IsHeadAction.letStr v (q.perm σ)
  | send y p₁ p₂ => simpa [hσ] using IsHeadAction.send (σ y) (p₁.perm σ) (p₂.perm σ)
  | recv z q => simpa [hσ] using IsHeadAction.recv (σ z) (q.perm σ)
  | select p hl => simpa [hσ] using IsHeadAction.select (p.perm σ) hl
  | offer hkeys =>
    simpa [hσ] using
      IsHeadAction.offer (by
        rw [Process.permBranches_eq_map, List.map_map]
        simpa [Function.comp_def] using hkeys)
  | affine env p =>
    simpa [hσ] using IsHeadAction.affine (env.map (fun e ↦ (σ e.1, e.2))) (p.perm σ)
  | use q => simpa [hσ] using IsHeadAction.use (q.perm σ)
  | discard => simpa [hσ] using IsHeadAction.discard
  | cell y C hd => simpa [hσ] using IsHeadAction.cell (σ y) (C.perm σ) hd
  | empty hd => simpa [hσ] using IsHeadAction.empty hd
  | take z Q hd => simpa [hσ] using IsHeadAction.take (σ z) (Q.perm σ) hd
  | put y C Q hd =>
    simpa [hσ] using IsHeadAction.put (σ y) (C.perm σ) (Q.perm σ) hd
  | drop hd => simpa [hσ] using IsHeadAction.drop hd
  | bang y p => simpa [hσ] using IsHeadAction.bang (σ y) (p.perm σ)
  | call z q => simpa [hσ] using IsHeadAction.call (σ z) (q.perm σ)
  | weaken q => simpa [hσ] using IsHeadAction.weaken (q.perm σ)
  | shareExp q₁ q₂ =>
    simpa [hσ] using IsHeadAction.shareExp (q₁.perm σ) (q₂.perm σ)

private def IsFwdOn (x : Chan) (act : Process) : Prop :=
  ∃ z, z ≠ x ∧ (act = .fwd x z ∨ act = .fwd z x)

private theorem IsFwdOn.perm {x : Chan} {act : Process} (h : IsFwdOn x act)
    {σ : Equiv.Perm Chan} (hσ : σ x = x) : IsFwdOn x (act.perm σ) := by
  rcases h with ⟨z, hne, rfl | rfl⟩
  · refine ⟨σ z, fun h ↦ hne (σ.injective (h.trans hσ.symm)), Or.inl ?_⟩
    simp [hσ]
  · refine ⟨σ z, fun h ↦ hne (σ.injective (h.trans hσ.symm)), Or.inr ?_⟩
    simp [hσ]

private def IsTakeOn (c : Chan) (act : Process) : Prop :=
  ∃ z Q, act = .take c z Q

private theorem IsTakeOn.perm {c : Chan} {act : Process} (h : IsTakeOn c act)
    {σ : Equiv.Perm Chan} (hσ : σ c = c) : IsTakeOn c (act.perm σ) := by
  rcases h with ⟨z, Q, rfl⟩
  exact ⟨σ z, Q.perm σ, by simp [hσ]⟩

private def IsPutOn (c : Chan) (act : Process) : Prop :=
  ∃ y C Q, act = .put c y C Q

private theorem IsPutOn.perm {c : Chan} {act : Process} (h : IsPutOn c act)
    {σ : Equiv.Perm Chan} (hσ : σ c = c) : IsPutOn c (act.perm σ) := by
  rcases h with ⟨y, C, Q, rfl⟩
  exact ⟨σ y, C.perm σ, Q.perm σ, by simp [hσ]⟩

/-- A process `p` is ready on channel `(x, a)` if it exposes a forwarder on `x`, a principal
linear action on `(x, a)`, or a shared-cell `take`/`put` via `ExtractShare`. -/
private inductive ReadyOn (x : Chan) : SessTy → Process → Prop where
  | fwd {a : SessTy} {p : Process} {E : LinearCtx} {act : Process} :
      ExtractLinear x p E act → IsFwdOn x act → ReadyOn x a p
  | head {a : SessTy} {p : Process} {E : LinearCtx} {act : Process} :
      ExtractLinear x p E act → IsHeadAction x a act → ReadyOn x a p
  | takeShare {a : SessTy} {p : Process} {E : LinearCtx} {S : PureShareCtx} {act : Process} :
      a.IsDisposable → ExtractShare x false p E S act → IsTakeOn x act →
      ReadyOn x (.usage a.dual) p
  | putShare {a : SessTy} {p : Process} {E : LinearCtx} {S : PureShareCtx} {act : Process} :
      a.IsDisposable → ExtractShare x true p E S act → IsPutOn x act →
      ReadyOn x (.usageL a.dual) p

private theorem ReadyOn.wrapParL {x : Chan} {a : SessTy} {p q : Process}
    (hr : ReadyOn x a p) (hxq : x ∉ q.freeChans) : ReadyOn x a (.par p q) := by
  cases hr with
  | fwd hex hf => exact .fwd (.parL hxq hex) hf
  | head hex hh => exact .head (.parL hxq hex) hh
  | takeShare hd hex ht => exact .takeShare hd (.parL hxq hex) ht
  | putShare hd hex hp => exact .putShare hd (.parL hxq hex) hp

private theorem ReadyOn.wrapParR {x : Chan} {a : SessTy} {p q : Process}
    (hr : ReadyOn x a q) (hxp : x ∉ p.freeChans) : ReadyOn x a (.par p q) := by
  cases hr with
  | fwd hex hf => exact .fwd (.parR hxp hex) hf
  | head hex hh => exact .head (.parR hxp hex) hh
  | takeShare hd hex ht => exact .takeShare hd (.parR hxp hex) ht
  | putShare hd hex hp => exact .putShare hd (.parR hxp hex) hp

private theorem ReadyOn.wrapCutL {x y : Chan} {a b : SessTy} {p q : Process}
    (hr : ReadyOn x a p) (hne : y ≠ x) (hxq : x ∉ q.freeChans) :
    ReadyOn x a (.cut y b p q) := by
  cases hr with
  | fwd hex hf => exact .fwd (.cutL hne hxq hex) hf
  | head hex hh => exact .head (.cutL hne hxq hex) hh
  | takeShare hd hex ht => exact .takeShare hd (.cutL hne hxq hex) ht
  | putShare hd hex hp => exact .putShare hd (.cutL hne hxq hex) hp

private theorem ReadyOn.wrapCutR {x y : Chan} {a b : SessTy} {p q : Process}
    (hr : ReadyOn x a q) (hne : y ≠ x) (hxp : x ∉ p.freeChans) :
    ReadyOn x a (.cut y b p q) := by
  cases hr with
  | fwd hex hf => exact .fwd (.cutR hne hxp hex) hf
  | head hex hh => exact .head (.cutR hne hxp hex) hh
  | takeShare hd hex ht => exact .takeShare hd (.cutR hne hxp hex) ht
  | putShare hd hex hp => exact .putShare hd (.cutR hne hxp hex) hp

private theorem ReadyOn.wrapShareL {m : ShareMode} {x c : Chan} {a : SessTy} {p q : Process}
    (hr : ReadyOn x a p) (hne : c ≠ x) (hxq : x ∉ q.freeChans) :
    ReadyOn x a (.share m c p q) := by
  cases hr with
  | fwd hex hf => exact .fwd (.shareL hne hxq hex) hf
  | head hex hh => exact .head (.shareL hne hxq hex) hh
  | takeShare hd hex ht => exact .takeShare hd (.shareOtherL hne hxq hex) ht
  | putShare hd hex hp => exact .putShare hd (.shareOtherL hne hxq hex) hp

private theorem ReadyOn.wrapShareR {m : ShareMode} {x c : Chan} {a : SessTy} {p q : Process}
    (hr : ReadyOn x a q) (hne : c ≠ x) (hxp : x ∉ p.freeChans) :
    ReadyOn x a (.share m c p q) := by
  cases hr with
  | fwd hex hf => exact .fwd (.shareR hne hxp hex) hf
  | head hex hh => exact .head (.shareR hne hxp hex) hh
  | takeShare hd hex ht => exact .takeShare hd (.shareOtherR hne hxp hex) ht
  | putShare hd hex hp => exact .putShare hd (.shareOtherR hne hxp hex) hp

/-- Reducing a cut whenever the left side linearly extracts a forwarder on `x`. -/
private theorem cut_step_of_fwdL {x : Chan} {a : SessTy} {Γ₁ Γ₂ : LCtx} {p q : Process}
    {E₁ : LinearCtx} {act₁ : Process}
    (hp : Typing ((x, a) ::ₘ Γ₁) p) (hq : Typing ((x, a.dual) ::ₘ Γ₂) q)
    (hx₁ : x ∉ Γ₁.chans) (hdisj : LCtx.Disjoint Γ₁ Γ₂)
    (hex₁ : ExtractLinear x p E₁ act₁) (hf : IsFwdOn x act₁) :
    ∃ μ r, Step (.cut x a p q) μ r := by
  obtain ⟨E₁', act₁', hex₁', hf', hsp₁'⟩ :=
    ExtractLinear.freshen_aux E₁.length rfl hex₁ (IsFwdOn x) hf
      (fun σ _ hσ h ↦ h.perm hσ) q.freeChans
  obtain ⟨Γ₁h, hE₁', hact₁', _⟩ := hex₁'.typing_split hp hx₁
  rcases hf' with ⟨z, hne, rfl | rfl⟩
  · have hz_in_h : z ∈ Γ₁h.chans := by
      have hm := hact₁'.mem_freeChans z
      have hfree : z ∈ (Process.fwd x z).freeChans := by simp
      have hch := (hact₁'.mem_freeChans_iff z).mp hfree
      simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
      exact hch.resolve_left hne
    have hz_not_q : z ∉ q.freeChans := by
      rcases hE₁'.mem_hole_chans z hz_in_h with h1 | hsp
      · intro hmq
        have hch := (hq.mem_freeChans_iff z).mp hmq
        simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
        exact hdisj.not_mem_right h1 (hch.resolve_left hne)
      · exact hsp₁' z hsp
    exact ⟨.tau, _, .cutPrincipal hex₁' (.hole q) hsp₁' (by simp)
      (.fwdL hne.symm hz_not_q)⟩
  · have hz_in_h : z ∈ Γ₁h.chans := by
      have hfree : z ∈ (Process.fwd z x).freeChans := by simp
      have hch := (hact₁'.mem_freeChans_iff z).mp hfree
      simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
      exact hch.resolve_left hne
    have hz_not_q : z ∉ q.freeChans := by
      rcases hE₁'.mem_hole_chans z hz_in_h with h1 | hsp
      · intro hmq
        have hch := (hq.mem_freeChans_iff z).mp hmq
        simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
        exact hdisj.not_mem_right h1 (hch.resolve_left hne)
      · exact hsp₁' z hsp
    exact ⟨.tau, _, .cutPrincipal hex₁' (.hole q) hsp₁' (by simp)
      (.fwdL' hne.symm hz_not_q)⟩

/-- Reducing a cut whenever the right side linearly extracts a forwarder on `x`. -/
private theorem cut_step_of_fwdR {x : Chan} {a : SessTy} {Γ₁ Γ₂ : LCtx} {p q : Process}
    {E₂ : LinearCtx} {act₂ : Process}
    (hp : Typing ((x, a) ::ₘ Γ₁) p) (hq : Typing ((x, a.dual) ::ₘ Γ₂) q)
    (hx₂ : x ∉ Γ₂.chans) (hdisj : LCtx.Disjoint Γ₁ Γ₂)
    (hex₂ : ExtractLinear x q E₂ act₂) (hf : IsFwdOn x act₂) :
    ∃ μ r, Step (.cut x a p q) μ r := by
  obtain ⟨E₂', act₂', hex₂', hf', hsp₂'⟩ :=
    ExtractLinear.freshen_aux E₂.length rfl hex₂ (IsFwdOn x) hf
      (fun σ _ hσ h ↦ h.perm hσ) p.freeChans
  obtain ⟨Γ₂h, hE₂', hact₂', _⟩ := hex₂'.typing_split hq hx₂
  rcases hf' with ⟨z, hne, rfl | rfl⟩
  · have hz_in_h : z ∈ Γ₂h.chans := by
      have hch := (hact₂'.mem_freeChans_iff z).mp (by simp)
      simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
      exact hch.resolve_left hne
    have hz_not_p : z ∉ p.freeChans := by
      rcases hE₂'.mem_hole_chans z hz_in_h with h2 | hsp
      · intro hmp
        have hch := (hp.mem_freeChans_iff z).mp hmp
        simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
        exact hdisj.not_mem_right (hch.resolve_left hne) h2
      · exact hsp₂' z hsp
    exact ⟨.tau, _, .cutPrincipal (.hole p) hex₂' (by simp) hsp₂'
      (.symm (.fwdL hne.symm hz_not_p))⟩
  · have hz_in_h : z ∈ Γ₂h.chans := by
      have hch := (hact₂'.mem_freeChans_iff z).mp (by simp)
      simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
      exact hch.resolve_left hne
    have hz_not_p : z ∉ p.freeChans := by
      rcases hE₂'.mem_hole_chans z hz_in_h with h2 | hsp
      · intro hmp
        have hch := (hp.mem_freeChans_iff z).mp hmp
        simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
        exact hdisj.not_mem_right (hch.resolve_left hne) h2
      · exact hsp₂' z hsp
    exact ⟨.tau, _, .cutPrincipal (.hole p) hex₂' (by simp) hsp₂'
      (.symm (.fwdL' hne.symm hz_not_p))⟩

/-- Either a process extracting a forwarder `fwd c z` on a `usage`/`usageL` channel `c` already
steps internally (at a `cut` binding `z`), or `z` escapes freely to `Γ` with type `t.dual` and
can be linearly extracted as a forwarder on `z`. -/
private theorem fwd_escape_or_step {c z : Chan} {t : SessTy} {Γ : LCtx} {p : Process}
    {E : LinearCtx} {act : Process}
    (htyp : Typing ((c, t) ::ₘ Γ) p) (hcΓ : c ∉ Γ.chans)
    (hex : ExtractLinear c p E act)
    (hact : act = .fwd c z ∨ act = .fwd z c) (hne : z ≠ c)
    (hns : (∀ b, t.dual ≠ .usage b) ∧ (∀ b, t.dual ≠ .usageL b) ∧ (∀ b, t.dual ≠ .quest b)) :
    (∃ μ p', Step p μ p') ∨ ((z, t.dual) ∈ Γ ∧ ExtractLinear z p E act) := by
  induction hex generalizing Γ with
  | hole _ =>
    rcases hact with rfl | rfl
    · generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
      cases htyp with
      | @fwd _ _ b _ =>
        have hmem : (c, t) ∈ ((c, b) ::ₘ (z, b.dual) ::ₘ 0 : LCtx) := by rw [← hΔ]; simp
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩ | ⟨hcz, _⟩
        · have hΓ : Γ = (z, t.dual) ::ₘ 0 := Multiset.cons_inj_right _ |>.mp hΔ
          subst hΓ
          exact Or.inr ⟨by simp, .hole _⟩
        · exact absurd hcz.symm hne
    · generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
      cases htyp with
      | @fwd _ _ b _ =>
        have hmem : (c, t) ∈ ((z, b) ::ₘ (c, b.dual) ::ₘ 0 : LCtx) := by rw [← hΔ]; simp
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨hcz, _⟩ | ⟨_, rfl⟩
        · exact absurd hcz.symm hne
        · rw [Multiset.cons_swap] at hΔ
          have hΓ : Γ = (z, b) ::ₘ 0 := Multiset.cons_inj_right _ |>.mp hΔ
          subst hΓ
          rw [SessTy.dual_involutive]
          exact Or.inr ⟨by simp, .hole _⟩
  | parL hcq _ ih =>
    generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @par Γ₁ Γ₂ _ _ hp hq hdisj =>
      have hc₂ : (c, t) ∉ Γ₂ := fun hm ↦
        hcq (hq.mem_freeChans c (Multiset.mem_map.mpr ⟨(c, t), hm, rfl⟩))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_add_left hΔ hc₂
      rcases ih hp (fun hm ↦ hcΓ (by simp [hm])) hact with ⟨μ, p', hst⟩ | ⟨hz₁, hex_z⟩
      · exact Or.inl ⟨μ, _, .parL hst⟩
      · have hz_c : z ∈ LCtx.chans Γ₁' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₁, rfl⟩
        have hz_q : z ∉ _ := fun hm ↦
          hdisj.not_mem_right (by simp [hz_c]) ((hq.mem_freeChans_iff z).mp hm)
        exact Or.inr ⟨Multiset.mem_add.mpr (Or.inl hz₁), .parL hz_q hex_z⟩
  | parR hcp _ ih =>
    generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @par Γ₁ Γ₂ _ _ hp hq hdisj =>
      have hc₁ : (c, t) ∉ Γ₁ := fun hm ↦
        hcp (hp.mem_freeChans c (Multiset.mem_map.mpr ⟨(c, t), hm, rfl⟩))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_add_right hΔ hc₁
      rcases ih hq (fun hm ↦ hcΓ (by simp [hm])) hact with ⟨μ, q', hst⟩ | ⟨hz₂, hex_z⟩
      · exact Or.inl ⟨μ, _, .parR hst⟩
      · have hz_c : z ∈ LCtx.chans Γ₂' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₂, rfl⟩
        have hz_p : z ∉ _ := fun hm ↦
          hdisj.not_mem_right ((hp.mem_freeChans_iff z).mp hm) (by simp [hz_c])
        exact Or.inr ⟨Multiset.mem_add.mpr (Or.inr hz₂), .parR hz_p hex_z⟩
  | @cutL y b p₀ q₀ E₀ act₀ hcy hcq _ ih =>
    generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hc₂ : (c, t) ∉ Γ₂ := fun hm ↦
        hcq (hq.mem_freeChans c (by
          rw [LCtx.chans_cons, Multiset.mem_cons]
          exact Or.inr (Multiset.mem_map.mpr ⟨(c, t), hm, rfl⟩)))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_add_left hΔ hc₂
      have hc₁' : c ∉ LCtx.chans ((y, b) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun h' ↦ hcy h'.symm) (fun hm ↦ hcΓ (by simp [hm]))
      have hp' := hp
      rw [Multiset.cons_swap] at hp'
      rcases ih hp' hc₁' hact with ⟨μ, p', hst⟩ | ⟨hz_in, hex_z⟩
      · exact Or.inl ⟨μ, _, .cutL hst⟩
      · rw [Multiset.mem_cons] at hz_in
        rcases hz_in with hpair | hz₁
        · cases hpair
          exact Or.inl (cut_step_of_fwdL hp hq hy₁ hdisj hex_z ⟨c, hne.symm, Or.symm hact⟩)
        · have hz_c : z ∈ LCtx.chans Γ₁' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₁, rfl⟩
          have hyz : y ≠ z := fun heq ↦ hy₁ (by simp [heq, hz_c])
          have hz_q : z ∉ q₀.freeChans := fun hm ↦ by
            have hch := (hq.mem_freeChans_iff z).mp hm
            simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
            exact hdisj.not_mem_right (by simp [hz_c]) (hch.resolve_left hyz.symm)
          exact Or.inr ⟨Multiset.mem_add.mpr (Or.inl hz₁), .cutL hyz hz_q hex_z⟩
  | @cutL_swap y w b p₀ q₀ E₀ act₀ hyc hwc hcq hwp hwq _ ih =>
    generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hc₂ : (c, t) ∉ Γ₂ := fun hm ↦
        hcq (hq.mem_freeChans c (by
          rw [LCtx.chans_cons, Multiset.mem_cons]
          exact Or.inr (Multiset.mem_map.mpr ⟨(c, t), hm, rfl⟩)))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_add_left hΔ hc₂
      have hw₁ : w ∉ LCtx.chans ((c, t) ::ₘ Γ₁') := fun hm ↦
        hwp (hp.mem_freeChans w (by
          simp only [LCtx.chans_cons, Multiset.mem_cons] at hm ⊢; exact Or.inr hm))
      have hp' := hp.perm (Equiv.swap y w)
      rw [LCtx.mapChans_cons, Equiv.swap_apply_left, LCtx.mapChans_swap_of_not_mem hy₁ hw₁,
          Multiset.cons_swap] at hp'
      have hc₁' : c ∉ LCtx.chans ((w, b) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun h' ↦ hwc h'.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rcases ih hp' hc₁' hact with ⟨μ, p', hst⟩ | ⟨hz_in, hex_z⟩
      · have hst' := step_perm (Equiv.swap y w) hst
        rw [Process.perm_comp, Equiv.swap_mul_self, Process.perm_one] at hst'
        exact Or.inl ⟨μ, _, .cutL hst'⟩
      · rw [Multiset.mem_cons] at hz_in
        rcases hz_in with hpair | hz₁
        · cases hpair
          have hσc : Equiv.swap y z c = c := Equiv.swap_apply_of_ne_of_ne hyc.symm hwc.symm
          have hex_y := hex_z.perm (Equiv.swap y z)
          rw [Equiv.swap_apply_right, Process.perm_comp, Equiv.swap_mul_self,
              Process.perm_one] at hex_y
          have hf_y : IsFwdOn y (act₀.perm (Equiv.swap y z)) := by
            rcases hact with rfl | rfl
            · exact ⟨c, hyc.symm, Or.inr (by simp [hσc])⟩
            · exact ⟨c, hyc.symm, Or.inl (by simp [hσc])⟩
          exact Or.inl (cut_step_of_fwdL hp hq hy₁ hdisj hex_y hf_y)
        · have hz_c : z ∈ LCtx.chans Γ₁' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₁, rfl⟩
          have hyz : y ≠ z := fun heq ↦ hy₁ (by simp [heq, hz_c])
          have hwz : w ≠ z := fun heq ↦ hw₁ (by simp [heq, hz_c])
          have hz_q : z ∉ q₀.freeChans := fun hm ↦ by
            have hch := (hq.mem_freeChans_iff z).mp hm
            simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
            exact hdisj.not_mem_right (by simp [hz_c]) (hch.resolve_left hyz.symm)
          exact Or.inr ⟨Multiset.mem_add.mpr (Or.inl hz₁),
            .cutL_swap hyz hwz hz_q hwp hwq hex_z⟩
  | @cutR y b p₀ q₀ E₀ act₀ hcy hcp _ ih =>
    generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hc₁ : (c, t) ∉ Γ₁ := fun hm ↦
        hcp (hp.mem_freeChans c (by
          rw [LCtx.chans_cons, Multiset.mem_cons]
          exact Or.inr (Multiset.mem_map.mpr ⟨(c, t), hm, rfl⟩)))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_add_right hΔ hc₁
      have hc₂' : c ∉ LCtx.chans ((y, b.dual) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun h' ↦ hcy h'.symm) (fun hm ↦ hcΓ (by simp [hm]))
      have hq' := hq
      rw [Multiset.cons_swap] at hq'
      rcases ih hq' hc₂' hact with ⟨μ, q', hst⟩ | ⟨hz_in, hex_z⟩
      · exact Or.inl ⟨μ, _, .cutR hst⟩
      · rw [Multiset.mem_cons] at hz_in
        rcases hz_in with hpair | hz₂
        · rcases Prod.mk.inj hpair with ⟨rfl, _⟩
          exact Or.inl (cut_step_of_fwdR hp hq hy₂ hdisj hex_z ⟨c, hne.symm, Or.symm hact⟩)
        · have hz_c : z ∈ LCtx.chans Γ₂' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₂, rfl⟩
          have hyz : y ≠ z := fun heq ↦ hy₂ (by simp [heq, hz_c])
          have hz_p : z ∉ p₀.freeChans := fun hm ↦ by
            have hch := (hp.mem_freeChans_iff z).mp hm
            simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
            exact hdisj.not_mem_right (hch.resolve_left hyz.symm) (by simp [hz_c])
          exact Or.inr ⟨Multiset.mem_add.mpr (Or.inr hz₂), .cutR hyz hz_p hex_z⟩
  | @cutR_swap y w b p₀ q₀ E₀ act₀ hyc hwc hcp hwp hwq _ ih =>
    generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hc₁ : (c, t) ∉ Γ₁ := fun hm ↦
        hcp (hp.mem_freeChans c (by
          rw [LCtx.chans_cons, Multiset.mem_cons]
          exact Or.inr (Multiset.mem_map.mpr ⟨(c, t), hm, rfl⟩)))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_add_right hΔ hc₁
      have hw₂ : w ∉ LCtx.chans ((c, t) ::ₘ Γ₂') := fun hm ↦
        hwq (hq.mem_freeChans w (by
          simp only [LCtx.chans_cons, Multiset.mem_cons] at hm ⊢; exact Or.inr hm))
      have hq' := hq.perm (Equiv.swap y w)
      rw [LCtx.mapChans_cons, Equiv.swap_apply_left, LCtx.mapChans_swap_of_not_mem hy₂ hw₂,
          Multiset.cons_swap] at hq'
      have hc₂' : c ∉ LCtx.chans ((w, b.dual) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun h' ↦ hwc h'.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rcases ih hq' hc₂' hact with ⟨μ, q', hst⟩ | ⟨hz_in, hex_z⟩
      · have hst' := step_perm (Equiv.swap y w) hst
        rw [Process.perm_comp, Equiv.swap_mul_self, Process.perm_one] at hst'
        exact Or.inl ⟨μ, _, .cutR hst'⟩
      · rw [Multiset.mem_cons] at hz_in
        rcases hz_in with hpair | hz₂
        · rcases Prod.mk.inj hpair with ⟨rfl, _⟩
          have hσc : Equiv.swap y z c = c := Equiv.swap_apply_of_ne_of_ne hyc.symm hwc.symm
          have hex_y := hex_z.perm (Equiv.swap y z)
          rw [Equiv.swap_apply_right, Process.perm_comp, Equiv.swap_mul_self,
              Process.perm_one] at hex_y
          have hf_y : IsFwdOn y (act₀.perm (Equiv.swap y z)) := by
            rcases hact with rfl | rfl
            · exact ⟨c, hyc.symm, Or.inr (by simp [hσc])⟩
            · exact ⟨c, hyc.symm, Or.inl (by simp [hσc])⟩
          exact Or.inl (cut_step_of_fwdR hp hq hy₂ hdisj hex_y hf_y)
        · have hz_c : z ∈ LCtx.chans Γ₂' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₂, rfl⟩
          have hyz : y ≠ z := fun heq ↦ hy₂ (by simp [heq, hz_c])
          have hwz : w ≠ z := fun heq ↦ hw₂ (by simp [heq, hz_c])
          have hz_p : z ∉ p₀.freeChans := fun hm ↦ by
            have hch := (hp.mem_freeChans_iff z).mp hm
            simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
            exact hdisj.not_mem_right (hch.resolve_left hyz.symm) (by simp [hz_c])
          exact Or.inr ⟨Multiset.mem_add.mpr (Or.inr hz₂),
            .cutR_swap hyz hwz hz_p hwp hwq hex_z⟩
  | @shareL m d p₀ q₀ E₀ act₀ hdc hcq _ ih =>
    generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
    have hsplit : ∀ {b₁ b₂ : SessTy} {Γ₁ Γ₂ : LCtx},
        (c, t) ::ₘ Γ = (d, b₁) ::ₘ (Γ₁ + Γ₂) →
        Typing ((d, b₂) ::ₘ Γ₁) p₀ → Typing ((d, b₁) ::ₘ Γ₂) q₀ →
        (b₂ = b₁ ∨ ∃ u, b₂ = .usage u ∨ b₂ = .usageL u) →
        (∃ u, b₂ = .usage u ∨ b₂ = .usageL u) →
        d ∉ Γ₁.chans → d ∉ Γ₂.chans → LCtx.Disjoint Γ₁ Γ₂ →
        (∃ μ p', Step (.share m d p₀ q₀) μ p') ∨
          ((z, t.dual) ∈ Γ ∧ ExtractLinear z (.share m d p₀ q₀) (.shareL m d q₀ :: E₀) act₀) := by
      intro b₁ b₂ Γ₁ Γ₂ hEq hp hq _ hb₂ hd₁ hd₂ hdisj
      have hc₂ : c ∉ Γ₂.chans := fun hm ↦ hcq (hq.mem_freeChans c (by simp [hm]))
      have hmem : (c, t) ∈ (d, b₁) ::ₘ (Γ₁ + Γ₂) := by rw [← hEq]; simp
      rw [Multiset.mem_cons] at hmem
      rcases hmem with hpair | hadd
      · cases hpair; exact absurd rfl hdc
      · rw [Multiset.mem_add] at hadd
        rcases hadd with hm₁ | hm₂
        · obtain ⟨Γ₁', rfl⟩ := Multiset.exists_cons_of_mem hm₁
          have hΓeq : Γ = (d, b₁) ::ₘ (Γ₁' + Γ₂) := by
            have h' : (c, t) ::ₘ Γ = (c, t) ::ₘ ((d, b₁) ::ₘ (Γ₁' + Γ₂)) := by
              rw [hEq, Multiset.cons_add, Multiset.cons_swap]
            exact Multiset.cons_inj_right _ |>.mp h'
          subst hΓeq
          have hc₁' : c ∉ LCtx.chans ((d, b₂) ::ₘ Γ₁') := by
            rw [LCtx.chans_cons, Multiset.mem_cons]
            exact fun h ↦ h.elim (fun h' ↦ hdc h'.symm) (fun hm ↦ hcΓ (by simp [hm]))
          rw [Multiset.cons_swap] at hp
          rcases ih hp hc₁' hact with ⟨μ, p', hst⟩ | ⟨hz_in, hex_z⟩
          · exact Or.inl ⟨μ, _, .shareL hst⟩
          · rw [Multiset.mem_cons] at hz_in
            rcases hz_in with hpair | hz₁
            · rcases Prod.mk.inj hpair with ⟨_, hty⟩
              rcases hb₂ with ⟨u, h | h⟩
              · exact absurd (hty.trans h) (hns.1 u)
              · exact absurd (hty.trans h) (hns.2.1 u)
            · have hz_c : z ∈ LCtx.chans Γ₁' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₁, rfl⟩
              have hdz : d ≠ z := fun heq ↦ hd₁ (by simp [heq, hz_c])
              have hz_q : z ∉ q₀.freeChans := fun hm ↦ by
                have hch := (hq.mem_freeChans_iff z).mp hm
                simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
                exact hdisj.not_mem_right (by simp [hz_c]) (hch.resolve_left hdz.symm)
              exact Or.inr ⟨Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hz₁)),
                .shareL hdz hz_q hex_z⟩
        · exact absurd (Multiset.mem_map.mpr ⟨(c, t), hm₂, rfl⟩) hc₂
    cases htyp with
    | @shareBoth Γ₁ Γ₂ _ b _ _ _ hp hq hd₁ hd₂ hdisj =>
      exact hsplit hΔ hp hq (Or.inl rfl) ⟨b.dual, Or.inl rfl⟩ hd₁ hd₂ hdisj
    | @shareLeft Γ₁ Γ₂ _ b _ _ _ hp hq hd₁ hd₂ hdisj =>
      have hc₂ : c ∉ Γ₂.chans := fun hm ↦ hcq (hq.mem_freeChans c (by simp [hm]))
      have hmem : (c, t) ∈ (d, b.dual.usageL) ::ₘ (Γ₁ + Γ₂) := by rw [← hΔ]; simp
      rw [Multiset.mem_cons] at hmem
      rcases hmem with hpair | hadd
      · cases hpair; exact absurd rfl hdc
      · rw [Multiset.mem_add] at hadd
        rcases hadd with hm₁ | hm₂
        · obtain ⟨Γ₁', rfl⟩ := Multiset.exists_cons_of_mem hm₁
          have hΓeq : Γ = (d, b.dual.usageL) ::ₘ (Γ₁' + Γ₂) := by
            have h' : (c, t) ::ₘ Γ = (c, t) ::ₘ ((d, b.dual.usageL) ::ₘ (Γ₁' + Γ₂)) := by
              rw [hΔ, Multiset.cons_add, Multiset.cons_swap]
            exact Multiset.cons_inj_right _ |>.mp h'
          subst hΓeq
          have hc₁' : c ∉ LCtx.chans ((d, b.dual.usageL) ::ₘ Γ₁') := by
            rw [LCtx.chans_cons, Multiset.mem_cons]
            exact fun h ↦ h.elim (fun h' ↦ hdc h'.symm) (fun hm ↦ hcΓ (by simp [hm]))
          rw [Multiset.cons_swap] at hp
          rcases ih hp hc₁' hact with ⟨μ, p', hst⟩ | ⟨hz_in, hex_z⟩
          · exact Or.inl ⟨μ, _, .shareL hst⟩
          · rw [Multiset.mem_cons] at hz_in
            rcases hz_in with hpair | hz₁
            · rcases Prod.mk.inj hpair with ⟨_, hty⟩
              exact absurd hty (hns.2.1 b.dual)
            · have hz_c : z ∈ LCtx.chans Γ₁' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₁, rfl⟩
              have hdz : d ≠ z := fun heq ↦ hd₁ (by simp [heq, hz_c])
              have hz_q : z ∉ q₀.freeChans := fun hm ↦ by
                have hch := (hq.mem_freeChans_iff z).mp hm
                simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
                exact hdisj.not_mem_right (by simp [hz_c]) (hch.resolve_left hdz.symm)
              exact Or.inr ⟨Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hz₁)),
                .shareL hdz hz_q hex_z⟩
        · exact absurd (Multiset.mem_map.mpr ⟨(c, t), hm₂, rfl⟩) hc₂
    | @shareRight Γ₁ Γ₂ _ b _ _ _ hp hq hd₁ hd₂ hdisj =>
      exact hsplit hΔ hp hq (Or.inr ⟨b.dual, Or.inl rfl⟩) ⟨b.dual, Or.inl rfl⟩ hd₁ hd₂ hdisj
  | @shareR m d p₀ q₀ E₀ act₀ hdc hcp _ ih =>
    generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @shareBoth Γ₁ Γ₂ _ b _ _ _ hp hq hd₁ hd₂ hdisj =>
      have hc₁ : c ∉ Γ₁.chans := fun hm ↦ hcp (hp.mem_freeChans c (by simp [hm]))
      have hmem : (c, t) ∈ (d, b.dual.usage) ::ₘ (Γ₁ + Γ₂) := by rw [← hΔ]; simp
      rw [Multiset.mem_cons] at hmem
      rcases hmem with hpair | hadd
      · cases hpair; exact absurd rfl hdc
      · rw [Multiset.mem_add] at hadd
        rcases hadd with hm₁ | hm₂
        · exact absurd (Multiset.mem_map.mpr ⟨(c, t), hm₁, rfl⟩) hc₁
        · obtain ⟨Γ₂', rfl⟩ := Multiset.exists_cons_of_mem hm₂
          have hΓeq : Γ = (d, b.dual.usage) ::ₘ (Γ₁ + Γ₂') := by
            have h' : (c, t) ::ₘ Γ = (c, t) ::ₘ ((d, b.dual.usage) ::ₘ (Γ₁ + Γ₂')) := by
              rw [hΔ, Multiset.add_cons, Multiset.cons_swap]
            exact Multiset.cons_inj_right _ |>.mp h'
          subst hΓeq
          have hc₂' : c ∉ LCtx.chans ((d, b.dual.usage) ::ₘ Γ₂') := by
            rw [LCtx.chans_cons, Multiset.mem_cons]
            exact fun h ↦ h.elim (fun h' ↦ hdc h'.symm) (fun hm ↦ hcΓ (by simp [hm]))
          rw [Multiset.cons_swap] at hq
          rcases ih hq hc₂' hact with ⟨μ, q', hst⟩ | ⟨hz_in, hex_z⟩
          · exact Or.inl ⟨μ, _, .shareR hst⟩
          · rw [Multiset.mem_cons] at hz_in
            rcases hz_in with hpair | hz₂
            · rcases Prod.mk.inj hpair with ⟨_, hty⟩
              exact absurd hty (hns.1 b.dual)
            · have hz_c : z ∈ LCtx.chans Γ₂' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₂, rfl⟩
              have hdz : d ≠ z := fun heq ↦ hd₂ (by simp [heq, hz_c])
              have hz_p : z ∉ p₀.freeChans := fun hm ↦ by
                have hch := (hp.mem_freeChans_iff z).mp hm
                simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
                exact hdisj.not_mem_right (hch.resolve_left hdz.symm) (by simp [hz_c])
              exact Or.inr ⟨Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hz₂)),
                .shareR hdz hz_p hex_z⟩
    | @shareLeft Γ₁ Γ₂ _ b _ _ _ hp hq hd₁ hd₂ hdisj =>
      have hc₁ : c ∉ Γ₁.chans := fun hm ↦ hcp (hp.mem_freeChans c (by simp [hm]))
      have hmem : (c, t) ∈ (d, b.dual.usageL) ::ₘ (Γ₁ + Γ₂) := by rw [← hΔ]; simp
      rw [Multiset.mem_cons] at hmem
      rcases hmem with hpair | hadd
      · cases hpair; exact absurd rfl hdc
      · rw [Multiset.mem_add] at hadd
        rcases hadd with hm₁ | hm₂
        · exact absurd (Multiset.mem_map.mpr ⟨(c, t), hm₁, rfl⟩) hc₁
        · obtain ⟨Γ₂', rfl⟩ := Multiset.exists_cons_of_mem hm₂
          have hΓeq : Γ = (d, b.dual.usageL) ::ₘ (Γ₁ + Γ₂') := by
            have h' : (c, t) ::ₘ Γ = (c, t) ::ₘ ((d, b.dual.usageL) ::ₘ (Γ₁ + Γ₂')) := by
              rw [hΔ, Multiset.add_cons, Multiset.cons_swap]
            exact Multiset.cons_inj_right _ |>.mp h'
          subst hΓeq
          have hc₂' : c ∉ LCtx.chans ((d, b.dual.usage) ::ₘ Γ₂') := by
            rw [LCtx.chans_cons, Multiset.mem_cons]
            exact fun h ↦ h.elim (fun h' ↦ hdc h'.symm) (fun hm ↦ hcΓ (by simp [hm]))
          rw [Multiset.cons_swap] at hq
          rcases ih hq hc₂' hact with ⟨μ, q', hst⟩ | ⟨hz_in, hex_z⟩
          · exact Or.inl ⟨μ, _, .shareR hst⟩
          · rw [Multiset.mem_cons] at hz_in
            rcases hz_in with hpair | hz₂
            · rcases Prod.mk.inj hpair with ⟨_, hty⟩
              exact absurd hty (hns.1 b.dual)
            · have hz_c : z ∈ LCtx.chans Γ₂' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₂, rfl⟩
              have hdz : d ≠ z := fun heq ↦ hd₂ (by simp [heq, hz_c])
              have hz_p : z ∉ p₀.freeChans := fun hm ↦ by
                have hch := (hp.mem_freeChans_iff z).mp hm
                simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
                exact hdisj.not_mem_right (hch.resolve_left hdz.symm) (by simp [hz_c])
              exact Or.inr ⟨Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hz₂)),
                .shareR hdz hz_p hex_z⟩
    | @shareRight Γ₁ Γ₂ _ b _ _ _ hp hq hd₁ hd₂ hdisj =>
      have hc₁ : c ∉ Γ₁.chans := fun hm ↦ hcp (hp.mem_freeChans c (by simp [hm]))
      have hmem : (c, t) ∈ (d, b.dual.usageL) ::ₘ (Γ₁ + Γ₂) := by rw [← hΔ]; simp
      rw [Multiset.mem_cons] at hmem
      rcases hmem with hpair | hadd
      · cases hpair; exact absurd rfl hdc
      · rw [Multiset.mem_add] at hadd
        rcases hadd with hm₁ | hm₂
        · exact absurd (Multiset.mem_map.mpr ⟨(c, t), hm₁, rfl⟩) hc₁
        · obtain ⟨Γ₂', rfl⟩ := Multiset.exists_cons_of_mem hm₂
          have hΓeq : Γ = (d, b.dual.usageL) ::ₘ (Γ₁ + Γ₂') := by
            have h' : (c, t) ::ₘ Γ = (c, t) ::ₘ ((d, b.dual.usageL) ::ₘ (Γ₁ + Γ₂')) := by
              rw [hΔ, Multiset.add_cons, Multiset.cons_swap]
            exact Multiset.cons_inj_right _ |>.mp h'
          subst hΓeq
          have hc₂' : c ∉ LCtx.chans ((d, b.dual.usageL) ::ₘ Γ₂') := by
            rw [LCtx.chans_cons, Multiset.mem_cons]
            exact fun h ↦ h.elim (fun h' ↦ hdc h'.symm) (fun hm ↦ hcΓ (by simp [hm]))
          rw [Multiset.cons_swap] at hq
          rcases ih hq hc₂' hact with ⟨μ, q', hst⟩ | ⟨hz_in, hex_z⟩
          · exact Or.inl ⟨μ, _, .shareR hst⟩
          · rw [Multiset.mem_cons] at hz_in
            rcases hz_in with hpair | hz₂
            · rcases Prod.mk.inj hpair with ⟨_, hty⟩
              exact absurd hty (hns.2.1 b.dual)
            · have hz_c : z ∈ LCtx.chans Γ₂' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₂, rfl⟩
              have hdz : d ≠ z := fun heq ↦ hd₂ (by simp [heq, hz_c])
              have hz_p : z ∉ p₀.freeChans := fun hm ↦ by
                have hch := (hp.mem_freeChans_iff z).mp hm
                simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
                exact hdisj.not_mem_right (hch.resolve_left hdz.symm) (by simp [hz_c])
              exact Or.inr ⟨Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hz₂)),
                .shareR hdz hz_p hex_z⟩
  | @shareExpL d p₀ q₀ E₀ act₀ hdc hcq _ ih =>
    generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @shareExp Γ₁ Γ₂ _ b _ _ hp hq hd₁ hd₂ hdisj =>
      have hc₂ : c ∉ Γ₂.chans := fun hm ↦ hcq (hq.mem_freeChans c (by simp [hm]))
      have hmem : (c, t) ∈ (d, b.quest) ::ₘ (Γ₁ + Γ₂) := by rw [← hΔ]; simp
      rw [Multiset.mem_cons] at hmem
      rcases hmem with hpair | hadd
      · cases hpair; exact absurd rfl hdc
      · rw [Multiset.mem_add] at hadd
        rcases hadd with hm₁ | hm₂
        · obtain ⟨Γ₁', rfl⟩ := Multiset.exists_cons_of_mem hm₁
          have hΓeq : Γ = (d, b.quest) ::ₘ (Γ₁' + Γ₂) := by
            have h' : (c, t) ::ₘ Γ = (c, t) ::ₘ ((d, b.quest) ::ₘ (Γ₁' + Γ₂)) := by
              rw [hΔ, Multiset.cons_add, Multiset.cons_swap]
            exact Multiset.cons_inj_right _ |>.mp h'
          subst hΓeq
          have hc₁' : c ∉ LCtx.chans ((d, b.quest) ::ₘ Γ₁') := by
            rw [LCtx.chans_cons, Multiset.mem_cons]
            exact fun h ↦ h.elim (fun h' ↦ hdc h'.symm) (fun hm ↦ hcΓ (by simp [hm]))
          rw [Multiset.cons_swap] at hp
          rcases ih hp hc₁' hact with ⟨μ, p', hst⟩ | ⟨hz_in, hex_z⟩
          · exact Or.inl ⟨μ, _, .shareExpL hst⟩
          · rw [Multiset.mem_cons] at hz_in
            rcases hz_in with hpair | hz₁
            · rcases Prod.mk.inj hpair with ⟨_, hty⟩
              exact absurd hty (hns.2.2 b)
            · have hz_c : z ∈ LCtx.chans Γ₁' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₁, rfl⟩
              have hdz : d ≠ z := fun heq ↦ hd₁ (by simp [heq, hz_c])
              have hz_q : z ∉ q₀.freeChans := fun hm ↦ by
                have hch := (hq.mem_freeChans_iff z).mp hm
                simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
                exact hdisj.not_mem_right (by simp [hz_c]) (hch.resolve_left hdz.symm)
              exact Or.inr ⟨Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hz₁)),
                .shareExpL hdz hz_q hex_z⟩
        · exact absurd (Multiset.mem_map.mpr ⟨(c, t), hm₂, rfl⟩) hc₂
  | @shareExpR d p₀ q₀ E₀ act₀ hdc hcp _ ih =>
    generalize hΔ : ((c, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @shareExp Γ₁ Γ₂ _ b _ _ hp hq hd₁ hd₂ hdisj =>
      have hc₁ : c ∉ Γ₁.chans := fun hm ↦ hcp (hp.mem_freeChans c (by simp [hm]))
      have hmem : (c, t) ∈ (d, b.quest) ::ₘ (Γ₁ + Γ₂) := by rw [← hΔ]; simp
      rw [Multiset.mem_cons] at hmem
      rcases hmem with hpair | hadd
      · cases hpair; exact absurd rfl hdc
      · rw [Multiset.mem_add] at hadd
        rcases hadd with hm₁ | hm₂
        · exact absurd (Multiset.mem_map.mpr ⟨(c, t), hm₁, rfl⟩) hc₁
        · obtain ⟨Γ₂', rfl⟩ := Multiset.exists_cons_of_mem hm₂
          have hΓeq : Γ = (d, b.quest) ::ₘ (Γ₁ + Γ₂') := by
            have h' : (c, t) ::ₘ Γ = (c, t) ::ₘ ((d, b.quest) ::ₘ (Γ₁ + Γ₂')) := by
              rw [hΔ, Multiset.add_cons, Multiset.cons_swap]
            exact Multiset.cons_inj_right _ |>.mp h'
          subst hΓeq
          have hc₂' : c ∉ LCtx.chans ((d, b.quest) ::ₘ Γ₂') := by
            rw [LCtx.chans_cons, Multiset.mem_cons]
            exact fun h ↦ h.elim (fun h' ↦ hdc h'.symm) (fun hm ↦ hcΓ (by simp [hm]))
          rw [Multiset.cons_swap] at hq
          rcases ih hq hc₂' hact with ⟨μ, q', hst⟩ | ⟨hz_in, hex_z⟩
          · exact Or.inl ⟨μ, _, .shareExpR hst⟩
          · rw [Multiset.mem_cons] at hz_in
            rcases hz_in with hpair | hz₂
            · rcases Prod.mk.inj hpair with ⟨_, hty⟩
              exact absurd hty (hns.2.2 b)
            · have hz_c : z ∈ LCtx.chans Γ₂' := Multiset.mem_map.mpr ⟨(z, t.dual), hz₂, rfl⟩
              have hdz : d ≠ z := fun heq ↦ hd₂ (by simp [heq, hz_c])
              have hz_p : z ∉ p₀.freeChans := fun hm ↦ by
                have hch := (hp.mem_freeChans_iff z).mp hm
                simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
                exact hdisj.not_mem_right (hch.resolve_left hdz.symm) (by simp [hz_c])
              exact Or.inr ⟨Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hz₂)),
                .shareExpR hdz hz_p hex_z⟩

/-- Pairing two dual head actions on `(x, a)` and `(x, a.dual)` always yields a `Step`
for `cut x a p q`. -/
private theorem cut_step_of_dual_ready {x : Chan} {a : SessTy} {Γ₁ Γ₂ : LCtx} {p q : Process}
    (hp : Typing ((x, a) ::ₘ Γ₁) p) (hq : Typing ((x, a.dual) ::ₘ Γ₂) q)
    (hx₁ : x ∉ Γ₁.chans) (hx₂ : x ∉ Γ₂.chans) (hdisj : LCtx.Disjoint Γ₁ Γ₂)
    (hr₁ : ReadyOn x a p) (hr₂ : ReadyOn x a.dual q) :
    ∃ μ r, Step (.cut x a p q) μ r := by
  have hpair : ∀ {a' : SessTy} {p' q' : Process} {E₁ E₂ : LinearCtx} {act₁ act₂ : Process},
      (∀ u : SessTy, a' ≠ .usage u.dual ∧ a' ≠ .usageL u.dual) →
      ExtractLinear x p' E₁ act₁ → ExtractLinear x q' E₂ act₂ →
      (∀ u ∈ LinearCtx.spineCuts E₁, u ∉ q'.freeChans) →
      (∀ u ∈ LinearCtx.spineCuts E₂, u ∉ act₁.freeChans) →
      IsHeadAction x a' act₁ → IsHeadAction x a'.dual act₂ →
      ∃ μ r, Step (.cut x a' p' q') μ r := by
    intro a' p' q' E₁ E₂ act₁ act₂ hnu hex₁ hex₂ hsp₁ hsp₂ hh₁ hh₂
    cases hh₁ with
    | close =>
      cases hh₂ with
      | wait q₀ =>
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ .closeWait⟩
    | wait q₀ =>
      cases hh₂ with
      | close =>
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ (.symm .closeWait)⟩
    | valInt e =>
      cases hh₂ with
      | letInt v q₀ =>
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ .valInt⟩
    | letInt v q₀ =>
      cases hh₂ with
      | valInt e =>
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ (.symm .valInt)⟩
    | valStr e =>
      cases hh₂ with
      | letStr v q₀ =>
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ .valStr⟩
    | letStr v q₀ =>
      cases hh₂ with
      | valStr e =>
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ (.symm .valStr)⟩
    | @send a₁ b₁ y p₁ p₂ =>
      cases hh₂ with
      | recv z q₀ =>
        let w := freshChan ({x, y, z} ∪ p₁.freeChans ∪ q₀.freeChans)
        have hw : w ∉ {x, y, z} ∪ p₁.freeChans ∪ q₀.freeChans := freshChan_not_mem _
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂
          (.sendRecv (w := w) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))
            (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h])))⟩
    | @recv a₁ b₁ z q₀ =>
      cases hh₂ with
      | send y p₁ p₂ =>
        let w := freshChan ({x, y, z} ∪ p₁.freeChans ∪ q₀.freeChans)
        have hw : w ∉ {x, y, z} ∪ p₁.freeChans ∪ q₀.freeChans := freshChan_not_mem _
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂
          (.symm (.sendRecv (w := w) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))
            (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))))⟩
    | @select bs lbl a₀ p₀ hlook =>
      cases hh₂ with
      | @offer _ ps hkeys =>
        have hlook_d : (SessTy.dual.dualBranches bs).lookup lbl = some a₀.dual := by
          rw [SessTy.dualBranches_eq_map, lookup_map_snd, hlook]; rfl
        obtain ⟨q₀, hqlook⟩ := lookup_exists_of_map_fst hkeys hlook_d
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ (.selectOffer hlook hqlook)⟩
    | @offer bs ps hkeys =>
      cases hh₂ with
      | @select _ lbl a₀ p₀ hlook =>
        have hlook_d : bs.lookup lbl = some a₀.dual := by
          have h1 : (SessTy.dual.dualBranches (SessTy.dual.dualBranches bs)).lookup lbl =
              some a₀.dual := by
            rw [SessTy.dualBranches_eq_map, lookup_map_snd, hlook]; rfl
          have hinv : SessTy.dual.dualBranches (SessTy.dual.dualBranches bs) = bs := by
            simp [Function.comp_def]
          rwa [hinv] at h1
        obtain ⟨q₀, hqlook⟩ := lookup_exists_of_map_fst hkeys hlook_d
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ (.symm (.selectOffer hlook hqlook))⟩
    | affine env p₀ =>
      cases hh₂ with
      | use q₀ => exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ .affineUse⟩
      | discard => exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ .affineDiscard⟩
    | use q₀ =>
      cases hh₂ with
      | affine env p₀ => exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ (.symm .affineUse)⟩
    | discard =>
      cases hh₂ with
      | affine env p₀ =>
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ (.symm .affineDiscard)⟩
    | @cell a₁ y C hdisp =>
      generalize hT : (SessTy.state a₁).dual = T at hh₂
      cases hh₂ with
      | @take a₂ z Q _ =>
        let w := freshChan ({x, y, z} ∪ C.freeChans ∪ Q.freeChans)
        have hw : w ∉ {x, y, z} ∪ C.freeChans ∪ Q.freeChans := freshChan_not_mem _
        exact ⟨.tau, _, .cutCellTakeL hex₁ (.base hex₂) hsp₁ hsp₂ (w := w)
          (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))
          (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))⟩
      | drop _ =>
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ (.cellDrop hdisp)⟩
      | _ => simp at hT
    | @take a₁ _ _ _ =>
      exact absurd rfl (hnu a₁).1
    | @drop a₁ hdisp =>
      have hd : (SessTy.usage a₁.dual).dual = .state a₁ := by simp
      rw [hd] at hh₂
      cases hh₂ with
      | cell y C _ =>
        have hdisp' : a₁.dual.dual.IsDisposable := by simpa [SessTy.dual_involutive] using hdisp
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ (.symm (.cellDrop hdisp'))⟩
    | @empty a₁ hdisp =>
      generalize hT : (SessTy.stateL a₁).dual = T at hh₂
      cases hh₂ with
      | put y C Q _ =>
        exact ⟨.tau, _, .cutCellPutL hex₁ (.base hex₂) hsp₁ hsp₂⟩
      | _ => simp at hT
    | @put a₁ _ _ _ _ =>
      exact absurd rfl (hnu a₁).2
    | bang y p₀ =>
      cases hh₂ with
      | call z q₀ =>
        let w := freshChan ({x, y, z} ∪ p₀.freeChans ∪ q₀.freeChans)
        have hw : w ∉ {x, y, z} ∪ p₀.freeChans ∪ q₀.freeChans := freshChan_not_mem _
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂
          (.bangCall (w := w) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))
            (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h])))⟩
      | weaken q₀ => exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ .bangWeaken⟩
      | shareExp q₁ q₂ => exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ .bangShare⟩
    | call z q₀ =>
      cases hh₂ with
      | bang y p₀ =>
        let w := freshChan ({x, y, z} ∪ p₀.freeChans ∪ q₀.freeChans)
        have hw : w ∉ {x, y, z} ∪ p₀.freeChans ∪ q₀.freeChans := freshChan_not_mem _
        exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂
          (.symm (.bangCall (w := w) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))
            (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))))⟩
    | weaken q₀ =>
      cases hh₂ with
      | bang y p₀ => exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ (.symm .bangWeaken)⟩
    | shareExp q₁ q₂ =>
      cases hh₂ with
      | bang y p₀ => exact ⟨.tau, _, .cutPrincipal hex₁ hex₂ hsp₁ hsp₂ (.symm .bangShare)⟩
  cases hr₁ with
  | fwd hex₁ hf₁ => exact cut_step_of_fwdL hp hq hx₁ hdisj hex₁ hf₁
  | head hex₁ hh₁ =>
    generalize hTd : a.dual = Td at hr₂
    cases hr₂ with
    | fwd hex₂ hf₂ =>
      subst hTd
      exact cut_step_of_fwdR hp hq hx₂ hdisj hex₂ hf₂
    | head hex₂ hh₂ =>
      subst hTd
      by_cases hu : (∃ u, a = .usage u) ∨ (∃ u, a = .usageL u)
      · rcases hu with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · generalize hTu : SessTy.usage b = Tu at hh₁
          cases hh₁ with
          | @take a₁ z Q _ =>
            injection hTu with hbu
            subst hbu
            obtain ⟨E₂'', act₂'', hex₂'', hh₂'', hsp₂''⟩ :=
              ExtractLinear.freshen_aux _ rfl hex₂ (IsHeadAction x (SessTy.usage a₁.dual).dual) hh₂
                (fun σ _ hσ h ↦ h.perm hσ) p.freeChans
            have hd : (SessTy.usage a₁.dual).dual = .state a₁ := by simp
            rw [hd] at hh₂''
            cases hh₂'' with
            | cell y C _ =>
              obtain ⟨E₁'', act₁'', hex₁'', ht₁'', hsp₁''⟩ :=
                ExtractLinear.freshen_aux _ rfl hex₁ (IsTakeOn x) ⟨z, Q, rfl⟩
                  (fun σ _ hσ h ↦ h.perm hσ) (Process.cell x y C).freeChans
              rcases ht₁'' with ⟨z', Q', rfl⟩
              let w := freshChan ({x, y, z'} ∪ C.freeChans ∪ Q'.freeChans)
              have hw : w ∉ {x, y, z'} ∪ C.freeChans ∪ Q'.freeChans := freshChan_not_mem _
              exact ⟨.tau, _, .cutCellTakeR (.base hex₁'') hex₂'' hsp₂'' hsp₁'' (w := w)
                (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))
                (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))⟩
          | @drop a₁ hdisp =>
            injection hTu with hbu
            subst hbu
            obtain ⟨E₁', act₁', hex₁', hh₁', hsp₁'⟩ :=
              ExtractLinear.freshen_aux _ rfl hex₁ (fun r ↦ r = .drop x) rfl
                (fun σ _ hσ h ↦ by subst h; simp [hσ]) q.freeChans
            subst hh₁'
            obtain ⟨E₂', act₂', hex₂', hh₂', hsp₂'⟩ :=
              ExtractLinear.freshen_aux _ rfl hex₂ (IsHeadAction x (SessTy.usage a₁.dual).dual) hh₂
                (fun σ _ hσ h ↦ h.perm hσ) ((Process.drop x).freeChans ∪ p.freeChans)
            have hd : (SessTy.usage a₁.dual).dual = .state a₁ := by simp
            rw [hd] at hh₂'
            cases hh₂' with
            | cell y C _ =>
              have hdisp' : a₁.dual.dual.IsDisposable := by
                simpa [SessTy.dual_involutive] using hdisp
              exact ⟨.tau, _, .cutPrincipal hex₁' hex₂' hsp₁'
                (fun u hu hm ↦ hsp₂' u hu (Finset.mem_union_left _ hm))
                (.symm (.cellDrop hdisp'))⟩
          | _ => simp at hTu
        · generalize hTu : SessTy.usageL b = Tu at hh₁
          cases hh₁ with
          | @put a₁ y C Q _ =>
            injection hTu with hbu
            subst hbu
            obtain ⟨E₂'', act₂'', hex₂'', hh₂'', hsp₂''⟩ :=
              ExtractLinear.freshen_aux _ rfl hex₂ (IsHeadAction x (SessTy.usageL a₁.dual).dual) hh₂
                (fun σ _ hσ h ↦ h.perm hσ) p.freeChans
            have hd : (SessTy.usageL a₁.dual).dual = .stateL a₁ := by simp
            rw [hd] at hh₂''
            cases hh₂'' with
            | empty _ =>
              obtain ⟨E₁'', act₁'', hex₁'', hp₁'', hsp₁''⟩ :=
                ExtractLinear.freshen_aux _ rfl hex₁ (IsPutOn x) ⟨y, C, Q, rfl⟩
                  (fun σ _ hσ h ↦ h.perm hσ) (Process.empty x).freeChans
              rcases hp₁'' with ⟨y', C', Q', rfl⟩
              exact ⟨.tau, _, .cutCellPutR (.base hex₁'') hex₂'' hsp₂'' hsp₁''⟩
          | _ => simp at hTu
      · obtain ⟨E₁', act₁', hex₁', hh₁', hsp₁'⟩ :=
          ExtractLinear.freshen_aux _ rfl hex₁ (IsHeadAction x a) hh₁
            (fun σ _ hσ h ↦ h.perm hσ) q.freeChans
        obtain ⟨E₂', act₂', hex₂', hh₂', hsp₂'⟩ :=
          ExtractLinear.freshen_aux _ rfl hex₂ (IsHeadAction x a.dual) hh₂
            (fun σ _ hσ h ↦ h.perm hσ) (act₁'.freeChans ∪ p.freeChans)
        exact hpair (fun u ↦ ⟨fun h ↦ hu (Or.inl ⟨u.dual, h⟩), fun h ↦ hu (Or.inr ⟨u.dual, h⟩)⟩)
          hex₁' hex₂' hsp₁' (fun u hu hm ↦ hsp₂' u hu (Finset.mem_union_left _ hm)) hh₁' hh₂'
    | @takeShare b _ E₂ S₂ act₂ hdisp hex₂ ht₂ =>
      have ha : a = .state b := by
        have h1 : a.dual = (SessTy.state b).dual := by simpa using hTd
        exact SessTy.dual_injective h1
      subst ha
      obtain ⟨E₁', act₁', hex₁', hh₁', hsp₁'⟩ :=
        ExtractLinear.freshen_aux _ rfl hex₁ (IsHeadAction x (.state b)) hh₁
          (fun σ _ hσ h ↦ h.perm hσ) q.freeChans
      cases hh₁' with
      | cell y C _ =>
        obtain ⟨E₂', S₂', act₂', hex₂', ht₂', hsp₂'⟩ :=
          ExtractShare.freshen_aux _ rfl hex₂ (IsTakeOn x) ht₂
            (fun σ _ hσ h ↦ h.perm hσ) (Process.cell x y C).freeChans
        rcases ht₂' with ⟨z, Q, rfl⟩
        let w := freshChan ({x, y, z} ∪ C.freeChans ∪ Q.freeChans)
        have hw : w ∉ {x, y, z} ∪ C.freeChans ∪ Q.freeChans := freshChan_not_mem _
        exact ⟨.tau, _, .cutCellTakeL hex₁' hex₂' hsp₁' hsp₂' (w := w)
          (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))
          (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))⟩
    | @putShare b _ E₂ S₂ act₂ hdisp hex₂ hp₂ =>
      have ha : a = .stateL b := by
        have h1 : a.dual = (SessTy.stateL b).dual := by simpa using hTd
        exact SessTy.dual_injective h1
      subst ha
      obtain ⟨E₁', act₁', hex₁', hh₁', hsp₁'⟩ :=
        ExtractLinear.freshen_aux _ rfl hex₁ (IsHeadAction x (.stateL b)) hh₁
          (fun σ _ hσ h ↦ h.perm hσ) q.freeChans
      cases hh₁' with
      | empty _ =>
        obtain ⟨E₂', S₂', act₂', hex₂', hp₂', hsp₂'⟩ :=
          ExtractShare.freshen_aux _ rfl hex₂ (IsPutOn x) hp₂
            (fun σ _ hσ h ↦ h.perm hσ) (Process.empty x).freeChans
        rcases hp₂' with ⟨y, C, Q, rfl⟩
        exact ⟨.tau, _, .cutCellPutL hex₁' hex₂' hsp₁' hsp₂'⟩
  | @takeShare b _ E₁ S₁ act₁ hdisp hex₁ ht₁ =>
    have hd : (SessTy.usage b.dual).dual = .state b := by simp
    rw [hd] at hr₂
    cases hr₂ with
    | fwd hex₂ hf₂ => exact cut_step_of_fwdR hp hq hx₂ hdisj hex₂ hf₂
    | head hex₂ hh₂ =>
      obtain ⟨E₂', act₂', hex₂', hh₂', hsp₂'⟩ :=
        ExtractLinear.freshen_aux _ rfl hex₂ (IsHeadAction x (.state b)) hh₂
          (fun σ _ hσ h ↦ h.perm hσ) p.freeChans
      cases hh₂' with
      | cell y C _ =>
        obtain ⟨E₁', S₁', act₁', hex₁', ht₁', hsp₁'⟩ :=
          ExtractShare.freshen_aux _ rfl hex₁ (IsTakeOn x) ht₁
            (fun σ _ hσ h ↦ h.perm hσ) (Process.cell x y C).freeChans
        rcases ht₁' with ⟨z, Q, rfl⟩
        let w := freshChan ({x, y, z} ∪ C.freeChans ∪ Q.freeChans)
        have hw : w ∉ {x, y, z} ∪ C.freeChans ∪ Q.freeChans := freshChan_not_mem _
        exact ⟨.tau, _, .cutCellTakeR hex₁' hex₂' hsp₂' hsp₁' (w := w)
          (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))
          (fun h ↦ hw (by simp [h])) (fun h ↦ hw (by simp [h]))⟩
  | @putShare b _ E₁ S₁ act₁ hdisp hex₁ hp₁ =>
    have hd : (SessTy.usageL b.dual).dual = .stateL b := by simp
    rw [hd] at hr₂
    cases hr₂ with
    | fwd hex₂ hf₂ => exact cut_step_of_fwdR hp hq hx₂ hdisj hex₂ hf₂
    | head hex₂ hh₂ =>
      obtain ⟨E₂', act₂', hex₂', hh₂', hsp₂'⟩ :=
        ExtractLinear.freshen_aux _ rfl hex₂ (IsHeadAction x (.stateL b)) hh₂
          (fun σ _ hσ h ↦ h.perm hσ) p.freeChans
      cases hh₂' with
      | empty _ =>
        obtain ⟨E₁', S₁', act₁', hex₁', hp₁', hsp₁'⟩ :=
          ExtractShare.freshen_aux _ rfl hex₁ (IsPutOn x) hp₁
            (fun σ _ hσ h ↦ h.perm hσ) (Process.empty x).freeChans
        rcases hp₁' with ⟨y, C, Q, rfl⟩
        exact ⟨.tau, _, .cutCellPutR hex₁' hex₂' hsp₂' hsp₁'⟩

private theorem typing_zero_cons_false {x : Chan} {a : SessTy} {Γ : LCtx}
    (h : Typing ((x, a) ::ₘ Γ) .zero) : False := by
  generalize hΔ : ((x, a) ::ₘ Γ : LCtx) = Δ at h
  cases h
  exact Multiset.cons_ne_zero hΔ

/-- **Canonical Active-Channel Progress Lemma**:
Every well-typed CLASS process `Γ ⊢ P` is either `Process.zero`, can take a `Step`, or is ready
to interact on some free channel `(x, a) ∈ Γ`. -/
private theorem progress_or_ready {Γ : LCtx} {p : Process} (h : Typing Γ p) :
    p = .zero ∨ (∃ μ q, Step p μ q) ∨ (∃ x a, (x, a) ∈ Γ ∧ ReadyOn x a p) := by
  induction h with
  | zero => exact Or.inl rfl
  | @par Γ₁ Γ₂ p q hp hq hdisj ihp ihq =>
    rcases ihp with rfl | ⟨μ, p', hst⟩ | ⟨x, a, hmem, hr⟩
    · exact Or.inr (Or.inl ⟨.tau, q, .parZeroL q⟩)
    · exact Or.inr (Or.inl ⟨μ, _, .parL hst⟩)
    · have hxq : x ∉ q.freeChans := fun hm ↦
        hdisj.not_mem_right (Multiset.mem_map.mpr ⟨(x, a), hmem, rfl⟩)
          ((hq.mem_freeChans_iff x).mp hm)
      exact Or.inr (Or.inr ⟨x, a, Multiset.mem_add.mpr (Or.inl hmem), hr.wrapParL hxq⟩)
  | @cut Γ₁ Γ₂ x a p q hp hq hx₁ hx₂ hdisj ihp ihq =>
    rcases ihp with rfl | ⟨μ, p', hst⟩ | ⟨u, b, hmem₁, hr₁⟩
    · exact (typing_zero_cons_false hp).elim
    · exact Or.inr (Or.inl ⟨μ, _, .cutL hst⟩)
    · rw [Multiset.mem_cons] at hmem₁
      rcases hmem₁ with hpair | hmem₁'
      · cases hpair
        rcases ihq with rfl | ⟨μ, q', hst⟩ | ⟨v, c, hmem₂, hr₂⟩
        · exact (typing_zero_cons_false hq).elim
        · exact Or.inr (Or.inl ⟨μ, _, .cutR hst⟩)
        · rw [Multiset.mem_cons] at hmem₂
          rcases hmem₂ with hpair₂ | hmem₂'
          · cases hpair₂
            exact Or.inr (Or.inl (cut_step_of_dual_ready hp hq hx₁ hx₂ hdisj hr₁ hr₂))
          · have hv_ch : v ∈ Γ₂.chans := Multiset.mem_map.mpr ⟨(v, c), hmem₂', rfl⟩
            have hxv : x ≠ v := fun heq ↦ hx₂ (heq ▸ hv_ch)
            have hvp : v ∉ p.freeChans := fun hm ↦ by
              have hch := (hp.mem_freeChans_iff v).mp hm
              simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
              exact hdisj.not_mem_right (hch.resolve_left hxv.symm) hv_ch
            exact Or.inr (Or.inr ⟨v, c, Multiset.mem_add.mpr (Or.inr hmem₂'),
              hr₂.wrapCutR hxv hvp⟩)
      · have hu_ch : u ∈ Γ₁.chans := Multiset.mem_map.mpr ⟨(u, b), hmem₁', rfl⟩
        have hxu : x ≠ u := fun heq ↦ hx₁ (heq ▸ hu_ch)
        have huq : u ∉ q.freeChans := fun hm ↦ by
          have hch := (hq.mem_freeChans_iff u).mp hm
          simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
          exact hdisj.not_mem_right hu_ch (hch.resolve_left hxu.symm)
        exact Or.inr (Or.inr ⟨u, b, Multiset.mem_add.mpr (Or.inl hmem₁'),
          hr₁.wrapCutL hxu huq⟩)
  | @fwd x y a hne =>
    exact Or.inr (Or.inr ⟨x, a, by simp, .fwd (.hole _) ⟨y, hne.symm, Or.inl rfl⟩⟩)
  | @println _ msg p _ _ =>
    exact Or.inr (Or.inl ⟨.print msg.eval, p, .println msg p⟩)
  | @close x =>
    exact Or.inr (Or.inr ⟨x, .close, by simp, .head (.hole _) .close⟩)
  | @wait _ x q _ _ _ =>
    exact Or.inr (Or.inr ⟨x, .wait, by simp, .head (.hole _) (.wait q)⟩)
  | @valInt x e =>
    exact Or.inr (Or.inr ⟨x, lintTy, by simp, .head (.hole _) (.valInt e)⟩)
  | @letInt _ x v q _ _ _ =>
    exact Or.inr (Or.inr ⟨x, lintTy.dual, by simp, .head (.hole _) (.letInt v q)⟩)
  | @valStr x e =>
    exact Or.inr (Or.inr ⟨x, lstringTy, by simp, .head (.hole _) (.valStr e)⟩)
  | @letStr _ x v q _ _ _ =>
    exact Or.inr (Or.inr ⟨x, lstringTy.dual, by simp, .head (.hole _) (.letStr v q)⟩)
  | @send _ _ x y a b p q _ _ _ _ _ _ _ _ =>
    exact Or.inr (Or.inr ⟨x, .send a b, by simp, .head (.hole _) (.send y p q)⟩)
  | @recv _ x z a b q _ _ _ _ _ =>
    exact Or.inr (Or.inr ⟨x, .recv a b, by simp, .head (.hole _) (.recv z q)⟩)
  | @select _ x lbl a' bs p hlook _ _ _ =>
    exact Or.inr (Or.inr ⟨x, .choice bs, by simp, .head (.hole _) (.select p hlook)⟩)
  | @offer _ x bs ps _ _ hkeys _ _ _ =>
    exact Or.inr (Or.inr ⟨x, .offer bs, by simp, .head (.hole _) (.offer hkeys)⟩)
  | @affine _ x env a p _ _ _ _ =>
    exact Or.inr (Or.inr ⟨x, .affine a, by simp, .head (.hole _) (.affine env p)⟩)
  | @use _ x a q _ _ _ =>
    exact Or.inr (Or.inr ⟨x, .coaffine a, by simp, .head (.hole _) (.use q)⟩)
  | @discard x a =>
    exact Or.inr (Or.inr ⟨x, .coaffine a, by simp, .head (.hole _) .discard⟩)
  | @cell _ c y a C hdisp _ _ _ _ =>
    exact Or.inr (Or.inr ⟨c, .state a, by simp, .head (.hole _) (.cell y C hdisp)⟩)
  | @empty c a hdisp =>
    exact Or.inr (Or.inr ⟨c, .stateL a, by simp, .head (.hole _) (.empty hdisp)⟩)
  | @take _ c z a Q hdisp _ _ _ _ _ =>
    exact Or.inr (Or.inr ⟨c, .usage a.dual, by simp, .head (.hole _) (.take z Q hdisp)⟩)
  | @put _ _ c y a C Q hdisp _ _ _ _ _ _ _ _ =>
    exact Or.inr (Or.inr ⟨c, .usageL a.dual, by simp, .head (.hole _) (.put y C Q hdisp)⟩)
  | @drop c a hdisp =>
    exact Or.inr (Or.inr ⟨c, .usage a.dual, by simp, .head (.hole _) (.drop hdisp)⟩)
  | @shareBoth Γ₁ Γ₂ c a p q hdisp hp hq hc₁ hc₂ hdisj ihp _ =>
    rcases ihp with rfl | ⟨μ, p', hst⟩ | ⟨u, b, hmem, hr⟩
    · exact (typing_zero_cons_false hp).elim
    · exact Or.inr (Or.inl ⟨μ, _, .shareL hst⟩)
    · rw [Multiset.mem_cons] at hmem
      rcases hmem with hpair | hmem'
      · cases hpair
        generalize hT : SessTy.usage a.dual = T at hr
        cases hr with
        | @fwd _ _ E act hex hf =>
          subst hT
          rcases hf with ⟨z, hne, hact⟩
          have hns : (∀ b, (SessTy.usage a.dual).dual ≠ .usage b) ∧
              (∀ b, (SessTy.usage a.dual).dual ≠ .usageL b) ∧
              (∀ b, (SessTy.usage a.dual).dual ≠ .quest b) := by
            simp
          rcases fwd_escape_or_step hp hc₁ hex hact hne hns with ⟨μ, p', hst⟩ | ⟨hz₁, hex_z⟩
          · exact Or.inr (Or.inl ⟨μ, _, .shareL hst⟩)
          · have hz_c : z ∈ Γ₁.chans := Multiset.mem_map.mpr ⟨_, hz₁, rfl⟩
            have hcz : c ≠ z := fun heq ↦ hc₁ (heq ▸ hz_c)
            have hzq : z ∉ q.freeChans := fun hm ↦ by
              have hch := (hq.mem_freeChans_iff z).mp hm
              simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
              exact hdisj.not_mem_right hz_c (hch.resolve_left hcz.symm)
            exact Or.inr (Or.inr ⟨z, (SessTy.usage a.dual).dual,
              Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hz₁)),
              .fwd (.shareL hcz hzq hex_z) ⟨c, hcz, Or.symm hact⟩⟩)
        | head hex hh =>
          cases hh with
          | @take a' z Q _ =>
            injection hT with hdual
            have haeq : a = a' := SessTy.dual_injective hdual
            subst haeq
            obtain ⟨E', act', hex', ht', hsp'⟩ :=
              ExtractLinear.freshen_aux _ rfl hex (IsTakeOn c) ⟨z, Q, rfl⟩
                (fun σ _ hσ h ↦ h.perm hσ) q.freeChans
            exact Or.inr (Or.inr ⟨c, .usage a.dual, by simp,
              .takeShare hdisp (.shareSameL (.base hex') hsp') ht'⟩)
          | drop _ =>
            obtain ⟨E', act', hex', hd', hsp'⟩ :=
              ExtractLinear.freshen_aux _ rfl hex (fun r ↦ r = .drop c) rfl
                (fun σ _ hσ h ↦ by subst h; simp [hσ]) q.freeChans
            subst hd'
            exact Or.inr (Or.inl ⟨.tau, _, .shareDropL hex' hsp'⟩)
          | _ => simp at hT
        | @takeShare a' _ E S act _ hex ht =>
          injection hT with hdual
          have haeq : a = a' := SessTy.dual_injective hdual
          subst haeq
          obtain ⟨E', S', act', hex', ht', hsp'⟩ :=
            ExtractShare.freshen_aux _ rfl hex (IsTakeOn c) ht
              (fun σ _ hσ h ↦ h.perm hσ) q.freeChans
          exact Or.inr (Or.inr ⟨c, .usage a.dual, by simp,
            .takeShare hdisp (.shareSameL hex' hsp') ht'⟩)
        | putShare _ _ _ => simp at hT
      · have hu_ch : u ∈ Γ₁.chans := Multiset.mem_map.mpr ⟨(u, b), hmem', rfl⟩
        have hcu : c ≠ u := fun heq ↦ hc₁ (heq ▸ hu_ch)
        have huq : u ∉ q.freeChans := fun hm ↦ by
          have hch := (hq.mem_freeChans_iff u).mp hm
          simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
          exact hdisj.not_mem_right hu_ch (hch.resolve_left hcu.symm)
        exact Or.inr (Or.inr ⟨u, b,
          Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hmem')),
          hr.wrapShareL hcu huq⟩)
  | @shareLeft Γ₁ Γ₂ c a p q hdisp hp hq hc₁ hc₂ hdisj ihp _ =>
    rcases ihp with rfl | ⟨μ, p', hst⟩ | ⟨u, b, hmem, hr⟩
    · exact (typing_zero_cons_false hp).elim
    · exact Or.inr (Or.inl ⟨μ, _, .shareL hst⟩)
    · rw [Multiset.mem_cons] at hmem
      rcases hmem with hpair | hmem'
      · cases hpair
        generalize hT : SessTy.usageL a.dual = T at hr
        cases hr with
        | @fwd _ _ E act hex hf =>
          subst hT
          rcases hf with ⟨z, hne, hact⟩
          have hns : (∀ b, (SessTy.usageL a.dual).dual ≠ .usage b) ∧
              (∀ b, (SessTy.usageL a.dual).dual ≠ .usageL b) ∧
              (∀ b, (SessTy.usageL a.dual).dual ≠ .quest b) := by
            simp
          rcases fwd_escape_or_step hp hc₁ hex hact hne hns with ⟨μ, p', hst⟩ | ⟨hz₁, hex_z⟩
          · exact Or.inr (Or.inl ⟨μ, _, .shareL hst⟩)
          · have hz_c : z ∈ Γ₁.chans := Multiset.mem_map.mpr ⟨_, hz₁, rfl⟩
            have hcz : c ≠ z := fun heq ↦ hc₁ (heq ▸ hz_c)
            have hzq : z ∉ q.freeChans := fun hm ↦ by
              have hch := (hq.mem_freeChans_iff z).mp hm
              simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
              exact hdisj.not_mem_right hz_c (hch.resolve_left hcz.symm)
            exact Or.inr (Or.inr ⟨z, (SessTy.usageL a.dual).dual,
              Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hz₁)),
              .fwd (.shareL hcz hzq hex_z) ⟨c, hcz, Or.symm hact⟩⟩)
        | head hex hh =>
          cases hh with
          | @put a' y C Q _ =>
            injection hT with hdual
            have haeq : a = a' := SessTy.dual_injective hdual
            subst haeq
            obtain ⟨E', act', hex', hp', hsp'⟩ :=
              ExtractLinear.freshen_aux _ rfl hex (IsPutOn c) ⟨y, C, Q, rfl⟩
                (fun σ _ hσ h ↦ h.perm hσ) q.freeChans
            exact Or.inr (Or.inr ⟨c, .usageL a.dual, by simp,
              .putShare hdisp (.shareSameL (.base hex') hsp') hp'⟩)
          | _ => simp at hT
        | takeShare _ _ _ => simp at hT
        | @putShare a' _ _ _ _ _ hex hp_act =>
          injection hT with hdual
          have haeq : a = a' := SessTy.dual_injective hdual
          subst haeq
          obtain ⟨E', S', act', hex', hp', hsp'⟩ :=
            ExtractShare.freshen_aux _ rfl hex (IsPutOn c) hp_act
              (fun σ _ hσ h ↦ h.perm hσ) q.freeChans
          exact Or.inr (Or.inr ⟨c, .usageL a.dual, by simp,
            .putShare hdisp (.shareSameL hex' hsp') hp'⟩)
      · have hu_ch : u ∈ Γ₁.chans := Multiset.mem_map.mpr ⟨(u, b), hmem', rfl⟩
        have hcu : c ≠ u := fun heq ↦ hc₁ (heq ▸ hu_ch)
        have huq : u ∉ q.freeChans := fun hm ↦ by
          have hch := (hq.mem_freeChans_iff u).mp hm
          simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
          exact hdisj.not_mem_right hu_ch (hch.resolve_left hcu.symm)
        exact Or.inr (Or.inr ⟨u, b,
          Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hmem')),
          hr.wrapShareL hcu huq⟩)
  | @shareRight Γ₁ Γ₂ c a p q hdisp hp hq hc₁ hc₂ hdisj _ ihq =>
    rcases ihq with rfl | ⟨μ, q', hst⟩ | ⟨u, b, hmem, hr⟩
    · exact (typing_zero_cons_false hq).elim
    · exact Or.inr (Or.inl ⟨μ, _, .shareR hst⟩)
    · rw [Multiset.mem_cons] at hmem
      rcases hmem with hpair | hmem'
      · cases hpair
        generalize hT : SessTy.usageL a.dual = T at hr
        cases hr with
        | @fwd _ _ E act hex hf =>
          subst hT
          rcases hf with ⟨z, hne, hact⟩
          have hns : (∀ b, (SessTy.usageL a.dual).dual ≠ .usage b) ∧
              (∀ b, (SessTy.usageL a.dual).dual ≠ .usageL b) ∧
              (∀ b, (SessTy.usageL a.dual).dual ≠ .quest b) := by
            simp
          rcases fwd_escape_or_step hq hc₂ hex hact hne hns with ⟨μ, q', hst⟩ | ⟨hz₂, hex_z⟩
          · exact Or.inr (Or.inl ⟨μ, _, .shareR hst⟩)
          · have hz_c : z ∈ Γ₂.chans := Multiset.mem_map.mpr ⟨_, hz₂, rfl⟩
            have hcz : c ≠ z := fun heq ↦ hc₂ (heq ▸ hz_c)
            have hzp : z ∉ p.freeChans := fun hm ↦ by
              have hch := (hp.mem_freeChans_iff z).mp hm
              simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
              exact hdisj.not_mem_right (hch.resolve_left hcz.symm) hz_c
            exact Or.inr (Or.inr ⟨z, (SessTy.usageL a.dual).dual,
              Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hz₂)),
              .fwd (.shareR hcz hzp hex_z) ⟨c, hcz, Or.symm hact⟩⟩)
        | head hex hh =>
          cases hh with
          | @put a' y C Q _ =>
            injection hT with hdual
            have haeq : a = a' := SessTy.dual_injective hdual
            subst haeq
            obtain ⟨E', act', hex', hp', hsp'⟩ :=
              ExtractLinear.freshen_aux _ rfl hex (IsPutOn c) ⟨y, C, Q, rfl⟩
                (fun σ _ hσ h ↦ h.perm hσ) p.freeChans
            exact Or.inr (Or.inr ⟨c, .usageL a.dual, by simp,
              .putShare hdisp (.shareSameR (.base hex') hsp') hp'⟩)
          | _ => simp at hT
        | takeShare _ _ _ => simp at hT
        | @putShare a' _ _ _ _ _ hex hp_act =>
          injection hT with hdual
          have haeq : a = a' := SessTy.dual_injective hdual
          subst haeq
          obtain ⟨E', S', act', hex', hp', hsp'⟩ :=
            ExtractShare.freshen_aux _ rfl hex (IsPutOn c) hp_act
              (fun σ _ hσ h ↦ h.perm hσ) p.freeChans
          exact Or.inr (Or.inr ⟨c, .usageL a.dual, by simp,
            .putShare hdisp (.shareSameR hex' hsp') hp'⟩)
      · have hu_ch : u ∈ Γ₂.chans := Multiset.mem_map.mpr ⟨(u, b), hmem', rfl⟩
        have hcu : c ≠ u := fun heq ↦ hc₂ (heq ▸ hu_ch)
        have hup : u ∉ p.freeChans := fun hm ↦ by
          have hch := (hp.mem_freeChans_iff u).mp hm
          simp only [LCtx.chans_cons, Multiset.mem_cons] at hch
          exact hdisj.not_mem_right (hch.resolve_left hcu.symm) hu_ch
        exact Or.inr (Or.inr ⟨u, b,
          Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hmem')),
          hr.wrapShareR hcu hup⟩)
  | @bang x y a p _ _ =>
    exact Or.inr (Or.inr ⟨x, .bang a, by simp, .head (.hole _) (.bang y p)⟩)
  | @call _ x z a q _ _ _ _ =>
    exact Or.inr (Or.inr ⟨x, .quest a, by simp, .head (.hole _) (.call z q)⟩)
  | @shareExp _ _ x a p q _ _ _ _ _ _ _ =>
    exact Or.inr (Or.inr ⟨x, .quest a, by simp, .head (.hole _) (.shareExp p q)⟩)
  | @weaken _ x a q _ _ _ =>
    exact Or.inr (Or.inr ⟨x, .quest a, by simp, .head (.hole _) (.weaken q)⟩)

/-- **Deadlock Freedom (`arXiv:2505.20848`, Abstract & §1)**:
Every closed well-typed CLASS process (`Typing 0 P`) is either terminated (`Process.zero`) or can
take an operational step in `classLTS`. -/
theorem deadlock_freedom {p : Process} (h : Typing 0 p) :
    p = .zero ∨ ∃ μ q, classLTS.Tr p μ q := by
  rcases progress_or_ready h with rfl | hstep | ⟨x, a, hmem, _⟩
  · exact Or.inl rfl
  · exact Or.inr hstep
  · simp at hmem

/-- **Memory Safety on Termination (`arXiv:2505.20848`, Abstract & §1)**:
Every reachable terminal state `q` of a closed well-typed CLASS process `p` is `Process.zero`
— guaranteeing zero leaked cells, zero dangling references, and zero stuck threads. -/
theorem memory_safety_termination {p q : Process} {μs : List StepLabel}
    (htyp : Typing 0 p) (hreach : classLTS.MTr p μs q) (hterm : classLTS.IsTerminal q) :
    q = .zero := by
  have hq : Typing 0 q := subject_reduction_mtrInv 0 p μs q hreach htyp
  rcases deadlock_freedom hq with rfl | ⟨μ, q', hstep⟩
  · rfl
  · exact absurd hstep (hterm μ q')

/-- **Termination to `Process.zero` (`arXiv:2505.20848`, Abstract & §1)**:
Every closed well-typed `FirstOrderExp` CLASS process reaches `Process.zero` in finitely many
transitions in `classLTS`. -/
theorem closed_firstOrder_reaches_zero {p : Process}
    (htyp : Typing 0 p) (hfo : p.FirstOrderExp) :
    ∃ μs : List StepLabel, classLTS.MTr p μs .zero := by
  have hsn := strong_normalization htyp hfo
  induction hsn with
  | intro q _ ih =>
    rcases deadlock_freedom htyp with rfl | ⟨μ, q', hstep⟩
    · exact ⟨[], .refl⟩
    · have hq' := subject_reduction htyp hstep
      have ⟨hfo', _⟩ := step_decreases_measure htyp hfo hstep
      obtain ⟨μs, hmtr⟩ := ih q' ⟨μ, hstep⟩ hq' hfo'
      exact ⟨μ :: μs, .stepL hstep hmtr⟩

end Papers.arxiv_2505_20848
