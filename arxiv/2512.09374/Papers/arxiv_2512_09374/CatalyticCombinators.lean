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

public import Papers.arxiv_2512_09374.CatalyticMachine
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
import Mathlib.Tactic.Linarith

/-!
# Confined-Run Combinators for Native Catalytic Turing Machines

This module develops a compositional confined-run calculus on native `CatalyticOracleTM` and
`CatalyticTM` machines:

## Main definitions

* `Papers.arxiv_2512_09374.CatConfined`: deterministic run keeping every work-tape head inside
  `[-r, r]`, so arbitrary loop counts incur zero space blowup.
* `Papers.arxiv_2512_09374.CatalyticOracleTM.IsOracleFree`, `.toCatalyticTM`: oracle-free
  predicate and faithful projection back to native `CatalyticTM`.
* `Papers.arxiv_2512_09374.liftMultiTapeTM`, `catExtendTapes`, `catEmbedCfg`, `catSeq`,
  `catBranchWork`, `catWhileNonBlank`: native combinators preserving catalytic tapes and head
  confinement windows.

## Main results

* `Papers.arxiv_2512_09374.CatConfined.workSpace_le`: a confined run within `[-r, r]` uses at
  most `k * (2 * r + 1)` total work-tape cells.
* `Papers.arxiv_2512_09374.catConfined_of_transformsTapes`: lifts any `TransformsTapes`
  specification of an ordinary `MultiTapeTM` to a `CatConfined` run.
* `Papers.arxiv_2512_09374.catConfined_catSeq`, `catConfined_catBranchWork_*`,
  `catConfined_catWhileNonBlank`: compositional soundness and zero-space-blowup loop rule.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### Confined Runs on Native Catalytic Oracle Machines -/

/-- A deterministic run of `M` with oracle `A` from `cfg₁` to `cfg₂` in `steps` steps during which
every work-tape head remains within the window `[-r, r]`. -/
structure CatConfined {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    (cfg₁ cfg₂ : CatalyticOracleCfg k State input catLen) (steps r : ℕ) : Prop where
  /-- Reaching `cfg₂` in `steps` steps. -/
  reaches : M.runFrom A cfg₁ steps = cfg₂
  /-- Every work-tape head remains inside `[-r, r]` at every intermediate step `j ≤ steps`. -/
  confined : ∀ j ≤ steps, ∀ i : Fin k,
    ((M.runFrom A cfg₁ j).base.tapes.workTapePos i).natAbs ≤ r

namespace CatConfined

variable {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
  {A : Set (List Bool)} {M : CatalyticOracleTM k State}

theorem mono {cfg₁ cfg₂ : CatalyticOracleCfg k State input catLen} {steps r r' : ℕ}
    (h : CatConfined A M cfg₁ cfg₂ steps r) (hr : r ≤ r') :
    CatConfined A M cfg₁ cfg₂ steps r' :=
  ⟨h.reaches, fun j hj i => (h.confined j hj i).trans hr⟩

theorem refl (cfg : CatalyticOracleCfg k State input catLen) {r : ℕ}
    (hr : ∀ i : Fin k, (cfg.base.tapes.workTapePos i).natAbs ≤ r) :
    CatConfined A M cfg cfg 0 r :=
  ⟨rfl, fun j hj i => by
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    exact hr i⟩

theorem trans {cfg₁ cfg₂ cfg₃ : CatalyticOracleCfg k State input catLen} {t₁ t₂ r₁ r₂ : ℕ}
    (h₁ : CatConfined A M cfg₁ cfg₂ t₁ r₁) (h₂ : CatConfined A M cfg₂ cfg₃ t₂ r₂) :
    CatConfined A M cfg₁ cfg₃ (t₁ + t₂) (max r₁ r₂) := by
  refine ⟨by rw [M.runFrom_add, h₁.reaches, h₂.reaches], fun j hj i => ?_⟩
  by_cases hle : j ≤ t₁
  · exact (h₁.confined j hle i).trans (le_max_left _ _)
  · rw [show j = t₁ + (j - t₁) by omega, M.runFrom_add, h₁.reaches]
    exact (h₂.confined (j - t₁) (by omega) i).trans (le_max_right _ _)

theorem extend_halted {cfg₁ cfg₂ : CatalyticOracleCfg k State input catLen} {t t' r : ℕ}
    (h : CatConfined A M cfg₁ cfg₂ t r) (hh : cfg₂.base.tapes.state = none) (hle : t ≤ t') :
    CatConfined A M cfg₁ cfg₂ t' r := by
  have hfix : ∀ j, t ≤ j → M.runFrom A cfg₁ j = cfg₂ := fun j hj => by
    rw [M.runFrom_eq_of_halted A cfg₁ hj (h.reaches.symm ▸ hh), h.reaches]
  refine ⟨hfix t' hle, fun j _ i => ?_⟩
  by_cases hj : j ≤ t
  · exact h.confined j hj i
  · rw [hfix j (by omega), ← h.reaches]; exact h.confined t le_rfl i

theorem workSpace_le {cfg₁ cfg₂ : CatalyticOracleCfg k State input catLen} {steps r : ℕ}
    (h : CatConfined A M cfg₁ cfg₂ steps r) :
    M.workSpace A cfg₁ steps ≤ k * (2 * r + 1) := by
  dsimp only [CatalyticOracleTM.workSpace_eq]
  calc ∑ i : Fin k, (M.visitedByTape A cfg₁ steps i).card
      ≤ ∑ _i : Fin k, (Finset.Icc (-(r : ℤ)) (r : ℤ)).card := by
        refine Finset.sum_le_sum fun i _ => Finset.card_le_card fun z hz => ?_
        simp only [CatalyticOracleTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range] at hz
        obtain ⟨j, hj, rfl⟩ := hz
        have hc := h.confined j (by omega) i
        simp only [Finset.mem_Icc]
        omega
    _ = k * (2 * r + 1) := by
        simp only [Int.card_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        congr 1; omega

end CatConfined

/-! ### Oracle-Free Projection to Native `CatalyticTM` -/

namespace CatalyticOracleTM

/-- `M` never issues an oracle query action. -/
@[expose] def IsOracleFree {k : ℕ} {State : Type*} (M : CatalyticOracleTM k State) : Prop :=
  ∀ q inp work cat n y, M.tr q inp work cat ≠ .query n y

/-- Project an oracle-free `CatalyticOracleTM` back to a native `CatalyticTM`. -/
@[expose] def toCatalyticTM {k : ℕ} {State : Type*} (M : CatalyticOracleTM k State) :
    CatalyticTM k State where
  q₀ := M.q₀
  tr q inp work cat :=
    match M.tr q inp work cat with
    | .step act _ => act
    | .query _ _ =>
      { base := ⟨0, fun _ => (none, 0), none, none⟩, catWrite := none, catMove := 0 }

theorem step_toCatalyticTM {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) {M : CatalyticOracleTM k State} (hfree : M.IsOracleFree)
    (cfg : CatalyticOracleCfg k State input catLen) :
    M.toCatalyticTM.step cfg.base = (M.step A cfg).base := by
  unfold toCatalyticTM; dsimp only [CatalyticTM.step_eq, CatalyticOracleTM.step_eq]
  cases hq : cfg.base.tapes.state with
  | none => rfl
  | some q =>
    cases htr : M.tr q cfg.base.tapes.inputSymbol cfg.base.tapes.workTapeSymbols cfg.base.catSymbol
      with
    | step act qb => simp [htr]
    | query n y => exact absurd htr (hfree q _ _ _ n y)

theorem runFrom_toCatalyticTM {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) {M : CatalyticOracleTM k State} (hfree : M.IsOracleFree)
    (cfg : CatalyticOracleCfg k State input catLen) (t : ℕ) :
    M.toCatalyticTM.runFrom cfg.base t = (M.runFrom A cfg t).base := by
  induction t with
  | zero => simp [CatalyticTM.runFrom_eq, CatalyticOracleTM.runFrom_eq]
  | succ t ih =>
    rw [CatalyticTM.runFrom_succ, runFrom_succ, ih, step_toCatalyticTM A hfree]

theorem workSpace_toCatalyticTM {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) {M : CatalyticOracleTM k State} (hfree : M.IsOracleFree)
    (cfg : CatalyticOracleCfg k State input catLen) (t : ℕ) :
    M.toCatalyticTM.workSpace cfg.base t = M.workSpace A cfg t := by
  refine Finset.sum_congr rfl fun i _ => congrArg Finset.card ?_
  ext z
  simp [CatalyticTM.visitedByTape_eq, CatalyticOracleTM.visitedByTape_eq,
    runFrom_toCatalyticTM A hfree]

theorem toCatalyticTM_computes {k : ℕ} {State : Type*} {input out : List Bool}
    {catLen t s : ℕ} {M : CatalyticOracleTM k State} (hfree : M.IsOracleFree)
    (h : M.ComputesCatalyticallyWithOracle ∅ input catLen out t s) :
    M.toCatalyticTM.ComputesCatalytically input catLen out t s := by
  intro τ
  obtain ⟨hhalt, hout, hcat, hspace⟩ := h τ
  have hinit : M.toCatalyticTM.initCfg input τ = (M.initCfg input τ).base := rfl
  have hrun : M.toCatalyticTM.run input τ t = (M.run ∅ input τ t).base := by
    dsimp only [CatalyticTM.run_eq, CatalyticOracleTM.run_eq]; rw [hinit]
    exact runFrom_toCatalyticTM ∅ hfree _ t
  refine ⟨hrun ▸ hhalt, hrun ▸ hout, hrun ▸ hcat, ?_⟩
  rw [hinit, workSpace_toCatalyticTM ∅ hfree]; exact hspace

end CatalyticOracleTM

/-! ### Lifting `MultiTapeTM` and Combinators on `CatalyticOracleTM` -/

/-- Lift an ordinary deterministic `MultiTapeTM` to an oracle-free `CatalyticOracleTM`. -/
@[expose] noncomputable def liftMultiTapeTM {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) : CatalyticOracleTM k State :=
  CatalyticOracleTM.liftCatalytic (CatalyticTM.liftTM tm)

theorem isOracleFree_liftMultiTapeTM {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State) :
    (liftMultiTapeTM tm).IsOracleFree := fun _ _ _ _ _ _ h => by
  simp [liftMultiTapeTM, CatalyticOracleTM.liftCatalytic_eq] at h

theorem runFrom_liftMultiTapeTM {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (tm : MultiTapeTM k Bool State)
    (tcfg : Cfg k Bool State input) (τ : Fin catLen → Bool) (cp : Fin (catLen + 2))
    (qb : List Bool) (t : ℕ) :
    (liftMultiTapeTM tm).runFrom A ⟨⟨tcfg, τ, cp⟩, qb⟩ t = ⟨⟨tm.runFrom tcfg t, τ, cp⟩, qb⟩ := by
  unfold liftMultiTapeTM
  rw [CatalyticOracleTM.runFrom_liftCatalytic, CatalyticTM.runFrom_liftTM]

/-- A `TransformsTapes` specification of an ordinary `MultiTapeTM` lifts to a `CatConfined` run
with window bound `s`, preserving the catalytic tape, catalytic head, and query buffer. -/
theorem catConfined_of_transformsTapes {k : ℕ} {State : Type*}
    {tm : MultiTapeTM k Bool State}
    {P : List Bool → (Fin k → List Bool) → Prop}
    {Q : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    {t s : ℕ} (h : TransformsTapes tm P Q t s)
    (A : Set (List Bool)) (input : List Bool) (ws : Fin k → List Bool) (out : List Bool)
    (hP : P input ws) {catLen : ℕ} (τ : Fin catLen → Bool) (cp : Fin (catLen + 2))
    (qb : List Bool) :
    ∃ ws' emitted, Q input ws ws' emitted ∧ ∃ steps ≤ t,
      CatConfined A (liftMultiTapeTM tm)
        ⟨⟨wordsCfg input (some tm.q₀) ws out, τ, cp⟩, qb⟩
        ⟨⟨wordsCfg input none ws' (out ++ emitted), τ, cp⟩, qb⟩ steps s := by
  obtain ⟨ws', emitted, hQ, p, hhead, hlast, htime, hspace⟩ := h input ws out hP
  have hp_eq : p = MultiTapeNTM.RunPath.ofDeterministic tm (wordsCfg input (some tm.q₀) ws out)
      p.time := by
    simpa [hhead] using p.eq_ofDeterministic
  refine ⟨ws', emitted, hQ, p.time, htime, ?_, ?_⟩
  · rw [runFrom_liftMultiTapeTM, ← MultiTapeNTM.RunPath.last_ofDeterministic, ← hp_eq, hlast]
  · intro j hj i
    rw [runFrom_liftMultiTapeTM]
    have hsub := tm.visitedByTapeHead_subset_Icc (wordsCfg input (some tm.q₀) ws out)
      (t := p.time) (s := s) (i := i) rfl (hp_eq ▸ hspace)
    have hmem : (tm.runFrom (wordsCfg input (some tm.q₀) ws out) j).workTapePos i ∈
        (MultiTapeNTM.RunPath.ofDeterministic tm (wordsCfg input (some tm.q₀) ws out)
          p.time).visitedByTapeHead i :=
      MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic.mpr ⟨j, hj, rfl⟩
    have hicc := Finset.mem_Icc.mp (hsub hmem)
    dsimp only
    omega

/-- Embed a `k`-work-tape `CatalyticOracleTM` into `K` work tapes along `e : Fin k ↪ Fin K`,
leaving all unselected work tapes completely untouched. -/
@[expose] noncomputable def catExtendTapes {k K : ℕ} {State : Type*}
    (M : CatalyticOracleTM k State) (e : Fin k ↪ Fin K) : CatalyticOracleTM K State where
  q₀ := M.q₀
  tr q inp work cat :=
    let _ := Classical.decPred fun l : Fin K => ∃ j, e j = l
    match M.tr q inp (work ∘ e) cat with
    | .query n y => .query n y
    | .step act qb =>
      .step
        { base :=
            { inputTape := act.base.inputTape
              workTapes := fun l =>
                if h : ∃ j, e j = l then act.base.workTapes h.choose else (none, 0)
              output := act.base.output
              state := act.base.state }
          catWrite := act.catWrite
          catMove := act.catMove }
        qb

theorem isOracleFree_catExtendTapes {k K : ℕ} {State : Type*}
    {M : CatalyticOracleTM k State} (h : M.IsOracleFree) (e : Fin k ↪ Fin K) :
    (catExtendTapes M e).IsOracleFree := by
  intro q inp work cat n y htr
  simp only [catExtendTapes] at htr
  cases hM : M.tr q inp (work ∘ e) cat with
  | step act qb => simp [hM] at htr
  | query n' y' => exact h q inp (work ∘ e) cat n' y' hM

/-- Lift a `k`-tape `CatalyticOracleCfg` into `K` work tapes by keeping outer tapes `outerTapes`
and `outerPos` at unselected indices `l ∉ Set.range e`. -/
@[expose] noncomputable def catEmbedCfg {k K : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (e : Fin k ↪ Fin K) (outerTapes : Fin K → ℤ → Option Bool) (outerPos : Fin K → ℤ)
    (cfg : CatalyticOracleCfg k State input catLen) :
    CatalyticOracleCfg K State input catLen :=
  let _ := Classical.decPred fun l : Fin K => ∃ j, e j = l
  { base :=
      { tapes :=
          { state := cfg.base.tapes.state
            inputPos := cfg.base.tapes.inputPos
            workTapes := fun l =>
              if h : ∃ j, e j = l then cfg.base.tapes.workTapes h.choose else outerTapes l
            workTapePos := fun l =>
              if h : ∃ j, e j = l then cfg.base.tapes.workTapePos h.choose else outerPos l
            output := cfg.base.tapes.output }
        catTape := cfg.base.catTape
        catPos := cfg.base.catPos }
    queryBuf := cfg.queryBuf }

theorem runFrom_catExtendTapes {k K : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (M : CatalyticOracleTM k State) (e : Fin k ↪ Fin K)
    (outerTapes : Fin K → ℤ → Option Bool) (outerPos : Fin K → ℤ)
    (cfg : CatalyticOracleCfg k State input catLen) (t : ℕ) :
    (catExtendTapes M e).runFrom A (catEmbedCfg e outerTapes outerPos cfg) t =
      catEmbedCfg e outerTapes outerPos (M.runFrom A cfg t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [CatalyticOracleTM.runFrom_succ, ih, CatalyticOracleTM.runFrom_succ]
    set c := M.runFrom A cfg t
    dsimp only [CatalyticOracleTM.step_eq]
    cases hst : c.base.tapes.state with
    | none =>
      have hst' : (catEmbedCfg e outerTapes outerPos c).base.tapes.state = none := hst
      simp [hst']
    | some q =>
      have hsym : (catEmbedCfg e outerTapes outerPos c).base.tapes.workTapeSymbols ∘ e =
          c.base.tapes.workTapeSymbols := by
        funext j
        have hex : ∃ j', e j' = e j := ⟨j, rfl⟩
        have hch : hex.choose = j := e.injective hex.choose_spec
        simp only [Function.comp_apply, Cfg.workTapeSymbols, catEmbedCfg, hex, ↓reduceDIte, hch]
      have hinp : (catEmbedCfg e outerTapes outerPos c).base.tapes.inputSymbol =
          c.base.tapes.inputSymbol := rfl
      have hcat : (catEmbedCfg e outerTapes outerPos c).base.catSymbol = c.base.catSymbol := rfl
      have hst' : (catEmbedCfg e outerTapes outerPos c).base.tapes.state = some q := hst
      simp only [hst', catExtendTapes]
      rw [hinp, hsym, hcat]
      cases htr : M.tr q c.base.tapes.inputSymbol c.base.tapes.workTapeSymbols c.base.catSymbol with
      | query n y =>
        have hqb : (catEmbedCfg e outerTapes outerPos c).queryBuf = c.queryBuf := rfl
        rw [hqb]
        by_cases hmem : c.queryBuf ∈ A <;>
          exact CatalyticOracleCfg.ext (CatalyticCfg.ext
            (Cfg.ext (by simp [hmem, catEmbedCfg]) rfl rfl rfl rfl) rfl rfl)
            (by simp [hmem, catEmbedCfg])
      | step act qb =>
        refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
        · funext l
          by_cases hl : ∃ j, e j = l
          · simp [CatalyticAction.apply_eq, Action.apply, catEmbedCfg, hl]
          · simp [CatalyticAction.apply_eq, Action.apply, catEmbedCfg, hl]
        · funext l
          by_cases hl : ∃ j, e j = l
          · simp [CatalyticAction.apply_eq, Action.apply, catEmbedCfg, hl]
          · simp [CatalyticAction.apply_eq, Action.apply, catEmbedCfg, hl, SignType.cast]

theorem catConfined_catExtendTapes {k K : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    {A : Set (List Bool)} {M : CatalyticOracleTM k State} {e : Fin k ↪ Fin K}
    {outerTapes : Fin K → ℤ → Option Bool} {outerPos : Fin K → ℤ}
    {cfg₁ cfg₂ : CatalyticOracleCfg k State input catLen} {steps r : ℕ}
    (h : CatConfined A M cfg₁ cfg₂ steps r)
    (houter : ∀ l, l ∉ Set.range e → (outerPos l).natAbs ≤ r) :
    CatConfined A (catExtendTapes M e) (catEmbedCfg e outerTapes outerPos cfg₁)
      (catEmbedCfg e outerTapes outerPos cfg₂) steps r := by
  refine ⟨by rw [runFrom_catExtendTapes, h.reaches], fun j hj l => ?_⟩
  rw [runFrom_catExtendTapes]
  by_cases hl : ∃ i, e i = l
  · simpa [catEmbedCfg, hl] using h.confined j hj hl.choose
  · simpa [catEmbedCfg, hl] using houter l hl

/-- Sequential composition of two `CatalyticOracleTM`s on shared tapes: runs `M₁` until `M₁` halts,
then seamlessly hands over control to `M₂.q₀` at zero step cost. -/
@[expose] def catSeq {k : ℕ} {State₁ State₂ : Type*}
    (M₁ : CatalyticOracleTM k State₁) (M₂ : CatalyticOracleTM k State₂) :
    CatalyticOracleTM k (State₁ ⊕ State₂) where
  q₀ := .inl M₁.q₀
  tr q inp work cat :=
    match q with
    | .inl q₁ =>
      match M₁.tr q₁ inp work cat with
      | .query n y => .query (.inl n) (.inl y)
      | .step act qb =>
        .step
          { act with
            base := { act.base with state := match act.base.state with
              | none => some (.inr M₂.q₀)
              | some q' => some (.inl q') } }
          qb
    | .inr q₂ =>
      match M₂.tr q₂ inp work cat with
      | .query n y => .query (.inr n) (.inr y)
      | .step act qb =>
        .step { act with base := { act.base with state := act.base.state.map .inr } } qb

theorem isOracleFree_catSeq {k : ℕ} {State₁ State₂ : Type*}
    {M₁ : CatalyticOracleTM k State₁} {M₂ : CatalyticOracleTM k State₂}
    (h₁ : M₁.IsOracleFree) (h₂ : M₂.IsOracleFree) : (catSeq M₁ M₂).IsOracleFree := by
  intro q inp work cat n y htr
  cases q with
  | inl q₁ =>
    simp only [catSeq] at htr
    cases h : M₁.tr q₁ inp work cat with
    | step _ _ => simp [h] at htr
    | query n' y' => exact h₁ q₁ inp work cat n' y' h
  | inr q₂ =>
    simp only [catSeq] at htr
    cases h : M₂.tr q₂ inp work cat with
    | step _ _ => simp [h] at htr
    | query n' y' => exact h₂ q₂ inp work cat n' y' h

/-- Rename control state of a `CatalyticOracleCfg`. -/
@[expose] def CatalyticOracleCfg.mapState {k : ℕ} {State₁ State₂ : Type*} {input : List Bool}
    {catLen : ℕ} (f : Option State₁ → Option State₂)
    (cfg : CatalyticOracleCfg k State₁ input catLen) :
    CatalyticOracleCfg k State₂ input catLen :=
  ⟨cfg.base.mapState f, cfg.queryBuf⟩

private theorem mapState_inputSymbol {k : ℕ} {State₁ State₂ : Type*} {input : List Bool}
    {catLen : ℕ} (f : Option State₁ → Option State₂)
    (c : CatalyticOracleCfg k State₁ input catLen) :
    (c.mapState f).base.tapes.inputSymbol = c.base.tapes.inputSymbol := rfl

private theorem mapState_workTapeSymbols {k : ℕ} {State₁ State₂ : Type*} {input : List Bool}
    {catLen : ℕ} (f : Option State₁ → Option State₂)
    (c : CatalyticOracleCfg k State₁ input catLen) :
    (c.mapState f).base.tapes.workTapeSymbols = c.base.tapes.workTapeSymbols := rfl

private theorem mapState_catSymbol {k : ℕ} {State₁ State₂ : Type*} {input : List Bool}
    {catLen : ℕ} (f : Option State₁ → Option State₂)
    (c : CatalyticOracleCfg k State₁ input catLen) :
    (c.mapState f).base.catSymbol = c.base.catSymbol := rfl

private theorem runFrom_catSeq_left {k : ℕ} {State₁ State₂ : Type*} {input : List Bool}
    {catLen : ℕ} (A : Set (List Bool)) (M₁ : CatalyticOracleTM k State₁)
    (M₂ : CatalyticOracleTM k State₂) (cfg : CatalyticOracleCfg k State₁ input catLen) :
    ∀ t, (∀ j < t, (M₁.runFrom A cfg j).base.tapes.state ≠ none) →
      (catSeq M₁ M₂).runFrom A
        (cfg.mapState fun o => match o with | none => some (.inr M₂.q₀) | some q => some (.inl q))
        t =
      (M₁.runFrom A cfg t).mapState fun o =>
        match o with | none => some (.inr M₂.q₀) | some q => some (.inl q) := by
  intro t hlive
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [CatalyticOracleTM.runFrom_succ, ih (fun j hj => hlive j (by omega)),
      CatalyticOracleTM.runFrom_succ]
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hlive t (Nat.lt_succ_self t))
    set c := M₁.runFrom A cfg t
    have hq' : c.base.tapes.state = some q := hq
    dsimp only [CatalyticOracleTM.step_eq]
    rw [mapState_inputSymbol, mapState_workTapeSymbols, mapState_catSymbol]
    simp only [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState, hq', catSeq]
    cases htr : M₁.tr q c.base.tapes.inputSymbol c.base.tapes.workTapeSymbols c.base.catSymbol with
    | query n y =>
      by_cases hmem : c.queryBuf ∈ A <;> simp [hmem]
    | step act qb =>
      simp only [CatalyticAction.apply_eq, Action.apply]

private theorem runFrom_catSeq_right {k : ℕ} {State₁ State₂ : Type*} {input : List Bool}
    {catLen : ℕ} (A : Set (List Bool)) (M₁ : CatalyticOracleTM k State₁)
    (M₂ : CatalyticOracleTM k State₂) (cfg : CatalyticOracleCfg k State₂ input catLen) (t : ℕ) :
    (catSeq M₁ M₂).runFrom A (cfg.mapState (Option.map .inr)) t =
      (M₂.runFrom A cfg t).mapState (Option.map .inr) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [CatalyticOracleTM.runFrom_succ, ih, CatalyticOracleTM.runFrom_succ]
    set c := M₂.runFrom A cfg t
    dsimp only [CatalyticOracleTM.step_eq]
    cases hst : c.base.tapes.state with
    | none => simp [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState, hst]
    | some q =>
      rw [mapState_inputSymbol, mapState_workTapeSymbols, mapState_catSymbol]
      simp only [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState, hst,
        Option.map_some, catSeq]
      cases htr : M₂.tr q c.base.tapes.inputSymbol c.base.tapes.workTapeSymbols
          c.base.catSymbol with
      | query n y =>
        by_cases hmem : c.queryBuf ∈ A <;> simp [hmem]
      | step act qb =>
        simp [CatalyticAction.apply_eq, Action.apply]

/-- Confined runs compose sequentially under `catSeq` with window `max r₁ r₂` and time `≤ t₁ + t₂`.
-/
theorem catConfined_catSeq {k : ℕ} {State₁ State₂ : Type*} {input : List Bool} {catLen : ℕ}
    {A : Set (List Bool)} {M₁ : CatalyticOracleTM k State₁} {M₂ : CatalyticOracleTM k State₂}
    {cfg₁ cfgMid : CatalyticOracleCfg k State₁ input catLen}
    {cfg₂ : CatalyticOracleCfg k State₂ input catLen} {t₁ t₂ r₁ r₂ : ℕ}
    (h₁ : CatConfined A M₁ cfg₁ cfgMid t₁ r₁)
    (hMid : cfgMid.base.tapes.state = none)
    (h₂ : CatConfined A M₂ (cfgMid.mapState fun _ => some M₂.q₀) cfg₂ t₂ r₂) :
    ∃ t ≤ t₁ + t₂, CatConfined A (catSeq M₁ M₂)
      (cfg₁.mapState fun o => match o with | none => some (.inr M₂.q₀) | some q => some (.inl q))
      (cfg₂.mapState (Option.map .inr)) t (max r₁ r₂) := by
  classical
  have hex : ∃ j, (M₁.runFrom A cfg₁ j).base.tapes.state = none := ⟨t₁, h₁.reaches.symm ▸ hMid⟩
  set t₀ := Nat.find hex
  have ht₀_le : t₀ ≤ t₁ := Nat.find_min' hex (h₁.reaches.symm ▸ hMid)
  have ht₀_halt : (M₁.runFrom A cfg₁ t₀).base.tapes.state = none := Nat.find_spec hex
  have ht₀_live : ∀ j < t₀, (M₁.runFrom A cfg₁ j).base.tapes.state ≠ none :=
    fun j hj => Nat.find_min hex hj
  have hrun_eq : M₁.runFrom A cfg₁ t₀ = cfgMid := by
    rw [← h₁.reaches]
    exact (M₁.runFrom_eq_of_halted A cfg₁ ht₀_le ht₀_halt).symm
  have hpart1 : CatConfined A (catSeq M₁ M₂)
      (cfg₁.mapState fun o => match o with | none => some (.inr M₂.q₀) | some q => some (.inl q))
      ((cfgMid.mapState fun _ => some M₂.q₀).mapState (Option.map .inr)) t₀ r₁ := by
    refine ⟨?_, fun j hj i => ?_⟩
    · rw [runFrom_catSeq_left A M₁ M₂ cfg₁ t₀ ht₀_live, hrun_eq]
      simp [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState, hMid]
    · rw [runFrom_catSeq_left A M₁ M₂ cfg₁ j (fun m hm => ht₀_live m (by omega))]
      exact h₁.confined j (by omega) i
  have hpart2 : CatConfined A (catSeq M₁ M₂)
      ((cfgMid.mapState fun _ => some M₂.q₀).mapState (Option.map .inr))
      (cfg₂.mapState (Option.map .inr)) t₂ r₂ :=
    ⟨by rw [runFrom_catSeq_right, h₂.reaches], fun j hj i => by
      rw [runFrom_catSeq_right]; exact h₂.confined j hj i⟩
  exact ⟨t₀ + t₂, by omega, hpart1.trans hpart2⟩

/-- Branch in 1 step on the symbol currently at work tape `i`: `none`, `some false`, or `some true`.
-/
@[expose] def catBranchWork {k : ℕ} {S₀ S₁ S₂ : Type*} (i : Fin k)
    (M₀ : CatalyticOracleTM k S₀) (M₁ : CatalyticOracleTM k S₁) (M₂ : CatalyticOracleTM k S₂) :
    CatalyticOracleTM k (Unit ⊕ S₀ ⊕ S₁ ⊕ S₂) where
  q₀ := .inl ()
  tr q inp work cat :=
    match q with
    | .inl () =>
      let next : Unit ⊕ S₀ ⊕ S₁ ⊕ S₂ :=
        match work i with
        | none => .inr (.inl M₀.q₀)
        | some false => .inr (.inr (.inl M₁.q₀))
        | some true => .inr (.inr (.inr M₂.q₀))
      .step { base := ⟨0, fun _ => (none, 0), none, some next⟩, catWrite := none, catMove := 0 }
        none
    | .inr (.inl q₀) =>
      match M₀.tr q₀ inp work cat with
      | .query n y => .query (.inr (.inl n)) (.inr (.inl y))
      | .step act qb =>
        .step { act with base := { act.base with state := act.base.state.map (.inr ∘ .inl) } } qb
    | .inr (.inr (.inl q₁)) =>
      match M₁.tr q₁ inp work cat with
      | .query n y => .query (.inr (.inr (.inl n))) (.inr (.inr (.inl y)))
      | .step act qb =>
        .step { act with base :=
          { act.base with state := act.base.state.map (.inr ∘ .inr ∘ .inl) } } qb
    | .inr (.inr (.inr q₂)) =>
      match M₂.tr q₂ inp work cat with
      | .query n y => .query (.inr (.inr (.inr n))) (.inr (.inr (.inr y)))
      | .step act qb =>
        .step { act with base :=
          { act.base with state := act.base.state.map (.inr ∘ .inr ∘ .inr) } } qb

theorem isOracleFree_catBranchWork {k : ℕ} {S₀ S₁ S₂ : Type*} (i : Fin k)
    {M₀ : CatalyticOracleTM k S₀} {M₁ : CatalyticOracleTM k S₁} {M₂ : CatalyticOracleTM k S₂}
    (h₀ : M₀.IsOracleFree) (h₁ : M₁.IsOracleFree) (h₂ : M₂.IsOracleFree) :
    (catBranchWork i M₀ M₁ M₂).IsOracleFree := by
  rintro (⟨⟩ | q₀ | q₁ | q₂) inp work cat n y htr
  · simp [catBranchWork] at htr
  · simp only [catBranchWork] at htr
    cases h : M₀.tr q₀ inp work cat with
    | step _ _ => simp [h] at htr
    | query n' y' => exact h₀ q₀ inp work cat n' y' h
  · simp only [catBranchWork] at htr
    cases h : M₁.tr q₁ inp work cat with
    | step _ _ => simp [h] at htr
    | query n' y' => exact h₁ q₁ inp work cat n' y' h
  · simp only [catBranchWork] at htr
    cases h : M₂.tr q₂ inp work cat with
    | step _ _ => simp [h] at htr
    | query n' y' => exact h₂ q₂ inp work cat n' y' h

private theorem runFrom_catBranchWork_emb {k : ℕ} {S₀ S₁ S₂ S : Type*} {input : List Bool}
    {catLen : ℕ} (A : Set (List Bool)) (i : Fin k)
    (M₀ : CatalyticOracleTM k S₀) (M₁ : CatalyticOracleTM k S₁) (M₂ : CatalyticOracleTM k S₂)
    (M : CatalyticOracleTM k S) (emb : S → Unit ⊕ S₀ ⊕ S₁ ⊕ S₂)
    (hemb : ∀ q inp work cat,
      (catBranchWork i M₀ M₁ M₂).tr (emb q) inp work cat =
        match M.tr q inp work cat with
        | .query n y => .query (emb n) (emb y)
        | .step act qb =>
          .step { act with base := { act.base with state := act.base.state.map emb } } qb)
    (cfg : CatalyticOracleCfg k S input catLen) (t : ℕ) :
    (catBranchWork i M₀ M₁ M₂).runFrom A (cfg.mapState (Option.map emb)) t =
      (M.runFrom A cfg t).mapState (Option.map emb) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [CatalyticOracleTM.runFrom_succ, ih, CatalyticOracleTM.runFrom_succ]
    set c := M.runFrom A cfg t
    dsimp only [CatalyticOracleTM.step_eq]
    cases hst : c.base.tapes.state with
    | none => simp [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState, hst]
    | some q =>
      rw [mapState_inputSymbol, mapState_workTapeSymbols, mapState_catSymbol]
      simp only [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState, hst,
        Option.map_some, hemb]
      cases htr : M.tr q c.base.tapes.inputSymbol c.base.tapes.workTapeSymbols c.base.catSymbol with
      | query n y =>
        by_cases hmem : c.queryBuf ∈ A <;> simp [hmem]
      | step act qb =>
        simp [CatalyticAction.apply_eq, Action.apply]

private theorem catConfined_catBranchWork_of_step {k : ℕ} {S₀ S₁ S₂ S : Type*} {input : List Bool}
    {catLen : ℕ} {A : Set (List Bool)} (i : Fin k)
    {M₀ : CatalyticOracleTM k S₀} {M₁ : CatalyticOracleTM k S₁} {M₂ : CatalyticOracleTM k S₂}
    {M : CatalyticOracleTM k S} (emb : S → Unit ⊕ S₀ ⊕ S₁ ⊕ S₂)
    (hemb : ∀ q inp work cat,
      (catBranchWork i M₀ M₁ M₂).tr (emb q) inp work cat =
        match M.tr q inp work cat with
        | .query n y => .query (emb n) (emb y)
        | .step act qb =>
          .step { act with base := { act.base with state := act.base.state.map emb } } qb)
    {cfg₁ cfg₂ : CatalyticOracleCfg k S input catLen} {t r : ℕ}
    (hstep1 : (catBranchWork i M₀ M₁ M₂).step A (cfg₁.mapState fun _ => some (.inl ())) =
      cfg₁.mapState (Option.map emb))
    (h : CatConfined A M cfg₁ cfg₂ t r) :
    CatConfined A (catBranchWork i M₀ M₁ M₂)
      (cfg₁.mapState fun _ => some (.inl ())) (cfg₂.mapState (Option.map emb)) (t + 1) r := by
  have h0 : CatConfined A (catBranchWork i M₀ M₁ M₂)
      (cfg₁.mapState fun _ => some (.inl ())) (cfg₁.mapState (Option.map emb)) 1 r := by
    refine ⟨by rw [CatalyticOracleTM.runFrom_succ, CatalyticOracleTM.runFrom_zero, hstep1],
      fun j hj l => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact h.confined 0 (Nat.zero_le _) l
    · rw [CatalyticOracleTM.runFrom_succ, CatalyticOracleTM.runFrom_zero, hstep1]
      exact h.confined 0 (Nat.zero_le _) l
  have h1 : CatConfined A (catBranchWork i M₀ M₁ M₂)
      (cfg₁.mapState (Option.map emb)) (cfg₂.mapState (Option.map emb)) t r := by
    refine ⟨?_, fun j hj l => ?_⟩
    · rw [runFrom_catBranchWork_emb A i M₀ M₁ M₂ M emb hemb, h.reaches]
    · rw [runFrom_catBranchWork_emb A i M₀ M₁ M₂ M emb hemb]
      exact h.confined j hj l
  simpa [Nat.add_comm, max_self] using h0.trans h1

theorem catConfined_catBranchWork_none {k : ℕ} {S₀ S₁ S₂ : Type*} {input : List Bool}
    {catLen : ℕ} {A : Set (List Bool)} (i : Fin k)
    {M₀ : CatalyticOracleTM k S₀} {M₁ : CatalyticOracleTM k S₁} {M₂ : CatalyticOracleTM k S₂}
    {cfg₁ cfg₂ : CatalyticOracleCfg k S₀ input catLen} {t r : ℕ}
    (hstart : cfg₁.base.tapes.state = some M₀.q₀)
    (hsym : cfg₁.base.tapes.workTapeSymbols i = none)
    (h : CatConfined A M₀ cfg₁ cfg₂ t r) :
    CatConfined A (catBranchWork i M₀ M₁ M₂)
      (cfg₁.mapState fun _ => some (.inl ()))
      (cfg₂.mapState (Option.map (.inr ∘ .inl))) (t + 1) r := by
  refine catConfined_catBranchWork_of_step i (.inr ∘ .inl)
    (fun _ _ _ _ => by simp [catBranchWork]) ?_ h
  dsimp only [CatalyticOracleTM.step_eq]
  simp only [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState, catBranchWork,
    Cfg.workTapeSymbols]
  have hs : cfg₁.base.tapes.workTapes i (cfg₁.base.tapes.workTapePos i) = none := hsym
  simp only [hs, CatalyticAction.apply_eq, Action.apply, hstart, Option.map_some,
    Function.comp_apply, SignType.cast, add_zero, Option.toList, List.append_nil,
    moveInputPos_zero]

theorem catConfined_catBranchWork_false {k : ℕ} {S₀ S₁ S₂ : Type*} {input : List Bool}
    {catLen : ℕ} {A : Set (List Bool)} (i : Fin k)
    {M₀ : CatalyticOracleTM k S₀} {M₁ : CatalyticOracleTM k S₁} {M₂ : CatalyticOracleTM k S₂}
    {cfg₁ cfg₂ : CatalyticOracleCfg k S₁ input catLen} {t r : ℕ}
    (hstart : cfg₁.base.tapes.state = some M₁.q₀)
    (hsym : cfg₁.base.tapes.workTapeSymbols i = some false)
    (h : CatConfined A M₁ cfg₁ cfg₂ t r) :
    CatConfined A (catBranchWork i M₀ M₁ M₂)
      (cfg₁.mapState fun _ => some (.inl ()))
      (cfg₂.mapState (Option.map (.inr ∘ .inr ∘ .inl))) (t + 1) r := by
  refine catConfined_catBranchWork_of_step i (.inr ∘ .inr ∘ .inl)
    (fun _ _ _ _ => by simp [catBranchWork]) ?_ h
  dsimp only [CatalyticOracleTM.step_eq]
  simp only [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState, catBranchWork,
    Cfg.workTapeSymbols]
  have hs : cfg₁.base.tapes.workTapes i (cfg₁.base.tapes.workTapePos i) = some false := hsym
  simp only [hs, CatalyticAction.apply_eq, Action.apply, hstart, Option.map_some,
    Function.comp_apply, SignType.cast, add_zero, Option.toList, List.append_nil,
    moveInputPos_zero]

theorem catConfined_catBranchWork_true {k : ℕ} {S₀ S₁ S₂ : Type*} {input : List Bool}
    {catLen : ℕ} {A : Set (List Bool)} (i : Fin k)
    {M₀ : CatalyticOracleTM k S₀} {M₁ : CatalyticOracleTM k S₁} {M₂ : CatalyticOracleTM k S₂}
    {cfg₁ cfg₂ : CatalyticOracleCfg k S₂ input catLen} {t r : ℕ}
    (hstart : cfg₁.base.tapes.state = some M₂.q₀)
    (hsym : cfg₁.base.tapes.workTapeSymbols i = some true)
    (h : CatConfined A M₂ cfg₁ cfg₂ t r) :
    CatConfined A (catBranchWork i M₀ M₁ M₂)
      (cfg₁.mapState fun _ => some (.inl ()))
      (cfg₂.mapState (Option.map (.inr ∘ .inr ∘ .inr))) (t + 1) r := by
  refine catConfined_catBranchWork_of_step i (.inr ∘ .inr ∘ .inr)
    (fun _ _ _ _ => by simp [catBranchWork]) ?_ h
  dsimp only [CatalyticOracleTM.step_eq]
  simp only [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState, catBranchWork,
    Cfg.workTapeSymbols]
  have hs : cfg₁.base.tapes.workTapes i (cfg₁.base.tapes.workTapePos i) = some true := hsym
  simp only [hs, CatalyticAction.apply_eq, Action.apply, hstart, Option.map_some,
    Function.comp_apply, SignType.cast, add_zero, Option.toList, List.append_nil,
    moveInputPos_zero]

/-- Repeat `M_body` while work tape `i` is non-blank (`some _`); halt as soon as `work i = none`.
Because the window bound `r` is preserved across iterations, arbitrary loop counts incur ZERO
space blowup. -/
@[expose] def catWhileNonBlank {k : ℕ} {State : Type*} (i : Fin k)
    (M_body : CatalyticOracleTM k State) : CatalyticOracleTM k (Unit ⊕ State) where
  q₀ := .inl ()
  tr q inp work cat :=
    match q with
    | .inl () =>
      let next : Option (Unit ⊕ State) :=
        match work i with | none => none | some _ => some (.inr M_body.q₀)
      .step { base := ⟨0, fun _ => (none, 0), none, next⟩, catWrite := none, catMove := 0 } none
    | .inr q' =>
      match M_body.tr q' inp work cat with
      | .query n y => .query (.inr n) (.inr y)
      | .step act qb =>
        .step
          { act with
            base := { act.base with state := match act.base.state with
              | none => some (.inl ())
              | some s => some (.inr s) } }
          qb

theorem isOracleFree_catWhileNonBlank {k : ℕ} {State : Type*} (i : Fin k)
    {M_body : CatalyticOracleTM k State} (h : M_body.IsOracleFree) :
    (catWhileNonBlank i M_body).IsOracleFree := by
  rintro (⟨⟩ | q') inp work cat n y htr
  · simp [catWhileNonBlank] at htr
  · simp only [catWhileNonBlank] at htr
    cases hM : M_body.tr q' inp work cat with
    | step _ _ => simp [hM] at htr
    | query n' y' => exact h q' inp work cat n' y' hM

private theorem runFrom_catWhile_body {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (i : Fin k) (M_body : CatalyticOracleTM k State)
    (cfg : CatalyticOracleCfg k State input catLen) :
    ∀ t, (∀ j < t, (M_body.runFrom A cfg j).base.tapes.state ≠ none) →
      (catWhileNonBlank i M_body).runFrom A
        (cfg.mapState fun o => match o with | none => some (.inl ()) | some q => some (.inr q))
        t =
      (M_body.runFrom A cfg t).mapState fun o =>
        match o with | none => some (.inl ()) | some q => some (.inr q) := by
  intro t hlive
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [CatalyticOracleTM.runFrom_succ, ih (fun j hj => hlive j (by omega)),
      CatalyticOracleTM.runFrom_succ]
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hlive t (Nat.lt_succ_self t))
    set c := M_body.runFrom A cfg t
    have hq' : c.base.tapes.state = some q := hq
    dsimp only [CatalyticOracleTM.step_eq]
    rw [mapState_inputSymbol, mapState_workTapeSymbols, mapState_catSymbol]
    simp only [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState, hq',
      catWhileNonBlank]
    cases htr : M_body.tr q c.base.tapes.inputSymbol c.base.tapes.workTapeSymbols
        c.base.catSymbol with
    | query n y =>
      by_cases hmem : c.queryBuf ∈ A <;> simp [hmem]
    | step act qb =>
      simp only [CatalyticAction.apply_eq, Action.apply]

/-- Zero-space-blowup loop rule for `catWhileNonBlank`: `R` rounds each taking `≤ tRound` steps
inside window `[-r, r]` complete in `≤ R * (tRound + 1) + 1` steps inside the same window `[-r, r]`.
-/
theorem catConfined_catWhileNonBlank {k : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    {A : Set (List Bool)} (i : Fin k) (M_body : CatalyticOracleTM k State)
    (cfgs : ℕ → CatalyticOracleCfg k State input catLen) (R tRound r : ℕ)
    (hstart : ∀ m ≤ R, (cfgs m).base.tapes.state = some M_body.q₀)
    (hpos : ∀ l : Fin k, ((cfgs R).base.tapes.workTapePos l).natAbs ≤ r)
    (hcont : ∀ m < R, (cfgs m).base.tapes.workTapeSymbols i ≠ none)
    (hstop : (cfgs R).base.tapes.workTapeSymbols i = none)
    (hround : ∀ m < R, ∃ tm ≤ tRound,
      CatConfined A M_body (cfgs m) ((cfgs (m + 1)).mapState fun _ => none) tm r) :
    ∃ t ≤ R * (tRound + 1) + 1,
      CatConfined A (catWhileNonBlank i M_body)
        ((cfgs 0).mapState fun _ => some (.inl ()))
        ((cfgs R).mapState fun _ => none) t r := by
  classical
  suffices hgen : ∀ d (m : ℕ), m + d = R →
      ∃ t ≤ d * (tRound + 1) + 1,
        CatConfined A (catWhileNonBlank i M_body)
          ((cfgs m).mapState fun _ => some (.inl ()))
          ((cfgs R).mapState fun _ => none) t r from hgen R 0 (Nat.zero_add R)
  intro d
  induction d with
  | zero =>
    intro m hm
    obtain rfl : m = R := by omega
    refine ⟨1, by omega, ?_, ?_⟩
    · rw [CatalyticOracleTM.runFrom_succ, CatalyticOracleTM.runFrom_zero]
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState,
        catWhileNonBlank, Cfg.workTapeSymbols]
      have hs : (cfgs m).base.tapes.workTapes i ((cfgs m).base.tapes.workTapePos i) = none := hstop
      simp [hs, CatalyticAction.apply_eq, Action.apply, SignType.cast]
    · intro j hj l
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact hpos l
      · rw [CatalyticOracleTM.runFrom_succ, CatalyticOracleTM.runFrom_zero]
        dsimp only [CatalyticOracleTM.step_eq]
        simp only [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState,
          catWhileNonBlank, Cfg.workTapeSymbols]
        have hs : (cfgs m).base.tapes.workTapes i ((cfgs m).base.tapes.workTapePos i) = none :=
          hstop
        simpa [hs, CatalyticAction.apply_eq, Action.apply, SignType.cast] using hpos l
  | succ d ih =>
    intro m hm
    have hmlt : m < R := by omega
    obtain ⟨tm, htm_le, hrun_m⟩ := hround m hmlt
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hcont m hmlt)
    have hstep0 : (catWhileNonBlank i M_body).step A ((cfgs m).mapState fun _ => some (.inl ())) =
        (cfgs m).mapState fun o =>
          match o with | none => some (.inl ()) | some q => some (.inr q) := by
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [CatalyticOracleCfg.mapState, CatalyticCfg.mapState_eq, Cfg.mapState,
        catWhileNonBlank, Cfg.workTapeSymbols]
      have hs : (cfgs m).base.tapes.workTapes i ((cfgs m).base.tapes.workTapePos i) = some b := hb
      simp [hs, hstart m (by omega), CatalyticAction.apply_eq, Action.apply, SignType.cast]
    have hc0 : CatConfined A (catWhileNonBlank i M_body)
        ((cfgs m).mapState fun _ => some (.inl ()))
        ((cfgs m).mapState fun o => match o with | none => some (.inl ()) | some q => some (.inr q))
        1 r := by
      refine ⟨by rw [CatalyticOracleTM.runFrom_succ, CatalyticOracleTM.runFrom_zero, hstep0],
        fun j hj l => ?_⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact hrun_m.confined 0 (Nat.zero_le _) l
      · rw [CatalyticOracleTM.runFrom_succ, CatalyticOracleTM.runFrom_zero, hstep0]
        exact hrun_m.confined 0 (Nat.zero_le _) l
    have hex : ∃ j, (M_body.runFrom A (cfgs m) j).base.tapes.state = none :=
      ⟨tm, by rw [hrun_m.reaches]; rfl⟩
    set t₀ := Nat.find hex
    have ht₀_le : t₀ ≤ tm := Nat.find_min' hex (by rw [hrun_m.reaches]; rfl)
    have ht₀_halt : (M_body.runFrom A (cfgs m) t₀).base.tapes.state = none := Nat.find_spec hex
    have ht₀_live : ∀ j < t₀, (M_body.runFrom A (cfgs m) j).base.tapes.state ≠ none :=
      fun j hj => Nat.find_min hex hj
    have hrun_eq : M_body.runFrom A (cfgs m) t₀ = (cfgs (m + 1)).mapState fun _ => none := by
      rw [← hrun_m.reaches]
      exact (M_body.runFrom_eq_of_halted A (cfgs m) ht₀_le ht₀_halt).symm
    have hc1 : CatConfined A (catWhileNonBlank i M_body)
        ((cfgs m).mapState fun o => match o with | none => some (.inl ()) | some q => some (.inr q))
        ((cfgs (m + 1)).mapState fun _ => some (.inl ())) t₀ r := by
      refine ⟨?_, fun j hj l => ?_⟩
      · rw [runFrom_catWhile_body A i M_body (cfgs m) t₀ ht₀_live, hrun_eq]
        rfl
      · rw [runFrom_catWhile_body A i M_body (cfgs m) j (fun u hu => ht₀_live u (by omega))]
        exact hrun_m.confined j (by omega) l
    obtain ⟨trest, htrest_le, hcrest⟩ := ih (m + 1) (by omega)
    refine ⟨1 + t₀ + trest, ?_, ?_⟩
    · nlinarith
    · have := (hc0.trans hc1).trans hcrest
      simpa [max_self] using this

/-! ### Semantic API Lemmas -/

theorem catEmbedCfg_eq {k K : ℕ} {State : Type*} {input : List Bool} {catLen : ℕ}
    (e : Fin k ↪ Fin K) (outerTapes : Fin K → ℤ → Option Bool) (outerPos : Fin K → ℤ)
    (cfg : CatalyticOracleCfg k State input catLen) :
    catEmbedCfg e outerTapes outerPos cfg =
      let _ := Classical.decPred fun l : Fin K => ∃ j, e j = l
      { base :=
          { tapes :=
              { state := cfg.base.tapes.state
                inputPos := cfg.base.tapes.inputPos
                workTapes := fun l =>
                  if h : ∃ j, e j = l then cfg.base.tapes.workTapes h.choose else outerTapes l
                workTapePos := fun l =>
                  if h : ∃ j, e j = l then cfg.base.tapes.workTapePos h.choose else outerPos l
                output := cfg.base.tapes.output }
            catTape := cfg.base.catTape
            catPos := cfg.base.catPos }
        queryBuf := cfg.queryBuf } := rfl

theorem CatalyticOracleCfg.mapState_eq {k : ℕ} {State₁ State₂ : Type*} {input : List Bool}
    {catLen : ℕ} (f : Option State₁ → Option State₂)
    (cfg : CatalyticOracleCfg k State₁ input catLen) :
    cfg.mapState f = ⟨cfg.base.mapState f, cfg.queryBuf⟩ := rfl

theorem catBranchWork_q₀ {k : ℕ} {S₀ S₁ S₂ : Type*} (i : Fin k)
    (M₀ : CatalyticOracleTM k S₀) (M₁ : CatalyticOracleTM k S₁) (M₂ : CatalyticOracleTM k S₂) :
    (catBranchWork i M₀ M₁ M₂).q₀ = .inl () := rfl

end Papers.arxiv_2512_09374
