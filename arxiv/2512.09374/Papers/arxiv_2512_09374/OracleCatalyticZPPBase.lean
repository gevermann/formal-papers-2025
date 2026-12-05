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

public import Papers.arxiv_2512_09374.OracleCatalyticDefs
import Papers.arxiv_2512_09374.OracleCatalyticSim
import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Error Relativized Simulation of `CL^A` (`lemma:clzp`, `oracle.tex:3-48`)

This module provides state-reindexing and finite counting utilities for catalytic machines, and
proves `CLWithOracle_subset_ZPPWithOracle` (`lemma:clzp`, `oracle.tex:3-48`): `CL^A ⊆ ZPP^A` for
every oracle language `A`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability

/-! ### 1. Reindexing States to `Fin nQ` and General Counting Helpers -/

section StateReindex

/-- Reindex the state type of a `CatalyticAction` along an equivalence `e : S₁ ≃ S₂`. -/
@[expose] def reindexAction {k : ℕ} {S₁ S₂ : Type*} (e : S₁ ≃ S₂)
    (act : CatalyticAction k S₁) : CatalyticAction k S₂ where
  base := { act.base with state := act.base.state.map e }
  catWrite := act.catWrite
  catMove := act.catMove

/-- Reindex the state type of a `CatalyticTM` along an equivalence `e : S₁ ≃ S₂`. -/
@[expose] def reindexTM {k : ℕ} {S₁ S₂ : Type*} (e : S₁ ≃ S₂)
    (M : CatalyticTM k S₁) : CatalyticTM k S₂ where
  q₀ := e M.q₀
  tr q inp wk cat := reindexAction e (M.tr (e.symm q) inp wk cat)

/-- Reindex the state type of a `CatalyticOracleTM` along an equivalence `e : S₁ ≃ S₂`. -/
@[expose] def reindexOracleTM {k : ℕ} {S₁ S₂ : Type*} (e : S₁ ≃ S₂)
    (M : CatalyticOracleTM k S₁) : CatalyticOracleTM k S₂ where
  q₀ := e M.q₀
  tr q inp wk cat :=
    match M.tr (e.symm q) inp wk cat with
    | .step act qb => .step (reindexAction e act) qb
    | .query nN nY => .query (e nN) (e nY)

theorem runFrom_reindexTM {k catLen : ℕ} {S₁ S₂ : Type*} {inp : List Bool}
    (e : S₁ ≃ S₂) (M : CatalyticTM k S₁) (cfg : CatalyticCfg k S₁ inp catLen) (t : ℕ) :
    (reindexTM e M).runFrom (cfg.mapState (Option.map e)) t =
      (M.runFrom cfg t).mapState (Option.map e) := by
  induction t with
  | zero => simp [CatalyticTM.runFrom_eq]
  | succ t ih =>
    rw [CatalyticTM.runFrom_succ, ih, CatalyticTM.runFrom_succ]
    unfold reindexTM; dsimp only [CatalyticTM.step_eq]
    cases hq : (M.runFrom cfg t).tapes.state with
    | none => simp [CatalyticCfg.mapState_eq, Cfg.mapState, hq]
    | some q =>
      simp only [CatalyticCfg.mapState_eq, Cfg.mapState, hq, Option.map_some, e.symm_apply_apply]
      change (reindexAction e (M.tr q (M.runFrom cfg t).tapes.inputSymbol
        (M.runFrom cfg t).tapes.workTapeSymbols (M.runFrom cfg t).catSymbol)).apply
        ((M.runFrom cfg t).mapState (Option.map e)) = _
      rfl

theorem run_reindexTM {k catLen : ℕ} {S₁ S₂ : Type*} {inp : List Bool}
    (e : S₁ ≃ S₂) (M : CatalyticTM k S₁) (τ : Fin catLen → Bool) (t : ℕ) :
    (reindexTM e M).run inp τ t = (M.run inp τ t).mapState (Option.map e) := by
  simpa [CatalyticTM.run_eq, CatalyticTM.initCfg_eq, CatalyticCfg.init_eq, CatalyticCfg.mapState_eq,
    Cfg.init, Cfg.mapState, reindexTM] using runFrom_reindexTM e M (M.initCfg inp τ) t

theorem workSpace_reindexTM {k catLen : ℕ} {S₁ S₂ : Type*} {inp : List Bool}
    (e : S₁ ≃ S₂) (M : CatalyticTM k S₁) (τ : Fin catLen → Bool) (t : ℕ) :
    (reindexTM e M).workSpace ((reindexTM e M).initCfg inp τ) t =
      M.workSpace (M.initCfg inp τ) t := by
  refine Finset.sum_congr rfl fun i _ => congrArg Finset.card ?_
  ext z; simp only [CatalyticTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range]
  constructor <;> rintro ⟨j, hj, rfl⟩ <;> refine ⟨j, hj, ?_⟩
  · have h := run_reindexTM (inp := inp) e M τ j
    exact (congrArg (fun c => c.tapes.workTapePos i) h).symm
  · have h := run_reindexTM (inp := inp) e M τ j
    exact congrArg (fun c => c.tapes.workTapePos i) h

theorem runFrom_reindexOracleTM {k catLen : ℕ} {S₁ S₂ : Type*} {inp : List Bool}
    (e : S₁ ≃ S₂) (A : Set (List Bool)) (M : CatalyticOracleTM k S₁)
    (cfg : CatalyticOracleCfg k S₁ inp catLen) (t : ℕ) :
    (reindexOracleTM e M).runFrom A ⟨cfg.base.mapState (Option.map e), cfg.queryBuf⟩ t =
      ⟨(M.runFrom A cfg t).base.mapState (Option.map e), (M.runFrom A cfg t).queryBuf⟩ := by
  classical
  induction t with
  | zero => simp [CatalyticOracleTM.runFrom_eq]
  | succ t ih =>
    rw [CatalyticOracleTM.runFrom_succ, ih, CatalyticOracleTM.runFrom_succ]
    unfold reindexOracleTM; dsimp only [CatalyticOracleTM.step_eq]
    cases hq : (M.runFrom A cfg t).base.tapes.state with
    | none => simp [CatalyticCfg.mapState_eq, Cfg.mapState, hq]
    | some q =>
      simp only [CatalyticCfg.mapState_eq, Cfg.mapState, hq, Option.map_some, e.symm_apply_apply]
      change (match
          (match M.tr q (M.runFrom A cfg t).base.tapes.inputSymbol
              (M.runFrom A cfg t).base.tapes.workTapeSymbols
              (M.runFrom A cfg t).base.catSymbol with
            | .step act qb => CatalyticOracleAction.step (reindexAction e act) qb
            | .query nN nY => .query (e nN) (e nY)) with
        | .step act qb =>
          CatalyticOracleCfg.mk (act.apply ((M.runFrom A cfg t).base.mapState (Option.map e)))
            ((M.runFrom A cfg t).queryBuf ++ qb.toList)
        | .query nextNo nextYes =>
          CatalyticOracleCfg.mk { ((M.runFrom A cfg t).base.mapState (Option.map e)) with
              tapes := { ((M.runFrom A cfg t).base.mapState (Option.map e)).tapes with
                state := some (if (M.runFrom A cfg t).queryBuf ∈ A then nextYes else nextNo) } }
            []) = _
      cases htr : M.tr q (M.runFrom A cfg t).base.tapes.inputSymbol
          (M.runFrom A cfg t).base.tapes.workTapeSymbols (M.runFrom A cfg t).base.catSymbol with
      | step act qb => rfl
      | query nN nY =>
        by_cases hm : (M.runFrom A cfg t).queryBuf ∈ A <;>
          simp [hm, CatalyticCfg.mapState_eq, Cfg.mapState]

theorem run_reindexOracleTM {k catLen : ℕ} {S₁ S₂ : Type*} {inp : List Bool}
    (e : S₁ ≃ S₂) (A : Set (List Bool)) (M : CatalyticOracleTM k S₁)
    (τ : Fin catLen → Bool) (t : ℕ) :
    (reindexOracleTM e M).run A inp τ t =
      ⟨(M.run A inp τ t).base.mapState (Option.map e), (M.run A inp τ t).queryBuf⟩ := by
  simpa [CatalyticOracleTM.run_eq, CatalyticOracleTM.initCfg_eq, CatalyticOracleCfg.init_eq,
    CatalyticCfg.init_eq, CatalyticCfg.mapState_eq, Cfg.init, Cfg.mapState, reindexOracleTM] using
    runFrom_reindexOracleTM e A M (M.initCfg inp τ) t

theorem computes_reindexOracleTM {k catLen t s : ℕ} {S₁ S₂ : Type*} {inp out : List Bool}
    (e : S₁ ≃ S₂) {A : Set (List Bool)} {M : CatalyticOracleTM k S₁}
    (h : M.ComputesCatalyticallyWithOracle A inp catLen out t s) :
    (reindexOracleTM e M).ComputesCatalyticallyWithOracle A inp catLen out t s := by
  intro τ
  obtain ⟨hhalt, hout, hcat, hws⟩ := h τ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [run_reindexOracleTM]; simp [CatalyticCfg.mapState_eq, Cfg.mapState, hhalt]
  · rw [run_reindexOracleTM]; exact hout
  · rw [run_reindexOracleTM]; exact hcat
  · have hws_eq : (reindexOracleTM e M).workSpace A ((reindexOracleTM e M).initCfg inp τ) t =
        M.workSpace A (M.initCfg inp τ) t := by
      refine Finset.sum_congr rfl fun i _ => congrArg Finset.card ?_
      ext z; simp only [CatalyticOracleTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range]
      constructor <;> rintro ⟨j, hj, rfl⟩ <;> refine ⟨j, hj, ?_⟩
      · exact (congrArg (fun c => c.base.tapes.workTapePos i)
          (run_reindexOracleTM (inp := inp) e A M τ j)).symm
      · exact congrArg (fun c => c.base.tapes.workTapePos i)
          (run_reindexOracleTM (inp := inp) e A M τ j)
    rw [hws_eq]; exact hws

/-- Any function into a finite codomain whose fibers have size at most `2` satisfies
`Fintype.card α ≤ 2 * Fintype.card β`. -/
theorem card_le_two_mul_of_fiber_le_two {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β)
    (hf : ∀ x₁ x₂ x₃ : α, f x₁ = f x₂ → f x₁ = f x₃ → x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃) :
    Fintype.card α ≤ 2 * Fintype.card β := by
  classical
  have hpart : Fintype.card α = ∑ y : β, (Finset.univ.filter fun x : α => f x = y).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  rw [hpart]
  calc ∑ y : β, (Finset.univ.filter fun x : α => f x = y).card
      ≤ ∑ _y : β, 2 := Finset.sum_le_sum fun y _ => by
        by_contra hgt
        push Not at hgt
        have h3 : 3 ≤ (Finset.univ.filter fun x : α => f x = y).card := hgt
        obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
        rw [Finset.card_eq_three] at hs_card
        obtain ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩ := hs_card
        have hm1 := (Finset.mem_filter.mp
          (hs_sub (by simp : x₁ ∈ ({x₁, x₂, x₃} : Finset α)))).2
        have hm2 := (Finset.mem_filter.mp
          (hs_sub (by simp : x₂ ∈ ({x₁, x₂, x₃} : Finset α)))).2
        have hm3 := (Finset.mem_filter.mp
          (hs_sub (by simp : x₃ ∈ ({x₁, x₂, x₃} : Finset α)))).2
        rcases hf x₁ x₂ x₃ (hm1.trans hm2.symm) (hm1.trans hm3.symm) with rfl | rfl | rfl
        · exact h12 rfl
        · exact h13 rfl
        · exact h23 rfl
    _ = 2 * Fintype.card β := by simp [mul_comm]

/-- Bit strings of length at most `L`, equipped with a canonical `Fintype` instance. -/
@[ext] structure BoundedBits (L : ℕ) where
  /-- Underlying bit list. -/
  val : List Bool
  /-- Length bound. -/
  len_le : val.length ≤ L

/-- Equivalence between `BoundedBits L` and `Σ m : Fin (L + 1), Fin m.val → Bool`. -/
@[expose] def boundedBitsEquiv (L : ℕ) :
    BoundedBits L ≃ (Σ m : Fin (L + 1), Fin m.val → Bool) where
  toFun b := ⟨⟨b.val.length, Nat.lt_succ_of_le b.len_le⟩, fun i => b.val[i.val]'i.isLt⟩
  invFun p := ⟨List.ofFn p.2, by rw [List.length_ofFn]; exact Nat.lt_succ_iff.mp p.1.isLt⟩
  left_inv b := by
    ext : 1
    exact List.ext_getElem (by simp) fun i h1 h2 => by simp
  right_inv p := by
    rcases p with ⟨⟨m, hm⟩, f⟩
    have hseg : ∀ (m₁ m₂ : ℕ) (h₁ : m₁ < L + 1) (h₂ : m₂ < L + 1)
        (f₁ : Fin m₁ → Bool) (f₂ : Fin m₂ → Bool),
        m₁ = m₂ → (∀ i (hi₁ : i < m₁) (hi₂ : i < m₂), f₁ ⟨i, hi₁⟩ = f₂ ⟨i, hi₂⟩) →
        (⟨⟨m₁, h₁⟩, f₁⟩ : Σ n : Fin (L + 1), Fin n.val → Bool) = ⟨⟨m₂, h₂⟩, f₂⟩ := by
      rintro m₁ m₂ h₁ h₂ f₁ f₂ rfl hf
      congr 1; funext ⟨i, hi⟩; exact hf i hi hi
    exact hseg _ m _ hm _ f List.length_ofFn fun i hi₁ hi₂ => by simp

noncomputable instance instFintypeBoundedBits (L : ℕ) : Fintype (BoundedBits L) :=
  Fintype.ofEquiv (Σ m : Fin (L + 1), Fin m.val → Bool) (boundedBitsEquiv L).symm

/-- Number of bit strings of length at most `L` is at most `2 ^ (L + 1)`. -/
theorem card_boundedBits_le (L : ℕ) :
    Fintype.card (BoundedBits L) ≤ 2 ^ (L + 1) := by
  calc Fintype.card (BoundedBits L)
      = Fintype.card (Σ m : Fin (L + 1), Fin m.val → Bool) :=
        Fintype.card_congr (boundedBitsEquiv L)
    _ = ∑ m : Fin (L + 1), 2 ^ m.val := by simp [Fintype.card_sigma]
    _ = ∑ m ∈ Finset.range (L + 1), 2 ^ m :=
        Fin.sum_univ_eq_sum_range (fun m => 2 ^ m) (L + 1)
    _ ≤ 2 ^ (L + 1) := by
      have hgeom : ∀ n, ∑ m ∈ Finset.range n, 2 ^ m + 1 = 2 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have := hgeom (L + 1); omega

end StateReindex

/-! ### 2. `lemma:clzp`: `CL^A ⊆ ZPP^A` (`oracle.tex:3-48`) -/

section LemmaCLZP

private def cfgCore {k catLen : ℕ} {State : Type*} {inp : List Bool}
    (cfg : CatalyticOracleCfg k State inp catLen) :
    CatalyticOracleCore k State inp.length catLen where
  state := cfg.base.tapes.state
  inputPos := cfg.base.tapes.inputPos
  storage := cfg.base.tapes.storage
  catPos := cfg.base.catPos
  catTape := cfg.base.catTape

private def isQueryCfg {k catLen : ℕ} {State : Type*} {inp : List Bool}
    (M : CatalyticOracleTM k State) (cfg : CatalyticOracleCfg k State inp catLen) : Prop :=
  ∃ q nN nY, cfg.base.tapes.state = some q ∧
    M.tr q cfg.base.tapes.inputSymbol cfg.base.tapes.workTapeSymbols cfg.base.catSymbol =
      .query nN nY

private theorem core_step_eq_of_not_query {k catLen : ℕ} {State : Type*} {inp : List Bool}
    (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    {c₁ c₂ : CatalyticOracleCfg k State inp catLen}
    (hcore : cfgCore c₁ = cfgCore c₂) (hnq : ¬ isQueryCfg M c₁) :
    cfgCore (M.step A c₁) = cfgCore (M.step A c₂) := by
  have hst : c₁.base.tapes.state = c₂.base.tapes.state :=
    congrArg CatalyticOracleCore.state hcore
  have hip : c₁.base.tapes.inputPos = c₂.base.tapes.inputPos :=
    congrArg CatalyticOracleCore.inputPos hcore
  have hstor : c₁.base.tapes.storage = c₂.base.tapes.storage :=
    congrArg CatalyticOracleCore.storage hcore
  have hwt : c₁.base.tapes.workTapes = c₂.base.tapes.workTapes :=
    congrArg Storage.workTapes hstor
  have hwp : c₁.base.tapes.workTapePos = c₂.base.tapes.workTapePos :=
    congrArg Storage.workTapePos hstor
  have hcp : c₁.base.catPos = c₂.base.catPos := congrArg CatalyticOracleCore.catPos hcore
  have hct : c₁.base.catTape = c₂.base.catTape := congrArg CatalyticOracleCore.catTape hcore
  have hinS : c₁.base.tapes.inputSymbol = c₂.base.tapes.inputSymbol := by
    unfold Cfg.inputSymbol; simp [hip]
  have hwkS : c₁.base.tapes.workTapeSymbols = c₂.base.tapes.workTapeSymbols := by
    funext i; unfold Cfg.workTapeSymbols; rw [hwt, hwp]
  have hctS : c₁.base.catSymbol = c₂.base.catSymbol := by
    dsimp only [CatalyticCfg.catSymbol_eq]; simp [hcp, hct]
  dsimp only [CatalyticOracleTM.step_eq]
  cases hq : c₁.base.tapes.state with
  | none =>
    have hq2 : c₂.base.tapes.state = none := hst.symm.trans hq
    simp [hq2, hcore]
  | some q =>
    have hq2 : c₂.base.tapes.state = some q := hst.symm.trans hq
    rw [hq2, ← hinS, ← hwkS, ← hctS]
    dsimp only
    cases htr : M.tr q c₁.base.tapes.inputSymbol c₁.base.tapes.workTapeSymbols
        c₁.base.catSymbol with
    | query nN nY => exact absurd ⟨q, nN, nY, hq, htr⟩ hnq
    | step act qb =>
      ext <;> simp [cfgCore, Cfg.storage, CatalyticAction.apply_eq, Action.apply,
        hip, hwt, hwp, hcp, hct]

private theorem core_runFrom_eq_of_no_query {k catLen : ℕ} {State : Type*} {inp : List Bool}
    (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    {c₁ c₂ : CatalyticOracleCfg k State inp catLen}
    (hcore : cfgCore c₁ = cfgCore c₂) {m : ℕ}
    (hnq : ∀ d < m, ¬ isQueryCfg M (M.runFrom A c₁ d)) :
    cfgCore (M.runFrom A c₁ m) = cfgCore (M.runFrom A c₂ m) := by
  induction m with
  | zero => simpa using hcore
  | succ m ih =>
    rw [CatalyticOracleTM.runFrom_succ, CatalyticOracleTM.runFrom_succ]
    exact core_step_eq_of_not_query A M (ih fun d hd => hnq d (by omega))
      (hnq m (Nat.lt_succ_self m))

private theorem core_and_qbuf_runFrom_eq {k catLen : ℕ} {State : Type*} {inp : List Bool}
    (A : Set (List Bool)) (M : CatalyticOracleTM k State)
    {c₁ c₂ : CatalyticOracleCfg k State inp catLen}
    (hcore : cfgCore c₁ = cfgCore c₂) (hqb : c₁.queryBuf = c₂.queryBuf) (d : ℕ) :
    cfgCore (M.runFrom A c₁ d) = cfgCore (M.runFrom A c₂ d) ∧
    (M.runFrom A c₁ d).queryBuf = (M.runFrom A c₂ d).queryBuf := by
  classical
  induction d with
  | zero => exact ⟨hcore, hqb⟩
  | succ d ih =>
    obtain ⟨hc, hq⟩ := ih
    rw [CatalyticOracleTM.runFrom_succ, CatalyticOracleTM.runFrom_succ]
    set a₁ := M.runFrom A c₁ d
    set a₂ := M.runFrom A c₂ d
    have hst : a₁.base.tapes.state = a₂.base.tapes.state :=
      congrArg CatalyticOracleCore.state hc
    have hip : a₁.base.tapes.inputPos = a₂.base.tapes.inputPos :=
      congrArg CatalyticOracleCore.inputPos hc
    have hstor : a₁.base.tapes.storage = a₂.base.tapes.storage :=
      congrArg CatalyticOracleCore.storage hc
    have hwt : a₁.base.tapes.workTapes = a₂.base.tapes.workTapes :=
      congrArg Storage.workTapes hstor
    have hwp : a₁.base.tapes.workTapePos = a₂.base.tapes.workTapePos :=
      congrArg Storage.workTapePos hstor
    have hcp : a₁.base.catPos = a₂.base.catPos := congrArg CatalyticOracleCore.catPos hc
    have hct : a₁.base.catTape = a₂.base.catTape := congrArg CatalyticOracleCore.catTape hc
    have hinS : a₁.base.tapes.inputSymbol = a₂.base.tapes.inputSymbol := by
      unfold Cfg.inputSymbol; simp [hip]
    have hwkS : a₁.base.tapes.workTapeSymbols = a₂.base.tapes.workTapeSymbols := by
      funext i; unfold Cfg.workTapeSymbols; rw [hwt, hwp]
    have hctS : a₁.base.catSymbol = a₂.base.catSymbol := by
      dsimp only [CatalyticCfg.catSymbol_eq]; simp [hcp, hct]
    dsimp only [CatalyticOracleTM.step_eq]
    cases hqa : a₁.base.tapes.state with
    | none =>
      have hqb2 : a₂.base.tapes.state = none := hst.symm.trans hqa
      simp [hqb2, hc, hq]
    | some q =>
      have hqb2 : a₂.base.tapes.state = some q := hst.symm.trans hqa
      rw [hqb2, ← hinS, ← hwkS, ← hctS]
      dsimp only
      cases M.tr q a₁.base.tapes.inputSymbol a₁.base.tapes.workTapeSymbols
          a₁.base.catSymbol with
      | step act qb =>
        refine ⟨?_, by simp [hq]⟩
        ext <;> simp [cfgCore, Cfg.storage, CatalyticAction.apply_eq, Action.apply,
          hip, hwt, hwp, hcp, hct]
      | query nN nY =>
        refine ⟨?_, rfl⟩
        ext <;> simp [cfgCore, Cfg.storage, hq, hip, hwt, hwp, hcp, hct]

/-- Expected halting time bound for a `CatalyticOracleTM` computing catalytically on `inp`. -/
private theorem sum_haltTime_oracle_le {k catLen t s : ℕ} {State : Type} [Fintype State]
    {A : Set (List Bool)} {M : CatalyticOracleTM k State} {inp out : List Bool}
    (hcomp : M.ComputesCatalyticallyWithOracle A inp catLen out t s) :
    let haltTime : (Fin catLen → Bool) → ℕ := fun τ =>
      Nat.find (⟨t, (hcomp τ).1⟩ : ∃ u, (M.run A inp τ u).base.tapes.state = none)
    ∑ τ : Fin catLen → Bool, haltTime τ ≤
      (2 * (inp.length + 2) * storageBound Bool State k (k * s) * (catLen + 2)) *
        2 ^ catLen := by
  classical
  intro haltTime
  have hhalt : ∀ τ, (M.run A inp τ (haltTime τ)).base.tapes.state = none :=
    fun τ => Nat.find_spec (⟨t, (hcomp τ).1⟩ : ∃ u, (M.run A inp τ u).base.tapes.state = none)
  have hle_t : ∀ τ, haltTime τ ≤ t :=
    fun τ => Nat.find_min'
      (⟨t, (hcomp τ).1⟩ : ∃ u, (M.run A inp τ u).base.tapes.state = none) (hcomp τ).1
  have hmin : ∀ τ u, u < haltTime τ → (M.run A inp τ u).base.tapes.state ≠ none :=
    fun τ u hu => Nat.find_min _ hu
  have hcat_halt : ∀ τ u, haltTime τ ≤ u → (M.run A inp τ u).base.catTape = τ := by
    intro τ u hu
    have h1 := M.runFrom_eq_of_halted A (M.initCfg inp τ) hu (hhalt τ)
    have h2 := M.runFrom_eq_of_halted A (M.initCfg inp τ) (hle_t τ) (hhalt τ)
    change (M.runFrom A (M.initCfg inp τ) u).base.catTape = τ
    rw [h1, ← h2]
    exact (hcomp τ).2.2.1
  let CoreFin := Fin (inp.length + 2) × BoundedStorage Bool State (fun _ : Fin k => s) ×
    Fin (catLen + 2) × (Fin catLen → Bool)
  let proj : (Σ τ : Fin catLen → Bool, Fin (haltTime τ)) → CoreFin := fun ⟨τ, u⟩ =>
    let c := M.run A inp τ u.val
    (c.base.tapes.inputPos, c.base.tapes.storage.toBounded (fun _ => s),
      c.base.catPos, c.base.catTape)
  have hcore_of_proj : ∀ x y : (Σ τ : Fin catLen → Bool, Fin (haltTime τ)),
      proj x = proj y → cfgCore (M.run A inp x.1 x.2.val) = cfgCore (M.run A inp y.1 y.2.val) := by
    rintro ⟨τ₁, u₁⟩ ⟨τ₂, u₂⟩ hxy
    have hip : (M.run A inp τ₁ u₁.val).base.tapes.inputPos =
        (M.run A inp τ₂ u₂.val).base.tapes.inputPos := congrArg Prod.fst hxy
    have hstor_b : (M.run A inp τ₁ u₁.val).base.tapes.storage.toBounded (fun _ => s) =
        (M.run A inp τ₂ u₂.val).base.tapes.storage.toBounded (fun _ => s) :=
      congrArg (fun p => p.2.1) hxy
    have hcp : (M.run A inp τ₁ u₁.val).base.catPos =
        (M.run A inp τ₂ u₂.val).base.catPos := congrArg (fun p => p.2.2.1) hxy
    have hct : (M.run A inp τ₁ u₁.val).base.catTape =
        (M.run A inp τ₂ u₂.val).base.catTape := congrArg (fun p => p.2.2.2) hxy
    have hf1 : (M.run A inp τ₁ u₁.val).base.tapes.storage.FitsIn (fun _ => s) :=
      M.storage_fitsIn A τ₁ (hcomp τ₁).2.2.2 (u₁.isLt.le.trans (hle_t τ₁))
    have hf2 : (M.run A inp τ₂ u₂.val).base.tapes.storage.FitsIn (fun _ => s) :=
      M.storage_fitsIn A τ₂ (hcomp τ₂).2.2.2 (u₂.isLt.le.trans (hle_t τ₂))
    have hstor := Storage.toBounded_injOn (fun _ : Fin k => s) hf1 hf2 hstor_b
    have hst : (M.run A inp τ₁ u₁.val).base.tapes.state =
        (M.run A inp τ₂ u₂.val).base.tapes.state :=
      congrArg Storage.state hstor
    exact CatalyticOracleCore.ext hst hip hstor hcp hct
  have heq_of_core_qbuf : ∀ (x y : Σ τ : Fin catLen → Bool, Fin (haltTime τ)) (d : ℕ),
      x.2.val + d ≤ haltTime x.1 → y.2.val + d ≤ haltTime y.1 →
      cfgCore (M.run A inp x.1 (x.2.val + d)) = cfgCore (M.run A inp y.1 (y.2.val + d)) →
      (M.run A inp x.1 (x.2.val + d)).queryBuf = (M.run A inp y.1 (y.2.val + d)).queryBuf →
      x = y := by
    rintro ⟨τ₁, u₁⟩ ⟨τ₂, u₂⟩ d hd1 hd2 hc hqb
    dsimp only at hd1 hd2 hc hqb
    have hall : ∀ e, cfgCore (M.run A inp τ₁ (u₁.val + d + e)) =
        cfgCore (M.run A inp τ₂ (u₂.val + d + e)) := fun e => by
      have := (core_and_qbuf_runFrom_eq A M hc hqb e).1
      simpa [CatalyticOracleTM.run_eq, CatalyticOracleTM.runFrom_add] using this
    have hτ : τ₁ = τ₂ := by
      have hct := congrArg CatalyticOracleCore.catTape (hall t)
      dsimp only [cfgCore] at hct
      rw [hcat_halt τ₁ (u₁.val + d + t) (by have := hle_t τ₁; omega),
        hcat_halt τ₂ (u₂.val + d + t) (by have := hle_t τ₂; omega)] at hct
      exact hct
    subst hτ
    have hu : u₁ = u₂ := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
      · have hst := congrArg CatalyticOracleCore.state (hall (haltTime τ₁ - (u₂.val + d)))
        dsimp only [cfgCore] at hst
        have h1 : u₂.val + d + (haltTime τ₁ - (u₂.val + d)) = haltTime τ₁ := by omega
        rw [h1, hhalt τ₁] at hst
        exact hmin τ₁ (u₁.val + d + (haltTime τ₁ - (u₂.val + d))) (by omega) hst
      · have hst := congrArg CatalyticOracleCore.state (hall (haltTime τ₁ - (u₁.val + d)))
        dsimp only [cfgCore] at hst
        have h1 : u₁.val + d + (haltTime τ₁ - (u₁.val + d)) = haltTime τ₁ := by omega
        rw [h1, hhalt τ₁] at hst
        exact hmin τ₁ (u₂.val + d + (haltTime τ₁ - (u₁.val + d))) (by omega) hst.symm
    subst hu; rfl
  have hfiber : ∀ x₁ x₂ x₃ : (Σ τ : Fin catLen → Bool, Fin (haltTime τ)),
      proj x₁ = proj x₂ → proj x₁ = proj x₃ → x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
    intro x₁ x₂ x₃ h12 h13
    have hc12 := hcore_of_proj x₁ x₂ h12
    have hc13 := hcore_of_proj x₁ x₃ h13
    by_cases hex : ∃ d, isQueryCfg M (M.runFrom A (M.run A inp x₁.1 x₁.2.val) d) ∧
        d < haltTime x₁.1 - x₁.2.val
    · let d₀ := Nat.find hex
      have hd₀_spec : isQueryCfg M (M.runFrom A (M.run A inp x₁.1 x₁.2.val) d₀) ∧
          d₀ < haltTime x₁.1 - x₁.2.val := Nat.find_spec hex
      have hnq : ∀ d < d₀, ¬ isQueryCfg M (M.runFrom A (M.run A inp x₁.1 x₁.2.val) d) := by
        intro d hd hq
        exact Nat.find_min hex hd ⟨hq, by omega⟩
      have hc12' := core_runFrom_eq_of_no_query A M hc12 hnq
      have hc13' := core_runFrom_eq_of_no_query A M hc13 hnq
      obtain ⟨q, nN, nY, hq1, htr1⟩ := hd₀_spec.1
      have hst12 : (M.run A inp x₂.1 (x₂.2.val + d₀)).base.tapes.state = some q := by
        have h1 : (M.runFrom A (M.run A inp x₁.1 x₁.2.val) d₀).base.tapes.state =
            (M.runFrom A (M.run A inp x₂.1 x₂.2.val) d₀).base.tapes.state :=
          congrArg CatalyticOracleCore.state hc12'
        have h2 : (M.runFrom A (M.run A inp x₂.1 x₂.2.val) d₀).base.tapes.state = some q :=
          h1.symm.trans hq1
        simpa [CatalyticOracleTM.run_eq, CatalyticOracleTM.runFrom_add] using h2
      have hst13 : (M.run A inp x₃.1 (x₃.2.val + d₀)).base.tapes.state = some q := by
        have h1 : (M.runFrom A (M.run A inp x₁.1 x₁.2.val) d₀).base.tapes.state =
            (M.runFrom A (M.run A inp x₃.1 x₃.2.val) d₀).base.tapes.state :=
          congrArg CatalyticOracleCore.state hc13'
        have h2 : (M.runFrom A (M.run A inp x₃.1 x₃.2.val) d₀).base.tapes.state = some q :=
          h1.symm.trans hq1
        simpa [CatalyticOracleTM.run_eq, CatalyticOracleTM.runFrom_add] using h2
      have hlt2 : x₂.2.val + d₀ < haltTime x₂.1 := by
        by_contra hge
        have hh := M.runFrom_eq_of_halted A (M.initCfg inp x₂.1)
          (by omega : haltTime x₂.1 ≤ x₂.2.val + d₀) (hhalt x₂.1)
        change (M.runFrom A (M.initCfg inp x₂.1) (x₂.2.val + d₀)).base.tapes.state = some q
          at hst12
        rw [hh] at hst12
        change (M.run A inp x₂.1 (haltTime x₂.1)).base.tapes.state = some q at hst12
        rw [hhalt x₂.1] at hst12; cases hst12
      have hlt3 : x₃.2.val + d₀ < haltTime x₃.1 := by
        by_contra hge
        have hh := M.runFrom_eq_of_halted A (M.initCfg inp x₃.1)
          (by omega : haltTime x₃.1 ≤ x₃.2.val + d₀) (hhalt x₃.1)
        change (M.runFrom A (M.initCfg inp x₃.1) (x₃.2.val + d₀)).base.tapes.state = some q
          at hst13
        rw [hh] at hst13
        change (M.run A inp x₃.1 (haltTime x₃.1)).base.tapes.state = some q at hst13
        rw [hhalt x₃.1] at hst13; cases hst13
      have hstep_q : ∀ (x : Σ τ : Fin catLen → Bool, Fin (haltTime τ)),
          cfgCore (M.run A inp x.1 (x.2.val + d₀)) = cfgCore (M.run A inp x₁.1 (x₁.2.val + d₀)) →
          (M.run A inp x.1 (x.2.val + (d₀ + 1))).queryBuf = [] ∧
          ∃ b : Bool, cfgCore (M.run A inp x.1 (x.2.val + (d₀ + 1))) =
            { cfgCore (M.run A inp x₁.1 (x₁.2.val + d₀)) with
              state := some (if b then nY else nN),
              storage := { (cfgCore (M.run A inp x₁.1 (x₁.2.val + d₀))).storage with
                state := some (if b then nY else nN) } } := by
        intro x hcx
        have hrun_eq : M.run A inp x.1 (x.2.val + (d₀ + 1)) =
            M.step A (M.run A inp x.1 (x.2.val + d₀)) := by
          rw [← Nat.add_assoc]; exact M.runFrom_succ A _ _
        rw [hrun_eq]
        set cx := M.run A inp x.1 (x.2.val + d₀)
        set c1 := M.run A inp x₁.1 (x₁.2.val + d₀)
        have hq1' : c1.base.tapes.state = some q := by
          simpa [c1, CatalyticOracleTM.run_eq, CatalyticOracleTM.runFrom_add] using hq1
        have htr1' : M.tr q c1.base.tapes.inputSymbol c1.base.tapes.workTapeSymbols
            c1.base.catSymbol = .query nN nY := by
          simpa [c1, CatalyticOracleTM.run_eq, CatalyticOracleTM.runFrom_add] using htr1
        have hstx : cx.base.tapes.state = some q :=
          (congrArg CatalyticOracleCore.state hcx).trans hq1'
        have hip : cx.base.tapes.inputPos = c1.base.tapes.inputPos :=
          congrArg CatalyticOracleCore.inputPos hcx
        have hstor : cx.base.tapes.storage = c1.base.tapes.storage :=
          congrArg CatalyticOracleCore.storage hcx
        have hwt : cx.base.tapes.workTapes = c1.base.tapes.workTapes :=
          congrArg Storage.workTapes hstor
        have hwp : cx.base.tapes.workTapePos = c1.base.tapes.workTapePos :=
          congrArg Storage.workTapePos hstor
        have hcp : cx.base.catPos = c1.base.catPos := congrArg CatalyticOracleCore.catPos hcx
        have hct : cx.base.catTape = c1.base.catTape := congrArg CatalyticOracleCore.catTape hcx
        have hinS : cx.base.tapes.inputSymbol = c1.base.tapes.inputSymbol := by
          unfold Cfg.inputSymbol; simp [hip]
        have hwkS : cx.base.tapes.workTapeSymbols = c1.base.tapes.workTapeSymbols := by
          funext i; unfold Cfg.workTapeSymbols; rw [hwt, hwp]
        have hctS : cx.base.catSymbol = c1.base.catSymbol := by
          dsimp only [CatalyticCfg.catSymbol_eq]; simp [hcp, hct]
        dsimp only [CatalyticOracleTM.step_eq]
        rw [hstx]; dsimp only
        rw [hinS, hwkS, hctS, htr1']
        refine ⟨rfl, decide (cx.queryBuf ∈ A), ?_⟩
        ext <;> simp [cfgCore, Cfg.storage, hip, hwt, hwp, hcp, hct]
      obtain ⟨hqb1, b1, hcb1⟩ := hstep_q x₁ rfl
      obtain ⟨hqb2, b2, hcb2⟩ := hstep_q x₂
        (by simpa [CatalyticOracleTM.run_eq, CatalyticOracleTM.runFrom_add] using hc12'.symm)
      obtain ⟨hqb3, b3, hcb3⟩ := hstep_q x₃
        (by simpa [CatalyticOracleTM.run_eq, CatalyticOracleTM.runFrom_add] using hc13'.symm)
      cases b1 <;> cases b2 <;> cases b3
      · exact Or.inl (heq_of_core_qbuf x₁ x₂ (d₀ + 1) (by omega) (by omega)
          (hcb1.trans hcb2.symm) (hqb1.trans hqb2.symm))
      · exact Or.inl (heq_of_core_qbuf x₁ x₂ (d₀ + 1) (by omega) (by omega)
          (hcb1.trans hcb2.symm) (hqb1.trans hqb2.symm))
      · exact Or.inr (Or.inl (heq_of_core_qbuf x₁ x₃ (d₀ + 1) (by omega) (by omega)
          (hcb1.trans hcb3.symm) (hqb1.trans hqb3.symm)))
      · exact Or.inr (Or.inr (heq_of_core_qbuf x₂ x₃ (d₀ + 1) (by omega) (by omega)
          (hcb2.trans hcb3.symm) (hqb2.trans hqb3.symm)))
      · exact Or.inr (Or.inr (heq_of_core_qbuf x₂ x₃ (d₀ + 1) (by omega) (by omega)
          (hcb2.trans hcb3.symm) (hqb2.trans hqb3.symm)))
      · exact Or.inr (Or.inl (heq_of_core_qbuf x₁ x₃ (d₀ + 1) (by omega) (by omega)
          (hcb1.trans hcb3.symm) (hqb1.trans hqb3.symm)))
      · exact Or.inl (heq_of_core_qbuf x₁ x₂ (d₀ + 1) (by omega) (by omega)
          (hcb1.trans hcb2.symm) (hqb1.trans hqb2.symm))
      · exact Or.inl (heq_of_core_qbuf x₁ x₂ (d₀ + 1) (by omega) (by omega)
          (hcb1.trans hcb2.symm) (hqb1.trans hqb2.symm))
    · push Not at hex
      have hcore_all : ∀ d ≤ haltTime x₁.1 - x₁.2.val,
          cfgCore (M.run A inp x₁.1 (x₁.2.val + d)) = cfgCore (M.run A inp x₂.1 (x₂.2.val + d)) :=
        fun d hd => by
          have := core_runFrom_eq_of_no_query (m := d) A M hc12
            (fun r hr hq => by have := hex r hq; omega)
          simpa [CatalyticOracleTM.run_eq, CatalyticOracleTM.runFrom_add] using this
      have hc_end := hcore_all (haltTime x₁.1 - x₁.2.val) le_rfl
      have h1_end : x₁.2.val + (haltTime x₁.1 - x₁.2.val) = haltTime x₁.1 := by
        have := x₁.2.isLt; omega
      rw [h1_end] at hc_end
      have hst2_none :
          (M.run A inp x₂.1 (x₂.2.val + (haltTime x₁.1 - x₁.2.val))).base.tapes.state = none := by
        have := congrArg CatalyticOracleCore.state hc_end
        dsimp only [cfgCore] at this
        rw [hhalt x₁.1] at this; exact this.symm
      have hge2 : haltTime x₂.1 ≤ x₂.2.val + (haltTime x₁.1 - x₁.2.val) := by
        by_contra hlt; push Not at hlt; exact hmin x₂.1 _ hlt hst2_none
      have hτ : x₁.1 = x₂.1 := by
        have hct := congrArg CatalyticOracleCore.catTape hc_end
        dsimp only [cfgCore] at hct
        rw [hcat_halt x₁.1 (haltTime x₁.1) le_rfl, hcat_halt x₂.1 _ hge2] at hct
        exact hct
      rcases x₁ with ⟨τ₁, u₁⟩; rcases x₂ with ⟨τ₂, u₂⟩
      dsimp only at hτ hcore_all hst2_none; subst hτ
      have hu : u₁ = u₂ := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
        · have hce := hcore_all (haltTime τ₁ - u₂.val) (by omega)
          have hst := congrArg CatalyticOracleCore.state hce
          dsimp only [cfgCore] at hst
          have h2e : u₂.val + (haltTime τ₁ - u₂.val) = haltTime τ₁ := by
            have := u₂.isLt; omega
          rw [h2e, hhalt τ₁] at hst
          exact hmin τ₁ (u₁.val + (haltTime τ₁ - u₂.val)) (by omega) hst
        · exact hmin τ₁ (u₂.val + (haltTime τ₁ - u₁.val)) (by omega) hst2_none
      subst hu; exact Or.inl rfl
  have hcard_sig : ∑ τ : Fin catLen → Bool, haltTime τ =
      Fintype.card (Σ τ : Fin catLen → Bool, Fin (haltTime τ)) := by
    simp [Fintype.card_sigma]
  rw [hcard_sig]
  refine (card_le_two_mul_of_fiber_le_two proj hfiber).trans ?_
  have hcb : Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) ≤
      storageBound Bool State k (k * s) :=
    card_boundedStorage_le (by simp [Finset.sum_const, smul_eq_mul])
  have hcf : Fintype.card CoreFin = (inp.length + 2) *
      Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) *
      (catLen + 2) * 2 ^ catLen := by
    simp only [CoreFin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    ring
  rw [hcf]
  calc 2 * ((inp.length + 2) * Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) *
        (catLen + 2) * 2 ^ catLen)
      ≤ 2 * ((inp.length + 2) * storageBound Bool State k (k * s) *
          (catLen + 2) * 2 ^ catLen) := by gcongr
    _ = 2 * (inp.length + 2) * storageBound Bool State k (k * s) *
          (catLen + 2) * 2 ^ catLen := by ring

/-- **`lemma:clzp` (`oracle.tex:3-48`)**: For any oracle language `A`, `CL^A ⊆ ZPP^A`. -/
theorem CLWithOracle_subset_ZPPWithOracle (A : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) : CLWithOracle A enc ⊆ ZPPWithOracle A enc := by
  classical
  rintro L ⟨f, ⟨pc, k, State, hfin, M, cs₁, cs₂, cc₁, cc₂, t, hM⟩, hLf⟩
  let _ : Finite State := hfin
  let _ : Fintype State := Fintype.ofFinite State
  let nQ := Fintype.card State
  let eQ : State ≃ Fin nQ := Fintype.equivFin State
  have hnQ : 0 < nQ := Fin.pos (eQ M.q₀)
  let M' : CatalyticOracleTM k (Fin nQ) := reindexOracleTM eQ M
  have hM' : ∀ a, M'.ComputesCatalyticallyWithOracle A (enc a)
      (cc₁ * pc.eval (enc a).length + cc₂) (encBool (f a)) (t a)
      (cs₁ * Nat.log2 (enc a).length + cs₂) :=
    fun a => computes_reindexOracleTM eQ (hM a)
  let pCat : Polynomial ℕ := Polynomial.C cc₁ * pc + Polynomial.C cc₂
  have hpCat_eval : ∀ n, pCat.eval n = cc₁ * pc.eval n + cc₂ := fun n => by simp [pCat]
  let E := storageBoundExp Bool k
  let B0 := storageBoundBase Bool (Fin nQ) k
  let pTime : Polynomial ℕ :=
    Polynomial.C (4 * B0 * 2 ^ (E * k * cs₂)) * (Polynomial.X + Polynomial.C 2) *
      (Polynomial.X + Polynomial.C 1) ^ (E * k * cs₁) * (pCat + Polynomial.C 2)
  have hpTime_ge : ∀ n,
      2 * (2 * (n + 2) * storageBound Bool (Fin nQ) k (k * (cs₁ * Nat.log2 n + cs₂)) *
        (pCat.eval n + 2)) ≤ pTime.eval n := by
    intro n
    have hsb := storageBound_le_base_mul_pow (Symbol := Bool) (State := Fin nQ) (k := k)
      (k * (cs₁ * Nat.log2 n + cs₂))
    have hexp : E * (k * (cs₁ * Nat.log2 n + cs₂)) =
        E * k * cs₂ + (E * k * cs₁) * Nat.log2 n := by ring
    have hpow : 2 ^ (E * (k * (cs₁ * Nat.log2 n + cs₂))) ≤
        2 ^ (E * k * cs₂) * (n + 1) ^ (E * k * cs₁) := by
      rw [hexp, pow_add]
      exact Nat.mul_le_mul_left _ (oc_two_pow_mul_log2_le (E * k * cs₁) n)
    have hsb' : storageBound Bool (Fin nQ) k (k * (cs₁ * Nat.log2 n + cs₂)) ≤
        B0 * (2 ^ (E * k * cs₂) * (n + 1) ^ (E * k * cs₁)) :=
      hsb.trans (Nat.mul_le_mul_left B0 hpow)
    simp only [pTime, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    calc 2 * (2 * (n + 2) * storageBound Bool (Fin nQ) k (k * (cs₁ * Nat.log2 n + cs₂)) *
          (pCat.eval n + 2))
        ≤ 2 * (2 * (n + 2) * (B0 * (2 ^ (E * k * cs₂) * (n + 1) ^ (E * k * cs₁))) *
          (pCat.eval n + 2)) := by gcongr
      _ = 4 * B0 * 2 ^ (E * k * cs₂) * (n + 2) * (n + 1) ^ (E * k * cs₁) *
          (pCat.eval n + 2) := by ring
  let sFn (n : ℕ) : ℕ := cs₁ * Nat.log 2 n + cs₂
  have hsFn_eq : ∀ n, sFn n = cs₁ * Nat.log2 n + cs₂ := fun n => by
    unfold sFn
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.log2_eq_log_two]
  let trTbl := trTableOf hnQ M'
  let parFn (x : α × List Bool) : FlatSimPar := ⟨enc x.1, sFn (enc x.1).length, 2⟩
  let initFn (x : α × List Bool) : FlatCatCfg :=
    flatInitCfg k M'.q₀.val (sFn (enc x.1).length) x.2
  let countFn (x : α × List Bool) : ℕ := pTime.eval (enc x.1).length
  let extractOut (flat : FlatCatCfg) : Option Bool :=
    if flat.ok && !flat.st.isSome then
      if flat.out == encBool true then some true
      else if flat.out == encBool false then some false
      else none
    else none
  let prog (x : α × List Bool) : WordQueryComp Unit (Option Bool) :=
    extractOut <$> OracleComp.iterate (countFn x)
      (flatOracleStepProg k trTbl (parFn x)) (initFn x)
  let V (x : α × List Bool) : Option Bool :=
    OracleComp.interpret (m := Id) (languageOracle A) (prog x)
  have hlog : ComputableInPolyTime (fun x : α × List Bool => Nat.log 2 (enc x.1).length)
      (encPair enc encBits) encUnary :=
    ComputableInPolyTime.unary_log_two.comp
      ((ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encBits))
  have hsPoly : ComputableInPolyTime (fun x : α × List Bool => sFn (enc x.1).length)
      (encPair enc encBits) encUnary := by unfold sFn; fun_prop
  have hparPoly : ComputableInPolyTime parFn (encPair enc encBits) encFlatSimPar := by
    unfold parFn
    have henc1 : ComputableInPolyTime (fun x : α × List Bool => enc x.1)
        (encPair enc encBits) encBits :=
      ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst enc encBits)
    fun_prop
  have hinitPoly : ComputableInPolyTime initFn (encPair enc encBits) encFlatCatCfg := by
    unfold initFn; simp_rw [flatInitCfg_eq]; fun_prop
  have hcountPoly : ComputableInPolyTime countFn (encPair enc encBits) encUnary := by
    unfold countFn
    have hlen : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encBits)
    exact (ComputableInPolyTime.unary_eval pTime).comp hlen
  have hstepPPT : IsOraclePPTOn (encPair (encPair enc encBits) encFlatCatCfg) encFlatCatCfg
      (fun pair => OracleComp.interpret ProbOracleComp.query
        (flatOracleStepProg k trTbl (parFn pair.1) pair.2)) :=
    (isOraclePPTOn_flatOracleStepProg k trTbl).preprocess
      ((hparPoly.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hsize : PolyBounded (fun x : α × List Bool => (encPair enc encBits x).length)
      (fun x => 2 * (nQ + (enc x.1).length + x.2.length + k * (2 * sFn (enc x.1).length + 1) +
        2 + countFn x) * 6 + 60) := by
    have h1 : ComputableInPolyTime
        (fun x : α × List Bool => 2 * (nQ + (enc x.1).length + x.2.length +
          k * (2 * sFn (enc x.1).length + 1) + 2 + countFn x) * 6 + 60)
        (encPair enc encBits) encUnary := by fun_prop
    exact h1.polyBounded
  have hit := IsOraclePPTOn.iterateWith_spec (input := encPair enc encBits)
    (stateEncoding := encFlatCatCfg) (count := countFn) (initial := initFn)
    (step := fun x flat => OracleComp.interpret ProbOracleComp.query
      (flatOracleStepProg k trTbl (parFn x) flat))
    hcountPoly hinitPoly hstepPPT
    (fun x i flat => FlatInv k nQ x.2.length (parFn x) i flat)
    (fun x => flatInv_init M'.q₀.isLt.le rfl)
    (fun x i flat _ hinv next hnext => flatInv_step_oracle hnQ M' hinv hnext)
    hsize
    (fun x i flat hi hinv => by
      have h1 := length_encFlatCatCfg_le_of_inv hinv
      dsimp only [parFn] at h1
      omega)
  have hextractPoly : ComputableInPolyTime extractOut encFlatCatCfg (encOption encBool) := by
    unfold extractOut; fun_prop
  have hppt : IsOraclePPTOn (encPair enc encBits) (encOption encBool)
      (fun x => OracleComp.interpret ProbOracleComp.query (prog x)) := by
    simpa only [prog, OracleComp.interpret_map, OracleComp.interpret_iterate] using
      hit.1.map hextractPoly
  refine ⟨pCat, V, ⟨prog, hppt, fun _ => rfl⟩, fun a => ?_⟩
  set n := (enc a).length
  set catLen := pCat.eval n
  have hcatLen : catLen = cc₁ * pc.eval n + cc₂ := hpCat_eval n
  set s := sFn n
  have hs_eq : s = cs₁ * Nat.log2 n + cs₂ := hsFn_eq n
  set T := pTime.eval n
  have hM'_a : M'.ComputesCatalyticallyWithOracle A (enc a) catLen (encBool (f a)) (t a) s := by
    rw [hcatLen, hs_eq]; exact hM' a
  have hmatch_all : ∀ r : Fin catLen → Bool,
      FlatMatches s
        (OracleComp.interpret (m := Id) (languageOracle A)
          (OracleComp.iterate T (flatOracleStepProg k trTbl ⟨enc a, s, 2⟩)
            (flatInitCfg k M'.q₀.val s (List.ofFn r))))
        (M'.run A (enc a) r T) := by
    intro r
    have hwsT : M'.workSpace A (M'.initCfg (enc a) r) T ≤ s := by
      rcases le_total T (t a) with hle | hle
      · exact (M'.workSpace_mono A _ hle).trans (hM'_a r).2.2.2
      · rw [M'.workSpace_eq_of_halted A _ hle (hM'_a r).1]; exact (hM'_a r).2.2.2
    have houtT : (M'.run A (enc a) r T).base.tapes.output.length ≤ 2 := by
      rcases le_total T (t a) with hle | hle
      · have hmono : ∀ a₁ b₁, a₁ ≤ b₁ →
            (M'.run A (enc a) r a₁).base.tapes.output.length ≤
            (M'.run A (enc a) r b₁).base.tapes.output.length := by
          intro a₁ b₁ hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          clear hab
          induction d with
          | zero => simp
          | succ d ih =>
            refine Nat.le_trans ih ?_
            dsimp only [CatalyticOracleTM.run_eq]
            rw [← Nat.add_assoc, CatalyticOracleTM.runFrom_succ]
            set c := M'.runFrom A (M'.initCfg (enc a) r) (a₁ + d)
            dsimp only [CatalyticOracleTM.step_eq]
            cases hst : c.base.tapes.state with
            | none => exact Nat.le_refl _
            | some q =>
              dsimp only
              cases htr : M'.tr q c.base.tapes.inputSymbol c.base.tapes.workTapeSymbols
                  c.base.catSymbol with
              | query _ _ => dsimp only; exact Nat.le_refl _
              | step act _ =>
                dsimp only [CatalyticAction.apply_eq, Action.apply]
                cases act.base.output <;> simp
        refine (hmono T (t a) hle).trans ?_
        rw [(hM'_a r).2.1]; simp
      · dsimp only [CatalyticOracleTM.run_eq]
        rw [M'.runFrom_eq_of_halted A (M'.initCfg (enc a) r) hle (hM'_a r).1]
        change (M'.run A (enc a) r (t a)).base.tapes.output.length ≤ 2
        rw [(hM'_a r).2.1]; simp
    exact flatOracle_iterate_matches hnQ A M' (enc a) r hwsT houtT
  constructor
  · intro r b hb
    have hm := hmatch_all r
    simp only [V, prog, OracleComp.interpret_map, countFn, parFn, initFn] at hb
    set flat := OracleComp.interpret (m := Id) (languageOracle A)
      (OracleComp.iterate T (flatOracleStepProg k trTbl ⟨enc a, s, 2⟩)
        (flatInitCfg k M'.q₀.val s (List.ofFn r)))
    change extractOut flat = some b at hb
    unfold extractOut at hb
    split_ifs at hb with hrun hbt hbf
    · cases hb
      have hst_none : (M'.run A (enc a) r T).base.tapes.state = none := by
        have h1 : flat.st.isSome = false := by
          have := ((Bool.and_eq_true _ _).mp hrun).2
          simpa using this
        have h2 : flat.st = none := Option.not_isSome_iff_eq_none.mp (by simp [h1])
        rw [hm.2.1] at h2; exact Option.map_eq_none_iff.mp h2
      have hout_eq : (M'.run A (enc a) r T).base.tapes.output = encBool (f a) := by
        rcases le_total T (t a) with hle | hle
        · rw [← (hM'_a r).2.1]; dsimp only [CatalyticOracleTM.run_eq]
          rw [M'.runFrom_eq_of_halted A _ hle hst_none]
        · dsimp only [CatalyticOracleTM.run_eq]
          rw [M'.runFrom_eq_of_halted A _ hle (hM'_a r).1]; exact (hM'_a r).2.1
      have hft : encBool (f a) = encBool true := by
        rw [← hout_eq, ← hm.2.2.2.2.2.2.2.2.2.2.1]; exact beq_iff_eq.mp hbt
      have hf_eq : f a = true := encBool.injective hft
      simp [hLf a, hf_eq]
    · cases hb
      have hst_none : (M'.run A (enc a) r T).base.tapes.state = none := by
        have h1 : flat.st.isSome = false := by
          have := ((Bool.and_eq_true _ _).mp hrun).2
          simpa using this
        have h2 : flat.st = none := Option.not_isSome_iff_eq_none.mp (by simp [h1])
        rw [hm.2.1] at h2; exact Option.map_eq_none_iff.mp h2
      have hout_eq : (M'.run A (enc a) r T).base.tapes.output = encBool (f a) := by
        rcases le_total T (t a) with hle | hle
        · rw [← (hM'_a r).2.1]; dsimp only [CatalyticOracleTM.run_eq]
          rw [M'.runFrom_eq_of_halted A _ hle hst_none]
        · dsimp only [CatalyticOracleTM.run_eq]
          rw [M'.runFrom_eq_of_halted A _ hle (hM'_a r).1]; exact (hM'_a r).2.1
      have hff : encBool (f a) = encBool false := by
        rw [← hout_eq, ← hm.2.2.2.2.2.2.2.2.2.2.1]; exact beq_iff_eq.mp hbf
      have hf_eq : f a = false := encBool.injective hff
      simp [hLf a, hf_eq]
  · let haltTime : (Fin catLen → Bool) → ℕ := fun r =>
      Nat.find (⟨t a, (hM'_a r).1⟩ : ∃ u, (M'.run A (enc a) r u).base.tapes.state = none)
    have hsum := sum_haltTime_oracle_le hM'_a
    have hmarkov := markov_fin_bool haltTime hsum
    have hB_le :
        2 * (2 * (n + 2) * storageBound Bool (Fin nQ) k (k * s) * (catLen + 2)) ≤ T := by
      rw [hs_eq]; exact hpTime_ge n
    refine hmarkov.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun r hr => ?_))
    have hrt : haltTime r ≤ T := ((Finset.mem_filter.mp hr).2).trans hB_le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, prog, OracleComp.interpret_map,
      countFn, parFn, initFn]
    have hm := hmatch_all r
    have hhalt_r : (M'.run A (enc a) r (haltTime r)).base.tapes.state = none :=
      Nat.find_spec (⟨t a, (hM'_a r).1⟩ : ∃ u, (M'.run A (enc a) r u).base.tapes.state = none)
    have hrun_eq : M'.run A (enc a) r T = M'.run A (enc a) r (haltTime r) :=
      M'.runFrom_eq_of_halted A _ hrt hhalt_r
    have hst_none : (M'.run A (enc a) r T).base.tapes.state = none := by
      rw [hrun_eq]; exact hhalt_r
    have hout_eq : (M'.run A (enc a) r T).base.tapes.output = encBool (f a) := by
      rcases le_total T (t a) with hle | hle
      · rw [← (hM'_a r).2.1]; dsimp only [CatalyticOracleTM.run_eq]
        rw [M'.runFrom_eq_of_halted A _ hle hst_none]
      · dsimp only [CatalyticOracleTM.run_eq]
        rw [M'.runFrom_eq_of_halted A _ hle (hM'_a r).1]; exact (hM'_a r).2.1
    change (extractOut (OracleComp.interpret (m := Id) (languageOracle A)
      (OracleComp.iterate T (flatOracleStepProg k trTbl ⟨enc a, s, 2⟩)
        (flatInitCfg k M'.q₀.val s (List.ofFn r))))).isSome = true
    unfold extractOut
    rw [hm.1, hm.2.1, hst_none, hm.2.2.2.2.2.2.2.2.2.2.1, hout_eq]
    cases f a <;> simp

end LemmaCLZP

end Papers.arxiv_2512_09374
