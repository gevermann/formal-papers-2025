module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.AdamOnePlayerNL
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Problems.STCON.Header
import CslibFrontier.Foundations.Relation.RelatesWithinSteps

/-!
# Theorem 5 (Lower Bound & Completeness): One-Player Adam `GenReach` is NL-Complete

This module formalizes the layered-graph reduction from `STCONᶜ` to one-player Adam `GenReach`
with a single singleton target (`main.tex:635–645`) and combines it with `AdamOnePlayerNL` to
establish Theorem 5 (`NL`-completeness of both `AdamGenReachOneTarget` and `AdamGenReach` under
logarithmic-space many-one reductions).

## Main definitions

* `Papers.arxiv_2509_14091.ofSTCON`: the paper's layered-graph reduction (`main.tex:635–645`).

## Main results

* `Papers.arxiv_2509_14091.ofSTCON_evWins_iff`: Eve wins `ofSTCON I` iff `I ∈ STCONᶜ`.
* `Papers.arxiv_2509_14091.computableInLogSpace_ofSTCON`: `ofSTCON` is computable in logspace.
* `Papers.arxiv_2509_14091.adamGenReachOneTarget_logSpaceComplete`: `AdamGenReachOneTarget` is
  `NL`-complete (Theorem 5).
* `Papers.arxiv_2509_14091.adamGenReach_logSpaceComplete`: `AdamGenReach` is `NL`-complete
  (Theorem 5).
-/

public section

namespace Papers.arxiv_2509_14091

open Cslib.Complexity
open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Instr
  _root_.Turing.CounterProgram.Expr _root_.Turing.MultiTapeTM

section Helpers

private theorem reachesOut_eq_branch' {P : CounterProgram} {w : List Bool} {B l neq eq : ℕ}
    {e₁ e₂ : Expr}
    (h₁ : P.instr l = lt e₁ e₂ neq (l + 1))
    (h₂ : P.instr (l + 1) = lt e₂ e₁ neq eq)
    {regs : List ℕ} (hb : ∀ z ∈ regs, z ≤ B) :
    P.ReachesOut w (P.Active B) (l, regs)
      (if e₁.eval regs = e₂.eval regs then eq else neq, regs) [] := by
  refine ReachesOut.lt h₁ hb ?_
  by_cases hlt : e₁.eval regs < e₂.eval regs
  · simp only [hlt, ↓reduceIte, show e₁.eval regs ≠ e₂.eval regs by omega]
    exact ReachesOut.refl _
  · simp only [hlt, ↓reduceIte]
    refine ReachesOut.lt h₂ hb ?_
    by_cases hgt : e₂.eval regs < e₁.eval regs
    · simp only [hgt, ↓reduceIte, show e₁.eval regs ≠ e₂.eval regs by omega]
      exact ReachesOut.refl _
    · simp only [show e₁.eval regs = e₂.eval regs by omega, lt_irrefl, ↓reduceIte]
      exact ReachesOut.refl _

private theorem reachesOut_emitRep' {P : CounterProgram} {w : List Bool} {B b u exit N : ℕ}
    {bound : Expr} {val : Bool}
    (hfor : P.CodeAt b (forCode b u bound (b + 3) exit))
    (hemit : P.instr (b + 3) = emit val (b + 2))
    (hNB : N ≤ B) (regs : List ℕ) (hu : u < regs.length)
    (hbound : ∀ k ≤ N, bound.eval (regs.set u k) = N)
    (hB : ∀ r ∈ regs, r ≤ B) :
    P.ReachesOut w (P.Active B) (b, regs) (exit, regs.set u N) (List.replicate N val) := by
  have hBset : ∀ k ≤ N, ∀ r ∈ regs.set u k, r ≤ B := by
    intro k hk r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [List.getElem_set]
    split_ifs
    · omega
    · exact hB _ (List.getElem_mem _)
  obtain ⟨regs', hreach, rfl, -⟩ := reachesOut_forCode (w := w) (N := N)
    (o := fun _ => [val]) hfor
    (fun k rs => rs = regs.set u k ∧ k ≤ N) hNB
    (by
      rintro k rs ⟨rfl, hk⟩
      exact ⟨by simp [List.getD_eq_getElem?_getD, hu], hbound k hk,
        by simp [hu], hBset k hk⟩)
    (by
      rintro k hk rs ⟨rfl, -⟩
      refine ⟨regs.set u k, ReachesOut.emit hemit (hBset k hk.le) (ReachesOut.refl _),
        by simp [List.getD_eq_getElem?_getD, hu], hBset k hk.le,
        by simp [List.set_set], by omega⟩)
    regs hB ⟨rfl, Nat.zero_le _⟩
  rw [List.flatMap_def, List.map_const', List.length_range,
    List.flatten_replicate_singleton] at hreach
  exact hreach

end Helpers

section NLHardness

/-- Adjacency matrix of the paper's layered-graph reduction (`main.tex:635–645`) on `ℕ` indices.
Vertices `0 .. n * (n + 1) - 1` represent `(u, layer)` at index `layer * n + u`,
`top = n * (n + 1)` is `⊤`, and `bot = n * (n + 1) + 1` is `⊥`. -/
private def ofSTCONEntry (I : STCONInstance) (x y : ℕ) : Bool :=
  let n := I.n
  let M := n * (n + 1)
  if x < M then
    if y < M then
      decide (y / n = x / n + 1) &&
        if h : x % n < n ∧ y % n < n then I.adj ⟨x % n, h.1⟩ ⟨y % n, h.2⟩ else false
    else if y = M then
      decide (x % n = I.t.val)
    else if y = M + 1 then
      decide (x % n ≠ I.t.val)
    else false
  else if x = M then
    decide (y = M)
  else if x = M + 1 then
    decide (y = M + 1)
  else false

/-- The paper's layered-graph reduction from `STCON` to one-player Adam `GenReach` with a single
singleton target `{⊥}` (`main.tex:635–645`). -/
def ofSTCON (I : STCONInstance) : GenReachGame where
  numVerts := I.n * (I.n + 1) + 2
  adj a b := ofSTCONEntry I a.val b.val
  deadlockFree := by
    intro a
    by_cases haM : a.val < I.n * (I.n + 1)
    · by_cases hat : a.val % I.n = I.t.val
      · refine ⟨⟨I.n * (I.n + 1), by omega⟩, ?_⟩
        simp [ofSTCONEntry, haM, hat]
      · refine ⟨⟨I.n * (I.n + 1) + 1, by omega⟩, ?_⟩
        simp [ofSTCONEntry, haM, hat]
    · by_cases htop : a.val = I.n * (I.n + 1)
      · refine ⟨⟨I.n * (I.n + 1), by omega⟩, ?_⟩
        simp [ofSTCONEntry, htop]
      · have hbot : a.val = I.n * (I.n + 1) + 1 := by have := a.isLt; omega
        refine ⟨⟨I.n * (I.n + 1) + 1, by omega⟩, ?_⟩
        simp [ofSTCONEntry, hbot]
  isEve _ := false
  start := ⟨I.s.val, by
    have := I.s.isLt
    have : I.n ≤ I.n * (I.n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega⟩
  numTargets := 1
  targets _ v := decide (v.val = I.n * (I.n + 1) + 1)

private def ofSTCONLayer (I : STCONInstance) (u : Fin I.n) (k : Fin (I.n + 1)) :
    Fin (ofSTCON I).numVerts :=
  ⟨k.val * I.n + u.val, by
    have hu := u.isLt
    have hk := k.isLt
    dsimp [ofSTCON]
    have h1 : k.val * I.n + u.val < I.n * (I.n + 1) := by
      calc k.val * I.n + u.val < k.val * I.n + I.n := Nat.add_lt_add_left hu _
        _ = (k.val + 1) * I.n := by ring
        _ ≤ (I.n + 1) * I.n := Nat.mul_le_mul_right _ hk
        _ = I.n * (I.n + 1) := by ring
    omega⟩

private def ofSTCONTop (I : STCONInstance) : Fin (ofSTCON I).numVerts :=
  ⟨I.n * (I.n + 1), by dsimp [ofSTCON]; omega⟩

private theorem ofSTCON_isAdamOnly (I : STCONInstance) : (ofSTCON I).IsAdamOnly :=
  fun _ => rfl

private theorem ofSTCON_targetFamily_card (I : STCONInstance) :
    (ofSTCON I).targetFamily.card = 1 := by
  have hfam : (ofSTCON I).targetFamily =
      {(ofSTCON I).targetSet ⟨0, by dsimp [ofSTCON]; omega⟩} := by
    ext F
    simp only [GenReachGame.mem_targetFamily, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i = ⟨0, by dsimp [ofSTCON]; omega⟩ :=
        Fin.ext (by have := i.isLt; dsimp [ofSTCON] at this ⊢; omega)
      rw [hi]
    · rintro rfl; exact ⟨⟨0, by dsimp [ofSTCON]; omega⟩, rfl⟩
  rw [hfam, Finset.card_singleton]

/-- Semantic correctness (`main.tex:643–645`): Eve wins `ofSTCON I` iff `t` is not reachable from
`s` in `I`. -/
theorem ofSTCON_evWins_iff (I : STCONInstance) :
    (ofSTCON I).EvWinsGenReach ↔ I ∈ STCONᶜ := by
  let M := I.n * (I.n + 1)
  have hn : 0 < I.n := I.n_pos
  have hAdamPath : (ofSTCON I).EvWinsGenReach ↔
      ∀ π : ℕ → Fin (ofSTCON I).numVerts, (ofSTCON I).IsPathFrom (ofSTCON I).start π →
        ∀ F ∈ (ofSTCON I).targetFamily, ∃ k, π k ∈ F := by
    constructor
    · rintro ⟨σ, hσ⟩ π hπ
      have hfun : (ofSTCON I).play σ ((ofSTCON I).adamStrategyOfPath hπ) (ofSTCON I).start = π :=
        funext ((ofSTCON I).play_adamStrategyOfPath (ofSTCON_isAdamOnly I) hπ σ)
      simpa [GenReachGame.visits_iff, hfun] using hσ ((ofSTCON I).adamStrategyOfPath hπ)
    · intro hall
      exact ⟨(ofSTCON I).defaultEveStrategy, fun τ => hall _ ((ofSTCON I).isPathFrom_play _ _ _)⟩
  rw [hAdamPath, Set.mem_compl_iff, mem_STCON]
  constructor
  · intro hWin hReach
    obtain ⟨m, hm, hsteps⟩ := (Relation.reflTransGen_iff_relatesWithinSteps
      (N := I.n - 1) (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)).mp hReach
    have hwalk : ∀ {a b : Fin I.n} {k : ℕ},
        Relation.RelatesInSteps I.Adj a b k →
        ∃ f : Fin (k + 1) → Fin I.n,
          f ⟨0, Nat.zero_lt_succ k⟩ = a ∧ f ⟨k, Nat.lt_succ_self k⟩ = b ∧
          ∀ j (hj : j < k), I.adj (f ⟨j, by omega⟩) (f ⟨j + 1, by omega⟩) = true := by
      intro a b k h
      induction h with
      | refl =>
        exact ⟨fun _ => a, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      | @tail y z k _ hyz ih =>
        obtain ⟨f, hf0, hfk, hf⟩ := ih
        refine ⟨fun j => if hj : j.val ≤ k then f ⟨j.val, by omega⟩ else z, ?_, ?_, ?_⟩
        · simpa using hf0
        · simp
        · intro j hj
          by_cases hjk : j < k
          · simp only [show j ≤ k by omega, show j + 1 ≤ k by omega, ↓reduceDIte]
            exact hf j hjk
          · have hjeq : j = k := by omega
            simp only [hjeq, le_refl, show ¬ k + 1 ≤ k by omega, ↓reduceDIte, hfk]
            exact hyz
    obtain ⟨f, hf0, hfm, hf⟩ := hwalk hsteps
    let π : ℕ → Fin (ofSTCON I).numVerts := fun j =>
      if hj : j ≤ m then ofSTCONLayer I (f ⟨j, by omega⟩) ⟨j, by omega⟩
      else ofSTCONTop I
    have hπ : (ofSTCON I).IsPathFrom (ofSTCON I).start π := by
      refine ⟨?_, fun j => ?_⟩
      · simp only [π, Nat.zero_le, ↓reduceDIte, ofSTCONLayer, zero_mul, zero_add]
        ext; change (f ⟨0, Nat.zero_lt_succ m⟩).val = I.s.val; rw [hf0]
      · by_cases h1 : j + 1 ≤ m
        · have h0 : j ≤ m := by omega
          simp only [π, h0, h1, ↓reduceDIte]
          change ofSTCONEntry I (j * I.n + (f ⟨j, by omega⟩).val)
            ((j + 1) * I.n + (f ⟨j + 1, by omega⟩).val) = true
          have hx_lt : j * I.n + (f ⟨j, by omega⟩).val < M := by
            have := (f ⟨j, by omega⟩).isLt
            calc j * I.n + (f ⟨j, by omega⟩).val < j * I.n + I.n := Nat.add_lt_add_left this _
              _ = (j + 1) * I.n := by ring
              _ ≤ (I.n + 1) * I.n := Nat.mul_le_mul_right _ (by omega)
              _ = M := by dsimp [M]; ring
          have hy_lt : (j + 1) * I.n + (f ⟨j + 1, by omega⟩).val < M := by
            have := (f ⟨j + 1, by omega⟩).isLt
            calc (j + 1) * I.n + (f ⟨j + 1, by omega⟩).val
                < (j + 1) * I.n + I.n := Nat.add_lt_add_left this _
              _ = (j + 2) * I.n := by ring
              _ ≤ (I.n + 1) * I.n := Nat.mul_le_mul_right _ (by omega)
              _ = M := by dsimp [M]; ring
          have hxdiv : (j * I.n + (f ⟨j, by omega⟩).val) / I.n = j := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn,
              Nat.div_eq_of_lt (f ⟨j, by omega⟩).isLt, Nat.zero_add]
          have hydiv : ((j + 1) * I.n + (f ⟨j + 1, by omega⟩).val) / I.n = j + 1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn,
              Nat.div_eq_of_lt (f ⟨j + 1, by omega⟩).isLt, Nat.zero_add]
          have hxmod : (j * I.n + (f ⟨j, by omega⟩).val) % I.n = (f ⟨j, by omega⟩).val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (f ⟨j, by omega⟩).isLt]
          have hymod : ((j + 1) * I.n + (f ⟨j + 1, by omega⟩).val) % I.n =
              (f ⟨j + 1, by omega⟩).val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (f ⟨j + 1, by omega⟩).isLt]
          simp only [ofSTCONEntry, M, hx_lt, hy_lt, ↓reduceIte, hxdiv, hydiv, decide_true,
            Bool.true_and, hxmod, hymod, (f ⟨j, by omega⟩).isLt, (f ⟨j + 1, by omega⟩).isLt,
            and_self, ↓reduceDIte]
          exact hf j (by omega)
        · by_cases h0 : j ≤ m
          · have hjm : j = m := by omega
            simp only [π, h0, ↓reduceDIte, h1]
            change ofSTCONEntry I (j * I.n + (f ⟨j, by omega⟩).val) M = true
            have hx_lt : j * I.n + (f ⟨j, by omega⟩).val < M := by
              have := (f ⟨j, by omega⟩).isLt
              calc j * I.n + (f ⟨j, by omega⟩).val < j * I.n + I.n := Nat.add_lt_add_left this _
                _ = (j + 1) * I.n := by ring
                _ ≤ (I.n + 1) * I.n := Nat.mul_le_mul_right _ (by omega)
                _ = M := by dsimp [M]; ring
            have hfj : (f ⟨j, by omega⟩).val = I.t.val := by
              have hidx : (⟨j, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
                Fin.ext hjm
              rw [hidx, hfm]
            have hxmod : (j * I.n + (f ⟨j, by omega⟩).val) % I.n = I.t.val := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (f ⟨j, by omega⟩).isLt, hfj]
            simp only [ofSTCONEntry, M, hx_lt, lt_irrefl, ↓reduceIte, hxmod, decide_true]
          · simp only [π, h0, h1, ↓reduceDIte]
            change ofSTCONEntry I M M = true
            simp [ofSTCONEntry, M]
    obtain ⟨k, hk⟩ := hWin π hπ ((ofSTCON I).targetSet ⟨0, by dsimp [ofSTCON]; omega⟩)
      ((ofSTCON I).mem_targetFamily.mpr ⟨⟨0, by dsimp [ofSTCON]; omega⟩, rfl⟩)
    rw [GenReachGame.mem_targetSet] at hk
    simp only [ofSTCON, decide_eq_true_eq] at hk
    by_cases hkm : k ≤ m
    · simp only [π, hkm, ↓reduceDIte, ofSTCONLayer] at hk
      have := (f ⟨k, by omega⟩).isLt
      have hlt : k * I.n + (f ⟨k, by omega⟩).val < M := by
        calc k * I.n + (f ⟨k, by omega⟩).val < k * I.n + I.n := Nat.add_lt_add_left this _
          _ = (k + 1) * I.n := by ring
          _ ≤ (I.n + 1) * I.n := Nat.mul_le_mul_right _ (by omega)
          _ = M := by dsimp [M]; ring
      dsimp [M] at hlt; omega
    · simp only [π, hkm, ↓reduceDIte, ofSTCONTop] at hk
      omega
  · intro hNoReach π hπ F hF
    obtain ⟨i, rfl⟩ := (ofSTCON I).mem_targetFamily.mp hF
    have hinv : ∀ k, (∃ j ≤ k, (π j).val = M + 1) ∨
        (k ≤ I.n ∧ ∃ u : Fin I.n, (π k).val = k * I.n + u.val ∧
          Relation.ReflTransGen I.Adj I.s u) := by
      intro k
      induction k with
      | zero =>
        right
        refine ⟨Nat.zero_le _, I.s, ?_, .refl⟩
        rw [hπ.1]; simp [ofSTCON]
      | succ k ih =>
        rcases ih with ⟨j, hj, hbot⟩ | ⟨hk, u, hπk, hreach⟩
        · exact Or.inl ⟨j, by omega, hbot⟩
        · have hadj : ofSTCONEntry I (π k).val (π (k + 1)).val = true := hπ.2 k
          have hu_ne_t : u ≠ I.t := fun heq => hNoReach (heq ▸ hreach)
          have hxk_lt : (π k).val < M := by
            rw [hπk]
            calc k * I.n + u.val < k * I.n + I.n := Nat.add_lt_add_left u.isLt _
              _ = (k + 1) * I.n := by ring
              _ ≤ (I.n + 1) * I.n := Nat.mul_le_mul_right _ (by omega)
              _ = M := by dsimp [M]; ring
          have hxk_div : (π k).val / I.n = k := by
            rw [hπk, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn,
              Nat.div_eq_of_lt u.isLt, Nat.zero_add]
          have hxk_mod : (π k).val % I.n = u.val := by
            rw [hπk, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt u.isLt]
          simp only [ofSTCONEntry, M, hxk_lt, ↓reduceIte] at hadj
          by_cases hyM : (π (k + 1)).val < I.n * (I.n + 1)
          · simp only [hyM, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hadj
            obtain ⟨hdiv_eq, hstep⟩ := hadj
            have hv_lt : (π (k + 1)).val % I.n < I.n := Nat.mod_lt _ hn
            simp only [hxk_mod, u.isLt, hv_lt, and_self, ↓reduceDIte] at hstep
            have hdiv : (π (k + 1)).val / I.n = k + 1 := by omega
            have hk1_le : k + 1 ≤ I.n := by
              have hdiv_lt : (π (k + 1)).val / I.n < I.n + 1 := Nat.div_lt_of_lt_mul hyM
              omega
            refine Or.inr ⟨hk1_le, ⟨(π (k + 1)).val % I.n, hv_lt⟩, ?_, hreach.tail hstep⟩
            have hdm := Nat.div_add_mod (π (k + 1)).val I.n
            rw [hdiv] at hdm
            linarith
          · by_cases hytop : (π (k + 1)).val = I.n * (I.n + 1)
            · simp only [hytop, lt_irrefl, ↓reduceIte, decide_eq_true_eq, hxk_mod] at hadj
              exact absurd (Fin.ext hadj) hu_ne_t
            · have hybot : (π (k + 1)).val = M + 1 := by
                have := (π (k + 1)).isLt; dsimp [ofSTCON, M] at this ⊢; omega
              exact Or.inl ⟨k + 1, le_rfl, hybot⟩
    rcases hinv (I.n + 1) with ⟨j, -, hbot⟩ | ⟨habs, -⟩
    · exact ⟨j, by rw [GenReachGame.mem_targetSet]; simpa [ofSTCON, M] using hbot⟩
    · omega

/-- Semantic equivalence for `AdamGenReachOneTarget` (`main.tex:643–645`). -/
theorem ofSTCON_mem_adamGenReachOneTarget_iff (I : STCONInstance) :
    ofSTCON I ∈ AdamGenReachOneTarget ↔ I ∈ STCONᶜ := by
  simp [mem_AdamGenReachOneTarget_iff, ofSTCON_isAdamOnly, ofSTCON_targetFamily_card,
    ofSTCON_evWins_iff]

/-- Semantic equivalence for `AdamGenReach` (`main.tex:643–645`). -/
theorem ofSTCON_mem_adamGenReach_iff (I : STCONInstance) :
    ofSTCON I ∈ AdamGenReach ↔ I ∈ STCONᶜ := by
  simp [mem_AdamGenReach_iff, ofSTCON_isAdamOnly, ofSTCON_evWins_iff]

/-! #### Logspace transducer for `ofSTCON` -/

private def stconBodyOffExpr : Expr :=
  add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)

/-- Deterministic logspace counter program writing `(ofSTCON I).encode`.
Registers: `[n, s, t, M, x, y]` where `M = n * (n + 1)`. -/
private def ofSTCONWriter : CounterProgram where
  code := List.flatten [
    STCONInstance.headerCode 0,
    [assign 3 (mul (reg 0) (add (reg 0) (const 1))) 7],
    forCode 7 4 (add (reg 3) (const 2)) 10 11, [emit true 9, emit false 12],
    forCode 12 4 (reg 1) 15 16, [emit true 14, emit false 17],
    [emit true 18, emit false 19],
    forCode 19 4 (add (reg 3) (const 2)) 22 41,
    forCode 22 5 (add (reg 3) (const 2)) 25 21,
    [lt (reg 4) (reg 3) 28 26,
     lt (reg 4) (reg 5) 39 27,
     lt (reg 5) (reg 4) 39 40,
     lt (reg 5) (reg 3) 34 29,
     lt (reg 3) (reg 5) 32 30,
     lt (mod (reg 4) (reg 0)) (reg 2) 39 31,
     lt (reg 2) (mod (reg 4) (reg 0)) 39 40,
     lt (mod (reg 4) (reg 0)) (reg 2) 40 33,
     lt (reg 2) (mod (reg 4) (reg 0)) 40 39,
     lt (div (reg 5) (reg 0)) (add (div (reg 4) (reg 0)) (const 1)) 39 35,
     lt (add (div (reg 4) (reg 0)) (const 1)) (div (reg 5) (reg 0)) 39 36,
     read (add stconBodyOffExpr
       (add (mul (mod (reg 4) (reg 0)) (reg 0)) (mod (reg 5) (reg 0)))) 40 39 39,
     emit false 24,
     emit false 24,
     emit false 24,
     emit true 24],
    forCode 41 4 (add (reg 3) (const 2)) 44 45, [emit false 43],
    forCode 45 4 (add (reg 3) (const 1)) 48 49, [emit false 47, emit true 50, halt []]]
  registers := 6

private theorem reachesOut_ofSTCONEntry (I : STCONInstance) {B x y : ℕ}
    (hBM : I.n * (I.n + 1) + 2 ≤ B)
    (hx : x < I.n * (I.n + 1) + 2) (hy : y < I.n * (I.n + 1) + 2) :
    ofSTCONWriter.ReachesOut I.encode (ofSTCONWriter.Active B)
      (25, [I.n, I.s.val, I.t.val, I.n * (I.n + 1), x, y])
      (24, [I.n, I.s.val, I.t.val, I.n * (I.n + 1), x, y]) [ofSTCONEntry I x y] := by
  have hn : 0 < I.n := I.n_pos
  have hs := I.s.isLt
  have ht := I.t.isLt
  set M := I.n * (I.n + 1)
  have hnM : I.n ≤ M := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  set rs := [I.n, I.s.val, I.t.val, M, x, y]
  have hb : ∀ z ∈ rs, z ≤ B := by
    intro z hz
    simp only [rs, M, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hEmF : ofSTCONWriter.ReachesOut I.encode (ofSTCONWriter.Active B) (39, rs) (24, rs)
      [false] :=
    ReachesOut.emit (show ofSTCONWriter.instr 39 = _ from rfl) hb (ReachesOut.refl _)
  have hEmT : ofSTCONWriter.ReachesOut I.encode (ofSTCONWriter.Active B) (40, rs) (24, rs)
      [true] :=
    ReachesOut.emit (show ofSTCONWriter.instr 40 = _ from rfl) hb (ReachesOut.refl _)
  refine ReachesOut.lt (show ofSTCONWriter.instr 25 = _ from rfl) hb ?_
  simp only [eval_reg, rs, List.getD_cons_zero, List.getD_cons_succ]
  by_cases hxM : x < M
  · simp only [hxM, ↓reduceIte]
    refine ReachesOut.lt (show ofSTCONWriter.instr 28 = _ from rfl) hb ?_
    simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ]
    by_cases hyM : y < M
    · simp only [hyM, ↓reduceIte]
      have h34 := reachesOut_eq_branch' (P := ofSTCONWriter) (w := I.encode) (B := B)
        (l := 34) (neq := 39) (eq := 36)
        (e₁ := div (reg 5) (reg 0)) (e₂ := add (div (reg 4) (reg 0)) (const 1)) rfl rfl hb
      simp only [eval_div, eval_add, eval_reg, eval_const, rs,
        List.getD_cons_zero, List.getD_cons_succ] at h34
      by_cases hdiv : y / I.n = x / I.n + 1
      · rw [ite_eq_left hdiv] at h34
        refine h34.trans (ReachesOut.read (show ofSTCONWriter.instr 36 = _ from rfl) hb ?_)
        have hxm : x % I.n < I.n := Nat.mod_lt _ hn
        have hym : y % I.n < I.n := Nat.mod_lt _ hn
        have hpos : (add stconBodyOffExpr
            (add (mul (mod (reg 4) (reg 0)) (reg 0)) (mod (reg 5) (reg 0)))).eval rs =
            I.n + I.s.val + I.t.val + 3 + (x % I.n * I.n + y % I.n) := by
          simp [stconBodyOffExpr, rs]
        rw [hpos, I.getElem?_encode_matrix hxm hym]
        cases hadj : I.adj ⟨x % I.n, hxm⟩ ⟨y % I.n, hym⟩
        · simpa [readLabel] using hEmF.of_eq
            (by simp [ofSTCONEntry, M, hxM, hyM, hdiv, hxm, hym, hadj])
        · simpa [readLabel] using hEmT.of_eq
            (by simp [ofSTCONEntry, M, hxM, hyM, hdiv, hxm, hym, hadj])
      · rw [ite_eq_right hdiv] at h34
        exact (h34.trans hEmF).of_eq (by simp [ofSTCONEntry, M, hxM, hyM, hdiv])
    · simp only [hyM, ↓reduceIte]
      refine ReachesOut.lt (show ofSTCONWriter.instr 29 = _ from rfl) hb ?_
      simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ]
      by_cases hygt : M < y
      · have hybot : y = M + 1 := by dsimp [M] at *; omega
        simp only [hygt, ↓reduceIte]
        have h32 := reachesOut_eq_branch' (P := ofSTCONWriter) (w := I.encode) (B := B)
          (l := 32) (neq := 40) (eq := 39)
          (e₁ := mod (reg 4) (reg 0)) (e₂ := reg 2) rfl rfl hb
        simp only [eval_mod, eval_reg, rs, List.getD_cons_zero, List.getD_cons_succ] at h32
        by_cases hmod : x % I.n = I.t.val
        · rw [ite_eq_left hmod] at h32
          exact (h32.trans hEmF).of_eq
            (by simp [ofSTCONEntry, M, hxM, hybot, hmod])
        · rw [ite_eq_right hmod] at h32
          exact (h32.trans hEmT).of_eq
            (by simp [ofSTCONEntry, M, hxM, hybot, hmod])
      · have hytop : y = M := by omega
        simp only [hygt, ↓reduceIte]
        have h30 := reachesOut_eq_branch' (P := ofSTCONWriter) (w := I.encode) (B := B)
          (l := 30) (neq := 39) (eq := 40)
          (e₁ := mod (reg 4) (reg 0)) (e₂ := reg 2) rfl rfl hb
        simp only [eval_mod, eval_reg, rs, List.getD_cons_zero, List.getD_cons_succ] at h30
        by_cases hmod : x % I.n = I.t.val
        · rw [ite_eq_left hmod] at h30
          exact (h30.trans hEmT).of_eq (by simp [ofSTCONEntry, M, hxM, hytop, hmod])
        · rw [ite_eq_right hmod] at h30
          exact (h30.trans hEmF).of_eq (by simp [ofSTCONEntry, M, hxM, hytop, hmod])
  · simp only [hxM, ↓reduceIte]
    have h26 := reachesOut_eq_branch' (P := ofSTCONWriter) (w := I.encode) (B := B)
      (l := 26) (neq := 39) (eq := 40) (e₁ := reg 4) (e₂ := reg 5) rfl rfl hb
    simp only [eval_reg, rs, List.getD_cons_zero, List.getD_cons_succ] at h26
    have hx_cases : x = M ∨ x = M + 1 := by dsimp [M] at *; omega
    rcases hx_cases with hxeq | hxeq
    · by_cases hxy : x = y
      · rw [ite_eq_left hxy] at h26
        exact (h26.trans hEmT).of_eq (by simp [ofSTCONEntry, M, hxeq, ← hxy])
      · rw [ite_eq_right hxy] at h26
        have hyne : y ≠ M := by omega
        exact (h26.trans hEmF).of_eq (by simp [ofSTCONEntry, M, hxeq, hyne])
    · by_cases hxy : x = y
      · rw [ite_eq_left hxy] at h26
        exact (h26.trans hEmT).of_eq (by simp [ofSTCONEntry, M, hxeq, ← hxy])
      · rw [ite_eq_right hxy] at h26
        have hyne : y ≠ M + 1 := by omega
        exact (h26.trans hEmF).of_eq (by simp [ofSTCONEntry, M, hxeq, hyne])

/-- `ofSTCON` is computable in logarithmic space. -/
theorem computableInLogSpace_ofSTCON : ComputableInLogSpace ofSTCON encSTCON encGame := by
  refine ofSTCONWriter.computableInLogSpace_of_reachesOut 2 fun I => ?_
  simp only [encSTCON_apply]
  set B := (I.encode.length + 1) ^ 2
  let M := I.n * (I.n + 1)
  let N := M + 2
  have hlen := I.length_encode
  have hn : 0 < I.n := I.n_pos
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hnM : I.n ≤ M := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hBM : N ≤ B := by
    have : I.n ≤ I.encode.length := I.n_le_length_encode
    have hL : 5 ≤ I.encode.length := by nlinarith
    have hpow : (I.encode.length + 1) ^ 2 =
        I.encode.length * I.encode.length + 2 * I.encode.length + 1 := by ring
    dsimp [N, M, B]
    nlinarith
  have hreg : ∀ {x y : ℕ}, x ≤ N → y ≤ N →
      ∀ z ∈ [I.n, I.s.val, I.t.val, M, x, y], z ≤ B := by
    intro x y hx hy z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hhdr := I.reachesOut_headerCode (P := ofSTCONWriter) (B := B) (b := 0)
    (codeAt_of_prefix ⟨_, rfl⟩) (by omega) (rest := [0, 0, 0]) (by simp)
  have hsetM : ofSTCONWriter.ReachesOut I.encode (ofSTCONWriter.Active B)
      (6, [I.n, I.s.val, I.t.val, 0, 0, 0]) (7, [I.n, I.s.val, I.t.val, M, 0, 0]) [] := by
    refine ReachesOut.assign (show ofSTCONWriter.instr 6 = _ from rfl)
      (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega) ?_
    exact ReachesOut.refl _
  have hrepN := reachesOut_emitRep' (P := ofSTCONWriter) (w := I.encode) (B := B) (b := 7) (u := 4)
    (exit := 11) (N := N) (bound := add (reg 3) (const 2)) (val := true)
    (codeAt_of_prefix ⟨_, rfl⟩) rfl hBM [I.n, I.s.val, I.t.val, M, 0, 0] (by simp)
    (fun k _ => by simp [N, M]) (hreg (Nat.zero_le _) (Nat.zero_le _))
  have hsep1 : ofSTCONWriter.ReachesOut I.encode (ofSTCONWriter.Active B)
      (11, [I.n, I.s.val, I.t.val, M, N, 0]) (12, [I.n, I.s.val, I.t.val, M, N, 0]) [false] :=
    ReachesOut.emit (show ofSTCONWriter.instr 11 = _ from rfl) (hreg le_rfl (Nat.zero_le _))
      (ReachesOut.refl _)
  have hrepS := reachesOut_emitRep' (P := ofSTCONWriter) (w := I.encode) (B := B) (b := 12) (u := 4)
    (exit := 16) (N := I.s.val) (bound := reg 1) (val := true)
    (codeAt_of_prefix ⟨_, rfl⟩) rfl (by omega) [I.n, I.s.val, I.t.val, M, N, 0] (by simp)
    (fun k _ => by simp) (hreg le_rfl (Nat.zero_le _))
  have hsep2 : ofSTCONWriter.ReachesOut I.encode (ofSTCONWriter.Active B)
      (16, [I.n, I.s.val, I.t.val, M, I.s.val, 0])
      (19, [I.n, I.s.val, I.t.val, M, I.s.val, 0]) [false, true, false] := by
    have hb := hreg (x := I.s.val) (y := 0) (by omega) (Nat.zero_le _)
    exact ReachesOut.emit (show ofSTCONWriter.instr 16 = _ from rfl) hb
      (ReachesOut.emit (show ofSTCONWriter.instr 17 = _ from rfl) hb
        (ReachesOut.emit (show ofSTCONWriter.instr 18 = _ from rfl) hb (ReachesOut.refl _)))
  have hcode1 : ofSTCONWriter.CodeAt 19 (forCode 19 4 (add (reg 3) (const 2)) 22 41) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hcode2 : ofSTCONWriter.CodeAt 22 (forCode 22 5 (add (reg 3) (const 2)) 25 21) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨regs1, hmat, yFin, rfl, -, hyFin⟩ := reachesOut_forCode (w := I.encode) (N := N)
    (o := fun x => (List.range N).map (ofSTCONEntry I x)) hcode1
    (fun x rs => ∃ y, rs = [I.n, I.s.val, I.t.val, M, x, y] ∧ x ≤ N ∧ y ≤ N) hBM
    (by
      rintro x rs ⟨y, rfl, hx, hy⟩
      exact ⟨rfl, rfl, by simp, hreg hx hy⟩)
    (by
      rintro x hx rs ⟨y0, rfl, -, hy0⟩
      obtain ⟨rs', hrow, rfl, -⟩ := reachesOut_forCode (w := I.encode) (N := N)
        (o := fun y => [ofSTCONEntry I x y]) hcode2
        (fun y rs => rs = [I.n, I.s.val, I.t.val, M, x, y] ∧ y ≤ N) hBM
        (by
          rintro y rs ⟨rfl, hy⟩
          exact ⟨rfl, rfl, by simp, hreg hx.le hy⟩)
        (by
          rintro y hy rs ⟨rfl, -⟩
          exact ⟨_, by simpa [M] using reachesOut_ofSTCONEntry I hBM hx hy, rfl,
            hreg hx.le hy.le, by simp, hy⟩)
        [I.n, I.s.val, I.t.val, M, x, y0] (hreg hx.le hy0) ⟨by simp, Nat.zero_le _⟩
      refine ⟨_, ?_, rfl, hreg hx.le le_rfl, N, by simp, hx, le_rfl⟩
      rwa [← List.map_eq_flatMap] at hrow)
    [I.n, I.s.val, I.t.val, M, I.s.val, 0] (hreg (by omega) (Nat.zero_le _))
    ⟨0, by simp, Nat.zero_le _, Nat.zero_le _⟩
  have hrepEve := reachesOut_emitRep' (P := ofSTCONWriter) (w := I.encode) (B := B) (b := 41)
    (u := 4) (exit := 45) (N := N) (bound := add (reg 3) (const 2)) (val := false)
    (codeAt_of_prefix ⟨_, rfl⟩) rfl hBM [I.n, I.s.val, I.t.val, M, N, yFin] (by simp)
    (fun k _ => by simp [N, M]) (hreg le_rfl hyFin)
  have hrepTar := reachesOut_emitRep' (P := ofSTCONWriter) (w := I.encode) (B := B) (b := 45)
    (u := 4) (exit := 49) (N := M + 1) (bound := add (reg 3) (const 1)) (val := false)
    (codeAt_of_prefix ⟨_, rfl⟩) rfl (by omega) [I.n, I.s.val, I.t.val, M, N, yFin] (by simp)
    (fun k _ => by simp [M]) (hreg le_rfl hyFin)
  have hlast : ofSTCONWriter.ReachesOut I.encode (ofSTCONWriter.Active B)
      (49, [I.n, I.s.val, I.t.val, M, M + 1, yFin])
      (50, [I.n, I.s.val, I.t.val, M, M + 1, yFin]) [true] :=
    ReachesOut.emit (show ofSTCONWriter.instr 49 = _ from rfl) (hreg (by omega) hyFin)
      (ReachesOut.refl _)
  have hchain := hhdr.trans (hsetM.trans (hrepN.trans (hsep1.trans
    (hrepS.trans (hsep2.trans (hmat.trans (hrepEve.trans (hrepTar.trans hlast))))))))
  refine ⟨(50, [I.n, I.s.val, I.t.val, M, M + 1, yFin]), _, [], hchain, rfl, ?_,
    hreg (by omega) hyFin⟩
  rw [encGame_apply, GenReachGame.encode_eq_append, GenReachGame.adjBits_eq_adjacencyMatrix,
    adjacencyMatrix_eq_flatMap (ofSTCON I).adj (ofSTCONEntry I) (fun _ _ => rfl)]
  have heve : (ofSTCON I).isEveBits = List.replicate N false := by
    apply List.ext_getElem (by rw [GenReachGame.length_isEveBits]; simp [ofSTCON, N, M])
    intro i hi _
    simp [GenReachGame.isEveBits_eq_map, ofSTCON]
  have htar : (ofSTCON I).targetBits = List.replicate (M + 1) false ++ [true] := by
    apply List.ext_getElem (by rw [GenReachGame.length_targetBits]; simp [ofSTCON, M])
    intro i hi _
    have hiN : i < N := by
      rw [GenReachGame.length_targetBits] at hi
      simp [ofSTCON, N, M] at hi ⊢; omega
    have hget := (ofSTCON I).getD_targetBits ⟨0, by dsimp [ofSTCON]; omega⟩ ⟨i, hiN⟩
    simp only [zero_mul, zero_add] at hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hget
    change (ofSTCON I).targetBits[i] = _ at hget
    rw [hget]
    by_cases hlt : i < M + 1
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
      simp [ofSTCON, M, show i ≠ M + 1 by omega]
    · have heq : i = M + 1 := by omega
      rw [List.getElem_append_right (by simp; omega)]
      simp [ofSTCON, M, heq]
  rw [heve, htar]
  simp [ofSTCON, N, M, List.append_assoc]

/-- Theorem 5 (`NL`-completeness, single target): one-player Adam `GenReach` with `|F| = 1` is
`NL`-complete under logarithmic-space many-one reductions (`main.tex:597–645`). -/
theorem adamGenReachOneTarget_logSpaceComplete :
    LogSpaceComplete NL encGame AdamGenReachOneTarget :=
  ⟨adamGenReachOneTarget_mem_NL,
    STCON.compl_logSpaceComplete.2.trans
      ⟨ofSTCON, computableInLogSpace_ofSTCON,
        fun I => (ofSTCON_mem_adamGenReachOneTarget_iff I).symm⟩⟩

/-- Theorem 5 (`NL`-completeness): one-player Adam `GenReach` is `NL`-complete under
logarithmic-space many-one reductions (`main.tex:597–645`). -/
theorem adamGenReach_logSpaceComplete : LogSpaceComplete NL encGame AdamGenReach :=
  ⟨adamGenReach_mem_NL,
    STCON.compl_logSpaceComplete.2.trans
      ⟨ofSTCON, computableInLogSpace_ofSTCON, fun I => (ofSTCON_mem_adamGenReach_iff I).symm⟩⟩

end NLHardness

end Papers.arxiv_2509_14091
