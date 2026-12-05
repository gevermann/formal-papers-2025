module

public import Papers.arxiv_2501_01599.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.FinCases

/-!
# Case-2 Refutation and Standing-Hypothesis Non-Vacuity for Theorem 1.3

This module provides the standalone Case-2 public zero-`sorry`, standard-Lean-axioms-only
disproof of the literal universal claim of `Theorem 1.3` (`\label{thm:wind_components}`,
`main.tex:313-330`) under ALL standing and local paper
hypotheses (`theorem_1_3_refuted : ¬ Theorem1_3LiteralStatement`), together with explicit
counterexamples (`theorem_1_3_counterexample_r_gt_1`) and the standing-hypothesis
non-vacuity witness (`standing_hypotheses_nonvacuous`).
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function

/-- Literal predicate for the universal statement of `Theorem 1.3` (`\label{thm:wind_components}`,
`main.tex:313-330`) under all standing hypotheses. -/
def Theorem1_3LiteralStatement : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym),
    3 ≤ m →
    IsNonContractibleCycle (reflexiveCycle n y) →
    ∀ w : ℕ,
      (w = 0 →
        Nonempty (homWindSubgraph x y 0).WCC ∧
        Subsingleton (homWindSubgraph x y 0).WCC ∧
        IsCyclicSubgraph
          {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = 0}) ∧
      (¬ ((∀ j, y j = .sym) ∧ ((∀ i, x i = .fwd) ∨ (∀ i, x i = .bwd))) →
        (0 < w → w * (n / primitivePeriod y) < maxRepeatR x y →
          Nonempty (homWindSubgraph x y w).WCC ∧
          Subsingleton (homWindSubgraph x y w).WCC ∧
          IsCyclicSubgraph
            {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w}) ∧
        (0 < w → w * (n / primitivePeriod y) = maxRepeatR x y →
          shiftExtendSet x y w (n / primitivePeriod y) = Finset.univ →
          Nonempty (homWindSubgraph x y w).WCC ∧
          Subsingleton (homWindSubgraph x y w).WCC ∧
          IsCyclicSubgraph
            {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w}) ∧
        (0 < w → w * (n / primitivePeriod y) = maxRepeatR x y →
          shiftExtendSet x y w (n / primitivePeriod y) ≠ Finset.univ →
          Nat.card (homWindSubgraph x y w).WCC =
            (Finset.univ \ shiftExtendSet x y w (n / primitivePeriod y)).card ∧
          ¬ IsCyclicSubgraph
            {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w}) ∧
        (maxRepeatR x y < w * (n / primitivePeriod y) →
          IsEmpty {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = w}))

/-- Helper: `reflexiveCycle 4 (fun _ ↦ .fwd)` is a non-contractible reflexive `4`-cycle. -/
theorem isNonContractibleCycle_fwd4 :
    IsNonContractibleCycle (reflexiveCycle 4 (fun _ ↦ .fwd)) := by
  refine ⟨⟨reflexiveCycle_isReflexive 4 _, by decide, ⟨?_⟩⟩, .inl (by decide)⟩
  let e : ZMod 4 ≃ Fin 4 := (@ZMod.finEquiv 4 ⟨by decide⟩).symm.toEquiv
  refine ⟨e, fun {a b} ↦ ?_⟩
  change (SimpleGraph.cycleGraph 4).Adj (e a) (e b) ↔
    a ≠ b ∧ ((reflexiveCycle 4 (fun _ ↦ .fwd)).Adj a b ∨
      (reflexiveCycle 4 (fun _ ↦ .fwd)).Adj b a)
  rw [reflexiveCycle_adj, reflexiveCycle_adj]
  obtain ⟨u, rfl⟩ := e.symm.surjective a
  obtain ⟨v, rfl⟩ := e.symm.surjective b
  simp only [Equiv.apply_symm_apply]
  have h1 : ∀ z : Fin 4, (e.symm z + 1 : ZMod 4) = e.symm (z + 1) := by decide
  rw [h1 u, h1 v]
  have hinj : ∀ a b : Fin 4, e.symm a = e.symm b ↔ a = b := fun a b ↦ e.symm.injective.eq_iff
  rw [hinj u v, hinj v u, hinj v (u + 1), hinj u (v + 1)]
  revert u v; decide

/-- Target 5-cycle `y5CE = +++--` (`s = 5, r = 1`) for standing-hypothesis non-vacuity. -/
def y5CE : ZMod 5 → OrientationSym
  | 0 => .fwd
  | 1 => .fwd
  | 2 => .fwd
  | 3 => .bwd
  | 4 => .bwd

/-- Instance 6-cycle `x6CE = +++--+` (`m = 6, R = 1, w = 1`) for standing-hypothesis
non-vacuity and `r = 1` counterexample. -/
def x6CE : ZMod 6 → OrientationSym
  | 0 => .fwd
  | 1 => .fwd
  | 2 => .fwd
  | 3 => .bwd
  | 4 => .bwd
  | 5 => .fwd

theorem isNonContractibleCycle_y5CE :
    IsNonContractibleCycle (reflexiveCycle 5 y5CE) := by
  refine ⟨⟨reflexiveCycle_isReflexive 5 y5CE, by decide, ⟨?_⟩⟩, .inl (by decide)⟩
  let e : ZMod 5 ≃ Fin 5 := (@ZMod.finEquiv 5 ⟨by decide⟩).symm.toEquiv
  refine ⟨e, fun {a b} ↦ ?_⟩
  change (SimpleGraph.cycleGraph 5).Adj (e a) (e b) ↔
    a ≠ b ∧ ((reflexiveCycle 5 y5CE).Adj a b ∨ (reflexiveCycle 5 y5CE).Adj b a)
  rw [reflexiveCycle_adj, reflexiveCycle_adj]
  obtain ⟨u, rfl⟩ := e.symm.surjective a
  obtain ⟨v, rfl⟩ := e.symm.surjective b
  simp only [Equiv.apply_symm_apply]
  have h1 : ∀ z : Fin 5, (e.symm z + 1 : ZMod 5) = e.symm (z + 1) := by decide
  rw [h1 u, h1 v]
  have hinj : ∀ a b : Fin 5, e.symm a = e.symm b ↔ a = b := fun a b ↦ e.symm.injective.eq_iff
  rw [hinj u v, hinj v u, hinj v (u + 1), hinj u (v + 1)]
  revert u v; decide

private theorem primitivePeriod_y5CE : primitivePeriod y5CE = 5 := by
  rw [primitivePeriod_def, Nat.find_eq_iff]
  refine ⟨⟨by decide, fun j ↦ ?_⟩, fun k hk ⟨_, hper⟩ ↦ ?_⟩
  · have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
    rw [h5, add_zero]
  · have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · exact absurd (hper 2) (by decide)
    · exact absurd (hper 1) (by decide)
    · exact absurd (hper 0) (by decide)
    · exact absurd (hper 0) (by decide)

private theorem subwordStar_le_five_of_y5CE_x6CE (R : ℕ)
    (h : ∃ i : ZMod 5, SubwordStar
      (fun k : Fin (R * 5) ↦ shiftStr i (fun j : ZMod 5 ↦ y5CE (j.val : ZMod 5))
        (k.val : ZMod 5))
      (fun k : Fin 6 ↦ x6CE (k.val : ZMod 6))) : R ≤ 1 := by
  by_contra hlt
  have h2 : 2 ≤ R := by omega
  rcases h with ⟨_, α, _⟩
  have hstep : ∀ t : ℕ, (ht : t < R * 5) →
      (α ⟨0, by omega⟩).val + t ≤ (α ⟨t, ht⟩).val := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht0 : t < R * 5 := by omega
      have hlt' := α.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self t) :
        (⟨t, ht0⟩ : Fin (R * 5)) < ⟨t + 1, ht⟩)
      have := ih ht0
      omega
  have hlast := hstep 9 (by omega)
  have hbound := (α ⟨9, by omega⟩).isLt
  omega

/-- Standing-hypothesis non-vacuity witness (`theorem standing_hypotheses_nonvacuous`):
the standing and local hypotheses of `Theorem 1.3` (`3 ≤ m`, `IsNonContractibleCycle D`,
non-exceptional case, `0 < w`, `w * r = R`, and `shiftExtendSet x y w r ≠ Finset.univ`) are
jointly inhabited by `C = +++--+` (`m = 6`) and `D = +++--` (`n = 5`, `s = 5`, `r = 1`, `R = 1`). -/
theorem standing_hypotheses_nonvacuous :
    ∃ (m n : ℕ) (_ : NeZero m) (_ : NeZero n)
      (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym),
      3 ≤ m ∧
      IsNonContractibleCycle (reflexiveCycle n y) ∧
      ¬ ((∀ j, y j = .sym) ∧ ((∀ i, x i = .fwd) ∨ (∀ i, x i = .bwd))) ∧
      0 < 1 ∧
      1 * (n / primitivePeriod y) = maxRepeatR x y ∧
      shiftExtendSet x y 1 (n / primitivePeriod y) ≠ Finset.univ := by
  refine ⟨6, 5, ⟨by decide⟩, ⟨by decide⟩, x6CE, y5CE, by decide,
    isNonContractibleCycle_y5CE, ?_, Nat.one_pos, ?_, ?_⟩
  · decide
  · rw [primitivePeriod_y5CE, maxRepeatR_eq_with x6CE y5CE primitivePeriod_y5CE]
    have hR1 : SubwordStar (fun k : Fin (1 * 5) ↦
        shiftStr (0 : ZMod 5) (fun j : ZMod 5 ↦ y5CE (j.val : ZMod 5)) (k.val : ZMod 5))
        (fun k : Fin 6 ↦ x6CE (k.val : ZMod 6)) := by
      refine ⟨⟨⟨fun i : Fin (1 * 5) ↦ (⟨i.val, by omega⟩ : Fin 6),
        fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩, Iff.rfl⟩, fun i ↦ ?_⟩
      fin_cases i <;> decide
    have hRmax : maxRepeatRWith (s := 5) x6CE y5CE = 1 := by
      rw [maxRepeatRWith_def]
      apply le_antisymm
      · refine Finset.sup_le fun R _ ↦ ?_
        split_ifs with h
        · exact subwordStar_le_five_of_y5CE_x6CE R h
        · exact Nat.zero_le _
      · refine Finset.le_sup_of_le (Finset.mem_range.mpr (by decide : 1 < 6 + 1)) ?_
        split_ifs with hex
        · exact le_rfl
        · exact absurd ⟨0, hR1⟩ hex
    omega
  · intro heq
    have hcard_lt : (Finset.univ \ shiftExtendSet x6CE y5CE 1 (5 / primitivePeriod y5CE)).card >
        0 := by
      rw [card_sdiff_shiftExtendSet_eq x6CE y5CE 1 (5 / primitivePeriod y5CE)
        primitivePeriod_y5CE, primitivePeriod_y5CE]
      have hmem : (1 : ZMod 5) ∈
          Finset.univ \ shiftExtendSetWith (s := 5) x6CE y5CE 1 (5 / 5) := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, mem_shiftExtendSetWith, true_and]
        rintro ⟨α, hα⟩
        have h01 : (α ⟨0, by decide⟩).val < (α ⟨1, by decide⟩).val :=
          α.strictMono (by decide)
        have h12 : (α ⟨1, by decide⟩).val < (α ⟨2, by decide⟩).val :=
          α.strictMono (by decide)
        have h23 : (α ⟨2, by decide⟩).val < (α ⟨3, by decide⟩).val :=
          α.strictMono (by decide)
        have h34 : (α ⟨3, by decide⟩).val < (α ⟨4, by decide⟩).val :=
          α.strictMono (by decide)
        have h45 : (α ⟨4, by decide⟩).val < (α ⟨5, by decide⟩).val :=
          α.strictMono (by decide)
        have h5lt : (α ⟨5, by decide⟩).val < 6 := (α ⟨5, by decide⟩).isLt
        have hα2 : (α ⟨2, by decide⟩).val = 2 := by omega
        have h2' := hα ⟨2, by decide⟩
        rw [repeatStrPlusOne_apply] at h2'
        have haeq : α ⟨2, by decide⟩ = ⟨2, by decide⟩ := Fin.ext hα2
        rw [haeq] at h2'
        revert h2'; decide
      exact Finset.card_pos.mpr ⟨1, hmem⟩
    rw [heq, Finset.sdiff_self, Finset.card_empty] at hcard_lt
    omega

/-- Four wind-1 homomorphisms `φ_k : C_4 → C_4` (`φ_k(i) = i + k`) on `C = D = ++++`. -/
def fwd4Hom (k : ZMod 4) :
    (reflexiveCycle 4 (fun _ ↦ .fwd)).Hom (reflexiveCycle 4 (fun _ ↦ .fwd)) where
  toFun i := i + k
  map_rel' {i j} hij := by
    simp only [reflexiveCycle_adj] at hij ⊢
    rcases hij with rfl | ⟨rfl, _⟩ | ⟨rfl, h⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨by ring, by decide⟩)
    · exact absurd rfl h

@[simp] theorem fwd4Hom_apply (k i : ZMod 4) : fwd4Hom k i = i + k := rfl

private theorem homWind_fwd4Hom (k : ZMod 4) : homWind (fwd4Hom k) = 1 := by
  fin_cases k <;> decide

private theorem fwd4_hom_eq_fwd4Hom
    (φ : (reflexiveCycle 4 (fun _ ↦ .fwd)).Hom (reflexiveCycle 4 (fun _ ↦ .fwd)))
    (hφ : homWind φ = 1) : φ = fwd4Hom (φ 0) := by
  have hstep : ∀ i : ZMod 4,
      (reflexiveCycle 4 (fun _ ↦ .fwd)).Adj (φ i) (φ (i + 1)) :=
    fun i ↦ φ.map_rel (by simp)
  have hadj : ∀ i : ZMod 4, φ (i + 1) = φ i ∨ φ (i + 1) = φ i + 1 := by
    intro i
    rcases hstep i with h | ⟨h, _⟩ | ⟨_, h⟩
    · exact .inl h.symm
    · exact .inr h
    · exact absurd rfl h
  have h01 : φ 1 = φ 0 ∨ φ 1 = φ 0 + 1 := by
    have := hadj 0; rwa [zero_add] at this
  have h12 : φ 2 = φ 1 ∨ φ 2 = φ 1 + 1 := by
    have := hadj 1; rwa [show (1 : ZMod 4) + 1 = 2 by decide] at this
  have h23 : φ 3 = φ 2 ∨ φ 3 = φ 2 + 1 := by
    have := hadj 2; rwa [show (2 : ZMod 4) + 1 = 3 by decide] at this
  have h30 : φ 0 = φ 3 ∨ φ 0 = φ 3 + 1 := by
    have := hadj 3; rwa [show (3 : ZMod 4) + 1 = 0 by decide] at this
  have hinc_eq : homIncrease φ =
      cycleStepSign (φ 0) (φ 1) + cycleStepSign (φ 1) (φ 2) +
      cycleStepSign (φ 2) (φ 3) + cycleStepSign (φ 3) (φ 0) := by
    rw [homIncrease_def]
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have e1 : (1 : ZMod 4) + 1 = 2 := by decide
    have e2 : (2 : ZMod 4) + 1 = 3 := by decide
    have e3 : (3 : ZMod 4) + 1 = 0 := by decide
    rw [zero_add, e1, e2, e3]
    omega
  have hchar : ∀ a b c d : ZMod 4,
      (b = a ∨ b = a + 1) → (c = b ∨ c = b + 1) →
      (d = c ∨ d = c + 1) → (a = d ∨ a = d + 1) →
      (cycleStepSign a b + cycleStepSign b c +
        cycleStepSign c d + cycleStepSign d a) / (4 : ℤ) = 1 →
      b = a + 1 ∧ c = a + 2 ∧ d = a + 3 := by
    let l : List (ZMod 4) := [0, 1, 2, 3]
    have hall : (l.all fun x1 : ZMod 4 ↦ l.all fun x2 : ZMod 4 ↦
        l.all fun x3 : ZMod 4 ↦ l.all fun x4 : ZMod 4 ↦
          (!(x2 == x1 || x2 == x1 + 1)) ||
          (!(x3 == x2 || x3 == x2 + 1)) ||
          (!(x4 == x3 || x4 == x3 + 1)) ||
          (!(x1 == x4 || x1 == x4 + 1)) ||
          (!((cycleStepSign x1 x2 + cycleStepSign x2 x3 +
              cycleStepSign x3 x4 + cycleStepSign x4 x1) / (4 : ℤ) == 1)) ||
          ((x2 == x1 + 1) && (x3 == x1 + 2) && (x4 == x1 + 3))) = true := by
      decide
    have hmemL : ∀ u : ZMod 4, u ∈ l := by decide
    intro a b c d hb hc hd ha hs
    have h1 := List.all_eq_true.mp hall a (hmemL a)
    have h2 := List.all_eq_true.mp h1 b (hmemL b)
    have h3 := List.all_eq_true.mp h2 c (hmemL c)
    have hmem := List.all_eq_true.mp h3 d (hmemL d)
    have hb' : (b == a || b == a + 1) = true := by
      rcases hb with rfl | rfl <;> simp
    have hc' : (c == b || c == b + 1) = true := by
      rcases hc with rfl | rfl <;> simp
    have hd' : (d == c || d == c + 1) = true := by
      rcases hd with rfl | rfl <;> simp
    have ha' : (a == d || a == d + 1) = true := by
      rcases ha with rfl | rfl <;> simp
    have hs' : ((cycleStepSign a b + cycleStepSign b c +
        cycleStepSign c d + cycleStepSign d a) / (4 : ℤ) == 1) = true :=
      beq_iff_eq.mpr hs
    rw [hb', hc', hd', ha', hs'] at hmem
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hmem
    exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩
  have hw' : (cycleStepSign (φ 0) (φ 1) + cycleStepSign (φ 1) (φ 2) +
      cycleStepSign (φ 2) (φ 3) + cycleStepSign (φ 3) (φ 0)) / (4 : ℤ) = 1 := by
    rw [← hinc_eq]
    exact hφ
  obtain ⟨hb, hc, hd⟩ := hchar (φ 0) (φ 1) (φ 2) (φ 3) h01 h12 h23 h30 hw'
  refine RelHom.ext fun i ↦ ?_
  fin_cases i
  · change φ 0 = 0 + φ 0; ring
  · change φ 1 = 1 + φ 0; rw [hb]; ring
  · change φ 2 = 2 + φ 0; rw [hc]; ring
  · change φ 3 = 3 + φ 0; rw [hd]; ring

private theorem no_adj_fwd4Hom_of_ne {a b : ZMod 4} (hab : a ≠ b) :
    ¬ (homGraph (reflexiveCycle 4 (fun _ ↦ .fwd))
        (reflexiveCycle 4 (fun _ ↦ .fwd))).Adj (fwd4Hom a) (fwd4Hom b) := by
  intro h
  have h00 := h (by simp : (reflexiveCycle 4 (fun _ ↦ .fwd)).Adj 0 0)
  have h01 := h (by simp : (reflexiveCycle 4 (fun _ ↦ .fwd)).Adj 0 1)
  rw [reflexiveCycle_adj, fwd4Hom_apply, fwd4Hom_apply] at h00 h01
  have h00' : a = b ∨ b = a + 1 ∧ OrientationSym.fwd ≠ .bwd ∨
      a = b + 1 ∧ OrientationSym.fwd ≠ .fwd := by
    simpa [zero_add] using h00
  have h01' : a = b + 1 ∨ b + 1 = a + 1 ∧ OrientationSym.fwd ≠ .bwd ∨
      a = (b + 1) + 1 ∧ OrientationSym.fwd ≠ .fwd := by
    simpa [zero_add, add_comm (1 : ZMod 4) b] using h01
  have hb : b = a + 1 := by
    rcases h00' with heq | ⟨hba, _⟩ | ⟨_, hne⟩
    · exact absurd heq hab
    · exact hba
    · exact absurd rfl hne
  rcases h01' with hab1 | ⟨hba1, _⟩ | ⟨_, hne⟩
  · have h2 : (2 : ZMod 4) = 0 := by
      have : (2 : ZMod 4) + b = 0 + b := by
        calc (2 : ZMod 4) + b = (b + 1) + 1 := by ring
        _ = a + 1 := by rw [hab1]
        _ = b := hb.symm
        _ = 0 + b := by ring
      exact add_right_cancel this
    exact absurd h2 (by decide)
  · exact absurd (add_right_cancel hba1).symm hab
  · exact absurd rfl hne

private theorem reachable_homWindSubgraph_eq {u v :
    {φ : (reflexiveCycle 4 (fun _ : ZMod 4 ↦ OrientationSym.fwd)).Hom
      (reflexiveCycle 4 (fun _ : ZMod 4 ↦ OrientationSym.fwd)) // homWind φ = 1}}
    (h : (homWindSubgraph (fun _ : ZMod 4 ↦ OrientationSym.fwd)
      (fun _ : ZMod 4 ↦ OrientationSym.fwd) 1).toSimpleGraphInclusive.Reachable u v) :
    u = v := by
  have hadj_eq : ∀ a b : {φ : (reflexiveCycle 4 (fun _ : ZMod 4 ↦ OrientationSym.fwd)).Hom
      (reflexiveCycle 4 (fun _ : ZMod 4 ↦ OrientationSym.fwd)) // homWind φ = 1},
      (homWindSubgraph (fun _ : ZMod 4 ↦ OrientationSym.fwd)
        (fun _ : ZMod 4 ↦ OrientationSym.fwd) 1).toSimpleGraphInclusive.Adj a b → a = b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨hne, hab | hba⟩
    · have ha' := fwd4_hom_eq_fwd4Hom a ha
      have hb' := fwd4_hom_eq_fwd4Hom b hb
      by_cases hk : a 0 = b 0
      · exact Subtype.ext (ha'.trans (by rw [hk]; exact hb'.symm))
      · have hab' : (homGraph (reflexiveCycle 4 (fun _ ↦ .fwd))
            (reflexiveCycle 4 (fun _ ↦ .fwd))).Adj a b := Digraph.induce_adj.mp hab
        rw [ha', hb'] at hab'
        exact absurd hab' (no_adj_fwd4Hom_of_ne hk)
    · have ha' := fwd4_hom_eq_fwd4Hom a ha
      have hb' := fwd4_hom_eq_fwd4Hom b hb
      by_cases hk : a 0 = b 0
      · exact Subtype.ext (ha'.trans (by rw [hk]; exact hb'.symm))
      · have hba' : (homGraph (reflexiveCycle 4 (fun _ ↦ .fwd))
            (reflexiveCycle 4 (fun _ ↦ .fwd))).Adj b a := Digraph.induce_adj.mp hba
        rw [ha', hb'] at hba'
        exact absurd hba' (no_adj_fwd4Hom_of_ne (Ne.symm hk))
  rcases h with ⟨w⟩
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih

/-- Explicit counterexample (`r > 1`): for `C = D = ++++` (`m = n = 4`, `s = 1`, `r = 4`,
`R = 4`, `w = 1`), `shiftExtendSet` has `1` missing element (`#(Finset.univ \ Γ) = 1`), so literal
`Theorem 1.3(3)` predicts `1` connected component, whereas `Hom_1(C, D)` consists of `4`
isolated vertices (`Nat.card (homWindSubgraph _ _ 1).WCC = 4 ≠ 1`). -/
theorem theorem_1_3_counterexample_r_gt_1 :
    let x : ZMod 4 → OrientationSym := fun _ ↦ .fwd
    (Finset.univ \ shiftExtendSet x x 1 (4 / primitivePeriod x)).card = 1 ∧
    Nat.card (homWindSubgraph x x 1).WCC = 4 := by
  intro x
  have hp : primitivePeriod x = 1 := by
    rw [primitivePeriod_def, Nat.find_eq_iff]
    exact ⟨⟨by decide, fun _ ↦ rfl⟩, fun k hk _ ↦ by omega⟩
  constructor
  · rw [card_sdiff_shiftExtendSet_eq x x 1 (4 / primitivePeriod x) hp, hp]
    have hset : Finset.univ \ shiftExtendSetWith (s := 1) x x 1 (4 / 1) = {(0 : ZMod 1)} := by
      ext i
      rw [Subsingleton.elim i (0 : ZMod 1)]
      simp only [Finset.mem_sdiff, Finset.mem_univ, mem_shiftExtendSetWith, true_and,
        Finset.mem_singleton, iff_true]
      rintro ⟨α, _⟩
      have hstep : ∀ t : ℕ, (ht : t < 1 * (4 / 1) * 1 + 1) →
          (α ⟨0, by decide⟩).val + t ≤ (α ⟨t, ht⟩).val := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
          have ht0 : t < 1 * (4 / 1) * 1 + 1 := by omega
          have hlt' := α.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self t) :
            (⟨t, ht0⟩ : Fin (1 * (4 / 1) * 1 + 1)) < ⟨t + 1, ht⟩)
          have := ih ht0
          omega
      have h4 := hstep 4 (by decide)
      have hbound := (α ⟨4, by decide⟩).isLt
      omega
    rw [hset, Finset.card_singleton]
  · let G := homWindSubgraph x x 1
    let V := {φ : (reflexiveCycle 4 x).Hom (reflexiveCycle 4 x) // homWind φ = 1}
    let toQ : V → G.WCC := G.toWCC
    let f : V → ZMod 4 := fun v ↦ v.1 0
    have hf_eq : ∀ u v : V, G.toSimpleGraphInclusive.Reachable u v → f u = f v := fun u v h ↦
      congrArg (fun z ↦ z.1 0) (reachable_homWindSubgraph_eq h)
    let invF : G.WCC → ZMod 4 :=
      SimpleGraph.ConnectedComponent.lift f (fun u v h _ ↦ hf_eq u v ⟨h⟩)
    let e : ZMod 4 ≃ G.WCC :=
      { toFun := fun k ↦ toQ ⟨fwd4Hom k, homWind_fwd4Hom k⟩
        invFun := invF
        left_inv := fun k ↦ by
          change f ⟨fwd4Hom k, homWind_fwd4Hom k⟩ = k
          simp [f, fwd4Hom]
        right_inv := fun W ↦ by
          obtain ⟨⟨φ, hφ⟩, rfl⟩ := G.toWCC_surjective W
          change toQ ⟨fwd4Hom (φ 0), homWind_fwd4Hom (φ 0)⟩ = toQ ⟨φ, hφ⟩
          congr 1
          exact Subtype.ext (fwd4_hom_eq_fwd4Hom φ hφ).symm }
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, ZMod.card]

/-- Public zero-`sorry` standard-Lean-axioms-only refutation of the literal universal claim of
`Theorem 1.3` (`\label{thm:wind_components}`, `main.tex:313-330`) under all standing and local
hypotheses (`theorem theorem_1_3_refuted : ¬ Theorem1_3LiteralStatement`). -/
theorem theorem_1_3_refuted : ¬ Theorem1_3LiteralStatement := by
  intro hThm
  dsimp only [Theorem1_3LiteralStatement] at hThm
  let x : ZMod 4 → OrientationSym := fun _ ↦ .fwd
  have hnc := isNonContractibleCycle_fwd4
  have hp : primitivePeriod x = 1 := by
    rw [primitivePeriod_def, Nat.find_eq_iff]
    exact ⟨⟨by decide, fun _ ↦ rfl⟩, fun k hk _ ↦ by omega⟩
  have hR : maxRepeatR x x = 4 := by
    rw [maxRepeatR_eq_with x x hp, maxRepeatRWith_def]
    have h4 : SubwordStar (fun k : Fin (4 * 1) ↦
        shiftStr (0 : ZMod 1) (fun j : ZMod 1 ↦ x (j.val : ZMod 4)) (k.val : ZMod 1))
        (fun k : Fin 4 ↦ x (k.val : ZMod 4)) := by
      refine ⟨⟨⟨fun i : Fin (4 * 1) ↦ (⟨i.val, by omega⟩ : Fin 4),
        fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩, Iff.rfl⟩,
        fun i ↦ by fin_cases i <;> decide⟩
    apply le_antisymm
    · refine Finset.sup_le fun R hR ↦ ?_
      rw [Finset.mem_range] at hR
      split_ifs <;> omega
    · refine Finset.le_sup_of_le (Finset.mem_range.mpr (by decide : 4 < 4 + 1)) ?_
      split_ifs with hex
      · exact le_rfl
      · exact absurd ⟨0, h4⟩ hex
  obtain ⟨hdiff_card, hcard4⟩ := theorem_1_3_counterexample_r_gt_1
  have hnonexc : ¬ ((∀ j : ZMod 4, x j = .sym) ∧
      ((∀ i : ZMod 4, x i = .fwd) ∨ (∀ i : ZMod 4, x i = .bwd))) := by
    decide
  have hcase3 := ((hThm 4 4 x x (by decide) hnc 1).2 hnonexc).2.2.1
    Nat.one_pos (by rw [hp, hR]) (by
      intro huni
      have hcard0 :
          (Finset.univ \ shiftExtendSet x x 1 (4 / primitivePeriod x)).card = 0 := by
        rw [huni, Finset.sdiff_self, Finset.card_empty]
      exact absurd (hdiff_card.symm.trans hcard0) (by decide))
  have hcard1 := hcase3.1.trans hdiff_card
  exact absurd (hcard4.symm.trans hcard1) (by decide)

end Papers.arxiv_2501_01599
