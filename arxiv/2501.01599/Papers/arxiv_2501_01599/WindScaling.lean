module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.MonotoneFibers
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Section 1 Facts, Wind Invariance, and Wind Scaling Covering Theory (`Remark 1.2`)

This module proves:
- `isReflexiveCycle_reflexiveCycle` and `isNonContractibleCycle_of_strong`,
- `fact_1_3_wind_invariance` (`\label{WindInvariance}`, `main.tex:220-222`),
- `fact_1_4_monotone_wind_one` and `fact_1_5_monotone_wind_w` (`main.tex:263-272`),
- `primitivePeriod_dvd`, covering map `coverHom : Hom_1(C, D^w) → Hom_w(C, D)`, unique
  vertex/edge/up-edge lifting (`liftHom`, `liftEdgeFwd`, `liftUpEdge`), and
  `remark_1_2_wind_scaling` (`\label{1isenough}`, `main.tex:333-335`),
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-! ### Cycle Recognition and `Fact 1.3`: Wind Invariance -/

theorem isReflexiveCycle_reflexiveCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (y : ZMod n → OrientationSym) : IsReflexiveCycle (reflexiveCycle n y) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  refine ⟨reflexiveCycle_isReflexive (k + 3) y, by rw [ZMod.card]; exact hn, ⟨?_⟩⟩
  rw [ZMod.card (k + 3)]
  let f : ZMod (k + 3) ≃+* Fin (k + 3) := (@ZMod.finEquiv (k + 3) ⟨by omega⟩).symm
  let e : ZMod (k + 3) ≃ Fin (k + 3) := f.toEquiv
  refine ⟨e, fun {a b} ↦ ?_⟩
  change (SimpleGraph.cycleGraph (k + 3)).Adj (e a) (e b) ↔
    (a ≠ b ∧ ((reflexiveCycle (k + 3) y).Adj a b ∨ (reflexiveCycle (k + 3) y).Adj b a))
  have hcycle : (SimpleGraph.cycleGraph (k + 3)).Adj (e a) (e b) ↔
      e b = e a + 1 ∨ e a = e b + 1 := by
    have h1 : ∀ u v : Fin (k + 3), u - v = 1 ↔ u = v + 1 := fun u v ↦ by
      rw [sub_eq_iff_eq_add, add_comm 1 v]
    change (SimpleGraph.cycleGraph ((k + 1) + 2)).Adj (e a) (e b) ↔ _
    rw [SimpleGraph.cycleGraph_adj, h1, h1, or_comm]
  have he_add : ∀ u v : ZMod (k + 3), e u = e v + 1 ↔ u = v + 1 := by
    intro u v
    have hmap : e (v + 1) = e v + 1 := by
      have h1 : f (v + 1) = f v + f 1 := map_add f v 1
      have h2 : f 1 = 1 := map_one f
      exact h1.trans (by rw [h2]; rfl)
    rw [← hmap]; exact e.injective.eq_iff
  rw [hcycle, he_add b a, he_add a b]
  constructor
  · rintro (rfl | rfl)
    · refine ⟨zmod_ne_add_one (by omega) a, ?_⟩
      exact reflexiveCycle_adj_succ_or_pred (k + 3) y a
    · refine ⟨(zmod_ne_add_one (by omega) b).symm, ?_⟩
      exact (reflexiveCycle_adj_succ_or_pred (k + 3) y b).symm
  · rintro ⟨hne, hadj⟩
    rcases reflexiveCycle_step_cases y hadj with h0 | h1 | h2
    · exact absurd h0.symm hne
    · exact .inl h1
    · exact .inr h2

theorem isNonContractibleCycle_of_strong {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd)))) :
    IsNonContractibleCycle (reflexiveCycle n y) := by
  refine ⟨isReflexiveCycle_reflexiveCycle hn y, ?_⟩
  rcases hnc with hn4 | ⟨hn3, hdir⟩
  · left; rw [ZMod.card]; exact hn4
  · right
    subst hn3
    refine ⟨?_, ?_⟩
    · intro u v huv hvu
      rw [Digraph.loopless_adj] at huv hvu
      rcases reflexiveCycle_step_cases y (.inl huv.1) with h0 | h1 | h2
      · exact huv.2 h0.symm
      · rw [h1] at huv hvu
        have h1' := (reflexiveCycle_adj_succ_iff (by decide) y u).mp huv.1
        have h2' := (reflexiveCycle_adj_pred_iff (by decide) y u).mp hvu.1
        rcases hdir with hf | hb
        · exact h2' (hf u)
        · exact h1' (hb u)
      · rw [h2] at huv hvu
        have h1' := (reflexiveCycle_adj_pred_iff (by decide) y v).mp huv.1
        have h2' := (reflexiveCycle_adj_succ_iff (by decide) y v).mp hvu.1
        rcases hdir with hf | hb
        · exact h1' (hf v)
        · exact h2' (hb v)
    · rcases hdir with hf | hb
      · have hy : y = fun _ ↦ .fwd := funext hf
        rw [hy]
        decide
      · have hy : y = fun _ ↦ .bwd := funext hb
        rw [hy]
        decide

/-- Characterization of `IsNonContractibleCycle (reflexiveCycle n y)`: `3 ≤ n` and either
`4 ≤ n` or `n = 3` and `y` is uniformly directed (`∀ j, y j = .fwd` or `∀ j, y j = .bwd`). -/
theorem isNonContractibleCycle_reflexiveCycle_iff {n : ℕ} [NeZero n]
    (y : ZMod n → OrientationSym) :
    IsNonContractibleCycle (reflexiveCycle n y) ↔
      3 ≤ n ∧ (4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd)))) := by
  constructor
  · intro hnc
    have hn : 3 ≤ n := by simpa using hnc.1.2.1
    refine ⟨hn, ?_⟩
    rcases Nat.eq_or_lt_of_le hn with rfl | hn4
    · exact .inr ⟨rfl, zmod3_directed_of_isNonContractibleCycle y hnc⟩
    · exact .inl hn4
  · rintro ⟨hn, hnc⟩
    exact isNonContractibleCycle_of_strong hn y hnc

/-- Negative witness: a contractible transitive `3`-triangle (`++-`) does not satisfy
`IsNonContractibleCycle`. -/
theorem not_isNonContractibleCycle_transitive3 :
    ¬ IsNonContractibleCycle
        (reflexiveCycle 3 (fun j : ZMod 3 ↦ if j = 2 then .bwd else .fwd)) := by
  intro hnc
  rcases (isNonContractibleCycle_reflexiveCycle_iff _).mp hnc with ⟨_, h4 | ⟨_, hf | hb⟩⟩
  · omega
  · have h2 := hf 2; revert h2; decide
  · have h0 := hb 0; revert h0; decide

/-- **Fact 1.3 (`\label{WindInvariance}`, `main.tex:220-222`)**: For reflexive digraph cycles `C`
and `D` with `D` non-contractible (`4 ≤ n` or directed `3`-cycle), `homWind φ` is constant over
connected components of `homGraph C D`. -/
theorem fact_1_3_wind_invariance {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hreach : (homGraph (reflexiveCycle m x)
      (reflexiveCycle n y)).toSimpleGraphInclusive.Reachable φ ψ) :
    homWind φ = homWind ψ := by
  rcases hreach with ⟨w⟩
  induction w with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    have hab : homWind a = homWind b := by
      rcases hadj.2 with h | h
      · exact (homWind_eq_of_adj hn hnc h).symm
      · exact homWind_eq_of_adj hn hnc h
    exact hab.trans ih

theorem homWindSubgraph_reachable_iff {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (w : ℤ) {φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hφ : homWind φ = w) (hψ : homWind ψ = w) :
    (homWindSubgraph x y w).toSimpleGraphInclusive.Reachable ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↔
      (homGraph (reflexiveCycle m x)
        (reflexiveCycle n y)).toSimpleGraphInclusive.Reachable φ ψ := by
  constructor
  · rintro ⟨walk⟩
    suffices h : ∀ {a b : {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = w}},
        (homWindSubgraph x y w).toSimpleGraphInclusive.Walk a b →
        (homGraph (reflexiveCycle m x)
          (reflexiveCycle n y)).toSimpleGraphInclusive.Reachable a.1 b.1 from h walk
    intro a b walk
    induction walk with
    | nil => exact .refl _
    | @cons a b c hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      exact SimpleGraph.Adj.reachable ⟨fun h ↦ hab.1 (Subtype.ext h), by
        rcases hab.2 with h | h
        · exact .inl (Digraph.induce_adj.mp h)
        · exact .inr (Digraph.induce_adj.mp h)⟩
  · rintro ⟨walk⟩
    suffices h : ∀ {a b : (reflexiveCycle m x).Hom (reflexiveCycle n y)},
        (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).toSimpleGraphInclusive.Walk a b →
        ∀ (ha : homWind a = w) (hb : homWind b = w),
          (homWindSubgraph x y w).toSimpleGraphInclusive.Reachable ⟨a, ha⟩ ⟨b, hb⟩ from
      h walk hφ hψ
    intro a b walk ha hb
    induction walk with
    | nil => rfl
    | @cons u v z huv _ ih =>
      have hv : homWind v = w := by
        have := fact_1_3_wind_invariance hn x y hnc (SimpleGraph.Adj.reachable huv)
        omega
      refine SimpleGraph.Reachable.trans ?_ (ih hv hb)
      exact SimpleGraph.Adj.reachable ⟨fun heq ↦ huv.1 (congrArg Subtype.val heq), by
        rcases huv.2 with h1 | h1
        · exact .inl (Digraph.induce_adj.mpr h1)
        · exact .inr (Digraph.induce_adj.mpr h1)⟩

theorem isCyclicSubgraph_homWind_wcc {m n : ℕ} [NeZero m]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (w : ℤ)
    (hne : ∃ φ : (reflexiveCycle m x).Hom (reflexiveCycle n y), homWind φ = w)
    (hcyc : IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w}) :
    Nonempty (homWindSubgraph x y w).WCC ∧ Subsingleton (homWindSubgraph x y w).WCC := by
  obtain ⟨φ₀, hφ₀⟩ := hne
  refine ⟨⟨(homWindSubgraph x y w).toWCC ⟨φ₀, hφ₀⟩⟩, ⟨fun W₁ W₂ ↦ ?_⟩⟩
  obtain ⟨⟨φ₁, hφ₁⟩, rfl⟩ := (homWindSubgraph x y w).toWCC_surjective W₁
  obtain ⟨⟨φ₂, hφ₂⟩, rfl⟩ := (homWindSubgraph x y w).toWCC_surjective W₂
  rw [Digraph.toWCC_eq_iff_reachable]
  have htr := hcyc φ₁ hφ₁ φ₂ hφ₂
  induction htr with
  | single hstep =>
    exact SimpleGraph.Adj.reachable ⟨fun heq ↦ hstep.2.2.1.1 (congrArg Subtype.val heq), by
      rcases hstep.2.2.1.2 with hadj | hadj
      · exact .inl (Digraph.induce_adj.mpr hadj)
      · exact .inr (Digraph.induce_adj.mpr hadj)⟩
  | @tail b c hbc hstep ih =>
    have hb : homWind b = w := by
      clear ih hstep
      induction hbc with
      | single hs => exact hs.2.1
      | tail _ hs _ => exact hs.2.1
    refine (ih hb).trans (SimpleGraph.Adj.reachable ⟨fun heq ↦
        hstep.2.2.1.1 (congrArg Subtype.val heq), by
      rcases hstep.2.2.1.2 with hadj | hadj
      · exact .inl (Digraph.induce_adj.mpr hadj)
      · exact .inr (Digraph.induce_adj.mpr hadj)⟩)

/-! ### `Fact 1.4` and `Fact 1.5`: Monotone Homomorphisms and $*$-Substrings -/

/-- **Fact 1.5 (`main.tex:270-272`)**: For `w ≥ 1` and `i : ZMod n`, there exists a wind-`w`
increasing monotone homomorphism `φ : C → D` with `φ 0 = i` if and only if `σ^i(D^w) ≤* C`. -/
theorem fact_1_5_monotone_wind_w {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) {w : ℕ} (hw : 1 ≤ w)
    (i : ZMod n) :
    (∃ φ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      IsIncreasingHom φ ∧ homWind φ = (w : ℤ) ∧ φ 0 = i) ↔
      SubwordStar (repeatStr w (shiftStr i y)) (fun k : Fin m ↦ x (k.val : ZMod m)) := by
  constructor
  · rintro ⟨φ, hinc, hwind, hz⟩
    let α := selectionOfHom hm hn hw i φ hinc hwind hz
    exact ⟨α.1, α.2⟩
  · rintro ⟨α, hα⟩
    let α' : SelectionSubword x y w i := ⟨α, hα⟩
    exact ⟨homOfSelection hm hn hw i α',
      homOfSelection_isIncreasingHom hm hn hw i α',
      homOfSelection_homWind hm hn hw i α',
      homOfSelection_zero hm hn hw i α'⟩

/-- **Fact 1.4 (`main.tex:263-265`)**: There exists a wind-`1` increasing monotone homomorphism
`φ : C → D` with `φ 0 = 0` if and only if `D ≤* C`. -/
theorem fact_1_4_monotone_wind_one {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) :
    (∃ φ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      IsIncreasingHom φ ∧ homWind φ = 1 ∧ φ 0 = 0) ↔
      SubwordStar (fun j : Fin n ↦ y (j.val : ZMod n))
        (fun k : Fin m ↦ x (k.val : ZMod m)) := by
  have hiff := fact_1_5_monotone_wind_w hm hn x y (le_refl 1) 0
  simp only [Nat.cast_one] at hiff
  refine hiff.trans ⟨fun ⟨α, hα⟩ ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · refine ⟨OrderEmbedding.ofStrictMono (fun j : Fin n ↦ α ⟨j.val, by omega⟩)
      (fun a b hab ↦ α.strictMono (Fin.lt_def.mpr hab)), fun j ↦ ?_⟩
    have h := hα ⟨j.val, by omega⟩
    rw [repeatStr_apply, shiftStr_apply, zero_add] at h
    exact h
  · refine ⟨OrderEmbedding.ofStrictMono (fun j : Fin (1 * n) ↦ α ⟨j.val, by omega⟩)
      (fun a b hab ↦ α.strictMono (Fin.lt_def.mpr hab)), fun j ↦ ?_⟩
    have h := hα ⟨j.val, by omega⟩
    rw [repeatStr_apply, shiftStr_apply, zero_add]
    exact h

/-! ### Primitive Period Divisibility and Wind-Scaling Covering Theory (`Remark 1.2`) -/

theorem primitivePeriod_dvd {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) :
    primitivePeriod y ∣ n := by
  let s := primitivePeriod y
  have hs_pos : 0 < s := primitivePeriod_pos y
  have hs_per := primitivePeriod_periodic y
  by_contra hndvd
  have hrem_pos : 0 < n % s := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hrem_lt : n % s < s := Nat.mod_lt n hs_pos
  have hper_mul : ∀ q : ℕ, ∀ j : ZMod n, y (j + ((q * s : ℕ) : ZMod n)) = y j := by
    intro q
    induction q with
    | zero => intro j; simp
    | succ q ih =>
      intro j
      have hadd : (q + 1) * s = q * s + s := by ring
      rw [hadd, Nat.cast_add, ← add_assoc, hs_per, ih]
  have hrem_per : ∀ j : ZMod n, y (j + ((n % s : ℕ) : ZMod n)) = y j := by
    intro j
    have hdiv := Nat.div_add_mod n s
    have hnat : s * (n / s) + n % s = n := hdiv
    have hmod_eq : ((n % s : ℕ) : ZMod n) = -(((n / s) * s : ℕ) : ZMod n) := by
      have hsum : (((n / s) * s : ℕ) : ZMod n) + ((n % s : ℕ) : ZMod n) = 0 := by
        rw [← Nat.cast_add, mul_comm (n / s) s, hnat, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_right hsum
    have heq : j = (j + ((n % s : ℕ) : ZMod n)) + (((n / s) * s : ℕ) : ZMod n) := by
      rw [hmod_eq]; ring
    conv_rhs => rw [heq]
    exact (hper_mul (n / s) (j + ((n % s : ℕ) : ZMod n))).symm
  have hmin := Nat.find_min (⟨n, NeZero.pos n, fun j ↦ by simp⟩ :
    ∃ t : ℕ, 0 < t ∧ ∀ j : ZMod n, y (j + (t : ZMod n)) = y j) hrem_lt
  exact hmin ⟨hrem_pos, hrem_per⟩

/-- `w`-fold repeated orientation string `D^w` on `ZMod (w * n)`. -/
def yPow {n : ℕ} (w : ℕ) (y : ZMod n → OrientationSym) :
    ZMod (w * n) → OrientationSym :=
  fun j ↦ y (j.val : ZMod n)

@[simp] theorem yPow_apply {n : ℕ} (w : ℕ) (y : ZMod n → OrientationSym)
    (j : ZMod (w * n)) :
    yPow w y j = y (j.val : ZMod n) := rfl

/-- Canonical additive quotient projection `ZMod (w * n) →+ ZMod n`. -/
def wrapProj (w n : ℕ) : ZMod (w * n) →+ ZMod n :=
  (ZMod.castHom (dvd_mul_left n w) (ZMod n)).toAddMonoidHom

@[simp] theorem wrapProj_apply_nat {w n : ℕ} (k : ℕ) :
    wrapProj w n (k : ZMod (w * n)) = (k : ZMod n) := by
  simp [wrapProj]

@[simp] theorem wrapProj_apply_int {w n : ℕ} (k : ℤ) :
    wrapProj w n (k : ZMod (w * n)) = (k : ZMod n) := by
  simp [wrapProj]

theorem wrapProj_apply_val {w n : ℕ} [NeZero n] (hw : 1 ≤ w) (j : ZMod (w * n)) :
    wrapProj w n j = (j.val : ZMod n) := by
  have : NeZero (w * n) := ⟨by nlinarith [NeZero.pos n]⟩
  exact (congrArg (wrapProj w n) (ZMod.natCast_zmod_val j)).symm.trans (wrapProj_apply_nat j.val)

theorem wrapProj_one {w n : ℕ} : wrapProj w n 1 = 1 := by
  simp [wrapProj]

/-- Covering homomorphism `D^w → D` projecting `ZMod (w * n)` onto `ZMod n`. -/
def wrapProjHom {n : ℕ} [NeZero n] {w : ℕ} (hw : 1 ≤ w) (y : ZMod n → OrientationSym) :
    (reflexiveCycle (w * n) (yPow w y)).Hom (reflexiveCycle n y) where
  toFun := wrapProj w n
  map_rel' {u v} huv := by
    simp only [reflexiveCycle_adj] at huv ⊢
    rcases huv with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
    · exact .inl rfl
    · refine .inr (.inl ⟨by rw [map_add, wrapProj_one], ?_⟩)
      rwa [yPow, ← wrapProj_apply_val hw] at h1
    · refine .inr (.inr ⟨by rw [map_add, wrapProj_one], ?_⟩)
      rwa [yPow, ← wrapProj_apply_val hw] at h2

/-- Projection `Π(φw) = wrapProjHom hw y ∘ φw` from `Hom_1(C, D^w)` to `Hom_w(C, D)`. -/
def coverHom {m n : ℕ} [NeZero n] {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {w : ℕ} (hw : 1 ≤ w)
    (φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y))) :
    (reflexiveCycle m x).Hom (reflexiveCycle n y) :=
  (wrapProjHom hw y).comp φw

@[simp] theorem coverHom_apply {m n : ℕ} [NeZero n] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y))) (u : ZMod m) :
    coverHom hw φw u = wrapProj w n (φw u) := rfl

theorem homIncrease_coverHom {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {w : ℕ} (hw : 1 ≤ w)
    (φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y))) :
    homIncrease (coverHom hw φw) = homIncrease φw := by
  have hwn : 3 ≤ w * n := by nlinarith
  rw [homIncrease_def, homIncrease_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstep : (reflexiveCycle (w * n) (yPow w y)).Adj (φw i) (φw (i + 1)) ∨
      (reflexiveCycle (w * n) (yPow w y)).Adj (φw (i + 1)) (φw i) :=
    (reflexiveCycle_adj_succ_or_pred m x i).elim (fun h ↦ .inl (φw.map_rel h))
      (fun h ↦ .inr (φw.map_rel h))
  rcases reflexiveCycle_step_cases (yPow w y) hstep with h0 | h1 | h2
  · rw [h0, cycleStepSign_self hwn, coverHom_apply, coverHom_apply, h0, cycleStepSign_self hn]
  · rw [h1, cycleStepSign_succ, coverHom_apply, coverHom_apply, h1, map_add, wrapProj_one,
      cycleStepSign_succ]
  · rw [h2, cycleStepSign_pred hwn, coverHom_apply, coverHom_apply, h2, map_add, wrapProj_one,
      cycleStepSign_pred hn]

theorem homWind_coverHom {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {w : ℕ} (hw : 1 ≤ w)
    (φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)))
    (hwind : homWind φw = 1) :
    homWind (coverHom hw φw) = (w : ℤ) := by
  have hwn : 3 ≤ w * n := by nlinarith
  have : NeZero (w * n) := ⟨by omega⟩
  have hinc := homIncrease_eq_homWind_mul hwn φw
  rw [hwind, one_mul] at hinc
  rw [homWind_def, homIncrease_coverHom hn hw, hinc]
  push_cast
  exact Int.mul_ediv_cancel (w : ℤ) (by omega)

theorem coverHom_adj {m n : ℕ} [NeZero n] {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    {φw ψw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y))}
    (hadj : (homGraph (reflexiveCycle m x) (reflexiveCycle (w * n) (yPow w y))).Adj φw ψw) :
    (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj (coverHom hw φw)
      (coverHom hw ψw) :=
  fun _ _ huv ↦ (wrapProjHom hw y).map_rel (hadj huv)

theorem coverHom_isUpEdge {m n : ℕ} [NeZero n] (hn : 3 ≤ n) {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    {φw ψw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y))}
    (hup : IsUpEdge φw ψw) :
    IsUpEdge (coverHom hw φw) (coverHom hw ψw) := by
  have hex : ∃ u : ZMod m, ψw u = φw u + 1 := by
    by_contra hnone
    push Not at hnone
    apply hup.1.1
    ext u
    exact ((hup.2 u).resolve_right (hnone u)).symm
  obtain ⟨u₀, hu₀⟩ := hex
  have hne : coverHom hw φw ≠ coverHom hw ψw := by
    intro heq
    have h0 := congrArg (fun f ↦ f u₀) heq
    rw [coverHom_apply, coverHom_apply, hu₀, map_add, wrapProj_one] at h0
    exact zmod_ne_add_one (by omega) (wrapProj w n (φw u₀)) h0
  refine ⟨⟨hne, ?_⟩, fun u ↦ ?_⟩
  · rcases hup.1.2 with h | h
    · exact .inl (coverHom_adj hw h)
    · exact .inr (coverHom_adj hw h)
  · rcases hup.2 u with h | h
    · left; rw [coverHom_apply, coverHom_apply, h]
    · right; rw [coverHom_apply, coverHom_apply, h, map_add, wrapProj_one]

theorem lift_adj_of_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    (w : ℕ) (hw : 1 ≤ w) {a b : ZMod (w * n)} {s : ℤ}
    (hs_mem : s = 0 ∨ s = 1 ∨ s = -1)
    (hb : b = a + (s : ZMod (w * n)))
    (hadj : (reflexiveCycle n y).Adj (wrapProj w n a) (wrapProj w n b)) :
    (reflexiveCycle (w * n) (yPow w y)).Adj a b := by
  have : NeZero (w * n) := ⟨by nlinarith⟩
  rcases hs_mem with rfl | rfl | rfl
  · rw [Int.cast_zero, add_zero] at hb; rw [hb]; exact reflexiveCycle_isReflexive _ _ _
  · rw [Int.cast_one] at hb
    rw [hb, map_add, wrapProj_one] at hadj
    have hy := (reflexiveCycle_adj_succ_iff hn y (wrapProj w n a)).mp hadj
    rw [hb]; refine .inr (.inl ⟨rfl, ?_⟩)
    rwa [yPow, ← wrapProj_apply_val hw]
  · have hb' : a = b + 1 := by rw [hb]; push_cast; ring
    rw [hb', map_add, wrapProj_one] at hadj
    have hy := (reflexiveCycle_adj_pred_iff hn y (wrapProj w n b)).mp hadj
    rw [hb']; refine .inr (.inr ⟨rfl, ?_⟩)
    rwa [yPow, ← wrapProj_apply_val hw]

/-- Lift a wind-`w` (`w ≥ 1`) homomorphism `φ : C → D` with base lift `i₀` (`wrapProj i₀ = φ 0`)
to a wind-`1` homomorphism `liftHom : C → D^w`. -/
def liftHom {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) {w : ℕ} (hw : 1 ≤ w)
    (hwind : homWind φ = (w : ℤ)) (i₀ : ZMod (w * n)) (hi₀ : wrapProj w n i₀ = φ 0) :
    (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)) where
  toFun u := i₀ + (homLiftInt φ (u.val : ℤ) : ZMod (w * n))
  map_rel' {u v} huv := by
    have : NeZero (w * n) := ⟨by nlinarith⟩
    let f : ZMod m → ZMod (w * n) := fun z ↦ i₀ + (homLiftInt φ (z.val : ℤ) : ZMod (w * n))
    have hinc_eq : homIncrease φ = ((w * n : ℕ) : ℤ) := by
      have := homIncrease_eq_homWind_mul hn φ
      rw [hwind] at this; push_cast; rw [this]
    have hper : ∀ k : ℤ,
        (homLiftInt φ ((k : ZMod m).val : ℤ) : ZMod (w * n)) =
          (homLiftInt φ k : ZMod (w * n)) := by
      intro k
      have hadd_m : ∀ k0 : ℤ, (homLiftInt φ (k0 + (m : ℤ)) : ZMod (w * n)) =
          (homLiftInt φ k0 : ZMod (w * n)) := fun k0 ↦ by
        rw [homLiftInt_add_m, hinc_eq, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
      have hadd_mul : ∀ k0 : ℤ, ∀ q : ℕ,
          (homLiftInt φ (k0 + (q : ℤ) * (m : ℤ)) : ZMod (w * n)) =
            (homLiftInt φ k0 : ZMod (w * n)) := by
        intro k0 q; induction q with
        | zero => simp
        | succ q ih =>
          have heq : k0 + ((q + 1 : ℕ) : ℤ) * (m : ℤ) = (k0 + (q : ℤ) * (m : ℤ)) + (m : ℤ) := by
            push_cast; ring
          rw [heq, hadd_m, ih]
      have hm_pos : 0 < m := NeZero.pos m
      let q := k.natAbs
      let r := (k + (q : ℤ) * (m : ℤ)).toNat
      have hqr : k + (q : ℤ) * (m : ℤ) = (r : ℤ) := by
        have hge : 0 ≤ k + (q : ℤ) * (m : ℤ) := by
          cases k with
          | ofNat a => dsimp [q, Int.natAbs]; nlinarith
          | negSucc a =>
            have : q = a + 1 := rfl
            rw [this]; nlinarith [show (Int.negSucc a : ℤ) = -((a + 1 : ℕ) : ℤ) from rfl]
        exact (Int.toNat_of_nonneg hge).symm
      have h1 : (homLiftInt φ k : ZMod (w * n)) = (homLiftInt φ (r : ℤ) : ZMod (w * n)) := by
        rw [← hqr, hadd_mul]
      have hk_mod : (k : ZMod m).val = r % m := by
        have hkm : (k : ZMod m) = ((r % m : ℕ) : ZMod m) := by
          have hc := congrArg (Int.cast : ℤ → ZMod m) hqr
          push_cast at hc
          have hkm' : (k : ZMod m) = (r : ZMod m) := by simpa using hc
          rw [hkm', ← ZMod.natCast_mod]
        rw [hkm, ZMod.val_natCast, Nat.mod_mod]
      have hdiv := Nat.div_add_mod r m
      have hr_eq : (r : ℤ) = ((r % m : ℕ) : ℤ) + ((r / m : ℕ) : ℤ) * (m : ℤ) := by
        have : r = r % m + (r / m) * m := by nlinarith
        exact_mod_cast this
      rw [hk_mod, h1, hr_eq, hadd_mul]
    have hf_cast : ∀ k : ℤ, f (k : ZMod m) = i₀ + (homLiftInt φ k : ZMod (w * n)) := fun k ↦ by
      simp only [f, hper k]
    have hwrap : ∀ z : ZMod m, wrapProj w n (f z) = φ z := by
      intro z
      simp only [f, map_add, hi₀, wrapProj_apply_int]
      exact (homLiftInt_cast_zmod hn φ (z.val : ℤ)).symm.trans (by simp)
    simp only [reflexiveCycle_adj] at huv
    rcases huv with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
    · exact reflexiveCycle_isReflexive _ _ _
    · have ha : f (u + 1) = f u + (cycleStepSign (φ u) (φ (u + 1)) : ZMod (w * n)) := by
        have hu0 : u = ((u.val : ℤ) : ZMod m) := by simp
        have hu1 : u + 1 = (((u.val : ℤ) + 1 : ℤ) : ZMod m) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hstep := homLiftInt_succ φ (u.val : ℤ)
        rw [← hu0, ← hu1] at hstep
        have heq : homLiftInt φ ((u.val : ℤ) + 1) =
            homLiftInt φ (u.val : ℤ) + cycleStepSign (φ u) (φ (u + 1)) := by omega
        calc f (u + 1) = f (((u.val : ℤ) + 1 : ℤ) : ZMod m) := by rw [← hu1]
          _ = i₀ + (homLiftInt φ ((u.val : ℤ) + 1) : ZMod (w * n)) := hf_cast _
          _ = (i₀ + (homLiftInt φ (u.val : ℤ) : ZMod (w * n))) +
              (cycleStepSign (φ u) (φ (u + 1)) : ZMod (w * n)) := by
            rw [heq]; push_cast; ring
          _ = f ((u.val : ℤ) : ZMod m) +
              (cycleStepSign (φ u) (φ (u + 1)) : ZMod (w * n)) := by rw [← hf_cast]
          _ = f u + (cycleStepSign (φ u) (φ (u + 1)) : ZMod (w * n)) := by rw [← hu0]
      exact lift_adj_of_step hn y w hw (cycleStepSign_hom_mem hn φ u) ha
        (by rw [hwrap u, hwrap (u + 1)]; exact φ.map_rel (.inr (.inl ⟨rfl, h1⟩)))
    · have ha : f v = f (v + 1) + (cycleStepSign (φ (v + 1)) (φ v) : ZMod (w * n)) := by
        have hv0 : v = ((v.val : ℤ) : ZMod m) := by simp
        have hv1 : v + 1 = (((v.val : ℤ) + 1 : ℤ) : ZMod m) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hstep := homLiftInt_succ φ (v.val : ℤ)
        rw [← hv0, ← hv1] at hstep
        have hneg : cycleStepSign (φ (v + 1)) (φ v) = - cycleStepSign (φ v) (φ (v + 1)) := by
          have hfv := φ.map_rel (.inr (.inr ⟨rfl, h2⟩) : (reflexiveCycle m x).Adj (v + 1) v)
          rcases reflexiveCycle_step_cases y (.inr hfv) with h0 | h1' | h2'
          · rw [h0, cycleStepSign_self hn, neg_zero]
          · rw [h1', cycleStepSign_pred hn, cycleStepSign_succ]
          · rw [h2', cycleStepSign_succ, cycleStepSign_pred hn]; norm_num
        have heq : homLiftInt φ (v.val : ℤ) =
            homLiftInt φ ((v.val : ℤ) + 1) + cycleStepSign (φ (v + 1)) (φ v) := by omega
        calc f v = f ((v.val : ℤ) : ZMod m) := by rw [← hv0]
          _ = i₀ + (homLiftInt φ (v.val : ℤ) : ZMod (w * n)) := hf_cast _
          _ = (i₀ + (homLiftInt φ ((v.val : ℤ) + 1) : ZMod (w * n))) +
              (cycleStepSign (φ (v + 1)) (φ v) : ZMod (w * n)) := by
            rw [heq]; push_cast; ring
          _ = f (((v.val : ℤ) + 1 : ℤ) : ZMod m) +
              (cycleStepSign (φ (v + 1)) (φ v) : ZMod (w * n)) := by rw [← hf_cast]
          _ = f (v + 1) + (cycleStepSign (φ (v + 1)) (φ v) : ZMod (w * n)) := by rw [← hv1]
      exact lift_adj_of_step hn y w hw
        (by
          have hfv := φ.map_rel (.inr (.inr ⟨rfl, h2⟩) : (reflexiveCycle m x).Adj (v + 1) v)
          rcases reflexiveCycle_step_cases y (.inl hfv) with h0 | h1' | h2'
          · left; rw [h0, cycleStepSign_self hn]
          · right; left; rw [h1', cycleStepSign_succ]
          · right; right; rw [h2', cycleStepSign_pred hn])
        ha (by rw [hwrap (v + 1), hwrap v]; exact φ.map_rel (.inr (.inr ⟨rfl, h2⟩)))

@[simp] theorem liftHom_apply {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) {w : ℕ} (hw : 1 ≤ w)
    (hwind : homWind φ = (w : ℤ)) (i₀ : ZMod (w * n)) (hi₀ : wrapProj w n i₀ = φ 0)
    (u : ZMod m) :
    liftHom hn φ hw hwind i₀ hi₀ u = i₀ + (homLiftInt φ (u.val : ℤ) : ZMod (w * n)) := rfl

@[simp] theorem coverHom_liftHom {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) {w : ℕ} (hw : 1 ≤ w)
    (hwind : homWind φ = (w : ℤ)) (i₀ : ZMod (w * n)) (hi₀ : wrapProj w n i₀ = φ 0) :
    coverHom hw (liftHom hn φ hw hwind i₀ hi₀) = φ := by
  ext u
  change wrapProj w n (i₀ + (homLiftInt φ (u.val : ℤ) : ZMod (w * n))) = φ u
  rw [map_add, hi₀, wrapProj_apply_int, ← homLiftInt_cast_zmod hn φ,
    Int.cast_natCast, ZMod.natCast_zmod_val]

theorem homWind_liftHom {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) {w : ℕ} (hw : 1 ≤ w)
    (hwind : homWind φ = (w : ℤ)) (i₀ : ZMod (w * n)) (hi₀ : wrapProj w n i₀ = φ 0) :
    homWind (liftHom hn φ hw hwind i₀ hi₀) = 1 := by
  have hwn : 3 ≤ w * n := by nlinarith
  have : NeZero (w * n) := ⟨by nlinarith⟩
  have hinc := homIncrease_coverHom hn hw (liftHom hn φ hw hwind i₀ hi₀)
  rw [coverHom_liftHom hn φ hw hwind i₀ hi₀] at hinc
  have hmul := homIncrease_eq_homWind_mul hn φ
  rw [hwind] at hmul
  rw [homWind_def, ← hinc, hmul]
  push_cast
  have : ((w : ℤ) * (n : ℤ)) / ((w : ℤ) * (n : ℤ)) = 1 := Int.ediv_self (by nlinarith)
  exact this

end Papers.arxiv_2501_01599
