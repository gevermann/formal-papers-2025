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

public import Papers.arxiv_2512_09374.ThresholdCatalytic
public import Papers.arxiv_2512_09374.SearchApplications
public import Papers.arxiv_2512_09374.OracleCatalytic
public import Papers.arxiv_2512_09374.ReachabilityCatalytic
public import Papers.arxiv_2512_09374.CircuitSacHard
public import Papers.arxiv_2512_09374.CircuitCatalytic
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness

/-!
# Joint Non-Vacuity Witnesses for `Papers.arxiv_2512_09374`

Provides unconditional, non-degenerate witnesses inhabiting the paper's key definitions, complexity
classes, and headline theorems on concrete multi-element instances (multi-vertex graphs,
multi-clause CNF formulas, multi-path layered digraphs, and multi-tree normal-form `SAC^1`
circuits).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM
open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

/-! ### 1. Search-to-Decision Isolation & Threshold Non-Vacuity (`search.tex`) -/

/-- Non-degenerate 3-element witness family with two equal-weight minimum solutions (`y₁ = {0,1}`
and `y₂ = {2}` under weights `[2, 3, 5]`), exhibiting a threshold element (`claim1`) and exact
weight recovery (`recomp`). -/
theorem nonvacuity_search_isolation :
    let F : Set (Fin 3 → Bool) :=
      {y | y = ![true, true, false] ∨ y = ![false, false, true]}
    let W : Fin 3 → ℕ := ![2, 3, 5]
    F.Nonempty ∧ ¬ IsMinIsolating F W ∧
    (∃ e : Fin 3, IsThresholdElement F W e) ∧
    (∀ e : Fin 3, IsThresholdElement F W e →
      minSubsetWeight F (Function.update W e 0) + W e = minSubsetWeight F W) := by
  intro F W
  have hy1 : (![true, true, false] : Fin 3 → Bool) ∈ F := Or.inl rfl
  have hy2 : (![false, false, true] : Fin 3 → Bool) ∈ F := Or.inr rfl
  have hne : F.Nonempty := ⟨_, hy1⟩
  have hw1 : subsetWeight W ![true, true, false] = 5 := by decide
  have hw2 : subsetWeight W ![false, false, true] = 5 := by decide
  have hmin1 : IsMinWitness F W ![true, true, false] := by
    refine ⟨hy1, fun z hz => ?_⟩
    rcases hz with rfl | rfl <;> simp [hw1, hw2]
  have hmin2 : IsMinWitness F W ![false, false, true] := by
    refine ⟨hy2, fun z hz => ?_⟩
    rcases hz with rfl | rfl <;> simp [hw1, hw2]
  have hnotIso : ¬ IsMinIsolating F W := by
    rintro ⟨y, _, huniq⟩
    have h1 := huniq _ hmin1
    have h2 := huniq _ hmin2
    have heq : (![true, true, false] : Fin 3 → Bool) = ![false, false, true] := h1.trans h2.symm
    exact absurd (congrFun heq 0) (by decide)
  obtain ⟨e0, he0, _, _, _⟩ := claim1_threshold_of_not_minIsolating hne hnotIso
  refine ⟨hne, hnotIso, ⟨e0, he0⟩, fun e he => ?_⟩
  have hrec := recomp_weight_recovery he (Nat.lt_succ_self (minSubsetWeight F W))
  obtain ⟨y, _, hmy, _, hye, _⟩ := he
  have hle : W e ≤ minSubsetWeight F W := by
    have hyw : subsetWeight W y = minSubsetWeight F W := (isMinWitness_iff_weight_eq hmy.1).mp hmy
    have hup := subsetWeight_update_true W e 0 hye
    omega
  omega

/-! ### 2. `STCON`, `NL`, `LogCFL`, `thm:nl`, `thm:cir`, and `sachard` Non-Vacuity -/

/-- Concrete 3-vertex reachable and unreachable `STCONInstance`s jointly inhabiting `STCON`,
`nlhard_layered_reduction`, `proposition_sachard`, `thm_nl (1/4)`, and `thm_cir (1/4)`. -/
theorem nonvacuity_reach_and_circuit_main :
    let gYes : STCONInstance :=
      { n := 3
        adj := fun u v => decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2))
        s := ⟨0, by decide⟩
        t := ⟨2, by decide⟩ }
    let gNo : STCONInstance :=
      { n := 3
        adj := fun u v => decide (u.val = 0 ∧ v.val = 1)
        s := ⟨0, by decide⟩
        t := ⟨2, by decide⟩ }
    gYes ∈ STCON ∧ gNo ∉ STCON ∧
    (∃ (A : Set (List Bool)) (pA p : Polynomial ℕ),
      A ∈ UTISP encBits (fun m => pA.eval m) (log1PlusAlpha ((1 / 4 : ℚ) : ℝ)) ∧
      STCON ∈ CTISPWithOracle A encSTCON (fun n => p.eval n) Nat.log2
        (log2MinusAlpha ((1 / 4 : ℚ) : ℝ))) ∧
    (∃ (A : Set (List Bool)) (pA p : Polynomial ℕ),
      A ∈ UAuxPDATimeSpace encBits (log1PlusAlpha ((1 / 4 : ℚ) : ℝ)) (fun m => pA.eval m) ∧
      STCON ∈ CTISPWithOracle A encSTCON (fun n => p.eval n) Nat.log2
        (log2MinusAlpha ((1 / 4 : ℚ) : ℝ))) ∧
    (∃ f : STCONInstance → WeightedCircuitInst,
      ComputableInLogSpace f encSTCON encWeightedCircuitInst ∧
      f gYes ∈ SAC1ProofTreeExist ∧ f gNo ∉ SAC1ProofTreeExist) := by
  intro gYes gNo
  have hYes : gYes ∈ STCON := by
    change Relation.ReflTransGen (fun u v => gYes.adj u v = true) gYes.s gYes.t
    have h01 : gYes.adj gYes.s ⟨1, by decide⟩ = true := by decide
    have h12 : gYes.adj ⟨1, by decide⟩ gYes.t = true := by decide
    exact Relation.ReflTransGen.head h01 (Relation.ReflTransGen.single h12)
  have hNo : gNo ∉ STCON := by
    intro h
    change Relation.ReflTransGen (fun u v => gNo.adj u v = true) gNo.s gNo.t at h
    have hreach : ∀ v : Fin 3,
        Relation.ReflTransGen (fun u w => gNo.adj u w = true) gNo.s v → v.val ≤ 1 := by
      intro v hv
      induction hv with
      | refl => decide
      | tail _ hstep =>
        have hpair : _ ∧ _ := of_decide_eq_true hstep
        omega
    have := hreach gNo.t h
    exact absurd this (by decide)
  have hNL : STCON ∈ NL encSTCON := STCON.mem_NL
  have hLogCFL : STCON ∈ LogCFL encSTCON := NL_subset_LogCFL hNL
  obtain ⟨f, _, _, hfLog, _, hSpec⟩ := proposition_sachard hLogCFL
  exact ⟨hYes, hNo,
    thm_nl (1 / 4) (by norm_num) (by norm_num) hNL,
    thm_cir (1 / 4) (by norm_num) (by norm_num) hLogCFL,
    ⟨f, hfLog, (hSpec gYes).2.2.mp hYes, fun h => hNo ((hSpec gNo).2.2.mpr h)⟩⟩

/-! ### 3. Constructible `Θ(log^α n)` Block-Step Family Non-Vacuity -/

/-- Concrete constructible block-step functions at `α = 0`, `α = 1/4`, and `α = 1/2`. -/
theorem nonvacuity_constructible_logAlpha :
    IsConstructibleLogAlpha 0 (fun _ => 1) ∧
    IsConstructibleLogAlpha ((1 / 4 : ℚ) : ℝ) (ratLogAlpha 1 4) ∧
    IsConstructibleLogAlpha ((1 / 2 : ℚ) : ℝ) (ratLogAlpha 1 2) := by
  have h14 : IsConstructibleLogAlpha ((1 / 4 : ℚ) : ℝ) (ratLogAlpha 1 4) := by
    have h := isConstructibleLogAlpha_of_rat (α := (1 / 4 : ℚ)) (by norm_num) (by norm_num)
    have hnum : (1 / 4 : ℚ).num.toNat = 1 := by norm_num
    have hden : (1 / 4 : ℚ).den = 4 := by norm_num
    rwa [hnum, hden] at h
  have h12 : IsConstructibleLogAlpha ((1 / 2 : ℚ) : ℝ) (ratLogAlpha 1 2) := by
    have h := isConstructibleLogAlpha_of_rat (α := (1 / 2 : ℚ)) (by norm_num) (by norm_num)
    have hnum : (1 / 2 : ℚ).num.toNat = 1 := by norm_num
    have hden : (1 / 2 : ℚ).den = 2 := by norm_num
    rwa [hnum, hden] at h
  exact ⟨isConstructibleLogAlpha_zero, h14, h12⟩

/-! ### 4. Weighted Layered Digraph & Normal-Form `SAC^1` Circuit Non-Vacuity -/

/-- Concrete 6-vertex, 3-layer (`depth = 2`, `width = 2`) weighted layered digraph with two
distinct `s → t` paths isolated by vertex weights (`1 < 3`). -/
theorem nonvacuity_weighted_layered_digraph :
    let I : WeightedLayeredInst :=
      { width := 2
        depth := 2
        hwidth := by decide
        edge := fun l u v =>
          if l.val = 0 then decide (u.val = 0)
          else decide (v.val = 1)
        wBits := 3
        weight := fun l u =>
          if l.val = 1 ∧ u.val = 0 then ⟨1, by decide⟩
          else if l.val = 1 ∧ u.val = 1 then ⟨3, by decide⟩
          else ⟨0, by decide⟩
        blockExp := 1
        evalMode := 0
        startL := 0
        startV := 0
        targetL := 2
        targetV := 1
        targetW := 1 }
    I.toGraph.numVertices = 6 ∧
    IsMinIsolatingBlocks I.toGraph I.weightV 1 := by
  intro I
  refine ⟨rfl, ?_⟩
  intro q a b ha hb p1 p2 hmin1 hmin2
  let G := I.toGraph.toLayeredDigraph
  let _ := G.toQuiver
  have hlen1 := p1.layer_end
  have hlen2 := p2.layer_end
  change b.1.val = a.1.val + p1.length at hlen1
  change b.1.val = a.1.val + p2.length at hlen2
  have hb_lt : b.1.val < 3 := b.1.isLt
  cases p1 with
  | nil =>
    cases p2 with
    | nil => rfl
    | cons _ _ => simp only [Quiver.Path.length] at hlen1 hlen2; omega
  | cons p1' e1 =>
    cases p1' with
    | nil =>
      cases p2 with
      | nil => simp only [Quiver.Path.length] at hlen1 hlen2; omega
      | cons p2' e2 =>
        cases p2' with
        | nil =>
          have : e1 = e2 := Subsingleton.elim _ _
          subst this; rfl
        | cons _ _ => simp only [Quiver.Path.length] at hlen1 hlen2; omega
    | cons p1'' e1' =>
      cases p1'' with
      | nil =>
        cases p2 with
        | nil => simp only [Quiver.Path.length] at hlen1 hlen2; omega
        | cons p2' e2 =>
          cases p2' with
          | nil => simp only [Quiver.Path.length] at hlen1 hlen2; omega
          | cons p2'' e2' =>
            cases p2'' with
            | nil =>
              rename_i m1 m2
              have ha0 : a.1.val = 0 := by
                have h1 := e1.down.1; have h1' := e1'.down.1; omega
              have hm1l : m1.1.val = 1 := by have := e1'.down.1; omega
              have hm2l : m2.1.val = 1 := by have := e2'.down.1; omega
              have hb2 : b.1.val = 2 := by have := e1.down.1; omega
              have hau : a.2.val = 0 := by
                have h1e := e1'.down.2
                have hlt1 : a.2.val < 2 := a.2.isLt
                have hlt2 : m1.2.val < 2 := m1.2.isLt
                simp only [I, WeightedLayeredInst.toGraph_edge,
                  ha0, hlt1, hlt2, show (0 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte,
                  decide_eq_true_eq] at h1e
                exact h1e
              have hbv : b.2.val = 1 := by
                have h1e' := e1.down.2
                have hlt1 : m1.2.val < 2 := m1.2.isLt
                have hlt2 : b.2.val < 2 := b.2.isLt
                simp only [I, WeightedLayeredInst.toGraph_edge,
                  hm1l, hlt1, hlt2, show (1 : ℕ) < 2 by decide, show (1 : ℕ) ≠ 0 by decide,
                  ↓reduceDIte, ↓reduceIte, decide_eq_true_eq] at h1e'
                exact h1e'
              let m0 : Fin (I.toGraph.depth + 1) × Fin I.toGraph.width :=
                (⟨1, by decide⟩, ⟨0, by decide⟩)
              have hstepA : G.Adj a m0 := by
                refine ⟨by change 1 = a.1.val + 1; omega, ?_⟩
                simp [I, WeightedLayeredInst.toGraph_edge, ha0, hau, m0]
              have hstepB : G.Adj m0 b := by
                refine ⟨by change b.1.val = 1 + 1; omega, ?_⟩
                simp [I, WeightedLayeredInst.toGraph_edge, hbv, m0]
              let p0 : G.Path a b :=
                Quiver.Path.cons (Quiver.Path.cons Quiver.Path.nil ⟨hstepA⟩) ⟨hstepB⟩
              have hverts : ∀ (m : Fin (I.toGraph.depth + 1) × Fin I.toGraph.width)
                  (ea : a ⟶ m) (eb : m ⟶ b),
                  LayeredDigraph.Path.internalWeight I.weightV
                    ((Quiver.Path.nil.cons ea).cons eb : G.Path a b) = I.weightV m := by
                intro m ea eb
                simp [LayeredDigraph.Path.internalWeight, LayeredDigraph.Path.internalVertices,
                  LayeredDigraph.Path.vertices, Quiver.Path.vertices_cons,
                  Quiver.Path.vertices_nil]
              have hp0W : LayeredDigraph.Path.internalWeight I.weightV p0 = 1 := by
                dsimp only [p0]; rw [hverts]; decide
              have hm1_eq : m1.2.val = 0 := by
                by_contra hne
                have hm1_lt : m1.2.val < 2 := m1.2.isLt
                have hm1_1 : m1.2.val = 1 := by omega
                have hle := hmin1 p0
                rw [hp0W, hverts] at hle
                have hw1 : I.weightV m1 = 3 := by
                  simp [I, WeightedLayeredInst.weightV_eq, WeightedLayeredInst.weightFn_eq,
                    hm1l, hm1_1]
                omega
              have hm2_eq : m2.2.val = 0 := by
                by_contra hne
                have hm2_lt : m2.2.val < 2 := m2.2.isLt
                have hm2_1 : m2.2.val = 1 := by omega
                have hle := hmin2 p0
                rw [hp0W, hverts] at hle
                have hw2 : I.weightV m2 = 3 := by
                  simp [I, WeightedLayeredInst.weightV_eq, WeightedLayeredInst.weightFn_eq,
                    hm2l, hm2_1]
                omega
              have hmEq : m1 = m2 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
              subst hmEq
              have he1 : e1 = e2 := Subsingleton.elim _ _
              have he1' : e1' = e2' := Subsingleton.elim _ _
              subst he1; subst he1'; rfl
            | cons _ _ => simp only [Quiver.Path.length] at hlen1 hlen2; omega
      | cons _ _ => simp only [Quiver.Path.length] at hlen1; omega

/-- Concrete 5-gate, depth-2 normal-form `SAC^1` circuit (`leaf false`, `leaf true`, two unary
AND gates at layer 1 with distinct weights `1 < 3`, and an OR output gate at layer 2 with both
AND gates as children), proving two distinct proof trees exist and `w` is min-isolating. -/
theorem nonvacuity_sac1_circuit :
    let C : LayeredSemiUnboundedCircuit (Fin 5) :=
      { layer := ![0, 0, 1, 1, 2]
        kind := ![.leaf false, .leaf true, .and (.unary 1), .and (.unary 1), .or]
        orChild := fun g c => g = 4 ∧ (c = 2 ∨ c = 3)
        layer_andUnary := by
          intro g c hk
          fin_cases g <;> simp only [Fin.reduceFinMk, Matrix.cons_val] at hk <;> cases hk <;> decide
        layer_andBinary := by
          intro g c1 c2 hk
          fin_cases g <;> simp only [Fin.reduceFinMk, Matrix.cons_val] at hk <;> cases hk
        layer_orChild := by
          intro g c _ hc; rcases hc with ⟨rfl, rfl | rfl⟩ <;> decide }
    let w : Fin 5 → ℕ := ![0, 0, 1, 3, 0]
    C.InNormalForm ∧
    (∃ t1 t2 : C.ProofTree 4, t1 ≠ t2) ∧
    C.IsMinIsolating w ∧
    WeightedCircuitInst.ofCircuit C
      ⟨fun {g} hg => by
          fin_cases g
          · exact ⟨false, rfl⟩
          · exact ⟨true, rfl⟩
          · exact absurd hg (by decide)
          · exact absurd hg (by decide)
          · exact absurd hg (by decide),
        fun {g} hg => by
          fin_cases g
          · exact absurd hg (by decide)
          · exact absurd hg (by decide)
          · exact ⟨.unary 1, rfl⟩
          · exact ⟨.unary 1, rfl⟩
          · exact absurd hg (by decide),
        fun {g} hpos heven => by
          fin_cases g
          · exact absurd hpos (by decide)
          · exact absurd hpos (by decide)
          · exact absurd heven (by decide)
          · exact absurd heven (by decide)
          · rfl⟩
      (by decide) 2 (fun g => by fin_cases g <;> decide)
      3 w (fun g => by fin_cases g <;> decide) 2 2 4 0 ∈ SAC1ProofTreeExist := by
  intro C w
  have hnorm : C.InNormalForm :=
    ⟨fun {g} hg => by
        fin_cases g
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
        · exact absurd hg (by decide)
        · exact absurd hg (by decide)
        · exact absurd hg (by decide),
      fun {g} hg => by
        fin_cases g
        · exact absurd hg (by decide)
        · exact absurd hg (by decide)
        · exact ⟨.unary 1, rfl⟩
        · exact ⟨.unary 1, rfl⟩
        · exact absurd hg (by decide),
      fun {g} hpos heven => by
        fin_cases g
        · exact absurd hpos (by decide)
        · exact absurd hpos (by decide)
        · exact absurd heven (by decide)
        · exact absurd heven (by decide)
        · rfl⟩
  let tLeaf : C.ProofTree 1 := .leaf rfl
  let tA2 : C.ProofTree 2 := .andUnary rfl tLeaf
  let tA3 : C.ProofTree 3 := .andUnary rfl tLeaf
  let tOr2 : C.ProofTree 4 := .orChoice rfl ⟨rfl, Or.inl rfl⟩ tA2
  let tOr3 : C.ProofTree 4 := .orChoice rfl ⟨rfl, Or.inr rfl⟩ tA3
  have hwA2 : ∀ t : C.ProofTree 2, t.weight w = 1 := fun t => by
    cases t with
    | andUnary hk sub =>
      simp only [C, Matrix.cons_val] at hk
      cases hk
      cases sub with
      | leaf _ => rfl
      | andUnary hk' _ => simp [C] at hk'
      | andBinary hk' _ _ => simp [C] at hk'
      | orChoice hk' _ _ => simp [C] at hk'
    | leaf hk => simp [C] at hk
    | andBinary hk _ _ => simp [C] at hk
    | orChoice hk _ _ => simp [C] at hk
  have hwA3 : ∀ t : C.ProofTree 3, t.weight w = 3 := fun t => by
    cases t with
    | andUnary hk sub =>
      simp only [C, Matrix.cons_val] at hk
      cases hk
      cases sub with
      | leaf _ => rfl
      | andUnary hk' _ => simp [C] at hk'
      | andBinary hk' _ _ => simp [C] at hk'
      | orChoice hk' _ _ => simp [C] at hk'
    | leaf hk => simp [C] at hk
    | andBinary hk _ _ => simp [C] at hk
    | orChoice hk _ _ => simp [C] at hk
  have hne : tOr2 ≠ tOr3 := by
    intro heq
    have h := congrArg (ProofTree.weight w) heq
    change w 4 + tA2.weight w = w 4 + tA3.weight w at h
    rw [hwA2 tA2, hwA3 tA3] at h
    omega
  have hiso : C.IsMinIsolating w := by
    refine C.isMinIsolating_of_separated w fun g _ u v hu hv huv tu tv _ _ => ?_
    rcases hu with ⟨rfl, rfl | rfl⟩ <;> rcases hv with ⟨_, rfl | rfl⟩
    · exact absurd rfl huv
    · rw [hwA2 tu, hwA3 tv]; decide
    · rw [hwA3 tu, hwA2 tv]; decide
    · exact absurd rfl huv
  refine ⟨hnorm, ⟨tOr2, tOr3, hne⟩, hiso, ?_⟩
  refine ⟨by decide, ?_⟩
  rw [WeightedCircuitInst.ofCircuit_toCircuit C hnorm]
  exact ⟨tOr2⟩

/-! ### 5. Universal Hashing & Multi-Solution SAT Non-Vacuity (`log2.tex`, `oracle.tex`) -/

/-- Non-degenerate 3-variable CNF with two distinct satisfying assignments and an unsatisfiable
2-variable CNF, together with a concrete `cwPrime` / `universal_hashing_lemma` witness. -/
theorem nonvacuity_hashing_and_sat :
    let φ : CNF ℕ := [[(0, true), (1, true)], [(1, false), (2, true)], [(0, true), (2, false)]]
    let ψ : CNF ℕ := [[(0, true)], [(0, false)], [(1, true), (1, false)]]
    SAT.verifier (φ, [true, false, false, false]) = true ∧
    SAT.verifier (φ, [true, true, true, true]) = true ∧
    (∀ y : List Bool, y.length = 2 → SAT.verifier (ψ, y) = false) ∧
    Nat.Prime (cwPrime 5 3) ∧ 0 < cwSeedSpace 5 3 := by
  intro φ ψ
  refine ⟨by decide, by decide, ?_, (cwPrime_spec 5 3).1, cwSeedSpace_pos 5 3⟩
  intro y hlen
  rcases y with _ | ⟨b0, _ | ⟨b1, _ | t⟩⟩
  · simp at hlen
  · simp at hlen
  · cases b0 <;> cases b1 <;> decide
  · simp at hlen

end Papers.arxiv_2512_09374
