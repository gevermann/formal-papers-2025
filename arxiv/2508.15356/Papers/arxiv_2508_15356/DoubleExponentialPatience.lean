module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.Defs
public import Papers.arxiv_2508_15356.MarkovChainTheory
public import Papers.arxiv_2508_15356.MDPOptimality
public import Papers.arxiv_2508_15356.PolySystemBall
import Mathlib.Tactic

/-!
# Double-Exponential Patience for Constrained Stationary Nash Equilibria

This module proves Lemma `lem:double-exponential-patience` of Asadi, Brice, Chatterjee, and
Thejaswini (`arXiv:2508.15356`, `main.tex:620-627`) unconditionally under standard Lean axioms:

* `exists_constrainedNE_doubleExp_lower_bound`: if a finite stochastic game `G` with rational
  bit-size `τ` admits a constrained stationary Nash equilibrium with payoffs in `[x, y]`, then
  it admits a constrained stationary Nash equilibrium `σ'` whose nonzero strategy probabilities
  are at least `(2 ^ (τ * 2 ^ (80 * (G.numEdges * Fintype.card Pl + 1))))⁻¹`.
-/

public section

namespace Papers.arxiv_2508_15356

open MvPolynomial

section PatienceSystem

/-- Bundled problem context for the fixed-support polynomial system proving
`lem:double-exponential-patience`. -/
private structure PatienceCtx (V Pl : Type*) [Fintype V] [DecidableEq V]
    [Fintype Pl] [DecidableEq Pl] where
  G : StochasticGame V Pl
  x : Pl → ℝ
  y : Pl → ℝ
  τ : ℕ
  hτ : HasRationalBitSize G x y τ
  σ : G.StrategyProfile
  hσ : G.IsConstrainedNashEquilibrium x y σ
  E_pl : Finset (V × V)
  hE_pl : E_pl = Finset.univ.filter fun e => G.owner e.1 ≠ none ∧ e.2 ∈ G.edges e.1
  S : Finset (V × V)
  hS : S = E_pl.filter fun e => 0 < G.transitionMatrix σ e.1 e.2
  V_nt : Finset V
  hV_nt : V_nt = Finset.univ.filter fun v => (G.edges v).Nonempty
  eS : S ≃ Fin S.card
  eV : V_nt ≃ Fin V_nt.card
  eP : Pl ≃ Fin (Fintype.card Pl)

variable {V Pl : Type*} [Fintype V] [DecidableEq V] [Fintype Pl] [DecidableEq Pl]

private theorem PatienceCtx.mem_V_nt_nonempty (c : PatienceCtx V Pl) {v : V} (hv : v ∈ c.V_nt) :
    (c.G.edges v).Nonempty := by
  rw [c.hV_nt] at hv; exact (Finset.mem_filter.mp hv).2

private theorem PatienceCtx.mem_S_pos (c : PatienceCtx V Pl) {e : V × V} (he : e ∈ c.S) :
    0 < c.G.transitionMatrix c.σ e.1 e.2 := by
  rw [c.hS] at he; exact (Finset.mem_filter.mp he).2

private theorem PatienceCtx.mem_S_edge (c : PatienceCtx V Pl) {e : V × V} (he : e ∈ c.S) :
    e.2 ∈ c.G.edges e.1 := by
  rw [c.hS] at he
  have h1 := (Finset.mem_filter.mp he).1
  rw [c.hE_pl] at h1
  exact (Finset.mem_filter.mp h1).2.2

private def PatienceCtx.k (c : PatienceCtx V Pl) : ℕ :=
  2 * c.S.card + 2 * c.V_nt.card * Fintype.card Pl

private theorem PatienceCtx.prod_lt (c : PatienceCtx V Pl) (i : Pl) (v : V) (hv : v ∈ c.V_nt) :
    (c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1 < c.V_nt.card * Fintype.card Pl := by
  have hi := (c.eP i).2; have hvi := (c.eV ⟨v, hv⟩).2
  rw [Nat.mul_comm c.V_nt.card (Fintype.card Pl)]
  calc (c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1
      < (c.eP i).1 * c.V_nt.card + c.V_nt.card := Nat.add_lt_add_left hvi _
    _ = ((c.eP i).1 + 1) * c.V_nt.card := by ring
    _ ≤ Fintype.card Pl * c.V_nt.card := Nat.mul_le_mul_right _ hi

private def PatienceCtx.idxP (c : PatienceCtx V Pl) (e : V × V) (he : e ∈ c.S) : Fin c.k :=
  ⟨(c.eS ⟨e, he⟩).1, by have := (c.eS ⟨e, he⟩).2; unfold PatienceCtx.k; omega⟩

private def PatienceCtx.idxG (c : PatienceCtx V Pl) (e : V × V) (he : e ∈ c.S) : Fin c.k :=
  ⟨c.S.card + (c.eS ⟨e, he⟩).1, by have := (c.eS ⟨e, he⟩).2; unfold PatienceCtx.k; omega⟩

private def PatienceCtx.idxR (c : PatienceCtx V Pl) (i : Pl) (v : V) (hv : v ∈ c.V_nt) :
    Fin c.k :=
  ⟨2 * c.S.card + (c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1, by
    have := c.prod_lt i v hv; unfold PatienceCtx.k; rw [mul_assoc]; omega⟩

private def PatienceCtx.idxM (c : PatienceCtx V Pl) (i : Pl) (v : V) (hv : v ∈ c.V_nt) :
    Fin c.k :=
  ⟨2 * c.S.card + c.V_nt.card * Fintype.card Pl + (c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1, by
    have := c.prod_lt i v hv; unfold PatienceCtx.k; rw [mul_assoc]; omega⟩

private noncomputable def PatienceCtx.payRowDen (c : PatienceCtx V Pl) (v : V) (i : Pl) : ℕ :=
  ∏ w ∈ c.G.edges v, if h : w ∈ c.G.terminals then (c.hτ.2.2.1 w h i).choose.den else 1

private noncomputable def PatienceCtx.probRowDen (c : PatienceCtx V Pl) (v : V) : ℕ :=
  if h : c.G.owner v = none ∧ (c.G.edges v).Nonempty then
    ∏ w ∈ c.G.edges v, if hw : w ∈ c.G.edges v then (c.hτ.2.1 v h.1 h.2 w hw).choose.den else 1
  else 1

private theorem PatienceCtx.payRowDen_pos (c : PatienceCtx V Pl) (v : V) (i : Pl) :
    1 ≤ c.payRowDen v i :=
  Finset.one_le_prod fun w _ => by
    by_cases h : w ∈ c.G.terminals
    · simp only [h, ↓reduceDIte]; exact (c.hτ.2.2.1 w h i).choose.pos
    · simp [h]

private theorem PatienceCtx.probRowDen_pos (c : PatienceCtx V Pl) (v : V) :
    1 ≤ c.probRowDen v := by
  unfold PatienceCtx.probRowDen; split_ifs with h
  · exact Finset.one_le_prod fun w hw => by
      simp only [hw, ↓reduceDIte]; exact (c.hτ.2.1 v h.1 h.2 w hw).choose.pos
  · exact le_rfl

private theorem PatienceCtx.prod_edges_le (c : PatienceCtx V Pl) (v : V) (f : V → ℕ)
    (hf : ∀ w ∈ c.G.edges v, f w ≤ 2 ^ c.τ) :
    ∏ w ∈ c.G.edges v, f w ≤ 2 ^ (c.τ * c.G.numEdges) := by
  calc _ ≤ ∏ _w ∈ c.G.edges v, 2 ^ c.τ := Finset.prod_le_prod hf
    _ = (2 ^ c.τ) ^ (c.G.edges v).card := Finset.prod_const _
    _ = 2 ^ (c.τ * (c.G.edges v).card) := by rw [← pow_mul]
    _ ≤ 2 ^ (c.τ * c.G.numEdges) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c.τ (c.G.card_edges_le_numEdges v))

private theorem PatienceCtx.payRowDen_le (c : PatienceCtx V Pl) (v : V) (i : Pl) :
    c.payRowDen v i ≤ 2 ^ (c.τ * c.G.numEdges) :=
  c.prod_edges_le v _ fun w _ => by
    split_ifs with h
    · exact (c.hτ.2.2.1 w h i).choose_spec.2.2
    · exact Nat.one_le_two_pow

private theorem PatienceCtx.probRowDen_le (c : PatienceCtx V Pl) (v : V) :
    c.probRowDen v ≤ 2 ^ (c.τ * c.G.numEdges) := by
  unfold PatienceCtx.probRowDen
  split_ifs with h
  · exact c.prod_edges_le v _ fun w hw => by
      simp only [hw, ↓reduceDIte]; exact (c.hτ.2.1 v h.1 h.2 w hw).choose_spec.2.2
  · exact Nat.one_le_two_pow

private theorem PatienceCtx.mul_erase_prod_le (c : PatienceCtx V Pl) (v w : V)
    (hw : w ∈ c.G.edges v) (a : ℕ) (ha : a ≤ 2 ^ c.τ) (f : V → ℕ)
    (hf : ∀ u ∈ (c.G.edges v).erase w, f u ≤ 2 ^ c.τ) :
    a * ∏ u ∈ (c.G.edges v).erase w, f u ≤ 2 ^ (c.τ * c.G.numEdges) := by
  have hrest : (∏ u ∈ (c.G.edges v).erase w, f u) ≤ (2 ^ c.τ) ^ ((c.G.edges v).erase w).card := by
    calc _ ≤ ∏ _u ∈ (c.G.edges v).erase w, 2 ^ c.τ := Finset.prod_le_prod hf
      _ = (2 ^ c.τ) ^ ((c.G.edges v).erase w).card := Finset.prod_const _
  calc a * ∏ u ∈ (c.G.edges v).erase w, f u
      ≤ 2 ^ c.τ * (2 ^ c.τ) ^ ((c.G.edges v).erase w).card := Nat.mul_le_mul ha hrest
    _ = (2 ^ c.τ) ^ (((c.G.edges v).erase w).card + 1) := (pow_succ' _ _).symm
    _ = (2 ^ c.τ) ^ (c.G.edges v).card := by rw [Finset.card_erase_add_one hw]
    _ = 2 ^ (c.τ * (c.G.edges v).card) := by rw [← pow_mul]
    _ ≤ 2 ^ (c.τ * c.G.numEdges) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c.τ (c.G.card_edges_le_numEdges v))

private lemma PatienceCtx.payInt (c : PatienceCtx V Pl) (v : V) (i : Pl) (w : V)
    (hw : w ∈ c.G.edges v) (ht : w ∈ c.G.terminals) :
    ∃ a : ℤ, a.natAbs ≤ 2 ^ (c.τ * c.G.numEdges) ∧
      (a : ℝ) = (c.payRowDen v i : ℝ) * c.G.payoff w i := by
  let q := (c.hτ.2.2.1 w ht i).choose
  let rest := ∏ u ∈ (c.G.edges v).erase w,
    (if h : u ∈ c.G.terminals then (c.hτ.2.2.1 u h i).choose.den else 1)
  have hfactor : c.payRowDen v i = q.den * rest := by
    unfold PatienceCtx.payRowDen; rw [← Finset.mul_prod_erase _ _ hw]
    simp only [ht, ↓reduceDIte, q, rest]
  refine ⟨q.num * (rest : ℕ), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine c.mul_erase_prod_le v w hw q.num.natAbs (c.hτ.2.2.1 w ht i).choose_spec.2.1 _ fun u _ =>
      ?_
    split_ifs with h
    · exact (c.hτ.2.2.1 u h i).choose_spec.2.2
    · exact Nat.one_le_two_pow
  · rw [hfactor, ← (c.hτ.2.2.1 w ht i).choose_spec.1]
    have hrat : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
    push_cast; rw [← hrat]; ring

private lemma PatienceCtx.probInt (c : PatienceCtx V Pl) (v w : V)
    (ho : c.G.owner v = none) (hne : (c.G.edges v).Nonempty) (hw : w ∈ c.G.edges v) :
    ∃ a : ℤ, a.natAbs ≤ 2 ^ (c.τ * c.G.numEdges) ∧
      (a : ℝ) = (c.probRowDen v : ℝ) * c.G.prob v w := by
  let q := (c.hτ.2.1 v ho hne w hw).choose
  let rest := ∏ u ∈ (c.G.edges v).erase w,
    (if hu : u ∈ c.G.edges v then (c.hτ.2.1 v ho hne u hu).choose.den else 1)
  have hfactor : c.probRowDen v = q.den * rest := by
    unfold PatienceCtx.probRowDen; simp only [ho, hne, and_self, ↓reduceDIte]
    rw [← Finset.mul_prod_erase _ _ hw]; simp only [hw, ↓reduceDIte, q, rest]
  refine ⟨q.num * (rest : ℕ), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact c.mul_erase_prod_le v w hw q.num.natAbs (c.hτ.2.1 v ho hne w hw).choose_spec.2.1 _
      fun u hu => by
        have hu' : u ∈ c.G.edges v := Finset.mem_of_mem_erase hu
        simp only [hu', ↓reduceDIte]; exact (c.hτ.2.1 v ho hne u hu').choose_spec.2.2
  · rw [hfactor, ← (c.hτ.2.1 v ho hne w hw).choose_spec.1]
    have hrat : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
    push_cast; rw [← hrat]; ring

private noncomputable def PatienceCtx.polyR (c : PatienceCtx V Pl) (v : V) (i : Pl) (w : V) :
    MvPolynomial (Fin c.k) ℤ :=
  if hwV : w ∈ c.V_nt then
    @ite _ (CanReach (c.G.transitionMatrix c.σ) w c.G.terminals) (Classical.propDecidable _)
      (MvPolynomial.C (c.payRowDen v i : ℤ) * MvPolynomial.X (c.idxR i w hwV)) 0
  else if hwe : w ∈ c.G.edges v then
    if hwt : w ∈ c.G.terminals then MvPolynomial.C (c.payInt v i w hwe hwt).choose else 0
  else 0

private noncomputable def PatienceCtx.polyM (c : PatienceCtx V Pl) (v : V) (i : Pl) (w : V) :
    MvPolynomial (Fin c.k) ℤ :=
  if hwV : w ∈ c.V_nt then
    MvPolynomial.C (c.payRowDen v i : ℤ) * MvPolynomial.X (c.idxM i w hwV)
  else if hwe : w ∈ c.G.edges v then
    if hwt : w ∈ c.G.terminals then MvPolynomial.C (c.payInt v i w hwe hwt).choose else 0
  else 0

private theorem PatienceCtx.polyR_deg (c : PatienceCtx V Pl) (v : V) (i : Pl) (w : V) :
    (c.polyR v i w).totalDegree ≤ 1 := by
  classical
  unfold PatienceCtx.polyR
  split_ifs
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]; exact MvPolynomial.totalDegree_X_le _)
  · simp
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  · simp
  · simp

private theorem PatienceCtx.polyM_deg (c : PatienceCtx V Pl) (v : V) (i : Pl) (w : V) :
    (c.polyM v i w).totalDegree ≤ 1 := by
  unfold PatienceCtx.polyM
  split_ifs
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]; exact MvPolynomial.totalDegree_X_le _)
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  · simp
  · simp

private theorem PatienceCtx.polyR_norm (c : PatienceCtx V Pl) (v : V) (i : Pl) (w : V) :
    (c.polyR v i w).coeffNorm1 ≤ 2 ^ (c.τ * c.G.numEdges) := by
  classical
  unfold PatienceCtx.polyR
  split_ifs with hwV _ hwe hwt
  · exact (MvPolynomial.coeffNorm1_mul_le _ _).trans (by
      rw [MvPolynomial.coeffNorm1_C, MvPolynomial.coeffNorm1_X, mul_one, Int.natAbs_natCast]
      exact c.payRowDen_le v i)
  · simp
  · rw [MvPolynomial.coeffNorm1_C]; exact (c.payInt v i w hwe hwt).choose_spec.1
  · simp
  · simp

private theorem PatienceCtx.polyM_norm (c : PatienceCtx V Pl) (v : V) (i : Pl) (w : V) :
    (c.polyM v i w).coeffNorm1 ≤ 2 ^ (c.τ * c.G.numEdges) := by
  unfold PatienceCtx.polyM
  split_ifs with hwV hwe hwt
  · exact (MvPolynomial.coeffNorm1_mul_le _ _).trans (by
      rw [MvPolynomial.coeffNorm1_C, MvPolynomial.coeffNorm1_X, mul_one, Int.natAbs_natCast]
      exact c.payRowDen_le v i)
  · rw [MvPolynomial.coeffNorm1_C]; exact (c.payInt v i w hwe hwt).choose_spec.1
  · simp
  · simp

private noncomputable def PatienceCtx.eqRecip (c : PatienceCtx V Pl) :
    List (MvPolynomial (Fin c.k) ℤ) :=
  c.S.toList.map fun e =>
    if he : e ∈ c.S then MvPolynomial.X (c.idxG e he) * MvPolynomial.X (c.idxP e he) - 1 else 0

private noncomputable def PatienceCtx.eqRowSum (c : PatienceCtx V Pl) :
    List (MvPolynomial (Fin c.k) ℤ) :=
  c.V_nt.toList.map fun v =>
    if c.G.owner v ≠ none then
      (∑ w ∈ c.G.edges v, if he : (v, w) ∈ c.S then MvPolynomial.X (c.idxP (v, w) he) else 0) - 1
    else 0

private noncomputable def PatienceCtx.eqPayoff (c : PatienceCtx V Pl) :
    List (MvPolynomial (Fin c.k) ℤ) :=
  (Finset.univ (α := Pl)).toList.flatMap fun i =>
    c.V_nt.toList.map fun v =>
      if hv : v ∈ c.V_nt then
        @ite _ (CanReach (c.G.transitionMatrix c.σ) v c.G.terminals) (Classical.propDecidable _)
          (if ho : c.G.owner v = none then
            have hne : (c.G.edges v).Nonempty := c.mem_V_nt_nonempty hv
            MvPolynomial.C ((c.probRowDen v * c.payRowDen v i : ℕ) : ℤ) *
                MvPolynomial.X (c.idxR i v hv) -
              ∑ w ∈ c.G.edges v,
                if hw : w ∈ c.G.edges v then
                  MvPolynomial.C (c.probInt v w ho hne hw).choose * c.polyR v i w
                else 0
          else
            MvPolynomial.C (c.payRowDen v i : ℤ) * MvPolynomial.X (c.idxR i v hv) -
              ∑ w ∈ c.G.edges v,
                if he : (v, w) ∈ c.S then MvPolynomial.X (c.idxP (v, w) he) * c.polyR v i w else 0)
          0
      else 0

private noncomputable def PatienceCtx.eqMdpOther (c : PatienceCtx V Pl) :
    List (MvPolynomial (Fin c.k) ℤ) :=
  (Finset.univ (α := Pl)).toList.flatMap fun i =>
    c.V_nt.toList.map fun v =>
      if hv : v ∈ c.V_nt then
        if c.G.owner v = some i then 0
        else if ho : c.G.owner v = none then
          have hne : (c.G.edges v).Nonempty := c.mem_V_nt_nonempty hv
          MvPolynomial.C ((c.probRowDen v * c.payRowDen v i : ℕ) : ℤ) *
              MvPolynomial.X (c.idxM i v hv) -
            ∑ w ∈ c.G.edges v,
              if hw : w ∈ c.G.edges v then
                MvPolynomial.C (c.probInt v w ho hne hw).choose * c.polyM v i w
              else 0
        else
          MvPolynomial.C (c.payRowDen v i : ℤ) * MvPolynomial.X (c.idxM i v hv) -
            ∑ w ∈ c.G.edges v,
              if he : (v, w) ∈ c.S then MvPolynomial.X (c.idxP (v, w) he) * c.polyM v i w else 0
      else 0

private noncomputable def PatienceCtx.eqs (c : PatienceCtx V Pl) :
    List (MvPolynomial (Fin c.k) ℤ) :=
  c.eqRecip ++ c.eqRowSum ++ c.eqPayoff ++ c.eqMdpOther

private noncomputable def PatienceCtx.nnProb (c : PatienceCtx V Pl) :
    List (MvPolynomial (Fin c.k) ℤ) :=
  c.S.toList.map fun e => if he : e ∈ c.S then MvPolynomial.X (c.idxP e he) else 0

private noncomputable def PatienceCtx.nnMdp0 (c : PatienceCtx V Pl) :
    List (MvPolynomial (Fin c.k) ℤ) :=
  (Finset.univ (α := Pl)).toList.flatMap fun i =>
    c.V_nt.toList.map fun v => if hv : v ∈ c.V_nt then MvPolynomial.X (c.idxM i v hv) else 0

private noncomputable def PatienceCtx.nnMdpEdge (c : PatienceCtx V Pl) :
    List (MvPolynomial (Fin c.k) ℤ) :=
  c.E_pl.toList.map fun e =>
    if hv : e.1 ∈ c.V_nt then
      match c.G.owner e.1 with
      | none => 0
      | some i =>
        if hwV : e.2 ∈ c.V_nt then
          MvPolynomial.X (c.idxM i e.1 hv) - MvPolynomial.X (c.idxM i e.2 hwV)
        else if hwt : e.2 ∈ c.G.terminals then
          let q := (c.hτ.2.2.1 e.2 hwt i).choose
          MvPolynomial.C (q.den : ℤ) * MvPolynomial.X (c.idxM i e.1 hv) - MvPolynomial.C q.num
        else 0
    else 0

private noncomputable def PatienceCtx.initRPoly (c : PatienceCtx V Pl) (i : Pl)
    (hv0 : c.G.init ∈ c.V_nt) : MvPolynomial (Fin c.k) ℤ :=
  @ite _ (CanReach (c.G.transitionMatrix c.σ) c.G.init c.G.terminals) (Classical.propDecidable _)
    (MvPolynomial.X (c.idxR i c.G.init hv0)) 0

private noncomputable def PatienceCtx.nnInit (c : PatienceCtx V Pl) :
    List (MvPolynomial (Fin c.k) ℤ) :=
  (Finset.univ (α := Pl)).toList.flatMap fun i =>
    if hv0 : c.G.init ∈ c.V_nt then
      let qx := (c.hτ.2.2.2 i).1.choose
      let qy := (c.hτ.2.2.2 i).2.choose
      let rP := c.initRPoly i hv0
      [ rP - MvPolynomial.X (c.idxM i c.G.init hv0),
        MvPolynomial.C (qx.den : ℤ) * rP - MvPolynomial.C qx.num,
        MvPolynomial.C qy.num - MvPolynomial.C (qy.den : ℤ) * rP ]
    else []

private noncomputable def PatienceCtx.nonnegs (c : PatienceCtx V Pl) :
    List (MvPolynomial (Fin c.k) ℤ) :=
  c.nnProb ++ c.nnMdp0 ++ c.nnMdpEdge ++ c.nnInit

private def PatienceCtx.B (c : PatienceCtx V Pl) : ℕ :=
  2 * c.τ * c.G.numEdges + c.G.numEdges + 4

private theorem PatienceCtx.pow_le_B (c : PatienceCtx V Pl) :
    (c.G.numEdges + 1) * 2 ^ (2 * c.τ * c.G.numEdges) ≤ 2 ^ c.B := by
  have hm1 : c.G.numEdges + 1 ≤ 2 ^ (c.G.numEdges + 4) := (nat_le_two_pow _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  calc (c.G.numEdges + 1) * 2 ^ (2 * c.τ * c.G.numEdges)
      ≤ 2 ^ (c.G.numEdges + 4) * 2 ^ (2 * c.τ * c.G.numEdges) := Nat.mul_le_mul_right _ hm1
    _ = 2 ^ c.B := by rw [← pow_add]; congr 1; unfold PatienceCtx.B; omega

private theorem PatienceCtx.two_pow_tau_le_B (c : PatienceCtx V Pl) (hm : 1 ≤ c.G.numEdges) :
    2 * 2 ^ c.τ ≤ 2 ^ c.B := by
  rw [show 2 * 2 ^ c.τ = 2 ^ (c.τ + 1) from (pow_succ' 2 c.τ).symm]
  exact Nat.pow_le_pow_right (by omega) (by unfold PatienceCtx.B; nlinarith [c.hτ.1])

private theorem PatienceCtx.deg_prob_row (c : PatienceCtx V Pl) (v : V) (i : Pl)
    (ho : c.G.owner v = none) (hne : (c.G.edges v).Nonempty) (idx : Fin c.k)
    (poly : V → MvPolynomial (Fin c.k) ℤ) (hpoly : ∀ w, (poly w).totalDegree ≤ 1) :
    (MvPolynomial.C ((c.probRowDen v * c.payRowDen v i : ℕ) : ℤ) * MvPolynomial.X idx -
      ∑ w ∈ c.G.edges v, if hw : w ∈ c.G.edges v then
        MvPolynomial.C (c.probInt v w ho hne hw).choose * poly w else 0).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C]; have := MvPolynomial.totalDegree_X_le (R := ℤ) idx; omega)
  · refine totalDegree_sum_le _ _ 2 fun w hw => ?_
    simp only [hw, ↓reduceDIte]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C]; have := hpoly w; omega)

private theorem PatienceCtx.deg_pl_row (c : PatienceCtx V Pl) (v : V) (i : Pl) (idx : Fin c.k)
    (poly : V → MvPolynomial (Fin c.k) ℤ) (hpoly : ∀ w, (poly w).totalDegree ≤ 1) :
    (MvPolynomial.C (c.payRowDen v i : ℤ) * MvPolynomial.X idx -
      ∑ w ∈ c.G.edges v, if he : (v, w) ∈ c.S then
        MvPolynomial.X (c.idxP (v, w) he) * poly w else 0).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C]; have := MvPolynomial.totalDegree_X_le (R := ℤ) idx; omega)
  · refine totalDegree_sum_le _ _ 2 fun w _ => ?_
    split_ifs with he
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        have h1 := MvPolynomial.totalDegree_X_le (R := ℤ) (c.idxP (v, w) he)
        have h2 := hpoly w; omega)
    · simp

private theorem PatienceCtx.eqs_deg (c : PatienceCtx V Pl) :
    ∀ p ∈ c.eqs, p.totalDegree ≤ 2 := by
  classical
  intro p hp
  simp only [PatienceCtx.eqs, List.mem_append] at hp
  rcases hp with (((h | h) | h) | h)
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
    split_ifs with he
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        have h1 := MvPolynomial.totalDegree_X_le (R := ℤ) (c.idxG e he)
        have h2 := MvPolynomial.totalDegree_X_le (R := ℤ) (c.idxP e he); omega)
    · simp
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
    split_ifs
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine totalDegree_sum_le _ _ 2 fun w _ => ?_
      split_ifs
      · exact (MvPolynomial.totalDegree_X_le _).trans (by omega)
      · simp
    · simp
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h2
    split_ifs with hv _ ho
    · exact c.deg_prob_row v i ho (c.mem_V_nt_nonempty hv) (c.idxR i v hv) _ (c.polyR_deg v i)
    · exact c.deg_pl_row v i (c.idxR i v hv) _ (c.polyR_deg v i)
    · simp
    · simp
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h2
    split_ifs with hv _ ho
    · simp
    · exact c.deg_prob_row v i ho (c.mem_V_nt_nonempty hv) (c.idxM i v hv) _ (c.polyM_deg v i)
    · exact c.deg_pl_row v i (c.idxM i v hv) _ (c.polyM_deg v i)
    · simp

private theorem PatienceCtx.nonnegs_deg (c : PatienceCtx V Pl) :
    ∀ p ∈ c.nonnegs, p.totalDegree ≤ 2 := by
  classical
  intro p hp
  simp only [PatienceCtx.nonnegs, List.mem_append] at hp
  rcases hp with (((h | h) | h) | h)
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
    split_ifs
    · exact (MvPolynomial.totalDegree_X_le _).trans (by omega)
    · simp
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h2
    split_ifs
    · exact (MvPolynomial.totalDegree_X_le _).trans (by omega)
    · simp
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
    by_cases hv : e.1 ∈ c.V_nt
    · simp only [hv, ↓reduceDIte]
      cases hown : c.G.owner e.1 with
      | none => simp
      | some i =>
        dsimp only
        split_ifs
        · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
            ((MvPolynomial.totalDegree_X_le _).trans (by omega))
            ((MvPolynomial.totalDegree_X_le _).trans (by omega)))
        · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
            ((MvPolynomial.totalDegree_mul _ _).trans (by
              rw [MvPolynomial.totalDegree_C]
              have := MvPolynomial.totalDegree_X_le (R := ℤ) (c.idxM i e.1 hv); omega))
            (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
        · simp
    · simp [hv]
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    by_cases hv0 : c.G.init ∈ c.V_nt
    · simp only [hv0, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at h2
      have hdeg_r : (c.initRPoly i hv0).totalDegree ≤ 1 := by
        unfold PatienceCtx.initRPoly
        split_ifs
        · exact MvPolynomial.totalDegree_X_le _
        · simp
      rcases h2 with rfl | rfl | rfl
      · exact (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (hdeg_r.trans (by omega)) ((MvPolynomial.totalDegree_X_le _).trans (by omega)))
      · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C]; omega))
          (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
      · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
          (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _)
          ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C]; omega)))
    · simp [hv0] at h2

private theorem PatienceCtx.norm_prob_row (c : PatienceCtx V Pl) (v : V) (i : Pl)
    (ho : c.G.owner v = none) (hne : (c.G.edges v).Nonempty) (idx : Fin c.k)
    (poly : V → MvPolynomial (Fin c.k) ℤ)
    (hpoly : ∀ w, (poly w).coeffNorm1 ≤ 2 ^ (c.τ * c.G.numEdges)) :
    (MvPolynomial.C ((c.probRowDen v * c.payRowDen v i : ℕ) : ℤ) * MvPolynomial.X idx -
      ∑ w ∈ c.G.edges v, if hw : w ∈ c.G.edges v then
        MvPolynomial.C (c.probInt v w ho hne hw).choose * poly w else 0).coeffNorm1 ≤ 2 ^ c.B := by
  have hL : (MvPolynomial.C ((c.probRowDen v * c.payRowDen v i : ℕ) : ℤ) *
      MvPolynomial.X idx).coeffNorm1 ≤ 2 ^ (2 * c.τ * c.G.numEdges) := by
    refine (MvPolynomial.coeffNorm1_mul_le _ _).trans ?_
    rw [MvPolynomial.coeffNorm1_C, MvPolynomial.coeffNorm1_X, mul_one, Int.natAbs_natCast]
    calc c.probRowDen v * c.payRowDen v i
        ≤ 2 ^ (c.τ * c.G.numEdges) * 2 ^ (c.τ * c.G.numEdges) :=
          Nat.mul_le_mul (c.probRowDen_le v) (c.payRowDen_le v i)
      _ = 2 ^ (2 * c.τ * c.G.numEdges) := by rw [← pow_add]; congr 1; ring
  have hR : (∑ w ∈ c.G.edges v, if hw : w ∈ c.G.edges v then
      MvPolynomial.C (c.probInt v w ho hne hw).choose * poly w else 0).coeffNorm1 ≤
      c.G.numEdges * 2 ^ (2 * c.τ * c.G.numEdges) := by
    refine (MvPolynomial.coeffNorm1_sum_le _ _).trans ?_
    calc _ ≤ ∑ _w ∈ c.G.edges v, 2 ^ (2 * c.τ * c.G.numEdges) := Finset.sum_le_sum fun w hw => by
          simp only [hw, ↓reduceDIte]
          refine (MvPolynomial.coeffNorm1_mul_le _ _).trans ?_
          rw [MvPolynomial.coeffNorm1_C]
          calc _ ≤ 2 ^ (c.τ * c.G.numEdges) * 2 ^ (c.τ * c.G.numEdges) :=
                Nat.mul_le_mul (c.probInt v w ho hne hw).choose_spec.1 (hpoly w)
            _ = 2 ^ (2 * c.τ * c.G.numEdges) := by rw [← pow_add]; congr 1; ring
      _ = (c.G.edges v).card * 2 ^ (2 * c.τ * c.G.numEdges) := by simp
      _ ≤ c.G.numEdges * 2 ^ (2 * c.τ * c.G.numEdges) :=
          Nat.mul_le_mul_right _ (c.G.card_edges_le_numEdges v)
  refine (MvPolynomial.coeffNorm1_sub_le _ _).trans ?_
  calc _ ≤ 2 ^ (2 * c.τ * c.G.numEdges) + c.G.numEdges * 2 ^ (2 * c.τ * c.G.numEdges) :=
        Nat.add_le_add hL hR
    _ = (c.G.numEdges + 1) * 2 ^ (2 * c.τ * c.G.numEdges) := by ring
    _ ≤ 2 ^ c.B := c.pow_le_B

private theorem PatienceCtx.norm_pl_row (c : PatienceCtx V Pl) (v : V) (i : Pl) (idx : Fin c.k)
    (poly : V → MvPolynomial (Fin c.k) ℤ)
    (hpoly : ∀ w, (poly w).coeffNorm1 ≤ 2 ^ (c.τ * c.G.numEdges)) :
    (MvPolynomial.C (c.payRowDen v i : ℤ) * MvPolynomial.X idx -
      ∑ w ∈ c.G.edges v, if he : (v, w) ∈ c.S then
        MvPolynomial.X (c.idxP (v, w) he) * poly w else 0).coeffNorm1 ≤ 2 ^ c.B := by
  have htau2 : c.τ * c.G.numEdges ≤ 2 * c.τ * c.G.numEdges := by nlinarith
  have hL : (MvPolynomial.C (c.payRowDen v i : ℤ) * MvPolynomial.X idx).coeffNorm1 ≤
      2 ^ (2 * c.τ * c.G.numEdges) := by
    refine (MvPolynomial.coeffNorm1_mul_le _ _).trans ?_
    rw [MvPolynomial.coeffNorm1_C, MvPolynomial.coeffNorm1_X, mul_one, Int.natAbs_natCast]
    exact (c.payRowDen_le v i).trans (Nat.pow_le_pow_right (by omega) htau2)
  have hR : (∑ w ∈ c.G.edges v, if he : (v, w) ∈ c.S then
      MvPolynomial.X (c.idxP (v, w) he) * poly w else 0).coeffNorm1 ≤
      c.G.numEdges * 2 ^ (2 * c.τ * c.G.numEdges) := by
    refine (MvPolynomial.coeffNorm1_sum_le _ _).trans ?_
    calc _ ≤ ∑ _w ∈ c.G.edges v, 2 ^ (2 * c.τ * c.G.numEdges) := Finset.sum_le_sum fun w _ => by
          split_ifs with he
          · refine (MvPolynomial.coeffNorm1_mul_le _ _).trans ?_
            rw [MvPolynomial.coeffNorm1_X, one_mul]
            exact (hpoly w).trans (Nat.pow_le_pow_right (by omega) htau2)
          · simp
      _ = (c.G.edges v).card * 2 ^ (2 * c.τ * c.G.numEdges) := by simp
      _ ≤ c.G.numEdges * 2 ^ (2 * c.τ * c.G.numEdges) :=
          Nat.mul_le_mul_right _ (c.G.card_edges_le_numEdges v)
  refine (MvPolynomial.coeffNorm1_sub_le _ _).trans ?_
  calc _ ≤ 2 ^ (2 * c.τ * c.G.numEdges) + c.G.numEdges * 2 ^ (2 * c.τ * c.G.numEdges) :=
        Nat.add_le_add hL hR
    _ = (c.G.numEdges + 1) * 2 ^ (2 * c.τ * c.G.numEdges) := by ring
    _ ≤ 2 ^ c.B := c.pow_le_B

private theorem PatienceCtx.eqs_norm (c : PatienceCtx V Pl) (hm : 1 ≤ c.G.numEdges) :
    ∀ p ∈ c.eqs, p.coeffNorm1 ≤ 2 ^ c.B := by
  classical
  have hB := c.pow_le_B
  have hB2 := c.two_pow_tau_le_B hm
  intro p hp
  simp only [PatienceCtx.eqs, List.mem_append] at hp
  rcases hp with (((h | h) | h) | h)
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
    split_ifs with he
    · refine (MvPolynomial.coeffNorm1_sub_le _ _).trans ?_
      have h1 : (MvPolynomial.X (c.idxG e he) * MvPolynomial.X (c.idxP e he) :
          MvPolynomial (Fin c.k) ℤ).coeffNorm1 ≤ 1 :=
        (MvPolynomial.coeffNorm1_mul_le _ _).trans (by simp [MvPolynomial.coeffNorm1_X])
      rw [MvPolynomial.coeffNorm1_one]
      have := Nat.one_le_two_pow (n := c.τ); omega
    · simp
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
    split_ifs
    · refine (MvPolynomial.coeffNorm1_sub_le _ _).trans ?_
      have hsum : (∑ w ∈ c.G.edges v,
          if he : (v, w) ∈ c.S then MvPolynomial.X (c.idxP (v, w) he) else
            (0 : MvPolynomial (Fin c.k) ℤ)).coeffNorm1 ≤ c.G.numEdges := by
        refine (MvPolynomial.coeffNorm1_sum_le _ _).trans ?_
        calc ∑ w ∈ c.G.edges v, _ ≤ ∑ _w ∈ c.G.edges v, 1 := Finset.sum_le_sum fun w _ => by
              split_ifs <;> simp [MvPolynomial.coeffNorm1_X]
          _ = (c.G.edges v).card := by simp
          _ ≤ c.G.numEdges := c.G.card_edges_le_numEdges v
      rw [MvPolynomial.coeffNorm1_one]
      have : c.G.numEdges + 1 ≤ (c.G.numEdges + 1) * 2 ^ (2 * c.τ * c.G.numEdges) :=
        Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
      omega
    · simp
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h2
    split_ifs with hv _ ho
    · exact c.norm_prob_row v i ho (c.mem_V_nt_nonempty hv) (c.idxR i v hv) _ (c.polyR_norm v i)
    · exact c.norm_pl_row v i (c.idxR i v hv) _ (c.polyR_norm v i)
    · simp
    · simp
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h2
    split_ifs with hv _ ho
    · simp
    · exact c.norm_prob_row v i ho (c.mem_V_nt_nonempty hv) (c.idxM i v hv) _ (c.polyM_norm v i)
    · exact c.norm_pl_row v i (c.idxM i v hv) _ (c.polyM_norm v i)
    · simp

private theorem PatienceCtx.nonnegs_norm (c : PatienceCtx V Pl) (hm : 1 ≤ c.G.numEdges) :
    ∀ p ∈ c.nonnegs, p.coeffNorm1 ≤ 2 ^ c.B := by
  classical
  have hB2 := c.two_pow_tau_le_B hm
  have h1τ : 1 ≤ 2 ^ c.τ := Nat.one_le_two_pow
  have hrat_sub : ∀ (q : ℚ) (p : MvPolynomial (Fin c.k) ℤ),
      q.num.natAbs ≤ 2 ^ c.τ → q.den ≤ 2 ^ c.τ → p.coeffNorm1 ≤ 1 →
      (MvPolynomial.C (q.den : ℤ) * p - MvPolynomial.C q.num).coeffNorm1 ≤ 2 ^ c.B ∧
      (MvPolynomial.C q.num - MvPolynomial.C (q.den : ℤ) * p).coeffNorm1 ≤ 2 ^ c.B :=
    fun q p hnum hden hp => by
      have h1 : (MvPolynomial.C (q.den : ℤ) * p).coeffNorm1 ≤ 2 ^ c.τ :=
        (MvPolynomial.coeffNorm1_mul_le _ _).trans (by
          rw [MvPolynomial.coeffNorm1_C, Int.natAbs_natCast]
          exact (Nat.mul_le_mul hden hp).trans (by rw [mul_one]))
      have h2 : (MvPolynomial.C q.num : MvPolynomial (Fin c.k) ℤ).coeffNorm1 ≤ 2 ^ c.τ := by
        rw [MvPolynomial.coeffNorm1_C]; exact hnum
      exact ⟨(MvPolynomial.coeffNorm1_sub_le _ _).trans (by omega),
             (MvPolynomial.coeffNorm1_sub_le _ _).trans (by omega)⟩
  intro p hp
  simp only [PatienceCtx.nonnegs, List.mem_append] at hp
  rcases hp with (((h | h) | h) | h)
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
    split_ifs
    · rw [MvPolynomial.coeffNorm1_X]; exact Nat.one_le_two_pow
    · simp
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h2
    split_ifs
    · rw [MvPolynomial.coeffNorm1_X]; exact Nat.one_le_two_pow
    · simp
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
    by_cases hv : e.1 ∈ c.V_nt
    · simp only [hv, ↓reduceDIte]
      cases hown : c.G.owner e.1 with
      | none => simp
      | some i =>
        dsimp only
        split_ifs with hwV hwt
        · refine (MvPolynomial.coeffNorm1_sub_le _ _).trans ?_
          rw [MvPolynomial.coeffNorm1_X, MvPolynomial.coeffNorm1_X]; omega
        · exact (hrat_sub _ _ (c.hτ.2.2.1 e.2 hwt i).choose_spec.2.1
            (c.hτ.2.2.1 e.2 hwt i).choose_spec.2.2 (by rw [MvPolynomial.coeffNorm1_X])).1
        · simp
    · simp [hv]
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    by_cases hv0 : c.G.init ∈ c.V_nt
    · simp only [hv0, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at h2
      have hnorm_r : (c.initRPoly i hv0).coeffNorm1 ≤ 1 := by
        unfold PatienceCtx.initRPoly; split_ifs <;> simp [MvPolynomial.coeffNorm1_X]
      rcases h2 with rfl | rfl | rfl
      · refine (MvPolynomial.coeffNorm1_sub_le _ _).trans ?_
        rw [MvPolynomial.coeffNorm1_X]; omega
      · exact (hrat_sub _ _ (c.hτ.2.2.2 i).1.choose_spec.2.1
          (c.hτ.2.2.2 i).1.choose_spec.2.2 hnorm_r).1
      · exact (hrat_sub _ _ (c.hτ.2.2.2 i).2.choose_spec.2.1
          (c.hτ.2.2.2 i).2.choose_spec.2.2 hnorm_r).2
    · simp [hv0] at h2

private noncomputable def PatienceCtx.x₀ (c : PatienceCtx V Pl) : Fin c.k → ℝ := fun idx =>
  let nS := c.S.card
  let nV := c.V_nt.card
  let nP := Fintype.card Pl
  if h1 : idx.1 < nS then
    let e := (c.eS.symm ⟨idx.1, h1⟩).1
    c.G.transitionMatrix c.σ e.1 e.2
  else if h2 : idx.1 < 2 * nS then
    let e := (c.eS.symm ⟨idx.1 - nS, by omega⟩).1
    (c.G.transitionMatrix c.σ e.1 e.2)⁻¹
  else if h3 : idx.1 < 2 * nS + nV * nP then
    let off := idx.1 - 2 * nS
    if hV0 : 0 < nV then
      let i := c.eP.symm ⟨off / nV, by
        have : off < nP * nV := by rw [Nat.mul_comm]; omega
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let v := (c.eV.symm ⟨off % nV, Nat.mod_lt off hV0⟩).1
      c.G.expectedPayoffFrom c.σ i v
    else 0
  else
    let off := idx.1 - (2 * nS + nV * nP)
    if hV0 : 0 < nV then
      let i := c.eP.symm ⟨off / nV, by
        have h2NP : 2 * nV * nP = nV * nP + nV * nP := by ring
        have hidx : idx.1 < 2 * nS + (nV * nP + nV * nP) := by
          have := idx.2; unfold PatienceCtx.k at this; dsimp only [nS, nV, nP] at *; omega
        have : off < nP * nV := by rw [Nat.mul_comm]; omega
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let v := (c.eV.symm ⟨off % nV, Nat.mod_lt off hV0⟩).1
      c.G.mdpValueFrom c.σ i v
    else 0

private theorem PatienceCtx.x₀_idxP (c : PatienceCtx V Pl) (e : V × V) (he : e ∈ c.S) :
    c.x₀ (c.idxP e he) = c.G.transitionMatrix c.σ e.1 e.2 := by
  have h1 : (c.eS ⟨e, he⟩).1 < c.S.card := (c.eS ⟨e, he⟩).2
  simp only [PatienceCtx.x₀, PatienceCtx.idxP, h1, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

private theorem PatienceCtx.x₀_idxG (c : PatienceCtx V Pl) (e : V × V) (he : e ∈ c.S) :
    c.x₀ (c.idxG e he) = (c.G.transitionMatrix c.σ e.1 e.2)⁻¹ := by
  have h1 : ¬ c.S.card + (c.eS ⟨e, he⟩).1 < c.S.card := by omega
  have h2 : c.S.card + (c.eS ⟨e, he⟩).1 < 2 * c.S.card := by have := (c.eS ⟨e, he⟩).2; omega
  simp only [PatienceCtx.x₀, PatienceCtx.idxG, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left,
    Fin.eta, Equiv.symm_apply_apply]

private theorem PatienceCtx.x₀_idxR (c : PatienceCtx V Pl) (i : Pl) (v : V) (hv : v ∈ c.V_nt) :
    c.x₀ (c.idxR i v hv) = c.G.expectedPayoffFrom c.σ i v := by
  have hV0 : 0 < c.V_nt.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hvi := (c.eV ⟨v, hv⟩).2; have hlt := c.prod_lt i v hv
  have hdiv : ((c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1) / c.V_nt.card = (c.eP i).1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hV0, Nat.div_eq_of_lt hvi, add_zero]
  have hmod : ((c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1) % c.V_nt.card = (c.eV ⟨v, hv⟩).1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hvi]
  simp only [PatienceCtx.x₀, PatienceCtx.idxR, show ¬ 2 * c.S.card + (c.eP i).1 * c.V_nt.card +
      (c.eV ⟨v, hv⟩).1 < c.S.card by omega,
    show ¬ 2 * c.S.card + (c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1 < 2 * c.S.card by omega,
    show 2 * c.S.card + (c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1 <
      2 * c.S.card + c.V_nt.card * Fintype.card Pl by omega,
    hV0, ↓reduceDIte, show 2 * c.S.card + (c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1 -
      2 * c.S.card = (c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1 by omega,
    hdiv, hmod, Fin.eta, Equiv.symm_apply_apply]

private theorem PatienceCtx.x₀_idxM (c : PatienceCtx V Pl) (i : Pl) (v : V) (hv : v ∈ c.V_nt) :
    c.x₀ (c.idxM i v hv) = c.G.mdpValueFrom c.σ i v := by
  have hV0 : 0 < c.V_nt.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hvi := (c.eV ⟨v, hv⟩).2
  have hdiv : ((c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1) / c.V_nt.card = (c.eP i).1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hV0, Nat.div_eq_of_lt hvi, add_zero]
  have hmod : ((c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1) % c.V_nt.card = (c.eV ⟨v, hv⟩).1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hvi]
  simp only [PatienceCtx.x₀, PatienceCtx.idxM, show ¬ 2 * c.S.card + c.V_nt.card * Fintype.card Pl +
      (c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1 < c.S.card by omega,
    show ¬ 2 * c.S.card + c.V_nt.card * Fintype.card Pl + (c.eP i).1 * c.V_nt.card +
      (c.eV ⟨v, hv⟩).1 < 2 * c.S.card by omega,
    show ¬ 2 * c.S.card + c.V_nt.card * Fintype.card Pl + (c.eP i).1 * c.V_nt.card +
      (c.eV ⟨v, hv⟩).1 < 2 * c.S.card + c.V_nt.card * Fintype.card Pl by omega,
    hV0, ↓reduceDIte, show 2 * c.S.card + c.V_nt.card * Fintype.card Pl + (c.eP i).1 * c.V_nt.card +
      (c.eV ⟨v, hv⟩).1 - (2 * c.S.card + c.V_nt.card * Fintype.card Pl) =
      (c.eP i).1 * c.V_nt.card + (c.eV ⟨v, hv⟩).1 by omega,
    hdiv, hmod, Fin.eta, Equiv.symm_apply_apply]

private theorem PatienceCtx.eval_polyR_x₀ (c : PatienceCtx V Pl) (v : V) (i : Pl) (w : V)
    (hw : w ∈ c.G.edges v) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀ (c.polyR v i w) =
      (c.payRowDen v i : ℝ) * c.G.expectedPayoffFrom c.σ i w := by
  classical
  unfold PatienceCtx.polyR
  by_cases hwV : w ∈ c.V_nt
  · simp only [hwV, ↓reduceDIte]
    by_cases hcan : CanReach (c.G.transitionMatrix c.σ) w c.G.terminals
    · simp only [hcan, ↓reduceIte, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X, c.x₀_idxR i w hwV]; norm_cast
    · simp only [hcan, ↓reduceIte, MvPolynomial.eval₂_zero]
      rw [c.G.expectedPayoffFrom_eq_expectedReward,
        expectedReward_eq_zero_of_not_canReach (c.G.transitionMatrix_isStochastic c.σ) hcan,
        mul_zero]
  · have hwt : w ∈ c.G.terminals := by
      rw [c.G.mem_terminals, StochasticGame.isTerminal_iff, ← Finset.not_nonempty_iff_eq_empty]
      intro hne; exact hwV (c.hV_nt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩)
    simp only [hwV, hw, hwt, ↓reduceDIte, MvPolynomial.eval₂_C]
    rw [c.G.expectedPayoffFrom_terminal c.σ i ((c.G.mem_terminals w).mp hwt)]
    exact (c.payInt v i w hw hwt).choose_spec.2

private theorem PatienceCtx.eval_polyM_x₀ (c : PatienceCtx V Pl) (v : V) (i : Pl) (w : V)
    (hw : w ∈ c.G.edges v) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀ (c.polyM v i w) =
      (c.payRowDen v i : ℝ) * c.G.mdpValueFrom c.σ i w := by
  have : Nonempty V := ⟨c.G.init⟩
  unfold PatienceCtx.polyM
  by_cases hwV : w ∈ c.V_nt
  · simp only [hwV, ↓reduceDIte, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X, c.x₀_idxM i w hwV]; norm_cast
  · have hwt : w ∈ c.G.terminals := by
      rw [c.G.mem_terminals, StochasticGame.isTerminal_iff, ← Finset.not_nonempty_iff_eq_empty]
      intro hne; exact hwV (c.hV_nt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩)
    simp only [hwV, hw, hwt, ↓reduceDIte, MvPolynomial.eval₂_C]
    rw [(c.G.mdpValueFrom_bellman c.σ i).2.2.1 w hwt]
    exact (c.payInt v i w hw hwt).choose_spec.2

private theorem PatienceCtx.eval_x₀_prob_row (c : PatienceCtx V Pl) (v : V) (i : Pl)
    (ho : c.G.owner v = none) (hne : (c.G.edges v).Nonempty) (idx : Fin c.k)
    (poly : V → MvPolynomial (Fin c.k) ℤ) (val : V → ℝ)
    (hval : c.x₀ idx = val v)
    (heval : ∀ w ∈ c.G.edges v,
      MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀ (poly w) = (c.payRowDen v i : ℝ) * val w)
    (hbell : val v = ∑ w ∈ c.G.edges v, c.G.transitionMatrix c.σ v w * val w) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀
      (MvPolynomial.C ((c.probRowDen v * c.payRowDen v i : ℕ) : ℤ) * MvPolynomial.X idx -
        ∑ w ∈ c.G.edges v, if hw : w ∈ c.G.edges v then
          MvPolynomial.C (c.probInt v w ho hne hw).choose * poly w else 0) = 0 := by
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, hval]
  have hsum : ∑ w ∈ c.G.edges v, MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀
      (if hw : w ∈ c.G.edges v then
        MvPolynomial.C (c.probInt v w ho hne hw).choose * poly w else 0) =
      (c.probRowDen v : ℝ) * (c.payRowDen v i : ℝ) *
        ∑ w ∈ c.G.edges v, c.G.transitionMatrix c.σ v w * val w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [hw, ↓reduceDIte, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, Int.coe_castRingHom,
      (c.probInt v w ho hne hw).choose_spec.2, heval w hw,
      c.G.transitionMatrix_stochastic c.σ hne ho w]; ring
  rw [hsum, ← hbell]; simp only [Int.coe_castRingHom, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  ring

private theorem PatienceCtx.eval_x₀_pl_row (c : PatienceCtx V Pl) (v : V) (i : Pl)
    (ho : c.G.owner v ≠ none) (idx : Fin c.k)
    (poly : V → MvPolynomial (Fin c.k) ℤ) (val : V → ℝ)
    (hval : c.x₀ idx = val v)
    (heval : ∀ w ∈ c.G.edges v,
      MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀ (poly w) = (c.payRowDen v i : ℝ) * val w)
    (hbell : val v = ∑ w ∈ c.G.edges v, c.G.transitionMatrix c.σ v w * val w) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀
      (MvPolynomial.C (c.payRowDen v i : ℤ) * MvPolynomial.X idx -
        ∑ w ∈ c.G.edges v, if he : (v, w) ∈ c.S then
          MvPolynomial.X (c.idxP (v, w) he) * poly w else 0) = 0 := by
  have hP := c.G.transitionMatrix_isStochastic c.σ
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, hval]
  have hsum : ∑ w ∈ c.G.edges v, MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀
      (if he : (v, w) ∈ c.S then MvPolynomial.X (c.idxP (v, w) he) * poly w else 0) =
      (c.payRowDen v i : ℝ) * ∑ w ∈ c.G.edges v, c.G.transitionMatrix c.σ v w * val w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    by_cases he : (v, w) ∈ c.S
    · simp only [he, ↓reduceDIte, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        c.x₀_idxP (v, w) he, heval w hw]; ring
    · simp only [he, ↓reduceDIte, MvPolynomial.eval₂_zero]
      have hnn := hP.nonneg v w
      have hnotpos : ¬ 0 < c.G.transitionMatrix c.σ v w := fun hp =>
        he (c.hS ▸ Finset.mem_filter.mpr
          ⟨c.hE_pl ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hw⟩, hp⟩)
      have h0 : c.G.transitionMatrix c.σ v w = 0 := by linarith
      simp [h0]
  rw [hsum, ← hbell]; simp only [Int.coe_castRingHom, Int.cast_natCast]; ring

private theorem PatienceCtx.x₀_eqs (c : PatienceCtx V Pl) :
    ∀ p ∈ c.eqs, MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀ p = 0 := by
  classical
  have : Nonempty V := ⟨c.G.init⟩
  have hP := c.G.transitionMatrix_isStochastic c.σ
  intro p hp
  simp only [PatienceCtx.eqs, List.mem_append] at hp
  rcases hp with (((h | h) | h) | h)
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
    by_cases he : e ∈ c.S
    · have hpos : 0 < c.G.transitionMatrix c.σ e.1 e.2 := c.mem_S_pos he
      simp only [he, ↓reduceDIte, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_one, MvPolynomial.eval₂_X, c.x₀_idxG e he, c.x₀_idxP e he,
        inv_mul_cancel₀ hpos.ne', sub_self]
    · simp [he]
  · obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp h
    have hv : v ∈ c.V_nt := Finset.mem_toList.mp hvL
    have hne : (c.G.edges v).Nonempty := c.mem_V_nt_nonempty hv
    by_cases ho : c.G.owner v ≠ none
    · simp only [ho, ne_eq, not_false_eq_true, ↓reduceIte, MvPolynomial.eval₂_sub,
        MvPolynomial.eval₂_sum, MvPolynomial.eval₂_one]
      have hsum : ∑ w ∈ c.G.edges v, MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀
          (if he : (v, w) ∈ c.S then MvPolynomial.X (c.idxP (v, w) he) else 0) =
          ∑ w ∈ c.G.edges v, c.G.transitionMatrix c.σ v w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        by_cases he : (v, w) ∈ c.S
        · simp [he, c.x₀_idxP (v, w) he]
        · simp only [he, ↓reduceDIte, MvPolynomial.eval₂_zero]
          have hnn := hP.nonneg v w
          have hnotpos : ¬ 0 < c.G.transitionMatrix c.σ v w := fun hp =>
            he (c.hS ▸ Finset.mem_filter.mpr
              ⟨c.hE_pl ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hw⟩, hp⟩)
          linarith
      rw [hsum]
      have h1 : ∑ w ∈ c.G.edges v, c.G.transitionMatrix c.σ v w = 1 := by
        rw [← hP.row_sum v, ← Finset.sum_subset (Finset.subset_univ (c.G.edges v))]
        intro w _ hw; exact c.G.transitionMatrix_eq_zero_of_not_mem c.σ hne hw
      linarith
    · simp [ho]
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp h2
    have hv : v ∈ c.V_nt := Finset.mem_toList.mp hvL
    have hne : (c.G.edges v).Nonempty := c.mem_V_nt_nonempty hv
    have hbell := c.G.expectedPayoffFrom_nonterminal_eq_sum c.σ i hne
    by_cases hcan : CanReach (c.G.transitionMatrix c.σ) v c.G.terminals
    · by_cases ho : c.G.owner v = none
      · simp only [hv, hcan, ho, ↓reduceDIte, ↓reduceIte]
        exact c.eval_x₀_prob_row v i ho hne (c.idxR i v hv) (c.polyR v i)
          (c.G.expectedPayoffFrom c.σ i) (c.x₀_idxR i v hv) (c.eval_polyR_x₀ v i) hbell
      · simp only [hv, hcan, ho, ↓reduceDIte, ↓reduceIte]
        exact c.eval_x₀_pl_row v i ho (c.idxR i v hv) (c.polyR v i)
          (c.G.expectedPayoffFrom c.σ i) (c.x₀_idxR i v hv) (c.eval_polyR_x₀ v i) hbell
    · simp [hv, hcan]
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp h2
    have hv : v ∈ c.V_nt := Finset.mem_toList.mp hvL
    have hne : (c.G.edges v).Nonempty := c.mem_V_nt_nonempty hv
    by_cases hoi : c.G.owner v = some i
    · simp [hv, hoi]
    · have hbell := (c.G.mdpValueFrom_bellman c.σ i).2.2.2.2 v hoi hne
      by_cases ho : c.G.owner v = none
      · simp only [hv, ho, show ¬ (none : Option Pl) = some i from by simp, ↓reduceDIte, ↓reduceIte]
        exact c.eval_x₀_prob_row v i ho hne (c.idxM i v hv) (c.polyM v i)
          (c.G.mdpValueFrom c.σ i) (c.x₀_idxM i v hv) (c.eval_polyM_x₀ v i) hbell
      · simp only [hv, hoi, ho, ↓reduceDIte, ↓reduceIte]
        exact c.eval_x₀_pl_row v i ho (c.idxM i v hv) (c.polyM v i)
          (c.G.mdpValueFrom c.σ i) (c.x₀_idxM i v hv) (c.eval_polyM_x₀ v i) hbell

private theorem PatienceCtx.x₀_nonnegs (c : PatienceCtx V Pl) :
    ∀ p ∈ c.nonnegs, 0 ≤ MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀ p := by
  classical
  have : Nonempty V := ⟨c.G.init⟩
  have hP := c.G.transitionMatrix_isStochastic c.σ
  intro p hp
  simp only [PatienceCtx.nonnegs, List.mem_append] at hp
  rcases hp with (((h | h) | h) | h)
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
    by_cases he : e ∈ c.S
    · simp only [he, ↓reduceDIte, MvPolynomial.eval₂_X, c.x₀_idxP e he]; exact hP.nonneg e.1 e.2
    · simp [he]
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h2
    by_cases hv : v ∈ c.V_nt
    · simp only [hv, ↓reduceDIte, MvPolynomial.eval₂_X, c.x₀_idxM i v hv]
      exact (c.G.mdpValueFrom_bellman c.σ i).2.1 v
    · simp [hv]
  · obtain ⟨e, heL, rfl⟩ := List.mem_map.mp h
    have hw : e.2 ∈ c.G.edges e.1 := (Finset.mem_filter.mp (c.hE_pl ▸ Finset.mem_toList.mp heL)).2.2
    by_cases hv : e.1 ∈ c.V_nt
    · simp only [hv, ↓reduceDIte]
      cases hown : c.G.owner e.1 with
      | none => simp
      | some i =>
        dsimp only
        by_cases hwV : e.2 ∈ c.V_nt
        · simp only [hwV, ↓reduceDIte, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X,
            c.x₀_idxM i e.1 hv, c.x₀_idxM i e.2 hwV]
          linarith [(c.G.mdpValueFrom_bellman c.σ i).2.2.2.1 e.1 hown e.2 hw]
        · by_cases hwt : e.2 ∈ c.G.terminals
          · simp only [hwV, hwt, ↓reduceDIte, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
              MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, c.x₀_idxM i e.1 hv]
            let q := (c.hτ.2.2.1 e.2 hwt i).choose
            have hq_eq : (q : ℝ) = c.G.payoff e.2 i := (c.hτ.2.2.1 e.2 hwt i).choose_spec.1
            have hrat : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
              exact_mod_cast Rat.mul_den_eq_num q
            have hle : c.G.payoff e.2 i ≤ c.G.mdpValueFrom c.σ i e.1 := by
              rw [← (c.G.mdpValueFrom_bellman c.σ i).2.2.1 e.2 hwt]
              exact (c.G.mdpValueFrom_bellman c.σ i).2.2.2.1 e.1 hown e.2 hw
            have hden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
            simp only [Int.coe_castRingHom, Int.cast_natCast]; nlinarith
          · simp [hwV, hwt]
    · simp [hv]
  · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
    by_cases hv0 : c.G.init ∈ c.V_nt
    · simp only [hv0, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at h2
      have hr : MvPolynomial.eval₂ (Int.castRingHom ℝ) c.x₀ (c.initRPoly i hv0) =
          c.G.expectedPayoff c.σ i := by
        rw [c.G.expectedPayoff_eq_init]
        unfold PatienceCtx.initRPoly
        split_ifs with hcan
        · simp [c.x₀_idxR i c.G.init hv0]
        · simp [c.G.expectedPayoffFrom_eq_expectedReward,
            expectedReward_eq_zero_of_not_canReach hP hcan]
      rcases h2 with rfl | rfl | rfl
      · simp only [MvPolynomial.eval₂_sub, hr, MvPolynomial.eval₂_X, c.x₀_idxM i c.G.init hv0]
        have : Nonempty (c.G.Strategy i) := ⟨c.σ i⟩
        have hopt_le : c.G.mdpValueFrom c.σ i c.G.init ≤ c.G.expectedPayoff c.σ i := by
          rw [c.G.mdpValueFrom_eq_iSup]
          exact ciSup_le fun σ' => by
            rw [← c.G.expectedPayoff_eq_init]; exact c.hσ.1 i σ'
        linarith
      · simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, hr,
          Int.coe_castRingHom, Int.cast_natCast]
        let q := (c.hτ.2.2.2 i).1.choose
        have hq_eq : (q : ℝ) = c.x i := (c.hτ.2.2.2 i).1.choose_spec.1
        have hrat : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
        have hden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
        nlinarith [(c.hσ.2 i).1]
      · simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, hr,
          Int.coe_castRingHom, Int.cast_natCast]
        let q := (c.hτ.2.2.2 i).2.choose
        have hq_eq : (q : ℝ) = c.y i := (c.hτ.2.2.2 i).2.choose_spec.1
        have hrat : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
        have hden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
        nlinarith [(c.hσ.2 i).2]
    · simp [hv0] at h2

private theorem PatienceCtx.decode_prob_row (c : PatienceCtx V Pl) (z : Fin c.k → ℝ)
    (σ' : c.G.StrategyProfile) (u : V) (i : Pl) (ho : c.G.owner u = none)
    (hne : (c.G.edges u).Nonempty) (idx : Fin c.k) (poly : V → MvPolynomial (Fin c.k) ℤ)
    (val : V → ℝ)
    (heval : ∀ w ∈ c.G.edges u,
      MvPolynomial.eval₂ (Int.castRingHom ℝ) z (poly w) = (c.payRowDen u i : ℝ) * val w)
    (h : MvPolynomial.eval₂ (Int.castRingHom ℝ) z
      (MvPolynomial.C ((c.probRowDen u * c.payRowDen u i : ℕ) : ℤ) * MvPolynomial.X idx -
        ∑ w ∈ c.G.edges u, if hw : w ∈ c.G.edges u then
          MvPolynomial.C (c.probInt u w ho hne hw).choose * poly w else 0) = 0) :
    z idx = ∑ w ∈ c.G.edges u, c.G.transitionMatrix σ' u w * val w := by
  have hpay_pos : (0 : ℝ) < (c.payRowDen u i : ℝ) := Nat.cast_pos.mpr (c.payRowDen_pos u i)
  have hprob_pos : (0 : ℝ) < (c.probRowDen u : ℝ) := Nat.cast_pos.mpr (c.probRowDen_pos u)
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X] at h
  have hsum : ∑ w ∈ c.G.edges u, MvPolynomial.eval₂ (Int.castRingHom ℝ) z
      (if hw : w ∈ c.G.edges u then
        MvPolynomial.C (c.probInt u w ho hne hw).choose * poly w else 0) =
      (c.probRowDen u : ℝ) * (c.payRowDen u i : ℝ) *
        ∑ w ∈ c.G.edges u, c.G.transitionMatrix σ' u w * val w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [hw, ↓reduceDIte, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, Int.coe_castRingHom,
      (c.probInt u w ho hne hw).choose_spec.2, heval w hw,
      c.G.transitionMatrix_stochastic σ' hne ho w]; ring
  rw [hsum] at h
  simp only [Int.coe_castRingHom, Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at h
  exact mul_left_cancel₀ (mul_ne_zero hprob_pos.ne' hpay_pos.ne') (by linarith)

private theorem PatienceCtx.decode_pl_row (c : PatienceCtx V Pl) (z : Fin c.k → ℝ)
    (σ' : c.G.StrategyProfile) (u : V) (i : Pl) (idx : Fin c.k)
    (poly : V → MvPolynomial (Fin c.k) ℤ) (val : V → ℝ)
    (hσ' : ∀ w ∈ c.G.edges u, c.G.transitionMatrix σ' u w =
      if he : (u, w) ∈ c.S then z (c.idxP (u, w) he) else 0)
    (heval : ∀ w ∈ c.G.edges u,
      MvPolynomial.eval₂ (Int.castRingHom ℝ) z (poly w) = (c.payRowDen u i : ℝ) * val w)
    (h : MvPolynomial.eval₂ (Int.castRingHom ℝ) z
      (MvPolynomial.C (c.payRowDen u i : ℤ) * MvPolynomial.X idx -
        ∑ w ∈ c.G.edges u, if he : (u, w) ∈ c.S then
          MvPolynomial.X (c.idxP (u, w) he) * poly w else 0) = 0) :
    z idx = ∑ w ∈ c.G.edges u, c.G.transitionMatrix σ' u w * val w := by
  have hpay_pos : (0 : ℝ) < (c.payRowDen u i : ℝ) := Nat.cast_pos.mpr (c.payRowDen_pos u i)
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X] at h
  have hsum : ∑ w ∈ c.G.edges u, MvPolynomial.eval₂ (Int.castRingHom ℝ) z
      (if he : (u, w) ∈ c.S then MvPolynomial.X (c.idxP (u, w) he) * poly w else 0) =
      (c.payRowDen u i : ℝ) * ∑ w ∈ c.G.edges u, c.G.transitionMatrix σ' u w * val w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hσ' w hw]
    by_cases he : (u, w) ∈ c.S
    · simp only [he, ↓reduceDIte, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, heval w hw]; ring
    · simp [he]
  rw [hsum] at h
  simp only [Int.coe_castRingHom, Int.cast_natCast] at h
  exact mul_left_cancel₀ hpay_pos.ne' (by linarith)

private theorem PatienceCtx.reconstruct (c : PatienceCtx V Pl) (z : Fin c.k → ℝ)
    (hz_eq : ∀ p ∈ c.eqs, MvPolynomial.eval₂ (Int.castRingHom ℝ) z p = 0)
    (hz_nn : ∀ p ∈ c.nonnegs, 0 ≤ MvPolynomial.eval₂ (Int.castRingHom ℝ) z p) :
    ∃ σ' : c.G.StrategyProfile,
      c.G.IsConstrainedNashEquilibrium c.x c.y σ' ∧
      (∀ (i : Pl) (v w : V), c.G.owner v = some i → 0 < (σ' i).dist v w →
        ∃ he : (v, w) ∈ c.S,
          (σ' i).dist v w = z (c.idxP (v, w) he) ∧
          z (c.idxG (v, w) he) * z (c.idxP (v, w) he) = 1) := by
  classical
  have hzP_nonneg : ∀ e (he : e ∈ c.S), 0 ≤ z (c.idxP e he) := fun e he => by
    have h := hz_nn _ (by
      simp only [PatienceCtx.nonnegs, List.mem_append]; left; left; left
      exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩)
    simpa [he] using h
  have hzP_recip : ∀ e (he : e ∈ c.S), z (c.idxG e he) * z (c.idxP e he) = 1 := fun e he => by
    have h := hz_eq _ (by
      simp only [PatienceCtx.eqs, List.mem_append]; left; left; left
      exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩)
    simp only [he, ↓reduceDIte, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_one, MvPolynomial.eval₂_X] at h
    linarith
  have hzP_pos : ∀ e (he : e ∈ c.S), 0 < z (c.idxP e he) := fun e he => by
    have hnn := hzP_nonneg e he
    have hne : z (c.idxP e he) ≠ 0 := by
      intro h0; have hr := hzP_recip e he; rw [h0, mul_zero] at hr; norm_num at hr
    exact lt_of_le_of_ne hnn hne.symm
  have hzRow : ∀ v, c.G.owner v ≠ none → (c.G.edges v).Nonempty →
      ∑ w ∈ c.G.edges v, (if he : (v, w) ∈ c.S then z (c.idxP (v, w) he) else 0) = 1 := by
    intro v ho hne
    have hv : v ∈ c.V_nt := c.hV_nt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
    have h := hz_eq _ (by
      simp only [PatienceCtx.eqs, List.mem_append]; left; left; right
      exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩)
    simp only [ho, ne_eq, not_false_eq_true, ↓reduceIte, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_sum, MvPolynomial.eval₂_one] at h
    have hsum : ∑ w ∈ c.G.edges v, MvPolynomial.eval₂ (Int.castRingHom ℝ) z
        (if he : (v, w) ∈ c.S then MvPolynomial.X (c.idxP (v, w) he) else 0) =
        ∑ w ∈ c.G.edges v, (if he : (v, w) ∈ c.S then z (c.idxP (v, w) he) else 0) :=
      Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    linarith
  let σ' : c.G.StrategyProfile := fun i =>
    { dist := fun v w =>
        if he : (v, w) ∈ c.S then if c.G.owner v = some i then z (c.idxP (v, w) he) else 0 else 0
      nonneg := fun v w => by
        split_ifs with he _
        · exact hzP_nonneg (v, w) he
        · exact le_rfl
        · exact le_rfl
      support_subset := fun v w hw => by
        have hnot : (v, w) ∉ c.S := fun he => hw (c.mem_S_edge he)
        simp [hnot]
      sum_eq_one := fun v ho hne => by
        have ho' : c.G.owner v ≠ none := by rw [ho]; simp
        rw [← hzRow v ho' hne]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases he : (v, w) ∈ c.S
        · simp [he, ho]
        · simp [he] }
  have hP_stoch := c.G.transitionMatrix_isStochastic c.σ
  have hP'_stoch := c.G.transitionMatrix_isStochastic σ'
  have hP'_T : ∀ t ∈ c.G.terminals, c.G.transitionMatrix σ' t t = 1 := fun t ht =>
    c.G.transitionMatrix_terminal_self σ' ((c.G.mem_terminals t).mp ht)
  have hsame_supp : ∀ v w, 0 < c.G.transitionMatrix σ' v w ↔ 0 < c.G.transitionMatrix c.σ v w := by
    intro v w
    by_cases ht : c.G.edges v = ∅
    · rw [c.G.transitionMatrix_terminal σ' ht w, c.G.transitionMatrix_terminal c.σ ht w]
    · have hne : (c.G.edges v).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
      cases hov : c.G.owner v with
      | none =>
        rw [c.G.transitionMatrix_stochastic σ' hne hov w,
          c.G.transitionMatrix_stochastic c.σ hne hov w]
      | some i =>
        rw [c.G.transitionMatrix_player σ' hne hov w]
        by_cases he : (v, w) ∈ c.S
        · simp only [σ', he, hov, ↓reduceDIte, ↓reduceIte]
          exact ⟨fun _ => c.mem_S_pos he, fun _ => hzP_pos (v, w) he⟩
        · simp only [σ', he, ↓reduceDIte]
          refine ⟨fun h => by linarith, fun h => ?_⟩
          exfalso
          have hw : w ∈ c.G.edges v := by
            by_contra hnot; linarith [c.G.transitionMatrix_eq_zero_of_not_mem c.σ hne hnot]
          have ho' : c.G.owner v ≠ none := by rw [hov]; simp
          exact he (c.hS ▸ Finset.mem_filter.mpr
            ⟨c.hE_pl ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho', hw⟩, h⟩)
  have hsame_zero : ∀ v w, c.G.transitionMatrix σ' v w = 0 ↔ c.G.transitionMatrix c.σ v w = 0 :=
    fun v w =>
      ⟨fun h0 => le_antisymm
        (not_lt.mp fun hp => by linarith [(hsame_supp v w).mpr hp]) (hP_stoch.nonneg v w),
       fun h0 => le_antisymm
        (not_lt.mp fun hp => by linarith [(hsame_supp v w).mp hp]) (hP'_stoch.nonneg v w)⟩
  have hcan_iff : ∀ v, CanReach (c.G.transitionMatrix σ') v c.G.terminals ↔
      CanReach (c.G.transitionMatrix c.σ) v c.G.terminals := fun v =>
    canReach_iff_of_same_support hP'_stoch hP_stoch hsame_zero v c.G.terminals
  let R' : Pl → V → ℝ := fun i v =>
    if hv : v ∈ c.V_nt then
      if CanReach (c.G.transitionMatrix c.σ) v c.G.terminals then z (c.idxR i v hv) else 0
    else c.G.payoff v i
  have heval_polyR_z : ∀ v i w, w ∈ c.G.edges v →
      MvPolynomial.eval₂ (Int.castRingHom ℝ) z (c.polyR v i w) =
        (c.payRowDen v i : ℝ) * R' i w := by
    intro v i w hw
    unfold PatienceCtx.polyR; dsimp only [R']
    by_cases hwV : w ∈ c.V_nt
    · simp only [hwV, ↓reduceDIte]
      split_ifs with hcan
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      · simp
    · have hwt : w ∈ c.G.terminals := by
        rw [c.G.mem_terminals, StochasticGame.isTerminal_iff, ← Finset.not_nonempty_iff_eq_empty]
        intro hne; exact hwV (c.hV_nt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩)
      simp only [hwV, hw, hwt, ↓reduceDIte, MvPolynomial.eval₂_C]
      exact (c.payInt v i w hw hwt).choose_spec.2
  have hR'_eq : ∀ i v, R' i v = c.G.expectedPayoffFrom σ' i v := by
    intro i v
    rw [c.G.expectedPayoffFrom_eq_expectedReward]
    refine eq_expectedReward_of_harmonic hP'_stoch hP'_T (fun t => c.G.payoff t i) (R' i) ?_ ?_ ?_ v
    · intro t ht
      have hnot : t ∉ c.V_nt := by
        rw [c.hV_nt]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty]
        exact (c.G.mem_terminals t).mp ht
      simp [R', hnot]
    · intro u hnot
      have hnotσ : ¬ CanReach (c.G.transitionMatrix c.σ) u c.G.terminals :=
        fun h => hnot ((hcan_iff u).mpr h)
      have hnotT : u ∉ c.G.terminals := fun ht => hnot (canReach_of_mem hP'_stoch ht)
      have hu : u ∈ c.V_nt := c.hV_nt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        Finset.nonempty_iff_ne_empty.mpr (by
          rwa [c.G.mem_terminals, StochasticGame.isTerminal_iff] at hnotT)⟩
      simp [R', hu, hnotσ]
    · intro u huT hcan'
      have hcan : CanReach (c.G.transitionMatrix c.σ) u c.G.terminals := (hcan_iff u).mp hcan'
      have hu : u ∈ c.V_nt := c.hV_nt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        Finset.nonempty_iff_ne_empty.mpr (by
          rwa [c.G.mem_terminals, StochasticGame.isTerminal_iff] at huT)⟩
      have hne : (c.G.edges u).Nonempty := c.mem_V_nt_nonempty hu
      have hsub : ∑ w : V, c.G.transitionMatrix σ' u w * R' i w =
          ∑ w ∈ c.G.edges u, c.G.transitionMatrix σ' u w * R' i w := by
        rw [← Finset.sum_subset (Finset.subset_univ (c.G.edges u))]
        intro w _ hw; rw [c.G.transitionMatrix_eq_zero_of_not_mem σ' hne hw, zero_mul]
      rw [hsub]
      have h := hz_eq _ (by
        simp only [PatienceCtx.eqs, List.mem_append]; left; right
        exact List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i),
          List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩⟩)
      have hRu : R' i u = z (c.idxR i u hu) := by simp [R', hu, hcan]
      rw [hRu]
      by_cases ho : c.G.owner u = none
      · simp only [hu, hcan, ho, ↓reduceDIte, ↓reduceIte] at h
        exact c.decode_prob_row z σ' u i ho hne (c.idxR i u hu) (c.polyR u i) (R' i)
          (heval_polyR_z u i) h
      · simp only [hu, hcan, ho, ↓reduceDIte, ↓reduceIte] at h
        refine c.decode_pl_row z σ' u i (c.idxR i u hu) (c.polyR u i) (R' i) (fun w _ => ?_)
          (heval_polyR_z u i) h
        cases hown : c.G.owner u with
        | none => exact absurd hown ho
        | some j => rw [c.G.transitionMatrix_player σ' hne hown w]; simp [σ', hown]
  let M' : Pl → V → ℝ := fun i v => if hv : v ∈ c.V_nt then z (c.idxM i v hv) else c.G.payoff v i
  have heval_polyM_z : ∀ v i w, w ∈ c.G.edges v →
      MvPolynomial.eval₂ (Int.castRingHom ℝ) z (c.polyM v i w) =
        (c.payRowDen v i : ℝ) * M' i w := by
    intro v i w hw
    unfold PatienceCtx.polyM; dsimp only [M']
    by_cases hwV : w ∈ c.V_nt
    · simp only [hwV, ↓reduceDIte, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X]; norm_cast
    · have hwt : w ∈ c.G.terminals := by
        rw [c.G.mem_terminals, StochasticGame.isTerminal_iff, ← Finset.not_nonempty_iff_eq_empty]
        intro hne; exact hwV (c.hV_nt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩)
      simp only [hwV, hw, hwt, ↓reduceDIte, MvPolynomial.eval₂_C]
      exact (c.payInt v i w hw hwt).choose_spec.2
  have hM'_bound : ∀ i (σ_dev : c.G.Strategy i) v,
      c.G.expectedPayoffFrom (σ'.update i σ_dev) i v ≤ M' i v := by
    intro i σ_dev v
    refine c.G.expectedPayoffFrom_le_of_bellman σ' i (M' i) ?_ ?_ ?_ ?_ σ_dev v
    · intro u
      by_cases hu : u ∈ c.V_nt
      · have h := hz_nn _ (by
          simp only [PatienceCtx.nonnegs, List.mem_append]; left; left; right
          exact List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i),
            List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩⟩)
        simpa [M', hu] using h
      · simp [M', hu, c.G.payoff_nonneg u i]
    · intro t ht
      have hnot : t ∉ c.V_nt := by
        rw [c.hV_nt]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty]
        exact (c.G.mem_terminals t).mp ht
      simp [M', hnot]
    · intro u ho w hw
      have hu : u ∈ c.V_nt := c.hV_nt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨w, hw⟩⟩
      have ho' : c.G.owner u ≠ none := by rw [ho]; simp
      have heE : (u, w) ∈ c.E_pl := c.hE_pl ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho', hw⟩
      have h := hz_nn _ (by
        simp only [PatienceCtx.nonnegs, List.mem_append]; left; right
        exact List.mem_map.mpr ⟨(u, w), Finset.mem_toList.mpr heE, rfl⟩)
      simp only [hu, ho, ↓reduceDIte] at h
      by_cases hwV : w ∈ c.V_nt
      · simp only [hwV, ↓reduceDIte, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X] at h
        simp only [M', hu, hwV, ↓reduceDIte]; linarith
      · have hwt : w ∈ c.G.terminals := by
          rw [c.G.mem_terminals, StochasticGame.isTerminal_iff, ← Finset.not_nonempty_iff_eq_empty]
          intro hne; exact hwV (c.hV_nt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩)
        simp only [hwV, hwt, ↓reduceDIte, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_C, MvPolynomial.eval₂_X] at h
        let q := (c.hτ.2.2.1 w hwt i).choose
        have hq_eq : (q : ℝ) = c.G.payoff w i := (c.hτ.2.2.1 w hwt i).choose_spec.1
        have hrat : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
          exact_mod_cast Rat.mul_den_eq_num q
        have hden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
        simp only [M', hu, hwV, ↓reduceDIte]
        simp only [Int.coe_castRingHom, Int.cast_natCast] at h; nlinarith
    · intro u hoi hne
      have hu : u ∈ c.V_nt := c.hV_nt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
      have h := hz_eq _ (by
        simp only [PatienceCtx.eqs, List.mem_append]; right
        exact List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i),
          List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩⟩)
      simp only [M', hu, ↓reduceDIte]
      by_cases ho : c.G.owner u = none
      · simp only [hu, ho, show ¬ (none : Option Pl) = some i from by simp,
          ↓reduceDIte, ↓reduceIte] at h
        exact le_of_eq (c.decode_prob_row z σ' u i ho hne (c.idxM i u hu) (c.polyM u i) (M' i)
          (heval_polyM_z u i) h).symm
      · simp only [hu, hoi, ho, ↓reduceDIte, ↓reduceIte] at h
        refine le_of_eq (c.decode_pl_row z σ' u i (c.idxM i u hu) (c.polyM u i) (M' i)
          (fun w _ => ?_) (heval_polyM_z u i) h).symm
        cases hown : c.G.owner u with
        | none => exact absurd hown ho
        | some j => rw [c.G.transitionMatrix_player σ' hne hown w]; simp [σ', hown]
  refine ⟨σ', ⟨fun i σ_dev => ?_, fun i => ?_⟩, fun i v w ho hpos => ?_⟩
  · rw [c.G.expectedPayoff_eq_init, c.G.expectedPayoff_eq_init, ← hR'_eq i c.G.init]
    refine (hM'_bound i σ_dev c.G.init).trans ?_
    by_cases hv0 : c.G.init ∈ c.V_nt
    · have h := hz_nn (c.initRPoly i hv0 - MvPolynomial.X (c.idxM i c.G.init hv0)) (by
        simp only [PatienceCtx.nonnegs, List.mem_append]; right
        unfold PatienceCtx.nnInit
        refine List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), ?_⟩
        simp [hv0])
      simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X] at h
      have hR0 : R' i c.G.init = MvPolynomial.eval₂ (Int.castRingHom ℝ) z (c.initRPoly i hv0) := by
        unfold PatienceCtx.initRPoly; dsimp only [R']; simp only [hv0, ↓reduceDIte]
        split_ifs <;> simp
      simp only [M', hv0, ↓reduceDIte]; linarith
    · simp [R', M', hv0]
  · rw [c.G.expectedPayoff_eq_init, ← hR'_eq i c.G.init]
    by_cases hv0 : c.G.init ∈ c.V_nt
    · have hR0 : R' i c.G.init = MvPolynomial.eval₂ (Int.castRingHom ℝ) z (c.initRPoly i hv0) := by
        unfold PatienceCtx.initRPoly; dsimp only [R']; simp only [hv0, ↓reduceDIte]
        split_ifs <;> simp
      let qx := (c.hτ.2.2.2 i).1.choose
      let qy := (c.hτ.2.2.2 i).2.choose
      have h1 := hz_nn (MvPolynomial.C (qx.den : ℤ) * c.initRPoly i hv0 - MvPolynomial.C qx.num) (by
        simp only [PatienceCtx.nonnegs, List.mem_append]; right
        unfold PatienceCtx.nnInit
        refine List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), ?_⟩
        simp [hv0, qx])
      have h2 := hz_nn (MvPolynomial.C qy.num - MvPolynomial.C (qy.den : ℤ) * c.initRPoly i hv0) (by
        simp only [PatienceCtx.nonnegs, List.mem_append]; right
        unfold PatienceCtx.nnInit
        refine List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), ?_⟩
        simp [hv0, qy])
      simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        Int.coe_castRingHom, Int.cast_natCast] at h1 h2
      rw [← hR0] at h1 h2
      have hqx : (qx : ℝ) = c.x i := (c.hτ.2.2.2 i).1.choose_spec.1
      have hqy : (qy : ℝ) = c.y i := (c.hτ.2.2.2 i).2.choose_spec.1
      have hrx : (qx : ℝ) * (qx.den : ℝ) = (qx.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num qx
      have hry : (qy : ℝ) * (qy.den : ℝ) = (qy.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num qy
      have hdx : (0 : ℝ) < (qx.den : ℝ) := Nat.cast_pos.mpr qx.pos
      have hdy : (0 : ℝ) < (qy.den : ℝ) := Nat.cast_pos.mpr qy.pos
      exact ⟨by nlinarith, by nlinarith⟩
    · have ht0 : c.G.isTerminal c.G.init := by
        rw [StochasticGame.isTerminal_iff, ← Finset.not_nonempty_iff_eq_empty]
        intro hne; exact hv0 (c.hV_nt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c.G.init, hne⟩)
      have hsame : R' i c.G.init = c.G.expectedPayoff c.σ i := by
        simp only [R', hv0, ↓reduceDIte]
        rw [c.G.expectedPayoff_eq_init, c.G.expectedPayoffFrom_terminal c.σ i ht0]
      rw [hsame]; exact c.hσ.2 i
  · have he : (v, w) ∈ c.S := by
      by_contra hnot; simp [σ', hnot] at hpos
    exact ⟨he, by simp [σ', he, ho], hzP_recip (v, w) he⟩

private theorem PatienceCtx.len_bounds (c : PatienceCtx V Pl) :
    c.eqs.length ≤ 2 * c.G.numEdges + 2 * c.G.numEdges * Fintype.card Pl ∧
    c.nonnegs.length ≤ 2 * c.G.numEdges + c.G.numEdges * Fintype.card Pl + 3 * Fintype.card Pl := by
  have hnV : c.V_nt.card ≤ c.G.numEdges := c.hV_nt ▸ card_nonterm_le_numEdges c.G
  have hEpl : c.E_pl.card ≤ c.G.numEdges := c.hE_pl ▸ card_playerEdges_le_numEdges c.G
  have hnS : c.S.card ≤ c.G.numEdges :=
    (c.hS ▸ Finset.card_le_card (Finset.filter_subset _ _)).trans hEpl
  have hprod : Fintype.card Pl * c.V_nt.card ≤ c.G.numEdges * Fintype.card Pl := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hnV
  constructor
  · have h1 : c.eqRecip.length = c.S.card := by simp [PatienceCtx.eqRecip]
    have h2 : c.eqRowSum.length = c.V_nt.card := by simp [PatienceCtx.eqRowSum]
    have h3 : c.eqPayoff.length = Fintype.card Pl * c.V_nt.card := by
      simp [PatienceCtx.eqPayoff, List.length_flatMap, List.map_const']
    have h4 : c.eqMdpOther.length = Fintype.card Pl * c.V_nt.card := by
      simp [PatienceCtx.eqMdpOther, List.length_flatMap, List.map_const']
    have ha : c.eqs.length =
        c.eqRecip.length + c.eqRowSum.length + c.eqPayoff.length + c.eqMdpOther.length := by
      simp [PatienceCtx.eqs, List.length_append, add_assoc]
    rw [mul_assoc]; omega
  · have h1 : c.nnProb.length = c.S.card := by simp [PatienceCtx.nnProb]
    have h2 : c.nnMdp0.length = Fintype.card Pl * c.V_nt.card := by
      simp [PatienceCtx.nnMdp0, List.length_flatMap, List.map_const']
    have h3 : c.nnMdpEdge.length = c.E_pl.card := by simp [PatienceCtx.nnMdpEdge]
    have h4 : c.nnInit.length ≤ 3 * Fintype.card Pl := by
      have hsum_le : ∀ (L : List Pl) (f : Pl → ℕ), (∀ a ∈ L, f a ≤ 3) →
          (L.map f).sum ≤ 3 * L.length := fun L f hf => by
        induction L with
        | nil => simp
        | cons a L ih =>
          have h1 := hf a List.mem_cons_self
          have h2 := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      unfold PatienceCtx.nnInit; rw [List.length_flatMap]
      exact (hsum_le _ _ fun i _ => by split_ifs <;> simp).trans (by simp)
    have ha : c.nonnegs.length =
        c.nnProb.length + c.nnMdp0.length + c.nnMdpEdge.length + c.nnInit.length := by
      simp [PatienceCtx.nonnegs, List.length_append, add_assoc]
    omega

end PatienceSystem

/-- **Double-Exponential Patience (`lem:double-exponential-patience`, `main.tex:620-627`)**:
If a finite stochastic game `G` with rational bit-size `τ` admits a constrained stationary Nash
equilibrium with payoffs in `[x, y]`, then it admits a constrained stationary Nash equilibrium
`σ'` such that every nonzero transition probability played by a player is at least
`(2 ^ (τ * 2 ^ (80 * (m * |Pl| + 1))))⁻¹`, where `m = G.numEdges`. -/
theorem exists_constrainedNE_doubleExp_lower_bound {V Pl : Type*} [Fintype V] [DecidableEq V]
    [Fintype Pl] [DecidableEq Pl]
    (G : StochasticGame V Pl) (x y : Pl → ℝ) (τ : ℕ) (hτ : HasRationalBitSize G x y τ)
    (hex : ∃ σ : G.StrategyProfile, G.IsConstrainedNashEquilibrium x y σ) :
    ∃ σ' : G.StrategyProfile,
      G.IsConstrainedNashEquilibrium x y σ' ∧
      ∀ (i : Pl) (v w : V), G.owner v = some i → 0 < (σ' i).dist v w →
        ((2 : ℝ) ^ (τ * 2 ^ (80 * (G.numEdges * Fintype.card Pl + 1))))⁻¹ ≤
          (σ' i).dist v w := by
  classical
  obtain ⟨σ, hσ⟩ := hex
  let E_pl : Finset (V × V) :=
    Finset.univ.filter fun e => G.owner e.1 ≠ none ∧ e.2 ∈ G.edges e.1
  let S : Finset (V × V) := E_pl.filter fun e => 0 < G.transitionMatrix σ e.1 e.2
  by_cases hdeg_empty : S.card = 0 ∨ Fintype.card Pl = 0
  · refine ⟨σ, hσ, fun i v w ho hpos => ?_⟩
    rcases hdeg_empty with hS0 | hP0
    · exfalso
      have hw : w ∈ G.edges v := by by_contra h; linarith [(σ i).support_subset v w h]
      have heS : (v, w) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ho]; simp, hw⟩, by
          rwa [G.transitionMatrix_player σ ⟨w, hw⟩ ho w]⟩
      have := Finset.card_pos.mpr ⟨(v, w), heS⟩; omega
    · exact absurd (Fintype.card_pos_iff.mpr ⟨i⟩) (by omega)
  push Not at hdeg_empty
  have hS_pos : 1 ≤ S.card := Nat.pos_of_ne_zero hdeg_empty.1
  have hP_pos : 1 ≤ Fintype.card Pl := Nat.pos_of_ne_zero hdeg_empty.2
  have hm_pos : 1 ≤ G.numEdges :=
    hS_pos.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans
      (card_playerEdges_le_numEdges G))
  let V_nt : Finset V := Finset.univ.filter fun v => (G.edges v).Nonempty
  let c : PatienceCtx V Pl :=
    { G := G, x := x, y := y, τ := τ, hτ := hτ, σ := σ, hσ := hσ,
      E_pl := E_pl, hE_pl := rfl, S := S, hS := rfl, V_nt := V_nt, hV_nt := rfl,
      eS := Fintype.equivFinOfCardEq (Fintype.card_coe _),
      eV := Fintype.equivFinOfCardEq (Fintype.card_coe _), eP := Fintype.equivFin Pl }
  obtain ⟨z, hz_eq, hz_nn, -, hz_bd⟩ := exists_solution_abs_le_of_polySystem (d := 2) (B := c.B)
    le_rfl c.eqs c.nonnegs [] c.eqs_deg c.nonnegs_deg (fun _ h => by simp at h)
    (c.eqs_norm hm_pos) (c.nonnegs_norm hm_pos) (fun _ h => by simp at h)
    ⟨c.x₀, c.x₀_eqs, c.x₀_nonnegs, fun _ h => by simp at h⟩
  obtain ⟨σ', hσ', hdist⟩ := c.reconstruct z hz_eq hz_nn
  set m := G.numEdges; set nP := Fintype.card Pl
  set N := c.k + c.nonnegs.length + 2 * ([] : List (MvPolynomial (Fin c.k) ℤ)).length
  set M_len := c.eqs.length + c.nonnegs.length + 2 * ([] : List (MvPolynomial (Fin c.k) ℤ)).length
  set b := M_len.size + 2 * c.B + 2
  set E := MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent N 5 b + 1
  have hlen := c.len_bounds
  have hlen1 : c.eqs.length ≤ 2 * m + 2 * (m * nP) := by
    have := hlen.1; dsimp only [c] at this; rw [mul_assoc] at this; exact this
  have hlen2 : c.nonnegs.length ≤ 2 * m + m * nP + 3 * nP := by
    have := hlen.2; dsimp only [c] at this; exact this
  have hm_le : m ≤ m * nP := Nat.le_mul_of_pos_right m hP_pos
  have hnP_le : nP ≤ m * nP := Nat.le_mul_of_pos_left nP hm_pos
  have hN_le : N ≤ 10 * (m * nP) := by
    have hnS : S.card ≤ m :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_playerEdges_le_numEdges G)
    have hnV : V_nt.card ≤ m := card_nonterm_le_numEdges G
    have hk_le : c.k ≤ 2 * m + 2 * (m * nP) := by
      have : V_nt.card * nP ≤ m * nP := Nat.mul_le_mul_right nP hnV
      unfold PatienceCtx.k; dsimp only [c]; nlinarith
    dsimp only [N]; simp only [List.length_nil, mul_zero, add_zero]; omega
  have hb_le : b + 1 ≤ 28 * τ * (m * nP) := by
    have hM_le : M_len ≤ 10 * (m * nP) := by
      dsimp only [M_len]; simp only [List.length_nil, mul_zero, add_zero]; omega
    have hM_size : M_len.size ≤ M_len := Nat.size_le.mpr Nat.lt_two_pow_self
    have hτ1 : 1 ≤ τ := hτ.1
    have hB_eq : c.B = 2 * (τ * m) + m + 4 := by
      change 2 * τ * m + m + 4 = 2 * (τ * m) + m + 4; rw [mul_assoc]
    have hτm : m ≤ τ * m := Nat.le_mul_of_pos_left m hτ1
    have hτmn : m * nP ≤ τ * (m * nP) := Nat.le_mul_of_pos_left (m * nP) hτ1
    have hτm_le : τ * m ≤ τ * (m * nP) := Nat.mul_le_mul_left τ hm_le
    have hmn1 : 1 ≤ m * nP := Nat.mul_pos hm_pos hP_pos
    dsimp only [b]; rw [hB_eq, mul_assoc 28 τ (m * nP)]; omega
  have hE_le : E ≤ τ * 2 ^ (80 * (m * nP + 1)) := by
    have hmn1 : 1 ≤ m * nP := Nat.mul_pos hm_pos hP_pos
    have h2 : 28 * (m * nP) ≤ 2 ^ (20 * (m * nP) + 1) := by
      calc 28 * (m * nP) ≤ 32 * 2 ^ (m * nP) :=
            Nat.mul_le_mul (by omega) (nat_le_two_pow _)
        _ = 2 ^ (m * nP + 5) := by rw [show (32 : ℕ) = 2 ^ 5 from rfl, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (20 * (m * nP) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc E ≤ (b + 1) * 2 ^ (6 * N + 8) := parametricCoordinateCoeffNormExponent_le_doubleExp N b
      _ ≤ (28 * τ * (m * nP)) * 2 ^ (60 * (m * nP) + 8) :=
          Nat.mul_le_mul hb_le (Nat.pow_le_pow_right (by omega) (by omega))
      _ = τ * ((28 * (m * nP)) * 2 ^ (60 * (m * nP) + 8)) := by ring
      _ ≤ τ * (2 ^ (20 * (m * nP) + 1) * 2 ^ (60 * (m * nP) + 8)) :=
          Nat.mul_le_mul_left τ (Nat.mul_le_mul_right _ h2)
      _ = τ * 2 ^ (80 * (m * nP) + 9) := by rw [← pow_add]; congr 2; omega
      _ ≤ τ * 2 ^ (80 * (m * nP + 1)) :=
          Nat.mul_le_mul_left τ (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨σ', hσ', fun i v w ho hpos => ?_⟩
  obtain ⟨he, hdw, hrec⟩ := hdist i v w ho hpos; rw [hdw]
  have hp_pos : 0 < z (c.idxP (v, w) he) := hdw ▸ hpos
  have hg_pos : 0 < z (c.idxG (v, w) he) := by
    rw [eq_inv_of_mul_eq_one_left hrec]; exact inv_pos.mpr hp_pos
  have hg_le : z (c.idxG (v, w) he) ≤ (2 : ℝ) ^ E := by
    have h := hz_bd (c.idxG (v, w) he); rwa [abs_of_pos hg_pos] at h
  rw [eq_inv_of_mul_eq_one_right hrec]
  exact inv_anti₀ hg_pos (hg_le.trans (pow_le_pow_right₀ (by norm_num) hE_le))

end Papers.arxiv_2508_15356
