module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.Defs
public import CslibFrontier.Computability.Circuit.Quantum.Counter
public import Papers.arxiv_2504_19470.ReversibleOracleGadgets

/-!
# Algebraic Jordan-Plane Recurrence and Classical Gadgets for Marriott–Watrous

Helper module for `MarriottWatrous.lean`: register monotonicity and exact inversion of
`ofOracleCodes`, the square-root-free algebraic Jordan-plane recurrence for two orthogonal
projections `Π₀, Π₁`, and the classical reversible `checkPi0Codes` / `postClassicalCodes` gadgets.

## Main definitions

* `Papers.arxiv_2504_19470.MarriottWatrous.basisProj`: computational-basis orthogonal projector.
* `Papers.arxiv_2504_19470.MarriottWatrous.altProjApply`: alternating projection chain.
* `Papers.arxiv_2504_19470.MarriottWatrous.strongCodes`: Marriott–Watrous gate sequence.

## Main results

* `Papers.arxiv_2504_19470.MarriottWatrous.norm_sq_altProjApply_jordan`: exact Bernoulli product
  identity for branch squared norms.
* `Papers.arxiv_2504_19470.MarriottWatrous.mem_accepting_postClassicalCodes`: exact threshold
  predicate for post-processing classical gates.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Turing.MultiTapeTM Finset
open scoped Matrix ComplexOrder

namespace MarriottWatrous

/-! ### 1. Embedding `ofOracleCodes` into a Larger Register and Exact Inversion -/

/-- Well-formed oracle gate codes on `m` qubits remain well-formed on any `W ≥ m`. -/
theorem wellFormed_mono {m W : ℕ} (hmW : m ≤ W) {g : UnitaryOracleGateCode}
    (hg : g.WellFormed m) : g.WellFormed W := by
  cases g with
  | gate c =>
    rcases c with ⟨_ | _, fl, t, cs⟩
    · rcases fl with _ | _
      · exact ⟨hg.1, hg.2.1, fun i hi => lt_of_lt_of_le (hg.2.2 i hi) hmW⟩
      · exact ⟨lt_of_lt_of_le hg.1 hmW, hg.2⟩
    · exact ⟨hg.1, hg.2.1, fun i hi => lt_of_lt_of_le (hg.2.2 i hi) hmW⟩
  | oracle kind ctrl targets =>
    cases ctrl with
    | none => exact ⟨hg.1, fun i hi => lt_of_lt_of_le (hg.2 i hi) hmW⟩
    | some c => exact ⟨hg.1, fun i hi => lt_of_lt_of_le (hg.2 i hi) hmW⟩

private theorem toPlacedGate?_gateCode_mono {m W : ℕ} (hmW : m ≤ W) {g : GateCode}
    (hg : g.WellFormed m) :
    g.toPlacedGate? W = (g.toPlacedGate? m).map (PlacedGate.mapWires (Fin.castLEEmb hmW)) := by
  rcases g with ⟨_ | _, t, cs⟩
  · match cs with
    | [] =>
      have ht : t < m := hg.2.2 t List.mem_cons_self
      simp only [GateCode.toPlacedGate?, ht, lt_of_lt_of_le ht hmW, ↓reduceDIte, Option.map_some,
        Option.some.injEq, PlacedGate.mapWires]
      congr 1; ext i; fin_cases i; rfl
    | [c] =>
      have ht : t < m := hg.2.2 t List.mem_cons_self
      have hc : c < m := hg.2.2 c (List.mem_cons_of_mem _ List.mem_cons_self)
      have hne : t ≠ c := fun h => (List.nodup_cons.mp hg.2.1).1 (List.mem_singleton.mpr h)
      have hc1 : c < m ∧ t < m ∧ c ≠ t := ⟨hc, ht, hne.symm⟩
      have hc2 : c < W ∧ t < W ∧ c ≠ t := ⟨lt_of_lt_of_le hc hmW, lt_of_lt_of_le ht hmW, hne.symm⟩
      rw [GateCode.toPlacedGate?, dite_eq_left_of_eq_true (eq_true hc2),
        GateCode.toPlacedGate?, dite_eq_left_of_eq_true (eq_true hc1)]
      simp only [Option.map_some, Option.some.injEq, PlacedGate.mapWires]
      congr 1; ext i; fin_cases i <;> rfl
    | [c₁, c₂] =>
      have ht : t < m := hg.2.2 t List.mem_cons_self
      have hc₁ : c₁ < m := hg.2.2 c₁ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hc₂ : c₂ < m := hg.2.2 c₂ (by simp)
      have hnd := hg.2.1
      have hne1 : c₁ ≠ c₂ := by
        intro h; subst h; simp at hnd
      have hne2 : c₁ ≠ t := by intro h; subst h; simp at hnd
      have hne3 : c₂ ≠ t := by intro h; subst h; simp at hnd
      have h1 : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t :=
        ⟨hc₁, hc₂, ht, hne1, hne2, hne3⟩
      have h2 : c₁ < W ∧ c₂ < W ∧ t < W ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t :=
        ⟨lt_of_lt_of_le hc₁ hmW, lt_of_lt_of_le hc₂ hmW, lt_of_lt_of_le ht hmW, hne1, hne2, hne3⟩
      rw [GateCode.toPlacedGate?, dite_eq_left_of_eq_true (eq_true h2),
        GateCode.toPlacedGate?, dite_eq_left_of_eq_true (eq_true h1)]
      simp only [Option.map_some, Option.some.injEq, PlacedGate.mapWires]
      congr 1; ext i; fin_cases i <;> rfl
    | _ :: _ :: _ :: _ => exact absurd hg.1 (by simp)
  · rcases hg with ⟨ht, rfl⟩
    simp only [GateCode.toPlacedGate?, ht, lt_of_lt_of_le ht hmW, ↓reduceDIte, Option.map_some,
      Option.some.injEq, PlacedGate.mapWires]
    congr 1; ext i; fin_cases i; rfl

private theorem toPlacedGate?_phaseGateCode_mono {m W : ℕ} (hmW : m ≤ W) {g : PhaseGateCode}
    (hg : g.WellFormed m) :
    g.toPlacedGate? W = (g.toPlacedGate? m).map (PlacedGate.mapWires (Fin.castLEEmb hmW)) := by
  rcases g with ⟨_ | _, fl, t, cs⟩
  · exact toPlacedGate?_gateCode_mono hmW hg
  · match cs with
    | [] =>
      have ht : t < m := hg.2.2 t List.mem_cons_self
      simp only [PhaseGateCode.toPlacedGate?, ht, lt_of_lt_of_le ht hmW, ↓reduceDIte,
        Option.map_some, Option.some.injEq, PlacedGate.mapWires_ctrlPhase]
      congr 1; ext i; fin_cases i; rfl
    | [c] =>
      have ht : t < m := hg.2.2 t List.mem_cons_self
      have hc : c < m := hg.2.2 c (List.mem_cons_of_mem _ List.mem_cons_self)
      have hne : c ≠ t := by intro h; subst h; have := hg.2.1; simp at this
      have h1 : c < m ∧ t < m ∧ c ≠ t := ⟨hc, ht, hne⟩
      have h2 : c < W ∧ t < W ∧ c ≠ t := ⟨lt_of_lt_of_le hc hmW, lt_of_lt_of_le ht hmW, hne⟩
      rw [PhaseGateCode.toPlacedGate?, dite_eq_left_of_eq_true (eq_true h2),
        PhaseGateCode.toPlacedGate?, dite_eq_left_of_eq_true (eq_true h1)]
      simp only [Option.map_some, Option.some.injEq, PlacedGate.mapWires_ctrlPhase]
      congr 1; ext i; fin_cases i <;> rfl
    | _ :: _ :: _ => exact absurd hg.1 (by simp)

private theorem toPlacedGate?_oracle_mono {m W : ℕ} (hmW : m ≤ W) (U : QuantumOracle)
    {g : UnitaryOracleGateCode} (hg : g.WellFormed m) :
    g.toPlacedGate? W U = (g.toPlacedGate? m U).map (PlacedGate.mapWires (Fin.castLEEmb hmW)) := by
  cases g with
  | gate c => exact toPlacedGate?_phaseGateCode_mono hmW hg
  | oracle kind ctrl targets =>
    cases ctrl with
    | none =>
      have h1 : targets.Nodup ∧ ∀ i ∈ targets, i < m := hg
      have h2 : targets.Nodup ∧ ∀ i ∈ targets, i < W :=
        ⟨hg.1, fun i hi => lt_of_lt_of_le (hg.2 i hi) hmW⟩
      rw [UnitaryOracleGateCode.toPlacedGate?_oracle_none, dite_eq_left_of_eq_true (eq_true h2),
        UnitaryOracleGateCode.toPlacedGate?_oracle_none, dite_eq_left_of_eq_true (eq_true h1)]
      simp only [Option.map_some, Option.some.injEq, PlacedGate.mapWires]
      congr 1
    | some c =>
      have h1 : (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < m := hg
      have h2 : (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < W :=
        ⟨hg.1, fun i hi => lt_of_lt_of_le (hg.2 i hi) hmW⟩
      rw [UnitaryOracleGateCode.toPlacedGate?_oracle_some, dite_eq_left_of_eq_true (eq_true h2),
        UnitaryOracleGateCode.toPlacedGate?_oracle_some, dite_eq_left_of_eq_true (eq_true h1)]
      simp only [Option.map_some, Option.some.injEq, PlacedGate.mapWires]
      congr 1

/-- Well-formed oracle circuits on `m` qubits act on qubits `0 .. m - 1` of any larger `W`-qubit
register via `Circuit.mapWires (Fin.castLEEmb hmW)`. -/
theorem ofOracleCodes_mono {m W : ℕ} (hmW : m ≤ W) (U : QuantumOracle)
    {gs : List UnitaryOracleGateCode} (hgs : ∀ g ∈ gs, g.WellFormed m) :
    ofOracleCodes W U gs = Circuit.mapWires (Fin.castLEEmb hmW) (ofOracleCodes m U gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg := hgs g List.mem_cons_self
    have hrest := ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, toPlacedGate?_oracle_mono hmW U hg]
    cases h : g.toPlacedGate? m U with
    | none => simpa [ofOracleCodes_eq_filterMap] using hrest
    | some p =>
      simp only [Option.map_some, Circuit.mapWires_cons]
      exact congrArg (p.mapWires (Fin.castLEEmb hmW) :: ·) hrest

/-- Running `oracleCircuitInv gs` is the exact inverse of running `gs`. -/
theorem eval_ofOracleCodes_inv (m : ℕ) (U : QuantumOracle) (gs : List UnitaryOracleGateCode)
    (ψ : Qubits m) :
    (ofOracleCodes m U (oracleCircuitInv gs)).eval ((ofOracleCodes m U gs).eval ψ) = ψ := by
  rw [← Circuit.eval_append]
  have hmat : (ofOracleCodes m U gs ++ ofOracleCodes m U (oracleCircuitInv gs)).matrix = 1 := by
    rw [Circuit.matrix_append, matrix_ofOracleCodes_inv, inv_mul_cancel]
  ext y
  change (unitaryEquiv (Circuit.matrix
    (ofOracleCodes m U gs ++ ofOracleCodes m U (oracleCircuitInv gs))) ψ).ofLp y = ψ.ofLp y
  rw [hmat, unitaryEquiv_one]

/-- Running `gs` after `oracleCircuitInv gs` is also the identity. -/
theorem eval_ofOracleCodes_inv_right (m : ℕ) (U : QuantumOracle) (gs : List UnitaryOracleGateCode)
    (ψ : Qubits m) :
    (ofOracleCodes m U gs).eval ((ofOracleCodes m U (oracleCircuitInv gs)).eval ψ) = ψ := by
  rw [← Circuit.eval_append]
  have hmat : (ofOracleCodes m U (oracleCircuitInv gs) ++ ofOracleCodes m U gs).matrix = 1 := by
    rw [Circuit.matrix_append, matrix_ofOracleCodes_inv, mul_inv_cancel]
  ext y
  change (unitaryEquiv (Circuit.matrix
    (ofOracleCodes m U (oracleCircuitInv gs) ++ ofOracleCodes m U gs)) ψ).ofLp y = ψ.ofLp y
  rw [hmat, unitaryEquiv_one]

/-- Linear equivalence version of `eval_ofOracleCodes_inv`: `eval (inv gs) = (eval gs).symm`. -/
theorem eval_ofOracleCodes_inv_eq_symm (m : ℕ) (U : QuantumOracle)
    (gs : List UnitaryOracleGateCode) (ψ : Qubits m) :
    (ofOracleCodes m U (oracleCircuitInv gs)).eval ψ = (ofOracleCodes m U gs).eval.symm ψ := by
  apply (ofOracleCodes m U gs).eval.injective
  rw [eval_ofOracleCodes_inv_right, LinearIsometryEquiv.apply_symm_apply]

/-! ### 2. Algebraic Jordan-Plane Recurrence for Two Orthogonal Projections -/

section JordanAlgebra

variable {m : ℕ}

/-- Orthogonal projection onto computational basis states satisfying predicate `P`. -/
noncomputable def basisProj (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    Qubits m →ₗ[ℂ] Qubits m where
  toFun ψ := WithLp.toLp 2 fun y => if P y then ψ.ofLp y else 0
  map_add' ψ φ := by ext y; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by
    ext y; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

@[simp] theorem basisProj_apply (P : (Fin m → Bool) → Prop) [DecidablePred P]
    (ψ : Qubits m) (y : Fin m → Bool) :
    (basisProj P ψ).ofLp y = if P y then ψ.ofLp y else 0 := by
  simp [basisProj]

theorem basisProj_idempotent (P : (Fin m → Bool) → Prop) [DecidablePred P] (ψ : Qubits m) :
    basisProj P (basisProj P ψ) = basisProj P ψ := by
  ext y; simp only [basisProj_apply]; split_ifs <;> rfl

theorem inner_basisProj_left (P : (Fin m → Bool) → Prop) [DecidablePred P] (u v : Qubits m) :
    @inner ℂ _ _ (basisProj P u) v = @inner ℂ _ _ u (basisProj P v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, basisProj_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- Complementary projection `I - P` on `Qubits m`. -/
noncomputable def projComp (P : Qubits m →ₗ[ℂ] Qubits m) (b : Bool) : Qubits m →ₗ[ℂ] Qubits m :=
  if b then P else LinearMap.id - P

theorem projComp_true (P : Qubits m →ₗ[ℂ] Qubits m) (v : Qubits m) :
    projComp P true v = P v := by simp [projComp]

theorem projComp_false (P : Qubits m →ₗ[ℂ] Qubits m) (v : Qubits m) :
    projComp P false v = v - P v := by simp [projComp]

/-- Given a unit vector `u` with `P₀ u = u` and `P₀ (P₁ u) = λ • u`, track the 4 canonical
unnormalized Jordan-plane vectors:
- `aVec true = u`, `aVec false = P₁ u - λ • u` (after odd / `P₀` steps, and at `t = 0`),
- `cVec true = P₁ u`, `cVec false = u - P₁ u` (after even / `P₁` steps). -/
noncomputable def jordanVec (P₁ : Qubits m →ₗ[ℂ] Qubits m) (lam : ℝ) (u : Qubits m)
    (evenStep : Bool) (lastBit : Bool) : Qubits m :=
  match evenStep, lastBit with
  | false, true => u
  | false, false => P₁ u - (lam : ℂ) • u
  | true, true => P₁ u
  | true, false => u - P₁ u

/-- Real scalar amplitude accumulated along a sequence of measurement outcomes `b : Fin t → Bool`
for eigenvalue `lam`. -/
def jordanAmp (lam : ℝ) : ∀ {t : ℕ}, (Fin t → Bool) → ℝ
  | 0, _ => 1
  | t + 1, b =>
    let prev : Bool := if h : t = 0 then true else b ⟨t - 1, by omega⟩
    let cur : Bool := b ⟨t, by omega⟩
    let factor : ℝ :=
      if t % 2 = 0 then
        match prev, cur with
        | true, true => 1
        | true, false => 1
        | false, true => 1 - lam
        | false, false => -lam
      else
        match prev, cur with
        | true, true => lam
        | true, false => 1
        | false, true => 1 - lam
        | false, false => -1
    factor * jordanAmp lam (fun j : Fin t => b ⟨j.1, by omega⟩)

/-- Match indicator `e_j(b)` for outcome sequence `b : Fin t → Bool`:
`e_0 = b_0` and `e_j = (b_j == b_{j-1})` for `j ≥ 1`. -/
@[expose] def stepMatchBit {t : ℕ} (b : Fin t → Bool) (j : Fin t) : Bool :=
  if h : j.1 = 0 then b j else !(b ⟨j.1 - 1, by omega⟩ ^^ b j)

/-- Alternating projection chain `P_{t-1}(b_{t-1}) ⋯ P_0(b_0) u`, where even steps apply `P₁` and
odd steps apply `P₀`. -/
noncomputable def altProjApply (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m) :
    ∀ {t : ℕ}, (Fin t → Bool) → Qubits m → Qubits m
  | 0, _, v => v
  | t + 1, b, v =>
    let P := if t % 2 = 0 then P₁ else P₀
    projComp P (b ⟨t, by omega⟩) (altProjApply P₀ P₁ (fun j : Fin t => b ⟨j.1, by omega⟩) v)

theorem altProjApply_zero (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m) (b : Fin 0 → Bool) (v : Qubits m) :
    altProjApply P₀ P₁ b v = v := by rfl

theorem altProjApply_succ (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m) {t : ℕ} (b : Fin (t + 1) → Bool)
    (v : Qubits m) :
    altProjApply P₀ P₁ b v =
      projComp (if t % 2 = 0 then P₁ else P₀) (b ⟨t, by omega⟩)
        (altProjApply P₀ P₁ (fun j : Fin t => b ⟨j.1, by omega⟩) v) := by rfl

theorem altProjApply_add (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m) :
    ∀ {t : ℕ} (b : Fin t → Bool) (u v : Qubits m),
      altProjApply P₀ P₁ b (u + v) = altProjApply P₀ P₁ b u + altProjApply P₀ P₁ b v
  | 0, _, _, _ => rfl
  | t + 1, b, u, v => by
    simp only [altProjApply, altProjApply_add P₀ P₁ (fun j : Fin t => b ⟨j.1, by omega⟩) u v,
      map_add]

theorem altProjApply_smul (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m) :
    ∀ {t : ℕ} (b : Fin t → Bool) (c : ℂ) (v : Qubits m),
      altProjApply P₀ P₁ b (c • v) = c • altProjApply P₀ P₁ b v
  | 0, _, _, _ => rfl
  | t + 1, b, c, v => by
    simp only [altProjApply, altProjApply_smul P₀ P₁ (fun j : Fin t => b ⟨j.1, by omega⟩) c v,
      map_smul]

theorem altProjApply_sum {ι : Type*} (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m)
    {t : ℕ} (b : Fin t → Bool) (s : Finset ι) (f : ι → Qubits m) :
    altProjApply P₀ P₁ b (∑ i ∈ s, f i) = ∑ i ∈ s, altProjApply P₀ P₁ b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : ∀ {k : ℕ} (c : Fin k → Bool), altProjApply P₀ P₁ c (0 : Qubits m) = 0 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro c; simp [altProjApply, ih]
    exact h0 b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, altProjApply_add, ih]

/-- **Exact Jordan-plane evolution identity** (no square roots, no division, all `lam ∈ ℝ`):
after `t` alternating projections, `altProjApply P₀ P₁ b u` is an explicit real multiple of
`jordanVec P₁ lam u (decide (t % 2 = 1)) (lastBit b)`. -/
theorem altProjApply_jordan (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m)
    (hP₀_idem : ∀ v, P₀ (P₀ v) = P₀ v)
    (hP₁_idem : ∀ v, P₁ (P₁ v) = P₁ v)
    (lam : ℝ) (u : Qubits m) (h0 : P₀ u = u) (h01 : P₀ (P₁ u) = (lam : ℂ) • u) :
    ∀ {t : ℕ} (b : Fin t → Bool),
      altProjApply P₀ P₁ b u =
        (jordanAmp lam b : ℂ) •
          jordanVec P₁ lam u (decide (t % 2 = 1))
            (if h : t = 0 then true else b ⟨t - 1, by omega⟩)
  | 0, b => by simp [altProjApply, jordanAmp, jordanVec]
  | t + 1, b => by
    have ih := altProjApply_jordan P₀ P₁ hP₀_idem hP₁_idem lam u h0 h01
      (fun j : Fin t => b ⟨j.1, by omega⟩)
    simp only [altProjApply]
    rw [ih, map_smul]
    simp only [jordanAmp, Complex.ofReal_mul, mul_smul]
    set prev : Bool := if h : t = 0 then true else b ⟨t - 1, by omega⟩
    have hnext_last : (if h : t + 1 = 0 then true else b ⟨t + 1 - 1, by omega⟩) =
        b ⟨t, by omega⟩ := by
      simp
    rw [hnext_last]
    by_cases hev : t % 2 = 0
    · have hodd1 : (t + 1) % 2 = 1 := by omega
      have ht1 : ¬(t % 2 = 1) := by omega
      simp only [ite_eq_left hev, decide_eq_true hodd1, decide_eq_false ht1]
      cases prev <;> cases b ⟨t, by omega⟩ <;>
        simp only [projComp_true, projComp_false, jordanVec, map_sub, map_smul, hP₁_idem,
          Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_neg, one_smul]
      · rw [sub_self, zero_sub, smul_neg, neg_smul, smul_comm]
      · rw [smul_sub, sub_smul, one_smul, smul_comm]
    · have hodd : t % 2 = 1 := by omega
      have hev1 : ¬((t + 1) % 2 = 1) := by omega
      simp only [ite_eq_right hev, decide_eq_false hev1, decide_eq_true hodd]
      cases prev <;> cases b ⟨t, by omega⟩ <;>
        simp only [projComp_true, projComp_false, jordanVec, map_sub, h0, h01,
          Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_neg, one_smul]
      · rw [sub_self, zero_sub, smul_neg, neg_smul, one_smul]
      · rw [smul_sub, sub_smul, one_smul, smul_comm]
      · exact smul_comm _ _ _

/-- Squared norms of the 4 canonical Jordan-plane vectors. -/
theorem norm_sq_jordanVec (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m)
    (hP₀_symm : ∀ x y, @inner ℂ _ _ (P₀ x) y = @inner ℂ _ _ x (P₀ y))
    (hP₁_symm : ∀ x y, @inner ℂ _ _ (P₁ x) y = @inner ℂ _ _ x (P₁ y))
    (hP₁_idem : ∀ x, P₁ (P₁ x) = P₁ x)
    (lam : ℝ) (u : Qubits m) (hu : ‖u‖ = 1) (h0 : P₀ u = u) (h01 : P₀ (P₁ u) = (lam : ℂ) • u) :
    ∀ (evenStep lastBit : Bool),
      ‖jordanVec P₁ lam u evenStep lastBit‖ ^ 2 =
        match evenStep, lastBit with
        | false, true => 1
        | false, false => lam * (1 - lam)
        | true, true => lam
        | true, false => 1 - lam := by
  have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
  have hinner_u : @inner ℂ _ _ u u = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hinner_u_P1 : @inner ℂ _ _ u (P₁ u) = (lam : ℂ) := by
    calc @inner ℂ _ _ u (P₁ u)
        = @inner ℂ _ _ (P₀ u) (P₁ u) := by rw [h0]
      _ = @inner ℂ _ _ u (P₀ (P₁ u)) := hP₀_symm u (P₁ u)
      _ = @inner ℂ _ _ u ((lam : ℂ) • u) := by rw [h01]
      _ = (lam : ℂ) * @inner ℂ _ _ u u := inner_smul_right _ _ _
      _ = (lam : ℂ) := by rw [hinner_u, mul_one]
  have hinner_P1_u : @inner ℂ _ _ (P₁ u) u = (lam : ℂ) := by
    rw [hP₁_symm, hinner_u_P1]
  have hinner_P1_P1 : @inner ℂ _ _ (P₁ u) (P₁ u) = (lam : ℂ) := by
    rw [hP₁_symm, hP₁_idem, hinner_u_P1]
  have hnorm_P1 : ‖P₁ u‖ ^ 2 = lam := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (P₁ u)
    rw [hinner_P1_P1] at h
    exact Complex.ofReal_injective (by push_cast; exact h.symm)
  intro evenStep lastBit
  cases evenStep <;> cases lastBit <;> simp only [jordanVec]
  · -- `‖P₁ u - lam • u‖ ^ 2 = lam * (1 - lam)`
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (P₁ u - (lam : ℂ) • u)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hinner_P1_P1, hinner_P1_u, hinner_u_P1, hinner_u,
      Complex.conj_ofReal, mul_one] at h
    have h' : lam - lam * lam - (lam * lam - lam * lam) = ‖P₁ u - (lam : ℂ) • u‖ ^ 2 :=
      Complex.ofReal_injective (by push_cast; exact h)
    linarith
  · exact hu2
  · -- `‖u - P₁ u‖ ^ 2 = 1 - lam`
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u - P₁ u)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner_u, hinner_u_P1, hinner_P1_u,
      hinner_P1_P1] at h
    have h' : 1 - lam - (lam - lam) = ‖u - P₁ u‖ ^ 2 :=
      Complex.ofReal_injective (by push_cast; exact h)
    linarith
  · exact hnorm_P1

/-- **Exact Bernoulli product identity for squared branch norms** (all `t : ℕ`, all `lam ∈ ℝ`):
`‖altProjApply P₀ P₁ b u‖² = ∏ j : Fin t, if stepMatchBit b j then lam else 1 - lam`. -/
theorem norm_sq_altProjApply_jordan (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m)
    (hP₀_symm : ∀ x y, @inner ℂ _ _ (P₀ x) y = @inner ℂ _ _ x (P₀ y))
    (hP₁_symm : ∀ x y, @inner ℂ _ _ (P₁ x) y = @inner ℂ _ _ x (P₁ y))
    (hP₀_idem : ∀ x, P₀ (P₀ x) = P₀ x)
    (hP₁_idem : ∀ x, P₁ (P₁ x) = P₁ x)
    (lam : ℝ) (u : Qubits m) (hu : ‖u‖ = 1) (h0 : P₀ u = u) (h01 : P₀ (P₁ u) = (lam : ℂ) • u) :
    ∀ {t : ℕ} (b : Fin t → Bool),
      ‖altProjApply P₀ P₁ b u‖ ^ 2 =
        ∏ j : Fin t, if stepMatchBit b j then lam else 1 - lam := by
  have hnorm_j := norm_sq_jordanVec P₀ P₁ hP₀_symm hP₁_symm hP₁_idem lam u hu h0 h01
  suffices h : ∀ {t : ℕ} (b : Fin t → Bool),
      (jordanAmp lam b) ^ 2 *
        ‖jordanVec P₁ lam u (decide (t % 2 = 1))
          (if h : t = 0 then true else b ⟨t - 1, by omega⟩)‖ ^ 2 =
        ∏ j : Fin t, if stepMatchBit b j then lam else 1 - lam by
    intro t b
    rw [altProjApply_jordan P₀ P₁ hP₀_idem hP₁_idem lam u h0 h01 b, norm_smul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact h b
  intro t
  induction t with
  | zero => intro b; simp [jordanAmp, hnorm_j]
  | succ t ih =>
    intro b
    let b' : Fin t → Bool := fun j => b ⟨j.1, by omega⟩
    rw [Fin.prod_univ_castSucc]
    have hcast : ∀ j : Fin t, stepMatchBit b j.castSucc = stepMatchBit b' j := fun j => by
      unfold stepMatchBit
      dsimp only [Fin.val_castSucc, b']
      split_ifs <;> rfl
    simp only [hcast, ← ih b']
    have hlast_bit : stepMatchBit b (Fin.last t) =
        !( (if h : t = 0 then true else b ⟨t - 1, by omega⟩) ^^ b ⟨t, by omega⟩ ) := by
      unfold stepMatchBit
      dsimp only [Fin.val_last]
      by_cases ht0 : t = 0
      · subst ht0; simp only [↓reduceDIte, Bool.true_xor, Bool.not_not]; rfl
      · simp only [ht0, ↓reduceDIte]; rfl
    rw [hlast_bit]
    have hnext_last : (if h : t + 1 = 0 then true else b ⟨t + 1 - 1, by omega⟩) =
        b ⟨t, by omega⟩ := by simp
    rw [hnext_last]
    simp only [jordanAmp, mul_pow, b']
    set prev := if h : t = 0 then true else b ⟨t - 1, by omega⟩
    set cur := b ⟨t, by omega⟩
    by_cases hev : t % 2 = 0
    · have hodd1 : (t + 1) % 2 = 1 := by omega
      have ht1 : ¬(t % 2 = 1) := by omega
      rw [ite_eq_left hev, decide_eq_true hodd1, decide_eq_false ht1, hnorm_j, hnorm_j]
      cases prev <;> cases cur <;> simp <;> ring
    · have hodd : t % 2 = 1 := by omega
      have hev1 : ¬((t + 1) % 2 = 1) := by omega
      rw [ite_eq_right hev, decide_eq_false hev1, decide_eq_true hodd, hnorm_j, hnorm_j]
      cases prev <;> cases cur <;> simp <;> ring

private def stepMatchInv {t : ℕ} (e : Fin t → Bool) : ∀ (k : ℕ), k < t → Bool
  | 0, h => e ⟨0, h⟩
  | k + 1, h => !(stepMatchInv e k (by omega) ^^ e ⟨k + 1, h⟩)

/-- `stepMatchBit` is a bijection `(Fin t → Bool) ≃ (Fin t → Bool)` via prefix XNOR decoding. -/
def stepMatchEquiv (t : ℕ) : (Fin t → Bool) ≃ (Fin t → Bool) where
  toFun b := stepMatchBit b
  invFun e j := stepMatchInv e j.1 j.2
  left_inv b := by
    funext j
    rcases j with ⟨k, hk⟩
    induction k with
    | zero => simp [stepMatchInv, stepMatchBit]
    | succ k ih =>
      have hk1 : k < t := by omega
      simp only [stepMatchInv, ih hk1, stepMatchBit, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel]
      cases b ⟨k, hk1⟩ <;> cases b ⟨k + 1, hk⟩ <;> rfl
  right_inv e := by
    funext j
    rcases j with ⟨k, hk⟩
    cases k with
    | zero => simp [stepMatchInv, stepMatchBit]
    | succ k =>
      simp only [stepMatchBit, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, stepMatchInv]
      cases stepMatchInv e k (by omega) <;> cases e ⟨k + 1, hk⟩ <;> rfl

theorem stepMatchEquiv_apply (t : ℕ) (b : Fin t → Bool) :
    stepMatchEquiv t b = stepMatchBit b := by
  simp [stepMatchEquiv]

/-- Pairwise orthogonality of Jordan planes `span {u_i, P₁ u_i}` and `span {u_j, P₁ u_j}` for
orthogonal eigenvectors `u_i, u_j` of `P₀ P₁ P₀`. -/
theorem inner_altProjApply_eq_zero (P₀ P₁ : Qubits m →ₗ[ℂ] Qubits m)
    (hP₀_symm : ∀ x y, @inner ℂ _ _ (P₀ x) y = @inner ℂ _ _ x (P₀ y))
    (hP₁_symm : ∀ x y, @inner ℂ _ _ (P₁ x) y = @inner ℂ _ _ x (P₁ y))
    (hP₀_idem : ∀ x, P₀ (P₀ x) = P₀ x)
    (hP₁_idem : ∀ x, P₁ (P₁ x) = P₁ x)
    {lam₁ lam₂ : ℝ} {u₁ u₂ : Qubits m}
    (h0₁ : P₀ u₁ = u₁) (h01₁ : P₀ (P₁ u₁) = (lam₁ : ℂ) • u₁)
    (h0₂ : P₀ u₂ = u₂) (h01₂ : P₀ (P₁ u₂) = (lam₂ : ℂ) • u₂)
    (horth : @inner ℂ _ _ u₁ u₂ = 0) {t : ℕ} (b : Fin t → Bool) :
    @inner ℂ _ _ (altProjApply P₀ P₁ b u₁) (altProjApply P₀ P₁ b u₂) = 0 := by
  have h12 : @inner ℂ _ _ u₁ (P₁ u₂) = 0 := by
    calc @inner ℂ _ _ u₁ (P₁ u₂)
        = @inner ℂ _ _ (P₀ u₁) (P₁ u₂) := by rw [h0₁]
      _ = @inner ℂ _ _ u₁ (P₀ (P₁ u₂)) := hP₀_symm _ _
      _ = @inner ℂ _ _ u₁ ((lam₂ : ℂ) • u₂) := by rw [h01₂]
      _ = (lam₂ : ℂ) * @inner ℂ _ _ u₁ u₂ := inner_smul_right _ _ _
      _ = 0 := by rw [horth, mul_zero]
  have h21 : @inner ℂ _ _ (P₁ u₁) u₂ = 0 := by rw [hP₁_symm, h12]
  have h11 : @inner ℂ _ _ (P₁ u₁) (P₁ u₂) = 0 := by rw [hP₁_symm, hP₁_idem, h12]
  rw [altProjApply_jordan P₀ P₁ hP₀_idem hP₁_idem lam₁ u₁ h0₁ h01₁ b,
    altProjApply_jordan P₀ P₁ hP₀_idem hP₁_idem lam₂ u₂ h0₂ h01₂ b,
    inner_smul_left, inner_smul_right]
  have hj : ∀ eb lb,
      @inner ℂ _ _ (jordanVec P₁ lam₁ u₁ eb lb) (jordanVec P₁ lam₂ u₂ eb lb) = 0 := by
    intro eb lb
    cases eb <;> cases lb <;> simp only [jordanVec]
    · rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, h11, h12, h21, horth]
      ring
    · exact horth
    · rw [inner_sub_left, inner_sub_right, inner_sub_right, horth, h12, h21, h11]
      ring
    · exact h11
  rw [hj, mul_zero, mul_zero]

end JordanAlgebra

/-! ### 3. Circuit Construction for Strong Witness-Preserving Amplification -/

section CircuitConstruction

/-- Register layout offsets for Marriott–Watrous amplification of a width-`m`, witness-length-`p`
verifier on inputs of length `n` with `2 * R` alternating measurements. -/
@[expose] def chkBase (n m : ℕ) : ℕ := m + n
theorem chkBase_eq (n m : ℕ) : chkBase n m = m + n := rfl

/-- Starting wire index of the prefix-AND accumulator register in Marriott–Watrous amplification. -/
@[expose] def accBase (n m p : ℕ) : ℕ := m + n + (m - p)
theorem accBase_eq (n m p : ℕ) : accBase n m p = m + n + (m - p) := rfl

/-- Starting wire index of the `2 * R` alternating measurement outcome register `b`. -/
@[expose] def bBase (n m p : ℕ) : ℕ := m + n + 2 * (m - p) + 1
theorem bBase_eq (n m p : ℕ) : bBase n m p = m + n + 2 * (m - p) + 1 := rfl

/-- Starting wire index of the `2 * R` consecutive-match bit register `e`. -/
@[expose] def eBase (n m p R : ℕ) : ℕ := bBase n m p + 2 * R
theorem eBase_eq (n m p R : ℕ) : eBase n m p R = bBase n m p + 2 * R := rfl

/-- Starting wire index of the Hamming-weight threshold counter register. -/
@[expose] def counterBase (n m p R : ℕ) : ℕ := eBase n m p R + 2 * R
theorem counterBase_eq (n m p R : ℕ) : counterBase n m p R = eBase n m p R + 2 * R := rfl

/-- Output wire holding the threshold majority indicator after `2 * R` alternating rounds. -/
@[expose] def outWire (n m p R : ℕ) : ℕ :=
  Counter.level (counterBase n m p R) (R + 1) (2 * R) R
theorem outWire_eq (n m p R : ℕ) :
    outWire n m p R = Counter.level (counterBase n m p R) (R + 1) (2 * R) R := rfl

/-- Total register width of the amplified Marriott–Watrous verifier circuit. -/
@[expose] def strongWidth (n m p R : ℕ) : ℕ :=
  counterBase n m p R + 1 + (2 * R + 1) * (R + 1)
theorem strongWidth_eq (n m p R : ℕ) :
    strongWidth n m p R = counterBase n m p R + 1 + (2 * R + 1) * (R + 1) := rfl

theorem strongWidth_ge (n m p R : ℕ) :
    m ≤ strongWidth n m p R ∧ outWire n m p R < strongWidth n m p R ∧
    0 < outWire n m p R := by
  unfold strongWidth outWire Counter.level counterBase eBase bBase
  have h1 : (2 * R) * (R + 1) + R < (2 * R + 1) * (R + 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

/-- Classical scratch circuit computing `AgreeOff (blockEmb n hnp) y (inputState m x)` into
`accBase n m p + (m - p)`, reading `x` from `xCopy` (`m .. m + n - 1`). -/
@[expose] def pi0ComputeCodes (n m p : ℕ) : List GateCode :=
  let L := m - p
  let chk := chkBase n m
  let acc := accBase n m p
  let eqIn := (List.range n).flatMap fun j =>
    [(false, chk + j, []), (false, chk + j, [j]), (false, chk + j, [m + j])]
  let eqAnc := (List.range (L - n)).flatMap fun j =>
    [(false, chk + n + j, []), (false, chk + n + j, [n + p + j])]
  let pref := (false, acc, []) :: (List.range L).map fun j =>
    (false, acc + j + 1, [acc + j, chk + j])
  eqIn ++ eqAnc ++ pref

theorem pi0ComputeCodes_eq (n m p : ℕ) :
    pi0ComputeCodes n m p =
      (let L := m - p
      let chk := chkBase n m
      let acc := accBase n m p
      let eqIn := (List.range n).flatMap fun j =>
        [(false, chk + j, []), (false, chk + j, [j]), (false, chk + j, [m + j])]
      let eqAnc := (List.range (L - n)).flatMap fun j =>
        [(false, chk + n + j, []), (false, chk + n + j, [n + p + j])]
      let pref := (false, acc, []) :: (List.range L).map fun j =>
        (false, acc + j + 1, [acc + j, chk + j])
      eqIn ++ eqAnc ++ pref) := rfl

/-- Reversible check of `Π₀` XORing its 1-bit result into `target` and uncomputing all scratch. -/
@[expose] def checkPi0Codes (n m p target : ℕ) : List GateCode :=
  let comp := pi0ComputeCodes n m p
  comp ++ [(false, target, [accBase n m p + (m - p)])] ++ comp.reverse

/-- Compute match bits `e_0 = b_0` and `e_t = !(b_{t-1} ^^ b_t)` (`1 ≤ t < K`) into `eBase`. -/
@[expose] def eqMatchCodes (bPos ePos K : ℕ) : List GateCode :=
  match K with
  | 0 => []
  | k + 1 =>
    (false, ePos, [bPos]) :: (List.range k).flatMap fun j =>
      [(false, ePos + j + 1, []),
        (false, ePos + j + 1, [bPos + j]),
        (false, ePos + j + 1, [bPos + j + 1])]

theorem eqMatchCodes_zero (bPos ePos : ℕ) : eqMatchCodes bPos ePos 0 = [] := rfl

theorem eqMatchCodes_succ (bPos ePos k : ℕ) :
    eqMatchCodes bPos ePos (k + 1) =
      (false, ePos, [bPos]) :: (List.range k).flatMap fun j =>
        [(false, ePos + j + 1, []),
          (false, ePos + j + 1, [bPos + j]),
          (false, ePos + j + 1, [bPos + j + 1])] := rfl

/-- Alternating measurement loop (`2 * R` rounds) on qubits `0 .. m - 1` recording outcomes into
`bBase .. bBase + 2*R - 1`. -/
@[expose] def measLoopCodes (n m p R : ℕ) (gs : List UnitaryOracleGateCode) :
    List UnitaryOracleGateCode :=
  let gsInv := oracleCircuitInv gs
  let bb := bBase n m p
  (List.range (2 * R)).flatMap fun t =>
    if t % 2 = 0 then
      gs ++ [.gate (false, false, bb + t, [0])] ++ gsInv
    else
      embedClassicalCodes (checkPi0Codes n m p (bb + t))

theorem measLoopCodes_eq (n m p R : ℕ) (gs : List UnitaryOracleGateCode) :
    measLoopCodes n m p R gs =
      (let gsInv := oracleCircuitInv gs
      let bb := bBase n m p
      (List.range (2 * R)).flatMap fun t =>
        if t % 2 = 0 then
          gs ++ [.gate (false, false, bb + t, [0])] ++ gsInv
        else
          embedClassicalCodes (checkPi0Codes n m p (bb + t))) := rfl

/-- Post-processing classical circuit: compute match bits `e`, run threshold counter `> R`, and swap
result onto qubit `0`. -/
@[expose] def postClassicalCodes (n m p R : ℕ) : List GateCode :=
  eqMatchCodes (bBase n m p) (eBase n m p R) (2 * R) ++
    Counter.codes (counterBase n m p R) (R + 1) (fun s => eBase n m p R + s) (2 * R) ++
    swapCodes (outWire n m p R)

/-- Full Marriott–Watrous amplified oracle gate sequence. -/
@[expose] def strongCodes (n m p R : ℕ) (gs : List UnitaryOracleGateCode) :
    List UnitaryOracleGateCode :=
  embedClassicalCodes (copyRange 0 m n) ++
    measLoopCodes n m p R gs ++
    embedClassicalCodes (postClassicalCodes n m p R)

theorem strongCodes_eq (n m p R : ℕ) (gs : List UnitaryOracleGateCode) :
    strongCodes n m p R gs =
      embedClassicalCodes (copyRange 0 m n) ++
        measLoopCodes n m p R gs ++
        embedClassicalCodes (postClassicalCodes n m p R) := rfl

/-! ### 4. Classical Correctness of `checkPi0Codes` and `postClassicalCodes` -/

theorem isClassical_pi0ComputeCodes {W n m p : ℕ} (hnp : n + p ≤ m)
    (hW : bBase n m p ≤ W) : IsClassical W (pi0ComputeCodes n m p) := by
  unfold bBase at hW
  unfold pi0ComputeCodes chkBase accBase
  simp only [IsClassical.append, IsClassical.cons]
  refine ⟨⟨IsClassical.flatMap fun j hj => ?_, IsClassical.flatMap fun j hj => ?_⟩, ?_, ?_⟩
  · rw [List.mem_range] at hj
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact ⟨rfl, by simp [WellFormed]; omega⟩
  · rw [List.mem_range] at hj
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact ⟨rfl, by simp [WellFormed]; omega⟩
  · exact ⟨trivial, by simp [WellFormed]; omega⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hj
    exact ⟨rfl, by simp [WellFormed]; omega⟩

theorem isClassical_checkPi0Codes {W n m p target : ℕ} (hnp : n + p ≤ m)
    (ht1 : bBase n m p ≤ target) (ht2 : target < W) :
    IsClassical W (checkPi0Codes n m p target) := by
  have hcomp := isClassical_pi0ComputeCodes (W := W) hnp (by omega)
  unfold checkPi0Codes
  simp only [IsClassical.append]
  refine ⟨⟨hcomp, ?_⟩, isClassical_reverse hcomp⟩
  intro g hg; obtain rfl := List.mem_singleton.mp hg
  exact ⟨rfl, by unfold bBase at ht1; unfold accBase; simp [WellFormed]; omega⟩

theorem readBit_classicalRun_checkPi0Codes {W n m p target : ℕ}
    (hnp : n + p ≤ m) (ht1 : bBase n m p ≤ target) (ht2 : target < W)
    (X : Fin W → Bool)
    (hscr : ∀ q, chkBase n m ≤ q → q < bBase n m p → readBit X q = false) :
    let ok : Bool :=
      decide ((∀ j < n, readBit X j = readBit X (m + j)) ∧
        (∀ j, n + p ≤ j → j < m → readBit X j = false))
    classicalRun (checkPi0Codes n m p target) X =
      Function.update X ⟨target, ht2⟩ (X ⟨target, ht2⟩ ^^ ok) := by
  intro ok
  set L := m - p
  set chk := chkBase n m
  set acc := accBase n m p
  have hcomp_cl := isClassical_pi0ComputeCodes (W := W) hnp (by omega)
  let eqIn := (List.range n).flatMap fun j =>
    [(false, chk + j, []), (false, chk + j, [j]), (false, chk + j, [m + j])]
  let eqAnc := (List.range (L - n)).flatMap fun j =>
    [(false, chk + n + j, []), (false, chk + n + j, [n + p + j])]
  let pref := (false, acc, []) :: (List.range L).map fun j =>
    (false, acc + j + 1, [acc + j, chk + j])
  have hcomp_eq : pi0ComputeCodes n m p = eqIn ++ eqAnc ++ pref := rfl
  set X1 := classicalRun (pi0ComputeCodes n m p) X
  -- Step A: `eqIn` writes `!(X_j ^^ X_{m+j})` to `chk + j` (`j < n`).
  have heqIn : ∀ k ≤ n,
      let Z := classicalRun ((List.range k).flatMap fun j =>
        [(false, chk + j, []), (false, chk + j, [j]), (false, chk + j, [m + j])]) X
      (∀ j < k, readBit Z (chk + j) = decide (readBit X j = readBit X (m + j))) ∧
      (∀ q, (q < chk ∨ chk + k ≤ q) → readBit Z q = readBit X q) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun j hj => by omega, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      set Zp := classicalRun ((List.range k).flatMap fun j =>
        [(false, chk + j, []), (false, chk + j, [j]), (false, chk + j, [m + j])]) X
      have hstep (q : ℕ) :
          readBit (classicalRun [(false, chk + k, []), (false, chk + k, [k]),
            (false, chk + k, [m + k])] Zp) q =
          if q = chk + k then readBit Zp (chk + k) ^^ true ^^ readBit Zp k ^^ readBit Zp (m + k)
          else readBit Zp q := by
        simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
          controls_mk, List.all_cons, List.all_nil, Bool.and_true,
          show chk + k < W by unfold chk chkBase bBase at *; omega, and_true]
        by_cases hq : q = chk + k
        · subst hq
          have h1 : chk ≠ 0 := by simp only [chk, chkBase]; omega
          have h2 : m ≠ chk := by simp only [chk, chkBase]; omega
          simp [h1, h2]
        · simp [hq]
      refine ⟨fun j hj => ?_, fun q hq => ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjk | hlt
        · subst j
          rw [hstep, ite_eq_left rfl, ih2 (chk + k) (Or.inr (by omega)),
            ih2 k (Or.inl (by simp only [chk, chkBase]; omega)),
            ih2 (m + k) (Or.inl (by simp only [chk, chkBase]; omega)),
            hscr (chk + k) (by omega) (by simp only [chk, chkBase, bBase] at *; omega)]
          cases readBit X k <;> cases readBit X (m + k) <;> rfl
        · rw [hstep, ite_eq_right (by omega), ih1 j hlt]
      · rw [hstep, ite_eq_right (by omega), ih2 q (by omega)]
  obtain ⟨hE1_in, hE1_out⟩ := heqIn n le_rfl
  set Z1 := classicalRun eqIn X
  -- Step B: `eqAnc` writes `!X_{n+p+j}` to `chk + n + j` (`j < L - n`).
  have heqAnc : ∀ k ≤ L - n,
      let Z := classicalRun ((List.range k).flatMap fun j =>
        [(false, chk + n + j, []), (false, chk + n + j, [n + p + j])]) Z1
      (∀ j < k, readBit Z (chk + n + j) = decide (readBit X (n + p + j) = false)) ∧
      (∀ q, (q < chk + n ∨ chk + n + k ≤ q) → readBit Z q = readBit Z1 q) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun j hj => by omega, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      set Zp := classicalRun ((List.range k).flatMap fun j =>
        [(false, chk + n + j, []), (false, chk + n + j, [n + p + j])]) Z1
      have hstep (q : ℕ) :
          readBit (classicalRun [(false, chk + n + k, []),
            (false, chk + n + k, [n + p + k])] Zp) q =
          if q = chk + n + k then readBit Zp (chk + n + k) ^^ true ^^ readBit Zp (n + p + k)
          else readBit Zp q := by
        simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
          controls_mk, List.all_cons, List.all_nil, Bool.and_true,
          show chk + n + k < W by simp only [chk, chkBase, bBase, L] at *; omega, and_true]
        by_cases hq : q = chk + n + k
        · subst hq
          have h1 : n + p ≠ chk + n := by simp only [chk, chkBase]; omega
          simp [h1]
        · simp [hq]
      refine ⟨fun j hj => ?_, fun q hq => ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjk | hlt
        · subst j
          rw [hstep, ite_eq_left rfl, ih2 (chk + n + k) (Or.inr (by omega)),
            ih2 (n + p + k) (Or.inl (by simp only [chk, chkBase]; omega)),
            hE1_out (chk + n + k) (Or.inr (by omega)),
            hE1_out (n + p + k) (Or.inl (by simp only [chk, chkBase]; omega)),
            hscr (chk + n + k) (by omega) (by simp only [chk, chkBase, bBase, L] at *; omega)]
          cases readBit X (n + p + k) <;> rfl
        · rw [hstep, ite_eq_right (by omega), ih1 j hlt]
      · rw [hstep, ite_eq_right (by omega), ih2 q (by omega)]
  obtain ⟨hE2_in, hE2_out⟩ := heqAnc (L - n) le_rfl
  set Z2 := classicalRun eqAnc Z1
  -- Step C: `pref` computes the prefix AND of `chk .. chk + L - 1` into `acc + L`.
  have hZ2_chk (j : ℕ) (hj : j < L) :
      readBit Z2 (chk + j) =
        if j < n then decide (readBit X j = readBit X (m + j))
        else decide (readBit X (p + j) = false) := by
    by_cases hjn : j < n
    · rw [ite_eq_left hjn, hE2_out (chk + j) (Or.inl (by omega)), hE1_in j hjn]
    · rw [ite_eq_right hjn, show chk + j = chk + n + (j - n) by omega,
        hE2_in (j - n) (by omega), show n + p + (j - n) = p + j by omega]
  have hZ2_acc (j : ℕ) (hj : j ≤ L) : readBit Z2 (acc + j) = false := by
    rw [hE2_out (acc + j) (Or.inr (by simp only [acc, accBase, chk, chkBase]; omega)),
      hE1_out (acc + j) (Or.inr (by simp only [acc, accBase, chk, chkBase]; omega)),
      hscr (acc + j) (by simp only [acc, accBase, chk, chkBase]; omega)
        (by simp only [acc, accBase, bBase]; omega)]
  set Z2' := classicalStep (false, acc, []) Z2
  have hpref : ∀ k ≤ L,
      let Z := classicalRun
        ((List.range k).map fun j => (false, acc + j + 1, [acc + j, chk + j])) Z2'
      readBit Z (acc + k) = decide (∀ j < k, readBit Z2 (chk + j) = true) ∧
      (∀ q, (q < acc + 1 ∨ acc + k + 1 ≤ q) → readBit Z q = readBit Z2' q) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, fun _ _ => rfl⟩
      simp only [List.range_zero, List.map_nil, classicalRun_nil, add_zero, Z2',
        readBit_classicalStep, target_mk, controls_mk, List.all_nil, Bool.and_true,
        show acc < W by simp only [acc, accBase, bBase, L] at *; omega, and_true, decide_true,
        Nat.not_lt_zero, IsEmpty.forall_iff, implies_true]
      rw [show acc = acc + 0 from rfl, hZ2_acc 0 (Nat.zero_le _)]; rfl
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.map_append, List.map_singleton, classicalRun_append,
        classicalRun_cons, classicalRun_nil]
      set Zp := classicalRun
        ((List.range k).map fun j => (false, acc + j + 1, [acc + j, chk + j])) Z2'
      refine ⟨?_, fun q hq => ?_⟩
      · rw [show acc + (k + 1) = acc + k + 1 by omega, readBit_classicalStep]
        simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
          show acc + k + 1 < W by simp only [acc, accBase, bBase, L] at *; omega, and_true,
          decide_true, Bool.true_and]
        have hZp_cur : readBit Zp (acc + k + 1) = false := by
          rw [ih2 (acc + k + 1) (Or.inr (by omega)), readBit_classicalStep]
          have hne : acc + k + 1 ≠ acc := by omega
          simpa [hne, show acc + k + 1 = acc + (k + 1) by omega] using hZ2_acc (k + 1) hk
        have hZp_chk : readBit Zp (chk + k) = readBit Z2 (chk + k) := by
          rw [ih2 (chk + k) (Or.inl (by simp only [acc, accBase, chk, chkBase]; omega)),
            readBit_classicalStep]
          have hne : chk + k ≠ acc := by simp only [acc, accBase, chk, chkBase]; omega
          simp [hne]
        rw [hZp_cur, Bool.false_xor, ih1, hZp_chk]
        by_cases h1 : ∀ j < k, readBit Z2 (chk + j) = true
        · by_cases h2 : readBit Z2 (chk + k) = true
          · rw [decide_eq_true h1, h2, Bool.and_true, decide_eq_true]
            intro j hj
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
            · exact h2
            · exact h1 j hlt
          · rw [decide_eq_true h1, Bool.eq_false_iff.mpr h2, Bool.and_false, decide_eq_false]
            intro h; exact h2 (h k (Nat.lt_succ_self k))
        · rw [decide_eq_false h1, Bool.false_and, decide_eq_false]
          intro h; exact h1 fun j hj => h j (Nat.lt_succ_of_lt hj)
      · rw [readBit_classicalStep]
        have hne : q ≠ acc + k + 1 := by omega
        simp [hne, ih2 q (by omega)]
  obtain ⟨hP_val, _⟩ := hpref L le_rfl
  have hX1_accL : readBit X1 (acc + L) = ok := by
    have hX1_eq : X1 = classicalRun
        ((List.range L).map fun j => (false, acc + j + 1, [acc + j, chk + j])) Z2' := by
      simp only [X1, hcomp_eq, classicalRun_append, pref, classicalRun_cons, Z2', Z2, Z1]
    rw [hX1_eq, hP_val]
    dsimp only [ok]
    refine decide_eq_decide.mpr
      ⟨fun h => ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩, fun ⟨h1, h2⟩ j hj => ?_⟩
    · have := h j (by omega); rw [hZ2_chk j (by omega), ite_eq_left hj] at this
      exact of_decide_eq_true this
    · have := h (j - p) (by omega)
      rw [hZ2_chk (j - p) (by omega), ite_eq_right (by omega),
        show p + (j - p) = j by omega] at this
      exact of_decide_eq_true this
    · rw [hZ2_chk j hj]
      by_cases hjn : j < n
      · rw [ite_eq_left hjn]; exact decide_eq_true (h1 j hjn)
      · rw [ite_eq_right hjn]; exact decide_eq_true (h2 (p + j) (by omega) (by omega))
  -- Now `CNOT target [acc + L]` flips `target` by `ok`, and `comp.reverse` commutes with `target`!
  have hX1_tgt : readBit X1 target = readBit X target := by
    have hno : ∀ g ∈ pi0ComputeCodes n m p, g.2.1 < bBase n m p := by
      intro g hg
      unfold pi0ComputeCodes at hg
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.mem_map, List.not_mem_nil, or_false] at hg
      rcases hg with (⟨j, hj, rfl | rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩) | (rfl | ⟨j, hj, rfl⟩) <;>
        (simp only [chkBase, accBase, bBase]; omega)
    have hinv : ∀ gs : List GateCode, (∀ g ∈ gs, g.2.1 ≠ target) →
        ∀ Z : Fin W → Bool, readBit (classicalRun gs Z) target = readBit Z target := by
      intro gs hne; induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
        intro Z
        rw [classicalRun_cons, ih fun g' hg' => hne g' (List.mem_cons_of_mem _ hg'),
          readBit_classicalStep]
        have hgt := hne g List.mem_cons_self
        simp [Ne.symm hgt]
    exact hinv _ (fun g hg => by have := hno g hg; omega) X
  have hstep_tgt : classicalStep (false, target, [acc + L]) X1 =
      Function.update X1 ⟨target, ht2⟩ (X ⟨target, ht2⟩ ^^ ok) := by
    refine funext_readBit fun q => ?_
    rw [readBit_classicalStep]
    simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, ht2, and_true]
    by_cases hq : q = target
    · subst hq
      simp only [decide_true, Bool.true_and, hX1_tgt, hX1_accL, readBit_of_lt _ ht2,
        Function.update_self]
    · simp only [hq, decide_false, Bool.false_and, Bool.xor_false]
      by_cases hqW : q < W
      · rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW,
          Function.update_of_ne fun h => hq (congrArg Fin.val h)]
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  -- `comp.reverse` neither reads nor writes `target`, so it commutes with `Function.update`.
  have hcomp_avoids : ∀ g ∈ (pi0ComputeCodes n m p).reverse,
      g.2.1 ≠ target ∧ target ∉ g.2.2 := by
    intro g hg
    rw [List.mem_reverse] at hg
    unfold pi0ComputeCodes at hg
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hg
    rcases hg with (⟨j, hj, rfl | rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩) | (rfl | ⟨j, hj, rfl⟩) <;>
      (simp only [chkBase, accBase, bBase, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, and_true] at ht1 ⊢; omega)
  have hcomm_upd : ∀ (gs : List GateCode) (Z : Fin W → Bool) (val : Bool),
      (∀ g ∈ gs, g.2.1 ≠ target ∧ target ∉ g.2.2) →
      classicalRun gs (Function.update Z ⟨target, ht2⟩ val) =
        Function.update (classicalRun gs Z) ⟨target, ht2⟩ val := by
    intro gs
    induction gs with
    | nil => intros; rfl
    | cons g gs ih =>
      intro Z val hgs
      rw [classicalRun_cons, classicalRun_cons]
      have hg1 := hgs g List.mem_cons_self
      have hst : classicalStep g (Function.update Z ⟨target, ht2⟩ val) =
          Function.update (classicalStep g Z) ⟨target, ht2⟩ val := by
        refine funext_readBit fun q => ?_
        have hall_gen : ∀ cs : List ℕ, target ∉ cs →
            cs.all (readBit (Function.update Z ⟨target, ht2⟩ val)) = cs.all (readBit Z) := by
          intro cs; induction cs with
          | nil => intro _; rfl
          | cons c cs ihc =>
            intro hmem
            simp only [List.all_cons]
            have hcne : c ≠ target := fun h => hmem (h ▸ List.mem_cons_self)
            have hc_eq : readBit (Function.update Z ⟨target, ht2⟩ val) c = readBit Z c := by
              by_cases hcW : c < W
              · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW,
                  Function.update_of_ne fun h => hcne (congrArg Fin.val h)]
              · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
            rw [hc_eq, ihc fun hm => hmem (List.mem_cons_of_mem _ hm)]
        have hall := hall_gen g.2.2 hg1.2
        by_cases hq : q = target
        · subst hq
          rw [readBit_classicalStep, readBit_of_lt _ ht2, readBit_of_lt _ ht2,
            Function.update_self, Function.update_self]
          simp [hg1.1.symm]
        · by_cases hqW : q < W
          · have hneF : (⟨q, hqW⟩ : Fin W) ≠ ⟨target, ht2⟩ := fun h => hq (congrArg Fin.val h)
            rw [readBit_classicalStep, readBit_of_lt _ hqW, Function.update_of_ne hneF,
              readBit_of_lt (Function.update (classicalStep g Z) ⟨target, ht2⟩ val) hqW,
              Function.update_of_ne hneF, ← readBit_of_lt (classicalStep g Z) hqW,
              readBit_classicalStep, readBit_of_lt _ hqW]
            exact congrArg (fun b => Z ⟨q, hqW⟩ ^^ decide (q = g.target ∧ g.target < W) && b) hall
          · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
      rw [hst]
      exact ih (classicalStep g Z) val fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
  rw [checkPi0Codes, classicalRun_append, classicalRun_append, classicalRun_cons, classicalRun_nil,
    hstep_tgt, hcomm_upd _ _ _ hcomp_avoids, classicalRun_reverse,
    classicalUnrun_classicalRun hcomp_cl]

theorem isClassical_eqMatchCodes {W bPos ePos K : ℕ}
    (hb : bPos + K ≤ ePos) (he : ePos + K ≤ W) :
    IsClassical W (eqMatchCodes bPos ePos K) := by
  cases K with
  | zero => exact fun _ h => by cases h
  | succ k =>
    unfold eqMatchCodes
    refine IsClassical.cons.mpr ⟨⟨rfl, by simp [WellFormed]; omega⟩,
      IsClassical.flatMap fun j hj => ?_⟩
    rw [List.mem_range] at hj
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact ⟨rfl, by simp [WellFormed]; omega⟩

theorem readBit_classicalRun_eqMatchCodes {W bPos ePos K : ℕ}
    (hb : bPos + K ≤ ePos) (he : ePos + K ≤ W) (X : Fin W → Bool)
    (he0 : ∀ t < K, readBit X (ePos + t) = false) :
    (∀ t (ht : t < K), readBit (classicalRun (eqMatchCodes bPos ePos K) X) (ePos + t) =
      stepMatchBit (fun j : Fin K => readBit X (bPos + j.1)) ⟨t, ht⟩) ∧
    (∀ q, (q < ePos ∨ ePos + K ≤ q) →
      readBit (classicalRun (eqMatchCodes bPos ePos K) X) q = readBit X q) := by
  cases K with
  | zero => exact ⟨fun t ht => by omega, fun _ _ => rfl⟩
  | succ k =>
    set X0 := classicalStep (false, ePos, [bPos]) X
    have hX0 (q : ℕ) : readBit X0 q = if q = ePos then readBit X bPos else readBit X q := by
      rw [readBit_classicalStep]
      simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
        show ePos < W by omega, and_true]
      by_cases hq : q = ePos
      · subst hq
        have h0 : readBit X q = false := by simpa using he0 0 (by omega)
        simp [h0]
      · simp [hq]
    have hloop : ∀ r ≤ k,
        let Z := classicalRun ((List.range r).flatMap fun j =>
          [(false, ePos + j + 1, []), (false, ePos + j + 1, [bPos + j]),
            (false, ePos + j + 1, [bPos + j + 1])]) X0
        (∀ t, 1 ≤ t → t ≤ r → readBit Z (ePos + t) =
          !(readBit X (bPos + (t - 1)) ^^ readBit X (bPos + t))) ∧
        (∀ q, (q < ePos + 1 ∨ ePos + r + 1 ≤ q) → readBit Z q = readBit X0 q) := by
      intro r hr
      induction r with
      | zero => exact ⟨fun t h1 h2 => by omega, fun _ _ => rfl⟩
      | succ r ih =>
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
        set Zp := classicalRun ((List.range r).flatMap fun j =>
          [(false, ePos + j + 1, []), (false, ePos + j + 1, [bPos + j]),
            (false, ePos + j + 1, [bPos + j + 1])]) X0
        have hstep (q : ℕ) :
            readBit (classicalRun [(false, ePos + r + 1, []), (false, ePos + r + 1, [bPos + r]),
              (false, ePos + r + 1, [bPos + r + 1])] Zp) q =
            if q = ePos + r + 1 then
              readBit Zp (ePos + r + 1) ^^ true ^^ readBit Zp (bPos + r) ^^
                readBit Zp (bPos + r + 1)
            else readBit Zp q := by
          simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
            controls_mk, List.all_cons, List.all_nil, Bool.and_true,
            show ePos + r + 1 < W by omega, and_true]
          by_cases hq : q = ePos + r + 1
          · subst hq
            have h1 : bPos ≠ ePos := by omega
            have h2 : bPos + r ≠ ePos + r + 1 := by omega
            simp [h1, h2]
          · simp [hq]
        refine ⟨fun t h1 h2 => ?_, fun q hq => ?_⟩
        · rcases eq_or_lt_of_le h2 with rfl | hlt
          · rw [show ePos + (r + 1) = ePos + r + 1 by omega, hstep, ite_eq_left rfl,
              ih2 (ePos + r + 1) (Or.inr (by omega)), ih2 (bPos + r) (Or.inl (by omega)),
              ih2 (bPos + r + 1) (Or.inl (by omega)), hX0, ite_eq_right (by omega),
              hX0, ite_eq_right (by omega), hX0, ite_eq_right (by omega),
              show ePos + r + 1 = ePos + (r + 1) by omega, he0 (r + 1) (by omega)]
            simp only [Nat.add_sub_cancel, Bool.false_xor]
            cases readBit X (bPos + r) <;> cases readBit X (bPos + (r + 1)) <;> rfl
          · rw [hstep, ite_eq_right (by omega), ih1 t h1 (by omega)]
        · rw [hstep, ite_eq_right (by omega), ih2 q (by omega)]
    obtain ⟨hL1, hL2⟩ := hloop k le_rfl
    have heq_run : classicalRun (eqMatchCodes bPos ePos (k + 1)) X =
        classicalRun ((List.range k).flatMap fun j =>
          [(false, ePos + j + 1, []), (false, ePos + j + 1, [bPos + j]),
            (false, ePos + j + 1, [bPos + j + 1])]) X0 := rfl
    refine ⟨fun t ht => ?_, fun q hq => ?_⟩
    · rw [heq_run]
      cases t with
      | zero =>
        rw [add_zero, hL2 ePos (Or.inl (by omega)), hX0, ite_eq_left rfl]
        simp [stepMatchBit]
      | succ t =>
        rw [hL1 (t + 1) (by omega) (by omega)]
        simp [stepMatchBit]
    · rw [heq_run, hL2 q (by omega), hX0, ite_eq_right (by omega)]

theorem isClassical_postClassicalCodes {n m p R : ℕ} :
    IsClassical (strongWidth n m p R) (postClassicalCodes n m p R) := by
  have ⟨_, hout_lt, hout_pos⟩ := strongWidth_ge n m p R
  unfold postClassicalCodes
  simp only [IsClassical.append]
  refine ⟨⟨isClassical_eqMatchCodes (by unfold eBase; omega)
      (by unfold strongWidth counterBase eBase; omega),
    Counter.isClassical_codes (fun s hs => by unfold counterBase eBase; omega)
      (by unfold strongWidth; omega)⟩, ?_⟩
  exact isClassical_swapCodes hout_pos hout_lt

theorem mem_accepting_postClassicalCodes {n m p R : ℕ}
    (X : Fin (strongWidth n m p R) → Bool)
    (hzero : ∀ q, eBase n m p R ≤ q → readBit X q = false) :
    classicalRun (postClassicalCodes n m p R) X ∈ accepting (strongWidth n m p R) ↔
      R < (univ.filter fun j : Fin (2 * R) =>
        stepMatchBit (fun i : Fin (2 * R) => readBit X (bBase n m p + i.1)) j = true).card := by
  have ⟨_, hout_lt, hout_pos⟩ := strongWidth_ge n m p R
  have hW_pos : 0 < strongWidth n m p R := lt_trans hout_pos hout_lt
  rw [mem_accepting hW_pos, ← readBit_of_lt (classicalRun (postClassicalCodes n m p R) X) hW_pos]
  unfold postClassicalCodes
  rw [classicalRun_append, classicalRun_append,
    readBit_classicalRun_swapCodes hout_pos hout_lt]
  set X1 := classicalRun (eqMatchCodes (bBase n m p) (eBase n m p R) (2 * R)) X
  obtain ⟨hE1, hE2⟩ := readBit_classicalRun_eqMatchCodes (W := strongWidth n m p R)
    (bPos := bBase n m p) (ePos := eBase n m p R) (K := 2 * R)
    (by unfold eBase; omega) (by unfold strongWidth counterBase eBase; omega) X
    (fun t ht => hzero _ (by omega))
  have hX1_ge : ∀ q, counterBase n m p R ≤ q → readBit X1 q = false := fun q hq => by
    rw [hE2 q (Or.inr (by unfold counterBase at hq; omega)),
      hzero q (by unfold counterBase at hq; omega)]
  obtain ⟨_, hCnt⟩ := Counter.readBit_classicalRun_codes
    (N := strongWidth n m p R) (base := counterBase n m p R) (T := R + 1) (k := 2 * R)
    (src := fun s => eBase n m p R + s)
    (fun s hs => by unfold counterBase; omega) (by unfold strongWidth; omega) X1 hX1_ge
  rw [outWire, hCnt R (by omega), decide_eq_true_iff]
  have hcnt_eq : Counter.count X1 (fun s => eBase n m p R + s) (2 * R) =
      (univ.filter fun j : Fin (2 * R) =>
        stepMatchBit (fun i : Fin (2 * R) => readBit X (bBase n m p + i.1)) j = true).card := by
    unfold Counter.count
    refine Finset.card_bij (fun s hs => ⟨s, Finset.mem_range.mp (Finset.mem_filter.mp hs).1⟩)
      (fun s hs => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun j hj => ?_)
    · rw [Finset.mem_filter] at hs ⊢
      have hs_lt := Finset.mem_range.mp hs.1
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [X1, hE1 s hs_lt] using hs.2
    · rw [Finset.mem_filter] at hj
      refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, ?_⟩, Fin.ext rfl⟩
      simpa [X1, hE1 j.1 j.2] using hj.2
  rw [hcnt_eq]


end CircuitConstruction

end MarriottWatrous

end Papers.arxiv_2504_19470
