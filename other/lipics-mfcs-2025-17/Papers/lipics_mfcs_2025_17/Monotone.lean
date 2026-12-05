module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, and Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity Under Uncertainty", lipics-mfcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_17.QuantumCombinators
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Probability.IID
public import CslibFrontier.Foundations.Data.BitString.Weight

/-!
# Monotone Functions (Lemma 4), `mMUX` (Definition 5), and Quantum Query Combinators

This module establishes:
- **General lower bounds** (for every Boolean function `f`):
  `D(f) ≤ D_u(f)`, `R_ε(f) ≤ R_{u, ε}(f)`, and `Q_ε(f) ≤ 2 · Q_{u, ε}(f)`.
- **Quantum qutrit-oracle combinators** (reused both here and for `MUX_n` in `Mux.lean`):
  1. `exists_sim_phaseStep_by_valueStepZMod3`: exact `2 * T`-query qutrit simulation of any
     `T`-query Boolean phase-oracle algorithm evaluated on `i ↦ pred (x i)` for any
     `pred : Value → Bool`.
  2. `exists_seq_value`: sequential tensor-product composition of two value-query algorithms
     in `T₁ + T₂` queries with exact product output distribution.
  3. `exists_repeat_value`: `k`-fold independent sequential repetition of a value-query algorithm
     in `k * T` queries with exact `PMF.iid` output distribution, yielding strict-majority error
     amplification from `1 / 3` to `(8 / 9)^16 ≤ 1 / 6` in `32 * T` queries.
- **Lemma 4 (Monotone functions)**: for every monotone Boolean function `f`,
  `D_u(f) ≤ 2 · D(f)`, `R_{u, 1/3}(f) ≤ 64 · R_{1/3}(f)`, and
  `Q_{u, 1/3}(f) ≤ 128 · Q_{1/3}(f)` (hence `D_u = Θ(D)`, `R_u = Θ(R)`, `Q_u = Θ(Q)`).
- **Definition 5 (`mMUX`)**: Wegener's monotone multiplexer on `2 k + C(2 k, k)` variables,
  proved monotone with `D(mMUX k) = 2 k + 1` and `D_u(mMUX k) ≤ 2 (2 k + 1)`.
- **Non-monotone `O(log N)` witness (`flippedMMUX`)**: negating the first selector bit of
  `mMUX k` yields a non-monotone, non-degenerate function with `D_u(flippedMMUX k) ≤ 2 (2 k + 1)`.
-/

open scoped NNReal

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene Cslib.Probability

public section

/-! ### General Lower Bounds: `D ≤ D_u`, `R_ε ≤ R_{u, ε}`, `Q_ε ≤ 2 · Q_{u, ε}` -/

/-- Project a Kleene value to `Bool` (`true ↦ true`, `false / unknown ↦ false`). -/
@[expose] def valueToBool : Value → Bool
  | .true => true
  | _ => false

@[simp] theorem valueToBool_ofBool (b : Bool) : valueToBool (Value.ofBool b) = b := by
  cases b <;> rfl

/-- Restrict a ternary decision tree to Boolean inputs via `toBinary` and `valueToBool`. -/
@[expose] def ternaryToBoolTree {ι : Type*} (t : TernaryTree ι Value) : DecisionTree ι Bool :=
  (t.toBinary .false).map valueToBool

theorem eval_ternaryToBoolTree {ι : Type*} (t : TernaryTree ι Value) (x : ι → Bool) :
    (ternaryToBoolTree t).eval x = valueToBool (t.eval (Value.ofBool ∘ x)) := by
  simp [ternaryToBoolTree, DecisionTree.eval_map, TernaryTree.eval_toBinary]

theorem depth_ternaryToBoolTree_le {ι : Type*} (t : TernaryTree ι Value) :
    (ternaryToBoolTree t).depth ≤ t.depth := by
  simpa [ternaryToBoolTree] using t.depth_toBinary_le .false

/-- General deterministic lower bound: `D(f) ≤ D_u(f)` for every Boolean function `f`. -/
theorem complexity_le_complexityU {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    DecisionTree.complexity f ≤ complexityU f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexityU f
  refine (DecisionTree.complexity_le_depth (t := ternaryToBoolTree t) fun x => ?_).trans
    ((depth_ternaryToBoolTree_le t).trans_eq hd)
  rw [eval_ternaryToBoolTree, ht (Value.ofBool ∘ x), hfExt_ofBool, valueToBool_ofBool]

/-- General randomized lower bound: `R_ε(f) ≤ R_{u, ε}(f)` for every Boolean function `f`. -/
theorem randomizedComplexity_le_randomizedComplexityU {ι : Type*} [Finite ι] (ε : ℝ≥0)
    (f : (ι → Bool) → Bool) :
    QueryComplexity.randomizedComplexity ε f ≤ randomizedComplexityU ε f := by
  obtain ⟨μ, hμ, hd⟩ := exists_computes_depth_eq_randomizedComplexityU ε f
  let μ' : RandomizedDecisionTree ι Bool := Convexity.StdSimplex.map ternaryToBoolTree μ
  have hcomp : μ'.Computes ε f := fun x => by
    have herr : μ'.errorProb f x ≤ μ.errorProb (hfExt f) (Value.ofBool ∘ x) := by
      rw [RandomizedTernaryTree.errorProb_eq_stdSimplex]
      refine Convexity.StdSimplex.errorProb_map_le
        (Acc := fun t : TernaryTree ι Value => t.eval (Value.ofBool ∘ x) =
          hfExt f (Value.ofBool ∘ x))
        (Acc' := fun tb : DecisionTree ι Bool => tb.eval x = f x) ternaryToBoolTree μ fun t ht => ?_
      rw [eval_ternaryToBoolTree, ht, hfExt_ofBool, valueToBool_ofBool]
    exact herr.trans (hμ (Value.ofBool ∘ x))
  have hdepth : μ'.depth ≤ μ.depth := by
    have hle := Convexity.StdSimplex.maxCost_map_le TernaryTree.depth DecisionTree.depth
      ternaryToBoolTree μ (d := 0) (fun t => by simpa using depth_ternaryToBoolTree_le t)
    rw [RandomizedTernaryTree.depth_eq_maxCost]
    simpa [RandomizedDecisionTree.depth] using hle
  exact (QueryComplexity.randomizedComplexity_le_depth hcomp).trans (hdepth.trans_eq hd)

/-- General quantum lower bound: `Q_ε(f) ≤ 2 · Q_{u, ε}(f)` for every Boolean function `f`
(since `Quantum.exists_sim_value` simulates any two-valued restriction of a qutrit oracle by
two Boolean phase queries per qutrit query). -/
theorem quantumComplexity_le_two_mul_quantumComplexityU {ι : Type*} [Fintype ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → Bool) → Bool) :
    quantumComplexity ε f ≤ 2 * quantumComplexityU ε f := by
  classical
  obtain ⟨m, U, ψ₀, out, hψ₀, hcorr⟩ := exists_computesQuantumU_eq hε f
  let T := quantumComplexityU ε f
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨Vsim, φ₀, hφ₀, hsim⟩ :=
    Quantum.exists_sim_value e valueStepZMod3 Value.false Value.true U ψ₀ T
  let eState : (ι × Bool × (ZMod 3 × Fin m)) ≃
      (Fin (Fintype.card ι) × Bool × (ZMod 3 × Fin m)) :=
    Equiv.prodCongr e (Equiv.refl (Bool × (ZMod 3 × Fin m)))
  let iso : Quantum.ValueState ι Bool (ZMod 3 × Fin m) ≃ₗᵢ[ℂ]
      Quantum.State (Fintype.card ι) (ZMod 3 × Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
  let V' : ℕ → Quantum.ValueState ι Bool (ZMod 3 × Fin m) →ₗᵢ[ℂ]
      Quantum.ValueState ι Bool (ZMod 3 × Fin m) :=
    fun t => iso.symm.toLinearIsometry.comp ((Vsim t).comp iso.toLinearIsometry)
  let φ₀' : Quantum.ValueState ι Bool (ZMod 3 × Fin m) := iso.symm φ₀
  have hφ₀'_norm : ‖φ₀'‖ = 1 := (iso.symm.norm_map φ₀).trans (hφ₀.trans hψ₀)
  have horacle (y : ι → Bool) (φ : Quantum.ValueState ι Bool (ZMod 3 × Fin m)) :
      Quantum.valueOracle Quantum.phaseStep y φ =
        iso.symm (Quantum.valueOracle Quantum.phaseStep (y ∘ e.symm) (iso φ)) := by
    ext ⟨i, b, vw⟩
    have hslice1 : (WithLp.toLp 2 fun b' => (iso φ).ofLp (e i, b', vw)) =
        WithLp.toLp 2 fun b' => φ.ofLp (i, b', vw) := by
      ext b'
      change φ.ofLp (eState.symm (e i, b', vw)) = φ.ofLp (i, b', vw)
      simp [eState]
    have hiso_symm : ∀ (ψ : Quantum.State (Fintype.card ι) (ZMod 3 × Fin m)) q,
        (iso.symm ψ).ofLp q = ψ.ofLp (eState q) := fun ψ q => by
      have h := congrArg (fun f => f.ofLp (eState q)) (iso.apply_symm_apply ψ)
      simp [iso, eState]
    rw [Quantum.valueOracle_apply, hiso_symm, Quantum.valueOracle_apply]
    have hslice2 : (WithLp.toLp 2 fun b' =>
        (iso φ).ofLp ((eState (i, b, vw)).1, b', (eState (i, b, vw)).2.2)) =
        WithLp.toLp 2 fun b' => φ.ofLp (i, b', vw) := hslice1
    rw [hslice2]
    simp [eState]
  have hrun (y : ι → Bool) (t : ℕ) :
      Quantum.runValue Quantum.phaseStep V' φ₀' y t =
        iso.symm (Quantum.run Vsim φ₀ (y ∘ e.symm) t) := by
    induction t with
    | zero =>
      simp only [Quantum.runValue, Quantum.run, V', φ₀', LinearIsometry.coe_comp,
        Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply]
    | succ t ih =>
      rw [Quantum.runValue, Quantum.run, ih, horacle]
      simp only [V', LinearIsometry.coe_comp, Function.comp_apply,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply,
        Quantum.valueOracle_phaseStep]
  let Acc : Finset (ι × Bool × (ZMod 3 × Fin m)) :=
    Finset.univ.filter fun q => valueToBool (out (q.1, q.2.2.1, q.2.2.2)) = true
  have hbool : ComputesQuantum ε f (2 * T) := by
    refine computesQuantum_of_fintype V' φ₀' hφ₀'_norm Acc fun y => ?_
    let b : Fin (Fintype.card ι) → Bool := y ∘ e.symm
    let x : ι → Value := fun i => if b (e i) then Value.true else Value.false
    have hx : x = Value.ofBool ∘ y := by
      funext i; dsimp [x, b]; simp only [Equiv.symm_apply_apply]; cases y i <;> rfl
    have hcorr_x := hcorr x
    rw [hx, hfExt_ofBool, Quantum.measureOut_eq_ofReal_measureProb] at hcorr_x
    let S : Finset (ι × ZMod 3 × Fin m) :=
      Finset.univ.filter fun p => out p = Value.ofBool (f y)
    have hS_ge : 1 - ε ≤ Quantum.measureProb (Quantum.runValue valueStepZMod3 U ψ₀ x T) S := by
      have hnonneg : 0 ≤ Quantum.measureProb (Quantum.runValue valueStepZMod3 U ψ₀ x T) S :=
        Quantum.measureProb_nonneg _ _
      by_cases h1ε : 1 - ε ≤ 0
      · exact h1ε.trans hnonneg
      · push Not at h1ε
        exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp (by simpa [T, hx, S] using hcorr_x)
    have hprob : Quantum.measureProb (Quantum.run Vsim φ₀ b (2 * T))
        (S.map (Quantum.embedOutcome e)) =
        Quantum.measureProb (Quantum.runValue valueStepZMod3 U ψ₀ x T) S := hsim b S
    have hiso_prob : ∀ A : Finset (ι × Bool × (ZMod 3 × Fin m)),
        Quantum.measureProb (Quantum.runValue Quantum.phaseStep V' φ₀' y (2 * T)) A =
          Quantum.measureProb (Quantum.run Vsim φ₀ b (2 * T)) (A.map eState.toEmbedding) := by
      intro A
      rw [hrun, Quantum.measureProb, Quantum.measureProb, Finset.sum_map]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hq : (iso.symm (Quantum.run Vsim φ₀ b (2 * T))).ofLp q =
          (Quantum.run Vsim φ₀ b (2 * T)).ofLp (eState q) := by simp [iso, eState]
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hq
    have hAcc_le_one :
        Quantum.measureProb (Quantum.runValue Quantum.phaseStep V' φ₀' y (2 * T)) Acc ≤ 1 := by
      have h := Quantum.measureProb_le_measureProb_univ
        (Quantum.runValue Quantum.phaseStep V' φ₀' y (2 * T)) Acc
      rwa [Quantum.measureProb_univ, Quantum.norm_runValue, hφ₀'_norm, one_pow] at h
    have hAcc_nonneg :
        0 ≤ Quantum.measureProb (Quantum.runValue Quantum.phaseStep V' φ₀' y (2 * T)) Acc :=
      Quantum.measureProb_nonneg _ _
    cases hfy : f y
    · -- `f y = false`: `S.map embedOutcome` is disjoint from `Acc.map eState`.
      have hsub : S.map (Quantum.embedOutcome e) ⊆ (Accᶜ).map eState.toEmbedding := by
        intro q hq
        obtain ⟨⟨i, v, w⟩, hp, rfl⟩ := Finset.mem_map.mp hq
        have hout := (Finset.mem_filter.mp hp).2
        rw [hfy, Value.ofBool_false] at hout
        refine Finset.mem_map.mpr ⟨(i, false, v, w), ?_, rfl⟩
        simp [Acc, hout, valueToBool]
      have hcomp_ge : 1 - ε ≤
          Quantum.measureProb (Quantum.runValue Quantum.phaseStep V' φ₀' y (2 * T)) Accᶜ := by
        rw [hiso_prob Accᶜ]
        exact hS_ge.trans (hprob.symm.trans_le (Quantum.measureProb_mono _ hsub))
      have hsum :
          Quantum.measureProb (Quantum.runValue Quantum.phaseStep V' φ₀' y (2 * T)) Acc +
            Quantum.measureProb (Quantum.runValue Quantum.phaseStep V' φ₀' y (2 * T)) Accᶜ = 1 := by
        rw [Quantum.measureProb_compl, Quantum.norm_runValue, hφ₀'_norm, one_pow]
        ring
      rw [BitString.bitVal_false, sub_zero, abs_of_nonneg hAcc_nonneg]
      linarith
    · -- `f y = true`: `S.map embedOutcome ⊆ Acc.map eState`.
      have hsub : S.map (Quantum.embedOutcome e) ⊆ Acc.map eState.toEmbedding := by
        intro q hq
        obtain ⟨⟨i, v, w⟩, hp, rfl⟩ := Finset.mem_map.mp hq
        have hout := (Finset.mem_filter.mp hp).2
        rw [hfy, Value.ofBool_true] at hout
        refine Finset.mem_map.mpr ⟨(i, false, v, w), ?_, rfl⟩
        simp [Acc, hout, valueToBool]
      have hAcc_ge : 1 - ε ≤
          Quantum.measureProb (Quantum.runValue Quantum.phaseStep V' φ₀' y (2 * T)) Acc := by
        rw [hiso_prob Acc]
        exact hS_ge.trans (hprob.symm.trans_le (Quantum.measureProb_mono _ hsub))
      rw [BitString.bitVal_true, abs_le]
      constructor <;> linarith
  exact quantumComplexity_le_of_computes hbool

/-! ### Monotone Characterization and Deterministic Upper Bound (`D_u(f) ≤ 2 · D(f)`) -/

/-- On a monotone Boolean function `f`, the hazard-free extension at `x` is completely determined
by `f` evaluated at the all-`false` and all-`true` resolutions of `x`. -/
theorem hfExt_eq_combineU_of_monotone {ι : Type*} {f : (ι → Bool) → Bool} (hf : Monotone f)
    (x : ι → Value) :
    hfExt f x =
      combineU (Value.ofBool (f (resolveWith false x))) (Value.ofBool (f (resolveWith true x)))
        := by
  have hle_res : ∀ y ∈ resolutions x, resolveWith false x ≤ y ∧ y ≤ resolveWith true x := by
    intro y hy
    constructor <;> intro i <;> cases hxi : x i
    · have := hy i true hxi; rw [resolveWith_apply_true false x hxi, this]
    · have := hy i false hxi; rw [resolveWith_apply_false false x hxi, this]
    · rw [resolveWith_apply_unknown false x hxi]; exact Bool.false_le _
    · have := hy i true hxi; rw [resolveWith_apply_true true x hxi, this]
    · have := hy i false hxi; rw [resolveWith_apply_false true x hxi, this]
    · rw [resolveWith_apply_unknown true x hxi]; exact Bool.le_true _
  have hbot : resolveWith false x ≤ resolveWith true x :=
    (hle_res (resolveWith true x) (resolveWith_mem_resolutions true x)).1
  have hmono_ends : f (resolveWith false x) ≤ f (resolveWith true x) := hf hbot
  cases h0 : f (resolveWith false x) <;> cases h1 : f (resolveWith true x)
  · -- `(false, false)`
    rw [Value.ofBool_false, combineU_self, hfExt_eq_false_iff]
    intro y hy
    have hyle := hf (hle_res y hy).2
    rw [h1] at hyle
    cases hfy : f y
    · rfl
    · rw [hfy] at hyle; exact absurd hyle (by decide)
  · -- `(false, true)`
    rw [Value.ofBool_false, Value.ofBool_true, combineU_false_true, hfExt_eq_unknown_iff]
    exact ⟨⟨resolveWith false x, resolveWith_mem_resolutions false x, h0⟩,
      ⟨resolveWith true x, resolveWith_mem_resolutions true x, h1⟩⟩
  · -- `(true, false)` is impossible by monotonicity
    rw [h0, h1] at hmono_ends
    exact absurd hmono_ends (by decide)
  · -- `(true, true)`
    rw [Value.ofBool_true, combineU_self, hfExt_eq_true_iff]
    intro y hy
    have hley := hf (hle_res y hy).1
    rw [h0] at hley
    cases hfy : f y
    · rw [hfy] at hley; exact absurd hley (by decide)
    · rfl

/-- Simulate a Boolean decision tree `t` on `resolveWith b x` using a ternary decision tree
that redirects every `.unknown` branch to branch `b`. -/
@[expose] def simBoolean {ι β : Type*} (b : Bool) : DecisionTree ι β → TernaryTree ι β
  | .leaf v => .leaf v
  | .node i t₀ t₁ =>
    .node i (simBoolean b t₀) (simBoolean b t₁) (if b then simBoolean b t₁ else simBoolean b t₀)

theorem eval_simBoolean {ι β : Type*} (b : Bool) (t : DecisionTree ι β) (x : ι → Value) :
    (simBoolean b t).eval x = t.eval (resolveWith b x) := by
  induction t with
  | leaf v => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [simBoolean, TernaryTree.eval_node, DecisionTree.eval]
    cases hxi : x i
    · rw [resolveWith_apply_true b x hxi]; simpa using ih₁
    · rw [resolveWith_apply_false b x hxi]; simpa using ih₀
    · rw [resolveWith_apply_unknown b x hxi]
      cases b
      · simpa using ih₀
      · simpa using ih₁

theorem depth_simBoolean {ι β : Type*} (b : Bool) (t : DecisionTree ι β) :
    (simBoolean b t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node _ t₀ t₁ ih₀ ih₁ =>
    cases b
    · dsimp only [simBoolean]
      rw [TernaryTree.depth_node, DecisionTree.depth_node]
      simp only [Bool.false_eq_true, ite_false, ih₀, ih₁]
      omega
    · dsimp only [simBoolean]
      rw [TernaryTree.depth_node, DecisionTree.depth_node]
      simp only [ite_true, ih₀, ih₁]
      omega

/-- **Lemma 4 (Deterministic part)**: for any monotone Boolean function `f`,
`D_u(f) ≤ 2 · D(f)`. -/
theorem complexityU_le_two_mul_complexity_of_monotone {ι : Type*} [Finite ι]
    {f : (ι → Bool) → Bool} (hf : Monotone f) :
    complexityU f ≤ 2 * DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  let T : TernaryTree ι Value :=
    (simBoolean false t).bind fun b₀ =>
      (simBoolean true t).map fun b₁ => combineU (Value.ofBool b₀) (Value.ofBool b₁)
  have hTcomp : T.Computes (hfExt f) := fun x => by
    simp only [T, TernaryTree.eval_bind, TernaryTree.eval_map, eval_simBoolean]
    rw [ht (resolveWith false x), ht (resolveWith true x)]
    exact (hfExt_eq_combineU_of_monotone hf x).symm
  have hTdepth : T.depth ≤ 2 * t.depth := by
    have h1 := TernaryTree.depth_bind_le (simBoolean false t) (fun b₀ =>
      (simBoolean true t).map fun b₁ => combineU (Value.ofBool b₀) (Value.ofBool b₁))
      (d := t.depth) (fun _ => by rw [TernaryTree.depth_map, depth_simBoolean])
    rw [depth_simBoolean] at h1
    change (TernaryTree.bind _ _).depth ≤ 2 * t.depth
    omega
  exact (complexityU_le_depth hTcomp).trans (hTdepth.trans_eq (by rw [hd]))

/-! ### Monotone Randomized Upper Bound (`R_{u, 1/3}(f) ≤ 64 · R_{1/3}(f)`) -/

/-- Run `k` ternary Boolean-output decision trees sequentially and combine their outputs with `g`.
-/
@[expose] def runAllTernary {ι β : Type*} :
    {k : ℕ} → (Fin k → TernaryTree ι Bool) → ((Fin k → Bool) → β) → TernaryTree ι β
  | 0, _, g => .leaf (g Fin.elim0)
  | _ + 1, ts, g =>
    (ts 0).bind fun b => runAllTernary (fun j => ts j.succ) (fun v => g (Fin.cons b v))

theorem eval_runAllTernary {ι β : Type*} :
    ∀ {k : ℕ} (ts : Fin k → TernaryTree ι Bool) (g : (Fin k → Bool) → β) (x : ι → Value),
      (runAllTernary ts g).eval x = g fun i => (ts i).eval x
  | 0, _, g, _ => by
    simp only [runAllTernary, TernaryTree.eval]
    congr 1
    funext i
    exact i.elim0
  | k + 1, ts, g, x => by
    simp only [runAllTernary, TernaryTree.eval_bind, eval_runAllTernary]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

theorem depth_runAllTernary_le {ι β : Type*} :
    ∀ {k d : ℕ} {ts : Fin k → TernaryTree ι Bool} {g : (Fin k → Bool) → β},
      (∀ i, (ts i).depth ≤ d) → (runAllTernary ts g).depth ≤ k * d
  | 0, _, _, _, _ => by simp [runAllTernary]
  | k + 1, d, ts, g, hts => by
    have hsub : ∀ b, (runAllTernary (fun j => ts j.succ) (fun v => g (Fin.cons b v))).depth ≤
        k * d := fun _ => depth_runAllTernary_le (fun j => hts j.succ)
    have h1 := TernaryTree.depth_bind_le (ts 0) _ (d := k * d) hsub
    have h0 := hts 0
    have hmul : (k + 1) * d = d + k * d := by ring
    change (TernaryTree.bind (ts 0) _).depth ≤ (k + 1) * d
    omega

/-- Convert a finitely supported `PMF α` into a `Convexity.StdSimplex ℝ α`. -/
private noncomputable def stdSimplexOfFinitePMF {α : Type*} (p : PMF α) (hfin : p.support.Finite) :
    Convexity.StdSimplex ℝ α := by
  classical
  let s : Finset α := hfin.toFinset
  let w : α →₀ ℝ := Finsupp.onFinset s (fun a => (p a).toReal) fun a ha => by
    have hne : p a ≠ 0 := fun h0 => ha (by simp [h0])
    exact hfin.mem_toFinset.mpr ((PMF.mem_support_iff p a).mpr hne)
  have hw_apply (a : α) : w a = (p a).toReal := rfl
  have hw_nonneg : ∀ a, 0 ≤ w a := fun a => ENNReal.toReal_nonneg
  have hw_sum : w.sum (fun _ r => r) = 1 := by
    have hsupp : w.support ⊆ s := Finsupp.support_onFinset_subset
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl)]
    simp only [hw_apply]
    have htsum : ∑' a, p a = 1 := p.tsum_coe
    have hfin_sum : ∑ a ∈ s, p a = 1 := by
      rw [← htsum]
      exact (tsum_eq_sum fun a ha => by
        by_contra hne
        exact ha (hfin.mem_toFinset.mpr ((PMF.mem_support_iff p a).mpr hne))).symm
    have hne_top : ∀ a ∈ s, p a ≠ ⊤ := fun a _ => PMF.apply_ne_top p a
    rw [← ENNReal.toReal_sum hne_top, hfin_sum, ENNReal.toReal_one]
  exact ⟨w, hw_nonneg, hw_sum⟩

private theorem stdSimplexOfFinitePMF_errorProb {α : Type*} (p : PMF α) (hfin : p.support.Finite)
    (Acc : α → Prop) :
    (stdSimplexOfFinitePMF p hfin).errorProb Acc =
      (p.toOuterMeasure {a | ¬Acc a}).toReal := by
  classical
  rw [Convexity.StdSimplex.errorProb_eq_sum, PMF.toOuterMeasure_apply]
  let s : Finset α := hfin.toFinset
  have hsupp : (stdSimplexOfFinitePMF p hfin).weights.support ⊆ s := fun a ha => by
    rw [Finsupp.mem_support_iff] at ha
    have hne : p a ≠ 0 := fun h0 => ha (by change (p a).toReal = 0; simp [h0])
    exact hfin.mem_toFinset.mpr ((PMF.mem_support_iff p a).mpr hne)
  have htsum : ∑' a, Set.indicator {a | ¬Acc a} p a =
      ∑ a ∈ s, Set.indicator {a | ¬Acc a} p a :=
    tsum_eq_sum fun a ha => by
      have h0 : p a = 0 := by
        by_contra hne
        exact ha (hfin.mem_toFinset.mpr ((PMF.mem_support_iff p a).mpr hne))
      simp [Set.indicator, h0]
  rw [htsum, ENNReal.toReal_sum fun a _ => by
    by_cases h : ¬Acc a <;> simp [Set.indicator, h, PMF.apply_ne_top]]
  rw [Finsupp.sum_of_support_subset (stdSimplexOfFinitePMF p hfin).weights hsupp
    (fun a w => w * if Acc a then 0 else 1) (fun _ _ => zero_mul _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (p a).toReal * (if Acc a then 0 else 1) = (Set.indicator {a | ¬Acc a} p a).toReal
  by_cases h : Acc a <;> simp [Set.indicator, h]

private theorem mem_support_stdSimplexOfFinitePMF {α : Type*} {p : PMF α}
    {hfin : p.support.Finite} {a : α}
    (ha : a ∈ (stdSimplexOfFinitePMF p hfin).weights.support) : a ∈ p.support := by
  rw [Finsupp.mem_support_iff] at ha
  exact (PMF.mem_support_iff p a).mpr fun h0 => ha (by change (p a).toReal = 0; simp [h0])

/-- **Lemma 4 (Randomized part)**: for any monotone Boolean function `f`,
`R_{u, 1/3}(f) ≤ 64 · R_{1/3}(f)` (32-copy strict majority amplification of both `resolveWith false`
and `resolveWith true`, giving `(8 / 9)^16 + (8 / 9)^16 ≤ 1 / 6 + 1 / 6 = 1 / 3`). -/
theorem randomizedComplexityU_le_mul_randomizedComplexity_of_monotone {ι : Type*} [Finite ι]
    {f : (ι → Bool) → Bool} (hf : Monotone f) :
    randomizedComplexityU (1 / 3) f ≤ 64 * QueryComplexity.randomizedComplexity (1 / 3) f := by
  classical
  obtain ⟨μ, hμcomp, hμdepth⟩ :=
    QueryComplexity.exists_computes_depth_eq_randomizedComplexity (ε := 1 / 3) f
  let p : PMF (DecisionTree ι Bool) := PMF.ofStdSimplex μ
  have hp_fin : p.support.Finite := PMF.finite_support_ofStdSimplex μ
  let r : ℕ := 16
  let p_iid : PMF (Fin (2 * r) → DecisionTree ι Bool) := PMF.iid p (2 * r)
  have hiid_fin : p_iid.support.Finite := by
    have hsub : p_iid.support ⊆ Set.pi Set.univ fun _ : Fin (2 * r) => p.support := by
      intro ts hts i _
      have hmem := (PMF.mem_support_piFin_iff (fun _ : Fin (2 * r) => p) ts).mp
        (by simpa [p_iid, PMF.piFin_const] using hts) i
      exact hmem
    exact (Set.Finite.pi fun _ => hp_fin).subset hsub
  let combineTrees : (Fin (2 * r) → DecisionTree ι Bool) → TernaryTree ι Value := fun ts =>
    (runAllTernary (fun i => simBoolean false (ts i)) strictMaj).bind fun b₀ =>
      (runAllTernary (fun i => simBoolean true (ts i)) strictMaj).map fun b₁ =>
        combineU (Value.ofBool b₀) (Value.ofBool b₁)
  let q : PMF (TernaryTree ι Value) := p_iid.map combineTrees
  have hq_fin : q.support.Finite := by
    have hsub : q.support ⊆ combineTrees '' p_iid.support := by
      intro t ht
      obtain ⟨ts, hts, rfl⟩ := (PMF.mem_support_map_iff combineTrees p_iid t).mp ht
      exact ⟨ts, hts, rfl⟩
    exact (hiid_fin.image combineTrees).subset hsub
  let ν : RandomizedTernaryTree ι Value := stdSimplexOfFinitePMF q hq_fin
  have hν_depth : ν.depth ≤ 64 * μ.depth := by
    rw [RandomizedTernaryTree.depth_eq_maxCost, Convexity.StdSimplex.maxCost_le_iff]
    intro T hT
    have hTq : T ∈ q.support := mem_support_stdSimplexOfFinitePMF hT
    obtain ⟨ts, hts, rfl⟩ := (PMF.mem_support_map_iff combineTrees p_iid T).mp hTq
    have hts_depth : ∀ i : Fin (2 * r), (ts i).depth ≤ μ.depth := fun i => by
      have hi_p : ts i ∈ p.support :=
        (PMF.mem_support_piFin_iff (fun _ : Fin (2 * r) => p) ts).mp
          (by simpa [p_iid, PMF.piFin_const] using hts) i
      have hi_μ : ts i ∈ μ.weights.support := by
        rw [Finsupp.mem_support_iff]
        intro h0
        have := (PMF.mem_support_iff p (ts i)).mp hi_p
        simp [p, PMF.ofStdSimplex_apply, h0] at this
      exact Convexity.StdSimplex.le_maxCost hi_μ
    have hd0 : (runAllTernary (fun i => simBoolean false (ts i)) strictMaj).depth ≤
        (2 * r) * μ.depth :=
      depth_runAllTernary_le fun i => by rw [depth_simBoolean]; exact hts_depth i
    have hd1 : (runAllTernary (fun i => simBoolean true (ts i)) strictMaj).depth ≤
        (2 * r) * μ.depth :=
      depth_runAllTernary_le fun i => by rw [depth_simBoolean]; exact hts_depth i
    have hbind := TernaryTree.depth_bind_le
      (runAllTernary (fun i => simBoolean false (ts i)) strictMaj)
      (fun b₀ => (runAllTernary (fun i => simBoolean true (ts i)) strictMaj).map fun b₁ =>
        combineU (Value.ofBool b₀) (Value.ofBool b₁))
      (d := (2 * r) * μ.depth) (fun _ => by rw [TernaryTree.depth_map]; exact hd1)
    change (TernaryTree.bind _ _).depth ≤ 64 * μ.depth
    omega
  have hpiid_ne_top : ∀ S, p_iid.toOuterMeasure S ≠ ⊤ := fun S => by
    have hle : p_iid.toOuterMeasure S ≤ 1 := by
      calc p_iid.toOuterMeasure S ≤ p_iid.toOuterMeasure Set.univ :=
            p_iid.toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by
            rw [PMF.toOuterMeasure_apply, ← p_iid.tsum_coe]
            congr 1; ext a; simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hν_comp : ν.Computes ((1 / 3 : ℝ≥0) : ℝ) (hfExt f) := by
    intro x
    rw [RandomizedTernaryTree.errorProb_eq_stdSimplex, stdSimplexOfFinitePMF_errorProb]
    have hbranch : ∀ b : Bool,
        (p_iid.toOuterMeasure {ts | strictMaj (fun i => (ts i).eval (resolveWith b x)) ≠
          f (resolveWith b x)}).toReal ≤ (8 / 9 : ℝ) ^ r := by
      intro b
      let errBit : DecisionTree ι Bool → Bool :=
        fun t => decide (t.eval (resolveWith b x) ≠ f (resolveWith b x))
      have herr_le : ((p.map errBit) true).toReal ≤ (1 / 3 : ℝ) := by
        have hpre : errBit ⁻¹' {true} =
            {t : DecisionTree ι Bool | ¬(t.eval (resolveWith b x) = f (resolveWith b x))} := by
          ext t; simp [errBit]
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hpre,
          PMF.toOuterMeasure_toReal_ofStdSimplex_setOf]
        simpa [RandomizedDecisionTree.errorProb] using hμcomp (resolveWith b x)
      have htail := PMF.iid_card_ge_le (q := p.map errBit) herr_le (by norm_num) r
      rw [show (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 by norm_num] at htail
      refine le_trans ?_ htail
      rw [PMF.iid_map, PMF.toOuterMeasure_map_apply]
      refine ENNReal.toReal_mono (hpiid_ne_top _) (p_iid.toOuterMeasure.mono fun ts hts => ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hts ⊢
      simpa [errBit] using card_ne_ge_of_strictMaj_ne hts
    have hsub : combineTrees ⁻¹' {T | ¬T.eval x = hfExt f x} ⊆
        {ts | strictMaj (fun i => (ts i).eval (resolveWith false x)) ≠ f (resolveWith false x)} ∪
        {ts | strictMaj (fun i => (ts i).eval (resolveWith true x)) ≠ f (resolveWith true x)} := by
      intro ts hts
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, combineTrees, TernaryTree.eval_bind,
        TernaryTree.eval_map, eval_runAllTernary, eval_simBoolean] at hts
      rw [hfExt_eq_combineU_of_monotone hf x] at hts
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
      exact hts (by rw [hnot.1, hnot.2])
    have hq_map : q.toOuterMeasure {T | ¬T.eval x = hfExt f x} =
        p_iid.toOuterMeasure (combineTrees ⁻¹' {T | ¬T.eval x = hfExt f x}) :=
      PMF.toOuterMeasure_map_apply combineTrees p_iid _
    rw [hq_map]
    have hmono : p_iid.toOuterMeasure (combineTrees ⁻¹' {T | ¬T.eval x = hfExt f x}) ≤
        p_iid.toOuterMeasure {ts | strictMaj (fun i => (ts i).eval (resolveWith false x)) ≠
          f (resolveWith false x)} +
        p_iid.toOuterMeasure {ts | strictMaj (fun i => (ts i).eval (resolveWith true x)) ≠
          f (resolveWith true x)} :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
    have htoReal : (p_iid.toOuterMeasure (combineTrees ⁻¹' {T | ¬T.eval x = hfExt f x})).toReal ≤
        (p_iid.toOuterMeasure {ts | strictMaj (fun i => (ts i).eval (resolveWith false x)) ≠
          f (resolveWith false x)}).toReal +
        (p_iid.toOuterMeasure {ts | strictMaj (fun i => (ts i).eval (resolveWith true x)) ≠
          f (resolveWith true x)}).toReal := by
      rw [← ENNReal.toReal_add (hpiid_ne_top _) (hpiid_ne_top _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpiid_ne_top _, hpiid_ne_top _⟩) hmono
    have hnum : (8 / 9 : ℝ) ^ r ≤ 1 / 6 := by
      dsimp only [r]
      norm_num
    have hthird : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
    linarith [hbranch false, hbranch true]
  exact (randomizedComplexityU_le_depth hν_comp).trans (hν_depth.trans_eq (by rw [hμdepth]))


/-- **Lemma 4 (Quantum part)**: for any monotone Boolean function `f`,
`Q_{u, 1/3}(f) ≤ 128 · Q_{1/3}(f)` (simulating `resolveWith false` and `resolveWith true` with
2 qutrit queries per Boolean phase query, amplifying each by 32 repetitions to error
`(8 / 9)^16 ≤ 1 / 6`, and composing them sequentially for total error `≤ 1 / 3`). -/
theorem quantumComplexityU_le_mul_quantumComplexity_of_monotone {ι : Type*} [Fintype ι]
    [Nonempty ι] {f : (ι → Bool) → Bool} (hf : Monotone f) :
    quantumComplexityU (1 / 3) f ≤ 128 * quantumComplexity (1 / 3) f := by
  classical
  obtain ⟨m, U, ψ₀, Acc, hψ₀, hcorr⟩ :=
    exists_computesQuantum_eq (ε := 1 / 3) (by norm_num) f
  set T := quantumComplexity (1 / 3) f
  let out : ι × Bool × Fin m → Bool := fun p => decide (p ∈ Acc)
  have hcorr_out : ∀ y : ι → Bool, ENNReal.ofReal (1 - (1 / 3 : ℝ)) ≤
      Quantum.measureOut (Quantum.runValue Quantum.phaseStep U ψ₀ y T)
        (by rw [Quantum.norm_runValue, hψ₀]) out (f y) := by
    intro y
    rw [Quantum.measureOut_eq_ofReal_measureProb]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy := hcorr y
    have hprob_sum : Quantum.measureProb (Quantum.runValue Quantum.phaseStep U ψ₀ y T) Acc +
        Quantum.measureProb (Quantum.runValue Quantum.phaseStep U ψ₀ y T) Accᶜ = 1 := by
      rw [Quantum.measureProb_compl, Quantum.norm_runValue, hψ₀, one_pow]
      ring
    cases hfy : f y
    · have hfilt : (Finset.univ.filter fun p => out p = false) = Accᶜ := by
        ext p; simp [out]
      rw [hfilt]
      rw [hfy, BitString.bitVal_false, sub_zero, abs_le] at hy
      linarith
    · have hfilt : (Finset.univ.filter fun p => out p = true) = Acc := by
        ext p; simp [out]
      rw [hfilt]
      rw [hfy, BitString.bitVal_true, abs_le] at hy
      linarith
  -- Build 64*T-query amplified qutrit simulations for `b = false` and `b = true`.
  have hsim : ∀ b : Bool, ∃ (mb : ℕ)
      (Ub : ℕ → Quantum.ValueState ι (ZMod 3) (Fin mb) →ₗᵢ[ℂ]
        Quantum.ValueState ι (ZMod 3) (Fin mb))
      (ψb : Quantum.ValueState ι (ZMod 3) (Fin mb)) (outb : ι × ZMod 3 × Fin mb → Bool)
      (hψb : ‖ψb‖ = 1),
      ∀ x, ENNReal.ofReal (1 - (1 / 6 : ℝ)) ≤
        Quantum.measureOut (Quantum.runValue valueStepZMod3 Ub ψb x (64 * T))
          (by rw [Quantum.norm_runValue, hψb]) outb (f (resolveWith b x)) := by
    intro b
    let pred : ι → Value → Bool := fun _ v =>
      match v with
      | .false => false
      | .true => true
      | .unknown => b
    have hpred (x : ι → Value) : (fun i => pred i (x i)) = resolveWith b x := by
      funext i
      cases hxi : x i
      · exact (resolveWith_apply_true b x hxi).symm
      · exact (resolveWith_apply_false b x hxi).symm
      · exact (resolveWith_apply_unknown b x hxi).symm
    obtain ⟨U', ψ₀', hψ₀', hamp⟩ := exists_sim_phaseStep_by_valueStepZMod3 pred U ψ₀ T
    have hψ₀'_norm : ‖ψ₀'‖ = 1 := hψ₀'.trans hψ₀
    let out' : ι × ZMod 3 × (Bool × Fin m) → Bool := fun (i, _, c, w) => out (i, c, w)
    have hcorr' : ∀ x, ENNReal.ofReal (1 - (1 / 3 : ℝ)) ≤
        Quantum.measureOut (Quantum.runValue valueStepZMod3 U' ψ₀' x (2 * T))
          (by rw [Quantum.norm_runValue, hψ₀'_norm]) out' (f (resolveWith b x)) := by
      intro x
      have heq : Quantum.measureOut (Quantum.runValue valueStepZMod3 U' ψ₀' x (2 * T))
            (by rw [Quantum.norm_runValue, hψ₀'_norm]) out' (f (resolveWith b x)) =
          Quantum.measureOut (Quantum.runValue Quantum.phaseStep U ψ₀ (resolveWith b x) T)
            (by rw [Quantum.norm_runValue, hψ₀]) out (f (resolveWith b x)) := by
        rw [Quantum.measureOut_eq_ofReal_measureProb, Quantum.measureOut_eq_ofReal_measureProb]
        congr 1
        simp only [Quantum.measureProb, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (0 : ZMod 3)]
        · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
          simp only [hamp x i 0 c w, ite_true, hpred x]
          rfl
        · intro v _ hv
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
          simp only [hamp x i v c w, hv, ite_false, norm_zero, zero_pow two_ne_zero, ite_self]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [heq]
      exact hcorr_out (resolveWith b x)
    obtain ⟨mr, Ur, ψr, outr, hψr, hamp16⟩ :=
      exists_amplify_value_bool valueStepZMod3 U' ψ₀' hψ₀'_norm (2 * T) out'
        (fun x => f (resolveWith b x)) hcorr' 16
    refine ⟨mr, Ur, ψr, outr, hψr, fun x => ?_⟩
    have hmul : 64 * T = (2 * 16) * (2 * T) := by ring
    have hnum : (1 - (1 / 6 : ℝ)) ≤ 1 - (8 / 9 : ℝ) ^ 16 := by norm_num
    refine (ENNReal.ofReal_le_ofReal hnum).trans ?_
    simpa only [hmul] using hamp16 x
  obtain ⟨m0, U0, ψ0, out0, hψ0, hcorr0⟩ := hsim false
  obtain ⟨m1, U1, ψ1, out1, hψ1, hcorr1⟩ := hsim true
  obtain ⟨Ucomb, ψcomb, hnorm_comb, hamp_comb⟩ :=
    exists_seq_value valueStepZMod3 U0 ψ0 (64 * T) U1 ψ1 (64 * T)
  have hψcomb : ‖ψcomb‖ = 1 := by rw [hnorm_comb, hψ0, hψ1, one_mul]
  have hcompU : ComputesQuantumU (1 / 3) f (128 * T) := by
    refine computesQuantumU_of_fintype Ucomb ψcomb hψcomb
      (fun q => combineU (Value.ofBool (out0 (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1)))
        (Value.ofBool (out1 (q.1, q.2.1, q.2.2.2.1)))) fun x => ?_
    have h128 : 128 * T = 64 * T + 64 * T := by ring
    rw [Quantum.measureOut_eq_ofReal_measureProb]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h128, hfExt_eq_combineU_of_monotone hf x]
    let S₀ := Finset.univ.filter fun p => out0 p = f (resolveWith false x)
    let S₁ := Finset.univ.filter fun p => out1 p = f (resolveWith true x)
    have hsub : (Finset.univ.filter fun q : ι × ZMod 3 × (Fin m0 × Fin m1 × (ι × ZMod 3)) =>
        (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1) ∈ S₀ ∧ (q.1, q.2.1, q.2.2.2.1) ∈ S₁) ⊆
        Finset.univ.filter fun q =>
          combineU (Value.ofBool (out0 (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1)))
            (Value.ofBool (out1 (q.1, q.2.1, q.2.2.2.1))) =
            combineU (Value.ofBool (f (resolveWith false x)))
              (Value.ofBool (f (resolveWith true x))) := by
      intro q hq
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hprod_meas := measureProb_seq_value _ _ _ (hamp_comb x) S₀ S₁
    have hmono := Quantum.measureProb_mono
      (Quantum.runValue valueStepZMod3 Ucomb ψcomb x (64 * T + 64 * T)) hsub
    have hp0 : 1 - (1 / 6 : ℝ) ≤
        Quantum.measureProb (Quantum.runValue valueStepZMod3 U0 ψ0 x (64 * T)) S₀ := by
      have h := hcorr0 x
      rw [Quantum.measureOut_eq_ofReal_measureProb] at h
      exact (ENNReal.ofReal_le_ofReal_iff (Quantum.measureProb_nonneg _ _)).mp h
    have hp1 : 1 - (1 / 6 : ℝ) ≤
        Quantum.measureProb (Quantum.runValue valueStepZMod3 U1 ψ1 x (64 * T)) S₁ := by
      have h := hcorr1 x
      rw [Quantum.measureOut_eq_ofReal_measureProb] at h
      exact (ENNReal.ofReal_le_ofReal_iff (Quantum.measureProb_nonneg _ _)).mp h
    have hprod_ge : 1 - (1 / 3 : ℝ) ≤
        Quantum.measureProb (Quantum.runValue valueStepZMod3 U0 ψ0 x (64 * T)) S₀ *
          Quantum.measureProb (Quantum.runValue valueStepZMod3 U1 ψ1 x (64 * T)) S₁ := by
      nlinarith
    exact hprod_ge.trans (hprod_meas.symm.trans_le hmono)
  exact quantumComplexityU_le_of_computes hcompU

/-- **Lemma 4 (Complete Statement for Monotone Boolean Functions)**:
for any monotone Boolean function `f` on a finite nonempty domain `ι`:
- `D(f) ≤ D_u(f) ≤ 2 · D(f)`,
- `R_{1/3}(f) ≤ R_{u, 1/3}(f) ≤ 64 · R_{1/3}(f)`,
- `Q_{1/3}(f) ≤ 2 · Q_{u, 1/3}(f)` and `Q_{u, 1/3}(f) ≤ 128 · Q_{1/3}(f)`. -/
theorem lemma_4_monotone {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : (ι → Bool) → Bool} (hf : Monotone f) :
    (DecisionTree.complexity f ≤ complexityU f ∧ complexityU f ≤ 2 * DecisionTree.complexity f) ∧
    (QueryComplexity.randomizedComplexity (1 / 3) f ≤ randomizedComplexityU (1 / 3) f ∧
      randomizedComplexityU (1 / 3) f ≤ 64 * QueryComplexity.randomizedComplexity (1 / 3) f) ∧
    (quantumComplexity (1 / 3) f ≤ 2 * quantumComplexityU (1 / 3) f ∧
      quantumComplexityU (1 / 3) f ≤ 128 * quantumComplexity (1 / 3) f) :=
  ⟨⟨complexity_le_complexityU f, complexityU_le_two_mul_complexity_of_monotone hf⟩,
   ⟨randomizedComplexity_le_randomizedComplexityU (1 / 3) f,
    randomizedComplexityU_le_mul_randomizedComplexity_of_monotone hf⟩,
   ⟨quantumComplexity_le_two_mul_quantumComplexityU (by norm_num) f,
    quantumComplexityU_le_mul_quantumComplexity_of_monotone hf⟩⟩

/-! ### Definition 5 (`mMUX`) and Non-Monotone `O(log N)` Witness (`flippedMMUX`) -/

/-- Index type for the `C(2 k, k)` data bits of Wegener's monotone multiplexer `mMUX_{2k}`. -/
abbrev HalfWeight (k : ℕ) : Type := {w : BitString (2 * k) // BitString.weight w = k}

/-- **Definition 5 (`mMUX_{2k}`, Wegener 1985)**: monotone Boolean function on
`2 k + C(2 k, k)` variables whose first `2 k` bits are selector bits and whose remaining
`C(2 k, k)` bits are indexed by weight-`k` bitstrings. -/
@[expose] def mMUX (k : ℕ) (z : (Fin (2 * k) ⊕ HalfWeight k) → Bool) : Bool :=
  let x : BitString (2 * k) := fun i => z (Sum.inl i)
  if BitString.weight x < k then false
  else if h : BitString.weight x = k then z (Sum.inr ⟨x, h⟩)
  else true

/-- `mMUX k` is monotone for every `k`. -/
theorem monotone_mMUX (k : ℕ) : Monotone (mMUX k) := by
  intro z₁ z₂ hle
  let x₁ : BitString (2 * k) := fun i => z₁ (Sum.inl i)
  let x₂ : BitString (2 * k) := fun i => z₂ (Sum.inl i)
  have hxle : x₁ ≤ x₂ := fun i => hle (Sum.inl i)
  have hwle : BitString.weight x₁ ≤ BitString.weight x₂ := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h12 : x₁ i ≤ x₂ i := hxle i
    rw [hi] at h12
    cases h2 : x₂ i
    · rw [h2] at h12; exact absurd h12 (by decide)
    · rfl
  change (if BitString.weight x₁ < k then false
    else if h : BitString.weight x₁ = k then z₁ (Sum.inr ⟨x₁, h⟩) else true) ≤
    (if BitString.weight x₂ < k then false
    else if h : BitString.weight x₂ = k then z₂ (Sum.inr ⟨x₂, h⟩) else true)
  split_ifs with h1lt h2lt h2eq h1eq h2lt' h2eq' h2lt'' h2eq''
  · exact Bool.false_le _
  · exact Bool.false_le _
  · exact Bool.false_le _
  · omega
  · have hxeq : x₁ = x₂ := by
      have hsub : (Finset.univ.filter fun i => x₁ i = true) ⊆
          (Finset.univ.filter fun i => x₂ i = true) := fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have h12 : x₁ i ≤ x₂ i := hxle i
        rw [hi] at h12
        cases h2 : x₂ i
        · rw [h2] at h12; exact absurd h12 (by decide)
        · rfl
      have hfeq := Finset.eq_of_subset_of_card_le hsub (by
        change BitString.weight x₂ ≤ BitString.weight x₁; omega)
      funext i
      have himem := Finset.ext_iff.mp hfeq i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at himem
      cases h1 : x₁ i <;> cases h2 : x₂ i
      · rfl
      · rw [h1, h2] at himem; exact absurd himem.mpr (by simp)
      · rw [h1, h2] at himem; exact absurd (himem.mp rfl) (by decide)
      · rfl
    have hsubeq : (⟨x₁, h1eq⟩ : HalfWeight k) = ⟨x₂, h2eq'⟩ := Subtype.ext hxeq
    rw [hsubeq]
    exact hle (Sum.inr ⟨x₂, h2eq'⟩)
  · exact Bool.le_true _
  · omega
  · omega
  · exact le_rfl

/-- Boolean decision tree grafting: query a list of coordinates in order and branch via `k`. -/
private def graftBool {ι β : Type*} [DecidableEq ι] :
    List ι → ((ι → Bool) → DecisionTree ι β) → (ι → Bool) → DecisionTree ι β
  | [], k, a => k a
  | i :: l, k, a =>
    .node i (graftBool l k (Function.update a i false))
      (graftBool l k (Function.update a i true))

private theorem eval_graftBool {ι β : Type*} [DecidableEq ι]
    (l : List ι) (k : (ι → Bool) → DecisionTree ι β) (a x : ι → Bool) :
    (graftBool l k a).eval x = (k fun i => if i ∈ l then x i else a i).eval x := by
  induction l generalizing a with
  | nil => simp [graftBool]
  | cons j l ih =>
    dsimp only [graftBool, DecisionTree.eval]
    cases hxj : x j <;> simp only [Bool.cond_false, Bool.cond_true, ih]
    · congr 2
      funext i
      by_cases hi : i ∈ l
      · simp [hi]
      · by_cases hij : i = j
        · subst hij; simp [hi, hxj]
        · simp [hi, hij]
    · congr 2
      funext i
      by_cases hi : i ∈ l
      · simp [hi]
      · by_cases hij : i = j
        · subst hij; simp [hi, hxj]
        · simp [hi, hij]

private theorem depth_graftBool_le {ι β : Type*} [DecidableEq ι]
    (l : List ι) (k : (ι → Bool) → DecisionTree ι β) (a : ι → Bool) {d : ℕ}
    (hk : ∀ b, (k b).depth ≤ d) : (graftBool l k a).depth ≤ l.length + d := by
  induction l generalizing a with
  | nil => simpa [graftBool] using hk a
  | cons j l ih =>
    simp only [graftBool, DecisionTree.depth, List.length_cons]
    have h0 := ih (Function.update a j false)
    have h1 := ih (Function.update a j true)
    omega

/-- **Definition 5 (Exact Boolean Query Complexity of `mMUX`)**:
for every `k > 0`, `D(mMUX k) = 2 * k + 1`. -/
theorem complexity_mMUX (k : ℕ) (hk : 0 < k) :
    DecisionTree.complexity (mMUX k) = 2 * k + 1 := by
  classical
  apply le_antisymm
  · -- Upper bound: query all `2 * k` selector bits, then 1 data bit when weight = `k`.
    let sels : List (Fin (2 * k) ⊕ HalfWeight k) :=
      (List.finRange (2 * k)).map Sum.inl
    let leafTreeOf : BitString (2 * k) →
        DecisionTree (Fin (2 * k) ⊕ HalfWeight k) Bool := fun x =>
      if BitString.weight x < k then .leaf false
      else if h : BitString.weight x = k then
        .node (Sum.inr ⟨x, h⟩) (.leaf false) (.leaf true)
      else .leaf true
    let leafTree : ((Fin (2 * k) ⊕ HalfWeight k) → Bool) →
        DecisionTree (Fin (2 * k) ⊕ HalfWeight k) Bool := fun a =>
      leafTreeOf fun i => a (Sum.inl i)
    let T := graftBool sels leafTree (fun _ => false)
    have hTcomp : T.Computes (mMUX k) := fun z => by
      rw [eval_graftBool]
      dsimp only [leafTree]
      have him : ∀ i : Fin (2 * k),
          (Sum.inl i : Fin (2 * k) ⊕ HalfWeight k) ∈ sels := fun i =>
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      simp only [him, ite_true]
      dsimp only [leafTreeOf, mMUX]
      split_ifs with hlt heq
      · rfl
      · cases hz : z (Sum.inr ⟨fun i => z (Sum.inl i), heq⟩) <;>
          simp [DecisionTree.eval, hz]
      · rfl
    have hTdepth : T.depth ≤ 2 * k + 1 := by
      have hleaf : ∀ a, (leafTree a).depth ≤ 1 := fun a => by
        dsimp only [leafTree, leafTreeOf]
        split_ifs <;> simp [DecisionTree.depth]
      have h := depth_graftBool_le sels leafTree (fun _ => false) hleaf
      simpa [sels] using h
    exact (DecisionTree.complexity_le_depth hTcomp).trans hTdepth
  · -- Lower bound: adversary answers `true` for the first `k` selector queries, `false` for the
    -- next `k` selector queries, and `false` for every data query.
    have hadv : ∀ (t : DecisionTree (Fin (2 * k) ⊕ HalfWeight k) Bool)
        (S : Finset (Fin (2 * k))) (D : Finset (HalfWeight k))
        (a : Fin (2 * k) → Bool),
        (Finset.univ.filter fun i => i ∈ S ∧ a i = true).card = min S.card k →
        (∀ z, (∀ i ∈ S, z (Sum.inl i) = a i) → (∀ w ∈ D, z (Sum.inr w) = false) →
          t.eval z = mMUX k z) →
        2 * k + 1 ≤ S.card + D.card + t.depth := by
      intro t
      induction t with
      | leaf b =>
        intro S D a hones hcomp
        simp only [DecisionTree.depth, add_zero]
        by_cases hSfull : S.card < 2 * k
        · -- Fewer than `2 * k` selectors queried: exhibit two consistent inputs with outputs
          -- `false` and `true`.
          exfalso
          let zFalse : (Fin (2 * k) ⊕ HalfWeight k) → Bool := fun p =>
            match p with
            | Sum.inl i => if i ∈ S then a i else false
            | Sum.inr _ => false
          let zTrue : (Fin (2 * k) ⊕ HalfWeight k) → Bool := fun p =>
            match p with
            | Sum.inl i => if i ∈ S then a i else true
            | Sum.inr _ => false
          have hwf : BitString.weight (fun i => zFalse (Sum.inl i)) = min S.card k := by
            have hfilt : (Finset.univ.filter fun i : Fin (2 * k) => zFalse (Sum.inl i) = true) =
                (Finset.univ.filter fun i => i ∈ S ∧ a i = true) := by
              ext i
              by_cases hi : i ∈ S <;> simp [zFalse, hi]
            simpa [BitString.weight, hfilt] using hones
          have hmf : mMUX k zFalse = false := by
            dsimp only [mMUX]
            split_ifs with hlt heq
            · rfl
            · rfl
            · omega
          have hwt : k < BitString.weight (fun i => zTrue (Sum.inl i)) := by
            have hsub : (Finset.univ.filter fun i => i ∈ S ∧ a i = true) ∪ (Finset.univ \ S) ⊆
                Finset.univ.filter fun i : Fin (2 * k) => zTrue (Sum.inl i) = true := by
              intro i hi
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_sdiff] at hi ⊢
              rcases hi with ⟨hiS, hai⟩ | hiNotS
              · simp [zTrue, hiS, hai]
              · simp [zTrue, hiNotS]
            have hdisj : Disjoint (Finset.univ.filter fun i => i ∈ S ∧ a i = true)
                (Finset.univ \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mp h1).2.1
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj, hones,
              Finset.card_sdiff, Finset.inter_univ,
              Finset.card_univ, Fintype.card_fin] at hcard
            change _ ≤ BitString.weight _ at hcard
            omega
          have hmt : mMUX k zTrue = true := by
            dsimp only [mMUX]
            have h1 : ¬(BitString.weight (fun i => zTrue (Sum.inl i)) < k) := by omega
            have h2 : BitString.weight (fun i => zTrue (Sum.inl i)) ≠ k := by omega
            simp [h1, h2]
          have e1 := hcomp zFalse (fun i hi => by simp [zFalse, hi]) (fun _ _ => rfl)
          have e2 := hcomp zTrue (fun i hi => by simp [zTrue, hi]) (fun _ _ => rfl)
          simp only [DecisionTree.eval, hmf, hmt] at e1 e2
          rw [e1] at e2
          exact Bool.false_ne_true e2
        · -- All `2 * k` selectors queried: `S = univ`, `a` has weight `k`, so `w = ⟨a, _⟩` must
          -- already be in `D` (otherwise flipping `z (Sum.inr w)` changes `mMUX k z`).
          have hScard : S.card = 2 * k := le_antisymm
            ((Finset.card_le_univ S).trans_eq (Fintype.card_fin (2 * k))) (by omega)
          have hSuniv : S = Finset.univ :=
            Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hScard)
          have hwa : BitString.weight a = k := by
            have hfilt : (Finset.univ.filter fun i => a i = true) =
                (Finset.univ.filter fun i => i ∈ S ∧ a i = true) := by
              ext i; simp [hSuniv]
            rw [BitString.weight, hfilt, hones, hScard]
            omega
          let w : HalfWeight k := ⟨a, hwa⟩
          have hwD : w ∈ D := by
            by_contra hnotD
            let z0 : (Fin (2 * k) ⊕ HalfWeight k) → Bool := fun p =>
              match p with | Sum.inl i => a i | Sum.inr _ => false
            let z1 : (Fin (2 * k) ⊕ HalfWeight k) → Bool := fun p =>
              match p with | Sum.inl i => a i | Sum.inr u => decide (u = w)
            have e0 := hcomp z0 (fun _ _ => rfl) (fun _ _ => rfl)
            have e1 := hcomp z1 (fun _ _ => rfl) (fun u hu => by
              have hne : u ≠ w := fun h => hnotD (h ▸ hu)
              simp [z1, hne])
            have hm0 : mMUX k z0 = false := by
              dsimp only [mMUX, z0]
              simp [hwa]
            have hm1 : mMUX k z1 = true := by
              dsimp only [mMUX, z1]
              have : (⟨a, hwa⟩ : HalfWeight k) = w := rfl
              simp [hwa, this]
            simp only [DecisionTree.eval, hm0, hm1] at e0 e1
            rw [e0] at e1
            exact Bool.false_ne_true e1
          have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨w, hwD⟩
          omega
      | node p t₀ t₁ ih₀ ih₁ =>
        intro S D a hones hcomp
        cases p with
        | inl i =>
          by_cases hiS : i ∈ S
          · -- Already queried selector: follow branch `a i`.
            cases hai : a i
            · have hsub := ih₀ S D a hones fun z hS hD => by
                have hzi : z (Sum.inl i) = false := (hS i hiS).trans hai
                simpa [DecisionTree.eval, hzi] using hcomp z hS hD
              simp only [DecisionTree.depth]
              omega
            · have hsub := ih₁ S D a hones fun z hS hD => by
                have hzi : z (Sum.inl i) = true := (hS i hiS).trans hai
                simpa [DecisionTree.eval, hzi] using hcomp z hS hD
              simp only [DecisionTree.depth]
              omega
          · -- New selector: answer `true` if `S.card < k`, else `false`.
            let S' := insert i S
            by_cases hlt : S.card < k
            · let a' := Function.update a i true
              have hones' : (Finset.univ.filter fun j => j ∈ S' ∧ a' j = true).card =
                  min S'.card k := by
                have hfilt : (Finset.univ.filter fun j => j ∈ S' ∧ a' j = true) =
                    insert i (Finset.univ.filter fun j => j ∈ S ∧ a j = true) := by
                  ext j
                  by_cases hji : j = i
                  · subst hji; simp [S', a']
                  · simp [S', a', hji]
                rw [hfilt, Finset.card_insert_of_notMem (by simp [hiS]), hones,
                  Finset.card_insert_of_notMem hiS]
                omega
              have hsub := ih₁ S' D a' hones' fun z hS' hD => by
                have hzi : z (Sum.inl i) = true := by
                  simpa [a'] using hS' i (Finset.mem_insert_self i S)
                have hS : ∀ j ∈ S, z (Sum.inl j) = a j := fun j hj => by
                  have hji : j ≠ i := fun h => hiS (h ▸ hj)
                  simpa [a', hji] using hS' j (Finset.mem_insert_of_mem hj)
                simpa [DecisionTree.eval, hzi] using hcomp z hS hD
              rw [Finset.card_insert_of_notMem hiS] at hsub
              simp only [DecisionTree.depth]
              omega
            · let a' := Function.update a i false
              have hones' : (Finset.univ.filter fun j => j ∈ S' ∧ a' j = true).card =
                  min S'.card k := by
                have hfilt : (Finset.univ.filter fun j => j ∈ S' ∧ a' j = true) =
                    (Finset.univ.filter fun j => j ∈ S ∧ a j = true) := by
                  ext j
                  by_cases hji : j = i
                  · subst hji; simp [S', a', hiS]
                  · simp [S', a', hji]
                rw [hfilt, hones, Finset.card_insert_of_notMem hiS]
                omega
              have hsub := ih₀ S' D a' hones' fun z hS' hD => by
                have hzi : z (Sum.inl i) = false := by
                  simpa [a'] using hS' i (Finset.mem_insert_self i S)
                have hS : ∀ j ∈ S, z (Sum.inl j) = a j := fun j hj => by
                  have hji : j ≠ i := fun h => hiS (h ▸ hj)
                  simpa [a', hji] using hS' j (Finset.mem_insert_of_mem hj)
                simpa [DecisionTree.eval, hzi] using hcomp z hS hD
              rw [Finset.card_insert_of_notMem hiS] at hsub
              simp only [DecisionTree.depth]
              omega
        | inr w =>
          by_cases hwD : w ∈ D
          · have hsub := ih₀ S D a hones fun z hS hD => by
              have hzw : z (Sum.inr w) = false := hD w hwD
              simpa [DecisionTree.eval, hzw] using hcomp z hS hD
            simp only [DecisionTree.depth]
            omega
          · let D' := insert w D
            have hsub := ih₀ S D' a hones fun z hS hD' => by
              have hzw : z (Sum.inr w) = false := hD' w (Finset.mem_insert_self w D)
              have hD : ∀ u ∈ D, z (Sum.inr u) = false :=
                fun u hu => hD' u (Finset.mem_insert_of_mem hu)
              simpa [DecisionTree.eval, hzw] using hcomp z hS hD
            rw [Finset.card_insert_of_notMem hwD] at hsub
            simp only [DecisionTree.depth]
            omega
    obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity (mMUX k)
    have h := hadv t ∅ ∅ (fun _ => false) (by simp) (fun z _ _ => ht z)
    rw [Finset.card_empty, Finset.card_empty, hd] at h
    omega

/-- `mMUX k` has logarithmic u-query complexity `D_u(mMUX k) ≤ 2 · (2 k + 1)` on
`2 k + C(2 k, k)` variables. -/
theorem complexityU_mMUX_le (k : ℕ) (hk : 0 < k) :
    complexityU (mMUX k) ≤ 2 * (2 * k + 1) := by
  have h1 := complexityU_le_two_mul_complexity_of_monotone (monotone_mMUX k)
  rw [complexity_mMUX k hk] at h1
  exact h1

/-- **Non-monotone `O(log N)` witness (paper line 121)**: negate the first selector bit of
`mMUX k` (for `k > 0`). -/
@[expose] def flippedMMUX (k : ℕ) (hk : 0 < k)
    (z : (Fin (2 * k) ⊕ HalfWeight k) → Bool) : Bool :=
  mMUX k fun p => if p = Sum.inl ⟨0, by omega⟩ then !z p else z p

/-- Flipping a single variable `i₀` inside a ternary decision tree swaps its `false` and `true`
branches at nodes querying `i₀`. -/
private def flipTernaryVar {ι β : Type*} [DecidableEq ι] (i₀ : ι) :
    TernaryTree ι β → TernaryTree ι β
  | .leaf v => .leaf v
  | .node i t₀ t₁ tᵤ =>
    if i = i₀ then .node i (flipTernaryVar i₀ t₁) (flipTernaryVar i₀ t₀) (flipTernaryVar i₀ tᵤ)
    else .node i (flipTernaryVar i₀ t₀) (flipTernaryVar i₀ t₁) (flipTernaryVar i₀ tᵤ)

private theorem eval_flipTernaryVar {ι β : Type*} [DecidableEq ι] (i₀ : ι)
    (t : TernaryTree ι β) (x : ι → Value) :
    (flipTernaryVar i₀ t).eval x =
      t.eval (fun i => if i = i₀ then (x i)ᶜ else x i) := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    dsimp only [flipTernaryVar]
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true, TernaryTree.eval_node]
      cases x i <;> simp [ih₀, ih₁, ihᵤ]
    · simp only [hi, ite_false, TernaryTree.eval_node]
      cases x i <;> simp [ih₀, ih₁, ihᵤ]

private theorem depth_flipTernaryVar {ι β : Type*} [DecidableEq ι] (i₀ : ι)
    (t : TernaryTree ι β) : (flipTernaryVar i₀ t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    dsimp only [flipTernaryVar]
    by_cases hi : i = i₀
    · simp only [hi, ite_true, TernaryTree.depth_node, ih₀, ih₁, ihᵤ]
      omega
    · simp only [hi, ite_false, TernaryTree.depth_node, ih₀, ih₁, ihᵤ]

/-- `flippedMMUX k` is non-monotone yet still satisfies `D_u(flippedMMUX k) ≤ 2 · (2 k + 1)`
(witnessing the paper's line-121 remark that non-monotone functions can also have `O(log N)`
u-query complexity). -/
theorem flippedMMUX_not_monotone_and_complexityU_le (k : ℕ) (hk : 0 < k) :
    ¬ Monotone (flippedMMUX k hk) ∧ complexityU (flippedMMUX k hk) ≤ 2 * (2 * k + 1) := by
  classical
  let i₀ : Fin (2 * k) := ⟨0, by omega⟩
  constructor
  · intro hmono
    let z₁ : (Fin (2 * k) ⊕ HalfWeight k) → Bool := fun p =>
      match p with
      | Sum.inl i => decide (0 < i.1 ∧ i.1 ≤ k)
      | Sum.inr _ => false
    let z₂ : (Fin (2 * k) ⊕ HalfWeight k) → Bool := Function.update z₁ (Sum.inl i₀) true
    have hle : z₁ ≤ z₂ := fun p => by
      by_cases hp : p = Sum.inl i₀
      · subst hp; simp [z₂, z₁, i₀]
      · simp [z₂, hp]
    -- Under `z₁`, flipping `i₀` produces ones at `{0, 1, ..., k}`, weight `k + 1 > k`.
    have hw1 : BitString.weight (fun i =>
        if (Sum.inl i : Fin (2 * k) ⊕ HalfWeight k) = Sum.inl i₀ then !(z₁ (Sum.inl i))
        else z₁ (Sum.inl i)) = k + 1 := by
      have hfilt : (Finset.univ.filter fun i : Fin (2 * k) =>
          (if (Sum.inl i : Fin (2 * k) ⊕ HalfWeight k) = Sum.inl i₀ then !(z₁ (Sum.inl i))
          else z₁ (Sum.inl i)) = true) = Finset.univ.filter fun i : Fin (2 * k) => i.1 ≤ k := by
        ext i
        by_cases h0 : i = i₀
        · subst h0; simp [z₁, i₀]
        · have hne : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hpos : 0 < i.1 := Nat.pos_of_ne_zero hne
          simp [z₁, h0, hpos]
      rw [BitString.weight, hfilt]
      let f1 : Fin (k + 1) → Fin (2 * k) := fun j => ⟨j.1, by omega⟩
      have hf1_inj : Function.Injective f1 := by
        intro a b h
        have hv : (f1 a).1 = (f1 b).1 := congrArg Fin.val h
        dsimp only [f1] at hv
        exact Fin.ext hv
      let e : Fin (k + 1) ↪ Fin (2 * k) := ⟨f1, hf1_inj⟩
      have hmap : (Finset.univ.filter fun i : Fin (2 * k) => i.1 ≤ k) = Finset.univ.map e := by
        ext i
        rw [Finset.mem_filter, Finset.mem_map]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro hi; exact ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩
        · rintro ⟨j, hj⟩; rw [← hj]; change (f1 j).1 ≤ k; dsimp only [f1]; omega
      rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    -- Under `z₂`, flipping `i₀` produces ones at `{1, ..., k}`, weight `k`, and data bits are
    -- all `false`.
    have hw2 : BitString.weight (fun i =>
        if (Sum.inl i : Fin (2 * k) ⊕ HalfWeight k) = Sum.inl i₀ then !(z₂ (Sum.inl i))
        else z₂ (Sum.inl i)) = k := by
      have hfilt : (Finset.univ.filter fun i : Fin (2 * k) =>
          (if (Sum.inl i : Fin (2 * k) ⊕ HalfWeight k) = Sum.inl i₀ then !(z₂ (Sum.inl i))
          else z₂ (Sum.inl i)) = true) =
          Finset.univ.filter fun i : Fin (2 * k) => 0 < i.1 ∧ i.1 ≤ k := by
        ext i
        by_cases h0 : i = i₀
        · subst h0; simp [z₂, i₀]
        · simp [z₂, z₁, h0]
      rw [BitString.weight, hfilt]
      let f2 : Fin k → Fin (2 * k) := fun j => ⟨j.1 + 1, by omega⟩
      have hf2_inj : Function.Injective f2 := by
        intro a b h
        have hv : (f2 a).1 = (f2 b).1 := congrArg Fin.val h
        dsimp only [f2] at hv
        exact Fin.ext (by omega)
      let e : Fin k ↪ Fin (2 * k) := ⟨f2, hf2_inj⟩
      have hmap : (Finset.univ.filter fun i : Fin (2 * k) => 0 < i.1 ∧ i.1 ≤ k) =
          Finset.univ.map e := by
        ext i
        rw [Finset.mem_filter, Finset.mem_map]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
          change (f2 ⟨i.1 - 1, by omega⟩).1 = i.1
          dsimp only [f2]
          omega
        · rintro ⟨j, hj⟩
          rw [← hj]
          change 0 < (f2 j).1 ∧ (f2 j).1 ≤ k
          have hjlt := j.isLt
          dsimp only [f2]
          omega
      rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hf1 : flippedMMUX k hk z₁ = true := by
      dsimp only [flippedMMUX, mMUX]
      have hw1' : BitString.weight (fun i =>
          if (Sum.inl i : Fin (2 * k) ⊕ HalfWeight k) = Sum.inl ⟨0, by omega⟩ then
            !(z₁ (Sum.inl i))
          else z₁ (Sum.inl i)) = k + 1 := hw1
      have h1 : ¬(BitString.weight (fun i =>
          if (Sum.inl i : Fin (2 * k) ⊕ HalfWeight k) = Sum.inl ⟨0, by omega⟩ then
            !(z₁ (Sum.inl i))
          else z₁ (Sum.inl i)) < k) := by rw [hw1']; omega
      have h2 : (BitString.weight (fun i =>
          if (Sum.inl i : Fin (2 * k) ⊕ HalfWeight k) = Sum.inl ⟨0, by omega⟩ then
            !(z₁ (Sum.inl i))
          else z₁ (Sum.inl i))) ≠ k := by rw [hw1']; omega
      simp only [h1, h2, ite_false, dite_false]
    have hf2 : flippedMMUX k hk z₂ = false := by
      dsimp only [flippedMMUX, mMUX]
      have hw2' : BitString.weight (fun i =>
          if (Sum.inl i : Fin (2 * k) ⊕ HalfWeight k) = Sum.inl ⟨0, by omega⟩ then
            !(z₂ (Sum.inl i))
          else z₂ (Sum.inl i)) = k := hw2
      simp only [hw2', lt_irrefl, ite_false, dite_true]
      simp [z₂, z₁]
    have hcomp := hmono hle
    rw [hf1, hf2] at hcomp
    exact absurd hcomp (by decide)
  · obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexityU (mMUX k)
    let p₀ : Fin (2 * k) ⊕ HalfWeight k := Sum.inl i₀
    let t' := flipTernaryVar p₀ t
    have hcomp : t'.Computes (hfExt (flippedMMUX k hk)) := fun x => by
      rw [eval_flipTernaryVar, ht]
      let flipBool : ((Fin (2 * k) ⊕ HalfWeight k) → Bool) →
          ((Fin (2 * k) ⊕ HalfWeight k) → Bool) := fun y q => if q = p₀ then !y q else y q
      let flipVal : ((Fin (2 * k) ⊕ HalfWeight k) → Value) →
          ((Fin (2 * k) ⊕ HalfWeight k) → Value) := fun z q => if q = p₀ then (z q)ᶜ else z q
      have hres : ∀ y, y ∈ resolutions (flipVal x) ↔ flipBool y ∈ resolutions x := by
        intro y
        simp only [mem_resolutions_iff]
        constructor
        · intro hy q b hxp
          by_cases hq : q = p₀
          · have hxp' : x p₀ = Value.ofBool b := hq ▸ hxp
            have h' : flipVal x q = Value.ofBool (!b) := by
              simp only [flipVal, hq, ite_true]
              rw [hxp']; cases b <;> rfl
            have hyp := hy q (!b) h'
            simp only [flipBool, hq, ite_true]
            cases b <;> simp_all
          · simpa [flipBool, hq] using hy q b (by simpa [flipVal, hq] using hxp)
        · intro hy q b hxp
          by_cases hq : q = p₀
          · have hxv : flipVal x p₀ = Value.ofBool b := hq ▸ hxp
            simp only [flipVal, ite_true] at hxv
            have h' : x q = Value.ofBool (!b) := by
              rw [hq]
              cases hxp0 : x p₀ <;> cases b <;> rw [hxp0] at hxv <;> cases hxv <;> rfl
            have hyp := hy q (!b) h'
            simp only [flipBool, hq, ite_true] at hyp
            cases hq' : y q <;> cases b <;> simp_all
          · simpa [flipBool, hq] using hy q b (by simpa [flipVal, hq] using hxp)
      have hflip_inv (y) : flipBool (flipBool y) = y := by
        funext q; by_cases hq : q = p₀ <;> simp [flipBool, hq]
      have hhf : hfExt (mMUX k) (flipVal x) = hfExt (flippedMMUX k hk) x := by
        cases h : hfExt (flippedMMUX k hk) x with
        | false =>
          rw [hfExt_eq_false_iff] at h ⊢
          intro y hy
          have := h (flipBool y) ((hres y).mp hy)
          simpa [flippedMMUX, flipBool, hflip_inv, p₀, i₀] using this
        | true =>
          rw [hfExt_eq_true_iff] at h ⊢
          intro y hy
          have := h (flipBool y) ((hres y).mp hy)
          simpa [flippedMMUX, flipBool, hflip_inv, p₀, i₀] using this
        | unknown =>
          rw [hfExt_eq_unknown_iff] at h ⊢
          obtain ⟨⟨y0, hy0, h0⟩, ⟨y1, hy1, h1⟩⟩ := h
          exact ⟨⟨flipBool y0, (hres (flipBool y0)).mpr (by rwa [hflip_inv]), h0⟩,
            ⟨flipBool y1, (hres (flipBool y1)).mpr (by rwa [hflip_inv]), h1⟩⟩
      exact hhf
    exact (complexityU_le_depth hcomp).trans
      (le_trans (le_of_eq ((depth_flipTernaryVar p₀ t).trans hd)) (complexityU_mMUX_le k hk))

end

end Papers.lipics_mfcs_2025_17
