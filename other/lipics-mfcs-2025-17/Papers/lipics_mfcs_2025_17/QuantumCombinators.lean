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

public import Papers.lipics_mfcs_2025_17.QuantumBase
public import CslibFrontier.Probability.IID

/-!
# Quantum Qutrit-Oracle Combinators (Simulation, Sequential Composition, Amplification)

Reusable quantum query-algorithm combinators for the qutrit value-query oracle `valueStepZMod3`
and general `Cslib.Quantum.runValue` algorithms:
- `strictMaj` and `card_ne_ge_of_strictMaj_ne`: strict majority over `2 r` Boolean votes.
- `exists_sim_phaseStep_by_valueStepZMod3`: exact `2 * T`-query qutrit simulation of any
  `T`-query Boolean phase-oracle algorithm evaluated on `i ↦ pred i (x i)`.
- `exists_seq_value` and `measureProb_seq_value`: sequential tensor-product composition of two
  value-query algorithms in `T₁ + T₂` queries with exact product output distribution.
- `exists_repeat_value` and `exists_amplify_value_bool`: `k`-fold independent sequential
  repetition (exact `PMF.iid` output law) and strict-majority error amplification from `1 / 3` to
  `(8 / 9) ^ r` in `2 r T` queries.
-/

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene Cslib.Probability

public section

/-- Strict majority on `2 r` Boolean votes (`true` iff strictly more than `r` votes are `true`).
-/
@[expose] def strictMaj {r : ℕ} (v : Fin (2 * r) → Bool) : Bool :=
  decide (r < (Finset.univ.filter fun i => v i = true).card)

/-- If the strict majority of `2 r` votes disagrees with `b`, then at least `r` votes disagree
with `b`. -/
theorem card_ne_ge_of_strictMaj_ne {r : ℕ} {v : Fin (2 * r) → Bool} {b : Bool}
    (h : strictMaj v ≠ b) :
    r ≤ (Finset.univ.filter fun i => v i ≠ b).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * r))))
    (fun i => v i = true)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  cases b
  · simp only [strictMaj, ne_eq, decide_eq_false_iff_not] at h
    have heq : (Finset.univ.filter fun i => v i ≠ false) =
        (Finset.univ.filter fun i => v i = true) := by
      ext i; simp
    rw [heq]
    omega
  · simp only [strictMaj, ne_eq, decide_eq_true_eq, not_lt] at h
    have heq : (Finset.univ.filter fun i => v i ≠ true) =
        (Finset.univ.filter fun i => ¬v i = true) := rfl
    rw [heq]
    omega

/-! ### Exact 2-Query Qutrit Simulation of a Boolean Phase Oracle -/

/-- Left inverse of `valueToZMod3` decoding `ZMod 3` back to `Value`. -/
@[expose] def zmod3ToValue (v : ZMod 3) : Value :=
  if v = 0 then .false else if v = 1 then .true else .unknown

@[simp] theorem zmod3ToValue_valueToZMod3 (a : Value) : zmod3ToValue (valueToZMod3 a) = a := by
  cases a <;> decide

private noncomputable def embedZMod3Zero {ι W : Type*} [Fintype ι] [Fintype W] :
    Quantum.ValueState ι Bool W →ₗᵢ[ℂ] Quantum.ValueState ι (ZMod 3) (Bool × W) where
  toFun φ := WithLp.toLp 2 fun (i, v, c, w) => if v = 0 then φ.ofLp (i, c, w) else 0
  map_add' φ ψ := by
    ext ⟨i, v, c, w⟩
    by_cases hv : v = 0 <;> simp [hv]
  map_smul' r φ := by
    ext ⟨i, v, c, w⟩
    by_cases hv : v = 0 <;> simp [hv]
  norm_map' φ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, v, c, w) =>
        if v = 0 then φ.ofLp (i, c, w) else 0 :
          Quantum.ValueState ι (ZMod 3) (Bool × W))‖ ^ 2 = ‖φ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (0 : ZMod 3)]
      · simp
      · intro v _ hv
        simp [hv]
      · intro h
        exact absurd (Finset.mem_univ 0) h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem embedZMod3Zero_apply {ι W : Type*} [Fintype ι] [Fintype W]
    (φ : Quantum.ValueState ι Bool W) (i : ι) (v : ZMod 3) (c : Bool) (w : W) :
    (embedZMod3Zero φ).ofLp (i, v, c, w) = if v = 0 then φ.ofLp (i, c, w) else 0 :=
  rfl

private noncomputable def sliceZMod3Zero {ι W : Type*}
    (ψ : Quantum.ValueState ι (ZMod 3) (Bool × W)) : Quantum.ValueState ι Bool W :=
  WithLp.toLp 2 fun (i, c, w) => ψ.ofLp (i, 0, c, w)

private noncomputable def liftZMod3Zero {ι W : Type*} [Fintype ι] [Fintype W]
    (V : Quantum.ValueState ι Bool W →ₗᵢ[ℂ] Quantum.ValueState ι Bool W) :
    Quantum.ValueState ι (ZMod 3) (Bool × W) →ₗᵢ[ℂ]
      Quantum.ValueState ι (ZMod 3) (Bool × W) where
  toFun ψ := WithLp.toLp 2 fun (i, v, c, w) =>
    if v = 0 then (V (sliceZMod3Zero ψ)).ofLp (i, c, w) else ψ.ofLp (i, v, c, w)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, c, w⟩
    by_cases hv : v = 0
    · have hlin : sliceZMod3Zero (ψ₁ + ψ₂) = sliceZMod3Zero ψ₁ + sliceZMod3Zero ψ₂ := by
        ext ⟨i', c', w'⟩; rfl
      change (if v = 0 then (V (sliceZMod3Zero (ψ₁ + ψ₂))).ofLp (i, c, w)
        else (ψ₁ + ψ₂).ofLp (i, v, c, w)) =
        (if v = 0 then (V (sliceZMod3Zero ψ₁)).ofLp (i, c, w) else ψ₁.ofLp (i, v, c, w)) +
        (if v = 0 then (V (sliceZMod3Zero ψ₂)).ofLp (i, c, w) else ψ₂.ofLp (i, v, c, w))
      simp only [hv, ite_true, hlin, map_add, PiLp.add_apply]
    · simp [hv]
  map_smul' r ψ := by
    ext ⟨i, v, c, w⟩
    by_cases hv : v = 0
    · have hlin : sliceZMod3Zero (r • ψ) = r • sliceZMod3Zero ψ := by
        ext ⟨i', c', w'⟩; rfl
      change (if v = 0 then (V (sliceZMod3Zero (r • ψ))).ofLp (i, c, w)
        else (r • ψ).ofLp (i, v, c, w)) =
        r * (if v = 0 then (V (sliceZMod3Zero ψ)).ofLp (i, c, w) else ψ.ofLp (i, v, c, w))
      simp only [hv, ite_true, hlin, map_smul, PiLp.smul_apply, smul_eq_mul]
    · simp [hv]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, v, c, w) =>
        if v = 0 then (V (sliceZMod3Zero ψ)).ofLp (i, c, w) else ψ.ofLp (i, v, c, w) :
          Quantum.ValueState ι (ZMod 3) (Bool × W))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have hVnorm : ∑ i : ι, ∑ c : Bool, ∑ w : W,
          ‖(V (sliceZMod3Zero ψ)).ofLp (i, c, w)‖ ^ 2 =
          ∑ i : ι, ∑ c : Bool, ∑ w : W, ‖(sliceZMod3Zero ψ).ofLp (i, c, w)‖ ^ 2 := by
        have h := congrArg (· ^ 2) (V.norm_map (sliceZMod3Zero ψ))
        simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using h
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod 3)),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod 3))]
      refine congrArg₂ (· + ·) ?_ ?_
      · simpa only [ite_true, sliceZMod3Zero] using hVnorm
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun w _ => by simp [hv0]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem liftZMod3Zero_embedZMod3Zero {ι W : Type*} [Fintype ι] [Fintype W]
    (V : Quantum.ValueState ι Bool W →ₗᵢ[ℂ] Quantum.ValueState ι Bool W)
    (φ : Quantum.ValueState ι Bool W) :
    liftZMod3Zero V (embedZMod3Zero φ) = embedZMod3Zero (V φ) := by
  ext ⟨i, v, c, w⟩
  have hslice : sliceZMod3Zero (embedZMod3Zero φ) = φ := by
    ext ⟨i', c', w'⟩; simp [sliceZMod3Zero, embedZMod3Zero_apply]
  change (if v = 0 then (V (sliceZMod3Zero (embedZMod3Zero φ))).ofLp (i, c, w)
    else (embedZMod3Zero φ).ofLp (i, v, c, w)) = _
  rw [hslice, embedZMod3Zero_apply, embedZMod3Zero_apply]
  by_cases hv : v = 0 <;> simp [hv]

private noncomputable def midPhaseNegZMod3 {ι W : Type*} [Fintype ι] [Fintype W]
    (pred : ι → Value → Bool) :
    Quantum.ValueState ι (ZMod 3) (Bool × W) →ₗᵢ[ℂ]
      Quantum.ValueState ι (ZMod 3) (Bool × W) where
  toFun ψ := WithLp.toLp 2 fun (i, v, c, w) =>
    (if c && pred i (zmod3ToValue (-v)) then (-1 : ℂ) else 1) * ψ.ofLp (i, -v, c, w)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, c, w⟩
    simp [mul_add]
  map_smul' r ψ := by
    ext ⟨i, v, c, w⟩
    simp [mul_left_comm]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, v, c, w) =>
        (if c && pred i (zmod3ToValue (-v)) then (-1 : ℂ) else 1) * ψ.ofLp (i, -v, c, w) :
          Quantum.ValueState ι (ZMod 3) (Bool × W))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Fintype.sum_equiv (Equiv.neg (ZMod 3)) _ _ fun v => ?_
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
      change ‖(if c && pred i (zmod3ToValue (-v)) then (-1 : ℂ) else 1) *
          ψ.ofLp (i, -v, c, w)‖ ^ 2 = ‖ψ.ofLp (i, -v, c, w)‖ ^ 2
      split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Family version of exact 2-query qutrit simulation**: for any parameter-indexed coordinate-wise
predicate `pred : G → ι → Value → Bool`, there is a SINGLE initial state `ψ₀'` (independent of `g`)
and a family `U' g` of `2 * T`-query `valueStepZMod3` algorithms simulating `(U, ψ₀)` on
`j ↦ pred g j (x j)`. -/
theorem exists_sim_phaseStep_by_valueStepZMod3_family {G ι W : Type*} [Fintype ι] [Fintype W]
    (pred : G → ι → Value → Bool)
    (U : ℕ → Quantum.ValueState ι Bool W →ₗᵢ[ℂ] Quantum.ValueState ι Bool W)
    (ψ₀ : Quantum.ValueState ι Bool W) (T : ℕ) :
    ∃ (ψ₀' : Quantum.ValueState ι (ZMod 3) (Bool × W))
      (U' : G → ℕ → Quantum.ValueState ι (ZMod 3) (Bool × W) →ₗᵢ[ℂ]
        Quantum.ValueState ι (ZMod 3) (Bool × W)),
      ‖ψ₀'‖ = ‖ψ₀‖ ∧
        ∀ (g : G) (x : ι → Value) (i : ι) (v : ZMod 3) (c : Bool) (w : W),
          (Quantum.runValue valueStepZMod3 (U' g) ψ₀' x (2 * T)).ofLp (i, v, c, w) =
            if v = 0 then
              (Quantum.runValue Quantum.phaseStep U ψ₀ (fun j => pred g j (x j)) T).ofLp (i, c, w)
            else 0 := by
  let U' : G → ℕ → Quantum.ValueState ι (ZMod 3) (Bool × W) →ₗᵢ[ℂ]
      Quantum.ValueState ι (ZMod 3) (Bool × W) := fun g t =>
    if t = 0 then liftZMod3Zero (U 0)
    else if t % 2 = 1 then midPhaseNegZMod3 (pred g)
    else liftZMod3Zero (U (t / 2))
  refine ⟨embedZMod3Zero ψ₀, U', embedZMod3Zero.norm_map ψ₀, fun g x => ?_⟩
  have hvo : ∀ (ψ : Quantum.ValueState ι (ZMod 3) (Bool × W))
      (i : ι) (u : ZMod 3) (c : Bool) (w : W),
      (Quantum.valueOracle valueStepZMod3 x ψ).ofLp (i, u, c, w) =
        ψ.ofLp (i, u - valueToZMod3 (x i), c, w) := by
    intro ψ i u c w
    rw [Quantum.valueOracle_apply]
    exact Quantum.addStep_apply (valueToZMod3 (x i)) _ u
  have hstep : ∀ φ : Quantum.ValueState ι Bool W,
      Quantum.valueOracle valueStepZMod3 x
        (midPhaseNegZMod3 (pred g)
          (Quantum.valueOracle valueStepZMod3 x (embedZMod3Zero φ))) =
      embedZMod3Zero (Quantum.valueOracle Quantum.phaseStep (fun j => pred g j (x j)) φ) := by
    intro φ
    ext ⟨i, v, c, w⟩
    rw [hvo]
    change (if c && pred g i (zmod3ToValue (-(v - valueToZMod3 (x i)))) then (-1 : ℂ) else 1) *
      (Quantum.valueOracle valueStepZMod3 x (embedZMod3Zero φ)).ofLp
        (i, -(v - valueToZMod3 (x i)), c, w) = _
    rw [hvo, embedZMod3Zero_apply, embedZMod3Zero_apply]
    have hcond : -(v - valueToZMod3 (x i)) - valueToZMod3 (x i) = 0 ↔ v = 0 := by
      have hsimp : -(v - valueToZMod3 (x i)) - valueToZMod3 (x i) = -v := by ring
      rw [hsimp, neg_eq_zero]
    rw [if_congr hcond rfl rfl]
    by_cases hv : v = 0
    · subst hv
      simp only [ite_true, zero_sub, neg_neg, zmod3ToValue_valueToZMod3]
      rw [Quantum.valueOracle_apply, Quantum.phaseStep_apply]
    · simp [hv]
  have hrun : ∀ t, Quantum.runValue valueStepZMod3 (U' g) (embedZMod3Zero ψ₀) x (2 * t) =
      embedZMod3Zero (Quantum.runValue Quantum.phaseStep U ψ₀ (fun j => pred g j (x j)) t) := by
    intro t
    induction t with
    | zero =>
      simp only [Quantum.runValue, U', ite_true, liftZMod3Zero_embedZMod3Zero]
    | succ t ih =>
      have h2t1 : U' g (2 * t + 1) = midPhaseNegZMod3 (pred g) := by
        have hmod : (2 * t + 1) % 2 = 1 := by omega
        simp [U', hmod]
      have h2t2 : U' g (2 * t + 2) = liftZMod3Zero (U (t + 1)) := by
        have hdiv : (2 * t + 2) / 2 = t + 1 := by omega
        simp [U', hdiv]
      change Quantum.runValue valueStepZMod3 (U' g) (embedZMod3Zero ψ₀) x ((2 * t + 1) + 1) = _
      rw [Quantum.runValue, Quantum.runValue, ih, h2t1, h2t2, hstep, liftZMod3Zero_embedZMod3Zero]
      rfl
  intro i v c w
  rw [hrun T, embedZMod3Zero_apply]

/-- **Exact 2-query qutrit simulation of a Boolean phase oracle**: for any coordinate-wise
Boolean predicate `pred : ι → Value → Bool` and any `T`-query Boolean phase-oracle algorithm
`(U, ψ₀)` on `ValueState ι Bool W`, there is a `2 * T`-query `valueStepZMod3` algorithm on
`ValueState ι (ZMod 3) (Bool × W)` whose final state is `embedZMod3Zero` of the phase-oracle
final state on `i ↦ pred i (x i)`. -/
theorem exists_sim_phaseStep_by_valueStepZMod3 {ι W : Type*} [Fintype ι] [Fintype W]
    (pred : ι → Value → Bool)
    (U : ℕ → Quantum.ValueState ι Bool W →ₗᵢ[ℂ] Quantum.ValueState ι Bool W)
    (ψ₀ : Quantum.ValueState ι Bool W) (T : ℕ) :
    ∃ (U' : ℕ → Quantum.ValueState ι (ZMod 3) (Bool × W) →ₗᵢ[ℂ]
        Quantum.ValueState ι (ZMod 3) (Bool × W))
      (ψ₀' : Quantum.ValueState ι (ZMod 3) (Bool × W)),
      ‖ψ₀'‖ = ‖ψ₀‖ ∧
        ∀ (x : ι → Value) (i : ι) (v : ZMod 3) (c : Bool) (w : W),
          (Quantum.runValue valueStepZMod3 U' ψ₀' x (2 * T)).ofLp (i, v, c, w) =
            if v = 0 then
              (Quantum.runValue Quantum.phaseStep U ψ₀ (fun j => pred j (x j)) T).ofLp (i, c, w)
            else 0 := by
  obtain ⟨ψ₀', U', hnorm, hamp⟩ :=
    exists_sim_phaseStep_by_valueStepZMod3_family (fun (_ : Unit) => pred) U ψ₀ T
  exact ⟨U' (), ψ₀', hnorm, hamp ()⟩

/-! ### Sequential Tensor-Product Composition for Value-Query Algorithms -/

private def swapActivePerm {ι V W₁ W₂ : Type*} :
    Equiv.Perm (ι × V × (W₁ × W₂ × (ι × V))) where
  toFun | (i, v, w₁, w₂, i', v') => (i', v', w₁, w₂, i, v)
  invFun | (i, v, w₁, w₂, i', v') => (i', v', w₁, w₂, i, v)
  left_inv | (_, _, _, _, _, _) => rfl
  right_inv | (_, _, _, _, _, _) => rfl

private noncomputable def sliceLeftSeq {ι V W₁ W₂ : Type*}
    (ψ : Quantum.ValueState ι V (W₁ × W₂ × (ι × V))) (w₂ : W₂) (i' : ι) (v' : V) :
    Quantum.ValueState ι V W₁ :=
  WithLp.toLp 2 fun (i₀, v₀, w₀) => ψ.ofLp (i₀, v₀, w₀, w₂, i', v')

private noncomputable def sliceRightSeq {ι V W₁ W₂ : Type*}
    (ψ : Quantum.ValueState ι V (W₁ × W₂ × (ι × V))) (w₁ : W₁) (i' : ι) (v' : V) :
    Quantum.ValueState ι V W₂ :=
  WithLp.toLp 2 fun (i₀, v₀, w₀) => ψ.ofLp (i₀, v₀, w₁, w₀, i', v')

private noncomputable def liftLeftSeq {ι V W₁ W₂ : Type*} [Fintype ι] [Fintype V] [Fintype W₁]
    [Fintype W₂] (U : Quantum.ValueState ι V W₁ →ₗᵢ[ℂ] Quantum.ValueState ι V W₁) :
    Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) →ₗᵢ[ℂ]
      Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) where
  toFun ψ := WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') =>
    (U (sliceLeftSeq ψ w₂ i' v')).ofLp (i, v, w₁)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hlin : sliceLeftSeq (ψ₁ + ψ₂) w₂ i' v' =
        sliceLeftSeq ψ₁ w₂ i' v' + sliceLeftSeq ψ₂ w₂ i' v' := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U (sliceLeftSeq (ψ₁ + ψ₂) w₂ i' v')).ofLp (i, v, w₁) =
      (U (sliceLeftSeq ψ₁ w₂ i' v')).ofLp (i, v, w₁) +
      (U (sliceLeftSeq ψ₂ w₂ i' v')).ofLp (i, v, w₁)
    rw [hlin, map_add, PiLp.add_apply]
  map_smul' r ψ := by
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hlin : sliceLeftSeq (r • ψ) w₂ i' v' = r • sliceLeftSeq ψ w₂ i' v' := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U (sliceLeftSeq (r • ψ) w₂ i' v')).ofLp (i, v, w₁) =
      r * (U (sliceLeftSeq ψ w₂ i' v')).ofLp (i, v, w₁)
    rw [hlin, map_smul, PiLp.smul_apply, smul_eq_mul]
  norm_map' ψ := by
    let e : (ι × V × (W₁ × W₂ × (ι × V))) ≃ (W₂ × (ι × V)) × (ι × V × W₁) :=
      { toFun := fun (i, v, w₁, w₂, i', v') => ((w₂, i', v'), (i, v, w₁))
        invFun := fun ((w₂, i', v'), (i, v, w₁)) => (i, v, w₁, w₂, i', v')
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsq : ‖(WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') =>
        (U (sliceLeftSeq ψ w₂ i' v')).ofLp (i, v, w₁) :
          Quantum.ValueState ι V (W₁ × W₂ × (ι × V)))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv e _
          (fun q : (W₂ × (ι × V)) × (ι × V × W₁) =>
            ‖(U (sliceLeftSeq ψ q.1.1 q.1.2.1 q.1.2.2)).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _, _, _⟩ => rfl)]
      conv_rhs =>
        rw [Fintype.sum_equiv e _
          (fun q : (W₂ × (ι × V)) × (ι × V × W₁) =>
            ‖(sliceLeftSeq ψ q.1.1 q.1.2.1 q.1.2.2).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _, _, _⟩ => rfl)]
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ⟨w₂, i', v'⟩ _ => ?_
      have h := congrArg (· ^ 2) (U.norm_map (sliceLeftSeq ψ w₂ i' v'))
      simpa only [EuclideanSpace.norm_sq_eq] using h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def liftRightSeq {ι V W₁ W₂ : Type*} [Fintype ι] [Fintype V] [Fintype W₁]
    [Fintype W₂] (U : Quantum.ValueState ι V W₂ →ₗᵢ[ℂ] Quantum.ValueState ι V W₂) :
    Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) →ₗᵢ[ℂ]
      Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) where
  toFun ψ := WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') =>
    (U (sliceRightSeq ψ w₁ i' v')).ofLp (i, v, w₂)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hlin : sliceRightSeq (ψ₁ + ψ₂) w₁ i' v' =
        sliceRightSeq ψ₁ w₁ i' v' + sliceRightSeq ψ₂ w₁ i' v' := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U (sliceRightSeq (ψ₁ + ψ₂) w₁ i' v')).ofLp (i, v, w₂) =
      (U (sliceRightSeq ψ₁ w₁ i' v')).ofLp (i, v, w₂) +
      (U (sliceRightSeq ψ₂ w₁ i' v')).ofLp (i, v, w₂)
    rw [hlin, map_add, PiLp.add_apply]
  map_smul' r ψ := by
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hlin : sliceRightSeq (r • ψ) w₁ i' v' = r • sliceRightSeq ψ w₁ i' v' := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U (sliceRightSeq (r • ψ) w₁ i' v')).ofLp (i, v, w₂) =
      r * (U (sliceRightSeq ψ w₁ i' v')).ofLp (i, v, w₂)
    rw [hlin, map_smul, PiLp.smul_apply, smul_eq_mul]
  norm_map' ψ := by
    let e : (ι × V × (W₁ × W₂ × (ι × V))) ≃ (W₁ × (ι × V)) × (ι × V × W₂) :=
      { toFun := fun (i, v, w₁, w₂, i', v') => ((w₁, i', v'), (i, v, w₂))
        invFun := fun ((w₁, i', v'), (i, v, w₂)) => (i, v, w₁, w₂, i', v')
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsq : ‖(WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') =>
        (U (sliceRightSeq ψ w₁ i' v')).ofLp (i, v, w₂) :
          Quantum.ValueState ι V (W₁ × W₂ × (ι × V)))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv e _
          (fun q : (W₁ × (ι × V)) × (ι × V × W₂) =>
            ‖(U (sliceRightSeq ψ q.1.1 q.1.2.1 q.1.2.2)).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _, _, _⟩ => rfl)]
      conv_rhs =>
        rw [Fintype.sum_equiv e _
          (fun q : (W₁ × (ι × V)) × (ι × V × W₂) =>
            ‖(sliceRightSeq ψ q.1.1 q.1.2.1 q.1.2.2).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _, _, _⟩ => rfl)]
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ⟨w₁, i', v'⟩ _ => ?_
      have h := congrArg (· ^ 2) (U.norm_map (sliceRightSeq ψ w₁ i' v'))
      simpa only [EuclideanSpace.norm_sq_eq] using h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def tensorLeftRight {ι V W₁ W₂ : Type*}
    (φ₁ : Quantum.ValueState ι V W₁) (φ₂ : Quantum.ValueState ι V W₂) :
    Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) :=
  WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') => φ₁.ofLp (i, v, w₁) * φ₂.ofLp (i', v', w₂)

private noncomputable def tensorRightLeft {ι V W₁ W₂ : Type*}
    (φ₁ : Quantum.ValueState ι V W₁) (φ₂ : Quantum.ValueState ι V W₂) :
    Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) :=
  WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') => φ₁.ofLp (i', v', w₁) * φ₂.ofLp (i, v, w₂)

/-- **Family sequential tensor-product composition for value-query algorithms**: given families
`U₁ g` (`T₁` queries from `ψ₁`) and `U₂ g` (`T₂` queries from `ψ₂`), produces a SINGLE initial
state `ψ₀` (independent of `g`) and a family `U g` making `T₁ + T₂` queries whose final amplitude
is the exact product of the two `g`-indexed final amplitudes. -/
theorem exists_seq_value_family {G ι V W₁ W₂ α : Type*} [Fintype ι] [Fintype V] [Fintype W₁]
    [Fintype W₂]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U₁ : G → ℕ → Quantum.ValueState ι V W₁ →ₗᵢ[ℂ] Quantum.ValueState ι V W₁)
    (ψ₁ : Quantum.ValueState ι V W₁) (T₁ : ℕ)
    (U₂ : G → ℕ → Quantum.ValueState ι V W₂ →ₗᵢ[ℂ] Quantum.ValueState ι V W₂)
    (ψ₂ : Quantum.ValueState ι V W₂) (T₂ : ℕ) :
    ∃ (ψ₀ : Quantum.ValueState ι V (W₁ × W₂ × (ι × V)))
      (U : G → ℕ → Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) →ₗᵢ[ℂ]
        Quantum.ValueState ι V (W₁ × W₂ × (ι × V))),
      ‖ψ₀‖ = ‖ψ₁‖ * ‖ψ₂‖ ∧
        ∀ (g : G) (x : ι → α) (i : ι) (v : V) (w₁ : W₁) (w₂ : W₂) (i' : ι) (v' : V),
          (Quantum.runValue step (U g) ψ₀ x (T₁ + T₂)).ofLp (i, v, w₁, w₂, i', v') =
            (Quantum.runValue step (U₁ g) ψ₁ x T₁).ofLp (i', v', w₁) *
              (Quantum.runValue step (U₂ g) ψ₂ x T₂).ofLp (i, v, w₂) := by
  let swapIso : Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) ≃ₗᵢ[ℂ]
      Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapActivePerm
  let U : G → ℕ → Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) →ₗᵢ[ℂ]
      Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) := fun g t =>
    if t < T₁ then liftLeftSeq (U₁ g t)
    else if t = T₁ then
      (liftRightSeq (U₂ g 0)).comp (swapIso.toLinearIsometry.comp (liftLeftSeq (U₁ g T₁)))
    else liftRightSeq (U₂ g (t - T₁))
  let ψ₀ := tensorLeftRight ψ₁ ψ₂
  have hnorm : ‖ψ₀‖ = ‖ψ₁‖ * ‖ψ₂‖ := by
    let e : (ι × V × (W₁ × W₂ × (ι × V))) ≃ (ι × V × W₁) × (ι × V × W₂) :=
      { toFun := fun (i, v, w₁, w₂, i', v') => ((i, v, w₁), (i', v', w₂))
        invFun := fun ((i, v, w₁), (i', v', w₂)) => (i, v, w₁, w₂, i', v')
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsq : ‖ψ₀‖ ^ 2 = (‖ψ₁‖ * ‖ψ₂‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc
        ∑ p : ι × V × (W₁ × W₂ × (ι × V)), ‖ψ₀.ofLp p‖ ^ 2
            = ∑ q : (ι × V × W₁) × (ι × V × W₂), ‖ψ₁.ofLp q.1 * ψ₂.ofLp q.2‖ ^ 2 :=
              Fintype.sum_equiv e _ _ fun ⟨_, _, _, _, _, _⟩ => rfl
        _ = ∑ q₁ : ι × V × W₁, ∑ q₂ : ι × V × W₂, ‖ψ₁.ofLp q₁‖ ^ 2 * ‖ψ₂.ofLp q₂‖ ^ 2 := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
              rw [norm_mul, mul_pow]
        _ = (∑ q₁ : ι × V × W₁, ‖ψ₁.ofLp q₁‖ ^ 2) * ∑ q₂ : ι × V × W₂, ‖ψ₂.ofLp q₂‖ ^ 2 := by
              simp only [← Finset.mul_sum, ← Finset.sum_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  have hliftL : ∀ (V₁ : Quantum.ValueState ι V W₁ →ₗᵢ[ℂ] Quantum.ValueState ι V W₁)
      (φ₁ : Quantum.ValueState ι V W₁) (φ₂ : Quantum.ValueState ι V W₂),
      liftLeftSeq V₁ (tensorLeftRight φ₁ φ₂) = tensorLeftRight (V₁ φ₁) φ₂ := by
    intro V₁ φ₁ φ₂
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hslice : sliceLeftSeq (tensorLeftRight φ₁ φ₂) w₂ i' v' = φ₂.ofLp (i', v', w₂) • φ₁ := by
      ext ⟨i₀, v₀, w₀⟩
      change φ₁.ofLp (i₀, v₀, w₀) * φ₂.ofLp (i', v', w₂) = _
      simp [mul_comm]
    change (V₁ (sliceLeftSeq (tensorLeftRight φ₁ φ₂) w₂ i' v')).ofLp (i, v, w₁) =
      (V₁ φ₁).ofLp (i, v, w₁) * φ₂.ofLp (i', v', w₂)
    rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  have hliftR : ∀ (V₂ : Quantum.ValueState ι V W₂ →ₗᵢ[ℂ] Quantum.ValueState ι V W₂)
      (φ₁ : Quantum.ValueState ι V W₁) (φ₂ : Quantum.ValueState ι V W₂),
      liftRightSeq V₂ (tensorRightLeft φ₁ φ₂) = tensorRightLeft φ₁ (V₂ φ₂) := by
    intro V₂ φ₁ φ₂
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hslice : sliceRightSeq (tensorRightLeft φ₁ φ₂) w₁ i' v' = φ₁.ofLp (i', v', w₁) • φ₂ := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (V₂ (sliceRightSeq (tensorRightLeft φ₁ φ₂) w₁ i' v')).ofLp (i, v, w₂) =
      φ₁.ofLp (i', v', w₁) * (V₂ φ₂).ofLp (i, v, w₂)
    rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul]
  have hvoL : ∀ (x : ι → α) (φ₁ : Quantum.ValueState ι V W₁) (φ₂ : Quantum.ValueState ι V W₂),
      Quantum.valueOracle step x (tensorLeftRight φ₁ φ₂) =
        tensorLeftRight (Quantum.valueOracle step x φ₁) φ₂ := by
    intro x φ₁ φ₂
    ext ⟨i, v, w₁, w₂, i', v'⟩
    rw [Quantum.valueOracle_apply]
    have hslice : (WithLp.toLp 2 fun v₀ =>
        (tensorLeftRight φ₁ φ₂).ofLp (i, v₀, w₁, w₂, i', v') : EuclideanSpace ℂ V) =
        φ₂.ofLp (i', v', w₂) • WithLp.toLp 2 fun v₀ => φ₁.ofLp (i, v₀, w₁) := by
      ext v₀
      change φ₁.ofLp (i, v₀, w₁) * φ₂.ofLp (i', v', w₂) = _
      simp [mul_comm]
    rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
    change _ = (Quantum.valueOracle step x φ₁).ofLp (i, v, w₁) * φ₂.ofLp (i', v', w₂)
    rw [Quantum.valueOracle_apply]
  have hvoR : ∀ (x : ι → α) (φ₁ : Quantum.ValueState ι V W₁) (φ₂ : Quantum.ValueState ι V W₂),
      Quantum.valueOracle step x (tensorRightLeft φ₁ φ₂) =
        tensorRightLeft φ₁ (Quantum.valueOracle step x φ₂) := by
    intro x φ₁ φ₂
    ext ⟨i, v, w₁, w₂, i', v'⟩
    rw [Quantum.valueOracle_apply]
    have hslice : (WithLp.toLp 2 fun v₀ =>
        (tensorRightLeft φ₁ φ₂).ofLp (i, v₀, w₁, w₂, i', v') : EuclideanSpace ℂ V) =
        φ₁.ofLp (i', v', w₁) • WithLp.toLp 2 fun v₀ => φ₂.ofLp (i, v₀, w₂) := by
      ext v₀; rfl
    rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul]
    change _ = φ₁.ofLp (i', v', w₁) * (Quantum.valueOracle step x φ₂).ofLp (i, v, w₂)
    rw [Quantum.valueOracle_apply]
  have hswap : ∀ (φ₁ : Quantum.ValueState ι V W₁) (φ₂ : Quantum.ValueState ι V W₂),
      swapIso (tensorLeftRight φ₁ φ₂) = tensorRightLeft φ₁ φ₂ := fun _ _ => rfl
  refine ⟨ψ₀, U, hnorm, fun g x => ?_⟩
  have hphase1 : ∀ t ≤ T₁, Quantum.runValue step (U g) ψ₀ x t =
      if t < T₁ then tensorLeftRight (Quantum.runValue step (U₁ g) ψ₁ x t) ψ₂
      else tensorRightLeft (Quantum.runValue step (U₁ g) ψ₁ x T₁) (U₂ g 0 ψ₂) := by
    intro t
    induction t with
    | zero =>
      intro _
      rcases Nat.eq_zero_or_pos T₁ with h0 | hpos
      · subst h0
        simp only [Quantum.runValue, U, lt_irrefl, ite_false, ite_true, ψ₀]
        rw [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.coe_comp,
          Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry, hliftL, hswap, hliftR]
      · simp only [Quantum.runValue, U, hpos, ite_true, ψ₀, hliftL]
    | succ t ih =>
      intro ht
      have hlt : t < T₁ := by omega
      rw [Quantum.runValue, ih hlt.le]
      simp only [hlt, ite_true, hvoL]
      by_cases hlt' : t + 1 < T₁
      · simp only [hlt', ite_true, U, hliftL, Quantum.runValue]
      · have heq : t + 1 = T₁ := by omega
        subst heq
        simp only [lt_irrefl, ite_false, ite_true, U, Quantum.runValue]
        rw [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.coe_comp,
          Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry, hliftL, hswap, hliftR]
  have hphase2 : ∀ s, Quantum.runValue step (U g) ψ₀ x (T₁ + s) =
      tensorRightLeft (Quantum.runValue step (U₁ g) ψ₁ x T₁)
        (Quantum.runValue step (U₂ g) ψ₂ x s) := by
    intro s
    induction s with
    | zero =>
      simpa only [Nat.add_zero, lt_irrefl, ite_false, Quantum.runValue] using hphase1 T₁ le_rfl
    | succ s ih =>
      have hnotlt : ¬(T₁ + s + 1 < T₁) := by omega
      have hne : T₁ + s + 1 ≠ T₁ := by omega
      have hsub : T₁ + s + 1 - T₁ = s + 1 := by omega
      rw [← Nat.add_assoc, Quantum.runValue, ih, hvoR]
      simp only [U, hnotlt, hne, ite_false, hsub, hliftR, Quantum.runValue]
  intro i v w₁ w₂ i' v'
  rw [hphase2 T₂]
  rfl

/-- **Sequential tensor-product composition for value-query algorithms**: given `T₁`-query
`(U₁, ψ₁)` and `T₂`-query `(U₂, ψ₂)` under any oracle `step`, there is a `(T₁ + T₂)`-query
algorithm on workspace `W₁ × W₂ × (ι × V)` whose final amplitude at `(i, v, w₁, w₂, i', v')`
is the exact product
`(runValue step U₁ ψ₁ x T₁).ofLp (i', v', w₁) * (runValue step U₂ ψ₂ x T₂).ofLp (i, v, w₂)`. -/
theorem exists_seq_value {ι V W₁ W₂ α : Type*} [Fintype ι] [Fintype V] [Fintype W₁] [Fintype W₂]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U₁ : ℕ → Quantum.ValueState ι V W₁ →ₗᵢ[ℂ] Quantum.ValueState ι V W₁)
    (ψ₁ : Quantum.ValueState ι V W₁) (T₁ : ℕ)
    (U₂ : ℕ → Quantum.ValueState ι V W₂ →ₗᵢ[ℂ] Quantum.ValueState ι V W₂)
    (ψ₂ : Quantum.ValueState ι V W₂) (T₂ : ℕ) :
    ∃ (U : ℕ → Quantum.ValueState ι V (W₁ × W₂ × (ι × V)) →ₗᵢ[ℂ]
        Quantum.ValueState ι V (W₁ × W₂ × (ι × V)))
      (ψ₀ : Quantum.ValueState ι V (W₁ × W₂ × (ι × V))),
      ‖ψ₀‖ = ‖ψ₁‖ * ‖ψ₂‖ ∧
        ∀ (x : ι → α) (i : ι) (v : V) (w₁ : W₁) (w₂ : W₂) (i' : ι) (v' : V),
          (Quantum.runValue step U ψ₀ x (T₁ + T₂)).ofLp (i, v, w₁, w₂, i', v') =
            (Quantum.runValue step U₁ ψ₁ x T₁).ofLp (i', v', w₁) *
              (Quantum.runValue step U₂ ψ₂ x T₂).ofLp (i, v, w₂) := by
  obtain ⟨ψ₀, U, hnorm, hamp⟩ := exists_seq_value_family step
    (fun (_ : Unit) => U₁) ψ₁ T₁ (fun (_ : Unit) => U₂) ψ₂ T₂
  exact ⟨U (), ψ₀, hnorm, hamp ()⟩

/-- Product probability identity for `exists_seq_value`: measuring `(S₁, S₂)` on the
sequentially composed state yields the exact product of the two marginal probabilities. -/
theorem measureProb_seq_value {ι V W₁ W₂ : Type*} [Fintype ι] [Fintype V]
    [Fintype W₁] [Fintype W₂] [DecidableEq ι] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]
    (φ₁ : Quantum.ValueState ι V W₁) (φ₂ : Quantum.ValueState ι V W₂)
    (ψ : Quantum.ValueState ι V (W₁ × W₂ × (ι × V)))
    (hψ : ∀ i v w₁ w₂ i' v',
      ψ.ofLp (i, v, w₁, w₂, i', v') = φ₁.ofLp (i', v', w₁) * φ₂.ofLp (i, v, w₂))
    (S₁ : Finset (ι × V × W₁)) (S₂ : Finset (ι × V × W₂)) :
    Quantum.measureProb ψ (Finset.univ.filter fun q =>
        (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1) ∈ S₁ ∧ (q.1, q.2.1, q.2.2.2.1) ∈ S₂) =
      Quantum.measureProb φ₁ S₁ * Quantum.measureProb φ₂ S₂ := by
  let e : (ι × V × (W₁ × W₂ × (ι × V))) ≃ (ι × V × W₁) × (ι × V × W₂) :=
    { toFun := fun (i, v, w₁, w₂, i', v') => ((i', v', w₁), (i, v, w₂))
      invFun := fun ((i', v', w₁), (i, v, w₂)) => (i, v, w₁, w₂, i', v')
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [Quantum.measureProb]
  rw [Finset.sum_filter,
    Fintype.sum_equiv e _
      (fun p : (ι × V × W₁) × (ι × V × W₂) =>
        if p.1 ∈ S₁ ∧ p.2 ∈ S₂ then ‖φ₁.ofLp p.1‖ ^ 2 * ‖φ₂.ofLp p.2‖ ^ 2 else 0)
      (fun ⟨i, v, w₁, w₂, i', v'⟩ => by
        simp only [e, Equiv.coe_fn_mk]
        rw [hψ, norm_mul, mul_pow]),
    Fintype.sum_prod_type]
  have hfac : ∀ a : ι × V × W₁,
      ∑ b : ι × V × W₂,
        (if a ∈ S₁ ∧ b ∈ S₂ then ‖φ₁.ofLp a‖ ^ 2 * ‖φ₂.ofLp b‖ ^ 2 else 0) =
      (if a ∈ S₁ then ‖φ₁.ofLp a‖ ^ 2 else 0) *
        ∑ b : ι × V × W₂, if b ∈ S₂ then ‖φ₂.ofLp b‖ ^ 2 else 0 := fun a => by
    by_cases ha : a ∈ S₁
    · simp only [ha, true_and, ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    · simp [ha]
  simp_rw [hfac, ← Finset.sum_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-! ### Independent Repetition (`PMF.iid`) and Strict-Majority Amplification -/

/-- Reindex any finite workspace `W` of a value-query algorithm to `Fin (Fintype.card W)`
without altering the query count or `Quantum.measureOut` output distribution. -/
theorem exists_fin_workspace_value {ι V W α β : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → Quantum.ValueState ι V W →ₗᵢ[ℂ] Quantum.ValueState ι V W)
    (ψ₀ : Quantum.ValueState ι V W) (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : ι × V × W → β) :
    ∃ (m : ℕ)
      (U' : ℕ → Quantum.ValueState ι V (Fin m) →ₗᵢ[ℂ] Quantum.ValueState ι V (Fin m))
      (ψ₀' : Quantum.ValueState ι V (Fin m)) (out' : ι × V × Fin m → β)
      (hψ₀' : ‖ψ₀'‖ = 1),
      ∀ (x : ι → α),
        Quantum.measureOut (Quantum.runValue step U' ψ₀' x T)
            (by rw [Quantum.norm_runValue, hψ₀']) out' =
          Quantum.measureOut (Quantum.runValue step U ψ₀ x T)
            (by rw [Quantum.norm_runValue, hψ₀]) out := by
  classical
  let eW := Fintype.equivFin W
  let m := Fintype.card W
  let eState : (ι × V × W) ≃ (ι × V × Fin m) :=
    Equiv.prodCongr (Equiv.refl ι) (Equiv.prodCongr (Equiv.refl V) eW)
  let iso : Quantum.ValueState ι V W ≃ₗᵢ[ℂ] Quantum.ValueState ι V (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
  let U' : ℕ → Quantum.ValueState ι V (Fin m) →ₗᵢ[ℂ] Quantum.ValueState ι V (Fin m) :=
    fun t => iso.toLinearIsometry.comp ((U t).comp iso.symm.toLinearIsometry)
  let ψ₀' := iso ψ₀
  have hψ₀' : ‖ψ₀'‖ = 1 := (iso.norm_map ψ₀).trans hψ₀
  let out' : ι × V × Fin m → β := fun p => out (eState.symm p)
  have horacle (x : ι → α) (φ : Quantum.ValueState ι V W) :
      Quantum.valueOracle step x (iso φ) = iso (Quantum.valueOracle step x φ) := by
    ext ⟨i, v, w'⟩
    have hslice : (WithLp.toLp 2 fun v' => (iso φ).ofLp (i, v', w')) =
        WithLp.toLp 2 fun v' => φ.ofLp (i, v', eW.symm w') := rfl
    change (Quantum.valueOracle step x (iso φ)).ofLp (i, v, w') =
      (Quantum.valueOracle step x φ).ofLp (eState.symm (i, v, w'))
    rw [Quantum.valueOracle_apply, hslice, Quantum.valueOracle_apply]
    rfl
  have hrun (x : ι → α) (t : ℕ) :
      Quantum.runValue step U' ψ₀' x t = iso (Quantum.runValue step U ψ₀ x t) := by
    induction t with
    | zero => simp [Quantum.runValue, U', ψ₀']
    | succ t ih =>
      simp only [Quantum.runValue, ih, horacle, U', LinearIsometry.coe_comp,
        Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply]
  refine ⟨m, U', ψ₀', out', hψ₀', fun x => ?_⟩
  ext b
  rw [Quantum.measureOut_eq_ofReal_measureProb, Quantum.measureOut_eq_ofReal_measureProb]
  congr 1
  simp only [Quantum.measureProb, hrun, Finset.sum_filter]
  have hiso : ∀ (ψ : Quantum.ValueState ι V W) p,
      (iso ψ).ofLp p = ψ.ofLp (eState.symm p) := fun _ _ => rfl
  refine Fintype.sum_equiv eState.symm _
    (fun q => if out q = b then ‖(Quantum.runValue step U ψ₀ x T).ofLp q‖ ^ 2 else 0)
    fun p => by simp only [out', hiso]

/-- **Independent `k`-fold repetition of a value-query algorithm**: repeating a `T`-query
algorithm `k` times via `exists_seq_value` uses `k * T` queries and produces `k` independent
outputs distributed exactly as `PMF.iid` of the single-run `Quantum.measureOut` law. -/
theorem exists_repeat_value {ι V W α β : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [Nonempty ι] [Nonempty V]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → Quantum.ValueState ι V W →ₗᵢ[ℂ] Quantum.ValueState ι V W)
    (ψ₀ : Quantum.ValueState ι V W) (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : ι × V × W → β) :
    ∀ k : ℕ, ∃ (m : ℕ)
      (Uk : ℕ → Quantum.ValueState ι V (Fin m) →ₗᵢ[ℂ] Quantum.ValueState ι V (Fin m))
      (ψk : Quantum.ValueState ι V (Fin m)) (outk : ι × V × Fin m → Fin k → β)
      (hψk : ‖ψk‖ = 1),
      ∀ (x : ι → α),
        Quantum.measureOut (Quantum.runValue step Uk ψk x (k * T))
            (by rw [Quantum.norm_runValue, hψk]) outk =
          PMF.iid (Quantum.measureOut (Quantum.runValue step U ψ₀ x T)
            (by rw [Quantum.norm_runValue, hψ₀]) out) k := by
  classical
  intro k
  induction k with
  | zero =>
    let i₀ : ι := Classical.arbitrary ι
    let v₀ : V := Classical.arbitrary V
    have hnorm0 : ‖(Quantum.ket (i₀, v₀, (0 : Fin 1)) : Quantum.ValueState ι V (Fin 1))‖ = 1 :=
      Quantum.norm_ket _
    refine ⟨1, fun _ => LinearIsometry.id, Quantum.ket (i₀, v₀, (0 : Fin 1)),
      fun _ => Fin.elim0, hnorm0, fun x => ?_⟩
    ext v
    have hv : v = Fin.elim0 := funext fun j => j.elim0
    subst hv
    simp only [Nat.zero_mul, Quantum.runValue, PMF.iid_apply, Fin.prod_univ_zero]
    rw [Quantum.measureOut_eq_ofReal_measureProb, LinearIsometry.id_apply, Quantum.measureProb_ket]
    simp
  | succ k ih =>
    obtain ⟨mk, Uk, ψk, outk, hψk, hiid⟩ := ih
    obtain ⟨Useq, ψseq, hnorm, hamp⟩ := exists_seq_value step U ψ₀ T Uk ψk (k * T)
    have hψseq : ‖ψseq‖ = 1 := by rw [hnorm, hψ₀, hψk, one_mul]
    let out_seq : ι × V × (W × Fin mk × (ι × V)) → Fin (k + 1) → β :=
      fun q => Fin.cons (out (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1))
        (outk (q.1, q.2.1, q.2.2.2.1))
    obtain ⟨m', U', ψ', out', hψ', heq'⟩ :=
      exists_fin_workspace_value step Useq ψseq hψseq ((k + 1) * T) out_seq
    refine ⟨m', U', ψ', out', hψ', fun x => ?_⟩
    rw [heq' x]
    ext v
    have hmul : (k + 1) * T = T + k * T := by ring
    have hrun_eq : Quantum.runValue step Useq ψseq x ((k + 1) * T) =
        Quantum.runValue step Useq ψseq x (T + k * T) := by rw [hmul]
    rw [PMF.iid_apply, Fin.prod_univ_succ, ← PMF.iid_apply, ← hiid x]
    rw [Quantum.measureOut_eq_ofReal_measureProb, Quantum.measureOut_eq_ofReal_measureProb,
      Quantum.measureOut_eq_ofReal_measureProb,
        ← ENNReal.ofReal_mul (Quantum.measureProb_nonneg _ _)]
    congr 1
    rw [hrun_eq]
    let S₁ : Finset (ι × V × W) := Finset.univ.filter fun p => out p = v 0
    let S₂ : Finset (ι × V × Fin mk) := Finset.univ.filter fun p => outk p = Fin.tail v
    have hfilt : (Finset.univ.filter fun q : ι × V × (W × Fin mk × (ι × V)) =>
        out_seq q = v) =
        Finset.univ.filter fun q =>
          (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1) ∈ S₁ ∧ (q.1, q.2.1, q.2.2.2.1) ∈ S₂ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, out_seq]
      constructor
      · intro h
        exact ⟨by simpa using congrFun h 0,
          funext fun j => by simpa [Fin.tail] using congrFun h j.succ⟩
      · rintro ⟨h0, ht⟩
        funext j
        cases j using Fin.cases with
        | zero => simpa using h0
        | succ j => simpa [Fin.tail] using congrFun ht j
    rw [hfilt]
    exact measureProb_seq_value _ _ _ (hamp x) S₁ S₂

/-- **Boolean majority amplification for value-query algorithms**: repeating a `T`-query
Boolean-output algorithm with error `≤ 1 / 3` `2 * r` times and taking strict majority reduces
error to at most `(8 / 9) ^ r` in `(2 * r) * T` queries. -/
theorem exists_amplify_value_bool {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [Nonempty ι] [Nonempty V]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → Quantum.ValueState ι V W →ₗᵢ[ℂ] Quantum.ValueState ι V W)
    (ψ₀ : Quantum.ValueState ι V W) (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : ι × V × W → Bool) (g : (ι → α) → Bool)
    (hcorr : ∀ x, ENNReal.ofReal (1 - (1 / 3 : ℝ)) ≤
      Quantum.measureOut (Quantum.runValue step U ψ₀ x T)
        (by rw [Quantum.norm_runValue, hψ₀]) out (g x))
    (r : ℕ) :
    ∃ (m : ℕ)
      (Ur : ℕ → Quantum.ValueState ι V (Fin m) →ₗᵢ[ℂ] Quantum.ValueState ι V (Fin m))
      (ψr : Quantum.ValueState ι V (Fin m)) (outr : ι × V × Fin m → Bool)
      (hψr : ‖ψr‖ = 1),
      ∀ x, ENNReal.ofReal (1 - (8 / 9 : ℝ) ^ r) ≤
        Quantum.measureOut (Quantum.runValue step Ur ψr x ((2 * r) * T))
          (by rw [Quantum.norm_runValue, hψr]) outr (g x) := by
  classical
  have hbool_sum : ∀ p : PMF Bool, (p true).toReal + (p false).toReal = 1 := fun p => by
    have h := p.tsum_coe
    rw [tsum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
    linarith
  obtain ⟨m, Ur, ψr, out_vec, hψr, hiid⟩ :=
    exists_repeat_value step U ψ₀ hψ₀ T out (2 * r)
  refine ⟨m, Ur, ψr, fun q => strictMaj (out_vec q), hψr, fun x => ?_⟩
  set φ := Quantum.runValue step U ψ₀ x T
  have hφ : ‖φ‖ = 1 := by rw [Quantum.norm_runValue, hψ₀]
  set φr := Quantum.runValue step Ur ψr x ((2 * r) * T)
  have hφr : ‖φr‖ = 1 := by rw [Quantum.norm_runValue, hψr]
  let p1 : PMF Bool := Quantum.measureOut φ hφ out
  let q1 : PMF Bool := p1.map fun b => decide (b ≠ g x)
  have hq1_true : (q1 true).toReal ≤ 1 / 3 := by
    have hp1_sum : (p1 true).toReal + (p1 false).toReal = 1 := hbool_sum p1
    have hq1_eq : q1 true = p1 (!(g x)) := by
      rw [PMF.map_apply, tsum_eq_single (!(g x))]
      · cases g x <;> simp
      · intro b hb
        have hbg : b = g x := by revert hb; cases b <;> cases g x <;> decide
        simp [hbg]
    have hgx : (1 - (1 / 3 : ℝ)) ≤ (p1 (g x)).toReal := by
      have h := ENNReal.toReal_mono (PMF.apply_ne_top p1 (g x)) (hcorr x)
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h
    rw [hq1_eq]
    cases hg : g x <;> rw [hg] at hgx <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
  have htail := PMF.iid_card_ge_le (q := q1) hq1_true (by norm_num) r
  rw [show (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 by norm_num] at htail
  have hmap_out : Quantum.measureOut φr hφr (fun q => strictMaj (out_vec q)) =
      (PMF.iid p1 (2 * r)).map strictMaj := by
    rw [← hiid x]
    ext b
    rw [PMF.map_apply, Quantum.measureOut_eq_ofReal_measureProb, tsum_fintype]
    have hsum1 : Quantum.measureProb φr (Finset.univ.filter fun q => strictMaj (out_vec q) = b) =
        ∑ v : Fin (2 * r) → Bool,
          if b = strictMaj v then
            Quantum.measureProb φr (Finset.univ.filter fun q => out_vec q = v)
          else 0 := by
      simp only [Quantum.measureProb, Finset.sum_filter]
      rw [← Finset.sum_fiberwise_of_maps_to (g := out_vec) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : b = strictMaj v
      · simp only [hv, ite_true, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : out_vec q = v <;> simp [hq]
      · simp only [hv, ite_false]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hq' := (Finset.mem_filter.mp hq).2
        have hne : strictMaj (out_vec q) ≠ b := by rw [hq']; exact Ne.symm hv
        simp [hne]
    rw [hsum1, ENNReal.ofReal_sum_of_nonneg (fun v _ => by
      split_ifs
      · exact Quantum.measureProb_nonneg _ _
      · exact le_rfl)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Quantum.measureOut_eq_ofReal_measureProb]
    by_cases hv : b = strictMaj v
    · simp only [hv, ite_true]
      rfl
    · simp only [hv, ite_false, ENNReal.ofReal_zero]
  -- Bound the error probability of `(PMF.iid p1 (2 * r)).map strictMaj` by `htail`.
  have herr_le : (((PMF.iid p1 (2 * r)).map strictMaj) (!(g x))).toReal ≤ (8 / 9 : ℝ) ^ r := by
    have hpre : strictMaj (r := r) ⁻¹' {!(g x)} ⊆
        (fun (v : Fin (2 * r) → Bool) i => decide (v i ≠ g x)) ⁻¹'
          {u : Fin (2 * r) → Bool | r ≤ (Finset.univ.filter fun i => u i = true).card} := by
      intro v hv
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hv ⊢
      have hne : strictMaj v ≠ g x := by rw [hv]; cases g x <;> decide
      simpa using card_ne_ge_of_strictMaj_ne hne
    calc
      (((PMF.iid p1 (2 * r)).map strictMaj) (!(g x))).toReal
          = (((PMF.iid p1 (2 * r)).map strictMaj).toOuterMeasure {!(g x)}).toReal := by
            rw [PMF.toOuterMeasure_apply_singleton]
      _ = ((PMF.iid p1 (2 * r)).toOuterMeasure (strictMaj ⁻¹' {!(g x)})).toReal := by
            rw [PMF.toOuterMeasure_map_apply]
      _ ≤ ((PMF.iid p1 (2 * r)).toOuterMeasure
            ((fun (v : Fin (2 * r) → Bool) i => decide (v i ≠ g x)) ⁻¹'
              {u : Fin (2 * r) → Bool |
                r ≤ (Finset.univ.filter fun i => u i = true).card})).toReal := by
            refine ENNReal.toReal_mono ?_ ((PMF.iid p1 (2 * r)).toOuterMeasure.mono hpre)
            have hle1 : (PMF.iid p1 (2 * r)).toOuterMeasure
                ((fun (v : Fin (2 * r) → Bool) i => decide (v i ≠ g x)) ⁻¹'
                  {u : Fin (2 * r) → Bool |
                    r ≤ (Finset.univ.filter fun i => u i = true).card}) ≤ 1 := by
              calc
                (PMF.iid p1 (2 * r)).toOuterMeasure _
                    ≤ (PMF.iid p1 (2 * r)).toOuterMeasure Set.univ :=
                      (PMF.iid p1 (2 * r)).toOuterMeasure.mono (Set.subset_univ _)
                _ = 1 := by
                    rw [← (PMF.iid p1 (2 * r)).tsum_coe, tsum_fintype]
                    simp
            exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
      _ = ((PMF.iid q1 (2 * r)).toOuterMeasure
            {u : Fin (2 * r) → Bool |
              r ≤ (Finset.univ.filter fun i => u i = true).card}).toReal := by
            rw [PMF.iid_map, PMF.toOuterMeasure_map_apply]
      _ ≤ (8 / 9 : ℝ) ^ r := htail
  rw [hmap_out]
  let m := (PMF.iid p1 (2 * r)).map strictMaj
  have hsum_m : (m true).toReal + (m false).toReal = 1 := hbool_sum m
  have hgood : 1 - (8 / 9 : ℝ) ^ r ≤ (m (g x)).toReal := by
    cases hg : g x <;> rw [hg] at herr_le <;> simp only [Bool.not_false,
      Bool.not_true] at herr_le <;>
      linarith
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top m (g x))]
  exact ENNReal.ofReal_le_ofReal hgood

/-! ### Classical-Register Controlled Value-Query Algorithms -/

/-- Extract the slice of a `ValueState ι V (W × G)` at classical register value `g : G`. -/
noncomputable def sliceValue {ι V W G : Type*} (g : G)
    (ψ : Quantum.ValueState ι V (W × G)) : Quantum.ValueState ι V W :=
  WithLp.toLp 2 fun (i, v, w) => ψ.ofLp (i, v, w, g)

/-- Coordinate formula for `sliceValue`. -/
@[simp]
theorem sliceValue_apply {ι V W G : Type*} (g : G) (ψ : Quantum.ValueState ι V (W × G))
    (i : ι) (v : V) (w : W) :
    (sliceValue g ψ).ofLp (i, v, w) = ψ.ofLp (i, v, w, g) := by rfl

/-- Apply a `G`-controlled family of isometries `U g` to the `ValueState ι V W` factor of
`ValueState ι V (W × G)`, leaving the classical control register `G` untouched. -/
noncomputable def controlledValue {ι V W G : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype G]
    (U : G → Quantum.ValueState ι V W →ₗᵢ[ℂ] Quantum.ValueState ι V W) :
    Quantum.ValueState ι V (W × G) →ₗᵢ[ℂ] Quantum.ValueState ι V (W × G) where
  toFun ψ := WithLp.toLp 2 fun (i, v, w, g) => (U g (sliceValue g ψ)).ofLp (i, v, w)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, w, g⟩
    have hlin : sliceValue g (ψ₁ + ψ₂) = sliceValue g ψ₁ + sliceValue g ψ₂ := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U g (sliceValue g (ψ₁ + ψ₂))).ofLp (i, v, w) =
      (U g (sliceValue g ψ₁)).ofLp (i, v, w) + (U g (sliceValue g ψ₂)).ofLp (i, v, w)
    rw [hlin, map_add, PiLp.add_apply]
  map_smul' r ψ := by
    ext ⟨i, v, w, g⟩
    have hlin : sliceValue g (r • ψ) = r • sliceValue g ψ := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U g (sliceValue g (r • ψ))).ofLp (i, v, w) =
      r * (U g (sliceValue g ψ)).ofLp (i, v, w)
    rw [hlin, map_smul, PiLp.smul_apply, smul_eq_mul]
  norm_map' ψ := by
    let e : (ι × V × (W × G)) ≃ G × (ι × V × W) :=
      { toFun := fun (i, v, w, g) => (g, (i, v, w))
        invFun := fun (g, (i, v, w)) => (i, v, w, g)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsq : ‖(WithLp.toLp 2 fun (i, v, w, g) => (U g (sliceValue g ψ)).ofLp (i, v, w) :
        Quantum.ValueState ι V (W × G))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv e _
          (fun q : G × (ι × V × W) => ‖(U q.1 (sliceValue q.1 ψ)).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _⟩ => rfl)]
      conv_rhs =>
        rw [Fintype.sum_equiv e _
          (fun q : G × (ι × V × W) => ‖(sliceValue q.1 ψ).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _⟩ => rfl)]
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => ?_
      have h := congrArg (· ^ 2) ((U g).norm_map (sliceValue g ψ))
      simpa only [EuclideanSpace.norm_sq_eq] using h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem sliceValue_controlledValue {ι V W G : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [Fintype G] (U : G → Quantum.ValueState ι V W →ₗᵢ[ℂ] Quantum.ValueState ι V W)
    (g : G) (ψ : Quantum.ValueState ι V (W × G)) :
    sliceValue g (controlledValue U ψ) = U g (sliceValue g ψ) := by
  ext ⟨i, v, w⟩; rfl

theorem sliceValue_valueOracle {ι V W G α : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype G]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (x : ι → α) (g : G) (ψ : Quantum.ValueState ι V (W × G)) :
    sliceValue g (Quantum.valueOracle step x ψ) =
      Quantum.valueOracle step x (sliceValue g ψ) := by
  ext ⟨i, v, w⟩
  change (Quantum.valueOracle step x ψ).ofLp (i, v, w, g) =
    (Quantum.valueOracle step x (sliceValue g ψ)).ofLp (i, v, w)
  rw [Quantum.valueOracle_apply, Quantum.valueOracle_apply]
  rfl

theorem sliceValue_runValue_controlledValue {ι V W G α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [Fintype G] (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : G → ℕ → Quantum.ValueState ι V W →ₗᵢ[ℂ] Quantum.ValueState ι V W)
    (ψ₀ : Quantum.ValueState ι V (W × G)) (x : ι → α) (g : G) (T : ℕ) :
    sliceValue g (Quantum.runValue step (fun t => controlledValue (fun h => U h t)) ψ₀ x T) =
      Quantum.runValue step (U g) (sliceValue g ψ₀) x T := by
  induction T with
  | zero =>
    simp only [Quantum.runValue, sliceValue_controlledValue]
  | succ t ih =>
    simp only [Quantum.runValue, sliceValue_controlledValue, sliceValue_valueOracle, ih]

end

end Papers.lipics_mfcs_2025_17
