module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity under Uncertainty", arXiv:2507.00148, https://arxiv.org/abs/2507.00148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00148.Defs
public import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Value-Query Simulation and Composition Primitives

This module provides quantum simulation, sequential composition, and majority amplification
primitives over `Cslib.Quantum.ValueState` (`ZMod 3` `addStep` oracle) and `Cslib.Quantum.State`
used in Sections 4.1–4.3 of *Sensitivity and Query Complexity under Uncertainty*
(`arXiv:2507.00148`):

- `computesUQuantum_self`: exact `n`-query quantum `u`-query algorithm for any `f` (`n > 0`).
- `embedBoolToValue`, `simPhaseByValue`, `measureProb_embedBoolToValue`: exact `3 * T`-query
  simulation of a Boolean `phaseOracle` algorithm in the `ZMod 3` `valueOracle` model.
- `valuePairInit`, `valueSeq`, `runValue_valueSeq`, `measureProb_runValue_valueSeq`: sequential
  composition of two `ValueState` algorithms into a product-state execution.
- `boolQuantumAmplify`: `32 * T`-query amplification of any Boolean quantum algorithm from error
  `1/3` to error `≤ 1/6`.
-/

public section

namespace Papers.arxiv_2507_00148

open Finset
open scoped ENNReal

/-! ## Quantum Simulation and Composition Helpers -/

section QuantumHelpers

/-- Basis permutation swapping `v` with `w j` and advancing the query index `i ↦ i + 1`
(used to read all `n` coordinates deterministically in `n` queries). -/
private def swapAndAdvance {n : ℕ} (hn : 0 < n) (j : Fin n) :
    Equiv.Perm (Fin n × ZMod 3 × (Fin n → ZMod 3)) where
  toFun := fun (i, v, w) => (⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩, w j, Function.update w j v)
  invFun := fun (i, v, w) =>
    (⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩, w j, Function.update w j v)
  left_inv := fun ⟨i, v, w⟩ => by
    refine Prod.ext (Fin.ext ?_) (Prod.ext (by simp) ?_)
    · dsimp only
      have hi : i.val < n := i.isLt
      by_cases h : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have heq : i.val + 1 = n := by omega
        rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
  right_inv := fun ⟨i, v, w⟩ => by
    refine Prod.ext (Fin.ext ?_) (Prod.ext (by simp) ?_)
    · dsimp only
      have hi : i.val < n := i.isLt
      by_cases h0 : i.val = 0
      · have h1 : (0 + n - 1) % n = n - 1 := by
          rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h0, h1, show n - 1 + 1 = n by omega, Nat.mod_self]
      · have h1 : (i.val + n - 1) % n = i.val - 1 := by
          rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
    · funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]

/-- Every Boolean function on `n > 0` variables has an exact `n`-query quantum `u`-query algorithm
(reading all `n` input coordinates into the workspace). -/
theorem computesUQuantum_self {n : ℕ} (hn : 0 < n) (f : Cslib.BooleanFunction n) :
    ComputesUQuantum f n := by
  classical
  let W := Fin n → ZMod 3
  let U : ℕ → Cslib.Quantum.ValueState (Fin n) (ZMod 3) W →ₗᵢ[ℂ]
      Cslib.Quantum.ValueState (Fin n) (ZMod 3) W := fun t =>
    if t = 0 then LinearIsometry.id
    else (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (swapAndAdvance hn ⟨(t - 1) % n, Nat.mod_lt _ hn⟩)).toLinearIsometry
  let ψ₀ : Cslib.Quantum.ValueState (Fin n) (ZMod 3) W :=
    Cslib.Quantum.ket (⟨0, hn⟩, (0 : ZMod 3), fun _ => 0)
  let out : Fin n × ZMod 3 × W → K3 := fun (_, _, w) =>
    hazardFreeExt f fun i => k3EquivZMod3.symm (w i)
  refine ⟨W, inferInstance, U, ψ₀, out, Cslib.Quantum.norm_ket _, fun x => ?_⟩
  let z : Fin n → ZMod 3 := fun i => k3EquivZMod3 (x i)
  have hrun : ∀ t ≤ n,
      Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) U ψ₀ z t =
        Cslib.Quantum.ket (⟨t % n, Nat.mod_lt _ hn⟩, (0 : ZMod 3),
          fun k => if k.val < t then z k else 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [Cslib.Quantum.runValue, U, ψ₀]
    | succ t ih =>
      intro ht
      rw [Cslib.Quantum.runValue, ih (by omega)]
      have hvo : Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) z
          (Cslib.Quantum.ket (⟨t % n, Nat.mod_lt _ hn⟩, (0 : ZMod 3),
            fun k => if k.val < t then z k else 0)) =
          Cslib.Quantum.ket (⟨t % n, Nat.mod_lt _ hn⟩, z ⟨t % n, Nat.mod_lt _ hn⟩,
            fun k => if k.val < t then z k else 0) := by
        ext ⟨i, v, w⟩
        simp only [Cslib.Quantum.valueOracle_apply, Cslib.Quantum.addStep_apply,
          Cslib.Quantum.ket_apply]
        by_cases h1 : i = ⟨t % n, Nat.mod_lt _ hn⟩
        · subst h1
          by_cases h2 : w = fun k => if k.val < t then z k else 0
          · subst h2
            simp only [Prod.mk.injEq, true_and, and_true]
            by_cases hv : v = z ⟨t % n, Nat.mod_lt _ hn⟩
            · subst hv; simp
            · have hv' : v - z ⟨t % n, Nat.mod_lt _ hn⟩ ≠ 0 := sub_ne_zero.mpr hv
              simp [hv, hv']
          · simp [h2]
        · simp [h1]
      rw [hvo]
      have hU : U (t + 1) = (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (swapAndAdvance hn ⟨t % n, Nat.mod_lt _ hn⟩)).toLinearIsometry := by
        simp [U]
      rw [hU]
      have hperm : ∀ (e : Equiv.Perm (Fin n × ZMod 3 × W)) (p : Fin n × ZMod 3 × W),
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearIsometry (Cslib.Quantum.ket p) =
            Cslib.Quantum.ket (e p) := fun e p => by
        ext q
        simp [Cslib.Quantum.ket_apply, Equiv.symm_apply_eq]
      rw [hperm]
      congr 1
      have htlt : t < n := by omega
      have hmod : t % n = t := Nat.mod_eq_of_lt htlt
      refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
      · simp [swapAndAdvance, hmod]
      · simp [swapAndAdvance, hmod]
      · funext k
        simp only [swapAndAdvance, Equiv.coe_fn_mk, hmod]
        by_cases hk : k = ⟨t, htlt⟩
        · subst hk; simp
        · have hne : k.val ≠ t := fun h => hk (Fin.ext h)
          rw [Function.update_of_ne hk]
          by_cases hlt : k.val < t
          · simp [hlt, show k.val < t + 1 by omega]
          · simp [hlt, show ¬ k.val < t + 1 by omega]
  rw [hrun n le_rfl, Cslib.Quantum.measureProb_ket]
  have hmem : (⟨n % n, Nat.mod_lt _ hn⟩, (0 : ZMod 3),
      fun k => if k.val < n then z k else 0) ∈
      Finset.univ.filter (fun q => out q = hazardFreeExt f x) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [out, Fin.isLt, ↓reduceIte, z, Equiv.symm_apply_apply]
  simp only [hmem, ↓reduceIte]
  norm_num

/-- Helper: `valueOracle (addStep (V := ZMod 3))` has order `3` (applying it thrice is identity). -/
private theorem valueOracle_addStep_three {n : ℕ} {W : Type*} [Fintype W] (z : Fin n → ZMod 3)
    (ψ : Cslib.Quantum.ValueState (Fin n) (ZMod 3) W) :
    Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) z
      (Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) z
        (Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) z ψ)) = ψ := by
  ext ⟨i, v, w⟩
  have hslice : ∀ (φ : Cslib.Quantum.ValueState (Fin n) (ZMod 3) W) (u : ZMod 3),
      (Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) z φ).ofLp (i, u, w) =
        φ.ofLp (i, u - z i, w) := fun φ u => by
    simp [Cslib.Quantum.valueOracle_apply, Cslib.Quantum.addStep_apply]
  rw [hslice, hslice, hslice]
  have h3 : v - z i - z i - z i = v := by
    have hz3 : z i + z i + z i = 0 := by
      have hall : ∀ a : ZMod 3, a + a + a = 0 := by decide
      exact hall (z i)
    calc
      v - z i - z i - z i = v - (z i + z i + z i) := by ring
      _ = v - 0 := by rw [hz3]
      _ = v := sub_zero v
  rw [h3]

/-- Diagonal `±1` phase unitary on `ValueState (Fin n) (ZMod 3) (Bool × W)` implementing
`phaseOracle (fun i => σ i (x i))` when applied after one `valueOracle addStep` call. -/
private noncomputable def diagPhaseGate {n : ℕ} {W : Type*} [Fintype W]
    (σ : Fin n → ZMod 3 → Bool) :
    Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W) ≃ₗᵢ[ℂ]
      Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W) where
  toFun ψ := WithLp.toLp 2 fun (i, v, c, w) =>
    (if c && σ i v then (-1 : ℂ) else 1) * ψ.ofLp (i, v, c, w)
  invFun ψ := WithLp.toLp 2 fun (i, v, c, w) =>
    (if c && σ i v then (-1 : ℂ) else 1) * ψ.ofLp (i, v, c, w)
  map_add' ψ₁ ψ₂ := by ext ⟨i, v, c, w⟩; simp only [WithLp.ofLp_add, Pi.add_apply]; ring
  map_smul' r ψ := by
    ext ⟨i, v, c, w⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv ψ := by
    ext ⟨i, v, c, w⟩
    by_cases h : c && σ i v <;> simp [h]
  right_inv ψ := by
    ext ⟨i, v, c, w⟩
    by_cases h : c && σ i v <;> simp [h]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, v, c, w) =>
        (if c && σ i v then (-1 : ℂ) else 1) * ψ.ofLp (i, v, c, w) :
        Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun ⟨i, v, c, w⟩ _ => ?_
      by_cases h : c && σ i v <;> simp [h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Embedding of `State n W` into the `v = 0` sector of `ValueState (Fin n) (ZMod 3) (Bool × W)`. -/
noncomputable def embedBoolToValue {n : ℕ} {W : Type*} [Fintype W] :
    Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W) where
  toFun ψ := WithLp.toLp 2 fun (i, v, c, w) => if v = 0 then ψ.ofLp (i, c, w) else 0
  map_add' ψ₁ ψ₂ := by ext ⟨i, v, c, w⟩; by_cases hv : v = 0 <;> simp [hv]
  map_smul' r ψ := by ext ⟨i, v, c, w⟩; by_cases hv : v = 0 <;> simp [hv]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, v, c, w) =>
        if v = 0 then ψ.ofLp (i, c, w) else 0 :
        Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : ZMod 3)]
      · simp [Fintype.sum_prod_type]
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lifting any linear isometry on `State n W` to act on the `v = 0` sector of
`ValueState (Fin n) (ZMod 3) (Bool × W)` and as identity on `v ≠ 0`. -/
private noncomputable def liftBoolToValue {n : ℕ} {W : Type*} [Fintype W]
    (U : Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W) :
    Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W) →ₗᵢ[ℂ]
      Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W) where
  toFun ψ := WithLp.toLp 2 fun (i, v, c, w) =>
    if v = 0 then (U (WithLp.toLp 2 fun (i', c', w') => ψ.ofLp (i', 0, c', w'))).ofLp (i, c, w)
    else ψ.ofLp (i, v, c, w)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, c, w⟩
    by_cases hv : v = 0
    · have hadd : (WithLp.toLp 2 fun (i', c', w') => (ψ₁ + ψ₂).ofLp (i', 0, c', w') :
          Cslib.Quantum.State n W) =
          (WithLp.toLp 2 fun (i', c', w') => ψ₁.ofLp (i', 0, c', w') :
            Cslib.Quantum.State n W) +
          (WithLp.toLp 2 fun (i', c', w') => ψ₂.ofLp (i', 0, c', w') :
            Cslib.Quantum.State n W) := by
        ext ⟨i', c', w'⟩; rfl
      simp only [hv, ↓reduceIte]
      rw [hadd, map_add]; rfl
    · simp [hv]
  map_smul' r ψ := by
    ext ⟨i, v, c, w⟩
    by_cases hv : v = 0
    · have hsm : (WithLp.toLp 2 fun (i', c', w') => (r • ψ).ofLp (i', 0, c', w') :
          Cslib.Quantum.State n W) =
          r • (WithLp.toLp 2 fun (i', c', w') => ψ.ofLp (i', 0, c', w') :
            Cslib.Quantum.State n W) := by
        ext ⟨i', c', w'⟩; rfl
      simp only [hv, ↓reduceIte]
      rw [hsm, map_smul]; rfl
    · simp [hv]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, v, c, w) =>
        if v = 0 then (U (WithLp.toLp 2 fun (i', c', w') => ψ.ofLp (i', 0, c', w'))).ofLp (i, c, w)
        else ψ.ofLp (i, v, c, w) :
        Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      let ψ0 : Cslib.Quantum.State n W := WithLp.toLp 2 fun (i', c', w') => ψ.ofLp (i', 0, c', w')
      have hsplit : ∀ φ : Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W),
          ‖φ‖ ^ 2 = (∑ p : Fin n × Bool × W, ‖φ.ofLp (p.1, 0, p.2.1, p.2.2)‖ ^ 2) +
            ∑ v ∈ Finset.univ.erase (0 : ZMod 3), ∑ p : Fin n × Bool × W,
              ‖φ.ofLp (p.1, v, p.2.1, p.2.2)‖ ^ 2 := fun φ => by
        rw [EuclideanSpace.norm_sq_eq]
        have heq : (∑ q : Fin n × ZMod 3 × Bool × W, ‖φ.ofLp q‖ ^ 2) =
            ∑ v : ZMod 3, ∑ p : Fin n × Bool × W, ‖φ.ofLp (p.1, v, p.2.1, p.2.2)‖ ^ 2 := by
          let e : (Fin n × ZMod 3 × Bool × W) ≃ ZMod 3 × (Fin n × Bool × W) :=
            { toFun := fun (i, v, c, w) => (v, i, c, w)
              invFun := fun (v, i, c, w) => (i, v, c, w)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Fintype.sum_equiv e (fun q => ‖φ.ofLp q‖ ^ 2)
            (fun q => ‖φ.ofLp (e.symm q)‖ ^ 2) (fun _ => rfl), Fintype.sum_prod_type]
          rfl
        rw [heq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 3))]
      rw [hsplit, hsplit ψ]
      have h0 : ∑ p : Fin n × Bool × W, ‖(U ψ0).ofLp p‖ ^ 2 =
          ∑ p : Fin n × Bool × W, ‖ψ0.ofLp p‖ ^ 2 := by
        rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, U.norm_map]
      simp only [↓reduceIte]
      rw [h0]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun p _ => ?_)
      simp [(Finset.mem_erase.mp hv).1]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **3-query simulation of a Boolean `phaseOracle` algorithm in the `ZMod 3` `valueOracle` model**:
simulates `run U ψ₀ (fun i => σ i (z i)) T` in `3 * T` calls to `valueOracle addStep z` with
identical amplitudes on the `v = 0` sector. -/
theorem simPhaseByValue {n : ℕ} {W : Type*} [Fintype W]
    (σ : Fin n → ZMod 3 → Bool)
    (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
    (ψ₀ : Cslib.Quantum.State n W) :
    ∃ V : ℕ → Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W) →ₗᵢ[ℂ]
        Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W),
      ∀ (z : Fin n → ZMod 3) (T : ℕ),
        Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) V
            (embedBoolToValue ψ₀) z (3 * T) =
          embedBoolToValue (Cslib.Quantum.run U ψ₀ (fun i => σ i (z i)) T) := by
  let V : ℕ → Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W) →ₗᵢ[ℂ]
      Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W) := fun s =>
    if s = 0 then liftBoolToValue (U 0)
    else if s % 3 = 1 then (diagPhaseGate σ).toLinearIsometry
    else if s % 3 = 2 then LinearIsometry.id
    else liftBoolToValue (U (s / 3))
  refine ⟨V, fun z T => ?_⟩
  induction T with
  | zero =>
    simp only [Cslib.Quantum.runValue, Cslib.Quantum.run, V, ↓reduceIte]
    ext ⟨i, v, c, w⟩
    by_cases hv : v = 0
    · simp only [hv]
      have heq : (WithLp.toLp 2 fun (i', c', w') => (embedBoolToValue ψ₀).ofLp (i', 0, c', w') :
          Cslib.Quantum.State n W) = ψ₀ := by
        ext ⟨i', c', w'⟩; simp [embedBoolToValue]
      change (U 0 (WithLp.toLp 2 fun (i', c', w') =>
          (embedBoolToValue ψ₀).ofLp (i', 0, c', w'))).ofLp (i, c, w) = (U 0 ψ₀).ofLp (i, c, w)
      rw [heq]
    · simp [liftBoolToValue, embedBoolToValue, hv]
  | succ T ih =>
    rw [show 3 * (T + 1) = 3 * T + 3 by ring, Cslib.Quantum.runValue, Cslib.Quantum.runValue,
      Cslib.Quantum.runValue, ih]
    have hV1 : V (3 * T + 1) = (diagPhaseGate σ).toLinearIsometry := by
      have h1 : 3 * T + 1 ≠ 0 := by omega
      have h2 : (3 * T + 1) % 3 = 1 := by omega
      simp only [V, h1, h2, ↓reduceIte]
    have hV2 : V (3 * T + 2) = LinearIsometry.id := by
      have h1 : 3 * T + 2 ≠ 0 := by omega
      have h3 : (3 * T + 2) % 3 = 2 := by omega
      have h21 : (2 : ℕ) ≠ 1 := by decide
      simp only [V, h1, h3, h21, ↓reduceIte]
    have hV3 : V (3 * T + 3) = liftBoolToValue (U (T + 1)) := by
      have h1 : 3 * T + 3 ≠ 0 := by omega
      have h2 : (3 * T + 3) % 3 ≠ 1 := by omega
      have h3 : (3 * T + 3) % 3 ≠ 2 := by omega
      have h4 : (3 * T + 3) / 3 = T + 1 := by omega
      simp only [V, h1, h2, h3, h4, ↓reduceIte]
    rw [hV1, hV2, hV3, LinearIsometry.id_apply]
    -- Show `O_z (O_z (P_σ (O_z (embed φ)))) = embed (phaseOracle (σ ∘ z) φ)`.
    have hstep : ∀ φ : Cslib.Quantum.State n W,
        Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) z
          (Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) z
            ((diagPhaseGate σ).toLinearIsometry
              (Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) z
                (embedBoolToValue φ)))) =
          embedBoolToValue (Cslib.Quantum.phaseOracle (fun i => σ i (z i)) φ) := fun φ => by
      ext ⟨i, v, c, w⟩
      have hO : ∀ ψ : Cslib.Quantum.ValueState (Fin n) (ZMod 3) (Bool × W) ,
          ∀ u, (Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V :=
            ZMod 3)) z ψ).ofLp (i, u, c, w) =
            ψ.ofLp (i, u - z i, c, w) := fun ψ u => by
        simp [Cslib.Quantum.valueOracle_apply, Cslib.Quantum.addStep_apply]
      rw [hO, hO]
      change (if c && σ i (v - z i - z i) then (-1 : ℂ) else 1) *
          (Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) z
            (embedBoolToValue φ)).ofLp (i, v - z i - z i, c, w) = _
      rw [hO]
      have hz3 : z i + z i + z i = 0 := by
        have hall : ∀ a : ZMod 3, a + a + a = 0 := by decide
        exact hall (z i)
      have h3 : v - z i - z i - z i = v := by
        calc v - z i - z i - z i = v - (z i + z i + z i) := by ring
          _ = v - 0 := by rw [hz3]
          _ = v := sub_zero v
      rw [h3]
      simp only [embedBoolToValue]
      by_cases hv : v = 0
      · subst hv
        have hsub2 : (0 : ZMod 3) - z i - z i = z i := by
          calc (0 : ZMod 3) - z i - z i = -(z i + z i + z i) + z i := by ring
            _ = -0 + z i := by rw [hz3]
            _ = z i := by simp
        rw [hsub2]
        simp [Cslib.Quantum.phaseOracle_apply]
      · simp [hv]
    rw [hstep]
    ext ⟨i, v, c, w⟩
    by_cases hv : v = 0
    · simp only [hv, Cslib.Quantum.run]
      have heq : (WithLp.toLp 2 fun (i', c', w') =>
          (embedBoolToValue (Cslib.Quantum.phaseOracle (fun j => σ j (z j))
            (Cslib.Quantum.run U ψ₀ (fun j => σ j (z j)) T))).ofLp (i', 0, c', w') :
          Cslib.Quantum.State n W) =
          Cslib.Quantum.phaseOracle (fun j => σ j (z j))
            (Cslib.Quantum.run U ψ₀ (fun j => σ j (z j)) T) := by
        ext ⟨i', c', w'⟩; simp [embedBoolToValue]
      change (U (T + 1) (WithLp.toLp 2 fun (i', c', w') =>
          (embedBoolToValue (Cslib.Quantum.phaseOracle (fun j => σ j (z j))
            (Cslib.Quantum.run U ψ₀ (fun j => σ j (z j)) T))).ofLp (i', 0, c', w'))).ofLp
          (i, c, w) =
        (U (T + 1) (Cslib.Quantum.phaseOracle (fun j => σ j (z j))
          (Cslib.Quantum.run U ψ₀ (fun j => σ j (z j)) T))).ofLp (i, c, w)
      rw [heq]
    · simp [liftBoolToValue, embedBoolToValue, hv]

/-- Coordinatewise `measureProb` equality for `embedBoolToValue`. -/
theorem measureProb_embedBoolToValue {n : ℕ} {W : Type*} [Fintype W]
    (ψ : Cslib.Quantum.State n W) (out : Fin n × Bool × W → Bool) (b : Bool) :
    Cslib.Quantum.measureProb (embedBoolToValue ψ)
        (Finset.univ.filter fun q : Fin n × ZMod 3 × Bool × W =>
          q.2.1 = 0 ∧ out (q.1, q.2.2) = b) =
      Cslib.Quantum.measureProb ψ (Finset.univ.filter fun p => out p = b) := by
  classical
  rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb]
  rw [Finset.sum_filter, Finset.sum_filter]
  let e : (Fin n × ZMod 3 × Bool × W) ≃ ZMod 3 × (Fin n × Bool × W) :=
    { toFun := fun (i, v, c, w) => (v, i, c, w)
      invFun := fun (v, i, c, w) => (i, v, c, w)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e
    (fun a : Fin n × ZMod 3 × Bool × W =>
      if a.2.1 = 0 ∧ out (a.1, a.2.2) = b then ‖(embedBoolToValue ψ).ofLp a‖ ^ 2 else 0)
    (fun q => if q.1 = 0 ∧ out q.2 = b then ‖(embedBoolToValue ψ).ofLp (e.symm q)‖ ^ 2 else 0)
    (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_eq_single (0 : ZMod 3)]
  · refine Finset.sum_congr rfl fun ⟨i, c, w⟩ _ => ?_
    simp [embedBoolToValue, e]
  · intro v _ hv; refine Finset.sum_eq_zero fun _ _ => by simp [hv]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Sequential Composition of Two `ValueState` Algorithms -/

private def valueSlice {ι V W G : Type*} (g : G) (ψ : Cslib.Quantum.ValueState ι V (W × G)) :
    Cslib.Quantum.ValueState ι V W :=
  WithLp.toLp 2 fun (i, v, w) => ψ.ofLp (i, v, w, g)

private noncomputable def valueControlled {ι V W G : Type*} [Fintype ι] [Fintype V]
    [Fintype W] [Fintype G]
    (U : Cslib.Quantum.ValueState ι V W →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V W) :
    Cslib.Quantum.ValueState ι V (W × G) →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V (W × G) where
  toFun ψ := WithLp.toLp 2 fun (i, v, w, g) => (U (valueSlice g ψ)).ofLp (i, v, w)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, w, g⟩; change (U (valueSlice g ψ₁ + valueSlice g ψ₂)).ofLp _ = _; simp
  map_smul' r ψ := by ext ⟨i, v, w, g⟩; change (U (r • valueSlice g ψ)).ofLp _ = _; simp
  norm_map' ψ := by
    have hsplit : ∀ φ : Cslib.Quantum.ValueState ι V (W × G),
        ‖φ‖ ^ 2 = ∑ g : G, ‖valueSlice g φ‖ ^ 2 := fun φ => by
      simp only [EuclideanSpace.norm_sq_eq]
      let e : (ι × V × W × G) ≃ G × (ι × V × W) :=
        { toFun := fun (i, v, w, g) => (g, i, v, w)
          invFun := fun (g, i, v, w) => (i, v, w, g)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e (fun x => ‖φ.ofLp x‖ ^ 2)
        (fun q => ‖φ.ofLp (e.symm q)‖ ^ 2) (fun _ => rfl), Fintype.sum_prod_type]
      rfl
    have hsq : ‖(WithLp.toLp 2 fun (i, v, w, g) => (U (valueSlice g ψ)).ofLp (i, v, w) :
        Cslib.Quantum.ValueState ι V (W × G))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [hsplit, hsplit]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hval : valueSlice g (WithLp.toLp 2 fun (i, v, w, g) => (U (valueSlice g ψ)).ofLp
          (i, v, w) : Cslib.Quantum.ValueState ι V (W × G)) = U (valueSlice g ψ) := by
        ext ⟨i, v, w⟩; rfl
      rw [hval, U.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem valueSlice_runValue {ι V W G α : Type*} [Fintype ι] [Fintype V]
    [Fintype W] [Fintype G]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → Cslib.Quantum.ValueState ι V W →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V W)
    (ψ₀ : Cslib.Quantum.ValueState ι V (W × G)) (x : ι → α) (g : G) (t : ℕ) :
    valueSlice g (Cslib.Quantum.runValue step (fun s => valueControlled (U s)) ψ₀ x t) =
      Cslib.Quantum.runValue step U (valueSlice g ψ₀) x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Cslib.Quantum.runValue]
    change U (t + 1) (valueSlice g (Cslib.Quantum.valueOracle step x _)) = _
    rw [← ih]
    congr 1
    ext ⟨i, v, w⟩
    simp [valueSlice, Cslib.Quantum.valueOracle_apply]

private theorem runValue_smul {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → Cslib.Quantum.ValueState ι V W →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V W)
    (c : ℂ) (ψ₀ : Cslib.Quantum.ValueState ι V W) (x : ι → α) (t : ℕ) :
    Cslib.Quantum.runValue step U (c • ψ₀) x t = c • Cslib.Quantum.runValue step U ψ₀ x t := by
  induction t with
  | zero => exact map_smul (U 0) c ψ₀
  | succ t ih => simp only [Cslib.Quantum.runValue, ih, map_smul]

private theorem runValue_add {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    {step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)}
    {U U' : ℕ → Cslib.Quantum.ValueState ι V W →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V W}
    {T : ℕ} (h0 : U' 0 = LinearIsometry.id) (hsucc : ∀ r, U' (r + 1) = U (T + r + 1))
    (ψ₀ : Cslib.Quantum.ValueState ι V W) (x : ι → α) (r : ℕ) :
    Cslib.Quantum.runValue step U ψ₀ x (T + r) =
      Cslib.Quantum.runValue step U' (Cslib.Quantum.runValue step U ψ₀ x T) x r := by
  induction r with
  | zero => simp [Cslib.Quantum.runValue, h0]
  | succ r ih =>
    rw [show T + (r + 1) = T + r + 1 by omega, Cslib.Quantum.runValue, Cslib.Quantum.runValue, ih,
      hsucc]

private theorem runValue_congr {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    {step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)}
    {U U' : ℕ → Cslib.Quantum.ValueState ι V W →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V W}
    {T : ℕ} (h : ∀ s ≤ T, U s = U' s) (ψ₀ : Cslib.Quantum.ValueState ι V W) (x : ι → α) :
    Cslib.Quantum.runValue step U ψ₀ x T = Cslib.Quantum.runValue step U' ψ₀ x T := by
  induction T with
  | zero => simp [Cslib.Quantum.runValue, h 0 le_rfl]
  | succ T ih =>
    simp only [Cslib.Quantum.runValue, h (T + 1) le_rfl,
      ih (fun s hs => h s (hs.trans (Nat.le_succ T)))]

private def valueSwapPerm (ι V W : Type*) : Equiv.Perm (ι × V × W × (ι × V × W)) where
  toFun := fun (i, v, w, i', v', w') => (i', v', w', i, v, w)
  invFun := fun (i, v, w, i', v', w') => (i', v', w', i, v, w)
  left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl

/-- Tensor product of two initial states for sequential `ValueState` composition. -/
noncomputable def valuePairInit {ι V W : Type*}
    (ψ₁ ψ₂ : Cslib.Quantum.ValueState ι V W) :
    Cslib.Quantum.ValueState ι V (W × (ι × V × W)) :=
  WithLp.toLp 2 fun (i, v, w, q) => ψ₁.ofLp (i, v, w) * ψ₂.ofLp q

/-- Sequential composition of two `ValueState` algorithms `U₁` (`T₁` queries) and `U₂` (`T₂`
queries) on the same `(ι, V, W)`: runs `U₁` for `T₁` queries, swaps the two copies, and runs `U₂`
for `T₂` queries. -/
noncomputable def valueSeq {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W] (T₁ : ℕ)
    (U₁ U₂ : ℕ → Cslib.Quantum.ValueState ι V W →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V W) :
    ℕ → Cslib.Quantum.ValueState ι V (W × (ι × V × W)) →ₗᵢ[ℂ]
      Cslib.Quantum.ValueState ι V (W × (ι × V × W)) := fun t =>
  if t < T₁ then valueControlled (U₁ t)
  else if t = T₁ then
    (valueControlled (U₂ 0)).comp
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (valueSwapPerm ι V W)).toLinearIsometry.comp
        (valueControlled (U₁ T₁)))
  else valueControlled (U₂ (t - T₁))

theorem norm_valuePairInit {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    {ψ₁ ψ₂ : Cslib.Quantum.ValueState ι V W} (h1 : ‖ψ₁‖ = 1) (h2 : ‖ψ₂‖ = 1) :
    ‖valuePairInit ψ₁ ψ₂‖ = 1 := by
  have hsq : ‖valuePairInit ψ₁ ψ₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let e : (ι × V × W × (ι × V × W)) ≃ (ι × V × W) × (ι × V × W) :=
      { toFun := fun (i, v, w, q) => ((i, v, w), q)
        invFun := fun ((i, v, w), q) => (i, v, w, q)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e (fun x => ‖(valuePairInit ψ₁ ψ₂).ofLp x‖ ^ 2)
      (fun p => ‖ψ₁.ofLp p.1 * ψ₂.ofLp p.2‖ ^ 2) (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq,
      h1, h2]
    norm_num
  nlinarith [norm_nonneg (valuePairInit ψ₁ ψ₂)]

/-- Final state of `valueSeq` after `T₁ + T₂` queries is the product of the two final states. -/
theorem runValue_valueSeq {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T₁ T₂ : ℕ)
    (U₁ U₂ : ℕ → Cslib.Quantum.ValueState ι V W →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V W)
    (ψ₁ ψ₂ : Cslib.Quantum.ValueState ι V W) (x : ι → α) (i : ι) (v : V) (w : W)
    (q : ι × V × W) :
    (Cslib.Quantum.runValue step (valueSeq T₁ U₁ U₂) (valuePairInit ψ₁ ψ₂) x (T₁ + T₂)).ofLp
        (i, v, w, q) =
      (Cslib.Quantum.runValue step U₂ ψ₂ x T₂).ofLp (i, v, w) *
        (Cslib.Quantum.runValue step U₁ ψ₁ x T₁).ofLp q := by
  set F₁ := Cslib.Quantum.runValue step U₁ ψ₁ x T₁
  have hfirst (g) : valueSlice g (Cslib.Quantum.runValue step (fun s => valueControlled (U₁ s))
      (valuePairInit ψ₁ ψ₂) x T₁) = ψ₂.ofLp g • F₁ := by
    rw [valueSlice_runValue]
    have hsl : valueSlice g (valuePairInit ψ₁ ψ₂) = ψ₂.ofLp g • ψ₁ := by
      ext ⟨i', v', w'⟩; simp [valueSlice, valuePairInit, mul_comm]
    rw [hsl, runValue_smul]
  have hswap : Cslib.Quantum.runValue step (valueSeq T₁ U₁ U₂) (valuePairInit ψ₁ ψ₂) x T₁ =
      valueControlled (U₂ 0) ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (valueSwapPerm ι V W))
        (Cslib.Quantum.runValue step (fun s => valueControlled (U₁ s))
          (valuePairInit ψ₁ ψ₂) x T₁)) := by
    cases T₁ with
    | zero => simp [Cslib.Quantum.runValue, valueSeq]
    | succ T₁ =>
      rw [Cslib.Quantum.runValue, Cslib.Quantum.runValue,
        runValue_congr (U' := fun s => valueControlled (U₁ s))
          (fun s hs => by simp [valueSeq, show s < T₁ + 1 by omega])]
      simp [valueSeq]
  have hmid (g) : valueSlice g (Cslib.Quantum.runValue step (valueSeq T₁ U₁ U₂)
      (valuePairInit ψ₁ ψ₂) x T₁) = F₁.ofLp g • U₂ 0 ψ₂ := by
    rw [hswap]
    change U₂ 0 (valueSlice g _) = _
    rw [← map_smul]
    refine congrArg (U₂ 0) ?_
    ext ⟨i', v', w'⟩
    have h1 := congrArg (fun φ => φ.ofLp g) (hfirst (i', v', w'))
    simpa [valueSlice, valueSwapPerm, mul_comm] using h1
  have hsecond : Cslib.Quantum.runValue step (valueSeq T₁ U₁ U₂) (valuePairInit ψ₁ ψ₂) x
        (T₁ + T₂) =
      Cslib.Quantum.runValue step (fun r => valueControlled (if r = 0 then LinearIsometry.id
        else U₂ r)) (Cslib.Quantum.runValue step (valueSeq T₁ U₁ U₂) (valuePairInit ψ₁ ψ₂) x T₁)
        x T₂ :=
    runValue_add
      (by ext ψ ⟨i', v', w', g'⟩; rfl)
      (fun r => by simp [valueSeq, Nat.add_assoc]) _ _ _
  have hU₂ : Cslib.Quantum.runValue step (fun r => if r = 0 then LinearIsometry.id else U₂ r)
      (U₂ 0 ψ₂) x T₂ = Cslib.Quantum.runValue step U₂ ψ₂ x T₂ := by
    simpa [Cslib.Quantum.runValue] using
      (runValue_add (step := step) (U := U₂) (T := 0) (by simp) (fun _ => by simp) ψ₂ x T₂).symm
  have h := congrArg (fun φ => φ.ofLp (i, v, w))
    (valueSlice_runValue step (fun r => if r = 0 then LinearIsometry.id else U₂ r)
      (Cslib.Quantum.runValue step (valueSeq T₁ U₁ U₂) (valuePairInit ψ₁ ψ₂) x T₁) x q T₂)
  change (valueSlice q (Cslib.Quantum.runValue step (valueSeq T₁ U₁ U₂) (valuePairInit ψ₁ ψ₂)
    x (T₁ + T₂))).ofLp (i, v, w) = _
  rw [hsecond, h, hmid, runValue_smul, hU₂, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Product-event measurement probability for `valueSeq`. -/
theorem measureProb_runValue_valueSeq {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T₁ T₂ : ℕ)
    (U₁ U₂ : ℕ → Cslib.Quantum.ValueState ι V W →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V W)
    (ψ₁ ψ₂ : Cslib.Quantum.ValueState ι V W) (x : ι → α)
    (S₁ S₂ : Finset (ι × V × W)) :
    Cslib.Quantum.measureProb
        (Cslib.Quantum.runValue step (valueSeq T₁ U₁ U₂) (valuePairInit ψ₁ ψ₂) x (T₁ + T₂))
        (Finset.univ.filter fun p : ι × V × W × (ι × V × W) =>
          (p.1, p.2.1, p.2.2.1) ∈ S₂ ∧ p.2.2.2 ∈ S₁) =
      Cslib.Quantum.measureProb (Cslib.Quantum.runValue step U₂ ψ₂ x T₂) S₂ *
        Cslib.Quantum.measureProb (Cslib.Quantum.runValue step U₁ ψ₁ x T₁) S₁ := by
  rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb, Cslib.Quantum.measureProb]
  rw [Finset.sum_filter, Finset.sum_mul_sum]
  let e : (ι × V × W × (ι × V × W)) ≃ (ι × V × W) × (ι × V × W) :=
    { toFun := fun (i, v, w, q) => ((i, v, w), q)
      invFun := fun ((i, v, w), q) => (i, v, w, q)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e
    (fun p : ι × V × W × (ι × V × W) =>
      if (p.1, p.2.1, p.2.2.1) ∈ S₂ ∧ p.2.2.2 ∈ S₁ then
        ‖(Cslib.Quantum.runValue step (valueSeq T₁ U₁ U₂) (valuePairInit ψ₁ ψ₂) x
          (T₁ + T₂)).ofLp p‖ ^ 2
      else 0)
    (fun p => if p.1 ∈ S₂ ∧ p.2 ∈ S₁ then
      ‖(Cslib.Quantum.runValue step U₂ ψ₂ x T₂).ofLp p.1 *
        (Cslib.Quantum.runValue step U₁ ψ₁ x T₁).ofLp p.2‖ ^ 2 else 0)
    (fun ⟨i, v, w, q⟩ => by simp only [e, Equiv.coe_fn_mk, runValue_valueSeq]),
    Fintype.sum_prod_type]
  have hsplit : (∑ p₁ ∈ S₂, ∑ p₂ ∈ S₁,
      ‖(Cslib.Quantum.runValue step U₂ ψ₂ x T₂).ofLp p₁‖ ^ 2 *
        ‖(Cslib.Quantum.runValue step U₁ ψ₁ x T₁).ofLp p₂‖ ^ 2) =
      ∑ p₁ : ι × V × W, ∑ p₂ : ι × V × W,
        if p₁ ∈ S₂ ∧ p₂ ∈ S₁ then
          ‖(Cslib.Quantum.runValue step U₂ ψ₂ x T₂).ofLp p₁ *
            (Cslib.Quantum.runValue step U₁ ψ₁ x T₁).ofLp p₂‖ ^ 2
        else 0 := by
    symm
    rw [← Finset.sum_subset (Finset.subset_univ S₂) (fun p₁ _ hp₁ =>
      Finset.sum_eq_zero fun _ _ => by simp [hp₁])]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ S₁) (fun _ _ hp₂ => by simp [hp₂])]
    refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
    simp [hp₁, hp₂, mul_pow]
  exact hsplit.symm

/-! ### Boolean Quantum Majority Amplification (5 applications of `Cslib.Quantum.twice`) -/

/-- Iterative `2^m`-fold independent repetition of a Boolean quantum query algorithm via
`Cslib.Quantum.twice`. -/
private noncomputable def quantumRepeatPow2 {n : ℕ} :
    (m : ℕ) → {W : Type} → [Fintype W] → ℕ →
      (ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W) →
      Cslib.Quantum.State n W → (Fin n × Bool × W → Bool) →
      Σ (W' : Type) (_ : Fintype W'),
        (ℕ → Cslib.Quantum.State n W' →ₗᵢ[ℂ] Cslib.Quantum.State n W') ×
        Cslib.Quantum.State n W' × (Fin n × Bool × W' → Fin (2 ^ m) → Bool)
  | 0, W, inst, _, U, ψ₀, out => ⟨W, inst, U, ψ₀, fun q _ => out q⟩
  | m + 1, W, inst, T, U, ψ₀, out =>
    let ⟨W1, inst1, U1, ψ1, out1⟩ := quantumRepeatPow2 m T U ψ₀ out
    let : Fintype W1 := inst1
    let T1 := 2 ^ m * T
    let U2 := Cslib.Quantum.twice T1 U1
    let ψ2 := Cslib.Quantum.twiceInit ψ1
    let out2 : Fin n × Bool × (W1 × Cslib.Quantum.QueryBasis n W1) → Fin (2 ^ (m + 1)) → Bool :=
      fun (i, b, w, q) j =>
        if h : j.val < 2 ^ m then out1 (i, b, w) ⟨j.val, h⟩
        else out1 (Cslib.Quantum.QueryBasis.equiv q) ⟨j.val - 2 ^ m, by
          have hlt : j.val < 2 ^ m * 2 := by simpa [pow_succ] using j.isLt
          omega⟩
    ⟨W1 × Cslib.Quantum.QueryBasis n W1, inferInstance, U2, ψ2, out2⟩

/-- Exact i.i.d. outcome distribution of `quantumRepeatPow2 m`. -/
private theorem quantumRepeatPow2_spec {n : ℕ} (m : ℕ) {W : Type} [Fintype W]
    (T : ℕ) (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
    (ψ₀ : Cslib.Quantum.State n W) (hψ₀ : ‖ψ₀‖ = 1) (out : Fin n × Bool × W → Bool)
    (x : Cslib.BitString n) :
    let ⟨W', inst', U', ψ', out'⟩ := quantumRepeatPow2 m T U ψ₀ out
    let : Fintype W' := inst'
    ‖ψ'‖ = 1 ∧
      ∀ (v : Fin (2 ^ m) → Bool),
        Cslib.Quantum.measureProb (Cslib.Quantum.run U' ψ' x (2 ^ m * T))
          (Finset.univ.filter fun q => out' q = v) =
        ∏ j : Fin (2 ^ m),
          Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T)
            (Finset.univ.filter fun p => out p = v j) := by
  classical
  induction m with
  | zero =>
    dsimp only [quantumRepeatPow2]
    refine ⟨hψ₀, fun v => ?_⟩
    have h1 : 2 ^ 0 * T = T := by simp
    rw [h1, Finset.prod_eq_single (⟨0, Nat.one_pos⟩ : Fin (2 ^ 0))
      (fun j _ hj => absurd (Fin.ext (by have := j.isLt; omega)) hj)
      (fun h => absurd (Finset.mem_univ _) h)]
    congr 1; ext p
    simp only [Finset.mem_filter, funext_iff]
    exact ⟨fun h => ⟨h.1, h.2 ⟨0, Nat.one_pos⟩⟩,
      fun h => ⟨h.1, fun j => by
        have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := j.isLt; omega)
        rw [hj]; exact h.2⟩⟩
  | succ m ih =>
    obtain ⟨hnorm, hprod⟩ := ih
    dsimp only [quantumRepeatPow2]
    set res := quantumRepeatPow2 m T U ψ₀ out
    let _ : Fintype res.1 := res.2.1
    set U1 := res.2.2.1
    set ψ1 := res.2.2.2.1
    set out1 := res.2.2.2.2
    refine ⟨Cslib.Quantum.norm_twiceInit hnorm, fun v => ?_⟩
    have hT : 2 ^ (m + 1) * T = 2 ^ m * T + 2 ^ m * T := by rw [pow_succ]; ring
    rw [hT]
    let v1 : Fin (2 ^ m) → Bool := fun j => v ⟨j.val, by have := j.isLt; rw [pow_succ]; omega⟩
    let v2 : Fin (2 ^ m) → Bool := fun j => v ⟨j.val + 2 ^ m, by
      have := j.isLt; rw [pow_succ]; omega⟩
    let S1 : Finset (Fin n × Bool × res.1) := Finset.univ.filter fun p => out1 p = v1
    let S2 : Finset (Fin n × Bool × res.1) := Finset.univ.filter fun p => out1 p = v2
    have hfilt : (Finset.univ.filter fun
        q : Fin n × Bool × (res.1 × Cslib.Quantum.QueryBasis n res.1) =>
        (fun j : Fin (2 ^ (m + 1)) =>
          if h : j.val < 2 ^ m then out1 (q.1, q.2.1, q.2.2.1) ⟨j.val, h⟩
          else out1 (Cslib.Quantum.QueryBasis.equiv q.2.2.2) ⟨j.val - 2 ^ m, by
            have hlt : j.val < 2 ^ m * 2 := by simpa [pow_succ] using j.isLt
            omega⟩) = v) =
        Finset.univ.filter fun
          q : Fin n × Bool × (res.1 × Cslib.Quantum.QueryBasis n res.1) =>
          (q.1, q.2.1, q.2.2.1) ∈ S1 ∧
            Cslib.Quantum.QueryBasis.equiv q.2.2.2 ∈ S2 := by
      ext ⟨i, b, w, q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
      constructor
      · intro h
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j => ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j => ?_⟩⟩
        · have := h ⟨j.val, by have := j.isLt; rw [pow_succ]; omega⟩
          simpa [v1, j.isLt] using this
        · have := h ⟨j.val + 2 ^ m, by have := j.isLt; rw [pow_succ]; omega⟩
          have hnot : ¬ (j.val + 2 ^ m < 2 ^ m) := by omega
          simpa [v2, hnot] using this
      · rintro ⟨h1, h2⟩ j
        have h1' := congrFun (Finset.mem_filter.mp h1).2
        have h2' := congrFun (Finset.mem_filter.mp h2).2
        by_cases hj : j.val < 2 ^ m
        · simp only [hj, ↓reduceDIte]; exact h1' ⟨j.val, hj⟩
        · simp only [hj, ↓reduceDIte]
          have hsub : (j.val - 2 ^ m) + 2 ^ m = j.val := by omega
          have hlt : j.val < 2 ^ m * 2 := by simpa [pow_succ] using j.isLt
          simpa [v2, hsub] using h2' ⟨j.val - 2 ^ m, by omega⟩
    rw [hfilt]
    -- Use `run_twice` to factor the measurement probability into `measureProb S1 * measureProb S2`.
    have hfac : Cslib.Quantum.measureProb
          (Cslib.Quantum.run (Cslib.Quantum.twice (2 ^ m * T) U1)
            (Cslib.Quantum.twiceInit ψ1) x (2 ^ m * T + 2 ^ m * T))
          (Finset.univ.filter fun
            q : Fin n × Bool × (res.1 × Cslib.Quantum.QueryBasis n res.1) =>
            (q.1, q.2.1, q.2.2.1) ∈ S1 ∧
              Cslib.Quantum.QueryBasis.equiv q.2.2.2 ∈ S2) =
        Cslib.Quantum.measureProb (Cslib.Quantum.run U1 ψ1 x (2 ^ m * T)) S1 *
          Cslib.Quantum.measureProb (Cslib.Quantum.run U1 ψ1 x (2 ^ m * T)) S2 := by
      rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb, Cslib.Quantum.measureProb,
        Finset.sum_filter, Finset.sum_mul_sum]
      let e : (Fin n × Bool × (res.1 × Cslib.Quantum.QueryBasis n res.1)) ≃
          (Fin n × Bool × res.1) × (Fin n × Bool × res.1) :=
        { toFun := fun (i, b, w, q) => ((i, b, w), Cslib.Quantum.QueryBasis.equiv q)
          invFun := fun ((i, b, w), p) => (i, b, w, Cslib.Quantum.QueryBasis.equiv.symm p)
          left_inv := fun ⟨_, _, _, _⟩ => by simp
          right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => by simp }
      rw [Fintype.sum_equiv e
        (fun q : Fin n × Bool × (res.1 × Cslib.Quantum.QueryBasis n res.1) =>
          if (q.1, q.2.1, q.2.2.1) ∈ S1 ∧ Cslib.Quantum.QueryBasis.equiv q.2.2.2 ∈ S2 then
            ‖(Cslib.Quantum.run (Cslib.Quantum.twice (2 ^ m * T) U1)
              (Cslib.Quantum.twiceInit ψ1) x (2 ^ m * T + 2 ^ m * T)).ofLp q‖ ^ 2
          else 0)
        (fun p => if p.1 ∈ S1 ∧ p.2 ∈ S2 then
          ‖(Cslib.Quantum.run U1 ψ1 x (2 ^ m * T)).ofLp p.1 *
            (Cslib.Quantum.run U1 ψ1 x (2 ^ m * T)).ofLp p.2‖ ^ 2 else 0)
        (fun ⟨i, b, w, q⟩ => by
          simp only [e, Equiv.coe_fn_mk, Cslib.Quantum.run_twice]), Fintype.sum_prod_type]
      have hsplit : (∑ p₁ ∈ S1, ∑ p₂ ∈ S2,
          ‖(Cslib.Quantum.run U1 ψ1 x (2 ^ m * T)).ofLp p₁‖ ^ 2 *
            ‖(Cslib.Quantum.run U1 ψ1 x (2 ^ m * T)).ofLp p₂‖ ^ 2) =
          ∑ p₁ : Fin n × Bool × res.1, ∑ p₂ : Fin n × Bool × res.1,
            if p₁ ∈ S1 ∧ p₂ ∈ S2 then
              ‖(Cslib.Quantum.run U1 ψ1 x (2 ^ m * T)).ofLp p₁ *
                (Cslib.Quantum.run U1 ψ1 x (2 ^ m * T)).ofLp p₂‖ ^ 2
            else 0 := by
        symm
        rw [← Finset.sum_subset (Finset.subset_univ S1) (fun p₁ _ hp₁ =>
          Finset.sum_eq_zero fun _ _ => by simp [hp₁])]
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S2) (fun _ _ hp₂ => by simp [hp₂])]
        refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
        simp [hp₁, hp₂, mul_pow]
      exact hsplit.symm
    rw [hfac, hprod v1, hprod v2]
    -- Split the product over `Fin (2^(m+1))` into the lower and upper halves of size `2^m`.
    let e2 : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
      (finSumFinEquiv).trans (finCongr (by rw [pow_succ]; ring))
    rw [← Fintype.prod_equiv e2 _ _ (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hcast : e2 (Sum.inr j) = ⟨j.val + 2 ^ m, by have := j.isLt; rw [pow_succ]; omega⟩ := by
      apply Fin.ext; simp [e2, finSumFinEquiv]
    rw [hcast]

private theorem quantumRepeatPow2_five {n : ℕ} {W : Type} [Fintype W] (T : ℕ)
    (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
    (ψ₀ : Cslib.Quantum.State n W) (hψ₀ : ‖ψ₀‖ = 1) (out : Fin n × Bool × W → Bool) :
    ∃ (W' : Type) (_ : Fintype W')
      (U' : ℕ → Cslib.Quantum.State n W' →ₗᵢ[ℂ] Cslib.Quantum.State n W')
      (ψ' : Cslib.Quantum.State n W') (out' : Fin n × Bool × W' → Fin (2 * 16) → Bool),
      ‖ψ'‖ = 1 ∧ ∀ (x : Cslib.BitString n) (v : Fin (2 * 16) → Bool),
        Cslib.Quantum.measureProb (Cslib.Quantum.run U' ψ' x (32 * T))
          (Finset.univ.filter fun q => out' q = v) =
        ∏ j : Fin (2 * 16), Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T)
          (Finset.univ.filter fun p => out p = v j) := by
  let res := quantumRepeatPow2 5 T U ψ₀ out
  exact ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2,
    (quantumRepeatPow2_spec 5 T U ψ₀ hψ₀ out (fun _ => false)).1,
    fun x => (quantumRepeatPow2_spec 5 T U ψ₀ hψ₀ out x).2⟩

private lemma majority_quantum_err_le (k : ℕ) {n : ℕ} {W : Type} [Fintype W]
    (ψ : Cslib.Quantum.State n W) (out' : Fin n × Bool × W → Fin (2 * k) → Bool)
    (b : Bool) (qBool : PMF Bool)
    (hterm : ∀ v : Fin (2 * k) → Bool,
      Cslib.Quantum.measureProb ψ (Finset.univ.filter fun q => out' q = v) =
      ((Cslib.Probability.PMF.iid qBool (2 * k)) (fun i => decide (v i ≠ b))).toReal) :
    Cslib.Quantum.measureProb ψ
        (Finset.univ.filter fun q =>
          Cslib.BitString.strictMajorityOn Finset.univ (out' q) ≠ b) ≤
      ((Cslib.Probability.PMF.iid qBool (2 * k)).toOuterMeasure
        {v | k ≤ (Finset.univ.filter fun i => v i = true).card}).toReal := by
  classical
  have hpart : Cslib.Quantum.measureProb ψ
        (Finset.univ.filter fun q =>
          Cslib.BitString.strictMajorityOn Finset.univ (out' q) ≠ b) =
      ∑ v ∈ (Finset.univ : Finset (Fin (2 * k) → Bool)).filter
          (fun v => Cslib.BitString.strictMajorityOn Finset.univ v ≠ b),
        Cslib.Quantum.measureProb ψ (Finset.univ.filter fun q => out' q = v) := by
    simp_rw [Cslib.Quantum.measureProb]
    rw [← Finset.sum_biUnion (fun v1 _ v2 _ hne =>
      Finset.disjoint_filter.mpr fun q _ h1 h2 => hne (h1.symm.trans h2))]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨out' q, h, rfl⟩, fun ⟨_, h, he⟩ => he ▸ h⟩
  let eFlip : (Fin (2 * k) → Bool) ≃ (Fin (2 * k) → Bool) :=
    { toFun := fun v i => decide (v i ≠ b)
      invFun := fun e i => if e i then !b else b
      left_inv := fun v => funext fun i => by cases h1 : v i <;> cases b <;> simp [h1]
      right_inv := fun e => funext fun i => by cases h1 : e i <;> cases b <;> simp [h1] }
  rw [hpart, Finset.sum_congr rfl fun v _ => hterm v,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp only [Set.mem_ofPred_eq]
  have hflip_sum : (∑ a : Fin (2 * k) → Bool,
      if k ≤ (Finset.univ.filter fun i => a i = true).card
      then ((Cslib.Probability.PMF.iid qBool (2 * k)) a).toReal else 0) =
      ∑ v ∈ (Finset.univ : Finset (Fin (2 * k) → Bool)).filter
        (fun v => k ≤ (Finset.univ.filter fun i => eFlip v i = true).card),
        ((Cslib.Probability.PMF.iid qBool (2 * k)) (eFlip v)).toReal := by
    rw [← Fintype.sum_equiv eFlip
      (fun v => if k ≤ (Finset.univ.filter fun i => eFlip v i = true).card
        then ((Cslib.Probability.PMF.iid qBool (2 * k)) (eFlip v)).toReal else 0)
      (fun a => if k ≤ (Finset.univ.filter fun i => a i = true).card
        then ((Cslib.Probability.PMF.iid qBool (2 * k)) a).toReal else 0)
      (fun _ => rfl), Finset.sum_filter]
  refine le_trans ?_ (le_of_eq (hflip_sum.symm.trans (Finset.sum_congr rfl fun a _ => by
    split_ifs <;> rfl)))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
  intro v hv
  have hne := (Finset.mem_filter.mp hv).2
  have hcard := Cslib.BitString.card_filter_eq_le_half_of_strictMajorityOn_ne
    Finset.univ v b hne
  have hsp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun i : Fin (2 * k) => v i = b
  rw [Finset.card_univ, Fintype.card_fin] at hcard hsp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have heq : (Finset.univ.filter fun i : Fin (2 * k) => eFlip v i = true) =
      Finset.univ.filter fun i => ¬ v i = b := by
    ext i; simp [eFlip]
  rw [heq]; omega

/-- Amplifies a `T`-query Boolean quantum algorithm with error `≤ 1/3` to error `≤ 1/6` in
`32 * T` queries (via 5 applications of `Cslib.Quantum.twice` and majority voting). -/
theorem boolQuantumAmplify {n : ℕ} (f : Cslib.BooleanFunction n) {T : ℕ}
    (hT : ComputesBoolQuantum f T) :
    ∃ (W : Type) (_ : Fintype W)
      (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
      (ψ₀ : Cslib.Quantum.State n W) (out : Fin n × Bool × W → Bool),
      ‖ψ₀‖ = 1 ∧
        ∀ x : Cslib.BitString n,
          (5 / 6 : ℝ) ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x (32 * T))
            (Finset.univ.filter fun q => out q = f x) := by
  classical
  obtain ⟨W, _, U, ψ₀, out, hψ₀, hsucc⟩ := hT
  obtain ⟨W', inst', U', ψ', out', hnorm, hprod⟩ := quantumRepeatPow2_five T U ψ₀ hψ₀ out
  refine ⟨W', inst', U', ψ', fun q => Cslib.BitString.strictMajorityOn Finset.univ (out' q),
    hnorm, fun x => ?_⟩
  -- Define the Bernoulli PMF `qBool` of a single run failing on `x`.
  set p := Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T)
    (Finset.univ.filter fun q => out q = f x)
  have hp_le1 : p ≤ 1 := by
    have hu := Cslib.Quantum.measureProb_le_measureProb_univ (Cslib.Quantum.run U ψ₀ x T)
      (Finset.univ.filter fun q => out q = f x)
    rwa [Cslib.Quantum.measureProb_univ, Cslib.Quantum.norm_run, hψ₀, one_pow] at hu
  have hp_ge : 2 / 3 ≤ p := hsucc x
  have h1mp_nonneg : 0 ≤ 1 - p := by linarith
  have h1mp_le : 1 - p ≤ 1 / 3 := by linarith
  let qBool : PMF Bool := PMF.ofFintype (fun b : Bool =>
      ENNReal.ofReal (if b then 1 - p else p)) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add h1mp_nonneg (by linarith), sub_add_cancel, ENNReal.ofReal_one])
  have hq_true : (qBool true).toReal ≤ 1 / 3 := by
    simpa [qBool, ENNReal.toReal_ofReal h1mp_nonneg] using h1mp_le
  have htail := Cslib.Probability.PMF.iid_card_ge_le hq_true (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) 16
  -- Relate the quantum error probability of `strictMajorityOn` to the i.i.d. tail bound.
  have hcompl : 1 - Cslib.Quantum.measureProb (Cslib.Quantum.run U' ψ' x (32 * T))
        (Finset.univ.filter fun q =>
          Cslib.BitString.strictMajorityOn Finset.univ (out' q) = f x) =
      Cslib.Quantum.measureProb (Cslib.Quantum.run U' ψ' x (32 * T))
        (Finset.univ.filter fun q =>
          Cslib.BitString.strictMajorityOn Finset.univ (out' q) ≠ f x) := by
    have hsum : Cslib.Quantum.measureProb (Cslib.Quantum.run U' ψ' x (32 * T))
          (Finset.univ.filter fun q =>
            Cslib.BitString.strictMajorityOn Finset.univ (out' q) = f x) +
        Cslib.Quantum.measureProb (Cslib.Quantum.run U' ψ' x (32 * T))
          (Finset.univ.filter fun q =>
            Cslib.BitString.strictMajorityOn Finset.univ (out' q) ≠ f x) = 1 := by
      rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb, ← Finset.sum_union
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      have huniv : (Finset.univ.filter fun q =>
            Cslib.BitString.strictMajorityOn Finset.univ (out' q) = f x) ∪
          (Finset.univ.filter fun q =>
            Cslib.BitString.strictMajorityOn Finset.univ (out' q) ≠ f x) = Finset.univ := by
        ext q; simp [em]
      rw [huniv, ← Cslib.Quantum.measureProb, Cslib.Quantum.measureProb_univ,
        Cslib.Quantum.norm_run, hnorm, one_pow]
    linarith
  have herr_le : Cslib.Quantum.measureProb (Cslib.Quantum.run U' ψ' x (32 * T))
        (Finset.univ.filter fun q =>
          Cslib.BitString.strictMajorityOn Finset.univ (out' q) ≠ f x) ≤
      ((Cslib.Probability.PMF.iid qBool (2 * 16)).toOuterMeasure
        {v | 16 ≤ (Finset.univ.filter fun i => v i = true).card}).toReal := by
    refine majority_quantum_err_le 16 (Cslib.Quantum.run U' ψ' x (32 * T)) out' (f x) qBool
      fun v => ?_
    rw [hprod x v, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    change Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T)
        (Finset.univ.filter fun r => out r = v j) =
      (ENNReal.ofReal (if decide (v j ≠ f x) then 1 - p else p)).toReal
    by_cases hvj : v j = f x
    · simp only [hvj, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ENNReal.toReal_ofReal (by linarith)]
    · have hcompl1 : Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T)
          (Finset.univ.filter fun r => out r = v j) = 1 - p := by
        have hsum1 : Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T)
              (Finset.univ.filter fun r => out r = f x) +
            Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T)
              (Finset.univ.filter fun r => out r = v j) = 1 := by
          rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb, ← Finset.sum_union
            (Finset.disjoint_filter.mpr fun _ _ h1 h2 => hvj (h2.symm.trans h1))]
          have huniv : (Finset.univ.filter fun r => out r = f x) ∪
              (Finset.univ.filter fun r => out r = v j) = Finset.univ := by
            ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]
            cases ho : out r <;> cases hfx : f x <;> cases hvjc : v j <;> simp_all
          rw [huniv, ← Cslib.Quantum.measureProb, Cslib.Quantum.measureProb_univ,
            Cslib.Quantum.norm_run, hψ₀, one_pow]
        linarith
      simp only [hvj, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      rw [hcompl1, ENNReal.toReal_ofReal h1mp_nonneg]
  have hnum : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 16 ≤ 1 / 6 := by norm_num
  linarith

end QuantumHelpers


end Papers.arxiv_2507_00148
