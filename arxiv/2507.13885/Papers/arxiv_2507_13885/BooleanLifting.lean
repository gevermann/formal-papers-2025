module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin, "Quantum
   Pattern Matching with Wildcards", arXiv:2507.13885, https://arxiv.org/abs/2507.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13885.QuantumPrimitives
public import Papers.arxiv_2507_13885.ThresholdCounting
import Mathlib.Tactic.Linarith

/-!
# Boolean-to-Value Lifting for Quantum Query Algorithms

Lifts Boolean phase-oracle algorithms (`Cslib.Quantum.run`) on 1-lookup (`liftBoolean1`) and
2-lookup (`liftBoolean2`) derived predicates to exact `2 * T`-query and `4 * T`-query
`ValueAlg` algorithms over the self-inverse XOR oracle `xorStep enc`. Also packages lifted
Observation 3.1 (`thresholdTestVal1`, `thresholdTestVal2`) and single-shot verified Grover search
(`groverHitVal1`, `groverHitVal2`).
-/

public section

namespace Papers.arxiv_2507_13885

open Finset Real Cslib.Quantum Cslib Cslib.BitString

/-! ### Exact Boolean-to-Value Lifting (1-Lookup and 2-Lookup Predicates) -/

section BooleanLifting

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype D] {b : ℕ} {enc : D ↪ BitString b}

/-- Helper: lift a linear isometry `f` on `State M W` to `ValueState ι (BitString b)
((Fin M × Bool × W) × S)` acting on the `Fin M × Bool × W` slot when `(i, v, s) = (i₀, 0, s₀)`
and identity otherwise. -/
private noncomputable def liftBoolSector {M : ℕ} {W S : Type} [Fintype W]
    [Fintype S] [DecidableEq S] (i₀ : ι) (s₀ : S)
    (f : State M W →ₗᵢ[ℂ] State M W) :
    ValueState ι (BitString b) ((Fin M × Bool × W) × S) →ₗᵢ[ℂ]
      ValueState ι (BitString b) ((Fin M × Bool × W) × S) where
  toFun ψ := WithLp.toLp 2 fun (i, v, (q, s)) =>
    if (i, v, s) = (i₀, 0, s₀) then
      (f (WithLp.toLp 2 fun q' => ψ.ofLp (i₀, 0, (q', s₀)))).ofLp q
    else ψ.ofLp (i, v, (q, s))
  map_add' ψ φ := by
    ext ⟨i, v, ⟨q, s⟩⟩
    dsimp only [PiLp.add_apply]
    split_ifs with h
    · have hadd : (WithLp.toLp 2 fun q' =>
          ψ.ofLp (i₀, 0, (q', s₀)) + φ.ofLp (i₀, 0, (q', s₀)) : State M W) =
          (WithLp.toLp 2 fun q' => ψ.ofLp (i₀, 0, (q', s₀))) +
          (WithLp.toLp 2 fun q' => φ.ofLp (i₀, 0, (q', s₀))) := rfl
      rw [hadd, map_add]; rfl
    · rfl
  map_smul' c ψ := by
    ext ⟨i, v, ⟨q, s⟩⟩
    dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with h
    · have hsmul : (WithLp.toLp 2 fun q' =>
          c * ψ.ofLp (i₀, 0, (q', s₀)) : State M W) =
          c • (WithLp.toLp 2 fun q' => ψ.ofLp (i₀, 0, (q', s₀))) := rfl
      rw [hsmul, map_smul]; rfl
    · rfl
  norm_map' ψ := by
    let e : (ι × BitString b × ((Fin M × Bool × W) × S)) ≃
        (ι × BitString b × S) × (Fin M × Bool × W) :=
      { toFun := fun (i, v, (q, s)) => ((i, v, s), q)
        invFun := fun ((i, v, s), q) => (i, v, (q, s))
        left_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
    have hsq : ‖(WithLp.toLp 2 fun (i, v, (q, s)) =>
        if (i, v, s) = (i₀, 0, s₀) then
          (f (WithLp.toLp 2 fun q' => ψ.ofLp (i₀, 0, (q', s₀)))).ofLp q
        else ψ.ofLp (i, v, (q, s)) :
          ValueState ι (BitString b) ((Fin M × Bool × W) × S))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv e _
        (fun p => ‖if p.1 = (i₀, 0, s₀) then
          (f (WithLp.toLp 2 fun q' => ψ.ofLp (i₀, 0, (q', s₀)))).ofLp p.2
          else ψ.ofLp (p.1.1, p.1.2.1, (p.2, p.1.2.2))‖ ^ 2)
        (fun ⟨_, _, ⟨_, _⟩⟩ => rfl)]
      rw [Fintype.sum_equiv e _
        (fun p => ‖ψ.ofLp (p.1.1, p.1.2.1, (p.2, p.1.2.2))‖ ^ 2)
        (fun ⟨_, _, ⟨_, _⟩⟩ => rfl)]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : t = (i₀, 0, s₀)
      · subst ht
        simp only [↓reduceIte]
        have hn := congrArg (· ^ 2)
          (f.norm_map (WithLp.toLp 2 fun q' => ψ.ofLp (i₀, 0, (q', s₀))))
        simpa only [EuclideanSpace.norm_sq_eq] using hn
      · simp [ht]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Embed a Boolean state `φ : State M W` into the `(i₀, 0, s₀)` sector. -/
private noncomputable def embedBoolSector {M : ℕ} {W S : Type}
    [DecidableEq S] (i₀ : ι) (s₀ : S) (φ : State M W) :
    ValueState ι (BitString b) ((Fin M × Bool × W) × S) :=
  WithLp.toLp 2 fun (i, v, (q, s)) => if (i, v, s) = (i₀, 0, s₀) then φ.ofLp q else 0

omit [Nonempty ι] in
private theorem norm_embedBoolSector {M : ℕ} {W S : Type} [Fintype W]
    [Fintype S] [DecidableEq S] (i₀ : ι) (s₀ : S) (φ : State M W) :
    ‖embedBoolSector (b := b) i₀ s₀ φ‖ = ‖φ‖ := by
  let e : (ι × BitString b × ((Fin M × Bool × W) × S)) ≃
      (ι × BitString b × S) × (Fin M × Bool × W) :=
    { toFun := fun (i, v, (q, s)) => ((i, v, s), q)
      invFun := fun ((i, v, s), q) => (i, v, (q, s))
      left_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  have hsq : ‖embedBoolSector (b := b) i₀ s₀ φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, embedBoolSector]
    rw [Fintype.sum_equiv e _
      (fun p => ‖if p.1 = (i₀, 0, s₀) then φ.ofLp p.2 else 0‖ ^ 2)
      (fun ⟨_, _, ⟨_, _⟩⟩ => rfl), Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (i₀, 0, s₀) (fun t ht => by simp [ht])]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [Nonempty ι] in
private theorem liftBoolSector_embed {M : ℕ} {W S : Type} [Fintype W]
    [Fintype S] [DecidableEq S] (i₀ : ι) (s₀ : S)
    (f : State M W →ₗᵢ[ℂ] State M W) (φ : State M W) :
    liftBoolSector (b := b) i₀ s₀ f (embedBoolSector i₀ s₀ φ) =
      embedBoolSector i₀ s₀ (f φ) := by
  ext ⟨i, v, ⟨q, s⟩⟩
  simp only [liftBoolSector, embedBoolSector, LinearIsometry.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  split_ifs with h
  · rfl
  · rfl

/-- Lift ANY `T`-query Boolean quantum algorithm (`Cslib.Quantum.run`) evaluated on a 1-lookup
predicate `fun j => pred j (H (idx j))` to an exact `2 * T`-query `ValueAlg`. -/
noncomputable def ValueAlg.liftBoolean1 {M : ℕ} {W α : Type} [Fintype W] [DecidableEq W]
    (idx : Fin M → ι) (pred : Fin M → D → Bool)
    (T : ℕ) (U : ℕ → State M W →ₗᵢ[ℂ] State M W) (ψ₀ : State M W) (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin M × Bool × W → α) : ValueAlg ι D b enc α :=
  let i₀ : ι := Classical.arbitrary ι
  let route : Equiv.Perm (ι × BitString b × ((Fin M × Bool × W) × Unit)) :=
    { toFun := fun (i, v, (q, u)) => (Equiv.swap i₀ (idx q.1) i, v, (q, u))
      invFun := fun (i, v, (q, u)) => (Equiv.swap i₀ (idx q.1) i, v, (q, u))
      left_inv := fun ⟨i, v, ⟨q, u⟩⟩ => by simp
      right_inv := fun ⟨i, v, ⟨q, u⟩⟩ => by simp }
  let phaseG := diagPhase (κ := ι × BitString b × ((Fin M × Bool × W) × Unit))
    (fun (_, v, (q, _)) => q.2.1 = true ∧ ∃ d : D, enc d = v ∧ pred q.1 d = true)
  { Work := (Fin M × Bool × W) × Unit
    queries := 2 * T
    init := embedBoolSector i₀ () ψ₀
    norm_init := by rw [norm_embedBoolSector, hψ₀]
    unitaries := fun t =>
      if t = 0 then
        if T = 0 then liftBoolSector i₀ () (U 0)
        else (vPermute route).toLinearIsometry.comp (liftBoolSector i₀ () (U 0))
      else if t % 2 = 1 then
        phaseG.toLinearIsometry
      else if t < 2 * T then
        (vPermute route).toLinearIsometry.comp
          ((liftBoolSector i₀ () (U (t / 2))).comp (vPermute route).toLinearIsometry)
      else
        (liftBoolSector i₀ () (U T)).comp (vPermute route).toLinearIsometry
    readout := fun (_, _, (q, _)) => out q }

@[simp] theorem ValueAlg.queries_liftBoolean1 {M : ℕ} {W α : Type} [Fintype W] [DecidableEq W]
    (idx : Fin M → ι) (pred : Fin M → D → Bool)
    (T : ℕ) (U : ℕ → State M W →ₗᵢ[ℂ] State M W) (ψ₀ : State M W) (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin M × Bool × W → α) :
    (ValueAlg.liftBoolean1 (enc := enc) idx pred T U ψ₀ hψ₀ out).queries = 2 * T := by
  unfold ValueAlg.liftBoolean1; rfl

/-- Exact state simulation for `liftBoolean1`: after `2 * T` coherent XOR value queries, the
state equals `embedBoolSector i₀ () (run U ψ₀ (fun j => pred j (H (idx j))) T)`. -/
private theorem ValueAlg.finalState_liftBoolean1 {M : ℕ} {W α : Type} [Fintype W] [DecidableEq W]
    (idx : Fin M → ι) (pred : Fin M → D → Bool)
    (T : ℕ) (U : ℕ → State M W →ₗᵢ[ℂ] State M W) (ψ₀ : State M W) (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin M × Bool × W → α) (H : ι → D) :
    (ValueAlg.liftBoolean1 (enc := enc) idx pred T U ψ₀ hψ₀ out).finalState H =
      embedBoolSector (Classical.arbitrary ι) ()
        (run U ψ₀ (fun j => pred j (H (idx j))) T) := by
  let i₀ : ι := Classical.arbitrary ι
  let route : Equiv.Perm (ι × BitString b × ((Fin M × Bool × W) × Unit)) :=
    { toFun := fun (i, v, (q, u)) => (Equiv.swap i₀ (idx q.1) i, v, (q, u))
      invFun := fun (i, v, (q, u)) => (Equiv.swap i₀ (idx q.1) i, v, (q, u))
      left_inv := fun ⟨i, v, ⟨q, u⟩⟩ => by simp
      right_inv := fun ⟨i, v, ⟨q, u⟩⟩ => by simp }
  let phaseG := diagPhase (κ := ι × BitString b × ((Fin M × Bool × W) × Unit))
    (fun (_, v, (q, _)) => q.2.1 = true ∧ ∃ d : D, enc d = v ∧ pred q.1 d = true)
  -- Key 2-query identity: `route ∘ O_H ∘ phaseG ∘ O_H ∘ route` simulates `phaseOracle`.
  have h2step (φ : State M W) :
      vPermute route (valueOracle (xorStep enc) H (phaseG
        (valueOracle (xorStep enc) H (vPermute route (embedBoolSector i₀ () φ))))) =
        embedBoolSector i₀ () (phaseOracle (fun j => pred j (H (idx j))) φ) := by
    ext ⟨i, v, ⟨q, u⟩⟩
    have hzero_sub : (0 : BitString b) - enc (H (idx q.1)) = enc (H (idx q.1)) := by
      funext k
      change (false : Bool) - enc (H (idx q.1)) k = enc (H (idx q.1)) k
      cases enc (H (idx q.1)) k <;> rfl
    simp only [vPermute_apply, valueOracle_apply, xorStep_eq_addStep, addStep_apply, phaseG,
      diagPhase_apply, embedBoolSector, phaseOracle_apply, route, Equiv.coe_fn_symm_mk,
      Equiv.swap_apply_self, bitString_sub_sub, Prod.mk.injEq, and_true]
    by_cases hi : i = i₀
    · subst hi
      simp only [Equiv.swap_apply_left, true_and]
      by_cases hv : v = 0
      · subst hv
        simp only [↓reduceIte, hzero_sub]
        by_cases hctrl : q.2.1 = true
        · by_cases hp : pred q.1 (H (idx q.1)) = true <;>
            simp [hctrl, hp]
        · simp [hctrl]
      · simp [hv]
    · simp [hi]
  let U1 : ℕ → ValueState ι (BitString b) ((Fin M × Bool × W) × Unit) →ₗᵢ[ℂ]
      ValueState ι (BitString b) ((Fin M × Bool × W) × Unit) := fun t =>
    if t = 0 then
      if T = 0 then liftBoolSector i₀ () (U 0)
      else (vPermute route).toLinearIsometry.comp (liftBoolSector i₀ () (U 0))
    else if t % 2 = 1 then
      phaseG.toLinearIsometry
    else if t < 2 * T then
      (vPermute route).toLinearIsometry.comp
        ((liftBoolSector i₀ () (U (t / 2))).comp (vPermute route).toLinearIsometry)
    else
      (liftBoolSector i₀ () (U T)).comp (vPermute route).toLinearIsometry
  change runValue (xorStep enc) U1 (embedBoolSector i₀ () ψ₀) H (2 * T) = _
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp only [Nat.mul_zero, runValue, run, U1, ↓reduceIte, liftBoolSector_embed]
    rfl
  · -- By induction on `k < T`, after `2 * k` queries the state is `route (embed (run k))`.
    have hstep : ∀ k : ℕ, k < T →
        runValue (xorStep enc) U1 (embedBoolSector i₀ () ψ₀) H (2 * k) =
          vPermute route (embedBoolSector i₀ () (run U ψ₀ (fun j => pred j (H (idx j))) k)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [runValue, run, U1, ↓reduceIte, show T ≠ 0 by omega,
          LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometryEquiv.coe_toLinearIsometry, liftBoolSector_embed]
      | succ k ih =>
        intro hk
        have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2k, runValue, runValue, ih (by omega)]
        have hU1 : U1 (2 * k + 1) = phaseG.toLinearIsometry := by
          simp only [U1, show 2 * k + 1 ≠ 0 by omega, show (2 * k + 1) % 2 = 1 by omega,
            ↓reduceIte]
        have hU2 : U1 ((2 * k + 1) + 1) =
            (vPermute route).toLinearIsometry.comp
              ((liftBoolSector i₀ () (U (k + 1))).comp (vPermute route).toLinearIsometry) := by
          have hne0 : (2 * k + 1) + 1 ≠ 0 := by omega
          have hmod : ((2 * k + 1) + 1) % 2 ≠ 1 := by omega
          have hlt : (2 * k + 1) + 1 < 2 * T := by omega
          have hdiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
          simp only [U1, hne0, ↓reduceIte, hmod, hlt, hdiv]
        rw [hU1, hU2]
        simp only [LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometryEquiv.coe_toLinearIsometry, h2step, liftBoolSector_embed, run]
    -- Final step from `2 * (T - 1)` to `2 * T`.
    have h2T : 2 * T = (2 * (T - 1) + 1) + 1 := by omega
    rw [h2T, runValue, runValue, hstep (T - 1) (by omega)]
    have hU1 : U1 (2 * (T - 1) + 1) = phaseG.toLinearIsometry := by
      simp only [U1, show 2 * (T - 1) + 1 ≠ 0 by omega,
        show (2 * (T - 1) + 1) % 2 = 1 by omega, ↓reduceIte]
    have hU2 : U1 ((2 * (T - 1) + 1) + 1) =
        (liftBoolSector i₀ () (U T)).comp (vPermute route).toLinearIsometry := by
      have hne0 : (2 * (T - 1) + 1) + 1 ≠ 0 := by omega
      have hmod : ((2 * (T - 1) + 1) + 1) % 2 ≠ 1 := by omega
      have hnlt : ¬ ((2 * (T - 1) + 1) + 1 < 2 * T) := by omega
      simp only [U1, hne0, ↓reduceIte, hmod, hnlt]
    rw [hU1, hU2]
    simp only [LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, h2step, liftBoolSector_embed]
    have hTsub : T - 1 + 1 = T := Nat.sub_add_cancel hTpos
    conv_rhs => rw [← hTsub, run]
    rw [hTsub]

/-- Exact probability preservation for `liftBoolean1`. -/
theorem ValueAlg.prob_liftBoolean1 {M : ℕ} {W α : Type} [Fintype W] [DecidableEq W]
    (idx : Fin M → ι) (pred : Fin M → D → Bool)
    (T : ℕ) (U : ℕ → State M W →ₗᵢ[ℂ] State M W) (ψ₀ : State M W) (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin M × Bool × W → α) (H : ι → D) (P : α → Prop) [DecidablePred P] :
    (ValueAlg.liftBoolean1 (enc := enc) idx pred T U ψ₀ hψ₀ out).prob H P =
      measureProb (run U ψ₀ (fun j => pred j (H (idx j))) T)
        (univ.filter fun q => P (out q)) := by
  let e : (ι × BitString b × ((Fin M × Bool × W) × Unit)) ≃
      (ι × BitString b × Unit) × (Fin M × Bool × W) :=
    { toFun := fun (i, v, (q, u)) => ((i, v, u), q)
      invFun := fun ((i, v, u), q) => (i, v, (q, u))
      left_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  rw [ValueAlg.prob_eq_measureProb]
  unfold measureProb
  rw [sum_filter, sum_filter]
  change ∑ a : ι × BitString b × ((Fin M × Bool × W) × Unit),
      (if P (out a.2.2.1) then
        ‖((ValueAlg.liftBoolean1 (enc := enc) idx pred T U ψ₀ hψ₀ out).finalState H).ofLp a‖ ^ 2
      else 0) = _
  rw [Fintype.sum_equiv e _
    (fun p => if P (out p.2) then
      ‖if p.1 = (Classical.arbitrary ι, 0, ()) then
        (run U ψ₀ (fun j => pred j (H (idx j))) T).ofLp p.2 else 0‖ ^ 2 else 0)
    (fun ⟨i, v, ⟨q, u⟩⟩ => by
      dsimp only [e, Equiv.coe_fn_mk]
      by_cases hP : P (out q)
      · simp only [hP, ↓reduceIte]
        exact congrArg (fun φ : ValueState ι (BitString b) ((Fin M × Bool × W) × Unit) =>
            ‖φ.ofLp (i, v, (q, u))‖ ^ 2)
          (ValueAlg.finalState_liftBoolean1 (enc := enc) idx pred T U ψ₀ hψ₀ out H)
      · simp only [hP, ↓reduceIte])]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (Classical.arbitrary ι, 0, ()) (fun t ht => by
    refine sum_eq_zero fun q _ => ?_
    by_cases hP : P (out q) <;> simp [hP, ht])]
  simp

/-- Lift ANY `T`-query Boolean quantum algorithm (`Cslib.Quantum.run`) evaluated on a 2-lookup
predicate `fun j => pred j (H (idx₁ j)) (H (idx₂ j))` to an exact `4 * T`-query `ValueAlg`. -/
noncomputable def ValueAlg.liftBoolean2 {M : ℕ} {W α : Type} [Fintype W] [DecidableEq W]
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (T : ℕ) (U : ℕ → State M W →ₗᵢ[ℂ] State M W) (ψ₀ : State M W) (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin M × Bool × W → α) : ValueAlg ι D b enc α :=
  let i₀ : ι := Classical.arbitrary ι
  let route1 : Equiv.Perm (ι × BitString b × ((Fin M × Bool × W) × BitString b)) :=
    { toFun := fun (i, v, (q, s)) => (Equiv.swap i₀ (idx₁ q.1) i, v, (q, s))
      invFun := fun (i, v, (q, s)) => (Equiv.swap i₀ (idx₁ q.1) i, v, (q, s))
      left_inv := fun ⟨i, v, ⟨q, s⟩⟩ => by simp
      right_inv := fun ⟨i, v, ⟨q, s⟩⟩ => by simp }
  let route12 : Equiv.Perm (ι × BitString b × ((Fin M × Bool × W) × BitString b)) :=
    { toFun := fun (i, v, (q, s)) =>
        (Equiv.swap i₀ (idx₂ q.1) (Equiv.swap i₀ (idx₁ q.1) i), s, (q, v))
      invFun := fun (i, v, (q, s)) =>
        (Equiv.swap i₀ (idx₁ q.1) (Equiv.swap i₀ (idx₂ q.1) i), s, (q, v))
      left_inv := fun ⟨i, v, ⟨q, s⟩⟩ => by simp
      right_inv := fun ⟨i, v, ⟨q, s⟩⟩ => by simp }
  let phaseG := diagPhase (κ := ι × BitString b × ((Fin M × Bool × W) × BitString b))
    (fun (_, v, (q, s)) => q.2.1 = true ∧
      ∃ d₁ d₂ : D, enc d₁ = s ∧ enc d₂ = v ∧ pred q.1 d₁ d₂ = true)
  { Work := (Fin M × Bool × W) × BitString b
    queries := 4 * T
    init := embedBoolSector i₀ 0 ψ₀
    norm_init := by rw [norm_embedBoolSector, hψ₀]
    unitaries := fun t =>
      if t = 0 then
        if T = 0 then liftBoolSector i₀ 0 (U 0)
        else (vPermute route1).toLinearIsometry.comp (liftBoolSector i₀ 0 (U 0))
      else if t % 4 = 1 then
        (vPermute route12).toLinearIsometry
      else if t % 4 = 2 then
        phaseG.toLinearIsometry
      else if t % 4 = 3 then
        (vPermute route12.symm).toLinearIsometry
      else if t < 4 * T then
        (vPermute route1).toLinearIsometry.comp
          ((liftBoolSector i₀ 0 (U (t / 4))).comp (vPermute route1).toLinearIsometry)
      else
        (liftBoolSector i₀ 0 (U T)).comp (vPermute route1).toLinearIsometry
    readout := fun (_, _, (q, _)) => out q }

@[simp] theorem ValueAlg.queries_liftBoolean2 {M : ℕ} {W α : Type} [Fintype W] [DecidableEq W]
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (T : ℕ) (U : ℕ → State M W →ₗᵢ[ℂ] State M W) (ψ₀ : State M W) (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin M × Bool × W → α) :
    (ValueAlg.liftBoolean2 (enc := enc) idx₁ idx₂ pred T U ψ₀ hψ₀ out).queries = 4 * T := by
  unfold ValueAlg.liftBoolean2; rfl

/-- Exact state simulation for `liftBoolean2`: after `4 * T` coherent XOR value queries, the
state equals `embedBoolSector i₀ 0 (run U ψ₀ (fun j => pred j (H (idx₁ j)) (H (idx₂ j))) T)`. -/
private theorem ValueAlg.finalState_liftBoolean2 {M : ℕ} {W α : Type} [Fintype W] [DecidableEq W]
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (T : ℕ) (U : ℕ → State M W →ₗᵢ[ℂ] State M W) (ψ₀ : State M W) (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin M × Bool × W → α) (H : ι → D) :
    (ValueAlg.liftBoolean2 (enc := enc) idx₁ idx₂ pred T U ψ₀ hψ₀ out).finalState H =
      embedBoolSector (Classical.arbitrary ι) 0
        (run U ψ₀ (fun j => pred j (H (idx₁ j)) (H (idx₂ j))) T) := by
  let i₀ : ι := Classical.arbitrary ι
  let route1 : Equiv.Perm (ι × BitString b × ((Fin M × Bool × W) × BitString b)) :=
    { toFun := fun (i, v, (q, s)) => (Equiv.swap i₀ (idx₁ q.1) i, v, (q, s))
      invFun := fun (i, v, (q, s)) => (Equiv.swap i₀ (idx₁ q.1) i, v, (q, s))
      left_inv := fun ⟨i, v, ⟨q, s⟩⟩ => by simp
      right_inv := fun ⟨i, v, ⟨q, s⟩⟩ => by simp }
  let route12 : Equiv.Perm (ι × BitString b × ((Fin M × Bool × W) × BitString b)) :=
    { toFun := fun (i, v, (q, s)) =>
        (Equiv.swap i₀ (idx₂ q.1) (Equiv.swap i₀ (idx₁ q.1) i), s, (q, v))
      invFun := fun (i, v, (q, s)) =>
        (Equiv.swap i₀ (idx₁ q.1) (Equiv.swap i₀ (idx₂ q.1) i), s, (q, v))
      left_inv := fun ⟨i, v, ⟨q, s⟩⟩ => by simp
      right_inv := fun ⟨i, v, ⟨q, s⟩⟩ => by simp }
  let phaseG := diagPhase (κ := ι × BitString b × ((Fin M × Bool × W) × BitString b))
    (fun (_, v, (q, s)) => q.2.1 = true ∧
      ∃ d₁ d₂ : D, enc d₁ = s ∧ enc d₂ = v ∧ pred q.1 d₁ d₂ = true)
  -- Key 4-query identity simulating one Boolean phase query.
  have h4step (φ : State M W) :
      vPermute route1 (valueOracle (xorStep enc) H (vPermute route12.symm
        (valueOracle (xorStep enc) H (phaseG (valueOracle (xorStep enc) H
          (vPermute route12 (valueOracle (xorStep enc) H
            (vPermute route1 (embedBoolSector i₀ 0 φ))))))))) =
        embedBoolSector i₀ 0 (phaseOracle (fun j => pred j (H (idx₁ j)) (H (idx₂ j))) φ) := by
    ext ⟨i, v, ⟨q, s⟩⟩
    have hzero_sub (a : BitString b) : (0 : BitString b) - a = a := by
      funext k
      change (false : Bool) - a k = a k
      cases a k <;> rfl
    simp only [vPermute_apply, valueOracle_apply, xorStep_eq_addStep, addStep_apply, phaseG,
      diagPhase_apply, embedBoolSector, phaseOracle_apply, route1, route12, Equiv.coe_fn_symm_mk,
      Equiv.coe_fn_mk, Equiv.symm_symm, Equiv.swap_apply_self, bitString_sub_sub, Prod.mk.injEq]
    by_cases hi : i = i₀
    · subst hi
      simp only [Equiv.swap_apply_left, true_and]
      by_cases hv : v = 0
      · subst hv
        by_cases hs : s = 0
        · subst hs
          simp only [hzero_sub]
          by_cases hctrl : q.2.1 = true
          · by_cases hp : pred q.1 (H (idx₁ q.1)) (H (idx₂ q.1)) = true <;>
              simp [hctrl, hp]
          · simp [hctrl]
        · simp [hs]
      · simp [hv]
    · simp [hi]
  let U2 : ℕ → ValueState ι (BitString b) ((Fin M × Bool × W) × BitString b) →ₗᵢ[ℂ]
      ValueState ι (BitString b) ((Fin M × Bool × W) × BitString b) := fun t =>
    if t = 0 then
      if T = 0 then liftBoolSector i₀ 0 (U 0)
      else (vPermute route1).toLinearIsometry.comp (liftBoolSector i₀ 0 (U 0))
    else if t % 4 = 1 then
      (vPermute route12).toLinearIsometry
    else if t % 4 = 2 then
      phaseG.toLinearIsometry
    else if t % 4 = 3 then
      (vPermute route12.symm).toLinearIsometry
    else if t < 4 * T then
      (vPermute route1).toLinearIsometry.comp
        ((liftBoolSector i₀ 0 (U (t / 4))).comp (vPermute route1).toLinearIsometry)
    else
      (liftBoolSector i₀ 0 (U T)).comp (vPermute route1).toLinearIsometry
  change runValue (xorStep enc) U2 (embedBoolSector i₀ 0 ψ₀) H (4 * T) = _
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp only [Nat.mul_zero, runValue, run, U2, ↓reduceIte, liftBoolSector_embed]
    rfl
  · have hstep : ∀ k : ℕ, k < T →
        runValue (xorStep enc) U2 (embedBoolSector i₀ 0 ψ₀) H (4 * k) =
          vPermute route1 (embedBoolSector i₀ 0
            (run U ψ₀ (fun j => pred j (H (idx₁ j)) (H (idx₂ j))) k)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [runValue, run, U2, ↓reduceIte, show T ≠ 0 by omega,
          LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometryEquiv.coe_toLinearIsometry, liftBoolSector_embed]
      | succ k ih =>
        intro hk
        have h4k : 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 := by omega
        rw [h4k, runValue, runValue, runValue, runValue, ih (by omega)]
        have hU1 : U2 (4 * k + 1) = (vPermute route12).toLinearIsometry := by
          dsimp only [U2]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have hU2 : U2 ((4 * k + 1) + 1) = phaseG.toLinearIsometry := by
          dsimp only [U2]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hU3 : U2 (((4 * k + 1) + 1) + 1) =
            (vPermute route12.symm).toLinearIsometry := by
          dsimp only [U2]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
        have hU4 : U2 ((((4 * k + 1) + 1) + 1) + 1) =
            (vPermute route1).toLinearIsometry.comp
              ((liftBoolSector i₀ 0 (U (k + 1))).comp (vPermute route1).toLinearIsometry) := by
          dsimp only [U2]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega),
            show ((((4 * k + 1) + 1) + 1) + 1) / 4 = k + 1 by omega]
        rw [hU1, hU2, hU3, hU4]
        simp only [LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometryEquiv.coe_toLinearIsometry, h4step, liftBoolSector_embed, run]
    have h4T : 4 * T = (((4 * (T - 1) + 1) + 1) + 1) + 1 := by omega
    rw [h4T, runValue, runValue, runValue, runValue, hstep (T - 1) (by omega)]
    have hU1 : U2 (4 * (T - 1) + 1) = (vPermute route12).toLinearIsometry := by
      dsimp only [U2]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hU2 : U2 ((4 * (T - 1) + 1) + 1) = phaseG.toLinearIsometry := by
      dsimp only [U2]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have hU3 : U2 (((4 * (T - 1) + 1) + 1) + 1) =
        (vPermute route12.symm).toLinearIsometry := by
      dsimp only [U2]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    have hU4 : U2 ((((4 * (T - 1) + 1) + 1) + 1) + 1) =
        (liftBoolSector i₀ 0 (U T)).comp (vPermute route1).toLinearIsometry := by
      dsimp only [U2]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hU1, hU2, hU3, hU4]
    simp only [LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, h4step, liftBoolSector_embed]
    have hTsub : T - 1 + 1 = T := Nat.sub_add_cancel hTpos
    conv_rhs => rw [← hTsub, run]
    rw [hTsub]

/-- Exact probability preservation for `liftBoolean2`. -/
theorem ValueAlg.prob_liftBoolean2 {M : ℕ} {W α : Type} [Fintype W] [DecidableEq W]
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (T : ℕ) (U : ℕ → State M W →ₗᵢ[ℂ] State M W) (ψ₀ : State M W) (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin M × Bool × W → α) (H : ι → D) (P : α → Prop) [DecidablePred P] :
    (ValueAlg.liftBoolean2 (enc := enc) idx₁ idx₂ pred T U ψ₀ hψ₀ out).prob H P =
      measureProb (run U ψ₀ (fun j => pred j (H (idx₁ j)) (H (idx₂ j))) T)
        (univ.filter fun q => P (out q)) := by
  let e : (ι × BitString b × ((Fin M × Bool × W) × BitString b)) ≃
      (ι × BitString b × BitString b) × (Fin M × Bool × W) :=
    { toFun := fun (i, v, (q, s)) => ((i, v, s), q)
      invFun := fun ((i, v, s), q) => (i, v, (q, s))
      left_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  rw [ValueAlg.prob_eq_measureProb]
  unfold measureProb
  rw [sum_filter, sum_filter]
  change ∑ a : ι × BitString b × ((Fin M × Bool × W) × BitString b),
      (if P (out a.2.2.1) then
        ‖((ValueAlg.liftBoolean2 (enc := enc) idx₁ idx₂ pred T U ψ₀ hψ₀ out).finalState H).ofLp
          a‖ ^ 2
      else 0) = _
  rw [Fintype.sum_equiv e _
    (fun p => if P (out p.2) then
      ‖if p.1 = (Classical.arbitrary ι, 0, 0) then
        (run U ψ₀ (fun j => pred j (H (idx₁ j)) (H (idx₂ j))) T).ofLp p.2 else 0‖ ^ 2 else 0)
    (fun ⟨i, v, ⟨q, s⟩⟩ => by
      dsimp only [e, Equiv.coe_fn_mk]
      by_cases hP : P (out q)
      · simp only [hP, ↓reduceIte]
        exact congrArg (fun φ : ValueState ι (BitString b) ((Fin M × Bool × W) × BitString b) =>
            ‖φ.ofLp (i, v, (q, s))‖ ^ 2)
          (ValueAlg.finalState_liftBoolean2 (enc := enc) idx₁ idx₂ pred T U ψ₀ hψ₀ out H)
      · simp only [hP, ↓reduceIte])]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (Classical.arbitrary ι, 0, 0) (fun t ht => by
    refine sum_eq_zero fun q _ => ?_
    by_cases hP : P (out q) <;> simp [hP, ht])]
  simp

/-- Observation 3.1 lifted to 1-lookup predicates on a `ValueAlg` oracle
(`queries = 2 * samplingQueries`). -/
noncomputable def thresholdTestVal1 {M : ℕ} (hM : 0 < M) (idx : Fin M → ι) (pred : Fin M → D → Bool)
    (β : ℝ) (hβ : 0 < β) (δ : ℝ) : ValueAlg ι D b enc Bool := by
  classical
  exact ValueAlg.liftBoolean1 (enc := enc) idx pred (samplingQueries M β δ)
    (samplingAlg M β δ) (samplingInit M hM β hβ δ) (norm_samplingInit hM hβ δ)
    (fun p => decide (p ∈ samplingAccept M β δ))

/-- Observation 3.1 lifted to 2-lookup predicates on a `ValueAlg` oracle
(`queries = 4 * samplingQueries`). -/
noncomputable def thresholdTestVal2 {M : ℕ} (hM : 0 < M) (idx₁ idx₂ : Fin M → ι)
    (pred : Fin M → D → D → Bool) (β : ℝ) (hβ : 0 < β) (δ : ℝ) : ValueAlg ι D b enc Bool := by
  classical
  exact ValueAlg.liftBoolean2 (enc := enc) idx₁ idx₂ pred (samplingQueries M β δ)
    (samplingAlg M β δ) (samplingInit M hM β hβ δ) (norm_samplingInit hM hβ δ)
    (fun p => decide (p ∈ samplingAccept M β δ))

@[simp] theorem queries_thresholdTestVal1 {M : ℕ} (hM : 0 < M) (idx : Fin M → ι)
    (pred : Fin M → D → Bool) (β : ℝ) (hβ : 0 < β) (δ : ℝ) :
    (thresholdTestVal1 (enc := enc) hM idx pred β hβ δ).queries = 2 * samplingQueries M β δ := by
  unfold thresholdTestVal1; exact ValueAlg.queries_liftBoolean1 ..

@[simp] theorem queries_thresholdTestVal2 {M : ℕ} (hM : 0 < M) (idx₁ idx₂ : Fin M → ι)
    (pred : Fin M → D → D → Bool) (β : ℝ) (hβ : 0 < β) (δ : ℝ) :
    (thresholdTestVal2 (enc := enc) hM idx₁ idx₂ pred β hβ δ).queries =
      4 * samplingQueries M β δ := by
  unfold thresholdTestVal2; exact ValueAlg.queries_liftBoolean2 ..

theorem thresholdTestVal1_spec {M : ℕ} (hM : 0 < M) (idx : Fin M → ι) (pred : Fin M → D → Bool)
    {β δ : ℝ} (hβ : 0 < β) (hβM : β ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((thresholdTestVal1 (enc := enc) hM idx pred β hβ δ).queries : ℝ) ≤
      46080002 * Real.sqrt ((M : ℝ) / β) * (Real.log (1 / δ) + 1) ∧
    (∀ H : ι → D, (weight (fun j => pred j (H (idx j))) : ℝ) ≤ β →
      (thresholdTestVal1 (enc := enc) hM idx pred β hβ δ).prob H (· = true) ≤ δ) ∧
    (∀ H : ι → D, (3 / 2 : ℝ) * β ≤ (weight (fun j => pred j (H (idx j))) : ℝ) →
      1 - δ ≤ (thresholdTestVal1 (enc := enc) hM idx pred β hβ δ).prob H (· = true)) := by
  classical
  obtain ⟨_, hq, hlo, hhi⟩ := observation_sampling_three_halves hM hβ hβM hδ0 hδ1
  refine ⟨?_, ?_, ?_⟩
  · change ((2 * samplingQueries M β δ : ℕ) : ℝ) ≤ _
    push_cast
    linarith
  · intro H hwt
    rw [thresholdTestVal1, ValueAlg.prob_liftBoolean1]
    have hf : (univ.filter fun q => decide (q ∈ samplingAccept M β δ) = true) =
        samplingAccept M β δ := by ext q; simp
    rw [hf]
    exact hlo _ hwt
  · intro H hwt
    rw [thresholdTestVal1, ValueAlg.prob_liftBoolean1]
    have hf : (univ.filter fun q => decide (q ∈ samplingAccept M β δ) = true) =
        samplingAccept M β δ := by ext q; simp
    rw [hf]
    exact hhi _ hwt

theorem thresholdTestVal2_spec {M : ℕ} (hM : 0 < M) (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D →
    Bool)
    {β δ : ℝ} (hβ : 0 < β) (hβM : β ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((thresholdTestVal2 (enc := enc) hM idx₁ idx₂ pred β hβ δ).queries : ℝ) ≤
      92160004 * Real.sqrt ((M : ℝ) / β) * (Real.log (1 / δ) + 1) ∧
    (∀ H : ι → D, (weight (fun j => pred j (H (idx₁ j)) (H (idx₂ j))) : ℝ) ≤ β →
      (thresholdTestVal2 (enc := enc) hM idx₁ idx₂ pred β hβ δ).prob H (· = true) ≤ δ) ∧
    (∀ H : ι → D, (3 / 2 : ℝ) * β ≤ (weight (fun j => pred j (H (idx₁ j)) (H (idx₂ j))) : ℝ) →
      1 - δ ≤ (thresholdTestVal2 (enc := enc) hM idx₁ idx₂ pred β hβ δ).prob H (· = true)) := by
  classical
  obtain ⟨_, hq, hlo, hhi⟩ := observation_sampling_three_halves hM hβ hβM hδ0 hδ1
  refine ⟨?_, ?_, ?_⟩
  · change ((4 * samplingQueries M β δ : ℕ) : ℝ) ≤ _
    push_cast
    linarith
  · intro H hwt
    rw [thresholdTestVal2, ValueAlg.prob_liftBoolean2]
    have hf : (univ.filter fun q => decide (q ∈ samplingAccept M β δ) = true) =
        samplingAccept M β δ := by ext q; simp
    rw [hf]
    exact hlo _ hwt
  · intro H hwt
    rw [thresholdTestVal2, ValueAlg.prob_liftBoolean2]
    have hf : (univ.filter fun q => decide (q ∈ samplingAccept M β δ) = true) =
        samplingAccept M β δ := by ext q; simp
    rw [hf]
    exact hhi _ hwt

/-- Single-shot verified Grover search on a 1-lookup predicate using iteration range `m`:
returns `some j` (guaranteed `pred j (H (idx j)) = true`, zero false positives!) with probability
`avgSinSq m (searchAngle M (weight f))`, and `none` otherwise. -/
noncomputable def groverHitVal1 {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (idx : Fin M → ι) (pred : Fin M → D → Bool) : ValueAlg ι D b enc (Option (Fin M)) :=
  ValueAlg.liftBoolean1 (enc := enc) idx pred m
    (randGroverCheck M m) (randomGroverInit M m) (norm_randomGroverInit hM hm)
    (fun (j, ctrl, _) => if ctrl then some j else none)

/-- Single-shot verified Grover search on a 2-lookup predicate using iteration range `m`. -/
noncomputable def groverHitVal2 {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool) : ValueAlg ι D b enc (Option (Fin M)) :=
  ValueAlg.liftBoolean2 (enc := enc) idx₁ idx₂ pred m
    (randGroverCheck M m) (randomGroverInit M m) (norm_randomGroverInit hM hm)
    (fun (j, ctrl, _) => if ctrl then some j else none)

@[simp] theorem queries_groverHitVal1 {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (idx : Fin M → ι) (pred : Fin M → D → Bool) :
    (groverHitVal1 (enc := enc) hM hm idx pred).queries = 2 * m := by
  unfold groverHitVal1; exact ValueAlg.queries_liftBoolean1 ..

@[simp] theorem queries_groverHitVal2 {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool) :
    (groverHitVal2 (enc := enc) hM hm idx₁ idx₂ pred).queries = 4 * m := by
  unfold groverHitVal2; exact ValueAlg.queries_liftBoolean2 ..

theorem groverHitVal1_sound {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (idx : Fin M → ι) (pred : Fin M → D → Bool) (H : ι → D) :
    (groverHitVal1 (enc := enc) hM hm idx pred).prob H
        (fun o => ∃ j, o = some j ∧ pred j (H (idx j)) = false) = 0 := by
  rw [groverHitVal1, ValueAlg.prob_liftBoolean1, measureProb]
  refine sum_eq_zero fun ⟨j, ctrl, w⟩ hmem => ?_
  simp only [mem_filter, mem_univ, true_and] at hmem
  cases ctrl
  · simp at hmem
  · simp only [↓reduceIte, Option.some.injEq, exists_eq_left'] at hmem
    rw [randGroverCheck_ctrl_zero_of_false hM hm _ j hmem w, norm_zero, zero_pow two_ne_zero]

theorem groverHitVal1_prob_some {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (idx : Fin M → ι) (pred : Fin M → D → Bool) (H : ι → D) :
    (groverHitVal1 (enc := enc) hM hm idx pred).prob H (·.isSome) =
      avgSinSq m (searchAngle M (weight (fun j => pred j (H (idx j))))) := by
  rw [groverHitVal1, ValueAlg.prob_liftBoolean1]
  have hf : (univ.filter fun q : Fin M × Bool × (Unit × Fin m) =>
      (if q.2.1 then some q.1 else none).isSome) =
      univ.filter fun (_, b, _) => b = true := by
    ext ⟨j, ctrl, w⟩; cases ctrl <;> simp
  rw [hf, measureProb_randGroverCheck hM hm]

theorem groverHitVal2_sound {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool) (H : ι → D) :
    (groverHitVal2 (enc := enc) hM hm idx₁ idx₂ pred).prob H
        (fun o => ∃ j, o = some j ∧ pred j (H (idx₁ j)) (H (idx₂ j)) = false) = 0 := by
  rw [groverHitVal2, ValueAlg.prob_liftBoolean2, measureProb]
  refine sum_eq_zero fun ⟨j, ctrl, w⟩ hmem => ?_
  simp only [mem_filter, mem_univ, true_and] at hmem
  cases ctrl
  · simp at hmem
  · simp only [↓reduceIte, Option.some.injEq, exists_eq_left'] at hmem
    rw [randGroverCheck_ctrl_zero_of_false hM hm _ j hmem w, norm_zero, zero_pow two_ne_zero]

theorem groverHitVal2_prob_some {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool) (H : ι → D) :
    (groverHitVal2 (enc := enc) hM hm idx₁ idx₂ pred).prob H (·.isSome) =
      avgSinSq m (searchAngle M (weight (fun j => pred j (H (idx₁ j)) (H (idx₂ j))))) := by
  rw [groverHitVal2, ValueAlg.prob_liftBoolean2]
  have hf : (univ.filter fun q : Fin M × Bool × (Unit × Fin m) =>
      (if q.2.1 then some q.1 else none).isSome) =
      univ.filter fun (_, b, _) => b = true := by
    ext ⟨j, ctrl, w⟩; cases ctrl <;> simp
  rw [hf, measureProb_randGroverCheck hM hm]

end BooleanLifting

end Papers.arxiv_2507_13885
