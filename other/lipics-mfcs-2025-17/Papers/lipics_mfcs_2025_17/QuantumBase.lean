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

public import Papers.lipics_mfcs_2025_17.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Data.ZMod.Basic

/-!
# Quantum Query Complexity Under Uncertainty (Definition 18)

Qutrit value-query oracle model `Q_u` (`valueStepZMod3`, `ComputesQuantumU`, `quantumComplexityU`)
and Boolean phase-query model `Q` (`ComputesQuantum`, `quantumComplexity`), together with
finite-workspace normalization and explicit `≤ Fintype.card ι` upper bounds.
-/

open scoped ENNReal NNReal

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene

public section

/-! ### Kleene K3 encoding into ZMod 3 -/

/-- Canonical equivalence encoding Kleene three-valued logic into `ZMod 3`:
`false ↦ 0`, `true ↦ 1`, `unknown ↦ 2`. -/
@[expose] def valueToZMod3 : Value ≃ ZMod 3 where
  toFun
    | .false => 0
    | .true => 1
    | .unknown => 2
  invFun x :=
    match x.val with
    | 0 => .false
    | 1 => .true
    | _ => .unknown
  left_inv a := by cases a <;> rfl
  right_inv x := by fin_cases x <;> rfl

@[simp] theorem valueToZMod3_false : valueToZMod3 .false = 0 := rfl
@[simp] theorem valueToZMod3_true : valueToZMod3 .true = 1 := rfl
@[simp] theorem valueToZMod3_unknown : valueToZMod3 .unknown = 2 := rfl

@[simp] theorem valueToZMod3_symm_zero : valueToZMod3.symm 0 = .false := rfl
@[simp] theorem valueToZMod3_symm_one : valueToZMod3.symm 1 = .true := rfl
@[simp] theorem valueToZMod3_symm_two : valueToZMod3.symm 2 = .unknown := rfl

/-! ### Quantum Query Complexity Models (`Q` and `Q_u`, Definition 18) -/

/-- The qutrit value-oracle step `|v⟩ ↦ |v + valueToZMod3 a⟩` on `ZMod 3` (Definition 18). -/
@[expose] noncomputable def valueStepZMod3 (a : Value) :
    EuclideanSpace ℂ (ZMod 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod 3) :=
  Quantum.addStep (valueToZMod3 a)

/-- Predicate that a `T`-query Boolean quantum algorithm computes `f` within error `ε`.
Uses `Cslib.Quantum.runValue Quantum.phaseStep` (matching `Cslib.Quantum.run` when `ι = Fin n`)
with a finite workspace `Fin m`. -/
@[expose] def ComputesQuantum {ι : Type*} [Fintype ι] (ε : ℝ) (f : (ι → Bool) → Bool)
    (T : ℕ) : Prop :=
  ∃ (m : ℕ)
    (U : ℕ → Quantum.ValueState ι Bool (Fin m) →ₗᵢ[ℂ] Quantum.ValueState ι Bool (Fin m))
    (ψ₀ : Quantum.ValueState ι Bool (Fin m))
    (Acc : Finset (ι × Bool × Fin m)),
    ‖ψ₀‖ = 1 ∧ ∀ x : ι → Bool,
      |Quantum.measureProb (Quantum.runValue Quantum.phaseStep U ψ₀ x T) Acc -
        BitString.bitVal ℝ (f x)| ≤ ε

/-- Predicate that a `T`-query qutrit value-query algorithm (`Definition 18`) computes `hfExt f`
with error at most `ε` (`2/3` success probability when `ε = 1/3`). -/
@[expose] def ComputesQuantumU {ι : Type*} [Fintype ι] (ε : ℝ) (f : (ι → Bool) → Bool)
    (T : ℕ) : Prop :=
  ∃ (m : ℕ)
    (U : ℕ → Quantum.ValueState ι (ZMod 3) (Fin m) →ₗᵢ[ℂ]
      Quantum.ValueState ι (ZMod 3) (Fin m))
    (ψ₀ : Quantum.ValueState ι (ZMod 3) (Fin m))
    (out : ι × ZMod 3 × Fin m → Value),
    ∃ hψ₀ : ‖ψ₀‖ = 1, ∀ x : ι → Value,
      ENNReal.ofReal (1 - ε) ≤
        Quantum.measureOut (Quantum.runValue valueStepZMod3 U ψ₀ x T)
          (by rw [Quantum.norm_runValue, hψ₀]) out (hfExt f x)

/-- Transport any quantum value-query algorithm over an arbitrary finite workspace `W` to a `Fin m`
workspace without changing query count or output probabilities. -/
theorem computesQuantumU_of_fintype {ι W : Type*} [Fintype ι] [Fintype W] {ε : ℝ}
    {f : (ι → Bool) → Bool} {T : ℕ}
    (U : ℕ → Quantum.ValueState ι (ZMod 3) W →ₗᵢ[ℂ] Quantum.ValueState ι (ZMod 3) W)
    (ψ₀ : Quantum.ValueState ι (ZMod 3) W) (hψ₀ : ‖ψ₀‖ = 1)
    (out : ι × ZMod 3 × W → Value)
    (hcorr : ∀ x : ι → Value, ENNReal.ofReal (1 - ε) ≤
      Quantum.measureOut (Quantum.runValue valueStepZMod3 U ψ₀ x T)
        (by rw [Quantum.norm_runValue, hψ₀]) out (hfExt f x)) :
    ComputesQuantumU ε f T := by
  let eW := Fintype.equivFin W
  let m := Fintype.card W
  let eState : (ι × ZMod 3 × W) ≃ (ι × ZMod 3 × Fin m) :=
    Equiv.prodCongr (Equiv.refl ι) (Equiv.prodCongr (Equiv.refl (ZMod 3)) eW)
  let iso : Quantum.ValueState ι (ZMod 3) W ≃ₗᵢ[ℂ] Quantum.ValueState ι (ZMod 3) (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
  let U' : ℕ → Quantum.ValueState ι (ZMod 3) (Fin m) →ₗᵢ[ℂ]
      Quantum.ValueState ι (ZMod 3) (Fin m) :=
    fun t => iso.toLinearIsometry.comp ((U t).comp iso.symm.toLinearIsometry)
  let ψ₀' := iso ψ₀
  have hψ₀' : ‖ψ₀'‖ = 1 := by simpa [ψ₀'] using (iso.norm_map ψ₀).trans hψ₀
  let out' : ι × ZMod 3 × Fin m → Value := fun p => out (eState.symm p)
  have horacle (x : ι → Value) (φ : Quantum.ValueState ι (ZMod 3) W) :
      Quantum.valueOracle valueStepZMod3 x (iso φ) =
        iso (Quantum.valueOracle valueStepZMod3 x φ) := by
    ext ⟨i, v, w'⟩
    have hslice : (WithLp.toLp 2 fun v' => (iso φ).ofLp (i, v', w')) =
        WithLp.toLp 2 fun v' => φ.ofLp (i, v', eW.symm w') := rfl
    change (Quantum.valueOracle valueStepZMod3 x (iso φ)).ofLp (i, v, w') =
      (Quantum.valueOracle valueStepZMod3 x φ).ofLp (eState.symm (i, v, w'))
    rw [Quantum.valueOracle_apply, hslice, Quantum.valueOracle_apply]
    rfl
  have hrun (x : ι → Value) (t : ℕ) :
      Quantum.runValue valueStepZMod3 U' ψ₀' x t =
        iso (Quantum.runValue valueStepZMod3 U ψ₀ x t) := by
    induction t with
    | zero =>
      simp [Quantum.runValue, U', ψ₀']
    | succ t ih =>
      simp only [Quantum.runValue, ih, horacle, U', LinearIsometry.coe_comp,
        Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply]
  refine ⟨m, U', ψ₀', out', hψ₀', fun x => ?_⟩
  refine (hcorr x).trans_eq ?_
  classical
  rw [Quantum.measureOut_eq_ofReal_measureProb, Quantum.measureOut_eq_ofReal_measureProb]
  congr 1
  simp only [Quantum.measureProb, hrun, Finset.sum_filter]
  have hiso : ∀ (ψ : Quantum.ValueState ι (ZMod 3) W) p,
      (iso ψ).ofLp p = ψ.ofLp (eState.symm p) := fun _ _ => rfl
  refine (Fintype.sum_equiv eState.symm _ _ fun p => ?_).symm
  simp only [out', hiso]

/-- Transport any Boolean phase-oracle quantum algorithm over an arbitrary finite workspace `W` to
a `Fin m` workspace. -/
theorem computesQuantum_of_fintype {ι W : Type*} [Fintype ι] [Fintype W] {ε : ℝ}
    {f : (ι → Bool) → Bool} {T : ℕ}
    (U : ℕ → Quantum.ValueState ι Bool W →ₗᵢ[ℂ] Quantum.ValueState ι Bool W)
    (ψ₀ : Quantum.ValueState ι Bool W) (hψ₀ : ‖ψ₀‖ = 1)
    (Acc : Finset (ι × Bool × W))
    (hcorr : ∀ x : ι → Bool,
      |Quantum.measureProb (Quantum.runValue Quantum.phaseStep U ψ₀ x T) Acc -
        BitString.bitVal ℝ (f x)| ≤ ε) :
    ComputesQuantum ε f T := by
  classical
  let eW := Fintype.equivFin W
  let m := Fintype.card W
  let eState : (ι × Bool × W) ≃ (ι × Bool × Fin m) :=
    Equiv.prodCongr (Equiv.refl ι) (Equiv.prodCongr (Equiv.refl Bool) eW)
  let iso : Quantum.ValueState ι Bool W ≃ₗᵢ[ℂ] Quantum.ValueState ι Bool (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
  let U' : ℕ → Quantum.ValueState ι Bool (Fin m) →ₗᵢ[ℂ] Quantum.ValueState ι Bool (Fin m) :=
    fun t => iso.toLinearIsometry.comp ((U t).comp iso.symm.toLinearIsometry)
  let ψ₀' := iso ψ₀
  let Acc' : Finset (ι × Bool × Fin m) := Finset.univ.filter fun p => eState.symm p ∈ Acc
  have horacle (x : ι → Bool) (φ : Quantum.ValueState ι Bool W) :
      Quantum.valueOracle Quantum.phaseStep x (iso φ) =
        iso (Quantum.valueOracle Quantum.phaseStep x φ) := by
    ext ⟨i, b, w'⟩
    have hslice : (WithLp.toLp 2 fun b' => (iso φ).ofLp (i, b', w')) =
        WithLp.toLp 2 fun b' => φ.ofLp (i, b', eW.symm w') := rfl
    change (Quantum.valueOracle Quantum.phaseStep x (iso φ)).ofLp (i, b, w') =
      (Quantum.valueOracle Quantum.phaseStep x φ).ofLp (eState.symm (i, b, w'))
    rw [Quantum.valueOracle_apply, hslice, Quantum.valueOracle_apply]
    rfl
  have hrun (x : ι → Bool) (t : ℕ) :
      Quantum.runValue Quantum.phaseStep U' ψ₀' x t =
        iso (Quantum.runValue Quantum.phaseStep U ψ₀ x t) := by
    induction t with
    | zero => simp [Quantum.runValue, U', ψ₀']
    | succ t ih =>
      simp only [Quantum.runValue, ih, horacle, U', LinearIsometry.coe_comp,
        Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply]
  refine ⟨m, U', ψ₀', Acc', (iso.norm_map ψ₀).trans hψ₀, fun x => ?_⟩
  refine (le_of_eq ?_).trans (hcorr x)
  congr 2
  rw [hrun, Quantum.measureProb, Quantum.measureProb]
  simp only [Acc', Finset.sum_filter]
  have hiso : ∀ (ψ : Quantum.ValueState ι Bool W) p,
      (iso ψ).ofLp p = ψ.ofLp (eState.symm p) := fun _ _ => rfl
  calc
    ∑ p : ι × Bool × Fin m,
        (if eState.symm p ∈ Acc then
          ‖(iso (Quantum.runValue Quantum.phaseStep U ψ₀ x T)).ofLp p‖ ^ 2
        else 0)
        = ∑ q : ι × Bool × W,
            (if q ∈ Acc then ‖(Quantum.runValue Quantum.phaseStep U ψ₀ x T).ofLp q‖ ^ 2
            else 0) :=
          Fintype.sum_equiv eState.symm _ _ fun p => by simp only [hiso]
    _ = ∑ q ∈ Acc, ‖(Quantum.runValue Quantum.phaseStep U ψ₀ x T).ofLp q‖ ^ 2 := by
          rw [Finset.sum_ite_mem Finset.univ Acc, Finset.univ_inter]

/-- Transport an ordinary `Cslib.Quantum.run` algorithm on `State N W` to `ComputesQuantum`. -/
theorem computesQuantum_of_run {N : ℕ} {W : Type*} [Fintype W] {ε : ℝ}
    {f : BitString N → Bool} {T : ℕ}
    (U : ℕ → Quantum.State N W →ₗᵢ[ℂ] Quantum.State N W)
    (ψ₀ : Quantum.State N W) (hψ₀ : ‖ψ₀‖ = 1)
    (Acc : Finset (Fin N × Bool × W))
    (hcorr : ∀ x : BitString N,
      |Quantum.measureProb (Quantum.run U ψ₀ x T) Acc - BitString.bitVal ℝ (f x)| ≤ ε) :
    ComputesQuantum ε f T :=
  computesQuantum_of_fintype U ψ₀ hψ₀ Acc fun x => by
    simpa [Quantum.runValue_phaseStep] using hcorr x

/-- Action of an additive value oracle on a computational basis state `|i, v, w⟩`. -/
theorem valueOracle_addStep_ket {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq ι] [DecidableEq V] [DecidableEq W] [AddGroup V]
    (g : α → V) (x : ι → α) (i : ι) (v : V) (w : W) :
    Quantum.valueOracle (fun a => Quantum.addStep (g a)) x (Quantum.ket (i, v, w)) =
      Quantum.ket (i, v + g (x i), w) := by
  ext ⟨i', v', w'⟩
  rw [Quantum.valueOracle_apply]
  by_cases hi : i' = i
  · subst hi
    by_cases hw : w' = w
    · subst hw
      have hslice : (WithLp.toLp 2 fun u => (Quantum.ket (i', v, w')).ofLp (i', u, w')) =
          Quantum.ket v := by
        ext u; simp [Quantum.ket_apply]
      rw [hslice, Quantum.addStep_ket, Quantum.ket_apply, Quantum.ket_apply]
      simp [Prod.mk.injEq]
    · have hslice : (WithLp.toLp 2 fun u => (Quantum.ket (i', v, w)).ofLp (i', u, w')) = 0 := by
        ext u; simp [Quantum.ket_apply, hw]
      rw [hslice, map_zero, WithLp.ofLp_zero, Pi.zero_apply, Quantum.ket_apply]
      simp [hw]
  · have hslice : (WithLp.toLp 2 fun u => (Quantum.ket (i, v, w)).ofLp (i', u, w')) = 0 := by
      ext u; simp [Quantum.ket_apply, hi]
    rw [hslice, map_zero, WithLp.ofLp_zero, Pi.zero_apply, Quantum.ket_apply]
    simp [hi]

private def readZMod3StepPerm {ι : Type*} [DecidableEq ι] {m : ℕ}
    (e : ι ≃ Fin (m + 1)) (k : ℕ) :
    Equiv.Perm (ι × ZMod 3 × (Fin (m + 1) → ZMod 3)) :=
  if hk : k ≤ m then
    let fk : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    let swapReg : Equiv.Perm (ι × ZMod 3 × (Fin (m + 1) → ZMod 3)) :=
      { toFun := fun (i, v, r) => (i, r fk, Function.update r fk v)
        invFun := fun (i, v, r) => (i, r fk, Function.update r fk v)
        left_inv := fun (i, v, r) => by
          ext <;> simp [Function.update_idem, Function.update_eq_self]
        right_inv := fun (i, v, r) => by
          ext <;> simp [Function.update_idem, Function.update_eq_self] }
    if hk' : k < m then
      let fnext : Fin (m + 1) := ⟨k + 1, Nat.succ_lt_succ hk'⟩
      let advance : Equiv.Perm (ι × ZMod 3 × (Fin (m + 1) → ZMod 3)) :=
        { toFun := fun (i, v, r) => (Equiv.swap (e.symm fk) (e.symm fnext) i, v, r)
          invFun := fun (i, v, r) => (Equiv.swap (e.symm fk) (e.symm fnext) i, v, r)
          left_inv := fun (i, v, r) => by simp
          right_inv := fun (i, v, r) => by simp }
      advance * swapReg
    else
      swapReg
  else
    Equiv.refl _

/-- Every function on a nonempty finite domain can be computed by a `ZMod 3` value-query
algorithm reading all variables in at most `Fintype.card ι` queries. -/
theorem exists_computesQuantumU_le_card {ι : Type*} [Fintype ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → Bool) → Bool) :
    ∃ T, ComputesQuantumU ε f T ∧ T ≤ Fintype.card ι := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e' : ι ≃ Fin (m + 1) := e.trans (finCongr hm)
  let W₀ := Fin (m + 1) → ZMod 3
  let ψ₀ : Quantum.ValueState ι (ZMod 3) W₀ :=
    Quantum.ket (e'.symm 0, (0 : ZMod 3), fun _ : Fin (m + 1) => (0 : ZMod 3))
  let U : ℕ → Quantum.ValueState ι (ZMod 3) W₀ →ₗᵢ[ℂ] Quantum.ValueState ι (ZMod 3) W₀ :=
    fun t => match t with
      | 0 => LinearIsometry.id
      | k + 1 =>
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (readZMod3StepPerm e' k)).toLinearIsometry
  let partialReg (x : ι → Value) (k : ℕ) : Fin (m + 1) → ZMod 3 :=
    fun j => if (j : ℕ) < k then valueToZMod3 (x (e'.symm j)) else 0
  have hrun (x : ι → Value) (k : ℕ) (hk : k ≤ m + 1) :
      Quantum.runValue valueStepZMod3 U ψ₀ x k =
        Quantum.ket (e'.symm ⟨min k m, by omega⟩, 0, partialReg x k) := by
    induction k with
    | zero =>
      simp [Quantum.runValue, U, ψ₀, partialReg]
    | succ k ih =>
      have hk0 : k ≤ m := Nat.le_of_succ_le_succ hk
      have ih' := ih (Nat.le_succ_of_le hk0)
      rw [Quantum.runValue, ih']
      have hmin : min k m = k := Nat.min_eq_left hk0
      simp only [hmin]
      have horacle := valueOracle_addStep_ket valueToZMod3 x (e'.symm ⟨k, Nat.lt_succ_of_le hk0⟩)
        0 (partialReg x k)
      change U (k + 1) (Quantum.valueOracle (fun a => Quantum.addStep (valueToZMod3 a)) x
        (Quantum.ket (e'.symm ⟨k, Nat.lt_succ_of_le hk0⟩, 0, partialReg x k))) = _
      rw [horacle, zero_add]
      have hperm : ∀ (p q : ι × ZMod 3 × W₀) (π : Equiv.Perm (ι × ZMod 3 × W₀)),
          π p = q → LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π (Quantum.ket p) = Quantum.ket q := by
        intro p q π hpq
        ext u
        change (Quantum.ket p).ofLp (π.symm u) = (Quantum.ket q).ofLp u
        simp only [Quantum.ket_apply, Equiv.symm_apply_eq, hpq]
      refine hperm _ _ (readZMod3StepPerm e' k) ?_
      have hrk : partialReg x k ⟨k, Nat.lt_succ_of_le hk0⟩ = 0 := by
        simp [partialReg]
      have hupd : Function.update (partialReg x k) ⟨k, Nat.lt_succ_of_le hk0⟩
          (valueToZMod3 (x (e'.symm ⟨k, Nat.lt_succ_of_le hk0⟩))) = partialReg x (k + 1) := by
        funext j
        by_cases hj : j = ⟨k, Nat.lt_succ_of_le hk0⟩
        · subst hj; simp [partialReg]
        · have hjnat : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          simp only [Function.update_of_ne hj, partialReg]
          by_cases hjk : (j : ℕ) < k
          · simp [hjk, Nat.lt_succ_of_lt hjk]
          · simp [hjk, show ¬ (j : ℕ) < k + 1 by omega]
      dsimp only [readZMod3StepPerm]
      split_ifs with hlt
      · have hmin' : min (k + 1) m = k + 1 := Nat.min_eq_left hlt
        simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hrk, hupd, Equiv.swap_apply_left, hmin']
      · have hkm : k = m := by omega
        have he : e'.symm ⟨k, Nat.lt_succ_of_le hk0⟩ = e'.symm ⟨min (k + 1) m, by omega⟩ := by
          congr 1; exact Fin.ext (by simp [hkm])
        simp only [Equiv.coe_fn_mk, hrk, hupd]
        rw [he]
  let out : ι × ZMod 3 × W₀ → Value := fun (_, _, r) =>
    hfExt f (fun i => valueToZMod3.symm (r (e' i)))
  refine ⟨m + 1, computesQuantumU_of_fintype U ψ₀ (Quantum.norm_ket _) out fun x => ?_,
    hm.symm.le⟩
  have hfin := hrun x (m + 1) le_rfl
  have hmeas : ∀ {φ ψ : Quantum.ValueState ι (ZMod 3) W₀} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1),
      φ = ψ → Quantum.measureOut φ hφ out = Quantum.measureOut ψ hψ out := by
    rintro _ _ _ _ rfl; rfl
  rw [hmeas _ (Quantum.norm_ket _) hfin, Quantum.measureOut_ket]
  have hout : out (e'.symm ⟨min (m + 1) m, by omega⟩, 0, partialReg x (m + 1)) = hfExt f x := by
    dsimp only [out]
    congr 1
    funext i
    have hlt : (e' i : ℕ) < m + 1 := (e' i).isLt
    simp [partialReg, hlt]
  rw [hout, PMF.pure_apply_self]
  exact ENNReal.ofReal_le_one.mpr (by linarith)

private noncomputable def hadValueBool {ι W : Type*} [Fintype ι] [Fintype W] :
    Quantum.ValueState ι Bool W ≃ₗᵢ[ℂ] Quantum.ValueState ι Bool W where
  toFun ψ := WithLp.toLp 2 fun (i, b, w) =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (ψ.ofLp (i, false, w) + cond b (-1 : ℂ) 1 * ψ.ofLp (i, true, w))
  invFun ψ := WithLp.toLp 2 fun (i, b, w) =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (ψ.ofLp (i, false, w) + cond b (-1 : ℂ) 1 * ψ.ofLp (i, true, w))
  map_add' ψ φ := by ext ⟨i, b, w⟩; simp only [PiLp.add_apply]; ring
  map_smul' c ψ := by
    ext ⟨i, b, w⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv ψ := by
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
    ext ⟨i, b, w⟩
    cases b <;> simp only [Bool.cond_false, Bool.cond_true, one_mul, neg_mul]
    · linear_combination (2 * ψ.ofLp (i, false, w)) * h2
    · linear_combination (2 * ψ.ofLp (i, true, w)) * h2
  right_inv ψ := by
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
    ext ⟨i, b, w⟩
    cases b <;> simp only [Bool.cond_false, Bool.cond_true, one_mul, neg_mul]
    · linear_combination (2 * ψ.ofLp (i, false, w)) * h2
    · linear_combination (2 * ψ.ofLp (i, true, w)) * h2
  norm_map' ψ := by
    have key : ∀ a b : ℂ, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a + -1 * b)‖ ^ 2 +
        ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a + 1 * b)‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2 := by
      intro a b
      simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt zero_le_two, neg_one_mul, one_mul, ← sub_eq_add_neg, Complex.sq_norm,
        Complex.normSq_add, Complex.normSq_sub]
      ring
    have h : ‖(WithLp.toLp 2 fun (i, b, w) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (i, false, w) + cond b (-1 : ℂ) 1 * ψ.ofLp (i, true, w)) :
          Quantum.ValueState ι Bool W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool,
        Bool.cond_true, Bool.cond_false]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => key _ _
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem hadValueBool_phaseOracle_hadValueBool_ket {ι W : Type*} [Fintype ι] [Fintype W]
    [DecidableEq ι] [DecidableEq W] (x : ι → Bool) (i : ι) (b : Bool) (w : W) :
    hadValueBool (Quantum.valueOracle Quantum.phaseStep x
      (hadValueBool (Quantum.ket (i, b, w)))) =
      Quantum.ket (i, b ^^ x i, w) := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
  have hof : ∀ (φ : Quantum.ValueState ι Bool W) (i₀ : ι) (c : Bool) (w₀ : W),
      (hadValueBool φ).ofLp (i₀, c, w₀) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (φ.ofLp (i₀, false, w₀) + cond c (-1 : ℂ) 1 * φ.ofLp (i₀, true, w₀)) :=
    fun _ _ _ _ => rfl
  ext ⟨i', b', w'⟩
  rw [hof, Quantum.ket_apply]
  simp only [Quantum.valueOracle_apply, Quantum.phaseStep_apply, hof, Quantum.ket_apply]
  by_cases hi : i' = i
  · subst hi
    by_cases hw : w' = w
    · subst hw
      cases b <;> cases b' <;> cases hx : x i' <;> simp only [Prod.mk.injEq, and_true,
        true_and, reduceCtorEq, ite_true, ite_false, Bool.cond_false, Bool.cond_true,
        Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor, Bool.not_false,
        Bool.not_true, mul_zero, add_zero, zero_add, one_mul, neg_mul] <;>
        ring_nf <;> (rw [h2]; norm_num)
    · simp [hw]
  · simp [hi]

private def readBoolStepPerm {ι : Type*} [DecidableEq ι] {m : ℕ}
    (e : ι ≃ Fin (m + 1)) (k : ℕ) :
    Equiv.Perm (ι × Bool × (Fin (m + 1) → Bool)) :=
  if hk : k ≤ m then
    let fk : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    let swapReg : Equiv.Perm (ι × Bool × (Fin (m + 1) → Bool)) :=
      { toFun := fun (i, b, r) => (i, r fk, Function.update r fk b)
        invFun := fun (i, b, r) => (i, r fk, Function.update r fk b)
        left_inv := fun (i, b, r) => by
          ext <;> simp [Function.update_idem, Function.update_eq_self]
        right_inv := fun (i, b, r) => by
          ext <;> simp [Function.update_idem, Function.update_eq_self] }
    if hk' : k < m then
      let fnext : Fin (m + 1) := ⟨k + 1, Nat.succ_lt_succ hk'⟩
      let advance : Equiv.Perm (ι × Bool × (Fin (m + 1) → Bool)) :=
        { toFun := fun (i, b, r) => (Equiv.swap (e.symm fk) (e.symm fnext) i, b, r)
          invFun := fun (i, b, r) => (Equiv.swap (e.symm fk) (e.symm fnext) i, b, r)
          left_inv := fun (i, b, r) => by simp
          right_inv := fun (i, b, r) => by simp }
      advance * swapReg
    else
      swapReg
  else
    Equiv.refl _

/-- Every function on a nonempty finite domain can be computed by a Boolean phase-query
algorithm reading all variables in at most `Fintype.card ι` queries. -/
theorem exists_computesQuantum_le_card {ι : Type*} [Fintype ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → Bool) → Bool) :
    ∃ T, ComputesQuantum ε f T ∧ T ≤ Fintype.card ι := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e' : ι ≃ Fin (m + 1) := e.trans (finCongr hm)
  let W₀ := Fin (m + 1) → Bool
  let ψ₀ : Quantum.ValueState ι Bool W₀ :=
    Quantum.ket (e'.symm 0, false, fun _ : Fin (m + 1) => false)
  let H : Quantum.ValueState ι Bool W₀ →ₗᵢ[ℂ] Quantum.ValueState ι Bool W₀ :=
    hadValueBool.toLinearIsometry
  let U : ℕ → Quantum.ValueState ι Bool W₀ →ₗᵢ[ℂ] Quantum.ValueState ι Bool W₀ := fun t =>
    match t with
    | 0 => H
    | k + 1 =>
      let swapU :=
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (readBoolStepPerm e' k)).toLinearIsometry
      if k < m then H.comp (swapU.comp H) else swapU.comp H
  let partialReg (x : ι → Bool) (k : ℕ) : Fin (m + 1) → Bool :=
    fun j => if (j : ℕ) < k then x (e'.symm j) else false
  have hrun (x : ι → Bool) (k : ℕ) (hk : k ≤ m + 1) :
      Quantum.runValue Quantum.phaseStep U ψ₀ x k =
        if hk' : k ≤ m then
          H (Quantum.ket (e'.symm ⟨k, Nat.lt_succ_of_le hk'⟩, false, partialReg x k))
        else Quantum.ket (e'.symm ⟨m, Nat.lt_succ_self m⟩, false, partialReg x (m + 1)) := by
    induction k with
    | zero =>
      simp [Quantum.runValue, U, ψ₀, partialReg, H]
    | succ k ih =>
      have hk0 : k ≤ m := Nat.le_of_succ_le_succ hk
      have ih' := ih (Nat.le_succ_of_le hk0)
      rw [dite_eq_left_of_eq_true (eq_true hk0)] at ih'
      rw [Quantum.runValue, ih']
      change U (k + 1) (Quantum.valueOracle Quantum.phaseStep x
        (hadValueBool (Quantum.ket (e'.symm ⟨k, Nat.lt_succ_of_le hk0⟩, false,
          partialReg x k)))) = _
      have hstep1 : H (Quantum.valueOracle Quantum.phaseStep x
          (hadValueBool (Quantum.ket (e'.symm ⟨k, Nat.lt_succ_of_le hk0⟩, false,
            partialReg x k)))) =
          Quantum.ket (e'.symm ⟨k, Nat.lt_succ_of_le hk0⟩,
            x (e'.symm ⟨k, Nat.lt_succ_of_le hk0⟩), partialReg x k) := by
        simpa [H, Bool.false_xor] using hadValueBool_phaseOracle_hadValueBool_ket x
          (e'.symm ⟨k, Nat.lt_succ_of_le hk0⟩) false (partialReg x k)
      have hperm : ∀ (p q : ι × Bool × W₀) (π : Equiv.Perm (ι × Bool × W₀)),
          π p = q → LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π (Quantum.ket p) = Quantum.ket q := by
        intro p q π hpq
        ext u
        change (Quantum.ket p).ofLp (π.symm u) = (Quantum.ket q).ofLp u
        simp only [Quantum.ket_apply, Equiv.symm_apply_eq, hpq]
      have hrk : partialReg x k ⟨k, Nat.lt_succ_of_le hk0⟩ = false := by simp [partialReg]
      have hupd : Function.update (partialReg x k) ⟨k, Nat.lt_succ_of_le hk0⟩
          (x (e'.symm ⟨k, Nat.lt_succ_of_le hk0⟩)) = partialReg x (k + 1) := by
        funext j
        by_cases hj : j = ⟨k, Nat.lt_succ_of_le hk0⟩
        · subst hj; simp [partialReg]
        · have hjnat : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          simp only [Function.update_of_ne hj, partialReg]
          by_cases hjk : (j : ℕ) < k
          · simp [hjk, Nat.lt_succ_of_lt hjk]
          · simp [hjk, show ¬ (j : ℕ) < k + 1 by omega]
      by_cases hklt : k < m
      · have hle : k + 1 ≤ m := hklt
        rw [dite_eq_left_of_eq_true (eq_true hle)]
        dsimp only [U]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hklt), LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometry.coe_comp, Function.comp_apply, hstep1]
        congr 1
        refine hperm _ _ (readBoolStepPerm e' k) ?_
        dsimp only [readBoolStepPerm]
        split_ifs
        simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hrk, hupd, Equiv.swap_apply_left]
      · have hkm : k = m := by omega
        rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ k + 1 ≤ m))]
        dsimp only [U]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hklt), LinearIsometry.coe_comp,
          Function.comp_apply, hstep1]
        refine hperm _ _ (readBoolStepPerm e' k) ?_
        dsimp only [readBoolStepPerm]
        split_ifs
        have he : e'.symm ⟨k, Nat.lt_succ_of_le hk0⟩ = e'.symm ⟨m, Nat.lt_succ_self m⟩ := by
          congr 1; exact Fin.ext hkm
        have hreg : partialReg x (k + 1) = partialReg x (m + 1) := by rw [hkm]
        simp only [Equiv.coe_fn_mk, hrk, hupd]
        rw [he, hreg]
  let Acc : Finset (ι × Bool × W₀) :=
    Finset.univ.filter fun (_, _, r) => f (fun i => r (e' i)) = true
  refine ⟨m + 1, computesQuantum_of_fintype U ψ₀ (Quantum.norm_ket _) Acc fun x => ?_,
    hm.symm.le⟩
  have hfin := hrun x (m + 1) le_rfl
  rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ m + 1 ≤ m))] at hfin
  rw [hfin, Quantum.measureProb_ket]
  have hreg : (fun i => partialReg x (m + 1) (e' i)) = x := by
    funext i
    simp [partialReg, (e' i).isLt]
  have hmem : (e'.symm ⟨m, Nat.lt_succ_self m⟩, false, partialReg x (m + 1)) ∈ Acc ↔
      f x = true := by
    simp [Acc, hreg]
  cases hfx : f x <;> simp [hfx, hmem, BitString.bitVal, hε]

/-- Bounded-error Boolean quantum query complexity `Q_ε(f)`. Defaults to `0` on an empty
coordinate domain. -/
noncomputable def quantumComplexity {ι : Type*} [Fintype ι] (ε : ℝ)
    (f : (ι → Bool) → Bool) : ℕ :=
  sInf {T | ComputesQuantum ε f T}

/-- **Definition 18 (Bounded-error quantum u-query complexity `Q_{u, ε}(f)`)**.
Defaults to `0` on an empty coordinate domain. -/
noncomputable def quantumComplexityU {ι : Type*} [Fintype ι] (ε : ℝ)
    (f : (ι → Bool) → Bool) : ℕ :=
  sInf {T | ComputesQuantumU ε f T}

theorem quantumComplexity_le_of_computes {ι : Type*} [Fintype ι] {ε : ℝ}
    {f : (ι → Bool) → Bool} {T : ℕ} (h : ComputesQuantum ε f T) :
    quantumComplexity ε f ≤ T :=
  Nat.sInf_le h

theorem quantumComplexityU_le_of_computes {ι : Type*} [Fintype ι] {ε : ℝ}
    {f : (ι → Bool) → Bool} {T : ℕ} (h : ComputesQuantumU ε f T) :
    quantumComplexityU ε f ≤ T :=
  Nat.sInf_le h

theorem exists_computesQuantum_eq {ι : Type*} [Fintype ι] [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε)
    (f : (ι → Bool) → Bool) :
    ComputesQuantum ε f (quantumComplexity ε f) := by
  obtain ⟨T, hT, _⟩ := exists_computesQuantum_le_card hε f
  exact Nat.sInf_mem (s := {T | ComputesQuantum ε f T}) ⟨T, hT⟩

theorem exists_computesQuantumU_eq {ι : Type*} [Fintype ι] [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε)
    (f : (ι → Bool) → Bool) :
    ComputesQuantumU ε f (quantumComplexityU ε f) := by
  obtain ⟨T, hT, _⟩ := exists_computesQuantumU_le_card hε f
  exact Nat.sInf_mem (s := {T | ComputesQuantumU ε f T}) ⟨T, hT⟩

end

end Papers.lipics_mfcs_2025_17
