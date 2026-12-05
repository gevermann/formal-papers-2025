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

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Value-Query Algorithm Combinators

This module builds a clean, compositional quantum value-query layer directly on top of
`CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery` (`Cslib.Quantum.ValueState`,
`Cslib.Quantum.valueOracle`, `Cslib.Quantum.addStep`, `Cslib.Quantum.runValue`):

- **Self-inverse XOR value oracle** (`xorStep`, `valueOracle_xorStep_involutive`): encodes any
  finite symbol alphabet `D` into `BitString b` via an injection `enc : D ↪ BitString b`, making
  every coherent oracle call self-inverse (`O_H ∘ O_H = id`).
- **Finite-dimensional unitarity & state preparation** (`toLinearIsometryEquiv`,
  `unitaryMapUnit`): every linear isometry on `EuclideanSpace ℂ κ` is automatically a unitary
  equivalence, and any two unit vectors are connected by an explicit Householder-based unitary.
- **Bundled value-query algorithms** (`ValueAlg`, `ValueAlg.finalState`, `ValueAlg.prob`):
  bundles a finite workspace, query budget, normalized initial state, linear isometries, and
  classical readout, with exact `Cslib.Quantum.runValue` and `Cslib.Quantum.measureProb`
  semantics.
- **Compositional combinators**: `ValueAlg.pure`, `ValueAlg.map`, `ValueAlg.pad`,
  `ValueAlg.extendWork`, and general monadic `ValueAlg.bind` (with exact sequential probability
  law `ValueAlg.prob_bind` and union-bound transfers `ValueAlg.prob_bind_ge`,
  `ValueAlg.prob_bind_le`).
- **Exact Boolean-to-value lifting** (`ValueAlg.liftBoolean1`, `ValueAlg.liftBoolean2`): simulates
  any `T`-query Boolean phase-oracle algorithm (`Cslib.Quantum.run`) on a 1-lookup (resp. 2-lookup)
  derived predicate in exactly `2 * T` (resp. `4 * T`) coherent `valueOracle` calls, lifting
  Observation 3.1 (`thresholdTestVal1`, `thresholdTestVal2`) and high-probability Grover search
  (`findMarkedVal1`, `findMarkedVal2`).
-/

public section

namespace Papers.arxiv_2507_13885

open Finset Real Cslib.Quantum Cslib

/-! ### Self-Inverse XOR Value Oracle & Finite-Dimensional Unitary Helpers -/

section OracleAndUnitary

/-- Self-inverse XOR value-oracle step for a finite alphabet `D` encoded into `BitString b`. -/
@[expose] noncomputable def xorStep {D : Type*} {b : ℕ} (enc : D ↪ BitString b) (d : D) :
    EuclideanSpace ℂ (BitString b) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (BitString b) :=
  addStep (enc d)

/-- `xorStep enc d` acts as `addStep (enc d)`. -/
theorem xorStep_eq_addStep {D : Type*} {b : ℕ} (enc : D ↪ BitString b) (d : D) :
    xorStep enc d = addStep (enc d) := rfl

private theorem bitString_add_self {b : ℕ} (v : BitString b) : v + v = 0 := by
  funext i
  exact BooleanRing.add_self (v i)

theorem bitString_sub_sub {b : ℕ} (v a : BitString b) : v - a - a = v := by
  funext i
  change v i - a i - a i = v i
  rw [sub_sub, BooleanRing.add_self, sub_zero]

/-- `xorStep enc d` is self-inverse. -/
@[simp] theorem xorStep_self_apply {D : Type*} {b : ℕ} (enc : D ↪ BitString b) (d : D)
    (φ : EuclideanSpace ℂ (BitString b)) :
    xorStep enc d (xorStep enc d φ) = φ := by
  ext v
  simp only [xorStep, addStep_apply, bitString_sub_sub]

/-- `valueOracle (xorStep enc) H` is self-inverse on every state. -/
@[simp] theorem valueOracle_xorStep_self {ι D W : Type*} [Fintype ι] [Fintype W] {b : ℕ}
    (enc : D ↪ BitString b) (H : ι → D) (ψ : ValueState ι (BitString b) W) :
    valueOracle (xorStep enc) H (valueOracle (xorStep enc) H ψ) = ψ := by
  ext ⟨i, v, w⟩
  simp only [valueOracle_apply, xorStep, addStep_apply, bitString_sub_sub]

/-- `(valueOracle (xorStep enc) H).symm = valueOracle (xorStep enc) H`. -/
theorem valueOracle_xorStep_symm {ι D W : Type*} [Fintype ι] [Fintype W] {b : ℕ}
    (enc : D ↪ BitString b) (H : ι → D) :
    (valueOracle (W := W) (xorStep enc) H).symm = valueOracle (xorStep enc) H := by
  ext ψ p
  have h := valueOracle_xorStep_self enc H ψ
  exact congrArg (fun φ => φ.ofLp p)
    (((valueOracle (W := W) (xorStep enc) H).symm_apply_eq).mpr h.symm)

/-- Every linear isometry on a finite-dimensional `EuclideanSpace ℂ κ` is a unitary equivalence. -/
noncomputable def toLinearIsometryEquiv {κ : Type*} [Fintype κ]
    (f : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
  { LinearEquiv.ofInjectiveEndo f.toLinearMap f.injective with
    norm_map' := f.norm_map }

@[simp] theorem toLinearIsometryEquiv_apply {κ : Type*} [Fintype κ]
    (f : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ) (ψ : EuclideanSpace ℂ κ) :
    toLinearIsometryEquiv f ψ = f ψ := by
  unfold toLinearIsometryEquiv; rfl

@[simp] theorem toLinearIsometryEquiv_toLinearIsometry {κ : Type*} [Fintype κ]
    (f : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ) :
    (toLinearIsometryEquiv f).toLinearIsometry = f :=
  LinearIsometry.ext fun ψ => toLinearIsometryEquiv_apply f ψ

/-- Scalar multiplication by a unit complex phase `c` (`‖c‖ = 1`) as a unitary equivalence. -/
noncomputable def phaseMulEquiv {κ : Type*} [Fintype κ] (c : ℂ) (hc : ‖c‖ = 1) :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ where
  toFun ψ := c • ψ
  invFun ψ := star c • ψ
  map_add' _ _ := smul_add c _ _
  map_smul' a ψ := by dsimp; rw [smul_comm]
  left_inv ψ := by
    dsimp
    rw [smul_smul, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hc]
    simp
  right_inv ψ := by
    dsimp
    rw [smul_smul, mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hc]
    simp
  norm_map' ψ := by simp [norm_smul, hc]

@[simp] theorem phaseMulEquiv_apply {κ : Type*} [Fintype κ] (c : ℂ) (hc : ‖c‖ = 1)
    (ψ : EuclideanSpace ℂ κ) : phaseMulEquiv c hc ψ = c • ψ := by
  unfold phaseMulEquiv; rfl

/-- Explicit Householder-based unitary equivalence mapping any unit vector `u` to any unit vector
`v` in `EuclideanSpace ℂ κ`. -/
noncomputable def unitaryMapUnit {κ : Type*} [Fintype κ]
    (u v : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ := by
  classical
  let z : ℂ := inner ℂ u v
  let c : ℂ := if z = 0 then 1 else star (z / (‖z‖ : ℂ))
  have hc : ‖c‖ = 1 := by
    dsimp only [c]
    split_ifs with hz
    · simp
    · simp [Complex.norm_real, div_self (norm_ne_zero_iff.mpr hz)]
  let w : EuclideanSpace ℂ κ := u - c • v
  exact if hw : w = 0 then
    phaseMulEquiv (star c) (by simp [hc])
  else
    ((ℂ ∙ w).reflection).trans (phaseMulEquiv (-star c) (by simp [hc]))

theorem unitaryMapUnit_apply {κ : Type*} [Fintype κ]
    (u v : EuclideanSpace ℂ κ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    unitaryMapUnit u v u = v := by
  classical
  unfold unitaryMapUnit
  dsimp only
  set z : ℂ := inner ℂ u v
  set c : ℂ := if z = 0 then 1 else star (z / (‖z‖ : ℂ))
  have hc : ‖c‖ = 1 := by
    dsimp only [c]
    split_ifs with hz
    · simp
    · simp [Complex.norm_real, div_self (norm_ne_zero_iff.mpr hz)]
  have hcc : star c * c = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
    norm_num
  set w : EuclideanSpace ℂ κ := u - c • v
  change (if hw : w = 0 then
    phaseMulEquiv (star c) (by simp [hc])
  else
    ((ℂ ∙ w).reflection).trans (phaseMulEquiv (-star c) (by simp [hc]))) u = v
  by_cases hw : w = 0
  · rw [dite_eq_left hw, phaseMulEquiv_apply, sub_eq_zero.mp hw, smul_smul, hcc, one_smul]
  · rw [dite_eq_right hw]
    have hinner_real : inner ℂ u (c • v) = (‖z‖ : ℂ) := by
      rw [inner_smul_right]
      dsimp only [c]
      split_ifs with hz
      · simp [z, hz]
      · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
        rw [Complex.star_def, map_div₀, Complex.conj_ofReal]
        have hzz : (starRingEnd ℂ) z * z = ((‖z‖ : ℂ) ^ 2) := by
          rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          push_cast; rfl
        have : (starRingEnd ℂ) z / (‖z‖ : ℂ) * z = ((starRingEnd ℂ) z * z) / (‖z‖ : ℂ) := by ring
        rw [this, hzz, sq, mul_div_cancel_right₀ _ hnorm_ne]
    have hinner_cv_u : inner ℂ (c • v) u = (‖z‖ : ℂ) := by
      rw [← inner_conj_symm, hinner_real, Complex.conj_ofReal]
    have hinner_uu : inner ℂ u u = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hu]; simp
    have hinner_vv : inner ℂ (c • v) (c • v) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, norm_smul, hc, hv]; simp
    have hwnorm_sq : ((‖w‖ : ℂ) ^ 2) = 2 * (1 - (‖z‖ : ℂ)) := by
      have h1 : inner ℂ w w = ((‖w‖ : ℂ) ^ 2) := by
        rw [inner_self_eq_norm_sq_to_K]; rfl
      rw [← h1]
      dsimp only [w]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner_uu, hinner_vv,
        hinner_real, hinner_cv_u]
      ring
    have hinner_wu : inner ℂ w u = 1 - (‖z‖ : ℂ) := by
      dsimp only [w]
      rw [inner_sub_left, hinner_uu, hinner_cv_u]
    have hwnorm_ne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    have hrefl : (ℂ ∙ w).reflection u = -(c • v) := by
      rw [Submodule.reflection_apply, Submodule.starProjection_singleton, hinner_wu]
      have hcoeff : (2 : ℂ) * ((1 - (‖z‖ : ℂ)) / ((‖w‖ : ℂ) ^ 2)) = 1 := by
        rw [hwnorm_sq]
        have hnz : (2 : ℂ) * (1 - (‖z‖ : ℂ)) ≠ 0 := by
          rw [← hwnorm_sq]
          exact pow_ne_zero 2 hwnorm_ne
        have h1z : (1 : ℂ) - (‖z‖ : ℂ) ≠ 0 := right_ne_zero_of_mul hnz
        field_simp [h1z]
      rw [two_nsmul, ← add_smul, ← two_mul]
      have h1 : (2 : ℂ) * ((1 - (‖z‖ : ℂ)) / (RCLike.ofReal (‖w‖ ^ 2) : ℂ)) = 1 := by
        simpa [Complex.ofReal_pow] using hcoeff
      rw [h1, one_smul]
      dsimp only [w]
      abel
    rw [LinearIsometryEquiv.trans_apply, hrefl, phaseMulEquiv_apply, smul_neg, smul_smul,
      neg_mul, hcc, neg_smul, one_smul, neg_neg]

/-- Diagonal phase unitary on `EuclideanSpace ℂ κ` negating coordinates satisfying `p`. -/
noncomputable def diagPhase {κ : Type*} [Fintype κ] (p : κ → Prop) [DecidablePred p] :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ where
  toFun ψ := WithLp.toLp 2 fun k => (if p k then (-1 : ℂ) else 1) * ψ.ofLp k
  invFun ψ := WithLp.toLp 2 fun k => (if p k then (-1 : ℂ) else 1) * ψ.ofLp k
  map_add' ψ₁ ψ₂ := by ext k; simp [mul_add]
  map_smul' c ψ := by ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv ψ := by ext k; by_cases h : p k <;> simp [h]
  right_inv ψ := by ext k; by_cases h : p k <;> simp [h]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun k => (if p k then (-1 : ℂ) else 1) * ψ.ofLp k :
        EuclideanSpace ℂ κ)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : p k <;> simp [h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem diagPhase_apply {κ : Type*} [Fintype κ] (p : κ → Prop) [DecidablePred p]
    (ψ : EuclideanSpace ℂ κ) (k : κ) :
    (diagPhase p ψ).ofLp k = (if p k then (-1 : ℂ) else 1) * ψ.ofLp k := by
  unfold diagPhase; rfl

end OracleAndUnitary

/-! ### Value-Query Run Lemmas & Classical Control -/

section ValueRunHelpers

variable {ι D V W G : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Splitting a `runValue` execution at query step `T₀` with a prefix-congruent suffix `U'`. -/
theorem runValue_add_congr
    {step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)}
    {U U' : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W} {T₀ s : ℕ}
    (h0 : U' 0 = LinearIsometry.id)
    (hU' : ∀ r < s, U' (r + 1) = U (T₀ + r + 1))
    (ψ₀ : ValueState ι V W) (H : ι → D) :
    runValue step U ψ₀ H (T₀ + s) = runValue step U' (runValue step U ψ₀ H T₀) H s := by
  induction s with
  | zero => simp [runValue, h0]
  | succ s ih =>
    rw [← Nat.add_assoc, runValue, runValue, hU' s (Nat.lt_succ_self s),
      ih (fun r hr => hU' r (Nat.lt_succ_of_lt hr))]

/-- Congruence of `runValue` when unitaries agree up to `t`. -/
theorem runValue_congr
    {step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)}
    {U U' : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W} {t : ℕ}
    (h : ∀ s ≤ t, U s = U' s) (ψ₀ : ValueState ι V W) (H : ι → D) :
    runValue step U ψ₀ H t = runValue step U' ψ₀ H t := by
  induction t with
  | zero => simp [runValue, h 0 le_rfl]
  | succ t ih => simp only [runValue, h (t + 1) le_rfl, ih fun s hs => h s (by omega)]

/-- Linearity of `runValue` in the initial state. -/
theorem runValue_smul
    {step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)}
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (c : ℂ) (ψ₀ : ValueState ι V W) (H : ι → D) (t : ℕ) :
    runValue step U (c • ψ₀) H t = c • runValue step U ψ₀ H t := by
  induction t with
  | zero => exact map_smul (U 0) c ψ₀
  | succ t ih => simp only [runValue, ih, map_smul]

/-- Slice of `ValueState ι V (W × G)` at a classical workspace value `g : G`. -/
def vSlice (g : G) (ψ : ValueState ι V (W × G)) : ValueState ι V W :=
  WithLp.toLp 2 fun (i, v, w) => ψ.ofLp (i, v, w, g)

omit [Fintype ι] [Fintype V] [Fintype W] in
@[simp] theorem vSlice_apply (g : G) (ψ : ValueState ι V (W × G)) (i : ι) (v : V) (w : W) :
    (vSlice g ψ).ofLp (i, v, w) = ψ.ofLp (i, v, w, g) := by
  unfold vSlice; rfl

omit [Fintype ι] [Fintype V] [Fintype W] in
@[simp] theorem vSlice_smul (g : G) (c : ℂ) (ψ : ValueState ι V (W × G)) :
    vSlice g (c • ψ) = c • vSlice g ψ := by
  ext ⟨i, v, w⟩; unfold vSlice; rfl

@[simp] theorem vSlice_valueOracle [Fintype G]
    (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (H : ι → D) (g : G) (ψ : ValueState ι V (W × G)) :
    vSlice g (valueOracle step H ψ) = valueOracle step H (vSlice g ψ) := by
  ext ⟨i, v, w⟩
  simp [vSlice, valueOracle_apply]

private def vSplitEquiv : (ι × V × (W × G)) ≃ G × (ι × V × W) where
  toFun | (i, v, w, g) => (g, i, v, w)
  invFun | (g, i, v, w) => (i, v, w, g)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Squared norm equals sum of squared norms of slices. -/
theorem norm_sq_eq_sum_vSlice [Fintype G] (ψ : ValueState ι V (W × G)) :
    ‖ψ‖ ^ 2 = ∑ g : G, ‖vSlice g ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_equiv vSplitEquiv _ (fun p => ‖ψ.ofLp (vSplitEquiv.symm p)‖ ^ 2)
    (fun ⟨_, _, _, _⟩ => rfl), Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun ⟨_, _, _⟩ _ => rfl

/-- Classically controlled linear isometry on `ValueState ι V (W × G)`. -/
noncomputable def vControlled [Fintype G] (V_fam : G → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) :
    ValueState ι V (W × G) →ₗᵢ[ℂ] ValueState ι V (W × G) where
  toFun ψ := WithLp.toLp 2 fun (i, v, w, g) => (V_fam g (vSlice g ψ)).ofLp (i, v, w)
  map_add' ψ φ := by
    ext ⟨i, v, w, g⟩
    dsimp only [PiLp.add_apply]
    have h : vSlice g (ψ + φ) = vSlice g ψ + vSlice g φ := rfl
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨i, v, w, g⟩
    dsimp only [PiLp.smul_apply, RingHom.id_apply]
    have h : vSlice g (c • ψ) = c • vSlice g ψ := rfl
    rw [h, map_smul]; rfl
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (i, v, w, g) => (V_fam g (vSlice g ψ)).ofLp (i, v, w) :
        ValueState ι V (W × G))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [norm_sq_eq_sum_vSlice, norm_sq_eq_sum_vSlice]
      exact sum_congr rfl fun g _ => by rw [← (V_fam g).norm_map (vSlice g ψ)]; rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem vSlice_vControlled [Fintype G]
    (V_fam : G → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (g : G) (ψ : ValueState ι V (W × G)) :
    vSlice g (vControlled V_fam ψ) = V_fam g (vSlice g ψ) := by
  ext ⟨i, v, w⟩; unfold vSlice vControlled; rfl

/-- Classically controlled `runValue` algorithms execute slice-by-slice. -/
theorem vSlice_runValue [Fintype G]
    (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (V_fam : G → ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V (W × G)) (H : ι → D) (g : G) (t : ℕ) :
    vSlice g (runValue step (fun s => vControlled fun h => V_fam h s) ψ₀ H t) =
      runValue step (V_fam g) (vSlice g ψ₀) H t := by
  induction t with
  | zero => exact vSlice_vControlled _ g ψ₀
  | succ t ih => simp only [runValue, vSlice_vControlled, vSlice_valueOracle, ih]

/-- Measurement probability adds up across classical slices `g : G`. -/
theorem measureProb_eq_sum_vSlice [Fintype G] [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    [DecidableEq G] (ψ : ValueState ι V (W × G)) (S : Finset (ι × V × (W × G))) :
    measureProb ψ S =
      ∑ g : G, measureProb (vSlice g ψ) (univ.filter fun (i, v, w) => (i, v, w, g) ∈ S) := by
  simp only [measureProb, sum_filter]
  conv_lhs => rw [← univ_inter S, ← sum_ite_mem]
  rw [Fintype.sum_equiv vSplitEquiv _
    (fun p => if vSplitEquiv.symm p ∈ S then ‖ψ.ofLp (vSplitEquiv.symm p)‖ ^ 2 else 0)
    (fun ⟨_, _, _, _⟩ => by dsimp only [vSplitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; rfl),
    Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun ⟨_, _, _⟩ _ => by
    dsimp only [vSplitEquiv, vSlice, Equiv.coe_fn_symm_mk]; rfl

/-- Permuting basis states of `ValueState ι V W` by an arbitrary permutation. -/
noncomputable def vPermute {κ : Type*} [Fintype κ] (e : Equiv.Perm κ) :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

@[simp] theorem vPermute_apply {κ : Type*} [Fintype κ] (e : Equiv.Perm κ)
    (ψ : EuclideanSpace ℂ κ) (k : κ) :
    (vPermute e ψ).ofLp k = ψ.ofLp (e.symm k) := by
  unfold vPermute; rfl

end ValueRunHelpers

/-! ### Bundled Quantum Value-Query Algorithms (`ValueAlg`) -/

/-- A quantum value-query algorithm over input table `H : ι → D` using the self-inverse XOR oracle
`xorStep enc`, directly wrapping `Cslib.Quantum.runValue` and `Cslib.Quantum.measureProb`. -/
structure ValueAlg (ι D : Type) [Fintype ι] [DecidableEq ι]
    (b : ℕ) (enc : D ↪ BitString b) (α : Type) where
  /-- Finite workspace register type. -/
  Work : Type
  /-- Finiteness of the workspace register. -/
  [instFintype : Fintype Work]
  /-- Decidable equality on the workspace register. -/
  [instDecEq : DecidableEq Work]
  /-- Number of coherent `valueOracle` queries. -/
  queries : ℕ
  /-- Normalized initial quantum state. -/
  init : ValueState ι (BitString b) Work
  /-- Normalization invariant `‖init‖ = 1`. -/
  norm_init : ‖init‖ = 1
  /-- Input-independent linear isometries applied between coherent queries. -/
  unitaries : ℕ → ValueState ι (BitString b) Work →ₗᵢ[ℂ] ValueState ι (BitString b) Work
  /-- Classical readout map from the final computational basis to `α`. -/
  readout : ι × BitString b × Work → α

instance instFintypeValueAlgWork {ι D : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    {enc : D ↪ BitString b} {α : Type} (A : ValueAlg ι D b enc α) : Fintype A.Work :=
  A.instFintype

instance instDecidableEqValueAlgWork {ι D : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    {enc : D ↪ BitString b} {α : Type} (A : ValueAlg ι D b enc α) : DecidableEq A.Work :=
  A.instDecEq

section ValueAlgCore

variable {ι D : Type} [Fintype ι] [DecidableEq ι] {b : ℕ} {enc : D ↪ BitString b}

namespace ValueAlg

/-- Final quantum state of `A` on input table `H : ι → D`. -/
@[expose] noncomputable def finalState {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D) :
    ValueState ι (BitString b) A.Work :=
  runValue (xorStep enc) A.unitaries A.init H A.queries

/-- Explicit `runValue` formula for `ValueAlg.finalState`. -/
theorem finalState_eq_runValue {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D) :
    A.finalState H = runValue (xorStep enc) A.unitaries A.init H A.queries := rfl

theorem norm_finalState {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D) :
    ‖A.finalState H‖ = 1 := by
  rw [finalState, norm_runValue, A.norm_init]

/-- Born-rule probability that measuring `A.finalState H` produces an outcome satisfying `P`. -/
@[expose] noncomputable def prob {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D)
    (P : α → Prop) [DecidablePred P] : ℝ :=
  measureProb (A.finalState H) (univ.filter fun p => P (A.readout p))

/-- Explicit `measureProb` formula for `ValueAlg.prob`. -/
theorem prob_eq_measureProb {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D)
    (P : α → Prop) [DecidablePred P] :
    A.prob H P = measureProb (A.finalState H) (univ.filter fun p => P (A.readout p)) := rfl

theorem prob_nonneg {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D)
    (P : α → Prop) [DecidablePred P] : 0 ≤ A.prob H P :=
  measureProb_nonneg _ _

theorem prob_le_one {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D)
    (P : α → Prop) [DecidablePred P] : A.prob H P ≤ 1 := by
  have hle := measureProb_le_measureProb_univ (A.finalState H)
    (univ.filter fun p => P (A.readout p))
  rw [measureProb_univ, A.norm_finalState, one_pow] at hle
  exact hle

theorem prob_mono {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a → Q a) :
    A.prob H P ≤ A.prob H Q := by
  unfold prob measureProb
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro p hp
  simp only [mem_filter, mem_univ, true_and] at hp ⊢
  exact h _ hp

theorem prob_compl {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D)
    (P : α → Prop) [DecidablePred P] :
    A.prob H (fun a => ¬ P a) = 1 - A.prob H P := by
  unfold prob measureProb
  have hsum := sum_filter_add_sum_filter_not
    (s := (univ : Finset (ι × BitString b × A.Work)))
    (p := fun p => P (A.readout p))
    (f := fun p => ‖(A.finalState H).ofLp p‖ ^ 2)
  have htot : ∑ p : ι × BitString b × A.Work, ‖(A.finalState H).ofLp p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, A.norm_finalState, one_pow]
  linarith

theorem prob_or_le {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    A.prob H (fun a => P a ∨ Q a) ≤ A.prob H P + A.prob H Q := by
  unfold prob measureProb
  have hsub :
      (univ.filter fun p : ι × BitString b × A.Work => P (A.readout p) ∨ Q (A.readout p)) ⊆
      (univ.filter fun p => P (A.readout p)) ∪ (univ.filter fun p => Q (A.readout p)) := by
    intro p hp; simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢; exact hp
  calc ∑ p ∈ univ.filter (fun p => P (A.readout p) ∨ Q (A.readout p)),
          ‖(A.finalState H).ofLp p‖ ^ 2
      ≤ ∑ p ∈ (univ.filter fun p => P (A.readout p)) ∪
          (univ.filter fun p => Q (A.readout p)), ‖(A.finalState H).ofLp p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ (∑ p ∈ univ.filter (fun p => P (A.readout p)), ‖(A.finalState H).ofLp p‖ ^ 2) +
        (∑ p ∈ univ.filter (fun p => Q (A.readout p)), ‖(A.finalState H).ofLp p‖ ^ 2) := by
        have h := Finset.sum_union_inter
          (s₁ := univ.filter fun p : ι × BitString b × A.Work => P (A.readout p))
          (s₂ := univ.filter fun p : ι × BitString b × A.Work => Q (A.readout p))
          (f := fun p => ‖(A.finalState H).ofLp p‖ ^ 2)
        have hnn : 0 ≤ ∑ p ∈ (univ.filter fun p => P (A.readout p)) ∩
            (univ.filter fun p => Q (A.readout p)), ‖(A.finalState H).ofLp p‖ ^ 2 :=
          sum_nonneg fun _ _ => sq_nonneg _
        linarith

theorem prob_eq_sum_pointwise {α : Type} [Fintype α] [DecidableEq α]
    (A : ValueAlg ι D b enc α) (H : ι → D) (P : α → Prop) [DecidablePred P] :
    A.prob H P = ∑ a ∈ univ.filter P, A.prob H (· = a) := by
  unfold prob measureProb
  have hpart :
      (univ.filter fun p : ι × BitString b × A.Work => P (A.readout p)) =
      (univ.filter P).biUnion
        (fun a => univ.filter fun p : ι × BitString b × A.Work => A.readout p = a) := by
    ext p; simp
  rw [hpart, sum_biUnion]
  intro a₁ _ a₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
  exact hne (hp₁.symm.trans hp₂)

/-- Zero-query constant algorithm returning `a : α`. -/
noncomputable def pure [Nonempty ι] {α : Type} (a : α) : ValueAlg ι D b enc α where
  Work := Unit
  queries := 0
  init := ket (Classical.arbitrary ι, 0, ())
  norm_init := by simp [norm_ket]
  unitaries _ := LinearIsometry.id
  readout _ := a

@[simp] theorem queries_pure [Nonempty ι] {α : Type} (a : α) :
    (pure (ι := ι) (D := D) (b := b) (enc := enc) a).queries = 0 := by
  unfold pure; rfl

@[simp] theorem prob_pure [Nonempty ι] {α : Type} (a : α) (H : ι → D)
    (P : α → Prop) [DecidablePred P] :
    (pure (ι := ι) (D := D) (b := b) (enc := enc) a).prob H P = if P a then 1 else 0 := by
  unfold prob finalState pure
  simp only [runValue, LinearIsometry.id_apply, measureProb]
  by_cases h : P a
  · simp only [h, ↓reduceIte, filter_true, ket_apply]
    rw [Fintype.sum_eq_single (Classical.arbitrary ι, 0, ()) (fun x hx => by simp [hx])]
    simp
  · simp [h]

/-- Post-compose the classical readout of `A` with `f : α → β` at zero query cost. -/
noncomputable def map {α β : Type} (f : α → β) (A : ValueAlg ι D b enc α) :
    ValueAlg ι D b enc β where
  Work := A.Work
  queries := A.queries
  init := A.init
  norm_init := A.norm_init
  unitaries := A.unitaries
  readout p := f (A.readout p)

@[simp] theorem queries_map {α β : Type} (f : α → β) (A : ValueAlg ι D b enc α) :
    (A.map f).queries = A.queries := by
  unfold map; rfl

@[simp] theorem prob_map {α β : Type} (f : α → β) (A : ValueAlg ι D b enc α) (H : ι → D)
    (P : β → Prop) [DecidablePred P] :
    (A.map f).prob H P = A.prob H (fun a => P (f a)) := by
  unfold prob finalState map; rfl

/-- Any `ValueAlg` has a nonempty workspace (since `‖init‖ = 1`). -/
theorem nonempty_work {α : Type} (A : ValueAlg ι D b enc α) : Nonempty A.Work := by
  by_contra h
  have hEmp : IsEmpty A.Work := not_nonempty_iff.mp h
  have hz : A.init = 0 := by ext p; exact IsEmpty.elim hEmp p.2.2
  have h0 := A.norm_init
  rw [hz, norm_zero] at h0
  norm_num at h0

/-- Reindex a `ValueAlg`'s workspace along a bijection `e : A.Work ≃ W'`. -/
noncomputable def reindexWork {α W' : Type} [Fintype W'] [DecidableEq W']
    (A : ValueAlg ι D b enc α) (e : A.Work ≃ W') : ValueAlg ι D b enc α :=
  let iso : ValueState ι (BitString b) A.Work ≃ₗᵢ[ℂ] ValueState ι (BitString b) W' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongrRight fun _ => Equiv.prodCongrRight fun _ => e)
  { Work := W'
    queries := A.queries
    init := iso A.init
    norm_init := by rw [iso.norm_map, A.norm_init]
    unitaries := fun t => iso.toLinearIsometry.comp ((A.unitaries t).comp iso.symm.toLinearIsometry)
    readout := fun (i, v, w') => A.readout (i, v, e.symm w') }

/-- Internal sequential composition `bindRaw` when the continuation family `B` shares a common
workspace type `W₂` and query budget `T₂`. Uses the flat workspace `W₁ × W₂ × ι × BitString b`,
swapping only `(i, v) ↔ (i', v')` between Stage 1 and Stage 2. -/
private noncomputable def bindRaw [Nonempty ι] {α β W₂ : Type} [Fintype W₂] [DecidableEq W₂]
    [Nonempty W₂] (A : ValueAlg ι D b enc α) (T₂ : ℕ)
    (init₂ : α → ValueState ι (BitString b) W₂)
    (U₂ : α → ℕ → ValueState ι (BitString b) W₂ →ₗᵢ[ℂ] ValueState ι (BitString b) W₂)
    (out₂ : α → (ι × BitString b × W₂) → β) : ValueAlg ι D b enc β :=
  let i₀ : ι := Classical.arbitrary ι
  let w₂₀ : W₂ := Classical.arbitrary W₂
  let q₂₀ : ValueState ι (BitString b) W₂ := ket (i₀, 0, w₂₀)
  -- Reindex `W₁ × W₂ × ι × BitString b` as `W₂ × (W₁ × ι × BitString b)` for Stage 2 control.
  let eStage2 : (ι × BitString b × (A.Work × W₂ × ι × BitString b)) ≃
      (ι × BitString b × (W₂ × (A.Work × ι × BitString b))) :=
    { toFun := fun (i, v, w₁, w₂, i', v') => (i, v, w₂, w₁, i', v')
      invFun := fun (i, v, w₂, w₁, i', v') => (i, v, w₁, w₂, i', v')
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  let iso2 : ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) ≃ₗᵢ[ℂ]
      ValueState ι (BitString b) (W₂ × (A.Work × ι × BitString b)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eStage2
  let swapIV : Equiv.Perm (ι × BitString b × (A.Work × W₂ × ι × BitString b)) :=
    { toFun := fun (i, v, w₁, w₂, i', v') => (i', v', w₁, w₂, i, v)
      invFun := fun (i, v, w₁, w₂, i', v') => (i', v', w₁, w₂, i, v)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  let ctrl2 (F : (A.Work × ι × BitString b) →
      ValueState ι (BitString b) W₂ →ₗᵢ[ℂ] ValueState ι (BitString b) W₂) :
      ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) →ₗᵢ[ℂ]
        ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) :=
    iso2.symm.toLinearIsometry.comp ((vControlled F).comp iso2.toLinearIsometry)
  let prep2 (g : A.Work × ι × BitString b) :
      ValueState ι (BitString b) W₂ →ₗᵢ[ℂ] ValueState ι (BitString b) W₂ :=
    let a := A.readout (g.2.1, g.2.2, g.1)
    (U₂ a 0).comp (unitaryMapUnit q₂₀ (init₂ a)).toLinearIsometry
  let initComb : ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) :=
    WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') =>
      if (w₂, i', v') = (w₂₀, i₀, 0) then A.init.ofLp (i, v, w₁) else 0
  have hnormComb : ‖initComb‖ = 1 := by
    have hsq : ‖initComb‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_vSlice]
      rw [Fintype.sum_eq_single (w₂₀, i₀, (0 : BitString b)) (fun g hg => by
        have hzero : vSlice g initComb = 0 := by
          ext ⟨i, v, w₁⟩
          simp [vSlice, initComb, hg]
        simp [hzero])]
      have hsame : vSlice (w₂₀, i₀, (0 : BitString b)) initComb = A.init := by
        ext ⟨i, v, w₁⟩
        simp [vSlice, initComb]
      rw [hsame, A.norm_init, one_pow]
    nlinarith [norm_nonneg initComb]
  { Work := A.Work × W₂ × ι × BitString b
    queries := A.queries + T₂
    init := initComb
    norm_init := hnormComb
    unitaries := fun t =>
      if t < A.queries then
        vControlled fun _ => A.unitaries t
      else if t = A.queries then
        (ctrl2 prep2).comp ((vPermute swapIV).toLinearIsometry.comp
          (vControlled fun _ => A.unitaries A.queries))
      else
        ctrl2 fun g => U₂ (A.readout (g.2.1, g.2.2, g.1)) (t - A.queries)
    readout := fun (i₂, v₂, w₁, w₂, i₁, v₁) =>
      out₂ (A.readout (i₁, v₁, w₁)) (i₂, v₂, w₂) }

/-- Exact final-state amplitude formula for `bindRaw`: the amplitude at
`((i₂, v₂), (w₁, w₂, i₁, v₁))` is the product of Stage 1's final amplitude at `(i₁, v₁, w₁)` and
Stage 2's final amplitude at `(i₂, v₂, w₂)`. -/
private theorem finalState_bindRaw [Nonempty ι] {α β W₂ : Type} [Fintype W₂] [DecidableEq W₂]
    [Nonempty W₂] (A : ValueAlg ι D b enc α) (T₂ : ℕ)
    (init₂ : α → ValueState ι (BitString b) W₂) (hinit₂ : ∀ a, ‖init₂ a‖ = 1)
    (U₂ : α → ℕ → ValueState ι (BitString b) W₂ →ₗᵢ[ℂ] ValueState ι (BitString b) W₂)
    (out₂ : α → (ι × BitString b × W₂) → β) (H : ι → D)
    (i₂ : ι) (v₂ : BitString b) (w₁ : A.Work) (w₂ : W₂) (i₁ : ι) (v₁ : BitString b) :
    ((bindRaw A T₂ init₂ U₂ out₂).finalState H).ofLp (i₂, v₂, w₁, w₂, i₁, v₁) =
      (A.finalState H).ofLp (i₁, v₁, w₁) *
        (runValue (xorStep enc) (U₂ (A.readout (i₁, v₁, w₁)))
          (init₂ (A.readout (i₁, v₁, w₁))) H T₂).ofLp (i₂, v₂, w₂) := by
  let i₀ : ι := Classical.arbitrary ι
  let w₂₀ : W₂ := Classical.arbitrary W₂
  let q₂₀ : ValueState ι (BitString b) W₂ := ket (i₀, 0, w₂₀)
  have hq₂₀ : ‖q₂₀‖ = 1 := by simp [q₂₀, norm_ket]
  let eStage2 : (ι × BitString b × (A.Work × W₂ × ι × BitString b)) ≃
      (ι × BitString b × (W₂ × (A.Work × ι × BitString b))) :=
    { toFun := fun (i, v, w₁, w₂, i', v') => (i, v, w₂, w₁, i', v')
      invFun := fun (i, v, w₂, w₁, i', v') => (i, v, w₁, w₂, i', v')
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  let iso2 : ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) ≃ₗᵢ[ℂ]
      ValueState ι (BitString b) (W₂ × (A.Work × ι × BitString b)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eStage2
  let swapIV : Equiv.Perm (ι × BitString b × (A.Work × W₂ × ι × BitString b)) :=
    { toFun := fun (i, v, w₁, w₂, i', v') => (i', v', w₁, w₂, i, v)
      invFun := fun (i, v, w₁, w₂, i', v') => (i', v', w₁, w₂, i, v)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  let ctrl2 (F : (A.Work × ι × BitString b) →
      ValueState ι (BitString b) W₂ →ₗᵢ[ℂ] ValueState ι (BitString b) W₂) :
      ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) →ₗᵢ[ℂ]
        ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) :=
    iso2.symm.toLinearIsometry.comp ((vControlled F).comp iso2.toLinearIsometry)
  let prep2 (g : A.Work × ι × BitString b) :
      ValueState ι (BitString b) W₂ →ₗᵢ[ℂ] ValueState ι (BitString b) W₂ :=
    let a := A.readout (g.2.1, g.2.2, g.1)
    (U₂ a 0).comp (unitaryMapUnit q₂₀ (init₂ a)).toLinearIsometry
  let initB : ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) :=
    WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') =>
      if (w₂, i', v') = (w₂₀, i₀, 0) then A.init.ofLp (i, v, w₁) else 0
  let UB : ℕ → ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) →ₗᵢ[ℂ]
      ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) := fun t =>
    if t < A.queries then
      vControlled fun _ => A.unitaries t
    else if t = A.queries then
      (ctrl2 prep2).comp ((vPermute swapIV).toLinearIsometry.comp
        (vControlled fun _ => A.unitaries A.queries))
    else
      ctrl2 fun g => U₂ (A.readout (g.2.1, g.2.2, g.1)) (t - A.queries)
  set F₁ := A.finalState H
  let U_stage1 : ℕ → ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) →ₗᵢ[ℂ]
      ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b) :=
    fun s => vControlled fun _ => A.unitaries s
  have hstage1_slice (g : W₂ × ι × BitString b) :
      vSlice g (runValue (xorStep enc) U_stage1 initB H A.queries) =
        if g = (w₂₀, i₀, 0) then F₁ else 0 := by
    rw [vSlice_runValue]
    split_ifs with hg
    · have hinit_g : vSlice g initB = A.init := by
        ext ⟨i, v, w⟩; simp [initB, vSlice, hg]
      rw [hinit_g]; rfl
    · have hinit_g : vSlice g initB = 0 := by
        ext ⟨i, v, w⟩; simp [initB, vSlice, hg]
      rw [hinit_g]
      conv_lhs => rw [← zero_smul ℂ A.init]
      rw [runValue_smul, zero_smul]
  have hmid : runValue (xorStep enc) UB initB H A.queries =
      iso2.symm (vControlled (fun g : A.Work × ι × BitString b =>
          let a := A.readout (g.2.1, g.2.2, g.1)
          (U₂ a 0).comp (unitaryMapUnit q₂₀ (init₂ a)).toLinearIsometry)
        (iso2 (vPermute swapIV (runValue (xorStep enc) U_stage1 initB H A.queries)))) := by
    cases hq : A.queries with
    | zero =>
      simp only [runValue, UB, hq, lt_irrefl, ↓reduceIte, U_stage1, ctrl2, prep2]
      rfl
    | succ T₁' =>
      simp only [runValue]
      have hpre : runValue (xorStep enc) UB initB H T₁' =
          runValue (xorStep enc) U_stage1 initB H T₁' :=
        runValue_congr (fun s hs => by
          simp only [UB, hq, show s < T₁' + 1 by omega, ↓reduceIte, U_stage1])
          initB H
      rw [hpre]
      simp only [UB, hq, lt_irrefl, ↓reduceIte, U_stage1, ctrl2, prep2]
      rfl
  have hmid_slice (g : A.Work × ι × BitString b) :
      vSlice g (iso2 (runValue (xorStep enc) UB initB H A.queries)) =
        F₁.ofLp (g.2.1, g.2.2, g.1) •
          U₂ (A.readout (g.2.1, g.2.2, g.1)) 0 (init₂ (A.readout (g.2.1, g.2.2, g.1))) := by
    rw [hmid, iso2.apply_symm_apply, vSlice_vControlled]
    have hswap_slice :
        vSlice g (iso2 (vPermute swapIV (runValue (xorStep enc) U_stage1 initB H A.queries))) =
          F₁.ofLp (g.2.1, g.2.2, g.1) • q₂₀ := by
      ext ⟨i', v', w₂'⟩
      have hc := congrArg (fun φ => φ.ofLp (g.2.1, g.2.2, g.1)) (hstage1_slice (w₂', i', v'))
      simp only [vSlice_apply] at hc
      change (vPermute swapIV (runValue (xorStep enc) U_stage1 initB H A.queries)).ofLp
        (i', v', g.1, w₂', g.2.1, g.2.2) = _
      rw [vPermute_apply]
      change (runValue (xorStep enc) U_stage1 initB H A.queries).ofLp
        (g.2.1, g.2.2, g.1, w₂', i', v') = _
      rw [hc]
      simp only [PiLp.smul_apply, smul_eq_mul, q₂₀, ket_apply]
      by_cases h : (w₂', i', v') = (w₂₀, i₀, 0)
      · have h' : (i', v', w₂') = (i₀, 0, w₂₀) := by
          rcases Prod.mk.inj h with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          rfl
        simp [h, h']
      · have h' : (i', v', w₂') ≠ (i₀, 0, w₂₀) := by
          intro heq
          apply h
          rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          rfl
        simp [h, h']
    rw [hswap_slice, map_smul, LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, unitaryMapUnit_apply _ _ hq₂₀ (hinit₂ _)]
  have hiso2_oracle (ψ : ValueState ι (BitString b) (A.Work × W₂ × ι × BitString b)) :
      iso2 (valueOracle (xorStep enc) H ψ) = valueOracle (xorStep enc) H (iso2 ψ) := by
    ext ⟨i, v, w₂', w₁', i₁', v₁'⟩
    simp [iso2, eStage2, valueOracle_apply]
  let U_stage2 : ℕ → ValueState ι (BitString b) (W₂ × (A.Work × ι × BitString b)) →ₗᵢ[ℂ]
      ValueState ι (BitString b) (W₂ × (A.Work × ι × BitString b)) := fun r =>
    vControlled fun g => if r = 0 then LinearIsometry.id else U₂ (A.readout (g.2.1, g.2.2, g.1)) r
  have hstage2 :
      iso2 (runValue (xorStep enc) UB initB H (A.queries + T₂)) =
        runValue (xorStep enc) U_stage2
          (iso2 (runValue (xorStep enc) UB initB H A.queries)) H T₂ := by
    induction T₂ with
    | zero =>
      simp only [Nat.add_zero, runValue, U_stage2]
      ext ⟨i, v, w₂', w₁', i₁', v₁'⟩
      simp [vControlled, vSlice]
    | succ r ih =>
      rw [← Nat.add_assoc]
      simp only [runValue]
      rw [← ih, ← hiso2_oracle]
      have hUr : UB (A.queries + r + 1) =
          iso2.symm.toLinearIsometry.comp
            ((vControlled fun g : A.Work × ι × BitString b =>
              U₂ (A.readout (g.2.1, g.2.2, g.1)) (r + 1)).comp iso2.toLinearIsometry) := by
        simp only [UB, ctrl2, show ¬ A.queries + r + 1 < A.queries by omega,
          show A.queries + r + 1 ≠ A.queries by omega, ↓reduceIte,
          show A.queries + r + 1 - A.queries = r + 1 by omega]
      rw [hUr]
      simp only [LinearIsometry.coe_comp, Function.comp_apply,
        LinearIsometryEquiv.coe_toLinearIsometry, iso2.apply_symm_apply, U_stage2,
        Nat.succ_ne_zero, ↓reduceIte]
  have hU₂_shift (a : α) :
      runValue (xorStep enc) (fun r => if r = 0 then LinearIsometry.id else U₂ a r)
        (U₂ a 0 (init₂ a)) H T₂ = runValue (xorStep enc) (U₂ a) (init₂ a) H T₂ := by
    simpa [runValue] using
      (runValue_add_congr (step := xorStep enc) (U := U₂ a) (T₀ := 0) (s := T₂)
        (by simp) (fun _ _ => by simp) (init₂ a) H).symm
  have hfinal_slice := congrArg (fun φ => φ.ofLp (i₂, v₂, w₂))
    (show vSlice (w₁, i₁, v₁) (iso2 (runValue (xorStep enc) UB initB H (A.queries + T₂))) =
        F₁.ofLp (i₁, v₁, w₁) • runValue (xorStep enc) (U₂ (A.readout (i₁, v₁, w₁)))
          (init₂ (A.readout (i₁, v₁, w₁))) H T₂ by
      rw [hstage2, vSlice_runValue, hmid_slice, runValue_smul, hU₂_shift])
  simp only [vSlice_apply, PiLp.smul_apply, smul_eq_mul] at hfinal_slice
  exact hfinal_slice

/-- Exact monadic probability law for `bindRaw`. -/
private theorem prob_bindRaw [Nonempty ι] {α β W₂ : Type} [Fintype α] [DecidableEq α]
    [Fintype W₂] [DecidableEq W₂] [Nonempty W₂] (A : ValueAlg ι D b enc α) (T₂ : ℕ)
    (init₂ : α → ValueState ι (BitString b) W₂) (hinit₂ : ∀ a, ‖init₂ a‖ = 1)
    (U₂ : α → ℕ → ValueState ι (BitString b) W₂ →ₗᵢ[ℂ] ValueState ι (BitString b) W₂)
    (out₂ : α → (ι × BitString b × W₂) → β) (H : ι → D) (P : β → Prop) [DecidablePred P] :
    (bindRaw A T₂ init₂ U₂ out₂).prob H P =
      ∑ a : α, A.prob H (· = a) *
        measureProb (runValue (xorStep enc) (U₂ a) (init₂ a) H T₂)
          (univ.filter fun q₂ => P (out₂ a q₂)) := by
  let e : (ι × BitString b × (A.Work × W₂ × ι × BitString b)) ≃
      (ι × BitString b × A.Work) × (ι × BitString b × W₂) :=
    { toFun := fun (i₂, v₂, w₁, w₂, i₁, v₁) => ((i₁, v₁, w₁), (i₂, v₂, w₂))
      invFun := fun ((i₁, v₁, w₁), (i₂, v₂, w₂)) => (i₂, v₂, w₁, w₂, i₁, v₁)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
  unfold prob measureProb
  rw [sum_filter]
  change ∑ a : ι × BitString b × (A.Work × W₂ × ι × BitString b),
      (if P (out₂ (A.readout (a.2.2.2.2.1, a.2.2.2.2.2, a.2.2.1)) (a.1, a.2.1, a.2.2.2.1)) then
        ‖((bindRaw A T₂ init₂ U₂ out₂).finalState H).ofLp a‖ ^ 2
      else 0) = _
  rw [Fintype.sum_equiv e _
    (fun p => if P (out₂ (A.readout p.1) p.2) then
        ‖(A.finalState H).ofLp p.1‖ ^ 2 *
          ‖(runValue (xorStep enc) (U₂ (A.readout p.1)) (init₂ (A.readout p.1)) H T₂).ofLp p.2‖ ^ 2
      else 0)
    (fun ⟨i₂, v₂, w₁, w₂, i₁, v₁⟩ => by
      dsimp only [e, Equiv.coe_fn_mk]
      split_ifs
      · exact (congrArg (fun z : ℂ => ‖z‖ ^ 2)
          (finalState_bindRaw A T₂ init₂ hinit₂ U₂ out₂ H i₂ v₂ w₁ w₂ i₁ v₁)).trans
          (by rw [norm_mul, mul_pow])
      · rfl)]
  rw [Fintype.sum_prod_type]
  have hinner (q₁ : ι × BitString b × A.Work) :
      ∑ q₂ : ι × BitString b × W₂,
        (if P (out₂ (A.readout q₁) q₂) then
          ‖(A.finalState H).ofLp q₁‖ ^ 2 *
            ‖(runValue (xorStep enc) (U₂ (A.readout q₁)) (init₂ (A.readout q₁)) H T₂).ofLp q₂‖ ^ 2
        else 0) =
      ‖(A.finalState H).ofLp q₁‖ ^ 2 *
        measureProb (runValue (xorStep enc) (U₂ (A.readout q₁)) (init₂ (A.readout q₁)) H T₂)
          (univ.filter fun q₂ => P (out₂ (A.readout q₁) q₂)) := by
    rw [measureProb, sum_filter, mul_sum]
    refine sum_congr rfl fun q₂ _ => ?_
    split_ifs <;> ring
  simp_rw [hinner]
  have hgroup :
      ∑ q₁ : ι × BitString b × A.Work,
        ‖(A.finalState H).ofLp q₁‖ ^ 2 *
          measureProb (runValue (xorStep enc) (U₂ (A.readout q₁)) (init₂ (A.readout q₁)) H T₂)
            (univ.filter fun q₂ => P (out₂ (A.readout q₁) q₂)) =
      ∑ a : α, ∑ q₁ ∈ univ.filter (fun q₁ : ι × BitString b × A.Work => A.readout q₁ = a),
        ‖(A.finalState H).ofLp q₁‖ ^ 2 *
          measureProb (runValue (xorStep enc) (U₂ a) (init₂ a) H T₂)
            (univ.filter fun q₂ => P (out₂ a q₂)) := by
    have huniv : (univ : Finset (ι × BitString b × A.Work)) =
        (univ : Finset α).biUnion (fun a => univ.filter fun q₁ => A.readout q₁ = a) := by
      ext q₁; simp
    conv_lhs => rw [huniv]
    rw [sum_biUnion]
    · refine sum_congr rfl fun a _ => sum_congr rfl fun q₁ hq₁ => ?_
      rw [(mem_filter.mp hq₁).2]
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q₁ h₁ h₂
      exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  rw [hgroup]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul]
  rfl

/-- Pad `A` from `A.queries` queries to any `T' ≥ A.queries` queries without altering its output
distribution, implemented directly via `bindRaw` with an idle `Unit` continuation. -/
noncomputable def pad [Nonempty ι] {α : Type} (A : ValueAlg ι D b enc α) (T' : ℕ) :
    ValueAlg ι D b enc α :=
  let i₀ : ι := Classical.arbitrary ι
  bindRaw A (T' - A.queries) (fun _ => ket (i₀, 0, ()))
    (fun _ _ => LinearIsometry.id) (fun a _ => a)

theorem queries_pad [Nonempty ι] {α : Type} (A : ValueAlg ι D b enc α) (T' : ℕ)
    (hT : A.queries ≤ T') : (A.pad T').queries = T' := by
  unfold pad bindRaw
  dsimp only
  omega

theorem prob_pad [Nonempty ι] {α : Type}
    (A : ValueAlg ι D b enc α) (T' : ℕ) (H : ι → D)
    (P : α → Prop) [DecidablePred P] :
    (A.pad T').prob H P = A.prob H P := by
  let e : (ι × BitString b × (A.Work × Unit × ι × BitString b)) ≃
      (ι × BitString b × A.Work) × (ι × BitString b × Unit) :=
    { toFun := fun (i₂, v₂, w₁, w₂, i₁, v₁) => ((i₁, v₁, w₁), (i₂, v₂, w₂))
      invFun := fun ((i₁, v₁, w₁), (i₂, v₂, w₂)) => (i₂, v₂, w₁, w₂, i₁, v₁)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
  unfold pad prob measureProb
  rw [sum_filter, sum_filter]
  change ∑ a : ι × BitString b × (A.Work × Unit × ι × BitString b),
      (if P (A.readout (a.2.2.2.2.1, a.2.2.2.2.2, a.2.2.1)) then
        ‖((bindRaw A (T' - A.queries) (fun _ => ket (Classical.arbitrary ι, 0, ()))
          (fun _ _ => LinearIsometry.id) (fun a _ => a)).finalState H).ofLp a‖ ^ 2
      else 0) = _
  rw [Fintype.sum_equiv e _
    (fun p => if P (A.readout p.1) then
        ‖(A.finalState H).ofLp p.1‖ ^ 2 *
          ‖(runValue (xorStep enc) (fun _ => LinearIsometry.id)
            (ket (Classical.arbitrary ι, 0, ())) H (T' - A.queries)).ofLp p.2‖ ^ 2
      else 0)
    (fun ⟨i₂, v₂, w₁, w₂, i₁, v₁⟩ => by
      dsimp only [e, Equiv.coe_fn_mk]
      split_ifs
      · exact (congrArg (fun z : ℂ => ‖z‖ ^ 2)
          (finalState_bindRaw A (T' - A.queries) (fun _ => ket (Classical.arbitrary ι, 0, ()))
            (fun _ => norm_ket _) (fun _ _ => LinearIsometry.id) (fun a _ => a)
            H i₂ v₂ w₁ w₂ i₁ v₁)).trans (by rw [norm_mul, mul_pow])
      · rfl)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun q₁ _ => ?_
  by_cases h : P (A.readout q₁)
  · simp only [h, ↓reduceIte, ← mul_sum]
    have hnorm : ∑ q₂ : ι × BitString b × Unit,
        ‖(runValue (xorStep enc) (fun _ => LinearIsometry.id)
          (ket (Classical.arbitrary ι, 0, ())) H (T' - A.queries)).ofLp q₂‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_runValue, norm_ket, one_pow]
    rw [hnorm, mul_one]
  · simp [h]

/-- Embed a family of workspaces `W : α → Type` into `Σ a, W a`, acting as `U a` on summand `a`
and identity elsewhere. -/
private noncomputable def sigmaLiftIso {α : Type} [Fintype α] [DecidableEq α]
    (W : α → Type) [∀ a, Fintype (W a)] (a₀ : α)
    (f : ValueState ι (BitString b) (W a₀) →ₗᵢ[ℂ] ValueState ι (BitString b) (W a₀)) :
    ValueState ι (BitString b) (Σ a, W a) →ₗᵢ[ℂ] ValueState ι (BitString b) (Σ a, W a) where
  toFun ψ := WithLp.toLp 2 fun (i, v, ⟨a, w⟩) =>
    if h : a = a₀ then
      (f (WithLp.toLp 2 fun (i', v', w') => ψ.ofLp (i', v', ⟨a₀, w'⟩))).ofLp (i, v, h ▸ w)
    else ψ.ofLp (i, v, ⟨a, w⟩)
  map_add' ψ φ := by
    ext ⟨i, v, ⟨a, w⟩⟩
    dsimp only [PiLp.add_apply]
    split_ifs with h
    · have hadd : (WithLp.toLp 2 fun x : ι × BitString b × W a₀ =>
            ψ.ofLp (x.1, x.2.1, ⟨a₀, x.2.2⟩) + φ.ofLp (x.1, x.2.1, ⟨a₀, x.2.2⟩) :
          ValueState ι (BitString b) (W a₀)) =
          (WithLp.toLp 2 fun x => ψ.ofLp (x.1, x.2.1, ⟨a₀, x.2.2⟩)) +
          (WithLp.toLp 2 fun x => φ.ofLp (x.1, x.2.1, ⟨a₀, x.2.2⟩)) := rfl
      rw [hadd, map_add]
      rfl
    · rfl
  map_smul' c ψ := by
    ext ⟨i, v, ⟨a, w⟩⟩
    dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with h
    · have hsmul : (WithLp.toLp 2 fun x : ι × BitString b × W a₀ =>
            c * ψ.ofLp (x.1, x.2.1, ⟨a₀, x.2.2⟩) :
          ValueState ι (BitString b) (W a₀)) =
          c • (WithLp.toLp 2 fun x => ψ.ofLp (x.1, x.2.1, ⟨a₀, x.2.2⟩)) := rfl
      rw [hsmul, map_smul]
      rfl
    · rfl
  norm_map' ψ := by
    let e : (ι × BitString b × (Σ a, W a)) ≃ Σ a, (ι × BitString b × W a) :=
      { toFun := fun (i, v, ⟨a, w⟩) => ⟨a, (i, v, w)⟩
        invFun := fun ⟨a, (i, v, w)⟩ => (i, v, ⟨a, w⟩)
        left_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
    have hsq : ‖(WithLp.toLp 2 fun (i, v, ⟨a, w⟩) =>
        if h : a = a₀ then
          (f (WithLp.toLp 2 fun (i', v', w') => ψ.ofLp (i', v', ⟨a₀, w'⟩))).ofLp (i, v, h ▸ w)
        else ψ.ofLp (i, v, ⟨a, w⟩) : ValueState ι (BitString b) (Σ a, W a))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv e _ (fun s => ‖(if h : s.1 = a₀ then
          (f (WithLp.toLp 2 fun (i', v', w') => ψ.ofLp (i', v', ⟨a₀, w'⟩))).ofLp
            (s.2.1, s.2.2.1, h ▸ s.2.2.2)
        else ψ.ofLp (s.2.1, s.2.2.1, ⟨s.1, s.2.2.2⟩))‖ ^ 2) (fun ⟨_, _, ⟨_, _⟩⟩ => rfl)]
      rw [Fintype.sum_equiv e _ (fun s => ‖ψ.ofLp (s.2.1, s.2.2.1, ⟨s.1, s.2.2.2⟩)‖ ^ 2)
        (fun ⟨_, _, ⟨_, _⟩⟩ => rfl)]
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : a = a₀
      · subst h
        simp only [↓reduceDIte]
        have hn := congrArg (· ^ 2)
          (f.norm_map (WithLp.toLp 2 fun (i', v', w') => ψ.ofLp (i', v', ⟨a, w'⟩)))
        simpa only [EuclideanSpace.norm_sq_eq] using hn
      · simp only [h, ↓reduceDIte]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Embed a state on `W a₀` into `Σ a, W a` by zero on other summands. -/
private noncomputable def sigmaEmbedState {α : Type} [DecidableEq α]
    (W : α → Type) (a₀ : α)
    (ψ : ValueState ι (BitString b) (W a₀)) : ValueState ι (BitString b) (Σ a, W a) :=
  WithLp.toLp 2 fun (i, v, ⟨a, w⟩) =>
    if h : a = a₀ then ψ.ofLp (i, v, h ▸ w) else 0

omit [DecidableEq ι] in
private theorem norm_sigmaEmbedState {α : Type} [Fintype α] [DecidableEq α]
    (W : α → Type) [∀ a, Fintype (W a)] (a₀ : α)
    (ψ : ValueState ι (BitString b) (W a₀)) :
    ‖sigmaEmbedState W a₀ ψ‖ = ‖ψ‖ := by
  let e : (ι × BitString b × (Σ a, W a)) ≃ Σ a, (ι × BitString b × W a) :=
    { toFun := fun (i, v, ⟨a, w⟩) => ⟨a, (i, v, w)⟩
      invFun := fun ⟨a, (i, v, w)⟩ => (i, v, ⟨a, w⟩)
      left_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
  have hsq : ‖sigmaEmbedState W a₀ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, sigmaEmbedState]
    rw [Fintype.sum_equiv e _ (fun s =>
      ‖if h : s.1 = a₀ then ψ.ofLp (s.2.1, s.2.2.1, h ▸ s.2.2.2) else 0‖ ^ 2)
      (fun ⟨_, _, ⟨_, _⟩⟩ => rfl), Fintype.sum_sigma]
    rw [Fintype.sum_eq_single a₀ (fun a ha => by simp [ha])]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [DecidableEq ι] in
private theorem runValue_sigmaLift {α : Type} [Fintype α] [DecidableEq α]
    (W : α → Type) [∀ a, Fintype (W a)] (a₀ : α)
    (U : ℕ → ValueState ι (BitString b) (W a₀) →ₗᵢ[ℂ] ValueState ι (BitString b) (W a₀))
    (ψ₀ : ValueState ι (BitString b) (W a₀)) (H : ι → D) (t : ℕ) :
    runValue (xorStep enc) (fun s => sigmaLiftIso W a₀ (U s)) (sigmaEmbedState W a₀ ψ₀) H t =
      sigmaEmbedState W a₀ (runValue (xorStep enc) U ψ₀ H t) := by
  induction t with
  | zero =>
    ext ⟨i, v, ⟨a, w⟩⟩
    simp only [runValue, sigmaLiftIso, sigmaEmbedState, LinearIsometry.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    split_ifs with h
    · subst h
      have harg : (WithLp.toLp 2 fun x : ι × BitString b × W a =>
          ψ₀.ofLp (x.1, x.2.1, x.2.2) : ValueState ι (BitString b) (W a)) = ψ₀ := rfl
      rw [harg]
    · rfl
  | succ t ih =>
    rw [runValue, ih, runValue]
    ext ⟨i, v, ⟨a, w⟩⟩
    simp only [sigmaLiftIso, sigmaEmbedState, LinearIsometry.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    split_ifs with h
    · subst h
      have harg : (WithLp.toLp 2 fun (i', v', w') =>
          (valueOracle (xorStep enc) H (WithLp.toLp 2 fun (x : ι × BitString b × (Σ a', W a')) =>
            if h' : x.2.2.1 = a then
              (runValue (xorStep enc) U ψ₀ H t).ofLp (x.1, x.2.1, h' ▸ x.2.2.2)
            else 0)).ofLp (i', v', ⟨a, w'⟩) : ValueState ι (BitString b) (W a)) =
          valueOracle (xorStep enc) H (runValue (xorStep enc) U ψ₀ H t) := by
        ext ⟨i', v', w'⟩; simp [valueOracle_apply]
      rw [harg]
    · simp only [valueOracle_apply, h, ↓reduceDIte]
      have hz : (WithLp.toLp 2 fun _ : BitString b => (0 : ℂ)) =
        (0 : EuclideanSpace ℂ (BitString b)) := rfl
      rw [hz, map_zero]
      rfl

/-- General monadic sequential composition `ValueAlg.bind` for ANY finite continuation family
`B : α → ValueAlg ι D b enc β` (allowing distinct workspace types and distinct query counts!). -/
noncomputable def bind [Nonempty ι] {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : ValueAlg ι D b enc α) (B : α → ValueAlg ι D b enc β) : ValueAlg ι D b enc β :=
  let T₂ := univ.sup fun a : α => (B a).queries
  let Bpad (a : α) : ValueAlg ι D b enc β := (B a).pad T₂
  let W_all := Σ a : α, (Bpad a).Work
  have : Nonempty W_all := ⟨⟨Classical.arbitrary α, Classical.choice (nonempty_work _)⟩⟩
  bindRaw A T₂
    (fun a => sigmaEmbedState (fun a' => (Bpad a').Work) a (Bpad a).init)
    (fun a t => sigmaLiftIso (fun a' => (Bpad a').Work) a ((Bpad a).unitaries t))
    (fun a (i, v, ⟨a', w⟩) =>
      if h : a' = a then (Bpad a).readout (i, v, h ▸ w) else (Bpad a').readout (i, v, w))

theorem queries_bind [Nonempty ι] {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : ValueAlg ι D b enc α) (B : α → ValueAlg ι D b enc β) :
    (A.bind B).queries = A.queries + univ.sup fun a : α => (B a).queries := by
  unfold bind bindRaw; rfl

/-- Exact sequential probability law for `ValueAlg.bind`. -/
theorem prob_bind [Nonempty ι] {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : ValueAlg ι D b enc α) (B : α → ValueAlg ι D b enc β) (H : ι → D)
    (P : β → Prop) [DecidablePred P] :
    (A.bind B).prob H P = ∑ a : α, A.prob H (· = a) * (B a).prob H P := by
  unfold bind
  set T₂ := univ.sup fun a : α => (B a).queries
  set Bpad : ∀ a' : α, ValueAlg ι D b enc β := fun a' => (B a').pad T₂
  have : Nonempty (Σ a' : α, (Bpad a').Work) :=
    ⟨⟨Classical.arbitrary α, Classical.choice (nonempty_work _)⟩⟩
  rw [prob_bindRaw (hinit₂ := fun a => by rw [norm_sigmaEmbedState, (Bpad a).norm_init])]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  rw [runValue_sigmaLift]
  have hmeas :
      measureProb (sigmaEmbedState (fun a' => (Bpad a').Work) a
          (runValue (xorStep enc) (Bpad a).unitaries (Bpad a).init H T₂))
        (univ.filter fun q₂ : ι × BitString b × (Σ a', (Bpad a').Work) =>
          P (if h : q₂.2.2.1 = a then (Bpad a).readout (q₂.1, q₂.2.1, h ▸ q₂.2.2.2)
            else (Bpad q₂.2.2.1).readout (q₂.1, q₂.2.1, q₂.2.2.2))) =
      (Bpad a).prob H P := by
    let e : (ι × BitString b × (Σ a', (Bpad a').Work)) ≃
        Σ a', (ι × BitString b × (Bpad a').Work) :=
      { toFun := fun (i, v, ⟨a', w⟩) => ⟨a', (i, v, w)⟩
        invFun := fun ⟨a', (i, v, w)⟩ => (i, v, ⟨a', w⟩)
        left_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
    unfold prob finalState measureProb
    rw [sum_filter, sum_filter]
    rw [Fintype.sum_equiv e _
      (fun s => if P (if h : s.1 = a then (Bpad a).readout (s.2.1, s.2.2.1, h ▸ s.2.2.2)
          else (Bpad s.1).readout (s.2.1, s.2.2.1, s.2.2.2)) then
        ‖if h : s.1 = a then
          (runValue (xorStep enc) (Bpad a).unitaries (Bpad a).init H T₂).ofLp
            (s.2.1, s.2.2.1, h ▸ s.2.2.2)
        else 0‖ ^ 2 else 0)
      (fun ⟨_, _, ⟨_, _⟩⟩ => by simp [e, sigmaEmbedState])]
    rw [Fintype.sum_sigma, Fintype.sum_eq_single a (fun a' ha' => by
      refine sum_eq_zero fun q _ => ?_
      simp [ha'])]
    simp only [↓reduceDIte]
    have hqpad : (Bpad a).queries = T₂ :=
      queries_pad (B a) T₂ (le_sup (f := fun x : α => (B x).queries) (mem_univ a))
    rw [hqpad]
  rw [hmeas, prob_pad]

/-- Monadic union bound (completeness): if `A` produces a good `a` with probability `≥ 1 - ε₁`
and every good `a` makes `B a` succeed with probability `≥ 1 - ε₂`, then `A.bind B` succeeds
with probability `≥ 1 - (ε₁ + ε₂)`. -/
theorem prob_bind_ge [Nonempty ι] {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : ValueAlg ι D b enc α) (B : α → ValueAlg ι D b enc β) (H : ι → D)
    (Good : α → Prop) [DecidablePred Good] (P : β → Prop) [DecidablePred P] {ε₁ ε₂ : ℝ}
    (hε₂ : 0 ≤ ε₂) (hA : 1 - ε₁ ≤ A.prob H Good)
    (hB : ∀ a, Good a → 1 - ε₂ ≤ (B a).prob H P) :
    1 - (ε₁ + ε₂) ≤ (A.bind B).prob H P := by
  rw [prob_bind]
  have h1 : ∑ a ∈ univ.filter Good, A.prob H (· = a) * (B a).prob H P ≤
      ∑ a : α, A.prob H (· = a) * (B a).prob H P :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ =>
      mul_nonneg (A.prob_nonneg H _) ((B a).prob_nonneg H _)
  have h2 : (1 - ε₂) * A.prob H Good ≤
      ∑ a ∈ univ.filter Good, A.prob H (· = a) * (B a).prob H P := by
    rw [A.prob_eq_sum_pointwise H Good, mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hB a (mem_filter.mp ha).2) (A.prob_nonneg H _)
  have hA1 : A.prob H Good ≤ 1 := A.prob_le_one H Good
  have h3 : 1 - (ε₁ + ε₂) ≤ (1 - ε₂) * A.prob H Good := by nlinarith
  linarith

/-- Monadic union bound (error probability): if `A` produces a good `a` with probability `≥ 1 - ε₁`
and every good `a` keeps `(B a).prob H Bad ≤ ε₂`, then `(A.bind B).prob H Bad ≤ ε₁ + ε₂`. -/
theorem prob_bind_le [Nonempty ι] {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : ValueAlg ι D b enc α) (B : α → ValueAlg ι D b enc β) (H : ι → D)
    (Good : α → Prop) [DecidablePred Good] (Bad : β → Prop) [DecidablePred Bad] {ε₁ ε₂ : ℝ}
    (hε₂ : 0 ≤ ε₂) (hA : 1 - ε₁ ≤ A.prob H Good)
    (hB : ∀ a, Good a → (B a).prob H Bad ≤ ε₂) :
    (A.bind B).prob H Bad ≤ ε₁ + ε₂ := by
  have hcomp := prob_bind_ge A B H Good (fun x => ¬ Bad x) hε₂ hA fun a ha => by
    rw [prob_compl]; linarith [hB a ha]
  rw [prob_compl] at hcomp
  linarith

end ValueAlg

end ValueAlgCore


end Papers.arxiv_2507_13885
