module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_10395.CircuitGates
public import Papers.arxiv_2507_10395.ModifiedShor
public import Papers.arxiv_2507_10395.ModifiedShorCircuit
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Coherent-Error Measurement Twirling for Modified Shor Syndrome Extraction

Formalization of coherent-error measurement twirling for
both even-weight ($2w \ge 2$) and odd-weight ($2m + 1$) modified Shor syndrome extraction circuits
under commuting and anticommuting multi-qubit coherent $Z$-rotations $\exp(i\theta Z^{\mathbf{c}})$.

## Main declarations

- `twirling_measurement_even_comm`: commuting weight-$2w$ coherent-error measurement twirling
- `twirling_measurement_even_anticomm`: anticommuting weight-$2w$ measurement twirling with Born
  probabilities $\cos^2\theta$ and $\sin^2\theta$
- `twirling_measurement_odd_comm`: commuting weight-$(2m+1)$ coherent-error measurement twirling
- `twirling_measurement_odd_anticomm`: anticommuting weight-$(2m+1)$ measurement twirling with Born
  probabilities $\cos^2\theta$ and $\sin^2\theta$

## Source correspondence

- `arXiv:2507.10395v2`, Section VI, Lemma
  `\label{lemma:twirling_measurement}` (and modified Shor syndrome projection from Section V).
-/

public section
open scoped BigOperators InnerProductSpace
namespace Papers.arxiv_2507_10395

local notation "QS" => QuantumInformation.QubitSpace

private lemma pauliProd_eq_one_of_forall {n k : ℕ} (f : Fin k → PauliOp n)
    (hf : ∀ j, f j = 1) : pauliProd f = 1 := by
  induction k with
  | zero => exact pauliProd_zero f
  | succ k ih => rw [pauliProd_succ, hf 0, one_mul]; exact ih _ fun j ↦ hf j.succ

private lemma pauliProd_eq_single {n k : ℕ} (j₀ : Fin k) (f : Fin k → PauliOp n)
    (hf : ∀ j, j ≠ j₀ → f j = 1) : pauliProd f = f j₀ := by
  induction k with | zero => exact Fin.elim0 j₀ | succ k ih =>
    rw [pauliProd_succ]; by_cases h0 : j₀ = 0
    · subst h0; rw [pauliProd_eq_one_of_forall _ fun j ↦ hf j.succ (Fin.succ_ne_zero j), mul_one]
    · have h0v : j₀.1 ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      obtain ⟨j₁, rfl⟩ : ∃ j₁ : Fin k, j₁.succ = j₀ :=
        ⟨⟨j₀.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hf 0 (Fin.succ_ne_zero j₁).symm, one_mul]
      exact ih j₁ _ fun j hj ↦ hf j.succ fun h ↦ hj (Fin.succ_injective _ h)

private lemma linearMapProd_eq_id_of_forall {V : Type*} [AddCommMonoid V] [Module ℂ V] {k : ℕ}
    (f : Fin k → (V →ₗ[ℂ] V)) (hf : ∀ j, f j = LinearMap.id) : linearMapProd f = LinearMap.id := by
  induction k with
  | zero => exact linearMapProd_zero f
  | succ k ih => rw [linearMapProd_succ, hf 0, LinearMap.comp_id]; exact ih _ fun j ↦ hf j.succ

private lemma linearMapProd_eq_single {V : Type*} [AddCommMonoid V] [Module ℂ V] {k : ℕ}
    (j₀ : Fin k) (f : Fin k → (V →ₗ[ℂ] V)) (hf : ∀ j, j ≠ j₀ → f j = LinearMap.id) :
    linearMapProd f = f j₀ := by
  induction k with | zero => exact Fin.elim0 j₀ | succ k ih =>
    rw [linearMapProd_succ]; by_cases h0 : j₀ = 0
    · subst h0
      rw [linearMapProd_eq_id_of_forall _ fun j ↦ hf j.succ (Fin.succ_ne_zero j), LinearMap.id_comp]
    · have h0v : j₀.1 ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      obtain ⟨j₁, rfl⟩ : ∃ j₁ : Fin k, j₁.succ = j₀ :=
        ⟨⟨j₀.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hf 0 (Fin.succ_ne_zero j₁).symm, LinearMap.comp_id]
      exact ih j₁ _ fun j hj ↦ hf j.succ fun h ↦ hj (Fin.succ_injective _ h)

private noncomputable def ancProdState {n m : ℕ} (χ : QS n) (f : Fin m → Bool → ℂ) : QS (n + m) :=
  WithLp.toLp 2 fun y ↦ χ.ofLp (y ∘ Fin.castAdd m) * ∏ k : Fin m, f k (y (Fin.natAdd n k))

private lemma ancProdState_apply {n m : ℕ} (χ : QS n) (f : Fin m → Bool → ℂ)
    (y : Fin (n + m) → Bool) : (ancProdState χ f).ofLp y =
      χ.ofLp (y ∘ Fin.castAdd m) * ∏ k : Fin m, f k (y (Fin.natAdd n k)) := rfl

private lemma hadamardOp_ancProdState {n m : ℕ} (χ : QS n) (f : Fin m → Bool → ℂ) (k : Fin m) :
    hadamardOp (Fin.natAdd n k) (ancProdState χ f) =
      ancProdState χ (Function.update f k fun b ↦ (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        (f k (!b) + (QuantumInformation.bitSpin b : ℂ) * f k b)) := by
  apply PiLp.ext; intro y
  rw [hadamardOp_apply, ancProdState_apply, ancProdState_apply, ancProdState_apply]
  have hd : QuantumInformation.bitFlip (Fin.natAdd n k) y ∘ Fin.castAdd m = y ∘ Fin.castAdd m := by
    ext i; exact QuantumInformation.bitFlip_ne y (by simp [Fin.ext_iff]; omega)
  have hp1 : (∏ j ∈ Finset.univ.erase k,
      f j (QuantumInformation.bitFlip (Fin.natAdd n k) y (Fin.natAdd n j))) =
      ∏ j ∈ Finset.univ.erase k, f j (y (Fin.natAdd n j)) := Finset.prod_congr rfl fun j hj ↦ by
    rw [QuantumInformation.bitFlip_ne y fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext (by
      have hv := congrArg Fin.val h; simp at hv; omega))]
  have hp2 : (∏ j ∈ Finset.univ.erase k, Function.update f k (fun b ↦
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (f k (!b) + (QuantumInformation.bitSpin b : ℂ) * f k b)) j
      (y (Fin.natAdd n j))) = ∏ j ∈ Finset.univ.erase k, f j (y (Fin.natAdd n j)) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hd, ← Finset.mul_prod_erase Finset.univ (fun j ↦
      f j (QuantumInformation.bitFlip (Fin.natAdd n k) y (Fin.natAdd n j))) (Finset.mem_univ k),
    QuantumInformation.bitFlip_same, hp1,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (y (Fin.natAdd n j))) (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self, hp2]; ring

private lemma linearMapProd_hadamardOp_ancProdState {n m r : ℕ} (emb : Fin r ↪ Fin m)
    (χ : QS n) (f : Fin m → Bool → ℂ) :
    (linearMapProd fun j : Fin r ↦ hadamardOp (Fin.natAdd n (emb j))) (ancProdState χ f) =
      ancProdState χ (fun k b ↦ if ∃ j : Fin r, emb j = k then
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (f k (!b) + (QuantumInformation.bitSpin b : ℂ) * f k b) else f k b) := by
  induction r generalizing f with | zero => simp [linearMapProd] | succ r ih =>
    let emb' : Fin r ↪ Fin m :=
      ⟨fun j ↦ emb j.succ, fun _ _ h ↦ Fin.succ_injective _ (emb.injective h)⟩
    have hcomp : (linearMapProd fun j : Fin (r + 1) ↦ hadamardOp (Fin.natAdd n (emb j)))
        (ancProdState χ f) = (linearMapProd fun j : Fin r ↦ hadamardOp (Fin.natAdd n (emb' j)))
          (hadamardOp (Fin.natAdd n (emb 0)) (ancProdState χ f)) := rfl
    rw [hcomp, hadamardOp_ancProdState, ih emb']; congr 1; funext k b
    simp only [Fin.exists_fin_succ]
    by_cases hk0 : emb 0 = k
    · subst hk0; have hno : ¬ ∃ j : Fin r, emb' j = emb 0 :=
        fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j (emb.injective hj)
      simp [hno]
    · have hexb : (∃ j : Fin r, emb' j = k) ↔ ∃ j : Fin r, emb j.succ = k := Iff.rfl
      simp [hk0, Function.update_of_ne (Ne.symm hk0), hexb]

private lemma ancillaHadamardAll_tensorDataAnc_ket_eval {n w : ℕ}
    (χ : QS n) (u a : Fin (2 * w) → Bool) (x : Fin n → Bool) :
    (ancillaHadamardAll n w (tensorDataAnc χ (QuantumInformation.ket u))).ofLp (Fin.addCases x a) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (2 * w) *
        ∏ k : Fin (2 * w), (QuantumInformation.bitSpin (u k && a k) : ℂ)) * χ.ofLp x := by
  have hket : tensorDataAnc χ (QuantumInformation.ket u) =
      ancProdState χ (fun k b ↦ if b = u k then 1 else 0) := by
    apply PiLp.ext; intro y; rw [tensorDataAnc_apply, ancProdState_apply,
      QuantumInformation.ket_apply]
    congr 1; by_cases hyu : y ∘ ancIdx = u
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyu h]
      refine (Finset.prod_eq_one fun k _ ↦ ite_eq_left_iff.mpr ?_).symm
      intro h; exact absurd (congrFun hyu k) h
    · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hyu
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyu]
      refine (Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right_iff.mpr ?_)).symm
      intro h; exact absurd h hk₀
  rw [ancillaHadamardAll_def, hket]
  have hemb := linearMapProd_hadamardOp_ancProdState (Function.Embedding.refl (Fin (2 * w))) χ
    (fun k b ↦ if b = u k then 1 else 0)
  simp only [ancIdx_def]
  change ((linearMapProd fun j : Fin (2 * w) ↦
    hadamardOp (Fin.natAdd n ((Function.Embedding.refl _) j)))
      (ancProdState χ fun k b ↦ if b = u k then 1 else 0)).ofLp (Fin.addCases x a) = _
  rw [hemb, ancProdState_apply]
  simp only [Function.Embedding.refl_apply, exists_eq, ↓reduceIte, Fin.addCases_right]
  have hx : Fin.addCases x a ∘ Fin.castAdd (2 * w) = x := by ext i; simp
  have hfac : ∀ k : Fin (2 * w), ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
      ((if (!a k) = u k then (1 : ℂ) else 0) +
        (QuantumInformation.bitSpin (a k) : ℂ) * (if a k = u k then 1 else 0))) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (QuantumInformation.bitSpin (u k && a k) : ℂ) := fun k ↦ by
    cases u k <;> cases a k <;> simp [QuantumInformation.bitSpin_false,
      QuantumInformation.bitSpin_true]
  rw [hx]; simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]; ring

private lemma prod_bitSpin_altBitPattern_eval (b : Bool) {w : ℕ} (a : Fin (2 * w) → Bool) :
    (∏ k : Fin (2 * w), (QuantumInformation.bitSpin (altBitPattern b k && a k) : ℂ)) =
      if b then ∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1, by omega⟩) : ℂ)
      else ∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1 + 1, by omega⟩) : ℂ) := by
  rw [← (evenOddEquiv w).prod_comp, Fintype.prod_sum_type]; cases b <;> simp

private lemma prod_bitSpin_all_eq_ite {w : ℕ} (a : Fin (2 * w) → Bool) :
    (∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1 + 1, by omega⟩) : ℂ)) *
      (∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1, by omega⟩) : ℂ)) =
      if Even (QuantumInformation.qubitBitWeight a) then (1 : ℂ) else -1 := by
  have hall : (∏ k : Fin (2 * w), (QuantumInformation.bitSpin (a k) : ℂ)) =
      (∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1 + 1, by omega⟩) : ℂ)) *
        (∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1, by omega⟩) : ℂ)) := by
    rw [← (evenOddEquiv w).prod_comp, Fintype.prod_sum_type]; rfl
  have hp : (∏ k : Fin (2 * w), (QuantumInformation.bitSpin (a k) : ℂ)) =
      (-1 : ℂ) ^ QuantumInformation.qubitBitWeight a := by
    rw [QuantumInformation.qubitBitWeight_def, Finset.card_filter,
      ← Finset.prod_pow_eq_pow_sum Finset.univ]
    exact Finset.prod_congr rfl fun k _ ↦ by
      cases a k <;> simp [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]
  rw [← hall, hp]; by_cases he : Even (QuantumInformation.qubitBitWeight a)
  · simp [he, he.neg_one_pow]
  · simp [he, (Nat.not_even_iff_odd.mp he).neg_one_pow]

private lemma tensorDataAnc_ket_ket {n w : ℕ} (x : Fin n → Bool) (u : Fin (2 * w) → Bool) :
    tensorDataAnc (QuantumInformation.ket x) (QuantumInformation.ket u) =
      QuantumInformation.ket (Fin.addCases x u) := by
  ext y; rw [tensorDataAnc_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply,
    QuantumInformation.ket_apply]
  by_cases hy : y = Fin.addCases x u
  · subst hy; have h1 : Fin.addCases x u ∘ dataIdx = x := by
      ext i; change Fin.addCases x u (Fin.castAdd (2 * w) i) = x i; simp
    have h2 : Fin.addCases x u ∘ ancIdx = u := by ext k; rw [Function.comp_apply, ancIdx_def]; simp
    simp [h1, h2]
  · have hne : y ∘ dataIdx ≠ x ∨ y ∘ ancIdx ≠ u := by
      by_contra hboth; push Not at hboth; apply hy; ext k; rcases lt_or_ge k.1 n with hk | hk
      · rw [show k = dataIdx ⟨k.1, hk⟩ from Fin.ext rfl]
        have h1 : Fin.addCases x u (dataIdx ⟨k.1, hk⟩) = x ⟨k.1, hk⟩ := by
          change Fin.addCases x u (Fin.castAdd (2 * w) ⟨k.1, hk⟩) = x ⟨k.1, hk⟩
          exact Fin.addCases_left _
        rw [h1]; exact congrFun hboth.1 ⟨k.1, hk⟩
      · rw [show k = ancIdx ⟨k.1 - n, by omega⟩ from Fin.ext (by rw [ancIdx_def]; dsimp; omega)]
        have h2 : Fin.addCases x u (ancIdx ⟨k.1 - n, by omega⟩) = u ⟨k.1 - n, by omega⟩ := by
          rw [ancIdx_def]; exact Fin.addCases_right _
        rw [h2]; exact congrFun hboth.2 ⟨k.1 - n, by omega⟩
    rcases hne with h | h <;> simp [hy, h]

private lemma modifiedShorOutcome_eq {w : ℕ} (hw : 1 ≤ w) (c : Bool) (a : Fin (2 * w) → Bool) :
    modifiedShorOutcome c a = xor (!decide (Even (QuantumInformation.qubitBitWeight a))) c := by
  let i₀ : Fin (2 * w) := ⟨0, by omega⟩
  let q : Fin (2 * w) ↪ Fin (2 * w) := Function.Embedding.refl (Fin (2 * w))
  let pX : Fin (2 * w) → Bool := fun _ ↦ false
  let pZ : Fin (2 * w) → Bool := fun k ↦ decide (k.1 = 0)
  let xb : Bool → Fin (2 * w) → Bool := fun b k ↦ decide (k = i₀) && b
  have hsupp : supportPauliProd q pX pZ = pauliZ i₀ := by
    rw [supportPauliProd_def, pauliProd_eq_single i₀ _ fun j hj ↦ by
      have hjv : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); simp [pX, pZ, hjv]]
    simp [q, pX, pZ, i₀]
  have hact : ∀ (c' b : Bool), (signedSupportPauli q pX pZ c').toLinearMap
      (QuantumInformation.ket (xb b)) =
      (if xor c' b then (-1 : ℂ) else 1) • QuantumInformation.ket (xb b) := by
    intro c' b; have hZ : (pauliZ i₀).toLinearMap (QuantumInformation.ket (xb b)) =
        (if b then (-1 : ℂ) else 1) • QuantumInformation.ket (xb b) := by
      rw [PauliOp.toLinearMap_ket, pauliZ_phase, phaseFactor_zero, one_mul]
      have hx : (fun j : Fin (2 * w) ↦ xor (xb b j) ((pauliZ i₀).xVec j)) = xb b := by
        ext j; simp
      have hf : (Finset.univ.filter fun j : Fin (2 * w) ↦ (pauliZ i₀).zVec j && xb b j) =
          if b then {i₀} else ∅ := by
        ext j; cases b <;> by_cases hj : j = i₀ <;> simp [hj, xb]
      rw [hx, hf]; cases b <;> simp
    rw [signedSupportPauli_def, hsupp]; cases c'
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Bool.false_xor, hZ]
    · simp only [↓reduceIte, Bool.true_xor, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
        hZ, negOne_def, phasePow_toLinearMap, phaseFactor_two, LinearMap.smul_apply,
        LinearMap.id_apply, smul_smul]; cases b <;> simp
  have hunit : modifiedShorUnitary q pX pZ = czOp (ancIdx i₀) (dataIdx i₀) := by
    have hodd : oddStepPauli q pX pZ = 1 := by
      rw [oddStepPauli_def, pauliProd_eq_one_of_forall]; intro j
      have hjv : (2 * j.1 + 1 : ℕ) ≠ 0 := by omega
      rw [show pX ⟨2 * j.1 + 1, by omega⟩ = false from rfl,
        show pZ ⟨2 * j.1 + 1, by omega⟩ =
          false from decide_eq_false hjv, singleSitePauli_false_false]
    have hcorr : dataCorrectionOp q pX pZ = LinearMap.id := by
      rw [dataCorrectionOp_def, hodd, liftDataPauli_one, map_one]; rfl
    have hext : controlledExtractionLayer q pX pZ = czOp (ancIdx i₀) (dataIdx i₀) := by
      rw [controlledExtractionLayer_def, linearMapProd_eq_single i₀]
      · change controlledSinglePauli (ancIdx i₀) (dataIdx i₀) false (decide ((0 : ℕ) = 0)) = _
        rw [show decide ((0 : ℕ) = 0) = true from rfl,
          controlledSinglePauli_false_true (ancIdx_ne_dataIdx i₀ i₀)]
      · intro j hj; have hjv : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        rw [show pX j = false from rfl, show pZ j = false from decide_eq_false hjv]; ext φ y
        rw [controlledSinglePauli_apply (ancIdx_ne_dataIdx j (q j)), singleSitePauli_false_false,
          map_one, one_apply_eq_self, LinearMap.id_apply, ite_self]
    rw [modifiedShorUnitary_def, hcorr, hext, LinearMap.id_comp]
  let pOdd : ℂ := ∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1 + 1, by omega⟩) : ℂ)
  let pEven : ℂ := ∏ j : Fin w, (QuantumInformation.bitSpin (a ⟨2 * j.1, by omega⟩) : ℂ)
  have heval : ∀ (x : Fin (2 * w) → Bool),
      (ancillaOutcomeSlice (modifiedShorFinalState q pX pZ (QuantumInformation.ket x)) a).ofLp x =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (2 * w) *
          (pOdd + (if x i₀ then (-1 : ℂ) else 1) * pEven) := fun x ↦ by
    have hcz : ∀ d : Bool, czOp (ancIdx i₀) (dataIdx i₀)
        (tensorDataAnc (QuantumInformation.ket x) (QuantumInformation.ket (altBitPattern d))) =
        (if d && x i₀ then (-1 : ℂ) else 1) •
          tensorDataAnc (QuantumInformation.ket x) (QuantumInformation.ket (altBitPattern d)) := by
      intro d; rw [tensorDataAnc_ket_ket, czOp_ket, ← tensorDataAnc_ket_ket,
        show Fin.addCases x (altBitPattern d (w := w)) (ancIdx i₀) = altBitPattern d i₀ by
          rw [ancIdx_def]; exact Fin.addCases_right _,
        show Fin.addCases x (altBitPattern d (w := w)) (dataIdx i₀) = x i₀ by
          change Fin.addCases x (altBitPattern d (w := w)) (Fin.castAdd (2 * w) i₀) = x i₀
          exact Fin.addCases_left _,
        show altBitPattern d (w := w) i₀ = d from by
          have hi : i₀ = ⟨2 * (⟨0, hw⟩ : Fin w).1, by omega⟩ := rfl; rw [hi, altBitPattern_even]]
    rw [ancillaOutcomeSlice_apply, modifiedShorFinalState_def, hunit, ceCatState_def,
      tensorDataAnc_smul_right, tensorDataAnc_add_right, map_smul, map_add, hcz false, hcz true]
    simp only [map_smul, map_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [ancillaHadamardAll_tensorDataAnc_ket_eval, ancillaHadamardAll_tensorDataAnc_ket_eval,
      prod_bitSpin_altBitPattern_eval false, prod_bitSpin_altBitPattern_eval true]
    have hketx : (QuantumInformation.ket x).ofLp x = 1 := by simp [QuantumInformation.ket_apply]
    rw [hketx, mul_one, mul_one]; cases x i₀ <;> simp [pOdd, pEven] <;> ring
  have hpOdd_sq : pOdd * pOdd = 1 := by
    dsimp only [pOdd]; rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ ↦ by
      cases a ⟨2 * j.1 + 1, by omega⟩ <;>
        simp [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]
  have hpOdd_ne : pOdd ≠ 0 := fun h ↦ by rw [h, zero_mul] at hpOdd_sq; exact zero_ne_one hpOdd_sq
  have hpProd : pOdd * pEven =
      if Even (QuantumInformation.qubitBitWeight a) then (1 : ℂ) else -1 :=
    prod_bitSpin_all_eq_ite a
  have hsqrt_ne : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (2 * w)) ≠ 0 :=
    have hinv : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    mul_ne_zero hinv (pow_ne_zero (2 * w) hinv)
  let b : Bool := !decide (Even (QuantumInformation.qubitBitWeight a))
  have hne :
      ancillaOutcomeSlice (modifiedShorFinalState q pX pZ (QuantumInformation.ket (xb b))) a ≠
        0 := by
    intro hz; have h0 := congrArg (fun v : QS (2 * w) ↦ v.ofLp (xb b)) hz
    rw [heval (xb b)] at h0; simp only [PiLp.zero_apply] at h0
    have hsum : pOdd + (if xb b i₀ then (-1 : ℂ) else 1) * pEven ≠ 0 := by
      have hxbi : xb b i₀ = b := by simp [xb]
      rw [hxbi]; by_cases he : Even (QuantumInformation.qubitBitWeight a)
      · have hpEven : pEven = pOdd := mul_left_cancel₀ hpOdd_ne
          ((by simpa [he] using hpProd : pOdd * pEven = 1).trans hpOdd_sq.symm)
        simp [b, he, hpEven, hpOdd_ne]
      · have hpEven : pEven = -pOdd :=
          mul_left_cancel₀ hpOdd_ne (by rw [mul_neg, hpOdd_sq]; simpa [he] using hpProd)
        simp [b, he, hpEven, hpOdd_ne]
    exact mul_ne_zero hsqrt_ne hsum h0
  have hnorm : QuantumInformation.IsNormalizedState (QuantumInformation.ket (xb b)) := by
    rw [QuantumInformation.isNormalizedState_iff, QuantumInformation.norm_ket]
  cases hcb : xor c b
  · rw [(syndromeProb_false_of_fix hw q pX pZ c (by rw [hact c b, hcb]; simp) hnorm).2.2 a
      hne |>.1]; exact hcb.symm.trans (Bool.xor_comm c b)
  · rw [(syndromeProb_true_of_neg hw q pX pZ c (by rw [hact c b, hcb]; simp) hnorm).2.2 a
      hne |>.1]; exact hcb.symm.trans (Bool.xor_comm c b)

private noncomputable def syndromeProj {n : ℕ} (g : PauliOp n) (b : Bool) : QS n →ₗ[ℂ] QS n :=
  if b then (1 / 2 : ℂ) • (LinearMap.id - g.toLinearMap)
  else (1 / 2 : ℂ) • (LinearMap.id + g.toLinearMap)

private lemma syndromeProj_apply {n : ℕ} (g : PauliOp n) (b : Bool) (ψ : QS n) :
    syndromeProj g b ψ =
      if b then (1 / 2 : ℂ) • (ψ - g.toLinearMap ψ) else (1 / 2 : ℂ) • (ψ + g.toLinearMap ψ) := by
  cases b <;> simp [syndromeProj]

private lemma modifiedShorFinalState_slice_of_outcome_local {n w : ℕ} (hw : 1 ≤ w)
    (q : Fin (2 * w) ↪ Fin n) (pX pZ : Fin (2 * w) → Bool) (c : Bool) (ψ : QS n)
    (a : Fin (2 * w) → Bool) : ancillaOutcomeSlice (modifiedShorFinalState q pX pZ ψ) a =
      (((Real.sqrt 2 / (2 : ℝ) ^ w : ℝ) : ℂ) * ancillaIZSign a) •
        syndromeProj (signedSupportPauli q pX pZ c) (modifiedShorOutcome c a) ψ := by
  rw [modifiedShorFinalState_ancillaOutcomeSlice q pX pZ c, modifiedShorOutcome_eq hw c a,
    syndromeProj_apply]
  by_cases he : Even (QuantumInformation.qubitBitWeight a) <;> cases c <;>
    simp [he, sub_eq_add_neg]

private lemma oddWeightShorFinalState_slice_of_outcome_local {n m : ℕ}
    (q : Fin (2 * m + 1) ↪ Fin n) (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) (ψ : QS n)
    (a : Fin (2 * (m + 1)) → Bool) : ancillaOutcomeSlice (oddWeightShorFinalState q pX pZ ψ) a =
      (((Real.sqrt 2 / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ancillaIZSign a) •
        syndromeProj (oddWeightSignedSupportPauli q pX pZ c) (modifiedShorOutcome c a) ψ := by
  rw [oddWeightShorFinalState_ancillaOutcomeSlice q pX pZ c, modifiedShorOutcome_eq (Nat.succ_pos m)
    c a, syndromeProj_apply]
  by_cases he : Even (QuantumInformation.qubitBitWeight a) <;> cases c <;>
    simp [he, sub_eq_add_neg]

private lemma syndromeProb_eq_norm_sq {n w : ℕ} (hw : 1 ≤ w) (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) (ψ : QS n) (outcome : Bool) :
    syndromeProb q pX pZ c ψ outcome =
      ‖syndromeProj (signedSupportPauli q pX pZ c) outcome ψ‖ ^ 2 := by
  cases outcome <;> [rw [syndromeProb_false hw, syndromeProj_apply];
    rw [syndromeProb_true hw, syndromeProj_apply]] <;> simp

private lemma oddWeightSyndromeProb_eq_norm_sq {n m : ℕ} (q : Fin (2 * m + 1) ↪ Fin n)
    (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool) (ψ : QS n) (outcome : Bool) :
    oddWeightSyndromeProb q pX pZ c ψ outcome =
      ‖syndromeProj (oddWeightSignedSupportPauli q pX pZ c) outcome ψ‖ ^ 2 := by
  cases outcome <;> [rw [oddWeightSyndromeProb_false, syndromeProj_apply];
    rw [oddWeightSyndromeProb_true, syndromeProj_apply]] <;> simp

private lemma negOne_mul_negOne {n : ℕ} : (negOne : PauliOp n) * negOne = 1 := by
  ext <;> simp [negOne_def, (by decide : (2 : ZMod 4) + 2 = 0)]

private lemma pauli_action_on_code_err {n : ℕ} {S : StabilizerCode n} {g E : PauliOp n}
    (hg : g ∈ S.subgroup) {φ : QS n} (hφ : φ ∈ S.codespace) : g.toLinearMap (E.toLinearMap φ) =
      (if E * g = g * E then (1 : ℂ) else -1) • E.toLinearMap φ := by
  have hfix : g.toLinearMap φ = φ := hφ g hg
  rcases PauliOp.commute_or_anticommute E g with hcomm | hanti
  · simp only [hcomm, ↓reduceIte, one_smul]; rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
      ← map_mul, ← hcomm, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hfix]
  · have hne : E * g ≠ g * E := fun h ↦
      negOne_ne_one (mul_right_cancel (by rw [one_mul]; exact h.symm.trans hanti)).symm
    have hge : g * E = negOne * (E * g) := by rw [hanti, ← mul_assoc, negOne_mul_negOne, one_mul]
    simp only [hne, ↓reduceIte, neg_one_smul]; rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
      ← map_mul, hge, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, negOne_def, phasePow_toLinearMap,
      phaseFactor_two, LinearMap.smul_apply, LinearMap.id_apply, hfix, neg_one_smul]

private lemma syndromeProj_code_err {n : ℕ} {S : StabilizerCode n} {g E : PauliOp n}
    (hg : g ∈ S.subgroup) {φ : QS n} (hφ : φ ∈ S.codespace) (b : Bool) :
    syndromeProj g b (E.toLinearMap φ) =
      if b = decide (E * g ≠ g * E) then E.toLinearMap φ else 0 := by
  have hhalf (v : QS n) : (1 / 2 : ℂ) • (v + v) = v := by
    rw [← two_smul ℂ v, smul_smul]; norm_num
  rw [syndromeProj_apply, pauli_action_on_code_err hg hφ]
  by_cases hcomm : E * g = g * E
  · simp only [hcomm, ↓reduceIte, one_smul, ne_eq, not_true_eq_false, decide_false]
    cases b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hhalf _
    · simp
  · simp only [hcomm, ↓reduceIte, neg_one_smul, ne_eq, not_false_eq_true, decide_true]
    cases b
    · simp
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sub_neg_eq_add]; exact hhalf _

private lemma syndromeProj_multiZRot_code_err_of_comm {n : ℕ} {S : StabilizerCode n}
    {g E : PauliOp n} (hg : g ∈ S.subgroup) (supp : Fin n → Bool) (θ : ℝ)
    {φ : QS n} (hφ : φ ∈ S.codespace) (hcomm : Commute (pauliZBool supp) g) (b : Bool) :
    syndromeProj g b (multiZRot supp θ (E.toLinearMap φ)) =
      if b = decide (E * g ≠ g * E) then multiZRot supp θ (E.toLinearMap φ) else 0 := by
  have hgz : g.toLinearMap ((pauliZBool supp).toLinearMap (E.toLinearMap φ)) =
      (pauliZBool supp).toLinearMap (g.toLinearMap (E.toLinearMap φ)) := by
    have hcomm' : g.toLinearMap ∘ₗ (pauliZBool supp).toLinearMap =
        (pauliZBool supp).toLinearMap ∘ₗ g.toLinearMap := by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
        hcomm.symm.eq]
    exact DFunLike.congr_fun hcomm' (E.toLinearMap φ)
  have hlin : syndromeProj g b ((pauliZBool supp).toLinearMap (E.toLinearMap φ)) =
      (pauliZBool supp).toLinearMap (syndromeProj g b (E.toLinearMap φ)) := by
    cases b
    · simp only [syndromeProj_apply, Bool.false_eq_true, ↓reduceIte, map_smul, map_add, hgz]
    · simp only [syndromeProj_apply, ↓reduceIte, map_smul, map_sub, hgz]
  rw [multiZRot_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul, map_smul, hlin, syndromeProj_code_err hg hφ b]
  split_ifs <;> simp

private lemma syndromeProj_multiZRot_code_err_of_anticomm {n : ℕ} {S : StabilizerCode n}
    {g E : PauliOp n} (hg : g ∈ S.subgroup) (supp : Fin n → Bool) (θ : ℝ)
    {φ : QS n} (hφ : φ ∈ S.codespace)
    (hanti : pauliZBool supp * g = negOne * (g * pauliZBool supp)) (b : Bool) :
    syndromeProj g b (multiZRot supp θ (E.toLinearMap φ)) =
      if b = decide (E * g ≠ g * E) then (Real.cos θ : ℂ) • E.toLinearMap φ
      else (Complex.I * (Real.sin θ : ℂ)) • (pauliZBool supp).toLinearMap (E.toLinearMap φ) := by
  have hgz : g.toLinearMap ((pauliZBool supp).toLinearMap (E.toLinearMap φ)) =
      -((pauliZBool supp).toLinearMap (g.toLinearMap (E.toLinearMap φ))) := by
    have hge : g * pauliZBool supp = negOne * (pauliZBool supp * g) := by
      rw [hanti, ← mul_assoc, negOne_mul_negOne, one_mul]
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, hge, map_mul, map_mul,
      Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      negOne_def, phasePow_toLinearMap, phaseFactor_two, LinearMap.smul_apply, LinearMap.id_apply,
      neg_one_smul]
  have hlin : syndromeProj g b ((pauliZBool supp).toLinearMap (E.toLinearMap φ)) =
      (pauliZBool supp).toLinearMap (syndromeProj g (!b) (E.toLinearMap φ)) := by
    cases b
    · simp only [syndromeProj_apply, Bool.false_eq_true, Bool.not_false, ↓reduceIte, map_smul,
        map_add, map_neg, hgz, sub_eq_add_neg]
    · simp only [syndromeProj_apply, Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_smul,
        map_add, hgz, sub_neg_eq_add]
  rw [multiZRot_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul, map_smul, hlin, syndromeProj_code_err hg hφ b,
    syndromeProj_code_err hg hφ (!b)]
  cases b <;> cases decide (E * g ≠ g * E) <;> simp

private lemma twirling_comm_probs {n : ℕ} {S : StabilizerCode n} {g E : PauliOp n}
    (hg : g ∈ S.subgroup) (supp : Fin n → Bool) (θ : ℝ) {φ : QS n}
    (hφ : φ ∈ S.codespace) (hnorm : QuantumInformation.IsNormalizedState φ)
    (hcomm : Commute (pauliZBool supp) g) :
    ‖syndromeProj g (decide (E * g ≠ g * E)) (multiZRot supp θ (E.toLinearMap φ))‖ ^ 2 = 1 ∧
      ‖syndromeProj g (!decide (E * g ≠ g * E)) (multiZRot supp θ (E.toLinearMap φ))‖ ^ 2 = 0 := by
  have hne : (!decide (E * g ≠ g * E)) ≠ decide (E * g ≠ g * E) := by
    generalize decide (E * g ≠ g * E) = b; cases b <;> decide
  refine ⟨?_, ?_⟩
  · rw [syndromeProj_multiZRot_code_err_of_comm hg supp θ hφ hcomm,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, norm_multiZRot, PauliOp.norm_toLinearMap,
      hnorm.norm_sq_eq_one]
  · rw [syndromeProj_multiZRot_code_err_of_comm hg supp θ hφ hcomm,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, norm_zero]; norm_num

private lemma twirling_anticomm_probs {n : ℕ} {S : StabilizerCode n} {g E : PauliOp n}
    (hg : g ∈ S.subgroup) (supp : Fin n → Bool) (θ : ℝ) {φ : QS n}
    (hφ : φ ∈ S.codespace) (hnorm : QuantumInformation.IsNormalizedState φ)
    (hanti : pauliZBool supp * g = negOne * (g * pauliZBool supp)) :
    ‖syndromeProj g (decide (E * g ≠ g * E)) (multiZRot supp θ (E.toLinearMap φ))‖ ^ 2 =
        Real.cos θ ^ 2 ∧
      ‖syndromeProj g (!decide (E * g ≠ g * E)) (multiZRot supp θ (E.toLinearMap φ))‖ ^ 2 =
        Real.sin θ ^ 2 := by
  have hne : (!decide (E * g ≠ g * E)) ≠ decide (E * g ≠ g * E) := by
    generalize decide (E * g ≠ g * E) = b; cases b <;> decide
  refine ⟨?_, ?_⟩
  · rw [syndromeProj_multiZRot_code_err_of_anticomm hg supp θ hφ hanti,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      PauliOp.norm_toLinearMap, hnorm.norm_eq_one, mul_one, sq_abs]
  · rw [syndromeProj_multiZRot_code_err_of_anticomm hg supp θ hφ hanti,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, norm_smul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, PauliOp.norm_toLinearMap, PauliOp.norm_toLinearMap,
      hnorm.norm_eq_one, mul_one, sq_abs]

/-- Lemma (`\label{lemma:twirling_measurement}`, commuting weight-$2w$ case): if $Z^{\mathbf{c}}$
commutes with the measured even-weight stabilizer $g$, modified Shor syndrome extraction leaves the
coherent rotation $\exp(i\theta Z^{\mathbf{c}})$ unchanged on $E\ket{\phi}$ and yields the
unflipped syndrome bit $\sigma = \mathbf{1}_{Eg \ne gE}$ with probability $1$. -/
theorem twirling_measurement_even_comm {n w : ℕ} (hw : 1 ≤ w) {S : StabilizerCode n}
    (q : Fin (2 * w) ↪ Fin n) (pX pZ : Fin (2 * w) → Bool) (c : Bool)
    (hg : signedSupportPauli q pX pZ c ∈ S.subgroup)
    (E : PauliOp n) (supp : Fin n → Bool) (θ : ℝ)
    {φ : QS n} (hφ : φ ∈ S.codespace) (hnorm : QuantumInformation.IsNormalizedState φ)
    (hcomm : Commute (pauliZBool supp) (signedSupportPauli q pX pZ c)) :
    (∀ a : Fin (2 * w) → Bool,
      ancillaOutcomeSlice
        (modifiedShorFinalState q pX pZ (multiZRot supp θ (E.toLinearMap φ))) a =
        if modifiedShorOutcome c a =
            decide (E * signedSupportPauli q pX pZ c ≠ signedSupportPauli q pX pZ c * E) then
          (((Real.sqrt 2 / (2 : ℝ) ^ w : ℝ) : ℂ) * ancillaIZSign a) •
            multiZRot supp θ (E.toLinearMap φ)
        else 0) ∧
      syndromeProb q pX pZ c (multiZRot supp θ (E.toLinearMap φ))
        (decide (E * signedSupportPauli q pX pZ c ≠ signedSupportPauli q pX pZ c * E)) = 1 ∧
      syndromeProb q pX pZ c (multiZRot supp θ (E.toLinearMap φ))
        (!decide (E * signedSupportPauli q pX pZ c ≠
          signedSupportPauli q pX pZ c * E)) = 0 := by
  have hp := twirling_comm_probs (E := E) hg supp θ hφ hnorm hcomm
  refine ⟨fun a ↦ ?_, by rw [syndromeProb_eq_norm_sq hw]; exact hp.1,
    by rw [syndromeProb_eq_norm_sq hw]; exact hp.2⟩
  rw [modifiedShorFinalState_slice_of_outcome_local hw q pX pZ c,
    syndromeProj_multiZRot_code_err_of_comm hg supp θ hφ hcomm]
  split_ifs <;> [rfl; exact smul_zero _]

/-- Lemma (`\label{lemma:twirling_measurement}`, anticommuting weight-$2w$ case): if
$Z^{\mathbf{c}}$ anticommutes with the measured even-weight stabilizer $g$, modified Shor syndrome
extraction projects the state to $E\ket{\phi}$ with unflipped syndrome $\sigma$ and Born
probability $\cos^2\theta$, and to $Z^{\mathbf{c}} E\ket{\phi}$ with flipped syndrome $!\sigma$
and Born probability $\sin^2\theta$. -/
theorem twirling_measurement_even_anticomm {n w : ℕ} (hw : 1 ≤ w) {S : StabilizerCode n}
    (q : Fin (2 * w) ↪ Fin n) (pX pZ : Fin (2 * w) → Bool) (c : Bool)
    (hg : signedSupportPauli q pX pZ c ∈ S.subgroup)
    (E : PauliOp n) (supp : Fin n → Bool) (θ : ℝ)
    {φ : QS n} (hφ : φ ∈ S.codespace) (hnorm : QuantumInformation.IsNormalizedState φ)
    (hanti : pauliZBool supp * signedSupportPauli q pX pZ c =
      negOne * (signedSupportPauli q pX pZ c * pauliZBool supp)) :
    (∀ a : Fin (2 * w) → Bool,
      ancillaOutcomeSlice
        (modifiedShorFinalState q pX pZ (multiZRot supp θ (E.toLinearMap φ))) a =
        if modifiedShorOutcome c a =
            decide (E * signedSupportPauli q pX pZ c ≠ signedSupportPauli q pX pZ c * E) then
          (((Real.sqrt 2 / (2 : ℝ) ^ w : ℝ) : ℂ) * ancillaIZSign a * (Real.cos θ : ℂ)) •
            E.toLinearMap φ
        else
          (((Real.sqrt 2 / (2 : ℝ) ^ w : ℝ) : ℂ) * ancillaIZSign a *
            (Complex.I * Real.sin θ)) •
            (pauliZBool supp).toLinearMap (E.toLinearMap φ)) ∧
      syndromeProb q pX pZ c (multiZRot supp θ (E.toLinearMap φ))
        (decide (E * signedSupportPauli q pX pZ c ≠ signedSupportPauli q pX pZ c * E)) =
        Real.cos θ ^ 2 ∧
      syndromeProb q pX pZ c (multiZRot supp θ (E.toLinearMap φ))
        (!decide (E * signedSupportPauli q pX pZ c ≠ signedSupportPauli q pX pZ c * E)) =
        Real.sin θ ^ 2 := by
  have hp := twirling_anticomm_probs (E := E) hg supp θ hφ hnorm hanti
  refine ⟨fun a ↦ ?_, by rw [syndromeProb_eq_norm_sq hw]; exact hp.1,
    by rw [syndromeProb_eq_norm_sq hw]; exact hp.2⟩
  rw [modifiedShorFinalState_slice_of_outcome_local hw q pX pZ c,
    syndromeProj_multiZRot_code_err_of_anticomm hg supp θ hφ hanti]
  split_ifs <;> rw [smul_smul]

/-- Lemma (`\label{lemma:twirling_measurement}`, commuting weight-$(2m+1)$ case): if
$Z^{\mathbf{c}}$ commutes with the measured odd-weight stabilizer $g$, odd-weight modified Shor
syndrome extraction leaves the coherent rotation $\exp(i\theta Z^{\mathbf{c}})$ unchanged on
$E\ket{\phi}$ and yields the unflipped syndrome bit $\sigma = \mathbf{1}_{Eg \ne gE}$ with
probability $1$. -/
theorem twirling_measurement_odd_comm {n m : ℕ} {S : StabilizerCode n}
    (q : Fin (2 * m + 1) ↪ Fin n) (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool)
    (hg : oddWeightSignedSupportPauli q pX pZ c ∈ S.subgroup)
    (E : PauliOp n) (supp : Fin n → Bool) (θ : ℝ)
    {φ : QS n} (hφ : φ ∈ S.codespace) (hnorm : QuantumInformation.IsNormalizedState φ)
    (hcomm : Commute (pauliZBool supp) (oddWeightSignedSupportPauli q pX pZ c)) :
    (∀ a : Fin (2 * (m + 1)) → Bool,
      ancillaOutcomeSlice
        (oddWeightShorFinalState q pX pZ (multiZRot supp θ (E.toLinearMap φ))) a =
        if modifiedShorOutcome c a =
            decide (E * oddWeightSignedSupportPauli q pX pZ c ≠
              oddWeightSignedSupportPauli q pX pZ c * E) then
          (((Real.sqrt 2 / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ancillaIZSign a) •
            multiZRot supp θ (E.toLinearMap φ)
        else 0) ∧
      oddWeightSyndromeProb q pX pZ c (multiZRot supp θ (E.toLinearMap φ))
        (decide (E * oddWeightSignedSupportPauli q pX pZ c ≠
          oddWeightSignedSupportPauli q pX pZ c * E)) = 1 ∧
      oddWeightSyndromeProb q pX pZ c (multiZRot supp θ (E.toLinearMap φ))
        (!decide (E * oddWeightSignedSupportPauli q pX pZ c ≠
          oddWeightSignedSupportPauli q pX pZ c * E)) = 0 := by
  have hp := twirling_comm_probs (E := E) hg supp θ hφ hnorm hcomm
  refine ⟨fun a ↦ ?_, by rw [oddWeightSyndromeProb_eq_norm_sq]; exact hp.1,
    by rw [oddWeightSyndromeProb_eq_norm_sq]; exact hp.2⟩
  rw [oddWeightShorFinalState_slice_of_outcome_local q pX pZ c,
    syndromeProj_multiZRot_code_err_of_comm hg supp θ hφ hcomm]
  split_ifs <;> [rfl; exact smul_zero _]

/-- Lemma (`\label{lemma:twirling_measurement}`, anticommuting weight-$(2m+1)$ case): if
$Z^{\mathbf{c}}$ anticommutes with the measured odd-weight stabilizer $g$, odd-weight modified Shor
syndrome extraction projects the state to $E\ket{\phi}$ with unflipped syndrome $\sigma$ and Born
probability $\cos^2\theta$, and to $Z^{\mathbf{c}} E\ket{\phi}$ with flipped syndrome $!\sigma$
and Born probability $\sin^2\theta$. -/
theorem twirling_measurement_odd_anticomm {n m : ℕ} {S : StabilizerCode n}
    (q : Fin (2 * m + 1) ↪ Fin n) (pX pZ : Fin (2 * m + 1) → Bool) (c : Bool)
    (hg : oddWeightSignedSupportPauli q pX pZ c ∈ S.subgroup)
    (E : PauliOp n) (supp : Fin n → Bool) (θ : ℝ)
    {φ : QS n} (hφ : φ ∈ S.codespace) (hnorm : QuantumInformation.IsNormalizedState φ)
    (hanti : pauliZBool supp * oddWeightSignedSupportPauli q pX pZ c =
      negOne * (oddWeightSignedSupportPauli q pX pZ c * pauliZBool supp)) :
    (∀ a : Fin (2 * (m + 1)) → Bool,
      ancillaOutcomeSlice
        (oddWeightShorFinalState q pX pZ (multiZRot supp θ (E.toLinearMap φ))) a =
        if modifiedShorOutcome c a =
            decide (E * oddWeightSignedSupportPauli q pX pZ c ≠
              oddWeightSignedSupportPauli q pX pZ c * E) then
          (((Real.sqrt 2 / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ancillaIZSign a * (Real.cos θ : ℂ)) •
            E.toLinearMap φ
        else
          (((Real.sqrt 2 / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ancillaIZSign a *
            (Complex.I * Real.sin θ)) •
            (pauliZBool supp).toLinearMap (E.toLinearMap φ)) ∧
      oddWeightSyndromeProb q pX pZ c (multiZRot supp θ (E.toLinearMap φ))
        (decide (E * oddWeightSignedSupportPauli q pX pZ c ≠
          oddWeightSignedSupportPauli q pX pZ c * E)) = Real.cos θ ^ 2 ∧
      oddWeightSyndromeProb q pX pZ c (multiZRot supp θ (E.toLinearMap φ))
        (!decide (E * oddWeightSignedSupportPauli q pX pZ c ≠
          oddWeightSignedSupportPauli q pX pZ c * E)) = Real.sin θ ^ 2 := by
  have hp := twirling_anticomm_probs (E := E) hg supp θ hφ hnorm hanti
  refine ⟨fun a ↦ ?_, by rw [oddWeightSyndromeProb_eq_norm_sq]; exact hp.1,
    by rw [oddWeightSyndromeProb_eq_norm_sq]; exact hp.2⟩
  rw [oddWeightShorFinalState_slice_of_outcome_local q pX pZ c,
    syndromeProj_multiZRot_code_err_of_anticomm hg supp θ hφ hanti]
  split_ifs <;> rw [smul_smul]

end Papers.arxiv_2507_10395
