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
public import Papers.arxiv_2507_10395.CircuitGates
public import Papers.arxiv_2507_10395.CoherentNoiseTwirling
public import Papers.arxiv_2507_10395.DualRailConcatenation
public import Papers.arxiv_2507_10395.ModifiedShorCircuit
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.SmallCEBounds
public import Papers.arxiv_2507_10395.StabilizerCSSCodes
public import Papers.arxiv_2507_10395.TransversalCNOT

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Modified Steane Syndrome Extraction for Constant-Excitation CSS Codes

Formalization of modified Steane-type syndrome extraction (`\label{fig:Steane_SE}`,
Theorem 10 `\label{thm-10}`, and Appendix `\label{app:steane}` of `arXiv:2507.10395v2`):

1. Logical CSS ancilla states `logicalAllZero` ($\ket{0^k}_L$) and `logicalAllPlus`
   ($\ket{+^k}_L$), their codespace membership, normalization, logical-$Z$/logical-$X$
   stabilization, and collective coherent (CC) noise immunity on `dualRailCSS C`.
2. Stage 1 ($X$-basis ancilla measurement on $\ket{0^k}_L$ detecting $Z$ errors) and Stage 2
   ($Z$-basis ancilla measurement on $\ket{+^k}_L$ detecting $X$ errors), including exact phase
   compensation ($1 + \mathbf{b} \cdot \mathbf{m}_Z \bmod 2$) for $-1$-phase $Z$-stabilizers
   and the $\prod_{j=1}^n X_{2j}$ omission shift by `oddBitVec n`.
3. Collective coherent noise invariance of both stages, alternating $CX / C_0 X$ realizations,
   and single-pair bitwise fault weight $\le 1$.

## Main declarations

- `logicalAllZero`, `logicalAllPlus`, `logicalAllZero_mem_codespace`,
  `logicalAllPlus_mem_codespace`, `ccErrorOp_logicalAncillas_dualRailCSS`: logical CSS ancilla
  codewords and CC immunity.
- `hadamardAll`, `block1HadamardAll`, `block1OutcomeSlice`, `block2OutcomeSlice`: block
  Hadamard layer and post-measurement outcome slices.
- `steaneStage1Circuit`, `steaneStage1PostHadamard`, `steaneStage1_error_action`,
  `steaneStage1_slice_sound`, `steaneStages_cc_immune`: Stage 1 modified Steane extraction.
- `steaneStage2Circuit`, `steaneStage2NoCorrCircuit`, `steaneStage2_error_action`,
  `steaneStage2_slice_sound`, `steaneStage2_syndrome_of_mem`, `steaneStage2_omit_correction_shift`:
  Stage 2 modified Steane extraction and correction-omission shift.
- `modifiedSteaneSE_theorem10`: Theorem 10 summary.

## Source correspondence

- `arXiv:2507.10395v2`, Appendix `\label{app:steane}` (`\label{fig:Steane_SE}`,
  Theorem 10 `\label{thm-10}`).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private lemma pauliXVec_phase {n : ℕ} (a : Fin n → ZMod 2) : (pauliXVec a).phase = 0 := by rfl
private lemma pauliXVec_xVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).xVec j = zmod2ToBool n a j := by rfl
private lemma pauliXVec_zVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).zVec j = false := by rfl
private lemma pauliZVec_phase {n : ℕ} (h : Fin n → ZMod 2) : (pauliZVec h).phase = 0 := by rfl
private lemma pauliZVec_xVec {n : ℕ} (h : Fin n → ZMod 2) (j : Fin n) :
    (pauliZVec h).xVec j = false := by rfl
private lemma pauliZVec_zVec {n : ℕ} (h : Fin n → ZMod 2) (j : Fin n) :
    (pauliZVec h).zVec j = zmod2ToBool n h j := by rfl
private lemma pauliZVec_zero (n : ℕ) : pauliZVec (0 : Fin n → ZMod 2) = 1 := by
  ext <;> simp [pauliZVec_phase, pauliZVec_xVec, pauliZVec_zVec]
private lemma shiftedPauliZVec_phase {n : ℕ} (y h : Fin n → ZMod 2) :
    (shiftedPauliZVec y h).phase = if h ⬝ᵥ y = 0 then 0 else 2 := by rfl
private lemma shiftedPauliZVec_xVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).xVec j = false := by rfl
private lemma shiftedPauliZVec_zVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).zVec j = zmod2ToBool n h j := by rfl

private lemma forall_fin_add {m : ℕ} {P : Fin (m + m) → Prop}
    (h1 : ∀ i : Fin m, P (block1Idx i)) (h2 : ∀ i : Fin m, P (block2Idx i)) :
    ∀ k : Fin (m + m), P k := by
  intro k
  by_cases hk : k.1 < m
  · have hk1 : k = block1Idx ⟨k.1, hk⟩ := Fin.ext (by simp [block1Idx_val])
    rw [hk1]; exact h1 ⟨k.1, hk⟩
  · have hk2 : k = block2Idx ⟨k.1 - m, by omega⟩ := Fin.ext (by simp [block2Idx_val]; omega)
    rw [hk2]; exact h2 ⟨k.1 - m, by omega⟩

private lemma funext_fin_add {m : ℕ} {α : Type*} {f g : Fin (m + m) → α}
    (h1 : ∀ i : Fin m, f (block1Idx i) = g (block1Idx i))
    (h2 : ∀ i : Fin m, f (block2Idx i) = g (block2Idx i)) : f = g :=
  funext (forall_fin_add h1 h2)

private def two_block_equiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (m + m) where
  toFun := Sum.elim block1Idx block2Idx
  invFun k := if hk : k.1 < m then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - m, by omega⟩
  left_inv := by rintro (i | i) <;> simp [block1Idx_def, block2Idx_def]
  right_inv k := by
    by_cases hk : k.1 < m
    · simp [hk, block1Idx_def]
    · simp [hk, block2Idx_def, Fin.ext_iff]; omega

private lemma sum_fin_two_block {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin (m + m) → M) :
    (∑ k : Fin (m + m), f k) = (∑ i : Fin m, f (block1Idx i)) + (∑ i : Fin m, f (block2Idx i)) := by
  rw [← (two_block_equiv m).sum_comp f, Fintype.sum_sum_type]; simp [two_block_equiv]

private lemma prod_fin_two_block_bool {m : ℕ} (f : Fin (m + m) → ℂ) :
    (∏ k : Fin (m + m), f k) = (∏ i : Fin m, f (block1Idx i)) * (∏ i : Fin m, f (block2Idx i)) := by
  rw [← (two_block_equiv m).prod_comp f, Fintype.prod_sum_type]; simp [two_block_equiv]

private lemma qubitSpace_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → QuantumInformation.QubitSpace n) (b : Fin n → Bool) :
    (∑ i ∈ s, f i).ofLp b = ∑ i ∈ s, (f i).ofLp b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

private lemma prod_negOne_zmod2ToBool :
    ∀ (m : ℕ) (u v : Fin m → ZMod 2),
      (∏ k : Fin m, if (zmod2ToBool m u k && zmod2ToBool m v k) then (-1 : ℂ) else 1) =
        if u ⬝ᵥ v = 0 then (1 : ℂ) else -1
  | 0, _, _ => by simp
  | m + 1, u, v => by
    rw [Fin.prod_univ_succ]
    have hd : (u ⬝ᵥ v : ZMod 2) = u 0 * v 0 +
        ((fun i : Fin m ↦ u i.succ) ⬝ᵥ fun i : Fin m ↦ v i.succ) := by
      rw [dotProduct, Fin.sum_univ_succ]; rfl
    have htail : (∏ i : Fin m,
        if (zmod2ToBool (m + 1) u i.succ && zmod2ToBool (m + 1) v i.succ) = true
        then (-1 : ℂ) else 1) =
        if ((fun i : Fin m ↦ u i.succ) ⬝ᵥ fun i : Fin m ↦ v i.succ) = 0
        then (1 : ℂ) else -1 :=
      prod_negOne_zmod2ToBool m (fun i ↦ u i.succ) (fun i ↦ v i.succ)
    rw [hd, htail]
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases zmod2_cases (u 0) with hu0 | hu0 <;>
      rcases zmod2_cases (v 0) with hv0 | hv0 <;>
      rcases zmod2_cases ((fun i : Fin m ↦ u i.succ) ⬝ᵥ fun i : Fin m ↦ v i.succ)
        with hrest | hrest
    all_goals simp [hu0, hv0, hrest, h11]

private lemma prod_bitSpin_zmod2ToBool (m : ℕ) (u v : Fin m → ZMod 2) :
    (∏ k : Fin m, (QuantumInformation.bitSpin (zmod2ToBool m u k && zmod2ToBool m v k) : ℂ)) =
      if u ⬝ᵥ v = 0 then (1 : ℂ) else -1 := by
  have h : (∏ k : Fin m,
      (QuantumInformation.bitSpin (zmod2ToBool m u k && zmod2ToBool m v k) : ℂ)) =
      ∏ k : Fin m, if (zmod2ToBool m u k && zmod2ToBool m v k) then (-1 : ℂ) else 1 :=
    Finset.prod_congr rfl fun k _ ↦ by
      cases (zmod2ToBool m u k && zmod2ToBool m v k) <;> simp
  rw [h, prod_negOne_zmod2ToBool]

private lemma linearMapProd_comm_right {V : Type*} [AddCommMonoid V] [Module ℂ V] {k : ℕ}
    (A : V →ₗ[ℂ] V) (B : Fin k → (V →ₗ[ℂ] V)) (h : ∀ j, A ∘ₗ B j = B j ∘ₗ A) :
    A ∘ₗ linearMapProd B = linearMapProd B ∘ₗ A := by
  induction k with
  | zero => rw [linearMapProd_zero, LinearMap.comp_id, LinearMap.id_comp]
  | succ k ih =>
    rw [linearMapProd_succ, ← LinearMap.comp_assoc, ih _ (fun j ↦ h j.succ),
      LinearMap.comp_assoc, h 0, ← LinearMap.comp_assoc]

section LogicalAncillaStates

/-- Logical all-zeros CSS codeword $\ket{0^k}_L$ of an $m$-qubit CSS code `C`. -/
noncomputable def logicalAllZero {m : ℕ} (C : CSSCode m) : QuantumInformation.QubitSpace m :=
  C.ketLogical 0

/-- Definitional expansion of `logicalAllZero`. -/
lemma logicalAllZero_def {m : ℕ} (C : CSSCode m) : logicalAllZero C = C.ketLogical 0 := by rfl

/-- Logical all-plus CSS codeword $\ket{+^k}_L = |C_1|^{-1/2} \sum_{x \in C_1} \ket{y + x}$. -/
noncomputable def logicalAllPlus {m : ℕ} (C : CSSCode m) : QuantumInformation.QubitSpace m :=
  ((Real.sqrt (Nat.card C.C₁ : ℝ))⁻¹ : ℂ) •
    ∑ x : C.C₁, QuantumInformation.ket (zmod2ToBool m (C.shift + x.1))

/-- Definitional expansion of `logicalAllPlus`. -/
lemma logicalAllPlus_def {m : ℕ} (C : CSSCode m) :
    logicalAllPlus C = ((Real.sqrt (Nat.card C.C₁ : ℝ))⁻¹ : ℂ) •
      ∑ x : C.C₁, QuantumInformation.ket (zmod2ToBool m (C.shift + x.1)) := by rfl

/-- `logicalAllZero C` belongs to the codespace of `C.toStabilizerCode`. -/
theorem logicalAllZero_mem_codespace {m : ℕ} (C : CSSCode m) :
    logicalAllZero C ∈ C.toStabilizerCode.codespace :=
  C.ketLogical_mem_codespace C.C₁.zero_mem

/-- `logicalAllZero C` is normalized. -/
theorem isNormalizedState_logicalAllZero {m : ℕ} (C : CSSCode m) :
    QuantumInformation.IsNormalizedState (logicalAllZero C) :=
  C.isNormalizedState_ketLogical 0

/-- Every logical $Z$ operator $\tau(Z^{\mathbf{z}})$ with $\mathbf{z} \in C_2^\perp$ fixes
$\ket{0^k}_L$ on `dualRailCSS C` (`C.shift = 0`). -/
theorem dualRailTau_pauliZVec_logicalAllZero {n : ℕ} {C : CSSCode n} (hshift : C.shift = 0)
    {z : Fin n → ZMod 2} (hz : z ∈ Submodule.euclideanDual C.C₂) :
    (dualRailTau n (pauliZVec z)).toLinearMap (logicalAllZero (dualRailCSS C)) =
      logicalAllZero (dualRailCSS C) := by
  let C' := dualRailCSS C
  change (dualRailTau n (pauliZVec z)).toLinearMap (C'.ketLogical 0) = C'.ketLogical 0
  rw [CSSCode.ketLogical_def, map_smul, map_sum]; congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [PauliOp.toLinearMap_ket]
  have hp : (dualRailTau n (pauliZVec z)).phase = 0 := by simp [pauliZVec_phase]
  have hx : (fun m : Fin (2 * n) ↦
      xor (zmod2ToBool (2 * n) (C'.shift + 0 + c.1) m)
        ((dualRailTau n (pauliZVec z)).xVec m)) =
      zmod2ToBool (2 * n) (C'.shift + 0 + c.1) := by ext m; simp [pauliZVec_xVec]
  have hcard : (Finset.univ.filter fun m : Fin (2 * n) ↦
      (dualRailTau n (pauliZVec z)).zVec m && zmod2ToBool (2 * n) (C'.shift + 0 + c.1) m).card =
      (Finset.univ.filter fun j : Fin n ↦
        zmod2ToBool n z j && zmod2ToBool (2 * n) (C'.shift + 0 + c.1) (evenIdx j)).card := by
    rw [Finset.card_filter, Finset.card_filter, sum_fin_two_mul]
    simp [pauliZVec_zVec, evenIdx_div_two]
  rcases c with ⟨c', hc'⟩
  rw [dualRailCSS_C2, Submodule.mem_map] at hc'
  rcases hc' with ⟨a, ha, rfl⟩
  have hev : ∀ j : Fin n,
      zmod2ToBool (2 * n) (C'.shift + 0 + dupVec a) (evenIdx j) = zmod2ToBool n a j := fun j ↦ by
    simp only [C', zmod2ToBool_apply, dualRailCSS_shift, even_evenIdx, ↓reduceIte, hshift,
      Pi.add_apply, Pi.zero_apply, dupVec_apply, evenIdx_div_two, zero_add, add_zero]
  have hdot : (Finset.univ.filter fun j : Fin n ↦
      zmod2ToBool n z j && zmod2ToBool (2 * n) (C'.shift + 0 + dupVec a) (evenIdx j)).card =
      (Finset.univ.filter fun j : Fin n ↦ zmod2ToBool n z j && zmod2ToBool n a j).card := by
    simp_rw [hev]
  have hpow : (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦
      zmod2ToBool n z j && zmod2ToBool n a j).card = 1 := by
    rw [negOne_pow_card_filter_eq_prod, prod_negOne_zmod2ToBool,
      Submodule.mem_euclideanDual'.mp hz a ha, ite_eq_left rfl]
  rw [hp, phaseFactor_zero, one_mul, hx, hcard, hdot, hpow, one_smul]

/-- For every `a ∈ C.C₁`, the pure-$X$ operator `pauliXVec a` fixes `logicalAllPlus C`. -/
theorem pauliXVec_logicalAllPlus {m : ℕ} (C : CSSCode m) {a : Fin m → ZMod 2} (ha : a ∈ C.C₁) :
    (pauliXVec a).toLinearMap (logicalAllPlus C) = logicalAllPlus C := by
  rw [logicalAllPlus_def, map_smul, map_sum]; congr 1
  let e : C.C₁ ≃ C.C₁ :=
    { toFun := fun x ↦ ⟨x.1 + a, C.C₁.add_mem x.2 ha⟩
      invFun := fun x ↦ ⟨x.1 - a, C.C₁.sub_mem x.2 ha⟩
      left_inv := fun x ↦ Subtype.ext (add_sub_cancel_right x.1 a)
      right_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 a) }
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun x _ ↦ ?_
  rw [PauliOp.toLinearMap_ket]
  have h0 : (Finset.univ.filter fun j : Fin m ↦
      (pauliXVec a).zVec j && zmod2ToBool m (C.shift + x.1) j).card = 0 := by
    simp [pauliXVec_zVec]
  have hx : (fun j : Fin m ↦ xor (zmod2ToBool m (C.shift + x.1) j) ((pauliXVec a).xVec j)) =
      zmod2ToBool m (C.shift + (e x).1) := by
    ext j; change xor (zmod2ToBool m (C.shift + x.1) j) (zmod2ToBool m a j) = _
    rw [← (congrFun (zmod2ToBool_add (C.shift + x.1) a) j), add_assoc]; rfl
  rw [pauliXVec_phase, phaseFactor_zero, one_mul, h0, pow_zero, one_smul, hx]

/-- `logicalAllPlus C` belongs to the codespace of `C.toStabilizerCode`. -/
theorem logicalAllPlus_mem_codespace {m : ℕ} (C : CSSCode m) :
    logicalAllPlus C ∈ C.toStabilizerCode.codespace := by
  rintro g ⟨a, ha, h, hh, rfl⟩
  rw [map_mul, mul_apply_eq_comp]
  have hz : (shiftedPauliZVec C.shift h).toLinearMap (logicalAllPlus C) = logicalAllPlus C := by
    rw [logicalAllPlus_def, map_smul, map_sum]; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PauliOp.toLinearMap_ket]
    have hxv : (fun j : Fin m ↦ xor (zmod2ToBool m (C.shift + x.1) j)
        ((shiftedPauliZVec C.shift h).xVec j)) = zmod2ToBool m (C.shift + x.1) := by
      ext; simp [shiftedPauliZVec_xVec]
    have hcard : (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin m ↦
        (shiftedPauliZVec C.shift h).zVec j && zmod2ToBool m (C.shift + x.1) j).card =
        if h ⬝ᵥ (C.shift + x.1) = 0 then (1 : ℂ) else -1 := by
      simp_rw [shiftedPauliZVec_zVec]
      rw [negOne_pow_card_filter_eq_prod]
      exact prod_negOne_zmod2ToBool m h (C.shift + x.1)
    have hdot : h ⬝ᵥ (C.shift + x.1) = h ⬝ᵥ C.shift := by
      rw [dotProduct_add, Submodule.mem_euclideanDual'.mp hh x.1 x.2, add_zero]
    rw [hxv, hcard, hdot, shiftedPauliZVec_phase]
    rcases zmod2_cases (h ⬝ᵥ C.shift) with hc | hc <;> simp [hc]
  rw [hz]; exact pauliXVec_logicalAllPlus C (C.hsub ha)

/-- `logicalAllPlus C` is normalized. -/
theorem isNormalizedState_logicalAllPlus {m : ℕ} (C : CSSCode m) :
    QuantumInformation.IsNormalizedState (logicalAllPlus C) := by
  rw [QuantumInformation.isNormalizedState_iff]
  have hsq : ‖logicalAllPlus C‖ ^ 2 = 1 := by
    rw [logicalAllPlus_def, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hin_inner : ⟪∑ x : C.C₁, QuantumInformation.ket (zmod2ToBool m (C.shift + x.1)),
        ∑ x : C.C₁, QuantumInformation.ket (zmod2ToBool m (C.shift + x.1))⟫_ℂ =
        (Nat.card C.C₁ : ℂ) := by
      rw [sum_inner]
      have hterm : ∀ x : C.C₁,
          ⟪QuantumInformation.ket (zmod2ToBool m (C.shift + x.1)),
            ∑ y : C.C₁, QuantumInformation.ket (zmod2ToBool m (C.shift + y.1))⟫_ℂ = 1 :=
        fun x ↦ by
          rw [inner_sum, Finset.sum_eq_single x]
          · exact QuantumInformation.inner_ket_self _
          · intro y _ hyx; apply QuantumInformation.inner_ket_of_ne; intro heq; apply hyx
            have heq' := (zmod2ToBool m).injective heq
            exact Subtype.ext (add_left_cancel heq'.symm)
          · intro hbad; exact absurd (Finset.mem_univ x) hbad
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card]
    have hin : (‖∑ x : C.C₁, QuantumInformation.ket (zmod2ToBool m (C.shift + x.1))‖ ^ 2 : ℝ) =
        (Nat.card C.C₁ : ℝ) := by
      rw [@inner_self_eq_norm_sq_to_K ℂ] at hin_inner
      exact Complex.ofReal_injective (by simpa using hin_inner)
    have hpos : 0 < Nat.card C.C₁ :=
      Nat.card_pos_iff.mpr ⟨⟨0, C.C₁.zero_mem⟩, Finite.of_fintype _⟩
    rw [hin, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]
  nlinarith [norm_nonneg (logicalAllPlus C)]

/-- Both `logicalAllZero` and `logicalAllPlus` on `dualRailCSS C` lie in
`QuantumInformation.fixedWeightSubspace (2 * n) n` and are strictly invariant under
`ccErrorOp (2 * n) θ`. -/
theorem ccErrorOp_logicalAncillas_dualRailCSS {n : ℕ} (C : CSSCode n) (θ : ℝ) :
    logicalAllZero (dualRailCSS C) ∈ QuantumInformation.fixedWeightSubspace (2 * n) n ∧
      logicalAllPlus (dualRailCSS C) ∈ QuantumInformation.fixedWeightSubspace (2 * n) n ∧
      ccErrorOp (2 * n) θ (logicalAllZero (dualRailCSS C)) = logicalAllZero (dualRailCSS C) ∧
      ccErrorOp (2 * n) θ (logicalAllPlus (dualRailCSS C)) = logicalAllPlus (dualRailCSS C) := by
  have hz : logicalAllZero (dualRailCSS C) ∈ QuantumInformation.fixedWeightSubspace (2 * n) n :=
    isCECSSCode_dualRailCSS C (logicalAllZero_mem_codespace _)
  have hp : logicalAllPlus (dualRailCSS C) ∈ QuantumInformation.fixedWeightSubspace (2 * n) n :=
    isCECSSCode_dualRailCSS C (logicalAllPlus_mem_codespace _)
  have hcz := ccErrorOp_eq_smul_of_mem_fixedWeightSubspace θ hz
  have hcp := ccErrorOp_eq_smul_of_mem_fixedWeightSubspace θ hp
  have h0 : (((2 * n : ℕ) : ℤ) - 2 * (n : ℤ) : ℂ) = 0 := by push_cast; ring
  rw [h0, mul_zero, Complex.exp_zero, one_smul] at hcz hcp
  exact ⟨hz, hp, hcz, hcp⟩

end LogicalAncillaStates

section BlockHadamardAndSlices

/-- Transversal Hadamard gate $\bigotimes_{k=0}^{m-1} H_k$ on `QuantumInformation.QubitSpace m`. -/
noncomputable def hadamardAll (m : ℕ) :
    QuantumInformation.QubitSpace m →ₗ[ℂ] QuantumInformation.QubitSpace m :=
  linearMapProd fun k : Fin m ↦ hadamardOp k

/-- Transversal Hadamard gate $\bigotimes_{i=0}^{2n-1} H_{\mathrm{block1}(i)}$ on block 1. -/
noncomputable def block1HadamardAll (n : ℕ) :
    QuantumInformation.QubitSpace (2 * n + 2 * n) →ₗ[ℂ]
      QuantumInformation.QubitSpace (2 * n + 2 * n) :=
  linearMapProd fun i : Fin (2 * n) ↦ hadamardOp (block1Idx i)

/-- Post-measurement block-2 state slice for an $X$-basis outcome `mX` on block 1. -/
noncomputable def block1OutcomeSlice {m : ℕ} (Φ : QuantumInformation.QubitSpace (m + m))
    (mX : Fin m → Bool) : QuantumInformation.QubitSpace m :=
  WithLp.toLp 2 fun y ↦ Φ.ofLp (Fin.append mX y)

/-- Post-measurement block-1 state slice for a $Z$-basis outcome `mZ` on block 2. -/
noncomputable def block2OutcomeSlice {m : ℕ} (Φ : QuantumInformation.QubitSpace (m + m))
    (mZ : Fin m → Bool) : QuantumInformation.QubitSpace m :=
  WithLp.toLp 2 fun x ↦ Φ.ofLp (Fin.append x mZ)

@[simp] lemma block1OutcomeSlice_tensorBlocks {m : ℕ}
    (φ ψ : QuantumInformation.QubitSpace m) (mX : Fin m → Bool) :
    block1OutcomeSlice (tensorBlocks φ ψ) mX = φ.ofLp mX • ψ := by
  apply PiLp.ext; intro y
  change (tensorBlocks φ ψ).ofLp (Fin.append mX y) = φ.ofLp mX * ψ.ofLp y
  simp [tensorBlocks_apply]

@[simp] lemma block2OutcomeSlice_tensorBlocks {m : ℕ}
    (ψ φ : QuantumInformation.QubitSpace m) (mZ : Fin m → Bool) :
    block2OutcomeSlice (tensorBlocks ψ φ) mZ = φ.ofLp mZ • ψ := by
  apply PiLp.ext; intro x
  change (tensorBlocks ψ φ).ofLp (Fin.append x mZ) = φ.ofLp mZ * ψ.ofLp x
  simp [tensorBlocks_apply, mul_comm]

private lemma hadamardOp_block1Idx_tensorBlocks {m : ℕ} (k : Fin m)
    (φ ψ : QuantumInformation.QubitSpace m) :
    hadamardOp (block1Idx k) (tensorBlocks φ ψ) = tensorBlocks (hadamardOp k φ) ψ := by
  apply PiLp.ext; intro y
  rw [hadamardOp_apply, tensorBlocks_apply, tensorBlocks_apply, tensorBlocks_apply,
    hadamardOp_apply]
  have hs1 : splitBlock1 (QuantumInformation.bitFlip (block1Idx k) y) =
      QuantumInformation.bitFlip k (splitBlock1 y) := by
    ext i; rw [splitBlock1_apply]
    by_cases hik : i = k
    · subst hik; simp [QuantumInformation.bitFlip_same]
    · have hne : block1Idx i ≠ block1Idx k := fun h ↦ hik (block1Idx_inj.mp h)
      rw [QuantumInformation.bitFlip_ne _ hne, QuantumInformation.bitFlip_ne _ hik,
        splitBlock1_apply]
  have hs2 : splitBlock2 (QuantumInformation.bitFlip (block1Idx k) y) = splitBlock2 y := by
    ext i; rw [splitBlock2_apply, splitBlock2_apply]
    exact QuantumInformation.bitFlip_ne y (block1Idx_ne_block2Idx k i).symm
  rw [hs1, hs2, splitBlock1_apply]; ring

private lemma block1HadamardAll_tensorBlocks {n : ℕ}
    (φ ψ : QuantumInformation.QubitSpace (2 * n)) :
    block1HadamardAll n (tensorBlocks φ ψ) = tensorBlocks (hadamardAll (2 * n) φ) ψ := by
  have hgen : ∀ (r : ℕ) (f : Fin r → Fin (2 * n)) (φ₀ : QuantumInformation.QubitSpace (2 * n)),
      (linearMapProd fun j : Fin r ↦ hadamardOp (block1Idx (f j))) (tensorBlocks φ₀ ψ) =
        tensorBlocks ((linearMapProd fun j : Fin r ↦ hadamardOp (f j)) φ₀) ψ := by
    intro r
    induction r with
    | zero => intro f φ₀; simp [linearMapProd_zero]
    | succ r ih =>
      intro f φ₀
      rw [linearMapProd_succ, linearMapProd_succ, LinearMap.comp_apply, LinearMap.comp_apply,
        hadamardOp_block1Idx_tensorBlocks, ih]
  exact hgen (2 * n) id φ

private lemma hadamardOp_coord_eq {m : ℕ} (k : Fin m) (φ : QuantumInformation.QubitSpace m)
    (x : Fin m → Bool) :
    (hadamardOp k φ).ofLp x =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        (φ.ofLp (QuantumInformation.bitFlip k x) +
          (QuantumInformation.bitSpin (x k) : ℂ) * φ.ofLp x) :=
  hadamardOp_apply k φ x

private lemma hadamardAll_ket_aux :
    ∀ (m r : ℕ) (emb : Fin r ↪ Fin m) (u x : Fin m → Bool),
      ((linearMapProd fun j : Fin r ↦ hadamardOp (emb j)) (QuantumInformation.ket u)).ofLp x =
        if ∀ k : Fin m, (¬ ∃ j : Fin r, emb j = k) → x k = u k then
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ r) *
            ∏ j : Fin r, (QuantumInformation.bitSpin (u (emb j) && x (emb j)) : ℂ)
        else 0
  | _, 0, _, u, x => by
    simp only [linearMapProd_zero, LinearMap.id_apply, pow_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, IsEmpty.exists_iff, not_false_eq_true, forall_true_left,
      QuantumInformation.ket_apply]
    by_cases hxu : x = u
    · subst hxu; simp
    · have hne : ¬ ∀ k, x k = u k := fun h ↦ hxu (funext h)
      simp [hxu, hne]
  | m, r + 1, emb, u, x => by
    classical
    let emb' : Fin r ↪ Fin m :=
      ⟨fun j ↦ emb j.succ, fun _ _ h ↦ Fin.succ_injective _ (emb.injective h)⟩
    have hcomp : (linearMapProd fun j : Fin (r + 1) ↦ hadamardOp (emb j))
        (QuantumInformation.ket u) =
        hadamardOp (emb 0) ((linearMapProd fun j : Fin r ↦ hadamardOp (emb' j))
          (QuantumInformation.ket u)) := by
      rw [linearMapProd_succ]
      exact DFunLike.congr_fun (linearMapProd_comm_right (hadamardOp (emb 0))
        (fun j ↦ hadamardOp (emb' j)) fun j ↦ by
          ext φ y
          have hne : emb 0 ≠ emb' j := fun h ↦ Fin.succ_ne_zero j (emb.injective h).symm
          simp only [LinearMap.comp_apply, hadamardOp_apply]
          rw [QuantumInformation.bitFlip_comm (emb 0) (emb' j) y,
            QuantumInformation.bitFlip_ne _ hne.symm, QuantumInformation.bitFlip_ne _ hne]
          ring).symm (QuantumInformation.ket u)
    rw [hcomp, hadamardOp_coord_eq,
      hadamardAll_ket_aux m r emb' u (QuantumInformation.bitFlip (emb 0) x),
      hadamardAll_ket_aux m r emb' u x]
    have hno0 : ¬ ∃ j : Fin r, emb' j = emb 0 :=
      fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j (emb.injective hj)
    have hsplit : (∀ k : Fin m, (¬ ∃ j : Fin (r + 1), emb j = k) → x k = u k) ↔
        ∀ k : Fin m, k ≠ emb 0 → (¬ ∃ j : Fin r, emb' j = k) → x k = u k := by
      simp only [Fin.exists_fin_succ, not_or]; constructor
      · intro h k hk0 hk'; exact h k ⟨Ne.symm hk0, hk'⟩
      · rintro h k ⟨hk0, hk'⟩; exact h k (Ne.symm hk0) hk'
    have hf1 : (∀ k : Fin m, (¬ ∃ j : Fin r, emb' j = k) →
        QuantumInformation.bitFlip (emb 0) x k = u k) ↔
        ((∀ k : Fin m, (¬ ∃ j : Fin (r + 1), emb j = k) → x k = u k) ∧
          (!x (emb 0)) = u (emb 0)) := by
      rw [hsplit]; constructor
      · intro h; refine ⟨fun k hk0 hk' ↦ ?_, ?_⟩
        · have hk := h k hk'; rwa [QuantumInformation.bitFlip_ne _ hk0] at hk
        · have h0 := h (emb 0) hno0; rwa [QuantumInformation.bitFlip_same] at h0
      · rintro ⟨h, h0⟩ k hk'; by_cases hk0 : k = emb 0
        · subst hk0; rwa [QuantumInformation.bitFlip_same]
        · rw [QuantumInformation.bitFlip_ne _ hk0]; exact h k hk0 hk'
    have hf2 : (∀ k : Fin m, (¬ ∃ j : Fin r, emb' j = k) → x k = u k) ↔
        ((∀ k : Fin m, (¬ ∃ j : Fin (r + 1), emb j = k) → x k = u k) ∧
          x (emb 0) = u (emb 0)) := by
      rw [hsplit]; constructor
      · intro h; exact ⟨fun k _ hk' ↦ h k hk', h (emb 0) hno0⟩
      · rintro ⟨h, h0⟩ k hk'; by_cases hk0 : k = emb 0
        · subst hk0; exact h0
        · exact h k hk0 hk'
    have hprod1 : (∏ j : Fin r, (QuantumInformation.bitSpin
        (u (emb' j) && QuantumInformation.bitFlip (emb 0) x (emb' j)) : ℂ)) =
        ∏ j : Fin r, (QuantumInformation.bitSpin (u (emb j.succ) && x (emb j.succ)) : ℂ) :=
      Finset.prod_congr rfl fun j _ ↦ by
        have hne : emb' j ≠ emb 0 := fun h ↦ Fin.succ_ne_zero j (emb.injective h)
        rw [QuantumInformation.bitFlip_ne _ hne]; rfl
    have hprod2 : (∏ j : Fin r, (QuantumInformation.bitSpin (u (emb' j) && x (emb' j)) : ℂ)) =
        ∏ j : Fin r, (QuantumInformation.bitSpin (u (emb j.succ) && x (emb j.succ)) : ℂ) := rfl
    simp only [hf1, hf2, hprod1, hprod2]
    by_cases hrest : ∀ k : Fin m, (¬ ∃ j : Fin (r + 1), emb j = k) → x k = u k
    · simp only [eq_true hrest, true_and, ↓reduceIte]
      cases hxb : x (emb 0) <;> cases hub : u (emb 0) <;>
        simp [hxb, hub, Fin.prod_univ_succ, pow_succ] <;> ring
    · simp only [eq_false hrest, false_and, ↓reduceIte]; simp

private lemma hadamardAll_ket_apply {m : ℕ} (u x : Fin m → Bool) :
    (hadamardAll m (QuantumInformation.ket u)).ofLp x =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ m) *
        ∏ k : Fin m, (QuantumInformation.bitSpin (u k && x k) : ℂ) := by
  have h := hadamardAll_ket_aux m m (Function.Embedding.refl (Fin m)) u x
  simpa [hadamardAll] using h

end BlockHadamardAndSlices

section StageOneAndStageTwo

/-- Stage 1 modified Steane circuit (control = $\ket{0^k}_L$, target = $\ket{\psi}$) using
`logicalTransversalCNOT n`. -/
noncomputable def steaneStage1Circuit {n : ℕ} (C' : CSSCode (2 * n))
    (ψ : QuantumInformation.QubitSpace (2 * n)) :
    QuantumInformation.QubitSpace (2 * n + 2 * n) :=
  logicalTransversalCNOT n (tensorBlocks (logicalAllZero C') ψ)

/-- Post-Hadamard Stage 1 state prior to computational-basis ($X$-basis) measurement on block 1.
-/
noncomputable def steaneStage1PostHadamard {n : ℕ} (C' : CSSCode (2 * n))
    (ψ : QuantumInformation.QubitSpace (2 * n)) :
    QuantumInformation.QubitSpace (2 * n + 2 * n) :=
  block1HadamardAll n (steaneStage1Circuit C' ψ)

/-- Stage 2 modified Steane circuit (control = $\ket{\psi}$, target = $\ket{+^k}_L$) including the
target correction $\prod_{j=1}^n X_{2j}$ inside `logicalTransversalCNOT n`. -/
noncomputable def steaneStage2Circuit {n : ℕ} (C' : CSSCode (2 * n))
    (ψ : QuantumInformation.QubitSpace (2 * n)) :
    QuantumInformation.QubitSpace (2 * n + 2 * n) :=
  logicalTransversalCNOT n (tensorBlocks ψ (logicalAllPlus C'))

lemma steaneStage2Circuit_def {n : ℕ} (C' : CSSCode (2 * n))
    (ψ : QuantumInformation.QubitSpace (2 * n)) :
    steaneStage2Circuit C' ψ = logicalTransversalCNOT n (tensorBlocks ψ (logicalAllPlus C')) := by
  rfl

/-- Stage 2 circuit with the second correction $\prod_{j=1}^n X_{2j}$ omitted (bare
`transversalCNOT (2 * n)`). -/
noncomputable def steaneStage2NoCorrCircuit {n : ℕ} (C' : CSSCode (2 * n))
    (ψ : QuantumInformation.QubitSpace (2 * n)) :
    QuantumInformation.QubitSpace (2 * n + 2 * n) :=
  transversalCNOT (2 * n) (tensorBlocks ψ (logicalAllPlus C'))

lemma steaneStage2NoCorrCircuit_def {n : ℕ} (C' : CSSCode (2 * n))
    (ψ : QuantumInformation.QubitSpace (2 * n)) :
    steaneStage2NoCorrCircuit C' ψ =
      transversalCNOT (2 * n) (tensorBlocks ψ (logicalAllPlus C')) := by rfl

private lemma logicalTransversalCNOT_comp_block2Pauli_pauliXVec {n : ℕ} (a : Fin (2 * n) → ZMod 2) :
    logicalTransversalCNOT n ∘ₗ (block2Pauli (2 * n) (pauliXVec a)).toLinearMap =
      (block2Pauli (2 * n) (pauliXVec a)).toLinearMap ∘ₗ logicalTransversalCNOT n := by
  ext ψ y
  simp only [LinearMap.comp_apply, logicalTransversalCNOT_def, evenTargetXCorrection_def,
    PauliOp.toLinearMap_apply, transversalCNOT_apply]
  have h1 : ∀ P : PauliOp (2 * n), (block2Pauli (2 * n) P).phase = P.phase := block2Pauli_phase
  have h2 : ∀ b : Fin (2 * n + 2 * n) → Bool,
      (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
        (block2Pauli (2 * n) (pauliXVec a)).zVec k && b k).card = 0 := fun b ↦ by
    rw [Finset.card_filter, sum_fin_two_block]; simp [pauliXVec_zVec]
  have h3 : ∀ b : Fin (2 * n + 2 * n) → Bool,
      (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
        (block2Pauli (2 * n) (pauliXVec (oddBitVec n))).zVec k && b k).card = 0 := fun b ↦ by
    rw [Finset.card_filter, sum_fin_two_block]; simp [pauliXVec_zVec]
  simp only [h1, pauliXVec_phase, phaseFactor_zero, h2, h3, pow_zero, one_mul, mul_one]
  refine congrArg ψ.ofLp (funext_fin_add (fun i ↦ ?_) (fun i ↦ ?_))
  · simp [transversalCNOTPerm_def]
  · simp only [transversalCNOTPerm_def, append_block1Idx, append_block2Idx, splitBlock1_apply,
      splitBlock2_apply, block2Pauli_xVec, Bool.xor_false]
    generalize y (block1Idx i) = b1; generalize y (block2Idx i) = b2
    generalize (pauliXVec a).xVec i = b3; generalize (pauliXVec (oddBitVec n)).xVec i = b4
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private lemma bool_if_negOne_xor (a b c : Bool) :
    (if (a && xor b c) = true then (-1 : ℂ) else 1) =
      (if (a && b) = true then (-1 : ℂ) else 1) *
        (if (a && c) = true then (-1 : ℂ) else 1) := by
  cases a <;> cases b <;> cases c <;> norm_num

private lemma logicalTransversalCNOT_comp_block2Pauli_pauliZVec {n : ℕ}
    (h : Fin (2 * n) → ZMod 2) :
    logicalTransversalCNOT n ∘ₗ (block2Pauli (2 * n) (pauliZVec h)).toLinearMap =
      (if h ⬝ᵥ oddBitVec n = 0 then (1 : ℂ) else -1) •
        ((block1Pauli (2 * n) (pauliZVec h) * block2Pauli (2 * n) (pauliZVec h)).toLinearMap ∘ₗ
          logicalTransversalCNOT n) := by
  ext ψ y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    logicalTransversalCNOT_def, evenTargetXCorrection_def, PauliOp.toLinearMap_apply,
    transversalCNOT_apply]
  have hx1 : ∀ k : Fin (2 * n + 2 * n),
      xor (transversalCNOTPerm (fun j ↦ xor (y j)
        ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec j)) k)
        ((block2Pauli (2 * n) (pauliZVec h)).xVec k) =
      transversalCNOTPerm (fun j ↦ xor (y j)
        ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec j)) k :=
    forall_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp [pauliZVec_xVec])
  have hx2 : ∀ k : Fin (2 * n + 2 * n),
      xor (y k) ((block1Pauli (2 * n) (pauliZVec h) *
        block2Pauli (2 * n) (pauliZVec h)).xVec k) = y k :=
    forall_fin_add (fun _ ↦ by simp [pauliZVec_xVec]) (fun _ ↦ by simp [pauliZVec_xVec])
  have hs0 : ∀ b : Fin (2 * n + 2 * n) → Bool,
      (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
        (block2Pauli (2 * n) (pauliXVec (oddBitVec n))).zVec k && b k).card = 0 := fun _ ↦ by
    rw [Finset.card_filter, sum_fin_two_block]; simp [pauliXVec_zVec]
  have hz0 : (block2Pauli (2 * n) (pauliZVec h)).phase = 0 := by simp [pauliZVec_phase]
  have hp12 : (block1Pauli (2 * n) (pauliZVec h) *
      block2Pauli (2 * n) (pauliZVec h)).phase = 0 := by
    rw [mul_phase]
    have hc : (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
        (block1Pauli (2 * n) (pauliZVec h)).zVec k &&
          (block2Pauli (2 * n) (pauliZVec h)).xVec k).card = 0 := by
      rw [Finset.card_filter, sum_fin_two_block]; simp [pauliZVec_xVec]
    rw [hc]; simp [pauliZVec_phase]
  have ht : transversalCNOTPerm (fun j ↦ xor (y j)
      ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec j)) =
      fun j ↦ xor (transversalCNOTPerm y j)
        ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec j) := by
    refine funext_fin_add (fun i ↦ ?_) (fun i ↦ ?_)
    · simp [transversalCNOTPerm_def]
    · simp [transversalCNOTPerm_def]
  simp_rw [hx1, hx2]
  simp only [hs0, hz0, hp12, phaseFactor_zero, block2Pauli_phase, pauliXVec_phase,
    pow_zero, one_mul, mul_one, ht]
  have hprod_lhs :
      (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
        (block2Pauli (2 * n) (pauliZVec h)).zVec k &&
          xor (transversalCNOTPerm y k)
            ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec k)).card =
      (if h ⬝ᵥ oddBitVec n = 0 then (1 : ℂ) else -1) *
        ((-1 : ℂ) ^ (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
          (block1Pauli (2 * n) (pauliZVec h) * block2Pauli (2 * n) (pauliZVec h)).zVec k &&
            y k).card) := by
    rw [negOne_pow_card_filter_eq_prod, negOne_pow_card_filter_eq_prod,
      prod_fin_two_block_bool, prod_fin_two_block_bool, ← prod_bitSpin_zmod2ToBool (2 * n)]
    have h1L : (∏ i : Fin (2 * n), if ((block2Pauli (2 * n) (pauliZVec h)).zVec (block1Idx i) &&
        xor (transversalCNOTPerm y (block1Idx i))
          ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec (block1Idx i))) = true
        then (-1 : ℂ) else 1) = 1 := by
      simp [block2Pauli_zVec]
    have h2L : (∏ i : Fin (2 * n), if ((block2Pauli (2 * n) (pauliZVec h)).zVec (block2Idx i) &&
        xor (transversalCNOTPerm y (block2Idx i))
          ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec (block2Idx i))) = true
        then (-1 : ℂ) else 1) =
        (∏ i : Fin (2 * n), (QuantumInformation.bitSpin
            (zmod2ToBool (2 * n) h i && zmod2ToBool (2 * n) (oddBitVec n) i) : ℂ)) *
          ((∏ i : Fin (2 * n), if (zmod2ToBool (2 * n) h i && splitBlock1 y i) = true
              then (-1 : ℂ) else 1) *
            (∏ i : Fin (2 * n), if (zmod2ToBool (2 * n) h i && splitBlock2 y i) = true
              then (-1 : ℂ) else 1)) := by
      have hterm : ∀ i : Fin (2 * n),
          (if ((block2Pauli (2 * n) (pauliZVec h)).zVec (block2Idx i) &&
              xor (transversalCNOTPerm y (block2Idx i))
                ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec (block2Idx i))) = true
            then (-1 : ℂ) else 1) =
          (QuantumInformation.bitSpin
            (zmod2ToBool (2 * n) h i && zmod2ToBool (2 * n) (oddBitVec n) i) : ℂ) *
            ((if (zmod2ToBool (2 * n) h i && splitBlock1 y i) = true then (-1 : ℂ) else 1) *
              (if (zmod2ToBool (2 * n) h i && splitBlock2 y i) = true then (-1 : ℂ) else 1)) := by
        intro i
        simp only [block2Pauli_zVec, block2Pauli_xVec, append_block2Idx, transversalCNOTPerm_def,
          pauliZVec_zVec, pauliXVec_xVec, Bool.xor_comm _ (zmod2ToBool (2 * n) (oddBitVec n) i)]
        rw [bool_if_negOne_xor, bool_if_negOne_xor]
        cases (zmod2ToBool (2 * n) h i && zmod2ToBool (2 * n) (oddBitVec n) i) <;> simp
      simp_rw [hterm, Finset.prod_mul_distrib]
    have h1R : (∏ i : Fin (2 * n),
        if ((block1Pauli (2 * n) (pauliZVec h) * block2Pauli (2 * n) (pauliZVec h)).zVec
            (block1Idx i) && y (block1Idx i)) = true then (-1 : ℂ) else 1) =
        ∏ i : Fin (2 * n), if (zmod2ToBool (2 * n) h i && splitBlock1 y i) = true
          then (-1 : ℂ) else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [mul_zVec, block1Pauli_zVec, block2Pauli_zVec, pauliZVec_zVec]
    have h2R : (∏ i : Fin (2 * n),
        if ((block1Pauli (2 * n) (pauliZVec h) * block2Pauli (2 * n) (pauliZVec h)).zVec
            (block2Idx i) && y (block2Idx i)) = true then (-1 : ℂ) else 1) =
        ∏ i : Fin (2 * n), if (zmod2ToBool (2 * n) h i && splitBlock2 y i) = true
          then (-1 : ℂ) else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [mul_zVec, block1Pauli_zVec, block2Pauli_zVec, pauliZVec_zVec]
    rw [h1L, one_mul, h2L, h1R, h2R]
  rw [hprod_lhs]; ring

private lemma logicalTransversalCNOT_comp_block1Pauli_pauliXVec {n : ℕ}
    (a : Fin (2 * n) → ZMod 2) :
    logicalTransversalCNOT n ∘ₗ (block1Pauli (2 * n) (pauliXVec a)).toLinearMap =
      (block1Pauli (2 * n) (pauliXVec a) * block2Pauli (2 * n) (pauliXVec a)).toLinearMap ∘ₗ
        logicalTransversalCNOT n := by
  ext ψ y
  simp only [LinearMap.comp_apply, logicalTransversalCNOT_def, evenTargetXCorrection_def,
    PauliOp.toLinearMap_apply, transversalCNOT_apply]
  have h1 : ∀ P : PauliOp (2 * n), (block1Pauli (2 * n) P).phase = P.phase := block1Pauli_phase
  have h2 : (block1Pauli (2 * n) (pauliXVec a) * block2Pauli (2 * n) (pauliXVec a)).phase = 0 := by
    rw [mul_phase]
    have hc : (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
        (block1Pauli (2 * n) (pauliXVec a)).zVec k &&
          (block2Pauli (2 * n) (pauliXVec a)).xVec k).card = 0 := by
      rw [Finset.card_filter, sum_fin_two_block]; simp [pauliXVec_zVec]
    rw [hc]; simp [pauliXVec_phase]
  have h3 : ∀ b : Fin (2 * n + 2 * n) → Bool,
      (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
        (block2Pauli (2 * n) (pauliXVec (oddBitVec n))).zVec k && b k).card = 0 := fun _ ↦ by
    rw [Finset.card_filter, sum_fin_two_block]; simp [pauliXVec_zVec]
  have h4 : ∀ b : Fin (2 * n + 2 * n) → Bool,
      (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
        (block1Pauli (2 * n) (pauliXVec a)).zVec k && b k).card = 0 := fun _ ↦ by
    rw [Finset.card_filter, sum_fin_two_block]; simp [pauliXVec_zVec]
  have h5 : ∀ b : Fin (2 * n + 2 * n) → Bool,
      (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
        (block1Pauli (2 * n) (pauliXVec a) * block2Pauli (2 * n) (pauliXVec a)).zVec k &&
          b k).card = 0 := fun _ ↦ by
    rw [Finset.card_filter, sum_fin_two_block]; simp [mul_zVec, pauliXVec_zVec]
  simp only [h1, h2, block2Pauli_phase, pauliXVec_phase, phaseFactor_zero, h3, h4, h5, pow_zero,
    one_mul, mul_one]
  refine congrArg ψ.ofLp (funext_fin_add (fun i ↦ ?_) (fun i ↦ ?_))
  · simp [transversalCNOTPerm_def, block1Pauli_xVec, block2Pauli_xVec, pauliXVec_xVec]
  · simp only [transversalCNOTPerm_def, mul_xVec, block1Pauli_xVec, block2Pauli_xVec,
      pauliXVec_xVec, splitBlock1_apply, splitBlock2_apply, append_block1Idx, append_block2Idx,
      Bool.xor_false, Bool.false_xor]
    generalize y (block1Idx i) = b1; generalize y (block2Idx i) = b2
    generalize zmod2ToBool (2 * n) a i = b3; generalize zmod2ToBool (2 * n) (oddBitVec n) i = b4
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private lemma logicalTransversalCNOT_comp_block1Pauli_pauliZVec {n : ℕ}
    (h : Fin (2 * n) → ZMod 2) :
    logicalTransversalCNOT n ∘ₗ (block1Pauli (2 * n) (pauliZVec h)).toLinearMap =
      (block1Pauli (2 * n) (pauliZVec h)).toLinearMap ∘ₗ logicalTransversalCNOT n := by
  ext ψ y
  simp only [LinearMap.comp_apply, logicalTransversalCNOT_def, evenTargetXCorrection_def,
    PauliOp.toLinearMap_apply, transversalCNOT_apply]
  have hx1 : ∀ k : Fin (2 * n + 2 * n),
      xor (transversalCNOTPerm (fun j ↦ xor (y j)
        ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec j)) k)
        ((block1Pauli (2 * n) (pauliZVec h)).xVec k) =
      transversalCNOTPerm (fun j ↦ xor (y j)
        ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec j)) k :=
    forall_fin_add (fun _ ↦ by simp [pauliZVec_xVec]) (fun _ ↦ by simp)
  have hx2 : ∀ k : Fin (2 * n + 2 * n),
      xor (y k) ((block1Pauli (2 * n) (pauliZVec h)).xVec k) = y k :=
    forall_fin_add (fun _ ↦ by simp [pauliZVec_xVec]) (fun _ ↦ by simp)
  have hs0 : ∀ b : Fin (2 * n + 2 * n) → Bool,
      (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
        (block2Pauli (2 * n) (pauliXVec (oddBitVec n))).zVec k && b k).card = 0 := fun _ ↦ by
    rw [Finset.card_filter, sum_fin_two_block]; simp [pauliXVec_zVec]
  have hp1 : (block1Pauli (2 * n) (pauliZVec h)).phase = 0 := by simp [pauliZVec_phase]
  have hp2 : (block2Pauli (2 * n) (pauliXVec (oddBitVec n))).phase = 0 := by
    simp [pauliXVec_phase]
  have hc : (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
      (block1Pauli (2 * n) (pauliZVec h)).zVec k &&
        transversalCNOTPerm (fun j ↦ xor (y j)
          ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec j)) k).card =
      (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
        (block1Pauli (2 * n) (pauliZVec h)).zVec k && y k).card := by
    rw [Finset.card_filter, Finset.card_filter, sum_fin_two_block, sum_fin_two_block]
    simp [transversalCNOTPerm_def]
  simp_rw [hx1, hx2]
  simp only [hs0, hp1, hp2, phaseFactor_zero, pow_zero, one_mul, mul_one, hc]

private lemma logicalTransversalCNOT_ketLogical_of_shift {n : ℕ} {C' : CSSCode (2 * n)}
    (hshift : C'.shift = oddBitVec n) (u₁ u₂ : Fin (2 * n) → ZMod 2) :
    logicalTransversalCNOT n (tensorBlocks (C'.ketLogical u₁) (C'.ketLogical u₂)) =
      tensorBlocks (C'.ketLogical u₁) (C'.ketLogical (u₁ + u₂)) := by
  have hbili : ∀ v₁ v₂ : Fin (2 * n) → ZMod 2,
      tensorBlocks (C'.ketLogical v₁) (C'.ketLogical v₂) =
        (((Real.sqrt (Nat.card C'.C₂ : ℝ))⁻¹ : ℂ) * ((Real.sqrt (Nat.card C'.C₂ : ℝ))⁻¹ : ℂ)) •
          ∑ c₁ : C'.C₂, ∑ c₂ : C'.C₂,
            tensorBlocks (QuantumInformation.ket (zmod2ToBool (2 * n) (C'.shift + v₁ + c₁.1)))
              (QuantumInformation.ket (zmod2ToBool (2 * n) (C'.shift + v₂ + c₂.1))) :=
    fun v₁ v₂ ↦ by
      rw [CSSCode.ketLogical_def, CSSCode.ketLogical_def, map_smul, map_smul,
        LinearMap.smul_apply, smul_smul]; congr 1
      have hs1 : tensorBlocks (∑ c₁ : C'.C₂,
          QuantumInformation.ket (zmod2ToBool (2 * n) (C'.shift + v₁ + c₁.1))) =
          ∑ c₁ : C'.C₂, tensorBlocks (QuantumInformation.ket (zmod2ToBool (2 * n)
            (C'.shift + v₁ + c₁.1))) := map_sum tensorBlocks _ _
      rw [hs1, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ map_sum _ _ _
  rw [hbili u₁ u₂, hbili u₁ (u₁ + u₂), map_smul]; congr 1; rw [map_sum]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_; rw [map_sum]
  let e : C'.C₂ ≃ C'.C₂ :=
    { toFun := fun c₂ ↦ ⟨c₁.1 + c₂.1, C'.C₂.add_mem c₁.2 c₂.2⟩
      invFun := fun c₂ ↦ ⟨c₂.1 - c₁.1, C'.C₂.sub_mem c₂.2 c₁.2⟩
      left_inv := fun c₂ ↦ Subtype.ext (add_sub_cancel_left c₁.1 c₂.1)
      right_inv := fun c₂ ↦ Subtype.ext (add_sub_cancel c₁.1 c₂.1) }
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun c₂ _ ↦ ?_
  rw [logicalTransversalCNOT_tensorBlocks_ket]
  apply congrArg (tensorBlocks _); apply congrArg QuantumInformation.ket
  change zmod2ToBool (2 * n)
      ((C'.shift + u₁ + c₁.1) + (C'.shift + u₂ + c₂.1) + oddBitVec n) =
    zmod2ToBool (2 * n) (C'.shift + (u₁ + u₂) + (c₁.1 + c₂.1))
  rw [hshift]; congr 1
  calc (oddBitVec n + u₁ + c₁.1) + (oddBitVec n + u₂ + c₂.1) + oddBitVec n
      = (oddBitVec n + oddBitVec n) + oddBitVec n + (u₁ + u₂) + (c₁.1 + c₂.1) := by abel
    _ = oddBitVec n + (u₁ + u₂) + (c₁.1 + c₂.1) := by rw [oddBitVec_add_self, zero_add]

private lemma steaneStage1Circuit_codespace_eq {n : ℕ} {C' : CSSCode (2 * n)}
    (hshift : C'.shift = oddBitVec n) {ψ : QuantumInformation.QubitSpace (2 * n)}
    (hψ : ψ ∈ C'.toStabilizerCode.codespace) :
    steaneStage1Circuit C' ψ = tensorBlocks (logicalAllZero C') ψ := by
  rw [CSSCode.codespace_toStabilizerCode_eq_span] at hψ
  induction hψ using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨q, rfl⟩
    induction q using Quotient.inductionOn with
    | h x =>
      change logicalTransversalCNOT n (tensorBlocks (C'.ketLogical 0) (C'.ketLogical x.1)) =
        tensorBlocks (C'.ketLogical 0) (C'.ketLogical x.1)
      simpa using logicalTransversalCNOT_ketLogical_of_shift hshift 0 x.1
  | zero => simp [steaneStage1Circuit]
  | add φ₁ φ₂ _ _ ih₁ ih₂ =>
    simp only [steaneStage1Circuit, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  | smul c φ _ ih =>
    simp only [steaneStage1Circuit, map_smul] at ih ⊢; rw [ih]

private lemma steaneStage2Circuit_ketLogical_eq {n : ℕ} {C' : CSSCode (2 * n)}
    (hshift : C'.shift = oddBitVec n) {u : Fin (2 * n) → ZMod 2} (hu : u ∈ C'.C₁) :
    steaneStage2Circuit C' (C'.ketLogical u) =
      tensorBlocks (C'.ketLogical u) (logicalAllPlus C') := by
  rw [steaneStage2Circuit, CSSCode.ketLogical_def, logicalAllPlus_def]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]; congr 1
  have hs1 : tensorBlocks (∑ c : C'.C₂,
      QuantumInformation.ket (zmod2ToBool (2 * n) (C'.shift + u + c.1))) =
      ∑ c : C'.C₂, tensorBlocks
        (QuantumInformation.ket (zmod2ToBool (2 * n) (C'.shift + u + c.1))) :=
    map_sum tensorBlocks _ _
  rw [hs1, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_sum, map_sum]
  let e : C'.C₁ ≃ C'.C₁ :=
    { toFun := fun x ↦ ⟨u + c.1 + x.1, C'.C₁.add_mem (C'.C₁.add_mem hu (C'.hsub c.2)) x.2⟩
      invFun := fun x ↦ ⟨x.1 - (u + c.1), C'.C₁.sub_mem x.2 (C'.C₁.add_mem hu (C'.hsub c.2))⟩
      left_inv := fun x ↦ Subtype.ext (add_sub_cancel_left (u + c.1) x.1)
      right_inv := fun x ↦ Subtype.ext (add_sub_cancel (u + c.1) x.1) }
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun x _ ↦ ?_
  rw [logicalTransversalCNOT_tensorBlocks_ket]
  apply congrArg (tensorBlocks _); apply congrArg QuantumInformation.ket
  change zmod2ToBool (2 * n) ((C'.shift + u + c.1) + (C'.shift + x.1) + oddBitVec n) =
    zmod2ToBool (2 * n) (C'.shift + (u + c.1 + x.1))
  rw [hshift]; congr 1
  calc (oddBitVec n + u + c.1) + (oddBitVec n + x.1) + oddBitVec n
      = (oddBitVec n + oddBitVec n) + oddBitVec n + (u + c.1 + x.1) := by abel
    _ = oddBitVec n + (u + c.1 + x.1) := by rw [oddBitVec_add_self, zero_add]

private lemma steaneStage2Circuit_codespace_eq {n : ℕ} {C' : CSSCode (2 * n)}
    (hshift : C'.shift = oddBitVec n) {ψ : QuantumInformation.QubitSpace (2 * n)}
    (hψ : ψ ∈ C'.toStabilizerCode.codespace) :
    steaneStage2Circuit C' ψ = tensorBlocks ψ (logicalAllPlus C') := by
  rw [CSSCode.codespace_toStabilizerCode_eq_span] at hψ
  induction hψ using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨q, rfl⟩
    induction q using Quotient.inductionOn with
    | h x => exact steaneStage2Circuit_ketLogical_eq hshift x.2
  | zero => simp [steaneStage2Circuit]
  | add φ₁ φ₂ _ _ ih₁ ih₂ =>
    simp only [steaneStage2Circuit, map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  | smul c φ _ ih =>
    simp only [steaneStage2Circuit, map_smul, LinearMap.smul_apply] at ih ⊢; rw [ih]

private lemma pauliXVec_toLinearMap_apply_comm {m : ℕ} (a b : Fin m → ZMod 2)
    (v : QuantumInformation.QubitSpace m) :
    (pauliXVec a).toLinearMap ((pauliXVec b).toLinearMap v) =
      (pauliXVec b).toLinearMap ((pauliXVec a).toLinearMap v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
    ← pauliXVec_add, ← pauliXVec_add, add_comm]

/-- Exact error propagation in Stage 1 of the modified Steane circuit: ancilla errors `(aX, aZ)`
and data errors `(eX, eZ)` propagate through `logicalTransversalCNOT n` so that `eZ` copies onto
the ancilla (with sign `±1` when `eZ ⬝ᵥ oddBitVec n ≠ 0`), `aX` copies onto the data, and `eX`
plus `eZ` remain on the data block. -/
theorem steaneStage1_error_action {n : ℕ} {C' : CSSCode (2 * n)}
    (hshift : C'.shift = oddBitVec n) {ψ : QuantumInformation.QubitSpace (2 * n)}
    (hψ : ψ ∈ C'.toStabilizerCode.codespace) (aX aZ eX eZ : Fin (2 * n) → ZMod 2) :
    logicalTransversalCNOT n
        (tensorBlocks (((pauliXVec aX).toLinearMap ∘ₗ (pauliZVec aZ).toLinearMap)
            (logicalAllZero C'))
          (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ)) =
      (if eZ ⬝ᵥ oddBitVec n = 0 then (1 : ℂ) else -1) •
        tensorBlocks
          (((pauliXVec aX).toLinearMap ∘ₗ (pauliZVec aZ).toLinearMap ∘ₗ
              (pauliZVec eZ).toLinearMap) (logicalAllZero C'))
          (((pauliXVec eX).toLinearMap ∘ₗ (pauliXVec aX).toLinearMap ∘ₗ
              (pauliZVec eZ).toLinearMap) ψ) := by
  have h0 : tensorBlocks
      (((pauliXVec aX).toLinearMap ∘ₗ (pauliZVec aZ).toLinearMap) (logicalAllZero C'))
      (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ) =
      ((block1Pauli (2 * n) (pauliXVec aX)).toLinearMap ∘ₗ
        (block1Pauli (2 * n) (pauliZVec aZ)).toLinearMap ∘ₗ
        (block2Pauli (2 * n) (pauliXVec eX)).toLinearMap ∘ₗ
        (block2Pauli (2 * n) (pauliZVec eZ)).toLinearMap)
        (tensorBlocks (logicalAllZero C') ψ) := by
    simp only [LinearMap.comp_apply, block1Pauli_toLinearMap_tensorBlocks,
      block2Pauli_toLinearMap_tensorBlocks]
  rw [h0]
  have hc1 := DFunLike.congr_fun (logicalTransversalCNOT_comp_block1Pauli_pauliXVec aX)
  have hc2 := DFunLike.congr_fun (logicalTransversalCNOT_comp_block1Pauli_pauliZVec aZ)
  have hc3 := DFunLike.congr_fun (logicalTransversalCNOT_comp_block2Pauli_pauliXVec eX)
  have hc4 := DFunLike.congr_fun (logicalTransversalCNOT_comp_block2Pauli_pauliZVec eZ)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc1 hc2 hc3 hc4
  simp only [LinearMap.comp_apply]
  rw [hc1, map_mul, mul_apply_eq_comp, hc2, hc3, hc4]
  simp only [map_smul]
  rw [show logicalTransversalCNOT n (tensorBlocks (logicalAllZero C') ψ) =
      steaneStage1Circuit C' ψ from rfl,
    steaneStage1Circuit_codespace_eq hshift hψ, map_mul, mul_apply_eq_comp,
    block2Pauli_toLinearMap_tensorBlocks, block1Pauli_toLinearMap_tensorBlocks,
    block2Pauli_toLinearMap_tensorBlocks, block1Pauli_toLinearMap_tensorBlocks,
    block2Pauli_toLinearMap_tensorBlocks, block1Pauli_toLinearMap_tensorBlocks]
  rw [pauliXVec_toLinearMap_apply_comm aX eX]

/-- Exact error propagation in Stage 2 of the modified Steane circuit: data errors `(eX, eZ)`
and ancilla errors `(aX, aZ)` propagate through `logicalTransversalCNOT n` so that `eX` copies onto
the ancilla, `aZ` copies back onto the data (with sign `±1` when `aZ ⬝ᵥ oddBitVec n ≠ 0`), and
`eX`, `eZ` remain undisturbed on the data block. -/
theorem steaneStage2_error_action {n : ℕ} {C' : CSSCode (2 * n)}
    (hshift : C'.shift = oddBitVec n) {ψ : QuantumInformation.QubitSpace (2 * n)}
    (hψ : ψ ∈ C'.toStabilizerCode.codespace) (eX eZ aX aZ : Fin (2 * n) → ZMod 2) :
    logicalTransversalCNOT n
        (tensorBlocks (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ)
          (((pauliXVec aX).toLinearMap ∘ₗ (pauliZVec aZ).toLinearMap) (logicalAllPlus C'))) =
      (if aZ ⬝ᵥ oddBitVec n = 0 then (1 : ℂ) else -1) •
        tensorBlocks
          (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap ∘ₗ
              (pauliZVec aZ).toLinearMap) ψ)
          (((pauliXVec eX).toLinearMap ∘ₗ (pauliXVec aX).toLinearMap ∘ₗ
              (pauliZVec aZ).toLinearMap) (logicalAllPlus C')) := by
  have h0 : tensorBlocks
      (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ)
      (((pauliXVec aX).toLinearMap ∘ₗ (pauliZVec aZ).toLinearMap) (logicalAllPlus C')) =
      ((block1Pauli (2 * n) (pauliXVec eX)).toLinearMap ∘ₗ
        (block1Pauli (2 * n) (pauliZVec eZ)).toLinearMap ∘ₗ
        (block2Pauli (2 * n) (pauliXVec aX)).toLinearMap ∘ₗ
        (block2Pauli (2 * n) (pauliZVec aZ)).toLinearMap)
        (tensorBlocks ψ (logicalAllPlus C')) := by
    simp only [LinearMap.comp_apply, block1Pauli_toLinearMap_tensorBlocks,
      block2Pauli_toLinearMap_tensorBlocks]
  rw [h0]
  have hc1 := DFunLike.congr_fun (logicalTransversalCNOT_comp_block1Pauli_pauliXVec eX)
  have hc2 := DFunLike.congr_fun (logicalTransversalCNOT_comp_block1Pauli_pauliZVec eZ)
  have hc3 := DFunLike.congr_fun (logicalTransversalCNOT_comp_block2Pauli_pauliXVec aX)
  have hc4 := DFunLike.congr_fun (logicalTransversalCNOT_comp_block2Pauli_pauliZVec aZ)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc1 hc2 hc3 hc4
  simp only [LinearMap.comp_apply]
  rw [hc1, map_mul, mul_apply_eq_comp, hc2, hc3, hc4]
  simp only [map_smul]
  rw [show logicalTransversalCNOT n (tensorBlocks ψ (logicalAllPlus C')) =
      steaneStage2Circuit C' ψ from rfl,
    steaneStage2Circuit_codespace_eq hshift hψ, map_mul, mul_apply_eq_comp,
    block2Pauli_toLinearMap_tensorBlocks, block1Pauli_toLinearMap_tensorBlocks,
    block2Pauli_toLinearMap_tensorBlocks, block1Pauli_toLinearMap_tensorBlocks,
    block2Pauli_toLinearMap_tensorBlocks, block1Pauli_toLinearMap_tensorBlocks]

private lemma sum_zmod2_dotProduct_subspace_of_mem {m : ℕ}
    (D : TauCeti.LinearCode (ZMod 2) (Fin m)) {u : Fin m → ZMod 2}
    (hu : u ∈ Submodule.euclideanDual D) :
    (∑ c : D, if u ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1) = (Nat.card D : ℂ) := by
  have hconst : ∀ c : D, (if u ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1) = 1 := fun c ↦ by
    rw [Submodule.mem_euclideanDual'.mp hu c.1 c.2]; simp
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

private lemma sum_zmod2_dotProduct_subspace_of_notMem {m : ℕ}
    (D : TauCeti.LinearCode (ZMod 2) (Fin m)) {u : Fin m → ZMod 2}
    (hu : u ∉ Submodule.euclideanDual D) :
    (∑ c : D, if u ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1) = 0 := by
  rw [Submodule.mem_euclideanDual'] at hu; push Not at hu
  rcases hu with ⟨a, ha, had⟩
  have ha1 : u ⬝ᵥ a = 1 := (zmod2_cases (u ⬝ᵥ a)).resolve_left had
  let e : D ≃ D :=
    { toFun := fun c ↦ ⟨c.1 + a, D.add_mem c.2 ha⟩
      invFun := fun c ↦ ⟨c.1 - a, D.sub_mem c.2 ha⟩
      left_inv := fun c ↦ Subtype.ext (add_sub_cancel_right c.1 a)
      right_inv := fun c ↦ Subtype.ext (sub_add_cancel c.1 a) }
  have hsum_eq : (∑ c : D, if u ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1) =
      ∑ c : D, if u ⬝ᵥ (e c).1 = 0 then (1 : ℂ) else -1 :=
    (Equiv.sum_comp e fun c : D ↦ if u ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1).symm
  have hneg : (∑ c : D, if u ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1) =
      - ∑ c : D, if u ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1 := by
    conv_lhs => rw [hsum_eq]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change (if u ⬝ᵥ (c.1 + a) = 0 then (1 : ℂ) else -1) =
      -(if u ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1)
    rw [dotProduct_add, ha1]
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases zmod2_cases (u ⬝ᵥ c.1) with h0 | h1
    · simp [h0]
    · simp [h1, h11]
  have h2 : (2 : ℂ) * ∑ c : D, (if u ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma zmod2_ite_negOne_mul (x y : ZMod 2) :
    (if x = 0 then (1 : ℂ) else -1) * (if y = 0 then (1 : ℂ) else -1) =
      if x + y = 0 then (1 : ℂ) else -1 := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> simp [h11]

private lemma hadamardAll_stage1Ancilla_sum {n : ℕ} (C' : CSSCode (2 * n))
    (aX u v : Fin (2 * n) → ZMod 2) :
    (hadamardAll (2 * n)
        (((pauliXVec aX).toLinearMap ∘ₗ (pauliZVec u).toLinearMap) (logicalAllZero C'))).ofLp
        (zmod2ToBool (2 * n) v) =
      ((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ)⁻¹ *
        ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (2 * n)) *
          (if aX ⬝ᵥ v + (u + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1) *
          ∑ c : C'.C₂, if (u + v) ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1) := by
  have hz_ket : ∀ w : Fin (2 * n) → ZMod 2,
      (pauliZVec u).toLinearMap (QuantumInformation.ket (zmod2ToBool (2 * n) w)) =
        (if u ⬝ᵥ w = 0 then (1 : ℂ) else -1) •
          QuantumInformation.ket (zmod2ToBool (2 * n) w) := fun w ↦ by
    rw [PauliOp.toLinearMap_ket, pauliZVec_phase, phaseFactor_zero, one_mul]
    have hx : (fun k ↦ xor (zmod2ToBool (2 * n) w k) ((pauliZVec u).xVec k)) =
        zmod2ToBool (2 * n) w := by ext k; simp [pauliZVec_xVec]
    have hcard : (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin (2 * n) ↦
        (pauliZVec u).zVec k && zmod2ToBool (2 * n) w k).card =
        if u ⬝ᵥ w = 0 then (1 : ℂ) else -1 := by
      simp_rw [pauliZVec_zVec]
      rw [negOne_pow_card_filter_eq_prod]
      exact prod_negOne_zmod2ToBool (2 * n) u w
    rw [hx, hcard]
  have hx_ket : ∀ w : Fin (2 * n) → ZMod 2,
      (pauliXVec aX).toLinearMap (QuantumInformation.ket (zmod2ToBool (2 * n) w)) =
        QuantumInformation.ket (zmod2ToBool (2 * n) (w + aX)) := fun w ↦ by
    rw [PauliOp.toLinearMap_ket, pauliXVec_phase, phaseFactor_zero, one_mul]
    have h0 : (Finset.univ.filter fun k : Fin (2 * n) ↦
        (pauliXVec aX).zVec k && zmod2ToBool (2 * n) w k).card = 0 := by simp [pauliXVec_zVec]
    have hx : (fun k ↦ xor (zmod2ToBool (2 * n) w k) ((pauliXVec aX).xVec k)) =
        zmod2ToBool (2 * n) (w + aX) := by
      ext k; exact (congrFun (zmod2ToBool_add w aX) k).symm
    rw [h0, pow_zero, one_smul, hx]
  rw [logicalAllZero_def, CSSCode.ketLogical_def, LinearMap.comp_apply]
  simp only [map_smul, map_sum, PiLp.smul_apply, qubitSpace_sum_apply, smul_eq_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hz_ket, map_smul, map_smul, PiLp.smul_apply, smul_eq_mul, hx_ket, hadamardAll_ket_apply,
    prod_bitSpin_zmod2ToBool]
  have harg : u ⬝ᵥ (C'.shift + 0 + c.1) + (C'.shift + 0 + c.1 + aX) ⬝ᵥ v =
      (aX ⬝ᵥ v + (u + v) ⬝ᵥ C'.shift) + (u + v) ⬝ᵥ c.1 := by
    rw [add_zero, dotProduct_add, add_dotProduct, add_dotProduct, add_dotProduct, add_dotProduct,
      dotProduct_comm v C'.shift, dotProduct_comm v c.1]
    abel
  have hsgn : (if u ⬝ᵥ (C'.shift + 0 + c.1) = 0 then (1 : ℂ) else -1) *
      (if (C'.shift + 0 + c.1 + aX) ⬝ᵥ v = 0 then (1 : ℂ) else -1) =
      (if aX ⬝ᵥ v + (u + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1) *
        (if (u + v) ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1) := by
    rw [zmod2_ite_negOne_mul, zmod2_ite_negOne_mul, harg]
  calc (if u ⬝ᵥ (C'.shift + 0 + c.1) = 0 then (1 : ℂ) else -1) *
        ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (2 * n)) *
          if (C'.shift + 0 + c.1 + aX) ⬝ᵥ v = 0 then (1 : ℂ) else -1)
      = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (2 * n)) *
          ((if u ⬝ᵥ (C'.shift + 0 + c.1) = 0 then (1 : ℂ) else -1) *
            if (C'.shift + 0 + c.1 + aX) ⬝ᵥ v = 0 then (1 : ℂ) else -1) := by ring
    _ = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (2 * n)) *
          ((if aX ⬝ᵥ v + (u + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1) *
            if (u + v) ⬝ᵥ c.1 = 0 then (1 : ℂ) else -1) := by rw [hsgn]
    _ = _ := by ring

private lemma hadamardAll_stage1Ancilla_apply_of_mem {n : ℕ} (C' : CSSCode (2 * n))
    {aX u v : Fin (2 * n) → ZMod 2} (huv : u + v ∈ Submodule.euclideanDual C'.C₂) :
    (hadamardAll (2 * n)
        (((pauliXVec aX).toLinearMap ∘ₗ (pauliZVec u).toLinearMap) (logicalAllZero C'))).ofLp
        (zmod2ToBool (2 * n) v) =
      (((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) / ((2 : ℝ) ^ n) : ℝ) : ℂ) *
        (if aX ⬝ᵥ v + (u + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1) := by
  rw [hadamardAll_stage1Ancilla_sum, sum_zmod2_dotProduct_subspace_of_mem C'.C₂ huv]
  have hpow : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (2 * n)) = (((2 : ℝ) ^ n : ℝ)⁻¹ : ℂ) := by
    have hr : ((Real.sqrt 2 : ℝ)⁻¹) ^ (2 * n) = ((2 : ℝ) ^ n)⁻¹ := by
      rw [pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
    exact_mod_cast hr
  have hpos : 0 < Nat.card C'.C₂ :=
    Nat.card_pos_iff.mpr ⟨⟨0, C'.C₂.zero_mem⟩, Finite.of_fintype _⟩
  have hsq : (Real.sqrt (Nat.card C'.C₂ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hpos))
  have hsq2 : ((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ) = (Nat.card C'.C₂ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; norm_cast
  have hinv : ((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ)) =
      ((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ) := by
    rw [← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
  rw [hpow, Complex.ofReal_div]
  calc ((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ)⁻¹ *
        ((((2 : ℝ) ^ n : ℝ)⁻¹ : ℂ) *
          (if aX ⬝ᵥ v + (u + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1) *
          (Nat.card C'.C₂ : ℂ))
      = (((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ))) *
          ((((2 : ℝ) ^ n : ℝ)⁻¹ : ℂ) *
            (if aX ⬝ᵥ v + (u + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1)) := by
          rw [hsq2]; ring
    _ = ((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ) *
          ((((2 : ℝ) ^ n : ℝ)⁻¹ : ℂ) *
            (if aX ⬝ᵥ v + (u + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1)) := by
          rw [hinv]
    _ = ((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) : ℂ) / ((2 : ℂ) ^ n) *
          (if aX ⬝ᵥ v + (u + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1) := by
          rw [div_eq_mul_inv]; push_cast; ring
    _ = _ := by push_cast; rfl

private lemma hadamardAll_stage1Ancilla_apply_of_notMem {n : ℕ} (C' : CSSCode (2 * n))
    {aX u v : Fin (2 * n) → ZMod 2} (huv : u + v ∉ Submodule.euclideanDual C'.C₂) :
    (hadamardAll (2 * n)
        (((pauliXVec aX).toLinearMap ∘ₗ (pauliZVec u).toLinearMap) (logicalAllZero C'))).ofLp
        (zmod2ToBool (2 * n) v) = 0 := by
  rw [hadamardAll_stage1Ancilla_sum, sum_zmod2_dotProduct_subspace_of_notMem C'.C₂ huv]
  simp

/-- Exact Stage 1 outcome-slice formula (`block1OutcomeSlice` after `block1HadamardAll n`):
for any `ψ ∈ C'.toStabilizerCode.codespace` with `C'.shift = oddBitVec n`, the post-measurement
block-2 state for $X$-basis outcome `v` vanishes unless `∀ a ∈ C'.C₂, a ⬝ᵥ v = a ⬝ᵥ eZ`, in which
case it projects directly onto the undisturbed data state `(pauliXVec eX * pauliZVec eZ) ψ` with
exact syndrome equality `a ⬝ᵥ v = a ⬝ᵥ eZ`. -/
theorem steaneStage1_slice_sound {n : ℕ} {C' : CSSCode (2 * n)}
    (hshift : C'.shift = oddBitVec n) {ψ : QuantumInformation.QubitSpace (2 * n)}
    (hψ : ψ ∈ C'.toStabilizerCode.codespace) (eX eZ v : Fin (2 * n) → ZMod 2) :
    ((∀ a ∈ C'.C₂, a ⬝ᵥ v = a ⬝ᵥ eZ) →
      block1OutcomeSlice (steaneStage1PostHadamard C'
          (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ))
          (zmod2ToBool (2 * n) v) =
        ((((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) / ((2 : ℝ) ^ n) : ℝ) : ℂ) *
          (if eZ ⬝ᵥ oddBitVec n + (eZ + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1)) •
            (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ)) ∧
    ((¬ ∀ a ∈ C'.C₂, a ⬝ᵥ v = a ⬝ᵥ eZ) →
      block1OutcomeSlice (steaneStage1PostHadamard C'
          (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ))
          (zmod2ToBool (2 * n) v) = 0) := by
  have hst := steaneStage1_error_action hshift hψ 0 0 eX eZ
  have hx0 : pauliXVec (0 : Fin (2 * n) → ZMod 2) = 1 := pauliXVec_zero (2 * n)
  have hz0 : pauliZVec (0 : Fin (2 * n) → ZMod 2) = 1 := pauliZVec_zero (2 * n)
  rw [hx0, hz0, map_one] at hst
  have hst' : steaneStage1Circuit C'
      (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ) =
      (if eZ ⬝ᵥ oddBitVec n = 0 then (1 : ℂ) else -1) •
        tensorBlocks (((pauliZVec eZ).toLinearMap) (logicalAllZero C'))
          (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ) := by
    simpa [steaneStage1Circuit] using hst
  rw [steaneStage1PostHadamard, hst', map_smul, block1HadamardAll_tensorBlocks]
  have hslice_smul : ∀ (c : ℂ) (Φ : QuantumInformation.QubitSpace (2 * n + 2 * n)),
      block1OutcomeSlice (c • Φ) (zmod2ToBool (2 * n) v) =
        c • block1OutcomeSlice Φ (zmod2ToBool (2 * n) v) := fun c Φ ↦ by
    apply PiLp.ext; intro y; rfl
  rw [hslice_smul, block1OutcomeSlice_tensorBlocks]
  have hcond : (eZ + v ∈ Submodule.euclideanDual C'.C₂) ↔ ∀ a ∈ C'.C₂, a ⬝ᵥ v = a ⬝ᵥ eZ := by
    rw [Submodule.mem_euclideanDual']
    refine forall₂_congr fun a _ ↦ ?_
    rw [add_dotProduct, dotProduct_comm eZ a, dotProduct_comm v a]
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases zmod2_cases (a ⬝ᵥ eZ) with h1 | h1 <;> rcases zmod2_cases (a ⬝ᵥ v) with h2 | h2 <;>
      simp [h1, h2, h11]
  refine ⟨fun hc ↦ ?_, fun hnc ↦ ?_⟩
  · have huv : eZ + v ∈ Submodule.euclideanDual C'.C₂ := hcond.mpr hc
    have hanc := hadamardAll_stage1Ancilla_apply_of_mem C' (aX := 0) huv
    rw [pauliXVec_zero, map_one, LinearMap.comp_apply, Module.End.one_eq_id,
      LinearMap.id_apply, zero_dotProduct, zero_add] at hanc
    rw [hanc, smul_smul]; congr 1
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    have hsgn : (if eZ ⬝ᵥ oddBitVec n = 0 then (1 : ℂ) else -1) *
        (if (eZ + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1) =
        if eZ ⬝ᵥ oddBitVec n + (eZ + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1 := by
      rcases zmod2_cases (eZ ⬝ᵥ oddBitVec n) with h1 | h1 <;>
        rcases zmod2_cases ((eZ + v) ⬝ᵥ C'.shift) with h2 | h2 <;> simp [h1, h2, h11]
    calc (if eZ ⬝ᵥ oddBitVec n = 0 then (1 : ℂ) else -1) *
          ((((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) / ((2 : ℝ) ^ n) : ℝ) : ℂ) *
            if (eZ + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1)
        = (((Real.sqrt (Nat.card C'.C₂ : ℝ) : ℝ) / ((2 : ℝ) ^ n) : ℝ) : ℂ) *
            ((if eZ ⬝ᵥ oddBitVec n = 0 then (1 : ℂ) else -1) *
              (if (eZ + v) ⬝ᵥ C'.shift = 0 then (1 : ℂ) else -1)) := by ring
      _ = _ := by rw [hsgn]
  · have huv : eZ + v ∉ Submodule.euclideanDual C'.C₂ := fun h ↦ hnc (hcond.mp h)
    have hanc := hadamardAll_stage1Ancilla_apply_of_notMem C' (aX := 0) huv
    rw [pauliXVec_zero, map_one, LinearMap.comp_apply, Module.End.one_eq_id,
      LinearMap.id_apply] at hanc
    rw [hanc, zero_smul, smul_zero]

private lemma stage2Ancilla_ket_actions {n : ℕ} (eX aZ : Fin (2 * n) → ZMod 2)
    (w : Fin (2 * n) → ZMod 2) :
    (pauliXVec eX).toLinearMap
        ((pauliZVec aZ).toLinearMap (QuantumInformation.ket (zmod2ToBool (2 * n) w))) =
      (if aZ ⬝ᵥ w = 0 then (1 : ℂ) else -1) •
        QuantumInformation.ket (zmod2ToBool (2 * n) (w + eX)) := by
  have hz : (pauliZVec aZ).toLinearMap (QuantumInformation.ket (zmod2ToBool (2 * n) w)) =
      (if aZ ⬝ᵥ w = 0 then (1 : ℂ) else -1) •
        QuantumInformation.ket (zmod2ToBool (2 * n) w) := by
    rw [PauliOp.toLinearMap_ket, pauliZVec_phase, phaseFactor_zero, one_mul]
    have hx : (fun k ↦ xor (zmod2ToBool (2 * n) w k) ((pauliZVec aZ).xVec k)) =
        zmod2ToBool (2 * n) w := by ext k; simp [pauliZVec_xVec]
    have hcard : (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin (2 * n) ↦
        (pauliZVec aZ).zVec k && zmod2ToBool (2 * n) w k).card =
        if aZ ⬝ᵥ w = 0 then (1 : ℂ) else -1 := by
      simp_rw [pauliZVec_zVec]
      rw [negOne_pow_card_filter_eq_prod]; exact prod_negOne_zmod2ToBool (2 * n) aZ w
    rw [hx, hcard]
  have hx : (pauliXVec eX).toLinearMap (QuantumInformation.ket (zmod2ToBool (2 * n) w)) =
      QuantumInformation.ket (zmod2ToBool (2 * n) (w + eX)) := by
    rw [PauliOp.toLinearMap_ket, pauliXVec_phase, phaseFactor_zero, one_mul]
    have h0 : (Finset.univ.filter fun k : Fin (2 * n) ↦
        (pauliXVec eX).zVec k && zmod2ToBool (2 * n) w k).card = 0 := by simp [pauliXVec_zVec]
    have hxv : (fun k ↦ xor (zmod2ToBool (2 * n) w k) ((pauliXVec eX).xVec k)) =
        zmod2ToBool (2 * n) (w + eX) := by
      ext k; exact (congrFun (zmod2ToBool_add w eX) k).symm
    rw [h0, pow_zero, one_smul, hxv]
  rw [hz, map_smul, hx]

private lemma stage2Ancilla_apply_of_mem {n : ℕ} (C' : CSSCode (2 * n))
    {eX aZ v : Fin (2 * n) → ZMod 2} (hv : v - C'.shift - eX ∈ C'.C₁) :
    (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec aZ).toLinearMap) (logicalAllPlus C')).ofLp
        (zmod2ToBool (2 * n) v) =
      ((Real.sqrt (Nat.card C'.C₁ : ℝ) : ℝ)⁻¹ : ℂ) *
        (if aZ ⬝ᵥ (v - eX) = 0 then (1 : ℂ) else -1) := by
  rw [logicalAllPlus_def, LinearMap.comp_apply, map_smul, map_smul, map_sum, map_sum,
    PiLp.smul_apply, qubitSpace_sum_apply, smul_eq_mul]
  let x₀ : C'.C₁ := ⟨v - C'.shift - eX, hv⟩
  rw [Finset.sum_eq_single x₀]
  · have heq : C'.shift + x₀.1 + eX = v := by dsimp [x₀]; abel
    have heq2 : C'.shift + x₀.1 = v - eX := by dsimp [x₀]; abel
    rw [stage2Ancilla_ket_actions, PiLp.smul_apply, smul_eq_mul, heq, heq2,
      QuantumInformation.ket_apply, ite_eq_left rfl, mul_one]
  · intro x _ hx0
    have hne : zmod2ToBool (2 * n) v ≠ zmod2ToBool (2 * n) (C'.shift + x.1 + eX) := by
      intro heq; apply hx0
      have hinj := (zmod2ToBool (2 * n)).injective heq.symm
      exact Subtype.ext (by dsimp [x₀]; rw [← hinj]; abel)
    rw [stage2Ancilla_ket_actions, PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply,
      ite_eq_right hne, mul_zero]
  · intro hbad; exact absurd (Finset.mem_univ x₀) hbad

private lemma stage2Ancilla_apply_of_notMem {n : ℕ} (C' : CSSCode (2 * n))
    {eX aZ v : Fin (2 * n) → ZMod 2} (hv : v - C'.shift - eX ∉ C'.C₁) :
    (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec aZ).toLinearMap) (logicalAllPlus C')).ofLp
        (zmod2ToBool (2 * n) v) = 0 := by
  rw [logicalAllPlus_def, LinearMap.comp_apply, map_smul, map_smul, map_sum, map_sum,
    PiLp.smul_apply, qubitSpace_sum_apply, smul_eq_mul]
  have hsum0 : (∑ x : C'.C₁, ((pauliXVec eX).toLinearMap ((pauliZVec aZ).toLinearMap
      (QuantumInformation.ket (zmod2ToBool (2 * n) (C'.shift + x.1))))).ofLp
      (zmod2ToBool (2 * n) v)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      have hne : zmod2ToBool (2 * n) v ≠ zmod2ToBool (2 * n) (C'.shift + x.1 + eX) := by
        intro heq; apply hv
        have hinj := (zmod2ToBool (2 * n)).injective heq
        have hx_eq : v - C'.shift - eX = x.1 := by rw [hinj]; abel
        rw [hx_eq]; exact x.2
      rw [stage2Ancilla_ket_actions, PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply,
        ite_eq_right hne, mul_zero]
  rw [hsum0, mul_zero]

/-- Exact Stage 2 outcome-slice formula (`block2OutcomeSlice`): for any
`ψ ∈ C'.toStabilizerCode.codespace` with `C'.shift = oddBitVec n`, the post-measurement block-1
state for $Z$-basis outcome `v` vanishes unless `v - C'.shift - eX ∈ C'.C₁`, leaving the data state
`(pauliXVec eX * pauliZVec eZ) ψ` undisturbed and giving the exact $Z$-stabilizer syndrome
`b ⬝ᵥ v = b ⬝ᵥ eX` for phase `+1` and `1 + b ⬝ᵥ v = b ⬝ᵥ eX` for phase `-1` (`b ∈ C'.C₁^⊥`). -/
theorem steaneStage2_slice_sound {n : ℕ} {C' : CSSCode (2 * n)}
    (hshift : C'.shift = oddBitVec n) {ψ : QuantumInformation.QubitSpace (2 * n)}
    (hψ : ψ ∈ C'.toStabilizerCode.codespace) (eX eZ v : Fin (2 * n) → ZMod 2) :
    ((v - C'.shift - eX ∈ C'.C₁) →
      block2OutcomeSlice (steaneStage2Circuit C'
          (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ))
          (zmod2ToBool (2 * n) v) =
        ((Real.sqrt (Nat.card C'.C₁ : ℝ) : ℝ)⁻¹ : ℂ) •
          (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ)) ∧
    ((v - C'.shift - eX ∉ C'.C₁) →
      block2OutcomeSlice (steaneStage2Circuit C'
          (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ))
          (zmod2ToBool (2 * n) v) = 0) := by
  have hst := steaneStage2_error_action hshift hψ eX eZ 0 0
  have hx0 : pauliXVec (0 : Fin (2 * n) → ZMod 2) = 1 := pauliXVec_zero (2 * n)
  have hz0 : pauliZVec (0 : Fin (2 * n) → ZMod 2) = 1 := pauliZVec_zero (2 * n)
  rw [hx0, hz0, map_one, zero_dotProduct, ite_eq_left rfl, one_smul] at hst
  have hst' : steaneStage2Circuit C'
      (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ) =
      tensorBlocks (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ)
        ((pauliXVec eX).toLinearMap (logicalAllPlus C')) := by
    simpa [steaneStage2Circuit] using hst
  rw [hst', block2OutcomeSlice_tensorBlocks]
  refine ⟨fun hv ↦ ?_, fun hnv ↦ ?_⟩
  · have hanc := stage2Ancilla_apply_of_mem C' (aZ := 0) hv
    rw [LinearMap.comp_apply, pauliZVec_zero, map_one] at hanc
    change ((pauliXVec eX).toLinearMap (logicalAllPlus C')).ofLp (zmod2ToBool (2 * n) v) =
      ((Real.sqrt (Nat.card C'.C₁ : ℝ) : ℝ)⁻¹ : ℂ) *
        (if (0 : Fin (2 * n) → ZMod 2) ⬝ᵥ (v - eX) = 0 then (1 : ℂ) else -1) at hanc
    simp only [zero_dotProduct, ↓reduceIte, mul_one] at hanc
    rw [hanc]
  · have hanc := stage2Ancilla_apply_of_notMem C' (aZ := 0) hnv
    rw [LinearMap.comp_apply, pauliZVec_zero, map_one] at hanc
    change ((pauliXVec eX).toLinearMap (logicalAllPlus C')).ofLp (zmod2ToBool (2 * n) v) = 0
      at hanc
    rw [hanc, zero_smul]

/-- Phase-compensation identity for Stage 2 $Z$-basis outcomes `v` with `v - C'.shift - eX ∈ C'.C₁`:
for every $b \in C_1'^\perp$, the extracted syndrome bit is `b ⬝ᵥ v = b ⬝ᵥ eX` when the
stabilizer `shiftedPauliZVec C'.shift b` has phase `+1` (`b ⬝ᵥ C'.shift = 0`) and
`1 + b ⬝ᵥ v = b ⬝ᵥ eX` when it has phase `-1` (`b ⬝ᵥ C'.shift = 1`). -/
theorem steaneStage2_syndrome_of_mem {n : ℕ} (C' : CSSCode (2 * n))
    {eX v : Fin (2 * n) → ZMod 2} (hv : v - C'.shift - eX ∈ C'.C₁)
    {b : Fin (2 * n) → ZMod 2} (hb : b ∈ Submodule.euclideanDual C'.C₁) :
    (b ⬝ᵥ C'.shift = 0 → b ⬝ᵥ v = b ⬝ᵥ eX) ∧
      (b ⬝ᵥ C'.shift = 1 → 1 + b ⬝ᵥ v = b ⬝ᵥ eX) := by
  have horth : b ⬝ᵥ (v - C'.shift - eX) = 0 := Submodule.mem_euclideanDual'.mp hb _ hv
  rw [dotProduct_sub, dotProduct_sub] at horth
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [h0] at horth
    rcases zmod2_cases (b ⬝ᵥ v) with hv0 | hv0 <;> rcases zmod2_cases (b ⬝ᵥ eX) with he0 | he0 <;>
      rw [hv0, he0] at horth ⊢ <;> revert horth <;> decide
  · rw [h1] at horth
    rcases zmod2_cases (b ⬝ᵥ v) with hv0 | hv0 <;> rcases zmod2_cases (b ⬝ᵥ eX) with he0 | he0 <;>
      rw [hv0, he0] at horth ⊢ <;> revert horth <;> decide

/-- Omitting the target $\prod_{j=1}^n X_{2j}$ correction in Stage 2 (`steaneStage2NoCorrCircuit`)
shifts the $Z$-basis measurement outcome `w` by bitwise addition with `oddBitVec n`. -/
theorem steaneStage2_omit_correction_shift {n : ℕ} (C' : CSSCode (2 * n))
    (ψ : QuantumInformation.QubitSpace (2 * n)) (w : Fin (2 * n) → ZMod 2) :
    block2OutcomeSlice (steaneStage2NoCorrCircuit C' ψ) (zmod2ToBool (2 * n) w) =
      block2OutcomeSlice (steaneStage2Circuit C' ψ)
        (zmod2ToBool (2 * n) (w + oddBitVec n)) := by
  apply PiLp.ext; intro x
  simp only [block2OutcomeSlice, steaneStage2NoCorrCircuit, steaneStage2Circuit,
    logicalTransversalCNOT_def, LinearMap.comp_apply, evenTargetXCorrection_def,
    PauliOp.toLinearMap_apply]
  have h0 : (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
      (block2Pauli (2 * n) (pauliXVec (oddBitVec n))).zVec k &&
        xor (Fin.append x (zmod2ToBool (2 * n) (w + oddBitVec n)) k)
          ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec k)).card = 0 := by
    rw [Finset.card_filter, sum_fin_two_block]; simp [pauliXVec_zVec]
  have hp : (block2Pauli (2 * n) (pauliXVec (oddBitVec n))).phase = 0 := by
    rw [block2Pauli_phase, pauliXVec_phase]
  have harg : (fun k : Fin (2 * n + 2 * n) ↦
      xor (Fin.append x (zmod2ToBool (2 * n) (w + oddBitVec n)) k)
        ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec k)) =
      Fin.append x (zmod2ToBool (2 * n) w) := by
    refine funext_fin_add (fun i ↦ by simp) fun i ↦ ?_
    simp only [append_block2Idx, block2Pauli_xVec, pauliXVec_xVec]
    have hadd := congrFun (zmod2ToBool_add (w + oddBitVec n) (oddBitVec n)) i
    have hsimp : w + oddBitVec n + oddBitVec n = w := by
      rw [add_assoc, oddBitVec_add_self, add_zero]
    rw [hsimp] at hadd; exact hadd.symm
  rw [h0, hp, phaseFactor_zero, pow_zero, one_mul, one_mul, harg]

/-- Collective coherent (CC) noise immunity of both stages of the modified Steane circuit on
`dualRailCSS C`: for every `ψ ∈ (dualRailCSS C).toStabilizerCode.codespace` and every `θ : ℝ`,
the input states and the post-CNOT states of both Stage 1 and Stage 2 lie in
`QuantumInformation.fixedWeightSubspace (2 * n + 2 * n) (2 * n)` and are fixed identically by
`ccErrorOp (2 * n + 2 * n) θ`. -/
theorem steaneStages_cc_immune {n : ℕ} (C : CSSCode n) (hshift : C.shift = 0)
    {ψ : QuantumInformation.QubitSpace (2 * n)}
    (hψ : ψ ∈ (dualRailCSS C).toStabilizerCode.codespace) (θ : ℝ) :
    ccErrorOp (2 * n + 2 * n) θ (tensorBlocks (logicalAllZero (dualRailCSS C)) ψ) =
        tensorBlocks (logicalAllZero (dualRailCSS C)) ψ ∧
      ccErrorOp (2 * n + 2 * n) θ (steaneStage1Circuit (dualRailCSS C) ψ) =
        steaneStage1Circuit (dualRailCSS C) ψ ∧
      ccErrorOp (2 * n + 2 * n) θ (tensorBlocks ψ (logicalAllPlus (dualRailCSS C))) =
        tensorBlocks ψ (logicalAllPlus (dualRailCSS C)) ∧
      ccErrorOp (2 * n + 2 * n) θ (steaneStage2Circuit (dualRailCSS C) ψ) =
        steaneStage2Circuit (dualRailCSS C) ψ := by
  have h1 : tensorBlocks (logicalAllZero (dualRailCSS C)) ψ ∈
      QuantumInformation.fixedWeightSubspace (2 * n + 2 * n) (2 * n) := by
    rw [QuantumInformation.mem_fixedWeightSubspace_iff]; intro y hy
    rw [tensorBlocks_apply]
    by_contra hnz
    have hce1 := (QuantumInformation.mem_fixedWeightSubspace_iff (2 * n) n _).mp
      (ccErrorOp_logicalAncillas_dualRailCSS C θ).1
    have hce2 := (QuantumInformation.mem_fixedWeightSubspace_iff (2 * n) n ψ).mp
      (isCECSSCode_dualRailCSS C hψ)
    have hw1 : QuantumInformation.qubitBitWeight (splitBlock1 y) = n := by
      by_contra hne; exact hnz (by rw [hce1 _ hne, zero_mul])
    have hw2 : QuantumInformation.qubitBitWeight (splitBlock2 y) = n := by
      by_contra hne; exact hnz (by rw [hce2 _ hne, mul_zero])
    apply hy
    rw [QuantumInformation.qubitBitWeight_def, Finset.card_filter, sum_fin_two_block,
      ← Finset.card_filter, ← Finset.card_filter, ← QuantumInformation.qubitBitWeight_def,
      ← QuantumInformation.qubitBitWeight_def, ← splitBlock1_def, ← splitBlock2_def, hw1, hw2,
      two_mul]
  have h2 : tensorBlocks ψ (logicalAllPlus (dualRailCSS C)) ∈
      QuantumInformation.fixedWeightSubspace (2 * n + 2 * n) (2 * n) := by
    rw [QuantumInformation.mem_fixedWeightSubspace_iff]; intro y hy
    rw [tensorBlocks_apply]
    by_contra hnz
    have hce1 := (QuantumInformation.mem_fixedWeightSubspace_iff (2 * n) n ψ).mp
      (isCECSSCode_dualRailCSS C hψ)
    have hce2 := (QuantumInformation.mem_fixedWeightSubspace_iff (2 * n) n _).mp
      (ccErrorOp_logicalAncillas_dualRailCSS C θ).2.1
    have hw1 : QuantumInformation.qubitBitWeight (splitBlock1 y) = n := by
      by_contra hne; exact hnz (by rw [hce1 _ hne, zero_mul])
    have hw2 : QuantumInformation.qubitBitWeight (splitBlock2 y) = n := by
      by_contra hne; exact hnz (by rw [hce2 _ hne, mul_zero])
    apply hy
    rw [QuantumInformation.qubitBitWeight_def, Finset.card_filter, sum_fin_two_block,
      ← Finset.card_filter, ← Finset.card_filter, ← QuantumInformation.qubitBitWeight_def,
      ← QuantumInformation.qubitBitWeight_def, ← splitBlock1_def, ← splitBlock2_def, hw1, hw2,
      two_mul]
  have hc1 := ccErrorOp_eq_smul_of_mem_fixedWeightSubspace θ h1
  have hc2 := ccErrorOp_eq_smul_of_mem_fixedWeightSubspace θ h2
  have h0 : (((2 * n + 2 * n : ℕ) : ℤ) - 2 * ((2 * n : ℕ) : ℤ) : ℂ) = 0 := by
    push_cast; ring
  rw [h0, mul_zero, Complex.exp_zero, one_smul] at hc1 hc2
  have hs := dualRailCSS_shift_eq_oddBitVec hshift
  rw [steaneStage1Circuit_codespace_eq hs hψ, steaneStage2Circuit_codespace_eq hs hψ]
  exact ⟨hc1, hc1, hc2, hc2⟩

/-- Theorem 10 (`\label{thm-10}`, Fig. 4 `\label{fig:Steane_SE}`, Appendix A.5):
on any dual-rail concatenated CE CSS code `dualRailCSS C` (`C.shift = 0`), the modified Steane
circuit satisfies (1) alternating $CX / C_0 X$ realization, (2) CC noise immunity of both
ancillas and both stages, (3) exact Stage 1 $X$-basis and Stage 2 $Z$-basis syndrome extraction
(with $1 + \mathbf{b} \cdot \mathbf{m}_Z$ compensation for $-1$-phase $Z$-stabilizers and
`oddBitVec n` outcome shift when omitting the second correction), and (4) bitwise single-pair
fault weight $\le 1$ on each block. -/
theorem modifiedSteaneSE_theorem10 {n : ℕ} (C : CSSCode n) (hshift : C.shift = 0)
    {ψ : QuantumInformation.QubitSpace (2 * n)}
    (hψ : ψ ∈ (dualRailCSS C).toStabilizerCode.codespace) (θ : ℝ) :
    (logicalTransversalCNOT n =
      ((List.finRange n).map fun j ↦
        cnotOp (block1Idx (evenIdx j)) (block2Idx (evenIdx j)) ∘ₗ
          c0notOp (block1Idx (oddIdx j)) (block2Idx (oddIdx j))).foldr (· ∘ₗ ·) LinearMap.id) ∧
      (ccErrorOp (2 * n) θ (logicalAllZero (dualRailCSS C)) = logicalAllZero (dualRailCSS C) ∧
        ccErrorOp (2 * n) θ (logicalAllPlus (dualRailCSS C)) = logicalAllPlus (dualRailCSS C) ∧
        ccErrorOp (2 * n + 2 * n) θ (steaneStage1Circuit (dualRailCSS C) ψ) =
          steaneStage1Circuit (dualRailCSS C) ψ ∧
        ccErrorOp (2 * n + 2 * n) θ (steaneStage2Circuit (dualRailCSS C) ψ) =
          steaneStage2Circuit (dualRailCSS C) ψ) ∧
      (∀ eX eZ v,
        ((∀ a ∈ (dualRailCSS C).C₂, a ⬝ᵥ v = a ⬝ᵥ eZ) →
          block1OutcomeSlice (steaneStage1PostHadamard (dualRailCSS C)
              (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ))
              (zmod2ToBool (2 * n) v) =
            ((((Real.sqrt (Nat.card (dualRailCSS C).C₂ : ℝ) : ℝ) / ((2 : ℝ) ^ n) : ℝ) : ℂ) *
              (if eZ ⬝ᵥ oddBitVec n + (eZ + v) ⬝ᵥ (dualRailCSS C).shift = 0
                then (1 : ℂ) else -1)) •
              (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ)) ∧
        ((¬ ∀ a ∈ (dualRailCSS C).C₂, a ⬝ᵥ v = a ⬝ᵥ eZ) →
          block1OutcomeSlice (steaneStage1PostHadamard (dualRailCSS C)
              (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ))
              (zmod2ToBool (2 * n) v) = 0)) ∧
      (∀ eX eZ v,
        ((v - (dualRailCSS C).shift - eX ∈ (dualRailCSS C).C₁) →
          block2OutcomeSlice (steaneStage2Circuit (dualRailCSS C)
              (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ))
              (zmod2ToBool (2 * n) v) =
            ((Real.sqrt (Nat.card (dualRailCSS C).C₁ : ℝ) : ℝ)⁻¹ : ℂ) •
              (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ)) ∧
        ((v - (dualRailCSS C).shift - eX ∉ (dualRailCSS C).C₁) →
          block2OutcomeSlice (steaneStage2Circuit (dualRailCSS C)
              (((pauliXVec eX).toLinearMap ∘ₗ (pauliZVec eZ).toLinearMap) ψ))
              (zmod2ToBool (2 * n) v) = 0)) ∧
      (∀ w, block2OutcomeSlice (steaneStage2NoCorrCircuit (dualRailCSS C) ψ)
            (zmod2ToBool (2 * n) w) =
          block2OutcomeSlice (steaneStage2Circuit (dualRailCSS C) ψ)
            (zmod2ToBool (2 * n) (w + oddBitVec n))) ∧
      (∀ (E : PauliOp (2 * n + 2 * n)) (i : Fin (2 * n)),
        (∀ k : Fin (2 * n + 2 * n), (E.xVec k || E.zVec k) = true →
          k = block1Idx i ∨ k = block2Idx i) →
        (block1SlicePauli E).weight ≤ 1 ∧ (block2SlicePauli E).weight ≤ 1) := by
  have hs := dualRailCSS_shift_eq_oddBitVec hshift
  have hccA := (ccErrorOp_logicalAncillas_dualRailCSS C θ).2.2
  have hccS := steaneStages_cc_immune C hshift hψ θ
  exact ⟨logicalTransversalCNOT_eq_alternating n, ⟨hccA.1, hccA.2, hccS.2.1, hccS.2.2.2⟩,
    fun eX eZ v ↦ steaneStage1_slice_sound hs hψ eX eZ v,
    fun eX eZ v ↦ steaneStage2_slice_sound hs hψ eX eZ v,
    fun w ↦ steaneStage2_omit_correction_shift (dualRailCSS C) ψ w,
    fun E i hsupp ↦ bitwise_transversal_fault_weight_le_one E i hsupp⟩

end StageOneAndStageTwo

end Papers.arxiv_2507_10395
