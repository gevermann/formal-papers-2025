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
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Constant-Excitation Cat States and Modified Shor Extraction Circuit

Formalization of standard and constant-excitation (CE) cat states, the joint data-ancilla Hilbert
space embedding, and the pre-measurement extraction circuits for modified Shor syndrome extraction:

1. Standard cat states `catState` and $w$-CE cat states `ceCatState`, unit
   normalization for $1 \le m$ and $1 \le w$, $w$-CE membership and immunity to collective
   coherent noise `ccErrorOp`, and preparation via $(I \otimes X)^{\otimes w}$.
2. Joint $(n + 2w)$-qubit data-ancilla embedding `tensorDataAnc`, single-site unsigned Paulis,
   controlled and zero-controlled single-qubit Pauli gates, Algorithm 1, and the Fig. 2 / Fig. 3
   alternating
   identity.

## Main declarations

- `catState`, `isNormalizedState_catState`, `pauliProd_pauliX_catState`,
  `pauliZ_mul_pauliZ_catState`: standard $m$-qubit cat states and their stabilizers.
- `altBitPattern`, `qubitBitWeight_altBitPattern`, `ceCatState`, `isNormalizedState_ceCatState`,
  `ceCatState_mem_fixedWeightSubspace`, `ccErrorOp_ceCatState`, `oddPauliXProd_catState`: $w$-CE
  cat states, normalization, fixed-weight subspace membership, collective coherent noise immunity,
  and $(I \otimes X)^{\otimes w}$ preparation.
- `dataIdx`, `ancIdx`, `tensorDataAnc`, `inner_tensorDataAnc`, `norm_tensorDataAnc`,
  `tensorDataAnc_mem_fixedWeightSubspace`: joint data-ancilla Hilbert space embedding,
  inner-product/norm multiplicativity, and fixed-weight subspace preservation.
- `singleSitePauli`, `supportPauliProd`, `signedSupportPauli`, `controlledSinglePauli`,
  `zeroControlledSinglePauli`, `modifiedShorUnitary`, `fig3ExtractionLayer`,
  `modifiedShorUnitary_eq_fig3ExtractionLayer`: weight-$2w$ stabilizer representation, extraction
  gates, and alternating circuit identity.

## Source correspondence

- `arXiv:2507.10395v2`, Section V.B (Shor syndrome extraction, Algorithm 1
  `\label{alg:modified_shor}`).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

section CatStatesSection

/-- Equivalence splitting `Fin (2 * w)` into odd (`Fin w`) and even (`Fin w`) indices. -/
@[expose] def evenOddEquiv (w : ℕ) : Fin w ⊕ Fin w ≃ Fin (2 * w) where
  toFun := Sum.elim (fun j ↦ ⟨2 * j.1 + 1, by omega⟩) (fun j ↦ ⟨2 * j.1, by omega⟩)
  invFun k := if Even k.1 then Sum.inr ⟨k.1 / 2, by omega⟩ else Sum.inl ⟨k.1 / 2, by omega⟩
  left_inv := by
    rintro (j | j)
    · simp only [Sum.elim_inl, Nat.not_even_two_mul_add_one, ↓reduceIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · simp only [Sum.elim_inr, even_two, Even.mul_right, ↓reduceIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv k := by
    rcases Nat.even_or_odd k.1 with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hk : Even k.1 := ⟨a, ha⟩; simp [hk, Fin.ext_iff]; omega
    · have hk : ¬ Even k.1 := Nat.not_even_iff_odd.mpr ⟨a, ha⟩; simp [hk, Fin.ext_iff]; omega

@[simp] lemma evenOddEquiv_apply_inl {w : ℕ} (j : Fin w) :
    evenOddEquiv w (Sum.inl j) = ⟨2 * j.1 + 1, by omega⟩ := rfl

@[simp] lemma evenOddEquiv_apply_inr {w : ℕ} (j : Fin w) :
    evenOddEquiv w (Sum.inr j) = ⟨2 * j.1, by omega⟩ := rfl

/-- Ordered product of a `Fin k`-indexed family of $n$-qubit Pauli operators. -/
@[expose] def pauliProd {n : ℕ} : {k : ℕ} → (Fin k → PauliOp n) → PauliOp n
  | 0, _ => 1
  | _ + 1, f => f 0 * pauliProd (fun j ↦ f j.succ)

@[simp] lemma pauliProd_zero {n : ℕ} (f : Fin 0 → PauliOp n) : pauliProd f = 1 := by rfl
lemma pauliProd_succ {n k : ℕ} (f : Fin (k + 1) → PauliOp n) :
    pauliProd f = f 0 * pauliProd (fun j ↦ f j.succ) := by rfl

/-- Standard $m$-qubit cat state
$\frac{1}{\sqrt{2}}(\ket{0}^{\otimes m} + \ket{1}^{\otimes m})$. -/
noncomputable def catState (m : ℕ) : QuantumInformation.QubitSpace m :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
    (QuantumInformation.ket (fun _ ↦ false) + QuantumInformation.ket (fun _ ↦ true))

lemma catState_def (m : ℕ) :
    catState m = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
      (QuantumInformation.ket (fun _ ↦ false) + QuantumInformation.ket (fun _ ↦ true)) := by
  rfl

private lemma norm_inv_sqrt_two_mul_add_ket {n : ℕ} {u v : Fin n → Bool} (huv : u ≠ v) :
    ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
      (QuantumInformation.ket u + QuantumInformation.ket v)‖ = 1 := by
  have hsq : ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
      (QuantumInformation.ket u + QuantumInformation.ket v)‖ ^ 2 = 1 := by
    rw [norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num),
      @norm_add_sq ℂ, QuantumInformation.norm_ket, QuantumInformation.norm_ket,
      QuantumInformation.inner_ket_of_ne huv]
    norm_num
  nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
    (QuantumInformation.ket u + QuantumInformation.ket v))]

/-- Any standard cat state $\ket{\mathrm{cat}(m)}$ with $1 \le m$ is normalized. -/
theorem isNormalizedState_catState {m : ℕ} (hm : 1 ≤ m) :
    QuantumInformation.IsNormalizedState (catState m) := by
  rw [QuantumInformation.isNormalizedState_iff, catState_def]
  exact norm_inv_sqrt_two_mul_add_ket fun h ↦ by simpa using congrFun h ⟨0, hm⟩

/-- Alternating $2w$-bit Boolean pattern (`01...01` for `false`, `10...10` for `true`). -/
@[expose] def altBitPattern (b : Bool) {w : ℕ} (k : Fin (2 * w)) : Bool :=
  if Even k.1 then b else !b

lemma altBitPattern_def (b : Bool) {w : ℕ} (k : Fin (2 * w)) :
    altBitPattern b k = if Even k.1 then b else !b := rfl

@[simp] lemma altBitPattern_even (b : Bool) (w : ℕ) (j : Fin w) :
    altBitPattern b (w := w) ⟨2 * j.1, by omega⟩ = b := by simp [altBitPattern]

@[simp] lemma altBitPattern_odd (b : Bool) (w : ℕ) (j : Fin w) :
    altBitPattern b (w := w) ⟨2 * j.1 + 1, by omega⟩ = !b := by simp [altBitPattern]

/-- Every alternating bit pattern `altBitPattern b` of length $2w$ has Hamming weight $w$. -/
theorem qubitBitWeight_altBitPattern (b : Bool) (w : ℕ) :
    QuantumInformation.qubitBitWeight (altBitPattern b (w := w)) = w := by
  rw [QuantumInformation.qubitBitWeight_def, Finset.card_filter,
    ← Fintype.sum_equiv (evenOddEquiv w) _
      (fun k ↦ if altBitPattern b (w := w) k = true then 1 else 0) (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  cases b <;> simp [evenOddEquiv, altBitPattern]

/-- Constant-excitation $w$-CE cat state
$\frac{1}{\sqrt{2}}(\ket{01}^{\otimes w} + \ket{10}^{\otimes w})$ on $2w$ qubits. -/
noncomputable def ceCatState (w : ℕ) : QuantumInformation.QubitSpace (2 * w) :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
    (QuantumInformation.ket (altBitPattern false) + QuantumInformation.ket (altBitPattern true))

lemma ceCatState_def (w : ℕ) :
    ceCatState w = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
      (QuantumInformation.ket (altBitPattern false) +
        QuantumInformation.ket (altBitPattern true)) := by rfl

/-- Any $w$-CE cat state with $1 \le w$ is normalized. -/
theorem isNormalizedState_ceCatState {w : ℕ} (hw : 1 ≤ w) :
    QuantumInformation.IsNormalizedState (ceCatState w) := by
  rw [QuantumInformation.isNormalizedState_iff, ceCatState_def]
  exact norm_inv_sqrt_two_mul_add_ket fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩; simp [altBitPattern] at h0

/-- Every $w$-CE cat state lies in the constant-excitation subspace
`QuantumInformation.fixedWeightSubspace (2 * w) w`. -/
theorem ceCatState_mem_fixedWeightSubspace (w : ℕ) :
    ceCatState w ∈ QuantumInformation.fixedWeightSubspace (2 * w) w := by
  rw [QuantumInformation.mem_fixedWeightSubspace_iff]
  intro x hx
  have hneF : x ≠ altBitPattern false :=
    fun h ↦ hx (h ▸ qubitBitWeight_altBitPattern false w)
  have hneT : x ≠ altBitPattern true :=
    fun h ↦ hx (h ▸ qubitBitWeight_altBitPattern true w)
  simp [ceCatState_def, hneF, hneT]

/-- Every $w$-CE cat state is invariant under collective coherent rotation
`ccErrorOp (2 * w) θ`. -/
theorem ccErrorOp_ceCatState (w : ℕ) (θ : ℝ) :
    ccErrorOp (2 * w) θ (ceCatState w) = ceCatState w := by
  have h := ccErrorOp_eq_smul_of_mem_fixedWeightSubspace (n := 2 * w) (w := w) θ
    (ceCatState_mem_fixedWeightSubspace w)
  have h0 : (((2 * w : ℕ) : ℤ) - 2 * (w : ℤ) : ℂ) = 0 := by push_cast; ring
  rw [h, h0]; simp

/-- Unsigned single-qubit Pauli operator at qubit `i` determined by `(px, pz)`. -/
def singleSitePauli {n : ℕ} (i : Fin n) (px pz : Bool) : PauliOp n :=
  unsignedPauli (fun j ↦ decide (j = i) && px) (fun j ↦ decide (j = i) && pz)

private lemma singleSitePauli_def {n : ℕ} (i : Fin n) (px pz : Bool) :
    singleSitePauli i px pz =
      { phase := ((Finset.univ.filter fun j : Fin n ↦
          (decide (j = i) && px) && (decide (j = i) && pz)).card : ZMod 4)
        xVec := fun j ↦ decide (j = i) && px
        zVec := fun j ↦ decide (j = i) && pz } := rfl

@[simp] lemma singleSitePauli_mul_self {n : ℕ} (i : Fin n) (px pz : Bool) :
    singleSitePauli i px pz * singleSitePauli i px pz = 1 := by exact unsignedPauli_mul_self _ _

@[simp] lemma singleSitePauli_phase {n : ℕ} (i : Fin n) (px pz : Bool) :
    (singleSitePauli i px pz).phase = if px && pz then 1 else 0 := by
  rw [singleSitePauli_def]; cases px <;> cases pz <;> simp [Finset.filter_eq']

@[simp] lemma singleSitePauli_xVec {n : ℕ} (i : Fin n) (px pz : Bool) (j : Fin n) :
    (singleSitePauli i px pz).xVec j = (decide (j = i) && px) := by rfl

@[simp] lemma singleSitePauli_zVec {n : ℕ} (i : Fin n) (px pz : Bool) (j : Fin n) :
    (singleSitePauli i px pz).zVec j = (decide (j = i) && pz) := by rfl

@[simp] lemma singleSitePauli_false_false {n : ℕ} (i : Fin n) :
    singleSitePauli i false false = 1 := by ext <;> simp
@[simp] lemma singleSitePauli_true_false {n : ℕ} (i : Fin n) :
    singleSitePauli i true false = pauliX i := by ext <;> simp
@[simp] lemma singleSitePauli_false_true {n : ℕ} (i : Fin n) :
    singleSitePauli i false true = pauliZ i := by ext <;> simp
@[simp] lemma singleSitePauli_true_true {n : ℕ} (i : Fin n) :
    singleSitePauli i true true = pauliY i := by ext <;> simp

lemma singleSitePauli_toLinearMap_apply {n : ℕ} (t : Fin n) (px pz : Bool)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    ((singleSitePauli t px pz).toLinearMap ψ).ofLp y =
      (if px && pz then Complex.I else 1) * (if pz && xor (y t) px then (-1 : ℂ) else 1) *
        ψ.ofLp (if px then QuantumInformation.bitFlip t y else y) := by
  rw [PauliOp.toLinearMap_apply, singleSitePauli_phase]
  have hf : (Finset.univ.filter fun j : Fin n ↦
      (singleSitePauli t px pz).zVec j && xor (y j) ((singleSitePauli t px pz).xVec j)).card =
      if pz && xor (y t) px then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_eq_single t] <;> simp_all
  have hx : (fun j : Fin n ↦ xor (y j) ((singleSitePauli t px pz).xVec j)) =
      if px then QuantumInformation.bitFlip t y else y := by
    ext j; by_cases hj : j = t <;> cases px <;>
      simp [hj, QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne]
  rw [hf, hx]; cases px <;> cases pz <;> split_ifs <;> simp

lemma singleSitePauli_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (px₁ pz₁ px₂ pz₂ : Bool) :
    Commute (singleSitePauli i px₁ pz₁) (singleSitePauli j px₂ pz₂) := by
  rw [PauliOp.commute_iff]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i <;> simp [hki, hij]

lemma commute_pauliProd_of_forall {n k : ℕ} (g : PauliOp n) (f : Fin k → PauliOp n)
    (h : ∀ j, Commute g (f j)) : Commute g (pauliProd f) := by
  induction k with
  | zero => simp [pauliProd]
  | succ k ih => exact (h 0).mul_right (ih _ fun j ↦ h j.succ)

private lemma pauliProd_site_props {n k : ℕ} (q : Fin k ↪ Fin n) (px pz : Fin k → Bool) :
    (pauliProd fun j ↦ singleSitePauli (q j) (px j) (pz j)) =
      { phase := ((Finset.univ.filter fun j : Fin k ↦ px j && pz j).card : ZMod 4)
        xVec := fun i ↦ decide (∃ j : Fin k, q j = i ∧ px j = true)
        zVec := fun i ↦ decide (∃ j : Fin k, q j = i ∧ pz j = true) } ∧
    (pauliProd fun j ↦ singleSitePauli (q j) (px j) (pz j)) *
      (pauliProd fun j ↦ singleSitePauli (q j) (px j) (pz j)) = 1 := by
  induction k with
  | zero => exact ⟨by ext <;> simp [pauliProd], by simp [pauliProd]⟩
  | succ k ih =>
    let q' : Fin k ↪ Fin n :=
      ⟨fun j ↦ q j.succ, fun _ _ h ↦ Fin.succ_injective _ (q.injective h)⟩
    obtain ⟨hih, hsq⟩ := ih q' (fun j ↦ px j.succ) (fun j ↦ pz j.succ)
    have hq0 : ∀ j : Fin k, q' j ≠ q 0 := fun j h ↦ Fin.succ_ne_zero j (q.injective h)
    have hcomm := commute_pauliProd_of_forall (singleSitePauli (q 0) (px 0) (pz 0)) _ fun j ↦
      singleSitePauli_comm (hq0 j).symm (px 0) (pz 0) (px j.succ) (pz j.succ)
    have hrest : (pauliProd fun j : Fin k ↦
        singleSitePauli (q j.succ) (px j.succ) (pz j.succ)) =
        pauliProd fun j : Fin k ↦ singleSitePauli (q' j) (px j.succ) (pz j.succ) := rfl
    refine ⟨?_, ?_⟩
    · rw [pauliProd_succ, hrest, hih]
      have hf0 : (Finset.univ.filter fun i : Fin n ↦ (decide (i = q 0) && pz 0) &&
            decide (∃ j : Fin k, q' j = i ∧ px j.succ = true)).card = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ ?_)
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_exists]
        rintro ⟨rfl, _⟩ j hj _; exact hq0 j hj
      ext i
      · simp only [mul_phase, singleSitePauli_phase, singleSitePauli_zVec, hf0, Nat.cast_zero,
          mul_zero, add_zero, Finset.card_filter, Fin.sum_univ_succ, Nat.cast_sum, Nat.cast_add]
        split_ifs <;> simp
      · simp only [mul_xVec, Fin.exists_fin_succ]
        by_cases h0 : i = q 0
        · subst h0; have hn : ¬ ∃ j : Fin k, q' j = q 0 ∧ px j.succ = true :=
            fun ⟨j, hj, _⟩ ↦ hq0 j hj
          simp [q', hn]
        · have heq : (∃ j : Fin k, q' j = i ∧ px j.succ = true) ↔
              ∃ j : Fin k, q j.succ = i ∧ px j.succ = true := Iff.rfl
          simp [h0, Ne.symm h0, heq]
      · simp only [mul_zVec, Fin.exists_fin_succ]
        by_cases h0 : i = q 0
        · subst h0; have hn : ¬ ∃ j : Fin k, q' j = q 0 ∧ pz j.succ = true :=
            fun ⟨j, hj, _⟩ ↦ hq0 j hj
          simp [q', hn]
        · have heq : (∃ j : Fin k, q' j = i ∧ pz j.succ = true) ↔
              ∃ j : Fin k, q j.succ = i ∧ pz j.succ = true := Iff.rfl
          simp [h0, Ne.symm h0, heq]
    · rw [pauliProd_succ, hrest, mul_assoc, ← mul_assoc _ (singleSitePauli (q 0) (px 0) (pz 0)),
        hcomm.symm.eq, ← mul_assoc (singleSitePauli _ _ _), ← mul_assoc (singleSitePauli _ _ _),
        singleSitePauli_mul_self, one_mul, hsq]

/-- Any standard cat state $\ket{\mathrm{cat}(m)}$ is stabilized by $\prod_{j=0}^{m-1} X_j$. -/
theorem pauliProd_pauliX_catState (m : ℕ) :
    (pauliProd fun j : Fin m ↦ pauliX j).toLinearMap (catState m) = catState m := by
  have heq : (pauliProd fun j : Fin m ↦ pauliX j) =
      pauliProd fun j : Fin m ↦ singleSitePauli (Function.Embedding.refl (Fin m) j) true false :=
    congrArg pauliProd (funext fun j ↦ (singleSitePauli_true_false j).symm)
  have hprod : (pauliProd fun j : Fin m ↦ pauliX j) =
      { phase := 0, xVec := fun _ ↦ true, zVec := fun _ ↦ false } := by
    rw [heq, (pauliProd_site_props (Function.Embedding.refl (Fin m)) _ _).1]; ext i <;> simp
  rw [hprod, catState_def, map_smul, map_add, PauliOp.toLinearMap_ket, PauliOp.toLinearMap_ket]
  simp [add_comm]

/-- Any standard cat state $\ket{\mathrm{cat}(m)}$ is stabilized by $Z_i Z_j$. -/
theorem pauliZ_mul_pauliZ_catState {m : ℕ} (i j : Fin m) :
    (pauliZ i * pauliZ j).toLinearMap (catState m) = catState m := by
  simp [map_mul, mul_apply_eq_comp, catState_def, pauliZ_toLinearMap,
    QuantumInformation.pauliZOp_ket, QuantumInformation.bitSpin_false,
    QuantumInformation.bitSpin_true]

/-- Odd-index transversal bit-flip product $(I \otimes X)^{\otimes w}$ on $2w$ qubits. -/
def oddPauliXProd (w : ℕ) : PauliOp (2 * w) :=
  pauliProd fun j : Fin w ↦ pauliX ⟨2 * j.1 + 1, by omega⟩

/-- Applying $(I \otimes X)^{\otimes w}$ to the standard $2w$-qubit cat state prepares the
$w$-CE cat state $\ket{\mathrm{cat}^{\mathrm{CE}}(w)}$. -/
theorem oddPauliXProd_catState (w : ℕ) :
    (oddPauliXProd w).toLinearMap (catState (2 * w)) = ceCatState w := by
  let emb : Fin w ↪ Fin (2 * w) := ⟨fun j ↦ ⟨2 * j.1 + 1, by omega⟩, fun a b h ↦ by
    have hv : (2 * a.1 + 1 : ℕ) = 2 * b.1 + 1 := congrArg Fin.val h
    exact Fin.ext (by omega)⟩
  have hprod : oddPauliXProd w =
      { phase := 0, xVec := fun k ↦ !decide (Even k.1), zVec := fun _ ↦ false } := by
    have heq : oddPauliXProd w =
        pauliProd fun j : Fin w ↦ singleSitePauli (emb j) true false := by
      unfold oddPauliXProd; congr 1; funext j; rw [singleSitePauli_true_false]; rfl
    rw [heq, (pauliProd_site_props emb (fun _ ↦ true) (fun _ ↦ false)).1]
    ext k <;> [simp; skip; simp]
    rcases Nat.even_or_odd k.1 with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hk : Even k.1 := ⟨a, ha⟩
      simp only [hk, decide_true, Bool.not_true, decide_eq_false_iff_not, not_exists, not_and]
      intro j hj _
      have hv : 2 * j.1 + 1 = k.1 := congrArg Fin.val hj
      omega
    · have hk : ¬ Even k.1 := Nat.not_even_iff_odd.mpr ⟨a, ha⟩
      simp only [hk, decide_false, Bool.not_false, decide_eq_true_eq]
      have ha_lt : a < w := by have := k.isLt; omega
      refine ⟨⟨a, ha_lt⟩, Fin.ext ?_, trivial⟩
      change 2 * a + 1 = k.1; omega
  have hf : (fun j : Fin (2 * w) ↦ xor false (!decide (Even j.1))) = altBitPattern false := by
    ext j; by_cases hj : Even j.1 <;> simp [altBitPattern, hj]
  have ht : (fun j : Fin (2 * w) ↦ xor true (!decide (Even j.1))) = altBitPattern true := by
    ext j; by_cases hj : Even j.1 <;> simp [altBitPattern, hj]
  rw [hprod, catState_def, ceCatState_def, map_smul, map_add, PauliOp.toLinearMap_ket,
    PauliOp.toLinearMap_ket]
  simp only [phaseFactor_zero, Bool.false_and]
  rw [hf, ht]; simp

end CatStatesSection

section JointSpaceAndCircuit

/-- Data-qubit coordinate embedding `Fin n → Fin (n + 2 * w)`. -/
@[expose] def dataIdx {n w : ℕ} (i : Fin n) : Fin (n + 2 * w) := Fin.castAdd (2 * w) i

/-- Ancilla-qubit coordinate embedding `Fin (2 * w) → Fin (n + 2 * w)`. -/
@[expose] def ancIdx {n w : ℕ} (k : Fin (2 * w)) : Fin (n + 2 * w) := Fin.natAdd n k

lemma ancIdx_def {n w : ℕ} (k : Fin (2 * w)) :
    ancIdx (n := n) k = Fin.natAdd n k := rfl

lemma dataIdx_injective {n w : ℕ} : Function.Injective (dataIdx (n := n) (w := w)) := by
  intro a b h; exact Fin.ext (by simpa [dataIdx] using congrArg Fin.val h)

lemma ancIdx_injective {n w : ℕ} : Function.Injective (ancIdx (n := n) (w := w)) := by
  intro a b h; exact Fin.ext (by simpa [ancIdx] using congrArg Fin.val h)

@[simp] lemma dataIdx_ne_ancIdx {n w : ℕ} (i : Fin n) (k : Fin (2 * w)) :
    dataIdx i ≠ ancIdx k := by
  intro h; have hv := congrArg Fin.val h; simp [dataIdx, ancIdx] at hv; omega

@[simp] lemma ancIdx_ne_dataIdx {n w : ℕ} (k : Fin (2 * w)) (i : Fin n) :
    ancIdx k ≠ dataIdx i := by exact (dataIdx_ne_ancIdx i k).symm

/-- Canonical equivalence splitting a joint `(n + 2 * w)`-bit string into `(data, ancilla)`. -/
def jointBitEquiv (n w : ℕ) :
    (Fin (n + 2 * w) → Bool) ≃ (Fin n → Bool) × (Fin (2 * w) → Bool) where
  toFun y := (y ∘ dataIdx, y ∘ ancIdx)
  invFun p := Fin.addCases p.1 p.2
  left_inv y := by
    ext x; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) x <;> simp [dataIdx, ancIdx]
  right_inv p := by ext i <;> simp [dataIdx, ancIdx]

/-- Tensor product embedding $\ket{\psi}_{\mathrm{data}} \otimes \ket{\phi}_{\mathrm{anc}}$ in
`QuantumInformation.QubitSpace (n + 2 * w)`. -/
noncomputable def tensorDataAnc {n w : ℕ} (ψ : QuantumInformation.QubitSpace n)
    (φ : QuantumInformation.QubitSpace (2 * w)) : QuantumInformation.QubitSpace (n + 2 * w) :=
  WithLp.toLp 2 fun x ↦ ψ.ofLp (x ∘ dataIdx) * φ.ofLp (x ∘ ancIdx)

@[simp, grind =] lemma tensorDataAnc_apply {n w : ℕ} (ψ : QuantumInformation.QubitSpace n)
    (φ : QuantumInformation.QubitSpace (2 * w)) (x : Fin (n + 2 * w) → Bool) :
    (tensorDataAnc ψ φ).ofLp x = ψ.ofLp (x ∘ dataIdx) * φ.ofLp (x ∘ ancIdx) := by rfl

lemma tensorDataAnc_add_left {n w : ℕ} (ψ₁ ψ₂ : QuantumInformation.QubitSpace n)
    (φ : QuantumInformation.QubitSpace (2 * w)) :
    tensorDataAnc (ψ₁ + ψ₂) φ = tensorDataAnc ψ₁ φ + tensorDataAnc ψ₂ φ := by
  ext x; simp [add_mul]

lemma tensorDataAnc_add_right {n w : ℕ} (ψ : QuantumInformation.QubitSpace n)
    (φ₁ φ₂ : QuantumInformation.QubitSpace (2 * w)) :
    tensorDataAnc ψ (φ₁ + φ₂) = tensorDataAnc ψ φ₁ + tensorDataAnc ψ φ₂ := by
  ext x; simp [mul_add]

lemma tensorDataAnc_smul_left {n w : ℕ} (c : ℂ) (ψ : QuantumInformation.QubitSpace n)
    (φ : QuantumInformation.QubitSpace (2 * w)) :
    tensorDataAnc (c • ψ) φ = c • tensorDataAnc ψ φ := by ext x; simp [mul_assoc]

lemma tensorDataAnc_smul_right {n w : ℕ} (c : ℂ) (ψ : QuantumInformation.QubitSpace n)
    (φ : QuantumInformation.QubitSpace (2 * w)) :
    tensorDataAnc ψ (c • φ) = c • tensorDataAnc ψ φ := by ext x; simp [mul_left_comm]

/-- Inner product multiplicativity for `tensorDataAnc`. -/
theorem inner_tensorDataAnc {n w : ℕ} (ψ₁ ψ₂ : QuantumInformation.QubitSpace n)
    (φ₁ φ₂ : QuantumInformation.QubitSpace (2 * w)) :
    ⟪tensorDataAnc ψ₁ φ₁, tensorDataAnc ψ₂ φ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Finset.sum_equiv (jointBitEquiv n w) (fun _ ↦ by simp) fun y _ ↦ ?_
  simp only [jointBitEquiv, Equiv.coe_fn_mk, RCLike.inner_apply, tensorDataAnc_apply, map_mul]
  ring

/-- Norm multiplicativity `‖tensorDataAnc ψ φ‖ = ‖ψ‖ * ‖φ‖`. -/
theorem norm_tensorDataAnc {n w : ℕ} (ψ : QuantumInformation.QubitSpace n)
    (φ : QuantumInformation.QubitSpace (2 * w)) :
    ‖tensorDataAnc ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖tensorDataAnc ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    have hc := inner_tensorDataAnc ψ ψ φ φ
    rw [@inner_self_eq_norm_sq_to_K ℂ, @inner_self_eq_norm_sq_to_K ℂ,
      @inner_self_eq_norm_sq_to_K ℂ] at hc
    exact_mod_cast show ((‖tensorDataAnc ψ φ‖ ^ 2 : ℝ) : ℂ) = (((‖ψ‖ * ‖φ‖) ^ 2 : ℝ) : ℂ) by
      push_cast at hc ⊢; linear_combination hc
  nlinarith [norm_nonneg (tensorDataAnc ψ φ), mul_nonneg (norm_nonneg ψ) (norm_nonneg φ)]

/-- Tensor product of normalized data and ancilla states is normalized. -/
theorem isNormalizedState_tensorDataAnc {n w : ℕ} {ψ : QuantumInformation.QubitSpace n}
    {φ : QuantumInformation.QubitSpace (2 * w)} (hψ : QuantumInformation.IsNormalizedState ψ)
    (hφ : QuantumInformation.IsNormalizedState φ) :
    QuantumInformation.IsNormalizedState (tensorDataAnc ψ φ) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_tensorDataAnc, hψ.norm_eq_one,
    hφ.norm_eq_one, mul_one]

/-- Tensor product of constant-excitation states lies in the summed constant-excitation
subspace. -/
theorem tensorDataAnc_mem_fixedWeightSubspace {n w w_data w_anc : ℕ}
    {ψ : QuantumInformation.QubitSpace n} {φ : QuantumInformation.QubitSpace (2 * w)}
    (hψ : ψ ∈ QuantumInformation.fixedWeightSubspace n w_data)
    (hφ : φ ∈ QuantumInformation.fixedWeightSubspace (2 * w) w_anc) :
    tensorDataAnc ψ φ ∈
      QuantumInformation.fixedWeightSubspace (n + 2 * w) (w_data + w_anc) := by
  rw [QuantumInformation.mem_fixedWeightSubspace_iff]
  intro x hx
  have hwt : QuantumInformation.qubitBitWeight x =
      QuantumInformation.qubitBitWeight (x ∘ dataIdx) +
        QuantumInformation.qubitBitWeight (x ∘ ancIdx) := by
    simp only [QuantumInformation.qubitBitWeight_def, Finset.card_filter]
    rw [← Fintype.sum_equiv finSumFinEquiv _
      (fun j ↦ if x j = true then 1 else 0) (fun _ ↦ rfl), Fintype.sum_sum_type]
    rfl
  by_cases h1 : QuantumInformation.qubitBitWeight (x ∘ dataIdx) = w_data
  · simp [(QuantumInformation.mem_fixedWeightSubspace_iff (2 * w) w_anc φ).mp hφ
      (x ∘ ancIdx) (by omega)]
  · simp [(QuantumInformation.mem_fixedWeightSubspace_iff n w_data ψ).mp hψ
      (x ∘ dataIdx) h1]

/-- Lift an $n$-qubit data Pauli operator to the joint `(n + 2 * w)`-qubit register. -/
def liftDataPauli {n w : ℕ} (g : PauliOp n) : PauliOp (n + 2 * w) where
  phase := g.phase
  xVec := Fin.addCases g.xVec (fun _ ↦ false)
  zVec := Fin.addCases g.zVec (fun _ ↦ false)

@[simp] lemma liftDataPauli_phase {n w : ℕ} (g : PauliOp n) :
    (liftDataPauli (w := w) g).phase = g.phase := by rfl

@[simp] lemma liftDataPauli_xVec_data {n w : ℕ} (g : PauliOp n) (i : Fin n) :
    (liftDataPauli (w := w) g).xVec (dataIdx i) = g.xVec i := by simp [liftDataPauli, dataIdx]

@[simp] lemma liftDataPauli_xVec_anc {n w : ℕ} (g : PauliOp n) (k : Fin (2 * w)) :
    (liftDataPauli (w := w) g).xVec (ancIdx k) = false := by simp [liftDataPauli, ancIdx]

@[simp] lemma liftDataPauli_zVec_data {n w : ℕ} (g : PauliOp n) (i : Fin n) :
    (liftDataPauli (w := w) g).zVec (dataIdx i) = g.zVec i := by simp [liftDataPauli, dataIdx]

@[simp] lemma liftDataPauli_zVec_anc {n w : ℕ} (g : PauliOp n) (k : Fin (2 * w)) :
    (liftDataPauli (w := w) g).zVec (ancIdx k) = false := by simp [liftDataPauli, ancIdx]

private lemma fin_split {m k : ℕ} (j : Fin (m + k)) :
    (∃ a : Fin m, j = Fin.castAdd k a) ∨ (∃ b : Fin k, j = Fin.natAdd m b) := by
  rcases lt_or_ge j.1 m with h | h
  · exact Or.inl ⟨⟨j.1, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨j.1 - m, by omega⟩, Fin.ext (by simp [h])⟩

@[simp] lemma liftDataPauli_one {n w : ℕ} : liftDataPauli (n := n) (w := w) 1 = 1 := by
  ext j <;> [rfl; skip; skip] <;>
    (obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := fin_split j <;> simp [liftDataPauli])

lemma liftDataPauli_mul {n w : ℕ} (g h : PauliOp n) :
    liftDataPauli (w := w) (g * h) = liftDataPauli (w := w) g * liftDataPauli (w := w) h := by
  ext j
  · simp only [liftDataPauli, mul_phase, Finset.card_filter]
    rw [← Fintype.sum_equiv finSumFinEquiv _ (fun j ↦ if Fin.addCases g.zVec (fun _ ↦ false) j &&
        Fin.addCases h.xVec (fun _ ↦ false) j then 1 else 0) (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp
  · obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := fin_split j <;> simp [liftDataPauli]
  · obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := fin_split j <;> simp [liftDataPauli]

@[simp] lemma liftDataPauli_singleSitePauli {n w : ℕ} (i : Fin n) (px pz : Bool) :
    liftDataPauli (w := w) (singleSitePauli i px pz) = singleSitePauli (dataIdx i) px pz := by
  ext j
  · simp [liftDataPauli]
  · obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := fin_split j
    · simp [liftDataPauli, dataIdx, Fin.ext_iff]
    · simp [liftDataPauli, dataIdx, Fin.ext_iff, show n + b.1 ≠ i.1 by omega]
  · obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := fin_split j
    · simp [liftDataPauli, dataIdx, Fin.ext_iff]
    · simp [liftDataPauli, dataIdx, Fin.ext_iff, show n + b.1 ≠ i.1 by omega]

lemma liftDataPauli_toLinearMap_tensorDataAnc {n w : ℕ} (g : PauliOp n)
    (ψ : QuantumInformation.QubitSpace n) (φ : QuantumInformation.QubitSpace (2 * w)) :
    (liftDataPauli g).toLinearMap (tensorDataAnc ψ φ) = tensorDataAnc (g.toLinearMap ψ) φ := by
  ext x
  rw [PauliOp.toLinearMap_apply, tensorDataAnc_apply, tensorDataAnc_apply,
    PauliOp.toLinearMap_apply]
  have hf : (Finset.univ.filter fun j : Fin (n + 2 * w) ↦
      (liftDataPauli g).zVec j && xor (x j) ((liftDataPauli g).xVec j)).card =
      (Finset.univ.filter fun i : Fin n ↦ g.zVec i && xor (x (dataIdx i)) (g.xVec i)).card := by
    simp only [Finset.card_filter]
    rw [← Fintype.sum_equiv finSumFinEquiv _ (fun j ↦ if (liftDataPauli g).zVec j &&
        xor (x j) ((liftDataPauli g).xVec j) then 1 else 0) (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp [liftDataPauli, dataIdx]
  have hx : (fun j ↦ xor (x j) ((liftDataPauli g).xVec j)) ∘ dataIdx =
      fun i ↦ xor (x (dataIdx i)) (g.xVec i) := by ext i; simp [liftDataPauli, dataIdx]
  have ha : (fun j ↦ xor (x j) ((liftDataPauli g).xVec j)) ∘ ancIdx = x ∘ ancIdx := by
    ext k; simp [liftDataPauli, ancIdx]
  rw [hf, hx, ha]; dsimp only [liftDataPauli, Function.comp_apply]; ring

/-- Unsigned weight-$2w$ Pauli product $P_{(1)} \cdots P_{(2w)}$ supported on sites `q`. -/
def supportPauliProd {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) : PauliOp n :=
  pauliProd fun k : Fin (2 * w) ↦ singleSitePauli (q k) (pX k) (pZ k)

lemma supportPauliProd_def {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    supportPauliProd q pX pZ =
      pauliProd fun k : Fin (2 * w) ↦ singleSitePauli (q k) (pX k) (pZ k) := by rfl

/-- Weight-$2w$ stabilizer operator $g = (-1)^c P_{(1)} \cdots P_{(2w)}$ supported on `q`. -/
def signedSupportPauli {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) : PauliOp n :=
  (if c then negOne else 1) * supportPauliProd q pX pZ

lemma signedSupportPauli_def {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) :
    signedSupportPauli q pX pZ c = (if c then negOne else 1) * supportPauliProd q pX pZ := by rfl

/-- Product $P_{(1)} P_{(3)} \cdots P_{(2w-1)}$ of 0-indexed even-step Pauli factors. -/
def evenStepPauli {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) : PauliOp n :=
  pauliProd fun j : Fin w ↦
    singleSitePauli (q ⟨2 * j.1, by omega⟩) (pX ⟨2 * j.1, by omega⟩) (pZ ⟨2 * j.1, by omega⟩)

lemma evenStepPauli_def {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    evenStepPauli q pX pZ = pauliProd fun j : Fin w ↦
      singleSitePauli (q ⟨2 * j.1, by omega⟩) (pX ⟨2 * j.1, by omega⟩)
        (pZ ⟨2 * j.1, by omega⟩) := by rfl

/-- Data Pauli correction $P_{(2)} P_{(4)} \cdots P_{(2w)}$ of 0-indexed odd-step factors. -/
def oddStepPauli {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) : PauliOp n :=
  pauliProd fun j : Fin w ↦ singleSitePauli (q ⟨2 * j.1 + 1, by omega⟩)
    (pX ⟨2 * j.1 + 1, by omega⟩) (pZ ⟨2 * j.1 + 1, by omega⟩)

lemma oddStepPauli_def {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    oddStepPauli q pX pZ = pauliProd fun j : Fin w ↦
      singleSitePauli (q ⟨2 * j.1 + 1, by omega⟩) (pX ⟨2 * j.1 + 1, by omega⟩)
        (pZ ⟨2 * j.1 + 1, by omega⟩) := by rfl

/-- A non-identity Pauli product supported on `2 * w` distinct qubits has exact weight `2 * w`. -/
theorem signedSupportPauli_weight {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    {pX pZ : Fin (2 * w) → Bool} (hp : ∀ k, pX k || pZ k = true) (c : Bool) :
    (signedSupportPauli q pX pZ c).weight = 2 * w := by
  rw [PauliOp.weight_def, signedSupportPauli, supportPauliProd, (pauliProd_site_props q pX pZ).1]
  have hfilter : (Finset.univ.filter fun i : Fin n ↦
      ((if c then (negOne : PauliOp n) else 1) *
        { phase := ((Finset.univ.filter fun j : Fin (2 * w) ↦ pX j && pZ j).card : ZMod 4)
          xVec := fun i ↦ decide (∃ j : Fin (2 * w), q j = i ∧ pX j = true)
          zVec := fun i ↦ decide (∃ j : Fin (2 * w), q j = i ∧ pZ j = true) }).xVec i ||
      ((if c then (negOne : PauliOp n) else 1) *
        { phase := ((Finset.univ.filter fun j : Fin (2 * w) ↦ pX j && pZ j).card : ZMod 4)
          xVec := fun i ↦ decide (∃ j : Fin (2 * w), q j = i ∧ pX j = true)
          zVec := fun i ↦ decide (∃ j : Fin (2 * w), q j = i ∧ pZ j = true) }).zVec i) =
      Finset.univ.image q := by
    ext i
    have hnx : (if c then (negOne : PauliOp n) else 1).xVec i = false := by cases c <;> simp
    have hnz : (if c then (negOne : PauliOp n) else 1).zVec i = false := by cases c <;> simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_xVec, mul_zVec, hnx, hnz,
      Bool.false_xor, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_image]
    refine ⟨fun h ↦ h.elim (fun ⟨k, hk, _⟩ ↦ ⟨k, hk⟩) (fun ⟨k, hk, _⟩ ↦ ⟨k, hk⟩), ?_⟩
    rintro ⟨k, rfl⟩
    cases hpk : pX k
    · right; exact ⟨k, rfl, by simpa [hpk] using hp k⟩
    · left; exact ⟨k, rfl, hpk⟩
  rw [hfilter, Finset.card_image_of_injective _ q.injective, Finset.card_univ, Fintype.card_fin]

/-- Every `signedSupportPauli q pX pZ c` is self-inverse (`g * g = 1`). -/
theorem signedSupportPauli_mul_self {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (c : Bool) :
    signedSupportPauli q pX pZ c * signedSupportPauli q pX pZ c = 1 := by
  have hsup : supportPauliProd q pX pZ * supportPauliProd q pX pZ = 1 :=
    (pauliProd_site_props q pX pZ).2
  rw [signedSupportPauli]; cases c
  · simpa using hsup
  · have hcomm : Commute (negOne : PauliOp n) (supportPauliProd q pX pZ) := by
      rw [PauliOp.commute_iff]; simp
    have hneg2 : (negOne : PauliOp n) * negOne = 1 := by
      ext <;> simp [negOne_def, (by decide : (2 : ZMod 4) + 2 = 0)]
    simp only [↓reduceIte]
    rw [mul_assoc, ← mul_assoc (supportPauliProd q pX pZ), hcomm.symm.eq,
      ← mul_assoc negOne (negOne * _), ← mul_assoc negOne negOne, hneg2, one_mul, hsup]

lemma oddStepPauli_mul_self {n w : ℕ} (q : Fin (2 * w) ↪ Fin n) (pX pZ : Fin (2 * w) → Bool) :
    oddStepPauli q pX pZ * oddStepPauli q pX pZ = 1 := by
  let qOdd : Fin w ↪ Fin n := ⟨fun j ↦ q ⟨2 * j.1 + 1, by omega⟩, fun a b h ↦ by
    have := congrArg Fin.val (q.injective h); dsimp at this; ext; omega⟩
  exact (pauliProd_site_props qOdd (fun j ↦ pX ⟨2 * j.1 + 1, by omega⟩)
    (fun j ↦ pZ ⟨2 * j.1 + 1, by omega⟩)).2

lemma oddStepPauli_mul_evenStepPauli {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    oddStepPauli q pX pZ * evenStepPauli q pX pZ = supportPauliProd q pX pZ := by
  let qOdd : Fin w ↪ Fin n := ⟨fun j ↦ q ⟨2 * j.1 + 1, by omega⟩, fun a b h ↦ by
    have := congrArg Fin.val (q.injective h); dsimp at this; ext; omega⟩
  let qEven : Fin w ↪ Fin n := ⟨fun j ↦ q ⟨2 * j.1, by omega⟩, fun a b h ↦ by
    have := congrArg Fin.val (q.injective h); dsimp at this; ext; omega⟩
  have hdx : ∀ (p : Fin (2 * w) → Bool) (i : Fin n),
      xor (decide (∃ j : Fin w, qOdd j = i ∧ p ⟨2 * j.1 + 1, by omega⟩ = true))
        (decide (∃ j : Fin w, qEven j = i ∧ p ⟨2 * j.1, by omega⟩ = true)) =
        decide (∃ k : Fin (2 * w), q k = i ∧ p k = true) := fun p i ↦ by
    by_cases h1 : ∃ j : Fin w, qOdd j = i ∧ p ⟨2 * j.1 + 1, by omega⟩ = true <;>
      by_cases h2 : ∃ j : Fin w, qEven j = i ∧ p ⟨2 * j.1, by omega⟩ = true
    · obtain ⟨⟨a, ha, _⟩, ⟨b, hb, _⟩⟩ := h1, h2
      have hv := congrArg Fin.val (q.injective (ha.trans hb.symm))
      dsimp [qOdd, qEven] at hv; omega
    · obtain ⟨j, hj, hp⟩ := h1
      rw [decide_eq_true ⟨j, hj, hp⟩, decide_eq_false h2, Bool.xor_false,
        decide_eq_true ⟨⟨2 * j.1 + 1, by omega⟩, hj, hp⟩]
    · obtain ⟨j, hj, hp⟩ := h2
      rw [decide_eq_false h1, decide_eq_true ⟨j, hj, hp⟩, Bool.false_xor,
        decide_eq_true ⟨⟨2 * j.1, by omega⟩, hj, hp⟩]
    · have h3 : ¬ ∃ k : Fin (2 * w), q k = i ∧ p k = true := fun ⟨k, hk, hpk⟩ ↦ by
        rcases Nat.even_or_odd k.1 with ⟨a, ha⟩ | ⟨a, ha⟩
        · have hk_lt : a < w := by have := k.isLt; omega
          have hidx : (⟨2 * a, by omega⟩ : Fin (2 * w)) = k := Fin.ext (by dsimp; omega)
          have hqE : qEven ⟨a, hk_lt⟩ = i := by
            change q ⟨2 * a, by omega⟩ = i; rw [hidx]; exact hk
          exact h2 ⟨⟨a, hk_lt⟩, hqE, by dsimp; rw [hidx]; exact hpk⟩
        · have hk_lt : a < w := by have := k.isLt; omega
          have hidx : (⟨2 * a + 1, by omega⟩ : Fin (2 * w)) = k := Fin.ext (by dsimp; omega)
          have hqO : qOdd ⟨a, hk_lt⟩ = i := by
            change q ⟨2 * a + 1, by omega⟩ = i; rw [hidx]; exact hk
          exact h1 ⟨⟨a, hk_lt⟩, hqO, by dsimp; rw [hidx]; exact hpk⟩
      simp [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
  change (pauliProd fun j ↦ singleSitePauli (qOdd j) _ _) *
    (pauliProd fun j ↦ singleSitePauli (qEven j) _ _) = _
  rw [supportPauliProd, (pauliProd_site_props qOdd _ _).1, (pauliProd_site_props qEven _ _).1,
    (pauliProd_site_props q pX pZ).1]
  have hf0 : (Finset.univ.filter fun i : Fin n ↦
      decide (∃ j : Fin w, qOdd j = i ∧ pZ ⟨2 * j.1 + 1, by omega⟩ = true) &&
      decide (∃ j : Fin w, qEven j = i ∧ pX ⟨2 * j.1, by omega⟩ = true)).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_exists]
    rintro ⟨a, ha, _⟩ b hb _
    have hv := congrArg Fin.val (q.injective (ha.trans hb.symm)); dsimp [qOdd, qEven] at hv; omega
  ext i
  · simp only [mul_phase, hf0, Nat.cast_zero, mul_zero, add_zero, Finset.card_filter]
    rw [← Nat.cast_add]; congr 1
    rw [← Fintype.sum_equiv (evenOddEquiv w) _
      (fun k ↦ if pX k && pZ k then 1 else 0) (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl
  · exact hdx pX i
  · exact hdx pZ i

/-- Controlled single-qubit Pauli gate $\ket{0}\bra{0}\otimes I + \ket{1}\bra{1}\otimes P$. -/
noncomputable def controlledSinglePauli {m : ℕ} (ctrl tgt : Fin m) (px pz : Bool) :
    QuantumInformation.QubitSpace m →ₗ[ℂ] QuantumInformation.QubitSpace m where
  toFun ψ := WithLp.toLp 2 fun y ↦ if ctrl = tgt then ψ.ofLp y else
    if y ctrl then ((singleSitePauli tgt px pz).toLinearMap ψ).ofLp y else ψ.ofLp y
  map_add' ψ φ := by ext y; by_cases hct : ctrl = tgt <;> by_cases hy : y ctrl <;> simp [hct, hy]
  map_smul' c ψ := by ext y; by_cases hct : ctrl = tgt <;> by_cases hy : y ctrl <;> simp [hct, hy]

/-- Zero-controlled single-qubit Pauli gate
$\ket{0}\bra{0}\otimes P + \ket{1}\bra{1}\otimes I$. -/
noncomputable def zeroControlledSinglePauli {m : ℕ} (ctrl tgt : Fin m) (px pz : Bool) :
    QuantumInformation.QubitSpace m →ₗ[ℂ] QuantumInformation.QubitSpace m where
  toFun ψ := WithLp.toLp 2 fun y ↦ if ctrl = tgt then ψ.ofLp y else
    if !y ctrl then ((singleSitePauli tgt px pz).toLinearMap ψ).ofLp y else ψ.ofLp y
  map_add' ψ φ := by ext y; by_cases hct : ctrl = tgt <;> by_cases hy : y ctrl <;> simp [hct, hy]
  map_smul' c ψ := by ext y; by_cases hct : ctrl = tgt <;> by_cases hy : y ctrl <;> simp [hct, hy]

lemma controlledSinglePauli_apply {m : ℕ} {ctrl tgt : Fin m} (hct : ctrl ≠ tgt) (px pz : Bool)
    (ψ : QuantumInformation.QubitSpace m) (y : Fin m → Bool) :
    (controlledSinglePauli ctrl tgt px pz ψ).ofLp y =
      if y ctrl then ((singleSitePauli tgt px pz).toLinearMap ψ).ofLp y else ψ.ofLp y := by
  change (if ctrl = tgt then ψ.ofLp y else
    if y ctrl then ((singleSitePauli tgt px pz).toLinearMap ψ).ofLp y else ψ.ofLp y) = _
  simp [hct]

lemma zeroControlledSinglePauli_apply {m : ℕ} {ctrl tgt : Fin m} (hct : ctrl ≠ tgt) (px pz : Bool)
    (ψ : QuantumInformation.QubitSpace m) (y : Fin m → Bool) :
    (zeroControlledSinglePauli ctrl tgt px pz ψ).ofLp y =
      if !y ctrl then ((singleSitePauli tgt px pz).toLinearMap ψ).ofLp y else ψ.ofLp y := by
  change (if ctrl = tgt then ψ.ofLp y else
    if !y ctrl then ((singleSitePauli tgt px pz).toLinearMap ψ).ofLp y else ψ.ofLp y) = _
  simp [hct]

@[simp] lemma controlledSinglePauli_true_false {m : ℕ} (ctrl tgt : Fin m) :
    controlledSinglePauli ctrl tgt true false = cnotOp ctrl tgt := by
  ext ψ y; rw [cnotOp_apply, cnotPerm_def]
  change (if ctrl = tgt then ψ.ofLp y else if y ctrl then
    ((singleSitePauli tgt true false).toLinearMap ψ).ofLp y else ψ.ofLp y) = _
  rw [singleSitePauli_toLinearMap_apply]
  by_cases hct : ctrl = tgt <;> [simp [hct]; (cases y ctrl <;> simp [hct])]

@[simp] lemma controlledSinglePauli_false_true {m : ℕ} {ctrl tgt : Fin m} (hct : ctrl ≠ tgt) :
    controlledSinglePauli ctrl tgt false true = czOp ctrl tgt := by
  ext ψ y; rw [controlledSinglePauli_apply hct, singleSitePauli_toLinearMap_apply, czOp_apply]
  cases y ctrl <;> cases y tgt <;> simp

@[simp] lemma zeroControlledSinglePauli_true_false {m : ℕ} (ctrl tgt : Fin m) :
    zeroControlledSinglePauli ctrl tgt true false = c0notOp ctrl tgt := by
  ext ψ y; rw [c0notOp_apply, c0notPerm_def]
  change (if ctrl = tgt then ψ.ofLp y else if !y ctrl then
    ((singleSitePauli tgt true false).toLinearMap ψ).ofLp y else ψ.ofLp y) = _
  rw [singleSitePauli_toLinearMap_apply]
  by_cases hct : ctrl = tgt <;> [simp [hct]; (cases y ctrl <;> simp [hct])]

@[simp] lemma zeroControlledSinglePauli_false_true {m : ℕ} {ctrl tgt : Fin m}
    (hct : ctrl ≠ tgt) :
    zeroControlledSinglePauli ctrl tgt false true = c0zOp ctrl tgt := by
  ext ψ y
  rw [zeroControlledSinglePauli_apply hct, singleSitePauli_toLinearMap_apply, c0zOp_apply]
  cases y ctrl <;> cases y tgt <;> simp

lemma controlledSinglePauli_comp_self {m : ℕ} {c t : Fin m} (hct : c ≠ t) (px pz : Bool) :
    controlledSinglePauli c t px pz ∘ₗ controlledSinglePauli c t px pz = LinearMap.id := by
  ext ψ y
  rw [LinearMap.comp_apply, controlledSinglePauli_apply hct, controlledSinglePauli_apply hct,
    singleSitePauli_toLinearMap_apply, controlledSinglePauli_apply hct,
    singleSitePauli_toLinearMap_apply, LinearMap.id_apply]
  have hbc : QuantumInformation.bitFlip t y c = y c := QuantumInformation.bitFlip_ne y hct
  cases hyc : y c <;> cases px <;> cases pz <;> cases hyt : y t <;>
    simp [hyc, hbc, hyt, QuantumInformation.bitFlip_same, ← mul_assoc, Complex.I_mul_I]

lemma zeroControlledSinglePauli_eq_pauli_comp {m : ℕ} {c t : Fin m}
    (hct : c ≠ t) (px pz : Bool) :
    zeroControlledSinglePauli c t px pz =
      (singleSitePauli t px pz).toLinearMap ∘ₗ controlledSinglePauli c t px pz := by
  ext ψ y
  rw [zeroControlledSinglePauli_apply hct, LinearMap.comp_apply,
    singleSitePauli_toLinearMap_apply, singleSitePauli_toLinearMap_apply,
    controlledSinglePauli_apply hct, singleSitePauli_toLinearMap_apply]
  have hbc : QuantumInformation.bitFlip t y c = y c := QuantumInformation.bitFlip_ne y hct
  cases hyc : y c <;> cases px <;> cases pz <;> cases hyt : y t <;>
    simp [hyc, hbc, hyt, QuantumInformation.bitFlip_same, ← mul_assoc, Complex.I_mul_I]

/-- Ordered composition of a `Fin k`-indexed family of linear endomorphisms (index `0` first). -/
@[expose] def linearMapProd {V : Type*} [AddCommMonoid V] [Module ℂ V] :
    {k : ℕ} → (Fin k → (V →ₗ[ℂ] V)) → (V →ₗ[ℂ] V)
  | 0, _ => LinearMap.id
  | _ + 1, f => linearMapProd (fun j ↦ f j.succ) ∘ₗ f 0

@[simp] lemma linearMapProd_zero {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (f : Fin 0 → (V →ₗ[ℂ] V)) : linearMapProd f = LinearMap.id := rfl

lemma linearMapProd_succ {V : Type*} [AddCommMonoid V] [Module ℂ V] {k : ℕ}
    (f : Fin (k + 1) → (V →ₗ[ℂ] V)) :
    linearMapProd f = linearMapProd (fun j ↦ f j.succ) ∘ₗ f 0 := rfl

/-- Controlled-$P_{(k)}$ extraction layer $\prod_{k=0}^{2w-1} CP_{(k)}$. -/
noncomputable def controlledExtractionLayer {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    QuantumInformation.QubitSpace (n + 2 * w) →ₗ[ℂ] QuantumInformation.QubitSpace (n + 2 * w) :=
  linearMapProd fun k : Fin (2 * w) ↦
    controlledSinglePauli (ancIdx k) (dataIdx (q k)) (pX k) (pZ k)

lemma controlledExtractionLayer_def {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    controlledExtractionLayer q pX pZ = linearMapProd fun k : Fin (2 * w) ↦
      controlledSinglePauli (ancIdx k) (dataIdx (q k)) (pX k) (pZ k) := by rfl

/-- Data-qubit Pauli correction $P_{(2)} P_{(4)} \cdots P_{(2w)}$ on the joint register. -/
noncomputable def dataCorrectionOp {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    QuantumInformation.QubitSpace (n + 2 * w) →ₗ[ℂ] QuantumInformation.QubitSpace (n + 2 * w) :=
  (liftDataPauli (oddStepPauli q pX pZ)).toLinearMap

lemma dataCorrectionOp_def {n w : ℕ} (q : Fin (2 * w) ↪ Fin n) (pX pZ : Fin (2 * w) → Bool) :
    dataCorrectionOp q pX pZ = (liftDataPauli (oddStepPauli q pX pZ)).toLinearMap := by rfl

/-- Pre-measurement unitary of modified Shor syndrome extraction. -/
noncomputable def modifiedShorUnitary {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    QuantumInformation.QubitSpace (n + 2 * w) →ₗ[ℂ] QuantumInformation.QubitSpace (n + 2 * w) :=
  dataCorrectionOp q pX pZ ∘ₗ controlledExtractionLayer q pX pZ

lemma modifiedShorUnitary_def {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    modifiedShorUnitary q pX pZ =
      dataCorrectionOp q pX pZ ∘ₗ controlledExtractionLayer q pX pZ := by rfl

/-- Alternating controlled / zero-controlled extraction circuit on `QubitSpace (n + 2 * w)`. -/
noncomputable def fig3ExtractionLayer {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    QuantumInformation.QubitSpace (n + 2 * w) →ₗ[ℂ] QuantumInformation.QubitSpace (n + 2 * w) :=
  linearMapProd fun k : Fin (2 * w) ↦
    if Even k.1 then controlledSinglePauli (ancIdx k) (dataIdx (q k)) (pX k) (pZ k)
    else zeroControlledSinglePauli (ancIdx k) (dataIdx (q k)) (pX k) (pZ k)

lemma fig3ExtractionLayer_def {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    fig3ExtractionLayer q pX pZ = linearMapProd fun k : Fin (2 * w) ↦
      if Even k.1 then controlledSinglePauli (ancIdx k) (dataIdx (q k)) (pX k) (pZ k)
      else zeroControlledSinglePauli (ancIdx k) (dataIdx (q k)) (pX k) (pZ k) := by rfl

/-- Product of Hadamard gates $\bigotimes_{k=0}^{2w-1} H_{\mathrm{ancIdx}\,k}$ on ancillas. -/
noncomputable def ancillaHadamardAll (n w : ℕ) :
    QuantumInformation.QubitSpace (n + 2 * w) →ₗ[ℂ] QuantumInformation.QubitSpace (n + 2 * w) :=
  linearMapProd fun k : Fin (2 * w) ↦ hadamardOp (ancIdx k)

lemma ancillaHadamardAll_def (n w : ℕ) :
    ancillaHadamardAll n w = linearMapProd fun k : Fin (2 * w) ↦ hadamardOp (ancIdx k) := by rfl

/-- Full post-Hadamard joint data-ancilla state prior to $Z$-basis ancilla measurement. -/
noncomputable def modifiedShorFinalState {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (ψ : QuantumInformation.QubitSpace n) :
    QuantumInformation.QubitSpace (n + 2 * w) :=
  ancillaHadamardAll n w (modifiedShorUnitary q pX pZ (tensorDataAnc ψ (ceCatState w)))

lemma modifiedShorFinalState_def {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) (ψ : QuantumInformation.QubitSpace n) :
    modifiedShorFinalState q pX pZ ψ =
      ancillaHadamardAll n w (modifiedShorUnitary q pX pZ (tensorDataAnc ψ (ceCatState w))) := by
  rfl

private lemma linearMapProd_comm_right {V : Type*} [AddCommMonoid V] [Module ℂ V] {k : ℕ}
    (A : V →ₗ[ℂ] V) (B : Fin k → (V →ₗ[ℂ] V)) (h : ∀ j, A ∘ₗ B j = B j ∘ₗ A) :
    A ∘ₗ linearMapProd B = linearMapProd B ∘ₗ A := by
  induction k with
  | zero => simp [linearMapProd]
  | succ k ih =>
    rw [linearMapProd, ← LinearMap.comp_assoc, ih _ (fun j ↦ h j.succ),
      LinearMap.comp_assoc, h 0, ← LinearMap.comp_assoc]

private lemma linearMapProd_comp_of_comm {V : Type*} [AddCommMonoid V] [Module ℂ V] {k : ℕ}
    (A B : Fin k → (V →ₗ[ℂ] V)) (hAA : ∀ i j, A i ∘ₗ A j = A j ∘ₗ A i)
    (hAB : ∀ i j, i ≠ j → A i ∘ₗ B j = B j ∘ₗ A i) :
    linearMapProd A ∘ₗ linearMapProd B = linearMapProd (fun i ↦ A i ∘ₗ B i) := by
  induction k with
  | zero => simp [linearMapProd]
  | succ k ih =>
    have hrest : A 0 ∘ₗ linearMapProd (fun j : Fin k ↦ B j.succ) =
        linearMapProd (fun j : Fin k ↦ B j.succ) ∘ₗ A 0 :=
      linearMapProd_comm_right _ _ fun j ↦ hAB 0 j.succ (Fin.succ_ne_zero j).symm
    calc linearMapProd A ∘ₗ linearMapProd B
        = linearMapProd (fun j ↦ A j.succ) ∘ₗ
            (A 0 ∘ₗ linearMapProd (fun j ↦ B j.succ)) ∘ₗ B 0 := by
          simp [linearMapProd, LinearMap.comp_assoc]
      _ = (linearMapProd (fun j ↦ A j.succ) ∘ₗ linearMapProd (fun j ↦ B j.succ)) ∘ₗ
            (A 0 ∘ₗ B 0) := by rw [hrest]; simp [LinearMap.comp_assoc]
      _ = linearMapProd (fun i ↦ A i ∘ₗ B i) := by
          rw [ih _ _ (fun i j ↦ hAA i.succ j.succ)
            (fun i j hij ↦ hAB i.succ j.succ (fun h ↦ hij (Fin.succ_injective _ h)))]; rfl

private lemma pauliProd_toLinearMap_eq_linearMapProd {m k : ℕ} (f : Fin k → PauliOp m)
    (hf : ∀ i j, Commute (f i) (f j)) :
    (pauliProd f).toLinearMap = linearMapProd (fun j ↦ (f j).toLinearMap) := by
  induction k with
  | zero => simp [pauliProd, linearMapProd]; rfl
  | succ k ih =>
    rw [pauliProd, linearMapProd, map_mul, Module.End.mul_eq_comp,
      ih (fun j ↦ f j.succ) (fun i j ↦ hf _ _),
      linearMapProd_comm_right _ _ fun j ↦ by
        rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
          (hf 0 j.succ).eq]]

private lemma linearMapProd_odd_filter {V : Type*} [AddCommMonoid V] [Module ℂ V] {w : ℕ}
    (A : Fin (2 * w) → (V →ₗ[ℂ] V)) :
    linearMapProd (fun k : Fin (2 * w) ↦ if Odd k.1 then A k else LinearMap.id) =
      linearMapProd (fun j : Fin w ↦ A ⟨2 * j.1 + 1, by omega⟩) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have h1 : Odd (1 : Fin (2 * (w + 1))).1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * (w + 1))]
    change (linearMapProd fun j : Fin (2 * w + 1) ↦
        if Odd j.succ.1 then A j.succ else LinearMap.id) ∘ₗ
        (if Odd (0 : Fin (2 * (w + 1))).1 then A 0 else LinearMap.id) = _
    simp only [Fin.val_zero, Nat.not_odd_zero, ↓reduceIte, LinearMap.comp_id]
    change (linearMapProd fun j : Fin (2 * w) ↦
        if Odd j.succ.succ.1 then A j.succ.succ else LinearMap.id) ∘ₗ
        (if Odd (1 : Fin (2 * (w + 1))).1 then A 1 else LinearMap.id) = _
    simp only [h1, ↓reduceIte]
    have hstep : (linearMapProd fun j : Fin (2 * w) ↦
        if Odd j.succ.succ.1 then A j.succ.succ else LinearMap.id) =
        linearMapProd fun j : Fin (2 * w) ↦
          if Odd j.1 then A ⟨j.1 + 2, by omega⟩ else LinearMap.id := by
      congr 1; funext j; simp [Fin.val_succ, Nat.odd_add]; rfl
    rw [hstep, ih (fun j ↦ A ⟨j.1 + 2, by omega⟩)]; rfl

private lemma singleSitePauli_toLinearMap_comm_controlled {m : ℕ} {i c t : Fin m}
    (hic : i ≠ c) (hit : i ≠ t) (hct : c ≠ t) (px₁ pz₁ px₂ pz₂ : Bool) :
    (singleSitePauli i px₁ pz₁).toLinearMap ∘ₗ controlledSinglePauli c t px₂ pz₂ =
      controlledSinglePauli c t px₂ pz₂ ∘ₗ (singleSitePauli i px₁ pz₁).toLinearMap := by
  ext ψ y; rw [LinearMap.comp_apply, LinearMap.comp_apply]
  have hyc : (if px₁ then QuantumInformation.bitFlip i y else y) c = y c := by
    cases px₁ <;> [rfl; exact QuantumInformation.bitFlip_ne y hic.symm]
  by_cases hcty : y c
  · have lhs : ((singleSitePauli i px₁ pz₁).toLinearMap
        (controlledSinglePauli c t px₂ pz₂ ψ)).ofLp y =
        ((singleSitePauli i px₁ pz₁ * singleSitePauli t px₂ pz₂).toLinearMap ψ).ofLp y := by
      rw [singleSitePauli_toLinearMap_apply, controlledSinglePauli_apply hct, hyc, hcty]
      simp only [↓reduceIte]
      rw [← singleSitePauli_toLinearMap_apply, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
        ← map_mul]
    rw [lhs, (singleSitePauli_comm hit _ _ _ _).eq, map_mul, Module.End.mul_eq_comp,
      LinearMap.comp_apply, controlledSinglePauli_apply hct, hcty]; simp
  · have hctyf : y c = false := Bool.eq_false_iff.mpr hcty
    rw [controlledSinglePauli_apply hct, hctyf, singleSitePauli_toLinearMap_apply,
      controlledSinglePauli_apply hct, hyc, hctyf]
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [← singleSitePauli_toLinearMap_apply]

private lemma liftDataPauli_pauliProd {n w k : ℕ} (f : Fin k → PauliOp n) :
    liftDataPauli (w := w) (pauliProd f) = pauliProd (fun j ↦ liftDataPauli (w := w) (f j)) := by
  induction k with
  | zero => simp [pauliProd]
  | succ k ih => rw [pauliProd_succ, pauliProd_succ, liftDataPauli_mul, ih]

private lemma dataCorrectionOp_eq_linearMapProd {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    dataCorrectionOp q pX pZ = linearMapProd fun k : Fin (2 * w) ↦
      if Odd k.1 then (singleSitePauli (dataIdx (q k)) (pX k) (pZ k)).toLinearMap
      else LinearMap.id := by
  rw [dataCorrectionOp, oddStepPauli, liftDataPauli_pauliProd]
  simp_rw [liftDataPauli_singleSitePauli]
  rw [pauliProd_toLinearMap_eq_linearMapProd _ (fun i j ↦ by
    by_cases hij : i = j <;> [subst hij; skip]
    · rfl
    · refine singleSitePauli_comm (fun h ↦ hij ?_) _ _ _ _
      have hv := congrArg Fin.val (q.injective (dataIdx_injective h)); dsimp at hv; ext; omega)]
  exact (linearMapProd_odd_filter fun k ↦
    (singleSitePauli (dataIdx (q k)) (pX k) (pZ k)).toLinearMap).symm

/-- Circuit identity: applying controlled-$P_{(k)}$ followed by $P_{(2)}\cdots P_{(2w)}$ equals
alternating even-step $CP_{(2j)}$ and odd-step $C_0 P_{(2j+1)}$ gates. -/
theorem modifiedShorUnitary_eq_fig3ExtractionLayer {n w : ℕ} (q : Fin (2 * w) ↪ Fin n)
    (pX pZ : Fin (2 * w) → Bool) :
    modifiedShorUnitary q pX pZ = fig3ExtractionLayer q pX pZ := by
  rw [modifiedShorUnitary, dataCorrectionOp_eq_linearMapProd, controlledExtractionLayer,
    linearMapProd_comp_of_comm]
  · refine congrArg linearMapProd (funext fun k ↦ ?_)
    by_cases hk : Even k.1
    · simp [hk, Nat.not_odd_iff_even.mpr hk]
    · simp [hk, Nat.not_even_iff_odd.mp hk,
        ← zeroControlledSinglePauli_eq_pauli_comp (ancIdx_ne_dataIdx k (q k))]
  · intro i j; split_ifs with hi hj hj
    · by_cases hij : i = j
      · subst hij; rfl
      · rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
          (singleSitePauli_comm (fun h ↦ hij (q.injective (dataIdx_injective h))) _ _ _ _).eq]
    · simp only [LinearMap.id_comp, LinearMap.comp_id]
    · simp only [LinearMap.id_comp, LinearMap.comp_id]
    · rfl
  · intro i j hij; split_ifs with hi
    · exact singleSitePauli_toLinearMap_comm_controlled (dataIdx_ne_ancIdx _ _)
        (fun h ↦ hij (q.injective (dataIdx_injective h))) (ancIdx_ne_dataIdx j (q j)) _ _ _ _
    · simp only [LinearMap.id_comp, LinearMap.comp_id]

end JointSpaceAndCircuit

end Papers.arxiv_2507_10395
