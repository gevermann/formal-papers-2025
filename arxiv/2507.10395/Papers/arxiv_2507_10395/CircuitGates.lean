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
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Code Parameters, Clifford Circuit Gates, and Coherent $Z$-Rotations

Shared foundations for `arXiv:2507.10395v2`:
1. Codespace dimension formulas (`StabilizerCode.finrank_codespace_mul_card`,
   `CSSCode.finrank_codespace`) and `[[n, k, d]]` parameter predicates (`StabilizerCode.HasParams`,
   `CSSCode.HasParams`).
2. Two-qubit controlled and zero-controlled Clifford gates (`cnotOp`, `c0notOp`, `czOp`, `c0zOp`),
   single-qubit Hadamard gates (`hadamardOp`), unitarity, involutivity, and the circuit
   decompositions of Fig. 1.
3. Multi-qubit $Z^{\mathbf{c}}$ coherent phase rotations (`pauliZBool`, `multiZRot`, `pauliZRot`)
   with both Euler linear combinations and computational-basis exponential actions.

## Main declarations

- `StabilizerCode.finrank_codespace_mul_card`, `CSSCode.finrank_codespace`,
  `StabilizerCode.HasParams`, `CSSCode.HasParams`: codespace dimension formulas and `[[n, k, d]]`
  code parameter predicates.
- `cnotOp`, `c0notOp`, `czOp`, `c0zOp`, `hadamardOp`: controlled-NOT, zero-controlled-NOT,
  controlled-$Z$, zero-controlled-$Z$, and Hadamard operators on `QuantumInformation.QubitSpace n`.
- `c0notOp_eq_pauliX_comp_cnotOp`, `c0notOp_eq_pauliX_ctrl_conj_cnotOp`,
  `c0zOp_eq_pauliZ_comp_czOp`, `c0zOp_eq_pauliX_ctrl_conj_czOp`: Fig. 1 decompositions of
  zero-controlled gates.
- `pauliZBool`, `multiZRot`, `pauliZRot`: multi-qubit $Z^{\mathbf{c}}$ Pauli operators and
  unitary $Z$-rotations $\exp(i\phi Z^{\mathbf{c}})$ and $\exp(-i\theta Z_j)$.

## Source correspondence

- `arXiv:2507.10395v2`, Section III (Clifford gate set and Fig. 1 `\label{fig:CDR}`), Section IV,
  Section V, and Appendix A.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

section CodeParameters

private lemma trace_idempotent_eq_finrank_range {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (P : V →ₗ[ℂ] V) (hP : P ∘ₗ P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  let W := LinearMap.range P
  let K := LinearMap.ker P
  have hdisj : Disjoint W K := by
    rw [Submodule.disjoint_def]
    intro x hxW hxK
    obtain ⟨y, rfl⟩ := hxW
    have hPy : P (P y) = P y := DFunLike.congr_fun hP y
    exact hPy.symm.trans hxK
  have hcodisj : Codisjoint W K := by
    rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [Submodule.mem_sup]
    refine ⟨P v, LinearMap.mem_range_self P v, v - P v, ?_, add_sub_cancel _ _⟩
    have hPv : P (P v) = P v := DFunLike.congr_fun hP v
    rw [LinearMap.mem_ker, map_sub, hPv, sub_self]
  have hcompl : IsCompl W K := ⟨hdisj, hcodisj⟩
  let e : (W × K) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl W K hcompl
  have hconj : e.symm.conj P = LinearMap.prodMap LinearMap.id 0 := by
    apply LinearMap.ext
    rintro ⟨w, k⟩
    apply e.injective
    have he : e (e.symm.conj P (w, k)) = P (e (w, k)) := by
      simp [LinearEquiv.conj_apply]
    have hPw : P (w : V) = (w : V) := by
      obtain ⟨u, hu⟩ := w.2
      rw [← hu]
      exact DFunLike.congr_fun hP u
    have hPk : P (k : V) = 0 := k.2
    calc
      e (e.symm.conj P (w, k)) = P ((w : V) + (k : V)) := he
      _ = P (w : V) + P (k : V) := map_add P _ _
      _ = (w : V) := by rw [hPw, hPk, add_zero]
      _ = e (LinearMap.prodMap LinearMap.id 0 (w, k)) := by simp [e]
  rw [← LinearMap.trace_conj' P e.symm, hconj]
  let bW := Module.finBasis ℂ W
  let bK := Module.finBasis ℂ K
  let b := bW.prod bK
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin (Module.finrank ℂ W),
      (LinearMap.toMatrix b b (LinearMap.prodMap LinearMap.id 0)) (Sum.inl i) (Sum.inl i)) =
      (Module.finrank ℂ W : ℂ) := by
    have hterm : ∀ i : Fin (Module.finrank ℂ W),
        (LinearMap.toMatrix b b (LinearMap.prodMap LinearMap.id 0)) (Sum.inl i) (Sum.inl i) = 1 :=
      fun i ↦ by
        rw [LinearMap.toMatrix_apply]
        have hb : (LinearMap.prodMap (LinearMap.id : W →ₗ[ℂ] W) (0 : K →ₗ[ℂ] K))
            (b (Sum.inl i)) = b (Sum.inl i) := by
          simp [b]
        rw [hb, b.repr_self, Finsupp.single_eq_same]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h2 : (∑ j : Fin (Module.finrank ℂ K),
      (LinearMap.toMatrix b b (LinearMap.prodMap LinearMap.id 0)) (Sum.inr j) (Sum.inr j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [LinearMap.toMatrix_apply]
      have hb : (LinearMap.prodMap (LinearMap.id : W →ₗ[ℂ] W) (0 : K →ₗ[ℂ] K))
          (b (Sum.inr j)) = 0 := by
        simp [b]
      rw [hb, map_zero, Finsupp.zero_apply]
  rw [h1, h2, add_zero]

/-- Product identity `dim_ℂ(codespace(S)) * |S| = 2^n` for any $n$-qubit stabilizer code $S$. -/
theorem StabilizerCode.finrank_codespace_mul_card {n : ℕ} (S : StabilizerCode n) :
    Module.finrank ℂ S.codespace * Nat.card S.subgroup = 2 ^ n := by
  have hrange : LinearMap.range S.codespaceProjector = S.codespace := by
    ext ψ
    refine ⟨?_, fun hψ ↦ ⟨ψ, (S.codespaceProjector_apply_eq_self_iff ψ).mpr hψ⟩⟩
    rintro ⟨φ, rfl⟩
    exact S.codespaceProjector_mem_codespace φ
  have htr1 :=
    trace_idempotent_eq_finrank_range S.codespaceProjector S.codespaceProjector_idempotent
  rw [hrange, S.trace_codespaceProjector] at htr1
  have hne : (Nat.card S.subgroup : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨⟨1, S.subgroup.one_mem⟩, Finite.of_fintype _⟩).ne'
  have hmul :
      ((Module.finrank ℂ S.codespace : ℂ) * (Nat.card S.subgroup : ℂ)) = ((2 ^ n : ℕ) : ℂ) := by
    rw [← htr1, div_mul_cancel₀ _ hne]
    push_cast
    rfl
  exact_mod_cast hmul

/-- Dimension of the codespace of a CSS code `C : CSSCode n` equals $2^{\dim C_1 - \dim C_2}$. -/
theorem CSSCode.finrank_codespace {n : ℕ} (C : CSSCode n) :
    Module.finrank ℂ C.toStabilizerCode.codespace =
      2 ^ (Module.finrank (ZMod 2) C.C₁ - Module.finrank (ZMod 2) C.C₂) := by
  let Q := C.C₁ ⧸ C.C₂.comap C.C₁.subtype
  have hli : LinearIndependent ℂ C.ketLogicalQuot := C.orthonormal_ketLogicalQuot.linearIndependent
  have hcardQ : Fintype.card Q =
      2 ^ (Module.finrank (ZMod 2) C.C₁ - Module.finrank (ZMod 2) C.C₂) := by
    have hquot : Module.finrank (ZMod 2) Q +
        Module.finrank (ZMod 2) (C.C₂.comap C.C₁.subtype) = Module.finrank (ZMod 2) C.C₁ :=
      Submodule.finrank_quotient_add_finrank (C.C₂.comap C.C₁.subtype)
    let eSub : C.C₂.comap C.C₁.subtype ≃ₗ[ZMod 2] C.C₂ :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, C.hsub x.2⟩, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcomap : Module.finrank (ZMod 2) (C.C₂.comap C.C₁.subtype) =
        Module.finrank (ZMod 2) C.C₂ := LinearEquiv.finrank_eq eSub
    rw [hcomap] at hquot
    have hfq : Module.finrank (ZMod 2) Q =
        Module.finrank (ZMod 2) C.C₁ - Module.finrank (ZMod 2) C.C₂ := by omega
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Q), ZMod.card 2, hfq]
  rw [C.codespace_toStabilizerCode_eq_span, finrank_span_eq_card hli, hcardQ]

/-- Predicate asserting that an $n$-qubit stabilizer code $S$ has parameters `[[n, k, d]]`, i.e.,
codespace dimension $2^k$ and stabilizer minimum distance $d$. -/
def StabilizerCode.HasParams {n : ℕ} (k d : ℕ) (S : StabilizerCode n) : Prop :=
  Module.finrank ℂ S.codespace = 2 ^ k ∧ S.stabilizerDistance = d

lemma StabilizerCode.hasParams_def {n : ℕ} (k d : ℕ) (S : StabilizerCode n) :
    S.HasParams k d ↔ Module.finrank ℂ S.codespace = 2 ^ k ∧ S.stabilizerDistance = d := by rfl

@[simp, grind =] lemma StabilizerCode.hasParams_iff {n : ℕ} (k d : ℕ) (S : StabilizerCode n) :
    S.HasParams k d ↔ Module.finrank ℂ S.codespace = 2 ^ k ∧ S.stabilizerDistance = d := by rfl

/-- Predicate asserting that an $n$-qubit CSS code `C` has parameters `[[n, k, d]]`. -/
def CSSCode.HasParams {n : ℕ} (k d : ℕ) (C : CSSCode n) : Prop :=
  C.toStabilizerCode.HasParams k d

lemma CSSCode.hasParams_def {n : ℕ} (k d : ℕ) (C : CSSCode n) :
    C.HasParams k d ↔ C.toStabilizerCode.HasParams k d := by rfl

/-- Characterization of `CSSCode.HasParams k d` in terms of classical code dimensions
`dim C₂ + k = dim C₁` and `C.cssDistance = d`. -/
@[simp] theorem CSSCode.hasParams_iff {n : ℕ} (k d : ℕ) (C : CSSCode n) :
    C.HasParams k d ↔
      Module.finrank (ZMod 2) C.C₂ + k = Module.finrank (ZMod 2) C.C₁ ∧ C.cssDistance = d := by
  rw [CSSCode.hasParams_def, StabilizerCode.hasParams_iff, C.finrank_codespace,
    C.stabilizerDistance_toStabilizerCode]
  have hle : Module.finrank (ZMod 2) C.C₂ ≤ Module.finrank (ZMod 2) C.C₁ :=
    Submodule.finrank_mono C.hsub
  have hpow : (2 ^ (Module.finrank (ZMod 2) C.C₁ - Module.finrank (ZMod 2) C.C₂) = 2 ^ k) ↔
      Module.finrank (ZMod 2) C.C₁ - Module.finrank (ZMod 2) C.C₂ = k :=
    (Nat.pow_right_injective (by decide : 2 ≤ 2)).eq_iff
  rw [hpow]
  constructor
  · rintro ⟨hk, hd⟩
    exact ⟨by omega, hd⟩
  · rintro ⟨hk, hd⟩
    exact ⟨by omega, hd⟩

end CodeParameters

section CliffordGates

/-- Bit-string involution for $CX_{\mathrm{ctrl},\mathrm{tgt}}$. -/
def cnotPerm {n : ℕ} (ctrl tgt : Fin n) (y : Fin n → Bool) : Fin n → Bool :=
  if ctrl = tgt then y else if y ctrl then QuantumInformation.bitFlip tgt y else y

lemma cnotPerm_def {n : ℕ} (ctrl tgt : Fin n) (y : Fin n → Bool) :
    cnotPerm ctrl tgt y =
      if ctrl = tgt then y else if y ctrl then QuantumInformation.bitFlip tgt y else y := by rfl

@[simp, grind =] lemma cnotPerm_apply {n : ℕ} (ctrl tgt : Fin n) (y : Fin n → Bool) (k : Fin n) :
    cnotPerm ctrl tgt y k =
      if ctrl = tgt then y k
      else if y ctrl then QuantumInformation.bitFlip tgt y k else y k := by
  rw [cnotPerm_def]; split_ifs <;> rfl

/-- Involutivity of the controlled-NOT bit-string permutation `cnotPerm`. -/
theorem cnotPerm_involutive {n : ℕ} (ctrl tgt : Fin n) :
    Function.Involutive (cnotPerm ctrl tgt) := by
  intro y
  by_cases hct : ctrl = tgt
  · simp [cnotPerm_def, hct]
  · simp only [cnotPerm_def, hct, ↓reduceIte]
    cases hy : y ctrl
    · simp [hy]
    · have hctrl : QuantumInformation.bitFlip tgt y ctrl = true := by
        rw [QuantumInformation.bitFlip_ne y hct, hy]
      simp only [↓reduceIte, hctrl]
      ext k
      by_cases hk : k = tgt
      · subst hk
        simp [QuantumInformation.bitFlip_same]
      · simp [QuantumInformation.bitFlip_ne _ hk]

/-- Bit-string involution for zero-controlled NOT $C_0 X_{\mathrm{ctrl},\mathrm{tgt}}$. -/
def c0notPerm {n : ℕ} (ctrl tgt : Fin n) (y : Fin n → Bool) : Fin n → Bool :=
  if ctrl = tgt then y else if !y ctrl then QuantumInformation.bitFlip tgt y else y

lemma c0notPerm_def {n : ℕ} (ctrl tgt : Fin n) (y : Fin n → Bool) :
    c0notPerm ctrl tgt y =
      if ctrl = tgt then y else if !y ctrl then QuantumInformation.bitFlip tgt y else y := by rfl

@[simp, grind =] lemma c0notPerm_apply {n : ℕ} (ctrl tgt : Fin n) (y : Fin n → Bool) (k : Fin n) :
    c0notPerm ctrl tgt y k =
      if ctrl = tgt then y k
      else if !y ctrl then QuantumInformation.bitFlip tgt y k else y k := by
  rw [c0notPerm_def]; split_ifs <;> rfl

/-- Involutivity of the zero-controlled-NOT bit-string permutation `c0notPerm`. -/
theorem c0notPerm_involutive {n : ℕ} (ctrl tgt : Fin n) :
    Function.Involutive (c0notPerm ctrl tgt) := by
  intro y
  by_cases hct : ctrl = tgt
  · simp [c0notPerm_def, hct]
  · simp only [c0notPerm_def, hct, ↓reduceIte]
    cases hy : y ctrl
    · have hctrl : QuantumInformation.bitFlip tgt y ctrl = false := by
        rw [QuantumInformation.bitFlip_ne y hct, hy]
      simp only [Bool.not_false, ↓reduceIte, hctrl]
      ext k
      by_cases hk : k = tgt
      · subst hk
        simp [QuantumInformation.bitFlip_same]
      · simp [QuantumInformation.bitFlip_ne _ hk]
    · simp [hy]

/-- Controlled-NOT gate $CX_{\mathrm{ctrl},\mathrm{tgt}} = \ket{0}\bra{0}\otimes I +
\ket{1}\bra{1}\otimes X$ on `QuantumInformation.QubitSpace n`. -/
noncomputable def cnotOp {n : ℕ} (ctrl tgt : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun y ↦ ψ.ofLp (cnotPerm ctrl tgt y)
  map_add' ψ φ := by ext y; simp
  map_smul' c ψ := by ext y; simp

lemma cnotOp_def {n : ℕ} (ctrl tgt : Fin n) :
    cnotOp ctrl tgt =
      { toFun := fun ψ ↦ WithLp.toLp 2 fun y ↦ ψ.ofLp (cnotPerm ctrl tgt y)
        map_add' := fun ψ φ ↦ by ext y; simp
        map_smul' := fun c ψ ↦ by ext y; simp } := by rfl

@[simp, grind =] lemma cnotOp_apply {n : ℕ} (ctrl tgt : Fin n)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    (cnotOp ctrl tgt ψ).ofLp y = ψ.ofLp (cnotPerm ctrl tgt y) := by rfl

/-- Action of `cnotOp` on computational basis states. -/
@[simp] theorem cnotOp_ket {n : ℕ} (ctrl tgt : Fin n) (x : Fin n → Bool) :
    cnotOp ctrl tgt (QuantumInformation.ket x) =
      QuantumInformation.ket (cnotPerm ctrl tgt x) := by
  ext y
  rw [cnotOp_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  by_cases hy : y = cnotPerm ctrl tgt x
  · subst hy
    rw [cnotPerm_involutive ctrl tgt x]
    simp
  · have hne : cnotPerm ctrl tgt y ≠ x := fun heq ↦ hy <| by
      rw [← heq, cnotPerm_involutive]
    simp [hne, hy]

@[simp] theorem cnotOp_comp_self {n : ℕ} (ctrl tgt : Fin n) :
    cnotOp ctrl tgt ∘ₗ cnotOp ctrl tgt = LinearMap.id := by
  ext ψ y
  simp [cnotPerm_involutive ctrl tgt y]

theorem inner_cnotOp {n : ℕ} (ctrl tgt : Fin n)
    (ψ φ : QuantumInformation.QubitSpace n) :
    ⟪cnotOp ctrl tgt ψ, cnotOp ctrl tgt φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := (cnotPerm_involutive ctrl tgt).toPerm
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun y _ ↦ ?_
  rfl

@[simp] theorem norm_cnotOp {n : ℕ} (ctrl tgt : Fin n)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖cnotOp ctrl tgt ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_cnotOp, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Zero-controlled NOT gate $C_0 X_{\mathrm{ctrl},\mathrm{tgt}} = \ket{0}\bra{0}\otimes X +
\ket{1}\bra{1}\otimes I$ on `QuantumInformation.QubitSpace n`. -/
noncomputable def c0notOp {n : ℕ} (ctrl tgt : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun y ↦ ψ.ofLp (c0notPerm ctrl tgt y)
  map_add' ψ φ := by ext y; simp
  map_smul' c ψ := by ext y; simp

lemma c0notOp_def {n : ℕ} (ctrl tgt : Fin n) :
    c0notOp ctrl tgt =
      { toFun := fun ψ ↦ WithLp.toLp 2 fun y ↦ ψ.ofLp (c0notPerm ctrl tgt y)
        map_add' := fun ψ φ ↦ by ext y; simp
        map_smul' := fun c ψ ↦ by ext y; simp } := by rfl

@[simp, grind =] lemma c0notOp_apply {n : ℕ} (ctrl tgt : Fin n)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    (c0notOp ctrl tgt ψ).ofLp y = ψ.ofLp (c0notPerm ctrl tgt y) := by rfl

/-- Action of `c0notOp` on computational basis states. -/
@[simp] theorem c0notOp_ket {n : ℕ} (ctrl tgt : Fin n) (x : Fin n → Bool) :
    c0notOp ctrl tgt (QuantumInformation.ket x) =
      QuantumInformation.ket (c0notPerm ctrl tgt x) := by
  ext y
  rw [c0notOp_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  by_cases hy : y = c0notPerm ctrl tgt x
  · subst hy
    rw [c0notPerm_involutive ctrl tgt x]
    simp
  · have hne : c0notPerm ctrl tgt y ≠ x := fun heq ↦ hy <| by
      rw [← heq, c0notPerm_involutive]
    simp [hne, hy]

@[simp] theorem c0notOp_comp_self {n : ℕ} (ctrl tgt : Fin n) :
    c0notOp ctrl tgt ∘ₗ c0notOp ctrl tgt = LinearMap.id := by
  ext ψ y
  simp [c0notPerm_involutive ctrl tgt y]

theorem inner_c0notOp {n : ℕ} (ctrl tgt : Fin n)
    (ψ φ : QuantumInformation.QubitSpace n) :
    ⟪c0notOp ctrl tgt ψ, c0notOp ctrl tgt φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := (c0notPerm_involutive ctrl tgt).toPerm
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun y _ ↦ ?_
  rfl

@[simp] theorem norm_c0notOp {n : ℕ} (ctrl tgt : Fin n)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖c0notOp ctrl tgt ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_c0notOp, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Left circuit decomposition of Fig. 1:
$C_0 X_{\mathrm{ctrl},\mathrm{tgt}} = X_{\mathrm{tgt}} \cdot CX_{\mathrm{ctrl},\mathrm{tgt}}$. -/
theorem c0notOp_eq_pauliX_comp_cnotOp {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt) :
    c0notOp ctrl tgt = (pauliX tgt).toLinearMap ∘ₗ cnotOp ctrl tgt := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  rw [c0notOp_apply, LinearMap.comp_apply, pauliX_toLinearMap,
    QuantumInformation.pauliXOp_apply, cnotOp_apply]
  have heq : c0notPerm ctrl tgt y = cnotPerm ctrl tgt (QuantumInformation.bitFlip tgt y) := by
    have hctrl : QuantumInformation.bitFlip tgt y ctrl = y ctrl :=
      QuantumInformation.bitFlip_ne y h
    simp only [c0notPerm, cnotPerm, h, ↓reduceIte, hctrl]
    cases hy : y ctrl
    · simp
    · ext k
      by_cases hk : k = tgt
      · subst hk; simp [QuantumInformation.bitFlip_same]
      · simp [QuantumInformation.bitFlip_ne _ hk]
  rw [heq]

/-- Commuted Fig. 1 decomposition:
$C_0 X_{\mathrm{ctrl},\mathrm{tgt}} = CX_{\mathrm{ctrl},\mathrm{tgt}} \cdot X_{\mathrm{tgt}}$. -/
theorem c0notOp_eq_cnotOp_comp_pauliX {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt) :
    c0notOp ctrl tgt = cnotOp ctrl tgt ∘ₗ (pauliX tgt).toLinearMap := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  rw [c0notOp_apply, LinearMap.comp_apply, cnotOp_apply, pauliX_toLinearMap,
    QuantumInformation.pauliXOp_apply]
  have heq : c0notPerm ctrl tgt y = QuantumInformation.bitFlip tgt (cnotPerm ctrl tgt y) := by
    simp only [c0notPerm, cnotPerm, h, ↓reduceIte]
    cases hy : y ctrl
    · simp
    · ext k
      by_cases hk : k = tgt
      · subst hk; simp [QuantumInformation.bitFlip_same]
      · simp [QuantumInformation.bitFlip_ne _ hk]
  rw [heq]

/-- Controlled-$Z$ gate $CZ_{\mathrm{ctrl},\mathrm{tgt}} = \ket{0}\bra{0}\otimes I +
\ket{1}\bra{1}\otimes Z$ on `QuantumInformation.QubitSpace n`. -/
noncomputable def czOp {n : ℕ} (ctrl tgt : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun y ↦ (if y ctrl && y tgt then (-1 : ℂ) else 1) * ψ.ofLp y
  map_add' ψ φ := by ext y; simp [mul_add]
  map_smul' c ψ := by ext y; simp [mul_left_comm]

lemma czOp_def {n : ℕ} (ctrl tgt : Fin n) :
    czOp ctrl tgt =
      { toFun := fun ψ ↦ WithLp.toLp 2 fun y ↦ (if y ctrl && y tgt then (-1 : ℂ) else 1) * ψ.ofLp y
        map_add' := fun ψ φ ↦ by ext y; simp [mul_add]
        map_smul' := fun c ψ ↦ by ext y; simp [mul_left_comm] } := by rfl

@[simp, grind =] lemma czOp_apply {n : ℕ} (ctrl tgt : Fin n)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    (czOp ctrl tgt ψ).ofLp y = (if y ctrl && y tgt then (-1 : ℂ) else 1) * ψ.ofLp y := by rfl

@[simp] theorem czOp_ket {n : ℕ} (ctrl tgt : Fin n) (x : Fin n → Bool) :
    czOp ctrl tgt (QuantumInformation.ket x) =
      (if x ctrl && x tgt then (-1 : ℂ) else 1) • QuantumInformation.ket x := by
  ext y
  rw [czOp_apply, PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply]
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

@[simp] theorem czOp_comp_self {n : ℕ} (ctrl tgt : Fin n) :
    czOp ctrl tgt ∘ₗ czOp ctrl tgt = LinearMap.id := by
  ext ψ y
  rw [LinearMap.comp_apply, czOp_apply, czOp_apply, ← mul_assoc]
  cases y ctrl <;> cases y tgt <;> simp

/-- Zero-controlled-$Z$ gate $C_0 Z_{\mathrm{ctrl},\mathrm{tgt}} = \ket{0}\bra{0}\otimes Z +
\ket{1}\bra{1}\otimes I$ on `QuantumInformation.QubitSpace n`. -/
noncomputable def c0zOp {n : ℕ} (ctrl tgt : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun y ↦ (if (!y ctrl) && y tgt then (-1 : ℂ) else 1) * ψ.ofLp y
  map_add' ψ φ := by ext y; simp [mul_add]
  map_smul' c ψ := by ext y; simp [mul_left_comm]

lemma c0zOp_def {n : ℕ} (ctrl tgt : Fin n) :
    c0zOp ctrl tgt =
      { toFun := fun ψ ↦
          WithLp.toLp 2 fun y ↦ (if (!y ctrl) && y tgt then (-1 : ℂ) else 1) * ψ.ofLp y
        map_add' := fun ψ φ ↦ by ext y; simp [mul_add]
        map_smul' := fun c ψ ↦ by ext y; simp [mul_left_comm] } := by rfl

@[simp, grind =] lemma c0zOp_apply {n : ℕ} (ctrl tgt : Fin n)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    (c0zOp ctrl tgt ψ).ofLp y = (if (!y ctrl) && y tgt then (-1 : ℂ) else 1) * ψ.ofLp y := by rfl

@[simp] theorem c0zOp_ket {n : ℕ} (ctrl tgt : Fin n) (x : Fin n → Bool) :
    c0zOp ctrl tgt (QuantumInformation.ket x) =
      (if (!x ctrl) && x tgt then (-1 : ℂ) else 1) • QuantumInformation.ket x := by
  ext y
  rw [c0zOp_apply, PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply]
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

@[simp] theorem c0zOp_comp_self {n : ℕ} (ctrl tgt : Fin n) :
    c0zOp ctrl tgt ∘ₗ c0zOp ctrl tgt = LinearMap.id := by
  ext ψ y
  rw [LinearMap.comp_apply, c0zOp_apply, c0zOp_apply, ← mul_assoc]
  cases y ctrl <;> cases y tgt <;> simp

/-- Right circuit decomposition of Fig. 1:
$C_0 Z_{\mathrm{ctrl},\mathrm{tgt}} = Z_{\mathrm{tgt}} \cdot CZ_{\mathrm{ctrl},\mathrm{tgt}}$. -/
theorem c0zOp_eq_pauliZ_comp_czOp {n : ℕ} (ctrl tgt : Fin n) :
    c0zOp ctrl tgt = (pauliZ tgt).toLinearMap ∘ₗ czOp ctrl tgt := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  rw [c0zOp_apply, LinearMap.comp_apply, pauliZ_toLinearMap, QuantumInformation.pauliZOp_apply,
    czOp_apply, ← mul_assoc]
  cases y ctrl <;> cases y tgt <;> simp

/-- Commuted Fig. 1 right decomposition:
$C_0 Z_{\mathrm{ctrl},\mathrm{tgt}} = CZ_{\mathrm{ctrl},\mathrm{tgt}} \cdot Z_{\mathrm{tgt}}$. -/
theorem c0zOp_eq_czOp_comp_pauliZ {n : ℕ} (ctrl tgt : Fin n) :
    c0zOp ctrl tgt = czOp ctrl tgt ∘ₗ (pauliZ tgt).toLinearMap := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  rw [c0zOp_apply, LinearMap.comp_apply, czOp_apply, pauliZ_toLinearMap,
    QuantumInformation.pauliZOp_apply, ← mul_assoc]
  cases y ctrl <;> cases y tgt <;> simp

/-- Middle circuit decomposition of Fig. 1:
$C_0 X_{\mathrm{ctrl},\mathrm{tgt}} = X_{\mathrm{ctrl}} \cdot CX_{\mathrm{ctrl},\mathrm{tgt}} \cdot
X_{\mathrm{ctrl}}$ for $\mathrm{ctrl} \ne \mathrm{tgt}$. -/
theorem c0notOp_eq_pauliX_ctrl_conj_cnotOp {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt) :
    (pauliX ctrl).toLinearMap ∘ₗ cnotOp ctrl tgt ∘ₗ (pauliX ctrl).toLinearMap =
      c0notOp ctrl tgt := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pauliX_toLinearMap,
    QuantumInformation.pauliXOp_apply, cnotOp_apply, QuantumInformation.pauliXOp_apply,
    c0notOp_apply]
  have hbit : QuantumInformation.bitFlip ctrl
      (cnotPerm ctrl tgt (QuantumInformation.bitFlip ctrl y)) = c0notPerm ctrl tgt y := by
    simp only [cnotPerm, c0notPerm, h, ↓reduceIte, QuantumInformation.bitFlip_same]
    cases hy : y ctrl
    · simp only [Bool.not_false, ↓reduceIte]
      rw [QuantumInformation.bitFlip_comm, QuantumInformation.bitFlip_bitFlip]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        QuantumInformation.bitFlip_bitFlip]
  rw [hbit]

/-- Middle circuit decomposition of Fig. 1:
$C_0 Z_{\mathrm{ctrl},\mathrm{tgt}} = X_{\mathrm{ctrl}} \cdot CZ_{\mathrm{ctrl},\mathrm{tgt}} \cdot
X_{\mathrm{ctrl}}$ for $\mathrm{ctrl} \ne \mathrm{tgt}$. -/
theorem c0zOp_eq_pauliX_ctrl_conj_czOp {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt) :
    (pauliX ctrl).toLinearMap ∘ₗ czOp ctrl tgt ∘ₗ (pauliX ctrl).toLinearMap =
      c0zOp ctrl tgt := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pauliX_toLinearMap,
    QuantumInformation.pauliXOp_apply, czOp_apply, QuantumInformation.pauliXOp_apply,
    c0zOp_apply, QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne y h.symm,
    QuantumInformation.bitFlip_bitFlip]

/-- Single-qubit Hadamard gate $H_j = \frac{1}{\sqrt{2}}(X_j + Z_j)$ on site $j$. -/
noncomputable def hadamardOp {n : ℕ} (j : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ((pauliX j).toLinearMap + (pauliZ j).toLinearMap)

lemma hadamardOp_def {n : ℕ} (j : Fin n) :
    hadamardOp j =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
        ((pauliX j).toLinearMap + (pauliZ j).toLinearMap) := by rfl

@[simp, grind =] lemma hadamardOp_apply {n : ℕ} (j : Fin n)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    (hadamardOp j ψ).ofLp y =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (QuantumInformation.bitFlip j y) +
          (QuantumInformation.bitSpin (y j) : ℂ) * ψ.ofLp y) := by
  rw [hadamardOp_def, LinearMap.smul_apply, LinearMap.add_apply, PiLp.smul_apply, PiLp.add_apply,
    pauliX_toLinearMap, pauliZ_toLinearMap, QuantumInformation.pauliXOp_apply,
    QuantumInformation.pauliZOp_apply, smul_eq_mul]

private lemma inv_sqrt_two_sq_complex :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma pauliX_comp_pauliZ_add {n : ℕ} (j : Fin n) :
    (pauliX j).toLinearMap ∘ₗ (pauliZ j).toLinearMap +
      (pauliZ j).toLinearMap ∘ₗ (pauliX j).toLinearMap = 0 := by
  ext ψ y
  rw [LinearMap.add_apply, LinearMap.zero_apply, PiLp.add_apply, PiLp.zero_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, pauliX_toLinearMap, pauliZ_toLinearMap,
    QuantumInformation.pauliXOp_apply, QuantumInformation.pauliZOp_apply,
    QuantumInformation.pauliZOp_apply, QuantumInformation.pauliXOp_apply,
    QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not]
  push_cast
  ring

@[simp] theorem hadamardOp_comp_self {n : ℕ} (j : Fin n) :
    hadamardOp j ∘ₗ hadamardOp j = LinearMap.id := by
  have hXX : (pauliX j).toLinearMap ∘ₗ (pauliX j).toLinearMap = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul]
    have h1 : pauliX j * pauliX j = 1 := by ext <;> simp
    rw [h1, map_one]; rfl
  have hZZ : (pauliZ j).toLinearMap ∘ₗ (pauliZ j).toLinearMap = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul]
    have h1 : pauliZ j * pauliZ j = 1 := by ext <;> simp
    rw [h1, map_one]; rfl
  rw [hadamardOp_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, inv_sqrt_two_sq_complex,
    LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, hXX, hZZ]
  have hanti := pauliX_comp_pauliZ_add j
  ext ψ y
  have h0 := congrArg (fun φ : QuantumInformation.QubitSpace n ↦ φ.ofLp y)
    (DFunLike.congr_fun hanti ψ)
  simp only [LinearMap.add_apply, LinearMap.zero_apply, PiLp.add_apply, PiLp.zero_apply] at h0
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul]
  linear_combination ((2 : ℂ)⁻¹) * h0

theorem hadamardOp_conj_pauliX {n : ℕ} (j : Fin n) :
    hadamardOp j ∘ₗ (pauliX j).toLinearMap ∘ₗ hadamardOp j = (pauliZ j).toLinearMap := by
  ext ψ y
  simp only [LinearMap.comp_apply, hadamardOp_apply, pauliX_toLinearMap, pauliZ_toLinearMap,
    QuantumInformation.pauliXOp_apply, QuantumInformation.pauliZOp_apply]
  have hff : QuantumInformation.bitFlip j (QuantumInformation.bitFlip j y) = y := by
    ext k; by_cases hk : k = j
    · subst hk; simp [QuantumInformation.bitFlip_same]
    · simp [QuantumInformation.bitFlip_ne _ hk]
  rw [hff, QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not]
  push_cast
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    simpa [Complex.ofReal_inv] using inv_sqrt_two_sq_complex
  cases y j <;> simp
  · linear_combination (2 * ψ.ofLp y) * hsq
  · linear_combination (-2 * ψ.ofLp y) * hsq

theorem hadamardOp_conj_pauliZ {n : ℕ} (j : Fin n) :
    hadamardOp j ∘ₗ (pauliZ j).toLinearMap ∘ₗ hadamardOp j = (pauliX j).toLinearMap := by
  have h := congrArg (fun f ↦ hadamardOp j ∘ₗ f ∘ₗ hadamardOp j) (hadamardOp_conj_pauliX j)
  have hl : hadamardOp j ∘ₗ (hadamardOp j ∘ₗ (pauliX j).toLinearMap ∘ₗ hadamardOp j) ∘ₗ
      hadamardOp j = (pauliX j).toLinearMap := by
    calc
      hadamardOp j ∘ₗ (hadamardOp j ∘ₗ (pauliX j).toLinearMap ∘ₗ hadamardOp j) ∘ₗ hadamardOp j
        = (hadamardOp j ∘ₗ hadamardOp j) ∘ₗ (pauliX j).toLinearMap ∘ₗ
            (hadamardOp j ∘ₗ hadamardOp j) := by rfl
      _ = (pauliX j).toLinearMap := by simp [hadamardOp_comp_self]
  exact (hl.symm.trans h).symm

theorem inner_hadamardOp {n : ℕ} (j : Fin n) (ψ φ : QuantumInformation.QubitSpace n) :
    ⟪hadamardOp j ψ, hadamardOp j φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have hself : ∀ u v : QuantumInformation.QubitSpace n,
      ⟪hadamardOp j u, v⟫_ℂ = ⟪u, hadamardOp j v⟫_ℂ := by
    intro u v
    rw [hadamardOp_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.add_apply, inner_smul_left, inner_add_left, inner_smul_right, inner_add_right,
      Complex.conj_ofReal]
    congr 1
    have hX : ⟪(pauliX j).toLinearMap u, v⟫_ℂ = ⟪u, (pauliX j).toLinearMap v⟫_ℂ := by
      rw [← (pauliX j).inner_toLinearMap ((pauliX j).toLinearMap u) v]
      have h1 : pauliX j * pauliX j = 1 := by ext <;> simp
      have h2 := congrArg PauliOp.toLinearMap h1
      rw [map_mul, map_one] at h2
      have hXX : (pauliX j).toLinearMap ((pauliX j).toLinearMap u) = u := DFunLike.congr_fun h2 u
      rw [hXX]
    have hZ : ⟪(pauliZ j).toLinearMap u, v⟫_ℂ = ⟪u, (pauliZ j).toLinearMap v⟫_ℂ := by
      rw [← (pauliZ j).inner_toLinearMap ((pauliZ j).toLinearMap u) v]
      have h1 : pauliZ j * pauliZ j = 1 := by ext <;> simp
      have h2 := congrArg PauliOp.toLinearMap h1
      rw [map_mul, map_one] at h2
      have hZZ : (pauliZ j).toLinearMap ((pauliZ j).toLinearMap u) = u := DFunLike.congr_fun h2 u
      rw [hZZ]
    rw [hX, hZ]
  rw [hself, ← LinearMap.comp_apply, hadamardOp_comp_self, LinearMap.id_apply]

@[simp] theorem norm_hadamardOp {n : ℕ} (j : Fin n) (ψ : QuantumInformation.QubitSpace n) :
    ‖hadamardOp j ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_hadamardOp, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

end CliffordGates

section CoherentZRotations

/-- Pure-$Z$ Pauli operator $Z^{\mathbf{c}} \in \mathcal{G}_n$ with Boolean support
$\mathbf{c} : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def pauliZBool {n : ℕ} (c : Fin n → Bool) : PauliOp n where
  phase := 0
  xVec _ := false
  zVec := c

lemma pauliZBool_def {n : ℕ} (c : Fin n → Bool) :
    pauliZBool c = { phase := 0, xVec := fun _ ↦ false, zVec := c } := by rfl

@[simp, grind =] lemma pauliZBool_phase {n : ℕ} (c : Fin n → Bool) :
    (pauliZBool c).phase = 0 := by rfl

@[simp, grind =] lemma pauliZBool_xVec {n : ℕ} (c : Fin n → Bool) (j : Fin n) :
    (pauliZBool c).xVec j = false := by rfl

@[simp, grind =] lemma pauliZBool_zVec {n : ℕ} (c : Fin n → Bool) (j : Fin n) :
    (pauliZBool c).zVec j = c j := by rfl

@[simp] lemma pauliZBool_mul_self {n : ℕ} (c : Fin n → Bool) :
    pauliZBool c * pauliZBool c = 1 := by ext <;> simp [pauliZBool]

/-- Eigenvalue $(-1)^{\mathbf{c} \cdot \mathbf{x}} \in \{1, -1\} \subset \mathbb{R}$ of
$Z^{\mathbf{c}}$ on computational basis state $\ket{\mathbf{x}}$. -/
def zParitySign {n : ℕ} (c x : Fin n → Bool) : ℝ :=
  if Even (Finset.univ.filter fun j : Fin n ↦ c j && x j).card then 1 else -1

lemma zParitySign_def {n : ℕ} (c x : Fin n → Bool) :
    zParitySign c x =
      if Even (Finset.univ.filter fun j : Fin n ↦ c j && x j).card then 1 else -1 := by rfl

@[simp] lemma zParitySign_sq {n : ℕ} (c x : Fin n → Bool) :
    zParitySign c x * zParitySign c x = 1 := by
  rw [zParitySign_def]; split_ifs <;> norm_num

lemma pauliZBool_toLinearMap_apply {n : ℕ} (c : Fin n → Bool)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    ((pauliZBool c).toLinearMap ψ).ofLp y = (zParitySign c y : ℂ) * ψ.ofLp y := by
  rw [PauliOp.toLinearMap_apply, pauliZBool_phase, phaseFactor_zero, one_mul, zParitySign_def]
  have hx : (fun j : Fin n ↦ xor (y j) ((pauliZBool c).xVec j)) = y := by ext j; simp
  have hf : (Finset.univ.filter fun j : Fin n ↦
      (pauliZBool c).zVec j && xor (y j) ((pauliZBool c).xVec j)) =
      Finset.univ.filter fun j : Fin n ↦ c j && y j := by
    ext j; simp
  rw [hx, hf]
  by_cases he : Even (Finset.univ.filter fun j : Fin n ↦ c j && y j).card
  · simp only [he, ↓reduceIte, he.neg_one_pow]; norm_num
  · have ho : Odd (Finset.univ.filter fun j : Fin n ↦ c j && y j).card :=
      Nat.not_even_iff_odd.mp he
    simp only [he, ↓reduceIte, ho.neg_one_pow]; push_cast; rfl

/-- Multi-qubit coherent $Z$-rotation operator
$\exp(i\phi Z^{\mathbf{c}}) = \cos(\phi) I + i \sin(\phi) Z^{\mathbf{c}}$. -/
noncomputable def multiZRot {n : ℕ} (c : Fin n → Bool) (φ : ℝ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  (Real.cos φ : ℂ) • LinearMap.id + (Complex.I * (Real.sin φ : ℂ)) • (pauliZBool c).toLinearMap

lemma multiZRot_def {n : ℕ} (c : Fin n → Bool) (φ : ℝ) :
    multiZRot c φ =
      (Real.cos φ : ℂ) • LinearMap.id +
        (Complex.I * (Real.sin φ : ℂ)) • (pauliZBool c).toLinearMap := by rfl

@[simp, grind =] theorem multiZRot_apply {n : ℕ} (c : Fin n → Bool) (φ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    (multiZRot c φ ψ).ofLp y =
      Complex.exp (Complex.I * (φ : ℂ) * (zParitySign c y : ℂ)) * ψ.ofLp y := by
  rw [multiZRot_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    pauliZBool_toLinearMap_apply, smul_eq_mul, smul_eq_mul]
  have harg : Complex.I * (φ : ℂ) * (zParitySign c y : ℂ) =
      (((φ * zParitySign c y : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_mul_I, zParitySign_def]
  split_ifs
  · push_cast; simp only [mul_one]; ring
  · push_cast; simp only [mul_neg, mul_one, Complex.cos_neg, Complex.sin_neg]; ring

@[simp] theorem multiZRot_ket {n : ℕ} (c : Fin n → Bool) (φ : ℝ) (x : Fin n → Bool) :
    multiZRot c φ (QuantumInformation.ket x) =
      Complex.exp (Complex.I * (φ : ℂ) * (zParitySign c x : ℂ)) • QuantumInformation.ket x := by
  ext y
  rw [multiZRot_apply, PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply]
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

@[simp] theorem multiZRot_zero {n : ℕ} (c : Fin n → Bool) :
    multiZRot c 0 = LinearMap.id := by
  ext ψ y; simp

theorem multiZRot_add {n : ℕ} (c : Fin n → Bool) (φ₁ φ₂ : ℝ) :
    multiZRot c (φ₁ + φ₂) = multiZRot c φ₁ ∘ₗ multiZRot c φ₂ := by
  ext ψ y
  rw [multiZRot_apply, LinearMap.comp_apply, multiZRot_apply, multiZRot_apply, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; push_cast; ring

@[simp] theorem multiZRot_comp_neg {n : ℕ} (c : Fin n → Bool) (φ : ℝ) :
    multiZRot c φ ∘ₗ multiZRot c (-φ) = LinearMap.id := by
  rw [← multiZRot_add, add_neg_cancel, multiZRot_zero]

theorem inner_multiZRot {n : ℕ} (c : Fin n → Bool) (φ : ℝ)
    (ψ χ : QuantumInformation.QubitSpace n) :
    ⟪multiZRot c φ ψ, multiZRot c φ χ⟫_ℂ = ⟪ψ, χ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, multiZRot_apply, multiZRot_apply, map_mul,
    ← Complex.exp_conj]
  have h1 :
      Complex.exp (Complex.I * (φ : ℂ) * (zParitySign c y : ℂ)) *
        Complex.exp ((starRingEnd ℂ) (Complex.I * (φ : ℂ) * (zParitySign c y : ℂ))) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    simp [Complex.conj_ofReal]
  calc
    Complex.exp (Complex.I * (φ : ℂ) * (zParitySign c y : ℂ)) * χ.ofLp y *
        (Complex.exp ((starRingEnd ℂ) (Complex.I * (φ : ℂ) * (zParitySign c y : ℂ))) *
          (starRingEnd ℂ) (ψ.ofLp y))
      = (Complex.exp (Complex.I * (φ : ℂ) * (zParitySign c y : ℂ)) *
          Complex.exp ((starRingEnd ℂ) (Complex.I * (φ : ℂ) * (zParitySign c y : ℂ)))) *
        (χ.ofLp y * (starRingEnd ℂ) (ψ.ofLp y)) := by ring
    _ = χ.ofLp y * (starRingEnd ℂ) (ψ.ofLp y) := by rw [h1, one_mul]

@[simp] theorem norm_multiZRot {n : ℕ} (c : Fin n → Bool) (φ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖multiZRot c φ ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_multiZRot, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Single-qubit coherent $Z$-rotation operator $\exp(-i\theta Z_j)$ on site $j$. -/
noncomputable def pauliZRot {n : ℕ} (j : Fin n) (θ : ℝ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  multiZRot (fun i ↦ decide (i = j)) (-θ)

lemma pauliZRot_def {n : ℕ} (j : Fin n) (θ : ℝ) :
    pauliZRot j θ = multiZRot (fun i ↦ decide (i = j)) (-θ) := by rfl

private lemma zParitySign_single {n : ℕ} (j : Fin n) (y : Fin n → Bool) :
    zParitySign (fun i ↦ decide (i = j)) y = QuantumInformation.bitSpin (y j) := by
  rw [zParitySign_def]
  cases hy : y j
  · have hf : (Finset.univ.filter fun i : Fin n ↦ decide (i = j) && y i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by by_cases hij : i = j <;> simp [hij, hy]
    rw [hf, Finset.card_empty]; simp
  · have hf : (Finset.univ.filter fun i : Fin n ↦ decide (i = j) && y i) = {j} := by
      ext i; by_cases hij : i = j <;> simp [hij, hy]
    rw [hf, Finset.card_singleton]; simp

@[simp, grind =] theorem pauliZRot_apply {n : ℕ} (j : Fin n) (θ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    (pauliZRot j θ ψ).ofLp y =
      Complex.exp (-Complex.I * (θ : ℂ) * (QuantumInformation.bitSpin (y j) : ℂ)) * ψ.ofLp y := by
  rw [pauliZRot_def, multiZRot_apply, zParitySign_single]
  congr 2; push_cast; ring

@[simp] theorem pauliZRot_ket {n : ℕ} (j : Fin n) (θ : ℝ) (x : Fin n → Bool) :
    pauliZRot j θ (QuantumInformation.ket x) =
      Complex.exp (-Complex.I * (θ : ℂ) * (QuantumInformation.bitSpin (x j) : ℂ)) •
        QuantumInformation.ket x := by
  ext y
  rw [pauliZRot_apply, PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply]
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

/-- Euler linear combination for the single-qubit coherent $Z$-rotation $\exp(-i\theta Z_j)$. -/
theorem pauliZRot_eq_euler {n : ℕ} (j : Fin n) (θ : ℝ) :
    pauliZRot j θ =
      (Real.cos θ : ℂ) • LinearMap.id -
        (Complex.I * (Real.sin θ : ℂ)) • (pauliZ j).toLinearMap := by
  have hpz : pauliZBool (fun i : Fin n ↦ decide (i = j)) = pauliZ j := by
    ext <;> simp [pauliZBool]
  rw [pauliZRot_def, multiZRot_def, hpz, Real.cos_neg, Real.sin_neg]
  ext ψ y
  simp [sub_eq_add_neg]

end CoherentZRotations

end Papers.arxiv_2507_10395
