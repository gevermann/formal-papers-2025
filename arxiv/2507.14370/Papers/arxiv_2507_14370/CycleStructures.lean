module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Andrew Connelly, Mason
   Lovejoy-Johnson, "Affine Equivalence in the Clifford Hierarchy", arXiv:2507.14370,
   https://arxiv.org/abs/2507.14370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14370.CliffordGates
public import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Structures and Controlled Gates in the Clifford Hierarchy

This module formalizes Section 5 of `arXiv:2507.14370` unconditionally under standard Lean axioms:
- Anderson & Weippert (`Theorem \ref{ctrlCH}`, L467): if $C(U) \in \mathcal{CH}$ then
  $U \in \mathcal{CH}$ and $U^{2^k} = I$ for some $k \in \mathbb{N}$;
- Cycle structure binary matrices (Def L354) and the rank lower bound
  $\lceil \log_2 k \rceil \le \mathrm{rank}$ (L389);
- `Lemma \ref{rreLem}` (L430) via `TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce`;
- `Lemma \ref{const}` (L434): constant row $\iff$ controlled/anticontrolled permutation;
- `Theorem \ref{kcycles}` (L425), `Corollary \ref{CorCS}` (L471), `Corollary \ref{CorCS2}` (L477),
  and `Lemma \ref{lem:CS3}` (L481) for both affine conjugacy and two-sided affine equivalence.
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.BitString

/-! ### Block-Diagonal Unitaries and Anderson–Weippert (`Theorem \ref{ctrlCH}`, L467) -/

/-- Block-diagonal `(n + 1)`-qubit unitary $|0\rangle\langle 0| \otimes U_0 + |1\rangle\langle 1|
\otimes U_1$ with wire `0` as the block selector. -/
noncomputable def blockDiagUnitary {n : ℕ} (U₀ U₁ : QubitUnitary n) : QubitUnitary (n + 1) :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then
        if x 0 then U₁.1 (Fin.tail y) (Fin.tail x)
        else U₀.1 (Fin.tail y) (Fin.tail x)
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    let M : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ :=
      Matrix.of fun y x =>
        if y 0 = x 0 then
          if x 0 then U₁.1 (Fin.tail y) (Fin.tail x)
          else U₀.1 (Fin.tail y) (Fin.tail x)
        else 0
    change Mᴴ * M = 1
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases h0 : y 0 = x 0
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z : Fin (n + 1) → Bool => z 0 = x 0)]
      have hzero : ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) → Bool => ¬ z 0 = x 0),
          Mᴴ y z * M z x = 0 := by
        apply Finset.sum_eq_zero; intro z hz
        have hne : z 0 ≠ x 0 := (Finset.mem_filter.mp hz).2
        simp [M, hne]
      rw [hzero, add_zero]
      have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) → Bool => z 0 = x 0),
          Mᴴ y z * M z x =
          ∑ v : Fin n → Bool,
            (if x 0 then U₁.1ᴴ (Fin.tail y) v * U₁.1 v (Fin.tail x)
             else U₀.1ᴴ (Fin.tail y) v * U₀.1 v (Fin.tail x)) := by
        refine Finset.sum_bij (fun z _ => Fin.tail z) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro z₁ hz₁ z₂ hz₂ htail
          have h1 := (Finset.mem_filter.mp hz₁).2
          have h2 := (Finset.mem_filter.mp hz₂).2
          rw [← Fin.cons_self_tail z₁, ← Fin.cons_self_tail z₂, h1, h2, htail]
        · intro v _
          exact ⟨Fin.cons (x 0) v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            Fin.tail_cons _ _⟩
        · intro z hz
          have hzx : z 0 = x 0 := (Finset.mem_filter.mp hz).2
          have hzy : z 0 = y 0 := hzx.trans h0.symm
          simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, hzy, ↓reduceIte]
          cases hx0 : x 0 <;> simp [hx0, h0]
      rw [hbij]
      have hyx_iff : y = x ↔ Fin.tail y = Fin.tail x := by
        constructor
        · intro h; rw [h]
        · intro ht; rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail x, h0, ht]
      rw [if_congr hyx_iff rfl rfl]
      cases hx0 : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hU : (U₀.1ᴴ * U₀.1) (Fin.tail y) (Fin.tail x) =
            (1 : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x) := by
          change (star U₀.1 * U₀.1) (Fin.tail y) (Fin.tail x) = _
          rw [Matrix.mem_unitaryGroup_iff'.mp U₀.2]
        rw [Matrix.mul_apply, Matrix.one_apply] at hU
        exact hU
      · simp only [↓reduceIte]
        have hU : (U₁.1ᴴ * U₁.1) (Fin.tail y) (Fin.tail x) =
            (1 : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x) := by
          change (star U₁.1 * U₁.1) (Fin.tail y) (Fin.tail x) = _
          rw [Matrix.mem_unitaryGroup_iff'.mp U₁.2]
        rw [Matrix.mul_apply, Matrix.one_apply] at hU
        exact hU
    · have hyx : y ≠ x := fun h => h0 (congr_fun h 0)
      simp only [hyx, ↓reduceIte]
      apply Finset.sum_eq_zero; intro z _
      by_cases hzx : z 0 = x 0
      · have hzy : z 0 ≠ y 0 := fun h => h0 (h.symm.trans hzx)
        simp [M, hzy]
      · simp [M, hzx]⟩

theorem blockDiagUnitary_apply {n : ℕ} (U₀ U₁ : QubitUnitary n) (y x : Fin (n + 1) → Bool) :
    (blockDiagUnitary U₀ U₁).1 y x =
      if y 0 = x 0 then
        if x 0 then U₁.1 (Fin.tail y) (Fin.tail x)
        else U₀.1 (Fin.tail y) (Fin.tail x)
      else 0 := by
  rfl

theorem controlledUnitary_eq_blockDiag {n : ℕ} (U : QubitUnitary n) :
    controlledUnitary U = blockDiagUnitary 1 U := by
  apply Subtype.ext; ext y x
  rw [controlledUnitary_apply, blockDiagUnitary_apply]
  by_cases h0 : y 0 = x 0
  · simp only [h0, ↓reduceIte]
    cases hx0 : x 0 <;> simp [Matrix.one_apply]
  · simp [h0]

theorem blockDiagUnitary_mul {n : ℕ} (U₀ U₁ V₀ V₁ : QubitUnitary n) :
    blockDiagUnitary U₀ U₁ * blockDiagUnitary V₀ V₁ =
      blockDiagUnitary (U₀ * V₀) (U₁ * V₁) := by
  apply Subtype.ext; ext y x
  rw [unitary_mul_val, Matrix.mul_apply, blockDiagUnitary_apply]
  by_cases h0 : y 0 = x 0
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : Fin (n + 1) → Bool => z 0 = x 0)]
    have hzero : ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) → Bool => ¬ z 0 = x 0),
        (blockDiagUnitary U₀ U₁).1 y z * (blockDiagUnitary V₀ V₁).1 z x = 0 := by
      apply Finset.sum_eq_zero; intro z hz
      have hne : z 0 ≠ x 0 := (Finset.mem_filter.mp hz).2
      simp [blockDiagUnitary_apply, hne]
    rw [hzero, add_zero]
    have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) → Bool => z 0 = x 0),
        (blockDiagUnitary U₀ U₁).1 y z * (blockDiagUnitary V₀ V₁).1 z x =
        ∑ v : Fin n → Bool,
          (if x 0 then U₁.1 (Fin.tail y) v * V₁.1 v (Fin.tail x)
           else U₀.1 (Fin.tail y) v * V₀.1 v (Fin.tail x)) := by
      refine Finset.sum_bij (fun z _ => Fin.tail z) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro z₁ hz₁ z₂ hz₂ htail
        have h1 := (Finset.mem_filter.mp hz₁).2
        have h2 := (Finset.mem_filter.mp hz₂).2
        rw [← Fin.cons_self_tail z₁, ← Fin.cons_self_tail z₂, h1, h2, htail]
      · intro v _
        exact ⟨Fin.cons (x 0) v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          Fin.tail_cons _ _⟩
      · intro z hz
        have hzx : z 0 = x 0 := (Finset.mem_filter.mp hz).2
        have hzy : y 0 = z 0 := h0.trans hzx.symm
        simp only [blockDiagUnitary_apply, hzx, hzy, ↓reduceIte]
        cases hx0 : x 0 <;> simp
    rw [hbij]
    simp only [h0, ↓reduceIte]
    cases hx0 : x 0 <;> simp [Matrix.mul_apply]
  · simp only [h0, ↓reduceIte]
    apply Finset.sum_eq_zero; intro z _
    by_cases hzx : z 0 = x 0
    · have hzy : y 0 ≠ z 0 := fun h => h0 (h.trans hzx)
      simp [blockDiagUnitary_apply, hzy]
    · simp [blockDiagUnitary_apply, hzx]

theorem blockDiagUnitary_inv {n : ℕ} (U₀ U₁ : QubitUnitary n) :
    (blockDiagUnitary U₀ U₁)⁻¹ = blockDiagUnitary U₀⁻¹ U₁⁻¹ := by
  apply Subtype.ext; ext y x
  rw [unitary_inv_val, Matrix.conjTranspose_apply, blockDiagUnitary_apply, blockDiagUnitary_apply]
  by_cases h0 : y 0 = x 0
  · rw [ite_eq_left h0.symm, ite_eq_left h0]
    cases hx0 : x 0
    · rw [h0, hx0]; simp
    · rw [h0, hx0]; simp
  · have h0' : x 0 ≠ y 0 := Ne.symm h0
    simp [h0, h0']

theorem blockDiagUnitary_conj_singleX0 {n : ℕ} (U₀ U₁ : QubitUnitary n) :
    singleX (0 : Fin (n + 1)) * blockDiagUnitary U₀ U₁ * singleX (0 : Fin (n + 1)) =
      blockDiagUnitary U₁ U₀ := by
  have hX0 : singleX (0 : Fin (n + 1)) =
      permUnitaryHom (n + 1) (Equiv.addRight (fun i : Fin (n + 1) => decide (i = 0))) := by
    rw [singleX_eq, pauliXUnitary_eq_permUnitaryHom]
  rw [hX0]
  apply Subtype.ext; ext y x
  rw [unitary_mul_val, mul_permUnitaryHom_apply, unitary_mul_val, permUnitaryHom_mul_apply,
    blockDiagUnitary_apply, blockDiagUnitary_apply]
  let e0 : Fin (n + 1) → Bool := fun i => decide (i = 0)
  have hinv : (Equiv.addRight e0)⁻¹ y = y + e0 := by
    change Equiv.addRight (-e0) y = y + e0
    have hneg : (-e0 : Fin (n + 1) → Bool) = e0 := by
      ext i; exact (add_eq_zero_iff_eq_neg.mp (Cslib.BitString.add_self e0) ▸ rfl)
    simp [Equiv.addRight, hneg]
  rw [hinv]
  change (if (y + e0) 0 = (x + e0) 0 then
    if (x + e0) 0 then U₁.1 (Fin.tail (y + e0)) (Fin.tail (x + e0))
    else U₀.1 (Fin.tail (y + e0)) (Fin.tail (x + e0)) else 0) = _
  have htail : ∀ z : Fin (n + 1) → Bool, Fin.tail (z + e0) = Fin.tail z := by
    intro z; ext j
    simp only [Fin.tail, Pi.add_apply, e0, decide_eq_false (Fin.succ_ne_zero j),
      bool_add_eq_xor, Bool.xor_false]
  have hhead : ∀ z : Fin (n + 1) → Bool, (z + e0) 0 = !z 0 := by
    intro z; simp [e0, bool_add_eq_xor]
  rw [htail y, htail x, hhead y, hhead x]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp

theorem blockDiagUnitary_pauliString {n : ℕ} (a b : Fin n → Bool) :
    blockDiagUnitary (pauliStringUnitary a b) (pauliStringUnitary a b) =
      pauliStringUnitary (Fin.cons false a) (Fin.cons false b) := by
  apply Subtype.ext; ext y x
  rw [blockDiagUnitary_apply, pauliStringUnitary_val (Fin.cons false a) (Fin.cons false b),
    Cslib.Quantum.pauliString_apply]
  have hdot : Fin.cons false b ⬝ᵥ x = b ⬝ᵥ Fin.tail x := by
    simp only [dotProduct]
    rw [Fin.sum_univ_succ]
    simp [Fin.tail, bool_mul_eq_and, bool_add_eq_xor]
  have hadd : x = y + Fin.cons false a ↔ y 0 = x 0 ∧ Fin.tail x = Fin.tail y + a := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h0 := congr_fun h 0
        simp only [Pi.add_apply, Fin.cons_zero, bool_add_eq_xor, Bool.xor_false] at h0
        exact h0.symm
      · ext j
        have hj := congr_fun h j.succ
        simpa [Fin.tail] using hj
    · rintro ⟨h0, ht⟩
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [h0, bool_add_eq_xor]
      · intro j; simpa [Fin.tail] using congr_fun ht j
  by_cases h0 : y 0 = x 0
  · simp only [h0, ↓reduceIte, pauliStringUnitary_val, Cslib.Quantum.pauliString_apply, hdot]
    have hiff : (x = y + Fin.cons false a) ↔ (Fin.tail x = Fin.tail y + a) := by
      rw [hadd]; simp [h0]
    rw [if_congr hiff rfl rfl]
    cases x 0 <;> rfl
  · have hne : x ≠ y + Fin.cons false a := fun h => h0 (hadd.mp h).1
    simp only [h0, hne, ↓reduceIte]

/-- If `blockDiagUnitary U₀ U₁ ∈ pauliGroup (n + 1)`, then `U₁ ∈ pauliGroup n` and
`U₁ = U₀` or `U₁ = phase (-1) * U₀`. -/
private theorem blockDiagUnitary_mem_pauliGroup_imp {n : ℕ} {U₀ U₁ : QubitUnitary n}
    (hP : blockDiagUnitary U₀ U₁ ∈ pauliGroup (n + 1)) :
    U₁ ∈ pauliGroup n ∧ (U₁ = U₀ ∨ U₁ = pauliPhaseUnitary n 2 * U₀) := by
  rcases (mem_pauliGroup_iff _).mp hP with ⟨r, a, b, hEq⟩
  have ha0 : a 0 = false := by
    by_contra hne
    have hat : a 0 = true := by cases h : a 0 <;> simp [h] at hne ⊢
    let x0 : Fin (n + 1) → Bool := 0
    have hzero : (blockDiagUnitary U₀ U₁).1 x0 (x0 + a) = 0 := by
      rw [blockDiagUnitary_apply]
      have hdiff : x0 0 ≠ (x0 + a) 0 := by simp [x0, hat]
      simp only [hdiff, ↓reduceIte]
    rw [hEq, unitary_mul_val, pauliPhaseUnitary_val, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, pauliStringUnitary_val,
      Cslib.Quantum.pauliString_apply] at hzero
    simp only [↓reduceIte] at hzero
    have h1 : Complex.I ^ r.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have h2 : (signVal (b ⬝ᵥ (x0 + a)) : ℂ) ≠ 0 := by
      cases b ⬝ᵥ (x0 + a) <;> simp [signVal]
    exact mul_ne_zero h1 h2 hzero
  have hU0 : U₀ = pauliPhaseUnitary n r * pauliStringUnitary (Fin.tail a) (Fin.tail b) := by
    apply Subtype.ext; ext v w
    have h := congr_arg (fun M : QubitUnitary (n + 1) => M.1 (Fin.cons false v) (Fin.cons false w))
      hEq
    simp only [blockDiagUnitary_apply, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte,
      Fin.tail_cons, unitary_mul_val, pauliPhaseUnitary_val, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, pauliStringUnitary_val,
      Cslib.Quantum.pauliString_apply] at h ⊢
    have hdot : b ⬝ᵥ Fin.cons false w = Fin.tail b ⬝ᵥ w := by
      simp only [dotProduct]
      rw [Fin.sum_univ_succ]
      simp [Fin.tail, bool_mul_eq_and, bool_add_eq_xor]
    have hiff : (Fin.cons false w = Fin.cons false v + a) ↔ (w = v + Fin.tail a) := by
      constructor
      · intro heq; ext j; simpa [Fin.tail] using congr_fun heq j.succ
      · intro heq; ext i; refine Fin.cases ?_ ?_ i
        · simp [ha0, bool_add_eq_xor]
        · intro j; simpa [Fin.tail] using congr_fun heq j
    rw [hdot, if_congr hiff rfl rfl] at h
    exact h
  have hU1 : U₁ = pauliPhaseUnitary n (if b 0 then r + 2 else r) *
      pauliStringUnitary (Fin.tail a) (Fin.tail b) := by
    apply Subtype.ext; ext v w
    have h := congr_arg (fun M : QubitUnitary (n + 1) => M.1 (Fin.cons true v) (Fin.cons true w))
      hEq
    simp only [blockDiagUnitary_apply, Fin.cons_zero, ↓reduceIte, Fin.tail_cons,
      unitary_mul_val, pauliPhaseUnitary_val, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, pauliStringUnitary_val,
      Cslib.Quantum.pauliString_apply] at h ⊢
    have hdot : b ⬝ᵥ Fin.cons true w = ((b 0) ^^ (Fin.tail b ⬝ᵥ w)) := by
      simp only [dotProduct]
      rw [Fin.sum_univ_succ]
      simp [Fin.tail, bool_mul_eq_and, bool_add_eq_xor]
    have hiff : (Fin.cons true w = Fin.cons true v + a) ↔ (w = v + Fin.tail a) := by
      constructor
      · intro heq; ext j; simpa [Fin.tail] using congr_fun heq j.succ
      · intro heq; ext i; refine Fin.cases ?_ ?_ i
        · simp [ha0, bool_add_eq_xor]
        · intro j; simpa [Fin.tail] using congr_fun heq j
    rw [hdot, if_congr hiff rfl rfl, signVal_xor, Complex.ofReal_mul] at h
    rw [h]
    by_cases hweq : w = v + Fin.tail a
    · simp only [hweq, ↓reduceIte]
      cases hb0 : b 0
      · simp [signVal]
      · simp only [↓reduceIte, signVal]
        have hI2 : Complex.I ^ (r + 2).val = -(Complex.I ^ r.val) := by
          fin_cases r
          · change Complex.I ^ 2 = -(Complex.I ^ 0); simp
          · change Complex.I ^ 3 = -(Complex.I ^ 1); simp [pow_succ]
          · change Complex.I ^ 0 = -(Complex.I ^ 2); simp
          · change Complex.I ^ 1 = -(Complex.I ^ 3); simp [pow_succ]
        rw [hI2]
        push_cast; ring
    · simp [hweq]
  refine ⟨(mem_pauliGroup_iff U₁).mpr ⟨if b 0 then r + 2 else r, Fin.tail a, Fin.tail b, hU1⟩, ?_⟩
  cases hb0 : b 0
  · left; rw [hU1, hU0, hb0]; simp
  · right; rw [hU1, hU0, hb0]
    simp only [↓reduceIte, ← mul_assoc, ← pauliPhaseUnitary_mul, add_comm r 2]

/-- If `blockDiagUnitary U₀ U₁ ∈ cliffordHierarchy (n + 1) l` ($l \ge 1$), then
`U₁ ∈ cliffordHierarchy n l`. -/
theorem blockDiagUnitary_mem_cliffordHierarchy_imp {n l : ℕ} (hl : 1 ≤ l)
    {U₀ U₁ : QubitUnitary n} (hCH : blockDiagUnitary U₀ U₁ ∈ cliffordHierarchy (n + 1) l) :
    U₁ ∈ cliffordHierarchy n l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  induction m generalizing U₀ U₁ with
  | zero =>
    rw [mem_cliffordHierarchy_one_iff] at hCH ⊢
    exact (blockDiagUnitary_mem_pauliGroup_imp hCH).1
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [mem_cliffordHierarchy_succ_iff_pauliString hm1]
    intro a b
    have hconj : blockDiagUnitary U₀ U₁ * pauliStringUnitary (Fin.cons false a) (Fin.cons false b) *
        (blockDiagUnitary U₀ U₁)⁻¹ ∈ cliffordHierarchy (n + 1) (m + 1) :=
      (mem_cliffordHierarchy_succ_iff hm1 _).mp hCH _ (pauliStringUnitary_mem_pauliGroup _ _)
    rw [← blockDiagUnitary_pauliString, blockDiagUnitary_inv, blockDiagUnitary_mul,
      blockDiagUnitary_mul] at hconj
    exact ih hm1 hconj

/-- The mirror unitary $M(V) = |0\rangle\langle 0| \otimes V^{-1} + |1\rangle\langle 1| \otimes V$.
-/
noncomputable def mirrorUnitary {n : ℕ} (V : QubitUnitary n) : QubitUnitary (n + 1) :=
  blockDiagUnitary V⁻¹ V

theorem controlledUnitary_comm_singleX0 {n : ℕ} (U : QubitUnitary n) :
    controlledUnitary U * singleX (0 : Fin (n + 1)) * (controlledUnitary U)⁻¹ *
        singleX (0 : Fin (n + 1)) = mirrorUnitary U := by
  calc controlledUnitary U * singleX (0 : Fin (n + 1)) * (controlledUnitary U)⁻¹ *
        singleX (0 : Fin (n + 1))
      = controlledUnitary U *
          (singleX (0 : Fin (n + 1)) * (controlledUnitary U)⁻¹ * singleX (0 : Fin (n + 1))) := by
        group
    _ = blockDiagUnitary 1 U * blockDiagUnitary U⁻¹ 1 := by
        rw [controlledUnitary_eq_blockDiag, blockDiagUnitary_inv, inv_one,
          blockDiagUnitary_conj_singleX0]
    _ = mirrorUnitary U := by rw [blockDiagUnitary_mul, one_mul, mul_one, mirrorUnitary]

theorem mirrorUnitary_comm_singleX0 {n : ℕ} (V : QubitUnitary n) :
    mirrorUnitary V * singleX (0 : Fin (n + 1)) * (mirrorUnitary V)⁻¹ *
        singleX (0 : Fin (n + 1)) = mirrorUnitary (V ^ 2) := by
  calc mirrorUnitary V * singleX (0 : Fin (n + 1)) * (mirrorUnitary V)⁻¹ *
        singleX (0 : Fin (n + 1))
      = mirrorUnitary V *
          (singleX (0 : Fin (n + 1)) * (mirrorUnitary V)⁻¹ * singleX (0 : Fin (n + 1))) := by
        group
    _ = blockDiagUnitary V⁻¹ V * blockDiagUnitary V⁻¹ V := by
        rw [mirrorUnitary, blockDiagUnitary_inv, inv_inv, blockDiagUnitary_conj_singleX0]
    _ = mirrorUnitary (V ^ 2) := by
        rw [blockDiagUnitary_mul, ← sq, ← sq, inv_pow, mirrorUnitary]

/-- If `mirrorUnitary V ∈ cliffordHierarchy (n + 1) r` ($r \ge 1$), then `V ^ (2 ^ (r + 1)) = 1`. -/
theorem mirrorUnitary_mem_cliffordHierarchy_pow {n r : ℕ} (hr : 1 ≤ r)
    {V : QubitUnitary n} (hCH : mirrorUnitary V ∈ cliffordHierarchy (n + 1) r) :
    V ^ (2 ^ (r + 1)) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m generalizing V with
  | zero =>
    rw [mem_cliffordHierarchy_one_iff] at hCH
    rcases (blockDiagUnitary_mem_pauliGroup_imp hCH).2 with hEq | hEq
    · have h2 : V ^ 2 = 1 := by
        rw [sq]; conv_rhs => rw [← mul_inv_cancel V]; rw [← hEq]
      calc V ^ (2 ^ (0 + 1 + 1)) = (V ^ 2) ^ 2 := by
            rw [show (2 ^ (0 + 1 + 1) : ℕ) = 2 * 2 from rfl, pow_mul]
        _ = 1 := by rw [h2, one_pow]
    · have h2 : V ^ 2 = pauliPhaseUnitary n 2 := by
        calc V ^ 2 = V * V := sq V
          _ = (pauliPhaseUnitary n 2 * V⁻¹) * V := congr_arg (· * V) hEq
          _ = pauliPhaseUnitary n 2 := by rw [mul_assoc, inv_mul_cancel, mul_one]
      have hph2 : pauliPhaseUnitary n 2 * pauliPhaseUnitary n 2 = 1 := by
        rw [pauliPhaseUnitary_mul]
        have h4 : (2 : ZMod 4) + 2 = 0 := by decide
        rw [h4, pauliPhaseUnitary_zero]
      calc V ^ (2 ^ (0 + 1 + 1)) = (V ^ 2) * (V ^ 2) := by
            rw [show (2 ^ (0 + 1 + 1) : ℕ) = 2 + 2 from rfl, pow_add]
        _ = 1 := by rw [h2, hph2]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hconj : mirrorUnitary V * singleX 0 * (mirrorUnitary V)⁻¹ ∈
        cliffordHierarchy (n + 1) (m + 1) :=
      (mem_cliffordHierarchy_succ_iff hm1 _).mp hCH (singleX 0)
        (by rw [singleX_eq]; exact pauliXUnitary_mem_pauliGroup _)
    have hsq_mem : mirrorUnitary (V ^ 2) ∈ cliffordHierarchy (n + 1) (m + 1) := by
      rw [← mirrorUnitary_comm_singleX0]
      exact (mul_pauli_mem_cliffordHierarchy_iff hm1
        (by rw [singleX_eq]; exact pauliXUnitary_mem_pauliGroup _) _).mpr hconj
    have hpow := ih hm1 hsq_mem
    rw [← pow_mul, ← pow_succ'] at hpow
    exact hpow

/-- **Theorem `ctrlCH` (Anderson & Weippert 2024, main.tex:467)**, level-indexed form:
if $C(U) \in \mathcal{CH}_\ell$ ($\ell \ge 1$), then $U \in \mathcal{CH}_\ell$ and
$U^{2^\ell} = I$. -/
theorem controlledUnitary_mem_cliffordHierarchy_imp {n l : ℕ} (hl : 1 ≤ l)
    (U : QubitUnitary n) (hCH : controlledUnitary U ∈ cliffordHierarchy (n + 1) l) :
    U ∈ cliffordHierarchy n l ∧ U ^ (2 ^ l) = 1 := by
  have hU : U ∈ cliffordHierarchy n l := by
    rw [controlledUnitary_eq_blockDiag] at hCH
    exact blockDiagUnitary_mem_cliffordHierarchy_imp hl hCH
  refine ⟨hU, ?_⟩
  by_cases h2 : 2 ≤ l
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h2
    have hr1 : 1 ≤ r + 1 := by omega
    have hconj : controlledUnitary U * singleX 0 * (controlledUnitary U)⁻¹ ∈
        cliffordHierarchy (n + 1) (r + 1) :=
      (mem_cliffordHierarchy_succ_iff hr1 _).mp hCH (singleX 0)
        (by rw [singleX_eq]; exact pauliXUnitary_mem_pauliGroup _)
    have hmir : mirrorUnitary U ∈ cliffordHierarchy (n + 1) (r + 1) := by
      rw [← controlledUnitary_comm_singleX0]
      exact (mul_pauli_mem_cliffordHierarchy_iff hr1
        (by rw [singleX_eq]; exact pauliXUnitary_mem_pauliGroup _) _).mpr hconj
    exact mirrorUnitary_mem_cliffordHierarchy_pow hr1 hmir
  · have hl1 : l = 1 := by omega
    subst hl1
    rw [controlledUnitary_eq_blockDiag, mem_cliffordHierarchy_one_iff] at hCH
    rcases (blockDiagUnitary_mem_pauliGroup_imp hCH).2 with rfl | rfl
    · simp
    · rw [pow_one, mul_one, sq, pauliPhaseUnitary_mul]
      have h4 : (2 : ZMod 4) + 2 = 0 := by decide
      rw [h4, pauliPhaseUnitary_zero]

/-- **Theorem `ctrlCH` (Anderson & Weippert 2024, main.tex:467)**:
a controlled unitary $C(U)$ lies in $\mathcal{CH}$ only if $U \in \mathcal{CH}$ and
$U^{2^k} = I$ for some nonnegative integer $k$. -/
theorem controlledUnitary_inCliffordHierarchy_imp {n : ℕ} (U : QubitUnitary n)
    (hCH : inCliffordHierarchy (n + 1) (controlledUnitary U)) :
    inCliffordHierarchy n U ∧ ∃ k : ℕ, U ^ (2 ^ k) = 1 := by
  rcases (inCliffordHierarchy_iff _).mp hCH with ⟨l, hl, hmem⟩
  rcases controlledUnitary_mem_cliffordHierarchy_imp hl U hmem with ⟨hU, hpow⟩
  exact ⟨(inCliffordHierarchy_iff U).mpr ⟨l, hl, hU⟩, l, hpow⟩

/-! ### Cycle Structure Matrices, Rank Bound, and RREF (`Lemma \ref{rreLem}`) -/

/-- Support (set of non-fixed basis states) of an $m$-qubit permutation `P`. -/
def permSupport {m : ℕ} (P : Equiv.Perm (Fin m → Bool)) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun x => P x ≠ x)

theorem mem_permSupport_iff {m : ℕ} {P : Equiv.Perm (Fin m → Bool)} {x : Fin m → Bool} :
    x ∈ permSupport P ↔ P x ≠ x := by
  simp [permSupport]

theorem permSupport_one (m : ℕ) : permSupport (1 : Equiv.Perm (Fin m → Bool)) = ∅ := by
  ext x; simp [permSupport]

theorem permSupport_eq_empty_iff {m : ℕ} (P : Equiv.Perm (Fin m → Bool)) :
    permSupport P = ∅ ↔ P = 1 := by
  constructor
  · intro h; apply Equiv.ext; intro x
    by_contra hne
    have hmem : x ∈ permSupport P := mem_permSupport_iff.mpr hne
    rw [h] at hmem; exact Finset.notMem_empty x hmem
  · rintro rfl; exact permSupport_one m

theorem card_permSupport_ne_one {m : ℕ} (P : Equiv.Perm (Fin m → Bool)) :
    (permSupport P).card ≠ 1 := by
  intro h1
  rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
  have hmemx : x ∈ permSupport P := hx ▸ Finset.mem_singleton_self x
  have hPx_ne : P x ≠ x := mem_permSupport_iff.mp hmemx
  have hPPx_ne : P (P x) ≠ P x := fun h => hPx_ne (P.injective h)
  have hmemPx : P x ∈ permSupport P := mem_permSupport_iff.mpr hPPx_ne
  rw [hx, Finset.mem_singleton] at hmemPx
  exact hPx_ne hmemPx

/-- **Definition (main.tex:354)**: The binary cycle structure matrix whose `k` columns are the
binary column vectors `cols : Fin k → (Fin m → Bool)`. -/
def cycleStructureMatrix {m k : ℕ} (cols : Fin k → (Fin m → Bool)) :
    Matrix (Fin m) (Fin k) (ZMod 2) :=
  Matrix.of fun i j => boolToZMod2Vec (cols j) i

/-- **Rank lower bound (main.tex:389)**: A length-$k$ cycle structure matrix (with $k$ distinct
columns) has rank at least $\lceil \log_2 k \rceil$. -/
theorem clog_le_rank_cycleStructureMatrix {m k : ℕ} {cols : Fin k → (Fin m → Bool)}
    (hinj : Function.Injective cols) :
    Nat.clog 2 k ≤ (cycleStructureMatrix cols).rank := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  let A : Matrix (Fin m) (Fin k) (ZMod 2) := cycleStructureMatrix cols
  let W : Submodule (ZMod 2) (Fin m → ZMod 2) := LinearMap.range A.mulVecLin
  have hrank : Module.finrank (ZMod 2) W = A.rank := rfl
  have hcardW : Fintype.card W = 2 ^ A.rank := by
    rw [← hrank, Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]
  let f : Fin k → W := fun j =>
    ⟨A.mulVecLin (Pi.single j 1), LinearMap.mem_range.mpr ⟨Pi.single j 1, rfl⟩⟩
  have hf_val : ∀ j : Fin k, (f j).1 = boolToZMod2Vec (cols j) := by
    intro j; ext i
    simp only [f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp [A, cycleStructureMatrix]
    · intro l _ hlj; simp [hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have hval := congr_arg Subtype.val h
    rw [hf_val, hf_val] at hval
    exact hinj (boolToZMod2Vec.injective hval)
  have hle : Fintype.card (Fin k) ≤ Fintype.card W := Fintype.card_le_of_injective f hf_inj
  simpa [hcardW] using hle

/-- Reduced row echelon form of an `m × k` binary matrix obtained by padding
`TauCeti.rowReduceMatrix (List.ofFn A)` with zero rows. -/
def rrefBin {m k : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2)) : Matrix (Fin m) (Fin k) (ZMod 2) :=
  Matrix.of fun i j =>
    if h : i.val < (TauCeti.rowReduce (List.ofFn A)).length then
      TauCeti.rowReduceMatrix (List.ofFn A) ⟨i.val, h⟩ j
    else 0

theorem isReducedRowEchelon_rrefBin {m k : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2)) :
    (rrefBin A).IsReducedRowEchelon := by
  let L := List.ofFn A
  let r := (TauCeti.rowReduce L).length
  let piv : Fin m → WithTop (Fin k) := fun i =>
    if h : i.val < r then TauCeti.rowReducePivot L ⟨i.val, h⟩ else ⊤
  have hpiv : (rrefBin A).IsPivotedBy piv := by
    rw [Matrix.isPivotedBy_iff']
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₂ hle
      simp only [piv]
      split_ifs with h1 h2 h2
      · rw [TauCeti.rowReducePivot_apply, TauCeti.rowReducePivot_apply]
        exact WithTop.coe_le_coe.mpr ((TauCeti.strictMono_fst_get_rowReduce L).monotone hle)
      · exact le_top
      · exfalso; exact h1 (lt_of_le_of_lt hle h2)
      · exact le_rfl
    · intro i₁ hi₁ i₂ hi₂ hlt
      simp only [Set.mem_ofPred_eq, piv] at hi₁ hi₂ ⊢
      have h1 : i₁.val < r := by
        by_contra hge; exact hi₁ (dite_eq_right hge)
      have h2 : i₂.val < r := by
        by_contra hge; exact hi₂ (dite_eq_right hge)
      rw [dite_eq_left h1, dite_eq_left h2, TauCeti.rowReducePivot_apply,
        TauCeti.rowReducePivot_apply]
      exact WithTop.coe_lt_coe.mpr (TauCeti.strictMono_fst_get_rowReduce L hlt)
    · intro i
      by_cases hi : i.val < r
      · right
        refine ⟨((TauCeti.rowReduce L).get ⟨i.val, hi⟩).1, ?_, ?_⟩
        · simp only [piv, dite_eq_left hi, TauCeti.rowReducePivot_apply]
        · have hlead := TauCeti.isLeadingEntry_rowReduceMatrix L ⟨i.val, hi⟩
          have hrow : rrefBin A i = TauCeti.rowReduceMatrix L ⟨i.val, hi⟩ := by
            ext j; simp [rrefBin, L, r, hi]
          simpa [Matrix.IsLeadingEntry, hrow] using hlead
      · left
        refine ⟨dite_eq_right hi, ?_⟩
        ext j; simp [rrefBin, L, r, hi]
  refine
    { isRowEchelon := hpiv.isRowEchelon
      eq_one := ?_
      eq_zero := ?_ }
  · intro i c hc
    have hne : rrefBin A i ≠ 0 := hc.row_ne_zero
    have hi : i.val < r := by
      by_contra hge; apply hne; ext j; simp [rrefBin, L, r, hge]
    have hlead0 := TauCeti.isLeadingEntry_rowReduceMatrix L ⟨i.val, hi⟩
    have hrow : rrefBin A i = TauCeti.rowReduceMatrix L ⟨i.val, hi⟩ := by
      ext j; simp [rrefBin, L, r, hi]
    have hlead1 : (rrefBin A).IsLeadingEntry i ((TauCeti.rowReduce L).get ⟨i.val, hi⟩).1 := by
      simpa [Matrix.IsLeadingEntry, hrow] using hlead0
    have hceq : c = ((TauCeti.rowReduce L).get ⟨i.val, hi⟩).1 := hc.unique hlead1
    subst hceq
    rw [show rrefBin A i _ = TauCeti.rowReduceMatrix L ⟨i.val, hi⟩ _ from congr_fun hrow _,
      TauCeti.rowReduceMatrix_apply]
    exact TauCeti.rowReduce_self L (List.get_mem _ _)
  · intro i₁ i₂ c hne hc
    have hi₂ : i₂.val < r := by
      by_contra hge; apply hc.row_ne_zero; ext j; simp [rrefBin, L, r, hge]
    have hrow₂ : rrefBin A i₂ = TauCeti.rowReduceMatrix L ⟨i₂.val, hi₂⟩ := by
      ext j; simp [rrefBin, L, r, hi₂]
    have hlead₂ : (rrefBin A).IsLeadingEntry i₂ ((TauCeti.rowReduce L).get ⟨i₂.val, hi₂⟩).1 := by
      simpa [Matrix.IsLeadingEntry, hrow₂] using
        TauCeti.isLeadingEntry_rowReduceMatrix L ⟨i₂.val, hi₂⟩
    have hceq : c = ((TauCeti.rowReduce L).get ⟨i₂.val, hi₂⟩).1 := hc.unique hlead₂
    subst hceq
    by_cases hi₁ : i₁.val < r
    · have hrow₁ : rrefBin A i₁ = TauCeti.rowReduceMatrix L ⟨i₁.val, hi₁⟩ := by
        ext j; simp [rrefBin, L, r, hi₁]
      rw [show rrefBin A i₁ _ = TauCeti.rowReduceMatrix L ⟨i₁.val, hi₁⟩ _ from congr_fun hrow₁ _,
        TauCeti.rowReduceMatrix_apply]
      have hfst_ne : ((TauCeti.rowReduce L).get ⟨i₂.val, hi₂⟩).1 ≠
          ((TauCeti.rowReduce L).get ⟨i₁.val, hi₁⟩).1 := by
        intro heq
        have hidx : (⟨i₂.val, hi₂⟩ : Fin (TauCeti.rowReduce L).length) = ⟨i₁.val, hi₁⟩ :=
          (TauCeti.strictMono_fst_get_rowReduce L).injective heq
        exact hne.ne' (Fin.ext (Fin.mk.inj hidx))
      exact TauCeti.rowReduce_eq_zero_of_ne L (List.get_mem _ _) (List.get_mem _ _) hfst_ne
    · simp [rrefBin, L, r, hi₁]

/-- **Lemma `rreLem` (main.tex:430), Part 1**: Every binary matrix $A \in \mathbb{F}_2^{m \times k}$
can be put into reduced row echelon form by left multiplication with $S \in GL(m, \mathbb{F}_2)$
(a product of elementary row operations / CNOT+SWAP gates), via
`TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce`. -/
theorem exists_gl_mul_isReducedRowEchelon {m k : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2)) :
    ∃ S : Matrix.GeneralLinearGroup (Fin m) (ZMod 2),
      ((S : Matrix (Fin m) (Fin m) (ZMod 2)) * A).IsReducedRowEchelon ∧
        ((S : Matrix (Fin m) (Fin m) (ZMod 2)) * A) = rrefBin A := by
  let R := rrefBin A
  let fA : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := Aᵀ.mulVecLin
  let fR : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := Rᵀ.mulVecLin
  have hrange_eq : ∀ M : Matrix (Fin m) (Fin k) (ZMod 2),
      LinearMap.range Mᵀ.mulVecLin = Submodule.span (ZMod 2) (Set.range fun i : Fin m => M i) := by
    intro M
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : Mᵀ.mulVecLin v = ∑ i : Fin m, v i • M i := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hv]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [hli]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hspan : LinearMap.range fA = LinearMap.range fR := by
    rw [hrange_eq A, hrange_eq R]
    have hL : {v | v ∈ List.ofFn A} = Set.range fun i : Fin m => A i := by
      ext v
      exact List.mem_ofFn (f := fun i : Fin m => A i)
    have hr_le : (TauCeti.rowReduce (List.ofFn A)).length ≤ m := by
      rw [TauCeti.length_rowReduce_ofFn]
      calc A.rank = Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := rfl
        _ ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) := Submodule.finrank_le _
        _ = m := by simp
    have hRspan : Submodule.span (ZMod 2) (Set.range fun i : Fin m => R i) =
        Submodule.span (ZMod 2) {v | v ∈ (TauCeti.rowReduce (List.ofFn A)).map Prod.snd} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi : i.val < (TauCeti.rowReduce (List.ofFn A)).length
        · have hrow : R i = ((TauCeti.rowReduce (List.ofFn A)).get ⟨i.val, hi⟩).2 := by
            ext j; simp [R, rrefBin, hi, TauCeti.rowReduceMatrix_apply]
          dsimp only
          rw [hrow]
          exact Submodule.subset_span (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
        · have hzero : R i = 0 := by ext j; simp [R, rrefBin, hi]
          dsimp only
          rw [hzero]; exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        intro v hv
        rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
        rcases List.mem_iff_get.mp hq with ⟨idx, rfl⟩
        let i : Fin m := ⟨idx.val, lt_of_lt_of_le idx.isLt hr_le⟩
        have hrow : R i = ((TauCeti.rowReduce (List.ofFn A)).get idx).2 := by
          ext j; simp [R, rrefBin, i, idx.isLt, TauCeti.rowReduceMatrix_apply]
        rw [← hrow]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [hRspan, TauCeti.span_rowReduce, hL]
  rcases Submodule.exists_isCompl (LinearMap.ker fA) with ⟨UA, hUA⟩
  rcases Submodule.exists_isCompl (LinearMap.ker fR) with ⟨UR, hUR⟩
  have hker_rk : Module.finrank (ZMod 2) (LinearMap.ker fR) =
      Module.finrank (ZMod 2) (LinearMap.ker fA) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker fA
    have h2 := LinearMap.finrank_range_add_finrank_ker fR
    rw [hspan] at h1; omega
  let eKer : LinearMap.ker fR ≃ₗ[ZMod 2] LinearMap.ker fA :=
    LinearEquiv.ofFinrankEq _ _ hker_rk
  let gA : UA →ₗ[ZMod 2] LinearMap.range fA :=
    LinearMap.codRestrict (LinearMap.range fA) (fA.comp UA.subtype)
      (fun u => LinearMap.mem_range.mpr ⟨u.1, rfl⟩)
  let gR : UR →ₗ[ZMod 2] LinearMap.range fA :=
    LinearMap.codRestrict (LinearMap.range fA) (fR.comp UR.subtype)
      (fun u => hspan ▸ LinearMap.mem_range.mpr ⟨u.1, rfl⟩)
  have hgA_bij : Function.Bijective gA := by
    refine ⟨fun u₁ u₂ h => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have hker : u₁.1 - u₂.1 ∈ LinearMap.ker fA := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact congr_arg Subtype.val h
      have h0 : u₁.1 - u₂.1 = 0 := by
        have hmem : u₁.1 - u₂.1 ∈ LinearMap.ker fA ⊓ UA := ⟨hker, UA.sub_mem u₁.2 u₂.2⟩
        rw [hUA.inf_eq_bot] at hmem; exact hmem
      exact Subtype.ext (sub_eq_zero.mp h0)
    · rcases LinearMap.mem_range.mp hy with ⟨v, rfl⟩
      have hv := (Submodule.prodEquivOfIsCompl (LinearMap.ker fA) UA hUA).apply_symm_apply v
      let p := (Submodule.prodEquivOfIsCompl (LinearMap.ker fA) UA hUA).symm v
      refine ⟨p.2, Subtype.ext ?_⟩
      change fA p.2.1 = fA v
      have hsum : p.1.1 + p.2.1 = v := by simpa [p] using hv
      rw [← hsum, map_add, LinearMap.mem_ker.mp p.1.2, zero_add]
  have hgR_bij : Function.Bijective gR := by
    refine ⟨fun u₁ u₂ h => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have hker : u₁.1 - u₂.1 ∈ LinearMap.ker fR := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact congr_arg Subtype.val h
      have h0 : u₁.1 - u₂.1 = 0 := by
        have hmem : u₁.1 - u₂.1 ∈ LinearMap.ker fR ⊓ UR := ⟨hker, UR.sub_mem u₁.2 u₂.2⟩
        rw [hUR.inf_eq_bot] at hmem; exact hmem
      exact Subtype.ext (sub_eq_zero.mp h0)
    · rw [hspan] at hy
      rcases LinearMap.mem_range.mp hy with ⟨v, rfl⟩
      have hv := (Submodule.prodEquivOfIsCompl (LinearMap.ker fR) UR hUR).apply_symm_apply v
      let p := (Submodule.prodEquivOfIsCompl (LinearMap.ker fR) UR hUR).symm v
      refine ⟨p.2, Subtype.ext ?_⟩
      change fR p.2.1 = fR v
      have hsum : p.1.1 + p.2.1 = v := by simpa [p] using hv
      rw [← hsum, map_add, LinearMap.mem_ker.mp p.1.2, zero_add]
  let eU : UR ≃ₗ[ZMod 2] UA :=
    (LinearEquiv.ofBijective gR hgR_bij).trans (LinearEquiv.ofBijective gA hgA_bij).symm
  let pR := Submodule.prodEquivOfIsCompl (LinearMap.ker fR) UR hUR
  let pA := Submodule.prodEquivOfIsCompl (LinearMap.ker fA) UA hUA
  let E : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    pR.symm.trans ((eKer.prodCongr eU).trans pA)
  have hEf : ∀ v : Fin m → ZMod 2, fA (E v) = fR v := by
    intro v
    have hv : (pR.symm v).1.1 + (pR.symm v).2.1 = v := pR.apply_symm_apply v
    have hE : E v = (eKer (pR.symm v).1).1 + (eU (pR.symm v).2).1 := rfl
    rw [hE, map_add, LinearMap.mem_ker.mp (eKer (pR.symm v).1).2, zero_add]
    have heu : gA (eU (pR.symm v).2) = gR (pR.symm v).2 := by
      simp [eU]
    have heu' : fA (eU (pR.symm v).2).1 = fR (pR.symm v).2.1 := congr_arg Subtype.val heu
    rw [heu']
    conv_rhs => rw [← hv, map_add, LinearMap.mem_ker.mp (pR.symm v).1.2, zero_add]
  let Smat : Matrix (Fin m) (Fin m) (ZMod 2) := (LinearMap.toMatrix' E.toLinearMap)ᵀ
  let Sinv : Matrix (Fin m) (Fin m) (ZMod 2) := (LinearMap.toMatrix' E.symm.toLinearMap)ᵀ
  let S : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) :=
    ⟨Smat, Sinv, by
      simp only [Smat, Sinv, ← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
      have hc : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by ext v; simp
      rw [hc, LinearMap.toMatrix'_id, Matrix.transpose_one], by
      simp only [Smat, Sinv, ← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
      have hc : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by ext v; simp
      rw [hc, LinearMap.toMatrix'_id, Matrix.transpose_one]⟩
  have hSA : (S : Matrix (Fin m) (Fin m) (ZMod 2)) * A = R := by
    ext i j
    have hi := congr_fun (hEf (Pi.single i 1)) j
    simp only [fA, fR, Matrix.mulVecLin_apply] at hi
    have hL : (Aᵀ *ᵥ E (Pi.single i 1)) j = (Smat * A) i j := by
      have hE1 : E (Pi.single i 1) = (LinearMap.toMatrix' E.toLinearMap) *ᵥ Pi.single i 1 := by
        rw [LinearMap.toMatrix'_mulVec]; rfl
      rw [hE1, Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Pi.single_apply, Smat]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one]
        refine Finset.sum_congr rfl fun l _ => mul_comm _ _
      · intro l _ hli; simp [hli]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hR' : (Rᵀ *ᵥ Pi.single i 1) j = R i j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [hli]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hL, hR'] at hi
    exact hi
  exact ⟨S, hSA ▸ isReducedRowEchelon_rrefBin A, hSA⟩

/-- **Lemma `rreLem` (main.tex:430), Part 2**: The rank of a matrix in reduced row echelon form
equals the number of pivot rows (rows with a leading one). -/
theorem rank_eq_card_pivots_of_isReducedRowEchelon {m k : ℕ}
    {R : Matrix (Fin m) (Fin k) (ZMod 2)} (hR : R.IsReducedRowEchelon) :
    R.rank = (Finset.univ.filter (fun i : Fin m => ∃ j : Fin k, R.IsLeadingEntry i j)).card := by
  let Piv := Finset.univ.filter (fun i : Fin m => ∃ j : Fin k, R.IsLeadingEntry i j)
  have hlin : LinearIndependent (ZMod 2) (fun i : Piv => R i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi : ∃ j : Fin k, R.IsLeadingEntry i.1 j := (Finset.mem_filter.mp i.2).2
    rcases hi with ⟨j, hj⟩
    have hj_eval := congr_fun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj_eval
    rw [Finset.sum_eq_single i] at hj_eval
    · have hne : R i.1 j ≠ 0 := hj.2
      exact (mul_eq_zero.mp hj_eval).resolve_right hne
    · intro i' _ hi'
      have hne : i'.1 ≠ i.1 := fun h => hi' (Subtype.ext h)
      rw [hR.eq_zero_of_ne_of_isLeadingEntry hne hj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hspan : Submodule.span (ZMod 2) (Set.range fun i : Piv => R i.1) =
      LinearMap.range Rᵀ.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i.1 1, ?_⟩
      ext j; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.single_apply]
      rw [Finset.sum_eq_single i.1]
      · simp
      · intro l _ hli; simp [hli]
      · intro h; exact absurd (Finset.mem_univ i.1) h
    · rintro _ ⟨v, rfl⟩
      have hv : Rᵀ.mulVecLin v = ∑ i : Fin m, v i • R i := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hv]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : i ∈ Piv
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · have hz : R i = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp hne⟩)
        rw [hz, smul_zero]; exact Submodule.zero_mem _
  have hrk : R.rank = Rᵀ.rank := (Matrix.rank_transpose R).symm
  rw [hrk]
  change Module.finrank (ZMod 2) (LinearMap.range Rᵀ.mulVecLin) = Piv.card
  rw [← hspan, finrank_span_eq_card hlin, Fintype.card_coe]

/-! ### Constant Rows, Controlled Permutations, and `Theorem \ref{kcycles}` -/

/-- **Lemma `const` (main.tex:434)** on wire `0`: a permutation $P$ on $m + 1$ qubits has
constant `true` on row `0` of its cycle structure iff $P = \text{controlledPerm}(Q)$ for some
$m$-qubit permutation $Q$. -/
theorem const_row_zero_iff_controlledPerm {m : ℕ} (P : Equiv.Perm (Fin (m + 1) → Bool)) :
    (∀ x ∈ permSupport P, x 0 = true) ↔ ∃ Q : Equiv.Perm (Fin m → Bool), P = controlledPerm Q := by
  constructor
  · intro hconst
    have hfix0 : ∀ x : Fin (m + 1) → Bool, x 0 = false → P x = x := by
      intro x hx0
      by_contra hne
      have h1 := hconst x (mem_permSupport_iff.mpr hne)
      rw [hx0] at h1; exact Bool.false_ne_true h1
    have hpres : ∀ x : Fin (m + 1) → Bool, P x 0 = x 0 := by
      intro x
      cases hx0 : x 0
      · rw [hfix0 x hx0, hx0]
      · by_contra hne
        have hP0 : P x 0 = false := by cases h : P x 0 <;> simp [h] at hne ⊢
        have hfixP := hfix0 (P x) hP0
        have hxP : P x = x := P.injective hfixP
        rw [hxP, hx0] at hP0; exact Bool.false_ne_true hP0.symm
    have hpres_inv : ∀ x : Fin (m + 1) → Bool, P⁻¹ x 0 = x 0 := by
      intro x
      have h := hpres (P⁻¹ x)
      simpa using h.symm
    let Q : Equiv.Perm (Fin m → Bool) :=
      { toFun := fun v => Fin.tail (P (Fin.cons true v))
        invFun := fun v => Fin.tail (P⁻¹ (Fin.cons true v))
        left_inv := fun v => by
          dsimp only
          have h0 : P (Fin.cons true v) 0 = true := hpres _
          have hrec : Fin.cons true (Fin.tail (P (Fin.cons true v))) = P (Fin.cons true v) := by
            simpa [h0] using Fin.cons_self_tail (P (Fin.cons true v))
          rw [hrec]
          simp [Equiv.Perm.inv_def]
        right_inv := fun v => by
          dsimp only
          have h0 : P⁻¹ (Fin.cons true v) 0 = true := hpres_inv _
          have hrec : Fin.cons true (Fin.tail (P⁻¹ (Fin.cons true v))) = P⁻¹ (Fin.cons true v) := by
            simpa [h0] using Fin.cons_self_tail (P⁻¹ (Fin.cons true v))
          rw [hrec]
          simp [Equiv.Perm.inv_def] }
    refine ⟨Q, Equiv.ext fun x => ?_⟩
    cases hx0 : x 0
    · rw [hfix0 x hx0]
      ext i; refine Fin.cases ?_ ?_ i
      · rw [controlledPerm_apply_zero]
      · intro j; rw [controlledPerm_apply_succ, hx0]; rfl
    · have hx : x = Fin.cons true (Fin.tail x) := by
        conv_rhs => rw [← hx0]
        exact (Fin.cons_self_tail x).symm
      ext i; refine Fin.cases ?_ ?_ i
      · rw [controlledPerm_apply_zero, hpres]
      · intro j; rw [controlledPerm_apply_succ, hx0]; simp only [↓reduceIte, Q, Equiv.coe_fn_mk,
          Fin.tail, ← hx]
  · rintro ⟨Q, rfl⟩ x hx
    rw [mem_permSupport_iff] at hx
    cases hx0 : x 0
    · exfalso; apply hx
      ext i; refine Fin.cases ?_ ?_ i
      · rw [controlledPerm_apply_zero]
      · intro j; rw [controlledPerm_apply_succ, hx0]; rfl
    · rfl

/-- Cardinality of `permSupport (controlledPerm Q)` equals `(permSupport Q).card`. -/
theorem card_permSupport_controlledPerm {m : ℕ} (Q : Equiv.Perm (Fin m → Bool)) :
    (permSupport (controlledPerm Q)).card = (permSupport Q).card := by
  refine Finset.card_bij (fun x _ => Fin.tail x) ?_ ?_ ?_
  · intro x hx
    rw [mem_permSupport_iff] at hx ⊢
    intro hfix
    apply hx
    cases hx0 : x 0
    · ext i; refine Fin.cases ?_ ?_ i
      · rw [controlledPerm_apply_zero]
      · intro j; rw [controlledPerm_apply_succ, hx0]; rfl
    · ext i; refine Fin.cases ?_ ?_ i
      · rw [controlledPerm_apply_zero]
      · intro j; rw [controlledPerm_apply_succ, hx0]; simp [hfix, Fin.tail]
  · intro x₁ hx₁ x₂ hx₂ htail
    have h1 : x₁ 0 = true :=
      (const_row_zero_iff_controlledPerm (controlledPerm Q)).mpr ⟨Q, rfl⟩ x₁ hx₁
    have h2 : x₂ 0 = true :=
      (const_row_zero_iff_controlledPerm (controlledPerm Q)).mpr ⟨Q, rfl⟩ x₂ hx₂
    rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h1, h2, htail]
  · intro v hv
    rw [mem_permSupport_iff] at hv
    have htv : Fin.tail (Fin.cons true v : Fin (m + 1) → Bool) = v := by ext j; rfl
    refine ⟨Fin.cons true v, ?_, htv⟩
    rw [mem_permSupport_iff]
    intro hfix; apply hv
    ext j
    have hj := congr_fun hfix j.succ
    rw [controlledPerm_apply_succ] at hj
    simpa [htv] using hj

/-- Support cardinality is invariant under conjugation by any permutation. -/
theorem card_permSupport_conj {m : ℕ} (A P : Equiv.Perm (Fin m → Bool)) :
    (permSupport (A * P * A⁻¹)).card = (permSupport P).card := by
  refine Finset.card_bij (fun x _ => A⁻¹ x) ?_ ?_ ?_
  · intro x hx
    rw [mem_permSupport_iff] at hx ⊢
    intro hfix; apply hx
    change A (P (A⁻¹ x)) = x
    rw [hfix]; simp [Equiv.Perm.inv_def]
  · intro x₁ _ x₂ _ h; exact A⁻¹.injective h
  · intro y hy
    rw [mem_permSupport_iff] at hy
    refine ⟨A y, ?_, by simp [Equiv.Perm.inv_def]⟩
    rw [mem_permSupport_iff]
    intro hfix; apply hy
    change A (P (A⁻¹ (A y))) = A y at hfix
    have h1 : A⁻¹ (A y) = y := by simp [Equiv.Perm.inv_def]
    rw [h1] at hfix
    exact A.injective hfix

/-- **Lemma `const` (main.tex:434)**, general wire/value form: if row `i` is constant (`c`) on
`permSupport P`, then `P` is affine-conjugate to `controlledPerm Q` for some `Q` with the same
support size. -/
theorem const_row_imp_affineConjugate_controlledPerm {m : ℕ}
    (P : Equiv.Perm (Fin (m + 1) → Bool)) (i : Fin (m + 1)) (c : Bool)
    (hconst : ∀ x ∈ permSupport P, x i = c) :
    ∃ Q : Equiv.Perm (Fin m → Bool),
      AffineConjugate P (controlledPerm Q) ∧ (permSupport Q).card = (permSupport P).card := by
  let sw : Equiv.Perm (Fin (m + 1) → Bool) := wirePerm (Equiv.swap (0 : Fin (m + 1)) i)
  let flip : Equiv.Perm (Fin (m + 1) → Bool) :=
    if c then 1 else Equiv.addRight (fun j : Fin (m + 1) => decide (j = 0))
  let A : Equiv.Perm (Fin (m + 1) → Bool) := flip * sw
  have hA : A ∈ affinePermSubgroup (m + 1) := by
    refine (affinePermSubgroup (m + 1)).mul_mem ?_ (wirePerm_mem_affinePermSubgroup _)
    cases c
    · exact addRight_mem_affinePermSubgroup _
    · exact (affinePermSubgroup (m + 1)).one_mem
  let P' : Equiv.Perm (Fin (m + 1) → Bool) := A * P * A⁻¹
  have hconst' : ∀ y ∈ permSupport P', y 0 = true := by
    intro y hy
    have hmem : A⁻¹ y ∈ permSupport P := by
      rw [mem_permSupport_iff] at hy ⊢
      intro hfix; apply hy
      change A (P (A⁻¹ y)) = y
      rw [hfix]; simp [Equiv.Perm.inv_def]
    have hxi : (A⁻¹ y) i = c := hconst _ hmem
    have hyA : y = A (A⁻¹ y) := by simp [Equiv.Perm.inv_def]
    rw [hyA]
    change (flip (sw (A⁻¹ y))) 0 = true
    have hsw0 : (sw (A⁻¹ y)) 0 = (A⁻¹ y) i := by
      simp [sw, wirePerm_apply]
    cases hc : c
    · simp only [flip, hc, Bool.false_eq_true, ↓reduceIte, Equiv.coe_addRight, Pi.add_apply,
        decide_true, bool_add_eq_xor, hsw0, hxi]; rfl
    · simp only [flip, hc, ↓reduceIte, Equiv.Perm.coe_one, id_eq]
      rw [hsw0, hxi, hc]
  rcases (const_row_zero_iff_controlledPerm P').mp hconst' with ⟨Q, hQ⟩
  refine ⟨Q, (affineConjugate_iff _ _).mpr ⟨A⁻¹, (affinePermSubgroup (m + 1)).inv_mem hA, ?_⟩, ?_⟩
  · rw [← hQ]; simp [P']; group
  · rw [← card_permSupport_controlledPerm Q, ← hQ, card_permSupport_conj]

/-- Build an affine permutation from an explicit `GL (Fin m) (ZMod 2)` matrix and shift. -/
def glToAffinePerm {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b : Fin m → Bool) : Equiv.Perm (Fin m → Bool) where
  toFun x := boolToZMod2Vec.symm ((M : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ boolToZMod2Vec x) + b
  invFun y := boolToZMod2Vec.symm
    (((M⁻¹ : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ
      boolToZMod2Vec (y + b))
  left_inv x := by
    simp only [Cslib.BitString.add_cancel_right, AddEquiv.apply_symm_apply, Matrix.mulVec_mulVec]
    have hmul : (M⁻¹ : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)).1 * M.1 = 1 :=
      congr_arg Units.val (inv_mul_cancel M)
    rw [hmul, Matrix.one_mulVec, AddEquiv.symm_apply_apply]
  right_inv y := by
    simp only [AddEquiv.apply_symm_apply, Matrix.mulVec_mulVec]
    have hmul : M.1 * (M⁻¹ : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)).1 = 1 :=
      congr_arg Units.val (mul_inv_cancel M)
    rw [hmul, Matrix.one_mulVec, AddEquiv.symm_apply_apply, Cslib.BitString.add_cancel_right]

/-- `glToAffinePerm M b` lies in `affinePermSubgroup m`. -/
theorem glToAffinePerm_mem {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b : Fin m → Bool) : glToAffinePerm M b ∈ affinePermSubgroup m := by
  rw [mem_affinePermSubgroup_iff_exists_gl]
  exact ⟨M, b, fun x => by simp [glToAffinePerm]⟩

/-- Evaluation formula for `glToAffinePerm M b`. -/
theorem glToAffinePerm_apply {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b x : Fin m → Bool) :
    glToAffinePerm M b x =
      boolToZMod2Vec.symm ((M : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ boolToZMod2Vec x) + b := by
  rfl

/-- Given a nonzero linear functional vector `v₀ : Fin m → ZMod 2` with `v₀ i₀ = 1`, the matrix
obtained from `I` by replacing row `i₀` with `v₀` is an involution (`M * M = 1`). -/
private def rowReplaceGL {m : ℕ} (v₀ : Fin m → ZMod 2) (i₀ : Fin m) (hv₀ : v₀ i₀ = 1) :
    Matrix.GeneralLinearGroup (Fin m) (ZMod 2) :=
  let M : Matrix (Fin m) (Fin m) (ZMod 2) :=
    Matrix.of fun a b => if a = i₀ then v₀ b else if a = b then 1 else 0
  have hsq : M * M = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases ha : a = i₀
    · subst ha
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hrest : ∑ c ∈ Finset.univ.erase a, M a c * M c b =
          if b = a then 0 else v₀ b := by
        by_cases hba : b = a
        · subst hba
          rw [ite_eq_left rfl]
          apply Finset.sum_eq_zero; intro c hc
          have hca : c ≠ b := Finset.ne_of_mem_erase hc
          simp [M, hca]
        · rw [ite_eq_right hba]
          rw [Finset.sum_eq_single b]
          · simp [M, hba]
          · intro c hc hcb
            have hca : c ≠ a := Finset.ne_of_mem_erase hc
            simp [M, hca, hcb]
          · intro hbnot
            exact absurd (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩) hbnot
      rw [hrest]
      simp only [M, Matrix.of_apply, ↓reduceIte, hv₀, one_mul]
      by_cases hba : b = a
      · subst hba; simp [hv₀]
      · have hab : a ≠ b := Ne.symm hba
        simp only [hba, hab, ↓reduceIte]
        have h2 : v₀ b + v₀ b = 0 := by
          generalize v₀ b = z
          fin_cases z <;> decide
        exact h2
    · rw [Finset.sum_eq_single a]
      · simp [M, ha]
      · intro c _ hca; simp [M, ha, Ne.symm hca]
      · intro h; exact absurd (Finset.mem_univ a) h
  ⟨M, M, hsq, hsq⟩

/-- **Theorem `kcycles` (main.tex:425) and improved $m \ge k$ ($m > k - 1$) reduction
(main.tex:475–479)**: Every permutation $P$ on $m + 1$ qubits with $k \le m + 1$ non-fixed points
is affine-conjugate (hence affine-equivalent) to a controlled permutation `controlledPerm Q` with
the same support size $k$. -/
theorem exists_affineConjugate_controlledPerm_of_card_support_le {m k : ℕ}
    (P : Equiv.Perm (Fin (m + 1) → Bool)) (hk : (permSupport P).card = k) (hmk : k ≤ m + 1) :
    ∃ Q : Equiv.Perm (Fin m → Bool),
      AffineConjugate P (controlledPerm Q) ∧ (permSupport Q).card = k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hP1 : P = 1 := (permSupport_eq_empty_iff P).mp (Finset.card_eq_zero.mp hk)
    refine ⟨1, ?_, by simp [permSupport_one]⟩
    rw [hP1, controlledPerm_one]
    exact (affineConjugate_equivalence (m + 1)).refl 1
  · have hne : (permSupport P).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x₀, hx₀⟩
    let S : Finset (Fin (m + 1) → ZMod 2) :=
      ((permSupport P).erase x₀).image (fun x => boolToZMod2Vec (x + x₀))
    let V : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2) := Submodule.span (ZMod 2) (S : Set _)
    have hV_lt : Module.finrank (ZMod 2) V < Module.finrank (ZMod 2) (Fin (m + 1) → ZMod 2) := by
      have hcardS : S.card ≤ k - 1 := by
        calc S.card ≤ ((permSupport P).erase x₀).card := Finset.card_image_le
          _ = k - 1 := by rw [Finset.card_erase_of_mem hx₀, hk]
      have hle := finrank_span_le_card (R := ZMod 2) (S : Set (Fin (m + 1) → ZMod 2))
      have hfull : Module.finrank (ZMod 2) (Fin (m + 1) → ZMod 2) = m + 1 := by simp
      have hle' : Module.finrank (ZMod 2) V ≤ S.card := by simpa [V] using hle
      omega
    have hV_ne_top : V ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hV_lt
      exact lt_irrefl _ hV_lt
    -- Find a nonzero linear functional vanishing on `V` via a complement `V ⊕ W = ⊤`
    rcases Submodule.exists_isCompl V with ⟨W, hVW⟩
    have hW_pos : 0 < Module.finrank (ZMod 2) W := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hVW
      omega
    have hW_ne_bot : W ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hW_pos; omega
    rcases (Submodule.ne_bot_iff W).mp hW_ne_bot with ⟨w₀, hw₀W, hw₀_ne⟩
    -- Build a nonzero linear functional `ψ : W →ₗ[ZMod 2] ZMod 2` with `ψ w₀ = 1`
    let spanW0 : Submodule (ZMod 2) W := Submodule.span (ZMod 2) {⟨w₀, hw₀W⟩}
    rcases Submodule.exists_isCompl spanW0 with ⟨W', hWW'⟩
    let eW : (spanW0 × W') ≃ₗ[ZMod 2] W := Submodule.prodEquivOfIsCompl spanW0 W' hWW'
    let eFull : (V × W) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
      Submodule.prodEquivOfIsCompl V W hVW
    have hzmod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have hzmod2_add_self : ∀ c : ZMod 2, c + c = 0 := by decide
    -- Coordinate functional on `spanW0` sending `⟨w₀, _⟩ ↦ 1`
    let coord0 : spanW0 →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u => if u.1 = 0 then 0 else 1
        map_add' := fun u v => by
          have hmem : ∀ z : spanW0, z.1 = 0 ∨ z.1 = ⟨w₀, hw₀W⟩ := by
            intro z
            rcases Submodule.mem_span_singleton.mp z.2 with ⟨r, hr⟩
            rcases hzmod2_cases r with rfl | rfl
            · left; simpa using hr.symm
            · right; simpa using hr.symm
          have hne0 : (⟨w₀, hw₀W⟩ : W) ≠ 0 := fun h => hw₀_ne (congr_arg Subtype.val h)
          rcases hmem u with hu | hu <;> rcases hmem v with hv | hv
          · simp [hu, hv]
          · simp [hu, hv, hne0]
          · simp [hu, hv, hne0]
          · have hsum0 : (u + v).1 = 0 := by
              change u.1 + v.1 = 0
              rw [hu, hv]; ext i
              simp only [Submodule.coe_add, Pi.add_apply, Submodule.coe_zero, Pi.zero_apply]
              exact hzmod2_add_self (w₀ i)
            simp only [hu, hv, hsum0, ↓reduceIte, hne0]; decide
        map_smul' := fun r u => by
          rcases hzmod2_cases r with rfl | rfl <;> simp }
    let φ : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      coord0.comp ((LinearMap.fst (ZMod 2) spanW0 W').comp
        (eW.symm.toLinearMap.comp ((LinearMap.snd (ZMod 2) V W).comp eFull.symm.toLinearMap)))
    have hφ_V : ∀ v ∈ V, φ v = 0 := by
      intro v hv
      have hsym : eFull.symm v = ((⟨v, hv⟩ : V), 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left V W hVW (⟨v, hv⟩ : V)
      change coord0 (LinearMap.fst (ZMod 2) spanW0 W'
        (eW.symm (LinearMap.snd (ZMod 2) V W (eFull.symm v)))) = 0
      rw [hsym, LinearMap.snd_apply, LinearEquiv.map_zero, map_zero, map_zero]
    have hφ_w0 : φ w₀ = 1 := by
      have hsym1 : eFull.symm w₀ = (0, (⟨w₀, hw₀W⟩ : W)) :=
        Submodule.prodEquivOfIsCompl_symm_apply_right V W hVW (⟨w₀, hw₀W⟩ : W)
      have hw0_in : (⟨w₀, hw₀W⟩ : W) ∈ spanW0 := Submodule.subset_span (Set.mem_singleton _)
      have hsym2 : eW.symm ⟨w₀, hw₀W⟩ = ((⟨⟨w₀, hw₀W⟩, hw0_in⟩ : spanW0), 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left spanW0 W' hWW' (⟨⟨w₀, hw₀W⟩, hw0_in⟩ : spanW0)
      have hne0 : (⟨w₀, hw₀W⟩ : W) ≠ 0 := fun h => hw₀_ne (congr_arg Subtype.val h)
      change coord0 (LinearMap.fst (ZMod 2) spanW0 W'
        (eW.symm (LinearMap.snd (ZMod 2) V W (eFull.symm w₀)))) = 1
      rw [hsym1, LinearMap.snd_apply, hsym2, LinearMap.fst_apply]
      simp [coord0, hne0]
    let v₀ : Fin (m + 1) → ZMod 2 := fun j => φ (Pi.single j 1)
    have hφ_dot : ∀ u : Fin (m + 1) → ZMod 2, φ u = v₀ ⬝ᵥ u := by
      intro u
      have hu : u = ∑ j : Fin (m + 1), u j • Pi.single j (1 : ZMod 2) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, v₀]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hv₀_ne : ∃ i₀ : Fin (m + 1), v₀ i₀ = 1 := by
      by_contra hall
      push Not at hall
      have hz : v₀ = 0 := by
        ext j
        rcases hzmod2_cases (v₀ j) with h | h
        · exact h
        · exact absurd h (hall j)
      have h1 := hφ_w0
      rw [hφ_dot, hz, zero_dotProduct] at h1
      exact zero_ne_one h1
    rcases hv₀_ne with ⟨i₀, hi₀⟩
    let M := rowReplaceGL v₀ i₀ hi₀
    let A : Equiv.Perm (Fin (m + 1) → Bool) := glToAffinePerm M 0
    have hA : A ∈ affinePermSubgroup (m + 1) := glToAffinePerm_mem M 0
    let P' : Equiv.Perm (Fin (m + 1) → Bool) := A * P * A⁻¹
    have hconst : ∀ y ∈ permSupport P', y i₀ = (A x₀) i₀ := by
      intro y hy
      have hx : A⁻¹ y ∈ permSupport P := by
        rw [mem_permSupport_iff] at hy ⊢
        intro hfix; apply hy
        change A (P (A⁻¹ y)) = y
        rw [hfix]; simp [Equiv.Perm.inv_def]
      have hdiff_in : boolToZMod2Vec (A⁻¹ y + x₀) ∈ V := by
        by_cases heq : A⁻¹ y = x₀
        · rw [heq, Cslib.BitString.add_self, map_zero]; exact V.zero_mem
        · exact Submodule.subset_span (Finset.mem_image.mpr
            ⟨A⁻¹ y, Finset.mem_erase.mpr ⟨heq, hx⟩, rfl⟩)
      have hφ_eq : φ (boolToZMod2Vec (A⁻¹ y)) = φ (boolToZMod2Vec x₀) := by
        have h0 := hφ_V _ hdiff_in
        rw [map_add, map_add] at h0
        have hself : φ (boolToZMod2Vec x₀) + φ (boolToZMod2Vec x₀) = 0 :=
          hzmod2_add_self _
        calc φ (boolToZMod2Vec (A⁻¹ y))
            = φ (boolToZMod2Vec (A⁻¹ y)) + (φ (boolToZMod2Vec x₀) + φ (boolToZMod2Vec x₀)) := by
                rw [hself, add_zero]
          _ = (φ (boolToZMod2Vec (A⁻¹ y)) + φ (boolToZMod2Vec x₀)) + φ (boolToZMod2Vec x₀) := by
                abel
          _ = φ (boolToZMod2Vec x₀) := by rw [h0, zero_add]
      have hyA : y = A (A⁻¹ y) := by simp [Equiv.Perm.inv_def]
      rw [hyA]
      have hcoord : ∀ z : Fin (m + 1) → Bool,
          boolToZMod2Vec (A z) i₀ = φ (boolToZMod2Vec z) := by
        intro z
        have h1 : boolToZMod2Vec (A z) = (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec z := by
          simp [A, glToAffinePerm]
        rw [h1, hφ_dot]
        simp [M, rowReplaceGL, Matrix.mulVec, dotProduct]
      have heq_z : boolToZMod2Vec (A (A⁻¹ y)) i₀ = boolToZMod2Vec (A x₀) i₀ := by
        rw [hcoord, hcoord, hφ_eq]
      rw [boolToZMod2Vec_apply, boolToZMod2Vec_apply] at heq_z
      exact Cslib.BitString.bitEquiv.symm.injective heq_z
    rcases const_row_imp_affineConjugate_controlledPerm P' i₀ (A x₀ i₀) hconst with
      ⟨Q, hQconj, hQcard⟩
    refine ⟨Q, (affineConjugate_equivalence (m + 1)).trans
      ((affineConjugate_iff _ _).mpr
        ⟨A⁻¹, (affinePermSubgroup (m + 1)).inv_mem hA, by simp [P']; group⟩) hQconj, ?_⟩
    rw [hQcard, card_permSupport_conj, hk]

/-- **Corollary `CorCS2` (main.tex:477)**: Any length-$k$ cycle structure on $m > k - 1$ qubits
(i.e. $k \le m$) lies in $\mathcal{CH}$ only if every nontrivial cycle has length $2^{k_i}$ with
$k_i \ge 1$. -/
theorem cycleType_two_pow_of_inCliffordHierarchy {m k : ℕ}
    (P : Equiv.Perm (Fin m → Bool)) (hk : (permSupport P).card = k) (hmk : k ≤ m)
    (hCH : inCliffordHierarchy m (permUnitaryHom m P)) :
    ∀ c ∈ P.cycleType, ∃ t : ℕ, 1 ≤ t ∧ c = 2 ^ t := by
  intro c hc
  by_cases hm0 : m = 0
  · subst hm0
    have hk0 : k = 0 := by omega
    have hP1 : P = 1 := (permSupport_eq_empty_iff P).mp (Finset.card_eq_zero.mp (hk.trans hk0))
    rw [hP1, Equiv.Perm.cycleType_one] at hc
    exact absurd hc (Multiset.notMem_zero c)
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rcases exists_affineConjugate_controlledPerm_of_card_support_le P hk hmk with
      ⟨Q, hconj, _⟩
    have hQ_CH : inCliffordHierarchy (m' + 1) (controlledUnitary (permUnitaryHom m' Q)) := by
      rw [controlledUnitary_permUnitaryHom]
      exact (AffineEquiv.inCliffordHierarchy_iff (affineConjugate_imp_affineEquiv hconj)).mp hCH
    rcases (controlledUnitary_inCliffordHierarchy_imp _ hQ_CH).2 with ⟨r, hr⟩
    have hQpow : Q ^ (2 ^ r) = 1 := by
      apply permUnitaryHom_injective m'
      rw [map_pow, map_one]
      exact hr
    have hctrlpow : (controlledPerm Q) ^ (2 ^ r) = 1 := by
      apply permUnitaryHom_injective (m' + 1)
      rw [map_pow, map_one, ← controlledUnitary_permUnitaryHom]
      have hpow_ctrl : ∀ t : ℕ, (controlledUnitary (permUnitaryHom m' Q)) ^ t =
          controlledUnitary ((permUnitaryHom m' Q) ^ t) := by
        intro t
        induction t with
        | zero =>
          rw [pow_zero, pow_zero, controlledUnitary_eq_blockDiag]
          apply Subtype.ext; ext y x
          rw [blockDiagUnitary_apply, unitary_one_val, Matrix.one_apply]
          by_cases h0 : y 0 = x 0
          · simp only [h0, ↓reduceIte, unitary_one_val, Matrix.one_apply]
            have hiff : y = x ↔ Fin.tail y = Fin.tail x :=
              ⟨fun h => by rw [h], fun ht => by
                rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail x, h0, ht]⟩
            rw [if_congr hiff rfl rfl]
            cases x 0 <;> rfl
          · have hne : y ≠ x := fun h => h0 (congr_fun h 0)
            simp [h0, hne]
        | succ t iht =>
          rw [pow_succ, pow_succ, iht, controlledUnitary_eq_blockDiag,
            controlledUnitary_eq_blockDiag, controlledUnitary_eq_blockDiag,
            blockDiagUnitary_mul, one_mul]
      rw [hpow_ctrl, hr, controlledUnitary_eq_blockDiag]
      apply Subtype.ext; ext y x
      rw [blockDiagUnitary_apply, unitary_one_val, Matrix.one_apply]
      by_cases h0 : y 0 = x 0
      · simp only [h0, ↓reduceIte, unitary_one_val, Matrix.one_apply]
        have hiff : y = x ↔ Fin.tail y = Fin.tail x :=
          ⟨fun h => by rw [h], fun ht => by
            rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail x, h0, ht]⟩
        rw [if_congr hiff rfl rfl]
        cases x 0 <;> rfl
      · have hne : y ≠ x := fun h => h0 (congr_fun h 0)
        simp [h0, hne]
    rcases (affineConjugate_iff _ _).mp hconj with ⟨A, _, hPeq⟩
    have hPpow : P ^ (2 ^ r) = 1 := by
      rw [hPeq, conj_pow, hctrlpow, mul_one, mul_inv_cancel]
    have hord : orderOf P ∣ 2 ^ r := orderOf_dvd_of_pow_eq_one hPpow
    have hcdvd : c ∣ 2 ^ r := dvd_trans (Equiv.Perm.dvd_of_mem_cycleType hc) hord
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hcdvd with ⟨t, _, rfl⟩
    have hc2 : 2 ≤ 2 ^ t := Equiv.Perm.two_le_of_mem_cycleType hc
    refine ⟨t, ?_, rfl⟩
    by_contra ht0
    have ht : t = 0 := by omega
    subst ht; omega

/-- **Corollary `CorCS` (main.tex:471)**: Special case of `CorCS2` for $m > k$. -/
theorem cycleType_two_pow_of_inCliffordHierarchy_gt {m k : ℕ}
    (P : Equiv.Perm (Fin m → Bool)) (hk : (permSupport P).card = k) (hmk : k < m)
    (hCH : inCliffordHierarchy m (permUnitaryHom m P)) :
    ∀ c ∈ P.cycleType, ∃ t : ℕ, 1 ≤ t ∧ c = 2 ^ t :=
  cycleType_two_pow_of_inCliffordHierarchy P hk (Nat.le_of_lt hmk) hCH

end Papers.arxiv_2507_14370
