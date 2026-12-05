module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.Defs
public import Papers.arxiv_2509_11322.PlanarGraphOps
public import Papers.arxiv_2509_11322.PlanarDiskGadget

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear Circuit Separator Rank Bound and Unconditional Realizations

This module proves the core bilinear-rank separation theorem (`Sub-Claim split`, `Sub-Claim
bilrank`, `Claim rankbound`, `Claim claim:rankbound2`) and provides unconditional formula and
planar ABP realizations for arbitrary bilinear forms `yᵀ M x`.

## Main results

* `bilinear_circuit_separator_split` (`Sub-Claim split` & `Sub-Claim bilrank`,
  `planar-circuit.tex:123-161`): under any vertex separator `V*` separating `X₁`-leaves from
  `Y₁`-leaves in a bilinear circuit `Φ`, the bilinear matrix of the restricted circuit splits as
  `A + B + D` with `rank(A), rank(B), rank(D) ≤ |V*|`.
* `bilinear_circuit_separator_rank_le` (`Claim rankbound` & `Claim claim:rankbound2`,
  `planar-circuit.tex:112-166`, `ro-planar-circuits.tex:17-24`): `rank(M') ≤ 3 * |V*|`.
* `exists_formula_bilinearForm`: every bilinear form is computable by a fan-in-2 formula.
* `exists_planar_abp_bilinearForm`: every bilinear form is computable by a planar ABP.
* `planarCircuitSize_le_formulaSize`: `C_p(f) ≤ L(f)` for every formula-computable polynomial `f`.
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial Matrix Finset

section BilinearRankBound

variable {F : Type*} [Field F]

/-! ### 1. Matrix Rank Helpers -/

private noncomputable def xVec {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) : Fin n → F :=
  fun j => f.coeff (Finsupp.single (Sum.inl j) 1)

private noncomputable def yVec {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) : Fin n → F :=
  fun i => f.coeff (Finsupp.single (Sum.inr i) 1)

private lemma xVec_zero {n : ℕ} : xVec (0 : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  ext j; simp [xVec]

private lemma yVec_zero {n : ℕ} : yVec (0 : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  ext i; simp [yVec]

private lemma xVec_add {n : ℕ} (f g : MvPolynomial (Fin n ⊕ Fin n) F) :
    xVec (f + g) = xVec f + xVec g := by
  ext j; simp [xVec]

private lemma yVec_add {n : ℕ} (f g : MvPolynomial (Fin n ⊕ Fin n) F) :
    yVec (f + g) = yVec f + yVec g := by
  ext i; simp [yVec]

private lemma xVec_C_mul {n : ℕ} (c : F) (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    xVec (C c * f) = c • xVec f := by
  ext j; simp [xVec, coeff_C_mul]

private lemma yVec_C_mul {n : ℕ} (c : F) (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    yVec (C c * f) = c • yVec f := by
  ext i; simp [yVec, coeff_C_mul]

private lemma xVec_sum {ι' : Type*} {n : ℕ} (s : Finset ι')
    (g : ι' → MvPolynomial (Fin n ⊕ Fin n) F) :
    xVec (∑ k ∈ s, g k) = ∑ k ∈ s, xVec (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xVec_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, xVec_add, ih]

private lemma yVec_sum {ι' : Type*} {n : ℕ} (s : Finset ι')
    (g : ι' → MvPolynomial (Fin n ⊕ Fin n) F) :
    yVec (∑ k ∈ s, g k) = ∑ k ∈ s, yVec (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [yVec_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, yVec_add, ih]

private lemma xVec_C {n : ℕ} (c : F) : xVec (C c : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  ext j
  simp only [xVec, coeff_C, Pi.zero_apply, ite_eq_right_iff]
  intro h
  have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl j)) h
  simp at this

private lemma yVec_C {n : ℕ} (c : F) : yVec (C c : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  ext i
  simp only [yVec, coeff_C, Pi.zero_apply, ite_eq_right_iff]
  intro h
  have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) h
  simp at this

private lemma yVec_X_inl {n : ℕ} (j : Fin n) :
    yVec (X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  ext i
  simp only [yVec, coeff_X, Pi.zero_apply, ite_eq_right_iff]
  intro h
  have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl j)) h
  simp at this

private lemma xVec_X_inr {n : ℕ} (i : Fin n) :
    xVec (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  ext j
  simp only [xVec, coeff_X, Pi.zero_apply, ite_eq_right_iff]
  intro h
  have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) h
  simp at this

private lemma yVec_bilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    yVec (bilinearForm M) = 0 := by
  have h := yLinearPart_bilinearForm M
  ext i
  have hi := congrArg (fun p : MvPolynomial (Fin n ⊕ Fin n) F =>
    p.coeff (Finsupp.single (Sum.inr i) 1)) h
  simp only [yLinearPart_eq_sum, coeff_sum, coeff_C_mul, coeff_X] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa [yVec] using hi
  · intro k _ hki
    have hne : Finsupp.single (Sum.inr k : Fin n ⊕ Fin n) 1 ≠ Finsupp.single (Sum.inr i) 1 := by
      intro h'
      have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr k)) h'
      simp [hki] at this
    simp [hne]
  · intro hi'; exact absurd (Finset.mem_univ i) hi'

private lemma xVec_bilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    xVec (bilinearForm M) = 0 := by
  have h := xLinearPart_bilinearForm M
  ext j
  have hj := congrArg (fun p : MvPolynomial (Fin n ⊕ Fin n) F =>
    p.coeff (Finsupp.single (Sum.inl j) 1)) h
  simp only [xLinearPart_eq_sum, coeff_sum, coeff_C_mul, coeff_X] at hj
  rw [Finset.sum_eq_single j] at hj
  · simpa [xVec] using hj
  · intro k _ hkj
    have hne : Finsupp.single (Sum.inl k : Fin n ⊕ Fin n) 1 ≠ Finsupp.single (Sum.inl j) 1 := by
      intro h'
      have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl k)) h'
      simp [hkj] at this
    simp [hne]
  · intro hj'; exact absurd (Finset.mem_univ j) hj'

private lemma bilinearMatrix_mul_xLinear_yLinear {n : ℕ} {f g : MvPolynomial (Fin n ⊕ Fin n) F}
    (hf : IsXLinearForm f) (hg : IsYLinearForm g) (c : F) :
    bilinearMatrix (C c * (f * g)) = Matrix.of fun i j => c * (yVec g i * xVec f j) := by
  have hf_eq : f = ∑ j : Fin n, C (xVec f j) * X (Sum.inl j) := (xLinearPart_eq_self hf).symm
  have hg_eq : g = ∑ i : Fin n, C (yVec g i) * X (Sum.inr i) := (yLinearPart_eq_self hg).symm
  conv_lhs => rw [hf_eq, hg_eq]
  rw [mul_xLinear_yLinear_eq_bilinearForm, ← bilinearForm_smul, bilinearMatrix_bilinearForm]
  ext i j; simp [Matrix.smul_apply, smul_eq_mul]

private lemma rank_add_le' {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  calc (A + B).rank = Module.finrank F (LinearMap.range (A + B).mulVecLin) := rfl
    _ ≤ Module.finrank F (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
          Submodule F (Fin m → F)) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank F (LinearMap.range A.mulVecLin) +
          Module.finrank F (LinearMap.range B.mulVecLin) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
        omega

private lemma rank_smul_le' {m n : ℕ} (c : F) (A : Matrix (Fin m) (Fin n) F) :
    (c • A).rank ≤ A.rank := by
  have hsub : LinearMap.range (c • A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨c • x, ?_⟩
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Submodule.finrank_mono hsub

private lemma rank_le_card_of_range_le_span {m n : ℕ} {ι' : Type*}
    (A : Matrix (Fin m) (Fin n) F) (S : Finset ι') (v : ι' → (Fin m → F))
    (hsub : LinearMap.range A.mulVecLin ≤ Submodule.span F (v '' (S : Set ι'))) :
    A.rank ≤ S.card := by
  classical
  have himg : (v '' (S : Set ι')) = ((S.image v : Finset (Fin m → F)) : Set (Fin m → F)) := by
    ext x; simp
  calc A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
    _ ≤ Module.finrank F (Submodule.span F (v '' (S : Set ι'))) := Submodule.finrank_mono hsub
    _ = Module.finrank F (Submodule.span F ((S.image v : Finset (Fin m → F)) : Set (Fin m →
      F))) := by
        rw [himg]
    _ ≤ (S.image v).card := by
        simpa [Set.ncard_coe_finset] using
          finrank_span_le_card (R := F) (s := ((S.image v : Finset (Fin m → F)) : Set (Fin m → F)))
    _ ≤ S.card := Finset.card_image_le

private lemma rank_le_card_of_transpose_range_le_span {m n : ℕ} {ι' : Type*}
    (A : Matrix (Fin m) (Fin n) F) (S : Finset ι') (v : ι' → (Fin n → F))
    (hsub : LinearMap.range Aᵀ.mulVecLin ≤ Submodule.span F (v '' (S : Set ι'))) :
    A.rank ≤ S.card := by
  rw [← Matrix.rank_transpose]
  exact rank_le_card_of_range_le_span Aᵀ S v hsub

private lemma rank_outerProduct_le_one {m n : ℕ} (b : Fin m → F) (a : Fin n → F) :
    (Matrix.of fun i j => b i * a j).rank ≤ 1 := by
  have hsub : LinearMap.range (Matrix.of fun i j => b i * a j).mulVecLin ≤
      Submodule.span F ((fun _ : Fin 1 => b) '' (({0} : Finset (Fin 1)) : Set (Fin 1))) := by
    rintro _ ⟨x, rfl⟩
    have heq : (Matrix.of fun i j => b i * a j).mulVecLin x = (∑ j : Fin n, a j * x j) • b := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
  exact (rank_le_card_of_range_le_span _ {0} (fun _ => b) hsub).trans (by simp)

private lemma rank_submatrix_le {m n k l : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (r : Fin k → Fin m) (c : Fin l → Fin n) :
    (M.submatrix r c).rank ≤ M.rank := by
  let P : Matrix (Fin k) (Fin m) F := Matrix.of fun i a => if a = r i then 1 else 0
  let Q : Matrix (Fin n) (Fin l) F := Matrix.of fun b j => if b = c j then 1 else 0
  have hfac : M.submatrix r c = P * M * Q := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply]
    rw [Finset.sum_eq_single (c j)]
    · rw [Finset.sum_eq_single (r i)]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfac]
  exact (Matrix.rank_mul_le_left (P * M) Q).trans (Matrix.rank_mul_le_right P M)

private lemma restrictVars_X {ι : Type*} (P : ι → Prop) [DecidablePred P] (x : ι) :
    ArithCircuit.restrictVars (F := F) P (X x) = if P x then X x else 0 := by
  let Φ1 : ArithCircuit F ι :=
    { size := 1
      gate := fun _ => .var x
      inEdges := fun _ => ∅
      wireWeight := fun _ _ => 1
      acyclic := fun _ _ h => (Finset.notMem_empty _ h).elim
      input_inEdges_empty := fun _ _ => rfl }
  let z0 : Fin Φ1.size := ⟨0, Nat.zero_lt_one⟩
  have h := ArithCircuit.gatePoly_zeroOut Φ1 P z0
  rw [ArithCircuit.gatePoly_var Φ1 (v := z0) (x := x) rfl] at h
  rw [← h]
  by_cases hPx : P x
  · rw [ite_eq_left hPx]
    exact ArithCircuit.gatePoly_var (Φ1.zeroOut P) (v := z0) (x := x)
      (by simp [ArithCircuit.zeroOut_gate, Φ1, hPx])
  · rw [ite_eq_right hPx]
    have hc := ArithCircuit.gatePoly_const (Φ1.zeroOut P) (v := z0) (c := 0)
      (by simp [ArithCircuit.zeroOut_gate, Φ1, hPx])
    simpa using hc

private lemma bilinearMatrix_restrictVars {n : ℕ} (X₁ Y₁ : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) F) :
    let P : Fin n ⊕ Fin n → Prop := fun z => (∃ j ∈ X₁, z = .inl j) ∨ (∃ i ∈ Y₁, z = .inr i)
    bilinearMatrix (ArithCircuit.restrictVars P (bilinearForm M)) =
      Matrix.of fun i j => if i ∈ Y₁ ∧ j ∈ X₁ then M i j else 0 := by
  intro P
  have heq : ArithCircuit.restrictVars P (bilinearForm M) =
      bilinearForm (Matrix.of fun i j => if i ∈ Y₁ ∧ j ∈ X₁ then M i j else 0) := by
    simp only [bilinearForm_eq_sum, map_sum, map_mul, ← algebraMap_eq, AlgHom.commutes,
      restrictVars_X, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ Y₁ <;> by_cases hj : j ∈ X₁ <;> simp [P, hi, hj]
  rw [heq, bilinearMatrix_bilinearForm]

/-! ### 2. `Sub-Claim split`, `Sub-Claim bilrank`, `Claim rankbound`, `Claim claim:rankbound2` -/

/-- **`Sub-Claim split` & `Sub-Claim bilrank`** (`planar-circuit.tex:123-161`): given ANY bilinear
circuit `Φ` (`Φ.IsBilinearCircuit`), a separator `V*`, and variable subsets `X₁, Y₁` such that no
connected component of `Φ.underlyingGraph \ V*` contains both an `X₁`-leaf and a `Y₁`-leaf, the
bilinear matrix of the restricted circuit at every gate `v` decomposes as `A + B + D` with
`A.rank ≤ |V*|`, `B.rank ≤ |V*|`, and `D.rank ≤ |V*|`. -/
theorem bilinear_circuit_separator_split {n : ℕ} (Φ : ArithCircuit F (Fin n ⊕ Fin n))
    (hbil : Φ.IsBilinearCircuit) (Vstar : Finset (Fin Φ.size))
    (X₁ Y₁ : Finset (Fin n))
    (hsep : ∀ (u v : Fin Φ.size) (hu : u ∉ Vstar) (hv : v ∉ Vstar),
      (Φ.underlyingGraph.induce {w : Fin Φ.size | w ∉ Vstar}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
      ∀ j ∈ X₁, ∀ i ∈ Y₁, ¬ (Φ.gate u = .var (.inl j) ∧ Φ.gate v = .var (.inr i))) :
    let P : Fin n ⊕ Fin n → Prop := fun z => (∃ j ∈ X₁, z = .inl j) ∨ (∃ i ∈ Y₁, z = .inr i)
    let Φ' := Φ.zeroOut P
    ∀ v : Fin Φ'.size,
      ∃ A B D : Matrix (Fin n) (Fin n) F,
        bilinearMatrix (Φ'.gatePoly v) = A + B + D ∧
        A.rank ≤ Vstar.card ∧ B.rank ≤ Vstar.card ∧ D.rank ≤ Vstar.card := by
  classical
  intro P Φ'
  have hbil' : Φ'.IsBilinearCircuit := Φ.isBilinearCircuit_zeroOut P hbil
  let G' := Φ'.underlyingGraph.induce {w : Fin Φ.size | w ∉ Vstar}
  have hG'_eq : Φ'.underlyingGraph = Φ.underlyingGraph := Φ.underlyingGraph_zeroOut P
  let NoY (v : Fin Φ'.size) : Prop :=
    ∃ hv : v ∉ Vstar, ∀ (w : Fin Φ'.size) (hw : w ∉ Vstar),
      G'.Reachable ⟨v, hv⟩ ⟨w, hw⟩ → ∀ i : Fin n, Φ'.gate w ≠ .var (.inr i)
  let NoX (v : Fin Φ'.size) : Prop :=
    ∃ hv : v ∉ Vstar, ∀ (w : Fin Φ'.size) (hw : w ∉ Vstar),
      G'.Reachable ⟨v, hv⟩ ⟨w, hw⟩ → ∀ j : Fin n, Φ'.gate w ≠ .var (.inl j)
  have hcover : ∀ v : Fin Φ'.size, v ∉ Vstar → NoY v ∨ NoX v := by
    intro v hv
    by_cases hY : ∃ (w : Fin Φ'.size) (hw : w ∉ Vstar) (i : Fin n),
        G'.Reachable ⟨v, hv⟩ ⟨w, hw⟩ ∧ Φ'.gate w = .var (.inr i)
    · right
      refine ⟨hv, fun u hu hru j hgu => ?_⟩
      obtain ⟨w, hw, i, hrw, hgw⟩ := hY
      have hgu0 : Φ.gate u = .var (.inl j) ∧ j ∈ X₁ := by
        dsimp only [Φ'] at hgu
        rw [Φ.zeroOut_gate P u] at hgu
        cases hg : Φ.gate u with
        | var z =>
          rw [hg] at hgu; dsimp only at hgu
          by_cases hPz : P z
          · rw [ite_eq_left hPz] at hgu; cases hgu; exact ⟨rfl, by simpa [P] using hPz⟩
          · rw [ite_eq_right hPz] at hgu; cases hgu
        | _ => rw [hg] at hgu; cases hgu
      have hgw0 : Φ.gate w = .var (.inr i) ∧ i ∈ Y₁ := by
        dsimp only [Φ'] at hgw
        rw [Φ.zeroOut_gate P w] at hgw
        cases hg : Φ.gate w with
        | var z =>
          rw [hg] at hgw; dsimp only at hgw
          by_cases hPz : P z
          · rw [ite_eq_left hPz] at hgw; cases hgw; exact ⟨rfl, by simpa [P] using hPz⟩
          · rw [ite_eq_right hPz] at hgw; cases hgw
        | _ => rw [hg] at hgw; cases hgw
      have hreach : (Φ.underlyingGraph.induce {x : Fin Φ.size | x ∉ Vstar}).Reachable
          ⟨u, hu⟩ ⟨w, hw⟩ := by
        have h1 : G'.Reachable ⟨u, hu⟩ ⟨w, hw⟩ := hru.symm.trans hrw
        simpa only [G', hG'_eq] using h1
      exact hsep u w hu hw hreach j hgu0.2 i hgw0.2 ⟨hgu0.1, hgw0.1⟩
    · left
      push Not at hY
      exact ⟨hv, fun w hw hrw i hgw => hY w hw i hrw hgw⟩
  let Vstar' : Finset (Fin Φ'.size) := Vstar
  let SY : Submodule F (Fin n → F) :=
    Submodule.span F ((fun u => yVec (Φ'.gatePoly u)) '' (Vstar' : Set (Fin Φ'.size)))
  let SX : Submodule F (Fin n → F) :=
    Submodule.span F ((fun u => xVec (Φ'.gatePoly u)) '' (Vstar' : Set (Fin Φ'.size)))
  have hNoY_span : ∀ k (v : Fin Φ'.size), v.val < k → NoY v → yVec (Φ'.gatePoly v) ∈ SY := by
    intro k
    induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv ⟨hvS, hnoY⟩
      cases hgv : Φ'.gate v with
      | const c => rw [Φ'.gatePoly_const hgv, yVec_C]; exact SY.zero_mem
      | var z =>
        cases z with
        | inl j => rw [Φ'.gatePoly_var hgv, yVec_X_inl]; exact SY.zero_mem
        | inr i => exact absurd hgv (hnoY v hvS (SimpleGraph.Reachable.refl _) i)
      | mul =>
        obtain ⟨u, w, huw, hin, hx, hy⟩ := Φ'.isBilinearCircuit_iff.mp hbil' v hgv
        rw [Φ'.gatePoly_mul hgv, hin, Finset.prod_pair huw]
        have ha : Φ'.gatePoly u = ∑ j : Fin n, C (xVec (Φ'.gatePoly u) j) * X (Sum.inl j) :=
          (xLinearPart_eq_self hx).symm
        have hb : Φ'.gatePoly w = ∑ i : Fin n, C (yVec (Φ'.gatePoly w) i) * X (Sum.inr i) :=
          (yLinearPart_eq_self hy).symm
        rw [ha, hb]
        have hprod : (C (Φ'.wireWeight u v) *
              ∑ j : Fin n, C (xVec (Φ'.gatePoly u) j) * X (Sum.inl j)) *
            (C (Φ'.wireWeight w v) *
              ∑ i : Fin n, C (yVec (Φ'.gatePoly w) i) * X (Sum.inr i)) =
            C (Φ'.wireWeight u v * Φ'.wireWeight w v) *
              bilinearForm (Matrix.of fun i j =>
                yVec (Φ'.gatePoly w) i * xVec (Φ'.gatePoly u) j) := by
          rw [← mul_xLinear_yLinear_eq_bilinearForm, map_mul]; ring
        rw [hprod, yVec_C_mul, yVec_bilinearForm, smul_zero]; exact SY.zero_mem
      | add =>
        rw [Φ'.gatePoly_add hgv, yVec_sum]
        refine SY.sum_mem fun u hu => ?_
        rw [yVec_C_mul]
        refine SY.smul_mem _ ?_
        by_cases huS : u ∈ Vstar
        · exact Submodule.subset_span ⟨u, huS, rfl⟩
        · have hadj : G'.Adj ⟨v, hvS⟩ ⟨u, huS⟩ := Φ'.underlyingGraph_adj_iff.mpr (Or.inr hu)
          have hlt : u.val < k := by have := Fin.lt_def.mp (Φ'.acyclic v u hu); omega
          exact ih u hlt ⟨huS, fun w hw hrw i => hnoY w hw (hadj.reachable.trans hrw) i⟩
  have hNoX_span : ∀ k (v : Fin Φ'.size), v.val < k → NoX v → xVec (Φ'.gatePoly v) ∈ SX := by
    intro k
    induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv ⟨hvS, hnoX⟩
      cases hgv : Φ'.gate v with
      | const c => rw [Φ'.gatePoly_const hgv, xVec_C]; exact SX.zero_mem
      | var z =>
        cases z with
        | inl j => exact absurd hgv (hnoX v hvS (SimpleGraph.Reachable.refl _) j)
        | inr i => rw [Φ'.gatePoly_var hgv, xVec_X_inr]; exact SX.zero_mem
      | mul =>
        obtain ⟨u, w, huw, hin, hx, hy⟩ := Φ'.isBilinearCircuit_iff.mp hbil' v hgv
        rw [Φ'.gatePoly_mul hgv, hin, Finset.prod_pair huw]
        have ha : Φ'.gatePoly u = ∑ j : Fin n, C (xVec (Φ'.gatePoly u) j) * X (Sum.inl j) :=
          (xLinearPart_eq_self hx).symm
        have hb : Φ'.gatePoly w = ∑ i : Fin n, C (yVec (Φ'.gatePoly w) i) * X (Sum.inr i) :=
          (yLinearPart_eq_self hy).symm
        rw [ha, hb]
        have hprod : (C (Φ'.wireWeight u v) *
              ∑ j : Fin n, C (xVec (Φ'.gatePoly u) j) * X (Sum.inl j)) *
            (C (Φ'.wireWeight w v) *
              ∑ i : Fin n, C (yVec (Φ'.gatePoly w) i) * X (Sum.inr i)) =
            C (Φ'.wireWeight u v * Φ'.wireWeight w v) *
              bilinearForm (Matrix.of fun i j =>
                yVec (Φ'.gatePoly w) i * xVec (Φ'.gatePoly u) j) := by
          rw [← mul_xLinear_yLinear_eq_bilinearForm, map_mul]; ring
        rw [hprod, xVec_C_mul, xVec_bilinearForm, smul_zero]; exact SX.zero_mem
      | add =>
        rw [Φ'.gatePoly_add hgv, xVec_sum]
        refine SX.sum_mem fun u hu => ?_
        rw [xVec_C_mul]
        refine SX.smul_mem _ ?_
        by_cases huS : u ∈ Vstar
        · exact Submodule.subset_span ⟨u, huS, rfl⟩
        · have hadj : G'.Adj ⟨v, hvS⟩ ⟨u, huS⟩ := Φ'.underlyingGraph_adj_iff.mpr (Or.inr hu)
          have hlt : u.val < k := by have := Fin.lt_def.mp (Φ'.acyclic v u hu); omega
          exact ih u hlt ⟨huS, fun w hw hrw j => hnoX w hw (hadj.reachable.trans hrw) j⟩
  -- Define the three subspaces of `Matrix (Fin n) (Fin n) F` closed under linear combinations:
  -- 1. `A` has column space `≤ SY` (so `A.rank ≤ Vstar.card`).
  -- 2. `B` has row space `≤ SX` (so `B.rank ≤ Vstar.card`).
  -- 3. `D` is a linear combination `∑ w ∈ Vstar_mul, c w • bilinearMatrix (Φ'.gatePoly w)`
  --    (so `D.rank ≤ Vstar_mul.card ≤ Vstar.card` because each `.mul` gate has rank `≤ 1`!).
  let Vmul : Finset (Fin Φ'.size) := Vstar.filter fun w => Φ'.gate w = .mul
  have hmul_rank1 : ∀ w ∈ Vmul, (bilinearMatrix (Φ'.gatePoly w)).rank ≤ 1 := by
    intro w hw
    have hgw : Φ'.gate w = .mul := (Finset.mem_filter.mp hw).2
    obtain ⟨u, v, huv, hin, hx, hy⟩ := Φ'.isBilinearCircuit_iff.mp hbil' w hgw
    rw [Φ'.gatePoly_mul hgw, hin, Finset.prod_pair huv]
    have hprod : (C (Φ'.wireWeight u w) * Φ'.gatePoly u) *
        (C (Φ'.wireWeight v w) * Φ'.gatePoly v) =
        C (Φ'.wireWeight u w * Φ'.wireWeight v w) * (Φ'.gatePoly u * Φ'.gatePoly v) := by
      rw [map_mul]; ring
    rw [hprod, bilinearMatrix_mul_xLinear_yLinear hx hy]
    have hEq : (Matrix.of fun i j =>
        (Φ'.wireWeight u w * Φ'.wireWeight v w) *
          (yVec (Φ'.gatePoly v) i * xVec (Φ'.gatePoly u) j)) =
        Matrix.of fun i j =>
          ((Φ'.wireWeight u w * Φ'.wireWeight v w) * yVec (Φ'.gatePoly v) i) *
            xVec (Φ'.gatePoly u) j := by
      ext i j; simp [mul_assoc]
    rw [hEq]
    exact rank_outerProduct_le_one _ _
  have hind : ∀ k (v : Fin Φ'.size), v.val < k →
      ∃ (A B : Matrix (Fin n) (Fin n) F) (coeffD : Fin Φ'.size → F),
        bilinearMatrix (Φ'.gatePoly v) = A + B +
          ∑ w ∈ Vmul, coeffD w • bilinearMatrix (Φ'.gatePoly w) ∧
        LinearMap.range A.mulVecLin ≤ SY ∧
        LinearMap.range Bᵀ.mulVecLin ≤ SX := by
    intro k
    induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv
      cases hgv : Φ'.gate v with
      | const c =>
        refine ⟨0, 0, fun _ => 0, ?_, by simp, by simp⟩
        rw [Φ'.gatePoly_const hgv, bilinearMatrix_C]; simp
      | var z =>
        refine ⟨0, 0, fun _ => 0, ?_, by simp, by simp⟩
        rw [Φ'.gatePoly_var hgv, bilinearMatrix_X]; simp
      | add =>
        have hch : ∀ u ∈ Φ'.inEdges v,
            ∃ (A B : Matrix (Fin n) (Fin n) F) (coeffD : Fin Φ'.size → F),
              bilinearMatrix (Φ'.gatePoly u) = A + B +
                ∑ w ∈ Vmul, coeffD w • bilinearMatrix (Φ'.gatePoly w) ∧
              LinearMap.range A.mulVecLin ≤ SY ∧
              LinearMap.range Bᵀ.mulVecLin ≤ SX := fun u hu =>
          ih u (by have := Fin.lt_def.mp (Φ'.acyclic v u hu); omega)
        choose Au Bu cDu hEqU hAU hBU using fun u : Φ'.inEdges v => hch u.1 u.2
        let A := ∑ u ∈ (Φ'.inEdges v).attach, Φ'.wireWeight u.1 v • Au u
        let B := ∑ u ∈ (Φ'.inEdges v).attach, Φ'.wireWeight u.1 v • Bu u
        let cD : Fin Φ'.size → F := fun w =>
          ∑ u ∈ (Φ'.inEdges v).attach, Φ'.wireWeight u.1 v * cDu u w
        refine ⟨A, B, cD, ?_, ?_, ?_⟩
        · rw [Φ'.gatePoly_add hgv]
          have hbm : bilinearMatrix (∑ u ∈ Φ'.inEdges v, C (Φ'.wireWeight u v) * Φ'.gatePoly u) =
              ∑ u ∈ (Φ'.inEdges v).attach,
                Φ'.wireWeight u.1 v • bilinearMatrix (Φ'.gatePoly u.1) := by
            rw [← Finset.sum_attach (Φ'.inEdges v)
              (fun u => C (Φ'.wireWeight u v) * Φ'.gatePoly u)]
            have hsum_bm : ∀ (s : Finset {x // x ∈ Φ'.inEdges v})
                (g : {x // x ∈ Φ'.inEdges v} → MvPolynomial (Fin n ⊕ Fin n) F),
                bilinearMatrix (∑ u ∈ s, g u) = ∑ u ∈ s, bilinearMatrix (g u) := fun s g => by
              induction s using Finset.induction with
              | empty => simp [bilinearMatrix_zero]
              | @insert a s' ha ihs =>
                rw [Finset.sum_insert ha, bilinearMatrix_add, ihs, Finset.sum_insert ha]
            rw [hsum_bm]
            exact Finset.sum_congr rfl fun u _ => bilinearMatrix_C_mul _ _
          rw [hbm]
          have hD : ∑ w ∈ Vmul, cD w • bilinearMatrix (Φ'.gatePoly w) =
              ∑ u ∈ (Φ'.inEdges v).attach, Φ'.wireWeight u.1 v •
                ∑ w ∈ Vmul, cDu u w • bilinearMatrix (Φ'.gatePoly w) := by
            simp only [cD, Finset.sum_smul, Finset.smul_sum, mul_smul]
            rw [Finset.sum_comm]
          rw [hD, show A + B + _ = ∑ u ∈ (Φ'.inEdges v).attach,
              Φ'.wireWeight u.1 v • (Au u + Bu u +
                ∑ w ∈ Vmul, cDu u w • bilinearMatrix (Φ'.gatePoly w)) by
            simp only [A, B, smul_add, Finset.sum_add_distrib]]
          exact Finset.sum_congr rfl fun u _ => congrArg _ (hEqU u)
        · rintro _ ⟨x, rfl⟩
          have hmv : A.mulVecLin x = ∑ u ∈ (Φ'.inEdges v).attach,
              Φ'.wireWeight u.1 v • (Au u).mulVecLin x := by
            ext i
            simp only [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
              Matrix.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [hmv]
          exact SY.sum_mem fun u _ => SY.smul_mem _ (hAU u ⟨x, rfl⟩)
        · rintro _ ⟨x, rfl⟩
          have hmv : Bᵀ.mulVecLin x = ∑ u ∈ (Φ'.inEdges v).attach,
              Φ'.wireWeight u.1 v • (Bu u)ᵀ.mulVecLin x := by
            ext j
            simp only [B, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
              Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [hmv]
          exact SX.sum_mem fun u _ => SX.smul_mem _ (hBU u ⟨x, rfl⟩)
      | mul =>
        by_cases hvS : v ∈ Vstar
        · have hvM : v ∈ Vmul := Finset.mem_filter.mpr ⟨hvS, hgv⟩
          refine ⟨0, 0, fun w => if w = v then 1 else 0, ?_, by simp, by simp⟩
          simp only [zero_add]
          rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hwv; simp [hwv]
          · intro hnot; exact absurd hvM hnot
        · obtain ⟨u, w, huw, hin, hx, hy⟩ := Φ'.isBilinearCircuit_iff.mp hbil' v hgv
          have hprod : Φ'.gatePoly v =
              C (Φ'.wireWeight u v * Φ'.wireWeight w v) * (Φ'.gatePoly u * Φ'.gatePoly w) := by
            rw [Φ'.gatePoly_mul hgv, hin, Finset.prod_pair huw, map_mul]; ring
          have hmat : bilinearMatrix (Φ'.gatePoly v) =
              Matrix.of fun i j => (Φ'.wireWeight u v * Φ'.wireWeight w v) *
                (yVec (Φ'.gatePoly w) i * xVec (Φ'.gatePoly u) j) := by
            rw [hprod, bilinearMatrix_mul_xLinear_yLinear hx hy]
          rcases hcover v hvS with hnoY | hnoX
          · -- `NoY v`: `yVec (Φ'.gatePoly w) ∈ SY`, so column space of `bilinearMatrix` is `≤ SY`!
            have hy_mem : yVec (Φ'.gatePoly w) ∈ SY := by
              by_cases hwS : w ∈ Vstar
              · exact Submodule.subset_span ⟨w, hwS, rfl⟩
              · have hw_in : w ∈ Φ'.inEdges v := by rw [hin]; simp
                have hadj : G'.Adj ⟨v, hvS⟩ ⟨w, hwS⟩ :=
                  Φ'.underlyingGraph_adj_iff.mpr (Or.inr hw_in)
                exact hNoY_span Φ'.size w w.isLt
                  ⟨hwS, fun z hz hrz i => hnoY.2 z hz (hadj.reachable.trans hrz) i⟩
            refine ⟨bilinearMatrix (Φ'.gatePoly v), 0, fun _ => 0, by simp, ?_, by simp⟩
            rintro _ ⟨x, rfl⟩
            have heq : (bilinearMatrix (Φ'.gatePoly v)).mulVecLin x =
                ((Φ'.wireWeight u v * Φ'.wireWeight w v) *
                  ∑ j : Fin n, xVec (Φ'.gatePoly u) j * x j) • yVec (Φ'.gatePoly w) := by
              rw [hmat]; ext i
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
                Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_; ring
            rw [heq]; exact SY.smul_mem _ hy_mem
          · -- `NoX v`: `xVec (Φ'.gatePoly u) ∈ SX`, so row space of `bilinearMatrix` is `≤ SX`!
            have hx_mem : xVec (Φ'.gatePoly u) ∈ SX := by
              by_cases huS : u ∈ Vstar
              · exact Submodule.subset_span ⟨u, huS, rfl⟩
              · have hu_in : u ∈ Φ'.inEdges v := by rw [hin]; simp
                have hadj : G'.Adj ⟨v, hvS⟩ ⟨u, huS⟩ :=
                  Φ'.underlyingGraph_adj_iff.mpr (Or.inr hu_in)
                exact hNoX_span Φ'.size u u.isLt
                  ⟨huS, fun z hz hrz j => hnoX.2 z hz (hadj.reachable.trans hrz) j⟩
            refine ⟨0, bilinearMatrix (Φ'.gatePoly v), fun _ => 0, by simp, by simp, ?_⟩
            rintro _ ⟨x, rfl⟩
            have heq : (bilinearMatrix (Φ'.gatePoly v))ᵀ.mulVecLin x =
                ((Φ'.wireWeight u v * Φ'.wireWeight w v) *
                  ∑ i : Fin n, yVec (Φ'.gatePoly w) i * x i) • xVec (Φ'.gatePoly u) := by
              rw [hmat]; ext j
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_; ring
            rw [heq]; exact SX.smul_mem _ hx_mem
  intro v
  obtain ⟨A, B, cD, hEq, hA, hB⟩ := hind Φ'.size v v.isLt
  let D := ∑ w ∈ Vmul, cD w • bilinearMatrix (Φ'.gatePoly w)
  have hDrank : D.rank ≤ Vstar.card := by
    have hsum : ∀ (S : Finset (Fin Φ'.size)), S ⊆ Vmul →
        (∑ w ∈ S, cD w • bilinearMatrix (Φ'.gatePoly w)).rank ≤ S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hsub
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have ha1 : (cD a • bilinearMatrix (Φ'.gatePoly a)).rank ≤ 1 := by
          exact (rank_smul_le' _ _).trans (hmul_rank1 a (hsub (Finset.mem_insert_self _ _)))
        have hs := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
        exact (rank_add_le' _ _).trans (by omega)
    exact (hsum Vmul (Finset.Subset.refl _)).trans (Finset.card_filter_le _ _)
  exact ⟨A, B, D, hEq, rank_le_card_of_range_le_span A Vstar' _ hA,
    rank_le_card_of_transpose_range_le_span B Vstar' _ hB, hDrank⟩

/-- **`Claim rankbound` & `Claim claim:rankbound2`** (`planar-circuit.tex:112-166`,
`ro-planar-circuits.tex:17-24`): if a bilinear circuit `Φ` computes `bilinearForm M` and `V*`
separates `X₁`-leaves from `Y₁`-leaves, then any `t × t` submatrix of `M` with rows in `Y₁` and
columns in `X₁` has rank at most `3 * |V*|`. -/
theorem bilinear_circuit_separator_rank_le {n t : ℕ} (Φ : ArithCircuit F (Fin n ⊕ Fin n))
    (hbil : Φ.IsBilinearCircuit) {M : Matrix (Fin n) (Fin n) F}
    (hcomp : Φ.Computes (bilinearForm M)) (Vstar : Finset (Fin Φ.size))
    (X₁ Y₁ : Finset (Fin n))
    (hsep : ∀ (u v : Fin Φ.size) (hu : u ∉ Vstar) (hv : v ∉ Vstar),
      (Φ.underlyingGraph.induce {w : Fin Φ.size | w ∉ Vstar}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
      ∀ j ∈ X₁, ∀ i ∈ Y₁, ¬ (Φ.gate u = .var (.inl j) ∧ Φ.gate v = .var (.inr i)))
    (r c : Fin t → Fin n) (hr : ∀ i, r i ∈ Y₁) (hc : ∀ j, c j ∈ X₁) :
    (M.submatrix r c).rank ≤ 3 * Vstar.card := by
  classical
  obtain ⟨o, ho⟩ := (Φ.computes_iff _).mp hcomp
  let P : Fin n ⊕ Fin n → Prop := fun z => (∃ j ∈ X₁, z = .inl j) ∨ (∃ i ∈ Y₁, z = .inr i)
  obtain ⟨A, B, D, hEq, hA, hB, hD⟩ :=
    bilinear_circuit_separator_split Φ hbil Vstar X₁ Y₁ hsep o
  have hsub_eq : M.submatrix r c = (bilinearMatrix ((Φ.zeroOut P).gatePoly o)).submatrix r c := by
    rw [ArithCircuit.gatePoly_zeroOut, ho, bilinearMatrix_restrictVars]
    ext i j; simp [hr i, hc j]
  rw [hsub_eq]
  calc ((bilinearMatrix ((Φ.zeroOut P).gatePoly o)).submatrix r c).rank
      ≤ (bilinearMatrix ((Φ.zeroOut P).gatePoly o)).rank := rank_submatrix_le _ r c
    _ = (A + B + D).rank := by rw [hEq]
    _ ≤ (A + B).rank + D.rank := rank_add_le' _ _
    _ ≤ A.rank + B.rank + D.rank := Nat.add_le_add_right (rank_add_le' _ _) _
    _ ≤ 3 * Vstar.card := by omega

end BilinearRankBound

/-! ### 3. Unconditional Formula & Planar ABP Realizations for Bilinear Forms -/

section BilinearRealizations

variable {F : Type*} [CommRing F]

omit [CommRing F] in
/-- Every formula (`IsFormula`, acyclic underlying graph) is planar. -/
lemma isPlanar_of_isFormula {ι : Type*} (Φ : ArithCircuit F ι) (hF : Φ.IsFormula) :
    Φ.IsPlanar :=
  Φ.isPlanar_iff.mpr (isPlanarGraph_of_isAcyclic Φ.underlyingGraph (Φ.isFormula_iff.mp hF))

/-- Every bilinear form `yᵀ M x` is computable by a fan-in-2 arithmetic formula. -/
theorem exists_formula_bilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    ∃ Φ : ArithCircuit F (Fin n ⊕ Fin n),
      Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.Computes (bilinearForm M) := by
  classical
  let m := n * n
  let sz := 3 * m + m + 1
  have hnpos : ∀ {t : ℕ}, t < m → 0 < n := fun {t} ht => by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [m] at ht
    · exact h
  let Φ : ArithCircuit F (Fin n ⊕ Fin n) :=
    { size := sz
      gate := fun v =>
        if h1 : v.val < 3 * m then
          let k := v.val / 3
          have hk : k < m := by omega
          have hn : 0 < n := hnpos hk
          if v.val % 3 = 0 then .var (.inl ⟨k % n, Nat.mod_lt _ hn⟩)
          else if v.val % 3 = 1 then .var (.inr ⟨k / n, Nat.div_lt_of_lt_mul hk⟩)
          else .mul
        else if v.val = 3 * m then .const 0
        else .add
      inEdges := fun v =>
        if h1 : v.val < 3 * m then
          if v.val % 3 = 2 then {⟨v.val - 2, by omega⟩, ⟨v.val - 1, by omega⟩} else ∅
        else if h2 : v.val = 3 * m then ∅
        else
          let k := v.val - 3 * m - 1
          {⟨v.val - 1, by omega⟩,
           ⟨3 * k + 2, by have hv := v.isLt; dsimp only [sz, k] at hv ⊢; omega⟩}
      wireWeight := fun u v =>
        if v.val ≤ 3 * m then 1
        else
          let k := v.val - 3 * m - 1
          if u.val = 3 * k + 2 then
            if hkm : k < m then
              have hn : 0 < n := hnpos hkm
              M ⟨k / n, Nat.div_lt_of_lt_mul hkm⟩ ⟨k % n, Nat.mod_lt _ hn⟩
            else 1
          else 1
      acyclic := fun v u hu => by
        dsimp only at hu
        split_ifs at hu with h1 h2 h3
        · rcases Finset.mem_insert.mp hu with rfl | h'
          · exact Fin.lt_def.mpr (by dsimp; omega)
          · rw [Finset.mem_singleton.mp h']; exact Fin.lt_def.mpr (by dsimp; omega)
        · exact (Finset.notMem_empty _ hu).elim
        · exact (Finset.notMem_empty _ hu).elim
        · rcases Finset.mem_insert.mp hu with rfl | h'
          · exact Fin.lt_def.mpr (by dsimp; omega)
          · rw [Finset.mem_singleton.mp h']; exact Fin.lt_def.mpr (by dsimp; omega)
      input_inEdges_empty := fun v hv => by
        dsimp only at hv ⊢
        by_cases h1 : v.val < 3 * m
        · rw [dite_eq_left h1] at hv ⊢
          by_cases hm0 : v.val % 3 = 0
          · rw [ite_eq_right (by omega)]
          · rw [ite_eq_right hm0] at hv
            by_cases hm1 : v.val % 3 = 1
            · rw [ite_eq_right (by omega)]
            · rw [ite_eq_right hm1] at hv
              rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · rw [dite_eq_right h1] at hv ⊢
          by_cases h2 : v.val = 3 * m
          · rw [dite_eq_left h2]
          · rw [ite_eq_right h2] at hv
            rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h }
  have hfi : Φ.IsFanInTwo := (Φ.isFanInTwo_iff).mpr fun v => by
    dsimp only [Φ]
    split_ifs <;> first | simp | exact Finset.card_le_two
  have hout_le1 : ∀ u v₁ v₂ : Fin Φ.size, u ∈ Φ.inEdges v₁ → u ∈ Φ.inEdges v₂ → v₁ = v₂ := by
    intro u v₁ v₂ h1 h2
    have hparse : ∀ v : Fin Φ.size, u ∈ Φ.inEdges v →
        (v.val < 3 * m ∧ v.val % 3 = 2 ∧ (u.val = v.val - 2 ∨ u.val = v.val - 1)) ∨
        (3 * m < v.val ∧ (u.val = v.val - 1 ∨ u.val = 3 * (v.val - 3 * m - 1) + 2)) := by
      intro v hv
      dsimp only [Φ] at hv
      split_ifs at hv with ha hb hc
      · left; refine ⟨ha, hb, ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | h'
        · left; rfl
        · right; rw [Finset.mem_singleton.mp h']
      · exact (Finset.notMem_empty _ hv).elim
      · exact (Finset.notMem_empty _ hv).elim
      · right; refine ⟨by omega, ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | h'
        · left; rfl
        · right; rw [Finset.mem_singleton.mp h']
    have hv1lt : v₁.val < 3 * m + m + 1 := v₁.isLt
    have hv2lt : v₂.val < 3 * m + m + 1 := v₂.isLt
    rcases hparse v₁ h1 with ⟨ha1, hb1, hu1⟩ | ⟨ha1, hu1⟩ <;>
      rcases hparse v₂ h2 with ⟨ha2, hb2, hu2⟩ | ⟨ha2, hu2⟩
    · apply Fin.ext; omega
    · exfalso; rcases hu2 with h | h <;> omega
    · exfalso; rcases hu1 with h | h <;> omega
    · apply Fin.ext; rcases hu1 with h | h <;> rcases hu2 with h' | h' <;> omega
  have hformula : Φ.IsFormula := by
    rw [Φ.isFormula_iff]
    intro v p hp
    -- In any cycle `p`, take the vertex `x ∈ p.support` of MINIMUM index `x.val` (actually MAXIMUM
    -- index `x.val` is even better: wait, MAXIMUM has TWO neighbors with strictly smaller indices?
    -- NO, MINIMUM has TWO distinct neighbors `y₁, y₂` with `x < y₁` and `x < y₂`, meaning
    -- `x ∈ inEdges y₁` and `x ∈ inEdges y₂` with `y₁ ≠ y₂`, contradicting `hout_le1`!!).
    have hsup_ne : p.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
    obtain ⟨x, hx_mem, hx_min⟩ :=
      Finset.exists_min_image p.support.toFinset Fin.val hsup_ne
    have htwo_mem : ∃ y₁ y₂ : Fin Φ.size, y₁ ∈ p.support ∧ y₂ ∈ p.support ∧
        y₁ ≠ y₂ ∧ Φ.underlyingGraph.Adj x y₁ ∧ Φ.underlyingGraph.Adj x y₂ := by
      let p' := p.rotate x (List.mem_toFinset.mp hx_mem)
      have hp' : p'.IsCycle := hp.rotate _
      have hsup_eq : ∀ z, z ∈ p'.support ↔ z ∈ p.support := fun z =>
        SimpleGraph.Walk.mem_support_rotate_iff p x _
      cases hq : p' with
      | nil => exact (hp'.ne_nil hq).elim
      | @cons _ y₁ _ hxy₁ q1 =>
        have hy₁_mem : y₁ ∈ p.support := (hsup_eq y₁).mp (by rw [hq]; simp)
        cases hpr : p'.reverse with
        | nil => exact (hp'.reverse.ne_nil hpr).elim
        | @cons _ y₂ _ hxy₂ qrev =>
          have hy₂_mem : y₂ ∈ p.support := (hsup_eq y₂).mp (by
            have : y₂ ∈ p'.reverse.support := by rw [hpr]; simp
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this)
          refine ⟨y₁, y₂, hy₁_mem, hy₂_mem, fun heq => ?_, hxy₁, hxy₂⟩
          have hlen3 : 3 ≤ p'.length := hp'.three_le_length
          have htail_nd : p'.support.tail.Nodup := hp'.support_nodup
          have hsup_len : p'.support.length = p'.length + 1 := p'.length_support
          have hy1_idx : p'.support[1]'(by omega) = y₁ := by
            have hsup : p'.support = x :: q1.support := by rw [hq]; rfl
            simp [hsup]
          have hy2_idx : p'.support[p'.length - 1]'(by omega) = y₂ := by
            have hrev1 : p'.support.reverse[1]'(by rw [List.length_reverse]; omega) = y₂ := by
              have h1 : p'.reverse.support = p'.support.reverse := p'.support_reverse
              have h2 : p'.reverse.support = x :: qrev.support := by rw [hpr]; rfl
              simp [← h1, h2]
            rw [List.getElem_reverse] at hrev1
            convert hrev1 using 2; omega
          have h0 : p'.support.tail[0]'(by rw [List.length_tail]; omega) = y₁ := by
            rw [List.getElem_tail]; exact hy1_idx
          have hlast : p'.support.tail[p'.length - 2]'(by rw [List.length_tail]; omega) = y₂ := by
            rw [List.getElem_tail]; convert hy2_idx using 2; omega
          have hinj := (List.Nodup.getElem_inj_iff htail_nd).mp (h0.trans (heq.trans hlast.symm))
          omega
    obtain ⟨y₁, y₂, hy1s, hy2s, hne', ha1, ha2⟩ := htwo_mem
    have hle1 : x.val ≤ y₁.val := hx_min y₁ (List.mem_toFinset.mpr hy1s)
    have hle2 : x.val ≤ y₂.val := hx_min y₂ (List.mem_toFinset.mpr hy2s)
    have hin1 : x ∈ Φ.inEdges y₁ := by
      rw [Φ.underlyingGraph_adj_iff] at ha1
      rcases ha1 with h | h
      · exact h
      · exfalso; have := Fin.lt_def.mp (Φ.acyclic x y₁ h); omega
    have hin2 : x ∈ Φ.inEdges y₂ := by
      rw [Φ.underlyingGraph_adj_iff] at ha2
      rcases ha2 with h | h
      · exact h
      · exfalso; have := Fin.lt_def.mp (Φ.acyclic x y₂ h); omega
    exact hne' (hout_le1 x y₁ y₂ hin1 hin2)
  have hmul : ∀ k (hk : k < m),
      have hn : 0 < n := hnpos hk
      Φ.gatePoly ⟨3 * k + 2, by dsimp [Φ, sz]; omega⟩ =
        X (.inl ⟨k % n, Nat.mod_lt _ hn⟩) * X (.inr ⟨k / n, Nat.div_lt_of_lt_mul hk⟩) := by
    intro k hk hn
    have hg0 : Φ.gate ⟨3 * k, by dsimp [Φ, sz]; omega⟩ = .var (.inl ⟨k % n, Nat.mod_lt _ hn⟩) := by
      dsimp only [Φ]
      rw [dite_eq_left (by omega), ite_eq_left (by omega)]
      have hdiv : (3 * k) / 3 = k := by omega
      simp only [hdiv]
    have hg1 : Φ.gate ⟨3 * k + 1, by dsimp [Φ, sz]; omega⟩ =
        .var (.inr ⟨k / n, Nat.div_lt_of_lt_mul hk⟩) := by
      dsimp only [Φ]
      rw [dite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have hdiv : (3 * k + 1) / 3 = k := by omega
      simp only [hdiv]
    have hg2 : Φ.gate ⟨3 * k + 2, by dsimp [Φ, sz]; omega⟩ = .mul := by
      dsimp only [Φ]
      rw [dite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hne : (⟨3 * k, by dsimp [Φ, sz]; omega⟩ : Fin Φ.size) ≠
        ⟨3 * k + 1, by dsimp [Φ, sz]; omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hin : Φ.inEdges ⟨3 * k + 2, by dsimp [Φ, sz]; omega⟩ =
        {⟨3 * k, by dsimp [Φ, sz]; omega⟩, ⟨3 * k + 1, by dsimp [Φ, sz]; omega⟩} := by
      dsimp only [Φ]
      rw [dite_eq_left (by omega), ite_eq_left (by omega)]
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    have hw : ∀ u, Φ.wireWeight u ⟨3 * k + 2, by dsimp [Φ, sz]; omega⟩ = 1 := fun u => by
      dsimp only [Φ]; rw [ite_eq_left (by omega)]
    rw [Φ.gatePoly_mul hg2, hin, Finset.prod_pair hne, hw, hw, map_one, one_mul, one_mul,
      Φ.gatePoly_var hg0, Φ.gatePoly_var hg1]
  have hsum : ∀ t (ht : t ≤ m),
      Φ.gatePoly ⟨3 * m + t, by dsimp [Φ, sz]; omega⟩ =
        ∑ k : Fin t,
          have hk : k.val < m := by omega
          have hn : 0 < n := hnpos hk
          C (M ⟨k.val / n, Nat.div_lt_of_lt_mul hk⟩ ⟨k.val % n, Nat.mod_lt _ hn⟩) *
            (X (.inl ⟨k.val % n, Nat.mod_lt _ hn⟩) *
              X (.inr ⟨k.val / n, Nat.div_lt_of_lt_mul hk⟩)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hg : Φ.gate ⟨3 * m, by dsimp [Φ, sz]; omega⟩ = .const 0 := by
        dsimp only [Φ]
        rw [dite_eq_right (by omega), ite_eq_left rfl]
      rw [show (⟨3 * m + 0, _⟩ : Fin Φ.size) = ⟨3 * m, by dsimp [Φ, sz]; omega⟩ from rfl,
        Φ.gatePoly_const hg, map_zero, Fin.sum_univ_zero]
    | succ t ih =>
      intro ht
      let v : Fin Φ.size := ⟨3 * m + (t + 1), by dsimp [Φ, sz]; omega⟩
      have hg : Φ.gate v = .add := by
        dsimp only [Φ]
        rw [dite_eq_right (by dsimp [v]; omega), ite_eq_right (by dsimp [v]; omega)]
      have hne : (⟨3 * m + t, by dsimp [Φ, sz]; omega⟩ : Fin Φ.size) ≠
          ⟨3 * t + 2, by dsimp [Φ, sz]; omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hin : Φ.inEdges v =
          {⟨3 * m + t, by dsimp [Φ, sz]; omega⟩, ⟨3 * t + 2, by dsimp [Φ, sz]; omega⟩} := by
        dsimp only [Φ]
        rw [dite_eq_right (by dsimp [v]; omega), dite_eq_right (by dsimp [v]; omega)]
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v]; omega
      have ht_lt : t < m := by omega
      have hn : 0 < n := hnpos ht_lt
      have hw1 : Φ.wireWeight ⟨3 * m + t, by dsimp [Φ, sz]; omega⟩ v = 1 := by
        dsimp only [Φ]
        rw [ite_eq_right (by dsimp [v]; omega), ite_eq_right (by dsimp [v]; omega)]
      have hw2 : Φ.wireWeight ⟨3 * t + 2, by dsimp [Φ, sz]; omega⟩ v =
          M ⟨t / n, Nat.div_lt_of_lt_mul ht_lt⟩ ⟨t % n, Nat.mod_lt _ hn⟩ := by
        dsimp only [Φ]
        rw [ite_eq_right (by dsimp [v]; omega), ite_eq_left (by dsimp [v]; omega)]
        have hsub : v.val - 3 * m - 1 = t := by dsimp [v]; omega
        simp only [hsub, dite_eq_left ht_lt]
      rw [Φ.gatePoly_add hg, hin, Finset.sum_pair hne, hw1, hw2, map_one, one_mul,
        ih (by omega), hmul t ht_lt, Fin.sum_univ_castSucc]
      rfl
  refine ⟨Φ, hfi, hformula, (Φ.computes_iff _).mpr ⟨⟨3 * m + m, by dsimp [Φ, sz]; omega⟩, ?_⟩⟩
  rw [hsum m le_rfl, bilinearForm_eq_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => ?_
  have hk := k.isLt
  have hn : 0 < n := hnpos hk
  have hfst : (finProdFinEquiv.symm k).1 = ⟨k.val / n, Nat.div_lt_of_lt_mul hk⟩ := by
    apply Fin.ext; simp [finProdFinEquiv_symm_apply]
  have hsnd : (finProdFinEquiv.symm k).2 = ⟨k.val % n, Nat.mod_lt _ hn⟩ := by
    apply Fin.ext; simp [finProdFinEquiv_symm_apply]
  rw [hfst, hsnd]; ring

/-- Every bilinear form `yᵀ M x` is computable by a planar ABP (in `triGrid (n² + 1) 4`). -/
theorem exists_planar_abp_bilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    ∃ P : ABP F (Fin n ⊕ Fin n), P.IsPlanar ∧ P.evalPoly = bilinearForm M := by
  classical
  let m := n * n
  let rows := m + 1
  let sz := rows * 4
  have hnpos : ∀ {t : ℕ}, t < m → 0 < n := fun {t} ht => by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [m] at ht
    · exact h
  let pt (r c : ℕ) (hr : r < rows := by omega) (hc : c < 4 := by omega) : Fin sz :=
    ⟨r * 4 + c, by dsimp [sz]; omega⟩
  let P : ABP F (Fin n ⊕ Fin n) :=
    { size := sz
      source := pt 0 0
      sink := pt m 3
      outEdges := fun v =>
        let r := v.val / 4
        let c := v.val % 4
        if hr : r < m then
          if c = 0 then {pt (r + 1) 0, pt r 1}
          else if c = 1 then {pt r 2}
          else if c = 2 then {pt (r + 1) 3}
          else {pt (r + 1) 3}
        else ∅
      edgeLabel := fun u v =>
        let r := u.val / 4
        let cu := u.val % 4
        let cv := v.val % 4
        if hr : r < m then
          have hn : 0 < n := hnpos hr
          if cu = 0 ∧ cv = 1 then .inl (.inr ⟨r / n, Nat.div_lt_of_lt_mul hr⟩)
          else if cu = 1 ∧ cv = 2 then
            .inr (M ⟨r / n, Nat.div_lt_of_lt_mul hr⟩ ⟨r % n, Nat.mod_lt _ hn⟩)
          else if cu = 2 ∧ cv = 3 then .inl (.inl ⟨r % n, Nat.mod_lt _ hn⟩)
          else .inr 1
        else .inr 1
      acyclic := fun u v hv => by
        dsimp only at hv
        split_ifs at hv with h1 h2 h3 h4
        · rcases Finset.mem_insert.mp hv with rfl | h'
          · exact Fin.lt_def.mpr (by dsimp [pt]; omega)
          · rw [Finset.mem_singleton.mp h']; exact Fin.lt_def.mpr (by dsimp [pt]; omega)
        · rw [Finset.mem_singleton.mp hv]; exact Fin.lt_def.mpr (by dsimp [pt]; omega)
        · rw [Finset.mem_singleton.mp hv]; exact Fin.lt_def.mpr (by dsimp [pt]; omega)
        · rw [Finset.mem_singleton.mp hv]; exact Fin.lt_def.mpr (by dsimp [pt]; omega)
        · exact (Finset.notMem_empty _ hv).elim
      source_indeg_zero := fun u hu => by
        dsimp only at hu
        split_ifs at hu with h1 h2 h3 h4
        · rcases Finset.mem_insert.mp hu with h | h'
          · have := congrArg Fin.val h; dsimp [pt] at this; omega
          · have := congrArg Fin.val (Finset.mem_singleton.mp h'); dsimp [pt] at this; omega
        · have := congrArg Fin.val (Finset.mem_singleton.mp hu); dsimp [pt] at this; omega
        · have := congrArg Fin.val (Finset.mem_singleton.mp hu); dsimp [pt] at this; omega
        · have := congrArg Fin.val (Finset.mem_singleton.mp hu); dsimp [pt] at this; omega
        · exact Finset.notMem_empty _ hu
      sink_outdeg_zero := by
        dsimp only; rw [dite_eq_right (by dsimp [pt]; omega)] }
  have hP_planar : P.IsPlanar := by
    rw [P.isPlanar_iff]
    refine isPlanarGraph_mono (G :=
      triGrid rows 4) (fun u v huv => ?_) (isPlanarGraph_triGrid rows 4)
    have hdir : ∀ a b : Fin sz, b ∈ P.outEdges a → (triGrid rows 4).Adj a b := fun a b hab => by
      apply triGrid_adj_of_step
      rw [triGridStep_iff]
      refine ⟨by omega, ?_⟩
      dsimp only [P] at hab
      split_ifs at hab with h1 h2 h3 h4
      · rcases Finset.mem_insert.mp hab with rfl | h'
        · right; left; dsimp [pt]; omega
        · rw [Finset.mem_singleton.mp h']; left; dsimp [pt]; omega
      · rw [Finset.mem_singleton.mp hab]; left; dsimp [pt]; omega
      · rw [Finset.mem_singleton.mp hab]; right; right; dsimp [pt]; omega
      · rw [Finset.mem_singleton.mp hab]; right; left; dsimp [pt]; omega
      · exact (Finset.notMem_empty _ hab).elim
    rw [P.underlyingGraph_adj_iff] at huv
    rcases huv with h | h
    · exact hdir u v h
    · exact (hdir v u h).symm
  have hcol0 : ∀ r (hr : r ≤ m), P.pathPoly (pt r 0 (by omega)) = 1 := by
    intro r
    induction r with
    | zero => intro _; exact P.pathPoly_source
    | succ r ih =>
      intro hr
      have hne : pt (r + 1) 0 (by omega) ≠ P.source := fun h => by
        have := congrArg Fin.val h; dsimp [P, pt] at this; omega
      have hin : P.inEdges (pt (r + 1) 0 (by omega)) = {pt r 0 (by omega)} := by
        ext u; rw [P.mem_inEdges_iff, Finset.mem_singleton]
        dsimp only [P]
        split_ifs with h1 h2 h3 h4
        · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pt]
          constructor
          · rintro (h | h) <;> omega
          · intro h; left; omega
        · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; constructor <;> intro h <;> omega
        · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; constructor <;> intro h <;> omega
        · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; constructor <;> intro h <;> omega
        · simp only [Finset.notMem_empty, false_iff, Fin.ext_iff, pt]; omega
      have hlab : P.edgeLabel (pt r 0 (by omega)) (pt (r + 1) 0 (by omega)) = .inr 1 := by
        dsimp only [P]
        rw [dite_eq_left (by dsimp [pt]; omega), ite_eq_right (by dsimp [pt]; omega),
          ite_eq_right (by dsimp [pt]; omega), ite_eq_right (by dsimp [pt]; omega)]
      rw [P.pathPoly_eq, ite_eq_right hne, zero_add, hin, Finset.sum_singleton, hlab,
        ABP.labelPoly_inr, map_one, mul_one, ih (by omega)]
  have hrow_end : ∀ k (hk : k < m),
      have hn : 0 < n := hnpos hk
      P.pathPoly (pt k 2 (by omega)) =
        X (.inr ⟨k / n, Nat.div_lt_of_lt_mul hk⟩) *
          C (M ⟨k / n, Nat.div_lt_of_lt_mul hk⟩ ⟨k % n, Nat.mod_lt _ hn⟩) := by
    intro k hk hn
    have hin1 : P.inEdges (pt k 1 (by omega)) = {pt k 0 (by omega)} := by
      ext u; rw [P.mem_inEdges_iff, Finset.mem_singleton]
      dsimp only [P]
      split_ifs with h1 h2 h3 h4
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pt]
        constructor
        · rintro (h | h) <;> omega
        · intro h; right; omega
      · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; constructor <;> intro h <;> omega
      · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; constructor <;> intro h <;> omega
      · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; constructor <;> intro h <;> omega
      · simp only [Finset.notMem_empty, false_iff, Fin.ext_iff, pt]; omega
    have hin2 : P.inEdges (pt k 2 (by omega)) = {pt k 1 (by omega)} := by
      ext u; rw [P.mem_inEdges_iff, Finset.mem_singleton]
      dsimp only [P]
      split_ifs with h1 h2 h3 h4
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pt]
        constructor
        · rintro (h | h) <;> omega
        · intro h; omega
      · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; constructor <;> intro h <;> omega
      · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; constructor <;> intro h <;> omega
      · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; constructor <;> intro h <;> omega
      · simp only [Finset.notMem_empty, false_iff, Fin.ext_iff, pt]; omega
    have hlab1 : P.edgeLabel (pt k 0 (by omega)) (pt k 1 (by omega)) =
        .inl (.inr ⟨k / n, Nat.div_lt_of_lt_mul hk⟩) := by
      dsimp only [P]
      rw [dite_eq_left (by dsimp [pt]; omega), ite_eq_left (by dsimp [pt]; omega)]
      have hd : (pt k 0 (by omega)).val / 4 = k := by dsimp [pt]; omega
      simp only [hd]
    have hlab2 : P.edgeLabel (pt k 1 (by omega)) (pt k 2 (by omega)) =
        .inr (M ⟨k / n, Nat.div_lt_of_lt_mul hk⟩ ⟨k % n, Nat.mod_lt _ hn⟩) := by
      dsimp only [P]
      rw [dite_eq_left (by dsimp [pt]; omega), ite_eq_right (by dsimp [pt]; omega),
        ite_eq_left (by dsimp [pt]; omega)]
      have hd : (pt k 1 (by omega)).val / 4 = k := by dsimp [pt]; omega
      simp only [hd]
    have hp1 : P.pathPoly (pt k 1 (by omega)) = X (.inr ⟨k / n, Nat.div_lt_of_lt_mul hk⟩) := by
      rw [P.pathPoly_eq,
        ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [P, pt] at this; omega),
        zero_add, hin1, Finset.sum_singleton, hlab1, ABP.labelPoly_inl, hcol0 k (by omega), one_mul]
    rw [P.pathPoly_eq,
      ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [P, pt] at this; omega),
      zero_add, hin2, Finset.sum_singleton, hlab2, ABP.labelPoly_inr, hp1]
  have hcol3 : ∀ t (ht : t ≤ m),
      P.pathPoly (pt t 3 (by omega)) =
        ∑ k : Fin t,
          have hk : k.val < m := by omega
          have hn : 0 < n := hnpos hk
          C (M ⟨k.val / n, Nat.div_lt_of_lt_mul hk⟩ ⟨k.val % n, Nat.mod_lt _ hn⟩) *
            (X (.inr ⟨k.val / n, Nat.div_lt_of_lt_mul hk⟩) *
              X (.inl ⟨k.val % n, Nat.mod_lt _ hn⟩)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hin0 : P.inEdges (pt 0 3 (by omega)) = ∅ := by
        ext u; rw [P.mem_inEdges_iff]
        simp only [Finset.notMem_empty, iff_false]
        dsimp only [P]
        split_ifs with h1 h2 h3 h4
        · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pt]; omega
        · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; omega
        · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; omega
        · simp only [Finset.mem_singleton, Fin.ext_iff, pt]; omega
        · exact Finset.notMem_empty _
      rw [P.pathPoly_eq,
        ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [P, pt] at this; omega),
        hin0, Finset.sum_empty, add_zero, Fin.sum_univ_zero]
    | succ t ih =>
      intro ht
      have ht_lt : t < m := by omega
      have hn : 0 < n := hnpos ht_lt
      have hne : pt t 3 (by omega) ≠ pt t 2 (by omega) := fun h => by
        have := congrArg Fin.val h; dsimp [pt] at this; omega
      have hin : P.inEdges (pt (t + 1) 3 (by omega)) =
          {pt t 3 (by omega), pt t 2 (by omega)} := by
        ext u; rw [P.mem_inEdges_iff, Finset.mem_insert, Finset.mem_singleton]
        dsimp only [P]
        split_ifs with h1 h2 h3 h4
        · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pt]
          constructor <;> [rintro (h | h) <;> omega; rintro (h | h) <;> omega]
        · simp only [Finset.mem_singleton, Fin.ext_iff, pt]
          constructor <;> [intro h; rintro (h | h)] <;> omega
        · simp only [Finset.mem_singleton, Fin.ext_iff, pt]
          constructor <;> [intro h; rintro (h | h)] <;> [right; omega; omega]
          omega
        · simp only [Finset.mem_singleton, Fin.ext_iff, pt]
          constructor <;> [intro h; rintro (h | h)] <;> [left; omega; omega]
          omega
        · simp only [Finset.notMem_empty, false_iff, Fin.ext_iff, pt]; omega
      have hlabA : P.edgeLabel (pt t 3 (by omega)) (pt (t + 1) 3 (by omega)) = .inr 1 := by
        dsimp only [P]
        rw [dite_eq_left (by dsimp [pt]; omega), ite_eq_right (by dsimp [pt]; omega),
          ite_eq_right (by dsimp [pt]; omega), ite_eq_right (by dsimp [pt]; omega)]
      have hlabB : P.edgeLabel (pt t 2 (by omega)) (pt (t + 1) 3 (by omega)) =
          .inl (.inl ⟨t % n, Nat.mod_lt _ hn⟩) := by
        dsimp only [P]
        rw [dite_eq_left (by dsimp [pt]; omega), ite_eq_right (by dsimp [pt]; omega),
          ite_eq_right (by dsimp [pt]; omega), ite_eq_left (by dsimp [pt]; omega)]
        have hd : (pt t 2 (by omega)).val / 4 = t := by dsimp [pt]; omega
        simp only [hd]
      rw [P.pathPoly_eq,
        ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [P, pt] at this; omega),
        zero_add, hin, Finset.sum_pair hne, hlabA, hlabB, ABP.labelPoly_inr, ABP.labelPoly_inl,
        map_one, mul_one, ih (by omega), hrow_end t ht_lt, Fin.sum_univ_castSucc]
      congr 1; simp only [Fin.val_last]; ring
  refine ⟨P, hP_planar, ?_⟩
  rw [P.evalPoly_eq]
  change P.pathPoly (pt m 3 (by omega)) = bilinearForm M
  rw [hcol3 m le_rfl, bilinearForm_eq_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => ?_
  have hk := k.isLt
  have hn : 0 < n := hnpos hk
  have hfst : (finProdFinEquiv.symm k).1 = ⟨k.val / n, Nat.div_lt_of_lt_mul hk⟩ := by
    apply Fin.ext; simp [finProdFinEquiv_symm_apply]
  have hsnd : (finProdFinEquiv.symm k).2 = ⟨k.val % n, Nat.mod_lt _ hn⟩ := by
    apply Fin.ext; simp [finProdFinEquiv_symm_apply]
  rw [hfst, hsnd]; ring

/-- Complexity monotonicity: `C_p(f) ≤ L(f)` whenever `f` is computable by a fan-in-2 formula. -/
theorem planarCircuitSize_le_formulaSize {ι : Type*} {f : MvPolynomial ι F}
    (hex : ∃ Φ : ArithCircuit F ι, Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.Computes f) :
    planarCircuitSize f ≤ formulaSize f := by
  let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F ι,
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.Computes f}
  have hne : S.Nonempty := by obtain ⟨Φ, h1, h2, h3⟩ := hex; exact ⟨Φ.size, Φ, rfl, h1, h2, h3⟩
  obtain ⟨Φ, hsz, hfi, hF, hcomp⟩ := Nat.sInf_mem hne
  have hmem : Φ.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F ι,
      Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsPlanar ∧ Ψ.Computes f} :=
    ⟨Φ, rfl, hfi, isPlanar_of_isFormula Φ hF, hcomp⟩
  exact (Nat.sInf_le hmem).trans (le_of_eq hsz)

end BilinearRealizations

end Papers.arxiv_2509_11322
