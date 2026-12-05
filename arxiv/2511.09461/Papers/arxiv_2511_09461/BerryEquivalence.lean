module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Wynne Sze, David Zsolt Manrique,
   David Muñoz Ramo, Nathan Fitzpatrick, "Shorter width truncated Taylor series for Hamiltonian
   dynamics simulations", arXiv:2511.09461, https://arxiv.org/abs/2511.09461. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2511_09461.BlockEncoding
public import Papers.arxiv_2511_09461.Hamiltonian
public import Papers.arxiv_2511_09461.ShorterWidthCircuit

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Berry et al. Unary Circuit Equivalence and Qubit/Gate Complexity Comparison

This module formalizes the unary deferred-measurement circuit $W$ of Berry et al. (2015), proves
its exact state and success-probability equivalence to the shorter-width mid-circuit measurement
circuit $\widetilde{W}$, and verifies the qubit and controlled-block complexity comparisons from
Sze et al. (`arXiv:2511.09461`, Table I, Fig. 5, and `main.tex:88, 115-116, 187, 198, 215, 406,
417`).

## Main definitions

* `unaryBits`, `unaryPrepareVec`, `berrySelectUnitary`, and `berryCircuitW`: Berry et al.'s unary
  deferred-measurement circuit $W$ (Fig. 5 `fig:U_lcu_berry1`).
* `berryQubits` and `shorterWidthQubits`: total qubit counts from Table I and Fig. 2 caption.

## Main results

* `berryCircuitW_condState_zero` and `berryCircuitW_successProb_eq_wTilde`: exact equivalence of
  $W$ and $\widetilde{W}$.
* `shorterWidthQubits_le_berryQubits` and `shorterWidthQubits_lt_berryQubits`: exponential
  Taylor-register and factor-$K$ $\ell$-register width reduction (Table I).
* `controlled_block_count_eq` and `piecewise_linear_cutoff_eq`: controlled-$U_{\widetilde{H}}$
  count identity $\sum_{i=0}^{\kappa-1} 2^i = 2^\kappa - 1$ and piecewise-linear cutoff remark.
* `ceilLog2_K_insufficient_counterexample` and `ceilLog2_K_add_one_minimal`: verification of the
  $\lceil \log_2 K \rceil$ vs. $\lceil \log_2(K + 1) \rceil$ boundary note (`main.tex:88, 116,
  187` vs. `main.tex:215, 417`).
-/

public section

open scoped NNReal Matrix Kronecker

namespace Papers.arxiv_2511_09461

section BerryUnaryCircuit

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Unary encoding of $k \in \{0, \dots, K\}$ into $K$ qubits: $|1^k 0^{K-k}\rangle$
(Berry et al. 2015, Fig. 5 `fig:U_lcu_berry1`). -/
def unaryBits (K : ℕ) (k : Fin (K + 1)) : Fin K → Bool :=
  fun j ↦ decide (j.val < k.val)

/-- Injection `Fin (K + 1) ↪ (Fin K → Bool)` given by unary encoding. -/
def unaryEmb (K : ℕ) : Fin (K + 1) ↪ (Fin K → Bool) where
  toFun := unaryBits K
  inj' k₁ k₂ h := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj : k₁.val < K := lt_of_lt_of_le hlt (Nat.le_of_lt_succ k₂.isLt)
      have hev := congr_fun h ⟨k₁.val, hj⟩
      simp [unaryBits, hlt] at hev
    · have hj : k₂.val < K := lt_of_lt_of_le hgt (Nat.le_of_lt_succ k₁.isLt)
      have hev := congr_fun h ⟨k₂.val, hj⟩
      simp [unaryBits, hgt] at hev

/-- Nonnegative Taylor weights packaged as `Fin (K + 1) → ℝ≥0`. -/
private noncomputable def unaryPrepareWeights {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0)
    (K : ℕ) : Fin (K + 1) → ℝ≥0 :=
  fun k ↦ ⟨H.taylorCoeff τ k.val, H.taylorCoeff_nonneg τ k.val⟩

private lemma sum_unaryPrepareWeights {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K : ℕ) :
    ∑ j : Fin (K + 1), (unaryPrepareWeights H τ K j : ℝ) = H.taylorL1Norm τ K := by
  rw [H.taylorL1Norm_eq_sum]
  exact Fin.sum_univ_eq_sum_range (H.taylorCoeff τ) (K + 1)

/-- Unary Taylor-weight $\mathrm{PREPARE}$ target state $B_k |\bar{0}\rangle_k$ of Berry et al.
(Fig. 5 `fig:U_lcu_berry1`). -/
noncomputable def unaryPrepareVec {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K : ℕ) :
    EuclideanSpace ℂ (Fin K → Bool) :=
  prepareVec (unaryPrepareWeights H τ K) (unaryEmb K)

/-- `unaryPrepareVec` is always a unit vector. -/
theorem norm_unaryPrepareVec {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K : ℕ) :
    ‖unaryPrepareVec H τ K‖ = 1 := by
  unfold unaryPrepareVec
  refine norm_prepareVec _ _ ?_
  rw [sum_unaryPrepareWeights]
  exact H.taylorL1Norm_pos τ K

/-- The $\mathrm{SELECT}$ unitary of Berry et al.'s circuit $W$ (Fig. 5 `fig:U_lcu_berry1`):
$K$ singly-controlled $U_{\widetilde{H}}$ blocks where unary qubit $j$ controls $U_{\widetilde{H}}$
on the $j$-th separate $\ell$-register and the system register. -/
def berrySelectUnitary (U : Matrix.unitaryGroup (α × ι) ℂ) (K : ℕ) :
    Matrix.unitaryGroup ((Fin K → Bool) × ((Fin K → α) × ι)) ℂ :=
  selectUnitary fun b : Fin K → Bool ↦
    (List.finRange K).foldl (fun acc j ↦ (if b j then liftBlockOnReg j U else 1) * acc) 1

/-- Berry et al.'s full unary deferred-measurement circuit
$W = (B_k^\dagger \otimes I)\,\mathrm{SELECT}_W\,(B_k \otimes I)$ (Fig. 5 `fig:U_lcu_berry1`). -/
def berryCircuitW {K : ℕ} (Bk : Matrix.unitaryGroup (Fin K → Bool) ℂ)
    (U : Matrix.unitaryGroup (α × ι) ℂ) :
    Matrix.unitaryGroup ((Fin K → Bool) × ((Fin K → α) × ι)) ℂ :=
  unitaryKronecker (star Bk) 1 * berrySelectUnitary U K * unitaryKronecker Bk 1

/-- On unary control state `unaryBits K k`, the `berrySelectUnitary` branch acts as
`k` applications of $U$ on registers `0, ..., k - 1`, giving `M ^ k ψ` upon postselecting all $K$
registers onto `zero`. -/
private lemma berrySelectBranch_condState_zero {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb)) (hα : 0 < H.l1Norm)
    (K : ℕ) (k : Fin (K + 1)) (ψ : EuclideanSpace ℂ ι) :
    let U := lcuBlockUnitary H emb P
    let branch : Matrix.unitaryGroup ((Fin K → α) × ι) ℂ :=
      (List.finRange K).foldl
        (fun acc j ↦ (if unaryBits K k j then liftBlockOnReg j U else 1) * acc) 1
    Cslib.Quantum.condState (fun _ : Fin K ↦ zero)
        (Matrix.toEuclideanCLM (n := (Fin K → α) × ι) (𝕜 := ℂ) (branch : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin K ↦ zero)) ψ)) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k.val) ψ := by
  intro U branch
  have htake_eq :
      branch = ((List.finRange K).take k.val).foldl (fun acc j ↦ liftBlockOnReg j U * acc) 1 := by
    have hsplit : List.finRange K = (List.finRange K).take k.val ++ (List.finRange K).drop k.val :=
      (List.take_append_drop k.val (List.finRange K)).symm
    dsimp only [branch]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append]
    have hdrop : ∀ (acc : Matrix.unitaryGroup ((Fin K → α) × ι) ℂ) (l : List (Fin K)),
        (∀ j ∈ l, k.val ≤ j.val) →
        l.foldl (fun a j ↦ (if unaryBits K k j then liftBlockOnReg j U else 1) * a) acc = acc := by
      intro acc l hl
      induction l generalizing acc with
      | nil => rfl
      | cons j tl ih =>
        have hj : k.val ≤ j.val := hl j (by simp)
        have hbf : unaryBits K k j = false := by simp [unaryBits, Nat.not_lt.mpr hj]
        simp only [List.foldl_cons, hbf, Bool.false_eq_true, ↓reduceIte, one_mul]
        exact ih acc fun x hx ↦ hl x (by simp [hx])
    have htake_true : ∀ (acc : Matrix.unitaryGroup ((Fin K → α) × ι) ℂ) (l : List (Fin K)),
        (∀ j ∈ l, j.val < k.val) →
        l.foldl (fun a j ↦ (if unaryBits K k j then liftBlockOnReg j U else 1) * a) acc =
          l.foldl (fun a j ↦ liftBlockOnReg j U * a) acc := by
      intro acc l hl
      induction l generalizing acc with
      | nil => rfl
      | cons j tl ih =>
        have hj : j.val < k.val := hl j (by simp)
        have hbt : unaryBits K k j = true := by simp [unaryBits, hj]
        simp only [List.foldl_cons, hbt, ↓reduceIte]
        exact ih _ fun x hx ↦ hl x (by simp [hx])
    rw [hdrop _ _ (by
      intro j hj
      rw [List.mem_iff_getElem] at hj
      rcases hj with ⟨idx, hidx, rfl⟩
      simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
      omega)]
    exact htake_true 1 ((List.finRange K).take k.val) (by
      intro j hj
      rw [List.mem_iff_getElem] at hj
      rcases hj with ⟨idx, hidx, rfl⟩
      rw [List.length_take, List.length_finRange] at hidx
      simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
      omega)
  -- Relate the first `k` registers of `Fin K → α` to `deferredRegisterPowUnitary U k.val`!
  rw [htake_eq]
  let e : (Fin K → α) × ι ≃ ({r : Fin K // k.val ≤ r.val} → α) × ((Fin k.val → α) × ι) :=
    { toFun := fun ⟨f, i⟩ ↦
        (fun r ↦ f r.1, (fun j ↦ f ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩, i))
      invFun := fun ⟨g, (h, i)⟩ ↦
        (fun r ↦ if hr : r.val < k.val then h ⟨r.val, hr⟩ else g ⟨r, Nat.le_of_not_lt hr⟩, i)
      left_inv := fun ⟨f, i⟩ ↦ by
        ext r
        · by_cases hr : r.val < k.val <;> simp [hr]
        · rfl
      right_inv := fun ⟨g, (h, i)⟩ ↦ by
        ext
        · rename_i r
          have hnot : ¬r.1.val < k.val := Nat.not_lt.mpr r.2
          simp [hnot]
        · rename_i j
          simp [j.isLt]
        · rfl }
  have hfold_conj :
      ((((List.finRange K).take k.val).foldl (fun acc j ↦ liftBlockOnReg j U * acc) 1 :
          Matrix.unitaryGroup ((Fin K → α) × ι) ℂ) :
          Matrix ((Fin K → α) × ι) ((Fin K → α) × ι) ℂ) =
        ((1 : Matrix ({r : Fin K // k.val ≤ r.val} → α) ({r : Fin K // k.val ≤ r.val} → α) ℂ) ⊗ₖ
          (deferredRegisterPowUnitary U k.val : Matrix ((Fin k.val → α) × ι) ((Fin k.val →
            α) × ι) ℂ)).submatrix
          e e := by
    have hkK : k.val ≤ K := Nat.le_of_lt_succ k.isLt
    have hstep : ∀ (t : ℕ) (ht : t ≤ k.val),
        ((((List.finRange K).take t).foldl (fun acc j ↦ liftBlockOnReg j U * acc) 1 :
            Matrix.unitaryGroup ((Fin K → α) × ι) ℂ) :
            Matrix ((Fin K → α) × ι) ((Fin K → α) × ι) ℂ) =
          ((1 : Matrix ({r : Fin K // k.val ≤ r.val} → α) ({r : Fin K // k.val ≤ r.val} → α) ℂ) ⊗ₖ
            ((((List.finRange k.val).take t).foldl (fun acc j ↦ liftBlockOnReg j U * acc) 1 :
              Matrix.unitaryGroup ((Fin k.val → α) × ι) ℂ) :
              Matrix ((Fin k.val → α) × ι) ((Fin k.val → α) × ι) ℂ)).submatrix e e := by
      intro t ht
      induction t with
      | zero =>
        ext p q
        simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
      | succ t ih =>
        have htk : t < k.val := Nat.lt_of_succ_le ht
        have htK : t < K := lt_of_lt_of_le htk hkK
        have htakeK : (List.finRange K).take (t + 1) = (List.finRange K).take t ++ [⟨t, htK⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [htK])]; simp
        have htakek : (List.finRange k.val).take (t + 1) =
            (List.finRange k.val).take t ++ [⟨t, htk⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [htk])]; simp
        simp only [htakeK, htakek, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Submonoid.coe_mul]
        rw [ih (Nat.le_of_lt htk)]
        have hlift_match :
            (liftBlockOnReg ⟨t, htK⟩ U : Matrix ((Fin K → α) × ι) ((Fin K → α) × ι) ℂ) =
              ((1 : Matrix ({r : Fin K // k.val ≤ r.val} → α) ({r : Fin K // k.val ≤ r.val} →
                α) ℂ) ⊗ₖ
                (liftBlockOnReg ⟨t, htk⟩ U :
                  Matrix ((Fin k.val → α) × ι) ((Fin k.val → α) × ι) ℂ)).submatrix e e := by
          ext ⟨f₁, i₁⟩ ⟨f₂, i₂⟩
          rw [liftBlockOnReg_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply]
          dsimp only [e, Equiv.coe_fn_mk]
          rw [liftBlockOnReg_apply]
          have hiff :
              (∀ r : Fin K, r ≠ ⟨t, htK⟩ → f₁ r = f₂ r) ↔
              ((fun r : {r : Fin K // k.val ≤ r.val} ↦ f₁ r.1) = (fun r ↦ f₂ r.1) ∧
                (∀ r : Fin k.val, r ≠ ⟨t, htk⟩ →
                  f₁ ⟨r.val, lt_of_lt_of_le r.isLt hkK⟩ =
                    f₂ ⟨r.val, lt_of_lt_of_le r.isLt hkK⟩)) := by
            constructor
            · intro h
              refine ⟨funext fun ⟨r, hr⟩ ↦ ?_, fun r hr ↦ ?_⟩
              · have hne : r ≠ ⟨t, htK⟩ := fun heq ↦ by
                  have := congr_arg Fin.val heq; dsimp at this; omega
                exact h r hne
              · have hne : (⟨r.val, lt_of_lt_of_le r.isLt hkK⟩ : Fin K) ≠ ⟨t, htK⟩ :=
                  fun heq ↦ hr (Fin.ext (by
                    have := congr_arg Fin.val heq; simpa using this))
                exact h ⟨r.val, lt_of_lt_of_le r.isLt hkK⟩ hne
            · rintro ⟨hge, hlt⟩ r hr
              by_cases hrk : r.val < k.val
              · have hne : (⟨r.val, hrk⟩ : Fin k.val) ≠ ⟨t, htk⟩ :=
                  fun heq ↦ hr (Fin.ext (by
                    have := congr_arg Fin.val heq; simpa using this))
                exact hlt ⟨r.val, hrk⟩ hne
              · exact congr_fun hge ⟨r, Nat.le_of_not_lt hrk⟩
          by_cases h1 : ∀ r : Fin K, r ≠ ⟨t, htK⟩ → f₁ r = f₂ r
          · rcases hiff.mp h1 with ⟨hge, hlt⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
              ite_eq_left_of_eq_true _ _ (eq_true hge),
              ite_eq_left_of_eq_true _ _ (eq_true hlt), one_mul]
          · have hnot : ¬((fun r : {r : Fin K // k.val ≤ r.val} ↦ f₁ r.1) = (fun r ↦ f₂ r.1) ∧
                (∀ r : Fin k.val, r ≠ ⟨t, htk⟩ →
                  f₁ ⟨r.val, lt_of_lt_of_le r.isLt hkK⟩ =
                    f₂ ⟨r.val, lt_of_lt_of_le r.isLt hkK⟩)) :=
              fun h ↦ h1 (hiff.mpr h)
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
            by_cases hge : (fun r : {r : Fin K // k.val ≤ r.val} ↦ f₁ r.1) = fun r ↦ f₂ r.1
            · have hlt : ¬(∀ r : Fin k.val, r ≠ ⟨t, htk⟩ →
                  f₁ ⟨r.val, lt_of_lt_of_le r.isLt hkK⟩ =
                    f₂ ⟨r.val, lt_of_lt_of_le r.isLt hkK⟩) :=
                fun h ↦ hnot ⟨hge, h⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true hge),
                ite_eq_right_of_eq_false _ _ (eq_false hlt), mul_zero]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hge), zero_mul]
        rw [hlift_match]
        let A : Matrix ((Fin k.val → α) × ι) ((Fin k.val → α) × ι) ℂ :=
          (liftBlockOnReg ⟨t, htk⟩ U : Matrix ((Fin k.val → α) × ι) ((Fin k.val → α) × ι) ℂ)
        let B : Matrix ((Fin k.val → α) × ι) ((Fin k.val → α) × ι) ℂ :=
          ((((List.finRange k.val).take t).foldl (fun acc j ↦ liftBlockOnReg j U * acc) 1 :
            Matrix.unitaryGroup ((Fin k.val → α) × ι) ℂ) :
            Matrix ((Fin k.val → α) × ι) ((Fin k.val → α) × ι) ℂ)
        let I1 : Matrix ({r : Fin K // k.val ≤ r.val} → α)
            ({r : Fin K // k.val ≤ r.val} → α) ℂ := 1
        change (I1 ⊗ₖ A).submatrix e e * (I1 ⊗ₖ B).submatrix e e =
          (I1 ⊗ₖ (A * B)).submatrix e e
        ext p q
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        have hcomp := Equiv.sum_comp e fun y ↦ (I1 ⊗ₖ A) (e p) y * (I1 ⊗ₖ B) y (e q)
        rw [hcomp]
        change ((I1 ⊗ₖ A) * (I1 ⊗ₖ B)) (e p) (e q) = (I1 ⊗ₖ (A * B)) (e p) (e q)
        rw [← Matrix.mul_kronecker_mul, show I1 * I1 = I1 from one_mul I1]
    have h := hstep k.val (le_refl k.val)
    have htk : (List.finRange k.val).take k.val = List.finRange k.val := by simp
    rw [htk] at h
    rw [deferredRegisterPowUnitary_eq_foldl]
    exact h
  rw [hfold_conj]
  have href := deferredRegisterPowUnitary_condState_zero H emb P zero hP hα k.val ψ
  ext i
  rw [← href]
  simp only [Cslib.Quantum.condState_apply, toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  have hcomp := Equiv.sum_comp e.symm fun x : (Fin K → α) × ι ↦
    ((if (e (fun _ ↦ zero, i)).1 = (e x).1 then (1 : ℂ) else 0) *
      (deferredRegisterPowUnitary U k.val : Matrix _ _ ℂ) (e (fun _ ↦ zero, i)).2 (e x).2) *
      ((if x.1 = fun _ ↦ zero then 1 else 0) * ψ.ofLp x.2)
  rw [← hcomp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ : {r : Fin K // k.val ≤ r.val} ↦ zero)]
  · refine Finset.sum_congr rfl fun ⟨f, j⟩ _ ↦ ?_
    have he1 : (e (fun _ ↦ zero, i)).1 = fun _ ↦ zero := rfl
    have he2 : (e (fun _ ↦ zero, i)).2 = (fun _ ↦ zero, i) := rfl
    have hiff : (e.symm (fun _ ↦ zero, (f, j))).1 = (fun _ ↦ zero) ↔ f = fun _ ↦ zero := by
      constructor
      · intro h
        ext r
        have := congr_fun h ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_lt_succ k.isLt)⟩
        simpa [e, r.isLt] using this
      · intro hf
        subst hf
        ext r
        by_cases hr : r.val < k.val <;> simp [e]
    rw [Equiv.apply_symm_apply, he1, he2]
    have h2eq : (e.symm (fun _ ↦ zero, (f, j))).2 = j := rfl
    rw [h2eq]
    simp only [↓reduceIte, one_mul, hiff]
    rfl
  · intro g _ hg
    exact Finset.sum_eq_zero fun _ _ ↦ by
      have he1 : (e (fun _ ↦ zero, i)).1 = fun _ ↦ zero := rfl
      simp [he1, Ne.symm hg]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Postselecting all $K$ unary qubits onto $|\bar{0}\rangle_k$ and all $K$ $\ell$-registers onto
$|\bar{0}\rangle_{\ell_j}$ in Berry et al.'s circuit $W$ (Fig. 5) produces
$\frac{1}{\|\widetilde{\beta}\|_1} U_{\tau, K} |\psi\rangle$. -/
theorem berryCircuitW_condState_zero {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb)) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (K : ℕ)
    (Bk : Matrix.unitaryGroup (Fin K → Bool) ℂ)
    (hBk : IsPrepareUnitary Bk (fun _ ↦ false) (unaryPrepareVec H τ K))
    (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.condState (fun _ : Fin K ↦ zero)
        (Cslib.Quantum.condState (fun _ : Fin K ↦ false)
          (Matrix.toEuclideanCLM (n := (Fin K → Bool) × ((Fin K → α) × ι)) (𝕜 := ℂ)
            (berryCircuitW Bk (lcuBlockUnitary H emb P) : Matrix _ _ ℂ)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin K ↦ zero)) ψ)))) =
      ((H.taylorL1Norm τ K : ℂ)⁻¹) •
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.truncatedTaylor τ K) ψ := by
  let U := lcuBlockUnitary H emb P
  let initEll := Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin K ↦ zero)) ψ
  have h1 :
      Matrix.toEuclideanCLM (n := (Fin K → Bool) × ((Fin K → α) × ι)) (𝕜 := ℂ)
          (unitaryKronecker Bk (1 : Matrix.unitaryGroup ((Fin K → α) × ι) ℂ) : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false)) initEll) =
        ∑ k : Fin (K + 1),
          ((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket (unaryBits K k)) initEll := by
    ext ⟨b, p⟩
    simp only [unitaryKronecker_coe, Submonoid.coe_one, toEuclideanCLM_ofLp,
      Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    have hBb : ((Bk : Matrix (Fin K → Bool) (Fin K → Bool) ℂ) *ᵥ
        (Cslib.Quantum.ket (fun _ : Fin K ↦ false)).ofLp) b =
        (unaryPrepareVec H τ K).ofLp b := by
      simpa [toEuclideanCLM_ofLp] using
        congr_arg (fun v : EuclideanSpace ℂ (Fin K → Bool) ↦ v.ofLp b) hBk.apply_ket
    have hpull :
        ∑ x : Fin (K + 1),
            ((Real.sqrt (H.taylorCoeff τ x.val / H.taylorL1Norm τ K) : ℝ) : ℂ) *
              ((if b = unaryBits K x then (1 : ℂ) else 0) * initEll.ofLp p) =
          (∑ x : Fin (K + 1),
              ((Real.sqrt (H.taylorCoeff τ x.val / H.taylorL1Norm τ K) : ℝ) : ℂ) *
                (if b = unaryBits K x then (1 : ℂ) else 0)) *
            initEll.ofLp p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hBb, hpull]
    congr 1
    unfold unaryPrepareVec
    rw [prepareVec_eq_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Cslib.Quantum.ket_apply, unaryEmb, sum_unaryPrepareWeights]
    refine Finset.sum_congr rfl fun x _ ↦ rfl
  have h2 :
      Matrix.toEuclideanCLM (n := (Fin K → Bool) × ((Fin K → α) × ι)) (𝕜 := ℂ)
          (berrySelectUnitary U K : Matrix _ _ ℂ)
          (∑ k : Fin (K + 1),
            ((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) •
              Cslib.Quantum.prodState (Cslib.Quantum.ket (unaryBits K k)) initEll) =
        ∑ k : Fin (K + 1),
          ((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket (unaryBits K k))
              (Matrix.toEuclideanCLM (n := (Fin K → α) × ι) (𝕜 := ℂ)
                (((List.finRange K).foldl
                  (fun acc j ↦ (if unaryBits K k j then liftBlockOnReg j U else 1) * acc) 1 :
                  Matrix.unitaryGroup ((Fin K → α) × ι) ℂ) : Matrix _ _ ℂ) initEll) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, berrySelectUnitary, selectUnitary_prodState_ket]
  have hfull :
      Matrix.toEuclideanCLM (n := (Fin K → Bool) × ((Fin K → α) × ι)) (𝕜 := ℂ)
          (berryCircuitW Bk U : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false)) initEll) =
        Matrix.toEuclideanCLM (n := (Fin K → Bool) × ((Fin K → α) × ι)) (𝕜 := ℂ)
          (unitaryKronecker (star Bk) (1 : Matrix.unitaryGroup ((Fin K → α) × ι) ℂ) : Matrix _ _ ℂ)
          (∑ k : Fin (K + 1),
            ((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) •
              Cslib.Quantum.prodState (Cslib.Quantum.ket (unaryBits K k))
                (Matrix.toEuclideanCLM (n := (Fin K → α) × ι) (𝕜 := ℂ)
                  (((List.finRange K).foldl
                    (fun acc j ↦ (if unaryBits K k j then liftBlockOnReg j U else 1) * acc) 1 :
                    Matrix.unitaryGroup ((Fin K → α) × ι) ℂ) : Matrix _ _ ℂ) initEll)) := by
    unfold berryCircuitW
    simp only [Submonoid.coe_mul, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, h1, h2]
  rw [hfull, map_sum, map_sum, map_sum]
  ext i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, Cslib.Quantum.condState_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ k : Fin (K + 1),
      (Matrix.toEuclideanCLM (n := (Fin K → Bool) × ((Fin K → α) × ι)) (𝕜 := ℂ)
          (unitaryKronecker (star Bk) (1 : Matrix.unitaryGroup ((Fin K → α) × ι) ℂ) : Matrix _ _ ℂ)
          (((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket (unaryBits K k))
              (Matrix.toEuclideanCLM (n := (Fin K → α) × ι) (𝕜 := ℂ)
                (((List.finRange K).foldl
                  (fun acc j ↦ (if unaryBits K k j then liftBlockOnReg j U else 1) * acc) 1 :
                  Matrix.unitaryGroup ((Fin K → α) × ι) ℂ) : Matrix _ _ ℂ) initEll))).ofLp
          ((fun _ ↦ false), ((fun _ ↦ zero), i)) =
        ((H.taylorL1Norm τ K : ℂ)⁻¹) *
          ((H.taylorCoeff τ k.val : ℂ) *
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
              (H.rescaledHamiltonian ^ k.val) ψ).ofLp i) := by
    intro k
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp only [unitaryKronecker_coe, Submonoid.coe_one, toEuclideanCLM_ofLp,
      Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec]
    have hBstar :
        (((star Bk : Matrix.unitaryGroup (Fin K → Bool) ℂ) :
            Matrix (Fin K → Bool) (Fin K → Bool) ℂ) *ᵥ
            (Cslib.Quantum.ket (unaryBits K k)).ofLp) (fun _ ↦ false) =
          ((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) := by
      have hct : ((star Bk : Matrix.unitaryGroup (Fin K → Bool) ℂ) :
          Matrix (Fin K → Bool) (Fin K → Bool) ℂ) =
          (Bk : Matrix (Fin K → Bool) (Fin K → Bool) ℂ)ᴴ := rfl
      rw [hct]
      simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hBk.conjTranspose_entry_eq (unaryBits K k)]
      have hup : (unaryPrepareVec H τ K).ofLp (unaryBits K k) =
          ((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) := by
        unfold unaryPrepareVec
        change (prepareVec _ (unaryEmb K)).ofLp (unaryEmb K k) = _
        rw [prepareVec_apply_emb, sum_unaryPrepareWeights]
        rfl
      rw [hup]
      simp
    have hbr := congr_arg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i)
      (berrySelectBranch_condState_zero H emb P zero hP hα K k ψ)
    simp only [Cslib.Quantum.condState_apply] at hbr
    rw [hBstar]
    change ((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) *
        (((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) *
          (Matrix.toEuclideanCLM (n := (Fin K → α) × ι) (𝕜 := ℂ) _ initEll).ofLp
            ((fun _ ↦ zero), i)) = _
    rw [hbr]
    have hsq :
        ((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) *
            ((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) =
          (H.taylorCoeff τ k.val : ℂ) * ((H.taylorL1Norm τ K : ℂ)⁻¹) := by
      rw [← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg (H.taylorCoeff_nonneg τ k.val)
          (le_of_lt (H.taylorL1Norm_pos τ K))), div_eq_mul_inv]
      push_cast; rfl
    calc
      ((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) *
          (((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) *
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k.val) ψ).ofLp i)
        = (((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ) *
            ((Real.sqrt (H.taylorCoeff τ k.val / H.taylorL1Norm τ K) : ℝ) : ℂ)) *
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k.val) ψ).ofLp i := by
          ring
      _ = ((H.taylorL1Norm τ K : ℂ)⁻¹) *
            ((H.taylorCoeff τ k.val : ℂ) *
              (Matrix.toEuclideanCLM (n := ι) (𝕜 :=
                ℂ) (H.rescaledHamiltonian ^ k.val) ψ).ofLp i) := by
          rw [hsq]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (H.taylorCoeff τ k : ℂ) *
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ).ofLp i)]
  rw [H.truncatedTaylor_eq_sum]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, map_smul,
    FunLike.coe_smul, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]

/-- Exact equivalence of success probabilities between Berry et al.'s unary circuit $W$ and the
shorter-width mid-circuit measurement circuit $\widetilde{W}$ (`main.tex:107, 281`). -/
theorem berryCircuitW_successProb_eq_wTilde {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb)) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (K κ : ℕ) (hK : K < 2 ^ κ)
    (Btilde : Matrix.unitaryGroup (Fin κ → Bool) ℂ)
    (hB : IsPrepareUnitary Btilde (fun _ ↦ false) (taylorPrepareVec H τ K κ hK))
    (Bk : Matrix.unitaryGroup (Fin K → Bool) ℂ)
    (hBk : IsPrepareUnitary Bk (fun _ ↦ false) (unaryPrepareVec H τ K))
    (ψ : EuclideanSpace ℂ ι) :
    ‖Cslib.Quantum.condState (fun _ : Fin K ↦ zero)
        (Cslib.Quantum.condState (fun _ : Fin K ↦ false)
          (Matrix.toEuclideanCLM (n := (Fin K → Bool) × ((Fin K → α) × ι)) (𝕜 := ℂ)
            (berryCircuitW Bk (lcuBlockUnitary H emb P) : Matrix _ _ ℂ)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin K ↦ zero)) ψ))))‖ ^ 2 =
      Cslib.Quantum.measureProb
        (Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          (wTildeOp Btilde (lcuBlockUnitary H emb P) zero)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)))
        (Finset.univ.filter fun p : (Fin κ → Bool) × (α × ι) ↦ p.1 = fun _ ↦ false) := by
  rw [berryCircuitW_condState_zero H emb P zero hP hα τ K Bk hBk ψ,
    wTildeOp_successProb H emb P zero hP hα τ K κ hK Btilde hB ψ,
    norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt (H.taylorL1Norm_pos τ K)), mul_pow, inv_pow, div_eq_inv_mul]

end BerryUnaryCircuit

section QubitAndGateComplexity

/-- Total qubit count of Berry et al.'s unary circuit $W$:
$K + K \lceil \log_2 L \rceil + n$ (`main.tex:103, 115`, Table I). -/
@[expose] def berryQubits (K L n : ℕ) : ℕ :=
  K + K * Nat.clog 2 L + n

/-- Total qubit count of the shorter-width circuit $\widetilde{W}$ using the exact binary width
$\kappa = \lceil \log_2(K + 1) \rceil$ for the $K + 1$ Taylor indices:
$\lceil \log_2(K + 1) \rceil + \lceil \log_2 L \rceil + n$ (`main.tex:215, 417`). -/
@[expose] def shorterWidthQubits (K L n : ℕ) : ℕ :=
  Nat.clog 2 (K + 1) + Nat.clog 2 L + n

/-- Auxiliary bound: $\lceil \log_2(K + 1) \rceil \le K$ for every $K \in \mathbb{N}$. -/
theorem clog2_succ_le (K : ℕ) : Nat.clog 2 (K + 1) ≤ K := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  induction K with
  | zero => simp
  | succ K ih =>
    have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    omega

/-- Strict exponential reduction on the Taylor-register width:
$\lceil \log_2(K + 1) \rceil < K$ for every $K \ge 3$. -/
theorem clog2_succ_lt {K : ℕ} (hK : 3 ≤ K) : Nat.clog 2 (K + 1) < K := by
  have hle : Nat.clog 2 (K + 1) ≤ K - 1 := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
    have hsub : 3 + m - 1 = 2 + m := by omega
    rw [hsub]
    clear hK hsub
    induction m with
    | zero => norm_num
    | succ m ih =>
      have : 2 ^ (2 + (m + 1)) = 2 ^ (2 + m) + 2 ^ (2 + m) := by ring
      have hpos : 1 ≤ 2 ^ (2 + m) := Nat.one_le_two_pow
      omega
  omega

/-- Table I width comparison: for all $K \ge 1$, the shorter-width circuit $\widetilde{W}$ uses no
more qubits than Berry et al.'s circuit $W$. -/
theorem shorterWidthQubits_le_berryQubits {K : ℕ} (hK : 1 ≤ K) (L n : ℕ) :
    shorterWidthQubits K L n ≤ berryQubits K L n := by
  unfold shorterWidthQubits berryQubits
  have h1 : Nat.clog 2 (K + 1) ≤ K := clog2_succ_le K
  have h2 : Nat.clog 2 L ≤ K * Nat.clog 2 L := Nat.le_mul_of_pos_left _ hK
  omega

/-- Strict qubit reduction: $\widetilde{W}$ uses strictly fewer qubits than $W$ whenever $K \ge 3$
or ($K \ge 2$ and $L \ge 2$). -/
theorem shorterWidthQubits_lt_berryQubits {K L n : ℕ} (h : 3 ≤ K ∨ (2 ≤ K ∧ 2 ≤ L)) :
    shorterWidthQubits K L n < berryQubits K L n := by
  unfold shorterWidthQubits berryQubits
  rcases h with h3 | ⟨h2, hL⟩
  · have h1 : Nat.clog 2 (K + 1) < K := clog2_succ_lt h3
    have h2 : Nat.clog 2 L ≤ K * Nat.clog 2 L := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have h1 : Nat.clog 2 (K + 1) ≤ K := clog2_succ_le K
    have hlogL : 1 ≤ Nat.clog 2 L := by
      by_contra h0
      have hle : Nat.clog 2 L ≤ 0 := by omega
      rw [Nat.clog_le_iff_le_pow (by norm_num)] at hle
      simp at hle
      omega
    have h2' : Nat.clog 2 L < K * Nat.clog 2 L := by nlinarith
    omega

/-- Controlled-$U_{\widetilde{H}}$ query count identity (`main.tex:198`):
$\sum_{i=0}^{\kappa - 1} 2^i = 2^\kappa - 1 = K$, matching the $K$ singly-controlled blocks of
Berry et al.'s circuit $W$. -/
theorem controlled_block_count_eq (κ : ℕ) :
    ∑ i ∈ Finset.range κ, 2 ^ i = 2 ^ κ - 1 := by
  induction κ with
  | zero => simp
  | succ κ ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
    have h2 : 2 ^ (κ + 1) = 2 ^ κ + 2 ^ κ := by ring
    omega

/-- Piecewise-linear cutoff property (`main.tex:406, 417`): increasing $K$ to the maximal order
$K' = 2^\kappa - 1$ for $\kappa = \lceil \log_2(K + 1) \rceil$ keeps the exact same Taylor-register
qubit count $\kappa$ (and hence the same $2^\kappa - 1$ controlled-$U_{\widetilde{H}}$ blocks). -/
theorem piecewise_linear_cutoff_eq (K : ℕ) :
    let κ := Nat.clog 2 (K + 1)
    K ≤ 2 ^ κ - 1 ∧ Nat.clog 2 ((2 ^ κ - 1) + 1) = κ := by
  intro κ
  have hle : K + 1 ≤ 2 ^ κ := Nat.le_pow_clog (by norm_num) (K + 1)
  have h1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  refine ⟨by omega, ?_⟩
  have hcancel : 2 ^ κ - 1 + 1 = 2 ^ κ := Nat.sub_add_cancel h1
  rw [hcancel, Nat.clog_pow 2 κ (by norm_num)]

/-- Counterexample verifying the width formula discrepancy between Abstract/Table I/prose
(`main.tex:88, 116, 187`, writing $\lceil \log_2 K \rceil$) and Fig. 2 caption (`main.tex:215`,
writing $\lceil \log_2(K + 1) \rceil$): whenever $K = 2^m$ (for instance $K = 1 = 2^1 - 1$ or
$K = 2$), $\lceil \log_2 K \rceil$ qubits have only $2^{\lceil \log_2 K \rceil} = K < K + 1$ basis
states, so no injective binary encoding `Fin (K + 1) ↪ (Fin ⌈log₂ K⌉ → Bool)` exists. -/
theorem ceilLog2_K_insufficient_counterexample (m : ℕ) :
    let K := 2 ^ m
    2 ^ Nat.clog 2 K < K + 1 ∧ IsEmpty (Fin (K + 1) ↪ (Fin (Nat.clog 2 K) → Bool)) := by
  intro K
  have hclog : Nat.clog 2 K = m := Nat.clog_pow 2 m (by norm_num)
  refine ⟨by simp [K, hclog], ⟨fun emb ↦ ?_⟩⟩
  have hcard := Fintype.card_le_of_injective emb emb.injective
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, hclog] at hcard
  omega

/-- Sharp repair and reconciliation of the qubit-count formula: $\kappa = \lceil \log_2(K + 1)
\rceil$ is the exact minimal number of qubits admitting an injective encoding of the $K + 1$
Taylor coefficients $\{0, \dots, K\}$, and agrees with $\lceil \log_2 K \rceil$ for every
Mersenne cutoff $K = 2^\kappa - 1$ with $\kappa \ge 2$. -/
theorem ceilLog2_K_add_one_minimal (K : ℕ) :
    (∀ κ : ℕ, K + 1 ≤ 2 ^ κ ↔ Nat.clog 2 (K + 1) ≤ κ) ∧
    (∀ κ : ℕ, 2 ≤ κ → Nat.clog 2 (2 ^ κ - 1) = κ ∧ Nat.clog 2 ((2 ^ κ - 1) + 1) = κ) := by
  refine ⟨fun κ ↦ (Nat.clog_le_iff_le_pow (by norm_num)).symm, fun κ hκ ↦ ?_⟩
  have h1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have hsucc : Nat.clog 2 ((2 ^ κ - 1) + 1) = κ := by
    rw [Nat.sub_add_cancel h1, Nat.clog_pow 2 κ (by norm_num)]
  refine ⟨?_, hsucc⟩
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    omega
  · by_contra hlt
    have hle : Nat.clog 2 (2 ^ κ - 1) ≤ κ - 1 := by omega
    rw [Nat.clog_le_iff_le_pow (by norm_num)] at hle
    have hpow : 2 ^ κ = 2 * 2 ^ (κ - 1) := by
      cases κ with
      | zero => omega
      | succ m => simp [pow_succ']
    have hgt : 2 ≤ 2 ^ (κ - 1) := by
      have : 1 ≤ κ - 1 := by omega
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (κ - 1) := Nat.pow_le_pow_right (by norm_num) this
    omega

end QubitAndGateComplexity

end Papers.arxiv_2511_09461
