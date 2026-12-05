module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12710.Circuits
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# State-Preparation Auxiliary Machinery: Wire Lifting & Multi-Givens Splitting Stages

This module provides the wire-embedding lifting functor (`liftUnitary`, `liftCircuit`,
`eval_liftCircuit`, `implementsUnitaryOnData_liftCircuit`) and the bitwise multi-Givens
single-qudit splitting stages (`stagePhaseGate`, `stageHadamardGate`, `stageGivens_tree_prod`)
used by `StatePrep.lean` for Algorithms 2–3 and Corollary 1 of arXiv:2504.12710.

## Main definitions

* `liftUnitary`, `liftGate`, `liftLayer`, `liftCircuit` — lifts `k`-qudit unitaries and circuits
  along a wire embedding `f : Fin k ↪ Fin n`.
* `stagePhaseGate`, `stageHadamardGate`, `stageDiagAngle` — single-qudit and diagonal factors of
  the bitwise multi-Givens splitting stage `b ∈ {0, ..., ⌈log₂ d⌉ - 1}`.
* `blkNorm`, `splitAngle` — binary-tree block norms and splitting angles on `ZMod d`.

## Main results

* `eval_liftCircuit`, `implementsUnitaryOnData_liftCircuit` — wire-embedding functoriality.
* `stageGivens_ket_left`, `stageGivens_tree_prod` — exact bitwise binary-tree amplitude splitting.
-/

namespace Papers.arxiv_2504_12710

open scoped BigOperators Matrix ComplexConjugate

public section

/-! ### 1. Lifting unitaries and circuits along wire embeddings -/

/-- Patch a configuration `x : Fin n → ZMod d` on the image of `f : Fin k ↪ Fin n` using values
from `u : Fin k → ZMod d`. -/
noncomputable def patchConfig {d k n : ℕ} (f : Fin k ↪ Fin n) (x : Fin n → ZMod d)
    (u : Fin k → ZMod d) : Fin n → ZMod d :=
  fun i ↦ if h : ∃ j : Fin k, f j = i then u h.choose else x i

theorem patchConfig_comp {d k n : ℕ} (f : Fin k ↪ Fin n) (x : Fin n → ZMod d)
    (u : Fin k → ZMod d) : patchConfig f x u ∘ f = u := by
  ext j
  have hex : ∃ j' : Fin k, f j' = f j := ⟨j, rfl⟩
  have hch : hex.choose = j := f.injective hex.choose_spec
  simp only [Function.comp_apply, patchConfig, hex, ↓reduceDIte, hch]

theorem patchConfig_apply_mem {d k n : ℕ} (f : Fin k ↪ Fin n) (x : Fin n → ZMod d)
    (u : Fin k → ZMod d) (j : Fin k) : patchConfig f x u (f j) = u j :=
  congrFun (patchConfig_comp f x u) j

theorem patchConfig_of_not_mem {d k n : ℕ} (f : Fin k ↪ Fin n) (x : Fin n → ZMod d)
    (u : Fin k → ZMod d) {i : Fin n} (hi : i ∉ Set.range f) :
    patchConfig f x u i = x i := by
  have hnot : ¬ ∃ j : Fin k, f j = i := fun ⟨j, hj⟩ ↦ hi ⟨j, hj⟩
  simp only [patchConfig, hnot, ↓reduceDIte]

theorem patchConfig_self {d k n : ℕ} (f : Fin k ↪ Fin n) (x : Fin n → ZMod d) :
    patchConfig f x (x ∘ f) = x := by
  ext i
  by_cases h : ∃ j : Fin k, f j = i
  · simp only [patchConfig, h, ↓reduceDIte, Function.comp_apply, h.choose_spec]
  · simp only [patchConfig, h, ↓reduceDIte]

theorem patchConfig_eq_iff {d k n : ℕ} (f : Fin k ↪ Fin n) (x y : Fin n → ZMod d) :
    (∀ i, i ∉ Set.range f → y i = x i) ↔ y = patchConfig f x (y ∘ f) := by
  constructor
  · intro h; ext i
    by_cases hi : ∃ j : Fin k, f j = i
    · simp only [patchConfig, hi, ↓reduceDIte, Function.comp_apply, hi.choose_spec]
    · rw [patchConfig_of_not_mem f x (y ∘ f) hi]; exact h i hi
  · intro h i hi; rw [h, patchConfig_of_not_mem f x (y ∘ f) hi]

private theorem unitaryGroup_ext_of_ket {d N : ℕ} [NeZero d]
    {U V : Matrix.unitaryGroup (Fin N → ZMod d) ℂ}
    (h : ∀ x : Fin N → ZMod d,
      Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x) =
        Cslib.Quantum.unitaryEquiv V (Cslib.Quantum.ket x)) : U = V := by
  ext y x
  have hy := congrArg (fun v : QuditState d N ↦ v.ofLp y) (h x)
  simpa only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using hy

/-- Lift a `k`-qudit unitary `U` along a wire embedding `f : Fin k ↪ Fin n`, acting as `U` on the
wires `f 0, ..., f (k - 1)` and as the identity on all wires outside `Set.range f`. -/
noncomputable def liftUnitary {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (U : Matrix.unitaryGroup (Fin k → ZMod d) ℂ) :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  ⟨Matrix.of fun y x ↦
    if ∀ i, i ∉ Set.range f → y i = x i then U.1 (y ∘ f) (x ∘ f) else 0, by
    classical
    let A : Matrix (Fin k → ZMod d) (Fin k → ZMod d) ℂ := U.1
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : A * star A = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply,
      RCLike.star_def]
    by_cases hyx : ∀ i, i ∉ Set.range f → y i = x i
    · let S : Finset (Fin n → ZMod d) :=
        Finset.univ.filter fun z ↦ ∀ i, i ∉ Set.range f → z i = x i
      have hfilt : (∑ z : Fin n → ZMod d,
            (if ∀ i, i ∉ Set.range f → y i = z i then A (y ∘ f) (z ∘ f) else 0) *
            starRingEnd ℂ (if ∀ i, i ∉ Set.range f → x i = z i then
              A (x ∘ f) (z ∘ f) else 0)) =
          ∑ z ∈ S, A (y ∘ f) (z ∘ f) * starRingEnd ℂ (A (x ∘ f) (z ∘ f)) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hzx : ∀ i, i ∉ Set.range f → z i = x i := (Finset.mem_filter.mp hz).2
          have hyz : ∀ i, i ∉ Set.range f → y i = z i := fun i hi ↦ (hyx i hi).trans (hzx i hi).symm
          have hxz : ∀ i, i ∉ Set.range f → x i = z i := fun i hi ↦ (hzx i hi).symm
          rw [ite_eq_left_of_eq_true _ _ (eq_true hyz), ite_eq_left_of_eq_true _ _ (eq_true hxz)]
        · intro z _ hnot
          have hnx : ¬ ∀ i, i ∉ Set.range f → x i = z i := fun h ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun i hi ↦ (h i hi).symm⟩)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnx), map_zero, mul_zero]
      rw [hfilt]
      have hbij : (∑ z ∈ S, A (y ∘ f) (z ∘ f) * starRingEnd ℂ (A (x ∘ f) (z ∘ f))) =
          ∑ u : Fin k → ZMod d, A (y ∘ f) u * starRingEnd ℂ (A (x ∘ f) u) := by
        symm
        refine Finset.sum_bij (fun u _ ↦ patchConfig f x u) ?_ ?_ ?_ ?_
        · intro u _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i hi ↦ patchConfig_of_not_mem f x u hi⟩
        · intro u₁ _ u₂ _ h
          have := congrArg (· ∘ f) h
          simpa only [patchConfig_comp] using this
        · intro z hz
          have hzx : ∀ i, i ∉ Set.range f → z i = x i := (Finset.mem_filter.mp hz).2
          exact ⟨z ∘ f, Finset.mem_univ _, ((patchConfig_eq_iff f x z).mp hzx).symm⟩
        · intro u _
          rw [patchConfig_comp]
      rw [hbij]
      have hUent := congrFun (congrFun hU (y ∘ f)) (x ∘ f)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, RCLike.star_def] at hUent
      rw [hUent]
      have heq_iff : y ∘ f = x ∘ f ↔ y = x :=
        ⟨fun h ↦ by rw [(patchConfig_eq_iff f x y).mp hyx, h, patchConfig_self], fun h ↦ by rw [h]⟩
      by_cases h : y = x
      · simp [h]
      · have h' : y ∘ f ≠ x ∘ f := fun hf ↦ h (heq_iff.mp hf)
        simp [h, h']
    · have hne : y ≠ x := fun h ↦ hyx (fun i _ ↦ by rw [h])
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hyz : ∀ i, i ∉ Set.range f → y i = z i
      · have hnxz : ¬ ∀ i, i ∉ Set.range f → x i = z i := fun hxz ↦
          hyx (fun i hi ↦ (hyz i hi).trans (hxz i hi).symm)
        simp only [hnxz, ↓reduceIte, map_zero, mul_zero]
      · simp only [hyz, ↓reduceIte, zero_mul]⟩

theorem liftUnitary_apply {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (U : Matrix.unitaryGroup (Fin k → ZMod d) ℂ) (y x : Fin n → ZMod d) :
    (liftUnitary f U : Matrix _ _ ℂ) y x =
      if ∀ i, i ∉ Set.range f → y i = x i then (U : Matrix _ _ ℂ) (y ∘ f) (x ∘ f) else 0 := by
  simp only [liftUnitary, Matrix.of_apply]

theorem unitaryEquiv_liftUnitary_ket {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (U : Matrix.unitaryGroup (Fin k → ZMod d) ℂ) (x : Fin n → ZMod d) :
    Cslib.Quantum.unitaryEquiv (liftUnitary f U) (Cslib.Quantum.ket x) =
      ∑ u : Fin k → ZMod d,
        (U : Matrix _ _ ℂ) u (x ∘ f) • Cslib.Quantum.ket (patchConfig f x u) := by
  ext y
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, liftUnitary_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hyx : ∀ i, i ∉ Set.range f → y i = x i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hyx)]
    have hpy : patchConfig f x (y ∘ f) = y := ((patchConfig_eq_iff f x y).mp hyx).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (y ∘ f))]
    have hrest : ∑ u ∈ Finset.univ.erase (y ∘ f),
        (if y = patchConfig f x u then (U : Matrix _ _ ℂ) u (x ∘ f) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : y ≠ patchConfig f x u := by
        intro h
        have hcomp := congrArg (· ∘ f) h
        rw [patchConfig_comp] at hcomp
        exact (Finset.mem_erase.mp hu).1 hcomp.symm
      simp [hne]
    rw [hrest, add_zero, hpy, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    symm
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : y ≠ patchConfig f x u := fun h ↦ hyx (fun i hi ↦ by
      rw [h, patchConfig_of_not_mem f x u hi])
    simp [hne]

theorem liftUnitary_one {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) :
    liftUnitary f (1 : Matrix.unitaryGroup (Fin k → ZMod d) ℂ) = 1 := by
  apply unitaryGroup_ext_of_ket
  intro x
  rw [unitaryEquiv_liftUnitary_ket, Cslib.Quantum.unitaryEquiv_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x ∘ f))]
  have hrest : ∑ u ∈ Finset.univ.erase (x ∘ f),
      ((1 : Matrix.unitaryGroup (Fin k → ZMod d) ℂ) : Matrix _ _ ℂ) u (x ∘ f) •
        Cslib.Quantum.ket (patchConfig f x u) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hne : u ≠ x ∘ f := (Finset.mem_erase.mp hu).1
    simp [hne]
  rw [hrest, add_zero, patchConfig_self]
  simp

theorem liftUnitary_mul {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (U V : Matrix.unitaryGroup (Fin k → ZMod d) ℂ) :
    liftUnitary f (U * V) = liftUnitary f U * liftUnitary f V := by
  apply unitaryGroup_ext_of_ket
  intro x
  rw [Cslib.Quantum.unitaryEquiv_mul, unitaryEquiv_liftUnitary_ket, unitaryEquiv_liftUnitary_ket,
    map_sum]
  have h1 : (∑ v : Fin k → ZMod d,
        Cslib.Quantum.unitaryEquiv (liftUnitary f U)
          ((V : Matrix _ _ ℂ) v (x ∘ f) • Cslib.Quantum.ket (patchConfig f x v))) =
      ∑ v : Fin k → ZMod d, ∑ u : Fin k → ZMod d,
        ((U : Matrix _ _ ℂ) u v * (V : Matrix _ _ ℂ) v (x ∘ f)) •
          Cslib.Quantum.ket (patchConfig f x u) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, unitaryEquiv_liftUnitary_ket, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hpp : patchConfig f (patchConfig f x v) u = patchConfig f x u := by
      ext i
      by_cases hi : i ∈ Set.range f
      · rcases hi with ⟨j, rfl⟩; rw [patchConfig_apply_mem, patchConfig_apply_mem]
      · rw [patchConfig_of_not_mem f _ _ hi, patchConfig_of_not_mem f _ _ hi,
          patchConfig_of_not_mem f _ _ hi]
    rw [patchConfig_comp, hpp, smul_smul, mul_comm]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_smul]
  simp [Matrix.mul_apply]

theorem liftUnitary_diagUnitary {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (φ : (Fin k → ZMod d) → ℝ) :
    liftUnitary f (diagUnitary φ) = diagUnitary (fun x : Fin n → ZMod d ↦ φ (x ∘ f)) := by
  apply unitaryGroup_ext_of_ket
  intro x
  rw [unitaryEquiv_liftUnitary_ket, unitaryEquiv_diagUnitary_ket]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x ∘ f))]
  have hrest : ∑ u ∈ Finset.univ.erase (x ∘ f),
      (diagUnitary φ : Matrix _ _ ℂ) u (x ∘ f) • Cslib.Quantum.ket (patchConfig f x u) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hne : u ≠ x ∘ f := (Finset.mem_erase.mp hu).1
    simp [diagUnitary_apply, hne]
  rw [hrest, add_zero, patchConfig_self, diagUnitary_apply]
  simp

theorem liftUnitary_placeSingle {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (w : Fin k) (u : Matrix.unitaryGroup (ZMod d) ℂ) :
    liftUnitary f (placeSingle w u) = placeSingle (f w) u := by
  apply unitaryGroup_ext_of_ket
  intro x
  rw [unitaryEquiv_liftUnitary_ket, unitaryEquiv_placeSingle_ket]
  let S : Finset (Fin k → ZMod d) := Finset.univ.filter fun v ↦ ∀ j : Fin k, j ≠ w → v j = x (f j)
  have hfilt : (∑ v : Fin k → ZMod d,
        (placeSingle w u : Matrix _ _ ℂ) v (x ∘ f) • Cslib.Quantum.ket (patchConfig f x v)) =
      ∑ v ∈ S, (u : Matrix _ _ ℂ) (v w) (x (f w)) • Cslib.Quantum.ket (patchConfig f x v) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvw : ∀ j : Fin k, j ≠ w → v j = (x ∘ f) j := (Finset.mem_filter.mp hv).2
      rw [placeSingle_apply, ite_eq_left_of_eq_true _ _ (eq_true hvw)]
      rfl
    · intro v _ hnot
      have hnv : ¬ ∀ j : Fin k, j ≠ w → v j = (x ∘ f) j := fun h ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      rw [placeSingle_apply, ite_eq_right_of_eq_false _ _ (eq_false hnv), zero_smul]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun a _ ↦ Function.update (x ∘ f) w a) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ by simp [Function.update_of_ne hj]⟩
  · intro a₁ _ a₂ _ h
    have := congrFun h w; simpa using this
  · intro v hv
    have hvw := (Finset.mem_filter.mp hv).2
    refine ⟨v w, Finset.mem_univ _, ?_⟩
    ext j
    by_cases hj : j = w
    · subst hj; simp
    · simp [Function.update_of_ne hj, hvw j hj]
  · intro a _
    have hpatch : patchConfig f x (Function.update (x ∘ f) w a) = Function.update x (f w) a := by
      ext i
      by_cases hi : i = f w
      · subst hi; rw [Function.update_self, patchConfig_apply_mem, Function.update_self]
      · rw [Function.update_of_ne hi]
        by_cases hm : i ∈ Set.range f
        · rcases hm with ⟨j, rfl⟩
          have hjw : j ≠ w := fun h ↦ hi (by rw [h])
          rw [patchConfig_apply_mem, Function.update_of_ne hjw]; rfl
        · exact patchConfig_of_not_mem f x _ hm
    rw [Function.update_self, hpatch]

theorem liftUnitary_sumGateMat {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (c t : Fin k) (hne : c ≠ t) :
    liftUnitary f (sumGateMat (d := d) c t hne) =
      sumGateMat (d := d) (f c) (f t) (f.injective.ne hne) := by
  apply unitaryGroup_ext_of_ket
  intro x
  rw [unitaryEquiv_liftUnitary_ket, unitaryEquiv_sumGateMat_ket]
  let v₀ : Fin k → ZMod d := Function.update (x ∘ f) t (x (f t) + x (f c))
  have hv₀_mat : ∀ v : Fin k → ZMod d,
      (sumGateMat (d := d) c t hne : Matrix _ _ ℂ) v (x ∘ f) = if v = v₀ then 1 else 0 := by
    intro v
    have hket := congrArg (fun s : QuditState d k ↦ s.ofLp v)
      (unitaryEquiv_sumGateMat_ket (d := d) c t hne (x ∘ f))
    simpa only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Function.comp_apply, v₀] using hket
  simp_rw [hv₀_mat]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
  have hrest : ∑ v ∈ Finset.univ.erase v₀,
      (if v = v₀ then (1 : ℂ) else 0) • Cslib.Quantum.ket (patchConfig f x v) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
  rw [hrest, add_zero]
  simp only [↓reduceIte, one_smul]
  congr 1
  ext i
  by_cases hi : i = f t
  · subst hi; rw [Function.update_self, patchConfig_apply_mem]; simp [v₀]
  · rw [Function.update_of_ne hi]
    by_cases hm : i ∈ Set.range f
    · rcases hm with ⟨j, rfl⟩
      have hjt : j ≠ t := fun h ↦ hi (by rw [h])
      rw [patchConfig_apply_mem]; simp [v₀, Function.update_of_ne hjt]
    · exact patchConfig_of_not_mem f x v₀ hm

/-- Embed a gate along `f : Fin k ↪ Fin n`. -/
def liftGate {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) : QuditGate d k → QuditGate d n
  | QuditGate.single w U => QuditGate.single (f w) U
  | QuditGate.sum c t hne => QuditGate.sum (f c) (f t) (f.injective.ne hne)

theorem support_liftGate {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) (g : QuditGate d k) :
    (liftGate f g).support = g.support.map f := by
  cases g with
  | single w U => simp [liftGate]
  | sum c t hne => ext i; simp [liftGate]

theorem liftGate_single {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (w : Fin k) (u : Matrix.unitaryGroup (ZMod d) ℂ) :
    liftGate f (QuditGate.single w u) = QuditGate.single (f w) u := by
  simp only [liftGate]

theorem liftGate_sum {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (c t : Fin k) (hne : c ≠ t) :
    liftGate f (QuditGate.sum (d := d) c t hne) =
      QuditGate.sum (f c) (f t) (f.injective.ne hne) := by
  simp only [liftGate]

theorem eval_liftGate {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) (g : QuditGate d k) :
    (liftGate f g).eval = liftUnitary f g.eval := by
  cases g with
  | single w u => simp only [liftGate, QuditGate.eval_single, liftUnitary_placeSingle]
  | sum c t hne => simp only [liftGate, QuditGate.eval_sum, liftUnitary_sumGateMat]

/-- Embed a layer along `f : Fin k ↪ Fin n`. -/
def liftLayer {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) (L : QuditLayer d k) : QuditLayer d n where
  gates := L.gates.map (liftGate f)
  disjoint := by
    rw [List.pairwise_map]
    exact L.disjoint.imp fun h ↦ by simp only [support_liftGate, Finset.disjoint_map]; exact h

theorem liftLayer_gates {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) (L : QuditLayer d k) :
    (liftLayer f L).gates = L.gates.map (liftGate f) := by
  simp only [liftLayer]

theorem eval_liftLayer {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) (L : QuditLayer d k) :
    (liftLayer f L).eval = liftUnitary f L.eval := by
  rcases L with ⟨gs, hdisj⟩
  induction gs with
  | nil =>
    change (QuditLayer.mk [] _).eval = liftUnitary f (QuditLayer.mk [] _).eval
    simp [liftUnitary_one]
  | cons g gs ih =>
    have hdisj' := (List.pairwise_cons.mp hdisj).2
    have hmap : liftLayer f (QuditLayer.mk (g :: gs) hdisj) =
        QuditLayer.mk (liftGate f g :: gs.map (liftGate f))
          (liftLayer f (QuditLayer.mk (g :: gs) hdisj)).disjoint := rfl
    have hL1 : (liftLayer f (QuditLayer.mk (g :: gs) hdisj)).eval =
        (liftLayer f (QuditLayer.mk gs hdisj')).eval * (liftGate f g).eval := by
      rw [hmap]
      exact QuditLayer.eval_gates_cons (liftGate f g) (gs.map (liftGate f)) _
    have hL2 : (QuditLayer.mk (g :: gs) hdisj).eval =
        (QuditLayer.mk gs hdisj').eval * g.eval :=
      QuditLayer.eval_gates_cons g gs hdisj
    rw [hL1, hL2, ih hdisj', eval_liftGate, liftUnitary_mul]

/-- Embed a circuit along `f : Fin k ↪ Fin n`. -/
def liftCircuit {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) (C : QuditCircuit d k) :
    QuditCircuit d n :=
  C.map (liftLayer f)

theorem liftCircuit_nil {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) :
    liftCircuit (d := d) f [] = [] := by
  simp only [liftCircuit, List.map_nil]

theorem liftCircuit_cons {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (L : QuditLayer d k) (C : QuditCircuit d k) :
    liftCircuit f (L :: C) = liftLayer f L :: liftCircuit f C := by
  simp only [liftCircuit, List.map_cons]

theorem mem_liftCircuit_iff {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (C : QuditCircuit d k) (L : QuditLayer d n) :
    L ∈ liftCircuit f C ↔ ∃ L₀ ∈ C, liftLayer f L₀ = L := by
  simp only [liftCircuit, List.mem_map]

theorem eval_liftCircuit {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) (C : QuditCircuit d k) :
    (liftCircuit f C).eval = liftUnitary f C.eval := by
  induction C with
  | nil => simp [liftCircuit, liftUnitary_one]
  | cons L C ih =>
    change QuditCircuit.eval (liftLayer f L :: liftCircuit f C) = _
    rw [QuditCircuit.eval_cons, QuditCircuit.eval_cons, liftUnitary_mul, eval_liftLayer, ih]

theorem depth_liftCircuit {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) (C : QuditCircuit d k) :
    QuditCircuit.depth (liftCircuit f C) = QuditCircuit.depth C := by
  induction C with
  | nil => simp [liftCircuit]
  | cons L C ih =>
    change QuditCircuit.depth (liftLayer f L :: liftCircuit f C) = _
    simp only [QuditCircuit.depth_cons, ih]

theorem size_liftCircuit {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) (C : QuditCircuit d k) :
    QuditCircuit.size (liftCircuit f C) = QuditCircuit.size C := by
  induction C with
  | nil => simp [liftCircuit]
  | cons L C ih =>
    change QuditCircuit.size (liftLayer f L :: liftCircuit f C) = _
    simp only [QuditCircuit.size_cons, liftLayer, List.length_map, ih]

theorem sumCount_liftCircuit {d k n : ℕ} [NeZero d] (f : Fin k ↪ Fin n) (C : QuditCircuit d k) :
    QuditCircuit.sumCount (liftCircuit f C) = QuditCircuit.sumCount C := by
  induction C with
  | nil => simp [liftCircuit]
  | cons L C ih =>
    change QuditCircuit.sumCount (liftLayer f L :: liftCircuit f C) = _
    simp only [QuditCircuit.sumCount_cons, ih]
    congr 1
    rcases L with ⟨gs, hdisj⟩
    rw [QuditLayer.sumCount_eq, QuditLayer.sumCount_eq]
    have hsc : ∀ l : List (QuditGate d k),
        ((l.map (liftGate f)).filter fun g ↦ g.isSum).length =
        (l.filter fun g ↦ g.isSum).length := fun l ↦ by
      induction l with
      | nil => rfl
      | cons g gs ihg =>
        cases g with
        | single w u => simp [liftGate, ihg]
        | sum c t hne => simp [liftGate, ihg]
    exact hsc gs

theorem allGates_liftCircuit_nearestNeighbor {d k n : ℕ} [NeZero d]
    (G : SimpleGraph (Fin n)) (f : Fin k ↪ Fin n) (C : QuditCircuit d k)
    (hC : QuditCircuit.AllGates (QuditGate.IsNearestNeighbor (G.comap f)) C) :
    QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G) (liftCircuit f C) := by
  rw [QuditCircuit.allGates_iff] at hC ⊢
  intro L hL g hg
  rcases List.mem_map.mp hL with ⟨L₀, hL₀, rfl⟩
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  have hnn := hC L₀ hL₀ g₀ hg₀
  cases g₀ with
  | single w u => exact QuditGate.isNearestNeighbor_single G (f w) u
  | sum c t hne =>
    rw [QuditGate.isNearestNeighbor_sum] at hnn
    rw [liftGate, QuditGate.isNearestNeighbor_sum]
    exact hnn

/-- Extend a data-wire embedding `f : Fin k ↪ Fin n` by the identity on `m` ancillary wires. -/
def embedDataWithAncilla {k n m : ℕ} (f : Fin k ↪ Fin n) : Fin (k + m) ↪ Fin (n + m) where
  toFun i := if h : i.1 < k then ⟨(f ⟨i.1, h⟩).1, by omega⟩ else ⟨n + (i.1 - k), by omega⟩
  inj' a b hab := by
    have hv := congrArg Fin.val hab
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
    · simp only [ha, hb, ↓reduceDIte] at hv
      have hf : f ⟨a.1, ha⟩ = f ⟨b.1, hb⟩ := Fin.ext hv
      have hfin : (⟨a.1, ha⟩ : Fin k) = ⟨b.1, hb⟩ := f.injective hf
      have hv' : a.1 = b.1 := by simpa using congrArg Fin.val hfin
      exact Fin.ext hv'
    · simp only [ha, hb, ↓reduceDIte] at hv
      have := (f ⟨a.1, ha⟩).2; omega
    · simp only [ha, hb, ↓reduceDIte] at hv
      have := (f ⟨b.1, hb⟩).2; omega
    · simp only [ha, hb, ↓reduceDIte] at hv
      exact Fin.ext (by omega)

private theorem embedDataWithAncilla_apply {k n m : ℕ} (f : Fin k ↪ Fin n) (i : Fin (k + m)) :
    embedDataWithAncilla (m := m) f i =
      if h : i.1 < k then ⟨(f ⟨i.1, h⟩).1, by omega⟩ else ⟨n + (i.1 - k), by omega⟩ := rfl

theorem implementsUnitaryOnData_liftCircuit {d k n m : ℕ} [NeZero d] (f : Fin k ↪ Fin n)
    (C : QuditCircuit d (k + m)) (U : Matrix.unitaryGroup (Fin k → ZMod d) ℂ)
    (hC : ImplementsUnitaryOnData C U) :
    ImplementsUnitaryOnData (liftCircuit (embedDataWithAncilla f) C) (liftUnitary f U) := by
  apply implementsUnitaryOnData_of_ket
  intro x
  let g := embedDataWithAncilla (m := m) f
  rw [eval_liftCircuit, unitaryEquiv_liftUnitary_ket, unitaryEquiv_liftUnitary_ket]
  have hcomp : zeroPad (m := m) x ∘ g = zeroPad (m := m) (x ∘ f) := by
    ext i
    dsimp only [Function.comp_apply, g]
    rw [embedDataWithAncilla_apply]
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceDIte, zeroPad_apply]
      have hfn : (f ⟨i.1, hi⟩).1 < n := (f ⟨i.1, hi⟩).2
      simp only [hfn, ↓reduceDIte, Fin.eta]
      rfl
    · simp only [hi, ↓reduceDIte, zeroPad_apply]
      have hge : ¬ (n + (i.1 - k) < n) := by omega
      simp only [hge, ↓reduceDIte]
  have hCket := (implementsUnitaryOnData_iff.mp hC) (Cslib.Quantum.ket (x ∘ f))
  rw [embedState_ket] at hCket
  have hCmat : ∀ w : Fin (k + m) → ZMod d,
      (C.eval : Matrix _ _ ℂ) w (zeroPad (m := m) (x ∘ f)) =
      if ∀ j : Fin m, w (Fin.natAdd k j) = 0 then
        (U : Matrix _ _ ℂ) (fun i : Fin k ↦ w (Fin.castAdd m i)) (x ∘ f)
      else 0 := by
    intro w
    have hw := congrArg (fun v : QuditState d (k + m) ↦ v.ofLp w) hCket
    simpa only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, embedState_apply] using hw
  rw [hcomp]
  simp_rw [hCmat]
  let S : Finset (Fin (k + m) → ZMod d) :=
    Finset.univ.filter fun w ↦ ∀ j : Fin m, w (Fin.natAdd k j) = 0
  have hfilt : (∑ w : Fin (k + m) → ZMod d,
        (if ∀ j : Fin m, w (Fin.natAdd k j) = 0 then
          (U : Matrix _ _ ℂ) (fun i : Fin k ↦ w (Fin.castAdd m i)) (x ∘ f) else 0) •
          Cslib.Quantum.ket (patchConfig g (zeroPad (m := m) x) w)) =
      ∑ w ∈ S, (U : Matrix _ _ ℂ) (fun i : Fin k ↦ w (Fin.castAdd m i)) (x ∘ f) •
        Cslib.Quantum.ket (patchConfig g (zeroPad (m := m) x) w) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw0 : ∀ j : Fin m, w (Fin.natAdd k j) = 0 := (Finset.mem_filter.mp hw).2
      rw [ite_eq_left_of_eq_true _ _ (eq_true hw0)]
    · intro w _ hnot
      have hnf : ¬ ∀ j : Fin m, w (Fin.natAdd k j) = 0 := fun h ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnf), zero_smul]
  rw [hfilt, embedState_sum]
  symm
  refine Finset.sum_bij (fun u _ ↦ zeroPad (m := m) u) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ zeroPad_natAdd u j⟩
  · intro u₁ _ u₂ _ h
    ext i
    have hi := congrFun h (Fin.castAdd m i)
    simpa only [zeroPad_castAdd] using hi
  · intro w hw
    have hw0 : ∀ j : Fin m, w (Fin.natAdd k j) = 0 := (Finset.mem_filter.mp hw).2
    refine ⟨fun i : Fin k ↦ w (Fin.castAdd m i), Finset.mem_univ _, ?_⟩
    ext i
    by_cases hi : i.1 < k
    · simp only [zeroPad_apply, hi, ↓reduceDIte]
      rfl
    · simp only [zeroPad_apply, hi, ↓reduceDIte]
      have h0 := hw0 ⟨i.1 - k, by omega⟩
      have heq : Fin.natAdd k (⟨i.1 - k, by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
      rw [heq] at h0; exact h0.symm
  · intro u _
    rw [embedState_smul, embedState_ket]
    have harg : (fun i : Fin k ↦ zeroPad (m := m) u (Fin.castAdd m i)) = u :=
      funext fun i ↦ zeroPad_castAdd u i
    have hpatch : patchConfig g (zeroPad (m := m) x) (zeroPad (m := m) u) =
        zeroPad (m := m) (patchConfig f x u) := by
      ext i
      by_cases hi : i.1 < n
      · simp only [zeroPad_apply, hi, ↓reduceDIte]
        by_cases hm : ∃ j : Fin k, f j = ⟨i.1, hi⟩
        · rcases hm with ⟨j, hj⟩
          have hgj : g (Fin.castAdd m j) = i := Fin.ext (by
            dsimp only [g]; rw [embedDataWithAncilla_apply]
            simp only [Fin.val_castAdd, j.2, ↓reduceDIte, Fin.eta]
            exact congrArg Fin.val hj)
          have h1 : patchConfig g (zeroPad (m := m) x) (zeroPad (m := m) u) i =
              zeroPad (m := m) u (Fin.castAdd m j) := by
            rw [← hgj, patchConfig_apply_mem]
          rw [h1, zeroPad_castAdd, ← hj, patchConfig_apply_mem]
        · have hnotg : i ∉ Set.range g := by
            rintro ⟨r, hr⟩
            dsimp only [g] at hr; rw [embedDataWithAncilla_apply] at hr
            have hv := congrArg Fin.val hr
            by_cases hrk : r.1 < k
            · simp only [hrk, ↓reduceDIte] at hv
              exact hm ⟨⟨r.1, hrk⟩, Fin.ext hv⟩
            · simp only [hrk, ↓reduceDIte] at hv; omega
          rw [patchConfig_of_not_mem g _ _ hnotg, zeroPad_apply,
            patchConfig_of_not_mem f x u hm]
          simp only [hi, ↓reduceDIte]
      · have hgj : g (Fin.natAdd k ⟨i.1 - n, by omega⟩) = i := Fin.ext (by
          dsimp only [g]; rw [embedDataWithAncilla_apply]
          have hnk : ¬ (k + (i.1 - n) < k) := by omega
          simp only [Fin.val_natAdd, hnk, ↓reduceDIte]; omega)
        have h1 := patchConfig_apply_mem g (zeroPad (m := m) x) (zeroPad (m := m) u)
          (Fin.natAdd k ⟨i.1 - n, by omega⟩)
        rw [hgj] at h1
        rw [h1, zeroPad_natAdd, zeroPad_apply]
        simp only [hi, ↓reduceDIte]
    rw [harg, hpatch]

theorem implementsUnitaryOnData_single {d n m : ℕ} [NeZero d]
    (w : Fin n) (u : Matrix.unitaryGroup (ZMod d) ℂ) :
    ImplementsUnitaryOnData
      (QuditCircuit.ofGate (QuditGate.single (⟨w.1, by omega⟩ : Fin (n + m)) u))
      (placeSingle w u) := by
  apply implementsUnitaryOnData_of_ket
  intro x
  rw [QuditCircuit.eval_ofGate, QuditGate.eval_single, unitaryEquiv_placeSingle_ket,
    unitaryEquiv_placeSingle_ket, embedState_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [embedState_smul, embedState_ket, zeroPad_apply]
  simp only [w.2, ↓reduceDIte]
  congr 2
  ext i
  by_cases hi : i.1 < n
  · by_cases hiw : i = ⟨w.1, by omega⟩
    · rw [hiw]; simp [zeroPad_apply, w.2]
    · have hne : (⟨i.1, hi⟩ : Fin n) ≠ w := fun h ↦
        hiw (Fin.ext (by simpa using congrArg Fin.val h))
      simp [Function.update_of_ne hiw, Function.update_of_ne hne, zeroPad_apply, hi]
  · have hiw : i ≠ ⟨w.1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only at hv; have := w.2; omega
    simp [Function.update_of_ne hiw, zeroPad_apply, hi]

/-! ### 2. Bitwise Multi-Givens Single-Qudit Splitting Stages (Algorithms 2–3) -/

/-- Index `r < d` is the left member of a `2^b`-strided pair `{r, r + 2^b}` in `{0, ..., d-1}`. -/
def isBitLeft (d b r : ℕ) : Prop := r + 2 ^ b < d ∧ (r / 2 ^ b) % 2 = 0

/-- Index `r < d` is the right member of a `2^b`-strided pair `{r - 2^b, r}` in `{0, ..., d-1}`. -/
def isBitRight (d b r : ℕ) : Prop := 2 ^ b ≤ r ∧ r < d ∧ (r / 2 ^ b) % 2 = 1

instance (d b r : ℕ) : Decidable (isBitLeft d b r) :=
  inferInstanceAs (Decidable (r + 2 ^ b < d ∧ (r / 2 ^ b) % 2 = 0))

instance (d b r : ℕ) : Decidable (isBitRight d b r) :=
  inferInstanceAs (Decidable (2 ^ b ≤ r ∧ r < d ∧ (r / 2 ^ b) % 2 = 1))

private theorem isBitRight_add_of_left {d b r : ℕ} (h : isBitLeft d b r) :
    isBitRight d b (r + 2 ^ b) := by
  refine ⟨Nat.le_add_left _ _, h.1, ?_⟩
  rw [Nat.add_div_right _ (Nat.two_pow_pos b)]
  have := h.2
  omega

private theorem isBitLeft_sub_of_right {d b r : ℕ} (h : isBitRight d b r) :
    isBitLeft d b (r - 2 ^ b) := by
  refine ⟨by have := h.1; have := h.2.1; omega, ?_⟩
  have h1 : (r - 2 ^ b) + 2 ^ b = r := Nat.sub_add_cancel h.1
  have h2 : ((r - 2 ^ b) + 2 ^ b) / 2 ^ b = (r - 2 ^ b) / 2 ^ b + 1 :=
    Nat.add_div_right (r - 2 ^ b) (Nat.two_pow_pos b)
  rw [h1] at h2
  have h3 := h.2.2
  omega

private theorem not_isBitRight_of_left {d b r : ℕ} (h : isBitLeft d b r) :
    ¬ isBitRight d b r := by
  intro hr; exact absurd h.2 (by have := hr.2.2; omega)

/-- Single-qudit diagonal phase gate `S_b` applying `-i = e^{-i π/2}` on right-paired basis states
and `1` elsewhere. -/
noncomputable def stagePhaseGate (d b : ℕ) [NeZero d] : Matrix.unitaryGroup (ZMod d) ℂ :=
  diagUnitary fun x : ZMod d ↦ if isBitRight d b x.val then -Real.pi / 2 else 0

/-- Single-qudit parallel two-level Hadamard gate `H_b` acting as `(1/√2)[[1,1],[1,-1]]` on every
disjoint pair `{r, r + 2^b}` with `isBitLeft d b r`, and as the identity on unpaired levels. -/
noncomputable def stageHadamardGate (d b : ℕ) [NeZero d] : Matrix.unitaryGroup (ZMod d) ℂ :=
  ⟨Matrix.of fun y x : ZMod d ↦
    if isBitLeft d b x.val then
      if y.val = x.val ∨ y.val = x.val + 2 ^ b then ((Real.sqrt 2 : ℂ)⁻¹) else 0
    else if isBitRight d b x.val then
      if y.val = x.val - 2 ^ b then ((Real.sqrt 2 : ℂ)⁻¹)
      else if y.val = x.val then -((Real.sqrt 2 : ℂ)⁻¹) else 0
    else if y = x then 1 else 0, by
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hconj : starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    have hval_eq : ∀ u v : ZMod d, u.val = v.val ↔ u = v := fun u v ↦
      ⟨fun h ↦ by rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, h],
        fun h ↦ by rw [h]⟩
    let M : ZMod d → ZMod d → ℂ := fun y x ↦
      if isBitLeft d b x.val then
        if y.val = x.val ∨ y.val = x.val + 2 ^ b then ((Real.sqrt 2 : ℂ)⁻¹) else 0
      else if isBitRight d b x.val then
        if y.val = x.val - 2 ^ b then ((Real.sqrt 2 : ℂ)⁻¹)
        else if y.val = x.val then -((Real.sqrt 2 : ℂ)⁻¹) else 0
      else if y = x then 1 else 0
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply,
      RCLike.star_def]
    change (∑ z : ZMod d, M y z * starRingEnd ℂ (M x z)) = if y = x then 1 else 0
    by_cases hxL : isBitLeft d b x.val
    · have hxNR : ¬ isBitRight d b x.val := not_isBitRight_of_left hxL
      let x' : ZMod d := ((x.val + 2 ^ b : ℕ) : ZMod d)
      have hx'val : x'.val = x.val + 2 ^ b := ZMod.val_natCast_of_lt hxL.1
      have hx'R : isBitRight d b x'.val := hx'val ▸ isBitRight_add_of_left hxL
      have hx'NL : ¬ isBitLeft d b x'.val := fun h ↦ not_isBitRight_of_left h hx'R
      have hxne : x ≠ x' := fun h ↦ by
        have := congrArg ZMod.val h; rw [hx'val] at this; have := Nat.two_pow_pos b; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({x, x'} : Finset (ZMod d)))]
      · rw [Finset.sum_pair hxne]
        have hMx_x : M x x = (Real.sqrt 2 : ℂ)⁻¹ := by simp [M, hxL]
        have hMx_x' : M x x' = (Real.sqrt 2 : ℂ)⁻¹ := by
          dsimp only [M]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hx'NL),
            ite_eq_left_of_eq_true _ _ (eq_true hx'R), hx'val, Nat.add_sub_cancel]
          simp
        rw [hMx_x, hMx_x', hconj]
        by_cases hyx : y = x
        · rw [hyx, hMx_x, hMx_x']
          simp only [↓reduceIte, hsq]; ring
        · by_cases hyx' : y = x'
          · have hMy_x : M x' x = (Real.sqrt 2 : ℂ)⁻¹ := by simp [M, hxL, hx'val]
            have hne_xx' : x'.val ≠ x'.val - 2 ^ b := by
              rw [hx'val, Nat.add_sub_cancel]; have := Nat.two_pow_pos b; omega
            have hMy_x' : M x' x' = -(Real.sqrt 2 : ℂ)⁻¹ := by
              dsimp only [M]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hx'NL),
                ite_eq_left_of_eq_true _ _ (eq_true hx'R),
                ite_eq_right_of_eq_false _ _ (eq_false hne_xx')]
              simp
            rw [hyx', hMy_x, hMy_x']
            simp only [hxne.symm, ↓reduceIte]; ring
          · have hv1 : y.val ≠ x.val := fun h ↦ hyx ((hval_eq y x).mp h)
            have hv2 : y.val ≠ x.val + 2 ^ b := fun h ↦
              hyx' ((hval_eq y x').mp (h.trans hx'val.symm))
            have hMy_x : M y x = 0 := by simp [M, hxL, hv1, hv2]
            have hMy_x' : M y x' = 0 := by
              dsimp only [M]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hx'NL),
                ite_eq_left_of_eq_true _ _ (eq_true hx'R), hx'val, Nat.add_sub_cancel]
              simp [hv1, hv2]
            rw [hMy_x, hMy_x']
            simp [hyx]
      · intro z _ hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have hzvx : x.val ≠ z.val := fun h ↦ hz.1 ((hval_eq z x).mp h.symm)
        have hzvx' : z.val ≠ x.val + 2 ^ b := fun h ↦ hz.2 ((hval_eq z x').mp (h.trans hx'val.symm))
        have hMx_z : M x z = 0 := by
          by_cases hzL : isBitLeft d b z.val
          · have hne2 : x.val ≠ z.val + 2 ^ b := fun h ↦ hxNR (h ▸ isBitRight_add_of_left hzL)
            simp [M, hzL, hzvx, hne2]
          · by_cases hzR : isBitRight d b z.val
            · have hne1 : x.val ≠ z.val - 2 ^ b := fun h ↦ hzvx' (by have := hzR.1; omega)
              simp [M, hzL, hzR, hne1, hzvx]
            · simp [M, hzL, hzR, Ne.symm hz.1]
        rw [hMx_z, map_zero, mul_zero]
    · by_cases hxR : isBitRight d b x.val
      · let x' : ZMod d := ((x.val - 2 ^ b : ℕ) : ZMod d)
        have hx'lt : x.val - 2 ^ b < d := lt_of_le_of_lt (Nat.sub_le _ _) hxR.2.1
        have hx'val : x'.val = x.val - 2 ^ b := ZMod.val_natCast_of_lt hx'lt
        have hx'L : isBitLeft d b x'.val := hx'val ▸ isBitLeft_sub_of_right hxR
        have hxne : x ≠ x' := fun h ↦ by
          have := congrArg ZMod.val h; rw [hx'val] at this; have := hxR.1
          have := Nat.two_pow_pos b; omega
        have hsub_add : x.val - 2 ^ b + 2 ^ b = x.val := Nat.sub_add_cancel hxR.1
        have hne_sub : x.val ≠ x.val - 2 ^ b := by
          have := hxR.1; have := Nat.two_pow_pos b; omega
        rw [← Finset.sum_subset (Finset.subset_univ ({x, x'} : Finset (ZMod d)))]
        · rw [Finset.sum_pair hxne]
          have hMx_x : M x x = -(Real.sqrt 2 : ℂ)⁻¹ := by simp [M, hxL, hxR, hne_sub]
          have hMx_x' : M x x' = (Real.sqrt 2 : ℂ)⁻¹ := by
            dsimp only [M]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hx'L), hx'val, hsub_add]
            simp
          rw [hMx_x, hMx_x', map_neg, hconj]
          by_cases hyx : y = x
          · rw [hyx, hMx_x, hMx_x']
            simp only [↓reduceIte, neg_mul, mul_neg, neg_neg, hsq]; ring
          · by_cases hyx' : y = x'
            · have hMy_x : M x' x = (Real.sqrt 2 : ℂ)⁻¹ := by simp [M, hxL, hxR, hx'val]
              have hMy_x' : M x' x' = (Real.sqrt 2 : ℂ)⁻¹ := by
                dsimp only [M]; rw [ite_eq_left_of_eq_true _ _ (eq_true hx'L)]; simp
              rw [hyx', hMy_x, hMy_x']
              simp only [hxne.symm, ↓reduceIte]; ring
            · have hv1 : y.val ≠ x.val := fun h ↦ hyx ((hval_eq y x).mp h)
              have hv2 : y.val ≠ x.val - 2 ^ b := fun h ↦
                hyx' ((hval_eq y x').mp (h.trans hx'val.symm))
              have hMy_x : M y x = 0 := by simp [M, hxL, hxR, hv1, hv2]
              have hMy_x' : M y x' = 0 := by
                dsimp only [M]
                rw [ite_eq_left_of_eq_true _ _ (eq_true hx'L), hx'val, hsub_add]
                simp [hv1, hv2]
              rw [hMy_x, hMy_x']
              simp [hyx]
        · intro z _ hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          have hzvx : x.val ≠ z.val := fun h ↦ hz.1 ((hval_eq z x).mp h.symm)
          have hzvx' : z.val ≠ x.val - 2 ^ b := fun h ↦
            hz.2 ((hval_eq z x').mp (h.trans hx'val.symm))
          have hMx_z : M x z = 0 := by
            by_cases hzL : isBitLeft d b z.val
            · have hne2 : x.val ≠ z.val + 2 ^ b := fun h ↦ hzvx' (by omega)
              simp [M, hzL, hzvx, hne2]
            · by_cases hzR : isBitRight d b z.val
              · have hne1 : x.val ≠ z.val - 2 ^ b := fun h ↦
                  hxL (h ▸ isBitLeft_sub_of_right hzR)
                simp [M, hzL, hzR, hne1, hzvx]
              · simp [M, hzL, hzR, Ne.symm hz.1]
          rw [hMx_z, map_zero, mul_zero]
      · rw [← Finset.sum_subset (Finset.subset_univ ({x} : Finset (ZMod d)))]
        · rw [Finset.sum_singleton]
          simp [M, hxL, hxR]
        · intro z _ hz
          have hzx : z ≠ x := Finset.mem_singleton.not.mp hz
          have hzvx : x.val ≠ z.val := fun h ↦ hzx ((hval_eq z x).mp h.symm)
          have hMx_z : M x z = 0 := by
            by_cases hzL : isBitLeft d b z.val
            · have hne2 : x.val ≠ z.val + 2 ^ b := fun h ↦ hxR (h ▸ isBitRight_add_of_left hzL)
              simp [M, hzL, hzvx, hne2]
            · by_cases hzR : isBitRight d b z.val
              · have hne1 : x.val ≠ z.val - 2 ^ b := fun h ↦
                  hxL (h ▸ isBitLeft_sub_of_right hzR)
                simp [M, hzL, hzR, hne1, hzvx]
              · simp [M, hzL, hzR, hzx.symm]
          rw [hMx_z, map_zero, mul_zero]⟩

theorem stageHadamardGate_apply {d b : ℕ} [NeZero d] (y x : ZMod d) :
    (stageHadamardGate d b : Matrix _ _ ℂ) y x =
      if isBitLeft d b x.val then
        if y.val = x.val ∨ y.val = x.val + 2 ^ b then ((Real.sqrt 2 : ℂ)⁻¹) else 0
      else if isBitRight d b x.val then
        if y.val = x.val - 2 ^ b then ((Real.sqrt 2 : ℂ)⁻¹)
        else if y.val = x.val then -((Real.sqrt 2 : ℂ)⁻¹) else 0
      else if y = x then 1 else 0 := by
  simp only [stageHadamardGate, Matrix.of_apply]

/-- Diagonal phase-angle function `θ_b` for splitting stage `b`: applies `+θ r` on left-paired
index `r`, `-θ r` on its right partner `r + 2^b`, and `0` on unpaired indices. -/
def stageDiagAngle (d b : ℕ) (θ : ℕ → ℝ) (x : ZMod d) : ℝ :=
  if isBitLeft d b x.val then θ x.val
  else if isBitRight d b x.val then -θ (x.val - 2 ^ b)
  else 0

private theorem unitaryEquiv_stageHadamard_left {d b : ℕ} [NeZero d] (r : ZMod d)
    (hr : isBitLeft d b r.val) :
    Cslib.Quantum.unitaryEquiv (stageHadamardGate d b) (Cslib.Quantum.ket r) =
      ((Real.sqrt 2 : ℂ)⁻¹) • Cslib.Quantum.ket r +
      ((Real.sqrt 2 : ℂ)⁻¹) • Cslib.Quantum.ket ((r.val + 2 ^ b : ℕ) : ZMod d) := by
  let r' : ZMod d := ((r.val + 2 ^ b : ℕ) : ZMod d)
  have hr'val : r'.val = r.val + 2 ^ b := ZMod.val_natCast_of_lt hr.1
  have hval_eq : ∀ u v : ZMod d, u.val = v.val ↔ u = v := fun u v ↦
    ⟨fun h ↦ by rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, h],
      fun h ↦ by rw [h]⟩
  have hne : r ≠ r' := fun h ↦ by
    have := congrArg ZMod.val h; rw [hr'val] at this; have := Nat.two_pow_pos b; omega
  ext y
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    stageHadamardGate_apply, hr, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  change (if y.val = r.val ∨ y.val = r.val + 2 ^ b then (Real.sqrt 2 : ℂ)⁻¹ else 0) =
    (if y = r then (Real.sqrt 2 : ℂ)⁻¹ else 0) + (if y = r' then (Real.sqrt 2 : ℂ)⁻¹ else 0)
  by_cases hy1 : y = r
  · rw [hy1]
    simp [hne]
  · by_cases hy2 : y = r'
    · rw [hy2]
      simp [hr'val, hne.symm]
    · have hv1 : y.val ≠ r.val := fun h ↦ hy1 ((hval_eq y r).mp h)
      have hv2 : y.val ≠ r.val + 2 ^ b := fun h ↦ hy2 ((hval_eq y r').mp (h.trans hr'val.symm))
      simp [hv1, hv2, hy1, hy2]

private theorem unitaryEquiv_stageHadamard_right {d b : ℕ} [NeZero d] (r : ZMod d)
    (hr : isBitLeft d b r.val) :
    Cslib.Quantum.unitaryEquiv (stageHadamardGate d b)
        (Cslib.Quantum.ket ((r.val + 2 ^ b : ℕ) : ZMod d)) =
      ((Real.sqrt 2 : ℂ)⁻¹) • Cslib.Quantum.ket r -
      ((Real.sqrt 2 : ℂ)⁻¹) • Cslib.Quantum.ket ((r.val + 2 ^ b : ℕ) : ZMod d) := by
  let r' : ZMod d := ((r.val + 2 ^ b : ℕ) : ZMod d)
  have hr'val : r'.val = r.val + 2 ^ b := ZMod.val_natCast_of_lt hr.1
  have hr'R : isBitRight d b r'.val := hr'val ▸ isBitRight_add_of_left hr
  have hr'NL : ¬ isBitLeft d b r'.val := fun h ↦ not_isBitRight_of_left h hr'R
  have hval_eq : ∀ u v : ZMod d, u.val = v.val ↔ u = v := fun u v ↦
    ⟨fun h ↦ by rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, h],
      fun h ↦ by rw [h]⟩
  have hne : r ≠ r' := fun h ↦ by
    have := congrArg ZMod.val h; rw [hr'val] at this; have := Nat.two_pow_pos b; omega
  ext y
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    stageHadamardGate_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  change (if isBitLeft d b r'.val then _ else if isBitRight d b r'.val then
      if y.val = r'.val - 2 ^ b then (Real.sqrt 2 : ℂ)⁻¹
      else if y.val = r'.val then -(Real.sqrt 2 : ℂ)⁻¹ else 0
    else _) =
    (if y = r then (Real.sqrt 2 : ℂ)⁻¹ else 0) -
    (if y = r' then (Real.sqrt 2 : ℂ)⁻¹ else 0)
  rw [ite_eq_right_of_eq_false _ _ (eq_false hr'NL),
    ite_eq_left_of_eq_true _ _ (eq_true hr'R), hr'val, Nat.add_sub_cancel]
  by_cases hy1 : y = r
  · rw [hy1]; simp [hne]
  · by_cases hy2 : y = r'
    · rw [hy2, hr'val]; simp [hne.symm]
    · have hv1 : y.val ≠ r.val := fun h ↦ hy1 ((hval_eq y r).mp h)
      have hv2 : y.val ≠ r.val + 2 ^ b := fun h ↦ hy2 ((hval_eq y r').mp (h.trans hr'val.symm))
      simp [hv1, hv2, hy1, hy2]

private theorem unitaryEquiv_stageHadamard_unpaired {d b : ℕ} [NeZero d] (r : ZMod d)
    (hNL : ¬ isBitLeft d b r.val) (hNR : ¬ isBitRight d b r.val) :
    Cslib.Quantum.unitaryEquiv (stageHadamardGate d b) (Cslib.Quantum.ket r) =
      Cslib.Quantum.ket r := by
  ext y
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    stageHadamardGate_apply, hNL, hNR]

/-- **Core multi-Givens splitting identity**: for every left-paired level `r`, the 5-gate sequence
`S_b · H_b · D_b(θ) · H_b · S_b⁻¹` rotates `|r⟩` into `cos(θ r)|r⟩ + sin(θ r)|r + 2^b⟩`. -/
theorem stageGivens_ket_left {d b : ℕ} [NeZero d] (θ : ℕ → ℝ) (r : ZMod d)
    (hr : isBitLeft d b r.val) :
    Cslib.Quantum.unitaryEquiv
        (stagePhaseGate d b * stageHadamardGate d b * diagUnitary (stageDiagAngle d b θ) *
          stageHadamardGate d b * (stagePhaseGate d b)⁻¹)
        (Cslib.Quantum.ket r) =
      (Real.cos (θ r.val) : ℂ) • Cslib.Quantum.ket r +
      (Real.sin (θ r.val) : ℂ) • Cslib.Quantum.ket ((r.val + 2 ^ b : ℕ) : ZMod d) := by
  let r' : ZMod d := ((r.val + 2 ^ b : ℕ) : ZMod d)
  have hr'val : r'.val = r.val + 2 ^ b := ZMod.val_natCast_of_lt hr.1
  have hrNR : ¬ isBitRight d b r.val := not_isBitRight_of_left hr
  have hr'R : isBitRight d b r'.val := hr'val ▸ isBitRight_add_of_left hr
  have hr'NL : ¬ isBitLeft d b r'.val := fun h ↦ not_isBitRight_of_left h hr'R
  have hSinv_eq : (stagePhaseGate d b)⁻¹ =
      diagUnitary (-fun x : ZMod d ↦ if isBitRight d b x.val then -Real.pi / 2 else 0) := by
    simp only [stagePhaseGate, diagUnitary_inv]
  have hSinv_r : Cslib.Quantum.unitaryEquiv (stagePhaseGate d b)⁻¹ (Cslib.Quantum.ket r) =
      Cslib.Quantum.ket r := by
    rw [hSinv_eq, unitaryEquiv_diagUnitary_ket]
    simp [hrNR]
  have hD_r : Cslib.Quantum.unitaryEquiv (diagUnitary (stageDiagAngle d b θ))
      (Cslib.Quantum.ket r) = Complex.exp (Complex.I * (θ r.val : ℂ)) • Cslib.Quantum.ket r := by
    rw [unitaryEquiv_diagUnitary_ket]; simp [stageDiagAngle, hr]
  have hD_r' : Cslib.Quantum.unitaryEquiv (diagUnitary (stageDiagAngle d b θ))
      (Cslib.Quantum.ket ((r.val + 2 ^ b : ℕ) : ZMod d)) =
      Complex.exp (Complex.I * (-(θ r.val : ℂ))) •
        Cslib.Quantum.ket ((r.val + 2 ^ b : ℕ) : ZMod d) := by
    rw [unitaryEquiv_diagUnitary_ket]
    have hst : stageDiagAngle d b θ ((r.val + 2 ^ b : ℕ) : ZMod d) = -θ r.val := by
      unfold stageDiagAngle
      change (if isBitLeft d b r'.val then _ else if isBitRight d b r'.val then _ else _) = _
      rw [ite_eq_right_of_eq_false _ _ (eq_false hr'NL),
        ite_eq_left_of_eq_true _ _ (eq_true hr'R), hr'val, Nat.add_sub_cancel]
    rw [hst]; simp
  have hS_r : Cslib.Quantum.unitaryEquiv (stagePhaseGate d b) (Cslib.Quantum.ket r) =
      Cslib.Quantum.ket r := by
    rw [stagePhaseGate, unitaryEquiv_diagUnitary_ket]; simp [hrNR]
  have hS_r' : Cslib.Quantum.unitaryEquiv (stagePhaseGate d b)
      (Cslib.Quantum.ket ((r.val + 2 ^ b : ℕ) : ZMod d)) =
      (-Complex.I) • Cslib.Quantum.ket ((r.val + 2 ^ b : ℕ) : ZMod d) := by
    rw [stagePhaseGate, unitaryEquiv_diagUnitary_ket]
    have hr'R' : isBitRight d b (((r.val + 2 ^ b : ℕ) : ZMod d)).val := hr'R
    rw [ite_eq_left_of_eq_true _ _ (eq_true hr'R')]
    have hexp : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      rw [show Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) by
        push_cast; ring]
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [hexp]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hmul1 : (Real.sqrt 2 : ℂ)⁻¹ *
      (Complex.exp (Complex.I * (θ r.val : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹) =
      Complex.exp ((θ r.val : ℂ) * Complex.I) * (2 : ℂ)⁻¹ := by
    calc (Real.sqrt 2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (θ r.val : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹)
        = Complex.exp (Complex.I * (θ r.val : ℂ)) *
            ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = Complex.exp ((θ r.val : ℂ) * Complex.I) * (2 : ℂ)⁻¹ := by rw [hsq, mul_comm Complex.I]
  have hmul2 : (Real.sqrt 2 : ℂ)⁻¹ *
      (Complex.exp (Complex.I * -(θ r.val : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹) =
      Complex.exp (-(θ r.val : ℂ) * Complex.I) * (2 : ℂ)⁻¹ := by
    calc (Real.sqrt 2 : ℂ)⁻¹ * (Complex.exp (Complex.I * -(θ r.val : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹)
        = Complex.exp (Complex.I * -(θ r.val : ℂ)) *
            ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = Complex.exp (-(θ r.val : ℂ) * Complex.I) * (2 : ℂ)⁻¹ := by
            rw [hsq]; congr 2; ring
  have hcos : ((Real.sqrt 2 : ℂ)⁻¹ *
      (Complex.exp (Complex.I * (θ r.val : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹) +
      (Real.sqrt 2 : ℂ)⁻¹ * (Complex.exp (Complex.I * -(θ r.val : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹)) =
      (Real.cos (θ r.val) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, hmul1, hmul2]; ring
  have hsin : (-Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ *
      (Complex.exp (Complex.I * (θ r.val : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹) -
      (Real.sqrt 2 : ℂ)⁻¹ * (Complex.exp (Complex.I * -(θ r.val : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹)) =
      (Real.sin (θ r.val) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, hmul1, hmul2]
    ring
  simp only [Cslib.Quantum.unitaryEquiv_mul]
  rw [hSinv_r, unitaryEquiv_stageHadamard_left r hr, map_add, map_smul, map_smul, hD_r, hD_r']
  simp only [map_add, map_smul]
  rw [unitaryEquiv_stageHadamard_left r hr, unitaryEquiv_stageHadamard_right r hr]
  simp only [map_add, map_sub, map_smul, hS_r, hS_r', smul_add, smul_sub, smul_smul]
  ext y
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← hcos, ← hsin]
  ring

/-- On any unpaired basis level `r`, the multi-Givens stage fixes `|r⟩`. -/
theorem stageGivens_ket_unpaired {d b : ℕ} [NeZero d] (θ : ℕ → ℝ) (r : ZMod d)
    (hNL : ¬ isBitLeft d b r.val) (hNR : ¬ isBitRight d b r.val) :
    Cslib.Quantum.unitaryEquiv
        (stagePhaseGate d b * stageHadamardGate d b * diagUnitary (stageDiagAngle d b θ) *
          stageHadamardGate d b * (stagePhaseGate d b)⁻¹)
        (Cslib.Quantum.ket r) = Cslib.Quantum.ket r := by
  have hSinv_eq : (stagePhaseGate d b)⁻¹ =
      diagUnitary (-fun x : ZMod d ↦ if isBitRight d b x.val then -Real.pi / 2 else 0) := by
    simp only [stagePhaseGate, diagUnitary_inv]
  have hSinv_r : Cslib.Quantum.unitaryEquiv (stagePhaseGate d b)⁻¹ (Cslib.Quantum.ket r) =
      Cslib.Quantum.ket r := by
    rw [hSinv_eq, unitaryEquiv_diagUnitary_ket]; simp [hNR]
  have hD_r : Cslib.Quantum.unitaryEquiv (diagUnitary (stageDiagAngle d b θ))
      (Cslib.Quantum.ket r) = Cslib.Quantum.ket r := by
    rw [unitaryEquiv_diagUnitary_ket]; simp [stageDiagAngle, hNL, hNR]
  have hS_r : Cslib.Quantum.unitaryEquiv (stagePhaseGate d b) (Cslib.Quantum.ket r) =
      Cslib.Quantum.ket r := by
    rw [stagePhaseGate, unitaryEquiv_diagUnitary_ket]; simp [hNR]
  simp only [Cslib.Quantum.unitaryEquiv_mul, hSinv_r,
    unitaryEquiv_stageHadamard_unpaired r hNL hNR, hD_r, hS_r]

/-- Binary-tree block norm `√(∑_{r ≤ a < r + 2^w} v(a)^2)` on a nonnegative amplitude vector `v`. -/
noncomputable def blkNorm {d : ℕ} [NeZero d] (v : ZMod d → ℝ) (w r : ℕ) : ℝ :=
  Real.sqrt (∑ a : ZMod d, if r ≤ a.val ∧ a.val < r + 2 ^ w then (v a) ^ 2 else 0)

/-- Binary-tree splitting angle `arccos(blkNorm v w r / blkNorm v (w + 1) r)` (Algorithm 3). -/
noncomputable def splitAngle {d : ℕ} [NeZero d] (v : ZMod d → ℝ) (w r : ℕ) : ℝ :=
  if blkNorm v (w + 1) r = 0 then 0 else Real.arccos (blkNorm v w r / blkNorm v (w + 1) r)

theorem blkNorm_nonneg {d : ℕ} [NeZero d] (v : ZMod d → ℝ) (w r : ℕ) :
    0 ≤ blkNorm v w r :=
  Real.sqrt_nonneg _

theorem splitAngle_of_ne_zero {d : ℕ} [NeZero d] (v : ZMod d → ℝ) (w r : ℕ)
    (hne : blkNorm v (w + 1) r ≠ 0) :
    splitAngle v w r = Real.arccos (blkNorm v w r / blkNorm v (w + 1) r) := by
  simp only [splitAngle, hne, ↓reduceIte]

theorem blkNorm_sq {d : ℕ} [NeZero d] (v : ZMod d → ℝ) (w r : ℕ) :
    (blkNorm v w r) ^ 2 =
      ∑ a : ZMod d, if r ≤ a.val ∧ a.val < r + 2 ^ w then (v a) ^ 2 else 0 := by
  rw [blkNorm, Real.sq_sqrt]
  exact Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity

theorem blkNorm_sq_succ {d : ℕ} [NeZero d] (v : ZMod d → ℝ) (w r : ℕ) :
    (blkNorm v (w + 1) r) ^ 2 = (blkNorm v w r) ^ 2 + (blkNorm v w (r + 2 ^ w)) ^ 2 := by
  rw [blkNorm_sq, blkNorm_sq, blkNorm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hp : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by ring
  rw [hp]
  by_cases h1 : r ≤ a.val ∧ a.val < r + 2 ^ w
  · have h2 : ¬ (r + 2 ^ w ≤ a.val ∧ a.val < r + 2 ^ w + 2 ^ w) := by omega
    have h3 : r ≤ a.val ∧ a.val < r + (2 ^ w + 2 ^ w) := by omega
    simp [h1, h2, h3]
  · by_cases h2 : r + 2 ^ w ≤ a.val ∧ a.val < r + 2 ^ w + 2 ^ w
    · have h3 : r ≤ a.val ∧ a.val < r + (2 ^ w + 2 ^ w) := by omega
      simp [h2, h3]
    · have h3 : ¬ (r ≤ a.val ∧ a.val < r + (2 ^ w + 2 ^ w)) := by omega
      simp [h1, h2, h3]

theorem blkNorm_zero_eq {d : ℕ} [NeZero d] (v : ZMod d → ℝ) (hv : ∀ a, 0 ≤ v a) (a : ZMod d) :
    blkNorm v 0 a.val = v a := by
  rw [blkNorm]
  have hsum : (∑ x : ZMod d, if a.val ≤ x.val ∧ x.val < a.val + 2 ^ 0 then (v x) ^ 2 else 0) =
      (v a) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hrest : ∑ x ∈ Finset.univ.erase a,
        (if a.val ≤ x.val ∧ x.val < a.val + 2 ^ 0 then (v x) ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : x.val ≠ a.val := fun h ↦ (Finset.mem_erase.mp hx).1 (by
        rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val a, h])
      have hcond : ¬ (a.val ≤ x.val ∧ x.val < a.val + 2 ^ 0) := by rw [pow_zero]; omega
      simp only [hcond, ↓reduceIte]
    rw [hrest, add_zero]
    simp
  rw [hsum, Real.sqrt_sq (hv a)]

theorem blkNorm_top_eq {d : ℕ} [NeZero d] (v : ZMod d → ℝ) :
    blkNorm v (Nat.clog 2 d) 0 = Real.sqrt (∑ a : ZMod d, (v a) ^ 2) := by
  rw [blkNorm]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hle : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by omega : 1 < 2) d
  have hlt : a.val < d := a.val_lt
  have hlt2 : a.val < 0 + 2 ^ Nat.clog 2 d := by omega
  simp only [Nat.zero_le, hlt2, and_self, ↓reduceIte]

/-- One bitwise splitting step maps the `(w + 1)`-level binary-tree state to the `w`-level state. -/
theorem stageGivens_tree_step {d : ℕ} [NeZero d] (v : ZMod d → ℝ) (w : ℕ) :
    Cslib.Quantum.unitaryEquiv
        (stagePhaseGate d w * stageHadamardGate d w *
          diagUnitary (stageDiagAngle d w (splitAngle v w)) *
          stageHadamardGate d w * (stagePhaseGate d w)⁻¹)
        (∑ a : ZMod d,
          (if 2 ^ (w + 1) ∣ a.val then (blkNorm v (w + 1) a.val : ℂ) else 0) •
            Cslib.Quantum.ket a) =
      ∑ a : ZMod d,
        (if 2 ^ w ∣ a.val then (blkNorm v w a.val : ℂ) else 0) • Cslib.Quantum.ket a := by
  let G := stagePhaseGate d w * stageHadamardGate d w *
    diagUnitary (stageDiagAngle d w (splitAngle v w)) *
    stageHadamardGate d w * (stagePhaseGate d w)⁻¹
  have hstep : ∀ a : ZMod d, 2 ^ (w + 1) ∣ a.val →
      (blkNorm v (w + 1) a.val : ℂ) • Cslib.Quantum.unitaryEquiv G (Cslib.Quantum.ket a) =
      (blkNorm v w a.val : ℂ) • Cslib.Quantum.ket a +
      (if a.val + 2 ^ w < d then
        (blkNorm v w (a.val + 2 ^ w) : ℂ) • Cslib.Quantum.ket ((a.val + 2 ^ w : ℕ) : ZMod d)
      else 0) := by
    intro a hdiv
    rcases hdiv with ⟨q, hq⟩
    have heven : (a.val / 2 ^ w) % 2 = 0 := by
      have hdiv_w : a.val / 2 ^ w = 2 * q := by
        rw [hq, show 2 ^ (w + 1) * q = 2 ^ w * (2 * q) by ring,
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos w)]
      rw [hdiv_w]; omega
    by_cases hlt : a.val + 2 ^ w < d
    · have haL : isBitLeft d w a.val := ⟨hlt, heven⟩
      rw [stageGivens_ket_left (splitAngle v w) a haL]
      simp only [hlt, ↓reduceIte, smul_add, smul_smul]
      set C := blkNorm v (w + 1) a.val
      set A := blkNorm v w a.val
      set B' := blkNorm v w (a.val + 2 ^ w)
      have hC0 : 0 ≤ C := blkNorm_nonneg _ _ _
      have hA0 : 0 ≤ A := blkNorm_nonneg _ _ _
      have hB0 : 0 ≤ B' := blkNorm_nonneg _ _ _
      have hpyth : C ^ 2 = A ^ 2 + B' ^ 2 := blkNorm_sq_succ v w a.val
      by_cases hCz : C = 0
      · have hAz : A = 0 := by nlinarith
        have hBz : B' = 0 := by nlinarith
        simp [hCz, hAz, hBz]
      · have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCz)
        have hAleC : A ≤ C := by nlinarith
        have hdiv_le : A / C ≤ 1 := (div_le_one hCpos).mpr hAleC
        have hdiv_ge : -1 ≤ A / C := by have : 0 ≤ A / C := div_nonneg hA0 hC0; linarith
        have hcos : C * Real.cos (splitAngle v w a.val) = A := by
          unfold splitAngle
          change C * Real.cos (if C = 0 then 0 else Real.arccos (A / C)) = A
          simp only [hCz, ↓reduceIte]
          rw [Real.cos_arccos hdiv_ge hdiv_le, mul_div_cancel₀ A hCz]
        have hsin : C * Real.sin (splitAngle v w a.val) = B' := by
          unfold splitAngle
          change C * Real.sin (if C = 0 then 0 else Real.arccos (A / C)) = B'
          simp only [hCz, ↓reduceIte]
          rw [Real.sin_arccos]
          have h1 : 1 - (A / C) ^ 2 = (B' / C) ^ 2 := by
            field_simp [hCz]; linarith
          rw [h1, Real.sqrt_sq (div_nonneg hB0 hC0), mul_div_cancel₀ B' hCz]
        have hcosC : (C : ℂ) * (Real.cos (splitAngle v w a.val) : ℂ) = (A : ℂ) := by
          exact_mod_cast hcos
        have hsinC : (C : ℂ) * (Real.sin (splitAngle v w a.val) : ℂ) = (B' : ℂ) := by
          exact_mod_cast hsin
        rw [hcosC, hsinC]
    · have hNL : ¬ isBitLeft d w a.val := fun h ↦ hlt h.1
      have hNR : ¬ isBitRight d w a.val := fun h ↦ by have := h.2.2; omega
      rw [stageGivens_ket_unpaired (splitAngle v w) a hNL hNR]
      simp only [hlt, ↓reduceIte, add_zero]
      have hB0 : blkNorm v w (a.val + 2 ^ w) = 0 := by
        rw [blkNorm]
        have hsum0 : (∑ x : ZMod d,
            if a.val + 2 ^ w ≤ x.val ∧ x.val < a.val + 2 ^ w + 2 ^ w then (v x) ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            have hcond : ¬ (a.val + 2 ^ w ≤ x.val ∧ x.val < a.val + 2 ^ w + 2 ^ w) := by
              have := x.val_lt; omega
            simp only [hcond, ↓reduceIte]
        rw [hsum0, Real.sqrt_zero]
      have heq : blkNorm v (w + 1) a.val = blkNorm v w a.val := by
        have hsq := blkNorm_sq_succ v w a.val
        rw [hB0, zero_pow two_ne_zero, add_zero] at hsq
        have h1 := blkNorm_nonneg v (w + 1) a.val
        have h2 := blkNorm_nonneg v w a.val
        nlinarith
      rw [heq]
  rw [map_sum]
  have hrew : (∑ a : ZMod d,
        Cslib.Quantum.unitaryEquiv G
          ((if 2 ^ (w + 1) ∣ a.val then (blkNorm v (w + 1) a.val : ℂ) else 0) •
            Cslib.Quantum.ket a)) =
      (∑ a : ZMod d,
        (if 2 ^ (w + 1) ∣ a.val then (blkNorm v w a.val : ℂ) • Cslib.Quantum.ket a else 0)) +
      (∑ a : ZMod d,
        (if 2 ^ (w + 1) ∣ a.val ∧ a.val + 2 ^ w < d then
          (blkNorm v w (a.val + 2 ^ w) : ℂ) • Cslib.Quantum.ket ((a.val + 2 ^ w : ℕ) : ZMod d)
        else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hdiv : 2 ^ (w + 1) ∣ a.val
    · simp only [hdiv, ↓reduceIte, map_smul, hstep a hdiv, true_and]
    · simp [hdiv]
  rw [hrew]
  have hodd : (∑ a : ZMod d,
        if 2 ^ (w + 1) ∣ a.val ∧ a.val + 2 ^ w < d then
          (blkNorm v w (a.val + 2 ^ w) : ℂ) • Cslib.Quantum.ket ((a.val + 2 ^ w : ℕ) : ZMod d)
        else 0) =
      ∑ x : ZMod d,
        if 2 ^ w ∣ x.val ∧ ¬ (2 ^ (w + 1) ∣ x.val) then
          (blkNorm v w x.val : ℂ) • Cslib.Quantum.ket x
        else 0 := by
    let SL : Finset (ZMod d) := Finset.univ.filter fun a ↦ 2 ^ (w + 1) ∣ a.val ∧ a.val + 2 ^ w < d
    let SR : Finset (ZMod d) := Finset.univ.filter fun x ↦ 2 ^ w ∣ x.val ∧ ¬ (2 ^ (w + 1) ∣ x.val)
    have hL : (∑ a : ZMod d,
          if 2 ^ (w + 1) ∣ a.val ∧ a.val + 2 ^ w < d then
            (blkNorm v w (a.val + 2 ^ w) : ℂ) • Cslib.Quantum.ket ((a.val + 2 ^ w : ℕ) : ZMod d)
          else 0) =
        ∑ a ∈ SL, (blkNorm v w (a.val + 2 ^ w) : ℂ) •
          Cslib.Quantum.ket ((a.val + 2 ^ w : ℕ) : ZMod d) := by
      rw [← Finset.sum_subset (Finset.subset_univ SL)]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha' : 2 ^ (w + 1) ∣ a.val ∧ a.val + 2 ^ w < d := (Finset.mem_filter.mp ha).2
        rw [ite_eq_left_of_eq_true _ _ (eq_true ha')]
      · intro a _ hnot
        have hna : ¬ (2 ^ (w + 1) ∣ a.val ∧ a.val + 2 ^ w < d) := fun h ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hna)]
    have hR : (∑ x : ZMod d,
          if 2 ^ w ∣ x.val ∧ ¬ (2 ^ (w + 1) ∣ x.val) then
            (blkNorm v w x.val : ℂ) • Cslib.Quantum.ket x
          else 0) =
        ∑ x ∈ SR, (blkNorm v w x.val : ℂ) • Cslib.Quantum.ket x := by
      rw [← Finset.sum_subset (Finset.subset_univ SR)]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' : 2 ^ w ∣ x.val ∧ ¬ (2 ^ (w + 1) ∣ x.val) := (Finset.mem_filter.mp hx).2
        rw [ite_eq_left_of_eq_true _ _ (eq_true hx')]
      · intro x _ hnot
        have hnx : ¬ (2 ^ w ∣ x.val ∧ ¬ (2 ^ (w + 1) ∣ x.val)) := fun h ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnx)]
    rw [hL, hR]
    refine Finset.sum_bij (fun a _ ↦ ((a.val + 2 ^ w : ℕ) : ZMod d)) ?_ ?_ ?_ ?_
    · intro a ha
      rcases (Finset.mem_filter.mp ha).2 with ⟨⟨q, hq⟩, hlt⟩
      have hval : (((a.val + 2 ^ w : ℕ) : ZMod d)).val = a.val + 2 ^ w :=
        ZMod.val_natCast_of_lt hlt
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hval, hq]; exact ⟨2 * q + 1, by ring⟩
      · rw [hval, hq]; rintro ⟨q', hq'⟩
        have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
        have : 2 ^ w * (2 * q + 1) = 2 ^ w * (2 * q') := by
          calc 2 ^ w * (2 * q + 1) = 2 ^ (w + 1) * q + 2 ^ w := by ring
            _ = 2 ^ (w + 1) * q' := hq'
            _ = 2 ^ w * (2 * q') := by ring
        have := Nat.eq_of_mul_eq_mul_left hpos this
        omega
    · intro a₁ ha₁ a₂ ha₂ heq
      have hlt₁ := (Finset.mem_filter.mp ha₁).2.2
      have hlt₂ := (Finset.mem_filter.mp ha₂).2.2
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      have hva : a₁.val = a₂.val := by omega
      rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, hva]
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨⟨q, hq⟩, hndiv⟩
      have hqodd : q % 2 = 1 := by
        by_contra hev
        have hq0 : q % 2 = 0 := by omega
        refine hndiv ⟨q / 2, ?_⟩
        have h2q : 2 * (q / 2) = q := by omega
        calc x.val = 2 ^ w * q := hq
          _ = 2 ^ w * (2 * (q / 2)) := by rw [h2q]
          _ = 2 ^ (w + 1) * (q / 2) := by rw [pow_succ]; ring
      have hge : 2 ^ w ≤ x.val := by
        have hq1 : 1 ≤ q := by omega
        rw [hq]; exact Nat.le_mul_of_pos_right _ hq1
      let a : ZMod d := ((x.val - 2 ^ w : ℕ) : ZMod d)
      have halt : x.val - 2 ^ w < d := by have := x.val_lt; omega
      have haval : a.val = x.val - 2 ^ w := ZMod.val_natCast_of_lt halt
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [haval]
        let m := q / 2
        refine ⟨m, ?_⟩
        have hqeq : q = 2 * m + 1 := by dsimp [m]; omega
        have : x.val = 2 ^ (w + 1) * m + 2 ^ w := by
          calc x.val = 2 ^ w * q := hq
            _ = 2 ^ w * (2 * m + 1) := by rw [hqeq]
            _ = 2 ^ (w + 1) * m + 2 ^ w := by rw [pow_succ]; ring
        omega
      · rw [haval, Nat.sub_add_cancel hge]; exact x.val_lt
      · rw [haval, Nat.sub_add_cancel hge, ZMod.natCast_zmod_val]
    · intro a ha
      have hlt := (Finset.mem_filter.mp ha).2.2
      rw [ZMod.val_natCast_of_lt hlt]
  rw [hodd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h1 : 2 ^ (w + 1) ∣ x.val
  · have h2 : 2 ^ w ∣ x.val := dvd_trans (⟨2, by ring⟩ : 2 ^ w ∣ 2 ^ (w + 1)) h1
    simp [h1, h2]
  · by_cases h2 : 2 ^ w ∣ x.val
    · simp [h1, h2]
    · simp [h1, h2]

/-- Ordered product of the `B = Nat.clog 2 d` single-qudit splitting stages (`w = B - 1` down
to `0`) maps `‖v‖₂ |0⟩` to `∑ a, v(a) |a⟩` for every nonnegative vector `v : ZMod d → ℝ`. -/
theorem stageGivens_tree_prod {d : ℕ} [NeZero d] (v : ZMod d → ℝ) (hv : ∀ a, 0 ≤ v a) :
    let B := Nat.clog 2 d
    let stageU : ℕ → Matrix.unitaryGroup (ZMod d) ℂ := fun w ↦
      stagePhaseGate d w * stageHadamardGate d w *
        diagUnitary (stageDiagAngle d w (splitAngle v w)) *
        stageHadamardGate d w * (stagePhaseGate d w)⁻¹
    Cslib.Quantum.unitaryEquiv
        ((List.range B).foldl (fun acc b ↦ stageU (B - 1 - b) * acc) 1)
        ((Real.sqrt (∑ a : ZMod d, (v a) ^ 2) : ℂ) • Cslib.Quantum.ket (0 : ZMod d)) =
      ∑ a : ZMod d, (v a : ℂ) • Cslib.Quantum.ket a := by
  intro B stageU
  have hind : ∀ t ≤ B,
      Cslib.Quantum.unitaryEquiv
        ((List.range t).foldl (fun acc b ↦ stageU (B - 1 - b) * acc) 1)
        (∑ a : ZMod d,
          (if 2 ^ B ∣ a.val then (blkNorm v B a.val : ℂ) else 0) • Cslib.Quantum.ket a) =
      ∑ a : ZMod d,
        (if 2 ^ (B - t) ∣ a.val then (blkNorm v (B - t) a.val : ℂ) else 0) •
          Cslib.Quantum.ket a := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Cslib.Quantum.unitaryEquiv_mul, ih (by omega)]
      have hw : B - t = (B - 1 - t) + 1 := by omega
      have hw' : B - (t + 1) = B - 1 - t := by omega
      rw [hw, hw']
      exact stageGivens_tree_step v (B - 1 - t)
  have hfull := hind B le_rfl
  rw [Nat.sub_self, pow_zero] at hfull
  have hstart : (∑ a : ZMod d,
        (if 2 ^ B ∣ a.val then (blkNorm v B a.val : ℂ) else 0) • Cslib.Quantum.ket a) =
      (Real.sqrt (∑ a : ZMod d, (v a) ^ 2) : ℂ) • Cslib.Quantum.ket (0 : ZMod d) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod d))]
    have hrest : ∑ a ∈ Finset.univ.erase (0 : ZMod d),
        (if 2 ^ B ∣ a.val then (blkNorm v B a.val : ℂ) else 0) • Cslib.Quantum.ket a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha0 : 0 < a.val := Nat.pos_of_ne_zero (fun h ↦
        (Finset.mem_erase.mp ha).1 (by rw [← ZMod.natCast_zmod_val a, h]; simp))
      have hndiv : ¬ (2 ^ B ∣ a.val) := by
        intro hdiv
        have hle1 : 2 ^ B ≤ a.val := Nat.le_of_dvd ha0 hdiv
        have hle2 : d ≤ 2 ^ B := Nat.le_pow_clog (by omega : 1 < 2) d
        have hlt : a.val < d := a.val_lt
        omega
      simp [hndiv]
    rw [hrest, add_zero, ZMod.val_zero, blkNorm_top_eq]
    simp
  rw [hstart] at hfull
  rw [hfull]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [blkNorm_zero_eq v hv a]
  simp

end

end Papers.arxiv_2504_12710
