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

public import Papers.arxiv_2509_11322.DepthTwoSeparations
public import Papers.arxiv_2509_11322.MultiOutput

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Derivative Complexity Separations (`Corollary obs-pds1`, `Corollary obs-pds2`) & Witnesses

Formalizes `Corollary obs-pds1` (`multi-op.tex:145-148`) and `Corollary obs-pds2`
(`multi-op.tex:152-155`), together with unconditional non-degenerate joint-hypothesis non-vacuity
witnesses for all headline theorems.

## Main results

* `partial_derivatives_formula_separation`: `Corollary obs-pds1` (`multi-op.tex:145-148`).
* `partial_derivatives_planar_circuit_separation`: `Corollary obs-pds2` (`multi-op.tex:152-155`).
* `nonvacuity_totallyRegular_rat_three`, `nonvacuity_smallfields_p17`.
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial Matrix Finset

section PartialDerivatives

variable {F : Type*} [Field F]

/-! ### 1. Variable Specialization / Renaming and `Corollary obs-pds1`, `Corollary obs-pds2` -/

/-- Partial specialization of an arithmetic circuit: keeps variables with `mapVar x = some y` and
sets variables with `mapVar x = none` to the constant `0`, preserving size, fan-in-2, formula
structure, and planarity. -/
private lemma specialize_circuit_to_zero {ι₁ ι₂ : Type*}
    (Φ : ArithCircuit F ι₁) (mapVar : ι₁ → Option ι₂) :
    ∃ Φ' : ArithCircuit F ι₂,
      Φ'.size = Φ.size ∧
      (Φ.IsFanInTwo → Φ'.IsFanInTwo) ∧
      (Φ.IsFormula → Φ'.IsFormula) ∧
      (Φ.IsPlanar → Φ'.IsPlanar) ∧
      ∀ (v : Fin Φ.size) (hv : v.val < Φ'.size),
        Φ'.gatePoly ⟨v.val, hv⟩ =
          MvPolynomial.eval₂ C (fun x => Option.elim (mapVar x) 0 X)
            (Φ.gatePoly v) := by
  let Φ' : ArithCircuit F ι₂ :=
    { size := Φ.size
      gate := fun v =>
        match Φ.gate v with
        | .var x => match mapVar x with | some y => .var y | none => .const 0
        | .const c => .const c
        | .add => .add
        | .mul => .mul
      inEdges := Φ.inEdges
      wireWeight := Φ.wireWeight
      acyclic := Φ.acyclic
      input_inEdges_empty := fun v hv => by
        apply Φ.input_inEdges_empty v
        cases hgv : Φ.gate v with
        | var x => exact Or.inl ⟨x, rfl⟩
        | const c => exact Or.inr ⟨c, rfl⟩
        | add => simp [hgv] at hv
        | mul => simp [hgv] at hv }
  have hG : Φ'.underlyingGraph = Φ.underlyingGraph := by
    ext a b; simp [ArithCircuit.underlyingGraph_adj_iff, Φ']
  have hpoly : ∀ k (v : Fin Φ.size), v.val < k →
      Φ'.gatePoly v =
        MvPolynomial.eval₂ C (fun x => Option.elim (mapVar x) 0 X)
          (Φ.gatePoly v) := by
    intro k; induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv
      cases hgv : Φ.gate v with
      | var x =>
        rw [Φ.gatePoly_var hgv, MvPolynomial.eval₂_X]
        cases hm : mapVar x with
        | none =>
          have hg' : Φ'.gate v = .const 0 := by simp [Φ', hgv, hm]
          rw [Φ'.gatePoly_const hg', map_zero]; rfl
        | some y =>
          have hg' : Φ'.gate v = .var y := by simp [Φ', hgv, hm]
          exact Φ'.gatePoly_var hg'
      | const c =>
        rw [Φ.gatePoly_const hgv, MvPolynomial.eval₂_C]
        exact Φ'.gatePoly_const (by simp [Φ', hgv])
      | add =>
        have hg' : Φ'.gate v = .add := by simp [Φ', hgv]
        rw [Φ'.gatePoly_add hg', Φ.gatePoly_add hgv, MvPolynomial.eval₂_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hlt : u.val < k := by have := Fin.lt_def.mp (Φ.acyclic v u hu); omega
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ih u hlt]
      | mul =>
        have hg' : Φ'.gate v = .mul := by simp [Φ', hgv]
        rw [Φ'.gatePoly_mul hg', Φ.gatePoly_mul hgv, MvPolynomial.eval₂_prod]
        refine Finset.prod_congr rfl fun u hu => ?_
        have hlt : u.val < k := by have := Fin.lt_def.mp (Φ.acyclic v u hu); omega
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ih u hlt]
  refine ⟨Φ', rfl,
    fun h => (Φ'.isFanInTwo_iff).mpr ((Φ.isFanInTwo_iff).mp h),
    fun h => (Φ'.isFormula_iff).mpr (hG ▸ (Φ.isFormula_iff).mp h),
    fun h => (Φ'.isPlanar_iff).mpr (hG ▸ (Φ.isPlanar_iff).mp h),
    fun v _ => hpoly Φ.size v v.isLt⟩

/-- Evaluating `C` and `X ∘ g` on a multivariate polynomial equals `MvPolynomial.rename g`. -/
private lemma eval₂_C_X_eq_rename {ι₁ ι₂ : Type*} (g : ι₁ → ι₂) (p : MvPolynomial ι₁ F) :
    MvPolynomial.eval₂ C (fun x => X (g x)) p = MvPolynomial.rename g p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [MvPolynomial.eval₂_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, map_mul, hp, MvPolynomial.eval₂_X, MvPolynomial.rename_X]

/-- Embedding `bilinearForm A` (`2 * k` variables) into `Fin n` (for `2 * k ≤ n`), together with
its formula size bound and exact partial derivatives along the `y`-coordinates. -/
private lemma embed_bilinearForm_props {n k : ℕ} (hk : 2 * k ≤ n) (A : Matrix (Fin k) (Fin k) F) :
    let emb : Fin k ⊕ Fin k → Fin n := fun z =>
      match z with
      | .inl j => ⟨j.val, by omega⟩
      | .inr i => ⟨k + i.val, by omega⟩
    let f : MvPolynomial (Fin n) F := MvPolynomial.rename emb (bilinearForm A)
    formulaSize f ≤ formulaSize (bilinearForm A) ∧
    (∀ i : Fin k,
      MvPolynomial.eval₂ C (fun t : Fin n => if h : t.val < k then X ⟨t.val, h⟩ else 0)
        (MvPolynomial.pderiv ⟨k + i.val, by omega⟩ f) = linearTransform A i) := by
  classical
  intro emb f
  constructor
  · let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin k ⊕ Fin k),
      Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.Computes (bilinearForm A)}
    have hne : S.Nonempty := by
      obtain ⟨Φ, hfi, hF, hcomp⟩ := exists_formula_bilinearForm A
      exact ⟨Φ.size, Φ, rfl, hfi, hF, hcomp⟩
    obtain ⟨Φ, hsz, hfi, hF, hcomp⟩ := Nat.sInf_mem hne
    obtain ⟨o, ho⟩ := (Φ.computes_iff _).mp hcomp
    obtain ⟨Φ', hsz', hfi', hF', _, hpoly'⟩ := specialize_circuit_to_zero Φ (fun z => some (emb z))
    have hcomp' : Φ'.Computes f := (Φ'.computes_iff _).mpr ⟨⟨o.val, by omega⟩, by
      have h1 := hpoly' o (by omega)
      rw [ho] at h1
      dsimp only [Option.elim] at h1
      exact h1.trans (eval₂_C_X_eq_rename emb (bilinearForm A))⟩
    have hmem : Φ'.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin n),
        Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsFormula ∧ Ψ.Computes f} :=
      ⟨Φ', rfl, hfi' hfi, hF' hF, hcomp'⟩
    have hEq : formulaSize (bilinearForm A) = Φ.size := hsz.symm
    rw [hEq]
    exact (Nat.sInf_le hmem).trans (by omega)
  · intro i
    have hf_eq : f = ∑ r : Fin k, ∑ j : Fin k,
        C (A r j) * (X (emb (.inr r)) * X (emb (.inl j))) := by
      simp [f, bilinearForm_eq_sum, map_sum, map_mul, MvPolynomial.rename_X, mul_assoc]
    have hpd : MvPolynomial.pderiv ⟨k + i.val, by omega⟩ f =
        ∑ j : Fin k, C (A i j) * X (emb (.inl j)) := by
      rw [hf_eq, map_sum, Finset.sum_eq_single i]
      · rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv_C_mul, pderiv_mul]
        have h1 : MvPolynomial.pderiv ⟨k + i.val, by omega⟩
            (X (emb (.inr i)) : MvPolynomial (Fin n) F) = 1 := by
          simp [emb, pderiv_X]
        have h2 : MvPolynomial.pderiv ⟨k + i.val, by omega⟩
            (X (emb (.inl j)) : MvPolynomial (Fin n) F) = 0 := by
          rw [pderiv_X, Pi.single_eq_of_ne]
          intro h; have := congrArg Fin.val h; dsimp [emb] at this; omega
        rw [h1, h2]; ring
      · intro r _ hri
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [pderiv_C_mul, pderiv_mul]
        have h1 : MvPolynomial.pderiv ⟨k + i.val, by omega⟩
            (X (emb (.inr r)) : MvPolynomial (Fin n) F) = 0 := by
          rw [pderiv_X, Pi.single_eq_of_ne]
          intro h
          have := congrArg Fin.val h; dsimp [emb] at this
          exact hri (Fin.ext (by omega))
        have h2 : MvPolynomial.pderiv ⟨k + i.val, by omega⟩
            (X (emb (.inl j)) : MvPolynomial (Fin n) F) = 0 := by
          rw [pderiv_X, Pi.single_eq_of_ne]
          intro h; have := congrArg Fin.val h; dsimp [emb] at this; omega
        rw [h1, h2]; ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hpd, MvPolynomial.eval₂_sum, linearTransform_apply, linearForm_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    simp [emb, j.isLt]

/-- Existence of a fan-in-2 multi-output formula (hence also planar circuit) computing the full
gradient `(∂_{x_1} f, ..., ∂_{x_n} f)` of the embedded bilinear form `f`. -/
private lemma exists_multi_formula_pderiv_embed {n k : ℕ} (hk : 2 * k ≤ n)
    (A : Matrix (Fin k) (Fin k) F) :
    let emb : Fin k ⊕ Fin k → Fin n := fun z =>
      match z with
      | .inl j => ⟨j.val, by omega⟩
      | .inr i => ⟨k + i.val, by omega⟩
    let f : MvPolynomial (Fin n) F := MvPolynomial.rename emb (bilinearForm A)
    ∃ Φ : ArithCircuit F (Fin n),
      Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.ComputesTuple (fun i : Fin n => MvPolynomial.pderiv i f) := by
  classical
  intro emb f
  let es (t : Fin n) : ArithExpr F (Fin n) :=
    if h : t.val < k then
      ArithExpr.sumList ((Finset.univ : Finset (Fin k)).toList.map fun r =>
        (A r ⟨t.val, h⟩, .var ⟨k + r.val, by omega⟩))
    else if h2 : t.val < 2 * k then
      ArithExpr.sumList ((Finset.univ : Finset (Fin k)).toList.map fun j =>
        (A ⟨t.val - k, by omega⟩ j, .var ⟨j.val, by omega⟩))
    else .const 0
  have hes_eval : ∀ t : Fin n, (es t).eval = MvPolynomial.pderiv t f := by
    intro t
    have hf_eq : f = ∑ r : Fin k, ∑ j : Fin k,
        C (A r j) * (X (emb (.inr r)) * X (emb (.inl j))) := by
      simp [f, bilinearForm_eq_sum, map_sum, map_mul, MvPolynomial.rename_X, mul_assoc]
    dsimp only [es]
    split_ifs with h1 h2
    · rw [ArithExpr.eval_sumList, List.map_map, hf_eq, map_sum]
      have hsum : ((Finset.univ : Finset (Fin k)).toList.map fun r =>
          C (A r ⟨t.val, h1⟩) * X (⟨k + r.val, by omega⟩ : Fin n)).sum =
          ∑ r : Fin k, C (A r ⟨t.val, h1⟩) * X (⟨k + r.val, by omega⟩ : Fin n) := by
        rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rw [show (List.map ((fun p : F × ArithExpr F (Fin n) => C p.1 * p.2.eval) ∘
        fun r : Fin k => (A r ⟨t.val, h1⟩, ArithExpr.var ⟨k + r.val, by omega⟩))
          Finset.univ.toList).sum =
          ∑ r : Fin k, C (A r ⟨t.val, h1⟩) * X (⟨k + r.val, by omega⟩ : Fin n) from hsum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum, Finset.sum_eq_single (⟨t.val, h1⟩ : Fin k)]
      · rw [pderiv_C_mul, pderiv_mul]
        have hxa : MvPolynomial.pderiv t (X (emb (.inr r)) : MvPolynomial (Fin n) F) = 0 := by
          rw [pderiv_X, Pi.single_eq_of_ne]
          intro h; have := congrArg Fin.val h; dsimp [emb] at this; omega
        have hxb : MvPolynomial.pderiv t
            (X (emb (.inl ⟨t.val, h1⟩)) : MvPolynomial (Fin n) F) = 1 := by
          have : emb (.inl ⟨t.val, h1⟩) = t := Fin.ext rfl
          rw [this, pderiv_X, Pi.single_eq_same]
        rw [hxa, hxb]; simp [emb]
      · intro j _ hne_j
        rw [pderiv_C_mul, pderiv_mul]
        have h1' : MvPolynomial.pderiv t (X (emb (.inr r)) : MvPolynomial (Fin n) F) = 0 := by
          rw [pderiv_X, Pi.single_eq_of_ne]
          intro h; have := congrArg Fin.val h; dsimp [emb] at this; omega
        have h2' : MvPolynomial.pderiv t (X (emb (.inl j)) : MvPolynomial (Fin n) F) = 0 := by
          rw [pderiv_X, Pi.single_eq_of_ne]
          intro h; have := congrArg Fin.val h; dsimp [emb] at this
          exact hne_j (Fin.ext (by omega))
        rw [h1', h2']; ring
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ArithExpr.eval_sumList, List.map_map]
      have hsum : ((Finset.univ : Finset (Fin k)).toList.map fun j =>
          C (A ⟨t.val - k, by omega⟩ j) * X (⟨j.val, by omega⟩ : Fin n)).sum =
          ∑ j : Fin k, C (A ⟨t.val - k, by omega⟩ j) * X (⟨j.val, by omega⟩ : Fin n) := by
        rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rw [show (List.map ((fun p : F × ArithExpr F (Fin n) => C p.1 * p.2.eval) ∘
        fun j : Fin k => (A ⟨t.val - k, by omega⟩ j, ArithExpr.var ⟨j.val, by omega⟩))
          Finset.univ.toList).sum =
          ∑ j : Fin k, C (A ⟨t.val - k, by omega⟩ j) * X (⟨j.val, by omega⟩ : Fin n) from hsum]
      symm
      rw [hf_eq, map_sum, Finset.sum_eq_single (⟨t.val - k, by omega⟩ : Fin k)]
      · rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv_C_mul, pderiv_mul]
        have h1' : MvPolynomial.pderiv t
            (X (emb (.inr ⟨t.val - k, by omega⟩)) : MvPolynomial (Fin n) F) = 1 := by
          have : emb (.inr ⟨t.val - k, by omega⟩) = t := Fin.ext (by dsimp [emb]; omega)
          rw [this, pderiv_X, Pi.single_eq_same]
        have h2' : MvPolynomial.pderiv t (X (emb (.inl j)) : MvPolynomial (Fin n) F) = 0 := by
          rw [pderiv_X, Pi.single_eq_of_ne]
          intro h; have := congrArg Fin.val h; dsimp [emb] at this; omega
        rw [h1', h2']; simp [emb]
      · intro r _ hne_r
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [pderiv_C_mul, pderiv_mul]
        have h1' : MvPolynomial.pderiv t (X (emb (.inr r)) : MvPolynomial (Fin n) F) = 0 := by
          rw [pderiv_X, Pi.single_eq_of_ne]
          intro h; have hv := congrArg Fin.val h; dsimp [emb] at hv
          exact hne_r (Fin.ext (by dsimp only; omega))
        have h2' : MvPolynomial.pderiv t (X (emb (.inl j)) : MvPolynomial (Fin n) F) = 0 := by
          rw [pderiv_X, Pi.single_eq_of_ne]
          intro h; have hv := congrArg Fin.val h; dsimp [emb] at hv; omega
        rw [h1', h2']; ring
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ArithExpr.eval_const, map_zero, hf_eq, map_sum]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [pderiv_C_mul, pderiv_mul]
      have h1' : MvPolynomial.pderiv t (X (emb (.inr r)) : MvPolynomial (Fin n) F) = 0 := by
        rw [pderiv_X, Pi.single_eq_of_ne]
        intro h; have hv := congrArg Fin.val h; have := r.isLt; dsimp [emb] at hv; omega
      have h2' : MvPolynomial.pderiv t (X (emb (.inl j)) : MvPolynomial (Fin n) F) = 0 := by
        rw [pderiv_X, Pi.single_eq_of_ne]
        intro h; have hv := congrArg Fin.val h; have := j.isLt; dsimp [emb] at hv; omega
      rw [h1', h2']; ring
  obtain ⟨Φ, _, hfi, hF, hcomp⟩ := exists_multi_formula_of_exprs es
  obtain ⟨out, hout⟩ := (Φ.computesTuple_iff _).mp hcomp
  exact ⟨Φ, hfi, hF, (Φ.computesTuple_iff _).mpr ⟨out, fun t => (hout t).trans (hes_eval t)⟩⟩

/-- **`Corollary obs-pds1` (`multi-op.tex:145-148`)**: over any infinite field `F`, there exists a
family of polynomials `f_n ∈ F[x_1, ..., x_n]` with `L(f_n) = O(n (log n + 2)²)` (i.e.,
`n^{1 + o(1)}`) while `L(∂_{x_1} f_n, ..., ∂_{x_n} f_n) = Ω(n² / log n)`. -/
theorem partial_derivatives_formula_separation [Infinite F] :
    ∃ (C : ℕ) (c : ℝ), 0 < c ∧ ∀ n : ℕ, ∃ f : MvPolynomial (Fin n) F,
      formulaSize f ≤ C * n * (Nat.log 2 n + 2) ^ 2 + 2 ∧
      c * (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤
        (multiFormulaSize (fun i : Fin n => MvPolynomial.pderiv i f) : ℝ) := by
  classical
  obtain ⟨C₀, hsmall⟩ := exists_small_bilinear_formula_totallyRegular (F := F)
  obtain ⟨c₀, hc₀, hlb⟩ := multi_output_formula_lower_bound (F := F)
  refine ⟨C₀, min (c₀ / 9) (1 / 20), by positivity, fun n => ?_⟩
  let k : ℕ := n / 2
  have hk : 2 * k ≤ n := by omega
  obtain ⟨A, hTR, hL_le_Lb, hLb⟩ := hsmall k
  let emb : Fin k ⊕ Fin k → Fin n := fun z =>
    match z with
    | .inl j => ⟨j.val, by omega⟩
    | .inr i => ⟨k + i.val, by omega⟩
  let f : MvPolynomial (Fin n) F := MvPolynomial.rename emb (bilinearForm A)
  obtain ⟨hf_le, hpd_spec⟩ := embed_bilinearForm_props hk A
  refine ⟨f, ?_, ?_⟩
  · have hlog_le : Nat.log 2 k ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    calc formulaSize f ≤ formulaSize (bilinearForm A) := hf_le
      _ ≤ bilinearFormulaSize (bilinearForm A) := hL_le_Lb
      _ ≤ C₀ * k * (Nat.log 2 k + 2) ^ 2 + 2 := hLb
      _ ≤ C₀ * n * (Nat.log 2 n + 2) ^ 2 + 2 := by
        have hk_le : k ≤ n := by omega
        have hsq : (Nat.log 2 k + 2) ^ 2 ≤ (Nat.log 2 n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h1 : C₀ * k ≤ C₀ * n := Nat.mul_le_mul_left C₀ hk_le
        have h2 := Nat.mul_le_mul h1 hsq
        omega
  · by_cases hn4 : n < 4
    · by_cases hn2 : n < 2
      · have hlog0 : Real.log (n : ℝ) = 0 := by
          rcases (by omega : n = 0 ∨ n = 1) with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hlog0, div_zero]
        exact Nat.cast_nonneg _
      · -- `n ∈ {2, 3}`, so `k = 1` and `multiFormulaSize (∇ f) ≥ 1`.
        let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n),
          Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsFormula ∧
            Φ.ComputesTuple (fun i : Fin n => MvPolynomial.pderiv i f)}
        have hne : S.Nonempty := by
          obtain ⟨Φ, hfi, hF, hcomp⟩ := exists_multi_formula_pderiv_embed hk A
          exact ⟨Φ.size, Φ, rfl, hfi, hF, hcomp⟩
        obtain ⟨Φ, hsz, _, _, hcomp⟩ := Nat.sInf_mem hne
        obtain ⟨out, _⟩ := (Φ.computesTuple_iff _).mp hcomp
        have hpos : 1 ≤ Φ.size := Fin.pos (out ⟨0, by omega⟩)
        have hEq : multiFormulaSize (fun i : Fin n => MvPolynomial.pderiv i f) = Φ.size := hsz.symm
        rw [hEq]
        have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
          have h1 : Real.log 2 ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
          have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
          rw [one_div, Real.log_inv] at h1'; linarith
        have hn_le : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
        have hmin_le : min (c₀ / 9) (1 / 20 : ℝ) ≤ 1 / 20 := min_le_right _ _
        have hposR : (1 : ℝ) ≤ (Φ.size : ℝ) := by exact_mod_cast hpos
        rw [div_le_iff₀ (by linarith)]
        have hn2_le : (n : ℝ) ^ 2 ≤ 9 := by nlinarith
        calc min (c₀ / 9) (1 / 20 : ℝ) * (n : ℝ) ^ 2
            ≤ (1 / 20 : ℝ) * 9 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          _ ≤ (Φ.size : ℝ) * Real.log (n : ℝ) := by nlinarith
    · -- `4 ≤ n`, so `2 ≤ k = n / 2` and `n ≤ 3 * k`.
      push Not at hn4
      have hk2 : 2 ≤ k := by omega
      have hmulti_le : multiFormulaSize (linearTransform A) ≤
          multiFormulaSize (fun i : Fin n => MvPolynomial.pderiv i f) := by
        let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n),
          Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsFormula ∧
            Φ.ComputesTuple (fun i : Fin n => MvPolynomial.pderiv i f)}
        have hne : S.Nonempty := by
          obtain ⟨Φ, hfi, hF, hcomp⟩ := exists_multi_formula_pderiv_embed hk A
          exact ⟨Φ.size, Φ, rfl, hfi, hF, hcomp⟩
        obtain ⟨Φ, hsz, hfi, hF, hcomp⟩ := Nat.sInf_mem hne
        obtain ⟨out, hout⟩ := (Φ.computesTuple_iff _).mp hcomp
        let mapV (t : Fin n) : Option (Fin k) := if h : t.val < k then some ⟨t.val, h⟩ else none
        obtain ⟨Φ', hsz', hfi', hF', _, hpoly'⟩ := specialize_circuit_to_zero Φ mapV
        have hcomp' : Φ'.ComputesTuple (linearTransform A) := (Φ'.computesTuple_iff _).mpr
          ⟨fun i => ⟨(out ⟨k + i.val, by omega⟩).val, by omega⟩, fun i => by
            have h1 := hpoly' (out ⟨k + i.val, by omega⟩) (by omega)
            rw [hout] at h1
            have heq_fn : (fun x : Fin n => Option.elim (mapV x) (0 : MvPolynomial (Fin k) F) X) =
                (fun t : Fin n => if h : t.val < k then X ⟨t.val, h⟩
                  else (0 : MvPolynomial (Fin k) F)) := by
              ext t; dsimp [mapV]; split_ifs <;> rfl
            rw [heq_fn, hpd_spec i] at h1
            exact h1⟩
        have hmem : Φ'.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin k),
            Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsFormula ∧ Ψ.ComputesTuple (linearTransform A)} :=
          ⟨Φ', rfl, hfi' hfi, hF' hF, hcomp'⟩
        have hEq : multiFormulaSize (fun i : Fin n => MvPolynomial.pderiv i f) = Φ.size := hsz.symm
        rw [hEq]
        exact (Nat.sInf_le hmem).trans (by omega)
      have hlb_k := hlb k A hTR
      have hlogk_pos : 0 < Real.log (k : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < k by omega))
      have hlog_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show k ≤ n by omega))
      have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlogk_pos hlog_le
      have hn_le_3k : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show n ≤ 3 * k by omega)
      have hmin_le : min (c₀ / 9) (1 / 20 : ℝ) ≤ c₀ / 9 := min_le_left _ _
      have hstep1 : min (c₀ / 9) (1 / 20 : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤
          c₀ * (k : ℝ) ^ 2 / Real.log (k : ℝ) := by
        rw [div_le_div_iff₀ hlogn_pos hlogk_pos]
        have hsq : (n : ℝ) ^ 2 ≤ 9 * (k : ℝ) ^ 2 := by nlinarith
        have h1 : min (c₀ / 9) (1 / 20 : ℝ) * (n : ℝ) ^ 2 ≤ c₀ * (k : ℝ) ^ 2 := by nlinarith
        calc min (c₀ / 9) (1 / 20 : ℝ) * (n : ℝ) ^ 2 * Real.log (k : ℝ)
            ≤ (c₀ * (k : ℝ) ^ 2) * Real.log (k : ℝ) := mul_le_mul_of_nonneg_right h1 hlogk_pos.le
          _ ≤ (c₀ * (k : ℝ) ^ 2) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
      exact hstep1.trans (hlb_k.trans (by exact_mod_cast hmulti_le))

/-- **`Corollary obs-pds2` (`multi-op.tex:152-155`)**: over any infinite field `F`, there exists a
family of polynomials `f_n ∈ F[x_1, ..., x_n]` with `C_p(f_n) = O(n (log n + 2)²)` while
`C_p(∂_{x_1} f_n, ..., ∂_{x_n} f_n) = Ω(n^{4/3})`. -/
theorem partial_derivatives_planar_circuit_separation [Infinite F] :
    ∃ (C : ℕ) (c : ℝ), 0 < c ∧ ∀ n : ℕ, ∃ f : MvPolynomial (Fin n) F,
      planarCircuitSize f ≤ C * n * (Nat.log 2 n + 2) ^ 2 + 2 ∧
      c * (n : ℝ) ^ (4 / 3 : ℝ) ≤
        (multiPlanarCircuitSize (fun i : Fin n => MvPolynomial.pderiv i f) : ℝ) := by
  classical
  obtain ⟨C₀, hsmall⟩ := exists_small_bilinear_formula_totallyRegular (F := F)
  obtain ⟨c₀, hc₀, hlb⟩ := multi_output_planar_circuit_lower_bound (F := F)
  refine ⟨C₀, min (c₀ / 9) (1 / 20), by positivity, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, ?_, ?_⟩
    · have h0 : planarCircuitSize (0 : MvPolynomial (Fin 0) F) ≤ 1 := by
        let Φ : ArithCircuit F (Fin 0) :=
          { size := 1
            gate := fun _ => .const 0
            inEdges := fun _ => ∅
            wireWeight := fun _ _ => 1
            acyclic := fun _ _ h => (Finset.notMem_empty _ h).elim
            input_inEdges_empty := fun _ _ => rfl }
        have hF : Φ.IsFormula := isFormula_of_outdeg_le_one Φ
          (fun _ _ _ h => (Finset.notMem_empty _ h).elim)
        have hP : Φ.IsPlanar := Φ.isPlanar_iff.mpr
          (isPlanarGraph_of_isAcyclic _ (Φ.isFormula_iff.mp hF))
        have hcomp : Φ.Computes (0 : MvPolynomial (Fin 0) F) := (Φ.computes_iff _).mpr
          ⟨⟨0, Nat.zero_lt_one⟩, by rw [Φ.gatePoly_const (c := (0 : F)) rfl, map_zero]⟩
        have hmem : Φ.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin 0),
            Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsPlanar ∧ Ψ.Computes (0 : MvPolynomial (Fin 0) F)} :=
          ⟨Φ, rfl, (Φ.isFanInTwo_iff).mpr fun _ => by simp [Φ], hP, hcomp⟩
        exact Nat.sInf_le hmem
      omega
    · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]; simp
  · by_cases hn1 : n = 1
    · subst hn1
      refine ⟨X 0, ?_, ?_⟩
      · have h1 : formulaSize (X 0 : MvPolynomial (Fin 1) F) ≤ 1 :=
          (ArithExpr.var (F := F) (0 : Fin 1)).formulaSize_le
        have hcp : planarCircuitSize (X 0 : MvPolynomial (Fin 1) F) ≤
            formulaSize (X 0 : MvPolynomial (Fin 1) F) := by
          apply planarCircuitSize_le_formulaSize
          obtain ⟨Φ, hsz, hfi, hout, _, hev, _⟩ := (ArithExpr.var (F :=
            F) (0 : Fin 1)).exists_formula
          exact ⟨Φ, hfi, isFormula_of_outdeg_le_one Φ hout,
            (Φ.computes_iff _).mpr ⟨⟨Φ.size - 1, by rw [ArithExpr.size_var] at hsz; omega⟩, hev⟩⟩
        omega
      · let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin 1),
          Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsPlanar ∧
            Φ.ComputesTuple (fun i : Fin 1 => MvPolynomial.pderiv i (X 0))}
        have hne : S.Nonempty := by
          obtain ⟨Φ, _, hfi, hF, hcomp⟩ :=
            exists_multi_formula_of_exprs (F := F) (ι := Fin 1)
              (fun _ : Fin 1 => ArithExpr.const (1 : F))
          obtain ⟨out, hout⟩ := (Φ.computesTuple_iff _).mp hcomp
          have hP : Φ.IsPlanar := Φ.isPlanar_iff.mpr
            (isPlanarGraph_of_isAcyclic _ (Φ.isFormula_iff.mp hF))
          exact ⟨Φ.size, Φ, rfl, hfi, hP, (Φ.computesTuple_iff _).mpr ⟨out, fun i => by
            rw [hout i, ArithExpr.eval_const, map_one, pderiv_X, Subsingleton.elim i 0,
              Pi.single_eq_same]⟩⟩
        obtain ⟨Φ, hsz, _, _, hcomp⟩ := Nat.sInf_mem hne
        obtain ⟨out, _⟩ := (Φ.computesTuple_iff _).mp hcomp
        have hpos : (1 : ℝ) ≤ (Φ.size : ℝ) := by exact_mod_cast Fin.pos (out 0)
        have hEq : multiPlanarCircuitSize (fun i : Fin 1 => MvPolynomial.pderiv i (X 0)) =
            Φ.size := hsz.symm
        rw [hEq, Nat.cast_one, Real.one_rpow, mul_one]
        exact (min_le_right _ _).trans (by linarith)
    · -- `n ≥ 2`, so `k = n / 2 ≥ 1` and `n ≤ 3 * k`.
      let k : ℕ := n / 2
      have hk : 2 * k ≤ n := by omega
      have hk1 : 1 ≤ k := by omega
      obtain ⟨A, hTR, hL_le_Lb, hLb⟩ := hsmall k
      let emb : Fin k ⊕ Fin k → Fin n := fun z =>
        match z with
        | .inl j => ⟨j.val, by omega⟩
        | .inr i => ⟨k + i.val, by omega⟩
      let f : MvPolynomial (Fin n) F := MvPolynomial.rename emb (bilinearForm A)
      obtain ⟨hf_le, hpd_spec⟩ := embed_bilinearForm_props hk A
      refine ⟨f, ?_, ?_⟩
      · have hexF : ∃ Φ : ArithCircuit F (Fin n), Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.Computes f := by
          obtain ⟨Φ, hfi, hF, hcomp⟩ := exists_formula_bilinearForm A
          obtain ⟨o, ho⟩ := (Φ.computes_iff _).mp hcomp
          obtain ⟨Φ', hsz', hfi', hF', _, hpoly'⟩ :=
            specialize_circuit_to_zero Φ (fun z => some (emb z))
          exact ⟨Φ', hfi' hfi, hF' hF, (Φ'.computes_iff _).mpr ⟨⟨o.val, by omega⟩, by
            have h1 := hpoly' o (by omega); rw [ho] at h1
            dsimp only [Option.elim] at h1
            exact h1.trans (eval₂_C_X_eq_rename emb (bilinearForm A))⟩⟩
        have hlog_le : Nat.log 2 k ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
        calc planarCircuitSize f ≤ formulaSize f := planarCircuitSize_le_formulaSize hexF
          _ ≤ formulaSize (bilinearForm A) := hf_le
          _ ≤ bilinearFormulaSize (bilinearForm A) := hL_le_Lb
          _ ≤ C₀ * k * (Nat.log 2 k + 2) ^ 2 + 2 := hLb
          _ ≤ C₀ * n * (Nat.log 2 n + 2) ^ 2 + 2 := by
            have hk_le : k ≤ n := by omega
            have hsq : (Nat.log 2 k + 2) ^ 2 ≤ (Nat.log 2 n + 2) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
            have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left C₀ hk_le) hsq
            omega
      · have hmulti_le : multiPlanarCircuitSize (linearTransform A) ≤
            multiPlanarCircuitSize (fun i : Fin n => MvPolynomial.pderiv i f) := by
          let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n),
            Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsPlanar ∧
              Φ.ComputesTuple (fun i : Fin n => MvPolynomial.pderiv i f)}
          have hne : S.Nonempty := by
            obtain ⟨Φ, hfi, hF, hcomp⟩ := exists_multi_formula_pderiv_embed hk A
            have hP : Φ.IsPlanar := Φ.isPlanar_iff.mpr
              (isPlanarGraph_of_isAcyclic _ (Φ.isFormula_iff.mp hF))
            exact ⟨Φ.size, Φ, rfl, hfi, hP, hcomp⟩
          obtain ⟨Φ, hsz, hfi, hP, hcomp⟩ := Nat.sInf_mem hne
          obtain ⟨out, hout⟩ := (Φ.computesTuple_iff _).mp hcomp
          let mapV (t : Fin n) : Option (Fin k) := if h : t.val < k then some ⟨t.val, h⟩ else none
          obtain ⟨Φ', hsz', hfi', _, hP', hpoly'⟩ := specialize_circuit_to_zero Φ mapV
          have hcomp' : Φ'.ComputesTuple (linearTransform A) := (Φ'.computesTuple_iff _).mpr
            ⟨fun i => ⟨(out ⟨k + i.val, by omega⟩).val, by omega⟩, fun i => by
              have h1 := hpoly' (out ⟨k + i.val, by omega⟩) (by omega)
              rw [hout] at h1
              have heq_fn :
                  (fun x : Fin n => Option.elim (mapV x) (0 : MvPolynomial (Fin k) F) X) =
                  (fun t : Fin n =>
                    if h : t.val < k then X ⟨t.val, h⟩ else (0 : MvPolynomial (Fin k) F)) := by
                ext t; dsimp [mapV]; split_ifs <;> rfl
              rw [heq_fn, hpd_spec i] at h1
              exact h1⟩
          have hmem : Φ'.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin k),
              Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsPlanar ∧ Ψ.ComputesTuple (linearTransform A)} :=
            ⟨Φ', rfl, hfi' hfi, hP' hP, hcomp'⟩
          have hEq : multiPlanarCircuitSize (fun i : Fin n => MvPolynomial.pderiv i f) = Φ.size :=
            hsz.symm
          rw [hEq]
          exact (Nat.sInf_le hmem).trans (by omega)
        have hlb_k := hlb k A hTR
        have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hn_le_3k : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show n ≤ 3 * k by omega)
        have hrp : (n : ℝ) ^ (4 / 3 : ℝ) ≤ 9 * (k : ℝ) ^ (4 / 3 : ℝ) := by
          have h1 : (n : ℝ) ^ (4 / 3 : ℝ) ≤ (3 * (k : ℝ)) ^ (4 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le_3k (by norm_num)
          rw [Real.mul_rpow (by norm_num) hkR_pos.le] at h1
          have h3 : (3 : ℝ) ^ (4 / 3 : ℝ) ≤ 9 := by
            have hle : (3 : ℝ) ^ (4 / 3 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [Real.rpow_two] at hle; linarith
          nlinarith [Real.rpow_nonneg hkR_pos.le (4 / 3 : ℝ)]
        have hmin_le : min (c₀ / 9) (1 / 20 : ℝ) ≤ c₀ / 9 := min_le_left _ _
        have hstep : min (c₀ / 9) (1 / 20 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) ≤
            c₀ * (k : ℝ) ^ (4 / 3 : ℝ) := by
          calc min (c₀ / 9) (1 / 20 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ)
              ≤ (c₀ / 9) * (n : ℝ) ^ (4 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right hmin_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            _ ≤ (c₀ / 9) * (9 * (k : ℝ) ^ (4 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_left hrp (by positivity)
            _ = c₀ * (k : ℝ) ^ (4 / 3 : ℝ) := by ring
        exact hstep.trans (hlb_k.trans (by exact_mod_cast hmulti_le))


/-! ### 4. Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Unconditional non-degenerate witness (`n = 3`, `F = ℚ`) jointly satisfying the hypotheses of
`planar_circuit_lower_bound`, `ro_planar_circuit_lower_bound`, `planar_abp_lower_bound`,
`multi_output_planar_circuit_lower_bound`, and `multi_output_formula_lower_bound`. -/
theorem nonvacuity_totallyRegular_rat_three :
    ∃ M : Matrix (Fin 3) (Fin 3) ℚ, IsTotallyRegular M ∧ M 0 0 ≠ 0 := by
  refine ⟨infiniteFieldCauchyMatrix ℚ 3, isTotallyRegular_infiniteFieldCauchyMatrix ℚ 3, ?_⟩
  have hdet := isTotallyRegular_infiniteFieldCauchyMatrix ℚ 3 1
    (fun _ => 0) (fun _ => 0)
    (fun a b _ => Subsingleton.elim a b)
    (fun a b _ => Subsingleton.elim a b)
  simpa using hdet

/-- Unconditional non-degenerate witness (`p = 17`, `F = GaloisField 17 2`) jointly satisfying all
hypotheses of `ro_planar_lower_bound_smallfields` (`Nat.Prime p ∧ 17 ≤ p ∧ Fintype.card F = p²`). -/
theorem nonvacuity_smallfields_p17 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Nat.Prime 17 ∧ 17 ≤ 17 ∧ Fintype.card F = 17 ^ 2 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Fintype (GaloisField 17 2) := Fintype.ofFinite (GaloisField 17 2)
  exact ⟨GaloisField 17 2, inferInstance, inferInstance, by decide, le_rfl, by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 17 2 (by decide)⟩

end PartialDerivatives

end Papers.arxiv_2509_11322
