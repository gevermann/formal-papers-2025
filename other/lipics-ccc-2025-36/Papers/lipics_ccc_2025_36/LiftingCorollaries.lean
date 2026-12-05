/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende and Marc Vinyals,
   "Lifting with Colourful Sunflowers", lipics-ccc-2025-36, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2025.36. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_ccc_2025_36.Defs
public import Papers.lipics_ccc_2025_36.Lifting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting with Colourful Sunflowers — CSP Lifting Corollary and Gadget Size Lower Bound

Formalizes Corollary 12 (polynomial gadget specialization of Theorem 11) and Proposition 18 (linear
alphabet-size lower bound on the indexing gadget size) from *Lifting with Colourful Sunflowers* by
Susanna F. de Rezende and Marc Vinyals (LIPIcs CCC 2025, `doi:10.4230/LIPIcs.CCC.2025.36`),
strictly under standard Lean axioms.

## Main results

* `Papers.lipics_ccc_2025_36.corollary_12_lifting_csp`: Corollary 12 — polynomial gadget
  specialization `m ≥ (|Λ| · w(S) · log n) ^ (1 + ε)` yields size `m ^ Ω(w(S))`.
* `Papers.lipics_ccc_2025_36.lowFreqRel`: the low-frequency search relation of Proposition 18.
* `Papers.lipics_ccc_2025_36.relWidth_lowFreqRel_ge`: subcube-DAG width lower bound
  `(n + 1) / 2 ≤ D.width`.
* `Papers.lipics_ccc_2025_36.proposition_18_gadget_size_lower_bound`: Proposition 18 — explicit
  relation `R : Λ^n → Λ` of width `≥ ⌈n / 2⌉` such that `R ∘ Ind_m^n` has a rectangle-DAG protocol
  of size `≤ 2 * |Λ|` whenever `2 * m ≤ |Λ|`.
-/

public section

namespace Papers.lipics_ccc_2025_36

/-! ### 1. Corollary 12 (CSP / Polynomial Gadget Specialization) -/

/-- **Corollary 12**: For any `ε > 0`, there exist `c > 0` and `M₀ : ℕ` (depending only on `ε`)
such that for any nonempty finite alphabet `Λ`, any `n ≥ 2`, any query relation `S : Λ^n → Z`
(in particular `Search(F)` of any unsatisfiable CSP `F`), and any `m ≥ M₀` satisfying
`m ≥ (|Λ| · w(S) · log n) ^ (1 + ε)`, every triangle-DAG protocol `D` solving `S ∘ Ind_m^n` has
size at least `m ^ (c · w(S))`. -/
theorem corollary_12_lifting_csp.{u, v} {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧
      ∀ {n m : ℕ} {Λ : Type u} {Z : Type v} [Fintype Λ] [Nonempty Λ]
        (S : QueryRel n Λ Z) (D : TriangleDAG (Fin n → Fin m) (Fin n → Fin m → Λ) Z),
        2 ≤ n → M₀ ≤ m →
        ((Fintype.card Λ : ℝ) * (relWidth S : ℝ) * Real.log (n : ℝ)) ^ (1 + ε) ≤ (m : ℝ) →
        D.Solves (composeInd S) →
        (m : ℝ) ^ (c * (relWidth S : ℝ)) ≤ (D.size : ℝ) := by
  obtain ⟨A, hA_pos, hLift⟩ := theorem_11_lifting.{u, v}
  let c : ℝ := ε / (2 * (1 + ε))
  let t : ℝ := ε / (4 * (1 + ε))
  have hc_pos : 0 < c := by positivity
  have ht_pos : 0 < t := by positivity
  let M₀ : ℕ := max 2 (Nat.ceil ((A * (1 + 2 / t)) ^ (1 / t)))
  refine ⟨c, M₀, hc_pos, ?_⟩
  intro n m Λ Z _ hΛ S D hn hm hmgad hD
  set w : ℕ := relWidth S
  by_cases hw0 : w = 0
  · rw [hw0, Nat.cast_zero, mul_zero, Real.rpow_zero]
    exact_mod_cast D.size_pos
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hw0
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h; linarith
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hbase_nn : 0 ≤ (Fintype.card Λ : ℝ) * (w : ℝ) * Real.log (n : ℝ) := by positivity
  have hbase_le : (Fintype.card Λ : ℝ) * (w : ℝ) * Real.log (n : ℝ) ≤
      (m : ℝ) ^ (1 / (1 + ε)) := by
    have h1 : (((Fintype.card Λ : ℝ) * (w : ℝ) * Real.log (n : ℝ)) ^ (1 + ε)) ^ (1 / (1 + ε)) ≤
        (m : ℝ) ^ (1 / (1 + ε)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hmgad (by positivity)
    rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel (by linarith : (1 + ε) ≠ 0),
      Real.rpow_one] at h1
    exact h1
  have hΛw_le : (Fintype.card Λ : ℝ) * (w : ℝ) ≤ 2 * (m : ℝ) ^ (1 / (1 + ε)) := by
    nlinarith
  have hlogm_le : Real.log (m : ℝ) ≤ (m : ℝ) ^ t / t := by
    have h1 : Real.log ((m : ℝ) ^ t) ≤ (m : ℝ) ^ t := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos t)]
    rw [Real.log_rpow hm_pos] at h1
    exact (le_div_iff₀ ht_pos).mpr (by linarith)
  have hm_t_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ t :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) ht_pos.le
  have hconst_le : A * (1 + 2 / t) ≤ (m : ℝ) ^ t := by
    have hceil : (A * (1 + 2 / t)) ^ (1 / t) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hm))
    have h1 := Real.rpow_le_rpow (by positivity) hceil ht_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ht_pos.ne', Real.rpow_one] at h1
    exact h1
  have hden_le : A * (Fintype.card Λ : ℝ) * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ) ≤
      (m : ℝ) ^ (1 - c) := by
    have hlog_split : Real.log ((m * n : ℕ) : ℝ) = Real.log (m : ℝ) + Real.log (n : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul hm_pos.ne' hn_pos.ne']
    rw [hlog_split]
    have hstep1 : A * (Fintype.card Λ : ℝ) * (w : ℝ) * (Real.log (m : ℝ) + Real.log (n : ℝ)) ≤
        A * (1 + 2 / t) * (m : ℝ) ^ t * (m : ℝ) ^ (1 / (1 + ε)) := by
      have hA1 : A * ((Fintype.card Λ : ℝ) * (w : ℝ) * Real.log (n : ℝ)) ≤
          A * (m : ℝ) ^ (1 / (1 + ε)) := mul_le_mul_of_nonneg_left hbase_le hA_pos.le
      have hA2 : A * ((Fintype.card Λ : ℝ) * (w : ℝ) * Real.log (m : ℝ)) ≤
          A * (2 / t) * (m : ℝ) ^ t * (m : ℝ) ^ (1 / (1 + ε)) := by
        calc A * ((Fintype.card Λ : ℝ) * (w : ℝ) * Real.log (m : ℝ))
            ≤ A * ((2 * (m : ℝ) ^ (1 / (1 + ε))) * ((m : ℝ) ^ t / t)) := by
              gcongr
          _ = A * (2 / t) * (m : ℝ) ^ t * (m : ℝ) ^ (1 / (1 + ε)) := by ring
      have hA1' : A * (m : ℝ) ^ (1 / (1 + ε)) ≤
          A * 1 * (m : ℝ) ^ t * (m : ℝ) ^ (1 / (1 + ε)) := by
        have : A * (m : ℝ) ^ (1 / (1 + ε)) * 1 ≤ A * (m : ℝ) ^ (1 / (1 + ε)) * (m : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left hm_t_ge1 (by positivity)
        linarith
      linarith
    refine hstep1.trans ?_
    calc A * (1 + 2 / t) * (m : ℝ) ^ t * (m : ℝ) ^ (1 / (1 + ε))
        ≤ (m : ℝ) ^ t * (m : ℝ) ^ t * (m : ℝ) ^ (1 / (1 + ε)) := by gcongr
      _ = (m : ℝ) ^ (t + t + 1 / (1 + ε)) := by
          rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
      _ = (m : ℝ) ^ (1 - c) := by
          congr 1
          dsimp only [c, t]
          field_simp [show (1 + ε) ≠ 0 by linarith]
          ring
  have hden_pos : 0 < A * (Fintype.card Λ : ℝ) * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ) := by
    have hlog_mn : 0 < Real.log ((m * n : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by nlinarith : 1 < m * n))
    have hΛpos : 0 < (Fintype.card Λ : ℝ) := by exact_mod_cast (Fintype.card_pos_iff.mpr hΛ)
    have hwpos : 0 < (w : ℝ) := by exact_mod_cast hw1
    positivity
  have hbase_ge : (m : ℝ) ^ c ≤ (m : ℝ) /
      (A * (Fintype.card Λ : ℝ) * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ)) := by
    rw [le_div_iff₀ hden_pos]
    calc (m : ℝ) ^ c * (A * (Fintype.card Λ : ℝ) * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ))
        ≤ (m : ℝ) ^ c * (m : ℝ) ^ (1 - c) :=
          mul_le_mul_of_nonneg_left hden_le (Real.rpow_nonneg hm_pos.le c)
      _ = (m : ℝ) ^ (c + (1 - c)) := (Real.rpow_add hm_pos c (1 - c)).symm
      _ = (m : ℝ) := by ring_nf; exact Real.rpow_one _
  calc (m : ℝ) ^ (c * (w : ℝ))
      = ((m : ℝ) ^ c) ^ (w : ℝ) := Real.rpow_mul hm_pos.le c (w : ℝ)
    _ = ((m : ℝ) ^ c) ^ w := Real.rpow_natCast _ w
    _ ≤ ((m : ℝ) / (A * (Fintype.card Λ : ℝ) * (w : ℝ) *
          Real.log ((m * n : ℕ) : ℝ))) ^ w :=
        pow_le_pow_left₀ (Real.rpow_nonneg hm_pos.le c) hbase_ge w
    _ ≤ (D.size : ℝ) := hLift S D hD

/-! ### 2. Proposition 18 (Gadget Size Lower Bound) -/

/-- The low-frequency search relation `R : Λ^n → Λ` of Proposition 18: `(x, a) ∈ R` iff `a`
appears in at most `n / 2` coordinates of `x`. -/
def lowFreqRel (n : ℕ) (Λ : Type*) [DecidableEq Λ] : QueryRel n Λ Λ :=
  fun x a ↦ (Finset.univ.filter fun i : Fin n ↦ x i = a).card ≤ n / 2

/-- Every subcube-DAG solving `lowFreqRel n Λ` has width at least `(n + 1) / 2`. -/
theorem relWidth_lowFreqRel_ge {n : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (hΛ : Nonempty Λ) (D : SubcubeDAG n Λ Λ) (hD : D.Solves (lowFreqRel n Λ)) :
    (n + 1) / 2 ≤ D.width := by
  have hleaf_ex : ∀ (k : ℕ) (hk : k < D.size) (z : Fin n → Λ),
      z ∈ (D.assign ⟨k, hk⟩).subcube →
      ∃ v : Fin D.size, D.isLeaf v = true ∧ z ∈ (D.assign v).subcube := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk z hz
      let v : Fin D.size := ⟨k, hk⟩
      by_cases hl : D.isLeaf v = true
      · exact ⟨v, hl, hz⟩
      · have hlf : D.isLeaf v = false := Bool.eq_false_iff.mpr hl
        have hcov := D.internal_cover v hlf hz
        simp only [Set.mem_iUnion, exists_prop] at hcov
        obtain ⟨u, _, hzu⟩ := hcov
        exact ih u.val u.isLt (lt_trans u.isLt hk) z hzu
  obtain ⟨a₀⟩ := hΛ
  have hroot_mem : (fun _ : Fin n ↦ a₀) ∈
      (D.assign ⟨D.size - 1, Nat.sub_lt D.size_pos Nat.one_pos⟩).subcube := by
    rw [D.root_empty, PartialAssign.subcube_none]
    exact Set.mem_univ _
  obtain ⟨v, hv_leaf, _⟩ := hleaf_ex (D.size - 1) (Nat.sub_lt D.size_pos Nat.one_pos) _ hroot_mem
  let ρ := D.assign v
  let a := D.label v
  let z : Fin n → Λ := fun i ↦ match ρ i with | some b => b | none => a
  have hz_sub : z ∈ ρ.subcube := by
    intro i b hb
    simp [z, hb]
  have hsol : (Finset.univ.filter fun i : Fin n ↦ z i = a).card ≤ n / 2 :=
    hD v hv_leaf z hz_sub
  have hcompl_sub : ρ.supportᶜ ⊆ Finset.univ.filter fun i : Fin n ↦ z i = a := by
    intro i hi
    have hnone : ρ i = none := PartialAssign.notMem_support_iff.mp (Finset.mem_compl.mp hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [z, hnone]⟩
  have hcompl_card : n - ρ.width ≤ n / 2 := by
    have h1 := Finset.card_le_card hcompl_sub
    rw [Finset.card_compl, Fintype.card_fin] at h1
    exact h1.trans hsol
  have hvw : ρ.width ≤ D.width := D.width_assign_le v
  omega

/-- **Proposition 18**: For any nonempty finite alphabet `Λ`, any `n, m ∈ ℕ` with
`2 * m ≤ Fintype.card Λ`, the relation `lowFreqRel n Λ` has width at least `(n + 1) / 2` (for
`2 ≤ Fintype.card Λ`, so `lowFreqRel n Λ` is total), while `lowFreqRel n Λ ∘ Ind_m^n` admits a
`RectangleDAG` protocol of size at most `2 * Fintype.card Λ`. -/
theorem proposition_18_gadget_size_lower_bound {n m : ℕ} {Λ : Type*}
    [Fintype Λ] [DecidableEq Λ] (hΛ : 2 ≤ Fintype.card Λ) (hm : 2 * m ≤ Fintype.card Λ) :
    ((n + 1) / 2 ≤ relWidth (lowFreqRel n Λ)) ∧
    ∃ D : RectangleDAG (Fin n → Fin m) (Fin n → Fin m → Λ) Λ,
      D.SolvesOn (composeInd (lowFreqRel n Λ)) Set.univ Set.univ ∧
      D.size ≤ 2 * Fintype.card Λ := by
  have hΛne : Nonempty Λ := Fintype.card_pos_iff.mp (by omega)
  constructor
  · have hex_dag : ∃ D : SubcubeDAG n Λ Λ, D.Solves (lowFreqRel n Λ) ∧ D.width ≤ n := by
      have hfrom : HasSubcubeDAGFrom n (lowFreqRel n Λ) (fun _ ↦ none) := by
        refine hasSubcubeDAGFrom_transition hΛne (by simp) Finset.univ (by simp) fun β _ ↦ ?_
        let z : Fin n → Λ := fun i ↦ β ⟨i, Finset.mem_univ i⟩
        have hex_a : ∃ a : Λ, (Finset.univ.filter fun i : Fin n ↦ z i = a).card ≤ n / 2 := by
          by_contra hall
          push Not at hall
          have hsum : ∑ a : Λ, (Finset.univ.filter fun i : Fin n ↦ z i = a).card = n := by
            have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
              (t := (Finset.univ : Finset Λ)) (f := z) (fun _ _ ↦ Finset.mem_univ _)
            simpa using this.symm
          have hge : Fintype.card Λ * (n / 2 + 1) ≤ n := by
            calc Fintype.card Λ * (n / 2 + 1)
                = ∑ _a : Λ, (n / 2 + 1) := by simp
              _ ≤ ∑ a : Λ, (Finset.univ.filter fun i : Fin n ↦ z i = a).card :=
                  Finset.sum_le_sum fun a _ ↦ hall a
              _ = n := hsum
          have : 2 * (n / 2 + 1) ≤ Fintype.card Λ * (n / 2 + 1) :=
            Nat.mul_le_mul_right _ hΛ
          omega
        obtain ⟨a, ha⟩ := hex_a
        refine hasSubcubeDAGFrom_leaf
          (by rw [PartialAssign.width_eq_card_support, support_partialOf]; simp) a ?_
        intro x hx
        have hxz : x = z := funext fun i ↦ mem_subcube_partialOf.mp hx ⟨i, Finset.mem_univ i⟩
        rwa [hxz]
      exact hasSubcubeDAG_of_from_none hfrom
    refine le_csInf ⟨n, hex_dag⟩ ?_
    rintro w ⟨D, hD, hDw⟩
    exact (relWidth_lowFreqRel_ge hΛne D hD).trans hDw
  · let k := Fintype.card Λ
    have hk2 : 2 ≤ k := hΛ
    let e : Fin k ≃ Λ := (Fintype.equivFin Λ).symm
    let colGood : Λ → Set (Fin n → Fin m → Λ) := fun a ↦
      {y | (Finset.univ.filter fun q : Fin n × Fin m ↦ y q.1 q.2 = a).card ≤ n / 2}
    have hcov_all : ∀ y : Fin n → Fin m → Λ, ∃ b : Fin k, y ∈ colGood (e b) := by
      intro y
      by_contra hall
      push Not at hall
      have hgt : ∀ a : Λ, n / 2 + 1 ≤
          (Finset.univ.filter fun q : Fin n × Fin m ↦ y q.1 q.2 = a).card := by
        intro a
        have := hall (e.symm a)
        simp only [colGood, Set.mem_ofPred_eq, Equiv.apply_symm_apply, not_le] at this
        exact this
      have hsum : ∑ a : Λ, (Finset.univ.filter fun q : Fin n × Fin m ↦ y q.1 q.2 = a).card =
          n * m := by
        have := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin n × Fin m))) (t := (Finset.univ : Finset Λ))
          (f := fun q ↦ y q.1 q.2) (fun _ _ ↦ Finset.mem_univ _)
        simpa [Fintype.card_prod] using this.symm
      have hge : k * (n / 2 + 1) ≤ n * m := by
        calc k * (n / 2 + 1) = ∑ _a : Λ, (n / 2 + 1) := by simp [k]
          _ ≤ ∑ a : Λ, (Finset.univ.filter fun q : Fin n × Fin m ↦ y q.1 q.2 = a).card :=
              Finset.sum_le_sum fun a _ ↦ hgt a
          _ = n * m := hsum
      have h2m : 2 * m * (n / 2 + 1) ≤ k * (n / 2 + 1) := Nat.mul_le_mul_right _ hm
      by_cases hm0 : m = 0
      · subst hm0; simp at hge; omega
      · have h1 : n < 2 * (n / 2 + 1) := by omega
        have h2 : n * m < 2 * (n / 2 + 1) * m :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.pos_of_ne_zero hm0)
        have h3 : 2 * (n / 2 + 1) * m = 2 * m * (n / 2 + 1) := by ring
        omega
    let sz : ℕ := 2 * k - 1
    let colOf : Fin sz → Set (Fin n → Fin m → Λ) := fun v ↦
      if hv : v.val < k then colGood (e ⟨v.val, hv⟩)
      else ⋃ (b : Fin k) (_ : b.val ≤ v.val - k + 1), colGood (e b)
    let D : RectangleDAG (Fin n → Fin m) (Fin n → Fin m → Λ) Λ :=
      { size := sz
        size_pos := by omega
        rowSet := fun _ ↦ Set.univ
        colSet := colOf
        isLeaf := fun v ↦ decide (v.val < k)
        label := fun v ↦ if hv : v.val < k then e ⟨v.val, hv⟩ else e ⟨0, by omega⟩
        leftChild := fun v ↦
          if hv : v.val < k then v
          else if h0 : v.val = k then ⟨0, by omega⟩
          else ⟨v.val - 1, by omega⟩
        rightChild := fun v ↦
          if hv : v.val < k then v
          else ⟨v.val - k + 1, by omega⟩
        leftChild_lt := fun v hv ↦ by
          simp only [decide_eq_false_iff_not, not_lt] at hv
          have hnk : ¬ v.val < k := by omega
          simp only [hnk, ↓reduceDIte]
          split_ifs <;> dsimp <;> omega
        rightChild_lt := fun v hv ↦ by
          simp only [decide_eq_false_iff_not, not_lt] at hv
          have hnk : ¬ v.val < k := by omega
          simp only [hnk, ↓reduceDIte]
          omega }
    refine ⟨D, ⟨?_, ?_, ?_⟩, by dsimp only [D, sz]; omega⟩
    · intro ⟨x, y⟩ _
      refine ⟨Set.mem_univ x, ?_⟩
      obtain ⟨b, hb⟩ := hcov_all y
      change y ∈ colOf D.root
      dsimp only [colOf]
      rw [D.val_root]
      have hroot_ge : ¬ D.size - 1 < k := by dsimp [D, sz]; omega
      simp only [hroot_ge, ↓reduceDIte, Set.mem_iUnion, exists_prop]
      exact ⟨b, by dsimp [D, sz]; have := b.isLt; omega, hb⟩
    · intro v hv ⟨x, y⟩ ⟨⟨_, hy⟩, _⟩
      simp only [D, decide_eq_false_iff_not, not_lt] at hv
      have hnk : ¬ v.val < k := by omega
      simp only [D, colOf, hnk, ↓reduceDIte, Set.mem_iUnion, exists_prop] at hy
      obtain ⟨b, hble, hyb⟩ := hy
      by_cases hlast : b.val = v.val - k + 1
      · right
        refine ⟨Set.mem_univ x, ?_⟩
        have hlt : v.val - k + 1 < k := by have := v.isLt; dsimp [D, sz] at this; omega
        simp only [D, colOf, hnk, ↓reduceDIte, hlt]
        have hb_eq : (⟨v.val - k + 1, hlt⟩ : Fin k) = b := Fin.ext hlast.symm
        rwa [hb_eq]
      · left
        refine ⟨Set.mem_univ x, ?_⟩
        by_cases hv0 : v.val = k
        · have hbval : b.val = 0 := by omega
          have hb0 : b = ⟨0, by omega⟩ := Fin.ext hbval
          rw [hb0] at hyb
          have h0lt : (0 : ℕ) < k := by omega
          simpa [D, colOf, hnk, hv0, h0lt] using hyb
        · have hprev_nk : ¬ v.val - 1 < k := by omega
          simp only [D, colOf, hnk, hv0, ↓reduceDIte, hprev_nk, Set.mem_iUnion, exists_prop]
          exact ⟨b, by omega, hyb⟩
    · intro v hv ⟨x, y⟩ ⟨⟨_, hy⟩, _⟩
      simp only [D, decide_eq_true_eq] at hv
      simp only [D, colOf, hv, ↓reduceDIte, colGood, Set.mem_ofPred_eq] at hy
      simp only [D, hv, ↓reduceDIte, composeInd_iff, lowFreqRel, indGadgetN_coord]
      have hcard_le : (Finset.univ.filter fun i : Fin n ↦ y i (x i) = e ⟨v.val, hv⟩).card ≤
          (Finset.univ.filter fun q : Fin n × Fin m ↦ y q.1 q.2 = e ⟨v.val, hv⟩).card := by
        let inj : Fin n → Fin n × Fin m := fun i ↦ (i, x i)
        have hinj : Function.Injective inj := fun _ _ h ↦ congrArg Prod.fst h
        calc (Finset.univ.filter fun i : Fin n ↦ y i (x i) = e ⟨v.val, hv⟩).card
            = ((Finset.univ.filter fun i : Fin n ↦ y i (x i) = e ⟨v.val, hv⟩).image inj).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.filter fun q : Fin n × Fin m ↦ y q.1 q.2 = e ⟨v.val, hv⟩).card := by
              refine Finset.card_le_card fun q hq ↦ ?_
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact hcard_le.trans hy

end Papers.lipics_ccc_2025_36
