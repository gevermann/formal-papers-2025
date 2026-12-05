module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2512_10646.OrderIdeal

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples for Remark 1 (Non-Singularity and Global Extension)

This module formalizes Remark 1 of Monod (`arXiv:2512.10646v5`),
demonstrating that the non-singularity assumption and the restriction to the orbit ideal in
Theorem A cannot be dropped (Example 1,
showing the necessity of order-boundedness, lives in `Papers.arxiv_2512_10646.ExampleNoKR`):

1. **Failure without non-singularity**:
   On the lexicographic space `Lex (ℤ →₀ ℝ)`, every positive linear functional on the space
   is identically zero (`not_isNonsingular_lexFinsuppInt`,
   `no_nonzero_positiveLinearMap_lexFinsuppInt`).
2. **Failure of global extension to `V` and non-uniqueness of eigenvalues `t ≥ 0`**:
   For the right shift `T` on `ℓ^∞(ℤ, ℝ)` and `v = δ_0`, the orbit is order-bounded, the orbit
   ideal `orbitIdeal T δ_0` consists of finitely supported sequences supported on `ℕ`, every
   `t ≥ 0` arises as an eigenvalue on `orbitIdeal T δ_0`, and no positive eigenfunctional extends
   to all of `ℓ^∞(ℤ, ℝ)`.

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

* `Order.instIsNonsingularBoundedContinuousFunction`: non-singularity of bounded continuous
  function spaces `α →ᵇ ℝ` (including `ℓ^∞(ℤ, ℝ) = ℤ →ᵇ ℝ`).
* `not_isNonsingular_lexFinsuppInt`, `no_nonzero_positiveLinearMap_lexFinsuppInt`: Remark 1,
  failure without non-singularity.
* `rightShiftLinfInt`, `orbitBounded_rightShiftLinfInt`, `mem_orbitIdeal_rightShiftLinfInt_iff`,
  `exists_eigenfunctional_rightShiftLinfInt_of_nonneg`,
  `no_global_eigenfunctional_rightShiftLinfInt`: Remark 1, right shift on
  `ℓ^∞(ℤ, ℝ)` admitting eigenfunctionals for all `t ≥ 0` on the orbit ideal but none on all of
  `ℓ^∞(ℤ, ℝ)`.

## References

* N. Monod, *Eigenfunctionals for positive operators*, `arXiv:2512.10646v5`, Section 1, Remark 1
  (`\label{rem:KR}`, `eigenform_final.tex`, lines 235–241;
  Example 1, lines 282–301, is formalized in
  `Papers.arxiv_2512_10646.ExampleNoKR`).
-/

@[expose] public section

namespace Papers.arxiv_2512_10646

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Order

/-- Any space of bounded continuous real-valued functions `α →ᵇ ℝ` with the pointwise order
is non-singular over `ℝ` (including `ℓ^∞(ℤ, ℝ) = ℤ →ᵇ ℝ`). -/
instance instIsNonsingularBoundedContinuousFunction
    {α : Type*} [TopologicalSpace α] : IsNonsingular ℝ (α →ᵇ ℝ) where
  exists_positiveLinearMap_ne_zero f hf := by
    have hne : (f : α → ℝ) ≠ 0 := fun h ↦ hf.ne' (BoundedContinuousFunction.ext (congrFun h))
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    refine ⟨{ toLinearMap :=
                { toFun := fun g ↦ g a
                  map_add' := fun _ _ ↦ rfl
                  map_smul' := fun _ _ ↦ rfl }
              monotone' := fun _ _ h ↦ h a }, ha⟩

end Order

/-! ### 1. Remark 1 (part 1): Failure without non-singularity -/

section LexCounterexample

/-- Scalar multiplication by nonnegative reals is monotone on `Lex (ℤ →₀ ℝ)`. -/
theorem posSMulMono_lexFinsuppInt : PosSMulMono ℝ (Lex (ℤ →₀ ℝ)) where
  smul_le_smul_of_nonneg_left c hc f g hfg := by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    · rcases eq_or_lt_of_le hfg with rfl | hlt
      · exact le_rfl
      · refine le_of_lt ?_
        obtain ⟨k, heq_k, hlt_k⟩ := Finsupp.Lex.lt_iff.mp hlt
        refine Finsupp.Lex.lt_iff.mpr ⟨k, ?_, ?_⟩
        · intro j hj
          change c * (ofLex f) j = c * (ofLex g) j
          rw [heq_k j hj]
        · change c * (ofLex f) k < c * (ofLex g) k
          exact mul_lt_mul_of_pos_left hlt_k hc_pos

private lemma lex_single_pos (n : ℤ) :
    (0 : Lex (ℤ →₀ ℝ)) < toLex (Finsupp.single n (1 : ℝ)) := by
  refine Finsupp.Lex.lt_iff.mpr ⟨n, ?_, ?_⟩
  · intro j hj
    change (0 : ℝ) = (Finsupp.single n (1 : ℝ)) j
    simp [ne_of_lt hj]
  · change (0 : ℝ) < (Finsupp.single n (1 : ℝ)) n
    simp

private lemma lex_nsmul_single_le_prev (n : ℤ) (k : ℕ) :
    k • toLex (Finsupp.single n (1 : ℝ)) ≤ toLex (Finsupp.single (n - 1) (1 : ℝ)) := by
  refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨n - 1, ?_, ?_⟩)
  · intro j hj
    have hjn : n ≠ j := by linarith
    have hjn1 : n - 1 ≠ j := ne_of_gt hj
    change (k • Finsupp.single n (1 : ℝ)) j = (Finsupp.single (n - 1) (1 : ℝ)) j
    simp [nsmul_eq_mul, hjn, hjn1]
  · change (k • Finsupp.single n (1 : ℝ)) (n - 1) < (Finsupp.single (n - 1) (1 : ℝ)) (n - 1)
    simp [nsmul_eq_mul]

/-- Every positive linear functional on `Lex (ℤ →₀ ℝ)` is identically zero. -/
theorem lexFinsuppInt_positiveLinearMap_eq_zero
    (φ : Lex (ℤ →₀ ℝ) →ₚ[ℝ] ℝ) : φ = 0 := by
  have hsingle : ∀ n : ℤ, φ (toLex (Finsupp.single n (1 : ℝ))) = 0 := by
    intro n
    have hnonneg : 0 ≤ φ (toLex (Finsupp.single n (1 : ℝ))) :=
      φ.map_nonneg (lex_single_pos n).le
    have hle : φ (toLex (Finsupp.single n (1 : ℝ))) ≤ 0 := by
      by_contra! hpos
      obtain ⟨k, hk⟩ := exists_nat_gt (φ (toLex (Finsupp.single (n - 1) (1 : ℝ))) /
        φ (toLex (Finsupp.single n (1 : ℝ))))
      have h1 : (k : ℝ) * φ (toLex (Finsupp.single n (1 : ℝ))) ≤
          φ (toLex (Finsupp.single (n - 1) (1 : ℝ))) := by
        have hm : φ (k • toLex (Finsupp.single n (1 : ℝ))) ≤
            φ (toLex (Finsupp.single (n - 1) (1 : ℝ))) :=
          φ.monotone' (lex_nsmul_single_le_prev n k)
        simpa only [map_nsmul, nsmul_eq_mul] using hm
      have h2 := (div_lt_iff₀ hpos).mp hk
      linarith
    exact le_antisymm hle hnonneg
  ext f
  change φ (toLex (ofLex f)) = 0
  induction (ofLex f) using Finsupp.induction_linear with
  | zero => exact map_zero φ
  | add g₁ g₂ ih₁ ih₂ =>
    change φ (toLex g₁ + toLex g₂) = 0
    rw [map_add, ih₁, ih₂, add_zero]
  | single n c =>
    have heq : (toLex (Finsupp.single n c) : Lex (ℤ →₀ ℝ)) =
        c • toLex (Finsupp.single n (1 : ℝ)) := by
      apply ofLex.injective
      ext m
      simp [Finsupp.single_apply]
    rw [heq, map_smul, hsingle n, smul_zero]

/-- `Lex (ℤ →₀ ℝ)` is not non-singular. -/
theorem not_isNonsingular_lexFinsuppInt :
    ¬ Order.IsNonsingular ℝ (Lex (ℤ →₀ ℝ)) := by
  intro h
  obtain ⟨φ, hφ⟩ := h.exists_positiveLinearMap_ne_zero (lex_single_pos 0)
  rw [lexFinsuppInt_positiveLinearMap_eq_zero φ] at hφ
  exact hφ rfl

/-- Without the non-singularity assumption, there does not exist any non-zero positive linear
functional on `Lex (ℤ →₀ ℝ)` at all. -/
theorem no_nonzero_positiveLinearMap_lexFinsuppInt :
    IsEmpty {φ : Lex (ℤ →₀ ℝ) →ₚ[ℝ] ℝ // φ ≠ 0} :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ (lexFinsuppInt_positiveLinearMap_eq_zero φ)⟩

end LexCounterexample

/-! ### 2. Remark 1 (part 2): Right shift on `ℓ^∞(ℤ, ℝ)` -/

section RightShiftLinf

scoped instance instPosSMulMonoBcfInt :
    PosSMulMono ℝ (ℤ →ᵇ ℝ) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg i := mul_le_mul_of_nonneg_left (hfg i) hc

/-- The right-shift positive linear operator `(T u)(n) = u(n - 1)` on `ℓ^∞(ℤ, ℝ)`. -/
noncomputable def rightShiftLinfInt :
    (ℤ →ᵇ ℝ) →ₚ[ℝ] (ℤ →ᵇ ℝ) where
  toLinearMap :=
    { toFun := fun u ↦ u.compContinuous ⟨fun n : ℤ ↦ n - 1, continuous_of_discreteTopology⟩
      map_add' := fun _ _ ↦ by ext n; simp
      map_smul' := fun _ _ ↦ by ext n; simp }
  monotone' _ _ h i := h (i - 1)

@[simp, grind =]
theorem rightShiftLinfInt_apply (u : ℤ →ᵇ ℝ) (n : ℤ) :
    rightShiftLinfInt u n = u (n - 1) :=
  rfl

/-- The standard basis vector `δ_0` in `ℓ^∞(ℤ, ℝ)`. -/
noncomputable def deltaZeroLinfInt : ℤ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0) 1
    (fun n m ↦ by split_ifs <;> norm_num [Real.dist_eq])

@[simp, grind =]
theorem deltaZeroLinfInt_apply (n : ℤ) :
    deltaZeroLinfInt n = if n = 0 then (1 : ℝ) else 0 :=
  rfl

theorem deltaZeroLinfInt_pos : (0 : ℤ →ᵇ ℝ) < deltaZeroLinfInt := by
  refine lt_of_le_of_ne (fun n ↦ ?_) (fun h ↦ ?_)
  · change (0 : ℝ) ≤ deltaZeroLinfInt n
    rw [deltaZeroLinfInt_apply]
    split_ifs <;> norm_num
  · have h0 : (0 : ℤ →ᵇ ℝ) 0 = deltaZeroLinfInt 0 :=
      congrArg (fun f : ℤ →ᵇ ℝ ↦ f 0) h
    rw [zero_apply, deltaZeroLinfInt_apply,
      ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at h0
    norm_num at h0

theorem rightShiftLinfInt_iterate_deltaZero (k : ℕ) (n : ℤ) :
    ((rightShiftLinfInt^[k]) deltaZeroLinfInt) n = if n = (k : ℤ) then 1 else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', rightShiftLinfInt_apply, ih (n - 1)]
    congr 1
    exact propext ⟨fun h ↦ by rw [Nat.cast_add, Nat.cast_one]; omega,
      fun h ↦ by rw [Nat.cast_add, Nat.cast_one] at h; omega⟩

/-- The forward orbit of `δ_0` under `rightShiftLinfInt` is order-bounded above in `ℓ^∞(ℤ, ℝ)`
by the constant sequence `1`. -/
theorem orbitBounded_rightShiftLinfInt :
    BddAbove (orbit rightShiftLinfInt deltaZeroLinfInt) := by
  refine ⟨BoundedContinuousFunction.const ℤ (1 : ℝ), ?_⟩
  rintro _ ⟨k, rfl⟩ n
  change ((rightShiftLinfInt^[k]) deltaZeroLinfInt) n ≤
    BoundedContinuousFunction.const ℤ (1 : ℝ) n
  rw [rightShiftLinfInt_iterate_deltaZero, BoundedContinuousFunction.const_apply]
  split_ifs <;> norm_num

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x t ih => rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- Characterization of the orbit ideal `orbitIdeal rightShiftLinfInt deltaZeroLinfInt`: it
consists precisely of the sequences in `ℓ^∞(ℤ, ℝ)` vanishing on negative integers and having
finite support on `ℕ`. -/
theorem mem_orbitIdeal_rightShiftLinfInt_iff {u : ℤ →ᵇ ℝ} :
    u ∈ orbitIdeal rightShiftLinfInt deltaZeroLinfInt ↔
      (∀ n : ℤ, n < 0 → u n = 0) ∧ {k : ℕ | u k ≠ 0}.Finite := by
  rw [orbitIdeal_def,
    mem_orderIdeal_iff_exists_fin (fun _ h ↦ orbit_nonneg deltaZeroLinfInt_pos.le h)]
  constructor
  · rintro ⟨q, a, ha, h1, h2⟩
    choose idx hidx using ha
    let S : Finset ℕ := Finset.univ.image idx
    have hvanish : ∀ n : ℤ, (∀ k ∈ S, n ≠ (k : ℤ)) → u n = 0 := by
      intro n hn
      have hsum_zero : (∑ i : Fin q, a i) n = 0 := by
        rw [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← hidx i, rightShiftLinfInt_iterate_deltaZero]
        exact ite_eq_right_iff.mpr fun h ↦
          absurd h (hn (idx i) (Finset.mem_image_of_mem idx (Finset.mem_univ i)))
      have hlo : 0 ≤ u n := by
        have := h1 n
        change (-∑ i : Fin q, a i) n ≤ u n at this
        rw [FunLike.coe_neg, Pi.neg_apply, hsum_zero, neg_zero] at this
        exact this
      have hhi : u n ≤ 0 := (h2 n).trans_eq hsum_zero
      exact le_antisymm hhi hlo
    refine ⟨fun n hn ↦ hvanish n fun k _ hnk ↦ by omega, ?_⟩
    refine (S.finite_toSet).subset fun k hk ↦ ?_
    by_contra hkS
    exact hk (hvanish k fun m hm hkm ↦ hkS ((Nat.cast_injective hkm) ▸ hm))
  · rintro ⟨hneg, hfin⟩
    let S : Finset ℕ := hfin.toFinset
    let C : ℝ := max 1 (‖u‖)
    let N : ℕ := Nat.ceil C
    let L : List (ℤ →ᵇ ℝ) :=
      (S.toList.flatMap fun k ↦ List.replicate N ((rightShiftLinfInt^[k]) deltaZeroLinfInt))
    have hL_mem : ∀ w ∈ L, w ∈ orbit rightShiftLinfInt deltaZeroLinfInt := by
      intro w hw
      rw [List.mem_flatMap] at hw
      obtain ⟨k, _, hrep⟩ := hw
      rw [List.mem_replicate] at hrep
      exact ⟨k, hrep.2.symm⟩
    have hL_eval : ∀ n : ℤ, L.sum n =
        if ∃ k ∈ S, (k : ℤ) = n then (N : ℝ) else 0 := by
      intro n
      have hsum_map : ∀ l : List (ℤ →ᵇ ℝ), l.sum n = (l.map fun w ↦ w n).sum := by
        intro l
        induction l with
        | nil =>
          rw [List.sum_nil, zero_apply, List.map_nil, List.sum_nil]
        | cons w t ih =>
          rw [List.sum_cons, List.map_cons, List.sum_cons, add_apply, ih]
      rw [hsum_map]
      dsimp only [L]
      rw [List.map_flatMap, list_sum_flatMap]
      have hterm : ∀ k : ℕ,
          ((List.replicate N ((rightShiftLinfInt^[k]) deltaZeroLinfInt)).map
            fun w ↦ w n).sum = if n = (k : ℤ) then (N : ℝ) else 0 := by
        intro k
        rw [List.map_replicate, List.sum_replicate, rightShiftLinfInt_iterate_deltaZero,
          nsmul_eq_mul]
        split_ifs <;> simp
      simp_rw [hterm]
      have hnodup : S.toList.Nodup := Finset.nodup_toList S
      have hiff : (∃ k ∈ S, (k : ℤ) = n) ↔ (∃ k ∈ S.toList, (k : ℤ) = n) := by simp
      rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      generalize S.toList = l at hnodup
      induction l with
      | nil => simp
      | cons k t ih =>
        rw [List.nodup_cons] at hnodup
        rw [List.map_cons, List.sum_cons, ih hnodup.2]
        by_cases hnk : n = (k : ℤ)
        · subst hnk
          have hnot : ¬ ∃ m ∈ t, (m : ℤ) = (k : ℤ) := by
            rintro ⟨m, hm, hmk⟩
            obtain rfl := Nat.cast_injective hmk
            exact hnodup.1 hm
          have hex_cons : ∃ m ∈ (k :: t), (m : ℤ) = (k : ℤ) := ⟨k, List.mem_cons_self, rfl⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
            ite_eq_left_iff.mpr fun h ↦ absurd hex_cons h, add_zero]
        · have hnot : ¬ (∃ m ∈ t, (m : ℤ) = n) ↔ ¬ (∃ m ∈ k :: t, (m : ℤ) = n) := by
            simp [eq_comm, hnk]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk, zero_add]
          by_cases hex : ∃ m ∈ t, (m : ℤ) = n
          · have hex' : ∃ m ∈ k :: t, (m : ℤ) = n := by
              rcases hex with ⟨m, hm, rfl⟩
              exact ⟨m, List.mem_cons_of_mem k hm, rfl⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h,
              ite_eq_left_iff.mpr fun h ↦ absurd hex' h]
          · have hex' : ¬ ∃ m ∈ k :: t, (m : ℤ) = n := hnot.mp hex
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex,
              ite_eq_right_iff.mpr fun h ↦ absurd h hex']
    have hL_bound : ∀ n : ℤ, -(L.sum n) ≤ u n ∧ u n ≤ L.sum n := by
      intro n
      rw [hL_eval]
      by_cases hn_neg : n < 0
      · have hnot : ¬ ∃ k ∈ S, (k : ℤ) = n := by rintro ⟨k, _, rfl⟩; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hneg n hn_neg]
        simp
      · lift n to ℕ using not_lt.mp hn_neg
        by_cases hnS : n ∈ S
        · have hex : ∃ k ∈ S, (k : ℤ) = (n : ℤ) := ⟨n, hnS, rfl⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h]
          have habs : |u n| ≤ (N : ℝ) := by
            have h1 : |u n| ≤ ‖u‖ := by
              simpa [Real.norm_eq_abs] using
                BoundedContinuousFunction.norm_coe_le_norm u (n : ℤ)
            exact h1.trans ((le_max_right 1 ‖u‖).trans (Nat.le_ceil C))
          exact abs_le.mp habs
        · have hnot : ¬ ∃ k ∈ S, (k : ℤ) = (n : ℤ) := by
            rintro ⟨k, hk, hkn⟩
            obtain rfl := Nat.cast_injective hkn
            exact hnS hk
          have hu0 : u n = 0 := by
            by_contra hne
            exact hnS (hfin.mem_toFinset.mpr hne)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hu0]
          simp
    exact ⟨L.length, fun i ↦ L[i], fun i ↦ hL_mem _ (List.getElem_mem ..),
      fun n ↦ by simpa [Fin.sum_univ_getElem] using (hL_bound n).1,
      fun n ↦ by simpa [Fin.sum_univ_getElem] using (hL_bound n).2⟩

/-- For **every** real `t ≥ 0` (including `t > 1`), there exists a positive linear functional `J`
on `orbitIdeal rightShiftLinfInt deltaZeroLinfInt` with `J(δ_0) = 1` and `J(T u) = t * J(u)`
(`\label{rem:KR}` (ii)). -/
theorem exists_eigenfunctional_rightShiftLinfInt_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ∃ J : orbitIdeal rightShiftLinfInt deltaZeroLinfInt →ₚ[ℝ] ℝ,
      (∀ u : orbitIdeal rightShiftLinfInt deltaZeroLinfInt,
        J (restrictOrbitIdeal rightShiftLinfInt deltaZeroLinfInt_pos.le u) = t * J u) ∧
      J ⟨deltaZeroLinfInt, mem_orbitIdeal_self rightShiftLinfInt deltaZeroLinfInt⟩ = 1 := by
  classical
  let suppOf (u : orbitIdeal rightShiftLinfInt deltaZeroLinfInt) : Finset ℕ :=
    (mem_orbitIdeal_rightShiftLinfInt_iff.mp u.2).2.toFinset
  let evalSum (u : orbitIdeal rightShiftLinfInt deltaZeroLinfInt) : ℝ :=
    ∑ k ∈ suppOf u, t ^ k * (u.1 : ℤ → ℝ) k
  have heval_eq_of_subset :
      ∀ (u : orbitIdeal rightShiftLinfInt deltaZeroLinfInt) (F : Finset ℕ),
        suppOf u ⊆ F → evalSum u = ∑ k ∈ F, t ^ k * (u.1 : ℤ → ℝ) k := by
    intro u F hsub
    refine Finset.sum_subset hsub fun k _ hk ↦ ?_
    have hu0 : (u.1 : ℤ → ℝ) k = 0 := by
      by_contra hne
      exact hk ((mem_orbitIdeal_rightShiftLinfInt_iff.mp u.2).2.mem_toFinset.mpr hne)
    simp [hu0]
  let J : orbitIdeal rightShiftLinfInt deltaZeroLinfInt →ₚ[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := evalSum
          map_add' := fun u w ↦ by
            let F := suppOf u ∪ suppOf w
            have hFu : suppOf u ⊆ F := Finset.subset_union_left
            have hFw : suppOf w ⊆ F := Finset.subset_union_right
            have hFuw : suppOf (u + w) ⊆ F := by
              intro k hk
              have hne : (u.1 : ℤ → ℝ) k + (w.1 : ℤ → ℝ) k ≠ 0 := by
                have hk' :=
                  (mem_orbitIdeal_rightShiftLinfInt_iff.mp (u + w).2).2.mem_toFinset.mp hk
                simpa only [Set.mem_ofPred_eq, Submodule.coe_add, FunLike.coe_add,
                  Pi.add_apply] using hk'
              by_cases hku : (u.1 : ℤ → ℝ) k = 0
              · rw [hku, zero_add] at hne
                exact hFw ((mem_orbitIdeal_rightShiftLinfInt_iff.mp w.2).2.mem_toFinset.mpr hne)
              · exact hFu ((mem_orbitIdeal_rightShiftLinfInt_iff.mp u.2).2.mem_toFinset.mpr hku)
            rw [heval_eq_of_subset (u + w) F hFuw, heval_eq_of_subset u F hFu,
              heval_eq_of_subset w F hFw, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            change t ^ k * ((u.1 : ℤ → ℝ) k + (w.1 : ℤ → ℝ) k) =
              t ^ k * (u.1 : ℤ → ℝ) k + t ^ k * (w.1 : ℤ → ℝ) k
            ring
          map_smul' := fun c u ↦ by
            rw [heval_eq_of_subset (c • u) (suppOf u) (fun k hk ↦ by
              have hne : c * (u.1 : ℤ → ℝ) k ≠ 0 := by
                have hk' :=
                  (mem_orbitIdeal_rightShiftLinfInt_iff.mp (c • u).2).2.mem_toFinset.mp hk
                simpa only [Set.mem_ofPred_eq, Submodule.coe_smul, FunLike.coe_smul,
                  Pi.smul_apply, smul_eq_mul] using hk'
              exact (mem_orbitIdeal_rightShiftLinfInt_iff.mp u.2).2.mem_toFinset.mpr
                (right_ne_zero_of_mul hne))]
            simp only [RingHom.id_apply, evalSum, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            change t ^ k * (c * (u.1 : ℤ → ℝ) k) = c * (t ^ k * (u.1 : ℤ → ℝ) k)
            ring }
      monotone' := fun u w huw ↦ by
        let F := suppOf u ∪ suppOf w
        rw [heval_eq_of_subset u F Finset.subset_union_left,
          heval_eq_of_subset w F Finset.subset_union_right]
        exact Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (huw k) (pow_nonneg ht k) }
  refine ⟨J, fun u ↦ ?_, ?_⟩
  · let Tu := restrictOrbitIdeal rightShiftLinfInt deltaZeroLinfInt_pos.le u
    let F := (suppOf u).image (· + 1)
    have hFTu : suppOf Tu ⊆ F := by
      intro k hk
      have hne : rightShiftLinfInt u.1 (k : ℤ) ≠ 0 :=
        (mem_orbitIdeal_rightShiftLinfInt_iff.mp Tu.2).2.mem_toFinset.mp hk
      rw [rightShiftLinfInt_apply] at hne
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [Nat.cast_zero, zero_sub] at hne
        exact absurd ((mem_orbitIdeal_rightShiftLinfInt_iff.mp u.2).1 (-1) (by omega)) hne
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        refine Finset.mem_image.mpr ⟨m, ?_, rfl⟩
        have hm_eq : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [hm_eq] at hne
        exact (mem_orbitIdeal_rightShiftLinfInt_iff.mp u.2).2.mem_toFinset.mpr hne
    change evalSum Tu = t * evalSum u
    rw [heval_eq_of_subset Tu F hFTu, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ_injective h)]
    dsimp only [evalSum, Tu]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_eq : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    change t ^ (k + 1) * rightShiftLinfInt u.1 ((k + 1 : ℕ) : ℤ) =
      t * (t ^ k * (u.1 : ℤ → ℝ) k)
    rw [rightShiftLinfInt_apply, hk_eq, pow_succ']
    ring
  · let v₀ : orbitIdeal rightShiftLinfInt deltaZeroLinfInt :=
      ⟨deltaZeroLinfInt, mem_orbitIdeal_self rightShiftLinfInt deltaZeroLinfInt⟩
    change evalSum v₀ = 1
    rw [heval_eq_of_subset v₀ {0} (fun k hk ↦ by
      have hne : deltaZeroLinfInt (k : ℤ) ≠ 0 := by
        simpa only [Set.mem_ofPred_eq] using
          (mem_orbitIdeal_rightShiftLinfInt_iff.mp v₀.2).2.mem_toFinset.mp hk
      rw [deltaZeroLinfInt_apply] at hne
      split_ifs at hne with hk0
      · exact Finset.mem_singleton.mpr (Nat.cast_eq_zero.mp hk0)
      · exact absurd rfl hne)]
    simp [v₀]

/-- No positive linear functional `J` defined on **all** of `ℓ^∞(ℤ, ℝ)` can satisfy `J(δ_0) = 1`
and `J(T u) = t * J(u)` for any `t : ℝ`. -/
theorem no_global_eigenfunctional_rightShiftLinfInt :
    ∀ (J : (ℤ →ᵇ ℝ) →ₚ[ℝ] ℝ) (t : ℝ),
      J deltaZeroLinfInt = 1 →
      (∀ u : (ℤ →ᵇ ℝ), J (rightShiftLinfInt u) = t * J u) → False := by
  intro J t hJ0 hJeig
  have ht_nonneg : 0 ≤ t := by
    have h1 : 0 ≤ J (rightShiftLinfInt deltaZeroLinfInt) :=
      J.map_nonneg (rightShiftLinfInt.map_nonneg deltaZeroLinfInt_pos.le)
    rw [hJeig deltaZeroLinfInt, hJ0, mul_one] at h1
    exact h1
  let oneSeq : ℤ →ᵇ ℝ := BoundedContinuousFunction.const ℤ (1 : ℝ)
  have hiter : ∀ (k : ℕ) (u : ℤ →ᵇ ℝ),
      J ((rightShiftLinfInt^[k]) u) = t ^ k * J u := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply', hJeig, ih, pow_succ']
      ring
  rcases le_or_gt 1 t with ht1 | ht_lt1
  · obtain ⟨N, hN⟩ := exists_nat_gt (J oneSeq)
    have hsum_le :
        ∑ k ∈ Finset.range (N + 1), (rightShiftLinfInt^[k]) deltaZeroLinfInt ≤ oneSeq := by
      intro n
      change (∑ k ∈ Finset.range (N + 1), (rightShiftLinfInt^[k]) deltaZeroLinfInt) n ≤
        (BoundedContinuousFunction.const ℤ (1 : ℝ)) n
      rw [FunLike.coe_sum, Finset.sum_apply, BoundedContinuousFunction.const_apply]
      by_cases hn_nonneg : 0 ≤ n
      · lift n to ℕ using hn_nonneg
        by_cases hn_le : n ≤ N
        · have heq :
              ∑ k ∈ Finset.range (N + 1), ((rightShiftLinfInt^[k]) deltaZeroLinfInt) (n : ℤ) =
                ∑ k ∈ Finset.range (N + 1), if k = n then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [rightShiftLinfInt_iterate_deltaZero]
            simp [eq_comm]
          rw [heq, Finset.sum_ite_eq' (Finset.range (N + 1)) n (fun _ ↦ (1 : ℝ)),
            ite_eq_left_iff.mpr fun hnot ↦
              absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le)) hnot]
        · have heq :
              ∑ k ∈ Finset.range (N + 1), ((rightShiftLinfInt^[k]) deltaZeroLinfInt) (n : ℤ) =
                0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [rightShiftLinfInt_iterate_deltaZero, ite_eq_right_iff.mpr]
            intro hkn
            have hk_lt : k < N + 1 := Finset.mem_range.mp hk
            omega
          rw [heq]
          exact zero_le_one
      · have heq :
            ∑ k ∈ Finset.range (N + 1), ((rightShiftLinfInt^[k]) deltaZeroLinfInt) n = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [rightShiftLinfInt_iterate_deltaZero, ite_eq_right_iff.mpr]
          intro hkn
          omega
        rw [heq]
        exact zero_le_one
    have hJsum : (N + 1 : ℝ) ≤ J oneSeq := by
      have hm :
          J (∑ k ∈ Finset.range (N + 1), (rightShiftLinfInt^[k]) deltaZeroLinfInt) ≤ J oneSeq :=
        J.monotone' hsum_le
      rw [map_sum] at hm
      have hterm_ge : ∀ k ∈ Finset.range (N + 1),
          (1 : ℝ) ≤ J ((rightShiftLinfInt^[k]) deltaZeroLinfInt) := by
        intro k _
        rw [hiter k deltaZeroLinfInt, hJ0, mul_one]
        exact one_le_pow₀ ht1
      calc
        (N + 1 : ℝ) = ∑ _k ∈ Finset.range (N + 1), (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range (N + 1), J ((rightShiftLinfInt^[k]) deltaZeroLinfInt) :=
          Finset.sum_le_sum hterm_ge
        _ ≤ J oneSeq := hm
    linarith
  · have hJone_nonneg : 0 ≤ J oneSeq :=
      J.map_nonneg (fun n ↦ by simp [oneSeq])
    have htend : Tendsto (fun N : ℕ ↦ t ^ N * J oneSeq) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht_nonneg ht_lt1).mul_const (J oneSeq)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 1 zero_lt_one)
    let M : ℕ := max N₀ 1
    have hM_lt : t ^ M * J oneSeq < 1 := hN₀ M (le_max_left _ _)
    let w : ℤ →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfDiscrete
        (fun n : ℤ ↦ if -(M : ℤ) ≤ n ∧ n ≤ 0 then (1 : ℝ) else 0) 1
        (fun n m ↦ by split_ifs <;> norm_num [Real.dist_eq])
    have hw_le_one : w ≤ oneSeq := fun n ↦ by
      change w n ≤ oneSeq n
      simp only [w, oneSeq, BoundedContinuousFunction.mkOfDiscrete_apply,
        BoundedContinuousFunction.const_apply]
      split_ifs <;> norm_num
    have hshift_w : ∀ (k : ℕ) (n : ℤ),
        ((rightShiftLinfInt^[k]) w) n =
          if -(M : ℤ) + (k : ℤ) ≤ n ∧ n ≤ (k : ℤ) then 1 else 0 := by
      intro k
      induction k with
      | zero => intro n; simp [w]
      | succ k ih =>
        intro n
        rw [Function.iterate_succ_apply', rightShiftLinfInt_apply, ih (n - 1)]
        congr 1
        exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩
    have hdelta_le : deltaZeroLinfInt ≤ (rightShiftLinfInt^[M]) w := by
      intro n
      change deltaZeroLinfInt n ≤ ((rightShiftLinfInt^[M]) w) n
      rw [deltaZeroLinfInt_apply, hshift_w M n]
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exfalso; subst h1; omega
      · exact zero_le_one
      · exact le_rfl
    have h1_le : (1 : ℝ) ≤ t ^ M * J oneSeq := by
      calc
        (1 : ℝ) = J deltaZeroLinfInt := hJ0.symm
        _ ≤ J ((rightShiftLinfInt^[M]) w) := J.monotone' hdelta_le
        _ = t ^ M * J w := hiter M w
        _ ≤ t ^ M * J oneSeq :=
          mul_le_mul_of_nonneg_left (J.monotone' hw_le_one) (pow_nonneg ht_nonneg M)
    linarith

end RightShiftLinf

end Papers.arxiv_2512_10646
