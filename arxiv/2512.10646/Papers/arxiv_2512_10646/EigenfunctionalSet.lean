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

public import Papers.arxiv_2512_10646.OrderIdeal
public import Papers.arxiv_2512_10646.WeakAlgDual

/-!
# Eigenfunctional Sets on Semigroup Orbit Ideals

This module defines the set `eigenfunctionalSet` (`E(S)`) of normalized positive eigenfunctionals
on the orbit ideal `semigroupOrbitIdeal S v` with eigenvalues in `[0, 1]`, defines the associated
eigenvalue map `eigenvalueOf`, and proves its weak-* closedness and compactness for arbitrary
subsemigroups `S ≤ Module.End ℝ V` of positive linear maps.

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

* `eigenfunctionalSet`, `mem_eigenfunctionalSet_iff`: the weak-* compact set `E(S)` of positive
  eigenfunctionals on `semigroupOrbitIdeal S v` with multiplicative eigenvalues in `[0, 1]`.
* `eigenvalueOf`, `eigenvalueOf_nonneg`, `eigenvalueOf_le_one`, `eigenvalueOf_mul`: the
  associated eigenvalue map `T ↦ J(T v)` as a semigroup homomorphism `S → [0, 1]`.
* `isClosed_eigenfunctionalSet`, `isCompact_eigenfunctionalSet`: weak-* closedness and
  compactness of `eigenfunctionalSet` in `WeakAlgDual (semigroupOrbitIdeal S v)`.

## References

* N. Monod, *Eigenfunctionals for positive operators*, `arXiv:2512.10646v5`,
  `eigenform_final.tex`, Section 2, lines 474–486, 490.
-/

@[expose] public section

namespace Papers.arxiv_2512_10646

open Set

section EigenfunctionalSet

variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [Module ℝ V]
  [PosSMulMono ℝ V]

/-- The set `E(S)` of normalized positive linear eigenfunctionals `J` on `semigroupOrbitIdeal S v`
satisfying `J(v) = 1`, `J(T v) ≤ 1`, and `J(T u) = J(T v) * J(u)` for all `T ∈ S` and
`u ∈ semigroupOrbitIdeal S v`. -/
def eigenfunctionalSet {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v) :
    Set (WeakAlgDual (semigroupOrbitIdeal S v)) :=
  {J : WeakAlgDual (semigroupOrbitIdeal S v) |
    J ∈ WeakAlgDual.positiveCone (semigroupOrbitIdeal S v) ∧
    J ⟨v, mem_semigroupOrbitIdeal_self S v⟩ = 1 ∧
    (∀ T : S, J ⟨T.1 v, mem_orderIdeal_of_mem ⟨T.1, Or.inr T.2, rfl⟩⟩ ≤ 1) ∧
    ∀ (T : S) (u : semigroupOrbitIdeal S v),
      J (restrictSemigroupOrbitIdeal hpos hv (mem_adjoinOne_of_mem T.2) u) =
        J ⟨T.1 v, mem_orderIdeal_of_mem ⟨T.1, Or.inr T.2, rfl⟩⟩ * J u}

/-- Membership characterization for `eigenfunctionalSet`. -/
@[simp, grind =]
theorem mem_eigenfunctionalSet_iff {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v)
    {J : WeakAlgDual (semigroupOrbitIdeal S v)} :
    J ∈ eigenfunctionalSet hpos hv ↔
      J ∈ WeakAlgDual.positiveCone (semigroupOrbitIdeal S v) ∧
      J ⟨v, mem_semigroupOrbitIdeal_self S v⟩ = 1 ∧
      (∀ T : S, J ⟨T.1 v, mem_orderIdeal_of_mem ⟨T.1, Or.inr T.2, rfl⟩⟩ ≤ 1) ∧
      ∀ (T : S) (u : semigroupOrbitIdeal S v),
        J (restrictSemigroupOrbitIdeal hpos hv (mem_adjoinOne_of_mem T.2) u) =
          J ⟨T.1 v, mem_orderIdeal_of_mem ⟨T.1, Or.inr T.2, rfl⟩⟩ * J u :=
  Iff.rfl

/-- The eigenvalue `t(T) = J(T v)` attached to `T ∈ S` by a functional `J` on
`semigroupOrbitIdeal S v`. -/
def eigenvalueOf {S : Subsemigroup (Module.End ℝ V)} {v : V}
    (J : WeakAlgDual (semigroupOrbitIdeal S v)) (T : S) : ℝ :=
  J ⟨T.1 v, mem_orderIdeal_of_mem ⟨T.1, Or.inr T.2, rfl⟩⟩

/-- Every functional in `eigenfunctionalSet` has nonnegative eigenvalues `0 ≤ J(T v)`. -/
theorem eigenvalueOf_nonneg {S : Subsemigroup (Module.End ℝ V)}
    {hpos : ∀ T ∈ S, Monotone T} {v : V} {hv : 0 ≤ v}
    {J : WeakAlgDual (semigroupOrbitIdeal S v)} (hJ : J ∈ eigenfunctionalSet hpos hv) (T : S) :
    0 ≤ eigenvalueOf J T := by
  refine hJ.1 _ ?_
  change (0 : V) ≤ T.1 v
  simpa only [map_zero] using hpos T.1 T.2 hv

/-- Every functional in `eigenfunctionalSet` has eigenvalues bounded above by `1`. -/
theorem eigenvalueOf_le_one {S : Subsemigroup (Module.End ℝ V)}
    {hpos : ∀ T ∈ S, Monotone T} {v : V} {hv : 0 ≤ v}
    {J : WeakAlgDual (semigroupOrbitIdeal S v)} (hJ : J ∈ eigenfunctionalSet hpos hv) (T : S) :
    eigenvalueOf J T ≤ 1 :=
  hJ.2.2.1 T

/-- The eigenvalue map `T ↦ J(T v)` of any `J ∈ eigenfunctionalSet` is a semigroup homomorphism
`S → ℝ`. -/
theorem eigenvalueOf_mul {S : Subsemigroup (Module.End ℝ V)}
    {hpos : ∀ T ∈ S, Monotone T} {v : V} {hv : 0 ≤ v}
    {J : WeakAlgDual (semigroupOrbitIdeal S v)} (hJ : J ∈ eigenfunctionalSet hpos hv)
    (T₁ T₂ : S) :
    eigenvalueOf J (T₁ * T₂) = eigenvalueOf J T₁ * eigenvalueOf J T₂ := by
  have heq : (⟨(T₁ * T₂).1 v, mem_orderIdeal_of_mem ⟨(T₁ * T₂).1, Or.inr (T₁ * T₂).2, rfl⟩⟩ :
      semigroupOrbitIdeal S v) =
      restrictSemigroupOrbitIdeal hpos hv (mem_adjoinOne_of_mem T₁.2)
        ⟨T₂.1 v, mem_orderIdeal_of_mem ⟨T₂.1, Or.inr T₂.2, rfl⟩⟩ := by
    ext
    rfl
  dsimp only [eigenvalueOf]
  rw [heq]
  exact hJ.2.2.2 T₁ ⟨T₂.1 v, mem_orderIdeal_of_mem ⟨T₂.1, Or.inr T₂.2, rfl⟩⟩

/-- `eigenfunctionalSet` is weak-* closed in `WeakAlgDual (semigroupOrbitIdeal S v)`. -/
theorem isClosed_eigenfunctionalSet {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v) :
    IsClosed (eigenfunctionalSet hpos hv) := by
  let v₀ : semigroupOrbitIdeal S v := ⟨v, mem_semigroupOrbitIdeal_self S v⟩
  let orb (T : S) : semigroupOrbitIdeal S v :=
    ⟨T.1 v, mem_orderIdeal_of_mem ⟨T.1, Or.inr T.2, rfl⟩⟩
  have heq : eigenfunctionalSet hpos hv =
      (WeakAlgDual.positiveCone (semigroupOrbitIdeal S v) :
        Set (WeakAlgDual (semigroupOrbitIdeal S v))) ∩
      {J | J v₀ = 1} ∩
      (⋂ T : S, {J : WeakAlgDual (semigroupOrbitIdeal S v) | J (orb T) ≤ 1}) ∩
      (⋂ (T : S) (u : semigroupOrbitIdeal S v),
        {J : WeakAlgDual (semigroupOrbitIdeal S v) |
          J (restrictSemigroupOrbitIdeal hpos hv (mem_adjoinOne_of_mem T.2) u) =
            J (orb T) * J u}) := by
    ext J
    simp only [mem_eigenfunctionalSet_iff, mem_inter_iff, SetLike.mem_coe, mem_ofPred_eq,
      mem_iInter, and_assoc]
    rfl
  rw [heq]
  refine (((WeakAlgDual.isClosed_positiveCone.inter
    (isClosed_eq (WeakAlgDual.eval_continuous v₀) continuous_const)).inter
    (isClosed_iInter fun T ↦
      isClosed_le (WeakAlgDual.eval_continuous (orb T)) continuous_const)).inter
    (isClosed_iInter fun T ↦ isClosed_iInter fun u ↦ isClosed_eq ?_ ?_))
  · exact WeakAlgDual.eval_continuous _
  · exact (WeakAlgDual.eval_continuous (orb T)).mul (WeakAlgDual.eval_continuous u)

/-- `eigenfunctionalSet` is weak-* compact in `WeakAlgDual (semigroupOrbitIdeal S v)`. -/
theorem isCompact_eigenfunctionalSet {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v) :
    IsCompact (eigenfunctionalSet hpos hv) := by
  refine WeakAlgDual.isCompact_of_isClosed_of_forall_exists_abs_le
    (isClosed_eigenfunctionalSet hpos hv) fun u ↦ ?_
  have horb_nonneg : ∀ a ∈ semigroupOrbit S v, 0 ≤ a :=
    fun _ h ↦ monoidOrbit_nonneg (fun _ hT ↦ adjoinOne_monotone hpos hT) hv h
  obtain ⟨q, a, ha, h1, h2⟩ := (mem_orderIdeal_iff_exists_fin horb_nonneg).mp u.2
  have ha_mem : ∀ i : Fin q, a i ∈ semigroupOrbitIdeal S v :=
    fun i ↦ mem_orderIdeal_of_mem (ha i)
  refine ⟨(q : ℝ), fun J hJ ↦ ?_⟩
  have hterm : ∀ i : Fin q, J ⟨a i, ha_mem i⟩ ≤ 1 := by
    intro i
    rcases ha i with ⟨T, rfl | hTS, hTeq⟩
    · have hveq : (⟨a i, ha_mem i⟩ : semigroupOrbitIdeal S v) =
          ⟨v, mem_semigroupOrbitIdeal_self S v⟩ := by
        ext
        exact hTeq.symm
      rw [hveq, hJ.2.1]
    · have hteq : (⟨a i, ha_mem i⟩ : semigroupOrbitIdeal S v) =
          ⟨T v, mem_orderIdeal_of_mem ⟨T, Or.inr hTS, rfl⟩⟩ := by
        ext
        exact hTeq.symm
      rw [hteq]
      exact hJ.2.2.1 ⟨T, hTS⟩
  let s : semigroupOrbitIdeal S v :=
    ⟨∑ i, a i, (semigroupOrbitIdeal S v).sum_mem fun i _ ↦ ha_mem i⟩
  have hs_eq : s = ∑ i : Fin q, (⟨a i, ha_mem i⟩ : semigroupOrbitIdeal S v) := by
    ext
    simp [s]
  calc
    |J u| ≤ J s := WeakAlgDual.abs_apply_le_of_mem_positiveCone hJ.1 h1 h2
    _ = ∑ i : Fin q, J ⟨a i, ha_mem i⟩ := by rw [hs_eq, map_sum]
    _ ≤ ∑ _i : Fin q, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (q : ℝ) := by simp

end EigenfunctionalSet

end Papers.arxiv_2512_10646
