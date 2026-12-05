module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaromir Viswanathan, Olivier Adjoua, César
   Feniou, Siwar Badreddine, Jean-Philip Piquemal, "An Optimized Construction of Lie Algebra
   Generator Pools for Variational Quantum Eigensolvers in Chemistry", arXiv:2511.22593,
   https://arxiv.org/abs/2511.22593, DOI: https://doi.org/10.1038/s42005-026-02879-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22593.GammaCongruence
public import Papers.arxiv_2511_22593.LiePrelims
public import Papers.arxiv_2511_22593.PauliStrings

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pauli-Pool Lower Bounds, Explicit `su(8)` MCP, and Majorana Path Closure

This module establishes the structural machinery behind the standing-hypothesis non-vacuity
witness and Case-2 refutations for Viswanathan–Adjoua–Feniou–Badreddine–Piquemal
(`arXiv:2511.22593`):

- Closure and exclusion principles for Pauli Lie algebras (`skewPauli_add_mem_lieClosure`,
  `lieClosure_le_span_of_closed_pred`, `skewPauli_not_mem_lieClosure_of_closed_pred`,
  `nondegenerate_pauliSympBilin`, `gammaMatrix_rank_eq_two_mul_of_span_eq_top`).
- **General `2N + 1` Pauli-pool lower bound (`main.tex:110`)**: `su_pauli_pool_card_ge`, proved
  via a binary quadratic form `q` whose `q = 1` locus is closed under nonzero commutators.
- **Explicit 7-element MCP of `su(8)` (`N = 3`)**: `su8MCP_complete`, `su8MCP_isMCP`,
  `su8MCP_gammaMatrix_rank`, and `standing_hypotheses_nonvacuous`.
- **Majorana path interval-sum closure**: `pathIntervalSums_closed`, proving symbolically for all
  `m` that contiguous interval sums along an anti-commutation path `P_m` are closed under
  anticommuting addition.
-/

public section

namespace Papers.arxiv_2511_22593

open Matrix Finset Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Closure and exclusion principles for Pauli Lie algebras -/

section ClosurePrinciples

/-- If `skewPauli N u` and `skewPauli N w` lie in `lieClosure ℝ A` and `pauliSymp u w = 1`,
then `skewPauli N (u + w)` also lies in `lieClosure ℝ A`. -/
theorem skewPauli_add_mem_lieClosure {N : ℕ}
    {A : Set (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)} {u w : PauliVec N}
    (hu : skewPauli N u ∈ lieClosure ℝ A) (hw : skewPauli N w ∈ lieClosure ℝ A)
    (h1 : pauliSymp u w = 1) :
    skewPauli N (u + w) ∈ lieClosure ℝ A := by
  obtain ⟨_, hlie, s, hs, hmul⟩ := skewPauli_lie_of_symp_one h1
  rw [lieClosure_eq_lieSpan] at hu hw ⊢
  have hbr : ⁅skewPauli N u, skewPauli N w⁆ ∈ LieSubalgebra.lieSpan ℝ _ A :=
    (LieSubalgebra.lieSpan ℝ _ A).lie_mem hu hw
  rw [hlie, hmul, smul_smul] at hbr
  have hinv : (2 * s : ℝ)⁻¹ * (2 * s) = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  have hscaled := (LieSubalgebra.lieSpan ℝ _ A).smul_mem (2 * s : ℝ)⁻¹ hbr
  rw [smul_smul, hinv, one_smul] at hscaled
  exact hscaled

/-- If a predicate `p : PauliVec N → Prop` is closed under anticommuting addition and holds on
every element of a Pauli pool `A`, then `lieClosure ℝ A` is contained in
`span_ℝ { skewPauli N u | p u }`. -/
theorem lieClosure_le_span_of_closed_pred {N : ℕ} (p : PauliVec N → Prop)
    (hclosed : ∀ u w, p u → p w → pauliSymp u w = 1 → p (u + w))
    {A : Set (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)}
    (hA : ∀ a ∈ A, ∃ u : PauliVec N, p u ∧ a = skewPauli N u) :
    lieClosure ℝ A ≤ Submodule.span ℝ { M | ∃ u : PauliVec N, p u ∧ M = skewPauli N u } := by
  let S : Set (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
    { M | ∃ u : PauliVec N, p u ∧ M = skewPauli N u }
  let K : LieSubalgebra ℝ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
    { Submodule.span ℝ S with
      lie_mem' := fun {x y} hx hy ↦ by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨u, hu, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨w, hw, rfl⟩
            rcases zmod2_eq_zero_or_one (pauliSymp u w) with h0 | h1
            · rw [skewPauli_lie_eq_zero_of_symp_zero h0]; exact Submodule.zero_mem _
            · obtain ⟨_, hlie, s, _, hmul⟩ := skewPauli_lie_of_symp_one h1
              rw [hlie, hmul, smul_smul]
              exact Submodule.smul_mem _ _
                (Submodule.subset_span ⟨u + w, hclosed u w hu hw h1, rfl⟩)
          · simp
          · intro y₁ y₂ _ _ hy₁ hy₂; rw [lie_add]; exact Submodule.add_mem _ hy₁ hy₂
          · intro c y' _ hy'; rw [lie_smul]; exact Submodule.smul_mem _ _ hy'
        · simp
        · intro x₁ x₂ _ _ hx₁ hx₂; rw [add_lie]; exact Submodule.add_mem _ hx₁ hx₂
        · intro c x' _ hx'; rw [smul_lie]; exact Submodule.smul_mem _ _ hx' }
  rw [lieClosure_eq_lieSpan]
  have hle : LieSubalgebra.lieSpan ℝ _ A ≤ K :=
    LieSubalgebra.lieSpan_le.mpr fun a ha ↦ Submodule.subset_span (hA a ha)
  exact hle

/-- Exclusion criterion: if `p : PauliVec N → Prop` is closed under anticommuting addition, holds
on every generator in `A`, and fails on `w`, then `skewPauli N w ∉ lieClosure ℝ A`. -/
theorem skewPauli_not_mem_lieClosure_of_closed_pred {N : ℕ} (p : PauliVec N → Prop)
    (hclosed : ∀ u w, p u → p w → pauliSymp u w = 1 → p (u + w))
    {A : Set (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)}
    (hA : ∀ a ∈ A, ∃ u : PauliVec N, p u ∧ a = skewPauli N u)
    {w : PauliVec N} (hw : ¬ p w) :
    skewPauli N w ∉ lieClosure ℝ A := by
  intro hmem
  have hspan := lieClosure_le_span_of_closed_pred p hclosed hA hmem
  have himg : skewPauli N w ∈ Submodule.span ℝ (skewPauli N '' { u : PauliVec N | p u }) := by
    convert hspan using 2
    ext M
    simp [eq_comm]
  exact (skewPauli_linearIndependent_real N).notMem_span_image hw himg

/-- The standard symplectic bilinear form `pauliSympBilin N` has trivial kernel (nondegenerate). -/
theorem pauliSymp_eq_zero_of_forall {N : ℕ} {v : PauliVec N}
    (hv : ∀ w : PauliVec N, pauliSymp v w = 0) : v = 0 := by
  ext i
  by_cases hi : i.1 < N
  · let k : Fin N := ⟨i.1, hi⟩
    have h0 := hv (pauliVecOfXZ 0 (Pi.single k 1))
    rw [pauliSymp_eq_dot, pauliXPart_pauliVecOfXZ, pauliZPart_pauliVecOfXZ,
      dotProduct_zero, add_zero, dotProduct_single, mul_one, pauliXPart_entry] at h0
    exact h0
  · let k : Fin N := ⟨i.1 - N, by omega⟩
    have h0 := hv (pauliVecOfXZ (Pi.single k 1) 0)
    rw [pauliSymp_eq_dot, pauliXPart_pauliVecOfXZ, pauliZPart_pauliVecOfXZ,
      dotProduct_zero, zero_add, dotProduct_single, mul_one, pauliZPart_entry] at h0
    have hidx : (⟨N + k.1, by omega⟩ : Fin (2 * N)) = i := by
      ext; dsimp [k]; omega
    rwa [hidx] at h0

/-- Any Pauli pool whose binary vectors span all of `𝔽₂^{2N}` has `Γ`-matrix rank `2N`. -/
theorem gammaMatrix_rank_eq_two_mul_of_span_eq_top {N m : ℕ} {v : Fin m → PauliVec N}
    (hspan : Submodule.span (ZMod 2) (Set.range v) = ⊤) :
    (gammaMatrix (fun i ↦ skewPauli N (v i))).rank = 2 * N := by
  rw [gammaMatrix_rank_eq_finrank_range_restrict, hspan]
  have hker : LinearMap.ker ((pauliSympBilin N).restrict (⊤ : Submodule (ZMod 2) (PauliVec N))) =
      ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, _⟩ hx
    apply Subtype.ext
    apply pauliSymp_eq_zero_of_forall
    intro y
    have hval := congrArg (fun f : (⊤ : Submodule (ZMod 2) (PauliVec N)) →ₗ[ZMod 2] ZMod 2 ↦
      f ⟨y, trivial⟩) (LinearMap.mem_ker.mp hx)
    simpa using hval
  have hadd := LinearMap.finrank_range_add_finrank_ker
    ((pauliSympBilin N).restrict (⊤ : Submodule (ZMod 2) (PauliVec N)))
  rw [hker, finrank_bot, add_zero, finrank_top, Module.finrank_fin_fun] at hadd
  exact hadd

end ClosurePrinciples

/-! ### General `2N + 1` Pauli-pool lower bound for `su(2^N)` (`N ≥ 2`) -/

section LowerBound

/-- **General `2N + 1` Pauli-pool lower bound (`main.tex:110`)**: for every `N ≥ 2`, any finite
complete pool `A ⊆ i P_N^*` of skew-Hermitian Pauli strings generating `su(2^N)` has cardinality
at least `2 * N + 1`. -/
theorem su_pauli_pool_card_ge {N : ℕ} (hN : 2 ≤ N)
    {A : Finset (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)}
    (hAS : (A : Set _) ⊆ skewPauliStar N)
    (hcomp : IsCompletePool ℝ (specialUnitaryLieAlgebra N) (A : Set _)) :
    2 * N + 1 ≤ A.card := by
  by_contra hlt
  have hle : A.card ≤ 2 * N := by omega
  let m := A.card
  let e : Fin m ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  have hv_ex : ∀ i : Fin m, ∃ v : PauliVec N, (e i).1 = skewPauli N v := fun i ↦ by
    rcases (mem_skewPauliStar_iff.mp (hAS (e i).2)) with ⟨v, _, hv⟩
    exact ⟨v, hv.symm⟩
  choose v hv using hv_ex
  have hA_eq : (A : Set _) = Set.range (fun i : Fin m ↦ skewPauli N (v i)) := by
    ext M
    constructor
    · intro hM
      refine ⟨e.symm ⟨M, hM⟩, ?_⟩
      dsimp only
      rw [← hv (e.symm ⟨M, hM⟩), Equiv.apply_symm_apply]
    · rintro ⟨i, rfl⟩
      dsimp only
      rw [← hv i]
      exact (e i).2
  have hspan : Submodule.span (ZMod 2) (Set.range v) = ⊤ := by
    by_contra hne
    have hex : ∃ w : PauliVec N, w ∉ Submodule.span (ZMod 2) (Set.range v) := by
      by_contra hall
      push Not at hall
      apply hne
      rw [Submodule.eq_top_iff']
      exact hall
    rcases hex with ⟨w, hw⟩
    have hw0 : w ≠ 0 := fun h0 ↦ hw (h0 ▸ Submodule.zero_mem _)
    have hmem : skewPauli N w ∈ lieClosure ℝ (A : Set _) := by
      rw [hcomp.lieClosure_eq]
      exact skewPauli_mem_specialUnitary hw0
    have hle_sp := lieClosure_skewPauli_le_span_subspace (Submodule.span (ZMod 2) (Set.range v))
      (A := (A : Set _)) (by
        rw [hA_eq]
        rintro _ ⟨i, rfl⟩
        exact ⟨v i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩)
    exact hw (mem_subspace_of_skewPauli_mem_span (hle_sp hmem))
  have hdim_le : 2 * N ≤ m := by
    have h1 := finrank_span_le_card (R := ZMod 2) (Set.range v)
    rw [hspan, finrank_top, Module.finrank_fin_fun, Set.toFinset_card] at h1
    have hcard : Fintype.card (Set.range v) ≤ m := by
      simpa [Fintype.card_fin] using Fintype.card_range_le v
    omega
  have hm : m = 2 * N := by omega
  let b : Module.Basis (Fin m) (ZMod 2) (PauliVec N) :=
    basisOfTopLeSpanOfCardEqFinrank v hspan.ge
      (by rw [Fintype.card_fin, Module.finrank_fin_fun, hm])
  have hb_apply : ∀ i : Fin m, b i = v i := fun i ↦ by
    simp [b, coe_basisOfTopLeSpanOfCardEqFinrank]
  let q : PauliVec N → ZMod 2 := fun x ↦
    (∑ i : Fin m, b.repr x i) +
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        b.repr x i * b.repr x j * pauliSymp (v i) (v j)
  have hqv : ∀ k : Fin m, q (v k) = 1 := by
    intro k
    have hrepr : b.repr (v k) = Finsupp.single k 1 := by
      rw [← hb_apply k, b.repr_self]
    have hlin : (∑ i : Fin m, b.repr (v k) i) = 1 := by
      rw [hrepr]
      simp [Finsupp.single_apply]
    have hquad : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        b.repr (v k) i * b.repr (v k) j * pauliSymp (v i) (v j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [hrepr]
      by_cases hik : k = i
      · subst hik
        have hjk : k ≠ j := ne_of_lt hij
        simp [hjk]
      · simp [hik]
    dsimp only [q]
    rw [hlin, hquad, add_zero]
  have hsymp_expand : ∀ x y : PauliVec N,
      pauliSymp x y = ∑ i : Fin m, ∑ j : Fin m,
        b.repr x i * b.repr y j * pauliSymp (v i) (v j) := by
    intro x y
    have hx : x = ∑ i : Fin m, b.repr x i • v i := by
      simpa [hb_apply] using (b.sum_repr x).symm
    have hy : y = ∑ j : Fin m, b.repr y j • v j := by
      simpa [hb_apply] using (b.sum_repr y).symm
    conv_lhs => rw [hx, hy]
    have h1 := map_sum (pauliSympBilin N) (fun i ↦ b.repr x i • v i) Finset.univ
    have hval := congrArg (fun f : PauliVec N →ₗ[ZMod 2] ZMod 2 ↦
      f (∑ j : Fin m, b.repr y j • v j)) h1
    simp only [pauliSympBilin_apply, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at hval
    rw [hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : pauliSymp (v i) (∑ j : Fin m, b.repr y j • v j) =
        ∑ j : Fin m, b.repr y j * pauliSymp (v i) (v j) := by
      have := map_sum (pauliSympBilin N (v i)) (fun j ↦ b.repr y j • v j) Finset.univ
      simpa only [pauliSympBilin_apply, map_smul, smul_eq_mul] using this
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hq_add : ∀ x y : PauliVec N, q (x + y) = q x + q y + pauliSymp x y := by
    intro x y
    dsimp only [q]
    simp only [map_add, Finsupp.add_apply]
    have hlin : (∑ i : Fin m, (b.repr x i + b.repr y i)) =
        (∑ i : Fin m, b.repr x i) + (∑ i : Fin m, b.repr y i) := Finset.sum_add_distrib
    have hquad : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (b.repr x i + b.repr y i) * (b.repr x j + b.repr y j) * pauliSymp (v i) (v j)) =
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          b.repr x i * b.repr x j * pauliSymp (v i) (v j)) +
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          b.repr y i * b.repr y j * pauliSymp (v i) (v j)) +
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (b.repr x i * b.repr y j + b.repr y i * b.repr x j) * pauliSymp (v i) (v j)) := by
      have hterm : ∀ i j : Fin m,
          (b.repr x i + b.repr y i) * (b.repr x j + b.repr y j) * pauliSymp (v i) (v j) =
          b.repr x i * b.repr x j * pauliSymp (v i) (v j) +
          b.repr y i * b.repr y j * pauliSymp (v i) (v j) +
          (b.repr x i * b.repr y j + b.repr y i * b.repr x j) * pauliSymp (v i) (v j) := by
        intro i j; ring
      simp_rw [hterm, Finset.sum_add_distrib]
    have hcross : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (b.repr x i * b.repr y j + b.repr y i * b.repr x j) * pauliSymp (v i) (v j)) =
        pauliSymp x y := by
      rw [hsymp_expand x y]
      have hpart : ∀ i : Fin m,
          ∑ j : Fin m, b.repr x i * b.repr y j * pauliSymp (v i) (v j) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              b.repr x i * b.repr y j * pauliSymp (v i) (v j)) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i),
              b.repr x i * b.repr y j * pauliSymp (v i) (v j)) := by
        intro i
        have hu : (Finset.univ : Finset (Fin m)) =
            {i} ∪ Finset.univ.filter (fun j : Fin m ↦ i < j) ∪
              Finset.univ.filter (fun j : Fin m ↦ j < i) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
            true_and, true_iff]
          rcases lt_trichotomy j i with hlt | rfl | hgt
          · exact Or.inr hlt
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr hgt)
        have hd1 : Disjoint ({i} : Finset (Fin m))
            (Finset.univ.filter (fun j : Fin m ↦ i < j)) := by
          rw [Finset.disjoint_singleton_left]; simp
        have hd2 : Disjoint ({i} ∪ Finset.univ.filter (fun j : Fin m ↦ i < j))
            (Finset.univ.filter (fun j : Fin m ↦ j < i)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj1 hj2
          rcases hj1 with rfl | hgt
          · exact lt_irrefl _ hj2
          · exact lt_asymm hgt hj2
        conv_lhs => rw [hu]
        rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, pauliSymp_self,
          mul_zero, zero_add]
      simp_rw [hpart, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i),
            b.repr x i * b.repr y j * pauliSymp (v i) (v j)) =
          ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
            b.repr y i * b.repr x j * pauliSymp (v i) (v j) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rw [pauliSymp_comm (v j) (v i)]; ring
        · rfl
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, hquad, hcross]
    ring
  have hclosed : ∀ u w : PauliVec N, q u = 1 → q w = 1 → pauliSymp u w = 1 → q (u + w) = 1 := by
    intro u w hu hw h1
    rw [hq_add, hu, hw, h1]
    decide
  let e₀ : PauliVec N := pauliVecOfXZ (Pi.single ⟨0, by omega⟩ 1) 0
  let e₁ : PauliVec N := pauliVecOfXZ (Pi.single ⟨1, by omega⟩ 1) 0
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun u ↦ pauliXPart u ⟨0, by omega⟩) h0
    simp [e₀] at hval
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hval := congrArg (fun u ↦ pauliXPart u ⟨1, by omega⟩) h0
    simp [e₁] at hval
  have he01_ne : e₀ + e₁ ≠ 0 := by
    intro h0
    have hval := congrArg (fun u ↦ pauliXPart u ⟨0, by omega⟩) h0
    have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simp [e₀, e₁, hne] at hval
  have hcomm01 : pauliSymp e₀ e₁ = 0 := by
    dsimp only [e₀, e₁]
    rw [pauliSymp_pauliVecOfXZ, dotProduct_zero, zero_dotProduct, add_zero]
  have hex_zero : ∃ w : PauliVec N, w ≠ 0 ∧ q w ≠ 1 := by
    by_cases h0 : q e₀ = 1
    · by_cases h1 : q e₁ = 1
      · refine ⟨e₀ + e₁, he01_ne, ?_⟩
        rw [hq_add, h0, h1, hcomm01]
        decide
      · exact ⟨e₁, he₁_ne, h1⟩
    · exact ⟨e₀, he₀_ne, h0⟩
  rcases hex_zero with ⟨w, hwne, hqw⟩
  have hmem : skewPauli N w ∈ lieClosure ℝ (A : Set _) := by
    rw [hcomp.lieClosure_eq]
    exact skewPauli_mem_specialUnitary hwne
  have hA_pred : ∀ a ∈ (A : Set _), ∃ u : PauliVec N, q u = 1 ∧ a = skewPauli N u := by
    rw [hA_eq]
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, hqv i, rfl⟩
  exact skewPauli_not_mem_lieClosure_of_closed_pred (fun u ↦ q u = 1) hclosed hA_pred hqw hmem

end LowerBound

/-! ### Explicit 7-element MCP of `su(8)` (`N = 3`) and standing-hypothesis non-vacuity -/

section Su8MCP

/-- Binary vectors of the 7-element minimal complete pool `{ZII, XII, ZZI, IXI, IZZ, IIX, IZI}`
for `su(8)` (`N = 3`). -/
@[expose] def su8MCPVecs : Fin 7 → PauliVec 3 :=
  ![![0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0]]

/-- The 7-element Pauli generator pool for `su(8)`. -/
noncomputable def su8MCP : Fin 7 → Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  fun i ↦ skewPauli 3 (su8MCPVecs i)

/-- The 7-element `Finset` of Pauli generators for `su(8)`. -/
noncomputable def su8MCPFinset : Finset (Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) :=
  Finset.univ.image su8MCP

/-- `su8MCPFinset` is the image of `Finset.univ` under `su8MCP`. -/
theorem su8MCPFinset_eq : su8MCPFinset = Finset.univ.image su8MCP := by rfl

/-- The indexing `su8MCP` is injective. -/
theorem su8MCP_injective : Function.Injective su8MCP := by
  intro i j h
  have hv : su8MCPVecs i = su8MCPVecs j := skewPauli_injective 3 h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hv; decide)

/-- `su8MCPFinset` has cardinality `7`. -/
theorem su8MCPFinset_card : su8MCPFinset.card = 7 := by
  rw [su8MCPFinset, Finset.card_image_of_injective _ su8MCP_injective, Finset.card_fin]

/-- Every generator of `su8MCP` lies in `i P_3^*`. -/
theorem su8MCP_mem_skewPauliStar (i : Fin 7) : su8MCP i ∈ skewPauliStar 3 :=
  skewPauli_mem_skewPauliStar (by fin_cases i <;> decide)

/-- The binary vectors of `su8MCP` span all of `𝔽₂^6`. -/
theorem su8MCPVecs_span_top : Submodule.span (ZMod 2) (Set.range su8MCPVecs) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  have hbasis : ∀ k : Fin 6, Pi.single k (1 : ZMod 2) ∈
      Submodule.span (ZMod 2) (Set.range su8MCPVecs) := by
    intro k
    fin_cases k
    · exact Submodule.subset_span ⟨1, by decide⟩
    · exact Submodule.subset_span ⟨3, by decide⟩
    · exact Submodule.subset_span ⟨5, by decide⟩
    · exact Submodule.subset_span ⟨0, by decide⟩
    · exact Submodule.subset_span ⟨6, by decide⟩
    · dsimp only
      have h5 : Pi.single (⟨5, by omega⟩ : Fin 6) (1 : ZMod 2) =
          su8MCPVecs 4 + su8MCPVecs 6 := by decide
      rw [h5]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨4, rfl⟩) (Submodule.subset_span ⟨6, rfl⟩)
  have hx : x = ∑ k : Fin 6, x k • Pi.single k (1 : ZMod 2) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hbasis k)

/-- The `Γ`-matrix of `su8MCP` has rank `6` over `𝔽₂`. -/
theorem su8MCP_gammaMatrix_rank : (gammaMatrix su8MCP).rank = 6 :=
  gammaMatrix_rank_eq_two_mul_of_span_eq_top su8MCPVecs_span_top

private lemma mem_su8_step {u w t : PauliVec 3}
    (hu : skewPauli 3 u ∈ lieClosure ℝ (Set.range su8MCP))
    (hw : skewPauli 3 w ∈ lieClosure ℝ (Set.range su8MCP))
    (hsymp : pauliSymp u w = 1) (hsum : u + w = t) :
    skewPauli 3 t ∈ lieClosure ℝ (Set.range su8MCP) := by
  rw [← hsum]
  exact skewPauli_add_mem_lieClosure hu hw hsymp

/-- `su8MCP` generates all 63 non-identity Pauli strings of `su(8)`. -/
theorem su8MCP_complete :
    IsCompletePool ℝ (specialUnitaryLieAlgebra 3) (Set.range su8MCP) := by
  rw [isCompletePool_iff_le_of_subset]
  · rw [← span_skewPauliStar_eq_specialUnitary 3, Submodule.span_le]
    let mem : PauliVec 3 → Prop := fun v ↦ skewPauli 3 v ∈ lieClosure ℝ (Set.range su8MCP)
    have hgen : ∀ i : Fin 7, mem (su8MCPVecs i) :=
      fun i ↦ subset_lieClosure _ ⟨i, rfl⟩
    have hZII : mem ![0,0,0, 1,0,0] := hgen 0
    have hXII : mem ![1,0,0, 0,0,0] := hgen 1
    have hZZI : mem ![0,0,0, 1,1,0] := hgen 2
    have hIXI : mem ![0,1,0, 0,0,0] := hgen 3
    have hIZZ : mem ![0,0,0, 0,1,1] := hgen 4
    have hIIX : mem ![0,0,1, 0,0,0] := hgen 5
    have hIZI : mem ![0,0,0, 0,1,0] := hgen 6
    have hYII : mem ![1,0,0, 1,0,0] := mem_su8_step hZII hXII (by decide) (by decide)
    have hIYI : mem ![0,1,0, 0,1,0] := mem_su8_step hIXI hIZI (by decide) (by decide)
    have hYZI : mem ![1,0,0, 1,1,0] := mem_su8_step hXII hZZI (by decide) (by decide)
    have hXZI : mem ![1,0,0, 0,1,0] := mem_su8_step hYII hZZI (by decide) (by decide)
    have hZYI : mem ![0,1,0, 1,1,0] := mem_su8_step hZZI hIXI (by decide) (by decide)
    have hZXI : mem ![0,1,0, 1,0,0] := mem_su8_step hZZI hIYI (by decide) (by decide)
    have hYXI : mem ![1,1,0, 1,0,0] := mem_su8_step hYZI hIYI (by decide) (by decide)
    have hYYI : mem ![1,1,0, 1,1,0] := mem_su8_step hYZI hIXI (by decide) (by decide)
    have hXXI : mem ![1,1,0, 0,0,0] := mem_su8_step hXZI hIYI (by decide) (by decide)
    have hXYI : mem ![1,1,0, 0,1,0] := mem_su8_step hXZI hIXI (by decide) (by decide)
    have hIYZ : mem ![0,1,0, 0,1,1] := mem_su8_step hIXI hIZZ (by decide) (by decide)
    have hIZY : mem ![0,0,1, 0,1,1] := mem_su8_step hIZZ hIIX (by decide) (by decide)
    have hIXY : mem ![0,1,1, 0,0,1] := mem_su8_step hIYI hIZY (by decide) (by decide)
    have hZXZ : mem ![0,1,0, 1,0,1] := mem_su8_step hZZI hIYZ (by decide) (by decide)
    have hXIZ : mem ![1,0,0, 0,0,1] := mem_su8_step hZXZ hYXI (by decide) (by decide)
    have hXZY : mem ![1,0,1, 0,1,1] := mem_su8_step hXYI hIXY (by decide) (by decide)
    have hIZX : mem ![0,0,1, 0,1,0] := mem_su8_step hXIZ hXZY (by decide) (by decide)
    have hIIZ : mem ![0,0,0, 0,0,1] := mem_su8_step hIZY hIZX (by decide) (by decide)
    have hIIY : mem ![0,0,1, 0,0,1] := mem_su8_step hIIZ hIIX (by decide) (by decide)
    have hIXZ : mem ![0,1,0, 0,0,1] := mem_su8_step hIYI hIZZ (by decide) (by decide)
    have hIXX : mem ![0,1,1, 0,0,0] := mem_su8_step hIXZ hIIY (by decide) (by decide)
    have hIYX : mem ![0,1,1, 0,1,0] := mem_su8_step hIYZ hIIY (by decide) (by decide)
    have hIYY : mem ![0,1,1, 0,1,1] := mem_su8_step hIYZ hIIX (by decide) (by decide)
    have h01 : ∀ x0 x1 z0 z1 : ZMod 2, (![x0, x1, 0, z0, z1, 0] : PauliVec 3) ≠ 0 →
        mem ![x0, x1, 0, z0, z1, 0] := by
      intro x0 x1 z0 z1 hne
      rcases zmod2_eq_zero_or_one x0 with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one x1 with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one z0 with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one z1 with rfl | rfl
      · exfalso; exact hne (by decide)
      · exact hIZI
      · exact hZII
      · exact hZZI
      · exact hIXI
      · exact hIYI
      · exact hZXI
      · exact hZYI
      · exact hXII
      · exact hXZI
      · exact hYII
      · exact hYZI
      · exact hXXI
      · exact hXYI
      · exact hYXI
      · exact hYYI
    have h12 : ∀ x1 x2 z1 z2 : ZMod 2, (![0, x1, x2, 0, z1, z2] : PauliVec 3) ≠ 0 →
        mem ![0, x1, x2, 0, z1, z2] := by
      intro x1 x2 z1 z2 hne
      rcases zmod2_eq_zero_or_one x1 with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one x2 with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one z1 with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one z2 with rfl | rfl
      · exfalso; exact hne (by decide)
      · exact hIIZ
      · exact hIZI
      · exact hIZZ
      · exact hIIX
      · exact hIIY
      · exact hIZX
      · exact hIZY
      · exact hIXI
      · exact hIXZ
      · exact hIYI
      · exact hIYZ
      · exact hIXX
      · exact hIXY
      · exact hIYX
      · exact hIYY
    have hw3 : ∀ x0 x1 x2 z0 z1 z2 : ZMod 2,
        (x0 ≠ 0 ∨ z0 ≠ 0) → (x1 ≠ 0 ∨ z1 ≠ 0) → (x2 ≠ 0 ∨ z2 ≠ 0) →
        mem ![x0, x1, x2, z0, z1, z2] := by
      intro x0 x1 x2 z0 z1 z2 h0 h1 h2
      have hpair : ∃ a1 b1 c1 d1 : ZMod 2,
          (a1 ≠ 0 ∨ b1 ≠ 0) ∧ (c1 ≠ 0 ∨ d1 ≠ 0) ∧
          a1 * d1 + b1 * c1 = 1 ∧ a1 + c1 = x1 ∧ b1 + d1 = z1 := by
        rcases zmod2_eq_zero_or_one x1 with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one z1 with rfl | rfl
        · exfalso; rcases h1 with h | h <;> exact h rfl
        · exact ⟨1, 0, 1, 1, Or.inl one_ne_zero, Or.inl one_ne_zero,
            by decide, by decide, by decide⟩
        · exact ⟨0, 1, 1, 1, Or.inr one_ne_zero, Or.inl one_ne_zero,
            by decide, by decide, by decide⟩
        · exact ⟨1, 0, 0, 1, Or.inl one_ne_zero, Or.inr one_ne_zero,
            by decide, by decide, by decide⟩
      rcases hpair with ⟨a1, b1, c1, d1, _, _, hanti, hx1, hz1⟩
      have hu : mem ![x0, a1, 0, z0, b1, 0] := h01 x0 a1 z0 b1 (by
        intro heq
        rcases h0 with hx0 | hz0
        · exact hx0 (congrFun heq 0)
        · exact hz0 (congrFun heq 3))
      have hw : mem ![0, c1, x2, 0, d1, z2] := h12 c1 x2 d1 z2 (by
        intro heq
        rcases h2 with hx2 | hz2
        · exact hx2 (congrFun heq 2)
        · exact hz2 (congrFun heq 5))
      have hsymp : pauliSymp (N := 3) ![x0, a1, 0, z0, b1, 0] ![0, c1, x2, 0, d1, z2] = 1 := by
        rw [pauliSymp_eq_dot, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [pauliXPart_entry, pauliZPart_entry]
        simpa [mul_zero, zero_mul, add_zero, zero_add] using hanti
      have hsum : (![x0, a1, 0, z0, b1, 0] : PauliVec 3) + ![0, c1, x2, 0, d1, z2] =
          ![x0, x1, x2, z0, z1, z2] := by
        ext i; fin_cases i <;> simp [hx1, hz1]
      exact mem_su8_step hu hw hsymp hsum
    have h02 : ∀ x0 x2 z0 z2 : ZMod 2,
        (x0 ≠ 0 ∨ z0 ≠ 0) → (x2 ≠ 0 ∨ z2 ≠ 0) →
        mem ![x0, 0, x2, z0, 0, z2] := by
      intro x0 x2 z0 z2 h0 h2
      have hpair : ∃ a0 b0 c0 d0 : ZMod 2,
          (a0 ≠ 0 ∨ b0 ≠ 0) ∧ (c0 ≠ 0 ∨ d0 ≠ 0) ∧
          a0 * d0 + b0 * c0 = 1 ∧ a0 + c0 = x0 ∧ b0 + d0 = z0 := by
        rcases zmod2_eq_zero_or_one x0 with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one z0 with rfl | rfl
        · exfalso; rcases h0 with h | h <;> exact h rfl
        · exact ⟨1, 0, 1, 1, Or.inl one_ne_zero, Or.inl one_ne_zero,
            by decide, by decide, by decide⟩
        · exact ⟨0, 1, 1, 1, Or.inr one_ne_zero, Or.inl one_ne_zero,
            by decide, by decide, by decide⟩
        · exact ⟨1, 0, 0, 1, Or.inl one_ne_zero, Or.inr one_ne_zero,
            by decide, by decide, by decide⟩
      rcases hpair with ⟨a0, b0, c0, d0, _, hcd, hanti, hx0, hz0⟩
      have hu : mem ![a0, 0, 0, b0, 1, 0] := h01 a0 0 b0 1 (by
        intro heq; exact one_ne_zero (congrFun heq 4))
      have hw : mem ![c0, 0, x2, d0, 1, z2] := hw3 c0 0 x2 d0 1 z2 hcd (Or.inr one_ne_zero) h2
      have hsymp : pauliSymp (N := 3) ![a0, 0, 0, b0, 1, 0] ![c0, 0, x2, d0, 1, z2] = 1 := by
        rw [pauliSymp_eq_dot, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [pauliXPart_entry, pauliZPart_entry]
        simpa [mul_zero, zero_mul, add_zero, zero_add] using hanti
      have hsum : (![a0, 0, 0, b0, 1, 0] : PauliVec 3) + ![c0, 0, x2, d0, 1, z2] =
          ![x0, 0, x2, z0, 0, z2] := by
        have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        ext i; fin_cases i <;> simp [hx0, hz0, h11]
      exact mem_su8_step hu hw hsymp hsum
    intro M hM
    rcases mem_skewPauliStar_iff.mp hM with ⟨v, hv, rfl⟩
    have hv_eq : v = ![v 0, v 1, v 2, v 3, v 4, v 5] := by
      ext i; fin_cases i <;> rfl
    rw [hv_eq]
    by_cases hq2 : v 2 ≠ 0 ∨ v 5 ≠ 0
    · by_cases hq0 : v 0 ≠ 0 ∨ v 3 ≠ 0
      · by_cases hq1 : v 1 ≠ 0 ∨ v 4 ≠ 0
        · exact hw3 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) hq0 hq1 hq2
        · push Not at hq1
          rw [hq1.1, hq1.2]
          exact h02 (v 0) (v 2) (v 3) (v 5) hq0 hq2
      · push Not at hq0
        rw [hq0.1, hq0.2]
        exact h12 (v 1) (v 2) (v 4) (v 5) (by
          intro heq
          rcases hq2 with h2 | h5
          · exact h2 (congrFun heq 2)
          · exact h5 (congrFun heq 5))
    · push Not at hq2
      rw [hq2.1, hq2.2]
      exact h01 (v 0) (v 1) (v 3) (v 4) (by
        intro heq
        apply hv
        rw [hv_eq, hq2.1, hq2.2]
        exact heq)
  · rintro _ ⟨i, rfl⟩
    exact skewPauliStar_subset_specialUnitary 3 (su8MCP_mem_skewPauliStar i)

/-- `su8MCPFinset` is a Minimal Complete Pool of `su(8)` within `i P_3^*`, of cardinality `7` and
`Γ`-matrix rank `6`. -/
theorem su8MCP_isMCP :
    IsMinimalCompletePoolIn ℝ (specialUnitaryLieAlgebra 3) (skewPauliStar 3) su8MCPFinset := by
  have hcoe : (su8MCPFinset : Set _) = Set.range su8MCP := by
    simp [su8MCPFinset, Finset.coe_image]
  refine IsMinimalCompletePoolIn.mk ?_ ?_ ?_
  · rw [hcoe]
    rintro _ ⟨i, rfl⟩
    exact su8MCP_mem_skewPauliStar i
  · rw [hcoe]
    exact su8MCP_complete
  · intro B hBS hBcomp
    rw [su8MCPFinset_card]
    exact su_pauli_pool_card_ge (N := 3) (by norm_num) hBS hBcomp

/-- **Standing-hypothesis non-vacuity witness**: there exists a genuine non-degenerate 3-qubit
Pauli-string Minimal Complete Pool of `su(8)` (size `7`, `Γ`-rank `6`, Lie-independent and
bracket-independent). -/
theorem standing_hypotheses_nonvacuous :
    ∃ (P : Fin 7 → Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ),
      Function.Injective P ∧
      IsMinimalCompletePoolIn ℝ (specialUnitaryLieAlgebra 3) (skewPauliStar 3)
        (Finset.univ.image P) ∧
      IsBracketIndependent (Set.range P) ∧
      (gammaMatrix P).rank = 6 := by
  refine ⟨su8MCP, su8MCP_injective, su8MCP_isMCP, ?_, su8MCP_gammaMatrix_rank⟩
  have hcoe : (su8MCPFinset : Set _) = Set.range su8MCP := by
    simp [su8MCPFinset, Finset.coe_image]
  simpa [hcoe] using su8MCP_isMCP.isBracketIndependent

end Su8MCP

/-! ### Path-graph interval-sum closure (Majorana path invariant) -/

section MajoranaPathClosure

/-- Partial sum `I(p, q) = ∑ r ∈ [p, q), u_r` along an `m`-element path of binary vectors `u`. -/
@[expose] def pathIntervalSum {N m : ℕ} (u : Fin m → PauliVec N) (p q : ℕ) : PauliVec N :=
  ∑ r : Fin m, if p ≤ r.1 ∧ r.1 < q then u r else 0

/-- A length-1 interval sum `I(r, r + 1)` recovers the `r`-th generator vector `u r`. -/
theorem pathIntervalSum_singleton {N m : ℕ} (u : Fin m → PauliVec N) (r : Fin m) :
    pathIntervalSum u r.1 (r.1 + 1) = u r := by
  rw [pathIntervalSum, Finset.sum_eq_single r]
  · exact ite_eq_left (by omega)
  · intro s _ hs
    exact ite_eq_right (fun h ↦ hs (by ext; omega))
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma pathIntervalSum_symp_single {N m : ℕ} {u : Fin m → PauliVec N}
    (hpath : ∀ a b : Fin m, pauliSymp (u a) (u b) = if a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 then 1 else 0)
    {p q : ℕ} (hpq : p < q) (hq : q ≤ m) (k : Fin m) :
    pauliSymp (pathIntervalSum u p q) (u k) =
      (if k.1 + 1 = p then 1 else 0) + (if k.1 = p then 1 else 0) +
      (if k.1 + 1 = q then 1 else 0) + (if k.1 = q then 1 else 0) := by
  have hlin : pauliSymp (pathIntervalSum u p q) (u k) =
      ∑ r : Fin m, if p ≤ r.1 ∧ r.1 < q then pauliSymp (u r) (u k) else 0 := by
    have h1 := map_sum (pauliSympBilin N) (fun r : Fin m ↦ if p ≤ r.1 ∧ r.1 < q then u r else 0)
      Finset.univ
    have hval := congrArg (fun f : PauliVec N →ₗ[ZMod 2] ZMod 2 ↦ f (u k)) h1
    simp only [pauliSympBilin_apply, LinearMap.sum_apply] at hval
    rw [pathIntervalSum, hval]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs
    · rfl
    · exact pauliSymp_zero_left _
  rw [hlin]
  simp_rw [hpath]
  have hsplit : ∀ r : Fin m,
      (if p ≤ r.1 ∧ r.1 < q then (if r.1 + 1 = k.1 ∨ k.1 + 1 = r.1 then (1 : ZMod 2) else 0)
        else 0) =
      (if p ≤ r.1 ∧ r.1 < q ∧ r.1 + 1 = k.1 then 1 else 0) +
      (if p ≤ r.1 ∧ r.1 < q ∧ k.1 + 1 = r.1 then 1 else 0) := by
    intro r
    by_cases h1 : p ≤ r.1 ∧ r.1 < q
    · by_cases ha : r.1 + 1 = k.1
      · have hb : ¬ (k.1 + 1 = r.1) := by omega
        simp [h1, ha, hb]
      · by_cases hb : k.1 + 1 = r.1
        · simp [h1, ha, hb]
        · simp [h1, ha, hb]
    · have ha : ¬ (p ≤ r.1 ∧ r.1 < q ∧ r.1 + 1 = k.1) := fun h ↦ h1 ⟨h.1, h.2.1⟩
      have hb : ¬ (p ≤ r.1 ∧ r.1 < q ∧ k.1 + 1 = r.1) := fun h ↦ h1 ⟨h.1, h.2.1⟩
      simp [h1, ha, hb]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hsumL : (∑ r : Fin m, if p ≤ r.1 ∧ r.1 < q ∧ r.1 + 1 = k.1 then (1 : ZMod 2) else 0) =
      if p + 1 ≤ k.1 ∧ k.1 ≤ q then 1 else 0 := by
    by_cases hk : p + 1 ≤ k.1 ∧ k.1 ≤ q
    · rw [ite_eq_left hk, Finset.sum_eq_single (⟨k.1 - 1, by omega⟩ : Fin m)]
      · dsimp only; exact ite_eq_left (by omega)
      · intro r _ hr
        exact ite_eq_right (fun h ↦ hr (by ext; dsimp; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)
  have hsumR : (∑ r : Fin m, if p ≤ r.1 ∧ r.1 < q ∧ k.1 + 1 = r.1 then (1 : ZMod 2) else 0) =
      if p ≤ k.1 + 1 ∧ k.1 + 2 ≤ q then 1 else 0 := by
    by_cases hk : p ≤ k.1 + 1 ∧ k.1 + 2 ≤ q
    · rw [ite_eq_left hk, Finset.sum_eq_single (⟨k.1 + 1, by omega⟩ : Fin m)]
      · dsimp only; exact ite_eq_left (by omega)
      · intro r _ hr
        exact ite_eq_right (fun h ↦ hr (by ext; dsimp; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)
  rw [hsumL, hsumR]
  by_cases h1 : k.1 + 1 = p
  · rw [ite_eq_right (show ¬ (p + 1 ≤ k.1 ∧ k.1 ≤ q) by omega),
      ite_eq_left (show p ≤ k.1 + 1 ∧ k.1 + 2 ≤ q by omega),
      ite_eq_left h1, ite_eq_right (show k.1 ≠ p by omega),
      ite_eq_right (show k.1 + 1 ≠ q by omega), ite_eq_right (show k.1 ≠ q by omega)]
    simp
  · by_cases h2 : k.1 = p
    · rw [ite_eq_right (show ¬ (p + 1 ≤ k.1 ∧ k.1 ≤ q) by omega),
        ite_eq_right h1, ite_eq_left h2, ite_eq_right (show k.1 ≠ q by omega)]
      by_cases h3 : k.1 + 1 = q
      · rw [ite_eq_right (show ¬ (p ≤ k.1 + 1 ∧ k.1 + 2 ≤ q) by omega), ite_eq_left h3]
        simp [zmod2_add_self]
      · rw [ite_eq_left (show p ≤ k.1 + 1 ∧ k.1 + 2 ≤ q by omega), ite_eq_right h3]
        simp
    · by_cases h3 : k.1 + 1 = q
      · rw [ite_eq_left (show p + 1 ≤ k.1 ∧ k.1 ≤ q by omega),
          ite_eq_right (show ¬ (p ≤ k.1 + 1 ∧ k.1 + 2 ≤ q) by omega),
          ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
          ite_eq_right (show k.1 ≠ q by omega)]
        simp
      · by_cases h4 : k.1 = q
        · rw [ite_eq_left (show p + 1 ≤ k.1 ∧ k.1 ≤ q by omega),
            ite_eq_right (show ¬ (p ≤ k.1 + 1 ∧ k.1 + 2 ≤ q) by omega),
            ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
          simp
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
          by_cases hmid : p + 1 ≤ k.1 ∧ k.1 + 2 ≤ q
          · rw [ite_eq_left (show p + 1 ≤ k.1 ∧ k.1 ≤ q by omega),
              ite_eq_left (show p ≤ k.1 + 1 ∧ k.1 + 2 ≤ q by omega)]
            simp [zmod2_add_self]
          · rw [ite_eq_right (show ¬ (p + 1 ≤ k.1 ∧ k.1 ≤ q) by omega),
              ite_eq_right (show ¬ (p ≤ k.1 + 1 ∧ k.1 + 2 ≤ q) by omega)]
            simp

private lemma path_endpoint_sum (m r s t : ℕ) (hrs : r < s) (hs : s ≤ m) :
    (∑ k : Fin m, if r ≤ k.1 ∧ k.1 < s then
        ((if k.1 + 1 = t then (1 : ZMod 2) else 0) + (if k.1 = t then 1 else 0)) else 0) =
      (if r = t then 1 else 0) + (if s = t then 1 else 0) := by
  have hsp : ∀ k : Fin m,
      (if r ≤ k.1 ∧ k.1 < s then
        ((if k.1 + 1 = t then (1 : ZMod 2) else 0) + (if k.1 = t then 1 else 0)) else 0) =
      (if r ≤ k.1 ∧ k.1 < s ∧ k.1 + 1 = t then 1 else 0) +
      (if r ≤ k.1 ∧ k.1 < s ∧ k.1 = t then 1 else 0) := by
    intro k
    by_cases hk : r ≤ k.1 ∧ k.1 < s
    · simp [hk]
    · have ha : ¬ (r ≤ k.1 ∧ k.1 < s ∧ k.1 + 1 = t) := fun h ↦ hk ⟨h.1, h.2.1⟩
      have hb : ¬ (r ≤ k.1 ∧ k.1 < s ∧ k.1 = t) := fun h ↦ hk ⟨h.1, h.2.1⟩
      simp [hk, ha, hb]
  simp_rw [hsp]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ k : Fin m, if r ≤ k.1 ∧ k.1 < s ∧ k.1 + 1 = t then (1 : ZMod 2) else 0) =
      if r + 1 ≤ t ∧ t ≤ s then 1 else 0 := by
    by_cases ht : r + 1 ≤ t ∧ t ≤ s
    · rw [ite_eq_left ht, Finset.sum_eq_single (⟨t - 1, by omega⟩ : Fin m)]
      · dsimp only; exact ite_eq_left (by omega)
      · intro k _ hk
        exact ite_eq_right (fun h ↦ hk (by ext; dsimp; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right ht]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
  have h2 : (∑ k : Fin m, if r ≤ k.1 ∧ k.1 < s ∧ k.1 = t then (1 : ZMod 2) else 0) =
      if r ≤ t ∧ t < s then 1 else 0 := by
    by_cases ht : r ≤ t ∧ t < s
    · rw [ite_eq_left ht, Finset.sum_eq_single (⟨t, by omega⟩ : Fin m)]
      · dsimp only; exact ite_eq_left (by omega)
      · intro k _ hk
        exact ite_eq_right (fun h ↦ hk (by ext; dsimp; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right ht]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
  rw [h1, h2]
  by_cases hrt : r = t
  · rw [ite_eq_right (show ¬ (r + 1 ≤ t ∧ t ≤ s) by omega),
      ite_eq_left (show r ≤ t ∧ t < s by omega), ite_eq_left hrt,
      ite_eq_right (show s ≠ t by omega)]
    simp
  · by_cases hst : s = t
    · rw [ite_eq_left (show r + 1 ≤ t ∧ t ≤ s by omega),
        ite_eq_right (show ¬ (r ≤ t ∧ t < s) by omega), ite_eq_right hrt, ite_eq_left hst]
      simp
    · rw [ite_eq_right hrt, ite_eq_right hst]
      by_cases hmid : r + 1 ≤ t ∧ t < s
      · rw [ite_eq_left (show r + 1 ≤ t ∧ t ≤ s by omega),
          ite_eq_left (show r ≤ t ∧ t < s by omega)]
        simp [zmod2_add_self]
      · rw [ite_eq_right (show ¬ (r + 1 ≤ t ∧ t ≤ s) by omega),
          ite_eq_right (show ¬ (r ≤ t ∧ t < s) by omega)]

private lemma pathIntervalSum_symp {N m : ℕ} {u : Fin m → PauliVec N}
    (hpath : ∀ a b : Fin m, pauliSymp (u a) (u b) = if a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 then 1 else 0)
    {p q r s : ℕ} (hpq : p < q) (hq : q ≤ m) (hrs : r < s) (hs : s ≤ m) :
    pauliSymp (pathIntervalSum u p q) (pathIntervalSum u r s) =
      (if r = p then 1 else 0) + (if s = p then 1 else 0) +
      (if r = q then 1 else 0) + (if s = q then 1 else 0) := by
  have hlin : pauliSymp (pathIntervalSum u p q) (pathIntervalSum u r s) =
      ∑ k : Fin m, if r ≤ k.1 ∧ k.1 < s then pauliSymp (pathIntervalSum u p q) (u k) else 0 := by
    have h1 := map_sum (pauliSympBilin N (pathIntervalSum u p q))
      (fun k : Fin m ↦ if r ≤ k.1 ∧ k.1 < s then u k else 0) Finset.univ
    simp only [pauliSympBilin_apply] at h1
    change pauliSymp (pathIntervalSum u p q)
      (∑ k : Fin m, if r ≤ k.1 ∧ k.1 < s then u k else 0) = _
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rfl
    · exact pauliSymp_zero_right _
  rw [hlin]
  have hterm : ∀ k : Fin m,
      (if r ≤ k.1 ∧ k.1 < s then pauliSymp (pathIntervalSum u p q) (u k) else 0) =
      (if r ≤ k.1 ∧ k.1 < s then
        ((if k.1 + 1 = p then (1 : ZMod 2) else 0) + (if k.1 = p then 1 else 0)) else 0) +
      (if r ≤ k.1 ∧ k.1 < s then
        ((if k.1 + 1 = q then (1 : ZMod 2) else 0) + (if k.1 = q then 1 else 0)) else 0) := by
    intro k
    by_cases hk : r ≤ k.1 ∧ k.1 < s
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk,
        pathIntervalSum_symp_single hpath hpq hq k]
      ring
    · simp [hk]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, path_endpoint_sum m r s p hrs hs, path_endpoint_sum m r s q hrs hs]
  ring

private lemma pathIntervalSum_add_eq {N m : ℕ} (u : Fin m → PauliVec N)
    {p q r s : ℕ} (hpq : p < q) (hrs : r < s) :
    (r = p → q ≠ s → pathIntervalSum u p q + pathIntervalSum u r s =
      pathIntervalSum u (min q s) (max q s)) ∧
    (s = p → pathIntervalSum u p q + pathIntervalSum u r s = pathIntervalSum u r q) ∧
    (r = q → pathIntervalSum u p q + pathIntervalSum u r s = pathIntervalSum u p s) ∧
    (s = q → p ≠ r → pathIntervalSum u p q + pathIntervalSum u r s =
      pathIntervalSum u (min p r) (max p r)) := by
  have helper : ∀ (P Q R : Fin m → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R],
      (∀ k : Fin m, R k ↔ (P k ∧ ¬ Q k) ∨ (Q k ∧ ¬ P k)) →
      (∑ k : Fin m, if P k then u k else 0) + (∑ k : Fin m, if Q k then u k else 0) =
        ∑ k : Fin m, if R k then u k else 0 := by
    intro P Q R _ _ _ h
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := h k
    by_cases hP : P k <;> by_cases hQ : Q k <;> by_cases hR : R k <;>
      simp_all [pauliVec_add_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hrp hqs
    rw [hrp]
    apply helper
    intro k
    omega
  · intro hsp
    rw [hsp]
    apply helper
    intro k
    omega
  · intro hrq
    rw [hrq]
    apply helper
    intro k
    omega
  · intro hsq hpr
    rw [hsq]
    apply helper
    intro k
    omega

/-- **Majorana path interval-sum closure**: for any `m`-element Pauli path
`u : Fin m → PauliVec N`, the set of contiguous interval sums `{ I(p, q) | p < q ≤ m }` is closed
under anticommuting addition. -/
theorem pathIntervalSums_closed {N m : ℕ} {u : Fin m → PauliVec N}
    (hpath : ∀ a b : Fin m,
      pauliSymp (u a) (u b) = if a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 then 1 else 0) :
    ∀ x y : PauliVec N,
      (∃ p q : ℕ, p < q ∧ q ≤ m ∧ x = pathIntervalSum u p q) →
      (∃ r s : ℕ, r < s ∧ s ≤ m ∧ y = pathIntervalSum u r s) →
      pauliSymp x y = 1 →
      ∃ a b : ℕ, a < b ∧ b ≤ m ∧ x + y = pathIntervalSum u a b := by
  rintro x y ⟨p, q, hpq, hq, rfl⟩ ⟨r, s, hrs, hs, rfl⟩ hanti
  rw [pathIntervalSum_symp hpath hpq hq hrs hs] at hanti
  have hadd := pathIntervalSum_add_eq u hpq hrs
  by_cases h1 : r = p
  · by_cases h4 : s = q
    · exfalso
      rw [h1, h4] at hanti
      have h2 : q ≠ p := by omega
      have h3 : p ≠ q := by omega
      simp [h2, h3, zmod2_add_self] at hanti
    · exact ⟨min q s, max q s, by omega, by omega, hadd.1 h1 (Ne.symm h4)⟩
  · by_cases h2 : s = p
    · exact ⟨r, q, by omega, hq, hadd.2.1 h2⟩
    · by_cases h3 : r = q
      · exact ⟨p, s, by omega, hs, hadd.2.2.1 h3⟩
      · by_cases h4 : s = q
        · exact ⟨min p r, max p r, by omega, by omega, hadd.2.2.2 h4 (Ne.symm h1)⟩
        · exfalso; simp [h1, h2, h3, h4] at hanti

end MajoranaPathClosure

end Papers.arxiv_2511_22593
