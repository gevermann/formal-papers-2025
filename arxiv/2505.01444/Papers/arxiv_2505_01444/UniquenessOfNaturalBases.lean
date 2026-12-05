module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Order
   Structures around Evolution Algebras", arXiv:2505.01444, https://arxiv.org/abs/2505.01444.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.01444/README.md.
-/

public import Papers.arxiv_2505_01444.OrthogonalBipartiteBases
public import PaperLib.Algebra.EvolutionAlgebra.Automorphism

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniqueness of Natural Bases and Property `m`-LI

This module formalizes the uniqueness and `m`-LI theory of Section 4.3 (`main.tex` lines
1132–1174) of Alejandro González Nevado's *Order Structures around Evolution Algebras*
(`arXiv:2505.01444`) under standard Lean axioms: unique natural bases up to permutation and
nonzero scalar rescaling (Definition `\ref{89}`), the `2`-LI characterization (Theorem `\ref{C}`
and Proposition L1152), Elduque–Labra's uniqueness theorem for perfect evolution algebras, and the
`m`-LI invariant and its characterization of perfection (Corollary L1172). Left-multiplication
ramification (`main.tex` lines 1178–1204) is formalized in
`Papers.«arxiv-2505.01444».LeftRamification`.

## Main declarations

- **Unique natural bases (Definition `\ref{89}`)**: `IsMonomialBasisEquiv`,
  `HasUniqueNaturalBasis`, `diagMatrix_hasUniqueNaturalBasis`,
  `diagMatrix_fin2_rat_aut_vs_monomial`.
- **Theorem `\ref{C}`, `2`-LI, and field-cardinality sharpness**: `HasPropTwoLI`,
  `HasPropTwoLI.forall_basis`, `hasUniqueNaturalBasis_of_hasPropTwoLI`,
  `hasPropTwoLI_of_exists_naturalBasis_twoLI`, `hasPropTwoLI_of_hasUniqueNaturalBasis`,
  `zmod2UniqueNonTwoLIMatrix`, `zmod3UniqueNonTwoLIMatrix`,
  `not_hasPropTwoLI_of_hasUniqueNaturalBasis_zmod2`,
  `not_hasPropTwoLI_of_hasUniqueNaturalBasis_zmod3`.
- **Perfect evolution algebras and `m`-LI (lines 1156–1174)**:
  `hasUniqueNaturalBasis_of_isPerfect`, `HasPropMLI`, `cor1172_idempotent_scalar_repaired`,
  `cor1172_literal_idempotent_witness`, `isPerfect_iff_hasPropMLI`.

## Source correspondence

- `main.tex`, Section 4.3 (lines 1132–1174):
  - Definition `\ref{89}` (lines 1134–1136), Theorem `\ref{C}` & Proposition L1152 (lines
    1140–1154), Elduque–Labra Theorem 4.4 (lines 1156–1162), Definition `m`LI & Corollary L1172
    (lines 1166–1174).

## Formalization notes

- **Definition `\ref{89}` (line 1134)**: `Aut_K(A)` denotes algebra automorphisms (which on
  `OfMatrix (diagMatrix (Fin 2) ℚ)` is isomorphic to `S_2` of order `2`), whereas
  `S_n ⋉ (Kˣ)^n` is the linear monomial group inside `GL_K(A)` acting on natural bases; we
  formalize `HasUniqueNaturalBasis` via monomial equivalence of natural bases and exhibit the
  distinction on `OfMatrix (diagMatrix (Fin 2) ℚ)`.
- **Theorem `\ref{C}` (`→`) & Proposition L1152 (`→`) (lines 1140–1154)**: while `2`LI implies a
  unique natural basis over every field, the converse requires `|K| ≥ 4`
  (`∃ t : K, t ≠ 0 ∧ t^2 ≠ 1`): over `ℤ₂` (`!![1, 0; 1, 0]`) and `ℤ₃` (`!![1, 0; -1, 0]`), the
  resulting 2D non-degenerate evolution algebras have a unique natural basis yet fail `2`LI.
- **Corollary L1172 (line 1173)**: under `2`LI, a natural idempotent exists iff the unique
  natural basis contains a *scalar* idempotent `e^2 = k e` (`k ≠ 0`), rather than a literal
  idempotent `e^2 = e` (counterexample `OfMatrix !![2, 0; 0, 3]` over `ℚ`).
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2505_01444

/-! ### 1. Monomial equivalence of bases and unique natural bases (`main.tex` L1132–1136) -/

section UniqueNaturalBasis

section Def89
variable {ι K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]

/-- Two bases `b` and `c` indexed by `ι` are monomially equivalent if `c` is obtained from `b`
by a permutation `σ : Equiv.Perm ι` and unit scalings `t : ι → Kˣ`. -/
def IsMonomialBasisEquiv (b c : Module.Basis ι K A) : Prop :=
  ∃ (σ : Equiv.Perm ι) (t : ι → Kˣ), ∀ i : ι, c i = (t i : K) • b (σ i)

theorem isMonomialBasisEquiv_def (b c : Module.Basis ι K A) :
    IsMonomialBasisEquiv b c =
      (∃ (σ : Equiv.Perm ι) (t : ι → Kˣ), ∀ i : ι, c i = (t i : K) • b (σ i)) := rfl

@[simp, grind =] theorem isMonomialBasisEquiv_iff (b c : Module.Basis ι K A) :
    IsMonomialBasisEquiv b c ↔
      ∃ (σ : Equiv.Perm ι) (t : ι → Kˣ), ∀ i : ι, c i = (t i : K) • b (σ i) := Iff.rfl

theorem IsMonomialBasisEquiv.refl (b : Module.Basis ι K A) : IsMonomialBasisEquiv b b :=
  ⟨1, 1, fun _ ↦ by simp⟩

theorem IsMonomialBasisEquiv.symm {b c : Module.Basis ι K A} (h : IsMonomialBasisEquiv b c) :
    IsMonomialBasisEquiv c b := by
  rcases h with ⟨σ, t, hbc⟩
  refine ⟨σ.symm, fun j ↦ (t (σ.symm j))⁻¹, fun j ↦ ?_⟩
  have h1 := hbc (σ.symm j)
  rw [Equiv.apply_symm_apply] at h1
  dsimp only
  rw [h1, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem IsMonomialBasisEquiv.trans {b c d : Module.Basis ι K A}
    (h1 : IsMonomialBasisEquiv b c) (h2 : IsMonomialBasisEquiv c d) :
    IsMonomialBasisEquiv b d := by
  rcases h1 with ⟨σ₁, t₁, hbc⟩
  rcases h2 with ⟨σ₂, t₂, hcd⟩
  refine ⟨σ₂.trans σ₁, fun i ↦ t₂ i * t₁ (σ₂ i), fun i ↦ ?_⟩
  rw [hcd i, hbc (σ₂ i), smul_smul, Units.val_mul, Equiv.trans_apply]

end Def89

section UniqueDef
variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A finite-dimensional evolution algebra `A` over `K` has a unique natural basis if it admits a
natural basis of dimension `n = Module.finrank K A` and any two natural bases indexed by `Fin n`
are monomially equivalent. -/
def HasUniqueNaturalBasis : Prop :=
  FiniteDimensional K A ∧ EvolutionAlgebra.IsEvolutionAlgebra K A ∧
    ∀ (b c : Module.Basis (Fin (Module.finrank K A)) K A),
      EvolutionAlgebra.IsNaturalBasis b → EvolutionAlgebra.IsNaturalBasis c →
      IsMonomialBasisEquiv b c

theorem hasUniqueNaturalBasis_def :
    HasUniqueNaturalBasis K A =
      (FiniteDimensional K A ∧ EvolutionAlgebra.IsEvolutionAlgebra K A ∧
        ∀ (b c : Module.Basis (Fin (Module.finrank K A)) K A),
          EvolutionAlgebra.IsNaturalBasis b → EvolutionAlgebra.IsNaturalBasis c →
          IsMonomialBasisEquiv b c) := rfl

@[simp, grind =] theorem hasUniqueNaturalBasis_iff :
    HasUniqueNaturalBasis K A ↔
      FiniteDimensional K A ∧ EvolutionAlgebra.IsEvolutionAlgebra K A ∧
        ∀ (b c : Module.Basis (Fin (Module.finrank K A)) K A),
          EvolutionAlgebra.IsNaturalBasis b → EvolutionAlgebra.IsNaturalBasis c →
          IsMonomialBasisEquiv b c := Iff.rfl

end UniqueDef

/-- `OfMatrix (diagMatrix (Fin n) K)` has a unique natural basis over every field `K`. -/
theorem diagMatrix_hasUniqueNaturalBasis (n : ℕ) (K : Type*) [Field K] :
    HasUniqueNaturalBasis K
      (EvolutionAlgebra.OfMatrix (EvolutionAlgebra.diagMatrix (Fin n) K)) := by
  have : FiniteDimensional K
      (EvolutionAlgebra.OfMatrix (EvolutionAlgebra.diagMatrix (Fin n) K)) :=
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis _)
  refine ⟨this, EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _, fun b c hb hc ↦ ?_⟩
  exact EvolutionAlgebra.exists_perm_units_of_isNaturalBasis_of_isPerfect b c hb hc
    EvolutionAlgebra.isPerfect_ofMatrix_diagMatrix

/-- Erratum witness for Definition `\ref{89}`: on `A = OfMatrix (diagMatrix (Fin 2) ℚ)`, `A` has
a unique natural basis, `Aut_ℚ(A)` is isomorphic to `Equiv.Perm (Fin 2)` (finite of cardinality
`2`), whereas the linear monomial group `Equiv.Perm (Fin 2) × (Fin 2 → ℚˣ)` is infinite. -/
theorem diagMatrix_fin2_rat_aut_vs_monomial :
    let A := EvolutionAlgebra.OfMatrix (EvolutionAlgebra.diagMatrix (Fin 2) ℚ)
    HasUniqueNaturalBasis ℚ A ∧
      Nonempty ((A ≃ₙₐ[ℚ] A) ≃* Equiv.Perm (Fin 2)) ∧
      Nat.card (A ≃ₙₐ[ℚ] A) = 2 ∧
      Infinite (Equiv.Perm (Fin 2) × (Fin 2 → ℚˣ)) := by
  intro A
  refine ⟨diagMatrix_hasUniqueNaturalBasis 2 ℚ, ⟨EvolutionAlgebra.diagMatrixAutEquivPerm⟩, ?_, ?_⟩
  · rw [Nat.card_congr EvolutionAlgebra.diagMatrixAutEquivPerm.toEquiv, Nat.card_perm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  · have : Infinite ℚˣ := Infinite.of_injective
      (fun n : ℕ ↦ Units.mk0 ((n : ℚ) + 1) (by positivity))
      (fun a b h ↦ by
        have hv : ((a : ℚ) + 1) = (b : ℚ) + 1 := congrArg Units.val h
        exact Nat.cast_injective (add_right_cancel hv))
    infer_instance

end UniqueNaturalBasis

/-! ### 2. Property `2`-LI, Theorem `\ref{C}`, and small-field sharpness (`main.tex` L1140–1154) -/

section PropertyTwoLI

section TwoLIDefs

variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- An evolution algebra `A` has property `2`LI if for every natural basis `b` and every pair of
distinct basis vectors `b i, b j`, their squares `b i * b i` and `b j * b j` are linearly
independent. -/
def HasPropTwoLI : Prop :=
  ∀ (s : Set A) (b : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis b →
    ∀ i j : s, i ≠ j → LinearIndependent K ![b i * b i, b j * b j]

theorem hasPropTwoLI_def :
    HasPropTwoLI K A =
      (∀ (s : Set A) (b : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis b →
        ∀ i j : s, i ≠ j → LinearIndependent K ![b i * b i, b j * b j]) := rfl

@[simp, grind =] theorem hasPropTwoLI_iff :
    HasPropTwoLI K A ↔
      ∀ (s : Set A) (b : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis b →
        ∀ i j : s, i ≠ j → LinearIndependent K ![b i * b i, b j * b j] := Iff.rfl

end TwoLIDefs

theorem HasPropTwoLI.forall_basis {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (h2 : HasPropTwoLI K A) {ι : Type*} (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b) {i j : ι} (hij : i ≠ j) :
    LinearIndependent K ![b i * b i, b j * b j] := by
  let e : ι ≃ Set.range b := Equiv.ofInjective b b.injective
  let b' : Module.Basis (Set.range b) K A := b.reindex e
  have hb' : EvolutionAlgebra.IsNaturalBasis b' := fun u v huv ↦ by
    simp only [b', Module.Basis.reindex_apply]
    exact hb _ _ (e.symm.injective.ne huv)
  simpa [b', e] using h2 (Set.range b) b' hb' (e i) (e j) (e.injective.ne hij)

section TheoremCProofs

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private lemma linearIndependent_pair_iff {u v : A} :
    LinearIndependent K ![u, v] ↔ ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b hab
    have hsum : ∑ i : Fin 2, ![a, b] i • ![u, v] i = 0 := by
      rw [Fin.sum_univ_two]; exact hab
    exact ⟨by simpa using h ![a, b] hsum 0, by simpa using h ![a, b] hsum 1⟩
  · intro h c hc i
    rw [Fin.sum_univ_two] at hc
    obtain ⟨h0, h1⟩ := h (c 0) (c 1) hc
    fin_cases i <;> assumption

private lemma basis_twoLI_implies_monomial {ι : Type*} [Finite ι]
    (b c : Module.Basis ι K A) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hc : EvolutionAlgebra.IsNaturalBasis c)
    (h2 : ∀ i j : ι, i ≠ j → LinearIndependent K ![b i * b i, b j * b j]) :
    IsMonomialBasisEquiv b c := by
  classical
  have := Fintype.ofFinite ι
  have hsupp_le_one : ∀ i : ι, (b.repr (c i)).support.card ≤ 1 := by
    intro i
    by_contra hgt
    have hS : 2 ≤ (b.repr (c i)).support.card := by omega
    let S : Finset ι := (b.repr (c i)).support
    let T : A →ₗ[K] (ι → K) :=
      { toFun := fun y m ↦ b.repr (c i) m * b.repr y m
        map_add' := fun y₁ y₂ ↦ by ext m; simp [mul_add]
        map_smul' := fun r y ↦ by ext m; simp [mul_left_comm] }
    let sqSum : (ι → K) →ₗ[K] A :=
      { toFun := fun w ↦ ∑ m : ι, w m • (b m * b m)
        map_add' := fun w₁ w₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r w ↦ by
          simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
    let H : Submodule K A := Submodule.span K (Set.range fun p : {k : ι // k ≠ i} ↦ c p.1)
    have hH_ker : H ≤ LinearMap.ker (sqSum.comp T) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨k, hki⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      change ∑ m : ι, (b.repr (c i) m * b.repr (c k) m) • (b m * b m) = 0
      have hmul : c i * c k = ∑ m : ι, (b.repr (c i) m * b.repr (c k) m) • (b m * b m) := by
        rw [hb.mul_eq_sum_repr]
        refine Finset.sum_subset (Finset.subset_univ _) fun m _ hnm ↦ ?_
        simp [show b.repr (c i) m = 0 by simpa [Finsupp.mem_support_iff] using hnm]
      exact hmul.symm.trans (hc i k hki.symm)
    have hH_rank : Module.finrank K H + 1 = Fintype.card ι := by
      have hli_sub : LinearIndependent K (fun p : {k : ι // k ≠ i} ↦ c p.1) :=
        c.linearIndependent.comp Subtype.val Subtype.val_injective
      have hcard_ne : Fintype.card {k : ι // k ≠ i} = Fintype.card ι - 1 := by
        simp
      rw [finrank_span_eq_card hli_sub, hcard_ne]
      exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)
    let projS : A →ₗ[K] ({m : ι // m ∈ S} → K) :=
      { toFun := fun y m ↦ b.repr y m.1
        map_add' := fun y₁ y₂ ↦ by ext m; simp
        map_smul' := fun r y ↦ by ext m; simp }
    have hker_eq : LinearMap.ker T = LinearMap.ker projS := by
      ext y
      simp only [LinearMap.mem_ker, funext_iff, T, projS, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.zero_apply, Subtype.forall, S, Finsupp.mem_support_iff]
      refine ⟨fun h m hm ↦ (mul_eq_zero.mp (h m)).resolve_left hm, fun h m ↦ ?_⟩
      by_cases hm : b.repr (c i) m = 0
      · simp [hm]
      · simp [h m hm]
    have hprojS_range : LinearMap.range projS = ⊤ := by
      refine eq_top_iff.mpr fun g _ ↦ ?_
      refine ⟨∑ m : {m : ι // m ∈ S}, g m • b m.1, ?_⟩
      ext m₀
      simp only [projS, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        Module.Basis.repr_self]
      rw [Finset.sum_apply, Finset.sum_eq_single m₀]
      · simp
      · intro m _ hmm₀
        simp [Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hmm₀.symm)]
      · intro hnm; exact (hnm (Finset.mem_univ m₀)).elim
    have : FiniteDimensional K A := Module.Finite.of_basis b
    have hkerT_rank : S.card + Module.finrank K (LinearMap.ker T) = Fintype.card ι := by
      have hrk := LinearMap.finrank_range_add_finrank_ker projS
      rw [hprojS_range, finrank_top, Module.finrank_pi, Fintype.card_coe, ← hker_eq,
        Module.finrank_eq_card_basis b] at hrk
      exact hrk
    let W : Submodule K (ι → K) := H.map T
    let TH : H →ₗ[K] (ι → K) := T.domRestrict H
    have hTH_range : LinearMap.range TH = W := by
      ext w
      simp [TH, W]
    have hTH_ker_le : Module.finrank K (LinearMap.ker TH) ≤ Module.finrank K (LinearMap.ker T) := by
      have hmap_le : (LinearMap.ker TH).map H.subtype ≤ LinearMap.ker T := by
        rintro _ ⟨⟨y, hyH⟩, hyK, rfl⟩
        simpa [TH] using hyK
      have hfin := Submodule.finrank_mono hmap_le
      rwa [← (Submodule.equivMapOfInjective H.subtype H.subtype_injective
        (LinearMap.ker TH)).finrank_eq] at hfin
    have hW_rank : S.card ≤ Module.finrank K W + 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker TH
      rw [hTH_range] at hrk
      omega
    obtain ⟨m₁, hm₁S, m₂, hm₂S, hm₁₂⟩ :=
      Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hS)
    let S' : Finset ι := (S.erase m₁).erase m₂
    have hS'_card : S'.card + 2 = S.card := by
      have hm₂_er : m₂ ∈ S.erase m₁ := Finset.mem_erase.mpr ⟨hm₁₂.symm, hm₂S⟩
      have h1 : (S.erase m₁).card + 1 = S.card := Finset.card_erase_add_one hm₁S
      have h2 : S'.card + 1 = (S.erase m₁).card := Finset.card_erase_add_one hm₂_er
      omega
    let res : W →ₗ[K] ({m : ι // m ∈ S'} → K) :=
      { toFun := fun w m ↦ w.1 m.1
        map_add' := fun w₁ w₂ ↦ by ext m; rfl
        map_smul' := fun r w ↦ by ext m; rfl }
    have hker_res_ne : LinearMap.ker res ≠ ⊥ := by
      intro hbot
      have hrk := LinearMap.finrank_range_add_finrank_ker res
      rw [hbot, finrank_bot, add_zero] at hrk
      have hle : Module.finrank K (LinearMap.range res) ≤
          Module.finrank K ({m : ι // m ∈ S'} → K) := Submodule.finrank_le _
      rw [Module.finrank_pi, Fintype.card_coe] at hle
      omega
    obtain ⟨⟨w, hwW⟩, hwK, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_res_ne
    obtain ⟨y, hyH, rfl⟩ := Submodule.mem_map.mp hwW
    have hsq0 : sqSum (T y) = 0 := hH_ker hyH
    have hw_zero_outside : ∀ m : ι, m ≠ m₁ → m ≠ m₂ → T y m = 0 := by
      intro m hnm₁ hnm₂
      by_cases hmS : m ∈ S
      · have hmS' : m ∈ S' :=
          Finset.mem_erase.mpr ⟨hnm₂, Finset.mem_erase.mpr ⟨hnm₁, hmS⟩⟩
        have hres0 := congrFun (LinearMap.mem_ker.mp hwK) ⟨m, hmS'⟩
        exact hres0
      · have hci0 : b.repr (c i) m = 0 := Finsupp.notMem_support_iff.mp hmS
        simp [T, hci0]
    have hsum_two : T y m₁ • (b m₁ * b m₁) + T y m₂ • (b m₂ * b m₂) = 0 := by
      rw [← hsq0]
      change T y m₁ • (b m₁ * b m₁) + T y m₂ • (b m₂ * b m₂) = ∑ m : ι, T y m • (b m * b m)
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₁)]
      have hm₂_er : m₂ ∈ Finset.univ.erase m₁ :=
        Finset.mem_erase.mpr ⟨hm₁₂.symm, Finset.mem_univ m₂⟩
      rw [← Finset.add_sum_erase _ _ hm₂_er, ← add_assoc]
      have hrest : ∑ m ∈ (Finset.univ.erase m₁).erase m₂, T y m • (b m * b m) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hnm₂ : m ≠ m₂ := (Finset.mem_erase.mp hm).1
        have hnm₁ : m ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        rw [hw_zero_outside m hnm₁ hnm₂, zero_smul]
      rw [hrest, add_zero]
    obtain ⟨hwm₁, hwm₂⟩ := linearIndependent_pair_iff.mp (h2 m₁ m₂ hm₁₂) (T y m₁) (T y m₂) hsum_two
    apply hw_ne
    apply Subtype.ext
    ext m
    by_cases hm₁ : m = m₁
    · subst hm₁; exact hwm₁
    · by_cases hm₂ : m = m₂
      · subst hm₂; exact hwm₂
      · exact hw_zero_outside m hm₁ hm₂
  have hex_single : ∀ i : ι, ∃ (j : ι) (u : Kˣ), c i = (u : K) • b j := by
    intro i
    have hne : (b.repr (c i)).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact c.ne_zero i (b.repr.injective (h0.trans (map_zero b.repr).symm))
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp
      (le_antisymm (hsupp_le_one i) (Finset.one_le_card.mpr hne))
    have hcoeff_ne : b.repr (c i) j ≠ 0 := by
      rw [← Finsupp.mem_support_iff, hj_eq]
      exact Finset.mem_singleton_self j
    refine ⟨j, Units.mk0 _ hcoeff_ne, ?_⟩
    apply b.repr.injective
    ext m
    simp only [Units.val_mk0, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases hmj : m = j
    · subst hmj; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hmj]
      rw [← Finsupp.notMem_support_iff, hj_eq, Finset.mem_singleton]
      exact hmj
  choose f t hft using hex_single
  have hf_inj : Function.Injective f := by
    intro i k hfik
    by_contra hik
    have hdep : (t k : K) • c i - (t i : K) • c k = 0 := by
      rw [hft i, hft k, hfik, smul_smul, smul_smul, mul_comm, sub_self]
    have hli_ik : LinearIndependent K ![c i, c k] := by
      rw [linearIndependent_pair_iff]
      intro a d had
      have hsum : ∑ p : Fin 2, ![a, d] p • c (![i, k] p) = 0 := by
        rw [Fin.sum_univ_two]; exact had
      have hinj : Function.Injective ![i, k] := fun p q hpq ↦ by
        fin_cases p <;> fin_cases q <;> simp_all
      have hc0 := Fintype.linearIndependent_iff.mp
        (c.linearIndependent.comp ![i, k] hinj) ![a, d] hsum
      exact ⟨by simpa using hc0 0, by simpa using hc0 1⟩
    obtain ⟨hk0, _⟩ := linearIndependent_pair_iff.mp hli_ik (t k : K) (-(t i : K))
      (by simpa [sub_eq_add_neg, neg_smul] using hdep)
    exact (t k).ne_zero hk0
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), t, hft⟩

/-- Theorem `\ref{C}` (`←`) and Proposition L1152 (`←`): if a finite-dimensional evolution algebra
`A` over `K` has property `2`LI, then `A` has a unique natural basis. -/
theorem hasUniqueNaturalBasis_of_hasPropTwoLI [FiniteDimensional K A]
    (hev : EvolutionAlgebra.IsEvolutionAlgebra K A) (h2 : HasPropTwoLI K A) :
    HasUniqueNaturalBasis K A :=
  ⟨‹_›, hev, fun b c hb hc ↦
    basis_twoLI_implies_monomial b c hb hc (fun _ _ hij ↦ h2.forall_basis b hb hij)⟩

/-- Theorem `\ref{C}` (`←` consistency): if a finite-dimensional evolution algebra `A` admits a
natural basis `b` whose distinct basis squares are pairwise linearly independent, then *every*
natural basis of `A` has this property (`HasPropTwoLI K A`). -/
theorem hasPropTwoLI_of_exists_naturalBasis_twoLI [FiniteDimensional K A]
    {ι : Type*} [Finite ι] (b : Module.Basis ι K A) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (h2 : ∀ i j : ι, i ≠ j → LinearIndependent K ![b i * b i, b j * b j]) :
    HasPropTwoLI K A := by
  intro s c hc
  have := Fintype.ofFinite ι
  have hs_fin : Finite s := Module.Finite.finite_basis c
  have := Fintype.ofFinite s
  have hcard_eq : Fintype.card s = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis c, ← Module.finrank_eq_card_basis b]
  let e : ι ≃ s := Fintype.equivOfCardEq hcard_eq.symm
  let c' : Module.Basis ι K A := c.reindex e.symm
  have hc' : EvolutionAlgebra.IsNaturalBasis c' := fun i j hij ↦ by
    simp only [c', Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hc (e i) (e j) (e.injective.ne hij)
  obtain ⟨σ, t, hbc⟩ := basis_twoLI_implies_monomial b c' hb hc' h2
  intro m n hmn
  rw [linearIndependent_pair_iff]
  intro u v huv
  let i := e.symm m
  let j := e.symm n
  have hij : i ≠ j := e.symm.injective.ne hmn
  have hσij : σ i ≠ σ j := σ.injective.ne hij
  have hci : c m = (t i : K) • b (σ i) := by
    simpa [c', i] using hbc i
  have hcj : c n = (t j : K) • b (σ j) := by
    simpa [c', j] using hbc j
  rw [hci, hcj, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, smul_smul] at huv
  obtain ⟨h1, h2'⟩ := linearIndependent_pair_iff.mp (h2 (σ i) (σ j) hσij) _ _ huv
  have ht1 : (t i : K) * (t i : K) ≠ 0 := mul_ne_zero (t i).ne_zero (t i).ne_zero
  have ht2 : (t j : K) * (t j : K) ≠ 0 := mul_ne_zero (t j).ne_zero (t j).ne_zero
  exact ⟨(mul_eq_zero.mp h1).resolve_right ht1, (mul_eq_zero.mp h2').resolve_right ht2⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private lemma basis_replace_two {ι : Type*} [DecidableEq ι] (b : Module.Basis ι K A)
    {i j : ι} (hij : i ≠ j) {α β γ δ : K} (hdet : α * δ - β * γ ≠ 0) :
    let f : ι → A := fun k ↦
      if k = i then α • b i + β • b j
      else if k = j then γ • b i + δ • b j
      else b k
    LinearIndependent K f ∧ ⊤ ≤ Submodule.span K (Set.range f) := by
  intro f
  have hli : LinearIndependent K f := by
    rw [linearIndependent_iff']
    intro s g hg k hk
    have hcoeff_b : ∀ m : ι,
        (if m = i then (if i ∈ s then g i * α else 0) + (if j ∈ s then g j * γ else 0)
         else if m = j then (if j ∈ s then g j * δ else 0) + (if i ∈ s then g i * β else 0)
         else if m ∈ s then g m else 0) = 0 := by
      intro m
      have hrep := congrArg (fun x ↦ b.repr x m) hg
      simp only [map_sum, map_smul, map_zero, Finsupp.zero_apply] at hrep
      have hrep_sum : (∑ x ∈ s, g x • b.repr (f x)) m = ∑ x ∈ s, g x * b.repr (f x) m := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha]
      rw [hrep_sum] at hrep
      by_cases hmi : m = i
      · subst hmi
        have hsum_split : ∑ x ∈ s, g x * b.repr (f x) m =
            (if m ∈ s then g m * α else 0) + (if j ∈ s then g j * γ else 0) := by
          have hterm1 : ∑ x ∈ s, g x * b.repr (f x) m =
              (if m ∈ s then g m * α else 0) + ∑ x ∈ s.erase m, g x * b.repr (f x) m := by
            by_cases hms : m ∈ s
            · rw [← Finset.add_sum_erase _ _ hms]
              have hfm : b.repr (f m) m = α := by simp [f, map_add, map_smul, hij.symm]
              simp only [hms, ↓reduceIte, hfm]
            · simp only [hms, ↓reduceIte, Finset.erase_eq_of_notMem hms, zero_add]
          rw [hterm1]
          congr 1
          by_cases hjs : j ∈ s
          · have hj_er : j ∈ s.erase m := Finset.mem_erase.mpr ⟨hij.symm, hjs⟩
            rw [← Finset.add_sum_erase _ _ hj_er]
            have hfj : b.repr (f j) m = γ := by simp [f, hij.symm, map_add, map_smul]
            have hrest : ∑ x ∈ (s.erase m).erase j, g x * b.repr (f x) m = 0 := by
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
              have hxm : x ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [f, hxm, hxj, Finsupp.single_eq_of_ne (Ne.symm hxm)]
            simp only [hjs, ↓reduceIte, hfj, hrest, add_zero]
          · simp only [hjs, ↓reduceIte]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
            have hxj : x ≠ j := fun h ↦ hjs (h ▸ (Finset.mem_erase.mp hx).2)
            simp [f, hxm, hxj, Finsupp.single_eq_of_ne (Ne.symm hxm)]
        simp only [↓reduceIte, ← hsum_split]
        exact hrep
      · by_cases hmj : m = j
        · subst hmj
          have hsum_split : ∑ x ∈ s, g x * b.repr (f x) m =
              (if m ∈ s then g m * δ else 0) + (if i ∈ s then g i * β else 0) := by
            have hterm1 : ∑ x ∈ s, g x * b.repr (f x) m =
                (if m ∈ s then g m * δ else 0) + ∑ x ∈ s.erase m, g x * b.repr (f x) m := by
              by_cases hms : m ∈ s
              · rw [← Finset.add_sum_erase _ _ hms]
                have hfm : b.repr (f m) m = δ := by simp [f, hij.symm, map_add, map_smul]
                simp only [hms, ↓reduceIte, hfm]
              · simp only [hms, ↓reduceIte, Finset.erase_eq_of_notMem hms, zero_add]
            rw [hterm1]
            congr 1
            by_cases his : i ∈ s
            · have hi_er : i ∈ s.erase m := Finset.mem_erase.mpr ⟨hij, his⟩
              rw [← Finset.add_sum_erase _ _ hi_er]
              have hfi : b.repr (f i) m = β := by simp [f, hij, map_add, map_smul]
              have hrest : ∑ x ∈ (s.erase m).erase i, g x * b.repr (f x) m = 0 := by
                refine Finset.sum_eq_zero fun x hx ↦ ?_
                have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
                have hxm : x ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                simp [f, hxm, hxi, Finsupp.single_eq_of_ne (Ne.symm hxm)]
              simp only [his, ↓reduceIte, hfi, hrest, add_zero]
            · simp only [his, ↓reduceIte]
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
              have hxi : x ≠ i := fun h ↦ his (h ▸ (Finset.mem_erase.mp hx).2)
              simp [f, hxm, hxi, Finsupp.single_eq_of_ne (Ne.symm hxm)]
          simp only [hmi, ↓reduceIte, ← hsum_split]
          exact hrep
        · simp only [hmi, hmj, ↓reduceIte]
          by_cases hms : m ∈ s
          · simp only [hms, ↓reduceIte]
            rw [Finset.sum_eq_single m] at hrep
            · have hfm : b.repr (f m) m = 1 := by simp [f, hmi, hmj]
              rwa [hfm, mul_one] at hrep
            · intro x _ hxm
              by_cases hxi : x = i
              · subst hxi; simp [f, map_add, map_smul, Ne.symm hmi, Ne.symm hmj]
              · by_cases hxj : x = j
                · subst hxj; simp [f, hij.symm, map_add, map_smul, Ne.symm hmi, Ne.symm hmj]
                · simp [f, hxi, hxj, Finsupp.single_eq_of_ne (Ne.symm hxm)]
            · intro hnm; exact (hnm hms).elim
          · simp only [hms, ↓reduceIte]
    by_cases hki : k = i
    · subst hki
      have heq1 := hcoeff_b k
      have heq2 := hcoeff_b j
      simp only [hk, hij.symm, ↓reduceIte] at heq1 heq2
      by_cases hjs : j ∈ s
      · simp only [hjs, ↓reduceIte] at heq1 heq2
        have hmul : g k * (α * δ - β * γ) = 0 := by linear_combination δ * heq1 - γ * heq2
        exact (mul_eq_zero.mp hmul).resolve_right hdet
      · simp only [hjs, ↓reduceIte, add_zero, zero_add] at heq1 heq2
        by_contra hgk
        have hα0 : α = 0 := (mul_eq_zero.mp heq1).resolve_left hgk
        have hβ0 : β = 0 := (mul_eq_zero.mp heq2).resolve_left hgk
        exact hdet (by simp [hα0, hβ0])
    · by_cases hkj : k = j
      · subst hkj
        have heq1 := hcoeff_b i
        have heq2 := hcoeff_b k
        simp only [hk, hij.symm, ↓reduceIte] at heq1 heq2
        by_cases his : i ∈ s
        · simp only [his, ↓reduceIte] at heq1 heq2
          have hmul : g k * (α * δ - β * γ) = 0 := by linear_combination α * heq2 - β * heq1
          exact (mul_eq_zero.mp hmul).resolve_right hdet
        · simp only [his, ↓reduceIte, add_zero, zero_add] at heq1 heq2
          by_contra hgk
          have hγ0 : γ = 0 := (mul_eq_zero.mp heq1).resolve_left hgk
          have hδ0 : δ = 0 := (mul_eq_zero.mp heq2).resolve_left hgk
          exact hdet (by simp [hγ0, hδ0])
      · have heqk := hcoeff_b k
        simp only [hki, hkj, hk, ↓reduceIte] at heqk
        exact heqk
  have hsp : ⊤ ≤ Submodule.span K (Set.range f) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hfi : f i ∈ Submodule.span K (Set.range f) := Submodule.subset_span ⟨i, rfl⟩
    have hfj : f j ∈ Submodule.span K (Set.range f) := Submodule.subset_span ⟨j, rfl⟩
    have hfi_eq : f i = α • b i + β • b j := by simp [f]
    have hfj_eq : f j = γ • b i + δ • b j := by simp [f, hij.symm]
    by_cases hmi : m = i
    · subst hmi
      have hcomb : δ • f m - β • f j = (α * δ - β * γ) • b m := by
        rw [hfi_eq, hfj_eq]
        module
      have hmem : (α * δ - β * γ) • b m ∈ Submodule.span K (Set.range f) := by
        rw [← hcomb]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hfi) (Submodule.smul_mem _ _ hfj)
      have hinv := (Submodule.span K (Set.range f)).smul_mem (α * δ - β * γ)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hdet, one_smul] at hinv
    · by_cases hmj : m = j
      · subst hmj
        have hcomb : α • f m - γ • f i = (α * δ - β * γ) • b m := by
          rw [hfi_eq, hfj_eq]
          module
        have hmem : (α * δ - β * γ) • b m ∈ Submodule.span K (Set.range f) := by
          rw [← hcomb]
          exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hfj) (Submodule.smul_mem _ _ hfi)
        have hinv := (Submodule.span K (Set.range f)).smul_mem (α * δ - β * γ)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hdet, one_smul] at hinv
      · exact Submodule.subset_span ⟨m, by simp [f, hmi, hmj]⟩
  exact ⟨hli, hsp⟩

private lemma basis_twoLI_of_hasUniqueNaturalBasis [FiniteDimensional K A]
    (ht : ∃ t : K, t ≠ 0 ∧ t ^ 2 ≠ 1) (huniq : HasUniqueNaturalBasis K A)
    {ι : Type*} (b : Module.Basis ι K A) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (i j : ι) (hij : i ≠ j) :
    LinearIndependent K ![b i * b i, b j * b j] := by
  classical
  have : Finite ι := Module.Finite.finite_basis b
  have := Fintype.ofFinite ι
  have hcard : Fintype.card ι = Module.finrank K A := (Module.finrank_eq_card_basis b).symm
  let e : Fin (Module.finrank K A) ≃ ι := Fintype.equivOfCardEq (by simp [hcard])
  let b₀ : Module.Basis (Fin (Module.finrank K A)) K A := b.reindex e.symm
  have hb₀ : EvolutionAlgebra.IsNaturalBasis b₀ := fun p q hpq ↦ by
    simp only [b₀, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hb (e p) (e q) (e.injective.ne hpq)
  by_contra hdep
  have hnot_pair : ¬ ∀ x y : K, x • (b i * b i) + y • (b j * b j) = 0 → x = 0 ∧ y = 0 :=
    fun h ↦ hdep (linearIndependent_pair_iff.mpr h)
  push Not at hnot_pair
  obtain ⟨x, y, hxy, hne_xy⟩ := hnot_pair
  have hzero_case : ∀ u v : ι, u ≠ v → b v * b v = 0 → False := by
    intro u v huv hv0
    have hdet1 : (1 : K) * 1 - 1 * 0 ≠ 0 := by norm_num
    obtain ⟨hli_f, hsp_f⟩ := basis_replace_two b huv hdet1
    let f : ι → A := fun k ↦
      if k = u then (1 : K) • b u + (1 : K) • b v
      else if k = v then (0 : K) • b u + (1 : K) • b v
      else b k
    let c : Module.Basis ι K A := Module.Basis.mk hli_f hsp_f
    have hc : EvolutionAlgebra.IsNaturalBasis c := by
      intro p q hpq
      simp only [c, Module.Basis.mk_apply]
      by_cases hpu : p = u
      · subst hpu
        simp only [hpq.symm, ↓reduceIte, one_smul]
        by_cases hqv : q = v
        · subst hqv
          simp only [↓reduceIte, zero_smul, zero_add]
          rw [add_mul, hb p q hpq, hv0, add_zero]
        · simp only [hqv, ↓reduceIte]
          rw [add_mul, hb p q hpq, hb v q (Ne.symm hqv), add_zero]
      · by_cases hqu : q = u
        · subst hqu
          simp only [hpu, ↓reduceIte, one_smul]
          by_cases hpv : p = v
          · subst hpv
            simp only [↓reduceIte, zero_smul, zero_add]
            rw [mul_add, hb p q hpq, hv0, add_zero]
          · simp only [hpv, ↓reduceIte]
            rw [mul_add, hb p q hpq, hb p v hpv, add_zero]
        · have hfp : (if p = v then (0 : K) • b u + (1 : K) • b v else b p) = b p := by
            by_cases hpv : p = v <;> simp [hpv]
          have hfq : (if q = v then (0 : K) • b u + (1 : K) • b v else b q) = b q := by
            by_cases hqv : q = v <;> simp [hqv]
          simp only [hpu, hqu, ↓reduceIte, hfp, hfq]
          exact hb p q hpq
    let c₀ : Module.Basis (Fin (Module.finrank K A)) K A := c.reindex e.symm
    have hc₀ : EvolutionAlgebra.IsNaturalBasis c₀ := fun p q hpq ↦ by
      simp only [c₀, Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hc (e p) (e q) (e.injective.ne hpq)
    obtain ⟨σ, s, hmon⟩ := huniq.2.2 b₀ c₀ hb₀ hc₀
    have hbuv : b u + b v = (s (e.symm u) : K) • b (e (σ (e.symm u))) := by
      have h1 := hmon (e.symm u)
      simpa [c₀, b₀, c, f] using h1
    have hrep_v := congrArg (fun z ↦ b.repr z v) hbuv
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_same,
      zero_add] at hrep_v
    have heσ : v = e (σ (e.symm u)) := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at hrep_v
      exact one_ne_zero hrep_v
    have hrep_u := congrArg (fun z ↦ b.repr z u) hbuv
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv,
      add_zero] at hrep_u
    rw [← heσ, Finsupp.single_eq_of_ne huv] at hrep_u
    exact one_ne_zero hrep_u
  by_cases hbj0 : b j * b j = 0
  · exact hzero_case i j hij hbj0
  by_cases hbi0 : b i * b i = 0
  · exact hzero_case j i hij.symm hbi0
  have hx0 : x ≠ 0 := fun hx ↦ by
    rw [hx, zero_smul, zero_add] at hxy
    exact hbj0 ((smul_eq_zero.mp hxy).resolve_left (hne_xy hx))
  let r : K := -(x⁻¹ * y)
  have hr0 : r ≠ 0 := by
    intro hr
    have hy0 : y = 0 := by
      have h1 : x⁻¹ * y = 0 := neg_eq_zero.mp hr
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hx0)
    rw [hy0, zero_smul, add_zero] at hxy
    exact hbi0 ((smul_eq_zero.mp hxy).resolve_left hx0)
  have hbi_eq : b i * b i = r • (b j * b j) := by
    have h1 : x • (b i * b i) = -(y • (b j * b j)) := eq_neg_of_add_eq_zero_left hxy
    have h2' := congrArg (fun z : A ↦ x⁻¹ • z) h1
    rw [smul_smul, inv_mul_cancel₀ hx0, one_smul, smul_neg, smul_smul, ← neg_smul] at h2'
    exact h2'
  obtain ⟨t, ht0, ht2⟩ := ht
  have hex_s : ∃ s : K, s ≠ 0 ∧ r + s ^ 2 ≠ 0 := by
    by_cases h1r : r + 1 ^ 2 = 0
    · refine ⟨t, ht0, fun htr ↦ ht2 ?_⟩
      have hr_neg : r = -1 := by linear_combination h1r
      rw [hr_neg] at htr
      linear_combination htr
    · exact ⟨1, one_ne_zero, h1r⟩
  obtain ⟨s, hs0, hs_det⟩ := hex_s
  have hdet : (1 : K) * (-(r * s⁻¹)) - s * 1 ≠ 0 := by
    intro hd
    have hmul : s * ((1 : K) * (-(r * s⁻¹)) - s * 1) = 0 := by rw [hd, mul_zero]
    have hsimp : -(r + s ^ 2) = 0 := by
      calc -(r + s ^ 2) = -(r * (s * s⁻¹) + s ^ 2) := by rw [mul_inv_cancel₀ hs0, mul_one]
        _ = s * ((1 : K) * (-(r * s⁻¹)) - s * 1) := by ring
        _ = 0 := hmul
    exact hs_det (neg_eq_zero.mp hsimp)
  obtain ⟨hli_f, hsp_f⟩ := basis_replace_two b hij hdet
  let f : ι → A := fun k ↦
    if k = i then (1 : K) • b i + s • b j
    else if k = j then (1 : K) • b i + (-(r * s⁻¹)) • b j
    else b k
  let c : Module.Basis ι K A := Module.Basis.mk hli_f hsp_f
  have hc : EvolutionAlgebra.IsNaturalBasis c := by
    intro p q hpq
    simp only [c, Module.Basis.mk_apply]
    by_cases hpi : p = i
    · subst hpi
      by_cases hqj : q = j
      · subst hqj
        simp only [hij.symm, ↓reduceIte, one_smul]
        rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, hb p q hij,
          hb q p hij.symm, smul_mul_smul_comm, hbi_eq]
        simp only [smul_zero, add_zero, zero_add]
        have hc0 : r + s * (-(r * s⁻¹)) = 0 := by
          calc r + s * (-(r * s⁻¹)) = r * (1 - s * s⁻¹) := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hs0]; ring
        rw [← add_smul, hc0, zero_smul]
      · simp only [hpq.symm, hqj, ↓reduceIte, one_smul]
        rw [add_mul, hb p q hpq, smul_mul_assoc, hb j q (Ne.symm hqj), smul_zero, add_zero]
    · by_cases hpj : p = j
      · subst hpj
        by_cases hqi : q = i
        · subst hqi
          simp only [hij.symm, ↓reduceIte, one_smul]
          rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, hb q p hij,
            hb p q hij.symm, smul_mul_smul_comm, hbi_eq]
          simp only [smul_zero, add_zero, zero_add]
          have hc0 : r + (-(r * s⁻¹)) * s = 0 := by
            calc r + (-(r * s⁻¹)) * s = r * (1 - s * s⁻¹) := by ring
              _ = 0 := by rw [mul_inv_cancel₀ hs0]; ring
          rw [← add_smul, hc0, zero_smul]
        · simp only [hij.symm, hqi, hpq.symm, ↓reduceIte, one_smul]
          rw [add_mul, hb i q (Ne.symm hqi), smul_mul_assoc, hb p q hpq, smul_zero, add_zero]
      · by_cases hqi : q = i
        · subst hqi; simp only [hpi, hpj, ↓reduceIte, one_smul]
          rw [mul_add, hb p q hpq, mul_smul_comm, hb p j hpj, smul_zero, add_zero]
        · by_cases hqj : q = j
          · subst hqj; simp only [hpi, hpj, hij.symm, ↓reduceIte, one_smul]
            rw [mul_add, hb p i hpi, mul_smul_comm, hb p q hpq, smul_zero, add_zero]
          · simp only [hpi, hpj, hqi, hqj, ↓reduceIte]; exact hb p q hpq
  let c₀ : Module.Basis (Fin (Module.finrank K A)) K A := c.reindex e.symm
  have hc₀ : EvolutionAlgebra.IsNaturalBasis c₀ := fun p q hpq ↦ by
    simp only [c₀, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hc (e p) (e q) (e.injective.ne hpq)
  obtain ⟨σ, u, hmon⟩ := huniq.2.2 b₀ c₀ hb₀ hc₀
  have hbi_s : b i + s • b j = (u (e.symm i) : K) • b (e (σ (e.symm i))) := by
    have h1 := hmon (e.symm i); simpa [c₀, b₀, c, f] using h1
  have hrep_j := congrArg (fun z ↦ b.repr z j) hbi_s
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_eq_of_ne hij.symm, Finsupp.single_eq_same,
    zero_add] at hrep_j
  have heσ : j = e (σ (e.symm i)) := by
    by_contra hne; rw [Finsupp.single_eq_of_ne hne] at hrep_j; exact hs0 hrep_j
  have hrep_i := congrArg (fun z ↦ b.repr z i) hbi_s
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij,
    add_zero] at hrep_i
  rw [← heσ, Finsupp.single_eq_of_ne hij] at hrep_i; exact one_ne_zero hrep_i

/-- Theorem `\ref{C}` (`→`) and Proposition L1152 (`→`) for fields of cardinality `≥ 4`
(`∃ t : K, t ≠ 0 ∧ t ^ 2 ≠ 1`): if a finite-dimensional evolution algebra `A` over `K` has a
unique natural basis, then `A` has property `2`LI. -/
theorem hasPropTwoLI_of_hasUniqueNaturalBasis [FiniteDimensional K A]
    (ht : ∃ t : K, t ≠ 0 ∧ t ^ 2 ≠ 1) (huniq : HasUniqueNaturalBasis K A) :
    HasPropTwoLI K A :=
  fun _ b hb _ _ hij ↦ basis_twoLI_of_hasUniqueNaturalBasis ht huniq b hb _ _ hij

end TheoremCProofs

section SmallFieldSharpness

/-- `2 × 2` structure matrix over `ℤ₂` (`e₀² = e₀`, `e₁² = e₀`) yielding a non-degenerate
evolution algebra with a unique natural basis that fails property `2`LI. -/
def zmod2UniqueNonTwoLIMatrix : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 1, 0]

/-- `2 × 2` structure matrix over `ℤ₃` (`e₀² = e₀`, `e₁² = -e₀`) yielding a non-degenerate
evolution algebra with a unique natural basis that fails property `2`LI. -/
def zmod3UniqueNonTwoLIMatrix : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 0; -1, 0]

private lemma zmod2_unique_orthogonal_vectors (u v : Fin 2 → ZMod 2)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv_ne : u ≠ v)
    (horth : u 0 * v 0 + u 1 * v 1 = 0) :
    (u = ![1, 0] ∧ v = ![0, 1]) ∨ (u = ![0, 1] ∧ v = ![1, 0]) := by
  have hu_cases : u = ![1, 0] ∨ u = ![0, 1] ∨ u = ![1, 1] := by
    have h0 : u 0 = 0 ∨ u 0 = 1 := by
      generalize hx : u 0 = x; fin_cases x <;> first | exact .inl rfl | exact .inr rfl
    have h1 : u 1 = 0 ∨ u 1 = 1 := by
      generalize hx : u 1 = x; fin_cases x <;> first | exact .inl rfl | exact .inr rfl
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exfalso; apply hu0; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; ext i; fin_cases i <;> simp [h0, h1]
  have hv_cases : v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by
    have h0 : v 0 = 0 ∨ v 0 = 1 := by
      generalize hx : v 0 = x; fin_cases x <;> first | exact .inl rfl | exact .inr rfl
    have h1 : v 1 = 0 ∨ v 1 = 1 := by
      generalize hx : v 1 = x; fin_cases x <;> first | exact .inl rfl | exact .inr rfl
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exfalso; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; ext i; fin_cases i <;> simp [h0, h1]
  rcases hu_cases with rfl | rfl | rfl <;> rcases hv_cases with rfl | rfl | rfl
  · exact (huv_ne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exfalso; revert horth; decide
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (huv_ne rfl).elim
  · exfalso; revert horth; decide
  · exfalso; revert horth; decide
  · exfalso; revert horth; decide
  · exact (huv_ne rfl).elim

/-- Field-cardinality sharpness over `ℤ₂`: `OfMatrix zmod2UniqueNonTwoLIMatrix` is a
non-degenerate evolution algebra with a unique natural basis yet fails property `2`LI. -/
theorem not_hasPropTwoLI_of_hasUniqueNaturalBasis_zmod2 :
    let A := EvolutionAlgebra.OfMatrix zmod2UniqueNonTwoLIMatrix
    HasNonDegenerateNaturalBasis (ZMod 2) A ∧
      HasUniqueNaturalBasis (ZMod 2) A ∧ ¬ HasPropTwoLI (ZMod 2) A := by
  intro A
  have hnd : HasNonDegenerateNaturalBasis (ZMod 2) A :=
    HasNonDegenerateNaturalBasis.of_basis (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix)
      (EvolutionAlgebra.isNaturalBasis_stdBasis _) fun i h0 ↦ by
        fin_cases i
        · have h := congrFun h0 0
          rw [EvolutionAlgebra.stdBasis_mul_self] at h
          revert h; decide
        · have h := congrFun h0 0
          rw [EvolutionAlgebra.stdBasis_mul_self] at h
          revert h; decide
  have hmon_std : ∀ b : Module.Basis (Fin (Module.finrank (ZMod 2) A)) (ZMod 2) A,
      EvolutionAlgebra.IsNaturalBasis b →
      IsMonomialBasisEquiv
        ((EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix).reindex
          (Fintype.equivOfCardEq (by simp [A, EvolutionAlgebra.finrank_ofMatrix]))) b := by
    intro b hb
    let e : Fin 2 ≃ Fin (Module.finrank (ZMod 2) A) :=
      Fintype.equivOfCardEq (by simp [A, EvolutionAlgebra.finrank_ofMatrix])
    let s₀ := (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix).reindex e
    have hb0_ne : b (e 0) ≠ 0 := b.ne_zero (e 0)
    have hb1_ne : b (e 1) ≠ 0 := b.ne_zero (e 1)
    have hb01_ne : b (e 0) ≠ b (e 1) := fun h ↦ e.injective.ne (by decide) (b.injective h)
    have horth : (b (e 0) : Fin 2 → ZMod 2) 0 * (b (e 1) : Fin 2 → ZMod 2) 0 +
        (b (e 0) : Fin 2 → ZMod 2) 1 * (b (e 1) : Fin 2 → ZMod 2) 1 = 0 := by
      have hmul := congrFun (hb (e 0) (e 1) (e.injective.ne (by decide))) 0
      dsimp only [A] at hmul
      rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two] at hmul
      simp only [zmod2UniqueNonTwoLIMatrix, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmul
      change (1 : ZMod 2) *
          ((b (e 0) : Fin 2 → ZMod 2) 0 * (b (e 1) : Fin 2 → ZMod 2) 0) +
        (1 : ZMod 2) *
          ((b (e 0) : Fin 2 → ZMod 2) 1 * (b (e 1) : Fin 2 → ZMod 2) 1) = 0 at hmul
      simpa only [one_mul] using hmul
    rcases zmod2_unique_orthogonal_vectors (b (e 0)) (b (e 1)) hb0_ne hb1_ne hb01_ne horth with
      ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨1, fun _ ↦ 1, fun p ↦ ?_⟩
      have hp : p = e 0 ∨ p = e 1 := by
        obtain ⟨k, rfl⟩ := e.surjective p; fin_cases k <;> simp
      rcases hp with rfl | rfl
      · simp only [Equiv.Perm.coe_one, id_eq, Units.val_one, one_smul,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        rw [h0]; funext j; fin_cases j <;> (rw [EvolutionAlgebra.stdBasis_apply]; decide)
      · simp only [Equiv.Perm.coe_one, id_eq, Units.val_one, one_smul,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        rw [h1]; funext j; fin_cases j <;> (rw [EvolutionAlgebra.stdBasis_apply]; decide)
    · refine ⟨Equiv.swap (e 0) (e 1), fun _ ↦ 1, fun p ↦ ?_⟩
      have hp : p = e 0 ∨ p = e 1 := by
        obtain ⟨k, rfl⟩ := e.surjective p; fin_cases k <;> simp
      rcases hp with rfl | rfl
      · simp only [Equiv.swap_apply_left, Units.val_one, one_smul,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        rw [h0]; funext j; fin_cases j <;> (rw [EvolutionAlgebra.stdBasis_apply]; decide)
      · simp only [Equiv.swap_apply_right, Units.val_one, one_smul,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        rw [h1]; funext j; fin_cases j <;> (rw [EvolutionAlgebra.stdBasis_apply]; decide)
  have huniq : HasUniqueNaturalBasis (ZMod 2) A :=
    ⟨Module.Finite.of_basis (EvolutionAlgebra.stdBasis _),
      EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _, fun b c hb hc ↦
      (hmon_std b hb).symm.trans (hmon_std c hc)⟩
  have hnot2 : ¬ HasPropTwoLI (ZMod 2) A := by
    intro h2
    have hli := linearIndependent_pair_iff.mp
      (h2.forall_basis (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix)
        (EvolutionAlgebra.isNaturalBasis_stdBasis _) (by decide : (0 : Fin 2) ≠ 1))
      1 (-1)
    have heq : (1 : ZMod 2) •
          (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0 *
            EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0) +
        (-1 : ZMod 2) •
          (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1 *
            EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1) = 0 := by
      funext j; fin_cases j
      · change (1 : ZMod 2) *
            (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0 *
              EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0) 0 +
          (-1 : ZMod 2) *
            (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1 *
              EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1) 0 = 0
        rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_mul_self]; decide
      · change (1 : ZMod 2) *
            (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0 *
              EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 0) 1 +
          (-1 : ZMod 2) *
            (EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1 *
              EvolutionAlgebra.stdBasis zmod2UniqueNonTwoLIMatrix 1) 1 = 0
        rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_mul_self]; decide
    exact one_ne_zero (hli heq).1
  exact ⟨hnd, huniq, hnot2⟩

private lemma zmod3_ne_zero_eq_one_or_two (x : ZMod 3) (hx : x ≠ 0) : x = 1 ∨ x = 2 := by
  fin_cases x
  · exact absurd rfl hx
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod3_unique_orthogonal_vectors (u v : Fin 2 → ZMod 3)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (horth : u 0 * v 0 - u 1 * v 1 = 0)
    (hnot_prop : ∀ c : ZMod 3, u ≠ c • v) :
    (u 1 = 0 ∧ v 0 = 0) ∨ (u 0 = 0 ∧ v 1 = 0) := by
  have hu0_v0 : u 0 * v 0 = u 1 * v 1 := sub_eq_zero.mp horth
  by_cases hu_0 : u 0 = 0
  · have hu_1 : u 1 ≠ 0 := fun h1 ↦ hu0 (by ext i; fin_cases i <;> assumption)
    have hv_1 : v 1 = 0 :=
      (mul_eq_zero.mp (by rw [hu_0, zero_mul] at hu0_v0; exact hu0_v0.symm)).resolve_left hu_1
    exact Or.inr ⟨hu_0, hv_1⟩
  · by_cases hu_1 : u 1 = 0
    · have hv_0 : v 0 = 0 :=
        (mul_eq_zero.mp (by rw [hu_1, zero_mul] at hu0_v0; exact hu0_v0)).resolve_left hu_0
      exact Or.inl ⟨hu_1, hv_0⟩
    · exfalso
      by_cases hv_0 : v 0 = 0
      · have hv_1 : v 1 = 0 :=
          (mul_eq_zero.mp (by rw [hv_0, mul_zero] at hu0_v0; exact hu0_v0.symm)).resolve_left hu_1
        exact hv0 (by ext i; fin_cases i <;> assumption)
      · have hinv2 : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
        have h0 : u 0 = 1 ∨ u 0 = 2 := zmod3_ne_zero_eq_one_or_two (u 0) hu_0
        have h1 : u 1 = 1 ∨ u 1 = 2 := zmod3_ne_zero_eq_one_or_two (u 1) hu_1
        have w0 : v 0 = 1 ∨ v 0 = 2 := zmod3_ne_zero_eq_one_or_two (v 0) hv_0
        have hv_1 : v 1 ≠ 0 := fun h1 ↦ by
          rw [h1, mul_zero] at hu0_v0
          exact hu_0 ((mul_eq_zero.mp hu0_v0).resolve_right hv_0)
        have w1 : v 1 = 1 ∨ v 1 = 2 := zmod3_ne_zero_eq_one_or_two (v 1) hv_1
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
          rcases w0 with w0 | w0 <;> rcases w1 with w1 | w1
        all_goals first
          | (rw [h0, h1, w0, w1] at hu0_v0; revert hu0_v0; decide)
          | (apply hnot_prop (u 0 * (v 0)⁻¹); ext ⟨k, hk⟩
             rcases k with _ | _ | _
             · change u 0 = u 0 * (v 0)⁻¹ * v 0
               rw [h0, w0]; first | (rw [inv_one]; decide) | (rw [hinv2]; decide)
             · change u 1 = u 0 * (v 0)⁻¹ * v 1
               rw [h0, h1, w0, w1]; first | (rw [inv_one]; decide) | (rw [hinv2]; decide)
             · omega)

/-- Field-cardinality sharpness over `ℤ₃`: `OfMatrix zmod3UniqueNonTwoLIMatrix` is a
non-degenerate evolution algebra with a unique natural basis yet fails property `2`LI. -/
theorem not_hasPropTwoLI_of_hasUniqueNaturalBasis_zmod3 :
    let A := EvolutionAlgebra.OfMatrix zmod3UniqueNonTwoLIMatrix
    HasNonDegenerateNaturalBasis (ZMod 3) A ∧
      HasUniqueNaturalBasis (ZMod 3) A ∧ ¬ HasPropTwoLI (ZMod 3) A := by
  intro A
  classical
  have hnd : HasNonDegenerateNaturalBasis (ZMod 3) A :=
    HasNonDegenerateNaturalBasis.of_basis (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix)
      (EvolutionAlgebra.isNaturalBasis_stdBasis _) fun i h0 ↦ by
        fin_cases i
        · have h := congrFun h0 0
          rw [EvolutionAlgebra.stdBasis_mul_self] at h
          revert h; decide
        · have h := congrFun h0 0
          rw [EvolutionAlgebra.stdBasis_mul_self] at h
          revert h; decide
  have hmon_std : ∀ b : Module.Basis (Fin (Module.finrank (ZMod 3) A)) (ZMod 3) A,
      EvolutionAlgebra.IsNaturalBasis b →
      IsMonomialBasisEquiv
        ((EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix).reindex
          (Fintype.equivOfCardEq (by simp [A, EvolutionAlgebra.finrank_ofMatrix]))) b := by
    intro b hb
    let e : Fin 2 ≃ Fin (Module.finrank (ZMod 3) A) :=
      Fintype.equivOfCardEq (by simp [A, EvolutionAlgebra.finrank_ofMatrix])
    let s₀ := (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix).reindex e
    have he01 : e 0 ≠ e 1 := e.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    have hb0_ne : b (e 0) ≠ 0 := b.ne_zero (e 0)
    have hb1_ne : b (e 1) ≠ 0 := b.ne_zero (e 1)
    have horth : (b (e 0) : Fin 2 → ZMod 3) 0 * (b (e 1) : Fin 2 → ZMod 3) 0 -
        (b (e 0) : Fin 2 → ZMod 3) 1 * (b (e 1) : Fin 2 → ZMod 3) 1 = 0 := by
      have hmul := congrFun (hb (e 0) (e 1) he01) 0
      dsimp only [A] at hmul
      rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two] at hmul
      simp only [zmod3UniqueNonTwoLIMatrix, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, one_mul] at hmul
      change (b (e 0) : Fin 2 → ZMod 3) 0 * (b (e 1) : Fin 2 → ZMod 3) 0 +
        -((b (e 0) : Fin 2 → ZMod 3) 1 * (b (e 1) : Fin 2 → ZMod 3) 1) = 0 at hmul
      rwa [sub_eq_add_neg]
    have hnot_prop : ∀ c : ZMod 3, (b (e 0) : Fin 2 → ZMod 3) ≠ c • (b (e 1) : Fin 2 → ZMod 3) := by
      intro c hc
      have hlin : b (e 0) - c • b (e 1) = 0 := sub_eq_zero.mpr hc
      have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun p ↦ if p = e 0 then 1 else if p = e 1 then -c else 0)
        (by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e 0))]
          have he1_er : e 1 ∈ Finset.univ.erase (e 0) :=
            Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ he1_er]
          have hrest : ∑ p ∈ (Finset.univ.erase (e 0)).erase (e 1),
              (if p = e 0 then (1 : ZMod 3) else if p = e 1 then -c else 0) • b p = 0 := by
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hp1 : p ≠ e 1 := (Finset.mem_erase.mp hp).1
            have hp0 : p ≠ e 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
            simp [hp0, hp1]
          simp only [hrest, add_zero, ↓reduceIte, he01.symm,
            one_smul, neg_smul, ← sub_eq_add_neg]
          exact hlin) (e 0)
      simp at h0
    rcases zmod3_unique_orthogonal_vectors (b (e 0)) (b (e 1)) hb0_ne hb1_ne horth hnot_prop with
      ⟨hu1, hv0⟩ | ⟨hu0, hv1⟩
    · have hu0_ne : (b (e 0) : Fin 2 → ZMod 3) 0 ≠ 0 :=
        fun h0 ↦ hb0_ne (funext fun j ↦ by fin_cases j <;> assumption)
      have hv1_ne : (b (e 1) : Fin 2 → ZMod 3) 1 ≠ 0 :=
        fun h1 ↦ hb1_ne (funext fun j ↦ by fin_cases j <;> assumption)
      refine ⟨1, fun p ↦ if p = e 0 then Units.mk0 _ hu0_ne else Units.mk0 _ hv1_ne, fun p ↦ ?_⟩
      have hp : p = e 0 ∨ p = e 1 := by
        obtain ⟨k, rfl⟩ := e.surjective p; fin_cases k <;> simp
      rcases hp with rfl | rfl
      · dsimp only [s₀]
        simp only [Equiv.Perm.coe_one, id_eq, ↓reduceIte, Units.val_mk0,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        funext j; fin_cases j
        · change (b (e 0) : Fin 2 → ZMod 3) 0 =
            (b (e 0) : Fin 2 → ZMod 3) 0 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 0
          rw [EvolutionAlgebra.stdBasis_apply]; simp
        · change (b (e 0) : Fin 2 → ZMod 3) 1 =
            (b (e 0) : Fin 2 → ZMod 3) 0 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 1
          rw [EvolutionAlgebra.stdBasis_apply]; simp [hu1]
      · dsimp only [s₀]
        simp only [Equiv.Perm.coe_one, id_eq, he01.symm, ↓reduceIte,
          Units.val_mk0, Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        funext j; fin_cases j
        · change (b (e 1) : Fin 2 → ZMod 3) 0 =
            (b (e 1) : Fin 2 → ZMod 3) 1 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 0
          rw [EvolutionAlgebra.stdBasis_apply]; simp [hv0]
        · change (b (e 1) : Fin 2 → ZMod 3) 1 =
            (b (e 1) : Fin 2 → ZMod 3) 1 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 1
          rw [EvolutionAlgebra.stdBasis_apply]; simp
    · have hu1_ne : (b (e 0) : Fin 2 → ZMod 3) 1 ≠ 0 :=
        fun h1 ↦ hb0_ne (funext fun j ↦ by fin_cases j <;> assumption)
      have hv0_ne : (b (e 1) : Fin 2 → ZMod 3) 0 ≠ 0 :=
        fun h0 ↦ hb1_ne (funext fun j ↦ by fin_cases j <;> assumption)
      refine ⟨Equiv.swap (e 0) (e 1),
        fun p ↦ if p = e 0 then Units.mk0 _ hu1_ne else Units.mk0 _ hv0_ne, fun p ↦ ?_⟩
      have hp : p = e 0 ∨ p = e 1 := by
        obtain ⟨k, rfl⟩ := e.surjective p; fin_cases k <;> simp
      rcases hp with rfl | rfl
      · dsimp only [s₀]
        simp only [Equiv.swap_apply_left, ↓reduceIte, Units.val_mk0,
          Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        funext j; fin_cases j
        · change (b (e 0) : Fin 2 → ZMod 3) 0 =
            (b (e 0) : Fin 2 → ZMod 3) 1 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 0
          rw [EvolutionAlgebra.stdBasis_apply]; simp [hu0]
        · change (b (e 0) : Fin 2 → ZMod 3) 1 =
            (b (e 0) : Fin 2 → ZMod 3) 1 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 1
          rw [EvolutionAlgebra.stdBasis_apply]; simp
      · dsimp only [s₀]
        simp only [Equiv.swap_apply_right, he01.symm, ↓reduceIte,
          Units.val_mk0, Module.Basis.reindex_apply, e, Equiv.symm_apply_apply]
        funext j; fin_cases j
        · change (b (e 1) : Fin 2 → ZMod 3) 0 =
            (b (e 1) : Fin 2 → ZMod 3) 0 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 0
          rw [EvolutionAlgebra.stdBasis_apply]; simp
        · change (b (e 1) : Fin 2 → ZMod 3) 1 =
            (b (e 1) : Fin 2 → ZMod 3) 0 * EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 1
          rw [EvolutionAlgebra.stdBasis_apply]; simp [hv1]
  have huniq : HasUniqueNaturalBasis (ZMod 3) A :=
    ⟨Module.Finite.of_basis (EvolutionAlgebra.stdBasis _),
      EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _, fun b c hb hc ↦
      (hmon_std b hb).symm.trans (hmon_std c hc)⟩
  have hnot2 : ¬ HasPropTwoLI (ZMod 3) A := by
    intro h2
    have hli := linearIndependent_pair_iff.mp
      (h2.forall_basis (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix)
        (EvolutionAlgebra.isNaturalBasis_stdBasis _) (by decide : (0 : Fin 2) ≠ 1))
      1 1
    have heq : (1 : ZMod 3) •
          (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 *
            EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0) +
        (1 : ZMod 3) •
          (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 *
            EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1) = 0 := by
      funext j
      change (1 : ZMod 3) * (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0 *
          EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 0) j +
        (1 : ZMod 3) * (EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1 *
          EvolutionAlgebra.stdBasis zmod3UniqueNonTwoLIMatrix 1) j = 0
      rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_mul_self]
      fin_cases j <;> decide
    exact one_ne_zero (hli heq).1
  exact ⟨hnd, huniq, hnot2⟩

end SmallFieldSharpness

end PropertyTwoLI

/-! ### 3. Perfect evolution algebras, property `m`-LI, Corollary L1172 (`main.tex` L1156–1174) -/

section PerfectAndMLI

section MLIDefs

/-- An evolution algebra `A` over `K` has property `m`LI (`main.tex` line 1167) if `A` is
finite-dimensional and `m` is the largest natural number such that there exists a natural basis `b`
of `A` having `m` distinct vectors whose squares are linearly independent. -/
def HasPropMLI (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A] (m : ℕ) : Prop :=
  FiniteDimensional K A ∧
    (∃ (b : Module.Basis (Fin (Module.finrank K A)) K A)
        (f : Fin m → Fin (Module.finrank K A)),
        EvolutionAlgebra.IsNaturalBasis b ∧ Function.Injective f ∧
          LinearIndependent K (fun i : Fin m ↦ b (f i) * b (f i))) ∧
      ∀ (k : ℕ) (b : Module.Basis (Fin (Module.finrank K A)) K A)
          (f : Fin k → Fin (Module.finrank K A)),
        EvolutionAlgebra.IsNaturalBasis b → Function.Injective f →
        LinearIndependent K (fun i : Fin k ↦ b (f i) * b (f i)) → k ≤ m

theorem hasPropMLI_def (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A] (m : ℕ) :
    HasPropMLI K A m =
      (FiniteDimensional K A ∧
        (∃ (b : Module.Basis (Fin (Module.finrank K A)) K A)
            (f : Fin m → Fin (Module.finrank K A)),
            EvolutionAlgebra.IsNaturalBasis b ∧ Function.Injective f ∧
              LinearIndependent K (fun i : Fin m ↦ b (f i) * b (f i))) ∧
          ∀ (k : ℕ) (b : Module.Basis (Fin (Module.finrank K A)) K A)
              (f : Fin k → Fin (Module.finrank K A)),
            EvolutionAlgebra.IsNaturalBasis b → Function.Injective f →
            LinearIndependent K (fun i : Fin k ↦ b (f i) * b (f i)) → k ≤ m) := rfl

@[simp, grind =] theorem hasPropMLI_iff (K A : Type*) [Field K] [NonUnitalNonAssocRing A]
    [Module K A] (m : ℕ) :
    HasPropMLI K A m ↔
      FiniteDimensional K A ∧
        (∃ (b : Module.Basis (Fin (Module.finrank K A)) K A)
            (f : Fin m → Fin (Module.finrank K A)),
            EvolutionAlgebra.IsNaturalBasis b ∧ Function.Injective f ∧
              LinearIndependent K (fun i : Fin m ↦ b (f i) * b (f i))) ∧
          ∀ (k : ℕ) (b : Module.Basis (Fin (Module.finrank K A)) K A)
              (f : Fin k → Fin (Module.finrank K A)),
            EvolutionAlgebra.IsNaturalBasis b → Function.Injective f →
            LinearIndependent K (fun i : Fin k ↦ b (f i) * b (f i)) → k ≤ m := Iff.rfl

end MLIDefs

section MLITheorems

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Elduque–Labra Theorem 4.4 (`main.tex` line 1160): every finite-dimensional perfect evolution
algebra has a unique natural basis. -/
theorem hasUniqueNaturalBasis_of_isPerfect [FiniteDimensional K A]
    (hev : EvolutionAlgebra.IsEvolutionAlgebra K A) (hperf : NonAssocAlgebra.IsPerfect K A) :
    HasUniqueNaturalBasis K A :=
  ⟨‹_›, hev, fun b c hb hc ↦
    EvolutionAlgebra.exists_perm_units_of_isNaturalBasis_of_isPerfect b c hb hc hperf⟩

/-- Corollary L1172 (second part): a finite-dimensional evolution algebra `A` of dimension `n` is
perfect (`A^2 = A`) if and only if `A` has property `n`LI. -/
theorem isPerfect_iff_hasPropMLI [FiniteDimensional K A]
    (hev : EvolutionAlgebra.IsEvolutionAlgebra K A) :
    NonAssocAlgebra.IsPerfect K A ↔ HasPropMLI K A (Module.finrank K A) := by
  constructor
  · intro hperf
    obtain ⟨s, b₀, hb₀⟩ := hev
    have hfin_s : Finite s := Module.Finite.finite_basis b₀
    have := Fintype.ofFinite s
    let e : Fin (Module.finrank K A) ≃ s :=
      Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis b₀])
    let b : Module.Basis (Fin (Module.finrank K A)) K A := b₀.reindex e.symm
    have hb : EvolutionAlgebra.IsNaturalBasis b := fun i j hij ↦ by
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hb₀ (e i) (e j) (e.injective.ne hij)
    refine ⟨‹FiniteDimensional K A›, ⟨b, id, hb, Function.injective_id,
      EvolutionAlgebra.linearIndependent_mul_self_of_isPerfect b hb hperf⟩, ?_⟩
    intro k _ f _ hfinj _
    simpa using Fintype.card_le_of_injective f hfinj
  · rintro ⟨_, ⟨b, f, hb, hfinj, hli⟩, _⟩
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
    have hli_all : LinearIndependent K (fun i : Fin (Module.finrank K A) ↦ b i * b i) := by
      have hcomp := hli.comp (Equiv.ofBijective f hbij).symm (Equiv.bijective _).injective
      convert hcomp using 1
      ext i
      have hfix : f ((Equiv.ofBijective f hbij).symm i) = i :=
        (Equiv.ofBijective f hbij).apply_symm_apply i
      simp [hfix]
    have hspan : Submodule.span K (Set.range fun i : Fin (Module.finrank K A) ↦ b i * b i) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli_all, Fintype.card_fin])
    rw [NonAssocAlgebra.isPerfect_iff, EvolutionAlgebra.squareSubmodule_eq_span_mul_self b hb]
    exact hspan

/-- Repaired Corollary L1172 (first part): under property `2`LI, `A` admits a natural idempotent
if and only if every natural basis `b` contains an element `b i` with `b i * b i = k • b i` for
some `k ≠ 0` (so `k⁻¹ • b i` is a natural idempotent). -/
theorem cor1172_idempotent_scalar_repaired [FiniteDimensional K A]
    (hev : EvolutionAlgebra.IsEvolutionAlgebra K A) (h2 : HasPropTwoLI K A) :
    (∃ e : A, IsNaturalIdempotent K e) ↔
      ∀ (b : Module.Basis (Fin (Module.finrank K A)) K A),
        EvolutionAlgebra.IsNaturalBasis b →
        ∃ (i : Fin (Module.finrank K A)) (k : K), k ≠ 0 ∧ b i * b i = k • b i := by
  have huniq := hasUniqueNaturalBasis_of_hasPropTwoLI hev h2
  constructor
  · rintro ⟨e, he_idem, s, c, hc, i₀, hi₀⟩ b hb
    have hfin_s : Finite s := Module.Finite.finite_basis c
    have := Fintype.ofFinite s
    let eqv : Fin (Module.finrank K A) ≃ s :=
      Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis c])
    let c₀ : Module.Basis (Fin (Module.finrank K A)) K A := c.reindex eqv.symm
    have hc₀ : EvolutionAlgebra.IsNaturalBasis c₀ := fun p q hpq ↦ by
      simp only [c₀, Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hc (eqv p) (eqv q) (eqv.injective.ne hpq)
    obtain ⟨σ, t, hmon⟩ := huniq.2.2 b c₀ hb hc₀
    let p₀ : Fin (Module.finrank K A) := eqv.symm i₀
    have hc₀_p : c₀ p₀ = e := by simp [c₀, p₀, hi₀]
    have hrel : e = (t p₀ : K) • b (σ p₀) := by rw [← hc₀_p, hmon p₀]
    refine ⟨σ p₀, (t p₀ : K)⁻¹, inv_ne_zero (t p₀).ne_zero, ?_⟩
    have hsq : ((t p₀ : K) • b (σ p₀)) * ((t p₀ : K) • b (σ p₀)) =
        (t p₀ : K) • b (σ p₀) := by rw [← hrel, he_idem]
    rw [smul_mul_smul_comm] at hsq
    have hcancel := congrArg (fun z : A ↦ ((t p₀ : K)⁻¹ * (t p₀ : K)⁻¹) • z) hsq
    rw [smul_smul, smul_smul] at hcancel
    have hl : ((t p₀ : K)⁻¹ * (t p₀ : K)⁻¹ * ((t p₀ : K) * (t p₀ : K))) = 1 := by
      field_simp [(t p₀).ne_zero]
    have hr : ((t p₀ : K)⁻¹ * (t p₀ : K)⁻¹ * (t p₀ : K)) = (t p₀ : K)⁻¹ := by
      field_simp [(t p₀).ne_zero]
    rw [hl, one_smul, hr] at hcancel
    exact hcancel
  · intro hall
    obtain ⟨s, b₀, hb₀⟩ := hev
    have hfin_s : Finite s := Module.Finite.finite_basis b₀
    have := Fintype.ofFinite s
    let eqv : Fin (Module.finrank K A) ≃ s :=
      Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis b₀])
    let b : Module.Basis (Fin (Module.finrank K A)) K A := b₀.reindex eqv.symm
    have hb : EvolutionAlgebra.IsNaturalBasis b := fun p q hpq ↦ by
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hb₀ (eqv p) (eqv q) (eqv.injective.ne hpq)
    obtain ⟨i, k, hk0, hsq⟩ := hall b hb
    let b' := b.unitsSMul (fun j ↦ if j = i then Units.mk0 k⁻¹ (inv_ne_zero hk0) else 1)
    have hb'_nat : EvolutionAlgebra.IsNaturalBasis b' := fun p q hpq ↦ by
      simp only [b', Module.Basis.unitsSMul_apply, smul_mul_smul_comm, hb p q hpq, smul_zero]
    have hb'i : b' i = k⁻¹ • b i := by simp [b', Module.Basis.unitsSMul_apply]
    refine ⟨k⁻¹ • b i, ?_, hb'i ▸ isNaturalElement_of_basis b' hb'_nat i⟩
    rw [smul_mul_smul_comm, hsq, smul_smul, mul_assoc, inv_mul_cancel₀ hk0, mul_one]

/-- Erratum witness for Corollary L1172: on `A = OfMatrix !![2, 0; 0, 3]` over `ℚ`, `A` has
property `2`LI and a natural idempotent `(1/2) • stdBasis 0`, yet `stdBasis` has no element
satisfying `e * e = e`. -/
theorem cor1172_literal_idempotent_witness :
    let M : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 3]
    let A := EvolutionAlgebra.OfMatrix M
    HasPropTwoLI ℚ A ∧ (∃ e : A, IsNaturalIdempotent ℚ e) ∧
      ∀ i : Fin 2, EvolutionAlgebra.stdBasis M i * EvolutionAlgebra.stdBasis M i ≠
        EvolutionAlgebra.stdBasis M i := by
  intro M A
  have : FiniteDimensional ℚ A := Module.Finite.of_basis (EvolutionAlgebra.stdBasis M)
  have h2 : HasPropTwoLI ℚ A :=
    hasPropTwoLI_of_exists_naturalBasis_twoLI (EvolutionAlgebra.stdBasis M)
      (EvolutionAlgebra.isNaturalBasis_stdBasis M) fun i j hij ↦ by
        rw [linearIndependent_pair_iff]
        intro a b hab
        have h0 : a * (EvolutionAlgebra.stdBasis M i * EvolutionAlgebra.stdBasis M i) 0 +
            b * (EvolutionAlgebra.stdBasis M j * EvolutionAlgebra.stdBasis M j) 0 = 0 :=
          congrFun hab 0
        have h1 : a * (EvolutionAlgebra.stdBasis M i * EvolutionAlgebra.stdBasis M i) 1 +
            b * (EvolutionAlgebra.stdBasis M j * EvolutionAlgebra.stdBasis M j) 1 = 0 :=
          congrFun hab 1
        rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_mul_self] at h0 h1
        fin_cases i <;> fin_cases j <;> simp_all [M]
  have hex : ∃ e : A, IsNaturalIdempotent ℚ e := by
    let b' := (EvolutionAlgebra.stdBasis M).unitsSMul
      (fun j : Fin 2 ↦ if j = 0 then Units.mk0 (2⁻¹ : ℚ) (by norm_num) else 1)
    have hb' : EvolutionAlgebra.IsNaturalBasis b' := fun p q hpq ↦ by
      simp only [b', Module.Basis.unitsSMul_apply, smul_mul_smul_comm,
        EvolutionAlgebra.isNaturalBasis_stdBasis M p q hpq, smul_zero]
    have hb'0 : b' 0 = (2⁻¹ : ℚ) • EvolutionAlgebra.stdBasis M 0 := by
      simp [b', Module.Basis.unitsSMul_apply]
    refine ⟨(2⁻¹ : ℚ) • EvolutionAlgebra.stdBasis M 0, ?_,
      hb'0 ▸ isNaturalElement_of_basis b' hb' 0⟩
    rw [smul_mul_smul_comm]
    funext j
    change (2⁻¹ * 2⁻¹ : ℚ) * (EvolutionAlgebra.stdBasis M 0 * EvolutionAlgebra.stdBasis M 0) j =
      (2⁻¹ : ℚ) * EvolutionAlgebra.stdBasis M 0 j
    rw [EvolutionAlgebra.stdBasis_mul_self]
    fin_cases j <;> simp [M, EvolutionAlgebra.stdBasis_apply]
  refine ⟨h2, hex, fun i hsq ↦ ?_⟩
  fin_cases i
  · have h0 : (EvolutionAlgebra.stdBasis M 0 * EvolutionAlgebra.stdBasis M 0) 0 =
        EvolutionAlgebra.stdBasis M 0 0 := congrFun hsq 0
    rw [EvolutionAlgebra.stdBasis_mul_self] at h0
    simp [M, EvolutionAlgebra.stdBasis_apply] at h0
  · have h1 : (EvolutionAlgebra.stdBasis M 1 * EvolutionAlgebra.stdBasis M 1) 1 =
        EvolutionAlgebra.stdBasis M 1 1 := congrFun hsq 1
    rw [EvolutionAlgebra.stdBasis_mul_self] at h1
    simp [M, EvolutionAlgebra.stdBasis_apply] at h1

end MLITheorems
end PerfectAndMLI

end Papers.arxiv_2505_01444
