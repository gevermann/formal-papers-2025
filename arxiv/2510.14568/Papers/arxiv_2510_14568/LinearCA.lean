module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolo' Castronuovo, Alberto Dennunzio,
   Luciano Margara, "Decidability and Characterization of Expansivity for Group Cellular
   Automata", arXiv:2510.14568, https://arxiv.org/abs/2510.14568. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2510_14568.Abelian

import Mathlib.Data.Int.Interval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Laurent Polynomial Matrix Representation of Linear Cellular Automata over `(ℤ/pℤ)^n`

Formalizes the algebraic representation of GCAs over `G = (ℤ/pℤ)^n` by matrices over
`LaurentPolynomial (ZMod p)`, characterizing injectivity (`IsUnit M.det`, equivalently `det M` is a
nonzero monomial) and computing the explicit matrix of `F⁻¹` and `H = F - F⁻¹` for
*Decidability and Characterization of Expansivity for Group Cellular Automata*
(`arXiv:2510.14568`).

## Main definitions

- `ordX`, `degX`: minimum and maximum `X`-exponents of a Laurent polynomial in `WithTop ℤ` and
  `WithBot ℤ`.
- `reflectPoly`: spatial reflection automorphism `T k ↦ T (-k)` on `LaurentPolynomial K`.
- `applyMatrix`, `evalMatrix`: additive and multiplicative GCA action of a Laurent polynomial
  matrix `M` on `(ℤ/pℤ)^n`.
- `LocalGCA.toMatrix`: Laurent polynomial matrix associated to any `LocalGCA` on `(ℤ/pℤ)^n`.
- `HasStrictMinOrder`, `HasStrictMaxDeg`: characteristic-polynomial valuation conditions
  characterizing positive expansivity (proved equivalent in `LinearCAChar`).

## Main results

- `isUnit_laurent_iff`: units of `LaurentPolynomial K` over a field `K` are nonzero monomials.
- `evalMatrix_toMatrix`, `GCA.exists_matrix`, `evalMatrix_injective`: exact matrix-GCA bijection.
- `injective_evalMatrix_iff`: `evalMatrix M` is injective if and only if `IsUnit M.det`.
- `invOfInjective_evalMatrix`, `subInv_evalMatrix`: explicit matrices for `F⁻¹` and `F - F⁻¹`.
-/

public section

namespace Papers.arxiv_2510_14568

open LaurentPolynomial

/-! ### Valuation, degree, reflection, and units in `LaurentPolynomial K` -/

/-- Minimum exponent in the support of a Laurent polynomial, valued in `WithTop ℤ` (`⊤` for `0`). -/
noncomputable def ordX {K : Type*} [Semiring K] (f : LaurentPolynomial K) : WithTop ℤ := by
  classical
  exact if h : f.coeff.support.Nonempty then WithTop.some (f.coeff.support.min' h) else ⊤

/-- Maximum exponent in the support of a Laurent polynomial, valued in `WithBot ℤ` (`⊥` for `0`). -/
noncomputable def degX {K : Type*} [Semiring K] (f : LaurentPolynomial K) : WithBot ℤ := by
  classical
  exact if h : f.coeff.support.Nonempty then WithBot.some (f.coeff.support.max' h) else ⊥

/-- Spatial reflection automorphism `T k ↦ T (-k)` on `LaurentPolynomial K`. -/
noncomputable def reflectPoly {K : Type*} [CommSemiring K] :
    LaurentPolynomial K ≃+* LaurentPolynomial K :=
  (AddMonoidAlgebra.domCongr K K (AddEquiv.neg ℤ)).toRingEquiv

theorem reflectPoly_coeff {K : Type*} [CommSemiring K] (f : LaurentPolynomial K) (z : ℤ) :
    (reflectPoly f).coeff z = f.coeff (-z) := by
  classical
  unfold reflectPoly
  change (Finsupp.mapDomain (AddEquiv.neg ℤ) f.coeff) z = f.coeff (-z)
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  by_cases hmem : -z ∈ f.coeff.support
  · rw [Finset.sum_eq_single (-z)]
    · simp
    · intro a _ hne
      simp only [Finsupp.single_apply]
      split_ifs with h
      · exact absurd (by change -a = z at h; omega) hne
      · rfl
    · intro h; exact absurd hmem h
  · have h0 : f.coeff (-z) = 0 := by simpa [Finsupp.mem_support_iff] using hmem
    rw [h0]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    simp only [Finsupp.single_apply]
    split_ifs with h
    · exfalso
      have haz : a = -z := by change -a = z at h; omega
      exact hmem (haz ▸ ha)
    · rfl

theorem reflectPoly_involutive {K : Type*} [CommSemiring K] (f : LaurentPolynomial K) :
    reflectPoly (reflectPoly f) = f := by
  ext z
  rw [reflectPoly_coeff, reflectPoly_coeff, neg_neg]

theorem coeff_T {K : Type*} [Semiring K] (k z : ℤ) :
    (T k : LaurentPolynomial K).coeff z = if k = z then 1 else 0 := by
  change (AddMonoidAlgebra.single k (1 : K) : LaurentPolynomial K).coeff z = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem coeff_sum_laurent {K ι : Type*} [Semiring K] (s : Finset ι)
    (f : ι → LaurentPolynomial K) (z : ℤ) :
    (∑ i ∈ s, f i).coeff z = ∑ i ∈ s, (f i).coeff z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ih]

theorem ordX_zero {K : Type*} [Semiring K] : ordX (0 : LaurentPolynomial K) = ⊤ := by
  classical
  unfold ordX
  simp

theorem degX_zero {K : Type*} [Semiring K] : degX (0 : LaurentPolynomial K) = ⊥ := by
  classical
  unfold degX
  simp

theorem ordX_one {K : Type*} [Semiring K] [Nontrivial K] :
    ordX (1 : LaurentPolynomial K) = (0 : ℤ) := by
  classical
  have hsupp : (1 : LaurentPolynomial K).coeff.support = {0} := by
    ext z
    rw [Finsupp.mem_support_iff, Finset.mem_singleton, LaurentPolynomial.coeff_one]
    by_cases hz : z = 0 <;> simp [hz]
  have hne : (1 : LaurentPolynomial K).coeff.support.Nonempty := by
    rw [hsupp]; exact Finset.singleton_nonempty 0
  unfold ordX
  simp only [hne, ↓reduceDIte]
  congr 1
  have hmem : (1 : LaurentPolynomial K).coeff.support.min' hne ∈ ({0} : Finset ℤ) :=
    hsupp ▸ Finset.min'_mem _ hne
  exact Finset.mem_singleton.mp hmem

theorem degX_one {K : Type*} [Semiring K] [Nontrivial K] :
    degX (1 : LaurentPolynomial K) = (0 : ℤ) := by
  classical
  have hsupp : (1 : LaurentPolynomial K).coeff.support = {0} := by
    ext z
    rw [Finsupp.mem_support_iff, Finset.mem_singleton, LaurentPolynomial.coeff_one]
    by_cases hz : z = 0 <;> simp [hz]
  have hne : (1 : LaurentPolynomial K).coeff.support.Nonempty := by
    rw [hsupp]; exact Finset.singleton_nonempty 0
  unfold degX
  simp only [hne, ↓reduceDIte]
  congr 1
  have hmem : (1 : LaurentPolynomial K).coeff.support.max' hne ∈ ({0} : Finset ℤ) :=
    hsupp ▸ Finset.max'_mem _ hne
  exact Finset.mem_singleton.mp hmem

theorem le_ordX_iff {K : Type*} [Semiring K] {f : LaurentPolynomial K} {m : ℤ} :
    (m : WithTop ℤ) ≤ ordX f ↔ ∀ k : ℤ, k < m → f.coeff k = 0 := by
  classical
  unfold ordX
  split_ifs with h
  · rw [WithTop.coe_le_coe]
    constructor
    · intro hle k hk
      by_contra hne
      have hmin := Finset.min'_le _ k (Finsupp.mem_support_iff.mpr hne)
      omega
    · intro hzero
      by_contra hlt
      exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ h) (hzero _ (not_le.mp hlt))
  · simp only [le_top, true_iff]
    intro k _
    by_contra hne
    exact h ⟨k, Finsupp.mem_support_iff.mpr hne⟩

theorem ordX_eq_coe_iff {K : Type*} [Semiring K] {f : LaurentPolynomial K} {m : ℤ} :
    ordX f = (m : WithTop ℤ) ↔ f.coeff m ≠ 0 ∧ ∀ k : ℤ, k < m → f.coeff k = 0 := by
  classical
  unfold ordX
  split_ifs with h
  · rw [WithTop.coe_eq_coe]
    constructor
    · rintro rfl
      refine ⟨Finsupp.mem_support_iff.mp (Finset.min'_mem _ h), fun k hk ↦ ?_⟩
      by_contra hne
      have hle := Finset.min'_le _ k (Finsupp.mem_support_iff.mpr hne)
      omega
    · rintro ⟨hm, hzero⟩
      apply le_antisymm
      · exact Finset.min'_le _ m (Finsupp.mem_support_iff.mpr hm)
      · by_contra hlt
        exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ h) (hzero _ (not_le.mp hlt))
  · constructor
    · intro heq; exact absurd heq WithTop.top_ne_coe
    · rintro ⟨hm, _⟩; exact absurd ⟨m, Finsupp.mem_support_iff.mpr hm⟩ h

theorem ordX_reflectPoly_lt_iff {K : Type*} [CommSemiring K] (f g : LaurentPolynomial K) :
    ordX (reflectPoly f) < ordX (reflectPoly g) ↔ degX g < degX f := by
  classical
  have hsupp : ∀ h : LaurentPolynomial K,
      (reflectPoly h).coeff.support = h.coeff.support.image (fun z : ℤ ↦ -z) := by
    intro h
    ext z
    simp only [Finsupp.mem_support_iff, reflectPoly_coeff, Finset.mem_image]
    constructor
    · intro hne; exact ⟨-z, hne, neg_neg z⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  by_cases hf : f = 0
  · subst hf
    rw [map_zero, ordX_zero, degX_zero]
    simp
  · have hnef : f.coeff.support.Nonempty := by
      by_contra hempty
      apply hf; ext z
      have : z ∉ f.coeff.support := fun hz ↦ hempty ⟨z, hz⟩
      simpa [Finsupp.mem_support_iff] using this
    have hnerf : (reflectPoly f).coeff.support.Nonempty := by
      rw [hsupp]; exact hnef.image _
    have hmin_f : (reflectPoly f).coeff.support.min' hnerf = -(f.coeff.support.max' hnef) := by
      apply le_antisymm
      · apply Finset.min'_le
        rw [hsupp]
        exact Finset.mem_image_of_mem _ (Finset.max'_mem _ hnef)
      · apply Finset.le_min'
        intro y hy
        rw [hsupp, Finset.mem_image] at hy
        rcases hy with ⟨w, hw, rfl⟩
        exact neg_le_neg (Finset.le_max' _ w hw)
    by_cases hg : g = 0
    · subst hg
      rw [map_zero, ordX_zero, degX_zero]
      unfold ordX degX
      simp only [hnerf, hnef, ↓reduceDIte]
      simp [WithTop.coe_lt_top, WithBot.bot_lt_coe]
    · have hneg : g.coeff.support.Nonempty := by
        by_contra hempty
        apply hg; ext z
        have : z ∉ g.coeff.support := fun hz ↦ hempty ⟨z, hz⟩
        simpa [Finsupp.mem_support_iff] using this
      have hnerg : (reflectPoly g).coeff.support.Nonempty := by
        rw [hsupp]; exact hneg.image _
      have hmin_g : (reflectPoly g).coeff.support.min' hnerg = -(g.coeff.support.max' hneg) := by
        apply le_antisymm
        · apply Finset.min'_le
          rw [hsupp]
          exact Finset.mem_image_of_mem _ (Finset.max'_mem _ hneg)
        · apply Finset.le_min'
          intro y hy
          rw [hsupp, Finset.mem_image] at hy
          rcases hy with ⟨w, hw, rfl⟩
          exact neg_le_neg (Finset.le_max' _ w hw)
      unfold ordX degX
      simp only [hnerf, hnerg, hnef, hneg, ↓reduceDIte, hmin_f, hmin_g,
        WithTop.coe_lt_coe, WithBot.coe_lt_coe, neg_lt_neg_iff]

theorem coeff_mul_eq_sum {K : Type*} [Semiring K] (f g : LaurentPolynomial K) (z : ℤ) :
    (f * g).coeff z = ∑ a ∈ f.coeff.support, f.coeff a * g.coeff (z - a) := by
  classical
  have hf : f = ∑ a ∈ f.coeff.support, C (f.coeff a) * T a := by
    ext m
    rw [coeff_sum_laurent]
    by_cases hm : m ∈ f.coeff.support
    · rw [Finset.sum_eq_single m]
      · simp [LaurentPolynomial.coeff_C_mul]
      · intro a _ ham
        simp [LaurentPolynomial.coeff_C_mul, ham]
      · intro h; exact absurd hm h
    · have h0 : f.coeff m = 0 := by simpa [Finsupp.mem_support_iff] using hm
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ham : a ≠ m := fun h ↦ hm (h ▸ ha)
      simp [LaurentPolynomial.coeff_C_mul, ham]
  conv_lhs => rw [hf, Finset.sum_mul, coeff_sum_laurent]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_assoc, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_T_mul]

/-- Units of `LaurentPolynomial K` over a field `K` are precisely nonzero monomials `C a * T d`. -/
theorem isUnit_laurent_iff {K : Type*} [Field K] (f : LaurentPolynomial K) :
    IsUnit f ↔ ∃ (a : K) (d : ℤ), a ≠ 0 ∧ f = C a * T d := by
  classical
  constructor
  · rintro ⟨u, rfl⟩
    let g : LaurentPolynomial K := (u⁻¹ : (LaurentPolynomial K)ˣ)
    have hfg : (u : LaurentPolynomial K) * g = 1 := u.mul_inv
    have hne_f : (u : LaurentPolynomial K).coeff.support.Nonempty := by
      by_contra h
      have hu0 : (u : LaurentPolynomial K) = 0 := by
        ext z
        have : z ∉ (u : LaurentPolynomial K).coeff.support := fun hz ↦ h ⟨z, hz⟩
        simpa [Finsupp.mem_support_iff] using this
      rw [hu0, zero_mul] at hfg
      exact zero_ne_one hfg
    have hne_g : g.coeff.support.Nonempty := by
      by_contra h
      have hg0 : g = 0 := by
        ext z
        have : z ∉ g.coeff.support := fun hz ↦ h ⟨z, hz⟩
        simpa [Finsupp.mem_support_iff] using this
      rw [hg0, mul_zero] at hfg
      exact zero_ne_one hfg
    let mf := (u : LaurentPolynomial K).coeff.support.min' hne_f
    let Mf := (u : LaurentPolynomial K).coeff.support.max' hne_f
    let mg := g.coeff.support.min' hne_g
    let Mg := g.coeff.support.max' hne_g
    have hmin_coeff : ((u : LaurentPolynomial K) * g).coeff (mf + mg) ≠ 0 := by
      rw [coeff_mul_eq_sum, Finset.sum_eq_single mf]
      · have hsub : mf + mg - mf = mg := by omega
        rw [hsub]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne_f))
          (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne_g))
      · intro a ha hne
        have hlt : mf < a := lt_of_le_of_ne (Finset.min'_le _ a ha) (Ne.symm hne)
        have h0 : g.coeff (mf + mg - a) = 0 := by
          by_contra hnz
          have hle := Finset.min'_le _ (mf + mg - a) (Finsupp.mem_support_iff.mpr hnz)
          omega
        rw [h0, mul_zero]
      · intro habs; exact absurd (Finset.min'_mem _ hne_f) habs
    have hmax_coeff : ((u : LaurentPolynomial K) * g).coeff (Mf + Mg) ≠ 0 := by
      rw [coeff_mul_eq_sum, Finset.sum_eq_single Mf]
      · have hsub : Mf + Mg - Mf = Mg := by omega
        rw [hsub]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne_f))
          (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne_g))
      · intro a ha hne
        have hlt : a < Mf := lt_of_le_of_ne (Finset.le_max' _ a ha) hne
        have h0 : g.coeff (Mf + Mg - a) = 0 := by
          by_contra hnz
          have hle := Finset.le_max' _ (Mf + Mg - a) (Finsupp.mem_support_iff.mpr hnz)
          omega
        rw [h0, mul_zero]
      · intro habs; exact absurd (Finset.max'_mem _ hne_f) habs
    rw [hfg, LaurentPolynomial.coeff_one] at hmin_coeff hmax_coeff
    have hsum_min : mf + mg = 0 := by by_contra hne; simp [hne] at hmin_coeff
    have hsum_max : Mf + Mg = 0 := by by_contra hne; simp [hne] at hmax_coeff
    have hle_f : mf ≤ Mf := Finset.min'_le _ Mf (Finset.max'_mem _ hne_f)
    have hle_g : mg ≤ Mg := Finset.min'_le _ Mg (Finset.max'_mem _ hne_g)
    have heq_f : mf = Mf := by omega
    refine ⟨(u : LaurentPolynomial K).coeff mf, mf,
      Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne_f), ?_⟩
    ext z
    rw [LaurentPolynomial.coeff_C_mul, coeff_T]
    split_ifs with hz
    · subst hz; rw [mul_one]
    · rw [mul_zero]
      by_contra hnz
      have hmem : z ∈ (u : LaurentPolynomial K).coeff.support := Finsupp.mem_support_iff.mpr hnz
      have h1 := Finset.min'_le _ z hmem
      have h2 := Finset.le_max' _ z hmem
      omega
  · rintro ⟨a, d, ha, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨C a⁻¹ * T (-d), ?_⟩
    rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ ha, map_one, ← T_add, add_neg_cancel, T_zero,
      one_mul]

/-! ### Matrix representation of linear GCAs on `(ℤ/pℤ)^n` -/

private noncomputable def matrixRadius {K : Type*} [Semiring K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) : ℕ := by
  classical
  exact Finset.univ.sup fun p : Fin n × Fin n ↦
    (M p.1 p.2).coeff.support.sup Int.natAbs

private theorem abs_le_matrixRadius {K : Type*} [Semiring K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) (i j : Fin n) {k : ℤ}
    (hk : k ∈ (M i j).coeff.support) : |k| ≤ (matrixRadius M : ℤ) := by
  classical
  have h1 : k.natAbs ≤ (M i j).coeff.support.sup Int.natAbs := Finset.le_sup hk
  have h2 : (M i j).coeff.support.sup Int.natAbs ≤ matrixRadius M :=
    Finset.le_sup (f := fun p : Fin n × Fin n ↦ (M p.1 p.2).coeff.support.sup Int.natAbs)
      (Finset.mem_univ (i, j))
  have h3 : k.natAbs ≤ matrixRadius M := le_trans h1 h2
  rw [← Int.natCast_natAbs]
  exact_mod_cast h3

/-- Additive action of a Laurent polynomial matrix `M` on `ℤ → Fin n → K`. -/
noncomputable def applyMatrix {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial K))
    (c : ℤ → Fin n → K) (z : ℤ) (i : Fin n) : K :=
  ∑ j : Fin n, ∑ k ∈ (M i j).coeff.support, (M i j).coeff k * c (z - k) j

theorem applyMatrix_eq {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial K))
    (c : ℤ → Fin n → K) (z : ℤ) (i : Fin n) :
    applyMatrix M c z i =
      ∑ j : Fin n, ∑ k ∈ (M i j).coeff.support, (M i j).coeff k * c (z - k) j := by rfl

theorem applyMatrix_eq_sum_of_supset {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) (c : ℤ → Fin n → K) (z : ℤ) (i : Fin n)
    (S : Finset ℤ) (hS : ∀ j : Fin n, (M i j).coeff.support ⊆ S) :
    applyMatrix M c z i = ∑ j : Fin n, ∑ k ∈ S, (M i j).coeff k * c (z - k) j := by
  unfold applyMatrix
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_subset (hS j) fun k _ hk ↦ ?_
  have h0 : (M i j).coeff k = 0 := by simpa [Finsupp.mem_support_iff] using hk
  rw [h0, zero_mul]

theorem applyMatrix_zero {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) : applyMatrix M 0 = 0 := by
  ext z i; simp [applyMatrix]

theorem applyMatrix_add_vec {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) (c₁ c₂ : ℤ → Fin n → K) :
    applyMatrix M (c₁ + c₂) = applyMatrix M c₁ + applyMatrix M c₂ := by
  ext z i; simp only [applyMatrix, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem applyMatrix_one {K : Type*} [CommRing K] {n : ℕ} (c : ℤ → Fin n → K) :
    applyMatrix (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) c = c := by
  classical
  ext z i
  rw [applyMatrix_eq_sum_of_supset (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) c z i {0}
    (fun j k hk ↦ by
      rw [Finset.mem_singleton]
      by_contra hne
      have h0 : ((1 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) i j).coeff k = 0 := by
        by_cases hij : i = j
        · subst hij; simp [Matrix.one_apply_eq, LaurentPolynomial.coeff_one, hne]
        · simp [Matrix.one_apply_ne hij]
      exact Finsupp.mem_support_iff.mp hk h0)]
  simp only [Finset.sum_singleton, sub_zero]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem applyMatrix_add_mat {K : Type*} [CommRing K] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) (c : ℤ → Fin n → K) :
    applyMatrix (M + N) c = applyMatrix M c + applyMatrix N c := by
  classical
  ext z i
  let S : Finset ℤ := Finset.univ.biUnion fun j ↦ (M i j).coeff.support ∪ (N i j).coeff.support
  have hS_M : ∀ j, (M i j).coeff.support ⊆ S := fun j k hk ↦
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ hk⟩
  have hS_N : ∀ j, (N i j).coeff.support ⊆ S := fun j k hk ↦
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ hk⟩
  have hS_MN : ∀ j, ((M + N) i j).coeff.support ⊆ S := fun j k hk ↦ by
    have hne : (M i j).coeff k + (N i j).coeff k ≠ 0 := by
      simpa [Matrix.add_apply, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add] using hk
    by_cases hM : (M i j).coeff k = 0
    · rw [hM, zero_add] at hne
      exact hS_N j (Finsupp.mem_support_iff.mpr hne)
    · exact hS_M j (Finsupp.mem_support_iff.mpr hM)
  change applyMatrix (M + N) c z i = applyMatrix M c z i + applyMatrix N c z i
  rw [applyMatrix_eq_sum_of_supset (M + N) c z i S hS_MN,
    applyMatrix_eq_sum_of_supset M c z i S hS_M,
    applyMatrix_eq_sum_of_supset N c z i S hS_N, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]

theorem applyMatrix_neg_mat {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) (c : ℤ → Fin n → K) :
    applyMatrix (-M) c = -applyMatrix M c := by
  have h := applyMatrix_add_mat M (-M) c
  rw [add_neg_cancel] at h
  have h0 : applyMatrix (0 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) c = 0 := by
    ext z i; simp [applyMatrix]
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem applyMatrix_mul {K : Type*} [CommRing K] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) (c : ℤ → Fin n → K) :
    applyMatrix (M * N) c = applyMatrix M (applyMatrix N c) := by
  classical
  ext z i
  let rM : ℤ := matrixRadius M
  let rN : ℤ := matrixRadius N
  let SM : Finset ℤ := Finset.Icc (-rM) rM
  let SN : Finset ℤ := Finset.Icc (-rN) rN
  let SMN : Finset ℤ := Finset.Icc (-(rM + rN)) (rM + rN)
  have hM_sub : ∀ a b, (M a b).coeff.support ⊆ SM := fun a b k hk ↦ by
    rw [Finset.mem_Icc, ← abs_le]; exact abs_le_matrixRadius M a b hk
  have hN_sub : ∀ a b, (N a b).coeff.support ⊆ SN := fun a b k hk ↦ by
    rw [Finset.mem_Icc, ← abs_le]; exact abs_le_matrixRadius N a b hk
  have hMN_sub : ∀ l, ((M * N) i l).coeff.support ⊆ SMN := fun l m hm ↦ by
    rw [Finset.mem_Icc, ← abs_le]
    by_contra hgt
    apply Finsupp.mem_support_iff.mp hm
    rw [Matrix.mul_apply, coeff_sum_laurent]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [coeff_mul_eq_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_bd : |k| ≤ rM := abs_le_matrixRadius M i j hk
    have hmk_0 : (N j l).coeff (m - k) = 0 := by
      by_contra hnz
      have hbd := abs_le_matrixRadius N j l (Finsupp.mem_support_iff.mpr hnz)
      have h1 := abs_le.mp hk_bd
      have h2 := abs_le.mp hbd
      exact hgt (abs_le.mpr ⟨by omega, by omega⟩)
    rw [hmk_0, mul_zero]
  rw [applyMatrix_eq_sum_of_supset (M * N) c z i SMN hMN_sub,
    applyMatrix_eq_sum_of_supset M _ z i SM (hM_sub i)]
  have hrhs :
      (∑ j : Fin n, ∑ k ∈ SM, (M i j).coeff k * applyMatrix N c (z - k) j) =
      ∑ l : Fin n, ∑ j : Fin n, ∑ k ∈ SM, ∑ r ∈ SN,
        ((M i j).coeff k * (N j l).coeff r) * c (z - (k + r)) l := by
    calc
      (∑ j : Fin n, ∑ k ∈ SM, (M i j).coeff k * applyMatrix N c (z - k) j)
          = ∑ j : Fin n, ∑ k ∈ SM, (M i j).coeff k *
              (∑ l : Fin n, ∑ r ∈ SN, (N j l).coeff r * c (z - k - r) l) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [applyMatrix_eq_sum_of_supset N c (z - k) j SN (hN_sub j)]
      _ = ∑ j : Fin n, ∑ l : Fin n, ∑ k ∈ SM, ∑ r ∈ SN,
            ((M i j).coeff k * (N j l).coeff r) * c (z - (k + r)) l := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun r _ ↦ ?_
            rw [sub_sub, mul_assoc]
      _ = _ := Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlhs :
      (∑ m ∈ SMN, ((M * N) i l).coeff m * c (z - m) l) =
      ∑ j : Fin n, ∑ m ∈ SMN, ∑ k ∈ SM,
        ((M i j).coeff k * (N j l).coeff (m - k)) * c (z - m) l := by
    calc
      (∑ m ∈ SMN, ((M * N) i l).coeff m * c (z - m) l)
          = ∑ m ∈ SMN, ∑ j : Fin n, ((M i j * N j l).coeff m) * c (z - m) l := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Matrix.mul_apply, coeff_sum_laurent, Finset.sum_mul]
      _ = ∑ j : Fin n, ∑ m ∈ SMN, ((M i j * N j l).coeff m) * c (z - m) l := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            rw [coeff_mul_eq_sum, Finset.sum_mul, Finset.sum_subset (hM_sub i j)]
            intro k _ hk
            have h0 : (M i j).coeff k = 0 := by simpa [Finsupp.mem_support_iff] using hk
            simp [h0]
  rw [hlhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_bd := Finset.mem_Icc.mp hk
  have himg_sub : SN.image (fun r ↦ k + r) ⊆ SMN := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
    have hr_bd := Finset.mem_Icc.mp hr
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_subset himg_sub]
  · rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsub : k + r - k = r := by omega
    rw [hsub]
  · intro m _ hm
    have hnot : m - k ∉ SN := fun hmem ↦ hm (Finset.mem_image.mpr ⟨m - k, hmem, by omega⟩)
    have h0 : (N j l).coeff (m - k) = 0 := by
      by_contra hnz
      exact hnot (hN_sub j l (Finsupp.mem_support_iff.mpr hnz))
    simp [h0]

/-- The GCA on `Fin n → Multiplicative (ZMod p)` represented by a Laurent polynomial matrix `M`. -/
noncomputable def evalMatrix {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) :
    GCA (Fin n → Multiplicative (ZMod p)) where
  toMonoidHom :=
    { toFun := fun c z i ↦
        Multiplicative.ofAdd (applyMatrix M (fun w j ↦ (c w j).toAdd) z i)
      map_one' := by
        ext z i
        change applyMatrix M 0 z i = 0
        rw [applyMatrix_zero]; rfl
      map_mul' := fun c₁ c₂ ↦ by
        ext z i
        change applyMatrix M (fun w j ↦ (c₁ w j).toAdd + (c₂ w j).toAdd) z i =
          applyMatrix M (fun w j ↦ (c₁ w j).toAdd) z i +
          applyMatrix M (fun w j ↦ (c₂ w j).toAdd) z i
        have hsum : (fun w j ↦ (c₁ w j).toAdd + (c₂ w j).toAdd) =
            (fun w j ↦ (c₁ w j).toAdd) + (fun w j ↦ (c₂ w j).toAdd) := rfl
        rw [hsum, applyMatrix_add_vec]; rfl }
  continuous_toFun := by
    let tG : TopologicalSpace (Fin n → Multiplicative (ZMod p)) := ⊥
    have : DiscreteTopology (Fin n → Multiplicative (ZMod p)) := ⟨rfl⟩
    let ρ : ℕ := matrixRadius M
    let S : Finset ℤ := Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)
    refine continuous_pi fun z ↦ ?_
    let proj : (ℤ → Fin n → Multiplicative (ZMod p)) → (S → Fin n → Multiplicative (ZMod p)) :=
      fun c k ↦ c (z - k.1)
    let _ : TopologicalSpace (S → Fin n → Multiplicative (ZMod p)) :=
      @Pi.topologicalSpace S (fun _ ↦ Fin n → Multiplicative (ZMod p)) (fun _ ↦ tG)
    have : DiscreteTopology (S → Fin n → Multiplicative (ZMod p)) := Pi.discreteTopology
    have hproj : Continuous proj := continuous_pi fun k ↦ continuous_apply (z - k.1)
    let loc : (S → Fin n → Multiplicative (ZMod p)) → (Fin n → Multiplicative (ZMod p)) :=
      fun w i ↦ Multiplicative.ofAdd
        (∑ j : Fin n, ∑ k ∈ S.attach, (M i j).coeff k.1 * (w k j).toAdd)
    have heq : (fun c : ℤ → Fin n → Multiplicative (ZMod p) ↦
        fun i ↦ Multiplicative.ofAdd (applyMatrix M (fun w j ↦ (c w j).toAdd) z i)) =
        loc ∘ proj := by
      ext c i
      dsimp only [Function.comp_apply, loc, proj]
      change applyMatrix M (fun w j ↦ (c w j).toAdd) z i =
        ∑ j : Fin n, ∑ k ∈ S.attach, (M i j).coeff k.1 * (c (z - k.1) j).toAdd
      rw [applyMatrix_eq_sum_of_supset M _ z i S (fun j k hk ↦ by
        rw [Finset.mem_Icc, ← abs_le]; exact abs_le_matrixRadius M i j hk)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (Finset.sum_attach S fun k ↦ (M i j).coeff k * (c (z - k) j).toAdd).symm
    change Continuous (fun c : ℤ → Fin n → Multiplicative (ZMod p) ↦
      fun i ↦ Multiplicative.ofAdd (applyMatrix M (fun w j ↦ (c w j).toAdd) z i))
    rw [heq]
    exact continuous_of_discreteTopology.comp hproj
  comm_shift c := by
    ext z i
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, shiftMap_apply, toAdd_ofAdd]
    unfold applyMatrix
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    have harg : z - k + 1 = z + 1 - k := by omega
    rw [harg]

@[simp]
theorem evalMatrix_apply {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p)))
    (c : ℤ → Fin n → Multiplicative (ZMod p)) (z : ℤ) (i : Fin n) :
    evalMatrix M c z i =
      Multiplicative.ofAdd (applyMatrix M (fun w j ↦ (c w j).toAdd) z i) := by rfl

theorem evalMatrix_one {p : ℕ} [Fact p.Prime] {n : ℕ} :
    evalMatrix (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) =
      GCA.id (Fin n → Multiplicative (ZMod p)) := by
  ext c z i
  change ((evalMatrix (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) c z i)).toAdd =
    (GCA.id _ c z i).toAdd
  rw [evalMatrix_apply, toAdd_ofAdd, applyMatrix_one, GCA.id_apply]

theorem evalMatrix_mul {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) :
    evalMatrix (M * N) = (evalMatrix M).comp (evalMatrix N) := by
  ext c z i
  change (evalMatrix (M * N) c z i).toAdd = ((evalMatrix M).comp (evalMatrix N) c z i).toAdd
  rw [GCA.comp_apply, evalMatrix_apply, evalMatrix_apply, toAdd_ofAdd, toAdd_ofAdd,
    applyMatrix_mul]
  rfl

theorem evalMatrix_pow {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) (m : ℕ) :
    evalMatrix (M ^ m) = (evalMatrix M).pow m := by
  induction m with
  | zero => rw [pow_zero, evalMatrix_one, GCA.pow_zero]
  | succ m ih =>
    rw [pow_succ', evalMatrix_mul, ih]
    ext c z i
    change ((evalMatrix M).comp ((evalMatrix M).pow m) c z i).toAdd =
      ((evalMatrix M).pow (m + 1) c z i).toAdd
    rw [GCA.comp_apply, GCA.pow_apply, GCA.pow_apply, Function.iterate_succ_apply']

theorem evalMatrix_sub_apply {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p)))
    (c : ℤ → Fin n → Multiplicative (ZMod p)) :
    evalMatrix (M - N) c = evalMatrix M c * (evalMatrix N c)⁻¹ := by
  ext z i
  change applyMatrix (M - N) (fun w j ↦ (c w j).toAdd) z i =
    applyMatrix M (fun w j ↦ (c w j).toAdd) z i +
      -(applyMatrix N (fun w j ↦ (c w j).toAdd) z i)
  rw [sub_eq_add_neg, applyMatrix_add_mat, applyMatrix_neg_mat]
  rfl

theorem evalMatrix_reflect {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) :
    (evalMatrix M).reflect = evalMatrix (M.map reflectPoly) := by
  classical
  ext c z i
  change ((evalMatrix M).reflect c z i).toAdd = (evalMatrix (M.map reflectPoly) c z i).toAdd
  rw [GCA.reflect_apply, evalMatrix_apply, evalMatrix_apply, toAdd_ofAdd, toAdd_ofAdd]
  unfold applyMatrix
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsupp : (reflectPoly (M i j)).coeff.support =
      (M i j).coeff.support.image (fun k : ℤ ↦ -k) := by
    ext k
    simp only [Finsupp.mem_support_iff, reflectPoly_coeff, Finset.mem_image]
    constructor
    · intro hne; exact ⟨-k, hne, neg_neg k⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  simp only [Matrix.map_apply]
  rw [hsupp, Finset.sum_image (fun a _ b _ h ↦ neg_injective h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [reflectPoly_coeff, neg_neg, reflectConfig_apply]
  have harg : -(-z - k) = z - -k := by omega
  rw [harg]

theorem evalMatrix_injective {p : ℕ} [Fact p.Prime] {n : ℕ} :
    Function.Injective (evalMatrix (p := p) (n := n)) := by
  intro M N hMN
  ext i j k
  let c : ℤ → Fin n → Multiplicative (ZMod p) := fun w r ↦
    if w = 0 ∧ r = j then Multiplicative.ofAdd 1 else 1
  have hval : ∀ A : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p)),
      (evalMatrix A c k i).toAdd = (A i j).coeff k := by
    intro A
    rw [evalMatrix_apply, toAdd_ofAdd]
    unfold applyMatrix
    rw [Finset.sum_eq_single j]
    · by_cases hk : k ∈ (A i j).coeff.support
      · rw [Finset.sum_eq_single k]
        · simp [c]
        · intro a _ ha
          have hne : k - a ≠ 0 := by omega
          simp [c, hne]
        · intro h; exact absurd hk h
      · have h0 : (A i j).coeff k = 0 := by simpa [Finsupp.mem_support_iff] using hk
        rw [h0]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hne : k - a ≠ 0 := by
          intro hsub
          have heq : a = k := by omega
          subst heq; exact hk ha
        simp [c, hne]
    · intro r _ hrj
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [c, hrj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hEq := congrArg (fun x ↦ (x : Multiplicative (ZMod p)).toAdd)
    (congrFun (congrFun (congrArg (fun F : GCA _ ↦ F c) hMN) k) i)
  rwa [hval M, hval N] at hEq

/-- The Laurent polynomial matrix associated to a `LocalGCA` on `(ℤ/pℤ)^n`. -/
noncomputable def LocalGCA.toMatrix {p : ℕ} [Fact p.Prime] {n ρ : ℕ}
    (L : LocalGCA (Fin n → Multiplicative (ZMod p)) ρ) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p)) :=
  Matrix.of fun i j ↦
    ∑ k : Fin (2 * ρ + 1),
      C ((L.compHom k (fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1) i).toAdd) *
        T ((ρ : ℤ) - (k : ℤ))

private theorem zmod_pi_hom_apply {p : ℕ} [Fact p.Prime] {n : ℕ}
    (φ : (Fin n → Multiplicative (ZMod p)) →* (Fin n → Multiplicative (ZMod p)))
    (v : Fin n → Multiplicative (ZMod p)) (i : Fin n) :
    (φ v i).toAdd =
      ∑ j : Fin n,
        (φ (fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1) i).toAdd * (v j).toAdd := by
  let e : Fin n → (Fin n → Multiplicative (ZMod p)) :=
    fun j r ↦ if r = j then Multiplicative.ofAdd 1 else 1
  have hv : v = ∏ j : Fin n, (e j) ^ ((v j).toAdd.val) := by
    ext r
    rw [Finset.prod_apply, Finset.prod_eq_single r]
    · simp only [Pi.pow_apply, e, ↓reduceIte]
      change (v r).toAdd = (v r).toAdd.val • (1 : ZMod p)
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro j _ hjr
      simp only [Pi.pow_apply, e, Ne.symm hjr, ↓reduceIte, one_pow]
    · intro h; exact absurd (Finset.mem_univ r) h
  conv_lhs => rw [hv]
  rw [map_prod, Finset.prod_apply]
  have htoAdd_prod : ∀ (s : Finset (Fin n)) (f : Fin n → Multiplicative (ZMod p)),
      (∏ j ∈ s, f j).toAdd = ∑ j ∈ s, (f j).toAdd := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, toAdd_mul, ih]
  rw [htoAdd_prod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow, Pi.pow_apply]
  change ((v j).toAdd.val • (φ (e j) i).toAdd) = (φ (e j) i).toAdd * (v j).toAdd
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

theorem evalMatrix_toMatrix {p : ℕ} [Fact p.Prime] {n ρ : ℕ}
    (L : LocalGCA (Fin n → Multiplicative (ZMod p)) ρ) :
    evalMatrix L.toMatrix = L.toGCA := by
  classical
  ext c z i
  change applyMatrix L.toMatrix (fun w j ↦ (c w j).toAdd) z i = (L.toGCA c z i).toAdd
  rw [LocalGCA.toGCA_apply, L.localRule_eq_prod_compHom]
  have hlist :
      (((List.finRange (2 * ρ + 1)).map
          (fun k ↦ L.compHom k (LocalGCA.window ρ c z k))).prod i).toAdd =
      ∑ k : Fin (2 * ρ + 1), (L.compHom k (LocalGCA.window ρ c z k) i).toAdd := by
    have hprod :
        ((List.finRange (2 * ρ + 1)).map
            (fun k ↦ L.compHom k (LocalGCA.window ρ c z k))).prod =
        ∏ k : Fin (2 * ρ + 1), L.compHom k (LocalGCA.window ρ c z k) := by
      rw [Finset.prod_eq_multiset_prod]
      rfl
    rw [hprod, Finset.prod_apply]
    have htoAdd_prod : ∀ (s : Finset (Fin (2 * ρ + 1)))
        (f : Fin (2 * ρ + 1) → Multiplicative (ZMod p)),
        (∏ k ∈ s, f k).toAdd = ∑ k ∈ s, (f k).toAdd := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, toAdd_mul, ih]
    exact htoAdd_prod Finset.univ _
  rw [hlist]
  let S : Finset ℤ := Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)
  have hsupp : ∀ j : Fin n, (L.toMatrix i j).coeff.support ⊆ S := by
    intro j m hm
    rw [Finset.mem_Icc, ← abs_le]
    by_contra hgt
    apply Finsupp.mem_support_iff.mp hm
    change (∑ k : Fin (2 * ρ + 1),
      C ((L.compHom k (fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1) i).toAdd) *
        T ((ρ : ℤ) - (k : ℤ))).coeff m = 0
    rw [coeff_sum_laurent]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LaurentPolynomial.coeff_C_mul, coeff_T]
    have hk : (k : ℤ) < 2 * ρ + 1 := by exact_mod_cast k.isLt
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast k.val.zero_le
    have hne : (ρ : ℤ) - (k : ℤ) ≠ m := fun heq ↦ hgt (abs_le.mpr ⟨by omega, by omega⟩)
    simp [hne]
  rw [applyMatrix_eq_sum_of_supset L.toMatrix _ z i S hsupp]
  have hrhs :
      (∑ k : Fin (2 * ρ + 1), (L.compHom k (LocalGCA.window ρ c z k) i).toAdd) =
      ∑ j : Fin n, ∑ k : Fin (2 * ρ + 1),
        (L.compHom k (fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1) i).toAdd *
          (c (z - ((ρ : ℤ) - (k : ℤ))) j).toAdd := by
    calc
      (∑ k : Fin (2 * ρ + 1), (L.compHom k (LocalGCA.window ρ c z k) i).toAdd)
          = ∑ k : Fin (2 * ρ + 1), ∑ j : Fin n,
              (L.compHom k (fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1) i).toAdd *
                (LocalGCA.window ρ c z k j).toAdd := by
            refine Finset.sum_congr rfl fun k _ ↦ zmod_pi_hom_apply (L.compHom k) _ i
      _ = ∑ j : Fin n, ∑ k : Fin (2 * ρ + 1),
            (L.compHom k (fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1) i).toAdd *
              (c (z - ((ρ : ℤ) - (k : ℤ))) j).toAdd := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [LocalGCA.window_apply]
            congr 3; omega
  rw [hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbij :
      S = Finset.univ.image (fun k : Fin (2 * ρ + 1) ↦ (ρ : ℤ) - (k : ℤ)) := by
    ext m
    simp only [S, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨((ρ : ℤ) - m).toNat, by omega⟩, ?_⟩
      dsimp only; omega
    · rintro ⟨k, rfl⟩
      have hk : (k : ℤ) < 2 * ρ + 1 := by exact_mod_cast k.isLt
      have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast k.val.zero_le
      omega
  rw [hbij, Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by omega))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  change (∑ k' : Fin (2 * ρ + 1),
    C ((L.compHom k' (fun r ↦ if r = j then Multiplicative.ofAdd 1 else 1) i).toAdd) *
      T ((ρ : ℤ) - (k' : ℤ))).coeff ((ρ : ℤ) - (k : ℤ)) = _
  rw [coeff_sum_laurent, Finset.sum_eq_single k]
  · simp [LaurentPolynomial.coeff_C_mul]
  · intro k' _ hne
    rw [LaurentPolynomial.coeff_C_mul, coeff_T]
    have hneq : (ρ : ℤ) - (k' : ℤ) ≠ (ρ : ℤ) - (k : ℤ) := fun h ↦ hne (Fin.ext (by omega))
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem GCA.exists_matrix {p : ℕ} [Fact p.Prime] {n : ℕ}
    (F : GCA (Fin n → Multiplicative (ZMod p))) :
    ∃ M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p)), evalMatrix M = F := by
  obtain ⟨ρ, L, rfl⟩ := F.exists_localGCA
  exact ⟨L.toMatrix, evalMatrix_toMatrix L⟩

/-- A linear GCA `evalMatrix M` over `(ℤ/pℤ)^n` is injective if and only if `det M` is a unit
in `LaurentPolynomial (ZMod p)` (i.e., a nonzero monomial `C a * T d`). -/
theorem injective_evalMatrix_iff {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) :
    Function.Injective (evalMatrix M) ↔ IsUnit M.det := by
  constructor
  · intro hinj
    obtain ⟨N, hN⟩ := ((evalMatrix M).invOfInjective hinj).exists_matrix
    have hmul : evalMatrix (M * N) = evalMatrix 1 := by
      rw [evalMatrix_mul, hN, GCA.self_comp_invOfInjective, evalMatrix_one]
    have hMN : M * N = 1 := evalMatrix_injective hmul
    have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨N.det, hdet⟩
  · intro hu
    let uinv : LaurentPolynomial (ZMod p) := (hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ)
    let Minv : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p)) := uinv • M.adjugate
    have hleft : Minv * M = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
      have h1 : uinv * M.det = 1 := by
        calc
          uinv * M.det = (↑hu.unit⁻¹ : LaurentPolynomial (ZMod p)) * ↑hu.unit := by
            rw [hu.unit_spec]
          _ = 1 := Units.inv_mul hu.unit
      rw [h1, one_smul]
    intro c₁ c₂ heq
    have h1 : evalMatrix (Minv * M) c₁ = evalMatrix (Minv * M) c₂ := by
      rw [evalMatrix_mul, GCA.comp_apply, GCA.comp_apply, heq]
    simpa [hleft, evalMatrix_one] using h1

theorem invOfInjective_evalMatrix {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p)))
    (hinj : Function.Injective (evalMatrix M)) :
    let hu := (injective_evalMatrix_iff M).mp hinj
    (evalMatrix M).invOfInjective hinj =
      evalMatrix (((hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) :
        LaurentPolynomial (ZMod p)) • M.adjugate) := by
  intro hu
  let uinv : LaurentPolynomial (ZMod p) := (hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ)
  let Minv : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p)) := uinv • M.adjugate
  have hright : M * Minv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    have h1 : uinv * M.det = 1 := by
      calc
        uinv * M.det = (↑hu.unit⁻¹ : LaurentPolynomial (ZMod p)) * ↑hu.unit := by
          rw [hu.unit_spec]
        _ = 1 := Units.inv_mul hu.unit
    rw [h1, one_smul]
  ext c z i
  have h1 : evalMatrix M ((evalMatrix M).invOfInjective hinj c) =
      evalMatrix M (evalMatrix Minv c) := by
    rw [GCA.apply_invOfInjective, ← GCA.comp_apply, ← evalMatrix_mul, hright, evalMatrix_one,
      GCA.id_apply]
  exact congrArg Multiplicative.toAdd (congrFun (congrFun (hinj h1) z) i)

theorem subInv_evalMatrix {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p)))
    (hinj : Function.Injective (evalMatrix M)) :
    let hu := (injective_evalMatrix_iff M).mp hinj
    (evalMatrix M).subInv hinj =
      evalMatrix (M - ((hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) :
        LaurentPolynomial (ZMod p)) • M.adjugate) := by
  intro hu
  ext c z i
  change ((evalMatrix M).subInv hinj c z i).toAdd =
    (evalMatrix (M - ((hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) :
      LaurentPolynomial (ZMod p)) • M.adjugate) c z i).toAdd
  rw [GCA.subInv_apply, invOfInjective_evalMatrix M hinj, evalMatrix_sub_apply]

/-! ### Characteristic-polynomial valuation conditions -/

/-- Right-front characteristic-polynomial condition: `ordX (χ_0) < ordX (χ_j)` for `1 ≤ j ≤ n`. -/
def HasStrictMinOrder {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) : Prop :=
  ∀ j : Fin n, ordX (M.charpoly.coeff 0) < ordX (M.charpoly.coeff (j.val + 1))

theorem hasStrictMinOrder_iff {K : Type*} [CommRing K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (LaurentPolynomial K)} :
    HasStrictMinOrder M ↔
      ∀ j : Fin n, ordX (M.charpoly.coeff 0) < ordX (M.charpoly.coeff (j.val + 1)) := by rfl

/-- Left-front characteristic-polynomial condition: `degX (χ_j) < degX (χ_0)` for `1 ≤ j ≤ n`. -/
def HasStrictMaxDeg {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) : Prop :=
  ∀ j : Fin n, degX (M.charpoly.coeff (j.val + 1)) < degX (M.charpoly.coeff 0)

theorem hasStrictMaxDeg_iff {K : Type*} [CommRing K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (LaurentPolynomial K)} :
    HasStrictMaxDeg M ↔
      ∀ j : Fin n, degX (M.charpoly.coeff (j.val + 1)) < degX (M.charpoly.coeff 0) := by rfl

theorem hasStrictMinOrder_reflect_iff {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) :
    HasStrictMinOrder (M.map reflectPoly) ↔ HasStrictMaxDeg M := by
  unfold HasStrictMinOrder HasStrictMaxDeg
  have hch : (M.map reflectPoly).charpoly = M.charpoly.map reflectPoly.toRingHom :=
    Matrix.charpoly_map M reflectPoly.toRingHom
  rw [hch]
  refine forall_congr' fun j ↦ ?_
  simp only [Polynomial.coeff_map]
  exact ordX_reflectPoly_lt_iff (M.charpoly.coeff 0) (M.charpoly.coeff (j.val + 1))

end Papers.arxiv_2510_14568
