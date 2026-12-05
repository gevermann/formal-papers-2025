
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha, Anuj Kumar Bhagat, Ritumoni
   Sarma, "$(\Theta, \Delta_\Theta, \mathbf{a})$-cyclic codes over $\mathbb{F}_q^l$ and their
   applications in the construction of quantum codes", arXiv:2501.01708,
   https://arxiv.org/abs/2501.01708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.Algebra.OreExtension.Factorization
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.InformationTheory.Coding.Basic

/-!
# $(\theta, \delta_\theta, \alpha)$-Cyclic Codes over a Ring / Finite Field

Formalization of Subsection 4.1 (and preliminaries from Section 2) of Akanksha, Bhagat, and Sarma
(`arXiv:2501.01708v1`):

1. Pseudo-linear transformation `pseudoLinearTransform` ($T_{\theta,\delta,M}(\mathbf{r}) =
   \theta(\mathbf{r}) M + \delta(\mathbf{r})$) and companion matrix $M_\alpha$ (`companionMatrix`).
2. Definition of a $(\theta, \delta, \alpha)$-cyclic code of length $n$ (`IsSkewConstacyclic`)
   as a submodule invariant under $T_{\theta, \delta, M_\alpha}$.
3. Left module quotient `OreExtension θ δ ⧸ Ideal.span {X ^ n - C α}` and its left
   `R`-linear equivalence `wordToOreQuot` ($\eta$).
4. Intertwining identity $T_{\theta,\delta,M_\alpha}(\mathbf{c}) \leftrightarrow
   X \cdot \mathbf{c}(X)$ (Proposition 4.2), equivalence between $(\theta,\delta,\alpha)$-cyclic
   codes and left submodules (Theorem 4.3), unique monic right-divisor generator polynomial `g` of
   `X ^ n - C α` over a field together with `finrank = n - g.natDegree` and generator matrix basis
   (Theorem 4.4 and Remark).
-/

@[expose] public section

namespace Papers.arxiv_2501_01708

open TauCeti TauCeti.OreExtension

section PseudoLinear

/-- The companion matrix `M_α` of a `(θ, δ, α)`-constacyclic shift on `Fin n → R`
(Equation in Def 4.1 / Def 4.5): entry `(i, j)` is `1` when `j = i + 1`, `α` when
`(i, j) = (n - 1, 0)`, and `0` otherwise. -/
def companionMatrix {R : Type*} [Semiring R] (n : ℕ) (α : R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j ↦
    if (i : ℕ) + 1 = (j : ℕ) then 1
    else if (i : ℕ) + 1 = n ∧ (j : ℕ) = 0 then α
    else 0

@[simp]
theorem companionMatrix_apply {R : Type*} [Semiring R] (n : ℕ) (α : R) (i j : Fin n) :
    companionMatrix n α i j =
      if (i : ℕ) + 1 = (j : ℕ) then 1
      else if (i : ℕ) + 1 = n ∧ (j : ℕ) = 0 then α
      else 0 := rfl

/-- The pseudo-linear transformation `T_{θ, δ, M}(r) = θ(r) M + δ(r)` on row vectors
`Fin n → R` (Equation `\eqref{Defn of semi-linear map}`). -/
def pseudoLinearTransform {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    {θ : R →ₐ[k] R} (δ : SigmaDerivation θ) {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (r : Fin n → R) : Fin n → R :=
  Matrix.vecMul (fun i ↦ θ (r i)) M + fun i ↦ δ (r i)

theorem pseudoLinearTransform_add {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    {θ : R →ₐ[k] R} (δ : SigmaDerivation θ) {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (r₁ r₂ : Fin n → R) :
    pseudoLinearTransform δ M (r₁ + r₂) =
      pseudoLinearTransform δ M r₁ + pseudoLinearTransform δ M r₂ := by
  ext i
  simp only [pseudoLinearTransform, Pi.add_apply, Matrix.vecMul_apply, dotProduct, map_add,
    add_mul, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

/-- Coordinate evaluation of `T_{θ, δ, M_α}(c)` at index `0` for `n = m + 1`:
`θ (c (Fin.last m)) * α + δ (c 0)`. -/
theorem pseudoLinearTransform_companionMatrix_zero {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] {θ : R →ₐ[k] R} (δ : SigmaDerivation θ) (m : ℕ) (α : R)
    (r : Fin (m + 1) → R) :
    pseudoLinearTransform δ (companionMatrix (m + 1) α) r 0 =
      θ (r (Fin.last m)) * α + δ (r 0) := by
  simp only [pseudoLinearTransform, Pi.add_apply, Matrix.vecMul, dotProduct]
  have hsum : (∑ x : Fin (m + 1), θ (r x) * companionMatrix (m + 1) α x 0) =
      θ (r (Fin.last m)) * α := by
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp [companionMatrix, Fin.val_last]
    · intro b _ hb
      have hb' : (b : ℕ) ≠ m := fun h ↦ hb (Fin.ext (by simpa [Fin.val_last] using h))
      simp [companionMatrix, hb']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum]

/-- Coordinate evaluation of `T_{θ, δ, M_α}(c)` at index `j.succ` for `n = m + 1`:
`θ (c j.castSucc) + δ (c j.succ)`. -/
theorem pseudoLinearTransform_companionMatrix_succ {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] {θ : R →ₐ[k] R} (δ : SigmaDerivation θ) (m : ℕ) (α : R)
    (r : Fin (m + 1) → R) (j : Fin m) :
    pseudoLinearTransform δ (companionMatrix (m + 1) α) r j.succ =
      θ (r j.castSucc) + δ (r j.succ) := by
  simp only [pseudoLinearTransform, Pi.add_apply, Matrix.vecMul, dotProduct]
  have hsum : (∑ x : Fin (m + 1), θ (r x) * companionMatrix (m + 1) α x j.succ) =
      θ (r j.castSucc) := by
    rw [Finset.sum_eq_single j.castSucc]
    · simp [companionMatrix, Fin.val_castSucc]
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ (j : ℕ) := fun h ↦ hb (Fin.ext (by simp only [Fin.val_castSucc]; omega))
      have hent : companionMatrix (m + 1) α b j.succ = 0 := by
        simp [companionMatrix, hb0]
      rw [hent, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  rw [hsum]

end PseudoLinear

section SkewConstacyclicDefs

/-- An `R`-linear code `C : LinearCode R (Fin n)` is `(θ, δ, α)`-cyclic (skew constacyclic)
if `T_{θ, δ, M_α}(C) ⊆ C` (Definition 4.1 / Definition 4.5). -/
def IsSkewConstacyclic {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} (δ : SigmaDerivation θ) (α : R) {n : ℕ}
    (C : LinearCode R (Fin n)) : Prop :=
  ∀ c ∈ C, pseudoLinearTransform δ (companionMatrix n α) c ∈ C

theorem isSkewConstacyclic_iff {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} (δ : SigmaDerivation θ) (α : R) {n : ℕ}
    (C : LinearCode R (Fin n)) :
    IsSkewConstacyclic δ α C ↔
      ∀ c ∈ C, pseudoLinearTransform δ (companionMatrix n α) c ∈ C :=
  Iff.rfl

/-- Coordinate polynomial `∑ i, C (c i) * X ^ i` in `OreExtension θ δ` attached to a word
`c : Fin n → R`. -/
noncomputable def wordToOre {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} (c : Fin n → R) :
    OreExtension θ δ :=
  ∑ i : Fin n, monomial (i : ℕ) (c i)

@[simp]
theorem wordToOre_add {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} (c d : Fin n → R) :
    wordToOre (θ := θ) (δ := δ) (c + d) = wordToOre c + wordToOre d := by
  simp [wordToOre, map_add, Finset.sum_add_distrib]

@[simp]
theorem wordToOre_smul {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} (a : R) (c : Fin n → R) :
    wordToOre (θ := θ) (δ := δ) (a • c) = C a * wordToOre c := by
  simp only [wordToOre, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← C_mul_monomial]

@[simp]
theorem coeff_wordToOre {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} (c : Fin n → R) (j : ℕ) :
    coeff (wordToOre (θ := θ) (δ := δ) c) j =
      if h : j < n then c ⟨j, h⟩ else 0 := by
  rw [wordToOre, finsetSum_coeff]
  by_cases hj : j < n
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have hne : (b : ℕ) ≠ j := fun h ↦ hb (Fin.ext h)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : (b : ℕ) ≠ j := fun h ↦ hj (h ▸ b.isLt)
    simp [hne]

theorem natDegree_wordToOre_lt {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} [NeZero n] (c : Fin n → R) :
    (wordToOre (θ := θ) (δ := δ) c).natDegree < n := by
  by_cases hc : wordToOre (θ := θ) (δ := δ) c = 0
  · rw [hc, natDegree_zero]; exact NeZero.pos n
  · refine lt_of_le_of_lt (natDegree_le_iff.mpr fun j hj ↦ ?_)
      (Nat.sub_lt (NeZero.pos n) one_pos)
    have hnot : ¬ j < n := by omega
    simp [coeff_wordToOre, hnot]

/-- The quotient `OreExtension θ δ ⧸ Ideal.span {X ^ n - C α}` as a left
`OreExtension θ δ`-module. -/
abbrev OreModBinomial {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) (n : ℕ) (α : R) :=
  OreExtension θ δ ⧸ Ideal.span ({X (σ := θ) (δ := δ) ^ n - C α} : Set (OreExtension θ δ))

theorem natDegree_X_pow_sub_C' {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} (hn : 0 < n) (α : R) :
    (X (σ := θ) (δ := δ) ^ n - C α).natDegree = n := by
  have h1 : (X (σ := θ) (δ := δ) ^ n - C α).natDegree ≤ n := by
    refine le_trans (natDegree_sub_le _ _) ?_
    simp [natDegree_X_pow, natDegree_C]
  have h2 : n ≤ (X (σ := θ) (δ := δ) ^ n - C α).natDegree := by
    refine le_natDegree_of_ne_zero ?_
    have hc : coeff (X (σ := θ) (δ := δ) ^ n - C α) n =
        coeff (X (σ := θ) (δ := δ) ^ n) n - coeff (C (σ := θ) (δ := δ) α) n :=
      coeff_sub _ _ n
    rw [hc, X_pow_eq_monomial, coeff_monomial, coeff_C]
    simp [hn.ne']
  exact le_antisymm h1 h2

theorem monic_X_pow_sub_C' {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} (hn : 0 < n) (α : R) :
    (X (σ := θ) (δ := δ) ^ n - C α).Monic := by
  rw [monic_iff, leadingCoeff_def, natDegree_X_pow_sub_C' hn, coeff_sub, X_pow_eq_monomial,
    coeff_monomial, coeff_C]
  simp [hn.ne']

/-- The left `R`-linear equivalence `η : (Fin n → R) ≃ₗ[R] (OreExtension θ δ ⧸ ⟨X ^ n - C α⟩)`
defined over any nontrivial `k`-algebra ring `R` (`1 ≤ n`). -/
noncomputable def wordToOreQuot {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) {n : ℕ} [NeZero n] (α : R) :
    (Fin n → R) ≃ₗ[R] OreModBinomial θ δ n α := by
  classical
  let m : OreExtension θ δ := X ^ n - C α
  have hn : 0 < n := NeZero.pos n
  have hmon : m.Monic := monic_X_pow_sub_C' hn α
  have hdeg : m.natDegree = n := natDegree_X_pow_sub_C' hn α
  let φ : (Fin n → R) →ₗ[R] OreModBinomial θ δ n α :=
    { toFun := fun c ↦ Submodule.Quotient.mk (wordToOre c)
      map_add' := fun c d ↦ by simp [wordToOre_add, Submodule.Quotient.mk_add]
      map_smul' := fun a c ↦ by
        simp only [RingHom.id_apply, wordToOre_smul, ← smul_eq_C_mul]
        rfl }
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun c hc ↦ by
    have hmem : wordToOre (θ := θ) (δ := δ) c ∈ Ideal.span ({m} : Set (OreExtension θ δ)) :=
      (Submodule.Quotient.mk_eq_zero _).mp hc
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hmem
    by_contra hc0
    have hne : wordToOre (θ := θ) (δ := δ) c ≠ 0 := by
      intro hz
      apply hc0
      ext i
      have hci := congrArg (fun p ↦ coeff p (i : ℕ)) hz
      simpa using hci
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hq
      exact hne hq.symm
    have hqdeg : (q * m).natDegree = q.natDegree + m.natDegree := hmon.natDegree_mul hq0
    have hlt := natDegree_wordToOre_lt (θ := θ) (δ := δ) c
    rw [hq, hdeg] at hqdeg
    omega
  have hsurj : Function.Surjective φ := fun x ↦ by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective
      (p := Ideal.span ({m} : Set (OreExtension θ δ))) x
    let r := modByUnit p hmon.isUnit_leadingCoeff
    have hmod_lt := modByUnit_eq_zero_or_natDegree_lt p hmon.isUnit_leadingCoeff
    have hr_deg : r = 0 ∨ r.natDegree < n := by
      rcases hmod_lt with h0 | hlt
      · left; exact h0
      · right; rwa [← hdeg]
    refine ⟨fun i ↦ coeff r (i : ℕ), ?_⟩
    have hr_sum : wordToOre (θ := θ) (δ := δ) (fun i : Fin n ↦ coeff r (i : ℕ)) = r := by
      ext j
      rw [coeff_wordToOre]
      split_ifs with hj
      · rfl
      · rcases hr_deg with hr0 | hrlt
        · simp [hr0]
        · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hrlt (not_lt.mp hj))).symm
    change Submodule.Quotient.mk (wordToOre (fun i : Fin n ↦ coeff r (i : ℕ))) =
      Submodule.Quotient.mk p
    rw [hr_sum, Submodule.Quotient.eq]
    have hsub : r - p = -(divByUnit p hmon.isUnit_leadingCoeff * m) :=
      eq_neg_of_add_eq_zero_left (by
        rw [sub_add_eq_add_sub, add_comm, divByUnit_mul_add_modByUnit p hmon.isUnit_leadingCoeff,
          sub_self])
    rw [hsub]
    exact (Ideal.span ({m} : Set _)).neg_mem
      (Ideal.mem_span_singleton'.mpr ⟨divByUnit p hmon.isUnit_leadingCoeff, rfl⟩)
  exact LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

@[simp]
theorem wordToOreQuot_apply {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) {n : ℕ} [NeZero n] (α : R)
    (c : Fin n → R) :
    wordToOreQuot θ δ α c = Submodule.Quotient.mk (wordToOre c) := rfl

end SkewConstacyclicDefs

/-! ### Subsection 4.1: Polynomial Characterization and Generator Polynomials over $\mathbb{F}_q$ -/

section FieldTheory

/-- Key intertwining identity (`\label{equivalent criterion for theta delta codes over F_q}`):
left multiplication by `X` in `OreExtension θ δ ⧸ ⟨X ^ n - C α⟩` corresponds to
`T_{θ, δ, M_α}` on `Fin n → R` (over a commutative ring `R`). -/
theorem wordToOreQuot_pseudoLinearTransform {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] [Nontrivial R] (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) {n : ℕ} [NeZero n]
    (α : R) (c : Fin n → R) :
    wordToOreQuot θ δ α (pseudoLinearTransform δ (companionMatrix n α) c) =
      (X : OreExtension θ δ) • wordToOreQuot θ δ α c := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [wordToOreQuot_apply, wordToOreQuot_apply, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, Submodule.Quotient.eq]
    change wordToOre (pseudoLinearTransform δ (companionMatrix (m + 1) α) c) -
        X * wordToOre c ∈ Ideal.span ({X ^ (m + 1) - C α} : Set (OreExtension θ δ))
    have hmono : ∀ (i : ℕ) (a : R), monomial (σ := θ) (δ := δ) i a = C a * X ^ i := fun i a ↦ by
      rw [← C_mul_X_pow_eq_monomial]
    have hX : (X : OreExtension θ δ) * wordToOre c =
        ∑ i : Fin (m + 1), (monomial ((i : ℕ) + 1) (θ (c i)) +
          monomial (i : ℕ) (δ (c i))) := by
      rw [wordToOre, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmono, ← mul_assoc, X_mul_C, add_mul, mul_assoc, ← pow_succ', ← hmono, ← hmono]
    have hsplit : (∑ i : Fin (m + 1), (monomial (σ := θ) (δ := δ) ((i : ℕ) + 1) (θ (c i)) +
          monomial (i : ℕ) (δ (c i)))) =
        (∑ i : Fin m, monomial (i.succ : ℕ) (θ (c i.castSucc))) +
          monomial (m + 1) (θ (c (Fin.last m))) +
          (monomial 0 (δ (c 0)) + ∑ i : Fin m, monomial (i.succ : ℕ) (δ (c i.succ))) := by
      rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp [Fin.val_castSucc, Fin.val_succ, Fin.val_last]
    have hword : wordToOre (θ := θ) (δ := δ)
          (pseudoLinearTransform δ (companionMatrix (m + 1) α) c) =
        (monomial 0 (θ (c (Fin.last m)) * α) + monomial 0 (δ (c 0))) +
          (∑ i : Fin m, monomial (i.succ : ℕ) (θ (c i.castSucc)) +
            ∑ i : Fin m, monomial (i.succ : ℕ) (δ (c i.succ))) := by
      rw [wordToOre, Fin.sum_univ_succ, pseudoLinearTransform_companionMatrix_zero, map_add]
      simp only [Fin.val_zero]
      have hsucc : (∑ i : Fin m, monomial (σ := θ) (δ := δ) (i.succ : ℕ)
            (pseudoLinearTransform δ (companionMatrix (m + 1) α) c i.succ)) =
          ∑ i : Fin m, monomial (i.succ : ℕ) (θ (c i.castSucc)) +
            ∑ i : Fin m, monomial (i.succ : ℕ) (δ (c i.succ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pseudoLinearTransform_companionMatrix_succ, map_add]
      rw [hsucc, ← add_assoc]
    have hdiff : wordToOre (θ := θ) (δ := δ)
          (pseudoLinearTransform δ (companionMatrix (m + 1) α) c) -
        (X : OreExtension θ δ) * wordToOre c =
          -(C (θ (c (Fin.last m))) * (X ^ (m + 1) - C α)) := by
      rw [hX, hsplit, hword]
      have hterm : C (σ := θ) (δ := δ) (θ (c (Fin.last m))) * (X ^ (m + 1) - C α) =
          monomial (m + 1) (θ (c (Fin.last m))) - monomial 0 (θ (c (Fin.last m)) * α) := by
        rw [mul_sub, ← hmono, ← C_mul, ← C_mul_X_pow_eq_monomial (θ (c (Fin.last m)) * α) 0,
          pow_zero, mul_one]
      rw [hterm]
      abel
    rw [hdiff]
    exact (Ideal.span ({X (σ := θ) (δ := δ) ^ (m + 1) - C α} : Set _)).neg_mem
      (Ideal.mem_span_singleton'.mpr ⟨C (θ (c (Fin.last m))), rfl⟩)

/-- Proposition 4.2 (`\label{equivalent criterion for theta delta codes over F_q}`):
an `R`-linear code `C : LinearCode R (Fin n)` is `(θ, δ, α)`-cyclic iff `η(C)` is closed
under left multiplication by `X` in `OreExtension θ δ ⧸ ⟨X ^ n - C α⟩`. -/
theorem isSkewConstacyclic_iff_X_smul_mem {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] [Nontrivial R] {θ : R →ₐ[k] R} (δ : SigmaDerivation θ) {n : ℕ} [NeZero n]
    (α : R) (C : LinearCode R (Fin n)) :
    IsSkewConstacyclic δ α C ↔
      ∀ c ∈ C, (X : OreExtension θ δ) • wordToOreQuot θ δ α c ∈
        C.map (wordToOreQuot θ δ (n := n) α : (Fin n → R) →ₗ[R] OreModBinomial θ δ n α) := by
  constructor
  · intro hC c hc
    rw [← wordToOreQuot_pseudoLinearTransform (k := k)]
    exact Submodule.mem_map_of_mem (hC c hc)
  · intro hX c hc
    obtain ⟨d, hd, hdeq⟩ := Submodule.mem_map.mp (hX c hc)
    rw [← wordToOreQuot_pseudoLinearTransform (k := k)] at hdeq
    have hcd : d = pseudoLinearTransform δ (companionMatrix n α) c :=
      (wordToOreQuot θ δ (n := n) α).injective hdeq
    exact hcd ▸ hd

/-- For an `R`-submodule `S ≤ OreModBinomial θ δ n α`, being an `OreExtension θ δ`-submodule
(closed under left multiplication by `OreExtension θ δ`) is equivalent to `X`-invariance. -/
theorem isOreSubmodule_iff_X_smul_mem {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} {α : R}
    (S : Submodule R (OreModBinomial θ δ n α)) :
    (∀ (p : OreExtension θ δ) (v : OreModBinomial θ δ n α), v ∈ S → p • v ∈ S) ↔
      ∀ v ∈ S, (X : OreExtension θ δ) • v ∈ S := by
  constructor
  · intro h v hv; exact h X v hv
  · intro hX p v hv
    induction p using OreExtension.induction_on with
    | zero => rw [zero_smul]; exact S.zero_mem
    | add m a q _ _ ih =>
      rw [add_smul]
      refine S.add_mem ?_ ih
      rw [← C_mul_X_pow_eq_monomial, mul_smul]
      have hpow : ∀ t (w : OreModBinomial θ δ n α), w ∈ S →
          ((X : OreExtension θ δ) ^ t) • w ∈ S := by
        intro t w hw
        induction t with
        | zero => simpa using hw
        | succ t iht =>
          rw [pow_succ', mul_smul]
          exact hX _ iht
      have h1 := hpow m v hv
      have hsm : C (σ := θ) (δ := δ) a • ((X ^ m : OreExtension θ δ) • v) =
          a • ((X ^ m : OreExtension θ δ) • v) := by
        obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective
          (p := Ideal.span ({X (σ := θ) (δ := δ) ^ n - C α} : Set (OreExtension θ δ)))
          ((X ^ m : OreExtension θ δ) • v)
        rw [← hu, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
        congr 1
        exact (smul_eq_C_mul a u).symm
      rw [hsm]
      exact S.smul_mem a h1

/-- Theorem 4.3 (`\label{left-submodule}`): an `R`-linear code `C ≤ (Fin n → R)` is
`(θ, δ, α)`-cyclic iff `wordToOreQuot '' C` is a left `OreExtension θ δ`-submodule of
`OreExtension θ δ ⧸ ⟨X ^ n - C α⟩`. -/
theorem isSkewConstacyclic_iff_leftSubmodule {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] [Nontrivial R] {θ : R →ₐ[k] R} (δ : SigmaDerivation θ) {n : ℕ} [NeZero n]
    (α : R) (C : LinearCode R (Fin n)) :
    IsSkewConstacyclic δ α C ↔
      ∃ M : Submodule (OreExtension θ δ) (OreModBinomial θ δ n α),
        (M : Set (OreModBinomial θ δ n α)) =
          (C.map (wordToOreQuot θ δ (n := n) α : (Fin n → R) →ₗ[R] OreModBinomial θ δ n α) :
            Set (OreModBinomial θ δ n α)) := by
  let S := C.map (wordToOreQuot θ δ (n := n) α : (Fin n → R) →ₗ[R] OreModBinomial θ δ n α)
  rw [isSkewConstacyclic_iff_X_smul_mem]
  constructor
  · intro hX
    have hsm : ∀ (p : OreExtension θ δ) (v : OreModBinomial θ δ n α), v ∈ S → p • v ∈ S :=
      (isOreSubmodule_iff_X_smul_mem S).mpr fun v hv ↦ by
        obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hv
        exact hX c hc
    refine ⟨{ carrier := S, add_mem' := S.add_mem, zero_mem' := S.zero_mem,
              smul_mem' := fun p {v} hv ↦ hsm p v hv }, rfl⟩
  · rintro ⟨M, hM⟩ c hc
    have hcS : wordToOreQuot θ δ α c ∈ S := Submodule.mem_map_of_mem hc
    have hcM : wordToOreQuot θ δ α c ∈ M := by
      change wordToOreQuot θ δ α c ∈ (M : Set _)
      rw [hM]
      exact hcS
    have hXM : (X : OreExtension θ δ) • wordToOreQuot θ δ α c ∈ M := M.smul_mem X hcM
    change (X : OreExtension θ δ) • wordToOreQuot θ δ α c ∈ (S : Set _)
    rw [← hM]
    exact hXM

/-- The `(θ, δ, α)`-cyclic code of length `n` over `R` generated by `g : OreExtension θ δ`,
defined as the preimage of `OreExtension θ δ ∙ Submodule.Quotient.mk g` along `wordToOreQuot`. -/
noncomputable def skewConstacyclicCodeOfGen {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) {n : ℕ} [NeZero n] (α : R)
    (g : OreExtension θ δ) : LinearCode R (Fin n) :=
  { carrier := { c : Fin n → R |
      ∃ q : OreExtension θ δ,
        wordToOreQuot θ δ α c = Submodule.Quotient.mk (q * g) }
    zero_mem' := ⟨0, by simp [wordToOreQuot_apply, wordToOre]⟩
    add_mem' := fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, by
      rw [map_add, h₁, h₂, add_mul, Submodule.Quotient.mk_add]⟩
    smul_mem' := fun a _ ⟨q, h⟩ ↦ ⟨C a * q, by
      rw [map_smul, h, mul_assoc, ← smul_eq_C_mul]
      rfl⟩ }

@[simp]
theorem mem_skewConstacyclicCodeOfGen {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} [NeZero n] {α : R}
    {g : OreExtension θ δ} {c : Fin n → R} :
    c ∈ skewConstacyclicCodeOfGen θ δ α g ↔
      ∃ q : OreExtension θ δ,
        wordToOreQuot θ δ (n := n) α c = Submodule.Quotient.mk (q * g) :=
  Iff.rfl

theorem isSkewConstacyclic_skewConstacyclicCodeOfGen {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] [Nontrivial R] (θ : R →ₐ[k] R) (δ : SigmaDerivation θ) {n : ℕ} [NeZero n]
    (α : R) (g : OreExtension θ δ) :
    IsSkewConstacyclic δ α (skewConstacyclicCodeOfGen θ δ (n := n) α g) := by
  intro c ⟨q, hq⟩
  refine ⟨X * q, ?_⟩
  rw [wordToOreQuot_pseudoLinearTransform (k := k) (n := n), hq, ← Submodule.Quotient.mk_smul,
    smul_eq_mul, mul_assoc]

/-- Correspondence between elements of `Fin n → R` in `skewConstacyclicCodeOfGen θ δ α g` and
right divisibility by `g` when `g` right-divides `X ^ n - C α`. -/
theorem mem_skewConstacyclicCodeOfGen_iff_rightDvd {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] [Nontrivial R] {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} [NeZero n]
    {α : R} {g : OreExtension θ δ} (hdvd : OreExtension.RightDvd g (X ^ n - C α))
    {c : Fin n → R} :
    c ∈ skewConstacyclicCodeOfGen θ δ (n := n) α g ↔
      OreExtension.RightDvd g (wordToOre (θ := θ) (δ := δ) c) := by
  constructor
  · rintro ⟨q, hq⟩
    rw [wordToOreQuot_apply, Submodule.Quotient.eq] at hq
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hq
    obtain ⟨v, hv⟩ := hdvd
    refine ⟨q + u * v, ?_⟩
    have heq : wordToOre (θ := θ) (δ := δ) c = q * g + u * (X ^ n - C α) := by
      have hu' : wordToOre (θ := θ) (δ := δ) c - q * g = u * (X ^ n - C α) := hu.symm
      rw [← hu', add_sub_cancel]
    rw [heq, hv, ← mul_assoc, add_mul]
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [wordToOreQuot_apply, hq]

/-- Theorem 4.4 (`\label{generator polynomial_F_q}`): over a field `F`, every
`(θ, δ, α)`-cyclic code `C` of length `n ≥ 1` has a unique monic generator polynomial
`g : OreExtension θ δ` that right-divides `X ^ n - C α`, and `dim_F C = n - g.natDegree`. -/
theorem existsUnique_monic_generator_skewConstacyclic {k F : Type*} [CommSemiring k] [Field F]
    [Algebra k F] {θ : F →ₐ[k] F} (δ : SigmaDerivation θ) {n : ℕ} [NeZero n] (α : F)
    (C : LinearCode F (Fin n)) (hC : IsSkewConstacyclic δ α C) :
    ∃! g : OreExtension θ δ,
      g.Monic ∧ OreExtension.RightDvd g (X ^ n - OreExtension.C α) ∧
        C = skewConstacyclicCodeOfGen θ δ α g := by
  let m : OreExtension θ δ := X ^ n - OreExtension.C α
  let S := C.map (wordToOreQuot θ δ (n := n) α : (Fin n → F) →ₗ[F] OreModBinomial θ δ n α)
  obtain ⟨M, hM⟩ := (isSkewConstacyclic_iff_leftSubmodule δ α C).mp hC
  let I : Ideal (OreExtension θ δ) := M.comap (Submodule.mkQ (Ideal.span {m}))
  have hm_mem : m ∈ I := by
    change Submodule.Quotient.mk m ∈ M
    rw [(Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton_self m)]
    exact M.zero_mem
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have hm0 : m = 0 := by rw [← Submodule.mem_bot (R := OreExtension θ δ), ← hbot]; exact hm_mem
    have hmon := monic_X_pow_sub_C' (k := k) (R := F) (θ := θ) (δ := δ) (NeZero.pos n) α
    exact hmon.ne_zero hm0
  obtain ⟨g, hg_mon, hIg⟩ := exists_monic_span_singleton_of_ne_bot hI_ne
  have hgdvd : OreExtension.RightDvd g m := by
    rw [rightDvd_iff_mem_span, ← hIg]
    exact hm_mem
  have hCeq : C = skewConstacyclicCodeOfGen θ δ α g := by
    ext c
    rw [mem_skewConstacyclicCodeOfGen_iff_rightDvd hgdvd, rightDvd_iff_mem_span, ← hIg]
    have hmemI : wordToOre c ∈ I ↔ Submodule.Quotient.mk (wordToOre c) ∈ M := Iff.rfl
    have hmemS : wordToOreQuot θ δ α c ∈ M ↔ wordToOreQuot θ δ α c ∈ S := by
      constructor
      · intro hcM
        change wordToOreQuot θ δ α c ∈ (S : Set _)
        rw [← hM]
        exact hcM
      · intro hcS
        change wordToOreQuot θ δ α c ∈ (M : Set _)
        rw [hM]
        exact hcS
    rw [wordToOreQuot_apply] at hmemS
    rw [hmemI, hmemS]
    exact ⟨fun hc ↦ Submodule.mem_map_of_mem hc,
      fun hcS ↦ by
        obtain ⟨d, hd, hdeq⟩ := Submodule.mem_map.mp hcS
        exact (wordToOreQuot θ δ α).injective hdeq ▸ hd⟩
  refine ⟨g, ⟨hg_mon, hgdvd, hCeq⟩, fun g' ⟨hg'_mon, hg'_dvd, hCeq'⟩ ↦ ?_⟩
  have hspan_eq : Ideal.span ({g'} : Set (OreExtension θ δ)) = Ideal.span {g} := by
    have hmem_deg_lt : ∀ f : OreExtension θ δ,
        OreExtension.RightDvd g' f ↔ OreExtension.RightDvd g f := by
      intro f
      let hmu := (monic_X_pow_sub_C' (k := k) (R := F) (θ := θ) (δ := δ)
        (NeZero.pos n) α).isUnit_leadingCoeff
      let rm := modByUnit f hmu
      have hfm := divByUnit_mul_add_modByUnit f hmu
      have hmod_lt := modByUnit_eq_zero_or_natDegree_lt f hmu
      have hrm_deg : rm = 0 ∨ rm.natDegree < n := by
        rcases hmod_lt with h0 | hlt
        · left; exact h0
        · right; rwa [← natDegree_X_pow_sub_C' (k := k) (R := F) (θ := θ) (δ := δ)
            (NeZero.pos n) α]
      let w : Fin n → F := fun i ↦ coeff rm (i : ℕ)
      have hw : wordToOre (θ := θ) (δ := δ) w = rm := by
        ext j
        rw [coeff_wordToOre]
        split_ifs with hj
        · rfl
        · rcases hrm_deg with h0 | hlt
          · simp [h0]
          · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hj))).symm
      have hr_dvd_iff : ∀ d : OreExtension θ δ, OreExtension.RightDvd d m →
          (OreExtension.RightDvd d f ↔ OreExtension.RightDvd d rm) := by
        intro d hdm
        constructor
        · rintro ⟨q, hq⟩
          obtain ⟨u, hu⟩ := hdm
          have hsub : rm = f - divByUnit f hmu * m := eq_sub_of_add_eq' hfm
          rw [hsub, hq, hu, ← mul_assoc, ← sub_mul]
          exact ⟨_, rfl⟩
        · rintro ⟨q, hq⟩
          obtain ⟨u, hu⟩ := hdm
          have hqd : modByUnit f hmu = q * d := hq
          have hu' : X (σ := θ) (δ := δ) ^ n - OreExtension.C α = u * d := hu
          refine ⟨divByUnit f hmu * u + q, ?_⟩
          rw [add_mul, mul_assoc, ← hu', ← hqd, hfm]
      rw [hr_dvd_iff g' hg'_dvd, hr_dvd_iff g hgdvd, ← hw,
        ← mem_skewConstacyclicCodeOfGen_iff_rightDvd hg'_dvd,
        ← mem_skewConstacyclicCodeOfGen_iff_rightDvd hgdvd, ← hCeq', ← hCeq]
    ext f
    rw [← rightDvd_iff_mem_span, ← rightDvd_iff_mem_span, hmem_deg_lt]
  exact eq_of_monic_span_singleton_eq hg'_mon hg_mon hspan_eq

/-- Dimension of a `(θ, δ, α)`-cyclic code `C = ⟨g⟩` over a field `F`:
`finrank F C = n - g.natDegree`, matching `k = n - deg g` in Section 4.1 (Remark after Thm 4.4). -/
theorem finrank_skewConstacyclicCodeOfGen {k F : Type*} [CommSemiring k] [Field F]
    [Algebra k F] {θ : F →ₐ[k] F} {δ : SigmaDerivation θ} {n : ℕ} [NeZero n] {α : F}
    {g : OreExtension θ δ} (hg : g.Monic) (hdvd : OreExtension.RightDvd g (X ^ n - C α)) :
    Module.finrank F (skewConstacyclicCodeOfGen θ δ (n := n) α g) = n - g.natDegree := by
  let m : OreExtension θ δ := X ^ n - C α
  have hmu := (monic_X_pow_sub_C' (k := k) (R := F) (θ := θ) (δ := δ)
    (NeZero.pos n) α).isUnit_leadingCoeff
  have hm_ne : m ≠ 0 :=
    (monic_X_pow_sub_C' (k := k) (R := F) (θ := θ) (δ := δ) (NeZero.pos n) α).ne_zero
  have hm_deg : m.natDegree = n := natDegree_X_pow_sub_C' (NeZero.pos n) α
  have hdeg_le : g.natDegree ≤ n := by
    have := hdvd.natDegree_le hm_ne
    rwa [hm_deg] at this
  let d := n - g.natDegree
  let T : (Fin d → F) →ₗ[F] skewConstacyclicCodeOfGen θ δ (n := n) α g :=
    { toFun := fun v ↦
        ⟨(wordToOreQuot θ δ α).symm (Submodule.Quotient.mk
          ((∑ j : Fin d, monomial (j : ℕ) (v j)) * g)), by
            rw [mem_skewConstacyclicCodeOfGen]
            exact ⟨_, (wordToOreQuot θ δ α).apply_symm_apply _⟩⟩
      map_add' := fun u v ↦ by
        ext1
        change (wordToOreQuot θ δ α).symm _ = (wordToOreQuot θ δ α).symm _ +
          (wordToOreQuot θ δ α).symm _
        rw [← map_add]
        congr 1
        have hsum : (∑ x : Fin d, monomial (σ := θ) (δ := δ) (x : ℕ) ((u + v) x)) =
            (∑ x : Fin d, monomial (x : ℕ) (u x)) + ∑ x : Fin d, monomial (x : ℕ) (v x) := by
          simp [map_add, Finset.sum_add_distrib]
        rw [hsum, add_mul, Submodule.Quotient.mk_add]
      map_smul' := fun a v ↦ by
        ext1
        change (wordToOreQuot θ δ α).symm _ = a • (wordToOreQuot θ δ α).symm _
        rw [← map_smul]
        congr 1
        have hsum : (∑ x : Fin d, monomial (σ := θ) (δ := δ) (x : ℕ) ((a • v) x)) =
            C a * ∑ x : Fin d, monomial (x : ℕ) (v x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, ← C_mul_monomial]
        rw [hsum, mul_assoc, ← smul_eq_C_mul]
        rfl }
  have hTin : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun v hv ↦ by
    have hv0 : ((T v : skewConstacyclicCodeOfGen θ δ α g) : Fin n → F) = 0 :=
      congrArg Subtype.val hv
    have hq0 : Submodule.Quotient.mk
        ((∑ j : Fin d, monomial (σ := θ) (δ := δ) (j : ℕ) (v j)) * g) =
        (0 : OreModBinomial θ δ n α) := by
      have hmap := congrArg (wordToOreQuot θ δ α) hv0
      change wordToOreQuot θ δ α ((wordToOreQuot θ δ α).symm _) = wordToOreQuot θ δ α 0 at hmap
      rwa [(wordToOreQuot θ δ α).apply_symm_apply, map_zero] at hmap
    rw [Submodule.Quotient.mk_eq_zero] at hq0
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hq0
    by_contra hv_ne
    let p : OreExtension θ δ := ∑ j : Fin d, monomial (j : ℕ) (v j)
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hv_ne; ext j
      have hc := congrArg (fun q ↦ coeff q (j : ℕ)) hp0
      simp only [p, finsetSum_coeff, coeff_zero, coeff_monomial] at hc
      rw [Finset.sum_eq_single j] at hc
      · simp only [↓reduceIte] at hc; exact hc
      · intro b _ hb
        have hne : (b : ℕ) ≠ (j : ℕ) := fun h ↦ hb (Fin.ext h)
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hpg_ne : p * g ≠ 0 := hg.mul_ne_zero hp_ne
    have hu_ne : u ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hu
      exact hpg_ne hu.symm
    have hdeg_lhs : (p * g).natDegree = p.natDegree + g.natDegree := hg.natDegree_mul hp_ne
    have hdeg_rhs : (u * m).natDegree = u.natDegree + n := by
      rw [(monic_X_pow_sub_C' (k := k) (R := F) (θ := θ) (δ := δ) (NeZero.pos n) α).natDegree_mul
        hu_ne, hm_deg]
    have hp_deg : p.natDegree < d := by
      rcases eq_or_ne d 0 with hd0 | hd_ne
      · exfalso
        have : IsEmpty (Fin d) := hd0 ▸ Fin.isEmpty
        exact hp_ne (by simp [p])
      · refine lt_of_le_of_lt (natDegree_le_iff.mpr fun j hj ↦ ?_)
          (Nat.sub_lt (Nat.pos_of_ne_zero hd_ne) one_pos)
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : (i : ℕ) ≠ j := by omega
        simp [coeff_monomial, hne]
    change u * m = p * g at hu
    rw [← hu, hdeg_rhs] at hdeg_lhs
    omega
  have hTsur : Function.Surjective T := fun ⟨c, hc⟩ ↦ by
    obtain ⟨q, hq⟩ := mem_skewConstacyclicCodeOfGen.mp hc
    let rm := modByUnit (q * g) hmu
    have hdvd_rm : OreExtension.RightDvd g rm := by
      have hquot : q * g ∈ Ideal.span ({g} : Set _) := Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩
      have hm_in : m ∈ Ideal.span ({g} : Set _) := rightDvd_iff_mem_span.mp hdvd
      have hsub : rm = q * g - divByUnit (q * g) hmu * m :=
        eq_sub_of_add_eq' (divByUnit_mul_add_modByUnit (q * g) hmu)
      rw [rightDvd_iff_mem_span, hsub]
      exact Ideal.sub_mem _ hquot (Ideal.mul_mem_left _ _ hm_in)
    obtain ⟨s, hs⟩ := hdvd_rm
    have hs_deg : s = 0 ∨ s.natDegree < d := by
      by_cases hs0 : s = 0
      · exact Or.inl hs0
      · refine Or.inr ?_
        have hsg : rm.natDegree = s.natDegree + g.natDegree := by
          rw [hs]; exact hg.natDegree_mul hs0
        have hrm_deg := modByUnit_eq_zero_or_natDegree_lt (q * g) hmu
        change rm = 0 ∨ rm.natDegree < m.natDegree at hrm_deg
        rcases hrm_deg with h0 | hlt
        · exact absurd h0 (by rw [hs]; exact hg.mul_ne_zero hs0)
        · rw [hm_deg] at hlt; omega
    refine ⟨fun j ↦ coeff s (j : ℕ), Subtype.ext ?_⟩
    have hs_sum : (∑ j : Fin d, monomial (σ := θ) (δ := δ) (j : ℕ) (coeff s (j : ℕ))) = s := by
      ext j
      rw [finsetSum_coeff]
      by_cases hj : j < d
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro b _ hb
          have hne : (b : ℕ) ≠ j := fun h ↦ hb (Fin.ext h)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Finset.sum_eq_zero fun b _ ↦ by
          have hne : (b : ℕ) ≠ j := fun h ↦ hj (h ▸ b.isLt)
          simp [coeff_monomial, hne]]
        rcases hs_deg with rfl | hlt
        · simp
        · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hj))).symm
    apply (wordToOreQuot θ δ α).injective
    change wordToOreQuot θ δ α ((wordToOreQuot θ δ α).symm _) = wordToOreQuot θ δ α c
    rw [(wordToOreQuot θ δ α).apply_symm_apply, hs_sum, ← hs, hq, Submodule.Quotient.eq]
    have hsub : rm = q * g - divByUnit (q * g) hmu * m :=
      eq_sub_of_add_eq' (divByUnit_mul_add_modByUnit (q * g) hmu)
    have hdiff : rm - q * g = -(divByUnit (q * g) hmu * m) := by
      rw [hsub]; abel
    rw [hdiff]
    exact (Ideal.span ({m} : Set _)).neg_mem (Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩)
  rw [(LinearEquiv.ofBijective T ⟨hTin, hTsur⟩).symm.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- Remark (Section 4.1): the `k = n - g.natDegree` words `T_{θ, δ, M_α}^j (g₀)` (`0 ≤ j < k`)
form an `F`-basis of `C = skewConstacyclicCodeOfGen θ δ α g` (hence the rows of a generator matrix
`G_C`). -/
theorem basis_iterate_pseudoLinearTransform_skewConstacyclicCodeOfGen
    {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] {θ : F →ₐ[k] F}
    (δ : SigmaDerivation θ) {n : ℕ} [NeZero n] (α : F) {g : OreExtension θ δ}
    (hg : g.Monic) (hdvd : OreExtension.RightDvd g (X ^ n - C α)) :
    let d := n - g.natDegree
    let g₀ : Fin n → F := (wordToOreQuot θ δ α).symm (Submodule.Quotient.mk g)
    LinearIndependent F (fun j : Fin d ↦ (pseudoLinearTransform δ (companionMatrix n α))^[j.1] g₀) ∧
      Submodule.span F (Set.range (fun j : Fin d ↦
        (pseudoLinearTransform δ (companionMatrix n α))^[j.1] g₀)) =
          skewConstacyclicCodeOfGen θ δ α g := by
  intro d g₀
  have hm_ne : (X (σ := θ) (δ := δ) ^ n - C α) ≠ 0 :=
    (monic_X_pow_sub_C' (k := k) (R := F) (θ := θ) (δ := δ) (NeZero.pos n) α).ne_zero
  have hdeg_le : g.natDegree ≤ n := by
    have := hdvd.natDegree_le hm_ne
    rwa [natDegree_X_pow_sub_C' (NeZero.pos n)] at this
  have hiter : ∀ j : ℕ, wordToOreQuot θ δ α
      ((pseudoLinearTransform δ (companionMatrix n α))^[j] g₀) =
      Submodule.Quotient.mk ((X : OreExtension θ δ) ^ j * g) := by
    intro j
    induction j with
    | zero =>
      simp [g₀, (wordToOreQuot θ δ α).apply_symm_apply]
    | succ j ih =>
      rw [Function.iterate_succ_apply', wordToOreQuot_pseudoLinearTransform (k := k), ih,
        ← Submodule.Quotient.mk_smul, smul_eq_mul, ← mul_assoc, pow_succ']
  have hiter_mem : ∀ j : ℕ,
      (pseudoLinearTransform δ (companionMatrix n α))^[j] g₀ ∈
        skewConstacyclicCodeOfGen θ δ α g := by
    intro j
    exact ⟨X ^ j, hiter j⟩
  have hspan_le : Submodule.span F (Set.range (fun j : Fin d ↦
      (pseudoLinearTransform δ (companionMatrix n α))^[j.1] g₀)) ≤
      skewConstacyclicCodeOfGen θ δ α g :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ hiter_mem j.1)
  have hli : LinearIndependent F (fun j : Fin d ↦
      (pseudoLinearTransform δ (companionMatrix n α))^[j.1] g₀) := by
    rw [Fintype.linearIndependent_iff]
    intro coef hc j
    have hc' := congrArg (wordToOreQuot θ δ α) hc
    rw [map_zero, map_sum] at hc'
    simp_rw [map_smul, hiter] at hc'
    have hsm : ∀ i : Fin d, coef i • (Submodule.Quotient.mk ((X ^ i.1 : OreExtension θ δ) * g) :
        OreModBinomial θ δ n α) = Submodule.Quotient.mk ((monomial i.1 (coef i)) * g) := by
      intro i
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      change coef i • ((X ^ i.1 : OreExtension θ δ) * g) = monomial i.1 (coef i) * g
      rw [smul_eq_C_mul, ← mul_assoc, C_mul_X_pow_eq_monomial]
    simp_rw [hsm] at hc'
    have hsum : (∑ i : Fin d, Submodule.Quotient.mk (monomial (σ := θ) (δ := δ) i.1 (coef i) * g)) =
        (Submodule.Quotient.mk ((∑ i : Fin d, monomial i.1 (coef i)) * g) :
          OreModBinomial θ δ n α) := by
      rw [Finset.sum_mul]
      clear hc hc' hsm
      induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.sum_cons, ih, Finset.sum_cons, Submodule.Quotient.mk_add]
    rw [hsum, Submodule.Quotient.mk_eq_zero] at hc'
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hc'
    let p : OreExtension θ δ := ∑ i : Fin d, monomial i.1 (coef i)
    by_contra hcj
    have hp_ne : p ≠ 0 := by
      intro hp0
      have h0 := congrArg (fun q ↦ coeff q (j : ℕ)) hp0
      simp only [p, finsetSum_coeff, coeff_zero, coeff_monomial] at h0
      rw [Finset.sum_eq_single j] at h0
      · simp only [↓reduceIte] at h0; exact hcj h0
      · intro b _ hb
        have hne : (b : ℕ) ≠ (j : ℕ) := fun h ↦ hb (Fin.ext h)
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hu_ne : u ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hu
      exact hg.mul_ne_zero hp_ne hu.symm
    have hdeg_lhs := hg.natDegree_mul hp_ne
    have hdeg_rhs := (monic_X_pow_sub_C' (k := k) (R := F) (θ := θ) (δ := δ)
      (NeZero.pos n) α).natDegree_mul hu_ne
    rw [natDegree_X_pow_sub_C' (NeZero.pos n)] at hdeg_rhs
    have hp_lt : p.natDegree < d := by
      have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le j.1) j.isLt
      refine lt_of_le_of_lt (natDegree_le_iff.mpr fun m hm ↦ ?_) (Nat.sub_lt hd_pos one_pos)
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (i : ℕ) ≠ m := by omega
      simp [coeff_monomial, hne]
    change u * (X ^ n - C α) = p * g at hu
    rw [← hu, hdeg_rhs] at hdeg_lhs
    omega
  refine ⟨hli, Submodule.eq_of_le_of_finrank_eq hspan_le ?_⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin,
    finrank_skewConstacyclicCodeOfGen hg hdvd]

end FieldTheory

end Papers.arxiv_2501_01708



