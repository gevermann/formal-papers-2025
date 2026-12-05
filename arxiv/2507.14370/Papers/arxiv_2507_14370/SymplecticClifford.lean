module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Andrew Connelly, Mason
   Lovejoy-Johnson, "Affine Equivalence in the Clifford Hierarchy", arXiv:2507.14370,
   https://arxiv.org/abs/2507.14370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14370.DiagonalProperties
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symplectic Pauli Space, Clifford Action, and Lagrangian Transitivity

This module formalizes:
- An unconditional proof of the **Beigi & Shor (2010)** theorem (cited at `main.tex:172` and
  Table 1): every $n$-qubit gate in $\mathcal{CH}_3$ is generalized semi-Clifford
  (`ch3_isGeneralizedSemiClifford`), proved via symplectic linear algebra over $\mathbb{F}_2$,
  existence of an invariant Lagrangian for commuting symplectic involutions, and Clifford
  transitivity on Lagrangian subspaces.
- Section 4 reduction lemmas (`main.tex:178–280`):
  - `Lemma \ref{Lem:easy1}` (L178): diagonal Clifford equivalence partitions diagonal gates in
    $\mathcal{CH}_k$,
  - `Lemma \ref{Lem:easy2}` (L182): conjugation by Clifford permutations preserves the diagonal
    equivalence relation, class sizes, and number of classes,
  - `Theorem` (L188) & `Corollary` (L196): Clifford equivalence of generalized semi-Clifford gates
    to arbitrary affine/diagonal-Clifford class representatives,
  - `Lemma \ref{piXd}` (L202): $\pi d \in \mathcal{CH}_3 \iff \forall \vec{X},\,
    \pi \vec{X} d \vec{X} d^{-1} \pi^{-1} \in \mathcal{CH}_2$,
  - `Lemma \ref{noC3}` (L271): diagonal gates in $\mathcal{CH}_3$ unsupported on targets of $\pi$
    may be ignored for $\mathcal{CH}_k$ ($k \ge 3$), plus the compiling counterexample at $k = 2$
    (`noC3_counterexample_k2`).
- Appendix B (`main.tex:755–800`): the monomial Clifford group $\mathcal{G}_C$, equivalence
  relations $\equiv_1, \equiv_{1.5}, \equiv_2$, strict inclusions, and proof that
  $P_1 \equiv_1 P_2 \iff P_1 \equiv_{1.5} P_2 \implies P_1 \equiv_2 P_2$.
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.BitString

/-! ### Symplectic Pauli Space and Clifford Symplectic Action -/

/-- Phase-space vector `(a, b) ∈ (Fin n → ZMod 2) × (Fin n → ZMod 2)` indexing `X^a Z^b`. -/
abbrev PauliVec (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- Standard symplectic form `ω((a₁, b₁), (a₂, b₂)) = a₁ · b₂ + b₁ · a₂` on `PauliVec n`. -/
def sympForm {n : ℕ} (v w : PauliVec n) : ZMod 2 :=
  v.1 ⬝ᵥ w.2 + v.2 ⬝ᵥ w.1

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide
private theorem zmod2_add_self (c : ZMod 2) : c + c = 0 := by revert c; decide

private theorem finrank_submodule_map_of_injective {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (f : V →ₗ[ZMod 2] W) (hf : Function.Injective f) (L : Submodule (ZMod 2) V) :
    Module.finrank (ZMod 2) (L.map f) = Module.finrank (ZMod 2) L := by
  have hrange : LinearMap.range (f.domRestrict L) = L.map f := by
    ext y; simp [Submodule.mem_map]
  rw [← hrange]
  exact (LinearEquiv.ofInjective (f.domRestrict L)
    (fun x y h => Subtype.ext (hf h))).finrank_eq.symm

theorem sympForm_self {n : ℕ} (v : PauliVec n) : sympForm v v = 0 := by
  simp only [sympForm, dotProduct_comm v.2 v.1]
  exact zmod2_add_self _

theorem sympForm_symm {n : ℕ} (v w : PauliVec n) : sympForm v w = sympForm w v := by
  simp only [sympForm, dotProduct_comm w.1 v.2, dotProduct_comm w.2 v.1, add_comm]

theorem sympForm_add_left {n : ℕ} (v₁ v₂ w : PauliVec n) :
    sympForm (v₁ + v₂) w = sympForm v₁ w + sympForm v₂ w := by
  simp only [sympForm, Prod.fst_add, Prod.snd_add, add_dotProduct]
  abel

theorem sympForm_add_right {n : ℕ} (v w₁ w₂ : PauliVec n) :
    sympForm v (w₁ + w₂) = sympForm v w₁ + sympForm v w₂ := by
  rw [sympForm_symm, sympForm_add_left, sympForm_symm w₁ v, sympForm_symm w₂ v]

theorem sympForm_smul_left {n : ℕ} (r : ZMod 2) (v w : PauliVec n) :
    sympForm (r • v) w = r * sympForm v w := by
  simp only [sympForm, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul, mul_add]

theorem sympForm_smul_right {n : ℕ} (r : ZMod 2) (v w : PauliVec n) :
    sympForm v (r • w) = r * sympForm v w := by
  rw [sympForm_symm, sympForm_smul_left, sympForm_symm]

/-- `sympForm` as a bilinear map `PauliVec n →ₗ[ZMod 2] PauliVec n →ₗ[ZMod 2] ZMod 2`. -/
def sympBilin (n : ℕ) : PauliVec n →ₗ[ZMod 2] PauliVec n →ₗ[ZMod 2] ZMod 2 where
  toFun v :=
    { toFun := fun w => sympForm v w
      map_add' := fun w₁ w₂ => sympForm_add_right v w₁ w₂
      map_smul' := fun r w => sympForm_smul_right r v w }
  map_add' v₁ v₂ := LinearMap.ext fun w => sympForm_add_left v₁ v₂ w
  map_smul' r v := LinearMap.ext fun w => sympForm_smul_left r v w

/-- Evaluation of `sympBilin n`. -/
theorem sympBilin_apply {n : ℕ} (v w : PauliVec n) : sympBilin n v w = sympForm v w := by
  rfl

theorem sympForm_nondegenerate {n : ℕ} {v : PauliVec n} (hv : v ≠ 0) :
    ∃ u : PauliVec n, sympForm v u = 1 := by
  by_cases h1 : v.1 ≠ 0
  · have hex : ∃ i : Fin n, v.1 i ≠ 0 := by
      by_contra hall; push Not at hall; exact h1 (funext hall)
    rcases hex with ⟨i, hi⟩
    have hvi : v.1 i = 1 := (zmod2_cases (v.1 i)).resolve_left hi
    refine ⟨(0, Pi.single i 1), ?_⟩
    simp only [sympForm, dotProduct_zero, add_zero]
    simp only [dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp [hvi]
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  · push Not at h1
    have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
    have hex : ∃ i : Fin n, v.2 i ≠ 0 := by
      by_contra hall; push Not at hall; exact h2 (funext hall)
    rcases hex with ⟨i, hi⟩
    have hvi : v.2 i = 1 := (zmod2_cases (v.2 i)).resolve_left hi
    refine ⟨(Pi.single i 1, 0), ?_⟩
    simp only [sympForm, dotProduct_zero, zero_add]
    simp only [dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp [hvi]
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Convert a phase-space vector `v : PauliVec n` to its Pauli string unitary `X^{v.1} Z^{v.2}`. -/
noncomputable def pauliVecUnitary {n : ℕ} (v : PauliVec n) : QubitUnitary n :=
  pauliStringUnitary (boolToZMod2Vec.symm v.1) (boolToZMod2Vec.symm v.2)

theorem pauliVecUnitary_eq {n : ℕ} (v : PauliVec n) :
    pauliVecUnitary v = pauliStringUnitary (boolToZMod2Vec.symm v.1) (boolToZMod2Vec.symm v.2) := by
  rfl

theorem pauliVecUnitary_mem_pauliGroup {n : ℕ} (v : PauliVec n) :
    pauliVecUnitary v ∈ pauliGroup n :=
  pauliStringUnitary_mem_pauliGroup _ _

private theorem dotProduct_bool_eq_bitEquiv {n : ℕ} (a b : Fin n → Bool) :
    (a ⬝ᵥ b) = bitEquiv (boolToZMod2Vec a ⬝ᵥ boolToZMod2Vec b) := by
  simp only [dotProduct]
  have hfold : ∀ s : Finset (Fin n),
      (∑ i ∈ s, a i * b i) = bitEquiv (∑ i ∈ s, boolToZMod2Vec a i * boolToZMod2Vec b i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, map_add, map_mul]
      simp [boolToZMod2Vec_apply]
  exact hfold Finset.univ

theorem pauliVecUnitary_mul {n : ℕ} (v w : PauliVec n) :
    pauliVecUnitary v * pauliVecUnitary w =
      pauliPhaseUnitary n (if bitEquiv (w.1 ⬝ᵥ v.2) then 2 else 0) * pauliVecUnitary (v + w) := by
  dsimp only [pauliVecUnitary]
  rw [pauliStringUnitary_mul]
  have hdot : (boolToZMod2Vec.symm w.1) ⬝ᵥ (boolToZMod2Vec.symm v.2) =
      bitEquiv (w.1 ⬝ᵥ v.2) := by
    rw [dotProduct_bool_eq_bitEquiv, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rw [hdot, ← map_add boolToZMod2Vec.symm, ← map_add boolToZMod2Vec.symm]
  rfl

theorem pauliVecUnitary_comm {n : ℕ} (v w : PauliVec n) :
    pauliVecUnitary v * pauliVecUnitary w =
      pauliPhaseUnitary n (if bitEquiv (sympForm v w) then 2 else 0) *
        (pauliVecUnitary w * pauliVecUnitary v) := by
  rw [pauliVecUnitary_mul v w, pauliVecUnitary_mul w v, add_comm w v, ← mul_assoc,
    pauliPhaseUnitary_mul]
  congr 2
  have hxor : bitEquiv (sympForm v w) =
      ((bitEquiv (v.1 ⬝ᵥ w.2)) ^^ (bitEquiv (v.2 ⬝ᵥ w.1))) := by
    rw [sympForm, map_add, bool_add_eq_xor]
  rw [hxor, dotProduct_comm w.1 v.2, dotProduct_comm v.1 w.2]
  cases bitEquiv (w.2 ⬝ᵥ v.1) <;> cases bitEquiv (v.2 ⬝ᵥ w.1) <;> decide

/-- Uniqueness of the canonical Pauli-group representation `i^r X^a Z^b`. -/
theorem pauliGroup_repr_unique {n : ℕ} {r₁ r₂ : ZMod 4} {a₁ a₂ b₁ b₂ : Fin n → Bool}
    (h : pauliPhaseUnitary n r₁ * pauliStringUnitary a₁ b₁ =
      pauliPhaseUnitary n r₂ * pauliStringUnitary a₂ b₂) :
    r₁ = r₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    have h0 := congr_arg (fun U : QubitUnitary n => U.1 0 a₁) h
    simp only [unitary_mul_val, pauliPhaseUnitary_val, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, pauliStringUnitary_val, Cslib.Quantum.pauliString_apply,
      zero_add, ↓reduceIte] at h0
    by_contra hne
    rw [ite_eq_right hne, mul_zero] at h0
    have h1 : Complex.I ^ r₁.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have h2 : (signVal (b₁ ⬝ᵥ a₁) : ℂ) ≠ 0 := by cases b₁ ⬝ᵥ a₁ <;> simp [signVal]
    exact mul_ne_zero h1 h2 h0
  subst ha
  have hentry : ∀ u : Fin n → Bool,
      Complex.I ^ r₁.val * (signVal (b₁ ⬝ᵥ u) : ℂ) =
        Complex.I ^ r₂.val * (signVal (b₂ ⬝ᵥ u) : ℂ) := by
    intro u
    have hu := congr_arg (fun U : QubitUnitary n => U.1 (u + a₁) u) h
    simp only [unitary_mul_val, pauliPhaseUnitary_val, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, pauliStringUnitary_val, Cslib.Quantum.pauliString_apply,
      Cslib.BitString.add_cancel_right, ↓reduceIte] at hu
    exact hu
  have hr_pow : Complex.I ^ r₁.val = Complex.I ^ r₂.val := by
    have h0 := hentry 0
    have hdot0 : ∀ c : Fin n → Bool, c ⬝ᵥ (0 : Fin n → Bool) = false := fun c => by
      simp only [dotProduct]; apply Finset.sum_eq_zero; intro j _; cases c j <;> rfl
    rw [hdot0 b₁, hdot0 b₂, signVal_false, Complex.ofReal_one, mul_one, mul_one] at h0
    exact h0
  have hr : r₁ = r₂ := by
    have hval : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    have hI0 : Complex.I ^ (0 : ZMod 4).val = 1 := by
      change Complex.I ^ 0 = 1; exact pow_zero _
    have hI1 : Complex.I ^ (1 : ZMod 4).val = Complex.I := by
      change Complex.I ^ 1 = Complex.I; exact pow_one _
    have hI2 : Complex.I ^ (2 : ZMod 4).val = -1 := by
      change Complex.I ^ 2 = -1; exact Complex.I_sq
    have hI3 : Complex.I ^ (3 : ZMod 4).val = -Complex.I := by
      change Complex.I ^ 3 = -Complex.I; rw [pow_succ, Complex.I_sq]; ring
    rcases hval r₁ with rfl | rfl | rfl | rfl <;>
      rcases hval r₂ with rfl | rfl | rfl | rfl <;>
      try rfl
    all_goals
      exfalso
      simp only [hI0, hI1, hI2, hI3] at hr_pow
      simp only [Complex.ext_iff, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im] at hr_pow
      norm_num at hr_pow
  subst hr
  refine ⟨rfl, rfl, ?_⟩
  ext i
  have hi := hentry (singleBit i)
  have hcancel := mul_left_cancel₀ (pow_ne_zero r₁.val Complex.I_ne_zero) hi
  have hreal := Complex.ofReal_injective hcancel
  have hdot_s : ∀ c : Fin n → Bool, c ⬝ᵥ singleBit i = c i := fun c => by
    simp only [dotProduct]
    rw [Finset.sum_eq_single i]
    · have hs : singleBit i i = true := by rw [← bitInd_singleton, bitInd_apply]; simp
      rw [hs, bool_mul_eq_and, Bool.and_true]
    · intro j _ hji
      have hs : singleBit i j = false := by rw [← bitInd_singleton, bitInd_apply]; simp [hji]
      rw [hs, bool_mul_eq_and, Bool.and_false]; rfl
    · intro h'; exact absurd (Finset.mem_univ i) h'
  rw [hdot_s b₁, hdot_s b₂] at hreal
  cases hb1 : b₁ i <;> cases hb2 : b₂ i <;>
    simp [hb1, hb2, signVal] at hreal ⊢ <;> norm_num at hreal

/-- Any unitary `V` that maps every `Z^b` to a diagonal matrix under conjugation is monomial:
`V = permUnitaryHom n σ * D` for a permutation `σ` and diagonal unitary `D`. -/
theorem exists_perm_mul_diag_of_conj_pauliZ_isDiagonal {n : ℕ} (V : QubitUnitary n)
    (hZ : ∀ b : Fin n → Bool, IsDiagonal (V * pauliZUnitary b * V⁻¹)) :
    ∃ (σ : Equiv.Perm (Fin n → Bool)) (D : QubitUnitary n),
      IsDiagonal D ∧ V = permUnitaryHom n σ * D := by
  have heig : ∀ (b y x : Fin n → Bool), V.1 y x ≠ 0 →
      diagEntry (V * pauliZUnitary b * V⁻¹) y = (signVal (b ⬝ᵥ x) : ℂ) := by
    intro b y x hne
    have heq : (V * pauliZUnitary b * V⁻¹) * V = V * pauliZUnitary b := by group
    have hentry := congr_arg (fun M : QubitUnitary n => M.1 y x) heq
    rw [unitary_mul_val, (hZ b).val_eq_diagonal, Matrix.diagonal_mul, unitary_mul_val,
      (pauliZUnitary_isDiagonal b).val_eq_diagonal, Matrix.mul_diagonal,
      diagEntry_pauliZUnitary] at hentry
    exact mul_right_cancel₀ hne (by simpa [mul_comm] using hentry)
  have huniq : ∀ y x₁ x₂ : Fin n → Bool, V.1 y x₁ ≠ 0 → V.1 y x₂ ≠ 0 → x₁ = x₂ := by
    intro y x₁ x₂ h1 h2
    ext i
    have h := (heig (singleBit i) y x₁ h1).symm.trans (heig (singleBit i) y x₂ h2)
    have hreal := Complex.ofReal_injective h
    have hdot_s : ∀ u : Fin n → Bool, singleBit i ⬝ᵥ u = u i := fun u => by
      simp only [dotProduct]
      rw [Finset.sum_eq_single i]
      · have hs : singleBit i i = true := by rw [← bitInd_singleton, bitInd_apply]; simp
        rw [hs, bool_mul_eq_and, Bool.true_and]
      · intro j _ hji
        have hs : singleBit i j = false := by rw [← bitInd_singleton, bitInd_apply]; simp [hji]
        rw [hs, bool_mul_eq_and, Bool.false_and]; rfl
      · intro h'; exact absurd (Finset.mem_univ i) h'
    rw [hdot_s x₁, hdot_s x₂] at hreal
    cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp [hx1, hx2, signVal] at hreal ⊢ <;>
      norm_num at hreal
  have hrow_ne : ∀ y : Fin n → Bool, ∃ x : Fin n → Bool, V.1 y x ≠ 0 := by
    intro y
    by_contra hall; push Not at hall
    have h1 : (V * V⁻¹).1 y y = 1 := by simp
    rw [unitary_mul_val, Matrix.mul_apply] at h1
    have hz : ∑ x : Fin n → Bool, V.1 y x * (V⁻¹).1 x y = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hall x, zero_mul]
    rw [hz] at h1; exact zero_ne_one h1
  let τ : (Fin n → Bool) → (Fin n → Bool) := fun y => (hrow_ne y).choose
  have hτ_ne : ∀ y, V.1 y (τ y) ≠ 0 := fun y => (hrow_ne y).choose_spec
  have hτ_surj : Function.Surjective τ := by
    intro x
    have hcol : ∃ y : Fin n → Bool, V.1 y x ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 : (V⁻¹ * V).1 x x = 1 := by simp
      rw [unitary_mul_val, Matrix.mul_apply] at h1
      have hz : ∑ y : Fin n → Bool, (V⁻¹).1 x y * V.1 y x = 0 :=
        Finset.sum_eq_zero fun y _ => by rw [hall y, mul_zero]
      rw [hz] at h1; exact zero_ne_one h1
    rcases hcol with ⟨y, hy⟩
    exact ⟨y, huniq y (τ y) x (hτ_ne y) hy⟩
  have hτ_bij : Function.Bijective τ := ⟨Finite.injective_iff_surjective.mpr hτ_surj, hτ_surj⟩
  let σ : Equiv.Perm (Fin n → Bool) := (Equiv.ofBijective τ hτ_bij).symm
  have hsupp : ∀ y x : Fin n → Bool, y ≠ σ x → V.1 y x = 0 := by
    intro y x hne
    by_contra hv
    have htx : τ y = x := huniq y (τ y) x (hτ_ne y) hv
    have hyx : y = σ x := by
      apply hτ_bij.1
      have hσ : τ (σ x) = x := (Equiv.ofBijective τ hτ_bij).apply_symm_apply x
      rw [htx, hσ]
    exact hne hyx
  have hunit : ∀ x : Fin n → Bool, star (V.1 (σ x) x) * V.1 (σ x) x = 1 := by
    intro x
    have h1 : (V⁻¹ * V).1 x x = 1 := by simp
    rw [unitary_mul_val, Matrix.mul_apply] at h1
    rw [Finset.sum_eq_single (σ x)] at h1
    · simpa [unitary_inv_val, Matrix.conjTranspose_apply] using h1
    · intro y _ hy; rw [hsupp y x hy, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  let D : QubitUnitary n := diagUnitary (fun x => V.1 (σ x) x) hunit
  refine ⟨σ, D, diagUnitary_isDiagonal _ _, ?_⟩
  apply Subtype.ext; ext y x
  rw [unitary_mul_val, permUnitaryHom_mul_apply, (diagUnitary_isDiagonal _ _).val_eq_diagonal,
    Matrix.diagonal_apply, diagEntry_diagUnitary]
  by_cases hyx : y = σ x
  · subst hyx; simp [Equiv.Perm.inv_def]
  · have hne : σ⁻¹ y ≠ x := fun h => hyx (by rw [← h]; simp [Equiv.Perm.inv_def])
    rw [ite_eq_right hne, hsupp y x hyx]

/-- Uniqueness of the permutation and diagonal factors in `permUnitaryHom n σ * D`. -/
theorem perm_mul_diag_eq_iff {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n → Bool)}
    {D₁ D₂ : QubitUnitary n} (hD₁ : IsDiagonal D₁) (hD₂ : IsDiagonal D₂) :
    permUnitaryHom n σ₁ * D₁ = permUnitaryHom n σ₂ * D₂ ↔ σ₁ = σ₂ ∧ D₁ = D₂ := by
  constructor
  · intro h
    have hσ : σ₁ = σ₂ := by
      apply Equiv.ext; intro x
      have hx := congr_arg (fun U : QubitUnitary n => U.1 (σ₁ x) x) h
      rw [unitary_mul_val, permUnitaryHom_mul_apply, unitary_mul_val, permUnitaryHom_mul_apply,
        hD₁.val_eq_diagonal, hD₂.val_eq_diagonal] at hx
      have h1 : σ₁⁻¹ (σ₁ x) = x := by simp [Equiv.Perm.inv_def]
      rw [h1, Matrix.diagonal_apply_eq] at hx
      by_contra hne
      have h2 : σ₂⁻¹ (σ₁ x) ≠ x := fun heq => hne (by
        have := congr_arg σ₂ heq; simpa [Equiv.Perm.inv_def] using this)
      rw [Matrix.diagonal_apply_ne _ h2] at hx
      exact hD₁.diagEntry_ne_zero x hx
    subst hσ
    exact ⟨rfl, mul_left_cancel h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Symplectic action of a Clifford gate `C ∈ cliffordGroup n` on `PauliVec n`. -/
noncomputable def cliffordSympFun {n : ℕ} {C : QubitUnitary n} (hC : C ∈ cliffordGroup n)
    (v : PauliVec n) : PauliVec n :=
  let h := (mem_pauliGroup_iff _).mp
    ((mem_cliffordGroup_iff_forall_pauli C).mp hC (pauliVecUnitary v)
      (pauliVecUnitary_mem_pauliGroup v))
  (boolToZMod2Vec h.choose_spec.choose, boolToZMod2Vec h.choose_spec.choose_spec.choose)

theorem cliffordSympFun_spec {n : ℕ} {C : QubitUnitary n} (hC : C ∈ cliffordGroup n)
    (v : PauliVec n) :
    ∃ r : ZMod 4,
      C * pauliVecUnitary v * C⁻¹ =
        pauliPhaseUnitary n r * pauliVecUnitary (cliffordSympFun hC v) := by
  have h := (mem_pauliGroup_iff _).mp
    ((mem_cliffordGroup_iff_forall_pauli C).mp hC (pauliVecUnitary v)
      (pauliVecUnitary_mem_pauliGroup v))
  refine ⟨h.choose, ?_⟩
  simpa [cliffordSympFun, pauliVecUnitary] using h.choose_spec.choose_spec.choose_spec

theorem cliffordSympFun_eq_of_conj {n : ℕ} {C : QubitUnitary n} (hC : C ∈ cliffordGroup n)
    {v w : PauliVec n} {r : ZMod 4}
    (heq : C * pauliVecUnitary v * C⁻¹ = pauliPhaseUnitary n r * pauliVecUnitary w) :
    cliffordSympFun hC v = w := by
  rcases cliffordSympFun_spec hC v with ⟨r', hr'⟩
  have hboth := hr'.symm.trans heq
  rcases pauliGroup_repr_unique hboth with ⟨_, ha, hb⟩
  exact Prod.ext (boolToZMod2Vec.symm.injective ha) (boolToZMod2Vec.symm.injective hb)

/-- Symplectic linear automorphism of `PauliVec n` induced by `C ∈ cliffordGroup n`. -/
noncomputable def cliffordSymp {n : ℕ} {C : QubitUnitary n} (hC : C ∈ cliffordGroup n) :
    PauliVec n →ₗ[ZMod 2] PauliVec n where
  toFun := cliffordSympFun hC
  map_add' v w := by
    rcases cliffordSympFun_spec hC v with ⟨r₁, hr₁⟩
    rcases cliffordSympFun_spec hC w with ⟨r₂, hr₂⟩
    let φ : ZMod 4 := if bitEquiv (w.1 ⬝ᵥ v.2) then 2 else 0
    have hmul : C * pauliVecUnitary (v + w) * C⁻¹ =
        pauliPhaseUnitary n (φ + r₁ + r₂ +
          (if bitEquiv ((cliffordSympFun hC w).1 ⬝ᵥ (cliffordSympFun hC v).2) then 2 else 0)) *
          pauliVecUnitary (cliffordSympFun hC v + cliffordSympFun hC w) := by
      have hvw : pauliVecUnitary (v + w) =
          pauliPhaseUnitary n φ * (pauliVecUnitary v * pauliVecUnitary w) := by
        rw [pauliVecUnitary_mul v w, ← mul_assoc, pauliPhaseUnitary_mul]
        have hz : φ + φ = 0 := by
          dsimp only [φ]; cases bitEquiv (w.1 ⬝ᵥ v.2) <;> decide
        rw [hz, pauliPhaseUnitary_zero, one_mul]
      rw [hvw]
      have hc : C * (pauliPhaseUnitary n φ * (pauliVecUnitary v * pauliVecUnitary w)) * C⁻¹ =
          pauliPhaseUnitary n φ *
            ((C * pauliVecUnitary v * C⁻¹) * (C * pauliVecUnitary w * C⁻¹)) := by
        calc C * (pauliPhaseUnitary n φ * (pauliVecUnitary v * pauliVecUnitary w)) * C⁻¹
            = (C * pauliPhaseUnitary n φ) * (pauliVecUnitary v * pauliVecUnitary w) * C⁻¹ := by
                group
          _ = (pauliPhaseUnitary n φ * C) * (pauliVecUnitary v * pauliVecUnitary w) * C⁻¹ := by
                rw [pauliPhaseUnitary_mul_comm]
          _ = _ := by group
      rw [hc, hr₁, hr₂]
      calc pauliPhaseUnitary n φ *
            ((pauliPhaseUnitary n r₁ * pauliVecUnitary (cliffordSympFun hC v)) *
              (pauliPhaseUnitary n r₂ * pauliVecUnitary (cliffordSympFun hC w)))
          = pauliPhaseUnitary n φ * pauliPhaseUnitary n r₁ *
              ((pauliVecUnitary (cliffordSympFun hC v) * pauliPhaseUnitary n r₂) *
                pauliVecUnitary (cliffordSympFun hC w)) := by group
        _ = pauliPhaseUnitary n φ * pauliPhaseUnitary n r₁ *
              ((pauliPhaseUnitary n r₂ * pauliVecUnitary (cliffordSympFun hC v)) *
                pauliVecUnitary (cliffordSympFun hC w)) := by
              rw [← pauliPhaseUnitary_mul_comm (r := r₂)]
        _ = pauliPhaseUnitary n φ * pauliPhaseUnitary n r₁ * pauliPhaseUnitary n r₂ *
              (pauliVecUnitary (cliffordSympFun hC v) *
                pauliVecUnitary (cliffordSympFun hC w)) := by
              group
        _ = _ := by
              rw [pauliVecUnitary_mul, ← mul_assoc, pauliPhaseUnitary_mul, pauliPhaseUnitary_mul,
                pauliPhaseUnitary_mul]
    exact cliffordSympFun_eq_of_conj hC hmul
  map_smul' r v := by
    rcases zmod2_cases r with rfl | rfl
    · simp only [zero_smul, RingHom.id_apply]
      apply cliffordSympFun_eq_of_conj hC (r := 0)
      have h0 : pauliVecUnitary (0 : PauliVec n) = 1 := by
        simp [pauliVecUnitary, pauliStringUnitary_eq_mul, pauliXUnitary_zero, pauliZUnitary_zero]
      rw [h0, pauliPhaseUnitary_zero, one_mul, mul_one, mul_inv_cancel]
    · simp

theorem cliffordSymp_apply {n : ℕ} {C : QubitUnitary n} (hC : C ∈ cliffordGroup n)
    (v : PauliVec n) : cliffordSymp hC v = cliffordSympFun hC v := by
  rfl

theorem cliffordSymp_congr {n : ℕ} {A B : QubitUnitary n}
    (hA : A ∈ cliffordGroup n) (hB : B ∈ cliffordGroup n) (hAB : A = B) (v : PauliVec n) :
    cliffordSymp hA v = cliffordSymp hB v := by
  subst hAB; rfl

theorem cliffordSymp_mul {n : ℕ} {C₁ C₂ : QubitUnitary n}
    (h₁ : C₁ ∈ cliffordGroup n) (h₂ : C₂ ∈ cliffordGroup n) (v : PauliVec n) :
    cliffordSymp ((cliffordGroup n).mul_mem h₁ h₂) v =
      cliffordSymp h₁ (cliffordSymp h₂ v) := by
  rcases cliffordSympFun_spec h₂ v with ⟨r₂, hr₂⟩
  rcases cliffordSympFun_spec h₁ (cliffordSympFun h₂ v) with ⟨r₁, hr₁⟩
  apply cliffordSympFun_eq_of_conj ((cliffordGroup n).mul_mem h₁ h₂) (r := r₂ + r₁)
  calc (C₁ * C₂) * pauliVecUnitary v * (C₁ * C₂)⁻¹
      = C₁ * (C₂ * pauliVecUnitary v * C₂⁻¹) * C₁⁻¹ := by group
    _ = C₁ * (pauliPhaseUnitary n r₂ * pauliVecUnitary (cliffordSympFun h₂ v)) * C₁⁻¹ := by
          rw [hr₂]
    _ = (C₁ * pauliPhaseUnitary n r₂) * pauliVecUnitary (cliffordSympFun h₂ v) * C₁⁻¹ := by group
    _ = (pauliPhaseUnitary n r₂ * C₁) * pauliVecUnitary (cliffordSympFun h₂ v) * C₁⁻¹ := by
          rw [pauliPhaseUnitary_mul_comm]
    _ = pauliPhaseUnitary n r₂ * (C₁ * pauliVecUnitary (cliffordSympFun h₂ v) * C₁⁻¹) := by group
    _ = pauliPhaseUnitary n r₂ * (pauliPhaseUnitary n r₁ *
          pauliVecUnitary (cliffordSympFun h₁ (cliffordSympFun h₂ v))) := by rw [hr₁]
    _ = _ := by rw [← mul_assoc, pauliPhaseUnitary_mul]; rfl

theorem cliffordSymp_one {n : ℕ} (v : PauliVec n) :
    cliffordSymp (cliffordGroup n).one_mem v = v := by
  apply cliffordSympFun_eq_of_conj (cliffordGroup n).one_mem (r := 0)
  simp [pauliPhaseUnitary_zero]

theorem cliffordSymp_injective {n : ℕ} {C : QubitUnitary n} (hC : C ∈ cliffordGroup n) :
    Function.Injective (cliffordSymp hC) := by
  intro x y hxy
  have h := congr_arg (cliffordSymp ((cliffordGroup n).inv_mem hC)) hxy
  rw [← cliffordSymp_mul, ← cliffordSymp_mul,
    cliffordSymp_congr _ (cliffordGroup n).one_mem (inv_mul_cancel C) x,
    cliffordSymp_congr _ (cliffordGroup n).one_mem (inv_mul_cancel C) y,
    cliffordSymp_one, cliffordSymp_one] at h
  exact h

theorem cliffordSymp_pauli {n : ℕ} {P : QubitUnitary n} (hP : P ∈ pauliGroup n) (v : PauliVec n) :
    cliffordSymp (pauliGroup_le_cliffordGroup n hP) v = v := by
  rcases (mem_pauliGroup_iff P).mp hP with ⟨r, a, b, rfl⟩
  let u : PauliVec n := (boolToZMod2Vec a, boolToZMod2Vec b)
  have hPu : pauliStringUnitary a b = pauliVecUnitary u := by simp [pauliVecUnitary, u]
  apply cliffordSympFun_eq_of_conj (pauliGroup_le_cliffordGroup n hP)
    (r := if bitEquiv (sympForm u v) then 2 else 0)
  rw [hPu]
  have h1 : (pauliPhaseUnitary n r * pauliVecUnitary u) * pauliVecUnitary v *
      (pauliPhaseUnitary n r * pauliVecUnitary u)⁻¹ =
      pauliVecUnitary u * pauliVecUnitary v * (pauliVecUnitary u)⁻¹ := by
    calc (pauliPhaseUnitary n r * pauliVecUnitary u) * pauliVecUnitary v *
          (pauliPhaseUnitary n r * pauliVecUnitary u)⁻¹
        = pauliPhaseUnitary n r * (pauliVecUnitary u * pauliVecUnitary v *
            (pauliVecUnitary u)⁻¹) * (pauliPhaseUnitary n r)⁻¹ := by group
      _ = (pauliVecUnitary u * pauliVecUnitary v * (pauliVecUnitary u)⁻¹) *
            (pauliPhaseUnitary n r * (pauliPhaseUnitary n r)⁻¹) := by
              rw [pauliPhaseUnitary_mul_comm]; group
      _ = _ := by rw [mul_inv_cancel, mul_one]
  rw [h1, pauliVecUnitary_comm u v]
  group

theorem cliffordSymp_sympForm {n : ℕ} {C : QubitUnitary n} (hC : C ∈ cliffordGroup n)
    (v w : PauliVec n) :
    sympForm (cliffordSymp hC v) (cliffordSymp hC w) = sympForm v w := by
  rcases cliffordSympFun_spec hC v with ⟨r₁, hr₁⟩
  rcases cliffordSympFun_spec hC w with ⟨r₂, hr₂⟩
  let φ : ZMod 4 := if bitEquiv (sympForm v w) then 2 else 0
  let ψ : ZMod 4 := if bitEquiv (sympForm (cliffordSymp hC v) (cliffordSymp hC w)) then 2 else 0
  have hconj : C * (pauliVecUnitary v * pauliVecUnitary w) * C⁻¹ =
      pauliPhaseUnitary n φ * (C * (pauliVecUnitary w * pauliVecUnitary v) * C⁻¹) := by
    rw [pauliVecUnitary_comm v w]
    calc C * (pauliPhaseUnitary n φ * (pauliVecUnitary w * pauliVecUnitary v)) * C⁻¹
        = (C * pauliPhaseUnitary n φ) * (pauliVecUnitary w * pauliVecUnitary v) * C⁻¹ := by group
      _ = (pauliPhaseUnitary n φ * C) * (pauliVecUnitary w * pauliVecUnitary v) * C⁻¹ := by
            rw [pauliPhaseUnitary_mul_comm]
      _ = _ := by group
  have hL : C * (pauliVecUnitary v * pauliVecUnitary w) * C⁻¹ =
      pauliPhaseUnitary n (r₁ + r₂) *
        (pauliVecUnitary (cliffordSymp hC v) * pauliVecUnitary (cliffordSymp hC w)) := by
    calc C * (pauliVecUnitary v * pauliVecUnitary w) * C⁻¹
        = (C * pauliVecUnitary v * C⁻¹) * (C * pauliVecUnitary w * C⁻¹) := by group
      _ = (pauliPhaseUnitary n r₁ * pauliVecUnitary (cliffordSympFun hC v)) *
            (pauliPhaseUnitary n r₂ * pauliVecUnitary (cliffordSympFun hC w)) := by rw [hr₁, hr₂]
      _ = pauliPhaseUnitary n r₁ * (pauliVecUnitary (cliffordSympFun hC v) *
            pauliPhaseUnitary n r₂) * pauliVecUnitary (cliffordSympFun hC w) := by group
      _ = pauliPhaseUnitary n r₁ * (pauliPhaseUnitary n r₂ *
            pauliVecUnitary (cliffordSympFun hC v)) * pauliVecUnitary (cliffordSympFun hC w) := by
              rw [← pauliPhaseUnitary_mul_comm]
      _ = _ := by rw [← mul_assoc, ← mul_assoc, pauliPhaseUnitary_mul]; rfl
  have hR : C * (pauliVecUnitary w * pauliVecUnitary v) * C⁻¹ =
      pauliPhaseUnitary n (r₁ + r₂) *
        (pauliVecUnitary (cliffordSymp hC w) * pauliVecUnitary (cliffordSymp hC v)) := by
    calc C * (pauliVecUnitary w * pauliVecUnitary v) * C⁻¹
        = (C * pauliVecUnitary w * C⁻¹) * (C * pauliVecUnitary v * C⁻¹) := by group
      _ = (pauliPhaseUnitary n r₂ * pauliVecUnitary (cliffordSympFun hC w)) *
            (pauliPhaseUnitary n r₁ * pauliVecUnitary (cliffordSympFun hC v)) := by rw [hr₁, hr₂]
      _ = pauliPhaseUnitary n r₂ * (pauliVecUnitary (cliffordSympFun hC w) *
            pauliPhaseUnitary n r₁) * pauliVecUnitary (cliffordSympFun hC v) := by group
      _ = pauliPhaseUnitary n r₂ * (pauliPhaseUnitary n r₁ *
            pauliVecUnitary (cliffordSympFun hC w)) * pauliVecUnitary (cliffordSympFun hC v) := by
              rw [← pauliPhaseUnitary_mul_comm]
      _ = _ := by rw [← mul_assoc, ← mul_assoc, pauliPhaseUnitary_mul, add_comm r₂ r₁]; rfl
  rw [hL, hR, pauliVecUnitary_comm (cliffordSymp hC v) (cliffordSymp hC w)] at hconj
  have hph : pauliPhaseUnitary n ψ = pauliPhaseUnitary n φ := by
    let tail : QubitUnitary n :=
      pauliVecUnitary (cliffordSymp hC w) * pauliVecUnitary (cliffordSymp hC v)
    have hmul' : pauliPhaseUnitary n ψ * (pauliPhaseUnitary n (r₁ + r₂) * tail) =
        pauliPhaseUnitary n φ * (pauliPhaseUnitary n (r₁ + r₂) * tail) := by
      calc pauliPhaseUnitary n ψ * (pauliPhaseUnitary n (r₁ + r₂) * tail)
          = (pauliPhaseUnitary n ψ * pauliPhaseUnitary n (r₁ + r₂)) * tail := by group
        _ = (pauliPhaseUnitary n (r₁ + r₂) * pauliPhaseUnitary n ψ) * tail := by
              rw [pauliPhaseUnitary_mul_comm]
        _ = pauliPhaseUnitary n (r₁ + r₂) * (pauliPhaseUnitary n ψ * tail) := by group
        _ = _ := hconj
    exact mul_right_cancel hmul'
  have h1 := congr_arg (fun U : QubitUnitary n => diagEntry U 0) hph
  simp only [diagEntry_pauliPhaseUnitary] at h1
  have hI2 : Complex.I ^ (2 : ZMod 4).val = -1 := by change Complex.I ^ 2 = -1; exact Complex.I_sq
  apply bitEquiv.injective
  dsimp only [ψ, φ] at h1
  cases hc1 : bitEquiv (sympForm (cliffordSymp hC v) (cliffordSymp hC w)) <;>
    cases hc2 : bitEquiv (sympForm v w) <;>
    simp only [hc1, hc2, hI2, ZMod.val_zero, pow_zero, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] at h1 ⊢
  · exfalso
    simp only [Complex.ext_iff, Complex.one_re, Complex.neg_re] at h1
    norm_num at h1
  · exfalso
    simp only [Complex.ext_iff, Complex.one_re, Complex.neg_re] at h1
    norm_num at h1

/-! ### Invariant Lagrangian Theorem for Commuting Symplectic Involutions over `ZMod 2` -/

/-- Any finite family of commuting linear involutions on a nonzero `ZMod 2`-vector space has a
nonzero common fixed point. -/
private theorem exists_nonzero_fixed_commuting_involutions :
    ∀ {r : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
      (T : Fin r → (V →ₗ[ZMod 2] V)),
      (∀ i, (T i).comp (T i) = LinearMap.id) →
      (∀ i j, (T i).comp (T j) = (T j).comp (T i)) →
      (∃ v : V, v ≠ 0) →
      ∃ v : V, v ≠ 0 ∧ ∀ i, T i v = v := by
  intro r
  induction r with
  | zero =>
    intro V _ _ _ _ _ ⟨v, hv⟩
    exact ⟨v, hv, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro V _ _ T hinv hcomm ⟨w, hw⟩
    let W₁ : Submodule (ZMod 2) V := LinearMap.ker (T 0 - LinearMap.id)
    have hW₁_ne : ∃ u : W₁, u ≠ 0 := by
      by_cases hfix : T 0 w = w
      · refine ⟨⟨w, ?_⟩, fun h => hw (congr_arg Subtype.val h)⟩
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hfix, sub_self]
      · have hu_ne : w + T 0 w ≠ 0 := by
          intro h0
          apply hfix
          have hself : ∀ x : V, x + x = 0 := fun x => by
            calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
              _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
              _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
          calc T 0 w = w + (w + T 0 w) := by rw [← add_assoc, hself, zero_add]
            _ = w := by rw [h0, add_zero]
        have hu_mem : w + T 0 w ∈ W₁ := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_add]
          have hT2 : T 0 (T 0 w) = w := LinearMap.congr_fun (hinv 0) w
          rw [hT2, add_comm, sub_self]
        exact ⟨⟨w + T 0 w, hu_mem⟩, fun h => hu_ne (congr_arg Subtype.val h)⟩
    have hpres : ∀ (i : Fin r) (u : W₁), T i.succ u.1 ∈ W₁ := by
      intro i u
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
      have hc : T 0 (T i.succ u.1) = T i.succ (T 0 u.1) := LinearMap.congr_fun (hcomm 0 i.succ) u.1
      have hu0 : T 0 u.1 = u.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp u.2)
      rw [hc, hu0, sub_self]
    let T' : Fin r → (W₁ →ₗ[ZMod 2] W₁) := fun i =>
      LinearMap.codRestrict W₁ ((T i.succ).comp W₁.subtype) (hpres i)
    have hinv' : ∀ i, (T' i).comp (T' i) = LinearMap.id := fun i => by
      ext u; exact LinearMap.congr_fun (hinv i.succ) u.1
    have hcomm' : ∀ i j, (T' i).comp (T' j) = (T' j).comp (T' i) := fun i j => by
      ext u; exact LinearMap.congr_fun (hcomm i.succ j.succ) u.1
    rcases ih T' hinv' hcomm' hW₁_ne with ⟨u, hu_ne, hfix⟩
    refine ⟨u.1, fun h => hu_ne (Subtype.ext h), fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · exact sub_eq_zero.mp (LinearMap.mem_ker.mp u.2)
    · intro j; exact congr_arg Subtype.val (hfix j)

/-- Any finite family of commuting symplectic involutions on a `2m`-dimensional symplectic
`ZMod 2`-vector space stabilizes a Lagrangian subspace (isotropic of dimension `m`). -/
theorem exists_invariant_lagrangian :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (ω : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      Module.finrank (ZMod 2) V = 2 * m →
      (∀ v : V, ω v v = 0) →
      (∀ v : V, v ≠ 0 → ∃ u : V, ω v u = 1) →
      ∀ {r : ℕ} (T : Fin r → (V →ₗ[ZMod 2] V)),
        (∀ i, (T i).comp (T i) = LinearMap.id) →
        (∀ i j, (T i).comp (T j) = (T j).comp (T i)) →
        (∀ i v w, ω (T i v) (T i w) = ω v w) →
        ∃ L : Submodule (ZMod 2) V,
          Module.finrank (ZMod 2) L = m ∧
          (∀ x ∈ L, ∀ y ∈ L, ω x y = 0) ∧
          (∀ i, ∀ x ∈ L, T i x ∈ L) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ ω _ _ _ r T _ _ _
    refine ⟨⊥, finrank_bot _ _, ?_, ?_⟩
    · intro x hx y _
      have hx0 : x = 0 := hx
      rw [hx0, map_zero, LinearMap.zero_apply]
    · intro i x hx
      have hx0 : x = 0 := hx
      rw [hx0, map_zero]
      exact Submodule.zero_mem _
  | succ m ih =>
    intro V _ _ _ ω hdim halt hnd r T hinv hcomm hsymp
    have hsymm : ∀ v w : V, ω v w = ω w v := fun v w => by
      have h := halt (v + w)
      simp only [map_add, LinearMap.add_apply, halt v, halt w, zero_add, add_zero] at h
      calc ω v w = ω v w + (ω w v + ω w v) := by rw [zmod2_add_self, add_zero]
        _ = (ω w v + ω v w) + ω w v := by abel
        _ = ω w v := by rw [h, zero_add]
    have hV_ne : ∃ v : V, v ≠ 0 := by
      have hpos : 0 < Module.finrank (ZMod 2) V := by omega
      have hnt : (⊤ : Submodule (ZMod 2) V) ≠ ⊥ := by
        intro h; rw [← finrank_top (ZMod 2) V, h, finrank_bot] at hpos; omega
      rcases (Submodule.ne_bot_iff _).mp hnt with ⟨v, _, hv⟩
      exact ⟨v, hv⟩
    rcases exists_nonzero_fixed_commuting_involutions T hinv hcomm hV_ne with ⟨v₀, hv₀_ne, hv₀_fix⟩
    rcases hnd v₀ hv₀_ne with ⟨u₀, hu₀⟩
    let W : Submodule (ZMod 2) V := LinearMap.ker (ω v₀) ⊓ LinearMap.ker (ω u₀)
    have hvu_disj : ∀ a b : ZMod 2, a • v₀ + b • u₀ ∈ W → a = 0 ∧ b = 0 := by
      intro a b hmem
      have h1 : ω v₀ (a • v₀ + b • u₀) = 0 := LinearMap.mem_ker.mp hmem.1
      have h2 : ω u₀ (a • v₀ + b • u₀) = 0 := LinearMap.mem_ker.mp hmem.2
      simp only [map_add, map_smul, smul_eq_mul, halt v₀, halt u₀, hu₀, hsymm u₀ v₀,
        mul_zero, mul_one, zero_add, add_zero] at h1 h2
      exact ⟨h2, h1⟩
    let H : Submodule (ZMod 2) V := Submodule.span (ZMod 2) ({v₀, u₀} : Set V)
    have hdecomp : ∀ x : V, x = ω u₀ x • v₀ + ω v₀ x • u₀ +
        (x + ω u₀ x • v₀ + ω v₀ x • u₀) ∧ (x + ω u₀ x • v₀ + ω v₀ x • u₀) ∈ W := by
      intro x
      have hselfV : ∀ z : V, z + z = 0 := fun z => by
        calc z + z = ((1 : ZMod 2) + 1) • z := by rw [add_smul, one_smul]
          _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
      refine ⟨?_, Submodule.mem_inf.mpr ⟨?_, ?_⟩⟩
      · calc x = x + (ω u₀ x • v₀ + ω u₀ x • v₀) + (ω v₀ x • u₀ + ω v₀ x • u₀) := by
              rw [hselfV, hselfV, add_zero, add_zero]
          _ = _ := by abel
      · rw [LinearMap.mem_ker, map_add, map_add, map_smul, map_smul, halt v₀, hu₀]
        simp only [smul_eq_mul, mul_zero, mul_one, add_zero]
        exact zmod2_add_self _
      · rw [LinearMap.mem_ker, map_add, map_add, map_smul, map_smul, hsymm u₀ v₀, hu₀, halt u₀]
        simp only [smul_eq_mul, mul_zero, mul_one, add_zero]
        exact zmod2_add_self _
    have hcompl : IsCompl H W := by
      rw [isCompl_iff]
      constructor
      · rw [disjoint_iff, eq_bot_iff]
        intro x ⟨hxH, hxW⟩
        have hxsp : ∀ z ∈ H, ∃ a b : ZMod 2, z = a • v₀ + b • u₀ := by
          intro z hz
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro z (rfl | rfl)
            · exact ⟨1, 0, by simp⟩
            · exact ⟨0, 1, by simp⟩
          · exact ⟨0, 0, by simp⟩
          · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
            exact ⟨a₁ + a₂, b₁ + b₂, by simp [add_smul]; abel⟩
          · rintro c _ _ ⟨a, b, rfl⟩
            exact ⟨c * a, c * b, by simp [smul_add, mul_smul]⟩
        rcases hxsp x hxH with ⟨a, b, rfl⟩
        rcases hvu_disj a b hxW with ⟨rfl, rfl⟩
        simp
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        rcases hdecomp x with ⟨hxeq, hwmem⟩
        rw [hxeq]
        exact Submodule.add_mem_sup
          (H.add_mem (H.smul_mem _ (Submodule.subset_span (Set.mem_insert v₀ _)))
            (H.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem v₀ rfl))))
          hwmem
    have hH_dim : Module.finrank (ZMod 2) H = 2 := by
      let φ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] H :=
        { toFun := fun c => ⟨c 0 • v₀ + c 1 • u₀, H.add_mem
            (H.smul_mem _ (Submodule.subset_span (Set.mem_insert v₀ _)))
            (H.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem v₀ rfl)))⟩
          map_add' := fun c d => Subtype.ext (by simp [add_smul]; abel)
          map_smul' := fun s c => Subtype.ext (by simp [smul_add, mul_smul]) }
      have hbij : Function.Bijective φ := by
        refine ⟨fun c d h => ?_, fun ⟨z, hz⟩ => ?_⟩
        · have hsub : (c 0 - d 0) • v₀ + (c 1 - d 1) • u₀ = 0 := by
            have hv := congr_arg Subtype.val h
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hv
            rw [sub_smul, sub_smul]
            calc c 0 • v₀ - d 0 • v₀ + (c 1 • u₀ - d 1 • u₀)
                = (c 0 • v₀ + c 1 • u₀) - (d 0 • v₀ + d 1 • u₀) := by abel
              _ = 0 := sub_eq_zero.mpr hv
          have h0 := hvu_disj (c 0 - d 0) (c 1 - d 1) (hsub ▸ W.zero_mem)
          ext i; fin_cases i
          · exact sub_eq_zero.mp h0.1
          · exact sub_eq_zero.mp h0.2
        · have hsp : ∀ z ∈ H, ∃ c : Fin 2 → ZMod 2, c 0 • v₀ + c 1 • u₀ = z := by
            intro z hz
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
            · rintro z (rfl | rfl)
              · exact ⟨![1, 0], by simp⟩
              · exact ⟨![0, 1], by simp⟩
            · exact ⟨0, by simp⟩
            · rintro _ _ _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c + d, by simp [add_smul]; abel⟩
            · rintro s _ _ ⟨c, rfl⟩; exact ⟨s • c, by simp [smul_add, mul_smul]⟩
          rcases hsp z hz with ⟨c, hc⟩; exact ⟨c, Subtype.ext hc⟩
      have he := (LinearEquiv.ofBijective φ hbij).finrank_eq
      rw [← he]; simp
    have hW_dim : Module.finrank (ZMod 2) W = 2 * m := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
      omega
    let ωW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => (ω x.1).comp W.subtype
        map_add' := fun x y => by ext z; simp
        map_smul' := fun s x => by ext z; simp }
    have hndW : ∀ w : W, w ≠ 0 → ∃ y : W, ωW w y = 1 := by
      intro w hw
      have hw_ne : w.1 ≠ 0 := fun h => hw (Subtype.ext h)
      rcases hnd w.1 hw_ne with ⟨x, hx⟩
      rcases hdecomp x with ⟨hxeq, hyW⟩
      refine ⟨⟨x + ω u₀ x • v₀ + ω v₀ x • u₀, hyW⟩, ?_⟩
      change ω w.1 (x + ω u₀ x • v₀ + ω v₀ x • u₀) = 1
      have hwv : ω w.1 v₀ = 0 := by rw [hsymm]; exact LinearMap.mem_ker.mp w.2.1
      have hwu : ω w.1 u₀ = 0 := by rw [hsymm]; exact LinearMap.mem_ker.mp w.2.2
      simp only [map_add, map_smul, smul_eq_mul, hwv, hwu, mul_zero, add_zero]
      exact hx
    -- Projected commuting symplectic involutions on `W`: `σ_i(w) = T_i(w) + ω(u₀, T_i(w)) • v₀`
    have hσ_mem : ∀ (i : Fin r) (w : W), T i w.1 + ω u₀ (T i w.1) • v₀ ∈ W := by
      intro i w
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [LinearMap.mem_ker, map_add, map_smul, halt v₀, smul_zero, add_zero, ← hv₀_fix i,
          hsymp i, LinearMap.mem_ker.mp w.2.1]
      · rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, hsymm u₀ v₀, hu₀, mul_one]
        exact zmod2_add_self _
    let σ : Fin r → (W →ₗ[ZMod 2] W) := fun i =>
      { toFun := fun w => ⟨T i w.1 + ω u₀ (T i w.1) • v₀, hσ_mem i w⟩
        map_add' := fun x y => Subtype.ext (by simp [add_smul]; abel)
        map_smul' := fun s x => Subtype.ext (by simp [smul_add, mul_smul]) }
    have hσ_comp : ∀ (i j : Fin r) (w : W),
        (σ i (σ j w)).1 = T i (T j w.1) + ω u₀ (T i (T j w.1)) • v₀ := by
      intro i j w
      change T i (T j w.1 + ω u₀ (T j w.1) • v₀) +
        ω u₀ (T i (T j w.1 + ω u₀ (T j w.1) • v₀)) • v₀ = _
      simp only [map_add, map_smul, hv₀_fix i, smul_eq_mul, hsymm u₀ v₀, hu₀, mul_one, add_smul]
      have hselfV : ∀ z : V, z + z = 0 := fun z => by
        calc z + z = ((1 : ZMod 2) + 1) • z := by rw [add_smul, one_smul]
          _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
      calc T i (T j w.1) + ω u₀ (T j w.1) • v₀ +
            (ω u₀ (T i (T j w.1)) • v₀ + ω u₀ (T j w.1) • v₀)
          = T i (T j w.1) + ω u₀ (T i (T j w.1)) • v₀ +
            (ω u₀ (T j w.1) • v₀ + ω u₀ (T j w.1) • v₀) := by abel
        _ = _ := by rw [hselfV, add_zero]
    have hσ_inv : ∀ i, (σ i).comp (σ i) = LinearMap.id := fun i => by
      ext w
      change (σ i (σ i w)).1 = w.1
      have hTi : T i (T i w.1) = w.1 := LinearMap.congr_fun (hinv i) w.1
      rw [hσ_comp i i w, hTi, LinearMap.mem_ker.mp w.2.2, zero_smul, add_zero]
    have hσ_comm : ∀ i j, (σ i).comp (σ j) = (σ j).comp (σ i) := fun i j => by
      ext w
      change (σ i (σ j w)).1 = (σ j (σ i w)).1
      have hTij : T i (T j w.1) = T j (T i w.1) := LinearMap.congr_fun (hcomm i j) w.1
      rw [hσ_comp i j w, hσ_comp j i w, hTij]
    have hσ_symp : ∀ i x y, ωW (σ i x) (σ i y) = ωW x y := fun i x y => by
      change ω (T i x.1 + ω u₀ (T i x.1) • v₀) (T i y.1 + ω u₀ (T i y.1) • v₀) = ω x.1 y.1
      have hvx : ω v₀ (T i x.1) = 0 := by
        rw [← hv₀_fix i, hsymp i]; exact LinearMap.mem_ker.mp x.2.1
      have hvy : ω v₀ (T i y.1) = 0 := by
        rw [← hv₀_fix i, hsymp i]; exact LinearMap.mem_ker.mp y.2.1
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        halt v₀, hvx, hvy, hsymm (T i x.1) v₀, mul_zero, add_zero]
      exact hsymp i x.1 y.1
    rcases ih ωW hW_dim (fun w => halt w.1) hndW σ hσ_inv hσ_comm hσ_symp with
      ⟨L', hL'_dim, hL'_iso, hL'_inv⟩
    let L₀ : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {v₀}
    let L₁ : Submodule (ZMod 2) V := L'.map W.subtype
    let L : Submodule (ZMod 2) V := L₀ ⊔ L₁
    have hdisj : Disjoint L₀ L₁ := by
      rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hx0, hx1⟩
      rcases Submodule.mem_span_singleton.mp hx0 with ⟨a, rfl⟩
      rcases Submodule.mem_map.mp hx1 with ⟨w, _, hw⟩
      have hmemW : a • v₀ + (0 : ZMod 2) • u₀ ∈ W := by simp [← hw]
      rcases hvu_disj a 0 hmemW with ⟨rfl, _⟩
      simp
    have hL₀_dim : Module.finrank (ZMod 2) L₀ = 1 := finrank_span_singleton hv₀_ne
    have hL₁_dim : Module.finrank (ZMod 2) L₁ = m := by
      rw [finrank_submodule_map_of_injective _ W.injective_subtype, hL'_dim]
    refine ⟨L, ?_, ?_, ?_⟩
    · have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₀ L₁
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hL₀_dim, hL₁_dim] at hsum
      dsimp only [L]; omega
    · intro x hx y hy
      rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, x₁, hx₁, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, y₁, hy₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hx₀ with ⟨ax, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy₀ with ⟨ay, rfl⟩
      rcases Submodule.mem_map.mp hx₁ with ⟨wx, hwx, rfl⟩
      rcases Submodule.mem_map.mp hy₁ with ⟨wy, hwy, rfl⟩
      have hxy : ω wx.1 wy.1 = 0 := hL'_iso wx hwx wy hwy
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        halt v₀, Submodule.coe_subtype, LinearMap.mem_ker.mp wx.2.1, LinearMap.mem_ker.mp wy.2.1,
        hsymm wx.1 v₀, hxy, mul_zero, add_zero]
    · intro i x hx
      rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, x₁, hx₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hx₀ with ⟨ax, rfl⟩
      rcases Submodule.mem_map.mp hx₁ with ⟨wx, hwx, rfl⟩
      rw [map_add, map_smul, hv₀_fix i]
      have hselfV : ∀ z : V, z + z = 0 := fun z => by
        calc z + z = ((1 : ZMod 2) + 1) • z := by rw [add_smul, one_smul]
          _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
      have hsplit : T i wx.1 = ω u₀ (T i wx.1) • v₀ + (σ i wx).1 := by
        change T i wx.1 = ω u₀ (T i wx.1) • v₀ + (T i wx.1 + ω u₀ (T i wx.1) • v₀)
        calc T i wx.1 = T i wx.1 + (ω u₀ (T i wx.1) • v₀ + ω u₀ (T i wx.1) • v₀) := by
              rw [hselfV, add_zero]
          _ = _ := by abel
      rw [Submodule.coe_subtype, hsplit]
      exact L.add_mem
        (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨ax, rfl⟩))
        (L.add_mem
          (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨ω u₀ (T i wx.1), rfl⟩))
          (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨σ i wx, hL'_inv i wx hwx, rfl⟩)))

/-! ### Clifford Transitivity on Lagrangian Subspaces -/

private theorem cliffordSymp_singleH {n : ℕ} (i : Fin n) (v : PauliVec n) :
    cliffordSymp (singleH_mem_cliffordGroup i) v =
      (Function.update v.1 i (v.2 i), Function.update v.2 i (v.1 i)) := by
  have h := singleH_conj_pauliString i (boolToZMod2Vec.symm v.1) (boolToZMod2Vec.symm v.2)
  apply cliffordSympFun_eq_of_conj (singleH_mem_cliffordGroup i)
    (r := if boolToZMod2Vec.symm v.1 i && boolToZMod2Vec.symm v.2 i then 2 else 0)
  rw [pauliVecUnitary, h]
  congr 1
  simp only [pauliVecUnitary]
  congr 1 <;> (ext j; by_cases hj : j = i <;> simp [hj, boolToZMod2Vec_symm_apply])

private theorem cliffordSymp_singleS {n : ℕ} (i : Fin n) (v : PauliVec n) :
    cliffordSymp (singleS_mem_cliffordGroup i) v =
      (v.1, Function.update v.2 i (v.2 i + v.1 i)) := by
  have h := singleS_conj_pauliString i (boolToZMod2Vec.symm v.1) (boolToZMod2Vec.symm v.2)
  apply cliffordSympFun_eq_of_conj (singleS_mem_cliffordGroup i)
    (r := if boolToZMod2Vec.symm v.1 i then 1 else 0)
  rw [pauliVecUnitary, h]
  congr 1
  simp only [pauliVecUnitary]
  congr 1
  ext j; by_cases hj : j = i
  · subst hj; simp [boolToZMod2Vec_symm_apply, bool_add_eq_xor]
  · simp [hj, boolToZMod2Vec_symm_apply]

private theorem cliffordSymp_cnotUnitary {n : ℕ} (c t : Fin n) (hct : c ≠ t) (v : PauliVec n) :
    cliffordSymp (cnotUnitary_mem_cliffordGroup c t hct) v =
      (Function.update v.1 t (v.1 t + v.1 c), Function.update v.2 c (v.2 c + v.2 t)) := by
  let a := boolToZMod2Vec.symm v.1
  let b := boolToZMod2Vec.symm v.2
  let a' := Function.update a t ((a t) ^^ (a c))
  let b' := Function.update b c ((b c) ^^ (b t))
  have hinv : (cnotPerm c t hct)⁻¹ = cnotPerm c t hct := by
    apply Equiv.ext; intro u
    have h2 : cnotPerm c t hct * cnotPerm c t hct = 1 := by
      apply Equiv.ext; intro y; ext j
      change cnotPerm c t hct (cnotPerm c t hct y) j = y j
      by_cases hjt : j = t
      · subst hjt
        simp only [cnotPerm_apply, Function.update_self, Function.update_of_ne hct]
        cases y j <;> cases y c <;> rfl
      · simp [cnotPerm_apply, hjt]
    have := congr_arg (fun σ : Equiv.Perm _ => σ u) (eq_inv_of_mul_eq_one_right h2)
    exact this.symm
  have hX : cnotUnitary c t hct * pauliXUnitary a * (cnotUnitary c t hct)⁻¹ = pauliXUnitary a' := by
    rw [cnotUnitary_eq, pauliXUnitary_eq_permUnitaryHom, pauliXUnitary_eq_permUnitaryHom,
      ← map_inv, ← map_mul, ← map_mul, hinv]
    congr 1
    apply Equiv.ext; intro x
    change cnotPerm c t hct (cnotPerm c t hct x + a) = x + a'
    ext j
    by_cases hjt : j = t
    · subst hjt
      simp only [cnotPerm_apply, Function.update_self, Pi.add_apply, bool_add_eq_xor, a',
        Function.update_of_ne hct]
      cases x j <;> cases x c <;> cases a j <;> cases a c <;> rfl
    · simp only [cnotPerm_apply, Function.update_of_ne hjt, Pi.add_apply, bool_add_eq_xor, a']
  have hZ : cnotUnitary c t hct * pauliZUnitary b * (cnotUnitary c t hct)⁻¹ = pauliZUnitary b' := by
    rw [cnotUnitary_eq]
    apply IsDiagonal.ext ((pauliZUnitary_isDiagonal b).conj_perm _) (pauliZUnitary_isDiagonal b')
    intro x
    rw [diagEntry_conj_perm, diagEntry_pauliZUnitary, diagEntry_pauliZUnitary, hinv]
    congr 2
    -- Prove `b ⬝ᵥ cnotPerm c t hct x = b' ⬝ᵥ x`
    have hsum : ∀ s : Finset (Fin n), c ∈ s → t ∈ s →
        (∑ j ∈ s, b j * cnotPerm c t hct x j) = ∑ j ∈ s, b' j * x j := by
      intro s hc ht
      rw [← Finset.add_sum_erase _ _ hc, ← Finset.add_sum_erase _ _ hc]
      have ht' : t ∈ s.erase c := Finset.mem_erase.mpr ⟨hct.symm, ht⟩
      rw [← Finset.add_sum_erase _ _ ht', ← Finset.add_sum_erase _ _ ht']
      have hrest : ∑ j ∈ (s.erase c).erase t, b j * cnotPerm c t hct x j =
          ∑ j ∈ (s.erase c).erase t, b' j * x j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjt : j ≠ t := Finset.ne_of_mem_erase hj
        have hjc : j ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        simp [cnotPerm_apply, b', hjt, hjc]
      rw [hrest, ← add_assoc, ← add_assoc]
      congr 1
      simp only [cnotPerm_apply, b', Function.update_self, Function.update_of_ne hct,
        Function.update_of_ne hct.symm, bool_mul_eq_and, bool_add_eq_xor]
      cases b c <;> cases b t <;> cases x c <;> cases x t <;> rfl
    exact hsum Finset.univ (Finset.mem_univ c) (Finset.mem_univ t)
  apply cliffordSympFun_eq_of_conj (cnotUnitary_mem_cliffordGroup c t hct) (r := 0)
  rw [pauliVecUnitary, pauliStringUnitary_eq_mul, pauliPhaseUnitary_zero, one_mul]
  have hsplit : cnotUnitary c t hct * (pauliXUnitary a * pauliZUnitary b) *
      (cnotUnitary c t hct)⁻¹ =
      (cnotUnitary c t hct * pauliXUnitary a * (cnotUnitary c t hct)⁻¹) *
        (cnotUnitary c t hct * pauliZUnitary b * (cnotUnitary c t hct)⁻¹) := by group
  rw [hsplit, hX, hZ, ← pauliStringUnitary_eq_mul, pauliVecUnitary]
  congr 1
  · ext j; by_cases hjt : j = t
    · subst hjt; simp [a', a, boolToZMod2Vec_symm_apply, bool_add_eq_xor]
    · simp [a', a, hjt, boolToZMod2Vec_symm_apply]
  · ext j; by_cases hjc : j = c
    · subst hjc; simp [b', b, boolToZMod2Vec_symm_apply, bool_add_eq_xor]
    · simp [b', b, hjc, boolToZMod2Vec_symm_apply]

/-- For any subset `S` of wires and any nonzero vector `v` supported on `S`, there is a Clifford
gate `C` supported on `S` (fixing all `(0, e_k)` for `k ∉ S` under `cliffordSymp`) mapping `v`
to `(0, Pi.single i₀ 1)` for some `i₀ ∈ S`. -/
private theorem exists_clifford_on_subset_to_singleZ {n : ℕ} (S : Finset (Fin n))
    (v : PauliVec n) (hv : v ≠ 0) (hsupp : ∀ k ∉ S, v.1 k = 0 ∧ v.2 k = 0) :
    ∃ (i₀ : Fin n) (_ : i₀ ∈ S) (C : QubitUnitary n) (hC : C ∈ cliffordGroup n),
      cliffordSymp hC v = (0, Pi.single i₀ 1) ∧
      ∀ k ∉ S, cliffordSymp hC (0, Pi.single k 1) = (0, Pi.single k 1) := by
  -- Step 1: Rotate every wire `j ∈ S` so that `a = 0` while fixing wires outside `S`
  have hstep1 : ∀ T : Finset (Fin n), T ⊆ S →
      ∃ (C : QubitUnitary n) (hC : C ∈ cliffordGroup n),
        (∀ j ∈ T, (cliffordSymp hC v).1 j = 0) ∧
        (∀ j ∉ T, (cliffordSymp hC v).1 j = v.1 j ∧ (cliffordSymp hC v).2 j = v.2 j) ∧
        (∀ k ∉ S, cliffordSymp hC (0, Pi.single k 1) = (0, Pi.single k 1)) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      refine ⟨1, (cliffordGroup n).one_mem, by simp, fun j _ => by simp [cliffordSymp_one],
        fun k _ => cliffordSymp_one _⟩
    | insert j T hj ih =>
      intro hsub
      have hjS : j ∈ S := hsub (Finset.mem_insert_self j T)
      rcases ih ((Finset.subset_insert j T).trans hsub) with ⟨C, hC, hT0, hTout, hfix⟩
      let w := cliffordSymp hC v
      by_cases hw1 : w.1 j = 0
      · refine ⟨C, hC, fun l hl => ?_, fun l hl => ?_, hfix⟩
        · rcases Finset.mem_insert.mp hl with rfl | hlT
          · exact hw1
          · exact hT0 l hlT
        · exact hTout l (fun h => hl (Finset.mem_insert_of_mem h))
      · have hw1_eq : w.1 j = 1 := (zmod2_cases (w.1 j)).resolve_left hw1
        rcases zmod2_cases (w.2 j) with hw2 | hw2
        · -- `(w.1 j, w.2 j) = (1, 0)`: apply `H_j`
          let C' := singleH j * C
          have hC' : C' ∈ cliffordGroup n :=
            (cliffordGroup n).mul_mem (singleH_mem_cliffordGroup j) hC
          refine ⟨C', hC', fun l hl => ?_, fun l hl => ?_, fun k hk => ?_⟩
          · rw [cliffordSymp_mul (singleH_mem_cliffordGroup j) hC, cliffordSymp_singleH]
            rcases Finset.mem_insert.mp hl with rfl | hlT
            · simpa using hw2
            · have hlj : l ≠ j := fun h => hj (h ▸ hlT)
              simpa [hlj] using hT0 l hlT
          · have hlj : l ≠ j := fun h => hl (h ▸ Finset.mem_insert_self j T)
            have hlT : l ∉ T := fun h => hl (Finset.mem_insert_of_mem h)
            rw [cliffordSymp_mul (singleH_mem_cliffordGroup j) hC, cliffordSymp_singleH]
            simpa [hlj] using hTout l hlT
          · have hkj : k ≠ j := fun h => hk (h ▸ hjS)
            rw [cliffordSymp_mul (singleH_mem_cliffordGroup j) hC, hfix k hk, cliffordSymp_singleH]
            ext l <;> by_cases hlj : l = j <;> simp [hlj, hkj.symm]
        · -- `(w.1 j, w.2 j) = (1, 1)`: apply `H_j * S_j`
          let hSC : singleS j * C ∈ cliffordGroup n :=
            (cliffordGroup n).mul_mem (singleS_mem_cliffordGroup j) hC
          let C' := singleH j * (singleS j * C)
          have hC' : C' ∈ cliffordGroup n :=
            (cliffordGroup n).mul_mem (singleH_mem_cliffordGroup j) hSC
          refine ⟨C', hC', fun l hl => ?_, fun l hl => ?_, fun k hk => ?_⟩
          · rw [cliffordSymp_mul (singleH_mem_cliffordGroup j) hSC,
              cliffordSymp_mul (singleS_mem_cliffordGroup j) hC,
              cliffordSymp_singleS, cliffordSymp_singleH]
            rcases Finset.mem_insert.mp hl with hEq | hlT
            · rw [hEq]
              change Function.update (cliffordSymp hC v).1 j
                (Function.update (cliffordSymp hC v).2 j
                  ((cliffordSymp hC v).2 j + (cliffordSymp hC v).1 j) j) j = 0
              simp only [Function.update_self]
              change w.2 j + w.1 j = 0
              rw [hw1_eq, hw2]; decide
            · have hlj : l ≠ j := fun h => hj (h ▸ hlT)
              simpa [hlj] using hT0 l hlT
          · have hlj : l ≠ j := fun h => hl (h ▸ Finset.mem_insert_self j T)
            have hlT : l ∉ T := fun h => hl (Finset.mem_insert_of_mem h)
            rw [cliffordSymp_mul (singleH_mem_cliffordGroup j) hSC,
              cliffordSymp_mul (singleS_mem_cliffordGroup j) hC,
              cliffordSymp_singleS, cliffordSymp_singleH]
            simpa [hlj] using hTout l hlT
          · have hkj : k ≠ j := fun h => hk (h ▸ hjS)
            rw [cliffordSymp_mul (singleH_mem_cliffordGroup j) hSC,
              cliffordSymp_mul (singleS_mem_cliffordGroup j) hC,
              hfix k hk, cliffordSymp_singleS, cliffordSymp_singleH]
            ext l <;> by_cases hlj : l = j <;> simp [hlj, hkj.symm]
  rcases hstep1 S (Finset.Subset.refl S) with ⟨C₁, hC₁, hS0, hSout, hfix₁⟩
  let w₁ := cliffordSymp hC₁ v
  have hw₁_a0 : w₁.1 = 0 := by
    ext j; by_cases hj : j ∈ S
    · exact hS0 j hj
    · rw [(hSout j hj).1, (hsupp j hj).1]; rfl
  have hw₁_ne : w₁ ≠ 0 := by
    intro hz
    have h0 : cliffordSymp ((cliffordGroup n).inv_mem hC₁) w₁ = 0 := by rw [hz, map_zero]
    rw [← cliffordSymp_mul,
      cliffordSymp_congr _ (cliffordGroup n).one_mem (inv_mul_cancel C₁) v,
      cliffordSymp_one] at h0
    exact hv h0
  have hw₁_b_ne : w₁.2 ≠ 0 := fun hb => hw₁_ne (Prod.ext hw₁_a0 hb)
  have hex_i0 : ∃ i₀ : Fin n, w₁.2 i₀ = 1 := by
    by_contra hall; push Not at hall
    apply hw₁_b_ne; ext j
    exact (zmod2_cases (w₁.2 j)).resolve_right (hall j)
  rcases hex_i0 with ⟨i₀, hi₀⟩
  have hi₀S : i₀ ∈ S := by
    by_contra hnot
    have := (hSout i₀ hnot).2
    rw [(hsupp i₀ hnot).2] at this
    rw [this] at hi₀; exact zero_ne_one hi₀
  -- Step 2: Eliminate every other `j ∈ S \ {i₀}` with `b j = 1` using `CNOT_{j, i₀}`
  have hstep2 : ∀ T : Finset (Fin n), T ⊆ S.erase i₀ →
      ∃ (C : QubitUnitary n) (hC : C ∈ cliffordGroup n),
        (cliffordSymp hC w₁).1 = 0 ∧
        (cliffordSymp hC w₁).2 i₀ = 1 ∧
        (∀ j ∈ T, (cliffordSymp hC w₁).2 j = 0) ∧
        (∀ j ∉ T, (cliffordSymp hC w₁).2 j = w₁.2 j) ∧
        (∀ k ∉ S, cliffordSymp hC (0, Pi.single k 1) = (0, Pi.single k 1)) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      refine ⟨1, (cliffordGroup n).one_mem, by simpa [cliffordSymp_one] using hw₁_a0,
        by simpa [cliffordSymp_one] using hi₀, by simp, fun j _ => by simp [cliffordSymp_one],
        fun k _ => cliffordSymp_one _⟩
    | insert j T hj ih =>
      intro hsub
      have hj_er : j ∈ S.erase i₀ := hsub (Finset.mem_insert_self j T)
      have hji0 : j ≠ i₀ := Finset.ne_of_mem_erase hj_er
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj_er
      rcases ih ((Finset.subset_insert j T).trans hsub) with ⟨C, hC, ha0, hbi0, hT0, hTout, hfix⟩
      let u := cliffordSymp hC w₁
      rcases zmod2_cases (u.2 j) with huj | huj
      · refine ⟨C, hC, ha0, hbi0, fun l hl => ?_, fun l hl => ?_, hfix⟩
        · rcases Finset.mem_insert.mp hl with rfl | hlT
          · exact huj
          · exact hT0 l hlT
        · exact hTout l (fun h => hl (Finset.mem_insert_of_mem h))
      · let C' := cnotUnitary j i₀ hji0 * C
        have hC' : C' ∈ cliffordGroup n :=
          (cliffordGroup n).mul_mem (cnotUnitary_mem_cliffordGroup j i₀ hji0) hC
        refine ⟨C', hC', ?_, ?_, fun l hl => ?_, fun l hl => ?_, fun k hk => ?_⟩
        · rw [cliffordSymp_mul (cnotUnitary_mem_cliffordGroup j i₀ hji0) hC,
            cliffordSymp_cnotUnitary, ha0]
          ext l; by_cases hli : l = i₀ <;> simp [hli]
        · rw [cliffordSymp_mul (cnotUnitary_mem_cliffordGroup j i₀ hji0) hC,
            cliffordSymp_cnotUnitary]
          simpa [hji0.symm] using hbi0
        · rw [cliffordSymp_mul (cnotUnitary_mem_cliffordGroup j i₀ hji0) hC,
            cliffordSymp_cnotUnitary]
          rcases Finset.mem_insert.mp hl with hEq | hlT
          · rw [hEq]
            simp only [Function.update_self]
            change u.2 j + u.2 i₀ = 0
            rw [huj, show u.2 i₀ = 1 from hbi0]; decide
          · have hlj : l ≠ j := fun h => hj (h ▸ hlT)
            simpa [hlj] using hT0 l hlT
        · have hlj : l ≠ j := fun h => hl (h ▸ Finset.mem_insert_self j T)
          have hlT : l ∉ T := fun h => hl (Finset.mem_insert_of_mem h)
          rw [cliffordSymp_mul (cnotUnitary_mem_cliffordGroup j i₀ hji0) hC,
            cliffordSymp_cnotUnitary]
          simpa [hlj] using hTout l hlT
        · have hkj : k ≠ j := fun h => hk (h ▸ hjS)
          have hki0 : k ≠ i₀ := fun h => hk (h ▸ hi₀S)
          rw [cliffordSymp_mul (cnotUnitary_mem_cliffordGroup j i₀ hji0) hC,
            hfix k hk, cliffordSymp_cnotUnitary]
          ext l
          · by_cases hli : l = i₀ <;> simp [hli]
          · by_cases hlj : l = j <;> simp [hlj, hkj.symm, hki0.symm]
  rcases hstep2 (S.erase i₀) (Finset.Subset.refl _) with ⟨C₂, hC₂, ha0, hbi0, hT0, hTout, hfix₂⟩
  refine ⟨i₀, hi₀S, C₂ * C₁, (cliffordGroup n).mul_mem hC₂ hC₁, ?_, fun k hk => ?_⟩
  · rw [cliffordSymp_mul hC₂ hC₁]
    refine Prod.ext ha0 ?_
    ext j
    by_cases hji : j = i₀
    · subst hji; simp only [Pi.single_eq_same]; exact hbi0
    · simp only [Pi.single_apply, ite_eq_right hji]
      by_cases hjS : j ∈ S
      · exact hT0 j (Finset.mem_erase.mpr ⟨hji, hjS⟩)
      · have hjnot : j ∉ S.erase i₀ := fun h => hjS (Finset.mem_of_mem_erase h)
        rw [hTout j hjnot, (hSout j hjS).2, (hsupp j hjS).2]
  · rw [cliffordSymp_mul hC₂ hC₁, hfix₁ k hk, hfix₂ k hk]

/-- Every Lagrangian subspace `L ≤ PauliVec n` can be mapped by a Clifford gate
`C ∈ cliffordGroup n` onto the standard `Z`-Lagrangian `{(0, b)}`. -/
theorem exists_clifford_lagrangian_to_pauliZ {n : ℕ} (L : Submodule (ZMod 2) (PauliVec n))
    (hdim : Module.finrank (ZMod 2) L = n)
    (hiso : ∀ x ∈ L, ∀ y ∈ L, sympForm x y = 0) :
    ∃ (C : QubitUnitary n) (hC : C ∈ cliffordGroup n),
      ∀ v ∈ L, (cliffordSymp hC v).1 = 0 := by
  suffices hgen : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      ∀ (L : Submodule (ZMod 2) (PauliVec n)),
        Module.finrank (ZMod 2) L = n →
        (∀ x ∈ L, ∀ y ∈ L, sympForm x y = 0) →
        (∀ v ∈ L, ∀ j ∉ S, v.1 j = 0) →
        (∀ j ∉ S, ((0, Pi.single j 1) : PauliVec n) ∈ L) →
        ∃ (C : QubitUnitary n) (hC : C ∈ cliffordGroup n),
          ∀ v ∈ L, (cliffordSymp hC v).1 = 0 by
    exact hgen n Finset.univ (by simp) L hdim hiso
      (fun _ _ j hj => absurd (Finset.mem_univ j) hj)
      (fun j hj => absurd (Finset.mem_univ j) hj)
  intro k
  induction k with
  | zero =>
    intro S hScard L _ _ ha0 _
    have hS : S = ∅ := Finset.card_eq_zero.mp hScard
    refine ⟨1, (cliffordGroup n).one_mem, fun v hv => ?_⟩
    rw [cliffordSymp_one]
    ext j; exact ha0 v hv j (by simp [hS])
  | succ k ih =>
    intro S hScard L hLdim hLiso ha0 hZin
    let Zc : Submodule (ZMod 2) (PauliVec n) :=
      Submodule.span (ZMod 2)
        ((Sᶜ).image (fun j : Fin n => ((0, Pi.single j 1) : PauliVec n)) : Set _)
    have hZc_le : Zc ≤ L := by
      rw [Submodule.span_le]
      intro v hv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
      exact hZin j (Finset.mem_compl.mp hj)
    have hZc_dim : Module.finrank (ZMod 2) Zc ≤ n - (k + 1) := by
      have hle := finrank_span_le_card (R := ZMod 2)
        ((Sᶜ).image (fun j : Fin n => ((0, Pi.single j 1) : PauliVec n)) : Set (PauliVec n))
      have hcard :
          ((Sᶜ).image (fun j : Fin n => ((0, Pi.single j 1) : PauliVec n))).card ≤
            n - (k + 1) := by
        calc _ ≤ Sᶜ.card := Finset.card_image_le
          _ = n - (k + 1) := by rw [Finset.card_compl, Fintype.card_fin, hScard]
      have hle' : Module.finrank (ZMod 2) Zc ≤
          ((Sᶜ).image (fun j : Fin n => ((0, Pi.single j 1) : PauliVec n))).card := by
        simpa [Zc] using hle
      omega
    have hS_le : k + 1 ≤ n := by
      rw [← hScard]; simpa using Finset.card_le_univ S
    have hne : Zc ≠ L := by
      intro heq; rw [heq, hLdim] at hZc_dim; omega
    have hex : ∃ v ∈ L, v ∉ Zc := by
      by_contra hall; push Not at hall
      exact hne (le_antisymm hZc_le hall)
    rcases hex with ⟨v, hvL, hvnot⟩
    -- Subtract off the `Sᶜ` coordinates of `v.2` so `v'` is supported purely on `S`
    let corr : PauliVec n := ∑ j ∈ Sᶜ, v.2 j • ((0, Pi.single j 1) : PauliVec n)
    have hcorr_Zc : corr ∈ Zc :=
      Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
    let v' : PauliVec n := v + corr
    have hv'L : v' ∈ L := L.add_mem hvL (hZc_le hcorr_Zc)
    have hv'_ne : v' ≠ 0 := by
      intro h0
      apply hvnot
      have hself : ∀ u : PauliVec n, u + u = 0 := fun u => by
        ext j <;> exact zmod2_add_self _
      have heq : v = corr := by
        calc v = v + (corr + corr) := by rw [hself, add_zero]
          _ = v' + corr := by dsimp only [v']; abel
          _ = corr := by rw [h0, zero_add]
      rw [heq]; exact hcorr_Zc
    have hv'_supp : ∀ j ∉ S, v'.1 j = 0 ∧ v'.2 j = 0 := by
      intro j hj
      have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hj
      constructor
      · have hcorr1 : corr.1 = 0 := by
          change (∑ l ∈ Sᶜ, v.2 l • ((0, Pi.single l 1) : PauliVec n)).1 = 0
          rw [Prod.fst_sum]; apply Finset.sum_eq_zero; intro l _; simp
        simp [v', hcorr1, ha0 v hvL j hj]
      · have hcorr2 : corr.2 j = v.2 j := by
          change (∑ l ∈ Sᶜ, v.2 l • ((0, Pi.single l 1) : PauliVec n)).2 j = v.2 j
          rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [hlj]
          · intro h'; exact absurd hjc h'
        change v.2 j + corr.2 j = 0
        rw [hcorr2]; exact zmod2_add_self _
    rcases exists_clifford_on_subset_to_singleZ S v' hv'_ne hv'_supp with
      ⟨i₀, hi₀S, C₁, hC₁, hmap_v', hfix_C₁⟩
    let L₁ : Submodule (ZMod 2) (PauliVec n) := L.map (cliffordSymp hC₁)
    have hL₁_dim : Module.finrank (ZMod 2) L₁ = n := by
      rw [finrank_submodule_map_of_injective _ (cliffordSymp_injective hC₁), hLdim]
    have hL₁_iso : ∀ x ∈ L₁, ∀ y ∈ L₁, sympForm x y = 0 := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [cliffordSymp_sympForm]; exact hLiso x hx y hy
    have hZin₁ : ∀ j ∉ S.erase i₀, ((0, Pi.single j 1) : PauliVec n) ∈ L₁ := by
      intro j hj
      by_cases hji : j = i₀
      · subst hji; exact Submodule.mem_map.mpr ⟨v', hv'L, hmap_v'⟩
      · have hjnot : j ∉ S := fun hjS => hj (Finset.mem_erase.mpr ⟨hji, hjS⟩)
        exact Submodule.mem_map.mpr ⟨(0, Pi.single j 1), hZin j hjnot, hfix_C₁ j hjnot⟩
    have ha0₁ : ∀ w ∈ L₁, ∀ j ∉ S.erase i₀, w.1 j = 0 := by
      intro w hw j hj
      have h0 := hL₁_iso w hw (0, Pi.single j 1) (hZin₁ j hj)
      simp only [sympForm, dotProduct_zero, add_zero] at h0
      simp only [dotProduct, Pi.single_apply] at h0
      rw [Finset.sum_eq_single j] at h0
      · simpa using h0
      · intro l _ hlj; simp [hlj]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    have hcard_er : (S.erase i₀).card = k := by rw [Finset.card_erase_of_mem hi₀S, hScard]; omega
    rcases ih (S.erase i₀) hcard_er L₁ hL₁_dim hL₁_iso ha0₁ hZin₁ with ⟨C₂, hC₂, hC₂_Z⟩
    refine ⟨C₂ * C₁, (cliffordGroup n).mul_mem hC₂ hC₁, fun x hx => ?_⟩
    rw [cliffordSymp_mul hC₂ hC₁]
    exact hC₂_Z (cliffordSymp hC₁ x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)

end Papers.arxiv_2507_14370
