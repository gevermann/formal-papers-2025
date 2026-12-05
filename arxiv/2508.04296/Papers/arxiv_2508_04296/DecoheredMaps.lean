module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Daniela Cojocaru, Renaud
   Vilmart, "The decohered ZX-calculus", arXiv:2508.04296, https://arxiv.org/abs/2508.04296.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04296.Purification

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Decoherence and Decohered Maps

Formalization of Section 2.2 (`sec:mixed`, `main.tex:111-166`) of Titouan Carette, Daniela
Cojocaru, and Renaud Vilmart, *"The decohered ZX-calculus"* (`arXiv:2508.04296`).

## Main definitions

- `decoherenceMap`: The decoherence projector `δ_n(ρ) = ∑_x |x⟩⟨x| ρ |x⟩⟨x|` (`main.tex:115-117`).
- `decohere`, `IsDecohered`: The decohered map `f^∘ = δ_m ∘ f ∘ δ_n` (`main.tex:121-123`).
- `entrywiseNormSq`, `entrywiseSqrt`, `waveMap`: The embedding `A ↦ Ã` of nonnegative real
  matrices `M_{2^m × 2^n}(ℝ≥0)` into CP maps (`main.tex:127-129`).

## Main results

- `decohere_pureMap` (`prop:decpure`, `main.tex:133-135`): `decohere (pureMap A) = waveMap |A|²`.
- `waveMap_one`, `waveMap_tensor`, `waveMap_comp` (`prop:wavecomp`, `main.tex:140-142`):
  Functoriality of `waveMap`.
- `waveMap_injective`, `waveMap_allOnesRow`, `isDecohered_iff_exists_waveMap`,
  `existsUnique_waveMap_of_isDecohered` (`main.tex:144-157`): Bijection between decohered CP maps
  and `M_{2^m × 2^n}(ℝ≥0)`.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix ComplexOrder NNReal

/-! ### Decoherence map (`main.tex:115-119`) -/

/-- Sum of positive semidefinite matrices over a `Finset` is positive semidefinite. -/
private theorem posSemidef_finset_sum {ι α : Type*} (s : Finset α)
    (M : α → Matrix ι ι ℂ) (hM : ∀ a ∈ s, (M a).PosSemidef) :
    (∑ a ∈ s, M a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hM b (Finset.mem_insert_of_mem hb))

/-- Underlying linear map of the decoherence projector `ρ ↦ diagonal (diag ρ)`. -/
private def decoherenceLinMap (n : ℕ) : QubitLinMap n n where
  toFun ρ := Matrix.diagonal (Matrix.diag ρ)
  map_add' ρ σ := by ext i j; by_cases hij : i = j <;> simp [hij]
  map_smul' c ρ := by ext i j; by_cases hij : i = j <;> simp [hij]

/-- The decoherence map `δ_n : n → n` projecting onto diagonal matrices in the computational
basis: `δ_n(ρ) = ∑_x |x⟩⟨x| ρ |x⟩⟨x|` (`main.tex:115-117`). -/
def decoherenceMap (n : ℕ) : CPMap n n where
  toLinearMap := decoherenceLinMap n
  isCP := (isCompletelyPositive_iff _).mpr fun k ↦ (isPositiveMap_iff _).mpr fun ρ hρ ↦ by
    have hKraus :
        tensorLinMap (decoherenceLinMap n) (LinearMap.id : QubitLinMap k k) ρ =
        ∑ x : QubitBasis n,
          let P := tensorMat (Matrix.single x x (1 : ℂ))
            (1 : Matrix (QubitBasis k) (QubitBasis k) ℂ)
          P * ρ * Pᴴ := by
      ext u v
      have hu : u = (splitBasis n k).symm ((splitBasis n k u).1, (splitBasis n k u).2) := by simp
      have hv : v = (splitBasis n k).symm ((splitBasis n k v).1, (splitBasis n k v).2) := by simp
      conv_lhs => rw [hu, hv]
      rw [tensorLinMap_id_right_apply]
      change Matrix.diagonal (Matrix.diag (Matrix.of fun x₁ x₂ ↦
        ρ ((splitBasis n k).symm (x₁, (splitBasis n k u).2))
          ((splitBasis n k).symm (x₂, (splitBasis n k v).2))))
        (splitBasis n k u).1 (splitBasis n k v).1 = _
      simp only [Matrix.diagonal_apply, Matrix.diag_apply, Matrix.of_apply,
        Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, tensorMat_apply,
        Matrix.single_apply, Matrix.one_apply]
      have hterm : ∀ x : QubitBasis n,
          ∑ a : QubitBasis (n + k),
            (∑ b : QubitBasis (n + k),
              ((if x = (splitBasis n k u).1 ∧ x = (splitBasis n k b).1 then (1 : ℂ) else 0) *
                if (splitBasis n k u).2 = (splitBasis n k b).2 then 1 else 0) *
                ρ b a) *
            star ((if x = (splitBasis n k v).1 ∧ x = (splitBasis n k a).1 then (1 : ℂ) else 0) *
              if (splitBasis n k v).2 = (splitBasis n k a).2 then 1 else 0) =
          if x = (splitBasis n k u).1 ∧ x = (splitBasis n k v).1 then ρ u v else 0 := by
        intro x
        by_cases hx : x = (splitBasis n k u).1 ∧ x = (splitBasis n k v).1
        · rcases hx with ⟨hxu, hxv⟩
          rw [Finset.sum_eq_single v]
          · rw [Finset.sum_eq_single u]
            · simp [hxu]
            · intro b _ hbu
              have hne : ¬((splitBasis n k b).1 = (splitBasis n k u).1 ∧
                  (splitBasis n k b).2 = (splitBasis n k u).2) := fun h ↦
                hbu ((splitBasis n k).injective (Prod.ext h.1 h.2))
              by_cases h1 : (splitBasis n k b).1 = (splitBasis n k u).1
              · have h2 : (splitBasis n k b).2 ≠ (splitBasis n k u).2 := fun h2 ↦ hne ⟨h1, h2⟩
                simp [Ne.symm h2]
              · simp [hxu, Ne.symm h1]
            · intro h0; exact (h0 (Finset.mem_univ _)).elim
          · intro a _ hav
            have hne : ¬((splitBasis n k a).1 = (splitBasis n k v).1 ∧
                (splitBasis n k a).2 = (splitBasis n k v).2) := fun h ↦
              hav ((splitBasis n k).injective (Prod.ext h.1 h.2))
            by_cases h1 : (splitBasis n k a).1 = (splitBasis n k v).1
            · have h2 : (splitBasis n k a).2 ≠ (splitBasis n k v).2 := fun h2 ↦ hne ⟨h1, h2⟩
              simp [Ne.symm h2]
            · simp [hxv, Ne.symm h1]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · simp only [hx, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro a _
          by_cases hxu : x = (splitBasis n k u).1
          · have hxv : x ≠ (splitBasis n k v).1 := fun h ↦ hx ⟨hxu, h⟩
            simp [hxv]
          · simp [hxu]
      simp_rw [hterm]
      by_cases huv : (splitBasis n k u).1 = (splitBasis n k v).1
      · simp only [huv, ↓reduceIte]
        rw [Finset.sum_eq_single (splitBasis n k v).1]
        · simp only [and_self, ↓reduceIte]
          have h1 : (splitBasis n k).symm ((splitBasis n k v).1, (splitBasis n k u).2) = u := by
            rw [← huv]; exact (splitBasis n k).symm_apply_apply u
          rw [h1, ← hv]
        · intro x _ hx; simp [hx]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · simp only [huv, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro x _
        by_cases h1 : x = (splitBasis n k u).1
        · have h2 : x ≠ (splitBasis n k v).1 := fun h2 ↦ huv (h1.symm.trans h2)
          simp [h2]
        · simp [h1]
    rw [hKraus]
    exact posSemidef_finset_sum Finset.univ _ fun x _ ↦ hρ.mul_mul_conjTranspose_same _

@[simp]
theorem decoherenceMap_apply (n : ℕ) (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (x y : QubitBasis n) :
    decoherenceMap n ρ x y = if x = y then ρ x x else 0 := by
  simp [decoherenceMap, decoherenceLinMap, Matrix.diagonal_apply]

/-- Sum-of-projectors formula for `decoherenceMap` matching `main.tex:116`. -/
theorem decoherenceMap_eq_sum_proj (n : ℕ) (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    decoherenceMap n ρ =
      ∑ x : QubitBasis n, Matrix.single x x (1 : ℂ) * ρ * Matrix.single x x (1 : ℂ) := by
  ext i j
  simp only [decoherenceMap_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx; simp [hx]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · simp only [hij, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxi : x = i
    · have hxj : x ≠ j := fun h ↦ hij (hxi.symm.trans h)
      simp [hxj]
    · simp [hxi]

theorem decoherenceMap_comp_self (n : ℕ) :
    (decoherenceMap n).comp (decoherenceMap n) = decoherenceMap n := by
  ext ρ i j
  by_cases hij : i = j <;> simp [hij]

theorem decoherenceMap_zero : decoherenceMap 0 = CPMap.id 0 := by
  ext ρ i j
  have hij : i = j := Subsingleton.elim i j
  simp [hij]

theorem decoherenceMap_tensor (n m : ℕ) :
    (decoherenceMap n).tensor (decoherenceMap m) = decoherenceMap (n + m) := by
  apply CPMap.ext
  apply tensorLinMap_ext
  intro ρ σ
  rw [CPMap.tensor_tensorMat]
  ext u v
  simp only [tensorMat_apply, decoherenceMap_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have h' : (splitBasis n m u).1 ≠ (splitBasis n m v).1 ∨
        (splitBasis n m u).2 ≠ (splitBasis n m v).2 := by
      by_contra hcontra
      push Not at hcontra
      exact huv ((splitBasis n m).injective (Prod.ext hcontra.1 hcontra.2))
    rcases h' with h1 | h2
    · simp [huv, h1]
    · simp [huv, h2]

/-! ### Decohered maps (`main.tex:121-125`) -/

/-- The decohered version `f^∘ = δ_m ∘ f ∘ δ_n` of a CP map `f : n → m` (`main.tex:121-123`). -/
def decohere {n m : ℕ} (f : CPMap n m) : CPMap n m :=
  (decoherenceMap m).comp (f.comp (decoherenceMap n))

theorem decohere_eq {n m : ℕ} (f : CPMap n m) :
    decohere f = (decoherenceMap m).comp (f.comp (decoherenceMap n)) := by rfl

/-- A CP map is decohered if `f^∘ = f` (`main.tex:122`). -/
def IsDecohered {n m : ℕ} (f : CPMap n m) : Prop :=
  decohere f = f

theorem isDecohered_iff {n m : ℕ} (f : CPMap n m) :
    IsDecohered f ↔ decohere f = f := by rfl

theorem decoherenceMap_idem_apply (n : ℕ) (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    decoherenceMap n (decoherenceMap n ρ) = decoherenceMap n ρ := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

theorem decohere_idem {n m : ℕ} (f : CPMap n m) :
    decohere (decohere f) = decohere f := by
  ext ρ i j
  simp only [decohere, CPMap.comp_apply, decoherenceMap_apply, decoherenceMap_idem_apply,
    ↓reduceIte]

theorem decohere_id (n : ℕ) : decohere (CPMap.id n) = decoherenceMap n := by
  unfold decohere
  rw [CPMap.id_comp, decoherenceMap_comp_self]

theorem decohere_tensor {n₁ m₁ n₂ m₂ : ℕ} (f : CPMap n₁ m₁) (g : CPMap n₂ m₂) :
    decohere (f.tensor g) = (decohere f).tensor (decohere g) := by
  unfold decohere
  rw [← decoherenceMap_tensor m₁ m₂, ← decoherenceMap_tensor n₁ n₂,
    CPMap.tensor_comp, CPMap.tensor_comp]

theorem decohere_comp_decohere_left {n k m : ℕ} (f : CPMap k m) (g : CPMap n k) :
    decohere ((decohere f).comp g) = (decohere f).comp (decohere g) := by
  ext ρ i j
  simp only [decohere, CPMap.comp_apply, decoherenceMap_apply, decoherenceMap_idem_apply,
    ↓reduceIte]

theorem decohere_comp_decohere_right {n k m : ℕ} (f : CPMap k m) (g : CPMap n k) :
    decohere (f.comp (decohere g)) = (decohere f).comp (decohere g) := by
  ext ρ i j
  simp only [decohere, CPMap.comp_apply, decoherenceMap_apply, decoherenceMap_idem_apply]

theorem decohere_discardMap (n : ℕ) : decohere (discardMap n) = discardMap n := by
  ext ρ a b
  simp only [decohere, CPMap.comp_apply, decoherenceMap_apply, discardMap_apply, Matrix.trace,
    Matrix.diag_apply]
  simp [Subsingleton.elim a b]

theorem decohere_decoherenceMap (n : ℕ) : decohere (decoherenceMap n) = decoherenceMap n := by
  unfold decohere
  rw [decoherenceMap_comp_self, decoherenceMap_comp_self]

/-! ### Nonnegative real matrix embedding `waveMap` (`main.tex:127-157`) -/

/-- Entrywise squared modulus `(|A|²)_{y,x} = |A_{y,x}|²` as an `ℝ≥0`-valued matrix. -/
noncomputable def entrywiseNormSq {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℂ) :
    Matrix (QubitBasis m) (QubitBasis n) ℝ≥0 :=
  Matrix.of fun y x ↦ ⟨‖A y x‖ ^ 2, sq_nonneg _⟩

@[simp]
theorem entrywiseNormSq_apply {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℂ)
    (y : QubitBasis m) (x : QubitBasis n) :
    (entrywiseNormSq A y x : ℝ) = ‖A y x‖ ^ 2 := by rfl

/-- Entrywise nonnegative square root `√A` as a complex matrix. -/
noncomputable def entrywiseSqrt {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0) :
    Matrix (QubitBasis m) (QubitBasis n) ℂ :=
  Matrix.of fun y x ↦ ((Real.sqrt (A y x : ℝ) : ℝ) : ℂ)

/-- The CP map `waveMap A` (`Ã` in `main.tex:127-129`) associated with a nonnegative real matrix
`A ∈ M_{2^m × 2^n}(ℝ≥0)`, defined by `ρ ↦ ∑_{x,y} A_{y,x} |y⟩⟨x| ρ |x⟩⟨y|`. -/
noncomputable def waveMap {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0) : CPMap n m :=
  decohere (pureMap (entrywiseSqrt A))

/-- Explicit diagonal formula for `waveMap A`, matching `∑_{x,y} A_{y,x} |y⟩⟨x| ρ |x⟩⟨y|`
(`main.tex:128`). -/
theorem waveMap_apply {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (y₁ y₂ : QubitBasis m) :
    waveMap A ρ y₁ y₂ =
      if y₁ = y₂ then ∑ x : QubitBasis n, ((A y₁ x : ℝ) : ℂ) * ρ x x else 0 := by
  simp only [waveMap, decohere, CPMap.comp_apply, decoherenceMap_apply, pureMap_apply]
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, entrywiseSqrt,
      Matrix.of_apply, decoherenceMap_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (A y₁ x : ℝ) : ℝ) : ℂ) * ((Real.sqrt (A y₁ x : ℝ) : ℝ) : ℂ) =
          ((A y₁ x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (A y₁ x).coe_nonneg]
      calc ((Real.sqrt (A y₁ x : ℝ) : ℝ) : ℂ) * ρ x x * ((Real.sqrt (A y₁ x : ℝ) : ℝ) : ℂ)
          = (((Real.sqrt (A y₁ x : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (A y₁ x : ℝ) : ℝ) : ℂ)) * ρ x x := by ring
        _ = ((A y₁ x : ℝ) : ℂ) * ρ x x := by rw [hsq]
    · intro z _ hz
      simp [hz]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · simp [hy]

/-- Explicit outer-product formula `∑_{x,y} A_{y,x} |y⟩⟨x| ρ |x⟩⟨y|` (`main.tex:128`). -/
theorem waveMap_eq_sum_outer {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    waveMap A ρ =
      ∑ x : QubitBasis n, ∑ y : QubitBasis m,
        ((A y x : ℝ) : ℂ) • (Matrix.single y x (1 : ℂ) * ρ * Matrix.single x y (1 : ℂ)) := by
  ext y₁ y₂
  rw [waveMap_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.single_apply]
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single y₁]
    · simp
    · intro y _ hy; simp [hy]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · simp only [hy, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy1 : y = y₁
    · have hy2 : y ≠ y₂ := fun h ↦ hy (hy1.symm.trans h)
      simp [hy2]
    · simp [hy1]

/-- Proposition 2 (`prop:decpure`, `main.tex:133-135`):
Decohering a pure map `pureMap A` yields `waveMap (entrywiseNormSq A)`. -/
theorem decohere_pureMap {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℂ) :
    decohere (pureMap A) = waveMap (entrywiseNormSq A) := by
  ext ρ y₁ y₂
  rw [waveMap_apply]
  simp only [decohere, CPMap.comp_apply, decoherenceMap_apply, pureMap_apply]
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, entrywiseNormSq_apply,
      decoherenceMap_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      have hsq : A y₁ x * star (A y₁ x) = ((‖A y₁ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc A y₁ x * ρ x x * star (A y₁ x)
          = (A y₁ x * star (A y₁ x)) * ρ x x := by ring
        _ = ((‖A y₁ x‖ ^ 2 : ℝ) : ℂ) * ρ x x := by rw [hsq]
    · intro z _ hz
      simp [hz]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · simp [hy]

theorem waveMap_isDecohered {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0) :
    IsDecohered (waveMap A) :=
  decohere_idem _

/-- Proposition 3a (`prop:wavecomp`, `main.tex:140-142`): `waveMap 1 = decoherenceMap n`. -/
theorem waveMap_one (n : ℕ) :
    waveMap (1 : Matrix (QubitBasis n) (QubitBasis n) ℝ≥0) = decoherenceMap n := by
  ext ρ y₁ y₂
  rw [waveMap_apply, decoherenceMap_apply]
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single y₁]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · simp [hy]

/-- Proposition 3b (`prop:wavecomp`, `main.tex:140-142`):
`waveMap A ⊗ waveMap B = waveMap (A ⊗ B)`. -/
theorem waveMap_tensor {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (QubitBasis m₁) (QubitBasis n₁) ℝ≥0)
    (B : Matrix (QubitBasis m₂) (QubitBasis n₂) ℝ≥0) :
    (waveMap A).tensor (waveMap B) = waveMap (tensorMat A B) := by
  have hsqrt : entrywiseSqrt (tensorMat A B) = tensorMat (entrywiseSqrt A) (entrywiseSqrt B) := by
    ext y x
    simp only [entrywiseSqrt, Matrix.of_apply, tensorMat_apply, NNReal.coe_mul,
      Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul]
  unfold waveMap
  rw [hsqrt, pureMap_tensor, decohere_tensor]

/-- Proposition 3c (`prop:wavecomp`, `main.tex:140-142`):
`waveMap A ∘ waveMap B = waveMap (A * B)`. -/
theorem waveMap_comp {n k m : ℕ}
    (A : Matrix (QubitBasis m) (QubitBasis k) ℝ≥0)
    (B : Matrix (QubitBasis k) (QubitBasis n) ℝ≥0) :
    (waveMap A).comp (waveMap B) = waveMap (A * B) := by
  ext ρ z₁ z₂
  simp only [CPMap.comp_apply, waveMap_apply]
  by_cases hz : z₁ = z₂
  · subst hz
    simp only [↓reduceIte, Matrix.mul_apply, NNReal.coe_sum, NNReal.coe_mul, Complex.ofReal_sum,
      Complex.ofReal_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  · simp [hz]

/-- The `waveMap` embedding is injective (`main.tex:157`). -/
theorem waveMap_injective {n m : ℕ} :
    Function.Injective (waveMap (n := n) (m := m)) := by
  intro A B h
  ext y x
  have hxy := congr_arg (fun f : CPMap n m ↦ f (Matrix.single x x 1) y y) h
  simp only [waveMap_apply, ↓reduceIte, Matrix.single_apply] at hxy
  have hL : (∑ z : QubitBasis n, ((A y z : ℝ) : ℂ) * if x = z ∧ x = z then 1 else 0) =
      ((A y x : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hR : (∑ z : QubitBasis n, ((B y z : ℝ) : ℂ) * if x = z ∧ x = z then 1 else 0) =
      ((B y x : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  rw [hL, hR] at hxy
  exact Complex.ofReal_injective hxy

/-- The all-ones row matrix `1_n ∈ M_{1 × 2^n}(ℝ≥0)` embeds as the discard map `d_n`
(`main.tex:144`). -/
theorem waveMap_allOnesRow (n : ℕ) :
    waveMap (Matrix.of (fun (_ : QubitBasis 0) (_ : QubitBasis n) ↦ (1 : ℝ≥0))) = discardMap n := by
  ext ρ a b
  rw [waveMap_apply, discardMap_apply]
  have hab : a = b := Subsingleton.elim a b
  simp [hab, Matrix.trace]

/-- Every decohered CP map is of the form `waveMap A` for a unique nonnegative real matrix `A`
(`main.tex:144-157`). -/
theorem isDecohered_iff_exists_waveMap {n m : ℕ} (f : CPMap n m) :
    IsDecohered f ↔ ∃ A : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0, f = waveMap A := by
  constructor
  · intro hf
    obtain ⟨k, M, rfl⟩ := cpMap_exists_purification f
    let A : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0 :=
      Matrix.of fun y x ↦ ∑ a : QubitBasis k, entrywiseNormSq M ((splitBasis k m).symm (a, y)) x
    refine ⟨A, ?_⟩
    rw [← (isDecohered_iff _).mp hf]
    ext ρ y₁ y₂
    rw [waveMap_apply]
    simp only [decohere, CPMap.comp_apply, decoherenceMap_apply, partialTraceCP_apply,
      pureMap_apply]
    by_cases hy : y₁ = y₂
    · subst hy
      simp only [↓reduceIte, A, Matrix.of_apply, NNReal.coe_sum, Complex.ofReal_sum,
        entrywiseNormSq_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, decoherenceMap_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        have hsq : M ((splitBasis k m).symm (x, y₁)) a *
            star (M ((splitBasis k m).symm (x, y₁)) a) =
            ((‖M ((splitBasis k m).symm (x, y₁)) a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc M ((splitBasis k m).symm (x, y₁)) a * ρ a a *
              star (M ((splitBasis k m).symm (x, y₁)) a)
            = (M ((splitBasis k m).symm (x, y₁)) a *
                star (M ((splitBasis k m).symm (x, y₁)) a)) * ρ a a := by ring
          _ = ((‖M ((splitBasis k m).symm (x, y₁)) a‖ ^ 2 : ℝ) : ℂ) * ρ a a := by rw [hsq]
      · intro z _ hz
        simp [hz]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · simp [hy]
  · rintro ⟨A, rfl⟩
    exact waveMap_isDecohered A

/-- Bijection between decohered CP maps and `M_{2^m × 2^n}(ℝ≥0)` (`main.tex:157`). -/
theorem existsUnique_waveMap_of_isDecohered {n m : ℕ} {f : CPMap n m} (hf : IsDecohered f) :
    ∃! A : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0, f = waveMap A := by
  obtain ⟨A, rfl⟩ := (isDecohered_iff_exists_waveMap f).mp hf
  exact ⟨A, rfl, fun B hB ↦ (waveMap_injective hB).symm⟩

end Papers.arxiv_2508_04296
