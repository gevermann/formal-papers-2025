module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oluyinka Lindblad, Ezra Guerrero, "Simple
   Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model", arXiv:2512.00278 (v1),
   https://arxiv.org/abs/2512.00278v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2512_00278.Defs

import PaperLib.Analysis.Fourier.CyclicPlancherel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Papers.arxiv_2512_00278.GeneralPerturbation
import Papers.arxiv_2512_00278.Symmetry

/-!
# Exact Bad-Potential Characterization and Probability on 1D Prime-Length Tori

This module formalizes Section 4 (Proposition 4.1) and
Section 1 (Theorem 1.4) of Lindblad and Guerrero
(`arXiv:2512.00278v1`) for 1D prime-length periodic tori `torusGraph (fun _ : Fin 1 ↦ L)` (`L > 2`)
with Bernoulli onsite potential `v x ∈ {1, -1}`:
- `HasReflectionSymmetry` (`∃ j, ∀ i, v (j + i) = v (j - i)`).
- **Proposition 4.1**: `torusGraph_prime_const_of_forall_not_hasSimpleEigenvalues` (universally
  degenerate spectrum implies `v ≡ 1` or `v ≡ -1`),
  `torusGraph_prime_reflection_of_forall_not_hasNonvanishingEigenvectors` (universally vanishing
  eigenvectors implies reflection symmetry), and
  `torusGraph_prime_isBadPotential_iff_reflection` (`IsBadPotential` iff reflection symmetry).
- **Theorem 1.4**: `torusGraph_prime_isBadPotential_prob_eq` (exact bad-potential probability
  `L * (p ^ 2 + (1 - p) ^ 2) ^ ((L - 1) / 2) - (L - 1) * (p ^ L + (1 - p) ^ L)`) and
  `tendsto_torusGraph_prime_isGoodPotential_prob_one` (convergence to `1` as `L → ∞`, `0 < p < 1`).

## Source correspondence

- `Paper.tex` (`arXiv:2512.00278v1`):
  - Section 1, Theorem 1.4.
  - Section 4, Proposition 4.1.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped BigOperators ENNReal Matrix InnerProductSpace Polynomial ZMod

namespace Papers.arxiv_2512_00278

/-! ### Reflection Symmetry on `ZMod L` -/

section ReflectionSymmetry

/-- A function `v : ZMod L → ℝ` has *reflection symmetry* if there exists a center `j : ZMod L`
such that `v (j + i) = v (j - i)` for every `i : ZMod L`. -/
def HasReflectionSymmetry {L : ℕ} (v : ZMod L → ℝ) : Prop :=
  ∃ j : ZMod L, ∀ i : ZMod L, v (j + i) = v (j - i)

theorem hasReflectionSymmetry_def {L : ℕ} (v : ZMod L → ℝ) :
    HasReflectionSymmetry v ↔ ∃ j : ZMod L, ∀ i : ZMod L, v (j + i) = v (j - i) := by
  rw [HasReflectionSymmetry]

end ReflectionSymmetry

/-! ### 1D Torus Reduction and Backward Direction of Proposition 4.1 -/

section TorusReduction

private noncomputable def lapZMod (L : ℕ) : Matrix (ZMod L) (ZMod L) ℝ :=
  fun r s ↦ if r = s then 2 else if s = r + 1 ∨ s = r - 1 then -1 else 0

private lemma lapZMod_isHermitian (L : ℕ) : (lapZMod L).IsHermitian := by
  ext r s; simp only [Matrix.conjTranspose_apply, star_trivial, lapZMod]; by_cases hrs : r = s
  · subst hrs; simp
  · have hsr : s ≠ r := Ne.symm hrs; simp only [hrs, hsr, ↓reduceIte]
    have hiff : (r = s + 1 ∨ r = s - 1) ↔ (s = r + 1 ∨ s = r - 1) := by
      constructor <;> (rintro (rfl | rfl); exact Or.inr (by ring); exact Or.inl (by ring))
    by_cases h : s = r + 1 ∨ s = r - 1
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]

private lemma diagonal_isHermitian_zmod {n : Type*} [DecidableEq n] (u : n → ℝ) :
    (Matrix.diagonal u).IsHermitian := by
  ext r s; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

private lemma zmod_one_ne_zero {L : ℕ} (hL : 2 < L) : (1 : ZMod L) ≠ 0 := fun h0 ↦ by
  have := Nat.le_of_dvd zero_lt_one ((ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h0)); omega

private lemma zmod_two_ne_zero {L : ℕ} (hL : 2 < L) : (2 : ZMod L) ≠ 0 := fun h0 ↦ by
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 L).mp (by simpa using h0)); omega

private lemma zmod_self_ne_neg {L : ℕ} [Fact L.Prime] (hL : 2 < L) {r : ZMod L}
    (hr0 : r ≠ 0) : r ≠ -r := fun h ↦ zmod_two_ne_zero hL (by
  have h2r : (2 : ZMod L) * r = 0 := by
    calc (2 : ZMod L) * r = r + r := two_mul r
      _ = 0 := by nth_rw 2 [h]; exact add_neg_cancel r
  exact (mul_eq_zero.mp h2r).resolve_right hr0)

private lemma torusGraph_finOne_lapMatrix_eq {L : ℕ} [NeZero L] (hL : 2 < L)
    (x y : TorusVertex (fun _ : Fin 1 ↦ L)) :
    ((torusGraph (fun _ : Fin 1 ↦ L)).lapMatrix ℝ) x y = lapZMod L (x 0) (y 0) := by
  classical
  have h10 := zmod_one_ne_zero hL; have h20 := zmod_two_ne_zero hL
  have h1m1 : x 0 + 1 ≠ x 0 - 1 := fun h ↦
    h20 (by rw [show (2 : ZMod L) = (x 0 + 1) - (x 0 - 1) by ring, h, sub_self])
  let xPlus : TorusVertex (fun _ : Fin 1 ↦ L) := fun _ ↦ x 0 + 1
  let xMinus : TorusVertex (fun _ : Fin 1 ↦ L) := fun _ ↦ x 0 - 1
  have hadj_iff : ∀ z : TorusVertex (fun _ : Fin 1 ↦ L),
      (torusGraph (fun _ : Fin 1 ↦ L)).Adj x z ↔ z = xPlus ∨ z = xMinus := fun z ↦ by
    rw [torusGraph_adj_iff]; constructor
    · rintro ⟨_, i, h | h⟩
      · fin_cases i; left; ext j; fin_cases j; simpa [xPlus] using congrFun h 0
      · fin_cases i; right; ext j; fin_cases j; simpa [xMinus] using congrFun h 0
    · rintro (rfl | rfl)
      · exact ⟨fun h ↦ h10 (by simpa [xPlus] using congrFun h 0), 0,
          Or.inl (by ext j; fin_cases j; simp [xPlus])⟩
      · refine ⟨fun h ↦ h10 ?_, 0, Or.inr (by ext j; fin_cases j; simp [xMinus])⟩
        have h0 := congrFun h 0; simp only [xMinus] at h0
        rw [show (1 : ZMod L) = x 0 - (x 0 - 1) by ring, ← h0, sub_self]
  have hdeg : (torusGraph (fun _ : Fin 1 ↦ L)).degree x = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      show (torusGraph (fun _ : Fin 1 ↦ L)).neighborFinset x = {xPlus, xMinus} from
        Finset.ext fun z ↦ by simp [hadj_iff z],
      Finset.card_pair (fun h ↦ h1m1 (congrFun h 0))]
  by_cases hxy : x = y
  · subst hxy
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg, lapZMod]
  · have hxy0 : x 0 ≠ y 0 := fun h0 ↦ hxy (by ext i; fin_cases i; exact h0)
    have hadj0 : (torusGraph (fun _ : Fin 1 ↦ L)).Adj x y ↔ y 0 = x 0 + 1 ∨ y 0 = x 0 - 1 := by
      rw [hadj_iff]; exact ⟨fun h ↦ h.elim (fun h1 ↦ by subst h1; exact Or.inl rfl)
          (fun h2 ↦ by subst h2; exact Or.inr rfl),
        fun h ↦ h.elim (fun h1 ↦ Or.inl (by ext i; fin_cases i; exact h1))
          (fun h2 ↦ Or.inr (by ext i; fin_cases i; exact h2))⟩
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.sub_apply, Matrix.diagonal_apply, hxy, ↓reduceIte, zero_sub, lapZMod, hxy0]
    by_cases hadj : (torusGraph (fun _ : Fin 1 ↦ L)).Adj x y <;> simp [hadj, hadj0.mp, mt hadj0.mpr]

private def torusFinOneEquiv (L : ℕ) : TorusVertex (fun _ : Fin 1 ↦ L) ≃ ZMod L where
  toFun x := x 0; invFun a := fun _ ↦ a
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl

private lemma torus_pencil_mulVec_comp {L : ℕ} [NeZero L] (hL : 2 < L)
    (v : TorusVertex (fun _ : Fin 1 ↦ L) → ℝ) (t : ℝ) (φ : ZMod L → ℝ)
    (x : TorusVertex (fun _ : Fin 1 ↦ L)) :
    (pencil ((torusGraph (fun _ : Fin 1 ↦ L)).lapMatrix ℝ) (Matrix.diagonal v) t *ᵥ
      (φ ∘ torusFinOneEquiv L)) x =
      (pencil (lapZMod L) (Matrix.diagonal (fun a : ZMod L ↦ v (fun _ ↦ a))) t *ᵥ φ)
        (torusFinOneEquiv L x) := by
  let e := torusFinOneEquiv L; have hentry : ∀ a b,
      pencil ((torusGraph (fun _ : Fin 1 ↦ L)).lapMatrix ℝ) (Matrix.diagonal v) t a b =
        pencil (lapZMod L) (Matrix.diagonal (fun c : ZMod L ↦ v (fun _ ↦ c))) t (e a) (e b) := by
    intro a b; simp only [pencil_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      torusGraph_finOne_lapMatrix_eq hL, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp only [e, torusFinOneEquiv, Equiv.coe_fn_mk, ↓reduceIte]
      congr 3; ext i; fin_cases i; rfl
    · have hab' : ¬ (e a = e b) := e.injective.ne hab
      simp only [hab, hab', ↓reduceIte, mul_zero, add_zero]; rfl
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hentry]; exact e.sum_comp fun b ↦
    pencil (lapZMod L) (Matrix.diagonal (fun c : ZMod L ↦ v (fun _ ↦ c))) t (e x) b * φ b

private lemma torus_pencil_mulVec_comp_symm {L : ℕ} [NeZero L] (hL : 2 < L)
    (v : TorusVertex (fun _ : Fin 1 ↦ L) → ℝ) (t : ℝ)
    (u : TorusVertex (fun _ : Fin 1 ↦ L) → ℝ) (μ : ℝ)
    (hu : pencil ((torusGraph (fun _ : Fin 1 ↦ L)).lapMatrix ℝ) (Matrix.diagonal v) t *ᵥ u =
      μ • u) :
    pencil (lapZMod L) (Matrix.diagonal (fun a : ZMod L ↦ v (fun _ ↦ a))) t *ᵥ
      (u ∘ (torusFinOneEquiv L).symm) = μ • (u ∘ (torusFinOneEquiv L).symm) := by
  let e := torusFinOneEquiv L; ext k
  have hm := torus_pencil_mulVec_comp hL v t (u ∘ e.symm) (e.symm k)
  rw [show (u ∘ e.symm) ∘ e = u from funext fun x ↦ by simp [e], Equiv.apply_symm_apply] at hm
  rw [← hm, congrFun hu (e.symm k)]; rfl

private lemma hasSimpleEigenvalues_torus_finOne_iff {L : ℕ} [NeZero L] (hL : 2 < L)
    (v : TorusVertex (fun _ : Fin 1 ↦ L) → ℝ) (t : ℝ) :
    HasSimpleEigenvalues
      (pencil ((torusGraph (fun _ : Fin 1 ↦ L)).lapMatrix ℝ) (Matrix.diagonal v) t) ↔
      HasSimpleEigenvalues
        (pencil (lapZMod L) (Matrix.diagonal (fun a : ZMod L ↦ v (fun _ ↦ a))) t) := by
  let e := torusFinOneEquiv L; simp only [hasSimpleEigenvalues_def]; constructor
  · intro h μ u w hu hw; obtain ⟨a, b, hab, hlin⟩ := h μ (u ∘ e) (w ∘ e)
      (by ext x; rw [torus_pencil_mulVec_comp hL, hu]; rfl)
      (by ext x; rw [torus_pencil_mulVec_comp hL, hw]; rfl)
    exact ⟨a, b, hab, by ext k; simpa [e] using congrFun hlin (e.symm k)⟩
  · intro h μ u w hu hw; obtain ⟨a, b, hab, hlin⟩ := h μ (u ∘ e.symm) (w ∘ e.symm)
      (torus_pencil_mulVec_comp_symm hL v t u μ hu) (torus_pencil_mulVec_comp_symm hL v t w μ hw)
    exact ⟨a, b, hab, by ext x; simpa [e] using congrFun hlin (e x)⟩

private lemma hasNonvanishingEigenvectors_torus_finOne_iff {L : ℕ} [NeZero L] (hL : 2 < L)
    (v : TorusVertex (fun _ : Fin 1 ↦ L) → ℝ) (t : ℝ) :
    HasNonvanishingEigenvectors
      (pencil ((torusGraph (fun _ : Fin 1 ↦ L)).lapMatrix ℝ) (Matrix.diagonal v) t) ↔
      HasNonvanishingEigenvectors
        (pencil (lapZMod L) (Matrix.diagonal (fun a : ZMod L ↦ v (fun _ ↦ a))) t) := by
  let e := torusFinOneEquiv L; simp only [hasNonvanishingEigenvectors_def]; constructor
  · intro h μ φ hφ0 hφ k
    have hc0 : φ ∘ e ≠ 0 := fun h0 ↦ hφ0 (by ext a; simpa [e] using congrFun h0 (e.symm a))
    simpa [e] using h μ (φ ∘ e) hc0 (by ext x; rw [torus_pencil_mulVec_comp hL, hφ]; rfl) (e.symm k)
  · intro h μ φ hφ0 hφ x
    have hc0 : φ ∘ e.symm ≠ 0 := fun h0 ↦ hφ0 (by ext y; simpa [e] using congrFun h0 (e y))
    simpa [e] using h μ (φ ∘ e.symm) hc0 (torus_pencil_mulVec_comp_symm hL v t φ μ hφ) (e x)

private lemma permMatrix_mul_apply_eq {n α : Type*} [Fintype n] [DecidableEq n] [Semiring α]
    (σ : Equiv.Perm n) (M : Matrix n n α) (r s : n) : (σ.permMatrix α * M) r s = M (σ r) s := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Matrix.mul_apply, Option.mem_def, Option.some.injEq]
  exact (Finset.sum_eq_single (σ r) (fun _ _ hx ↦ by simp [Ne.symm hx])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp)

private lemma mul_permMatrix_apply_eq {n α : Type*} [Fintype n] [DecidableEq n] [Semiring α]
    (σ : Equiv.Perm n) (M : Matrix n n α) (r s : n) :
    (M * σ.permMatrix α) r s = M r (σ.symm s) := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Matrix.mul_apply, Option.mem_def, Option.some.injEq]
  exact (Finset.sum_eq_single (σ.symm s)
    (fun x _ hx ↦ by
      simp [show σ x ≠ s from fun h ↦ hx (σ.injective (h.trans (σ.apply_symm_apply s).symm))])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp)

private lemma isBadPair_lapZMod_of_reflection {L : ℕ} [NeZero L] (hL : 2 < L) (hodd : Odd L)
    {u : ZMod L → ℝ} (hrefl : HasReflectionSymmetry u) :
    IsBadPair (lapZMod L) (Matrix.diagonal u) := by
  obtain ⟨j, hj⟩ := hrefl; have hrefl_sub : ∀ x : ZMod L, u (2 * j - x) = u x := fun x ↦ by
    have h := hj (x - j)
    rw [show j + (x - j) = x by ring, show j - (x - j) = 2 * j - x by ring] at h; exact h.symm
  let σ : Equiv.Perm (ZMod L) :=
    { toFun := fun x ↦ 2 * j - x
      invFun := fun x ↦ 2 * j - x
      left_inv := fun x ↦ sub_sub_cancel (2 * j) x
      right_inv := fun x ↦ sub_sub_cancel (2 * j) x }
  have hσ1 : σ ≠ 1 := fun h1 ↦ zmod_two_ne_zero hL (by
    have h := DFunLike.congr_fun h1 (j + 1); simp only [σ, Equiv.coe_fn_mk, Equiv.Perm.coe_one,
      id_eq] at h; rw [show (2 : ZMod L) = (j + 1) - (2 * j - (j + 1)) by ring, h, sub_self])
  have hσ_lap : σ.permMatrix ℝ * lapZMod L = lapZMod L * σ.permMatrix ℝ := by
    ext r s; rw [permMatrix_mul_apply_eq, mul_permMatrix_apply_eq]; simp only [lapZMod]
    have hiff1 : σ r = s ↔ r = σ.symm s := (Equiv.eq_symm_apply σ).symm
    have hiff2 : (s = σ r + 1 ∨ s = σ r - 1) ↔ (σ.symm s = r + 1 ∨ σ.symm s = r - 1) := by
      simp only [σ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; constructor
      · rintro (rfl | rfl)
        · exact Or.inr (by ring)
        · exact Or.inl (by ring)
      · rintro (h | h)
        · right; rw [← sub_sub_cancel (2 * j) s, h]; ring
        · left; rw [← sub_sub_cancel (2 * j) s, h]; ring
    by_cases h1 : σ r = s
    · simp [hiff1.mp h1]
    · have h1' : r ≠ σ.symm s := fun hc ↦ h1 (hiff1.mpr hc); simp only [h1, h1', ↓reduceIte]
      by_cases h2 : s = σ r + 1 ∨ s = σ r - 1
      · simp [h2, hiff2.mp h2]
      · have h2' : ¬ (σ.symm s = r + 1 ∨ σ.symm s = r - 1) := fun hc ↦ h2 (hiff2.mpr hc)
        simp [h2, h2']
  have hσ_diag : σ.permMatrix ℝ * Matrix.diagonal u = Matrix.diagonal u * σ.permMatrix ℝ := by
    ext r s; rw [permMatrix_mul_apply_eq, mul_permMatrix_apply_eq]
    simp only [Matrix.diagonal_apply]
    have hiff1 : σ r = s ↔ r = σ.symm s := (Equiv.eq_symm_apply σ).symm; by_cases h1 : σ r = s
    · simp only [hiff1.mp h1, ↓reduceIte]; rw [← h1]
      simp only [σ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, sub_sub_cancel]; exact hrefl_sub r
    · have h1' : r ≠ σ.symm s := fun hc ↦ h1 (hiff1.mpr hc); simp [h1, h1']
  exact isBadPair_of_commute_perm_of_odd (by rw [ZMod.card]; exact hodd)
    (lapZMod_isHermitian L) (diagonal_isHermitian_zmod u) hσ1 hσ_lap hσ_diag

end TorusReduction

/-! ### Primitive Roots of Unity and Cyclotomic Minimal Polynomials over `ℚ` -/

section CyclotomicReduction

private lemma stdAddChar_one_isPrimitiveRoot {L : ℕ} [NeZero L] (hL : 2 < L) :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod L)) L := by
  rw [show (1 : ZMod L) = ((1 : ℤ) : ZMod L) by simp, ZMod.stdAddChar_coe]
  simpa using Complex.isPrimitiveRoot_exp L (by omega)

private lemma stdAddChar_natCast_eq_pow {L : ℕ} [NeZero L] (m : ℕ) :
    ZMod.stdAddChar (m : ZMod L) = (ZMod.stdAddChar (1 : ZMod L)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_add, Nat.cast_one, AddChar.map_add_eq_mul, ih, pow_succ]

private lemma stdAddChar_isPrimitiveRoot_of_prime {L : ℕ} [NeZero L] (hL : 2 < L) (hp : L.Prime)
    {k : ZMod L} (hk : k ≠ 0) : IsPrimitiveRoot (ZMod.stdAddChar k) L := by
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk ((ZMod.val_eq_zero k).mp h0)
  rw [← ZMod.natCast_zmod_val k, stdAddChar_natCast_eq_pow]
  exact (stdAddChar_one_isPrimitiveRoot hL).pow_of_coprime k.val
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hkpos (ZMod.val_lt k))).symm

private lemma finset_sum_poly_coeff {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma rat_sum_root_pow_eq_zero_iff_const {L : ℕ} (hp : L.Prime) [Fact L.Prime] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ L) (c : ℕ → ℚ) :
    (∑ m ∈ Finset.range L, (c m : ℂ) * ζ ^ m) = 0 ↔ ∀ m < L, c m = c 0 := by
  have hLpos : 0 < L := hp.pos; let Φ : ℚ[X] := ∑ m ∈ Finset.range L, Polynomial.X ^ m
  have hmin : minpoly ℚ ζ = Φ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hLpos, Polynomial.cyclotomic_prime ℚ L]
  constructor
  · intro hsum; let P : ℚ[X] := ∑ m ∈ Finset.range L, Polynomial.C (c m) * Polynomial.X ^ m
    have haeval : Polynomial.aeval ζ P = 0 := by simpa [P, Polynomial.aeval_X_pow] using hsum
    obtain ⟨Q, hPQ⟩ : Φ ∣ P := hmin ▸ minpoly.dvd ℚ ζ haeval
    have hΦ_coeff : ∀ k : ℕ, Φ.coeff k = if k < L then 1 else 0 := by
      intro k; simp only [Φ, finset_sum_poly_coeff, Polynomial.coeff_X_pow]; by_cases hk : k < L
      · rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro m _ hm; simp [Ne.symm hm]
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
      · simp only [hk, ↓reduceIte]; exact Finset.sum_eq_zero fun m hm ↦ by
          have := Finset.mem_range.mp hm; simp [show k ≠ m by omega]
    have hΦ_deg : Φ.natDegree = L - 1 := by
      apply le_antisymm
      · refine (Polynomial.natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun m hm ↦
          (Polynomial.natDegree_X_pow_le m).trans (by have := Finset.mem_range.mp hm; omega)⟩
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hΦ_coeff]; simp [show L - 1 < L by omega])
    have hP_deg : P.natDegree ≤ L - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun m hm ↦ (Polynomial.natDegree_C_mul_X_pow_le (c m) m).trans
          (by have := Finset.mem_range.mp hm; omega)⟩
    have hQ_const : Q = Polynomial.C (Q.coeff 0) := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hΦ0 : Φ ≠ 0 := fun h0 ↦ by
          have := hΦ_coeff (L - 1); rw [h0] at this; simp [show L - 1 < L by omega] at this
        have hdeg_mul := Polynomial.natDegree_mul hΦ0 hQ0; rw [← hPQ, hΦ_deg] at hdeg_mul
        exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hP_coeff : ∀ m < L, P.coeff m = c m := fun m hm ↦ by
      simp only [P, finset_sum_poly_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single m]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
    have hcm : ∀ m < L, c m = Q.coeff 0 := fun m hm ↦ by
      rw [← hP_coeff m hm, hPQ, hQ_const, Polynomial.coeff_mul_C, hΦ_coeff]; simp [hm]
    intro m hm; rw [hcm m hm, hcm 0 hLpos]
  · intro hconst
    calc ∑ m ∈ Finset.range L, (c m : ℂ) * ζ ^ m = (c 0 : ℂ) * ∑ m ∈ Finset.range L, ζ ^ m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m hm ↦ by
            rw [hconst m (Finset.mem_range.mp hm)]
      _ = 0 := by rw [hζ.geom_sum_eq_zero (by have := hp.two_le; omega), mul_zero]

end CyclotomicReduction

/-! ### Unitary DFT Conjugation and First-Order Perturbation Analysis -/

section FourierPerturbation

private noncomputable def dftMat (L : ℕ) [NeZero L] : Matrix (ZMod L) (ZMod L) ℂ :=
  fun r s ↦ (Real.sqrt L : ℂ)⁻¹ * ZMod.stdAddChar (-(r * s))

private lemma stdAddChar_neg_eq_star {L : ℕ} [NeZero L] (a : ZMod L) :
    ZMod.stdAddChar (-a) = star (ZMod.stdAddChar a) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_def]
  have hn := (ZMod.stdAddChar (N := L)).norm_apply a; rw [Complex.normSq_eq_norm_sq, hn]; simp

private lemma dftMat_conjTranspose_apply (L : ℕ) [NeZero L] (j k : ZMod L) :
    (dftMat L)ᴴ j k = (Real.sqrt L : ℂ)⁻¹ * ZMod.stdAddChar (j * k) := by
  rw [Matrix.conjTranspose_apply, dftMat, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_ofReal, ← Complex.star_def, ← stdAddChar_neg_eq_star, neg_neg, mul_comm k j,
    mul_comm]

private lemma dftMat_mulVec_ofLp {L : ℕ} [NeZero L] (x : EuclideanSpace ℂ (ZMod L)) :
    dftMat L *ᵥ x.ofLp = (ZMod.unitaryDFT L x).ofLp := by
  ext r; rw [ZMod.unitaryDFT_apply, ZMod.dft_apply, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, dftMat]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm r i, mul_assoc]

private lemma dftMat_conjTranspose_mulVec_ofLp {L : ℕ} [NeZero L]
    (y : EuclideanSpace ℂ (ZMod L)) :
    (dftMat L)ᴴ *ᵥ y.ofLp = ((ZMod.unitaryDFT L).symm y).ofLp := by
  have hsqrt_sq : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg L)
  ext j; rw [ZMod.unitaryDFT_symm_apply, ZMod.invDFT_apply]
  simp only [Matrix.mulVec, dotProduct, dftMat_conjTranspose_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_comm k j]
  have hscal : (Real.sqrt L : ℂ)⁻¹ = (Real.sqrt L : ℂ) * (L : ℂ)⁻¹ := by
    rw [← hsqrt_sq, mul_inv, ← mul_assoc, mul_inv_cancel₀
      (by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos L))).ne'), one_mul]
  rw [hscal]; ring

private lemma matrix_eq_one_of_mulVec_ofLp {L : ℕ} [NeZero L]
    (M : Matrix (ZMod L) (ZMod L) ℂ) (h : ∀ v : EuclideanSpace ℂ (ZMod L), M *ᵥ v.ofLp = v.ofLp) :
    M = 1 := by
  ext r s; have hvec := congrFun (h (EuclideanSpace.single s (1 : ℂ))) r
  rw [show (EuclideanSpace.single s (1 : ℂ)).ofLp = Pi.single s (1 : ℂ) from
      funext fun a ↦ by simp [EuclideanSpace.single, Pi.single_apply],
    Matrix.mulVec_single_one] at hvec
  simpa [Matrix.one_apply, Pi.single_apply] using hvec

private lemma dftMat_mul_conjTranspose {L : ℕ} [NeZero L] : dftMat L * (dftMat L)ᴴ = 1 :=
  matrix_eq_one_of_mulVec_ofLp _ fun _ ↦ by
    rw [← Matrix.mulVec_mulVec, dftMat_conjTranspose_mulVec_ofLp, dftMat_mulVec_ofLp,
      LinearIsometryEquiv.apply_symm_apply]

private lemma dftMat_conjTranspose_mul {L : ℕ} [NeZero L] : (dftMat L)ᴴ * dftMat L = 1 :=
  matrix_eq_one_of_mulVec_ofLp _ fun _ ↦ by
    rw [← Matrix.mulVec_mulVec, dftMat_mulVec_ofLp, dftMat_conjTranspose_mulVec_ofLp,
      LinearIsometryEquiv.symm_apply_apply]

private noncomputable def lapEigVal {L : ℕ} [NeZero L] (r : ZMod L) : ℝ :=
  (2 - ZMod.stdAddChar r - ZMod.stdAddChar (-r)).re

private lemma lapEigVal_ofReal {L : ℕ} [NeZero L] (r : ZMod L) :
    (lapEigVal r : ℂ) = 2 - ZMod.stdAddChar r - ZMod.stdAddChar (-r) := by
  apply Complex.ext
  · simp [lapEigVal]
  · simp only [Complex.ofReal_im, Complex.sub_im]; have h2 : (2 : ℂ).im = 0 := rfl
    have hstar := congrArg Complex.im (stdAddChar_neg_eq_star r)
    simp only [Complex.star_def, Complex.conj_im] at hstar; linarith

private lemma lapEigVal_eq_iff {L : ℕ} [NeZero L] (r s : ZMod L) :
    lapEigVal r = lapEigVal s ↔ s = r ∨ s = -r := by
  rw [← Complex.ofReal_inj, lapEigVal_ofReal, lapEigVal_ofReal]
  let z₁ : ℂ := ZMod.stdAddChar r; let z₂ : ℂ := ZMod.stdAddChar s
  have hzne : ∀ x : ZMod L, ZMod.stdAddChar x ≠ 0 := fun x h0 ↦ by
    have hn := (ZMod.stdAddChar (N := L)).norm_apply x
    rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hz₁ : z₁ ≠ 0 := hzne r; have hz₂ : z₂ ≠ 0 := hzne s
  change 2 - z₁ - ZMod.stdAddChar (-r) = 2 - z₂ - ZMod.stdAddChar (-s) ↔ _
  rw [AddChar.map_neg_eq_inv _ r, AddChar.map_neg_eq_inv _ s]
  have hprod : (z₁ - z₂) * (z₁ * z₂ - 1) = 0 ↔ 2 - z₁ - z₁⁻¹ = 2 - z₂ - z₂⁻¹ := by
    have hid : (z₁ - z₂) * (z₁ * z₂ - 1) =
        -(z₁ * z₂) * ((2 - z₁ - z₁⁻¹) - (2 - z₂ - z₂⁻¹)) := by field_simp [hz₁, hz₂]; ring
    rw [hid, mul_eq_zero, neg_eq_zero, mul_eq_zero, sub_eq_zero]; simp [hz₁, hz₂]
  rw [← hprod, mul_eq_zero, sub_eq_zero, sub_eq_zero]; constructor
  · rintro (h | h)
    · exact Or.inl (ZMod.injective_stdAddChar h).symm
    · right; have hadd : ZMod.stdAddChar (r + s) = ZMod.stdAddChar (0 : ZMod L) := by
        rw [AddChar.map_add_eq_mul, AddChar.map_zero_eq_one]; exact h
      exact eq_neg_of_add_eq_zero_right (ZMod.injective_stdAddChar hadd)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right; change ZMod.stdAddChar r * ZMod.stdAddChar (-r) = 1
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private lemma dftMat_conj_lapZMod {L : ℕ} [NeZero L] (hL : 2 < L) :
    dftMat L * (lapZMod L).map (algebraMap ℝ ℂ) * (dftMat L)ᴴ =
      Matrix.diagonal (fun r : ZMod L ↦ (lapEigVal r : ℂ)) := by
  have h10 := zmod_one_ne_zero hL; have h20 := zmod_two_ne_zero hL
  have h1m1 : ∀ j : ZMod L, j + 1 ≠ j - 1 := fun j h ↦
    h20 (by rw [show (2 : ZMod L) = (j + 1) - (j - 1) by ring, h, sub_self])
  have hrow : ∀ (j s : ZMod L), ((lapZMod L).map (algebraMap ℝ ℂ) * (dftMat L)ᴴ) j s =
        (dftMat L)ᴴ j s * (lapEigVal s : ℂ) := by
    intro j s; simp only [Matrix.mul_apply, Matrix.map_apply, Complex.coe_algebraMap, lapZMod]
    have hsum : ∑ k : ZMod L,
        ((if j = k then (2 : ℝ) else if k = j + 1 ∨ k = j - 1 then -1 else 0 : ℝ) : ℂ) *
          (dftMat L)ᴴ k s = 2 * (dftMat L)ᴴ j s - (dftMat L)ᴴ (j + 1) s -
            (dftMat L)ᴴ (j - 1) s := by
      have hne_p : j ≠ j + 1 := fun h ↦ h10 (by simpa using h.symm)
      have hne_m : j ≠ j - 1 := fun h ↦ h10 (by
        calc (1 : ZMod L) = j - (j - 1) := by ring
          _ = 0 := by nth_rw 1 [← h]; exact sub_self j)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        show ((if j = j then (2 : ℝ) else if j = j + 1 ∨ j = j - 1 then -1 else 0 : ℝ) : ℂ) *
          (dftMat L)ᴴ j s = 2 * (dftMat L)ᴴ j s by simp]
      have hm1 : j + 1 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne_p.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hm1, show ((if j = j + 1 then (2 : ℝ) else
          if j + 1 = j + 1 ∨ j + 1 = j - 1 then -1 else 0 : ℝ) : ℂ) *
          (dftMat L)ᴴ (j + 1) s = -(dftMat L)ᴴ (j + 1) s by simp [hne_p]]
      have hm2 : j - 1 ∈ (Finset.univ.erase j).erase (j + 1) :=
        Finset.mem_erase.mpr ⟨(h1m1 j).symm, Finset.mem_erase.mpr ⟨hne_m.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hm2, show ((if j = j - 1 then (2 : ℝ) else
          if j - 1 = j + 1 ∨ j - 1 = j - 1 then -1 else 0 : ℝ) : ℂ) *
          (dftMat L)ᴴ (j - 1) s = -(dftMat L)ᴴ (j - 1) s by simp [hne_m]]
      have hrest : ∑ k ∈ ((Finset.univ.erase j).erase (j + 1)).erase (j - 1),
          ((if j = k then (2 : ℝ) else if k = j + 1 ∨ k = j - 1 then -1 else 0 : ℝ) : ℂ) *
            (dftMat L)ᴴ k s = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_erase] at hk; simp [Ne.symm hk.2.2.1, hk.2.1, hk.1]
      rw [hrest]; ring
    rw [hsum, lapEigVal_ofReal]; simp only [dftMat_conjTranspose_apply]
    rw [show ZMod.stdAddChar ((j + 1) * s) = ZMod.stdAddChar (j * s) * ZMod.stdAddChar s by
        rw [add_mul, one_mul, AddChar.map_add_eq_mul],
      show ZMod.stdAddChar ((j - 1) * s) = ZMod.stdAddChar (j * s) * ZMod.stdAddChar (-s) by
        rw [sub_mul, one_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]]; ring
  ext r s; rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hsum : ∑ j : ZMod L, dftMat L r j * ((lapZMod L).map (algebraMap ℝ ℂ) * (dftMat L)ᴴ) j s =
      (dftMat L * (dftMat L)ᴴ) r s * (lapEigVal s : ℂ) := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow, mul_assoc]
  rw [hsum, dftMat_mul_conjTranspose, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs]

private noncomputable def potentialFourierMat {L : ℕ} [NeZero L] (u : ZMod L → ℝ) :
    Matrix (ZMod L) (ZMod L) ℂ :=
  fun r s ↦ (L : ℂ)⁻¹ * ∑ j : ZMod L, (u j : ℂ) * ZMod.stdAddChar (j * (s - r))

private lemma dftMat_conj_diagonal {L : ℕ} [NeZero L] (u : ZMod L → ℝ) :
    dftMat L * (Matrix.diagonal u).map (algebraMap ℝ ℂ) * (dftMat L)ᴴ = potentialFourierMat u := by
  have hsqrt_sq : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg L)
  ext r s
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply, Complex.coe_algebraMap,
    dftMat, dftMat_conjTranspose_apply, potentialFourierMat]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]; have hchar : ZMod.stdAddChar (-(r * j)) * ZMod.stdAddChar (j * s) =
        ZMod.stdAddChar (j * (s - r)) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have hscal : (Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹ = (L : ℂ)⁻¹ := by
      rw [← mul_inv, hsqrt_sq]
    calc (Real.sqrt L : ℂ)⁻¹ * ZMod.stdAddChar (-(r * j)) * (u j : ℂ) *
            ((Real.sqrt L : ℂ)⁻¹ * ZMod.stdAddChar (j * s))
        = ((Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹) *
            ((u j : ℂ) * (ZMod.stdAddChar (-(r * j)) * ZMod.stdAddChar (j * s))) := by ring
      _ = (L : ℂ)⁻¹ * ((u j : ℂ) * ZMod.stdAddChar (j * (s - r))) := by rw [hscal, hchar]
  · intro k _ hk; simp [hk]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

private lemma potentialFourierMat_diag_const {L : ℕ} [NeZero L] (u : ZMod L → ℝ) (r : ZMod L) :
    potentialFourierMat u r r = potentialFourierMat u 0 0 := by simp [potentialFourierMat]

private lemma potentialFourierMat_diag_im {L : ℕ} [NeZero L] (u : ZMod L → ℝ) :
    (potentialFourierMat u 0 0).im = 0 := by
  have heq : potentialFourierMat u 0 0 = (((L : ℝ)⁻¹ * ∑ j : ZMod L, u j : ℝ) : ℂ) := by
    simp [potentialFourierMat]
  rw [heq, Complex.ofReal_im]

private lemma potentialFourierMat_conj_symm {L : ℕ} [NeZero L] (u : ZMod L → ℝ) (r s : ZMod L) :
    potentialFourierMat u r s = star (potentialFourierMat u s r) := by
  simp only [potentialFourierMat, star_mul', star_inv₀, map_sum, Complex.star_def,
    Complex.conj_natCast]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, ← stdAddChar_neg_eq_star]
  congr 1; exact congrArg ZMod.stdAddChar (by ring)

private noncomputable def pmOneToRat (x : ℝ) : ℚ := if x = 1 then 1 else -1

private lemma pmOneToRat_cast_complex {x : ℝ} (hx : x = 1 ∨ x = -1) :
    (pmOneToRat x : ℂ) = (x : ℂ) := by
  rcases hx with h1 | hm1
  · simp [pmOneToRat, h1]
  · simp [pmOneToRat, hm1]; norm_num

private lemma sum_range_zmod_eq_univ {L : ℕ} [NeZero L] {M : Type*} [AddCommMonoid M]
    (f : ZMod L → M) : ∑ m ∈ Finset.range L, f (m : ZMod L) = ∑ j : ZMod L, f j := by
  rw [← Finset.sum_bij (fun m (_ : m ∈ Finset.range L) ↦ (m : ZMod L))]
  · intro m _; exact Finset.mem_univ _
  · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_range] at hm₁ hm₂
    rw [← ZMod.val_natCast_of_lt hm₁, ← ZMod.val_natCast_of_lt hm₂, heq]
  · intro j _; exact ⟨j.val, Finset.mem_range.mpr (ZMod.val_lt j), ZMod.natCast_zmod_val j⟩
  · intro _ _; rfl

private lemma potentialFourierMat_eq_zero_iff_const {L : ℕ} [NeZero L] (hL : 2 < L)
    (hp : L.Prime) [Fact L.Prime] {u : ZMod L → ℝ} (hu : ∀ x, u x = 1 ∨ u x = -1)
    {k : ZMod L} (hk : k ≠ 0) :
    potentialFourierMat u (-k) k = 0 ↔ ∀ x : ZMod L, u x = u 0 := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hζ := stdAddChar_isPrimitiveRoot_of_prime hL hp (mul_ne_zero (zmod_two_ne_zero hL) hk)
  have hsum_eq : ∑ j : ZMod L, (u j : ℂ) * ZMod.stdAddChar (j * (k - -k)) =
      ∑ m ∈ Finset.range L, (pmOneToRat (u (m : ZMod L)) : ℂ) * (ZMod.stdAddChar (2 * k)) ^ m := by
    rw [show ∑ m ∈ Finset.range L,
          (pmOneToRat (u (m : ZMod L)) : ℂ) * (ZMod.stdAddChar (2 * k)) ^ m =
        ∑ m ∈ Finset.range L, (pmOneToRat (u (m : ZMod L)) : ℂ) *
          (ZMod.stdAddChar (2 * k)) ^ (m : ZMod L).val from
      Finset.sum_congr rfl fun m hm ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)],
      sum_range_zmod_eq_univ fun j ↦ (pmOneToRat (u j) : ℂ) * (ZMod.stdAddChar (2 * k)) ^ j.val]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pmOneToRat_cast_complex (hu j)]; congr 1
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]; congr 1; ring
  simp only [potentialFourierMat, mul_eq_zero, inv_eq_zero, hL0, false_or, hsum_eq]
  rw [rat_sum_root_pow_eq_zero_iff_const hp hζ (fun m ↦ pmOneToRat (u (m : ZMod L)))]
  simp only [Nat.cast_zero]; constructor
  · intro hall x; have h := hall x.val (ZMod.val_lt x); rw [ZMod.natCast_zmod_val] at h
    have hx := pmOneToRat_cast_complex (hu x); have h0 := pmOneToRat_cast_complex (hu 0)
    rw [h] at hx; exact Complex.ofReal_inj.mp (hx.symm.trans h0)
  · intro hconst m _; have hm := hconst (m : ZMod L)
    have h1 := pmOneToRat_cast_complex (hu (m : ZMod L))
    have h0 := pmOneToRat_cast_complex (hu 0)
    exact Rat.cast_injective (show ((pmOneToRat (u (m : ZMod L)) : ℚ) : ℂ) =
      ((pmOneToRat (u 0) : ℚ) : ℂ) by rw [h1, hm, ← h0])

private lemma hasDerivAt_transformed_eigenvector {L : ℕ} [NeZero L] (hL : 2 < L)
    {u : ZMod L → ℝ} {lam : ZMod L → ℝ → ℝ} {φ : ZMod L → ℝ → EuclideanSpace ℝ (ZMod L)}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) (hφ : ∀ k, AnalyticOnNhd ℝ (φ k) Set.univ)
    (heig : ∀ (t : ℝ) (k : ZMod L),
      pencil (lapZMod L) (Matrix.diagonal u) t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    (k : ZMod L) :
    let Δtilde := Matrix.diagonal (fun r : ZMod L ↦ (lapEigVal r : ℂ))
    let Vtilde := potentialFourierMat u
    let ψ0 : ZMod L → ℂ := fun m ↦ (dftMat L *ᵥ fun j ↦ ((φ k 0).ofLp j : ℂ)) m
    let ψ1 : ZMod L → ℂ := fun m ↦
      (dftMat L *ᵥ fun j ↦ (deriv (fun t ↦ (φ k t).ofLp j) (0 : ℝ) : ℂ)) m
    let lam0 : ℝ := lam k 0; let lam1 : ℝ := deriv (lam k) (0 : ℝ)
    (∀ m : ZMod L, (Δtilde *ᵥ ψ0) m = (lam0 : ℂ) * ψ0 m) ∧ (∀ m : ZMod L,
      (Δtilde *ᵥ ψ1) m + (Vtilde *ᵥ ψ0) m = (lam0 : ℂ) * ψ1 m + (lam1 : ℂ) * ψ0 m) := by
  intro Δtilde Vtilde ψ0 ψ1 lam0 lam1
  let ψ : ℝ → ZMod L → ℂ := fun t m ↦ (dftMat L *ᵥ fun j ↦ ((φ k t).ofLp j : ℂ)) m
  have hconj_eq : ∀ t : ℝ, dftMat L * ((lapZMod L).map (algebraMap ℝ ℂ) +
        (t : ℂ) • (Matrix.diagonal u).map (algebraMap ℝ ℂ)) * (dftMat L)ᴴ =
        Δtilde + (t : ℂ) • Vtilde := fun t ↦ by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      dftMat_conj_lapZMod hL, dftMat_conj_diagonal u]
  have heig_psi : ∀ (t : ℝ) (m : ZMod L),
      ((Δtilde + (t : ℂ) • Vtilde) *ᵥ ψ t) m = (lam k t : ℂ) * ψ t m := by
    intro t m; have hvecC : ((lapZMod L).map (algebraMap ℝ ℂ) +
        (t : ℂ) • (Matrix.diagonal u).map (algebraMap ℝ ℂ)) *ᵥ
        (fun j ↦ ((φ k t).ofLp j : ℂ)) = (lam k t : ℂ) • fun j ↦ ((φ k t).ofLp j : ℂ) := by
      ext j; have hj := congrArg (algebraMap ℝ ℂ) (congrFun (heig t k) j)
      simp only [pencil_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Matrix.diagonal_apply, Matrix.map_apply, Complex.coe_algebraMap,
        map_sum, map_add, map_mul, apply_ite, map_zero, Pi.smul_apply] at hj ⊢; exact hj
    have h1 : (Δtilde + (t : ℂ) • Vtilde) *ᵥ ψ t = dftMat L *ᵥ (((lapZMod L).map (algebraMap ℝ ℂ) +
          (t : ℂ) • (Matrix.diagonal u).map (algebraMap ℝ ℂ)) *ᵥ
          (fun j ↦ ((φ k t).ofLp j : ℂ))) := by
      rw [← hconj_eq t]; simp only [ψ]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, dftMat_conjTranspose_mul, Matrix.mul_one]
    rw [h1, hvecC, Matrix.mulVec_smul]; rfl
  refine ⟨fun m ↦ by simpa [ψ0, lam0, ψ] using heig_psi 0 m, fun m ↦ ?_⟩
  have hlam_deriv : HasDerivAt (fun t : ℝ ↦ (lam k t : ℂ)) (lam1 : ℂ) (0 : ℝ) :=
    (hlam k 0 trivial).differentiableAt.hasDerivAt.ofReal_comp
  have hφ_diff : ∀ j : ZMod L, DifferentiableAt ℝ (fun t ↦ (φ k t).ofLp j) (0 : ℝ) := fun j ↦ by
    have heq : (fun t ↦ (φ k t).ofLp j) = fun t ↦ ⟪EuclideanSpace.single j (1 : ℝ), φ k t⟫_ℝ :=
      funext fun t ↦ by simp [EuclideanSpace.inner_single_left]
    rw [heq]; exact (((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).analyticAt (φ k 0)).comp
      (hφ k 0 trivial)).differentiableAt
  have hψ_deriv : ∀ s : ZMod L, HasDerivAt (fun t ↦ ψ t s) (ψ1 s) (0 : ℝ) := fun s ↦ by
    have h := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      ((hφ_diff j).hasDerivAt.ofReal_comp).const_mul (dftMat L s j)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp [ψ, Matrix.mulVec, dotProduct]
    · simp only [ψ1, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg (dftMat L s j * ·)
        (hφ_diff j).hasDerivAt.ofReal_comp.deriv.symm
  have ht_deriv : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ s : ZMod L, (Δtilde m s + (t : ℂ) * Vtilde m s) * ψ t s)
      (∑ s : ZMod L, (Vtilde m s * ψ0 s + Δtilde m s * ψ1 s)) (0 : ℝ) := by
    have h := HasDerivAt.sum fun s (_ : s ∈ Finset.univ) ↦ by
      simpa [ψ, ψ0] using
        ((ht_deriv.mul_const (Vtilde m s)).const_add (Δtilde m s)).mul (hψ_deriv s)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp [ψ, Matrix.mulVec, dotProduct]
  have hlhs_deriv : HasDerivAt (fun t : ℝ ↦ ((Δtilde + (t : ℂ) • Vtilde) *ᵥ ψ t) m)
      ((Vtilde *ᵥ ψ0) m + (Δtilde *ᵥ ψ1) m) (0 : ℝ) := by
    simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using hsum
  have hrhs_deriv : HasDerivAt (fun t : ℝ ↦ (lam k t : ℂ) * ψ t m)
      ((lam1 : ℂ) * ψ0 m + (lam0 : ℂ) * ψ1 m) (0 : ℝ) := by
    convert hlam_deriv.mul (hψ_deriv m) using 1
  rw [show (fun t : ℝ ↦ ((Δtilde + (t : ℂ) • Vtilde) *ᵥ ψ t) m) =
      fun t : ℝ ↦ (lam k t : ℂ) * ψ t m from funext fun t ↦ heig_psi t m] at hlhs_deriv
  have huniq := hlhs_deriv.unique hrhs_deriv; dsimp only [lam0, lam1] at huniq ⊢
  linear_combination huniq

private lemma mode_reduction_of_nonzero {L : ℕ} [NeZero L] [Fact L.Prime] (hL : 2 < L)
    {u : ZMod L → ℝ} {lam : ZMod L → ℝ → ℝ} {φ : ZMod L → ℝ → EuclideanSpace ℝ (ZMod L)}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) (hφ : ∀ k, AnalyticOnNhd ℝ (φ k) Set.univ)
    (heig : ∀ (t : ℝ) (k : ZMod L),
      pencil (lapZMod L) (Matrix.diagonal u) t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    (k : ZMod L) :
    let ψ0 : ZMod L → ℂ := fun m ↦ (dftMat L *ᵥ fun j ↦ ((φ k 0).ofLp j : ℂ)) m
    let lam0 : ℝ := lam k 0; let lam1 : ℝ := deriv (lam k) (0 : ℝ)
    ∀ r : ZMod L, ψ0 r ≠ 0 → lapEigVal r = lam0 ∧
      (∀ m : ZMod L, m ≠ r → m ≠ -r → ψ0 m = 0) ∧ (r ≠ 0 → potentialFourierMat u 0 0 * ψ0 r +
          star (potentialFourierMat u (-r) r) * ψ0 (-r) = (lam1 : ℂ) * ψ0 r ∧
        potentialFourierMat u (-r) r * ψ0 r +
          potentialFourierMat u 0 0 * ψ0 (-r) = (lam1 : ℂ) * ψ0 (-r)) := by
  intro ψ0 lam0 lam1 r hr; obtain ⟨h0, h1⟩ := hasDerivAt_transformed_eigenvector hL hlam hφ heig k
  have hdiag0 : ∀ m : ZMod L, (lapEigVal m : ℂ) * ψ0 m = (lam0 : ℂ) * ψ0 m := fun m ↦ by
    have hm := h0 m; dsimp only at hm; simpa [Matrix.mulVec_diagonal] using hm
  have hlam0 : lapEigVal r = lam0 := Complex.ofReal_inj.mp (mul_right_cancel₀ hr (hdiag0 r))
  have hsupp : ∀ m : ZMod L, m ≠ r → m ≠ -r → ψ0 m = 0 := by
    intro m hmr hm_nr; have hne : lapEigVal m ≠ lam0 := by
      rw [← hlam0, ne_eq, eq_comm, lapEigVal_eq_iff]; push Not; exact ⟨hmr, hm_nr⟩
    exact (mul_eq_zero.mp (by linear_combination hdiag0 m)).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_inj.ne.mpr hne))
  have hV_eig : ∀ s : ZMod L, lapEigVal s = lam0 →
      (potentialFourierMat u *ᵥ ψ0) s = (lam1 : ℂ) * ψ0 s := by
    intro s hs; have h1s := h1 s; dsimp only at h1s
    simp only [Matrix.mulVec_diagonal, hs] at h1s; linear_combination h1s
  refine ⟨hlam0, hsupp, fun hr0 ↦ ?_⟩; have hr_ne_nr : r ≠ -r := zmod_self_ne_neg hL hr0
  have hV_two : ∀ s : ZMod L, (potentialFourierMat u *ᵥ ψ0) s =
      potentialFourierMat u s r * ψ0 r + potentialFourierMat u s (-r) * ψ0 (-r) := by
    intro s; simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hmem : -r ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hr_ne_nr.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]; have hrest : ∑ m ∈ (Finset.univ.erase r).erase (-r),
        potentialFourierMat u s m * ψ0 m = 0 := Finset.sum_eq_zero fun m hm ↦ by
      simp only [Finset.mem_erase] at hm; rw [hsupp m hm.2.1 hm.1, mul_zero]
    rw [hrest, add_zero]
  have hlap_nr : lapEigVal (-r) = lam0 := by
    rw [← hlam0, lapEigVal_eq_iff]; exact Or.inr (neg_neg r).symm
  have eq_r := hV_eig r hlam0; have eq_nr := hV_eig (-r) hlap_nr
  rw [hV_two r, potentialFourierMat_diag_const, potentialFourierMat_conj_symm u r (-r)] at eq_r
  rw [hV_two (-r), potentialFourierMat_diag_const] at eq_nr; exact ⟨eq_r, eq_nr⟩

private lemma dftVec_inner_eq {L : ℕ} [NeZero L] (x y : ZMod L → ℝ) :
    ∑ m : ZMod L, star ((dftMat L *ᵥ fun j ↦ (x j : ℂ)) m) * (dftMat L *ᵥ fun j ↦ (y j : ℂ)) m =
    ∑ j : ZMod L, (x j : ℂ) * (y j : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  calc ∑ m : ZMod L, (∑ j : ZMod L, (starRingEnd ℂ) (dftMat L m j) * (x j : ℂ)) *
          (∑ k : ZMod L, dftMat L m k * (y k : ℂ))
      = ∑ m : ZMod L, ∑ j : ZMod L, ∑ k : ZMod L,
          (x j : ℂ) * (((dftMat L)ᴴ j m * dftMat L m k) * (y k : ℂ)) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.conjTranspose_apply, Complex.star_def]; ring
    _ = ∑ j : ZMod L, (x j : ℂ) *
          ∑ k : ZMod L, (∑ m : ZMod L, (dftMat L)ᴴ j m * dftMat L m k) * (y k : ℂ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : ZMod L, (x j : ℂ) * (y j : ℂ) := Finset.sum_congr rfl fun j _ ↦ by
        have hrow : ∀ k : ZMod L,
            (∑ m : ZMod L, (dftMat L)ᴴ j m * dftMat L m k) = if j = k then 1 else 0 := fun k ↦ by
          simpa [Matrix.mul_apply, Matrix.one_apply] using
            congrFun (congrFun (dftMat_conjTranspose_mul (L := L)) j) k
        simp_rw [hrow]; simp

private lemma dftVec_ne_zero_of_ne_zero {L : ℕ} [NeZero L] {x : ZMod L → ℝ} (hx : x ≠ 0) :
    (dftMat L *ᵥ fun j ↦ (x j : ℂ)) ≠ 0 := fun h0 ↦ hx <| funext fun j ↦ by
  have h1 : (fun i ↦ (x i : ℂ)) = 0 := by
    rw [← Matrix.one_mulVec (fun i ↦ (x i : ℂ)), ← dftMat_conjTranspose_mul,
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  exact Complex.ofReal_inj.mp (congrFun h1 j)

private lemma exists_const_eigenvalue_branch_of_forall_not_hasSimpleEigenvalues
    {n : Type*} [Fintype n] {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {lam : n → ℝ → ℝ} {φ : n → ℝ → EuclideanSpace ℝ n}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) (hφ : ∀ k, AnalyticOnNhd ℝ (φ k) Set.univ)
    (horth : ∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t))
    (heig : ∀ (t : ℝ) (k : n), pencil A B t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    (hdeg : ∀ t : ℝ, ¬ HasSimpleEigenvalues (pencil A B t)) :
    ∃ k k' : n, k ≠ k' ∧ ∀ t : ℝ, lam k t = lam k' t := by
  have hbad : IsBadPair A B := by
    rw [isBadPair_def]; intro t ⟨hs, _⟩; simp only [pencil_def] at hdeg; exact hdeg t hs
  exact (exists_fixed_degenerate_or_vanishing_of_isBadPair hA hB hbad hlam hφ horth heig).elim id
    fun ⟨⟨t₁, ht₁⟩, _⟩ ↦ absurd ht₁ (hdeg t₁)

private lemma const_of_exists_const_eigenvalue_branch {L : ℕ} [NeZero L] (hL : 2 < L)
    (hp : L.Prime) [Fact L.Prime] {u : ZMod L → ℝ} (hu : ∀ x, u x = 1 ∨ u x = -1)
    {lam : ZMod L → ℝ → ℝ} {φ : ZMod L → ℝ → EuclideanSpace ℝ (ZMod L)}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) (hφ : ∀ k, AnalyticOnNhd ℝ (φ k) Set.univ)
    (horth : ∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t)) (heig : ∀ (t : ℝ) (k : ZMod L),
      pencil (lapZMod L) (Matrix.diagonal u) t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    {k k' : ZMod L} (hkk' : k ≠ k') (hbranch : ∀ t : ℝ, lam k t = lam k' t) :
    (∀ x : ZMod L, u x = 1) ∨ (∀ x : ZMod L, u x = -1) := by
  let ψk : ZMod L → ℂ := fun m ↦ (dftMat L *ᵥ fun j ↦ ((φ k 0).ofLp j : ℂ)) m
  let ψk' : ZMod L → ℂ := fun m ↦ (dftMat L *ᵥ fun j ↦ ((φ k' 0).ofLp j : ℂ)) m
  have hφk0 : (φ k 0).ofLp ≠ 0 := fun h0 ↦ (horth 0).ne_zero k (by ext j; simp [h0])
  have hφk'0 : (φ k' 0).ofLp ≠ 0 := fun h0 ↦ (horth 0).ne_zero k' (by ext j; simp [h0])
  have hψk_ne : ψk ≠ 0 := dftVec_ne_zero_of_ne_zero hφk0
  have hψk'_ne : ψk' ≠ 0 := dftVec_ne_zero_of_ne_zero hφk'0
  have horth_psi : ∑ m : ZMod L, star (ψk m) * ψk' m = 0 := by
    rw [dftVec_inner_eq]; have hinnerC : ((⟪φ k 0, φ k' 0⟫_ℝ : ℝ) : ℂ) =
        ∑ j : ZMod L, ((φ k 0).ofLp j : ℂ) * ((φ k' 0).ofLp j : ℂ) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← hinnerC, (horth 0).2 hkk', Complex.ofReal_zero]
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hψk_ne
  obtain ⟨hlam0_k, hsupp_k, htwo_k⟩ := mode_reduction_of_nonzero hL hlam hφ heig k r hr
  dsimp only at hsupp_k; have hlam_eq0 : lam k 0 = lam k' 0 := hbranch 0
  have hlam_eq1 : deriv (lam k) (0 : ℝ) = deriv (lam k') (0 : ℝ) := by
    rw [show lam k = lam k' from funext hbranch]
  have hsupp_k' : ∀ m : ZMod L, m ≠ r → m ≠ -r → ψk' m = 0 := by
    intro m hmr hm_nr; have hdiag : (lapEigVal m : ℂ) * ψk' m = (lam k' 0 : ℂ) * ψk' m := by
      have hm := (hasDerivAt_transformed_eigenvector hL hlam hφ heig k').1 m
      dsimp only at hm; simpa [Matrix.mulVec_diagonal] using hm
    have hne : lapEigVal m ≠ lam k' 0 := by
      rw [← hlam_eq0, ← hlam0_k, ne_eq, eq_comm, lapEigVal_eq_iff]; push Not; exact ⟨hmr, hm_nr⟩
    exact (mul_eq_zero.mp (by linear_combination hdiag)).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_inj.ne.mpr hne))
  have hr0 : r ≠ 0 := by
    intro hr_zero; subst hr_zero; rw [Finset.sum_eq_single (0 : ZMod L)] at horth_psi
    · rcases mul_eq_zero.mp horth_psi with h1 | h2
      · exact hr (star_eq_zero.mp h1)
      · apply hψk'_ne; ext m; by_cases hm : m = 0
        · subst hm; exact h2
        · exact hsupp_k' m hm (by simpa using hm)
    · intro m _ hm; dsimp only [ψk]; rw [hsupp_k m hm (by simpa using hm), star_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ (0 : ZMod L)) hmem
  have hr_ne_nr : r ≠ -r := zmod_self_ne_neg hL hr0; have hψk'_two : ψk' r ≠ 0 ∨ ψk' (-r) ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hψk'_ne; ext m; by_cases hmr : m = r
    · subst hmr; exact hboth.1
    · by_cases hm_nr : m = -r
      · subst hm_nr; exact hboth.2
      · exact hsupp_k' m hmr hm_nr
  obtain ⟨eq_k_r, eq_k_nr⟩ := htwo_k hr0; have htwo_k' : potentialFourierMat u 0 0 * ψk' r +
        star (potentialFourierMat u (-r) r) * ψk' (-r) =
          Complex.ofReal (deriv (lam k) (0 : ℝ)) * ψk' r ∧
      potentialFourierMat u (-r) r * ψk' r + potentialFourierMat u 0 0 * ψk' (-r) =
          Complex.ofReal (deriv (lam k) (0 : ℝ)) * ψk' (-r) := by
    rcases hψk'_two with hr' | hnr'
    · obtain ⟨_, _, htwo⟩ := mode_reduction_of_nonzero hL hlam hφ heig k' r hr'
      rw [← hlam_eq1] at htwo; exact htwo hr0
    · obtain ⟨_, _, htwo⟩ := mode_reduction_of_nonzero hL hlam hφ heig k' (-r) hnr'
      obtain ⟨e1, e2⟩ := htwo (neg_ne_zero.mpr hr0)
      exact ⟨by simpa [ψk', ← hlam_eq1, potentialFourierMat_conj_symm u r (-r), add_comm] using e2,
        by simpa [ψk', ← hlam_eq1, ← potentialFourierMat_conj_symm u (-r) r, add_comm] using e1⟩
  let a₀ : ℂ := potentialFourierMat u 0 0; let b : ℂ := potentialFourierMat u (-r) r
  let μ₁ : ℂ := Complex.ofReal (deriv (lam k) (0 : ℝ)); have hb0 : b = 0 := by
    by_contra hb_ne; have hμ_ne : μ₁ ≠ a₀ := by
      intro hμ; dsimp only [μ₁, a₀] at hμ
      have h2 : b * ψk r = 0 := by dsimp only [b, ψk]; linear_combination eq_k_nr + hμ * ψk (-r)
      exact hr ((mul_eq_zero.mp h2).resolve_left hb_ne)
    have hden : μ₁ - a₀ ≠ 0 := sub_ne_zero.mpr hμ_ne; let α : ℂ := star b / (μ₁ - a₀)
    have hrel_k : ψk r = α * ψk (-r) := by
      have h1 : (μ₁ - a₀) * ψk r = star b * ψk (-r) := by
        dsimp only [μ₁, a₀, b, ψk]; linear_combination -eq_k_r
      rw [← mul_div_cancel_left₀ (ψk r) hden, h1]; simp [α, div_mul_eq_mul_div]
    have hrel_k' : ψk' r = α * ψk' (-r) := by
      have h1 : (μ₁ - a₀) * ψk' r = star b * ψk' (-r) := by linear_combination -htwo_k'.1
      rw [← mul_div_cancel_left₀ (ψk' r) hden, h1]; simp [α, div_mul_eq_mul_div]
    have hsum2 : star (ψk r) * ψk' r + star (ψk (-r)) * ψk' (-r) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at horth_psi
      have hmem : -r ∈ Finset.univ.erase r :=
        Finset.mem_erase.mpr ⟨hr_ne_nr.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem] at horth_psi
      have hrest : ∑ m ∈ (Finset.univ.erase r).erase (-r), star (ψk m) * ψk' m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp only [Finset.mem_erase] at hm; dsimp only [ψk]
        rw [hsupp_k m hm.2.1 hm.1, star_zero, zero_mul]
      rwa [hrest, add_zero] at horth_psi
    rw [hrel_k, hrel_k', star_mul'] at hsum2
    have hfac : (star α * α + 1) * (star (ψk (-r)) * ψk' (-r)) = 0 := by linear_combination hsum2
    have hα_pos : star α * α + 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; have hnorm : (star α * α).re = Complex.normSq α := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      simp only [Complex.add_re, hnorm, Complex.one_re, Complex.zero_re] at hre
      linarith [Complex.normSq_nonneg α]
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hα_pos) with h1 | h2
    · rw [star_eq_zero.mp h1, mul_zero] at hrel_k; exact hr hrel_k
    · apply hψk'_ne; ext m; by_cases hmr : m = r
      · subst hmr; simp [hrel_k', h2]
      · by_cases hm_nr : m = -r
        · subst hm_nr; exact h2
        · exact hsupp_k' m hmr hm_nr
  have hconst := (potentialFourierMat_eq_zero_iff_const hL hp hu hr0).mp hb0
  rcases hu (0 : ZMod L) with h1 | hm1
  · exact Or.inl fun x ↦ (hconst x).trans h1
  · exact Or.inr fun x ↦ (hconst x).trans hm1

private lemma reflection_of_forall_not_hasNonvanishingEigenvectors_lapZMod
    {L : ℕ} [NeZero L] (hL : 2 < L) (hp : L.Prime) [Fact L.Prime]
    {u : ZMod L → ℝ} (hu : ∀ x, u x = 1 ∨ u x = -1)
    (hvan : ∀ t : ℝ, ¬ HasNonvanishingEigenvectors (pencil (lapZMod L) (Matrix.diagonal u) t)) :
    HasReflectionSymmetry u := by
  by_cases hconst : (∀ x : ZMod L, u x = 1) ∨ (∀ x : ZMod L, u x = -1)
  · exact hconst.elim (fun h1 ↦ ⟨0, fun i ↦ by simp [h1]⟩) (fun hm1 ↦ ⟨0, fun i ↦ by simp [hm1]⟩)
  · obtain ⟨lam, φ, hlam, hφ, horth, heig⟩ :=
      exists_analytic_orthonormal_eigenbasis_real (lapZMod_isHermitian L)
        (diagonal_isHermitian_zmod u)
    have hbad : IsBadPair (lapZMod L) (Matrix.diagonal u) := by
      rw [isBadPair_def]; intro t ⟨_, hnv⟩; simp only [pencil_def] at hvan; exact hvan t hnv
    rcases exists_fixed_degenerate_or_vanishing_of_isBadPair
      (lapZMod_isHermitian L) (diagonal_isHermitian_zmod u) hbad hlam hφ horth heig with
      ⟨k, k', hkk', hbranch⟩ | ⟨_, k, j, hvan_kj⟩
    · exact absurd
        (const_of_exists_const_eigenvalue_branch hL hp hu hlam hφ horth heig hkk' hbranch) hconst
    · have hj0 : (φ k 0).ofLp j = 0 := hvan_kj 0
      let ψ0 : ZMod L → ℂ := fun m ↦ (dftMat L *ᵥ fun x ↦ ((φ k 0).ofLp x : ℂ)) m
      have hφk0 : (φ k 0).ofLp ≠ 0 := fun h0 ↦ (horth 0).ne_zero k (by ext x; simp [h0])
      obtain ⟨r, hr⟩ := Function.ne_iff.mp (dftVec_ne_zero_of_ne_zero hφk0)
      obtain ⟨_, hsupp, htwo⟩ := mode_reduction_of_nonzero hL hlam hφ heig k r hr
      dsimp only at hsupp
      have hinv_psi : ∀ x : ZMod L, ((φ k 0).ofLp x : ℂ) = ((dftMat L)ᴴ *ᵥ ψ0) x := fun x ↦ by
        have h1 : (fun i ↦ ((φ k 0).ofLp i : ℂ)) =
            (dftMat L)ᴴ *ᵥ (dftMat L *ᵥ fun i ↦ ((φ k 0).ofLp i : ℂ)) := by
          rw [Matrix.mulVec_mulVec, dftMat_conjTranspose_mul, Matrix.one_mulVec]
        exact congrFun h1 x
      have hr0 : r ≠ 0 := by
        intro hr_zero; subst hr_zero
        have hsupp0 : ∀ m : ZMod L, m ≠ 0 → ψ0 m = 0 := fun m hm ↦ hsupp m hm (by simpa using hm)
        apply hφk0; ext x; have hxeq : (φ k 0).ofLp x = (φ k 0).ofLp j := by
          apply Complex.ofReal_inj.mp; rw [hinv_psi x, hinv_psi j]
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single (0 : ZMod L), Finset.sum_eq_single (0 : ZMod L)]
          · simp [dftMat]
          · intro m _ hm; rw [hsupp0 m hm, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ (0 : ZMod L)) hmem
          · intro m _ hm; rw [hsupp0 m hm, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ (0 : ZMod L)) hmem
        rw [hxeq, hj0]; rfl
      have hr_ne_nr : r ≠ -r := zmod_self_ne_neg hL hr0; have hψ_conj : ψ0 (-r) = star (ψ0 r) := by
        simp only [ψ0, Matrix.mulVec, dotProduct, dftMat, map_sum, map_mul, map_inv₀,
          Complex.star_def, Complex.conj_ofReal]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [← Complex.star_def, ← stdAddChar_neg_eq_star]
        congr 2; exact congrArg ZMod.stdAddChar (by ring)
      obtain ⟨_, eq_nr⟩ := htwo hr0; dsimp only [ψ0] at hψ_conj eq_nr ⊢; rw [hψ_conj] at eq_nr
      let a₀ : ℂ := potentialFourierMat u 0 0; let b : ℂ := potentialFourierMat u (-r) r
      let c : ℂ := Complex.ofReal (deriv (lam k) (0 : ℝ)) - a₀
      have hbc : b * ψ0 r = c * star (ψ0 r) := by dsimp only [b, ψ0, c]; linear_combination eq_nr
      have hc_im : c.im = 0 := by dsimp only [c, a₀]; simp [potentialFourierMat_diag_im]
      have hj_eq : ZMod.stdAddChar (j * r) * ψ0 r +
          ZMod.stdAddChar (-(j * r)) * star (ψ0 r) = 0 := by
        have h0C : ((φ k 0).ofLp j : ℂ) = 0 := by simp [hj0]
        rw [hinv_psi j] at h0C; simp only [Matrix.mulVec, dotProduct] at h0C
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at h0C
        have hmem : -r ∈ Finset.univ.erase r :=
          Finset.mem_erase.mpr ⟨hr_ne_nr.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem] at h0C
        have hrest : ∑ m ∈ (Finset.univ.erase r).erase (-r), (dftMat L)ᴴ j m * ψ0 m = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          simp only [Finset.mem_erase] at hm; dsimp only [ψ0]; rw [hsupp m hm.2.1 hm.1, mul_zero]
        rw [hrest, add_zero] at h0C; simp only [dftMat_conjTranspose_apply] at h0C
        rw [mul_assoc _ (ZMod.stdAddChar _), mul_assoc _ (ZMod.stdAddChar _),
          ← mul_add, mul_eq_zero, inv_eq_zero] at h0C
        have hsqrt0 : (Real.sqrt L : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos L))).ne'
        have hsum0 := h0C.resolve_left hsqrt0; dsimp only [ψ0] at hsum0
        rwa [hψ_conj, mul_neg] at hsum0
      have hrot_real : (ZMod.stdAddChar (-(2 * j * r)) * b).im = 0 := by
        have hchar1 : ZMod.stdAddChar (-(j * r)) * ZMod.stdAddChar (j * r) = 1 := by
          rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
        have hchar2 : ZMod.stdAddChar (-(j * r)) * ZMod.stdAddChar (-(j * r)) =
            ZMod.stdAddChar (-(2 * j * r)) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
        have hmul0 : (c + ZMod.stdAddChar (-(2 * j * r)) * b) * star (ψ0 r) = 0 := by
          calc (c + ZMod.stdAddChar (-(2 * j * r)) * b) * star (ψ0 r)
              = b * ψ0 r + (ZMod.stdAddChar (-(j * r)) * ZMod.stdAddChar (-(j * r))) *
                  (b * star (ψ0 r)) := by rw [hbc, hchar2]; ring
            _ = b * ((ZMod.stdAddChar (-(j * r)) * ZMod.stdAddChar (j * r)) * ψ0 r) +
                  b * (ZMod.stdAddChar (-(j * r)) *
                    (ZMod.stdAddChar (-(j * r)) * star (ψ0 r))) := by rw [hchar1]; ring
            _ = b * (ZMod.stdAddChar (-(j * r)) * (ZMod.stdAddChar (j * r) * ψ0 r +
                  ZMod.stdAddChar (-(j * r)) * star (ψ0 r))) := by ring
            _ = 0 := by rw [hj_eq, mul_zero, mul_zero]
        have hneg_c : ZMod.stdAddChar (-(2 * j * r)) * b = -c :=
          eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hmul0).resolve_right
            fun h0 ↦ hr (star_eq_zero.mp h0))
        have him := congrArg Complex.im hneg_c; rw [Complex.neg_im, hc_im, neg_zero] at him
        exact him
      let w : ℂ := ZMod.stdAddChar (-(2 * j * r)) * b
      have hw_star : star w = w := Complex.ext rfl (by
        dsimp only [w]; rw [Complex.star_def, Complex.conj_im, hrot_real, neg_zero])
      have hw_expand : w = (L : ℂ)⁻¹ *
          ∑ x : ZMod L, (u x : ℂ) * ZMod.stdAddChar ((x - j) * (2 * r)) := by
        simp only [w, b, potentialFourierMat]; rw [mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_left_comm, ← AddChar.map_add_eq_mul]; congr 2; ring
      have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
      have hw_conj_eq : ∑ x : ZMod L, (u x : ℂ) * ZMod.stdAddChar ((x - j) * (2 * r)) =
          ∑ x : ZMod L, (u x : ℂ) * ZMod.stdAddChar ((j - x) * (2 * r)) := by
        apply mul_left_cancel₀ (inv_ne_zero hL0); rw [← hw_expand, ← hw_star, hw_expand]
        simp only [star_mul', star_inv₀, map_sum, Complex.star_def, Complex.conj_natCast]
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, ← stdAddChar_neg_eq_star]
        congr 1; exact congrArg ZMod.stdAddChar (by ring)
      have h2r : 2 * r ≠ 0 := mul_ne_zero (zmod_two_ne_zero hL) hr0; let α : ZMod L := (2 * r)⁻¹
      have hα : α * (2 * r) = 1 := inv_mul_cancel₀ h2r
      have hreindex1 : ∑ x : ZMod L, (u x : ℂ) * ZMod.stdAddChar ((x - j) * (2 * r)) =
          ∑ m : ZMod L, (u (j + α * m) : ℂ) * ZMod.stdAddChar m := by
        refine (Fintype.sum_bijective (fun m : ZMod L ↦ j + α * m)
          ((Equiv.addLeft j).bijective.comp (Equiv.mulLeft₀ α (inv_ne_zero h2r)).bijective)
          (fun m ↦ (u (j + α * m) : ℂ) * ZMod.stdAddChar m)
          (fun x ↦ (u x : ℂ) * ZMod.stdAddChar ((x - j) * (2 * r))) fun m ↦ ?_).symm
        refine congrArg _ (congrArg ZMod.stdAddChar ?_)
        calc m = (α * (2 * r)) * m := by rw [hα, one_mul]
          _ = (j + α * m - j) * (2 * r) := by ring
      have hreindex2 : ∑ x : ZMod L, (u x : ℂ) * ZMod.stdAddChar ((j - x) * (2 * r)) =
          ∑ m : ZMod L, (u (j - α * m) : ℂ) * ZMod.stdAddChar m := by
        refine (Fintype.sum_bijective (fun m : ZMod L ↦ j - α * m)
          ((Equiv.subLeft j).bijective.comp (Equiv.mulLeft₀ α (inv_ne_zero h2r)).bijective)
          (fun m ↦ (u (j - α * m) : ℂ) * ZMod.stdAddChar m)
          (fun x ↦ (u x : ℂ) * ZMod.stdAddChar ((j - x) * (2 * r))) fun m ↦ ?_).symm
        refine congrArg _ (congrArg ZMod.stdAddChar ?_)
        calc m = (α * (2 * r)) * m := by rw [hα, one_mul]
          _ = (j - (j - α * m)) * (2 * r) := by ring
      rw [hreindex1, hreindex2] at hw_conj_eq; let dRat : ℕ → ℚ := fun m ↦
        pmOneToRat (u (j + α * (m : ZMod L))) - pmOneToRat (u (j - α * (m : ZMod L)))
      have hpoly_sum : ∑ m ∈ Finset.range L,
          (dRat m : ℂ) * (ZMod.stdAddChar (1 : ZMod L)) ^ m = 0 := by
        have hbij : ∑ m ∈ Finset.range L, (dRat m : ℂ) * (ZMod.stdAddChar (1 : ZMod L)) ^ m =
            ∑ m : ZMod L, ((u (j + α * m) : ℂ) - (u (j - α * m) : ℂ)) * ZMod.stdAddChar m := by
          rw [show ∑ m ∈ Finset.range L, (dRat m : ℂ) * (ZMod.stdAddChar (1 : ZMod L)) ^ m =
              ∑ m ∈ Finset.range L, (dRat m : ℂ) *
                (ZMod.stdAddChar (1 : ZMod L)) ^ (m : ZMod L).val from
            Finset.sum_congr rfl fun m hm ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)],
            sum_range_zmod_eq_univ fun m : ZMod L ↦
              ((pmOneToRat (u (j + α * m)) - pmOneToRat (u (j - α * m)) : ℚ) : ℂ) *
                (ZMod.stdAddChar (1 : ZMod L)) ^ m.val]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Rat.cast_sub, pmOneToRat_cast_complex (hu _), ← stdAddChar_natCast_eq_pow,
            ZMod.natCast_zmod_val]
        rw [hbij]; have hsub : ∑ m : ZMod L, (((u (j + α * m) : ℂ) - (u (j - α * m) : ℂ)) *
              ZMod.stdAddChar m) = ∑ m : ZMod L, ((u (j + α * m) : ℂ) * ZMod.stdAddChar m -
              (u (j - α * m) : ℂ) * ZMod.stdAddChar m) := Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hsub, Finset.sum_sub_distrib, hw_conj_eq, sub_self]
      have hd_zero : ∀ m < L, dRat m = 0 := fun m hm ↦ by
        rw [(rat_sum_root_pow_eq_zero_iff_const hp (stdAddChar_one_isPrimitiveRoot hL) dRat).mp
          hpoly_sum m hm]; simp [dRat]
      refine ⟨j, fun i ↦ ?_⟩; let m : ℕ := ((2 * r) * i).val
      have hαm : α * (m : ZMod L) = i := by rw [ZMod.natCast_zmod_val, ← mul_assoc, hα, one_mul]
      have hrat_eq : pmOneToRat (u (j + i)) = pmOneToRat (u (j - i)) := sub_eq_zero.mp (by
        have hsub0 := hd_zero m (ZMod.val_lt _); dsimp only [dRat] at hsub0; rwa [hαm] at hsub0)
      have h1 := pmOneToRat_cast_complex (hu (j + i))
      have h2 := pmOneToRat_cast_complex (hu (j - i))
      rw [hrat_eq] at h1; exact Complex.ofReal_inj.mp (h1.symm.trans h2)

/-! ### Proposition 4.1: Exact Characterization on 1D Prime-Length Tori -/

private lemma const_zmod_to_torusFinOne {L : ℕ} {v : TorusVertex (fun _ : Fin 1 ↦ L) → ℝ}
    (h : (∀ a : ZMod L, v (fun _ ↦ a) = 1) ∨ (∀ a : ZMod L, v (fun _ ↦ a) = -1)) :
    (∀ x, v x = 1) ∨ (∀ x, v x = -1) := by
  have hx : ∀ x : TorusVertex (fun _ : Fin 1 ↦ L), x = fun _ ↦ x 0 := fun x ↦ by
    ext i; fin_cases i; rfl
  rcases h with h1 | hm1
  · exact Or.inl fun x ↦ by rw [hx x]; exact h1 (x 0)
  · exact Or.inr fun x ↦ by rw [hx x]; exact hm1 (x 0)

/-- On a 1-dimensional periodic torus of prime length `L > 2` with Bernoulli onsite potential
`v x ∈ {1, -1}`, if `H_t = Δ + t diag(v)` fails to have simple eigenvalues for every `t ∈ ℝ`,
then `v ≡ 1` or `v ≡ -1`. -/
theorem torusGraph_prime_const_of_forall_not_hasSimpleEigenvalues {L : ℕ} (hL : 2 < L)
    (hp : L.Prime) {v : TorusVertex (fun _ : Fin 1 ↦ L) → ℝ} (hv : ∀ x, v x = 1 ∨ v x = -1) :
    let _ : NeZero L := ⟨by omega⟩
    (∀ t : ℝ, ¬ HasSimpleEigenvalues
      (pencil ((torusGraph (fun _ : Fin 1 ↦ L)).lapMatrix ℝ) (Matrix.diagonal v) t)) →
    (∀ x, v x = 1) ∨ (∀ x, v x = -1) := by
  let _ : NeZero L := ⟨by omega⟩; dsimp only; intro hdeg
  have _ : Fact L.Prime := ⟨hp⟩; let u : ZMod L → ℝ := fun a ↦ v (fun _ ↦ a)
  obtain ⟨lam, φ, hlam, hφ, horth, heig⟩ :=
    exists_analytic_orthonormal_eigenbasis_real (lapZMod_isHermitian L)
      (diagonal_isHermitian_zmod u)
  obtain ⟨k, k', hkk', hbranch⟩ :=
    exists_const_eigenvalue_branch_of_forall_not_hasSimpleEigenvalues
      (lapZMod_isHermitian L) (diagonal_isHermitian_zmod u) hlam hφ horth heig
      fun t h ↦ hdeg t ((hasSimpleEigenvalues_torus_finOne_iff hL v t).mpr h)
  exact const_zmod_to_torusFinOne (const_of_exists_const_eigenvalue_branch hL hp
    (fun a ↦ hv (fun _ ↦ a)) hlam hφ horth heig hkk' hbranch)

/-- On a 1-dimensional periodic torus of prime length `L > 2` with Bernoulli onsite potential
`v x ∈ {1, -1}`, if `H_t = Δ + t diag(v)` fails to have non-vanishing eigenvectors for every
`t ∈ ℝ`, then `v` has reflection symmetry. -/
theorem torusGraph_prime_reflection_of_forall_not_hasNonvanishingEigenvectors {L : ℕ}
    (hL : 2 < L) (hp : L.Prime) {v : TorusVertex (fun _ : Fin 1 ↦ L) → ℝ}
    (hv : ∀ x, v x = 1 ∨ v x = -1) :
    let _ : NeZero L := ⟨by omega⟩
    (∀ t : ℝ, ¬ HasNonvanishingEigenvectors
      (pencil ((torusGraph (fun _ : Fin 1 ↦ L)).lapMatrix ℝ) (Matrix.diagonal v) t)) →
    HasReflectionSymmetry (fun x : ZMod L ↦ v (fun _ ↦ x)) := by
  let _ : NeZero L := ⟨by omega⟩; dsimp only; intro hvan; have _ : Fact L.Prime := ⟨hp⟩
  exact reflection_of_forall_not_hasNonvanishingEigenvectors_lapZMod hL hp (fun a ↦ hv (fun _ ↦ a))
    fun t h ↦ hvan t ((hasNonvanishingEigenvectors_torus_finOne_iff hL v t).mpr h)

/-- On a 1-dimensional periodic torus of prime length `L > 2` with Bernoulli onsite potential
`v x ∈ {1, -1}`, `v` is a bad potential if and only if `v` has a reflection symmetry
`v (j + i) = v (j - i)` about some vertex `j`. -/
theorem torusGraph_prime_isBadPotential_iff_reflection {L : ℕ} (hL : 2 < L)
    (hp : L.Prime) {v : TorusVertex (fun _ : Fin 1 ↦ L) → ℝ} (hv : ∀ x, v x = 1 ∨ v x = -1) :
    let _ : NeZero L := ⟨by omega⟩
    IsBadPotential (torusGraph (fun _ : Fin 1 ↦ L)) v ↔
      HasReflectionSymmetry (fun x : ZMod L ↦ v (fun _ ↦ x)) := by
  let _ : NeZero L := ⟨by omega⟩; have _ : Fact L.Prime := ⟨hp⟩
  let u : ZMod L → ℝ := fun a ↦ v (fun _ ↦ a)
  have hu : ∀ a, u a = 1 ∨ u a = -1 := fun a ↦ hv (fun _ ↦ a); constructor
  · intro hbad; rw [isBadPotential_def, isBadPair_def] at hbad
    by_cases hconst : (∀ x, v x = 1) ∨ (∀ x, v x = -1)
    · exact hconst.elim (fun h1 ↦ ⟨0, fun i ↦ by dsimp only; simp [h1]⟩)
        (fun hm1 ↦ ⟨0, fun i ↦ by dsimp only; simp [hm1]⟩)
    · obtain ⟨lam, φ, hlam, hφ, horth, heig⟩ :=
        exists_analytic_orthonormal_eigenbasis_real (lapZMod_isHermitian L)
          (diagonal_isHermitian_zmod u)
      have hbad_u : IsBadPair (lapZMod L) (Matrix.diagonal u) := by
        rw [isBadPair_def]; intro t ⟨hs, hnv⟩; simp only [← pencil_def] at hbad hs hnv
        exact hbad t ⟨(hasSimpleEigenvalues_torus_finOne_iff hL v t).mpr hs,
          (hasNonvanishingEigenvectors_torus_finOne_iff hL v t).mpr hnv⟩
      rcases exists_fixed_degenerate_or_vanishing_of_isBadPair
        (lapZMod_isHermitian L) (diagonal_isHermitian_zmod u) hbad_u hlam hφ horth heig with
        ⟨k, k', hkk', hbranch⟩ | ⟨_, k, j, hvan_kj⟩
      · exact absurd (const_zmod_to_torusFinOne
          (const_of_exists_const_eigenvalue_branch hL hp hu hlam hφ horth heig hkk' hbranch)) hconst
      · exact reflection_of_forall_not_hasNonvanishingEigenvectors_lapZMod hL hp hu fun t hnv ↦
          (hasNonvanishingEigenvectors_def _).mp hnv (lam k t) (φ k t).ofLp
            (fun h0 ↦ (horth t).ne_zero k (by ext x; simp [h0]))
            (by simpa [pencil_def] using heig t k) j (hvan_kj t)
  · intro hrefl
    have hbad_u := isBadPair_lapZMod_of_reflection hL (hp.odd_of_ne_two (by omega)) hrefl
    rw [isBadPair_def] at hbad_u; rw [isBadPotential_def, isBadPair_def]
    simp only [← pencil_def] at hbad_u ⊢; intro t ⟨hs, hnv⟩
    exact hbad_u t ⟨(hasSimpleEigenvalues_torus_finOne_iff hL v t).mp hs,
      (hasNonvanishingEigenvectors_torus_finOne_iff hL v t).mp hnv⟩

end FourierPerturbation

/-! ### Theorem 1.4: Exact Probability and Asymptotic Limit on 1D Prime-Length Tori -/

section ExactProbability

private def boolEmbed {L : ℕ} (b : ZMod L → Bool) : TorusVertex (fun _ : Fin 1 ↦ L) → ℝ :=
  fun x ↦ if b (x 0) then 1 else -1

private lemma boolEmbed_injective (L : ℕ) : Function.Injective (boolEmbed (L := L)) := by
  intro b₁ b₂ h; ext a; have ha := congrFun h (fun _ ↦ a); simp only [boolEmbed] at ha
  cases h1 : b₁ a <;> cases h2 : b₂ a <;> simp_all <;> norm_num at ha

private lemma bernoulliMeasure_singleton_bool (q : unitInterval) (b : Bool) :
    (bernoulliMeasure (1 : ℝ) (-1) q).real {if b then (1 : ℝ) else -1} =
      if b then (q : ℝ) else 1 - (q : ℝ) := by
  cases b
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem
      q (measurableSet_singleton _) (by norm_num) rfl
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem
      q (measurableSet_singleton _) rfl (by norm_num)

private lemma pi_bernoulliMeasure_singleton_boolEmbed {L : ℕ} [NeZero L]
    (q : unitInterval) (b : ZMod L → Bool) :
    (Measure.pi (fun _ : TorusVertex (fun _ : Fin 1 ↦ L) ↦
        bernoulliMeasure (1 : ℝ) (-1) q)).real {boolEmbed b} =
      ∏ a : ZMod L, (if b a then (q : ℝ) else 1 - (q : ℝ)) := by
  have hpi : ({boolEmbed b} : Set (TorusVertex (fun _ : Fin 1 ↦ L) → ℝ)) =
      Set.pi Set.univ fun x ↦ {boolEmbed b x} := by ext v; simp [Set.pi, funext_iff]
  rw [Measure.real, hpi, Measure.pi_pi, ENNReal.toReal_prod]
  have hprod : ∏ x : TorusVertex (fun _ : Fin 1 ↦ L),
      (bernoulliMeasure (1 : ℝ) (-1) q {boolEmbed b x}).toReal =
      ∏ x : TorusVertex (fun _ : Fin 1 ↦ L), (if b (x 0) then (q : ℝ) else 1 - q) :=
    Finset.prod_congr rfl fun x _ ↦ by
      simpa [Measure.real, boolEmbed] using bernoulliMeasure_singleton_bool q (b (x 0))
  rw [hprod]; exact (torusFinOneEquiv L).prod_comp fun a : ZMod L ↦ if b a then (q : ℝ) else 1 - q

private lemma pi_bernoulliMeasure_compl_range_boolEmbed (L : ℕ) [NeZero L] (q : unitInterval) :
    Measure.pi (fun _ : TorusVertex (fun _ : Fin 1 ↦ L) ↦ bernoulliMeasure (1 : ℝ) (-1) q)
      (Set.range (boolEmbed (L := L)))ᶜ = 0 := by
  have hsub : (Set.range (boolEmbed (L := L)))ᶜ ⊆ ⋃ x : TorusVertex (fun _ : Fin 1 ↦ L),
        Set.pi Set.univ fun y ↦ if y = x then ({1, -1} : Set ℝ)ᶜ else Set.univ := by
    intro v hv; by_contra hnone; apply hv; refine ⟨fun a ↦ decide (v (fun _ ↦ a) = 1), ?_⟩; ext x
    have hx_not : v x ∉ ({1, -1} : Set ℝ)ᶜ := fun hmem ↦ hnone (Set.mem_iUnion.mpr ⟨x, fun y _ ↦ by
      by_cases hyx : y = x
      · subst hyx; simp [hmem]
      · simp [hyx]⟩)
    rw [Set.notMem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx_not
    have hx_eq : x = fun _ ↦ x 0 := by ext i; fin_cases i; rfl
    rcases hx_not with h1 | hm1
    · simp [boolEmbed, ← hx_eq, h1]
    · simp only [boolEmbed, ← hx_eq, hm1, decide_eq_true_eq]; norm_num
  refine measure_mono_null hsub (measure_iUnion_null fun x ↦ ?_)
  rw [Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ x)]; simp

private lemma boolEmbed_inter_eq_image (L : ℕ) [DecidableEq (TorusVertex (fun _ : Fin 1 ↦ L) → ℝ)]
    (S : Set (TorusVertex (fun _ : Fin 1 ↦ L) → ℝ)) (F : Finset (ZMod L → Bool))
    (hF : ∀ b : ZMod L → Bool, boolEmbed b ∈ S ↔ b ∈ F) :
    S ∩ Set.range (boolEmbed (L := L)) = ((F.image (boolEmbed (L := L)) : Finset _) : Set _) := by
  ext v; simp only [Set.mem_inter_iff, Set.mem_range, Finset.mem_coe, Finset.mem_image]
  exact ⟨by rintro ⟨hvS, b, rfl⟩; exact ⟨b, (hF b).mp hvS, rfl⟩,
    by rintro ⟨b, hbF, rfl⟩; exact ⟨(hF b).mpr hbF, b, rfl⟩⟩

private lemma pi_bernoulliMeasure_sdiff_range_null (L : ℕ) [NeZero L]
    (q : unitInterval) (S : Set (TorusVertex (fun _ : Fin 1 ↦ L) → ℝ)) :
    Measure.pi (fun _ : TorusVertex (fun _ : Fin 1 ↦ L) ↦ bernoulliMeasure (1 : ℝ) (-1) q)
      (S \ Set.range (boolEmbed (L := L))) = 0 :=
  measure_mono_null (fun _ h ↦ h.2) (pi_bernoulliMeasure_compl_range_boolEmbed L q)

private lemma pi_bernoulliMeasure_real_eq_sum {L : ℕ} [NeZero L] (q : unitInterval)
    (S : Set (TorusVertex (fun _ : Fin 1 ↦ L) → ℝ)) (F : Finset (ZMod L → Bool))
    (hF : ∀ b : ZMod L → Bool, boolEmbed b ∈ S ↔ b ∈ F) :
    (Measure.pi (fun _ : TorusVertex (fun _ : Fin 1 ↦ L) ↦
        bernoulliMeasure (1 : ℝ) (-1) q)).real S =
      ∑ b ∈ F, ∏ a : ZMod L, (if b a then (q : ℝ) else 1 - (q : ℝ)) := by
  classical
  have hnull := pi_bernoulliMeasure_sdiff_range_null L q S
  have hinter_eq := boolEmbed_inter_eq_image L S F hF
  let P : Measure (TorusVertex (fun _ : Fin 1 ↦ L) → ℝ) :=
    Measure.pi fun _ ↦ bernoulliMeasure (1 : ℝ) (-1) q
  have hmeas_eq : P S = P (S ∩ Set.range (boolEmbed (L := L))) := le_antisymm
    (by
      conv_lhs => rw [← Set.inter_union_sdiff S (Set.range (boolEmbed (L := L)))]
      exact (measure_union_le _ _).trans (by rw [hnull, add_zero]))
    (measure_mono Set.inter_subset_left)
  have hfin_meas : P ((F.image (boolEmbed (L := L)) : Finset _) : Set _) =
      ∑ v ∈ F.image (boolEmbed (L := L)), P {v} := by
    rw [show ((F.image (boolEmbed (L := L)) : Finset _) : Set _) =
        ⋃ v ∈ F.image (boolEmbed (L := L)), ({v} : Set _) by ext x; simp [eq_comm]]
    exact measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)
  simp only [Measure.real]; rw [hmeas_eq, hinter_eq, hfin_meas, ENNReal.toReal_sum,
    Finset.sum_image (fun b₁ _ b₂ _ h ↦ boolEmbed_injective L h)]
  · exact Finset.sum_congr rfl fun b _ ↦ by
      simpa only [P, Measure.real] using pi_bernoulliMeasure_singleton_boolEmbed q b
  · intro _ _; exact measure_ne_top _ _

private def reflCenterFinset (L : ℕ) [NeZero L] (j : ZMod L) : Finset (ZMod L → Bool) :=
  Finset.univ.filter fun b ↦ ∀ i : ZMod L, b (j + i) = b (j - i)
private def constBoolFinset (L : ℕ) [NeZero L] : Finset (ZMod L → Bool) :=
  Finset.univ.filter fun b ↦ (∀ x : ZMod L, b x = true) ∨ (∀ x : ZMod L, b x = false)
private lemma mem_reflCenterFinset_iff {L : ℕ} [NeZero L] (j : ZMod L) (b : ZMod L → Bool) :
    b ∈ reflCenterFinset L j ↔ ∀ i : ZMod L, b (j + i) = b (j - i) := by simp [reflCenterFinset]
private lemma mem_constBoolFinset_iff {L : ℕ} [NeZero L] (b : ZMod L → Bool) :
    b ∈ constBoolFinset L ↔ (∀ x : ZMod L, b x = true) ∨ (∀ x : ZMod L, b x = false) := by
  simp [constBoolFinset]
private lemma constBoolFinset_subset_reflCenterFinset {L : ℕ} [NeZero L] (j : ZMod L) :
    constBoolFinset L ⊆ reflCenterFinset L j := fun b hb ↦ by
  rw [mem_reflCenterFinset_iff]; rcases (mem_constBoolFinset_iff b).mp hb with h1 | h0
  · intro i; simp [h1]
  · intro i; simp [h0]

private lemma boolEmbed_isBadPotential_iff {L : ℕ} [NeZero L] (hL : 2 < L) (hp : L.Prime)
    (b : ZMod L → Bool) :
    IsBadPotential (torusGraph (fun _ : Fin 1 ↦ L)) (boolEmbed b) ↔
      b ∈ Finset.univ.biUnion (reflCenterFinset L) := by
  have hv : ∀ x : TorusVertex (fun _ : Fin 1 ↦ L), boolEmbed b x = 1 ∨ boolEmbed b x = -1 :=
    fun x ↦ by cases hb : b (x 0) <;> simp [boolEmbed, hb]
  have hiff := torusGraph_prime_isBadPotential_iff_reflection hL hp hv
  dsimp only at hiff
  rw [hiff, hasReflectionSymmetry_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_reflCenterFinset_iff, boolEmbed]
  constructor
  · rintro ⟨j, hj⟩; refine ⟨j, fun i ↦ ?_⟩; have hi := hj i
    cases h1 : b (j + i) <;> cases h2 : b (j - i) <;>
      simp only [h1, h2, Bool.true_eq_false, ↓reduceIte] at hi ⊢ <;> norm_num at hi
  · rintro ⟨j, hj⟩; exact ⟨j, fun i ↦ by simp [hj i]⟩

private lemma reflCenterFinset_inter_eq_const {L : ℕ} [NeZero L] (hL : 2 < L)
    [Fact L.Prime] {j k : ZMod L} (hjk : j ≠ k) :
    reflCenterFinset L j ∩ reflCenterFinset L k = constBoolFinset L := by
  ext b; simp only [Finset.mem_inter, mem_reflCenterFinset_iff, mem_constBoolFinset_iff]
  constructor
  · rintro ⟨hj, hk⟩
    have hj_sub : ∀ x : ZMod L, b (2 * j - x) = b x := fun x ↦ by
      have h := hj (x - j)
      rwa [show j + (x - j) = x by ring, show j - (x - j) = 2 * j - x by ring, eq_comm] at h
    have hk_sub : ∀ x : ZMod L, b (2 * k - x) = b x := fun x ↦ by
      have h := hk (x - k)
      rwa [show k + (x - k) = x by ring, show k - (x - k) = 2 * k - x by ring, eq_comm] at h
    let δ : ZMod L := 2 * (k - j)
    have hδ0 : δ ≠ 0 := mul_ne_zero (zmod_two_ne_zero hL) (sub_ne_zero.mpr (Ne.symm hjk))
    have hstep : ∀ x : ZMod L, b (x + δ) = b x := fun x ↦ by
      rw [show x + δ = 2 * k - (2 * j - x) by dsimp only [δ]; ring, hk_sub, hj_sub]
    have hiter : ∀ m : ℕ, b ((m : ZMod L) * δ) = b 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [show (((m + 1 : ℕ) : ZMod L)) * δ = (m : ZMod L) * δ + δ by
          rw [Nat.cast_add, Nat.cast_one]; ring, hstep, ih]
    have hall : ∀ y : ZMod L, b y = b 0 := fun y ↦ by
      rw [show y = ((y * δ⁻¹).val : ZMod L) * δ by
        rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hδ0, mul_one]]; exact hiter _
    cases hb0 : b 0
    · exact Or.inr fun x ↦ (hall x).trans hb0
    · exact Or.inl fun x ↦ (hall x).trans hb0
  · intro hc; have hmem := (mem_constBoolFinset_iff b).mpr hc
    exact ⟨(mem_reflCenterFinset_iff j b).mp (constBoolFinset_subset_reflCenterFinset j hmem),
      (mem_reflCenterFinset_iff k b).mp (constBoolFinset_subset_reflCenterFinset k hmem)⟩

private noncomputable def halfLineEquiv (L : ℕ) [NeZero L] (hL : 2 < L) (hodd : Odd L) :
    Option (Fin ((L - 1) / 2) × Bool) ≃ ZMod L := by
  let h : ℕ := (L - 1) / 2
  have hL_eq : L = 2 * h + 1 := by rcases hodd with ⟨k, rfl⟩; dsimp only [h]; omega
  let f : Option (Fin h × Bool) → ZMod L := fun o ↦ match o with
    | none => 0 | some (k, true) => ((k.1 + 1 : ℕ) : ZMod L)
    | some (k, false) => -((k.1 + 1 : ℕ) : ZMod L)
  have hpos_ne : ∀ k : Fin h, ((k.1 + 1 : ℕ) : ZMod L) ≠ 0 := fun k h0 ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (k.1 + 1) L).mp h0); omega
  have hpos_ne_neg : ∀ k₁ k₂ : Fin h,
      ((k₁.1 + 1 : ℕ) : ZMod L) ≠ -((k₂.1 + 1 : ℕ) : ZMod L) := fun k₁ k₂ heq ↦ by
    have hsum0 : ((k₁.1 + 1 + (k₂.1 + 1) : ℕ) : ZMod L) = 0 := by
      rw [Nat.cast_add, heq, neg_add_cancel]
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ L).mp hsum0); omega
  have hpos_inj : ∀ k₁ k₂ : Fin h,
      ((k₁.1 + 1 : ℕ) : ZMod L) = ((k₂.1 + 1 : ℕ) : ZMod L) → k₁ = k₂ := fun k₁ k₂ heq ↦ by
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  have hinj : Function.Injective f := by
    rintro (_ | ⟨k₁, b₁⟩) (_ | ⟨k₂, b₂⟩) heq
    · rfl
    · cases b₂ <;> dsimp only [f] at heq <;>
        exact absurd heq.symm (by first | exact neg_ne_zero.mpr (hpos_ne k₂) | exact hpos_ne k₂)
    · cases b₁ <;> dsimp only [f] at heq <;>
        exact absurd heq (by first | exact neg_ne_zero.mpr (hpos_ne k₁) | exact hpos_ne k₁)
    · cases b₁ <;> cases b₂
      · obtain rfl := hpos_inj k₁ k₂ (neg_injective heq); rfl
      · exact absurd heq.symm (hpos_ne_neg k₂ k₁)
      · exact absurd heq (hpos_ne_neg k₁ k₂)
      · obtain rfl := hpos_inj k₁ k₂ heq; rfl
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    omega⟩)

private lemma sum_reflCenterFinset_zero {L : ℕ} [NeZero L] (hL : 2 < L) (hodd : Odd L) (p : ℝ) :
    (∑ b ∈ reflCenterFinset L 0, ∏ a : ZMod L, (if b a then p else 1 - p)) =
      (p ^ 2 + (1 - p) ^ 2) ^ ((L - 1) / 2) := by
  let h : ℕ := (L - 1) / 2; let e := halfLineEquiv L hL hodd
  let encode : Bool × (Fin h → Bool) → (ZMod L → Bool) := fun ⟨b₀, c⟩ a ↦
    match e.symm a with | none => b₀ | some (k, _) => c k
  have hencode_mem : ∀ z : Bool × (Fin h → Bool), encode z ∈ reflCenterFinset L 0 := by
    rintro ⟨b₀, c⟩; rw [mem_reflCenterFinset_iff]; intro i; simp only [zero_add, zero_sub]
    rcases ho : e.symm i with _ | ⟨k, side⟩
    · have hi0 : i = 0 := by have := congrArg e ho; simpa [e, halfLineEquiv] using this
      subst hi0; simp
    · have hneg_eq : -i = e (some (k, !side)) := by
        rw [(Equiv.symm_apply_eq e).mp ho]; cases side <;> simp [e, halfLineEquiv]
      simp [encode, ho, (Equiv.symm_apply_eq e).mpr hneg_eq]
  have hencode_inj : Function.Injective encode := by
    rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ heq
    have hb : b₁ = b₂ := by have h0 := congrFun heq (e none); simpa [encode] using h0
    have hc : c₁ = c₂ := funext fun k ↦ by
      have hk := congrFun heq (e (some (k, true))); simpa [encode] using hk
    subst hb; subst hc; rfl
  have hencode_surj : ∀ b ∈ reflCenterFinset L 0, ∃ z : Bool × (Fin h → Bool), encode z = b := by
    intro b hb; rw [mem_reflCenterFinset_iff] at hb
    refine ⟨(b 0, fun k ↦ b (e (some (k, true)))), funext fun a ↦ ?_⟩
    rcases ho : e.symm a with _ | ⟨k, side⟩
    · have ha0 : a = 0 := by have := congrArg e ho; simpa [e, halfLineEquiv] using this
      rw [ha0] at ho ⊢; simp [encode, ho]
    · have ha_eq : a = e (some (k, side)) := (Equiv.symm_apply_eq e).mp ho; cases side
      · have ho_neg : e.symm (-e (some (k, true))) = some (k, false) :=
          (Equiv.symm_apply_eq e).mpr (by simp [e, halfLineEquiv])
        have hrefl := hb (e (some (k, true))); simp only [zero_add, zero_sub] at hrefl
        simp only [encode, ha_eq, show e (some (k, false)) = -e (some (k, true)) by
          simp [e, halfLineEquiv], ho_neg, hrefl]
      · simp [encode, ha_eq]
  rw [show (∑ b ∈ reflCenterFinset L 0, ∏ a : ZMod L, (if b a then p else 1 - p)) =
      ∑ z : Bool × (Fin h → Bool), ∏ a : ZMod L, (if encode z a then p else 1 - p) from
    (Finset.sum_bij (fun z (_ : z ∈ Finset.univ) ↦ encode z) (fun z _ ↦ hencode_mem z)
      (fun z₁ _ z₂ _ h ↦ hencode_inj h)
      (fun b hb ↦ let ⟨z, hz⟩ := hencode_surj b hb; ⟨z, Finset.mem_univ z, hz⟩)
      (fun _ _ ↦ rfl)).symm, Fintype.sum_prod_type]
  have hterm : ∀ (b₀ : Bool) (c : Fin h → Bool),
      (∏ a : ZMod L, (if encode (b₀, c) a then p else 1 - p)) =
      (if b₀ then p else 1 - p) * ∏ k : Fin h, (if c k then p else 1 - p) ^ 2 := fun b₀ c ↦ by
    rw [← e.prod_comp, Fintype.prod_option, Fintype.prod_prod_type]
    simp only [encode, Equiv.symm_apply_apply]; congr 1
    exact Finset.prod_congr rfl fun k _ ↦ by rw [Fintype.prod_bool]; ring
  have hsum_c : ∀ b₀ : Bool,
      (∑ c : Fin h → Bool, ∏ a : ZMod L, (if encode (b₀, c) a then p else 1 - p)) =
      (if b₀ then p else 1 - p) * (p ^ 2 + (1 - p) ^ 2) ^ h := fun b₀ ↦ by
    simp_rw [hterm]; rw [← Finset.mul_sum,
      ← Fintype.prod_sum (f := fun (_ : Fin h) (b : Bool) ↦ (if b then p else 1 - p) ^ 2)]
    congr 1; simp
  simp_rw [hsum_c]; rw [← Finset.sum_mul, Fintype.sum_bool]; dsimp only [h]; simp

private lemma sum_reflCenterFinset_eq {L : ℕ} [NeZero L] (hL : 2 < L) (hodd : Odd L) (p : ℝ)
    (j : ZMod L) :
    (∑ b ∈ reflCenterFinset L j, ∏ a : ZMod L, (if b a then p else 1 - p)) =
      (p ^ 2 + (1 - p) ^ 2) ^ ((L - 1) / 2) := by
  let shift : (ZMod L → Bool) → (ZMod L → Bool) := fun b a ↦ b (a - j)
  rw [← sum_reflCenterFinset_zero hL hodd p]; symm
  refine Finset.sum_bij (fun b (_ : b ∈ reflCenterFinset L 0) ↦ shift b)
    (fun b hb ↦ (mem_reflCenterFinset_iff j (shift b)).mpr fun i ↦ by
      have h := (mem_reflCenterFinset_iff 0 b).mp hb i
      simp only [shift, show j + i - j = 0 + i by ring, show j - i - j = 0 - i by ring]; exact h)
    (fun b₁ _ b₂ _ h ↦ funext fun a ↦ by simpa [shift] using congrFun h (a + j))
    (fun b' hb' ↦ ⟨fun a ↦ b' (a + j), (mem_reflCenterFinset_iff 0 _).mpr fun i ↦ by
        rw [show 0 + i + j = j + i by ring, show 0 - i + j = j - i by ring]
        exact (mem_reflCenterFinset_iff j b').mp hb' i,
      funext fun a ↦ by simp [shift]⟩)
    fun b _ ↦ ((Equiv.subRight j).prod_comp fun a : ZMod L ↦ if b a then p else 1 - p).symm

private lemma sum_constBoolFinset {L : ℕ} [NeZero L] (p : ℝ) :
    (∑ b ∈ constBoolFinset L, ∏ a : ZMod L, (if b a then p else 1 - p)) = p ^ L + (1 - p) ^ L := by
  let bTrue : ZMod L → Bool := fun _ ↦ true; let bFalse : ZMod L → Bool := fun _ ↦ false
  have hne : bTrue ≠ bFalse := fun h ↦ by have h0 := congrFun h 0; simp [bTrue, bFalse] at h0
  have heq : constBoolFinset L = {bTrue, bFalse} := by
    ext b; rw [mem_constBoolFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (funext h1)) (fun h0 ↦ Or.inr (funext h0)),
      fun h ↦ h.elim (fun h1 ↦ Or.inl fun _ ↦ by rw [h1]) (fun h0 ↦ Or.inr fun _ ↦ by rw [h0])⟩
  rw [heq, Finset.sum_pair hne]; simp [bTrue, bFalse, Finset.prod_const, ZMod.card]

private lemma torusGraph_prime_isBadPotential_prob_eq_aux {L : ℕ} [NeZero L] (hL : 2 < L)
    (hp : L.Prime) [Fact L.Prime] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Measure.pi (fun _ : TorusVertex (fun _ : Fin 1 ↦ L) ↦
        bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩)).real
      {v | IsBadPotential (torusGraph (fun _ : Fin 1 ↦ L)) v} =
    (L : ℝ) * (p ^ 2 + (1 - p) ^ 2) ^ ((L - 1) / 2) - ((L : ℝ) - 1) * (p ^ L + (1 - p) ^ L) := by
  classical
  have hodd : Odd L := hp.odd_of_ne_two (by omega)
  let F : Finset (ZMod L → Bool) := Finset.univ.biUnion (reflCenterFinset L)
  rw [pi_bernoulliMeasure_real_eq_sum ⟨p, hp0, hp1⟩ _ F fun b ↦ by
    rw [Set.mem_ofPred_eq]; exact boolEmbed_isBadPotential_iff hL hp b]
  let w : (ZMod L → Bool) → ℝ := fun b ↦ ∏ a : ZMod L, (if b a then p else 1 - p)
  change ∑ b ∈ F, w b = _; have hC_sub : constBoolFinset L ⊆ F := fun b hb ↦
    Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, constBoolFinset_subset_reflCenterFinset 0 hb⟩
  have hdisj : (↑(Finset.univ : Finset (ZMod L)) : Set (ZMod L)).PairwiseDisjoint
      (fun j : ZMod L ↦ reflCenterFinset L j \ constBoolFinset L) := fun j _ k _ hjk ↦ by
    simp only [Function.onFun, Finset.disjoint_left]; intro b hbj hbk
    rw [Finset.mem_sdiff] at hbj hbk; apply hbj.2
    have hmem : b ∈ reflCenterFinset L j ∩ reflCenterFinset L k :=
      Finset.mem_inter.mpr ⟨hbj.1, hbk.1⟩
    rwa [reflCenterFinset_inter_eq_const hL hjk] at hmem
  have hsum_sdiff : ∑ b ∈ F \ constBoolFinset L, w b =
      ∑ j : ZMod L, ((∑ b ∈ reflCenterFinset L j, w b) - ∑ b ∈ constBoolFinset L, w b) := by
    rw [show F \ constBoolFinset L =
        Finset.univ.biUnion (fun j : ZMod L ↦ reflCenterFinset L j \ constBoolFinset L) by
          ext b; simp [F], Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun j _ ↦
      eq_sub_of_add_eq (Finset.sum_sdiff (constBoolFinset_subset_reflCenterFinset j))
  rw [← Finset.sum_sdiff hC_sub, hsum_sdiff, Finset.sum_congr rfl fun j _ ↦ by
    rw [sum_reflCenterFinset_eq hL hodd p j, sum_constBoolFinset p]]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, sum_constBoolFinset p]; ring

/-- For a 1-dimensional periodic torus `torusGraph (fun _ : Fin 1 ↦ L)` of prime length `L > 2`
and Bernoulli(`p`) onsite potential (`0 ≤ p ≤ 1`), the probability of obtaining a bad potential
equals `L * (p ^ 2 + (1 - p) ^ 2) ^ ((L - 1) / 2) - (L - 1) * (p ^ L + (1 - p) ^ L)`. -/
theorem torusGraph_prime_isBadPotential_prob_eq {L : ℕ} (hL : 2 < L) (hp : L.Prime)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let _ : NeZero L := ⟨by omega⟩
    (Measure.pi (fun _ : TorusVertex (fun _ : Fin 1 ↦ L) ↦
        bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩)).real
      {v | IsBadPotential (torusGraph (fun _ : Fin 1 ↦ L)) v} =
    (L : ℝ) * (p ^ 2 + (1 - p) ^ 2) ^ ((L - 1) / 2) -
      ((L : ℝ) - 1) * (p ^ L + (1 - p) ^ L) := by
  let _ : NeZero L := ⟨by omega⟩; have _ : Fact L.Prime := ⟨hp⟩
  exact torusGraph_prime_isBadPotential_prob_eq_aux hL hp hp0 hp1

private lemma torusGraph_prime_isGoodPotential_prob_eq_aux {L : ℕ} [NeZero L] (hL : 2 < L)
    (hp : L.Prime) [Fact L.Prime] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Measure.pi (fun _ : TorusVertex (fun _ : Fin 1 ↦ L) ↦
        bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩)).real
      {v | IsGoodPotential (torusGraph (fun _ : Fin 1 ↦ L)) v} =
    1 - ((L : ℝ) * (p ^ 2 + (1 - p) ^ 2) ^ ((L - 1) / 2) -
      ((L : ℝ) - 1) * (p ^ L + (1 - p) ^ L)) := by
  classical
  let Sbad : Set (TorusVertex (fun _ : Fin 1 ↦ L) → ℝ) :=
    {v | IsBadPotential (torusGraph (fun _ : Fin 1 ↦ L)) v}
  have hcompl : {v | IsGoodPotential (torusGraph (fun _ : Fin 1 ↦ L)) v} = Sbadᶜ := by
    ext v; simp only [Sbad, Set.mem_ofPred_eq, Set.mem_compl_iff,
      isGoodPotential_def, isBadPotential_def]
    exact ⟨fun hg hb ↦ hb.not_isGoodPair hg, fun hnb ↦ (isGoodPair_or_isBadPair
        ((torusGraph (fun _ : Fin 1 ↦ L)).isHermitian_lapMatrix ℝ)
        (diagonal_isHermitian_zmod _)).resolve_right hnb⟩
  have hbad_meas : NullMeasurableSet Sbad
      (Measure.pi (fun _ : TorusVertex (fun _ : Fin 1 ↦ L) ↦
        bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0, hp1⟩)) := by
    let F : Finset (ZMod L → Bool) := Finset.univ.biUnion (reflCenterFinset L)
    have hinter_eq := boolEmbed_inter_eq_image L Sbad F fun b ↦ by
      simp only [Sbad, Set.mem_ofPred_eq]; exact boolEmbed_isBadPotential_iff hL hp b
    rw [← Set.inter_union_sdiff Sbad (Set.range (boolEmbed (L := L)))]
    exact (hinter_eq ▸ (F.image (boolEmbed (L := L))).measurableSet.nullMeasurableSet).union
      (NullMeasurableSet.of_null (pi_bernoulliMeasure_sdiff_range_null L ⟨p, hp0, hp1⟩ Sbad))
  rw [hcompl, probReal_compl_eq_one_sub₀ hbad_meas,
    torusGraph_prime_isBadPotential_prob_eq_aux hL hp hp0 hp1]

/-- For any non-degenerate Bernoulli parameter `0 < p < 1`, the probability that a random onsite
potential on the 1-dimensional prime-length periodic torus `torusGraph (fun _ : Fin 1 ↦ L)` is
good converges to `1` as `L → ∞`. -/
theorem tendsto_torusGraph_prime_isGoodPotential_prob_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun L : ℕ ↦ if h : 2 < L ∧ L.Prime then
        let _ : NeZero L := ⟨h.2.ne_zero⟩
        (Measure.pi (fun _ : TorusVertex (fun _ : Fin 1 ↦ L) ↦
          bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0.le, hp1.le⟩)).real
          {v | IsGoodPotential (torusGraph (fun _ : Fin 1 ↦ L)) v}
      else (1 : ℝ)) atTop (𝓝 1) := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1; have hq1 : 1 - p < 1 := sub_lt_self 1 hp0
  let r : ℝ := p ^ 2 + (1 - p) ^ 2; have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hp_sq : p ^ 2 < p := by nlinarith
    have hq_sq : (1 - p) ^ 2 < 1 - p := by nlinarith
    dsimp only [r]; linarith
  have ht_half : Tendsto (fun L : ℕ ↦ (L - 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b + 1, fun n hn ↦ by omega⟩
  have ht_r1 := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).comp ht_half
  have ht_r0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp ht_half
  have ht_r_dom : Tendsto (fun L : ℕ ↦ (L : ℝ) * r ^ ((L - 1) / 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (ht_r1.const_mul 2).add (ht_r0.const_mul 2)) (fun _ ↦ by positivity)
      fun L ↦ ?_
    have hL_le : (L : ℝ) ≤ 2 * (((L - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : L ≤ _)
    nlinarith [pow_nonneg hr0 ((L - 1) / 2)]
  have ht_tail : Tendsto (fun L : ℕ ↦ ((L : ℝ) - 1) * (p ^ L + (1 - p) ^ L)) atTop (𝓝 0) := by
    rw [show (fun L : ℕ ↦ ((L : ℝ) - 1) * (p ^ L + (1 - p) ^ L)) = fun L : ℕ ↦
        ((L : ℝ) * p ^ L - p ^ L) + ((L : ℝ) * (1 - p) ^ L - (1 - p) ^ L) by funext L; ring]
    simpa using ((tendsto_self_mul_const_pow_of_lt_one (le_of_lt hp0) hp1).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hp0) hp1)).add
      ((tendsto_self_mul_const_pow_of_lt_one (le_of_lt hq0) hq1).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq0) hq1))
  have ht_good : Tendsto (fun L : ℕ ↦ 1 - ((L : ℝ) * r ^ ((L - 1) / 2) -
      ((L : ℝ) - 1) * (p ^ L + (1 - p) ^ L))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (ht_r_dom.sub ht_tail)
  have h_eq : ∀ L : ℕ, (if h : 2 < L ∧ L.Prime then
        let _ : NeZero L := ⟨h.2.ne_zero⟩
        (Measure.pi (fun _ : TorusVertex (fun _ : Fin 1 ↦ L) ↦
          bernoulliMeasure (1 : ℝ) (-1) ⟨p, hp0.le, hp1.le⟩)).real
          {v | IsGoodPotential (torusGraph (fun _ : Fin 1 ↦ L)) v}
      else (1 : ℝ)) = if 2 < L ∧ L.Prime then 1 - ((L : ℝ) * r ^ ((L - 1) / 2) -
        ((L : ℝ) - 1) * (p ^ L + (1 - p) ^ L)) else 1 := fun L ↦ by
    split_ifs with h
    · obtain ⟨hL, hp⟩ := h; let _ : NeZero L := ⟨hp.ne_zero⟩; have _ : Fact L.Prime := ⟨hp⟩
      exact torusGraph_prime_isGoodPotential_prob_eq_aux hL hp (le_of_lt hp0) (le_of_lt hp1)
    · rfl
  simp_rw [h_eq]; exact Tendsto.if' ht_good tendsto_const_nhds

end ExactProbability

end Papers.arxiv_2512_00278
