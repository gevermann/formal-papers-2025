module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Wu, Guangxu Yang, Penghui Yao, "A
   Lifting Theorem for Hybrid Classical-Quantum Communication Complexity", arXiv:2511.17227,
   https://arxiv.org/abs/2511.17227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17227.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Polynomial Characterization of Approximate Degree

Unconditional proof under standard Lean axioms of Lemma 2.1 (`lem:dual_polynomial`, citing
Sherstov [She11, Theorem 3.2]) in `contents/prelim.tex`: if `deg_ε(f) ≥ d` (with `d ≥ 1`, or for
any `d` when `∃ x, ε ≤ |f x|`, in particular for all `{±1}`-valued Boolean functions), then there
exists a dual polynomial `ψ : {0, 1}^ι → ℝ` satisfying `‖ψ‖₁ = 1`, `⟨f, ψ⟩ ≥ ε`, and `ψ̂_S = 0`
for every `S` with `|S| < d`.

The proof uses linear programming strong duality (`Matrix.exists_isGreatest_isLeast_dotProduct`
from `CslibFrontier`). We also record a compiling counterexample at the boundary `d = 0`, `f = 0`,
`ε = 1/3` showing why `d ≥ 1` (or `f` being `{±1}`-valued) is necessary for general real-valued
functions.
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset Matrix

/-- LP-duality core: for `d ≥ 1` and `ε ≥ 0`, if `realApproxDegree ε f ≥ d`, there is a dual
polynomial `ψ` with `‖ψ‖₁ = 1`, `⟨f, ψ⟩ > ε`, and `ψ̂_S = 0` for all `|S| < d`. -/
theorem exists_dual_polynomial_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : d ≤ realApproxDegree ε f) :
    ∃ ψ : (ι → Bool) → ℝ,
      l1Norm ψ = 1 ∧
      ε < innerProd f ψ ∧
      ∀ S : Finset ι, S.card < d → fourierCoeff ψ S = 0 := by
  classical
  let Low := {S : Finset ι // S.card < d}
  -- Variables: `Unit ⊕ Low`, where `.inl ()` is `t` and `.inr S` is coefficient `a_S`.
  -- Rows: `(ι → Bool) ⊕ (ι → Bool)`, encoding `-t + ∑ a_S χ_S(x) ≤ f(x)` and
  -- `-t - ∑ a_S χ_S(x) ≤ -f(x)`.
  let A : Matrix ((ι → Bool) ⊕ (ι → Bool)) (Unit ⊕ Low) ℝ :=
    Matrix.of fun r col =>
      match r, col with
      | .inl _, .inl () => -1
      | .inl x, .inr S => chi ℝ S.1 x
      | .inr _, .inl () => -1
      | .inr x, .inr S => -chi ℝ S.1 x
  let b : (ι → Bool) ⊕ (ι → Bool) → ℝ :=
    fun r => match r with | .inl x => f x | .inr x => -f x
  let c : Unit ⊕ Low → ℝ :=
    fun col => match col with | .inl () => -1 | .inr _ => 0
  -- Primal feasibility: `a = 0`, `t = l1Norm f`.
  have hP : ∃ u : Unit ⊕ Low → ℝ, A *ᵥ u ≤ b := by
    refine ⟨fun col => match col with | .inl () => l1Norm f | .inr _ => 0, fun r => ?_⟩
    cases r with
    | inl x =>
      have hle : |f x| ≤ l1Norm f :=
        Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)
      have hrow : (A *ᵥ fun col => match col with | .inl () => l1Norm f | .inr _ => 0) (.inl x) =
          -l1Norm f := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A]
      rw [hrow]
      change -l1Norm f ≤ f x
      linarith [(abs_le.mp hle).1]
    | inr x =>
      have hle : |f x| ≤ l1Norm f :=
        Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)
      have hrow : (A *ᵥ fun col => match col with | .inl () => l1Norm f | .inr _ => 0) (.inr x) =
          -l1Norm f := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A]
      rw [hrow]
      change -l1Norm f ≤ -f x
      linarith [(abs_le.mp hle).2]
  -- Dual feasibility: constant uniform `y = 1 / (2 * 2^|ι|)`.
  have hD : ∃ y : (ι → Bool) ⊕ (ι → Bool) → ℝ, 0 ≤ y ∧ y ᵥ* A = c := by
    let N : ℝ := (Fintype.card (ι → Bool) : ℝ)
    have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ => (2 * N)⁻¹, fun _ => by positivity, ?_⟩
    ext col
    cases col with
    | inl u =>
      rcases u with ⟨⟩
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, c, Matrix.of_apply,
        mul_neg, mul_one, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change -(N * (2 * N)⁻¹) + -(N * (2 * N)⁻¹) = -1
      field_simp [hN.ne']
      ring
    | inr S =>
      simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, c]
  -- Apply strong LP duality.
  obtain ⟨v, hvP, hvD⟩ := Matrix.exists_isGreatest_isLeast_dotProduct A b c hP hD
  obtain ⟨u, huFeas, huVal⟩ := hvP.1
  obtain ⟨y, ⟨hyNonneg, hyEq⟩, hyVal⟩ := hvD.1
  -- Extract primal optimal approximating polynomial of degree `< d` (hence `≤ d - 1`).
  let tStar : ℝ := u (.inl ())
  let pStar : (ι → Bool) → ℝ := fun x => ∑ S : Low, u (.inr S) * chi ℝ S.1 x
  have hpMem : pStar ∈ lowDegree ℝ ι (d - 1) := by
    have hsum : pStar = ∑ S : Low, u (.inr S) • chi ℝ S.1 := by
      funext x; simp [pStar, Finset.sum_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
    exact lowDegree_mono (by omega : S.1.card ≤ d - 1) (chi_mem_lowDegree S.1)
  have hpErr : ∀ x : ι → Bool, |f x - pStar x| ≤ tStar := by
    intro x
    have h1 : (A *ᵥ u) (.inl x) ≤ b (.inl x) := huFeas (.inl x)
    have h2 : (A *ᵥ u) (.inr x) ≤ b (.inr x) := huFeas (.inr x)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, Matrix.of_apply,
      Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, neg_mul, one_mul] at h1 h2
    have hsum1 : ∑ S : Low, chi ℝ S.1 x * u (.inr S) = pStar x :=
      Finset.sum_congr rfl fun S _ => mul_comm _ _
    have hsum2 : ∑ S : Low, -(chi ℝ S.1 x * u (.inr S)) = -pStar x := by
      rw [Finset.sum_neg_distrib, hsum1]
    rw [hsum1] at h1
    rw [hsum2] at h2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have htGt : ε < tStar := by
    by_contra hle
    push Not at hle
    have hle_deg : realApproxDegree ε f ≤ d - 1 :=
      realApproxDegree_le_of_mem_lowDegree hpMem fun x => (hpErr x).trans hle
    omega
  -- Extract dual polynomial `ψ x = y (.inr x) - y (.inl x)`.
  let ψ₀ : (ι → Bool) → ℝ := fun x => y (.inr x) - y (.inl x)
  have hcu : c ⬝ᵥ u = -tStar := by
    simp [dotProduct, Fintype.sum_sum_type, c, tStar]
  have hyb : y ⬝ᵥ b = -innerProd f ψ₀ := by
    simp only [dotProduct, Fintype.sum_sum_type, b, innerProd_eq_sum, ψ₀]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hsum_y : ∑ x : ι → Bool, (y (.inl x) + y (.inr x)) = 1 := by
    have hcol := congrFun hyEq (.inl ())
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, c, Matrix.of_apply,
      mul_neg, mul_one, Finset.sum_neg_distrib] at hcol
    rw [Finset.sum_add_distrib]
    linarith
  have hIP : innerProd f ψ₀ = tStar := by linarith
  have hOrth : ∀ S : Finset ι, S.card < d → fourierCoeff ψ₀ S = 0 := by
    intro S hS
    have hcol := congrFun hyEq (.inr ⟨S, hS⟩)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, c, Matrix.of_apply,
      mul_neg, Finset.sum_neg_distrib] at hcol
    rw [fourierCoeff_eq_sum]
    have hzero : ∑ x : ι → Bool, ψ₀ x * chi ℝ S x = 0 := by
      have hsub : ∑ x : ι → Bool, ψ₀ x * chi ℝ S x =
          (∑ x : ι → Bool, y (.inr x) * chi ℝ S x) -
            (∑ x : ι → Bool, y (.inl x) * chi ℝ S x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by simp [ψ₀]; ring
      rw [hsub]
      linarith
    rw [hzero, zero_div]
  have hl1_le : l1Norm ψ₀ ≤ 1 := by
    calc l1Norm ψ₀ = ∑ x, |y (.inr x) - y (.inl x)| := rfl
      _ ≤ ∑ x, (y (.inl x) + y (.inr x)) := Finset.sum_le_sum fun x _ => by
          have h1 : 0 ≤ y (.inl x) := hyNonneg (.inl x)
          have h2 : 0 ≤ y (.inr x) := hyNonneg (.inr x)
          rw [abs_le]; constructor <;> linarith
      _ = 1 := hsum_y
  have hl1_pos : 0 < l1Norm ψ₀ := by
    by_contra hle
    push Not at hle
    have h0 : l1Norm ψ₀ = 0 := le_antisymm hle (l1Norm_nonneg ψ₀)
    have hψ0 : ∀ x, ψ₀ x = 0 := fun x => by
      have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => abs_nonneg (ψ₀ y))).mp h0 x
        (Finset.mem_univ x)
      exact abs_eq_zero.mp hsum0
    have hIP0 : innerProd f ψ₀ = 0 := by simp [innerProd_eq_sum, hψ0]
    linarith
  -- Normalize `ψ := (l1Norm ψ₀)⁻¹ • ψ₀`.
  let ψ : (ι → Bool) → ℝ := fun x => (l1Norm ψ₀)⁻¹ * ψ₀ x
  refine ⟨ψ, ?_, ?_, ?_⟩
  · simp only [l1Norm_eq_sum, ψ, abs_mul, ← Finset.mul_sum]
    rw [show (∑ x : ι → Bool, |ψ₀ x|) = l1Norm ψ₀ from rfl, abs_of_pos (inv_pos.mpr hl1_pos)]
    exact inv_mul_cancel₀ hl1_pos.ne'
  · have hIP' : innerProd f ψ = (l1Norm ψ₀)⁻¹ * innerProd f ψ₀ := by
      simp only [innerProd_eq_sum, ψ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hIP', hIP]
    have h1 : 1 ≤ (l1Norm ψ₀)⁻¹ := one_le_inv₀ hl1_pos |>.mpr hl1_le
    have htPos : 0 < tStar := lt_of_le_of_lt hε htGt
    calc ε < tStar := htGt
      _ = 1 * tStar := (one_mul _).symm
      _ ≤ (l1Norm ψ₀)⁻¹ * tStar := mul_le_mul_of_nonneg_right h1 htPos.le
  · intro S hS
    rw [fourierCoeff_eq_sum]
    have hscale : ∑ x, ψ x * chi ℝ S x = (l1Norm ψ₀)⁻¹ * ∑ x, ψ₀ x * chi ℝ S x := by
      simp only [ψ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hzero : ∑ x, ψ₀ x * chi ℝ S x = 0 := by
      have h0 := hOrth S hS
      rw [fourierCoeff_eq_sum, div_eq_zero_iff] at h0
      exact h0.resolve_right (by positivity)
    rw [hscale, hzero, mul_zero, zero_div]

/-- **Lemma 2.1 (`lem:dual_polynomial`, [She11, Theorem 3.2])** for `{±1}`-valued Boolean functions
(and any `d : ℕ`, including `d = 0`): if `deg_ε(f) ≥ d` for `0 ≤ ε < 1`, there exists `ψ` with
`‖ψ‖₁ = 1`, `⟨f, ψ⟩ ≥ ε`, and `ψ̂_S = 0` for all `|S| < d`. -/
theorem dual_polynomial_of_signValued {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hf : IsSignValued f) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {d : ℕ} (hdeg : d ≤ realApproxDegree ε f) :
    ∃ ψ : (ι → Bool) → ℝ,
      l1Norm ψ = 1 ∧
      ε ≤ innerProd f ψ ∧
      ∀ S : Finset ι, S.card < d → fourierCoeff ψ S = 0 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let x₀ : ι → Bool := fun _ => false
    let ψ : (ι → Bool) → ℝ := fun x => if x = x₀ then f x₀ else 0
    refine ⟨ψ, ?_, ?_, fun _ hS => absurd hS (Nat.not_lt_zero _)⟩
    · simp only [l1Norm_eq_sum, ψ, apply_ite abs, abs_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hf.abs_eq_one]
    · simp only [innerProd_eq_sum, ψ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, ← sq, hf.sq_eq_one]
      linarith
  · obtain ⟨ψ, h1, h2, h3⟩ := exists_dual_polynomial_of_pos f hε0 hd hdeg
    exact ⟨ψ, h1, h2.le, h3⟩

/-- **Boundary counterexample for Lemma 2.1 (`lem:dual_polynomial`)** when `f : {0, 1}^n → ℝ` is
not restricted to `{±1}` and `d = 0`: for `f ≡ 0`, `ε = 1/3`, and `d = 0`, we have
`deg_{1/3}(0) = 0 ≥ 0`, yet no `ψ` satisfies `⟨0, ψ⟩ ≥ 1/3`. -/
theorem dual_polynomial_counterexample_deg_zero :
    let f : (Fin 1 → Bool) → ℝ := fun _ => 0
    (0 : ℕ) ≤ realApproxDegree (1 / 3 : ℝ) f ∧
    ¬ ∃ ψ : (Fin 1 → Bool) → ℝ,
        l1Norm ψ = 1 ∧ (1 / 3 : ℝ) ≤ innerProd f ψ ∧
        ∀ S : Finset (Fin 1), S.card < 0 → fourierCoeff ψ S = 0 := by
  refine ⟨Nat.zero_le _, ?_⟩
  rintro ⟨ψ, -, hIP, -⟩
  simp [innerProd_eq_sum] at hIP
  norm_num at hIP

end Papers.arxiv_2511_17227
