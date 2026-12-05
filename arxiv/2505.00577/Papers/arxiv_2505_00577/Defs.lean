module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xin, Bingzhe Hou, "Topologically
   conjugate classification of diagonal operators", arXiv:2505.00577,
   https://arxiv.org/abs/2505.00577. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Logic.Function.Conjugate
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Topological Conjugacy, Diagonal Operators on $\ell^p$, and Tail-Sum Coordinates

Core definitions and elementary API for the formalization of Yue Xin and Bingzhe Hou,
*Topologically conjugate classification of diagonal operators* (`arXiv:2505.00577`), Sections 1–2.

## Main declarations

- `Papers.arxiv_2505_00577.IsTopologicallyConjugate`: topological conjugacy of discrete dynamical
  systems `(X, f)` and `(Y, g)` via a homeomorphism `h : X ≃ₜ Y` with `Function.Semiconj h f g`.
- `Papers.arxiv_2505_00577.diagonalOp`: bounded diagonal operator `D_{\mathfrak{W}}` on
  `lp (fun _ : ℕ ↦ ℂ) p` induced by a norm-bounded complex sequence `w : ℕ → ℂ`.
- `Papers.arxiv_2505_00577.absSeq`: the sequence of moduli `n ↦ (‖w n‖ : ℂ)` associated to `w`.
- `Papers.arxiv_2505_00577.tailSum`: the tail `p`-power sum `∑' k, ‖x (n + k)‖ ^ p.toReal` on
  `lp (fun _ : ℕ ↦ ℂ) p`.
- `Papers.arxiv_2505_00577.unitPhase`, `Papers.arxiv_2505_00577.nonlinearCoord`: the unit phase
  `z / ‖z‖` (with `0` at `0`) and coordinate formula defining `h^{\mathfrak{S}}_p` on `\ell^p`.

## Source correspondence

- Section 1 (`diagonal_operators.tex:151-204`): `IsTopologicallyConjugate`,
  `isTopologicallyConjugate_iff_comp_symm`, `IsTopologicallyConjugate.refl`,
  `IsTopologicallyConjugate.symm`, `IsTopologicallyConjugate.trans`, `diagonalOp`,
  `diagonalOp_apply`, `absSeq`.
- Section 2 (`diagonal_operators.tex:208-221`): `tailSum`, `unitPhase`, `nonlinearCoord`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00577

open Filter Function Topology
open scoped ENNReal NNReal lp

/-! ### 1. Topological conjugacy of discrete dynamical systems -/

section TopologicalConjugacy

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Two discrete dynamical systems `(X, f)` and `(Y, g)` are topologically conjugate if there
exists a homeomorphism `h : X ≃ₜ Y` such that `h ∘ f = g ∘ h`. -/
def IsTopologicallyConjugate (f : X → X) (g : Y → Y) : Prop :=
  ∃ h : X ≃ₜ Y, Function.Semiconj h f g

lemma isTopologicallyConjugate_def (f : X → X) (g : Y → Y) :
    IsTopologicallyConjugate f g = ∃ h : X ≃ₜ Y, Function.Semiconj h f g := rfl

@[simp, grind =]
lemma isTopologicallyConjugate_iff {f : X → X} {g : Y → Y} :
    IsTopologicallyConjugate f g ↔ ∃ h : X ≃ₜ Y, Function.Semiconj h f g := Iff.rfl

/-- Equivalent formulation `g = h ∘ f ∘ h⁻¹` used in the source paper. -/
theorem isTopologicallyConjugate_iff_comp_symm {f : X → X} {g : Y → Y} :
    IsTopologicallyConjugate f g ↔ ∃ h : X ≃ₜ Y, g = h ∘ f ∘ h.symm := by
  refine exists_congr fun h ↦ ⟨fun hsemi ↦ ?_, fun hg x ↦ ?_⟩
  · ext y
    simp [Function.comp_apply, hsemi.eq (h.symm y)]
  · have := congrFun hg (h x)
    simpa [Function.comp_apply] using this.symm

/-- Topological conjugacy is reflexive. -/
theorem IsTopologicallyConjugate.refl (f : X → X) : IsTopologicallyConjugate f f :=
  ⟨Homeomorph.refl X, fun _ ↦ rfl⟩

/-- Topological conjugacy is symmetric. -/
theorem IsTopologicallyConjugate.symm {f : X → X} {g : Y → Y}
    (hfg : IsTopologicallyConjugate f g) : IsTopologicallyConjugate g f := by
  rcases hfg with ⟨h, hsemi⟩
  exact ⟨h.symm, hsemi.inverse_left h.left_inv h.right_inv⟩

/-- Topological conjugacy is transitive. -/
theorem IsTopologicallyConjugate.trans {f : X → X} {g : Y → Y} {k : Z → Z}
    (hfg : IsTopologicallyConjugate f g) (hgk : IsTopologicallyConjugate g k) :
    IsTopologicallyConjugate f k := by
  rcases hfg with ⟨h₁, hsemi₁⟩
  rcases hgk with ⟨h₂, hsemi₂⟩
  exact ⟨h₁.trans h₂, hsemi₂.comp_left hsemi₁⟩

/-- A semiconjugacy intertwines all `n`-fold iterates `f^[n]` and `g^[n]`. -/
theorem semiconj_iterate {α β : Type*} {h : α → β} {f : α → α} {g : β → β}
    (hsemi : Function.Semiconj h f g) (n : ℕ) :
    Function.Semiconj h (f^[n]) (g^[n]) := by
  induction n with
  | zero => exact fun _ ↦ rfl
  | succ n ih =>
    intro x
    simp only [Function.iterate_succ', Function.comp_apply, ih x, hsemi.eq]

end TopologicalConjugacy

/-! ### 2. Bounded diagonal operators on $\ell^p(\mathbb{N}, \mathbb{C})$ -/

section DiagonalOperator

/-- Every bounded nonnegative real sequence admits a nonnegative uniform upper bound. -/
lemma exists_nonneg_upper_bound {w : ℕ → ℂ} (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ‖w n‖ ≤ K := by
  rcases hw with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, fun n ↦ ?_⟩
  exact (hC ⟨n, rfl⟩).trans (le_max_left C 0)

/-- The bounded diagonal operator `D_{\mathfrak{W}} : \ell^p \to \ell^p` associated to a bounded
complex sequence `w : ℕ → ℂ`, acting coordinatewise by `(D_{\mathfrak{W}} x)_n = w_n x_n`. -/
noncomputable def diagonalOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  let K := Classical.choose (exists_nonneg_upper_bound hw)
  have hK : 0 ≤ K ∧ ∀ n, ‖w n‖ ≤ K := Classical.choose_spec (exists_nonneg_upper_bound hw)
  lp.mapCLM p (fun n ↦ w n • ContinuousLinearMap.id ℂ ℂ) hK.1 fun n ↦ by
    calc
      ‖w n • ContinuousLinearMap.id ℂ ℂ‖ = ‖w n‖ * ‖ContinuousLinearMap.id ℂ ℂ‖ := norm_smul _ _
      _ ≤ ‖w n‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = ‖w n‖ := mul_one _
      _ ≤ K := hK.2 n

@[simp, grind =]
theorem diagonalOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    (diagonalOp p w hw x) n = w n * x n := by
  simp [diagonalOp]

/-- The `k`-th iterate of `diagonalOp p w hw` multiplies the `n`-th coordinate by `(w n) ^ k`. -/
theorem diagonalOp_iterate_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    ((diagonalOp p w hw)^[k] x) n = (w n) ^ k * x n := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ', Function.comp_apply, ih, diagonalOp_apply, pow_succ',
      mul_assoc]

/-- Scalar multiples of the identity operator `c • I` on `\ell^p` coincide with the diagonal
operator with constant diagonal sequence `n ↦ c`. -/
theorem scalar_smul_id_eq_diagonalOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℂ)
    (hc : BddAbove (Set.range fun _ : ℕ ↦ ‖c‖)) :
    c • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p) = diagonalOp p (fun _ ↦ c) hc := by
  ext x n
  simp

/-- The modulus sequence `|\mathfrak{W}| = \{|w_n|\}` viewed in `ℂ`. -/
noncomputable def absSeq (w : ℕ → ℂ) : ℕ → ℂ := fun n ↦ (‖w n‖ : ℂ)

lemma absSeq_def (w : ℕ → ℂ) : absSeq w = fun n ↦ (‖w n‖ : ℂ) := rfl

@[simp, grind =]
lemma absSeq_apply (w : ℕ → ℂ) (n : ℕ) : absSeq w n = (‖w n‖ : ℂ) := rfl

lemma norm_absSeq_apply (w : ℕ → ℂ) (n : ℕ) : ‖absSeq w n‖ = ‖w n‖ := by
  simp [absSeq]

lemma bddAbove_norm_absSeq {w : ℕ → ℂ} (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) :
    BddAbove (Set.range fun n ↦ ‖absSeq w n‖) := by
  simpa only [norm_absSeq_apply] using hw

end DiagonalOperator

/-! ### 3. Tail sums and coordinate formula for $h^{\mathfrak{S}}_p$ -/

section TailSumAndCoords

/-- The tail `p`-power sum `∑_{k=n}^∞ |x_k|^p` for `x ∈ \ell^p`. -/
noncomputable def tailSum (p : ℝ≥0∞) (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) : ℝ :=
  ∑' k : ℕ, ‖x (n + k)‖ ^ p.toReal

lemma tailSum_def (p : ℝ≥0∞) (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    tailSum p x n = ∑' k : ℕ, ‖x (n + k)‖ ^ p.toReal := rfl

lemma tailSum_nonneg (p : ℝ≥0∞) (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    0 ≤ tailSum p x n :=
  tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

lemma summable_norm_rpow_shift {p : ℝ≥0∞} (hp : 0 < p.toReal)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    Summable (fun k : ℕ ↦ ‖x (n + k)‖ ^ p.toReal) := by
  have hsum : Summable (fun k : ℕ ↦ ‖x k‖ ^ p.toReal) := (lp.memℓp x).summable hp
  exact hsum.comp_injective (add_right_injective n)

lemma tailSum_zero_eq_norm_rpow {p : ℝ≥0∞} (hp : 0 < p.toReal) (x : lp (fun _ : ℕ ↦ ℂ) p) :
    tailSum p x 0 = ‖x‖ ^ p.toReal := by
  simp [tailSum, lp.norm_rpow_eq_tsum hp]

lemma tailSum_eq_norm_rpow_add_succ {p : ℝ≥0∞} (hp : 0 < p.toReal)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    tailSum p x n = ‖x n‖ ^ p.toReal + tailSum p x (n + 1) := by
  have hsum := summable_norm_rpow_shift hp x n
  rw [tailSum, hsum.tsum_eq_zero_add]
  simp [tailSum, Nat.add_comm, Nat.add_left_comm]

lemma tailSum_succ_le {p : ℝ≥0∞} (hp : 0 < p.toReal)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    tailSum p x (n + 1) ≤ tailSum p x n := by
  rw [tailSum_eq_norm_rpow_add_succ hp x n]
  linarith [Real.rpow_nonneg (norm_nonneg (x n)) p.toReal]

lemma tailSum_antitone {p : ℝ≥0∞} (hp : 0 < p.toReal) (x : lp (fun _ : ℕ ↦ ℂ) p) :
    Antitone (tailSum p x) :=
  antitone_nat_of_succ_le (tailSum_succ_le hp x)

lemma sum_range_add_tailSum {p : ℝ≥0∞} (hp : 0 < p.toReal)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    (∑ k ∈ Finset.range n, ‖x k‖ ^ p.toReal) + tailSum p x n = ‖x‖ ^ p.toReal := by
  have hsum : Summable (fun k : ℕ ↦ ‖x k‖ ^ p.toReal) := (lp.memℓp x).summable hp
  rw [tailSum]
  simp only [Nat.add_comm n]
  rw [hsum.sum_add_tsum_nat_add n, lp.norm_rpow_eq_tsum hp]

lemma tendsto_tailSum_zero {p : ℝ≥0∞} (hp : 0 < p.toReal) (x : lp (fun _ : ℕ ↦ ℂ) p) :
    Tendsto (tailSum p x) atTop (nhds 0) := by
  have hsum : Summable (fun k : ℕ ↦ ‖x k‖ ^ p.toReal) := (lp.memℓp x).summable hp
  have hpart : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ‖x k‖ ^ p.toReal) atTop
      (nhds (‖x‖ ^ p.toReal)) := by
    rw [lp.norm_rpow_eq_tsum hp]
    exact hsum.hasSum.tendsto_sum_nat
  have hdiff : Tendsto (fun n ↦ ‖x‖ ^ p.toReal - ∑ k ∈ Finset.range n, ‖x k‖ ^ p.toReal)
      atTop (nhds (‖x‖ ^ p.toReal - ‖x‖ ^ p.toReal)) :=
    tendsto_const_nhds.sub hpart
  rw [sub_self] at hdiff
  refine hdiff.congr fun n ↦ ?_
  linarith [sum_range_add_tailSum hp x n]

/-- Unit phase `z / |z|` for `z ≠ 0`, and `0` for `z = 0`. -/
noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 0 else z / (‖z‖ : ℂ)

lemma unitPhase_def (z : ℂ) : unitPhase z = if z = 0 then 0 else z / (‖z‖ : ℂ) := rfl

@[simp]
lemma unitPhase_zero : unitPhase 0 = 0 := by simp [unitPhase]

lemma unitPhase_of_ne_zero {z : ℂ} (hz : z ≠ 0) : unitPhase z = z / (‖z‖ : ℂ) := by
  simp [unitPhase, hz]

lemma norm_unitPhase_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ‖unitPhase z‖ = 1 := by
  rw [unitPhase_of_ne_zero hz, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

lemma norm_unitPhase_le_one (z : ℂ) : ‖unitPhase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [norm_unitPhase_of_ne_zero hz]

lemma unitPhase_mul_norm (z : ℂ) : unitPhase z * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [unitPhase_of_ne_zero hz, div_mul_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)

lemma unitPhase_smul_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    unitPhase ((r : ℂ) * z) = unitPhase z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hnr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [unitPhase_of_ne_zero hrz, unitPhase_of_ne_zero hz, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, Complex.ofReal_mul]
    field_simp [hnr, hnz]

/-- Coordinatewise formula for the map `h^{\mathfrak{S}}_p(x)` on `\ell^p`. -/
noncomputable def nonlinearCoord (p : ℝ≥0∞) (s : ℕ → ℝ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) : ℂ :=
  unitPhase (x n) *
    (((tailSum p x n) ^ (s n) - (tailSum p x (n + 1)) ^ (s n)) ^ (1 / p.toReal) : ℝ)

lemma nonlinearCoord_def (p : ℝ≥0∞) (s : ℕ → ℝ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    nonlinearCoord p s x n =
      unitPhase (x n) *
        (((tailSum p x n) ^ (s n) - (tailSum p x (n + 1)) ^ (s n)) ^ (1 / p.toReal) : ℝ) := rfl

lemma nonlinearCoord_of_coord_eq_zero (p : ℝ≥0∞) (s : ℕ → ℝ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) {n : ℕ} (hx : x n = 0) :
    nonlinearCoord p s x n = 0 := by
  simp [nonlinearCoord, hx]

lemma tailSum_rpow_sub_nonneg {p : ℝ≥0∞} (hp : 0 < p.toReal) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    0 ≤ (tailSum p x n) ^ (s n) - (tailSum p x (n + 1)) ^ (s n) := by
  have hle : tailSum p x (n + 1) ≤ tailSum p x n := tailSum_succ_le hp x n
  exact sub_nonneg.mpr (Real.rpow_le_rpow (tailSum_nonneg p x (n + 1)) hle (hs n))

lemma norm_nonlinearCoord_rpow {p : ℝ≥0∞} (hp : 0 < p.toReal) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    ‖nonlinearCoord p s x n‖ ^ p.toReal =
      (tailSum p x n) ^ (s n) - (tailSum p x (n + 1)) ^ (s n) := by
  by_cases hxn : x n = 0
  · rw [nonlinearCoord_of_coord_eq_zero p s x hxn, norm_zero, Real.zero_rpow hp.ne']
    have htail : tailSum p x n = tailSum p x (n + 1) := by
      rw [tailSum_eq_norm_rpow_add_succ hp x n, hxn, norm_zero, Real.zero_rpow hp.ne', zero_add]
    rw [htail, sub_self]
  · have hnonneg := tailSum_rpow_sub_nonneg hp (fun k ↦ (hs k).le) x n
    rw [nonlinearCoord, norm_mul, norm_unitPhase_of_ne_zero hxn, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnonneg _), ← Real.rpow_mul hnonneg,
      one_div_mul_cancel hp.ne', Real.rpow_one]

end TailSumAndCoords

end Papers.arxiv_2505_00577
