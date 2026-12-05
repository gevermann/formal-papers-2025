module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilijas Farah, "Games in the matrix:
   Director's cut", arXiv:2511.07456 (v1), https://arxiv.org/abs/2511.07456v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarModelTheory.CStarUltraproduct
public import PaperLib.Analysis.CStarModelTheory.ContinuousSyntax

import Papers.arxiv_2511_07456.MatrixNorms

/-!
# Operator-Norm Matrix Ultraproducts and Unconditional Non-Isomorphism

This module formalizes the operator-norm matrix ultraproduct `CStarAlgebra.MatrixUltraproduct U`
from Section 4.1 (`\subsection{Ultraproducts}`, line 490) of Ilijas Farah, *Games in the matrix:
Director's cut* (`arXiv:2511.07456v1`), proving via continuous C*-logic sentences and the
`k`-divisibility obstruction for systems of partial isometries that there exist nonprincipal
ultrafilters `U, V` on `ℕ` whose operator-norm matrix ultraproducts are unconditionally
non-isomorphic (without assuming the Continuum Hypothesis).

## Main declarations

- `cstarFormulaFinSum`, `wrapSInf`, `divisibilityBody`, `divisibilitySentence`: continuous
  C*-sentences detecting systems of `k - 1` partial isometries with `v_j^* v_j = v_0^* v_0` and
  `v_0^* v_0 + ∑_{j=0}^{k-2} v_j v_j^* = 1`.
- `mem_ultrafilter_dvd_iff_eval_divisibilitySentence_eq_zero`: characterization of
  `{m : ℕ | k ∣ m + 1} ∈ U` by vanishing of `divisibilitySentence k hk` in
  `CStarAlgebra.MatrixUltraproduct U`.
- `exists_nonisomorphic_matrixUltraproducts`: unconditional existence of nonprincipal ultrafilters
  `U, V` on `ℕ` with `IsEmpty (MatrixUltraproduct U ≃⋆ₐ[ℂ] MatrixUltraproduct V)`.
-/

public section

noncomputable section

open Filter CStarAlgebra
open scoped Topology Matrix ComplexOrder MatrixOrder CStarAlgebra

namespace Papers.arxiv_2511_07456

/-! ### Operator-Norm Matrix Ultraproduct (`CStarAlgebra.MatrixUltraproduct`) -/

section OperatorNormUltraproduct

/-- Finite sum of continuous C*-formulas `∑_{i=0}^k f_i`. -/
def cstarFormulaFinSum : ∀ {n : ℕ} (k : ℕ), (Fin (k + 1) → CStarFormula n) → CStarFormula n
  | _, 0, f => f 0
  | _, k + 1, f =>
    .connective (m := 2) (fun x ↦ x 0 + x 1) ((continuous_apply 0).add (continuous_apply 1))
      ![cstarFormulaFinSum k (fun i ↦ f i.castSucc), f (Fin.last (k + 1))]

private lemma cstarFormulaFinSum_eval (A : Type*) [CStarAlgebra A] {n : ℕ} :
    ∀ (k : ℕ) (f : Fin (k + 1) → CStarFormula n) (ρ : Fin n → A),
      (cstarFormulaFinSum k f).eval A ρ = ∑ i : Fin (k + 1), (f i).eval A ρ
  | 0, f, ρ => by simp [cstarFormulaFinSum]
  | k + 1, f, ρ => by
    simp only [cstarFormulaFinSum, CStarFormula.eval_connective, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Fin.sum_univ_castSucc, cstarFormulaFinSum_eval A k]

/-- Close all `n` free variables of a continuous C*-formula with `sInf` quantifiers. -/
def wrapSInf : ∀ {n : ℕ}, CStarFormula n → CStarSentence
  | 0, φ => φ
  | _ + 1, φ => wrapSInf (.sInf φ)

private lemma wrapSInf_eval_nonneg (A : Type*) [CStarAlgebra A] :
    ∀ {n : ℕ} (φ : CStarFormula n) (_ρ : Fin n → A),
      (∀ ρ' : Fin n → A, (∀ k, ‖ρ' k‖ ≤ 1) → 0 ≤ φ.eval A ρ') → 0 ≤ (wrapSInf φ).eval A
  | 0, _φ, _, h => h Fin.elim0 (fun k ↦ k.elim0)
  | _ + 1, φ, ρ, h => by
    refine wrapSInf_eval_nonneg A (.sInf φ) (fun k ↦ ρ k.succ) fun ρ' hρ' ↦ ?_
    rw [CStarFormula.eval_sInf]
    exact le_csInf (CStarFormula.image_unitBall_nonempty A _) fun _ ⟨a, ha, h_eq⟩ ↦
      h_eq ▸ h (Fin.cons a ρ') (CStarFormula.norm_finCons_le hρ' ha)

private lemma wrapSInf_eval_le_of_witness (A : Type*) [CStarAlgebra A] :
    ∀ {n : ℕ} (φ : CStarFormula n) (ρ : Fin n → A),
      (∀ k, ‖ρ k‖ ≤ 1) → (wrapSInf φ).eval A ≤ φ.eval A ρ
  | 0, φ, ρ, _ => by have heq : ρ = Fin.elim0 := funext fun k ↦ k.elim0; rw [heq]; rfl
  | _ + 1, φ, ρ, hρ => by
    refine (wrapSInf_eval_le_of_witness A (.sInf φ) (fun k ↦ ρ k.succ) (fun k ↦ hρ k.succ)).trans ?_
    rw [CStarFormula.eval_sInf]
    have hle := csInf_le (φ.bddBelow_image_unitBall A (fun k ↦ hρ k.succ))
      (Set.mem_image_of_mem _ (hρ 0))
    have hcons : Fin.cons (ρ 0) (fun k ↦ ρ k.succ) = ρ := by
      ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
    rwa [hcons] at hle

private lemma exists_lt_of_wrapSInf_eval_lt (A : Type*) [CStarAlgebra A] :
    ∀ {n : ℕ} (φ : CStarFormula n) {r : ℝ},
      (wrapSInf φ).eval A < r → ∃ ρ : Fin n → A, (∀ k, ‖ρ k‖ ≤ 1) ∧ φ.eval A ρ < r
  | 0, φ, r, h => ⟨Fin.elim0, fun k ↦ k.elim0, h⟩
  | _ + 1, φ, r, h => by
    obtain ⟨ρ', hρ', hlt⟩ := exists_lt_of_wrapSInf_eval_lt A (.sInf φ) h
    rw [CStarFormula.eval_sInf] at hlt
    obtain ⟨_, ⟨a, ha, rfl⟩, ha_lt⟩ :=
      exists_lt_of_csInf_lt (CStarFormula.image_unitBall_nonempty A _) hlt
    exact ⟨Fin.cons a ρ', CStarFormula.norm_finCons_le hρ' ha, ha_lt⟩

/-- Body formula for `divisibilitySentence k hk`. -/
def divisibilityBody (k : ℕ) (hk : 2 ≤ k) : CStarFormula (k - 1) :=
  let m := k - 1; let hm : 0 < m := Nat.sub_pos_of_lt hk; let j0 : Fin m := ⟨0, hm⟩
  .connective (m := 3) (fun x ↦ x 0 + x 1 + x 2)
    (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
    ![cstarFormulaFinSum (m - 1) (fun j ↦
        .norm (.add (.mul (.star (.var ⟨j.1, by omega⟩)) (.var ⟨j.1, by omega⟩))
          (.neg (.mul (.mul (.star (.var ⟨j.1, by omega⟩)) (.var ⟨j.1, by omega⟩))
            (.mul (.star (.var ⟨j.1, by omega⟩)) (.var ⟨j.1, by omega⟩)))))),
      cstarFormulaFinSum (m - 1) (fun j ↦
        .norm (.add (.mul (.star (.var ⟨j.1, by omega⟩)) (.var ⟨j.1, by omega⟩))
          (.neg (.mul (.star (.var j0)) (.var j0))))),
      .norm (.add (Fin.foldl (m - 1 + 1)
        (fun acc i ↦ .add acc (.mul (.var ⟨i.1, by omega⟩) (.star (.var ⟨i.1, by omega⟩))))
        (.mul (.star (.var j0)) (.var j0))) (.neg .one))]

/-- Continuous C*-sentence testing whether a unital C*-algebra admits `k - 1` partial isometries
`v_0, ..., v_{k-2}` with `v_j^* v_j = v_0^* v_0` and `v_0^* v_0 + ∑_{j=0}^{k-2} v_j v_j^* = 1`. -/
def divisibilitySentence (k : ℕ) (hk : 2 ≤ k) : CStarSentence :=
  wrapSInf (divisibilityBody k hk)

private lemma eval_divisibilityBody_eq {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (b : Fin (k - 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    let m := k - 1; let j0 : Fin m := ⟨0, Nat.sub_pos_of_lt hk⟩
    (divisibilityBody k hk).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      (fun j ↦ CStarMatrix.ofMatrix (b j)) =
      (∑ j : Fin m, opNorm ((b j)ᴴ * b j - ((b j)ᴴ * b j) ^ 2)) +
      (∑ j : Fin m, opNorm ((b j)ᴴ * b j - (b j0)ᴴ * b j0)) +
      opNorm ((b j0)ᴴ * b j0 + ∑ j : Fin m, b j * (b j)ᴴ - 1) := by
  intro m j0; have hm : 0 < m := Nat.sub_pos_of_lt hk
  dsimp only [divisibilityBody]
  simp only [CStarFormula.eval_connective, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, cstarFormulaFinSum_eval, CStarFormula.eval_norm]
  have hidem : ∀ j : Fin (m - 1 + 1),
      ‖((CStarTerm.add (.mul (.star (.var ⟨j.1, by omega⟩)) (.var ⟨j.1, by omega⟩))
          (.neg (.mul (.mul (.star (.var ⟨j.1, by omega⟩)) (.var ⟨j.1, by omega⟩))
            (.mul (.star (.var ⟨j.1, by omega⟩)) (.var ⟨j.1, by omega⟩)))))).eval
          (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (fun i ↦ CStarMatrix.ofMatrix (b i))‖ =
        opNorm ((b ⟨j.1, by omega⟩)ᴴ * b ⟨j.1, by omega⟩ -
          ((b ⟨j.1, by omega⟩)ᴴ * b ⟨j.1, by omega⟩) ^ 2) := fun j ↦ by
    rw [opNorm_eq_cstarMatrix, sq]
    simp only [CStarTerm.eval_add, CStarTerm.eval_mul, CStarTerm.eval_star, CStarTerm.eval_neg,
      CStarTerm.eval_var, sub_eq_add_neg, ← Matrix.star_eq_conjTranspose]; rfl
  have hsame : ∀ j : Fin (m - 1 + 1),
      ‖((CStarTerm.add (.mul (.star (.var ⟨j.1, by omega⟩)) (.var ⟨j.1, by omega⟩))
          (.neg (.mul (.star (.var ⟨0, hm⟩)) (.var ⟨0, hm⟩))))).eval
          (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (fun i ↦ CStarMatrix.ofMatrix (b i))‖ =
        opNorm ((b ⟨j.1, by omega⟩)ᴴ * b ⟨j.1, by omega⟩ - (b j0)ᴴ * b j0) := fun j ↦ by
    rw [opNorm_eq_cstarMatrix]
    simp only [CStarTerm.eval_add, CStarTerm.eval_mul, CStarTerm.eval_star, CStarTerm.eval_neg,
      CStarTerm.eval_var, sub_eq_add_neg, ← Matrix.star_eq_conjTranspose]; rfl
  have hfold : ∀ (s : ℕ) (hs : s ≤ m),
      (Fin.foldl s (fun acc (i : Fin s) ↦
        CStarTerm.add acc (.mul (.var ⟨i.1, by omega⟩) (.star (.var ⟨i.1, by omega⟩))))
        (.mul (.star (.var ⟨0, hm⟩)) (.var ⟨0, hm⟩))).eval
        (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (fun i ↦ CStarMatrix.ofMatrix (b i)) =
      CStarMatrix.ofMatrix ((b j0)ᴴ * b j0 +
        ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < s), b i * (b i)ᴴ) := by
    intro s hs; induction s with
    | zero =>
      simp only [Fin.foldl_zero, CStarTerm.eval_mul, CStarTerm.eval_star, CStarTerm.eval_var,
        Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]; rfl
    | succ s ihs =>
      simp only [Fin.foldl_succ_last, CStarTerm.eval_add]
      refine (congrArg (· + _) (ihs (Nat.le_of_succ_le hs))).trans ?_
      simp only [CStarTerm.eval_mul, CStarTerm.eval_var, CStarTerm.eval_star]
      have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.1 < s + 1) =
          insert ⟨s, hs⟩ (Finset.univ.filter (fun j : Fin m ↦ j.1 < s)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨s, hs⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 < s) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
          not_false_eq_true]
      apply CStarMatrix.ofMatrix.symm.injective; ext p q; simp only [Fin.val_last]
      change ((b j0)ᴴ * b j0 + ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < s), b i * (b i)ᴴ +
        b ⟨s, hs⟩ * (b ⟨s, hs⟩)ᴴ) p q =
        ((b j0)ᴴ * b j0 + ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < s + 1), b i * (b i)ᴴ) p q
      rw [hfilt, Finset.sum_insert hnot]; simp only [Matrix.add_apply]; ring
  have huniv : Finset.univ.filter (fun j : Fin m ↦ j.1 < m - 1 + 1) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := j.2; omega
  have hsum : ‖((CStarTerm.add (Fin.foldl (m - 1 + 1) (fun acc (i : Fin (m - 1 + 1)) ↦
      CStarTerm.add acc (.mul (.var ⟨i.1, by omega⟩) (.star (.var ⟨i.1, by omega⟩))))
      (.mul (.star (.var ⟨0, hm⟩)) (.var ⟨0, hm⟩))) (.neg .one))).eval
      (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (fun i ↦ CStarMatrix.ofMatrix (b i))‖ =
      opNorm ((b j0)ᴴ * b j0 + ∑ j : Fin m, b j * (b j)ᴴ - 1) := by
    rw [opNorm_eq_cstarMatrix]
    have hfold_m := hfold (m - 1 + 1) (by omega); rw [huniv] at hfold_m
    simp only [CStarTerm.eval_add, CStarTerm.eval_neg, CStarTerm.eval_one, hfold_m]; rfl
  have hreidx : ∀ (g : Fin m → ℝ), (∑ j : Fin (m - 1 + 1), g ⟨j.1, by omega⟩) = ∑ j : Fin m, g j :=
    fun g ↦ Finset.sum_bij (fun (j : Fin (m - 1 + 1)) _ ↦ (⟨j.1, by omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · exact (Finset.sum_congr rfl fun j _ ↦ hidem j).trans
      (hreidx fun j ↦ opNorm ((b j)ᴴ * b j - ((b j)ᴴ * b j) ^ 2))
  · exact (Finset.sum_congr rfl fun j _ ↦ hsame j).trans
      (hreidx fun j ↦ opNorm ((b j)ᴴ * b j - (b j0)ᴴ * b j0))

/-- On `CStarAlgebra.MatrixUltraproduct U` (for any nonprincipal ultrafilter `U`),
`(divisibilitySentence k hk).eval (MatrixUltraproduct U) = 0` holds if and only if
`{m : ℕ | k ∣ m + 1} ∈ U`. -/
theorem mem_ultrafilter_dvd_iff_eval_divisibilitySentence_eq_zero (U : Ultrafilter ℕ)
    {k : ℕ} (hk : 2 ≤ k) :
    {m : ℕ | k ∣ m + 1} ∈ U ↔
      (divisibilitySentence k hk).eval (MatrixUltraproduct U) = 0 := by
  let m := k - 1; have hm : 0 < m := Nat.sub_pos_of_lt hk; let j0 : Fin m := ⟨0, hm⟩
  constructor
  · intro hdvd; refine le_antisymm ?_ ?_
    · refine le_of_tendsto_of_tendsto
        (CStarSentence.tendsto_eval_cstarUltraproduct U
          (fun n : ℕ ↦ CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (divisibilitySentence k hk))
        tendsto_const_nhds ?_
      filter_upwards [hdvd] with n ⟨r, hr⟩
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr
      let b : Fin m → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun j ↦
        Matrix.of fun p q : Fin (n + 1) ↦ if q.1 < r ∧ p.1 = (j.1 + 1) * r + q.1 then (1 : ℂ) else 0
      have hb_star_mul : ∀ j : Fin m, (b j)ᴴ * b j =
          Matrix.diagonal fun q : Fin (n + 1) ↦ if q.1 < r then (1 : ℂ) else 0 := fun j ↦ by
        ext q₁ q₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]; by_cases hq : q₁ = q₂
        · subst hq; by_cases hq1 : q₁.1 < r
          · have hlt_n : (j.1 + 1) * r + q₁.1 < n + 1 := by
              have hj_le : j.1 + 1 ≤ k - 1 := by have := j.2; omega
              calc (j.1 + 1) * r + q₁.1 < (j.1 + 1) * r + r := Nat.add_lt_add_left hq1 _
                _ = (j.1 + 2) * r := by ring
                _ ≤ k * r := Nat.mul_le_mul_right r (by omega)
                _ = n + 1 := hr.symm
            rw [Finset.sum_eq_single ⟨(j.1 + 1) * r + q₁.1, hlt_n⟩]
            · simp [b, hq1]
            · intro p _ hp; have hpne : p.1 ≠ (j.1 + 1) * r + q₁.1 := fun h ↦ hp (Fin.ext h)
              simp [b, hpne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [hq1, ↓reduceIte]; exact Finset.sum_eq_zero fun p _ ↦ by simp [b, hq1]
        · simp only [hq, ↓reduceIte]; refine Finset.sum_eq_zero fun p _ ↦ ?_
          by_cases hp1 : q₁.1 < r ∧ p.1 = (j.1 + 1) * r + q₁.1
          · by_cases hq2 : q₂.1 < r
            · have hne : p.1 ≠ (j.1 + 1) * r + q₂.1 := fun h ↦ hq (Fin.ext (by omega))
              simp [b, hq2, hne]
            · simp [b, hq2]
          · simp [b, hp1]
      have hb_mul_star : ∀ j : Fin m, b j * (b j)ᴴ =
          Matrix.diagonal fun p : Fin (n + 1) ↦
            if (j.1 + 1) * r ≤ p.1 ∧ p.1 < (j.1 + 2) * r then (1 : ℂ) else 0 := fun j ↦ by
        ext p₁ p₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]; by_cases hp : p₁ = p₂
        · subst hp; by_cases hp1 : (j.1 + 1) * r ≤ p₁.1 ∧ p₁.1 < (j.1 + 2) * r
          · rw [Finset.sum_eq_single ⟨p₁.1 - (j.1 + 1) * r,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) p₁.2⟩]
            · have hsub_lt : p₁.1 - (j.1 + 1) * r < r := Nat.sub_lt_left_of_lt_add hp1.1
                (by linarith [show (j.1 + 2) * r = (j.1 + 1) * r + r by ring])
              have hadd_sub : (j.1 + 1) * r + (p₁.1 - (j.1 + 1) * r) = p₁.1 :=
                Nat.add_sub_of_le hp1.1
              simp [b, hp1, hsub_lt, hadd_sub]
            · intro q _ hq; have hne : ¬ (q.1 < r ∧ p₁.1 = (j.1 + 1) * r + q.1) :=
                fun h ↦ hq (Fin.ext (by dsimp; omega))
              simp [b, hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [hp1, ↓reduceIte]; refine Finset.sum_eq_zero fun q _ ↦ ?_
            have hne : ¬ (q.1 < r ∧ p₁.1 = (j.1 + 1) * r + q.1) := fun h ↦ by
              have _hlt1 : (j.1 + 1) * r + q.1 < (j.1 + 1) * r + r := Nat.add_lt_add_left h.1 _
              have hstep : (j.1 + 2) * r = (j.1 + 1) * r + r := by ring
              exact hp1 ⟨by omega, by omega⟩
            simp [b, hne]
        · simp only [hp, ↓reduceIte]; refine Finset.sum_eq_zero fun q _ ↦ ?_
          by_cases hq1 : q.1 < r ∧ p₁.1 = (j.1 + 1) * r + q.1
          · by_cases hp2 : p₂.1 = (j.1 + 1) * r + q.1
            · exact absurd (Fin.ext (hq1.2.trans hp2.symm)) hp
            · simp [b, hq1.1, hp2]
          · simp [b, hq1]
      have hb_op : ∀ j : Fin m, opNorm (b j) ≤ 1 := fun j ↦ by
        have hsq : opNorm (b j) ^ 2 ≤ 1 := by
          rw [sq, opNorm_eq_cstarMatrix, ← CStarRing.norm_star_mul_self]
          change ‖CStarMatrix.ofMatrix ((b j)ᴴ * b j)‖ ≤ 1
          rw [← opNorm_eq_cstarMatrix, hb_star_mul j, opNorm_def]
          open scoped Matrix.Norms.L2Operator in
          rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
          intro i; split_ifs <;> simp
        nlinarith [show (0 : ℝ) ≤ opNorm (b j) by
          rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in exact norm_nonneg _]
      have hidem0 : ∀ j : Fin m, opNorm ((b j)ᴴ * b j - ((b j)ᴴ * b j) ^ 2) = 0 := fun j ↦ by
        have heq : (b j)ᴴ * b j - ((b j)ᴴ * b j) ^ 2 = 0 := by
          rw [hb_star_mul j, sq, Matrix.diagonal_mul_diagonal]
          exact sub_eq_zero.mpr (congrArg Matrix.diagonal (funext fun i ↦ by split_ifs <;> simp))
        rw [heq, opNorm_def]; open scoped Matrix.Norms.L2Operator in simp
      have hsame0 : ∀ j : Fin m, opNorm ((b j)ᴴ * b j - (b j0)ᴴ * b j0) = 0 := fun j ↦ by
        rw [hb_star_mul j, hb_star_mul j0, sub_self, opNorm_def]
        open scoped Matrix.Norms.L2Operator in simp
      have hsum0 : opNorm ((b j0)ᴴ * b j0 + ∑ j : Fin m, b j * (b j)ᴴ - 1) = 0 := by
        have hsum_eq1 : (b j0)ᴴ * b j0 + ∑ j : Fin m, b j * (b j)ᴴ = 1 := by
          ext p₁ p₂; simp only [Matrix.add_apply, Matrix.sum_apply, hb_star_mul j0, hb_mul_star,
            Matrix.diagonal_apply, Matrix.one_apply]
          by_cases hp : p₁ = p₂
          · subst hp; simp only [↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero]
            by_cases hp0 : p₁.1 < r
            · have hcard0 : (Finset.univ.filter fun j : Fin m ↦
                  (j.1 + 1) * r ≤ p₁.1 ∧ p₁.1 < (j.1 + 2) * r).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ h ↦ by nlinarith)
              simp [hp0, hcard0]
            · have hq_div : p₁.1 / r - 1 < m := by
                have hdiv := Nat.div_lt_of_lt_mul (by linarith [p₁.2, mul_comm k r] : p₁.1 < r * k)
                omega
              have hcard1 : (Finset.univ.filter fun j : Fin m ↦
                  (j.1 + 1) * r ≤ p₁.1 ∧ p₁.1 < (j.1 + 2) * r).card = 1 := by
                rw [Finset.card_eq_one]
                refine ⟨⟨p₁.1 / r - 1, hq_div⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have h1 : 1 ≤ p₁.1 / r := (Nat.le_div_iff_mul_le hr_pos).mpr (by omega)
                  have hsub1 : p₁.1 / r - 1 + 1 = p₁.1 / r := Nat.sub_add_cancel h1
                  have hsub2 : p₁.1 / r - 1 + 2 = p₁.1 / r + 1 := by omega
                  rw [hsub1, hsub2]; exact ⟨Nat.div_mul_le_self p₁.1 r,
                    by linarith [Nat.lt_mul_div_succ p₁.1 hr_pos, mul_comm r (p₁.1 / r + 1)]⟩
                · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  ext; dsimp
                  have hdiv1 := (Nat.le_div_iff_mul_le hr_pos).mpr hj.1
                  have hdiv2 := Nat.div_lt_of_lt_mul (by linarith [mul_comm (j.1 + 2) r] :
                    p₁.1 < r * (j.1 + 2))
                  omega
              simp [hp0, hcard1]
          · simp [hp]
        rw [hsum_eq1, sub_self, opNorm_def]; open scoped Matrix.Norms.L2Operator in simp
      dsimp only [divisibilitySentence]
      refine (wrapSInf_eval_le_of_witness (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        (divisibilityBody k hk) (fun j ↦ CStarMatrix.ofMatrix (b j))
        (fun j ↦ by rw [← opNorm_eq_cstarMatrix]; exact hb_op j)).trans ?_
      rw [eval_divisibilityBody_eq hk n b]
      have hsame0' : ∀ j : Fin m, opNorm ((b j)ᴴ * b j - (b ⟨0, Nat.sub_pos_of_lt hk⟩)ᴴ *
          b ⟨0, Nat.sub_pos_of_lt hk⟩) = 0 := hsame0
      have hsum0' : opNorm ((b ⟨0, Nat.sub_pos_of_lt hk⟩)ᴴ * b ⟨0, Nat.sub_pos_of_lt hk⟩ +
          ∑ j : Fin m, b j * (b j)ᴴ - 1) = 0 := hsum0
      simp only [hidem0, hsame0', Finset.sum_const_zero, zero_add]; exact hsum0'.le
    · refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (CStarSentence.tendsto_eval_cstarUltraproduct U
          (fun n : ℕ ↦ CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (divisibilitySentence k hk)) ?_
      filter_upwards with n; dsimp only [divisibilitySentence]
      refine wrapSInf_eval_nonneg _ _ 0 fun _ _ ↦ ?_
      dsimp only [divisibilityBody]
      simp only [CStarFormula.eval_connective, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, cstarFormulaFinSum_eval,
        CStarFormula.eval_norm]
      exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)
  · intro heval0; by_contra hnot
    have hndvd : {n : ℕ | ¬ k ∣ n + 1} ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
    let δ : ℝ := 1 / (16 * (k : ℝ) ^ 4)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hk)
    have hδ0 : 0 < δ := one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hk_pos 4))
    have hge_mat : ∀ n : ℕ, ¬ k ∣ n + 1 →
        δ ≤ (divisibilitySentence k hk).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      intro n hn; by_contra hlt; push Not at hlt; dsimp only [divisibilitySentence] at hlt
      obtain ⟨ρ, hρ, hbody_lt⟩ := exists_lt_of_wrapSInf_eval_lt _ _ hlt
      let b : Fin m → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        fun j ↦ CStarMatrix.ofMatrix.symm (ρ j)
      have hρ_eq : ρ = fun j ↦ CStarMatrix.ofMatrix (b j) :=
        funext fun j ↦ (Equiv.apply_symm_apply CStarMatrix.ofMatrix (ρ j)).symm
      rw [hρ_eq, eval_divisibilityBody_eq hk n b] at hbody_lt
      have hnonneg : ∀ j : Fin m, 0 ≤ opNorm ((b j)ᴴ * b j - ((b j)ᴴ * b j) ^ 2) ∧
          0 ≤ opNorm ((b j)ᴴ * b j - (b j0)ᴴ * b j0) := fun j ↦ by
        rw [opNorm_def, opNorm_def]
        open scoped Matrix.Norms.L2Operator in exact ⟨norm_nonneg _, norm_nonneg _⟩
      have hsum_nn : 0 ≤ opNorm ((b j0)ᴴ * b j0 + ∑ j : Fin m, b j * (b j)ᴴ - 1) := by
        rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in exact norm_nonneg _
      have hs1 : 0 ≤ ∑ i : Fin m, opNorm ((b i)ᴴ * b i - ((b i)ᴴ * b i) ^ 2) :=
        Finset.sum_nonneg fun i _ ↦ (hnonneg i).1
      have hs2 : 0 ≤ ∑ i : Fin m, opNorm ((b i)ᴴ * b i - (b j0)ᴴ * b j0) :=
        Finset.sum_nonneg fun i _ ↦ (hnonneg i).2
      exact not_dvd_partialIsometry_obstruction hk hn b hδ0 le_rfl
        (fun j ↦ by rw [opNorm_eq_cstarMatrix]; simpa [b] using hρ j)
        (fun j ↦ by
          have := Finset.single_le_sum (fun i _ ↦ (hnonneg i).1) (Finset.mem_univ j); linarith)
        (fun j ↦ by
          have := Finset.single_le_sum (fun i _ ↦ (hnonneg i).2) (Finset.mem_univ j); linarith)
        (by linarith)
    have hge_ult : δ ≤ (divisibilitySentence k hk).eval (MatrixUltraproduct U) := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (CStarSentence.tendsto_eval_cstarUltraproduct U
          (fun n : ℕ ↦ CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (divisibilitySentence k hk)) ?_
      filter_upwards [hndvd] with n hn; exact hge_mat n hn
    linarith

/-- **Unconditional Non-Isomorphism of Operator-Norm Matrix Ultraproducts**: there exist
nonprincipal ultrafilters `U, V` on `ℕ` (without assuming CH) such that
`CStarAlgebra.MatrixUltraproduct U` and `CStarAlgebra.MatrixUltraproduct V` are not
`*`-isomorphic. -/
theorem exists_nonisomorphic_matrixUltraproducts :
    ∃ U V : Ultrafilter ℕ, IsNonprincipal U ∧ IsNonprincipal V ∧
      IsEmpty (MatrixUltraproduct U ≃⋆ₐ[ℂ] MatrixUltraproduct V) := by
  let fEven : ℕ → ℕ := fun n ↦ 2 * n + 1; let fOdd : ℕ → ℕ := fun n ↦ 2 * n
  let U : Ultrafilter ℕ := Ultrafilter.of (Filter.map fEven atTop)
  let V : Ultrafilter ℕ := Ultrafilter.of (Filter.map fOdd atTop)
  have hU_nonp : IsNonprincipal U := by
    rw [isNonprincipal_iff_le_cofinite, Nat.cofinite_eq_atTop]
    exact (Ultrafilter.of_le _).trans
      (strictMono_nat_of_lt_succ fun n ↦ by dsimp [fEven]; omega).tendsto_atTop
  have hV_nonp : IsNonprincipal V := by
    rw [isNonprincipal_iff_le_cofinite, Nat.cofinite_eq_atTop]
    exact (Ultrafilter.of_le _).trans
      (strictMono_nat_of_lt_succ fun n ↦ by dsimp [fOdd]; omega).tendsto_atTop
  have hU_mem : {m : ℕ | 2 ∣ m + 1} ∈ U := by
    apply Ultrafilter.of_le; rw [Filter.mem_map]; change ∀ᶠ n in atTop, 2 ∣ fEven n + 1
    rw [Filter.eventually_atTop]; exact ⟨0, fun n _ ↦ ⟨n + 1, by dsimp [fEven]; omega⟩⟩
  have hV_notMem : {m : ℕ | 2 ∣ m + 1} ∉ V := fun hmem ↦ by
    have hcomp : {m : ℕ | 2 ∣ m + 1}ᶜ ∈ V := by
      apply Ultrafilter.of_le; rw [Filter.mem_map]; change ∀ᶠ n in atTop, ¬ 2 ∣ fOdd n + 1
      rw [Filter.eventually_atTop]; exact ⟨0, fun n _ ↦ by dsimp [fOdd]; omega⟩
    have hinter := Filter.inter_mem hmem hcomp
    rw [Set.inter_compl_self] at hinter; exact V.empty_notMem hinter
  refine ⟨U, V, hU_nonp, hV_nonp, ⟨fun Φ ↦ ?_⟩⟩
  have hU_eq0 := (mem_ultrafilter_dvd_iff_eval_divisibilitySentence_eq_zero U le_rfl).mp hU_mem
  have hV_ne0 : (divisibilitySentence 2 le_rfl).eval (MatrixUltraproduct V) ≠ 0 := fun h0 ↦
    hV_notMem ((mem_ultrafilter_dvd_iff_eval_divisibilitySentence_eq_zero V le_rfl).mpr h0)
  have hpreserve := (divisibilitySentence 2 le_rfl).eval_starAlgEquiv Φ
  rw [hU_eq0] at hpreserve; exact hV_ne0 hpreserve

end OperatorNormUltraproduct

end Papers.arxiv_2511_07456
