module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Smirnov, "Darboux formulae for
   linear hyperbolic equations in discrete case", arXiv:2506.18603 (v1),
   https://arxiv.org/abs/2506.18603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18603.DiscreteDarbouxCramer
import Mathlib.Tactic

/-!
# Discrete Darboux Determinant Theorem and Coefficient Recovery (Theorem 5 & Proposition 7)

This module formalizes the gauge/Laplace commutation identities, Theorem 5 (`\ref{thdarb}`,
forward and converse directions with non-vacuity instantiation), and Proposition 7 (`\ref{app}`,
coefficient recovery and errata counterexample) of Sergey V. Smirnov, *"Darboux formulae for
linear hyperbolic equations in discrete case"* (`arXiv:2506.18603v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_18603.gaugeTransform_laplaceForward`,
  `Papers.arxiv_2506_18603.laplaceBackward_laplaceForward`,
  `Papers.arxiv_2506_18603.laplaceForward_laplaceBackward`: exact gauge and Laplace
  commutation identities.
- `Papers.arxiv_2506_18603.theorem5_forward`,
  `Papers.arxiv_2506_18603.theorem5_converse`,
  `Papers.arxiv_2506_18603.theorem5_converse_nonvacuity_example`: Theorem 5 (`\ref{thdarb}`) and
  non-vacuity instantiation.
- `Papers.arxiv_2506_18603.discreteCoeffRecovery`,
  `Papers.arxiv_2506_18603.discreteCoeffRecovery_darbouxSol`,
  `Papers.arxiv_2506_18603.proposition7_printed_sign_counterexample`: Proposition 7 (`\ref{app}`)
  and counterexample to the printed positive sign on `c_{n,m}`.

## Formalization Notes notes

In Proposition 7 (`\ref{app}`, lines 783–784 and 806), the proof explicitly derives
`c_{n,m} = -\omega_{n,m}`, so the printed formula omits the leading minus sign on `c_{n,m}`;
`proposition7_printed_sign_counterexample` verifies that the printed positive sign fails to
annihilate `\psi_0` while the corrected minus sign recovers `L_0`.
-/

public section

namespace Papers.arxiv_2506_18603

open DiscreteHyperbolicOp Matrix

private lemma sum_fin_zero_add_one {α : Type*} [AddCommMonoid α] (f : Fin (0 + 1) → α) :
    ∑ j : Fin (0 + 1), f j = f 0 :=
  Finset.sum_eq_single 0 (fun j _ hj ↦ absurd (Fin.eq_zero j) hj)
    (fun hm ↦ (hm (Finset.mem_univ 0)).elim)

/-! ## 1. Gauge and Laplace Operator Commutation Identities -/

/-- Composition of two gauge transformations multiplies the gauge factors. -/
theorem gaugeTransform_gaugeTransform (L : DiscreteHyperbolicOp) (u v : ℤ → ℤ → ℝ) :
    (L.gaugeTransform u).gaugeTransform v = L.gaugeTransform (fun n m ↦ u n m * v n m) := by
  ext n m <;> simp only [gaugeTransform_a, gaugeTransform_b, gaugeTransform_c] <;> ring

/-- Commutation of `gaugeTransform` with `laplaceForward`. -/
theorem gaugeTransform_laplaceForward (L : DiscreteHyperbolicOp) {ω : ℤ → ℤ → ℝ}
    (hω : ∀ n m, ω n m ≠ 0) :
    (L.gaugeTransform ω).laplaceForward =
      L.laplaceForward.gaugeTransform (fun n m ↦ ω (n + 1) m) := by
  ext n m
  · simp [laplaceForward_a, gaugeTransform_a]
  · simp only [laplaceForward_b, gaugeTransform_b, L.gaugeTransform_hTilde (hω _ _), sub_add_cancel]
    field_simp [hω n m, hω (n + 1) m, hω (n + 1) (m + 1), hω (n + 2) (m + 1)]
  · simp only [laplaceForward_c, gaugeTransform_c, gaugeTransform_a, gaugeTransform_b,
      L.gaugeTransform_hTilde (hω _ _), sub_add_cancel]
    field_simp [hω n m, hω (n + 1) m, hω (n + 1) (m + 1), hω (n + 2) (m + 1)]

/-- Commutation of `gaugeTransform` with `laplaceBackward`. -/
theorem gaugeTransform_laplaceBackward (L : DiscreteHyperbolicOp) {ω : ℤ → ℤ → ℝ}
    (hω : ∀ n m, ω n m ≠ 0) :
    (L.gaugeTransform ω).laplaceBackward =
      L.laplaceBackward.gaugeTransform (fun n m ↦ ω n (m + 1)) := by
  ext n m
  · simp only [laplaceBackward_a, gaugeTransform_a, L.gaugeTransform_kTilde (hω _ _),
      sub_add_cancel]
    field_simp [hω n m, hω n (m + 1), hω (n + 1) (m + 1), hω (n + 1) (m + 2)]
  · simp [laplaceBackward_b, gaugeTransform_b]
  · simp only [laplaceBackward_c, gaugeTransform_c, gaugeTransform_a, gaugeTransform_b,
      L.gaugeTransform_kTilde (hω _ _), sub_add_cancel]
    field_simp [hω n m, hω n (m + 1), hω (n + 1) (m + 1), hω (n + 1) (m + 2)]

/-- Iterated commutation of `gaugeTransform` with `laplaceSeriesPos`. -/
theorem laplaceSeriesPos_gaugeTransform (L : DiscreteHyperbolicOp) {ω : ℤ → ℤ → ℝ}
    (hω : ∀ n m, ω n m ≠ 0) :
    ∀ j : ℕ,
      laplaceSeriesPos (L.gaugeTransform ω) j =
        (laplaceSeriesPos L j).gaugeTransform (fun n m ↦ ω (n + (j : ℤ)) m)
  | 0 => by simp [laplaceSeriesPos_zero]
  | j + 1 => by
    rw [laplaceSeriesPos_succ, laplaceSeriesPos_gaugeTransform L hω j, laplaceSeriesPos_succ,
      gaugeTransform_laplaceForward _ (fun n m ↦ hω _ _)]
    congr 1; ext n m; congr 1; push_cast; ring

/-- Iterated commutation of `gaugeTransform` with `laplaceSeriesNeg`. -/
theorem laplaceSeriesNeg_gaugeTransform (L : DiscreteHyperbolicOp) {ω : ℤ → ℤ → ℝ}
    (hω : ∀ n m, ω n m ≠ 0) :
    ∀ j : ℕ,
      laplaceSeriesNeg (L.gaugeTransform ω) j =
        (laplaceSeriesNeg L j).gaugeTransform (fun n m ↦ ω n (m + (j : ℤ)))
  | 0 => by simp [laplaceSeriesNeg_zero]
  | j + 1 => by
    rw [laplaceSeriesNeg_succ, laplaceSeriesNeg_gaugeTransform L hω j, laplaceSeriesNeg_succ,
      gaugeTransform_laplaceBackward _ (fun n m ↦ hω _ _)]
    congr 1; ext n m; congr 1; push_cast; ring

/-- Exact inverse relation `L.laplaceForward.laplaceBackward = L.gaugeTransform hTilde⁻¹`. -/
theorem laplaceBackward_laplaceForward (L : DiscreteHyperbolicOp)
    (hh : ∀ n m, L.hTilde n m ≠ 0) :
    L.laplaceForward.laplaceBackward = L.gaugeTransform (fun n m ↦ (L.hTilde n m)⁻¹) := by
  ext n m
  · simp only [laplaceBackward_a, laplaceForward_a, L.laplaceForward_kTilde, gaugeTransform_a,
      sub_add_cancel]; field_simp [hh (n + 1) m, hh (n + 1) (m + 1)]
  · simp only [laplaceBackward_b, laplaceForward_b, gaugeTransform_b, add_sub_cancel_right]
    field_simp [hh n (m + 1), hh (n + 1) (m + 1)]
  · simp only [laplaceBackward_c, laplaceForward_a, laplaceForward_b, L.laplaceForward_kTilde,
      gaugeTransform_c, sub_add_cancel]
    have hceq : L.c n m = L.a n m * L.b n (m - 1) + L.hTilde n m := by simp [hTilde_apply]
    rw [hceq]; field_simp [hh n m, hh (1 + n) m, hh (1 + n) (1 + m)]
    rw [mul_comm _ (L.hTilde (n + 1) m), mul_div_mul_left _ _ (hh (n + 1) m),
      mul_div_assoc, mul_div_assoc, add_div, div_self (hh n m), mul_div_assoc]

/-- Exact inverse relation `L.laplaceBackward.laplaceForward = L.gaugeTransform kTilde⁻¹`. -/
theorem laplaceForward_laplaceBackward (L : DiscreteHyperbolicOp)
    (hk : ∀ n m, L.kTilde n m ≠ 0) :
    L.laplaceBackward.laplaceForward = L.gaugeTransform (fun n m ↦ (L.kTilde n m)⁻¹) := by
  ext n m
  · simp only [laplaceForward_a, laplaceBackward_a, gaugeTransform_a, add_sub_cancel_right]
    field_simp [hk (n + 1) m, hk (n + 1) (m + 1)]
  · simp only [laplaceForward_b, laplaceBackward_b, L.laplaceBackward_hTilde, gaugeTransform_b,
      sub_add_cancel]; field_simp [hk n (m + 1), hk (n + 1) (m + 1)]
  · simp only [laplaceForward_c, laplaceBackward_a, laplaceBackward_b, L.laplaceBackward_hTilde,
      gaugeTransform_c, sub_add_cancel]
    have hceq : L.c n m = L.a (n - 1) m * L.b n m + L.kTilde n m := by simp [kTilde_apply]
    rw [hceq]; field_simp [hk n m, hk n (1 + m), hk (1 + n) (1 + m)]
    rw [mul_right_comm _ (L.kTilde n (m + 1)), mul_comm _ (L.kTilde n (m + 1)),
      mul_div_mul_left _ _ (hk n (m + 1)), mul_div_assoc, mul_div_assoc, add_div,
      div_self (hk n m), mul_div_assoc]

private lemma laplaceSeriesPos_laplaceSeriesNeg_gauge (L : DiscreteHyperbolicOp) (r : ℕ)
    (hk : ∀ i < r, ∀ n m, (laplaceSeriesNeg L i).kTilde n m ≠ 0) :
    ∀ j ≤ r, ∃ ω : ℤ → ℤ → ℝ, (∀ n m, ω n m ≠ 0) ∧
      laplaceSeriesPos (laplaceSeriesNeg L r) j = (laplaceSeriesNeg L (r - j)).gaugeTransform ω
  | 0, _ => ⟨fun _ _ ↦ 1, fun _ _ ↦ one_ne_zero, by
      simp only [laplaceSeriesPos_zero, Nat.sub_zero]
      ext n m <;> simp [gaugeTransform_a, gaugeTransform_b, gaugeTransform_c]⟩
  | j + 1, hj => by
    obtain ⟨ωj, hωj, heq⟩ := laplaceSeriesPos_laplaceSeriesNeg_gauge L r hk j (Nat.le_of_succ_le hj)
    let i := r - (j + 1); have ⟨hi, hri⟩ : i < r ∧ r - j = i + 1 := by omega
    refine ⟨fun n m ↦ ((laplaceSeriesNeg L i).kTilde n m)⁻¹ * ωj (n + 1) m,
      fun n m ↦ mul_ne_zero (inv_ne_zero (hk i hi n m)) (hωj (n + 1) m), ?_⟩
    rw [laplaceSeriesPos_succ, heq, gaugeTransform_laplaceForward _ hωj, hri,
      laplaceSeriesNeg_succ, laplaceForward_laplaceBackward _ (hk i hi),
      gaugeTransform_gaugeTransform]

/-! ## 2. Theorem 5 (`\label{thdarb,func,darb}`, lines 415–440 and 693–774) -/

private lemma exists_vecMul_eq_zero_of_forall_det_zero :
    ∀ (m n : ℕ) (M : Matrix (Fin (m + 1)) (Fin n) ℝ),
      (∀ σ : Fin (m + 1) → Fin n, (M.submatrix id σ).det = 0) →
      ∃ c : Fin (m + 1) → ℝ, c ≠ 0 ∧ c ᵥ* M = 0
  | 0, _, M, hdet => ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congr_fun h 0), funext fun j ↦ by
      simpa [Matrix.det_unique, Matrix.vecMul, dotProduct] using hdet (fun _ ↦ j)⟩
  | m + 1, n, M, hdet => by
    classical
    by_cases hz : ∀ j, M 0 j = 0
    · refine ⟨Fin.cons (1 : ℝ) (fun _ : Fin (m + 1) ↦ (0 : ℝ)),
        fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
          (by have := congr_fun h (0 : Fin (m + 2)); simp at this),
        funext fun j ↦ ?_⟩
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, hz j]
    · push Not at hz; obtain ⟨j₀, hj₀⟩ := hz
      let r : Fin (m + 1) → ℝ := fun i ↦ M i.succ j₀ / M 0 j₀
      let M' : Matrix (Fin (m + 1)) (Fin n) ℝ := Matrix.of fun i j ↦ M i.succ j - r i * M 0 j
      have hdet' : ∀ τ : Fin (m + 1) → Fin n, (M'.submatrix id τ).det = 0 := fun τ ↦ by
        let B := M.submatrix id (Fin.cons j₀ τ)
        let A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
          Fin.cases (motive := fun _ ↦ Fin (m + 2) → ℝ) (fun k ↦ B 0 k)
            (fun i k ↦ M' i ((Fin.cons j₀ τ : Fin (m + 2) → Fin n) k))
        have hAB : A.det = B.det := Matrix.det_eq_of_forall_row_eq_smul_add_const
          (Fin.cons 0 (fun i ↦ -r i)) 0 rfl fun i k ↦ Fin.cases (by simp [A, B])
            (fun i' ↦ by simp [A, B, M']; ring) i
        have hA : A.det = M 0 j₀ * (M'.submatrix id τ).det := by
          rw [← Matrix.det_transpose, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          have hcol : ∀ i : Fin (m + 1), Aᵀ 0 i.succ = 0 := fun i ↦ by
            rw [Matrix.transpose_apply]; simp [A, M', r]; field_simp [hj₀]; ring
          have hsub : (Aᵀ.submatrix Fin.succ (0 : Fin (m + 2)).succAbove) =
              (M'.submatrix id τ)ᵀ := by
            ext a b
            rw [Fin.succAbove_zero, Matrix.submatrix_apply, Matrix.transpose_apply,
              Matrix.transpose_apply, Matrix.submatrix_apply]
            simp [A]
          rw [Finset.sum_eq_zero fun j _ ↦ by rw [hcol j, mul_zero, zero_mul], add_zero, hsub,
            Matrix.det_transpose, Matrix.transpose_apply]
          simp [A, B]
        exact (mul_eq_zero.mp (hA.symm.trans (hAB.trans (hdet (Fin.cons j₀ τ))))).resolve_left hj₀
      obtain ⟨c', hc', hc'M⟩ := exists_vecMul_eq_zero_of_forall_det_zero m n M' hdet'
      refine ⟨Fin.cons (-∑ i, c' i * r i) c',
        fun h ↦ hc' (funext fun i ↦ by simpa using congr_fun h i.succ), funext fun j ↦ ?_⟩
      have h0 := congr_fun hc'M j
      simp only [Matrix.vecMul, dotProduct, M', Matrix.of_apply, Pi.zero_apply] at h0
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
      have h0' : (∑ i : Fin (m + 1), c' i * M i.succ j) -
          (∑ i : Fin (m + 1), c' i * r i) * M 0 j = 0 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans h0
      linarith

private lemma exists_rank_cofactor_ne_zero {r s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ)
    (hA0 : ∀ n m, A 0 n m ≠ 0) (hAs : ∀ n m, A (Fin.last s) n m ≠ 0)
    (hΔ : ∀ n, discreteCasoratianDet (r + s + 1) ν n ≠ 0)
    (hseeds : ∀ i : Fin (r + s + 1), ∀ n m, discreteDarbouxExpansion A B (ν i) (μ i) n m = 0)
    (n m : ℤ) :
    ∃ k : Fin (r + s + 2),
      (discreteDarbouxMatrix r s ν μ 0 0 n m).adjugate k 0 ≠ 0 ∧
        discreteDarbouxCoeffVec A B n m k ≠ 0 := by
  classical
  let D := discreteDarbouxMatrix r s ν μ 0 0 n m
  have hk_ex : ∃ k : Fin (r + s + 2), D.adjugate k 0 ≠ 0 := by
    by_contra hadj; push Not at hadj
    let P : Matrix (Fin (r + s + 1)) (Fin (r + s + 2)) ℝ := D.submatrix Fin.succ id
    have hsub : ∀ k : Fin (r + s + 2), (P.submatrix id k.succAbove).det = 0 := fun k ↦ by
      have hk := hadj k
      rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero,
        Finset.sum_eq_single k (fun j _ hj ↦ by simp [Matrix.updateRow_self, hj])
          (fun hm ↦ (hm (Finset.mem_univ k)).elim)] at hk
      simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one] at hk
      have hP : (D.updateRow 0 (Pi.single k (1 : ℝ))).submatrix Fin.succ k.succAbove =
          P.submatrix id k.succAbove := by ext i j; simp [P]
      rw [hP] at hk; exact (mul_eq_zero.mp hk).resolve_left (pow_ne_zero k.val (by norm_num))
    have hσ : ∀ σ : Fin (r + s + 1) → Fin (r + s + 2), (P.submatrix id σ).det = 0 := fun σ ↦ by
      by_cases hinj : Function.Injective σ
      · have hcard : (Finset.univ.image σ).card <
            (Finset.univ : Finset (Fin (r + s + 2))).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, Finset.card_fin]; omega
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        have hne : ∀ a, σ a ≠ k := fun a h ↦ hk (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
        choose τ hτ using fun a ↦ Fin.exists_succAbove_eq (hne a)
        let e : Equiv.Perm (Fin (r + s + 1)) := Equiv.ofBijective τ
          ((Finite.injective_iff_bijective).mp fun a b h ↦ hinj (by rw [← hτ a, ← hτ b, h]))
        have hmat : P.submatrix id σ = (P.submatrix id k.succAbove).submatrix id e := by
          ext a b; simp [e, hτ b]
        rw [hmat, Matrix.det_permute' e (P.submatrix id k.succAbove), hsub k, mul_zero]
      · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hinj
        exact Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [hab])
    obtain ⟨c, hc, hcP⟩ := exists_vecMul_eq_zero_of_forall_det_zero (r + s) (r + s + 2) P hσ
    let f : ℤ → ℝ := fun z ↦ ∑ i, c i * ν i z; let g : ℤ → ℝ := fun w ↦ ∑ i, c i * μ i w
    have hg : ∀ u : Fin (r + 1), g (m + (u.val : ℤ)) = 0 := fun u ↦ by
      have h := congr_fun hcP (discreteDarbouxColM r s u)
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, P, D, Matrix.submatrix_apply,
        id_eq, discreteDarbouxMatrix_succ, discreteDarbouxRow_colM] at h
      simpa [g, mul_comm] using h
    have hf0 : ∀ u : Fin (s + 1), f (n + (u.val : ℤ)) = 0 := fun u ↦ by
      have h := congr_fun hcP (discreteDarbouxColN r s u)
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, P, D, Matrix.submatrix_apply,
        id_eq, discreteDarbouxMatrix_succ, discreteDarbouxRow_colN] at h
      simpa [f, mul_comm] using h
    have hsum_f : ∀ n' : ℤ, ∑ i : Fin (s + 1), A i n' m * f (n' + (i.val : ℤ)) = 0 := fun n' ↦ by
      have hlin : discreteDarbouxExpansion A B f g n' m =
          ∑ i, c i * discreteDarbouxExpansion A B (ν i) (μ i) n' m := by
        simp only [discreteDarbouxExpansion_apply, f, g, mul_add, Finset.mul_sum]
        rw [Finset.sum_add_distrib]; congr 1 <;> rw [Finset.sum_comm] <;>
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hseeds, mul_zero, Finset.sum_const_zero] at hlin
      rw [discreteDarbouxExpansion_apply,
        Finset.sum_eq_zero fun (u : Fin (r + 1)) _ ↦ by rw [hg u, mul_zero], add_zero] at hlin
      exact hlin
    have hf_pos : ∀ d : ℕ, f (n + (d : ℤ)) = 0 := fun d ↦ by
      induction d using Nat.strong_induction_on with | ind d ih =>
        by_cases hd : d ≤ s
        · exact hf0 ⟨d, by omega⟩
        · obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = t + 1 + s := ⟨d - (s + 1), by omega⟩
          have h0 := hsum_f (n + (t : ℤ) + 1)
          rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦ by
            have := ih (t + 1 + i.val) (by omega)
            rw [show n + (t : ℤ) + 1 + (i.castSucc.val : ℤ) = n + ((t + 1 + i.val : ℕ) : ℤ) by
              simp only [Fin.val_castSucc]; push_cast; ring, this, mul_zero], zero_add,
            show n + (t : ℤ) + 1 + ((Fin.last s).val : ℤ) = n + ((t + 1 + s : ℕ) : ℤ) by
              simp; ring] at h0
          exact (mul_eq_zero.mp h0).resolve_left (hAs _ m)
    have hcC : c ᵥ* discreteCasoratian (r + s + 1) ν n = 0 := funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct, f] using hf_pos j.val
    have hmul : (c ᵥ* discreteCasoratian (r + s + 1) ν n) ᵥ*
        (discreteCasoratian (r + s + 1) ν n).adjugate =
        discreteCasoratianDet (r + s + 1) ν n • c := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]; rfl
    rw [hcC, Matrix.zero_vecMul] at hmul
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact hi ((smul_eq_zero.mp (congr_fun hmul i).symm).resolve_left (hΔ n))
  obtain ⟨k, hadj⟩ := hk_ex
  refine ⟨k, hadj, fun hvk ↦ ?_⟩
  let N₀ : ℤ → ℝ := fun z ↦ if z = n then 1 else 0
  let D₀ := discreteDarbouxMatrix r s ν μ N₀ 0 n m
  have htail : ∀ i : Fin (r + s + 1),
      (D₀ *ᵥ discreteDarbouxCoeffVec A B n m) i.succ = 0 := fun i ↦ by
    change (∑ j, discreteDarbouxRow r s (ν i) (μ i) n m j * discreteDarbouxCoeffVec A B n m j) = 0
    rw [sum_discreteDarbouxRow_mul_coeffVec, hseeds i]
  have hc := discrete_adjugate_mul_eval_zero_of_tail_eq_zero D₀ (discreteDarbouxCoeffVec A B n m)
    htail k
  have hrow0 : (D₀ *ᵥ discreteDarbouxCoeffVec A B n m) 0 = A 0 n m := by
    change (∑ j, discreteDarbouxRow r s N₀ 0 n m j * discreteDarbouxCoeffVec A B n m j) = A 0 n m
    rw [sum_discreteDarbouxRow_mul_coeffVec, discreteDarbouxExpansion_zero_right,
      discreteDarbouxExpansionN_apply, Finset.sum_eq_single 0]
    · simp [N₀]
    · intro i _ hi; simp [N₀, hi]
    · intro hm; exact (hm (Finset.mem_univ 0)).elim
  rw [hvk, mul_zero, hrow0, discreteDarbouxMatrix_adjugate_zero_eq r s ν μ N₀ 0 0 0 n m k] at hc
  exact mul_ne_zero hadj (hA0 n m) hc

private lemma exists_darbouxSol_of_expansion_seeds {r s : ℕ}
    (A₀ : Fin (s + 1) → ℤ → ℤ → ℝ) (B₀ : Fin (r + 1) → ℤ → ℤ → ℝ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ)
    (hA₀0 : ∀ n m, A₀ 0 n m ≠ 0) (hA₀s : ∀ n m, A₀ (Fin.last s) n m ≠ 0)
    (hΔ : ∀ n, discreteCasoratianDet (r + s + 1) ν n ≠ 0)
    (hseeds : ∀ i : Fin (r + s + 1), ∀ n m, discreteDarbouxExpansion A₀ B₀ (ν i) (μ i) n m = 0) :
    ∃ ω : ℤ → ℤ → ℝ, (∀ n m, ω n m ≠ 0) ∧
      ∀ N M : ℤ → ℝ, discreteDarbouxExpansion A₀ B₀ N M = discreteDarbouxSol r s ω ν μ N M := by
  have hk_ex := fun n m ↦ exists_rank_cofactor_ne_zero A₀ B₀ ν μ hA₀0 hA₀s hΔ hseeds n m
  let k : ℤ → ℤ → Fin (r + s + 2) := fun n m ↦ Classical.choose (hk_ex n m)
  refine ⟨fun n m ↦ discreteDarbouxCoeffVec A₀ B₀ n m (k n m) /
      (discreteDarbouxMatrix r s ν μ 0 0 n m).adjugate (k n m) 0,
    fun n m ↦ div_ne_zero (Classical.choose_spec (hk_ex n m)).2
      (Classical.choose_spec (hk_ex n m)).1,
    fun N M ↦ funext fun n ↦ funext fun m ↦
      discreteDarbouxExpansion_eq_discreteDarbouxSol A₀ B₀ ν μ N M n m
        (fun i ↦ hseeds i n m) (Classical.choose_spec (hk_ex n m)).1⟩

private lemma discreteDarbouxExpansion_castA {s₁ s₂ r : ℕ} (hs : s₁ = s₂)
    (A : Fin (s₂ + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ) (N M : ℤ → ℝ) :
    discreteDarbouxExpansion (fun i : Fin (s₁ + 1) ↦ A (i.cast (by omega))) B N M =
      discreteDarbouxExpansion A B N M := by subst hs; rfl

private lemma discreteDarbouxExpansion_castB {s r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r₂ + 1) → ℤ → ℤ → ℝ) (N M : ℤ → ℝ) :
    discreteDarbouxExpansion A (fun j : Fin (r₁ + 1) ↦ B (j.cast (by omega))) N M =
      discreteDarbouxExpansion A B N M := by subst hr; rfl

private lemma laplaceSeriesPos_shift_local (L : DiscreteHyperbolicOp) (j : ℕ) :
    laplaceSeriesPos L (j + 1) = laplaceSeriesPos L.laplaceForward j := by
  induction j with
  | zero => simp [laplaceSeriesPos]
  | succ j ih => rw [laplaceSeriesPos_succ, ih, ← laplaceSeriesPos_succ]

private lemma cascadeForward_shift (L : DiscreteHyperbolicOp) (r : ℕ) (ψ : ℤ → ℤ → ℝ) :
    cascadeForward L (r + 1) ψ = cascadeForward L.laplaceForward r (L.forwardDarbouxOp ψ) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [cascadeForward_succ, ih, cascadeForward_succ, laplaceSeriesPos_shift_local]

private lemma cascadeBackward_shift (L : DiscreteHyperbolicOp) (r : ℕ) (ψ : ℤ → ℤ → ℝ) :
    cascadeBackward L (r + 1) ψ = cascadeBackward L.laplaceBackward r (L.backwardDarbouxOp ψ) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [cascadeBackward_succ, ih, cascadeBackward_succ]; congr 1; clear ih
    induction r with
    | zero => simp [laplaceSeriesNeg]
    | succ j ih => rw [laplaceSeriesNeg_succ, ih, ← laplaceSeriesNeg_succ]

private lemma laplaceSeriesNeg_add (L : DiscreteHyperbolicOp) (r i : ℕ) :
    laplaceSeriesNeg (laplaceSeriesNeg L r) i = laplaceSeriesNeg L (r + i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [laplaceSeriesNeg_succ, ih, Nat.add_succ, laplaceSeriesNeg_succ]

private lemma sum_shift_eq_single {k : ℕ} (f : Fin (k + 1) → ℝ) (z : ℤ) (j₀ : Fin (k + 1)) :
    (∑ j : Fin (k + 1), f j * (if z + (j.val : ℤ) = z + (j₀.val : ℤ) then (1 : ℝ) else 0)) =
      f j₀ := by
  rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
    simp [show z + (j.val : ℤ) ≠ z + (j₀.val : ℤ) from fun h ↦ hj (Fin.ext (by omega))])
    (fun hm ↦ (hm (Finset.mem_univ j₀)).elim)]; simp

private lemma sum_shift_eq_zero {k : ℕ} (f : Fin (k + 1) → ℝ) (z w : ℤ)
    (hw : ∀ j : Fin (k + 1), z + (j.val : ℤ) ≠ w) :
    (∑ j : Fin (k + 1), f j * (if z + (j.val : ℤ) = w then (1 : ℝ) else 0)) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by simp [hw j]

private lemma forwardDarbouxOp_last_of_sol (L : DiscreteHyperbolicOp) {r s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 2) → ℤ → ℤ → ℝ)
    (hsol : ∀ M : ℤ → ℝ, L.IsSolution (discreteDarbouxExpansion A B 0 M)) (n m : ℤ) :
    L.forwardDarbouxOp (B (Fin.last (r + 1))) n m = 0 ∧
    L.a n m * L.forwardDarbouxOp (B 0) n m = -L.hTilde n m * B 0 n m ∧
    L.forwardDarbouxOp (B (Fin.last r).castSucc) n m =
      -L.hTilde n (m - 1) * B (Fin.last (r + 1)) n (m - 1) := by
  have hpt : ∀ (w n' m' : ℤ),
      L.eval (discreteDarbouxExpansion A B 0 (fun x ↦ if x = w then 1 else 0)) n' m' = 0 :=
    fun w n' m' ↦ hsol _ n' m'
  have htop_step : ∀ m' : ℤ,
      B (Fin.last (r + 1)) (n + 1) (m' + 1) + L.b n m' * B (Fin.last (r + 1)) n (m' + 1) = 0 :=
    fun m' ↦ by
      have h0 := hpt (m' + ((r + 2 : ℕ) : ℤ)) n m'
      simp only [eval_apply, discreteDarbouxExpansion_zero_left, discreteDarbouxExpansionM_apply]
        at h0
      have harg : m' + ((r + 2 : ℕ) : ℤ) = m' + 1 + ((Fin.last (r + 1)).val : ℤ) := by
        simp [Fin.val_last]; ring
      rw [harg, sum_shift_eq_single, sum_shift_eq_single, ← harg,
        sum_shift_eq_zero _ _ _ fun j ↦ by have := j.isLt; omega,
        sum_shift_eq_zero _ _ _ fun j ↦ by have := j.isLt; omega] at h0; linarith
  have h0m := hpt m n m
  simp only [eval_apply, discreteDarbouxExpansion_zero_left, discreteDarbouxExpansionM_apply]
    at h0m
  have hs0_1 : (∑ j : Fin (r + 2), B j (n + 1) (m + 1) *
      (if m + 1 + (j.val : ℤ) = m then (1 : ℝ) else 0)) = 0 :=
    sum_shift_eq_zero _ _ _ fun j ↦ by omega
  have hs0_2 : (∑ j : Fin (r + 2), B j n (m + 1) *
      (if m + 1 + (j.val : ℤ) = m then (1 : ℝ) else 0)) = 0 :=
    sum_shift_eq_zero _ _ _ fun j ↦ by omega
  have hs1 : (∑ j : Fin (r + 2), B j (n + 1) m * (if m + (j.val : ℤ) = m then (1 : ℝ) else 0)) =
      B 0 (n + 1) m := by simp
  have hs2 : (∑ j : Fin (r + 2), B j n m * (if m + (j.val : ℤ) = m then (1 : ℝ) else 0)) =
      B 0 n m := by simp
  rw [hs0_1, hs0_2, hs1, hs2] at h0m
  have hpen := hpt (m + (r : ℤ)) n (m - 1)
  simp only [eval_apply, discreteDarbouxExpansion_zero_left, discreteDarbouxExpansionM_apply]
    at hpen
  have ha1 : m + (r : ℤ) = m - 1 + 1 + ((Fin.last r).castSucc.val : ℤ) := by
    simp [Fin.val_last]
  have ha2 : m + (r : ℤ) = m - 1 + ((Fin.last (r + 1)).val : ℤ) := by
    simp [Fin.val_last]
  rw [ha1, sum_shift_eq_single, sum_shift_eq_single, ← ha1, ha2, sum_shift_eq_single,
    sum_shift_eq_single, sub_add_cancel] at hpen
  have htop_prev := htop_step (m - 2); rw [show m - 2 + 1 = m - 1 by omega] at htop_prev
  refine ⟨by simpa [forwardDarbouxOp_apply] using htop_step (m - 1),
    by simp only [forwardDarbouxOp_apply, hTilde_apply]; linarith, ?_⟩
  simp only [forwardDarbouxOp_apply, hTilde_apply, show m - 1 - 1 = m - 2 by omega]
  linear_combination hpen - L.a n (m - 1) * htop_prev

private lemma backwardDarbouxOp_last_of_sol (L : DiscreteHyperbolicOp) {r s : ℕ}
    (A : Fin (s + 2) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ)
    (hsol : ∀ N : ℤ → ℝ, L.IsSolution (discreteDarbouxExpansion A B N 0)) (n m : ℤ) :
    L.backwardDarbouxOp (A (Fin.last (s + 1))) n m = 0 ∧
    L.b n m * L.backwardDarbouxOp (A 0) n m = -L.kTilde n m * A 0 n m ∧
    L.backwardDarbouxOp (A (Fin.last s).castSucc) n m =
      -L.kTilde (n - 1) m * A (Fin.last (s + 1)) (n - 1) m := by
  have hpt : ∀ (w n' m' : ℤ),
      L.eval (discreteDarbouxExpansion A B (fun x ↦ if x = w then 1 else 0) 0) n' m' = 0 :=
    fun w n' m' ↦ hsol _ n' m'
  have htop_step : ∀ n' : ℤ,
      A (Fin.last (s + 1)) (n' + 1) (m + 1) + L.a n' m * A (Fin.last (s + 1)) (n' + 1) m = 0 :=
    fun n' ↦ by
      have h0 := hpt (n' + ((s + 2 : ℕ) : ℤ)) n' m
      simp only [eval_apply, discreteDarbouxExpansion_zero_right, discreteDarbouxExpansionN_apply]
        at h0
      have harg : n' + ((s + 2 : ℕ) : ℤ) = n' + 1 + ((Fin.last (s + 1)).val : ℤ) := by
        simp [Fin.val_last]; ring
      rw [harg, sum_shift_eq_single, sum_shift_eq_single, ← harg,
        sum_shift_eq_zero _ _ _ fun j ↦ by have := j.isLt; omega,
        sum_shift_eq_zero _ _ _ fun j ↦ by have := j.isLt; omega] at h0; linarith
  have h0n := hpt n n m
  simp only [eval_apply, discreteDarbouxExpansion_zero_right, discreteDarbouxExpansionN_apply]
    at h0n
  have hs0_1 : (∑ i : Fin (s + 2), A i (n + 1) (m + 1) *
      (if n + 1 + (i.val : ℤ) = n then (1 : ℝ) else 0)) = 0 :=
    sum_shift_eq_zero _ _ _ fun i ↦ by omega
  have hs0_2 : (∑ i : Fin (s + 2), A i (n + 1) m *
      (if n + 1 + (i.val : ℤ) = n then (1 : ℝ) else 0)) = 0 :=
    sum_shift_eq_zero _ _ _ fun i ↦ by omega
  have hs1 : (∑ i : Fin (s + 2), A i n (m + 1) * (if n + (i.val : ℤ) = n then (1 : ℝ) else 0)) =
      A 0 n (m + 1) := by simp
  have hs2 : (∑ i : Fin (s + 2), A i n m * (if n + (i.val : ℤ) = n then (1 : ℝ) else 0)) =
      A 0 n m := by simp
  rw [hs0_1, hs0_2, hs1, hs2] at h0n
  have hpen := hpt (n + (s : ℤ)) (n - 1) m
  simp only [eval_apply, discreteDarbouxExpansion_zero_right, discreteDarbouxExpansionN_apply]
    at hpen
  have ha1 : n + (s : ℤ) = n - 1 + 1 + ((Fin.last s).castSucc.val : ℤ) := by
    simp [Fin.val_last]
  have ha2 : n + (s : ℤ) = n - 1 + ((Fin.last (s + 1)).val : ℤ) := by
    simp [Fin.val_last]
  rw [ha1, sum_shift_eq_single, sum_shift_eq_single, ← ha1, ha2, sum_shift_eq_single,
    sum_shift_eq_single, sub_add_cancel] at hpen
  have htop_prev := htop_step (n - 2); rw [show n - 2 + 1 = n - 1 by omega] at htop_prev
  refine ⟨by simpa [backwardDarbouxOp_apply] using htop_step (n - 1),
    by simp only [backwardDarbouxOp_apply, kTilde_apply]; linarith, ?_⟩
  simp only [backwardDarbouxOp_apply, kTilde_apply, show n - 1 - 1 = n - 2 by omega]
  linear_combination hpen - L.b (n - 1) m * htop_prev

private lemma cascadeForward_terminal :
    ∀ (r s : ℕ) (L : DiscreteHyperbolicOp)
      (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ),
      L.IsNonDegenerate → (∀ j < r, ∀ n m, (laplaceSeriesPos L j).hInv n m ≠ 0) →
      (∀ n m, A 0 n m ≠ 0) → (∀ n m, A (Fin.last s) n m ≠ 0) →
      (∀ n m, B 0 n m ≠ 0) → (∀ n m, B (Fin.last r) n m ≠ 0) →
      (∀ ψ : ℤ → ℤ → ℝ,
        L.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ψ = discreteDarbouxExpansion A B N M) →
      ∃ (Ar : Fin (r + s + 1) → ℤ → ℤ → ℝ) (Br : Fin 1 → ℤ → ℤ → ℝ),
        (∀ n m, Ar 0 n m ≠ 0) ∧ (∀ n m, Ar (Fin.last (r + s)) n m ≠ 0) ∧
        (∀ n m, Br 0 n m ≠ 0) ∧
        (∀ φ : ℤ → ℤ → ℝ, (laplaceSeriesPos L r).IsSolution φ ↔
          ∃ N M : ℤ → ℝ, φ = discreteDarbouxExpansion Ar Br N M) ∧
        (∀ N M : ℤ → ℝ, cascadeForward L r (discreteDarbouxExpansion A B N M) =
          discreteDarbouxExpansion Ar Br N M)
  | 0, s, L, A, B, _, _, hA0, hAs, hB0, _, hgen =>
    ⟨fun i ↦ A (i.cast (by omega)), B, hA0, fun n m ↦ by simpa [Fin.cast_last] using hAs n m, hB0,
      fun φ ↦ by
        rw [laplaceSeriesPos_zero, hgen φ]
        simp_rw [discreteDarbouxExpansion_castA (by omega : 0 + s = s) A B],
      fun N M ↦ by
        rw [cascadeForward_zero, discreteDarbouxExpansion_castA (by omega : 0 + s = s) A B]⟩
  | r + 1, s, L, A, B, hL, hh, hA0, hAs, hB0, hBr, hgen => by
    have hh0 : ∀ n m, L.hInv n m ≠ 0 := hh 0 (Nat.zero_lt_succ r)
    have hden : ∀ n m, L.a n m * L.b n (m - 1) * L.hInv n m ≠ 0 := fun n m ↦
      mul_ne_zero (mul_ne_zero (hL.1 n m) (hL.2 n (m - 1))) (hh0 n m)
    have hhT : ∀ n m, L.hTilde n m ≠ 0 := fun n m ↦ by
      rw [L.hTilde_eq_mul_hInv (hL.1 n m) (hL.2 n (m - 1))]; exact hden n m
    have hstep := fun n m ↦ forwardDarbouxOp_last_of_sol L A B
      (fun M ↦ (hgen _).mpr ⟨0, M, rfl⟩) n m
    let Ahat := forwardShiftCoeffN L A
    let Bhat : Fin (r + 1) → ℤ → ℤ → ℝ := fun j ↦ L.forwardDarbouxOp (B j.castSucc)
    have hstep_eq : ∀ N M : ℤ → ℝ, L.forwardDarbouxOp (discreteDarbouxExpansion A B N M) =
        discreteDarbouxExpansion Ahat Bhat N M := fun N M ↦ by
      ext n m; exact forwardDarbouxOp_discreteDarbouxExpansion_succ L A B N M n m (hstep n m).1
    have hgen1 : ∀ φ, L.laplaceForward.IsSolution φ ↔
        ∃ N M, φ = discreteDarbouxExpansion Ahat Bhat N M := fun φ ↦ by
      constructor
      · intro hφ
        obtain ⟨N, M, hNM⟩ := (hgen (L.forwardDarbouxInvOp φ)).mp (hφ.forwardDarbouxInvOp hden)
        refine ⟨N, M, ?_⟩; ext n m
        rw [← L.forwardDarbouxOp_forwardDarbouxInvOp hφ hden n m, hNM,
          forwardDarbouxOp_discreteDarbouxExpansion_succ L A B N M n m (hstep n m).1]
      · rintro ⟨N, M, rfl⟩; rw [← hstep_eq N M]
        exact ((hgen _).mpr ⟨N, M, rfl⟩).forwardDarbouxOp hhT
    obtain ⟨Ar', Br, hAr0, hArl, hBr0, hgenr, hcas⟩ := cascadeForward_terminal r (s + 1)
      L.laplaceForward Ahat Bhat (laplaceForward_isNonDegenerate hL hh0)
      (fun j hj n m ↦ by
        rw [← laplaceSeriesPos_shift_local]; exact hh (j + 1) (Nat.succ_lt_succ hj) n m)
      (fun n m ↦ by
        dsimp only [Ahat]; rw [forwardShiftCoeffN_zero]
        exact mul_ne_zero (hL.2 n (m - 1)) (hA0 n m))
      (fun n m ↦ by dsimp only [Ahat]; rw [forwardShiftCoeffN_last]; exact hAs (n + 1) m)
      (fun n m ↦ (mul_ne_zero_iff.mp ((hstep n m).2.1 ▸
        mul_ne_zero (neg_ne_zero.mpr (hhT n m)) (hB0 n m))).2)
      (fun n m ↦ by
        change L.forwardDarbouxOp (B (Fin.last r).castSucc) n m ≠ 0
        rw [(hstep n m).2.2]; exact mul_ne_zero (neg_ne_zero.mpr (hhT n (m - 1))) (hBr n (m - 1)))
      hgen1
    let Ar : Fin (r + 1 + s + 1) → ℤ → ℤ → ℝ := fun i ↦ Ar' (i.cast (by omega))
    refine ⟨Ar, Br, fun n m ↦ hAr0 n m, fun n m ↦ by simpa [Ar, Fin.cast_last] using hArl n m,
      hBr0, fun φ ↦ ?_, fun N M ↦ ?_⟩
    · rw [laplaceSeriesPos_shift_local, hgenr φ]; dsimp only [Ar]
      simp_rw [discreteDarbouxExpansion_castA (by omega : r + 1 + s = r + (s + 1)) Ar' Br]
    · rw [cascadeForward_shift, hstep_eq N M, hcas N M]; dsimp only [Ar]
      exact (discreteDarbouxExpansion_castA (by omega : r + 1 + s = r + (s + 1)) Ar' Br N M).symm

private lemma cascadeBackward_expansion :
    ∀ (r s k : ℕ) (L : DiscreteHyperbolicOp)
      (A : Fin (r + s + 1) → ℤ → ℤ → ℝ) (B : Fin (k + 1) → ℤ → ℤ → ℝ),
      L.IsNonDegenerate → (∀ i < r, ∀ n m, (laplaceSeriesNeg L i).kInv n m ≠ 0) →
      (∀ n m, A 0 n m ≠ 0) → (∀ n m, A (Fin.last (r + s)) n m ≠ 0) →
      (∀ n m, B 0 n m ≠ 0) → (∀ n m, B (Fin.last k) n m ≠ 0) →
      (∀ ψ : ℤ → ℤ → ℝ,
        L.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ψ = discreteDarbouxExpansion A B N M) →
      ∃ (A' : Fin (s + 1) → ℤ → ℤ → ℝ) (B' : Fin (r + k + 1) → ℤ → ℤ → ℝ),
        (∀ n m, A' 0 n m ≠ 0) ∧ (∀ n m, A' (Fin.last s) n m ≠ 0) ∧
        (∀ n m, B' 0 n m ≠ 0) ∧ (∀ n m, B' (Fin.last (r + k)) n m ≠ 0) ∧
        (∀ φ : ℤ → ℤ → ℝ, (laplaceSeriesNeg L r).IsSolution φ ↔
          ∃ N M : ℤ → ℝ, φ = discreteDarbouxExpansion A' B' N M) ∧
        (∀ N M : ℤ → ℝ, cascadeBackward L r (discreteDarbouxExpansion A B N M) =
          discreteDarbouxExpansion A' B' N M)
  | 0, s, k, L, A, B, _, _, hA0, hAs, hB0, hBk, hgen =>
    ⟨fun i ↦ A (i.cast (by omega)), fun j ↦ B (j.cast (by omega)),
      hA0, fun n m ↦ by simpa [Fin.cast_last] using hAs n m, hB0,
      fun n m ↦ by simpa [Fin.cast_last] using hBk n m,
      fun φ ↦ by
        rw [laplaceSeriesNeg_zero, hgen φ]
        simp_rw [discreteDarbouxExpansion_castA (by omega : s = 0 + s) A
            (fun j : Fin (0 + k + 1) ↦ B (j.cast (by omega))),
          discreteDarbouxExpansion_castB (by omega : 0 + k = k) A B],
      fun N M ↦ by
        rw [cascadeBackward_zero,
          discreteDarbouxExpansion_castA (by omega : s = 0 + s) A
            (fun j : Fin (0 + k + 1) ↦ B (j.cast (by omega))),
          discreteDarbouxExpansion_castB (by omega : 0 + k = k) A B]⟩
  | r + 1, s, k, L, A, B, hL, hk, hA0, hAs, hB0, hBk, hgen => by
    have hk0 : ∀ n m, L.kInv n m ≠ 0 := hk 0 (Nat.zero_lt_succ r)
    have hden : ∀ n m, L.a (n - 1) m * L.b n m * L.kInv n m ≠ 0 := fun n m ↦
      mul_ne_zero (mul_ne_zero (hL.1 (n - 1) m) (hL.2 n m)) (hk0 n m)
    have hkT : ∀ n m, L.kTilde n m ≠ 0 := fun n m ↦ by
      rw [L.kTilde_eq_mul_kInv (hL.1 (n - 1) m) (hL.2 n m)]; exact hden n m
    let Ac : Fin (r + s + 2) → ℤ → ℤ → ℝ := fun i ↦ A (i.cast (by omega))
    have hAc_eq : ∀ N M, discreteDarbouxExpansion Ac B N M = discreteDarbouxExpansion A B N M :=
      fun N M ↦ discreteDarbouxExpansion_castA (by omega : r + s + 1 = r + 1 + s) A B N M
    have hstep := fun n m ↦ backwardDarbouxOp_last_of_sol L Ac B
      (fun N ↦ (hgen _).mpr ⟨N, 0, by rw [hAc_eq]⟩) n m
    let Atilde : Fin (r + s + 1) → ℤ → ℤ → ℝ := fun i ↦ L.backwardDarbouxOp (Ac i.castSucc)
    let Btilde := backwardShiftCoeffM L B
    have hstep_eq : ∀ N M : ℤ → ℝ, L.backwardDarbouxOp (discreteDarbouxExpansion A B N M) =
        discreteDarbouxExpansion Atilde Btilde N M := fun N M ↦ by
      rw [← hAc_eq]; ext n m
      exact backwardDarbouxOp_discreteDarbouxExpansion_succ L Ac B N M n m (hstep n m).1
    have hgen1 : ∀ φ, L.laplaceBackward.IsSolution φ ↔
        ∃ N M, φ = discreteDarbouxExpansion Atilde Btilde N M := fun φ ↦ by
      constructor
      · intro hφ
        obtain ⟨N, M, hNM⟩ := (hgen (L.backwardDarbouxInvOp φ)).mp (hφ.backwardDarbouxInvOp hden)
        refine ⟨N, M, ?_⟩; ext n m
        rw [← L.backwardDarbouxOp_backwardDarbouxInvOp hφ hden n m, hNM, ← hAc_eq,
          backwardDarbouxOp_discreteDarbouxExpansion_succ L Ac B N M n m (hstep n m).1]
      · rintro ⟨N, M, rfl⟩; rw [← hstep_eq N M]
        exact ((hgen _).mpr ⟨N, M, rfl⟩).backwardDarbouxOp hkT
    have hneg_shift : ∀ j : ℕ, laplaceSeriesNeg L.laplaceBackward j = laplaceSeriesNeg L (j + 1) :=
      fun j ↦ by induction j with
      | zero => simp [laplaceSeriesNeg]
      | succ j ih => rw [laplaceSeriesNeg_succ, ih, ← laplaceSeriesNeg_succ]
    obtain ⟨A', B'', hA'0, hA's, hB''0, hB''l, hgenr, hcas⟩ := cascadeBackward_expansion r s (k + 1)
      L.laplaceBackward Atilde Btilde (laplaceBackward_isNonDegenerate hL hk0)
      (fun i hi n m ↦ by rw [hneg_shift]; exact hk (i + 1) (Nat.succ_lt_succ hi) n m)
      (fun n m ↦ (mul_ne_zero_iff.mp ((hstep n m).2.1 ▸
        mul_ne_zero (neg_ne_zero.mpr (hkT n m)) (hA0 n m))).2)
      (fun n m ↦ by
        change L.backwardDarbouxOp (Ac (Fin.last (r + s)).castSucc) n m ≠ 0
        rw [(hstep n m).2.2]
        exact mul_ne_zero (neg_ne_zero.mpr (hkT (n - 1) m))
          (by simpa [Ac, Fin.cast_last] using hAs (n - 1) m))
      (fun n m ↦ by
        dsimp only [Btilde]; rw [backwardShiftCoeffM_zero]
        exact mul_ne_zero (hL.1 (n - 1) m) (hB0 n m))
      (fun n m ↦ by dsimp only [Btilde]; rw [backwardShiftCoeffM_last]; exact hBk n (m + 1))
      hgen1
    let B' : Fin (r + 1 + k + 1) → ℤ → ℤ → ℝ := fun j ↦ B'' (j.cast (by omega))
    refine ⟨A', B', hA'0, hA's, fun n m ↦ hB''0 n m,
      fun n m ↦ by simpa [B', Fin.cast_last] using hB''l n m, fun φ ↦ ?_, fun N M ↦ ?_⟩
    · rw [← hneg_shift r, hgenr φ]; dsimp only [B']
      simp_rw [discreteDarbouxExpansion_castB (by omega : r + 1 + k = r + (k + 1)) A' B'']
    · rw [cascadeBackward_shift, hstep_eq N M, hcas N M]; dsimp only [B']
      exact (discreteDarbouxExpansion_castB (by omega : r + 1 + k = r + (k + 1)) A' B'' N M).symm

/-- **Theorem 5 (forward direction, `\ref{thdarb}`, `\ref{darb}`)**: If `L₀` is non-degenerate
with finite Laplace series terminating at `r` (`h_r = 0`) and `-s` (`k_{-s} = 0`) and
nowhere-vanishing intermediate Laplace invariants, then there exist `ν, μ` and a nowhere-zero
gauge factor `ω` such that the general solution of `L₀ ψ = 0` is `discreteDarbouxSol r s ω ν μ N M`.
-/
theorem theorem5_forward (L₀ : DiscreteHyperbolicOp) (r s : ℕ) (hL₀ : L₀.IsNonDegenerate)
    (hr : ∀ n m, (laplaceSeriesPos L₀ r).hInv n m = 0)
    (hs : ∀ n m, (laplaceSeriesNeg L₀ s).kInv n m = 0)
    (hh : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0)
    (hk : ∀ i < s, ∀ n m, (laplaceSeriesNeg L₀ i).kInv n m ≠ 0) :
    ∃ (ω : ℤ → ℤ → ℝ) (ν μ : Fin (r + s + 1) → ℤ → ℝ),
      (∀ n m, ω n m ≠ 0) ∧
      (∀ n, discreteCasoratianDet (r + s + 1) ν n ≠ 0) ∧
      (∀ ψ : ℤ → ℤ → ℝ,
        L₀.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ψ = discreteDarbouxSol r s ω ν μ N M) := by
  obtain ⟨A₀, B₀, hA₀0, hA₀s, hB₀0, hB₀r, hgen₀⟩ :=
    exists_general_expansion_of_finite_laplaceSeries L₀ r s hL₀ hr hs hh hk
  obtain ⟨Ar, Br, hAr0, hArl, hBr0, hgenr, hcas⟩ :=
    cascadeForward_terminal r s L₀ A₀ B₀ hL₀ hh hA₀0 hA₀s hB₀0 hB₀r hgen₀
  have hndPos : ∀ j ≤ r, (laplaceSeriesPos L₀ j).IsNonDegenerate := fun j hj ↦ by
    induction j with
    | zero => simpa [laplaceSeriesPos_zero] using hL₀
    | succ j ih =>
      rw [laplaceSeriesPos_succ]
      exact laplaceForward_isNonDegenerate (ih (Nat.le_of_succ_le hj)) (hh j hj)
  let L_r := laplaceSeriesPos L₀ r; let b0 : ℤ → ℤ → ℝ := fun n m ↦ Br 0 n m
  let L_r' := L_r.gaugeTransform b0
  let Ar' : Fin (r + s + 1) → ℤ → ℤ → ℝ := fun i n m ↦ Ar i n m / b0 n m
  have hgen_r' : ∀ φ, L_r'.IsSolution φ ↔
      ∃ N M : ℤ → ℝ, φ = fun n m ↦ discreteDarbouxExpansionN Ar' N n m + M m := fun φ ↦ by
    rw [L_r.gaugeTransform_isSolution_iff hBr0 φ, hgenr]
    constructor <;> rintro ⟨N, M, hNM⟩ <;> refine ⟨N, M, ?_⟩ <;> ext n m
    · have h := congr_fun (congr_fun hNM n) m
      simp only [discreteDarbouxExpansion_apply, sum_fin_zero_add_one, Fin.val_zero,
        Int.ofNat_zero, add_zero] at h
      simp only [discreteDarbouxExpansionN_apply, Ar', b0, div_mul_eq_mul_div, ← Finset.sum_div]
      field_simp [hBr0 n m]; linarith
    · have h := congr_fun (congr_fun hNM n) m
      simp only [discreteDarbouxExpansion_apply, discreteDarbouxExpansionN_apply,
        sum_fin_zero_add_one, Fin.val_zero, Int.ofNat_zero, add_zero, Ar', b0,
        div_mul_eq_mul_div, ← Finset.sum_div] at h ⊢
      rw [h]; field_simp [hBr0 n m]
  have hbc : L_r'.b = (fun _ _ ↦ -1) ∧ L_r'.c = -L_r'.a := by
    have hs1 : L_r'.IsSolution (fun _ _ ↦ 1) := (hgen_r' _).mpr ⟨0, fun _ ↦ 1, by ext; simp⟩
    have hsM : ∀ m₀ : ℤ, L_r'.IsSolution (fun _ m ↦ if m = m₀ then 1 else 0) :=
      fun m₀ ↦ (hgen_r' _).mpr ⟨0, fun m ↦ if m = m₀ then 1 else 0, by ext; simp⟩
    have hca : ∀ n m, L_r'.c n m = -L_r'.a n m := fun n m ↦ by
      have h := hsM m n m; simp [eval_apply] at h; linarith
    refine ⟨funext fun n ↦ funext fun m ↦ ?_, funext fun n ↦ funext fun m ↦ hca n m⟩
    have h1 := hs1 n m; simp only [eval_apply, mul_one] at h1; linarith [hca n m]
  obtain ⟨ν, μ, hΔ, hμ_neg⟩ := exists_cramer_seeds_of_op L_r' Ar'
    (gaugeTransform_isNonDegenerate (hndPos r le_rfl) hBr0) hbc.1 hbc.2
    (fun n m ↦ div_ne_zero (hAr0 n m) (hBr0 n m))
    (fun n m ↦ div_ne_zero (hArl n m) (hBr0 n m)) hgen_r'
  have hden : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).a n m *
      (laplaceSeriesPos L₀ j).b n (m - 1) * (laplaceSeriesPos L₀ j).hInv n m ≠ 0 :=
    fun j hj n m ↦ mul_ne_zero (mul_ne_zero ((hndPos j hj.le).1 n m)
      ((hndPos j hj.le).2 n (m - 1))) (hh j hj n m)
  have h0_inv : ∀ q : ℕ, cascadeInvPos L₀ q 0 = 0 := fun q ↦ by
    induction q with
    | zero => rfl
    | succ j ih =>
      have hs0 : (laplaceSeriesPos L₀ j).forwardDarbouxInvOp 0 = 0 := by
        ext _ _; simp [forwardDarbouxInvOp]
      rw [cascadeInvPos_succ, hs0, ih]
  have hseeds : ∀ i : Fin (r + s + 1), ∀ n m,
      discreteDarbouxExpansion A₀ B₀ (ν i) (μ i) n m = 0 := fun i n m ↦ by
    have hsol_i : L₀.IsSolution (discreteDarbouxExpansion A₀ B₀ (ν i) (μ i)) :=
      (hgen₀ _).mpr ⟨ν i, μ i, rfl⟩
    have hc_zero : cascadeForward L₀ r (discreteDarbouxExpansion A₀ B₀ (ν i) (μ i)) = 0 := by
      rw [hcas (ν i) (μ i)]; ext n' m'
      simp only [discreteDarbouxExpansion_apply, Pi.zero_apply]; rw [sum_fin_zero_add_one]
      simp only [Fin.val_zero, Int.ofNat_zero, add_zero]
      have h0 := hμ_neg i n' m'
      simp only [Ar', div_mul_eq_mul_div, ← Finset.sum_div] at h0
      rw [neg_eq_iff_eq_neg, div_eq_iff (hBr0 n' m')] at h0
      linarith
    have hinv := cascadeInvPos_cascadeForward hsol_i hden
    rw [hc_zero, h0_inv r] at hinv; exact congr_fun (congr_fun hinv.symm n) m
  obtain ⟨ω, hω, heq_sol⟩ := exists_darbouxSol_of_expansion_seeds A₀ B₀ ν μ hA₀0 hA₀s hΔ hseeds
  refine ⟨ω, ν, μ, hω, hΔ, fun ψ ↦ ?_⟩
  rw [hgen₀ ψ]; constructor <;> rintro ⟨N, M, rfl⟩ <;> exact ⟨N, M, by simp [heq_sol]⟩

/-- **Theorem 5 (converse direction, `\ref{thdarb}`, `\ref{darb}`)**: Given `\nu, \mu` with
nowhere-vanishing Casoratian `\Delta(n)` and `\alpha_{n,m}`, non-vanishing backward Laplace
invariants `k_{-i}` (`i < r + s`) starting from `cramerDiffOp \nu \mu`, and any nowhere-zero
factor `\omega`, there exists a non-degenerate operator `L₀` whose Laplace series terminates at
`r` (`h_r = 0`) and `-s` (`k_{-s} = 0`) with nonzero intermediate invariants, such that
`discreteDarbouxSol r s \omega \nu \mu N M` is the general solution of `L₀ \psi = 0`. -/
theorem theorem5_converse (r s : ℕ) (ω : ℤ → ℤ → ℝ) (ν μ : Fin (r + s + 1) → ℤ → ℝ)
    (hω : ∀ n m, ω n m ≠ 0)
    (hΔ : ∀ n, discreteCasoratianDet (r + s + 1) ν n ≠ 0)
    (hα : ∀ n m, cramerAlpha ν μ n m ≠ 0)
    (hk_all : ∀ i < r + s, ∀ n m, (laplaceSeriesNeg (cramerDiffOp ν μ) i).kInv n m ≠ 0) :
    ∃ L₀ : DiscreteHyperbolicOp,
      L₀.IsNonDegenerate ∧
      (∀ n m, (laplaceSeriesPos L₀ r).hInv n m = 0) ∧
      (∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0) ∧
      (∀ n m, (laplaceSeriesNeg L₀ s).kInv n m = 0) ∧
      (∀ i < s, ∀ n m, (laplaceSeriesNeg L₀ i).kInv n m ≠ 0) ∧
      (∀ ψ : ℤ → ℤ → ℝ,
        L₀.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ψ = discreteDarbouxSol r s ω ν μ N M) := by
  obtain ⟨hLr, hhLr, hA0, hAlast, hgenr⟩ := lemma5_operator_of_casoratian r s ν μ hΔ hα
  let L_r := cramerDiffOp ν μ; let A := cramerCoeffA ν μ
  let B_triv : Fin 1 → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
  have hgen_exp : ∀ ψ, L_r.IsSolution ψ ↔
      ∃ N M : ℤ → ℝ, ψ = discreteDarbouxExpansion A B_triv N M := fun ψ ↦ by
    rw [hgenr]; constructor <;> rintro ⟨N, M, rfl⟩ <;> refine ⟨N, M, ?_⟩ <;> ext n m <;>
      simp only [discreteDarbouxExpansion_apply, discreteDarbouxExpansionN_apply, A, B_triv,
        one_mul, sum_fin_zero_add_one, Fin.val_zero, Int.ofNat_zero, add_zero]
  obtain ⟨A₀, B₀, hA₀0, hA₀s, _, _, hgen_base, hcas_base⟩ :=
    cascadeBackward_expansion r s 0 L_r A B_triv hLr (fun i hi ↦ hk_all i (by omega))
      hA0 hAlast (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) hgen_exp
  let L_base := laplaceSeriesNeg L_r r
  have hnd_neg : ∀ i ≤ r + s, (laplaceSeriesNeg L_r i).IsNonDegenerate := fun i hi ↦ by
    induction i with
    | zero => rw [laplaceSeriesNeg_zero]; exact hLr
    | succ i ih =>
      rw [laplaceSeriesNeg_succ]
      exact laplaceBackward_isNonDegenerate (ih (Nat.le_of_succ_le hi)) (hk_all i (by omega))
  have hLbase : L_base.IsNonDegenerate := hnd_neg r (by omega)
  have hc0 : ∀ q : ℕ, cascadeBackward L_r q 0 = 0 := fun q ↦ by
    induction q with
    | zero => rfl
    | succ j ih =>
      have hs0 : (laplaceSeriesNeg L_r j).backwardDarbouxOp 0 = 0 := by
        ext _ _; simp [backwardDarbouxOp]
      rw [cascadeBackward_succ, ih, hs0]
  have hseeds_base : ∀ i : Fin (r + s + 1), ∀ n m,
      discreteDarbouxExpansion A₀ B₀ (ν i) (μ i) n m = 0 := fun i n m ↦ by
    have h0 : discreteDarbouxExpansion A B_triv (ν i) (μ i) = 0 := by
      ext n' m'; have hs := cramerCoeffA_solves ν μ (hΔ n') i m'
      simp only [discreteDarbouxExpansion_apply, B_triv, one_mul, Pi.zero_apply,
        sum_fin_zero_add_one, Fin.val_zero, Int.ofNat_zero, add_zero]
      dsimp only [A]; linarith
    have h := hcas_base (ν i) (μ i); rw [h0, hc0 r] at h; exact congr_fun (congr_fun h.symm n) m
  obtain ⟨ω_t, hω_t, heq_sol⟩ :=
    exists_darbouxSol_of_expansion_seeds A₀ B₀ ν μ hA₀0 hA₀s hΔ hseeds_base
  let u : ℤ → ℤ → ℝ := fun n m ↦ ω_t n m / ω n m
  have hu : ∀ n m, u n m ≠ 0 := fun n m ↦ div_ne_zero (hω_t n m) (hω n m)
  let L₀ := L_base.gaugeTransform u
  have hk_base_lt : ∀ i < s, ∀ n m, (laplaceSeriesNeg L_base i).kInv n m ≠ 0 := fun i hi n m ↦ by
    rw [laplaceSeriesNeg_add]; exact hk_all (r + i) (by omega) n m
  have hk_base_s : ∀ n m, (laplaceSeriesNeg L_base s).kInv n m = 0 := by
    have hsolN : ∀ N, L_base.IsSolution (discreteDarbouxExpansionN A₀ N) := fun N ↦
      (hgen_base _).mpr ⟨N, 0, by
        ext n m; exact (discreteDarbouxExpansion_zero_right A₀ B₀ N n m).symm⟩
    obtain ⟨q, hq, hkq, _⟩ := exists_kInv_eq_zero_le_of_expansionN L_base s A₀ hLbase hA₀s hsolN
      (fun i hi ↦ Or.inr (hk_base_lt i hi))
    have hqs : q = s := by
      by_contra hne; have hbad := hk_all (r + q) (by omega) 0 0
      rw [← laplaceSeriesNeg_add] at hbad; exact hbad (hkq 0 0)
    rwa [← hqs]
  have hkT_r : ∀ i < r, ∀ n m, (laplaceSeriesNeg L_r i).kTilde n m ≠ 0 := fun i hi n m ↦ by
    have hnd := hnd_neg i (by omega); rw [kTilde_eq_mul_kInv _ (hnd.1 (n - 1) m) (hnd.2 n m)]
    exact mul_ne_zero (mul_ne_zero (hnd.1 (n - 1) m) (hnd.2 n m)) (hk_all i (by omega) n m)
  have hh_base_r : ∀ n m, (laplaceSeriesPos L_base r).hInv n m = 0 := fun n m ↦ by
    obtain ⟨ωr, hωr, hr_eq⟩ := laplaceSeriesPos_laplaceSeriesNeg_gauge L_r r hkT_r r le_rfl
    rw [hr_eq, Nat.sub_self, laplaceSeriesNeg_zero, gaugeTransform_hInv _ hωr, hhLr]
  have hh_base_lt : ∀ j < r, ∀ n m, (laplaceSeriesPos L_base j).hInv n m ≠ 0 := fun j hj n m ↦ by
    obtain ⟨ωj, hωj, hj_eq⟩ := laplaceSeriesPos_laplaceSeriesNeg_gauge L_r r hkT_r j hj.le
    rw [hj_eq, gaugeTransform_hInv _ hωj, show r - j = (r - j - 1) + 1 by omega,
      laplaceSeriesNeg_succ]
    have hnd := hnd_neg (r - j - 1) (by omega)
    rw [laplaceBackward_hInv _ (hnd.1 (n - 1) m) (hnd.2 n m) (hkT_r _ (by omega) n m)
      (hkT_r _ (by omega) n (m + 1))]
    exact hk_all (r - j - 1) (by omega) n m
  refine ⟨L₀, gaugeTransform_isNonDegenerate hLbase hu, fun n m ↦ ?_, fun j hj n m ↦ ?_,
    fun n m ↦ ?_, fun i hi n m ↦ ?_, fun ψ ↦ ?_⟩
  · rw [laplaceSeriesPos_gaugeTransform L_base hu r, gaugeTransform_hInv _ (fun _ _ ↦ hu _ _),
      hh_base_r]
  · rw [laplaceSeriesPos_gaugeTransform L_base hu j, gaugeTransform_hInv _ (fun _ _ ↦ hu _ _)]
    exact hh_base_lt j hj n m
  · rw [laplaceSeriesNeg_gaugeTransform L_base hu s, gaugeTransform_kInv _ (fun _ _ ↦ hu _ _),
      hk_base_s]
  · rw [laplaceSeriesNeg_gaugeTransform L_base hu i, gaugeTransform_kInv _ (fun _ _ ↦ hu _ _)]
    exact hk_base_lt i hi n m
  · rw [L_base.gaugeTransform_isSolution_iff hu ψ, hgen_base]; constructor
    · rintro ⟨N, M, h⟩; refine ⟨N, M, ?_⟩; ext n m
      have hnm := congr_fun (congr_fun h n) m
      rw [heq_sol N M, discreteDarbouxSol_apply] at hnm
      rw [discreteDarbouxSol_apply]; dsimp only [u] at hnm
      field_simp [hω n m, hω_t n m] at hnm ⊢; linarith
    · rintro ⟨N, M, rfl⟩; refine ⟨N, M, ?_⟩; rw [heq_sol N M]; ext n m
      simp only [discreteDarbouxSol_apply, u]; field_simp [hω n m]

/-- Intended-domain non-vacuity instantiation of `theorem5_converse` at `(r, s) = (1, 0)` with
`\nu = (1, 2^n)`, `\mu = (1, -3^m)`, `\omega = 1`, yielding a strictly non-degenerate operator `L₀`
with `L₀.kInv = 0`, `L₀.hInv \ne 0`, and `(laplaceSeriesPos L₀ 1).hInv = 0`. -/
theorem theorem5_converse_nonvacuity_example :
    let ν : Fin 2 → ℤ → ℝ := fun i n ↦ if i = 0 then 1 else (2 : ℝ) ^ n
    let μ : Fin 2 → ℤ → ℝ := fun i m ↦ if i = 0 then 1 else -((3 : ℝ) ^ m)
    ∃ L₀ : DiscreteHyperbolicOp,
      L₀.IsStrictlyNonDegenerate ∧
      (∀ n m, (laplaceSeriesPos L₀ 1).hInv n m = 0) ∧
      (∀ n m, L₀.hInv n m ≠ 0) ∧
      (∀ n m, L₀.kInv n m = 0) ∧
      (∀ ψ : ℤ → ℤ → ℝ, L₀.IsSolution ψ ↔
        ∃ N M : ℤ → ℝ, ψ = discreteDarbouxSol 1 0 (fun _ _ ↦ 1) ν μ N M) := by
  let ν : Fin 2 → ℤ → ℝ := fun i n ↦ if i = 0 then 1 else (2 : ℝ) ^ n
  let μ : Fin 2 → ℤ → ℝ := fun i m ↦ if i = 0 then 1 else -((3 : ℝ) ^ m)
  have hΔ : ∀ n : ℤ, discreteCasoratianDet 2 ν n ≠ 0 := fun n ↦ by
    rw [discreteCasoratianDet_apply, Matrix.det_fin_two]
    simp only [discreteCasoratian_apply, Fin.val_zero, Int.ofNat_zero, add_zero, Fin.val_one,
      Int.ofNat_one, ν, ↓reduceIte, one_ne_zero]
    rw [zpow_add₀ (by norm_num) n 1, zpow_one]
    have h2 : (2 : ℝ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
    have hdet : 1 * ((2 : ℝ) ^ n * 2) - 1 * (2 : ℝ) ^ n = (2 : ℝ) ^ n := by ring
    rwa [hdet]
  have hα_val : ∀ n m : ℤ, cramerAlpha ν μ n m = 1 + (3 : ℝ) ^ m * (2 : ℝ) ^ (-(n + 1)) :=
    fun n m ↦ by
      rw [cramerAlpha_apply]
      let A' : Fin 2 → ℝ := fun j ↦
        if j = 0 then -2 - (3 : ℝ) ^ m * (2 : ℝ) ^ (-(n + 1))
        else 1 + (3 : ℝ) ^ m * (2 : ℝ) ^ (-(n + 1))
      have hsol : ∀ i : Fin 2, -(∑ j : Fin 2, A' j * ν i (n + 1 + (j.val : ℤ))) = μ i m :=
        fun i ↦ Fin.cases
          (by simp only [Fin.sum_univ_two, A', ν, μ]; norm_num)
          (fun i' ↦ by
            obtain rfl : i' = 0 := Fin.eq_zero i'
            simp only [Fin.sum_univ_two, Fin.val_zero, Int.ofNat_zero, add_zero, Fin.val_one,
              Int.ofNat_one, Fin.succ_zero_eq_one, A', ν, μ, ↓reduceIte, one_ne_zero]
            rw [show n + 1 + 1 = n + 1 + (1 : ℤ) by ring, zpow_add₀ (by norm_num) (n + 1) 1,
              zpow_one, show -((-2 - (3 : ℝ) ^ m * (2 : ℝ) ^ (-(n + 1))) * (2 : ℝ) ^ (n + 1) +
                (1 + (3 : ℝ) ^ m * (2 : ℝ) ^ (-(n + 1))) * ((2 : ℝ) ^ (n + 1) * 2)) =
                -((3 : ℝ) ^ m * ((2 : ℝ) ^ (-(n + 1)) * (2 : ℝ) ^ (n + 1))) by ring,
              ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]) i
      exact (cramerCoeffA_unique ν μ (hΔ (n + 1)) A' hsol (Fin.last 1)).symm
  have hα : ∀ n m : ℤ, cramerAlpha ν μ n m ≠ 0 := fun n m ↦ by
    have : 0 < cramerAlpha ν μ n m := by rw [hα_val n m]; positivity
    exact ne_of_gt this
  have hk_all : ∀ i < 1 + 0, ∀ n m, (laplaceSeriesNeg (cramerDiffOp ν μ) i).kInv n m ≠ 0 :=
    fun i hi n m ↦ by
      obtain rfl : i = 0 := by omega
      rw [laplaceSeriesNeg_zero]
      have ha : (cramerDiffOp ν μ).a (n - 1) m ≠ 0 :=
        neg_ne_zero.mpr (div_ne_zero (hα (n - 1) (m + 1)) (hα (n - 1) m))
      have hb : (cramerDiffOp ν μ).b n m ≠ 0 := by rw [cramerDiffOp_b]; norm_num
      rw [ne_eq, (cramerDiffOp ν μ).kInv_eq_zero_iff_kTilde_eq_zero ha hb, kTilde_apply]
      simp only [cramerDiffOp_a, cramerDiffOp_b, cramerDiffOp_c, hα_val n (m + 1), hα_val n m,
        hα_val (n - 1) (m + 1), hα_val (n - 1) m, sub_add_cancel]
      set u := (3 : ℝ) ^ m * (2 : ℝ) ^ (-(n + 1)); have hu : 0 < u := by positivity
      have h3 : (3 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(n + 1)) = 3 * u := by
        rw [zpow_add₀ (by norm_num), zpow_one]; dsimp only [u]; ring
      have h2 : (3 : ℝ) ^ m * (2 : ℝ) ^ (-n) = 2 * u := by
        rw [show -n = -(n + 1) + 1 by ring, zpow_add₀ (by norm_num), zpow_one]; dsimp only [u]; ring
      have h6 : (3 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-n) = 6 * u := by
        rw [zpow_add₀ (by norm_num), zpow_one, show -n = -(n + 1) + 1 by ring,
          zpow_add₀ (by norm_num), zpow_one]; dsimp only [u]; ring
      rw [h3, h2, h6]; have hd1 : 1 + u ≠ 0 := by linarith
      have hd2 : 1 + 2 * u ≠ 0 := by linarith
      have hid : (1 + 3 * u) / (1 + u) - -((1 + 6 * u) / (1 + 2 * u)) * -1 =
          -(2 * u) / ((1 + u) * (1 + 2 * u)) := by field_simp; ring
      rw [hid]; exact div_ne_zero (by linarith) (mul_ne_zero hd1 hd2)
  obtain ⟨L₀, hnd, hh1, hh0, hk0, _, hgen⟩ :=
    theorem5_converse 1 0 (fun _ _ ↦ 1) ν μ (fun _ _ ↦ one_ne_zero) hΔ hα hk_all
  refine ⟨L₀, ⟨hnd, fun n m ↦ ?_⟩, hh1, fun n m ↦ hh0 0 Nat.zero_lt_one n m, hk0, hgen⟩
  have hkt := (L₀.kInv_eq_zero_iff_kTilde_eq_zero (hnd.1 (n - 1) m) (hnd.2 n m)).mp (hk0 n m)
  rw [kTilde_apply] at hkt; rw [show L₀.c n m = L₀.a (n - 1) m * L₀.b n m by linarith]
  exact mul_ne_zero (hnd.1 (n - 1) m) (hnd.2 n m)

/-! ## 3. Proposition 7 (`\label{app}`, lines 778–806) and Errata Counterexample -/

/-- **Proposition 7 (sharp coefficient recovery, `\ref{app}`, lines 778–806)**: If `L₀` admits
the discrete Darboux expansion `discreteDarbouxExpansion A B N M` as solutions for all `N, M`, then
its coefficients `(a, b, c)` are uniquely recovered from `(A, B)` (with the corrected minus sign on
`c_{n,m}` derived in line 806). -/
theorem discreteCoeffRecovery (L₀ : DiscreteHyperbolicOp) (r s : ℕ)
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ)
    (hsol : ∀ N M : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansion A B N M))
    {n m : ℤ} (hA : A (Fin.last s) (n + 1) m ≠ 0) (hB : B (Fin.last r) n (m + 1) ≠ 0)
    (hAsum : ∑ i : Fin (s + 1), A i n m ≠ 0) :
    L₀.a n m = -(A (Fin.last s) (n + 1) (m + 1) / A (Fin.last s) (n + 1) m) ∧
    L₀.b n m = -(B (Fin.last r) (n + 1) (m + 1) / B (Fin.last r) n (m + 1)) ∧
    L₀.c n m =
      -((∑ i : Fin (s + 1), A i (n + 1) (m + 1)) +
          L₀.a n m * (∑ i : Fin (s + 1), A i (n + 1) m) +
          L₀.b n m * (∑ i : Fin (s + 1), A i n (m + 1))) /
        (∑ i : Fin (s + 1), A i n m) := by
  have ha_ev := hsol (fun z ↦ if z = n + 1 + ((Fin.last s).val : ℤ) then 1 else 0) 0 n m
  simp only [eval_apply, discreteDarbouxExpansion_zero_right, discreteDarbouxExpansionN_apply]
    at ha_ev
  rw [sum_shift_eq_single, sum_shift_eq_single,
    sum_shift_eq_zero _ _ _ (fun i ↦ by simp [Fin.val_last]; have := i.isLt; omega),
    sum_shift_eq_zero _ _ _ (fun i ↦ by simp [Fin.val_last]; have := i.isLt; omega)] at ha_ev
  have hb_ev := hsol 0 (fun w ↦ if w = m + 1 + ((Fin.last r).val : ℤ) then 1 else 0) n m
  simp only [eval_apply, discreteDarbouxExpansion_zero_left, discreteDarbouxExpansionM_apply]
    at hb_ev
  rw [sum_shift_eq_single, sum_shift_eq_single,
    sum_shift_eq_zero _ _ _ (fun j ↦ by simp [Fin.val_last]; have := j.isLt; omega),
    sum_shift_eq_zero _ _ _ (fun j ↦ by simp [Fin.val_last]; have := j.isLt; omega)] at hb_ev
  have hc_ev := hsol (fun _ ↦ 1) 0 n m
  simp only [eval_apply, discreteDarbouxExpansion_zero_right, discreteDarbouxExpansionN_apply,
    mul_one] at hc_ev
  refine ⟨by field_simp [hA]; linarith, by field_simp [hB]; linarith, ?_⟩
  field_simp [hAsum]; linarith

/-- **Proposition 7 (Darboux determinant version, `\ref{app}`)**: Coefficient recovery applied
directly to `discreteDarbouxCoeffA` and `discreteDarbouxCoeffB` of `discreteDarbouxSol`. -/
theorem discreteCoeffRecovery_darbouxSol (L₀ : DiscreteHyperbolicOp) (r s : ℕ)
    (ω : ℤ → ℤ → ℝ) (ν μ : Fin (r + s + 1) → ℤ → ℝ)
    (hsol : ∀ N M : ℤ → ℝ, L₀.IsSolution (discreteDarbouxSol r s ω ν μ N M))
    {n m : ℤ}
    (hA : discreteDarbouxCoeffA r s ω ν μ (Fin.last s) (n + 1) m ≠ 0)
    (hB : discreteDarbouxCoeffB r s ω ν μ (Fin.last r) n (m + 1) ≠ 0)
    (hAsum : ∑ i : Fin (s + 1), discreteDarbouxCoeffA r s ω ν μ i n m ≠ 0) :
    L₀.a n m =
      -(discreteDarbouxCoeffA r s ω ν μ (Fin.last s) (n + 1) (m + 1) /
        discreteDarbouxCoeffA r s ω ν μ (Fin.last s) (n + 1) m) ∧
    L₀.b n m =
      -(discreteDarbouxCoeffB r s ω ν μ (Fin.last r) (n + 1) (m + 1) /
        discreteDarbouxCoeffB r s ω ν μ (Fin.last r) n (m + 1)) ∧
    L₀.c n m =
      -((∑ i : Fin (s + 1), discreteDarbouxCoeffA r s ω ν μ i (n + 1) (m + 1)) +
          L₀.a n m * (∑ i : Fin (s + 1), discreteDarbouxCoeffA r s ω ν μ i (n + 1) m) +
          L₀.b n m * (∑ i : Fin (s + 1), discreteDarbouxCoeffA r s ω ν μ i n (m + 1))) /
        (∑ i : Fin (s + 1), discreteDarbouxCoeffA r s ω ν μ i n m) :=
  discreteCoeffRecovery L₀ r s (discreteDarbouxCoeffA r s ω ν μ)
    (discreteDarbouxCoeffB r s ω ν μ) (fun N M ↦ by
      have h := hsol N M
      have heq : discreteDarbouxExpansion (discreteDarbouxCoeffA r s ω ν μ)
          (discreteDarbouxCoeffB r s ω ν μ) N M = discreteDarbouxSol r s ω ν μ N M := by
        ext n' m'; exact (discreteDarbouxSol_eq_expansion r s ω ν μ N M n' m').symm
      rwa [heq]) hA hB hAsum

/-- Counterexample to the printed positive sign on `c_{n,m}` in Eq. `(\ref{app})` (line 784) on a
genuine strictly non-degenerate `r = s = 0` Darboux operator with `A_{0,n,m} = m^2 + 1` and
`B_{0,n,m} = -(n^2 + 1)`: the printed positive sign gives `L_printed.eval \psi_0 0 0 = -8 \ne 0`,
whereas the corrected minus sign recovers `L₀` annihilating all `\psi_0 = A N + B M`. -/
theorem proposition7_printed_sign_counterexample :
    let A : Fin 1 → ℤ → ℤ → ℝ := fun _ _ m ↦ (m : ℝ) ^ 2 + 1
    let B : Fin 1 → ℤ → ℤ → ℝ := fun _ n _ ↦ -((n : ℝ) ^ 2 + 1)
    let a : ℤ → ℤ → ℝ := fun n m ↦ -(A 0 (n + 1) (m + 1) / A 0 (n + 1) m)
    let b : ℤ → ℤ → ℝ := fun n m ↦ -(B 0 (n + 1) (m + 1) / B 0 n (m + 1))
    let num : ℤ → ℤ → ℝ := fun n m ↦
      A 0 (n + 1) (m + 1) + a n m * A 0 (n + 1) m + b n m * A 0 n (m + 1)
    let L_corr : DiscreteHyperbolicOp :=
      { a := a, b := b, c := fun n m ↦ -(num n m / A 0 n m) }
    let L_print : DiscreteHyperbolicOp :=
      { a := a, b := b, c := fun n m ↦ num n m / A 0 n m }
    L_corr.IsStrictlyNonDegenerate ∧
    (∀ n m, L_corr.hInv n m = 0) ∧
    (∀ n m, L_corr.kInv n m = 0) ∧
    (∀ N M : ℤ → ℝ, L_corr.IsSolution (discreteDarbouxExpansion A B N M)) ∧
    L_print.eval (discreteDarbouxExpansion A B (fun _ ↦ 1) 0) 0 0 = -8 ∧
    ¬ L_print.IsSolution (discreteDarbouxExpansion A B (fun _ ↦ 1) 0) := by
  let A : Fin 1 → ℤ → ℤ → ℝ := fun _ _ m ↦ (m : ℝ) ^ 2 + 1
  let B : Fin 1 → ℤ → ℤ → ℝ := fun _ n _ ↦ -((n : ℝ) ^ 2 + 1)
  let a : ℤ → ℤ → ℝ := fun n m ↦ -(A 0 (n + 1) (m + 1) / A 0 (n + 1) m)
  let b : ℤ → ℤ → ℝ := fun n m ↦ -(B 0 (n + 1) (m + 1) / B 0 n (m + 1))
  let num : ℤ → ℤ → ℝ := fun n m ↦
    A 0 (n + 1) (m + 1) + a n m * A 0 (n + 1) m + b n m * A 0 n (m + 1)
  let L_corr : DiscreteHyperbolicOp := { a := a, b := b, c := fun n m ↦ -(num n m / A 0 n m) }
  let L_print : DiscreteHyperbolicOp := { a := a, b := b, c := fun n m ↦ num n m / A 0 n m }
  have hpos : ∀ k : ℤ, ((k : ℝ) ^ 2 + 1) ≠ 0 := fun _ ↦ by positivity
  have hAp : ∀ n m : ℤ, 0 < A 0 n m := fun _ m ↦ by dsimp only [A]; positivity
  have hBn : ∀ n m : ℤ, B 0 n m < 0 := fun n _ ↦ by dsimp only [B]; linarith [sq_nonneg (n : ℝ)]
  have hc_eq : ∀ n m, L_corr.c n m =
      (((m : ℝ) + 1) ^ 2 + 1) * (((n : ℝ) + 1) ^ 2 + 1) /
        (((m : ℝ) ^ 2 + 1) * ((n : ℝ) ^ 2 + 1)) := fun n m ↦ by
    dsimp only [L_corr, num, a, b, A, B]; push_cast; field_simp [hpos m, hpos n]; ring
  refine ⟨⟨⟨fun n m ↦ neg_ne_zero.mpr (div_ne_zero (hAp (n + 1) (m + 1)).ne' (hAp (n + 1) m).ne'),
      fun n m ↦ neg_ne_zero.mpr (div_ne_zero (hBn (n + 1) (m + 1)).ne (hBn n (m + 1)).ne)⟩,
      fun n m ↦ by rw [hc_eq n m]; positivity⟩,
    fun n m ↦ by
      rw [hInv_apply, hc_eq n m]; dsimp only [L_corr, a, b, A, B]; push_cast
      field_simp [hpos m, hpos n, hpos (m - 1)]; ring,
    fun n m ↦ by
      rw [kInv_apply, hc_eq n m]; dsimp only [L_corr, a, b, A, B]; push_cast
      field_simp [hpos m, hpos n, hpos (n - 1)]; ring,
    fun N M n m ↦ by
      rw [eval_apply, hc_eq n m]
      simp only [discreteDarbouxExpansion_apply, sum_fin_zero_add_one, Fin.val_zero,
        Int.ofNat_zero, add_zero]
      push_cast; field_simp [hpos m, hpos n]; ring,
    by simp only [eval_apply, discreteDarbouxExpansion_apply]; norm_num,
    fun hbad ↦ by
      have h00 := hbad 0 0; simp only [eval_apply, discreteDarbouxExpansion_apply] at h00
      norm_num at h00⟩

end Papers.arxiv_2506_18603
end
