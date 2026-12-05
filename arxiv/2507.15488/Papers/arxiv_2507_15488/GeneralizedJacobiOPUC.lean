module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Orive, Joaquín Sánchez-Lara,
   Daniel Seco, "Optimal polynomial approximants and orthogonal polynomials on the unit circle.
   An electrostatic approach", arXiv:2507.15488, https://arxiv.org/abs/2507.15488. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15488.GeneralizedJacobiPartner

import Mathlib.Algebra.Polynomial.Splits

/-!
# Electrostatic Equilibrium for Generalized Jacobi OPUC and OPA

Formalizes Theorem 4.1 (`\label{thm:gralized}`, `\eqref{equilJgral}`) of *Optimal polynomial
approximants and orthogonal polynomials on the unit circle. An electrostatic approach*
(`arXiv:2507.15488`), proving electrostatic equilibrium for both the monic OPUC `φ_n` and the
reversed optimal polynomial approximants `p_n` associated with generalized Jacobi weights on the
unit circle, together with explicit non-vacuity (`m = 1, n = 1`) and sharpness
(`w(z) = |1 - z^2|^2`) witnesses.

## Main declarations

* `Papers.«arxiv-2507.15488».polyRootsTuple`,
  `Papers.«arxiv-2507.15488».thm_gralized`,
  `Papers.«arxiv-2507.15488».roots_circleStar_eq`,
  `Papers.«arxiv-2507.15488».opaPoly_genJacobiMeasure_split`,
  `Papers.«arxiv-2507.15488».thm_gralized_opa`,
  `Papers.«arxiv-2507.15488».thm_gralized_nonvacuous_m1_n1`,
  `Papers.«arxiv-2507.15488».thm_gralized_sharpness_zero_root`

## Formalization notes

Theorem 4.1 (`\label{thm:gralized}`) in `arXiv:2507.15488` omits explicit non-vanishing
hypotheses `z_k ≠ 0` and `S_n(z_k) ≠ 0` on the simple roots `z_k` of `φ_n` (for
`w(z) = |1 - z^2|^2` and odd `n`, `φ_n(0) = 0`, as witnessed by `thm_gralized_sharpness_zero_root`);
both hypotheses are stated explicitly in `thm_gralized` and `thm_gralized_opa`.
-/

namespace Papers.arxiv_2507_15488

open Polynomial MeasureTheory Filter
open scoped Topology

public section

noncomputable section

/-! ### Section 4: Theorem 4.1 (`\label{thm:gralized}`), Reversed Equilibrium & Witnesses -/

/-- Canonical tuple listing the roots of a complex polynomial `P` with multiplicities. -/
def polyRootsTuple (P : ℂ[X]) : Fin P.roots.card → ℂ :=
  fun r ↦ P.roots.toList.get ⟨r.1, by simp⟩

/-- Definitional unfolding of `polyRootsTuple`. -/
theorem polyRootsTuple_def (P : ℂ[X]) (r : Fin P.roots.card) :
    polyRootsTuple P r = P.roots.toList.get ⟨r.1, by simp⟩ :=
  (rfl)

private lemma poly_eq_C_leadingCoeff_mul_prod_rootsTuple (P : ℂ[X]) :
    P = C P.leadingCoeff * ∏ r : Fin P.roots.card, (X - C (polyRootsTuple P r)) := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  congr 1
  have h1 : (P.roots.map (X - C ·)).prod = (P.roots.toList.map (X - C ·)).prod := by
    conv_lhs => rw [← Multiset.coe_toList P.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  rw [h1, ← Fin.prod_univ_fun_getElem]
  refine Finset.prod_equiv (finCongr (by simp : P.roots.toList.length = P.roots.card))
    (fun _ ↦ by simp) fun i _ ↦ ?_
  simp [polyRootsTuple_def]

private lemma card_roots_eq_natDegree (P : ℂ[X]) : P.roots.card = P.natDegree :=
  (IsAlgClosed.splits P).natDegree_eq_card_roots.symm

/-- Theorem 4.1 (`\label{thm:gralized}`, part 1, `\eqref{equilJgral}`): if the monic OPUC `φ_n`
for `genJacobiMeasure a α` (`0 < m`, `a` injective, `α_j > -1/2`) has simple nonzero roots
`z_1, ..., z_n` avoiding the roots of `S_n`, then `{z_k}` is in Stieltjes electrostatic
equilibrium under charge `(-n - ∑ α_j + 1) / 2` at `0`, repellents `α_j + 1/2` at `a_j`, and
at most `m - 1` attractors `-1/2` at the roots of `S_n` (counting multiplicities). -/
theorem thm_gralized {m : ℕ} (_hm : 0 < m) {a : Fin m → Circle} (ha : Function.Injective a)
    {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) {n : ℕ} {z : Fin n → ℂ}
    (hz : Function.Injective z) (hz0 : ∀ k : Fin n, z k ≠ 0)
    (hφ : opucPhi (genJacobiMeasure a α) n = ∏ j : Fin n, (X - C (z j)))
    (hS_ne : ∀ k : Fin n, (electrostaticPartnerPoly a α n).eval (z k) ≠ 0) :
    let S_n := electrostaticPartnerPoly a α n
    S_n.roots.card ≤ m - 1 ∧
      IsElectrostaticEquilibrium z
        (Fin.append (Fin.cons (0 : ℂ) fun j : Fin m ↦ (a j : ℂ)) (polyRootsTuple S_n))
        (Fin.append
          (Fin.cons ((-(n : ℝ) - ∑ j : Fin m, α j + 1) / 2) fun j : Fin m ↦ α j + 1 / 2)
          fun _ : Fin S_n.roots.card ↦ -(1 / 2 : ℝ)) := by
  have : IsFiniteMeasure (genJacobiMeasure a α) := isFiniteMeasure_genJacobiMeasure ha hα
  have hsupp := infinite_support_genJacobiMeasure ha hα
  let S_n := electrostaticPartnerPoly a α n
  have hcard : S_n.roots.card ≤ m - 1 := by
    rw [card_roots_eq_natDegree]; exact natDegree_electrostaticPartnerPoly_le ha hα n
  refine ⟨hcard, ?_⟩
  rw [isElectrostaticEquilibrium_def]
  refine ⟨hz, fun k i ↦ ?_, fun k ↦ ?_⟩
  · have hzk_lt : ‖z k‖ < 1 := opucPhi_eval_root_norm_lt_one hsupp n
      (by rw [hφ, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp))
    refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) i
    · rw [Fin.append_left]
      refine Fin.cases (hz0 k) (fun j h ↦ ?_) l
      rw [Fin.cons_succ] at h
      rw [h, Circle.norm_coe] at hzk_lt; exact lt_irrefl 1 hzk_lt
    · rw [Fin.append_right]
      intro h
      have hr : polyRootsTuple S_n r ∈ S_n.roots := by
        rw [polyRootsTuple_def, ← Multiset.mem_toList]; exact List.get_mem _ _
      exact hS_ne k (h ▸ (isRoot_of_mem_roots hr))
  · have hzk_lt : ‖z k‖ < 1 := opucPhi_eval_root_norm_lt_one hsupp n
      (by rw [hφ, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp))
    have hza : ∀ j : Fin m, z k ≠ (a j : ℂ) := fun j h ↦ by
      rw [h, Circle.norm_coe] at hzk_lt; exact lt_irrefl 1 hzk_lt
    have hS0 : S_n ≠ 0 := fun h0 ↦ hS_ne k (by simp [S_n, h0])
    have hφ1 : opucPhi (genJacobiMeasure a α) n = C (1 : ℂ) * ∏ j : Fin n, (X - C (z j)) := by
      rw [map_one, one_mul]; exact hφ
    obtain ⟨C_n, hode⟩ := partner_ode ha hα hz hφ
    have hbal := electrostatic_of_partner_ode one_ne_zero hz hφ1 hode k
      (semiClassicalA_eval_ne_zero a (hz0 k) hza) (hS_ne k)
    have hS_split := poly_eq_C_leadingCoeff_mul_prod_rootsTuple S_n
    have hS_log : S_n.derivative.eval (z k) / S_n.eval (z k) =
        ∑ r : Fin S_n.roots.card, (z k - polyRootsTuple S_n r)⁻¹ :=
      eval_derivative_div_eval_split_poly (leadingCoeff_ne_zero.mpr hS0) hS_split fun r h ↦
        hS_ne k (h ▸ isRoot_of_mem_roots (by
          rw [polyRootsTuple_def, ← Multiset.mem_toList]; exact List.get_mem _ _))
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      sub_zero]
    rw [← semiClassical_add_deriv_B_div a α n (hz0 k) hza]
    have hS_term : (∑ r : Fin S_n.roots.card,
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) / (z k - polyRootsTuple S_n r)) =
        -(S_n.derivative.eval (z k) / (2 * S_n.eval (z k))) := by
      have h2S : S_n.derivative.eval (z k) / (2 * S_n.eval (z k)) =
          (1 / 2 : ℂ) * (S_n.derivative.eval (z k) / S_n.eval (z k)) := by
        field_simp [hS_ne k]
      rw [h2S, hS_log, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
    rw [hS_term]
    linear_combination hbal

/-- Root-reversal factorization of `circleStar M P` for any nonzero `P : ℂ[X]` of degree `≤ M`. -/
theorem roots_circleStar_eq {P : ℂ[X]} (hP : P ≠ 0) {M : ℕ} (hM : P.natDegree ≤ M) :
    (circleStar M P).roots =
      Multiset.replicate (M - P.natDegree) (0 : ℂ) +
        (P.roots.filter (· ≠ 0)).map starPoint := by
  let z0 := P.roots.filter (· = 0); let znz := P.roots.filter (· ≠ 0)
  have hroots : P.roots = z0 + znz := (Multiset.filter_add_not (· = 0) P.roots).symm
  have hdeg : P.natDegree = z0.card + znz.card := by
    rw [← card_roots_eq_natDegree P, hroots, Multiset.card_add]
  have hz0_eq : z0 = Multiset.replicate z0.card (0 : ℂ) :=
    Multiset.eq_replicate_card.mpr fun x hx ↦ (Multiset.mem_filter.mp hx).2
  have hP_split : P = X ^ z0.card * (C P.leadingCoeff * (znz.map (X - C ·)).prod) := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots, hroots, Multiset.map_add,
      Multiset.prod_add, hz0_eq]
    simp only [Multiset.map_replicate, map_zero, sub_zero, Multiset.prod_replicate]
    ring
  let Q : ℂ[X] := C P.leadingCoeff * (znz.map (X - C ·)).prod
  have hQ_deg : Q.degree ≤ (znz.card : WithBot ℕ) := by
    rw [show Q = C P.leadingCoeff * (znz.map (X - C ·)).prod from rfl,
      degree_C_mul (leadingCoeff_ne_zero.mpr hP)]
    exact (degree_multiset_prod_le _).trans (by
      have : ((znz.map (X - C ·)).map degree).sum = (znz.card : WithBot ℕ) := by
        simp [degree_X_sub_C]
      exact this.le)
  have hQ_tuple : Q = C P.leadingCoeff * ∏ i : Fin znz.card,
      (X - C (znz.toList.get ⟨i.1, by simp⟩)) := by
    dsimp [Q]; congr 1
    have h1 : (znz.map (X - C ·)).prod = (znz.toList.map (X - C ·)).prod := by
      conv_lhs => rw [← Multiset.coe_toList znz]
      rw [Multiset.map_coe, Multiset.prod_coe]
    rw [h1, ← Fin.prod_univ_fun_getElem]
    exact Finset.prod_equiv (finCongr (by simp : znz.toList.length = znz.card))
      (fun _ ↦ by simp) fun _ _ ↦ rfl
  have hQ_nz : ∀ i : Fin znz.card, znz.toList.get ⟨i.1, by simp⟩ ≠ 0 := fun i ↦ by
    have hm : znz.toList.get ⟨i.1, by simp⟩ ∈ znz :=
      Multiset.mem_toList.mp (List.get_mem znz.toList ⟨i.1, by simp⟩)
    exact (Multiset.mem_filter.mp hm).2
  have hshift_X : ∀ (k d : ℕ) (R : ℂ[X]), circleStar (d + k) (X ^ k * R) = circleStar d R := by
    intro k; induction k with
    | zero => intro d R; simp
    | succ k ih =>
      intro d R
      rw [← add_assoc, pow_succ', mul_assoc, circleStar_succ_X_mul, ih]
  have hshift_up : ∀ (k d : ℕ) (R : ℂ[X]), R.degree ≤ (d : WithBot ℕ) →
      circleStar (d + k) R = X ^ k * circleStar d R := by
    intro k; induction k with
    | zero => intro d R _; simp
    | succ k ih =>
      intro d R hR
      have hd : R.degree ≤ ((d + k : ℕ) : WithBot ℕ) :=
        hR.trans (WithBot.coe_le_coe.mpr (Nat.le_add_right d k))
      rw [← add_assoc, circleStar_succ_of_degree_le hd, ih d R hR, pow_succ', mul_assoc]
  have hstar_P : circleStar M P = X ^ (M - P.natDegree) * circleStar znz.card Q := by
    have hM_eq : M = (M - P.natDegree + znz.card) + z0.card := by omega
    conv_lhs => rw [hP_split, hM_eq]
    rw [hshift_X, add_comm (M - P.natDegree) znz.card,
      hshift_up (M - P.natDegree) znz.card Q hQ_deg]
  have hstar_Q := circleStar_split_poly hQ_nz hQ_tuple
  have hc_ne : starRingEnd ℂ P.leadingCoeff *
      ∏ i : Fin znz.card, (-starRingEnd ℂ (znz.toList.get ⟨i.1, by simp⟩)) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hP))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr (hQ_nz i)))
  have hprod_ne : (∏ i : Fin znz.card, (X - C (starPoint (znz.toList.get ⟨i.1, by simp⟩)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
  have hstar_Q_ne : circleStar znz.card Q ≠ 0 := by
    rw [hstar_Q]; exact mul_ne_zero (C_ne_zero.mpr hc_ne) hprod_ne
  rw [hstar_P, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hstar_Q_ne), roots_X_pow,
    hstar_Q, roots_C_mul _ hc_ne]
  congr 1
  · ext x; by_cases hx : x = 0 <;> simp [Multiset.count_replicate, hx, eq_comm]
  · have hprod_ms : (∏ i : Fin znz.card, (X - C (starPoint (znz.toList.get ⟨i.1, by simp⟩)))) =
        ((znz.map starPoint).map (X - C ·)).prod := by
      have h1 : ((znz.map starPoint).map (X - C ·)).prod =
          (znz.toList.map (fun w ↦ X - C (starPoint w))).prod := by
        conv_lhs => rw [← Multiset.coe_toList znz]
        rw [Multiset.map_coe, Multiset.map_coe, Multiset.prod_coe, List.map_map]; rfl
      rw [h1, ← Fin.prod_univ_fun_getElem]
      exact (Finset.prod_equiv (finCongr (by simp : znz.toList.length = znz.card))
        (fun _ ↦ by simp) fun _ _ ↦ rfl).symm
    rw [hprod_ms, roots_multiset_prod_X_sub_C]

/-- Splitting of `opaPoly (genJacobiMeasure a α) f0 n` over the reflected roots `starPoint (z k)`
when `φ_n` splits over nonzero roots `z k` and `f0 ≠ 0`. -/
theorem opaPoly_genJacobiMeasure_split {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j)
    {f0 : ℂ} (hf0 : f0 ≠ 0) {n : ℕ} {z : Fin n → ℂ} (hz0 : ∀ k : Fin n, z k ≠ 0)
    (hφ : opucPhi (genJacobiMeasure a α) n = ∏ j : Fin n, (X - C (z j))) :
    ∃ c : ℂ, c ≠ 0 ∧
      opaPoly (genJacobiMeasure a α) f0 n = C c * ∏ k : Fin n, (X - C (starPoint (z k))) := by
  have : IsFiniteMeasure (genJacobiMeasure a α) := isFiniteMeasure_genJacobiMeasure ha hα
  have hsupp := infinite_support_genJacobiMeasure ha hα
  have hφ1 : opucPhi (genJacobiMeasure a α) n = C (1 : ℂ) * ∏ j : Fin n, (X - C (z j)) := by
    rw [map_one, one_mul]; exact hφ
  have hstar := circleStar_split_poly hz0 hφ1
  refine ⟨(starRingEnd ℂ f0 / (opucNormSq (genJacobiMeasure a α) n : ℂ)) *
      (starRingEnd ℂ (1 : ℂ) * ∏ j : Fin n, (-starRingEnd ℂ (z j))), ?_, ?_⟩
  · refine mul_ne_zero (div_ne_zero ((_root_.map_ne_zero _).mpr hf0)
      (Complex.ofReal_ne_zero.mpr (opucNormSq_pos hsupp n).ne'))
      (mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr (hz0 j))))
  · rw [opaPoly_def, opucPhiStar_def, hstar, ← mul_assoc, ← C_mul]

/-- Theorem 4.1 (`\label{thm:gralized}`, part 2): under the same simplicity and non-vanishing
hypotheses as `thm_gralized`, the roots `starPoint (z k)` of the OPA `opaPoly` are in
electrostatic equilibrium under charge `-(n + ∑ α_j) / 2` at `0`, repellents `α_j + 1/2` at
`a_j`, and `m - 1` attractors `-1/2` at the roots (counting multiplicities) of
`circleStar (m - 1) S_n`. -/
theorem thm_gralized_opa {m : ℕ} (hm : 0 < m) {a : Fin m → Circle} (ha : Function.Injective a)
    {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) {n : ℕ} {z : Fin n → ℂ}
    (hz : Function.Injective z) (hz0 : ∀ k : Fin n, z k ≠ 0)
    (hφ : opucPhi (genJacobiMeasure a α) n = ∏ j : Fin n, (X - C (z j)))
    (hS_ne : ∀ k : Fin n, (electrostaticPartnerPoly a α n).eval (z k) ≠ 0) :
    let S_star := circleStar (m - 1) (electrostaticPartnerPoly a α n)
    IsElectrostaticEquilibrium (fun k : Fin n ↦ starPoint (z k))
      (Fin.append (Fin.cons (0 : ℂ) fun j : Fin m ↦ (a j : ℂ)) (polyRootsTuple S_star))
      (Fin.append
        (Fin.cons (-((n : ℝ) + ∑ j : Fin m, α j) / 2) fun j : Fin m ↦ α j + 1 / 2)
        fun _ : Fin S_star.roots.card ↦ -(1 / 2 : ℝ)) := by
  let S_n := electrostaticPartnerPoly a α n
  let S_star := circleStar (m - 1) S_n
  obtain ⟨hcard, heq⟩ := thm_gralized hm ha hα hz hz0 hφ hS_ne
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [isElectrostaticEquilibrium_def]
    exact ⟨Function.injective_of_subsingleton _, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  · have hS0 : S_n ≠ 0 := fun h0 ↦ hS_ne ⟨0, Nat.pos_of_ne_zero hn0⟩ (by simp [S_n, h0])
    have hdeg_le : S_n.natDegree ≤ m - 1 := natDegree_electrostaticPartnerPoly_le ha hα n
    have hroots_star := roots_circleStar_eq hS0 hdeg_le
    have hstar_circle : ∀ j : Fin m, starPoint (a j : ℂ) = (a j : ℂ) := fun j ↦ by
      rw [starPoint_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]
    have hsum_tuple : ∀ (P : ℂ[X]) (f : ℂ → ℂ),
        ∑ r : Fin P.roots.card, f (polyRootsTuple P r) = (P.roots.map f).sum := fun P f ↦ by
      have h1 : (P.roots.map f).sum = (P.roots.toList.map f).sum := by
        conv_lhs => rw [← Multiset.coe_toList P.roots]
        rw [Multiset.map_coe, Multiset.sum_coe]
      rw [h1, ← Fin.sum_univ_fun_getElem]
      exact (Finset.sum_equiv (finCongr (by simp : P.roots.toList.length = P.roots.card))
        (fun _ ↦ by simp) fun _ _ ↦ rfl).symm
    rw [isElectrostaticEquilibrium_def] at heq ⊢
    rcases heq with ⟨hz_inj, hza_all, hbal⟩
    refine ⟨starPoint_injective.comp hz_inj, fun k i ↦ ?_, fun k ↦ ?_⟩
    · refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) i
      · rw [Fin.append_left]
        refine Fin.cases (starPoint_ne_zero (hz0 k)) (fun j h ↦ ?_) l
        rw [Fin.cons_succ, ← hstar_circle j] at h
        exact hza_all k (Fin.castAdd _ j.succ)
          (by simpa [Fin.append_left] using starPoint_injective h)
      · rw [Fin.append_right]
        intro h
        have hr : polyRootsTuple S_star r ∈ S_star.roots := by
          rw [polyRootsTuple_def, ← Multiset.mem_toList]; exact List.get_mem _ _
        rw [hroots_star, Multiset.mem_add] at hr
        rcases hr with h0 | hmap
        · exact starPoint_ne_zero (hz0 k) (h.trans (Multiset.eq_of_mem_replicate h0))
        · obtain ⟨w, hw, hw_eq⟩ := Multiset.mem_map.mp hmap
          exact hS_ne k (starPoint_injective (h.trans hw_eq.symm) ▸
            isRoot_of_mem_roots (Multiset.mem_filter.mp hw).1)
    · have hmaster := eqGen_master_identity hz_inj hz0 hza_all
        (Fin.append
          (Fin.cons ((-(n : ℝ) - ∑ j : Fin m, α j + 1) / 2) fun j : Fin m ↦ α j + 1 / 2)
          fun _ : Fin S_n.roots.card ↦ -(1 / 2 : ℝ)) k
      rw [hbal k, map_zero] at hmaster
      have hzero := (mul_eq_zero.mp hmaster.symm).resolve_left
        (neg_ne_zero.mpr (pow_ne_zero 2 (starPoint_ne_zero (hz0 k))))
      let pts := Fin.append (Fin.cons (0 : ℂ) fun j : Fin m ↦ (a j : ℂ)) (polyRootsTuple S_n)
      let chg := Fin.append
        (Fin.cons ((-(n : ℝ) - ∑ j : Fin m, α j + 1) / 2) fun j : Fin m ↦ α j + 1 / 2)
        fun _ : Fin S_n.roots.card ↦ -(1 / 2 : ℝ)
      have hfilt_sum :
          (∑ l ∈ Finset.univ.filter (fun l ↦ pts l ≠ 0),
            (chg l : ℂ) / (starPoint (z k) - starPoint (pts l))) =
          (∑ j : Fin m, ((α j + 1 / 2 : ℝ) : ℂ) / (starPoint (z k) - (a j : ℂ))) +
            ((S_n.roots.filter (· ≠ 0)).map fun w ↦
              ((-(1 / 2 : ℝ) : ℝ) : ℂ) / (starPoint (z k) - starPoint w)).sum := by
        rw [Finset.sum_filter, Fin.sum_univ_add, Fin.sum_univ_succ]
        simp only [pts, chg, Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ,
          ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ite_eq_left (Circle.coe_ne_zero _), hstar_circle j]
        · rw [hsum_tuple S_n fun w ↦ if w ≠ 0 then
              ((-(1 / 2 : ℝ) : ℝ) : ℂ) / (starPoint (z k) - starPoint w) else 0]
          have hms : ∀ (s : Multiset ℂ) (f : ℂ → ℂ),
              (s.map fun w ↦ if w ≠ 0 then f w else 0).sum = ((s.filter (· ≠ 0)).map f).sum := by
            intro s f
            induction s using Multiset.induction_on with
            | empty => simp
            | cons x s ih =>
              rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
              by_cases hx : x ≠ 0
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hx),
                  ite_eq_left_of_eq_true _ _ (eq_true hx),
                  Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons, ih]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
                  ite_eq_right_of_eq_false _ _ (eq_false hx), zero_add, zero_add, ih]
          exact hms S_n.roots _
      have hcharge_sum : (∑ l, (chg l : ℂ)) =
          (-(n : ℂ) + ∑ j : Fin m, (α j : ℂ) + 1 + (m : ℂ) - (S_n.natDegree : ℂ)) / 2 := by
        rw [Fin.sum_univ_add, Fin.sum_univ_succ]
        simp only [chg, Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          card_roots_eq_natDegree]
        push_cast
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      have hSstar_sum :
          (∑ r : Fin S_star.roots.card,
            ((-(1 / 2 : ℝ) : ℝ) : ℂ) / (starPoint (z k) - polyRootsTuple S_star r)) =
          (((m - 1 - S_n.natDegree : ℕ) : ℂ) * (-(1 / 2 : ℂ)) / starPoint (z k)) +
            ((S_n.roots.filter (· ≠ 0)).map fun w ↦
              ((-(1 / 2 : ℝ) : ℝ) : ℂ) / (starPoint (z k) - starPoint w)).sum := by
        rw [hsum_tuple S_star (fun w ↦ ((-(1 / 2 : ℝ) : ℝ) : ℂ) / (starPoint (z k) - w)),
          hroots_star, Multiset.map_add, Multiset.sum_add,
          Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, sub_zero,
          Multiset.map_map]
        congr 1; · push_cast; ring
      change (∑ j ∈ Finset.univ.erase k, (starPoint (z k) - starPoint (z j))⁻¹) +
        ((-(n : ℂ) + 1 - ∑ l, (chg l : ℂ)) / starPoint (z k)) +
        ∑ l ∈ Finset.univ.filter (fun l ↦ pts l ≠ 0),
          (chg l : ℂ) / (starPoint (z k) - starPoint (pts l)) = 0 at hzero
      rw [hfilt_sum, hcharge_sum] at hzero
      rw [Fin.sum_univ_add, Fin.sum_univ_succ]
      simp only [Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ, sub_zero]
      rw [hSstar_sum, Nat.cast_sub hdeg_le, Nat.cast_sub hm, Nat.cast_one]
      have hcoeff :
          ((-((n : ℝ) + ∑ j : Fin m, α j) / 2 : ℝ) : ℂ) / starPoint (z k) +
            ((m : ℂ) - 1 - (S_n.natDegree : ℂ)) * (-(1 / 2 : ℂ)) / starPoint (z k) =
          (-(n : ℂ) + 1 -
            (-(n : ℂ) + ∑ j : Fin m, (α j : ℂ) + 1 + (m : ℂ) - (S_n.natDegree : ℂ)) / 2) /
            starPoint (z k) := by
        push_cast; ring
      push_cast at hzero hcoeff ⊢
      linear_combination hzero + hcoeff

/-! ### Non-Vacuity and Sharpness Witnesses -/

private lemma circleAverage_three_zpow (c₀ c₁ c₂ : ℂ) (k₀ k₁ k₂ : ℤ) :
    Real.circleAverage (fun ζ : ℂ ↦ c₀ * ζ ^ k₀ + c₁ * ζ ^ k₁ + c₂ * ζ ^ k₂) 0 1 =
      (if k₀ = 0 then c₀ else 0) + (if k₁ = 0 then c₁ else 0) +
        (if k₂ = 0 then c₂ else 0) := by
  have hz : ∀ (c : ℂ) (k : ℤ),
      Real.circleAverage (fun ζ : ℂ ↦ c * ζ ^ k) 0 1 = if k = 0 then c else 0 := fun c k ↦ by
    have havg : Real.circleAverage (fun ζ : ℂ ↦ c * ζ ^ k) 0 1 =
        (2 * Real.pi * Complex.I)⁻¹ * (c * ∮ ζ in C(0, 1), (ζ - 0) ^ (k - 1)) := by
      rw [Real.circleAverage_def, Complex.real_smul, circleIntegral,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      set ζ := circleMap 0 1 θ
      have hζ : ζ ≠ 0 := by simp [ζ]
      simp only [deriv_circleMap, smul_eq_mul, sub_zero, zpow_sub_one₀ hζ]
      push_cast; field_simp [hpi, hζ, Complex.I_ne_zero]; ring
    rw [havg]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left rfl, show (0 : ℤ) - 1 = -1 by norm_num,
        show (∮ ζ in C(0, 1), (ζ - 0) ^ (-1 : ℤ)) = 2 * Real.pi * Complex.I by
          simpa [zpow_neg_one] using circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, Complex.I_ne_zero]
    · rw [ite_eq_right hk, circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 1,
        mul_zero, mul_zero]
  have hint : ∀ (c : ℂ) (k : ℤ), CircleIntegrable (fun ζ : ℂ ↦ c * ζ ^ k) 0 1 := fun c k ↦
    ContinuousOn.circleIntegrable zero_le_one (continuousOn_const.mul
      (continuousOn_id.zpow₀ k fun ζ hζ ↦ Or.inl (norm_ne_zero_iff.mp
        (by simp only [id_eq, mem_sphere_zero_iff_norm.mp hζ]; exact one_ne_zero))))
  change Real.circleAverage
    (((fun ζ : ℂ ↦ c₀ * ζ ^ k₀) + fun ζ ↦ c₁ * ζ ^ k₁) + fun ζ ↦ c₂ * ζ ^ k₂) 0 1 = _
  rw [Real.circleAverage_add ((hint _ _).add (hint _ _)) (hint _ _),
    Real.circleAverage_add (hint _ _) (hint _ _), hz, hz, hz]

/-- Positive non-vacuity witness for `thm_gralized` and `thm_gralized_opa`: for `m = 1`,
`a = ![1]`, `α = ![1]` (weight `|z - 1|^2`), `n = 1`, we have `φ_1(z) = z + 1/2` (simple nonzero
root `-1/2`) and `S_1(-1/2) = -3 π i ≠ 0`, jointly inhabiting all hypotheses of `thm_gralized`. -/
theorem thm_gralized_nonvacuous_m1_n1 :
    let a : Fin 1 → Circle := ![1]
    let α : Fin 1 → ℝ := ![1]
    let z : Fin 1 → ℂ := ![-(1 / 2 : ℂ)]
    opucPhi (genJacobiMeasure a α) 1 = ∏ j : Fin 1, (X - C (z j)) ∧
      (∀ k : Fin 1, z k ≠ 0) ∧
      (∀ k : Fin 1, (electrostaticPartnerPoly a α 1).eval (z k) ≠ 0) ∧
      IsElectrostaticEquilibrium z
        (Fin.append (Fin.cons (0 : ℂ) fun j : Fin 1 ↦ (a j : ℂ))
          (polyRootsTuple (electrostaticPartnerPoly a α 1)))
        (Fin.append
          (Fin.cons ((-(1 : ℝ) - ∑ j : Fin 1, α j + 1) / 2) fun j : Fin 1 ↦ α j + 1 / 2)
          fun _ : Fin (electrostaticPartnerPoly a α 1).roots.card ↦ -(1 / 2 : ℝ)) := by
  let a : Fin 1 → Circle := ![1]; let α : Fin 1 → ℝ := ![1]
  let z : Fin 1 → ℂ := ![-(1 / 2 : ℂ)]; let μ := genJacobiMeasure a α
  have ha : Function.Injective a := Function.injective_of_subsingleton _
  have hα : ∀ j : Fin 1, -(1 / 2 : ℝ) < α j := fun j ↦ by fin_cases j; norm_num [α]
  have : IsFiniteMeasure μ := isFiniteMeasure_genJacobiMeasure ha hα
  have hsupp := infinite_support_genJacobiMeasure ha hα
  have hw_eq : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      (genJacobiWeight a α ζ : ℂ) = 2 - ζ - ζ⁻¹ := fun ζ hζ ↦ by
    have hnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hconj : starRingEnd ℂ ζ = ζ⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
    have hsq : ((‖ζ - 1‖ ^ (2 : ℝ) : ℝ) : ℂ) = (ζ - 1) * (ζ⁻¹ - 1) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← Complex.normSq_eq_norm_sq, (Complex.mul_conj _).symm]
      simp [map_sub, hconj]
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    rw [genJacobiWeight_def, Fin.prod_univ_one]
    simp only [a, α, Matrix.cons_val_zero, Circle.coe_one, mul_one, hsq]
    field_simp [hζ0]; ring
  have hinner : ∀ (P : ℂ[X]), circlePolyInner μ P 1 =
      Real.circleAverage (fun ζ : ℂ ↦ (genJacobiWeight a α ζ : ℂ) * P.eval ζ) 0 1 := fun P ↦ by
    dsimp [μ]; rw [circlePolyInner_def, genJacobiMeasure_def]
    simpa [Complex.real_smul] using TauCeti.integral_circleDensityMeasure (E := ℂ)
      (measurable_genJacobiWeight_circle a α).aestronglyMeasurable.restrict
      (fun ζ _ ↦ genJacobiWeight_nonneg a α ζ) (fun ζ ↦ P.eval ζ)
  have h00 : circlePolyInner μ 1 1 = 2 := by
    rw [hinner]
    have heq : Set.EqOn (fun ζ : ℂ ↦ (genJacobiWeight a α ζ : ℂ) * (1 : ℂ[X]).eval ζ)
        (fun ζ : ℂ ↦ (2 : ℂ) * ζ ^ (0 : ℤ) + (-1 : ℂ) * ζ ^ (1 : ℤ) +
          (-1 : ℂ) * ζ ^ (-1 : ℤ)) (Metric.sphere (0 : ℂ) |1|) :=
      fun ζ hζ ↦ by rw [abs_one] at hζ; simp [hw_eq ζ hζ]; ring
    rw [Real.circleAverage_congr_sphere heq, circleAverage_three_zpow]; norm_num
  have h10 : circlePolyInner μ X 1 = -1 := by
    rw [hinner]
    have heq : Set.EqOn (fun ζ : ℂ ↦ (genJacobiWeight a α ζ : ℂ) * (X : ℂ[X]).eval ζ)
        (fun ζ : ℂ ↦ (2 : ℂ) * ζ ^ (1 : ℤ) + (-1 : ℂ) * ζ ^ (2 : ℤ) +
          (-1 : ℂ) * ζ ^ (0 : ℤ)) (Metric.sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
      rw [abs_one] at hζ
      have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp
        (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact one_ne_zero)
      change (genJacobiWeight a α ζ : ℂ) * (X : ℂ[X]).eval ζ = _
      dsimp only
      have hwζ := hw_eq ζ hζ
      rw [hwζ, eval_X, zpow_one, zpow_zero, show ζ ^ (2 : ℤ) = ζ ^ 2 by norm_cast]
      field_simp [hζ0]; ring
    rw [Real.circleAverage_congr_sphere heq, circleAverage_three_zpow]; norm_num
  have hφ : opucPhi μ 1 = ∏ j : Fin 1, (X - C (z j)) := by
    rw [Fin.prod_univ_one]
    refine (opucPhi_unique hsupp (monic_X_sub_C _) (by simp [degree_X_sub_C]) fun k hk ↦ ?_).symm
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rw [pow_zero, circlePolyInner_sub_left, ← mul_one (C (z 0)), circlePolyInner_C_mul_left,
      h10, h00]; simp [z]
  have hS_val : (electrostaticPartnerPoly a α 1).eval (-(1 / 2 : ℂ)) =
      -(3 : ℂ) * Real.pi * Complex.I := by
    have hnot : (-(1 / 2 : ℂ)) ∉ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]; norm_num
    rw [electrostaticPartnerPoly_eval_eq ha hα 1 hnot]
    have hroot : (opucPhi (genJacobiMeasure a α) 1).eval (-(1 / 2 : ℂ)) = 0 := by
      change (opucPhi μ 1).eval _ = 0; rw [hφ, Fin.prod_univ_one]; simp [z]
    have hder : (opucPhi (genJacobiMeasure a α) 1).derivative.eval (-(1 / 2 : ℂ)) = 1 := by
      change (opucPhi μ 1).derivative.eval _ = 1; rw [hφ, Fin.prod_univ_one]; simp
    have hA : (semiClassicalA a).eval (-(1 / 2 : ℂ)) = 3 / 4 := by
      rw [semiClassicalA_def, Fin.prod_univ_one]; simp [a]; norm_num
    have hG0 : genJacobiSecondKind a α 1 (-(1 / 2 : ℂ)) = 4 * Real.pi * Complex.I := by
      rw [genJacobiSecondKind_def]
      have hcongr : (∮ t in C(0, 1), (t - -(1 / 2 : ℂ))⁻¹ *
            ((opucPhi (genJacobiMeasure a α) 1).eval t *
              ((genJacobiWeight a α t : ℂ) * t ^ (-(1 : ℤ))))) =
          ∮ t in C(0, 1), (2 : ℂ) * (t - 0) ^ (-1 : ℤ) + (-1 : ℂ) * (t - 0) ^ (0 : ℤ) +
            (-1 : ℂ) * (t - 0) ^ (-2 : ℤ) := by
        refine circleIntegral.integral_congr zero_le_one fun t ht ↦ ?_
        have ht0 : t ≠ 0 := norm_ne_zero_iff.mp
          (by rw [mem_sphere_zero_iff_norm.mp ht]; exact one_ne_zero)
        have hts : t - -(1 / 2 : ℂ) ≠ 0 := fun h ↦ by
          have := congrArg norm (sub_eq_zero.mp h)
          rw [mem_sphere_zero_iff_norm.mp ht] at this; norm_num at this
        have hm2 : t ^ (-2 : ℤ) = (t ^ 2)⁻¹ := by
          rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
        change (t - -(1 / 2 : ℂ))⁻¹ *
          ((opucPhi μ 1).eval t * ((genJacobiWeight a α t : ℂ) * t ^ (-(1 : ℤ)))) = _
        rw [hφ, Fin.prod_univ_one, hw_eq t ht, eval_sub, eval_X, eval_C]
        simp only [z, Matrix.cons_val_zero, inv_mul_cancel_left₀ hts, sub_zero, zpow_neg_one,
          zpow_zero, hm2]
        field_simp [ht0]; ring
      have hc : ∀ (c : ℂ) (k : ℤ), CircleIntegrable (fun t : ℂ ↦ c * (t - 0) ^ k) 0 1 := fun c k ↦
        ContinuousOn.circleIntegrable zero_le_one (continuousOn_const.mul
          ((continuousOn_id.sub continuousOn_const).zpow₀ k fun t ht ↦ Or.inl (by
            simpa using norm_ne_zero_iff.mp
              (by rw [mem_sphere_zero_iff_norm.mp ht]; exact one_ne_zero))))
      have hlin : ∀ (f g : ℂ → ℂ), CircleIntegrable f 0 1 → CircleIntegrable g 0 1 →
          (∮ t in C(0, 1), (f t + g t)) = (∮ t in C(0, 1), f t) + (∮ t in C(0, 1), g t) :=
        fun f g hf hg ↦ circleIntegral.integral_add hf hg
      have hsub : (∮ t in C(0, 1), (t - -(1 / 2 : ℂ))⁻¹ *
            ((opucPhi (genJacobiMeasure a α) 1).eval t *
              ((genJacobiWeight a α t : ℂ) * t ^ (-(1 : ℕ) : ℤ)))) =
          ∮ t in C(0, 1), (((2 : ℂ) * (t - 0) ^ (-1 : ℤ) +
            (-1 : ℂ) * (t - 0) ^ (0 : ℤ)) +
            (-1 : ℂ) * (t - 0) ^ (-2 : ℤ)) := by
        simpa using hcongr
      rw [hsub,
        hlin (fun t : ℂ ↦ (2 : ℂ) * (t - 0) ^ (-1 : ℤ) + (-1 : ℂ) * (t - 0) ^ (0 : ℤ))
          (fun t : ℂ ↦ (-1 : ℂ) * (t - 0) ^ (-2 : ℤ)) ((hc _ _).add (hc _ _)) (hc _ _),
        hlin (fun t : ℂ ↦ (2 : ℂ) * (t - 0) ^ (-1 : ℤ))
          (fun t : ℂ ↦ (-1 : ℂ) * (t - 0) ^ (0 : ℤ)) (hc _ _) (hc _ _),
        circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
        circleIntegral.integral_const_mul,
        show (∮ t in C(0, 1), (t - 0) ^ (-1 : ℤ)) = 2 * Real.pi * Complex.I by
          simpa [zpow_neg_one] using circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero,
        circleIntegral.integral_sub_zpow_of_ne (by decide) 0 0 1,
        circleIntegral.integral_sub_zpow_of_ne (by decide) 0 0 1]
      ring
    rw [hroot, hder, hA, hG0]; ring
  have hS_ne : ∀ k : Fin 1, (electrostaticPartnerPoly a α 1).eval (z k) ≠ 0 := fun k ↦ by
    fin_cases k; simp only [z, Fin.zero_eta, Matrix.cons_val_zero]; rw [hS_val]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hz0 : ∀ k : Fin 1, z k ≠ 0 := fun k ↦ by
    fin_cases k; simp only [z, Fin.zero_eta, Matrix.cons_val_zero]; norm_num
  have hmain := thm_gralized one_pos ha hα (Function.injective_of_subsingleton _) hz0 hφ hS_ne
  dsimp only [a, α, z] at hφ hz0 hS_ne hmain ⊢
  exact ⟨hφ, hz0, hS_ne, by simpa only [Nat.cast_one] using hmain.2⟩

/-- Sharpness witness for `∀ k, z k ≠ 0` in `thm_gralized`: for `m = 2`, `a = ![1, -1]`,
`α = ![1, 1]` (weight `|1 - z^2|^2`), `φ_1(z) = z` has simple zero `z_0 = 0`. -/
theorem thm_gralized_sharpness_zero_root :
    let a : Fin 2 → Circle := ![1, -1]
    let α : Fin 2 → ℝ := ![1, 1]
    opucPhi (genJacobiMeasure a α) 1 = X ∧
      (opucPhi (genJacobiMeasure a α) 1).eval 0 = 0 := by
  let a : Fin 2 → Circle := ![1, -1]; let α : Fin 2 → ℝ := ![1, 1]
  let μ := genJacobiMeasure a α
  have ha : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; have := congrArg ((↑) : Circle → ℂ) hij; norm_num [a] at this
    · exfalso; have := congrArg ((↑) : Circle → ℂ) hij; norm_num [a] at this
    · rfl
  have hα : ∀ j : Fin 2, -(1 / 2 : ℝ) < α j := fun j ↦ by fin_cases j <;> norm_num [α]
  have : IsFiniteMeasure μ := isFiniteMeasure_genJacobiMeasure ha hα
  have hsupp := infinite_support_genJacobiMeasure ha hα
  have hw_eq : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      (genJacobiWeight a α ζ : ℂ) = 2 - ζ ^ 2 - ζ ^ (-2 : ℤ) := fun ζ hζ ↦ by
    have hnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    have hconj : starRingEnd ℂ ζ = ζ⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
    have hsq : ∀ c : ℂ, ((‖ζ - c‖ ^ (2 : ℝ) : ℝ) : ℂ) = (ζ - c) * (ζ⁻¹ - starRingEnd ℂ c) :=
      fun c ↦ by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ← Complex.normSq_eq_norm_sq, (Complex.mul_conj _).symm, map_sub, hconj]
    have hm2 : ζ ^ (-2 : ℤ) = (ζ ^ 2)⁻¹ := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    rw [genJacobiWeight_def, Fin.prod_univ_two, Complex.ofReal_mul]
    simp only [a, α, Matrix.cons_val_zero, Matrix.cons_val_one, Circle.coe_one, Circle.coe_neg,
      mul_one, hsq, map_one, map_neg, hm2]
    field_simp [hζ0]; ring
  have hφ : opucPhi μ 1 = X := by
    refine (opucPhi_unique hsupp monic_X degree_X fun k hk ↦ ?_).symm
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rw [pow_zero, circlePolyInner_def, genJacobiMeasure_def]
    have havg : ∫ z : Circle, (X : ℂ[X]).eval (z : ℂ) * starRingEnd ℂ ((1 : ℂ[X]).eval (z : ℂ))
        ∂TauCeti.circleDensityMeasure (genJacobiWeight a α) =
        Real.circleAverage (fun ζ : ℂ ↦ (genJacobiWeight a α ζ : ℂ) * ζ) 0 1 := by
      simpa [Complex.real_smul] using TauCeti.integral_circleDensityMeasure (E := ℂ)
        (measurable_genJacobiWeight_circle a α).aestronglyMeasurable.restrict
        (fun ζ _ ↦ genJacobiWeight_nonneg a α ζ) (fun ζ ↦ ζ)
    rw [havg]
    have heq : Set.EqOn (fun ζ : ℂ ↦ (genJacobiWeight a α ζ : ℂ) * ζ)
        (fun ζ : ℂ ↦ (2 : ℂ) * ζ ^ (1 : ℤ) + (-1 : ℂ) * ζ ^ (3 : ℤ) +
          (-1 : ℂ) * ζ ^ (-1 : ℤ)) (Metric.sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
      rw [abs_one] at hζ
      have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp
        (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact one_ne_zero)
      have hm2 : ζ ^ (-2 : ℤ) = (ζ ^ 2)⁻¹ := by
        rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
      change (genJacobiWeight a α ζ : ℂ) * ζ = _
      dsimp only
      rw [hw_eq ζ hζ, hm2, zpow_one, zpow_neg_one, show ζ ^ (3 : ℤ) = ζ ^ 3 by norm_cast]
      field_simp [hζ0]; ring
    rw [Real.circleAverage_congr_sphere heq, circleAverage_three_zpow]; norm_num
  exact ⟨hφ, by rw [hφ, eval_X]⟩

end

end

end Papers.arxiv_2507_15488
