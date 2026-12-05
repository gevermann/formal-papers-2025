module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10540.CurrentJetExpansion
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Section 3 (Part II): Invariance Jet Coefficient System and Symmetric/Remainder Split

Formalizes the order-by-order expansion of `∑_I (δL/δφ_I) δφ_I - ∂_μ J^μ`, the vanishing
coefficient system (`\eqref{a1}`–`\eqref{a4}`), and the symmetric/remainder decomposition
`j_a = j_a^{(⋯)} + R_a` (`\eqref{144}`–`\eqref{155}`) from Section 3 of Nuno Barros e Sá,
*"Improper currents in theories with local invariance"* (`arXiv:2508.10540v1`), under standard Lean
axioms.

## Main Definitions and Theorems

* `invarianceJetCoeff`, `eulerLagrange_sub_div_expandedCurrent_eq_jet_sum`,
  `eulerLagrange_sub_div_expandedCurrent_four_part`: order-by-order expansion in derivatives of `ε`.
* `jet_coeff_eq_zero_of_local_invariance`, `jet_coeff_sym_low_of_local_invariance`,
  `jet_coeff_sym_high_of_local_invariance`, `jet_coeff_sym_top_of_local_invariance`,
  `jet_coeff_system_of_ball_invariance`: vanishing coefficient system under local invariance.
* `currentSymPart`, `currentRemPart`, `currentSymPart_add_currentRemPart`,
  `symmetrizeTensor_currentRemPart`, `rewritten_jet_coeff_sym_low`,
  `rewritten_jet_coeff_sym_high`, `rewritten_jet_coeff_sym_top`: symmetric + remainder split and
  rewritten system.

Source discrepancies: `jet_coeff_sym_low_of_local_invariance` states the repaired first-regime
identity
without the stray trailing `= 0` printed in Eq. `\eqref{a2}` (`main.tex:136`).
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

private def eSnoc {D k : ℕ} : ((Fin k → Fin D) × Fin D) ≃ (Fin (k + 1) → Fin D) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun γ ↦ (Fin.init γ, γ (Fin.last k)),
   fun _ ↦ Prod.ext (by ext i; simp [Fin.init]) (by simp), Fin.snoc_init_self⟩

private theorem partialDeriv_univ {D : ℕ} {ι : Type*} [Fintype ι] (ν : Fin D)
    {F : ι → EuclideanSpace ℝ (Fin D) → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv ν (fun y ↦ ∑ i, F i y) x = ∑ i, partialDeriv ν (F i) x :=
  partialDeriv_sum ν Finset.univ fun i _ ↦ (hF i).differentiable (by simp) x

private theorem sum_range_restrict {n m : ℕ} (hmn : m ≤ n) (G : ℕ → ℝ) (F₁ : Fin n → ℝ)
    (F₂ : Fin m → ℝ) (h1 : ∀ k : Fin n, F₁ k = if k.1 < m then G k.1 else 0)
    (h2 : ∀ k : Fin m, F₂ k = G k.1) : (∑ k : Fin n, F₁ k) = ∑ k : Fin m, F₂ k := by
  rw [show (∑ k : Fin n, F₁ k) = ∑ k ∈ Finset.range n, if k < m then G k else 0 from by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ h1 k,
    show (∑ k : Fin m, F₂ k) = ∑ k ∈ Finset.range m, if k < m then G k else 0 from by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [h2 k, k.2]]
  exact (Finset.sum_subset (Finset.range_mono hmn) fun k _ hk ↦ by
    simp [show ¬k < m from fun h ↦ hk (Finset.mem_range.mpr h)]).symm

/-! ### 1. Expansion of `∑_I (δL/δφ_I) δφ_I - ∂_μ J^μ` and Vanishing Coefficient System -/

/-- Coefficient of `∂_α ε^a(x)` in `∑_I (δL / δφ_I) δφ_I - ∂_μ J^μ`. -/
noncomputable def invarianceJetCoeff {D N A m n P : ℕ}
    (L : JetFiber D N n → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (jCoeff : CurrentCoeff D A P)
    (a : Fin A) (k : Fin (P + 2)) (α : Fin k.1 → Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (if hk : k.1 < m + 1 then
    ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a ⟨k.1, hk⟩ α x else 0) -
  (if hk : k.1 < P + 1 then
    ∑ ν : Fin D, partialDeriv ν (fun y ↦ jCoeff a ⟨k.1, hk⟩ (Fin.snoc α ν) y) x else 0) -
  (if hk : 0 < k.1 then
    jCoeff a ⟨k.1 - 1, by have hk2 := k.2; omega⟩
      (fun j ↦ α ⟨j.1, by have hj2 := j.2; dsimp at hj2; omega⟩) x else 0)

/-- Evaluation of `invarianceJetCoeff` at successor order `k + 1`. -/
theorem invarianceJetCoeff_succ_nat {D N A m n P : ℕ}
    (L : JetFiber D N n → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (jCoeff : CurrentCoeff D A P)
    (a : Fin A) (k : ℕ) (hk : k < P + 1) (α : Fin (k + 1) → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    invarianceJetCoeff L φ f jCoeff a ⟨k + 1, Nat.succ_lt_succ hk⟩ α x =
      (if hm : k < m then
        ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a ⟨k + 1, by omega⟩ α x else 0) -
      (if hp : k < P then
        ∑ ν : Fin D, partialDeriv ν (fun y ↦ jCoeff a ⟨k + 1, by omega⟩ (Fin.snoc α ν) y) x
      else 0) - jCoeff a ⟨k, hk⟩ α x := by
  dsimp only [invarianceJetCoeff]
  simp only [Nat.add_lt_add_iff_right, Nat.zero_lt_succ, ↓reduceDIte]; rfl

private theorem spacetimeDiv_expandedCurrent {D A P : ℕ} (jCoeff : CurrentCoeff D A P)
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ)) (hε : ∀ a, ContDiff ℝ ∞ (ε a))
    (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (expandedCurrent jCoeff ε) x = ∑ a : Fin A,
      ((∑ i : Fin (P + 1), ∑ α : Fin i.1 → Fin D,
          (∑ ν : Fin D, partialDeriv ν (fun y ↦ jCoeff a i (Fin.snoc α ν) y) x) *
            iteratedPartial α (ε a) x) +
        (∑ i : Fin (P + 1), ∑ γ : Fin (i.1 + 1) → Fin D,
          jCoeff a i γ x * iteratedPartial γ (ε a) x)) := by
  rw [spacetimeDiv_apply]
  have hpd : ∀ ν : Fin D, partialDeriv ν (expandedCurrent jCoeff ε ν) x =
      ∑ a : Fin A, ∑ i : Fin (P + 1), ∑ α : Fin i.1 → Fin D,
        (partialDeriv ν (fun y ↦ jCoeff a i (Fin.snoc α ν) y) x * iteratedPartial α (ε a) x +
          jCoeff a i (Fin.snoc α ν) x * iteratedPartial (Fin.snoc α ν) (ε a) x) := fun ν ↦ by
    rw [show expandedCurrent jCoeff ε ν = fun x ↦ ∑ a : Fin A, ∑ i : Fin (P + 1),
        ∑ α : Fin i.1 → Fin D, jCoeff a i (Fin.snoc α ν) x * iteratedPartial α (ε a) x from rfl,
      partialDeriv_univ ν fun a ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun α _ ↦
        (hj a i (Fin.snoc α ν)).mul (contDiff_top_iteratedPartial α (hε a))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [partialDeriv_univ ν fun i ↦ ContDiff.sum fun α _ ↦
      (hj a i (Fin.snoc α ν)).mul (contDiff_top_iteratedPartial α (hε a))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_univ ν fun α ↦
      (hj a i (Fin.snoc α ν)).mul (contDiff_top_iteratedPartial α (hε a))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [partialDeriv_mul ν ((hj a i (Fin.snoc α ν)).differentiable (by simp) x)
      ((contDiff_top_iteratedPartial α (hε a)).differentiable (by simp) x),
      ← iteratedPartial_cons, iteratedPartial_snoc_eq_cons α ν (hε a) x]
  simp_rw [hpd]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; simp_rw [Finset.sum_add_distrib]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ (Finset.sum_mul _ _ _).symm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']; exact Fintype.sum_equiv eSnoc _ _ fun _ ↦ rfl

/-- Order-by-order expansion of `∑_I (δL/δφ_I) δφ_I - ∂_μ J^μ` in derivatives of `ε^a`. -/
theorem eulerLagrange_sub_div_expandedCurrent_eq_jet_sum {D N A m n P : ℕ} (hmP : m ≤ P)
    (L : JetFiber D N n → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (jCoeff : CurrentCoeff D A P)
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ)) (hε : ∀ a, ContDiff ℝ ∞ (ε a))
    (x : EuclideanSpace ℝ (Fin D)) :
    ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
      spacetimeDiv (expandedCurrent jCoeff ε) x =
    ∑ a : Fin A, ∑ k : Fin (P + 2), ∑ α : Fin k.1 → Fin D,
      invarianceJetCoeff L φ f jCoeff a k α x * iteratedPartial α (ε a) x := by
  have hEL : ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x =
      ∑ a : Fin A, ∑ k : Fin (m + 1), ∑ α : Fin k.1 → Fin D,
        (∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a k α x) * iteratedPartial α (ε a) x := by
    simp_rw [localSymmetryVariation_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun I _ ↦ by ring
  rw [hEL, spacetimeDiv_expandedCurrent jCoeff hj hε x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hrhs : ∑ k : Fin (P + 2), ∑ α : Fin k.1 → Fin D,
        invarianceJetCoeff L φ f jCoeff a k α x * iteratedPartial α (ε a) x =
      (∑ k : Fin (m + 1), ∑ α : Fin k.1 → Fin D,
        (∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a k α x) * iteratedPartial α (ε a) x) -
      (∑ i : Fin (P + 1), ∑ α : Fin i.1 → Fin D,
        (∑ ν : Fin D, partialDeriv ν (fun y ↦ jCoeff a i (Fin.snoc α ν) y) x) *
          iteratedPartial α (ε a) x) -
      (∑ i : Fin (P + 1), ∑ γ : Fin (i.1 + 1) → Fin D,
        jCoeff a i γ x * iteratedPartial γ (ε a) x) := by
    simp only [invarianceJetCoeff, sub_mul, Finset.sum_sub_distrib]; congr 1
    · congr 1
      · exact sum_range_restrict (by omega : m + 1 ≤ P + 2)
          (fun k ↦ if hk : k < m + 1 then ∑ α : Fin k → Fin D,
            (∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a ⟨k, hk⟩ α x) *
              iteratedPartial α (ε a) x else 0) _ _
          (fun k ↦ by split_ifs with hk <;> [rfl; simp]) (fun k ↦ by simp [k.2])
      · rw [Fin.sum_univ_castSucc (n := P + 1)]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, Finset.sum_const_zero,
          add_zero]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ by simp [i.2]
    · rw [Fin.sum_univ_succ (n := P + 1)]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, Finset.sum_const_zero,
        zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte]; rfl
  rw [hrhs]; ring

/-- Explicit four-regime decomposition (`k = 0`, `1 ≤ k ≤ m`, `m + 1 ≤ k ≤ P`, `k = P + 1`). -/
theorem eulerLagrange_sub_div_expandedCurrent_four_part {D N A m n P : ℕ} (hmP : m ≤ P)
    (L : JetFiber D N n → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (jCoeff : CurrentCoeff D A P)
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ)) (hε : ∀ a, ContDiff ℝ ∞ (ε a))
    (x : EuclideanSpace ℝ (Fin D)) :
    ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
      spacetimeDiv (expandedCurrent jCoeff ε) x =
    ∑ a : Fin A,
      ((∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a 0 Fin.elim0 x -
          spacetimeDiv (fun ν y ↦ jCoeff a 0 (fun _ ↦ ν) y) x) * ε a x +
        (∑ i : Fin m, ∑ α : Fin (i.1 + 1) → Fin D,
          (∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a ⟨i.1 + 1, by omega⟩ α x -
            (∑ ν : Fin D, partialDeriv ν (fun y ↦ jCoeff a ⟨i.1 + 1, by omega⟩
              (Fin.snoc α ν) y) x) - jCoeff a ⟨i.1, by omega⟩ α x) *
            iteratedPartial α (ε a) x) -
        (∑ i : Fin (P - m), ∑ α : Fin (m + i.1 + 1) → Fin D,
          ((∑ ν : Fin D, partialDeriv ν (fun y ↦ jCoeff a ⟨m + i.1 + 1, by omega⟩
            (Fin.snoc α ν) y) x) + jCoeff a ⟨m + i.1, by omega⟩ α x) *
            iteratedPartial α (ε a) x) -
        (∑ α : Fin (P + 1) → Fin D,
          jCoeff a ⟨P, Nat.lt_succ_self P⟩ α x * iteratedPartial α (ε a) x)) := by
  rw [eulerLagrange_sub_div_expandedCurrent_eq_jet_sum hmP L φ f jCoeff hj hε x]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let F : Fin (P + 2) → ℝ := fun k ↦
    ∑ α : Fin k.1 → Fin D, invarianceJetCoeff L φ f jCoeff a k α x * iteratedPartial α (ε a) x
  change ∑ k : Fin (P + 2), F k = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : F 0 = (∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a 0 Fin.elim0 x -
      spacetimeDiv (fun ν y ↦ jCoeff a 0 (fun _ ↦ ν) y) x) * ε a x := by
    change ∑ α : Fin 0 → Fin D,
      invarianceJetCoeff L φ f jCoeff a 0 α x * iteratedPartial α (ε a) x = _
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin D)
        (fun α _ h ↦ absurd (funext fun i ↦ Fin.elim0 i) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [invarianceJetCoeff, spacetimeDiv_apply, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte,
      lt_self_iff_false, sub_zero, iteratedPartial_zero_order,
      show ∀ ν : Fin D, Fin.snoc (Fin.elim0 : Fin 0 → Fin D) ν = fun _ ↦ ν from
        fun ν ↦ funext fun _ ↦ rfl]
    rfl
  have htop : F (Fin.last P).succ = -(∑ α : Fin (P + 1) → Fin D,
      jCoeff a ⟨P, Nat.lt_succ_self P⟩ α x * iteratedPartial α (ε a) x) := by
    dsimp only [F]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    change invarianceJetCoeff L φ f jCoeff a ⟨P + 1, Nat.succ_lt_succ (Nat.lt_succ_self P)⟩ α x *
      iteratedPartial α (ε a) x = _
    rw [invarianceJetCoeff_succ_nat (hk := Nat.lt_succ_self P)]
    simp only [show ¬P < m by omega, lt_irrefl P, ↓reduceDIte, sub_self, zero_sub, neg_mul]
  let g : ℕ → ℝ := fun i ↦ if hi : i < P then F ⟨i + 1, by omega⟩ else 0
  have hmid : ∑ i : Fin P, F i.castSucc.succ =
      (∑ i : Fin m, g i.1) + ∑ i : Fin (P - m), g (m + i.1) := by
    rw [show ∑ i : Fin P, F i.castSucc.succ = ∑ i ∈ Finset.range P, g i from by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.2]; rfl]
    conv_lhs => rw [(Nat.add_sub_of_le hmP).symm, Finset.sum_range_add]
    rw [Fin.sum_univ_eq_sum_range g m, Fin.sum_univ_eq_sum_range (fun j ↦ g (m + j)) (P - m)]
  rw [h0, htop, hmid, show (∑ i : Fin m, g i.1) = ∑ i : Fin m, ∑ α : Fin (i.1 + 1) → Fin D,
      (∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a ⟨i.1 + 1, by omega⟩ α x -
        (∑ ν : Fin D, partialDeriv ν (fun y ↦ jCoeff a ⟨i.1 + 1, by omega⟩
          (Fin.snoc α ν) y) x) - jCoeff a ⟨i.1, by omega⟩ α x) * iteratedPartial α (ε a) x from by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [g, show i.1 < P by omega, ↓reduceDIte, F]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [invarianceJetCoeff_succ_nat (hk := by omega)]; simp [i.2, show i.1 < P by omega],
    show (∑ i : Fin (P - m), g (m + i.1)) = -∑ i : Fin (P - m), ∑ α : Fin (m + i.1 + 1) → Fin D,
      ((∑ ν : Fin D, partialDeriv ν (fun y ↦ jCoeff a ⟨m + i.1 + 1, by omega⟩
        (Fin.snoc α ν) y) x) + jCoeff a ⟨m + i.1, by omega⟩ α x) * iteratedPartial α (ε a) x from by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [g, show m + i.1 < P by omega, ↓reduceDIte, F, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [invarianceJetCoeff_succ_nat (hk := by omega)]
      simp only [show ¬m + i.1 < m by omega, show m + i.1 < P by omega, ↓reduceDIte, zero_sub]
      ring]
  ring

private theorem symmetrizeTensor_invarianceJetCoeff_eq_zero {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : SymCoeff D N A m} {jCoeff : CurrentCoeff D A P}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a₀ : Fin A) (k : Fin (P + 2)) (μ : Fin k.1 → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    symmetrizeTensor (fun α ↦ invarianceJetCoeff L φ f jCoeff a₀ k α x) μ = 0 := by
  refine symmetrizeTensor_eq_zero_of_forall_jet_expansion_eq_zero x
    (fun k α ↦ invarianceJetCoeff L φ f jCoeff a₀ k α x) (fun η hη_cd hη_supp ↦ ?_) k μ
  classical
  let ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ := fun a y ↦ if a = a₀ then η y else 0
  have hε_cd : ∀ a, ContDiff ℝ ∞ (ε a) := fun a ↦ by
    by_cases ha : a = a₀ <;> simp [ε, ha, hη_cd, contDiff_const]
  have hε_supp : ∀ a, HasCompactSupport (ε a) := fun a ↦ by
    by_cases ha : a = a₀
    · simp [ε, ha, hη_supp]
    · rw [show ε a = 0 from funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      exact HasCompactSupport.zero
  have h0 := hinv ε hε_cd hε_supp x
  rw [eulerLagrange_sub_div_expandedCurrent_eq_jet_sum hmP L φ f jCoeff hj hε_cd x,
    Finset.sum_eq_single a₀ (fun a _ ha ↦ Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun α _ ↦ by
        rw [show ε a = 0 from funext fun y ↦ by simp [ε, ha], iteratedPartial_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ a₀) h)] at h0
  simpa [ε] using h0

/-- Order-0 coefficient identity `0 = ∑_I (δL/δφ_I) f_{Ia} - ∂_ν j_a^ν` under local invariance. -/
theorem jet_coeff_eq_zero_of_local_invariance {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : SymCoeff D N A m} {jCoeff : CurrentCoeff D A P}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a₀ : Fin A) (x : EuclideanSpace ℝ (Fin D)) :
    0 = ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a₀ 0 Fin.elim0 x -
      spacetimeDiv (fun ν y ↦ jCoeff a₀ 0 (fun _ ↦ ν) y) x := by
  have hsym := symmetrizeTensor_invarianceJetCoeff_eq_zero hmP hj hinv a₀ 0 Fin.elim0 x
  change symmetrizeTensor (fun α : Fin 0 → Fin D ↦
    invarianceJetCoeff L φ f jCoeff a₀ 0 α x) Fin.elim0 = 0 at hsym
  rw [symmetrizeTensor_eq_self (fun σ μ ↦ by congr 1; ext i; exact Fin.elim0 i) Fin.elim0] at hsym
  rw [← hsym, spacetimeDiv_apply]
  simp only [invarianceJetCoeff, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, lt_self_iff_false,
    sub_zero, show ∀ ν : Fin D, Fin.snoc (Fin.elim0 : Fin 0 → Fin D) ν = fun _ ↦ ν from
      fun ν ↦ funext fun _ ↦ rfl]
  rfl

/-- Unified symmetric coefficient equation for all `0 ≤ i < P`. -/
theorem jet_coeff_sym_step_nat {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : SymCoeff D N A m} {jCoeff : CurrentCoeff D A P}
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a₀ : Fin A) (i : ℕ) (hi : i < P) (μ : Fin (i + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    symmetrizeTensor (fun γ ↦ jCoeff a₀ ⟨i, by omega⟩ γ x) μ =
      (if hi_m : i < m then
        ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a₀ ⟨i + 1, by omega⟩ μ x else 0) -
      ∑ ν : Fin D, partialDeriv ν (fun y ↦ jCoeff a₀ ⟨i + 1, by omega⟩ (Fin.snoc μ ν) y) x := by
  have hsym := symmetrizeTensor_invarianceJetCoeff_eq_zero hmP hj hinv a₀ ⟨i + 1, by omega⟩ μ x
  let src : (Fin (i + 1) → Fin D) → ℝ := fun α ↦
    (if hi_m : i < m then
      ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a₀ ⟨i + 1, by omega⟩ α x else 0) -
    ∑ ν : Fin D, partialDeriv ν (fun y ↦ jCoeff a₀ ⟨i + 1, by omega⟩ (Fin.snoc α ν) y) x
  have hin : (fun α ↦ invarianceJetCoeff L φ f jCoeff a₀ ⟨i + 1, by omega⟩ α x) =
      fun α ↦ src α - jCoeff a₀ ⟨i, by omega⟩ α x := by
    ext α; dsimp only [src]; rw [invarianceJetCoeff_succ_nat (hk := by omega)]; simp [hi]
  rw [hin, symmetrizeTensor_sub] at hsym
  have hsrc_tot : IsTotallySymmetric src := fun σ α ↦ by
    dsimp only [src]; congr 1
    · split_ifs with hi_m
      · exact Finset.sum_congr rfl fun I _ ↦ congrArg _ (hf_sym I a₀ ⟨i + 1, by omega⟩ x σ α)
      · rfl
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [show (fun y ↦ jCoeff a₀ ⟨i + 1, by omega⟩ (Fin.snoc (α ∘ σ) ν) y) =
        fun y ↦ jCoeff a₀ ⟨i + 1, by omega⟩ (Fin.snoc α ν) y from
        funext fun y ↦ hj_pref a₀ ⟨i + 1, by omega⟩ y σ α ν]
  rw [symmetrizeTensor_eq_self hsrc_tot μ] at hsym; linarith

/-- **Repaired first-regime coefficient identity**: for `0 ≤ i < m`,
`j_a^{(μ_i … μ_0)} = ∑_I (δL/δφ_I) f_{Ia}^{μ_i … μ_0} - ∂_ν j_a^{μ_i … μ_0 ν}` (without the
stray trailing equality to `0` printed in the source). -/
theorem jet_coeff_sym_low_of_local_invariance {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : SymCoeff D N A m} {jCoeff : CurrentCoeff D A P}
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a₀ : Fin A) (i : Fin m) (μ : Fin (i.1 + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    symmetrizeTensor (fun γ ↦ jCoeff a₀ ⟨i.1, by omega⟩ γ x) μ =
      ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a₀ ⟨i.1 + 1, by omega⟩ μ x -
        ∑ ν : Fin D, partialDeriv ν
          (fun y ↦ jCoeff a₀ ⟨i.1 + 1, by omega⟩ (Fin.snoc μ ν) y) x :=
  (jet_coeff_sym_step_nat hmP hf_sym hj hj_pref hinv a₀ i.1 (by omega) μ x).trans (by simp [i.2])

/-- **Intermediate-regime coefficient identity**: for `m ≤ i < P`,
`j_a^{(μ_i … μ_0)} = -∂_ν j_a^{μ_i … μ_0 ν}`. -/
theorem jet_coeff_sym_high_of_local_invariance {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : SymCoeff D N A m} {jCoeff : CurrentCoeff D A P}
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a₀ : Fin A) (i : Fin (P - m)) (μ : Fin (m + i.1 + 1) → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    symmetrizeTensor (fun γ ↦ jCoeff a₀ ⟨m + i.1, by omega⟩ γ x) μ =
      -∑ ν : Fin D, partialDeriv ν
        (fun y ↦ jCoeff a₀ ⟨m + i.1 + 1, by omega⟩ (Fin.snoc μ ν) y) x := by
  simpa [show ¬m + i.1 < m by omega] using
    jet_coeff_sym_step_nat hmP hf_sym hj hj_pref hinv a₀ (m + i.1) (by omega) μ x

/-- **Top-order coefficient identity**: at derivative order `P`, `j_a^{(μ_P … μ_0)} = 0`. -/
theorem jet_coeff_sym_top_of_local_invariance {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : SymCoeff D N A m} {jCoeff : CurrentCoeff D A P}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a₀ : Fin A) (μ : Fin (P + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    symmetrizeTensor (fun γ ↦ jCoeff a₀ ⟨P, Nat.lt_succ_self P⟩ γ x) μ = 0 := by
  have hsym := symmetrizeTensor_invarianceJetCoeff_eq_zero hmP hj hinv a₀
    ⟨P + 1, Nat.succ_lt_succ (Nat.lt_succ_self P)⟩ μ x
  have hin : (fun α ↦ invarianceJetCoeff L φ f jCoeff a₀
        ⟨P + 1, Nat.succ_lt_succ (Nat.lt_succ_self P)⟩ α x) =
      fun α ↦ -jCoeff a₀ ⟨P, Nat.lt_succ_self P⟩ α x := by
    ext α; rw [invarianceJetCoeff_succ_nat (hk := Nat.lt_succ_self P)]
    simp only [show ¬P < m by omega, lt_irrefl P, ↓reduceDIte, sub_self, zero_sub]
  rw [hin, symmetrizeTensor_neg (fun γ ↦ jCoeff a₀ ⟨P, Nat.lt_succ_self P⟩ γ x)] at hsym
  linarith

/-- Full coefficient equations derived from ball-wise action invariance. -/
theorem jet_coeff_system_of_ball_invariance {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hball : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin D)) (r : ℝ), 0 < r →
      ∫ x in Metric.ball x₀ r, (∑ I : Fin N, eulerLagrangeExpr L φ I x *
        localSymmetryVariation f ε I x - spacetimeDiv (expandedCurrent jCoeff ε) x) = 0) :
    (∀ a x, 0 = ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a 0 Fin.elim0 x -
      spacetimeDiv (fun ν y ↦ jCoeff a 0 (fun _ ↦ ν) y) x) ∧
    (∀ a (i : Fin m) μ x, symmetrizeTensor (fun γ ↦ jCoeff a ⟨i.1, by omega⟩ γ x) μ =
      ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a ⟨i.1 + 1, by omega⟩ μ x -
        ∑ ν : Fin D, partialDeriv ν (fun y ↦ jCoeff a ⟨i.1 + 1, by omega⟩ (Fin.snoc μ ν) y) x) ∧
    (∀ a (i : Fin (P - m)) μ x, symmetrizeTensor (fun γ ↦ jCoeff a ⟨m + i.1, by omega⟩ γ x) μ =
      -∑ ν : Fin D, partialDeriv ν
        (fun y ↦ jCoeff a ⟨m + i.1 + 1, by omega⟩ (Fin.snoc μ ν) y) x) ∧
    (∀ a μ x, symmetrizeTensor (fun γ ↦ jCoeff a ⟨P, Nat.lt_succ_self P⟩ γ x) μ = 0) := by
  have hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0 := fun ε hε_cd hε_supp x ↦
    eq_zero_of_forall_setIntegral_ball_eq_zero
      (((ContDiff.sum fun I _ ↦ (contDiff_top_eulerLagrangeExpr hL hφ I).mul
        (contDiff_top_localSymmetryVariation hf hε_cd I)).sub
        (contDiff_top_spacetimeDiv fun μ ↦ contDiff_top_expandedCurrent hj hε_cd μ)).continuous)
      (hball ε hε_cd hε_supp) x
  exact ⟨jet_coeff_eq_zero_of_local_invariance hmP hj hinv,
    jet_coeff_sym_low_of_local_invariance hmP hf_sym hj hj_pref hinv,
    jet_coeff_sym_high_of_local_invariance hmP hf_sym hj hj_pref hinv,
    jet_coeff_sym_top_of_local_invariance hmP hj hinv⟩

/-! ### 2. Symmetric + Remainder Decomposition -/

/-- Totally symmetric part `j_a^{(μ_i … μ_0)}` of the parameter-derivative current coefficient. -/
noncomputable def currentSymPart {D A P : ℕ} (jCoeff : CurrentCoeff D A P) : CurrentCoeff D A P :=
  fun a i μ x ↦ symmetrizeTensor (fun γ ↦ jCoeff a i γ x) μ

/-- Traceless remainder part `R_a^{μ_i … μ_0} = j_a^{μ_i … μ_0} - j_a^{(μ_i … μ_0)}`. -/
noncomputable def currentRemPart {D A P : ℕ} (jCoeff : CurrentCoeff D A P) : CurrentCoeff D A P :=
  fun a i μ x ↦ remainderTensor (fun γ ↦ jCoeff a i γ x) μ

/-- Coefficient splitting `j_a^{μ_i … μ_0} = j_a^{(μ_i … μ_0)} + R_a^{μ_i … μ_0}`. -/
theorem currentSymPart_add_currentRemPart {D A P : ℕ} (jCoeff : CurrentCoeff D A P)
    (a : Fin A) (i : Fin (P + 1)) (μ : Fin (i.1 + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    currentSymPart jCoeff a i μ x + currentRemPart jCoeff a i μ x = jCoeff a i μ x :=
  symmetrizeTensor_add_remainderTensor _ μ

/-- Total symmetrization of `R_a` vanishes identically. -/
@[simp]
theorem symmetrizeTensor_currentRemPart {D A P : ℕ} (jCoeff : CurrentCoeff D A P)
    (a : Fin A) (i : Fin (P + 1)) (μ : Fin (i.1 + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    symmetrizeTensor (fun γ ↦ currentRemPart jCoeff a i γ x) μ = 0 :=
  symmetrizeTensor_remainderTensor _ μ

/-- `currentSymPart` is `C^∞` for smooth `jCoeff`. -/
theorem contDiff_top_currentSymPart {D A P : ℕ} {jCoeff : CurrentCoeff D A P}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (a : Fin A) (i : Fin (P + 1)) (μ : Fin (i.1 + 1) → Fin D) :
    ContDiff ℝ ∞ (currentSymPart jCoeff a i μ) :=
  contDiff_const.mul <| ContDiff.sum fun σ _ ↦ hj a i (μ ∘ σ)

/-- `currentRemPart` is `C^∞` for smooth `jCoeff`. -/
theorem contDiff_top_currentRemPart {D A P : ℕ} {jCoeff : CurrentCoeff D A P}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (a : Fin A) (i : Fin (P + 1)) (μ : Fin (i.1 + 1) → Fin D) :
    ContDiff ℝ ∞ (currentRemPart jCoeff a i μ) :=
  (hj a i μ).sub (contDiff_top_currentSymPart hj a i μ)

/-- `currentRemPart` preserves prefix-symmetry of `jCoeff`. -/
theorem isPrefixSymmetric_currentRemPart {D A P : ℕ} {jCoeff : CurrentCoeff D A P}
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (a : Fin A) (i : Fin (P + 1)) (x : EuclideanSpace ℝ (Fin D)) :
    IsPrefixSymmetric (fun μ ↦ currentRemPart jCoeff a i μ x) :=
  isPrefixSymmetric_remainderTensor (hj_pref a i x)

/-- Unified rewritten recurrence for `currentSymPart` (`0 ≤ i < P`). -/
theorem rewritten_jet_coeff_sym_nat {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : SymCoeff D N A m} {jCoeff : CurrentCoeff D A P}
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (i : ℕ) (hi : i < P) (μ : Fin (i + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    currentSymPart jCoeff a ⟨i, by omega⟩ μ x =
      (if hi_m : i < m then
        ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a ⟨i + 1, by omega⟩ μ x else 0) -
      (∑ ν : Fin D, partialDeriv ν (fun y ↦
        currentSymPart jCoeff a ⟨i + 1, by omega⟩ (Fin.snoc μ ν) y) x) -
      ∑ ν : Fin D, partialDeriv ν (fun y ↦
        currentRemPart jCoeff a ⟨i + 1, by omega⟩ (Fin.snoc μ ν) y) x := by
  have hstep := jet_coeff_sym_step_nat hmP hf_sym hj hj_pref hinv a i hi μ x
  have hsplit : ∑ ν : Fin D,
        partialDeriv ν (fun y ↦ jCoeff a ⟨i + 1, by omega⟩ (Fin.snoc μ ν) y) x =
      (∑ ν : Fin D, partialDeriv ν (fun y ↦
        currentSymPart jCoeff a ⟨i + 1, by omega⟩ (Fin.snoc μ ν) y) x) +
      (∑ ν : Fin D, partialDeriv ν (fun y ↦
        currentRemPart jCoeff a ⟨i + 1, by omega⟩ (Fin.snoc μ ν) y) x) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← partialDeriv_add ν
      ((contDiff_top_currentSymPart hj a ⟨i + 1, by omega⟩ (Fin.snoc μ ν)).differentiable
        (by simp) x)
      ((contDiff_top_currentRemPart hj a ⟨i + 1, by omega⟩ (Fin.snoc μ ν)).differentiable
        (by simp) x)]
    congr 1; ext y; exact (currentSymPart_add_currentRemPart jCoeff a ⟨i + 1, by omega⟩ _ y).symm
  rw [currentSymPart, hstep, hsplit]; ring

/-- Rewritten system in the first regime `0 ≤ i < m`. -/
theorem rewritten_jet_coeff_sym_low {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : SymCoeff D N A m} {jCoeff : CurrentCoeff D A P}
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (i : Fin m) (μ : Fin (i.1 + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    currentSymPart jCoeff a ⟨i.1, by omega⟩ μ x =
      ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a ⟨i.1 + 1, by omega⟩ μ x -
        (∑ ν : Fin D, partialDeriv ν (fun y ↦
          currentSymPart jCoeff a ⟨i.1 + 1, by omega⟩ (Fin.snoc μ ν) y) x) -
        ∑ ν : Fin D, partialDeriv ν (fun y ↦
          currentRemPart jCoeff a ⟨i.1 + 1, by omega⟩ (Fin.snoc μ ν) y) x := by
  simpa [i.2] using rewritten_jet_coeff_sym_nat hmP hf_sym hj hj_pref hinv a i.1 (by omega) μ x

/-- Rewritten system in the intermediate regime `m ≤ i < P`. -/
theorem rewritten_jet_coeff_sym_high {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : SymCoeff D N A m} {jCoeff : CurrentCoeff D A P}
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (i : Fin (P - m)) (μ : Fin (m + i.1 + 1) → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    currentSymPart jCoeff a ⟨m + i.1, by omega⟩ μ x =
      -(∑ ν : Fin D, partialDeriv ν (fun y ↦
        currentSymPart jCoeff a ⟨m + i.1 + 1, by omega⟩ (Fin.snoc μ ν) y) x) -
      ∑ ν : Fin D, partialDeriv ν (fun y ↦
        currentRemPart jCoeff a ⟨m + i.1 + 1, by omega⟩ (Fin.snoc μ ν) y) x := by
  simpa [show ¬m + i.1 < m by omega] using
    rewritten_jet_coeff_sym_nat hmP hf_sym hj hj_pref hinv a (m + i.1) (by omega) μ x

/-- Rewritten system at top order `i = P`: `j_a^{(μ_P … μ_0)} = 0`. -/
theorem rewritten_jet_coeff_sym_top {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : SymCoeff D N A m} {jCoeff : CurrentCoeff D A P}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (μ : Fin (P + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    currentSymPart jCoeff a ⟨P, Nat.lt_succ_self P⟩ μ x = 0 :=
  jet_coeff_sym_top_of_local_invariance hmP hj hinv a μ x

end Papers.arxiv_2508_10540
