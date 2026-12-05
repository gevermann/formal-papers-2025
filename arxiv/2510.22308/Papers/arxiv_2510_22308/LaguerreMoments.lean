module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_22308.BipartiteMatchings
public import Papers.arxiv_2510_22308.LueMoments

import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Laguerre Orthogonal Ensemble Moments, Bipartite Ribbon Graphs, and Genus Expansions

Formalization of the Laguerre orthogonal ensemble (LOE) moment Euler-genus expansion from
Section 1.1, its Section 3 `1/N` and `1/N²` asymptotic expansions, and exact
low-order evaluations and non-vacuity witnesses from Rahman, Munoz George, and Mingo
(`arXiv:2510.22308`, 2025-10-25). Together with the re-exported modules
`Papers.arxiv_2510_22308.LueMoments` and `Papers.arxiv_2510_22308.BipartiteMatchings`, this
module provides all Laguerre ensemble moment expansions of the paper.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- `loeMoment`, `loeMoment_def`, `loeMoment_zero`: LOE matrix moments `E[Tr(W ^ n)]` and `n = 0`
  evaluation.
- `loeMoment_eq_sum_bipartite`, `loeMoment_genus_expansion`: bivariate polynomial expansion and
  Euler-genus expansion in terms of bipartite orientable (`ã_{k/2,p}(n)`) and
  non-orientable (`b̃_{k,p}(n)`) ribbon graphs.
- `loeMoment_asymptotic_expansion_one_div_N`, `loeMoment_asymptotic_expansion_one_div_N_sq`:
  Section 3 `1/N` and `1/N²` `Asymptotics.IsBigO` expansions.
- `loeMoment_one`, `loeMoment_two`, `loeMoment_fin_two_witness`: exact `n = 1` and `n = 2` LOE
  moments and `M = 2, N = 2` non-vacuity witness.

## Source correspondence

- `AnnularPairings.tex`:
  - Section 1.1 (lines 244–261), `\label{prop4}`: `loeMoment`, `loeMoment_eq_sum_bipartite`,
    `loeMoment_genus_expansion`.
  - Section 3 (`\label{s3}`, lines 859–866): `loeMoment_asymptotic_expansion_one_div_N`,
    `loeMoment_asymptotic_expansion_one_div_N_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_22308

open Equiv Equiv.Perm Finset MeasureTheory TauCeti
open scoped BigOperators

/-! ### Internal Orbit-Count, Hypermap-Bound, and Asymptotic Helpers -/

section Helpers

private lemma isBigO_tail_zpow {𝕜 : Type*} [RCLike 𝕜] (s : Finset ℕ) (coeff : ℕ → 𝕜)
    (exp : ℕ → ℤ) (B : ℤ) (hB : ∀ k ∈ s, exp k ≤ B) :
    (fun N : ℕ ↦ ∑ k ∈ s, coeff k * (N : 𝕜) ^ (exp k)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ B := by
  refine Asymptotics.IsBigO.of_bound (∑ k ∈ s, ‖coeff k‖) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ B := by positivity
  calc
    ‖∑ k ∈ s, coeff k * (N : 𝕜) ^ (exp k)‖
        ≤ ∑ k ∈ s, ‖coeff k * (N : 𝕜) ^ (exp k)‖ := norm_sum_le _ _
    _ = ∑ k ∈ s, ‖coeff k‖ * (N : ℝ) ^ (exp k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_mul, norm_zpow, RCLike.norm_natCast]
    _ ≤ ∑ k ∈ s, ‖coeff k‖ * (N : ℝ) ^ B := by
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact zpow_le_zpow_right₀ hN1 (hB k hk)
    _ = (∑ k ∈ s, ‖coeff k‖) * (N : ℝ) ^ B := (Finset.sum_mul _ _ _).symm
    _ = (∑ k ∈ s, ‖coeff k‖) * ‖(N : ℝ) ^ B‖ := by rw [Real.norm_of_nonneg hN0]

private lemma orbitCount_subtype_add {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (P : α → Prop) (hP : ∀ x, P (σ x) ↔ P x) :
    TauCeti.orbitCount (σ.subtypePerm hP) +
      TauCeti.orbitCount (σ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hP x)) =
      TauCeti.orbitCount σ := by
  classical
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ α := Equiv.sumCompl P
  have hσe : e.permCongr (Equiv.Perm.sumCongr (σ.subtypePerm hP)
      (σ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hP x))) = σ := by
    ext x
    by_cases hx : P x <;> simp [e, Equiv.permCongr_apply, hx]
  rw [← Equiv.Perm.orbitCount_sumCongr, ← Equiv.orbitCount_permCongr e, hσe]

private lemma val_finRotate_eq_ite {m : ℕ} (i : Fin m) :
    (finRotate m i : ℕ) = if i.1 + 1 = m then 0 else i.1 + 1 := by
  cases m with
  | zero => exact i.elim0
  | succ k =>
    by_cases h : i.1 + 1 = k + 1
    · have hl : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hl, finRotate_last]
      simp
    · have hlt : i.1 < k := by omega
      have heq : (⟨i.1, hlt.trans_le k.le_succ⟩ : Fin (k + 1)) = i := rfl
      rw [← heq, finRotate_of_lt hlt]
      simp
      omega

private lemma inv_eq_self_of_isPerfectMatching {α : Type*} {π : Equiv.Perm α}
    (hπ : TauCeti.IsPerfectMatching π) : π⁻¹ = π :=
  inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hπ.apply_apply x])

private lemma perm_mapsTo_iff_of_involutive {α : Type*} {π : Equiv.Perm α}
    (hπ : Function.Involutive π) (P : α → Prop) (hP : ∀ x, P x → P (π x)) (x : α) :
    P (π x) ↔ P x :=
  ⟨fun hx ↦ hπ x ▸ hP (π x) hx, hP x⟩

private lemma isPerfectMatching_subtypePerm {α : Type*} {σ : Equiv.Perm α}
    (hσ : TauCeti.IsPerfectMatching σ) {P : α → Prop} (hP : ∀ x, P (σ x) ↔ P x) :
    TauCeti.IsPerfectMatching (σ.subtypePerm hP) :=
  TauCeti.isPerfectMatching_iff.2
    ⟨fun x ↦ Subtype.ext (hσ.apply_apply x.1), fun x h ↦ hσ.apply_ne x.1 (congrArg Subtype.val h)⟩

private lemma orbitCount_subtypePerm_congr {α : Type*} {σ₁ σ₂ : Equiv.Perm α}
    {P : α → Prop} (h : σ₁ = σ₂) (h1 : ∀ x, P (σ₁ x) ↔ P x) (h2 : ∀ x, P (σ₂ x) ↔ P x) :
    TauCeti.orbitCount (σ₁.subtypePerm h1) = TauCeti.orbitCount (σ₂.subtypePerm h2) := by
  subst h
  rfl

private lemma ite_and_one_zero {𝕂 : Type*} [MulZeroOneClass 𝕂] (P Q : Prop) [Decidable P]
    [Decidable Q] [Decidable (P ∧ Q)] :
    (if P ∧ Q then (1 : 𝕂) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma exists_unique_orientableHypermaps_of_pos {n : ℕ} (hn : 0 < n)
    (π : Equiv.Perm (Fin n)) :
    ∃! gp : ℕ × ℕ, π ∈ orientableHypermaps gp.1 gp.2 n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hrot : TauCeti.orbitCount (finRotate n) = 1 := by
    simp [TauCeti.orbitCount_finRotate, hn.ne']
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.1 ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have htop : permToFinpartition (finRotate n) = ⊤ :=
    (Finpartition.card_parts_eq_one_iff hne).1 (by rw [card_parts_permToFinpartition, hrot])
  have hcard1 :
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {π, finRotate n}) (Fin n)) = 1 := by
    rw [← sup_permToFinpartition_eq_top_iff_card_orbits, htop, sup_top_eq]
  have hineq := hypermap_euler_ineq_natCard π (finRotate n)
  have heven := even_eulerDefect_natCard π (finRotate n)
  rw [hcard1, hrot, Fintype.card_fin] at hineq heven
  rcases heven with ⟨g, hg⟩
  refine ⟨(g, TauCeti.orbitCount π), ⟨rfl, by omega⟩, fun ⟨g', p'⟩ ⟨hp', hg'⟩ ↦ ?_⟩
  ext <;> dsimp only <;> omega

private lemma mem_orientableHypermaps_bounds {g p n : ℕ} (hn : 0 < n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ orientableHypermaps g p n) :
    g ≤ n / 2 ∧ 1 ≤ p ∧ p ≤ n ∧ p + 2 * g ≤ n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp1 : 1 ≤ TauCeti.orbitCount π := Equiv.Perm.orbitCount_pos π
  have hpn : TauCeti.orbitCount π ≤ n := by
    simpa [Nat.card_eq_fintype_card] using π.orbitCount_le_card
  have hrot1 : 1 ≤ TauCeti.orbitCount (π⁻¹ * finRotate n) :=
    Equiv.Perm.orbitCount_pos (π⁻¹ * finRotate n)
  rcases hπ with ⟨rfl, hg⟩
  omega

private lemma card_bipartiteOrientableRibbonGraphs_eq_zero_of_le {g p n : ℕ} (hn : 0 < n)
    (hg : n ≤ 2 * g) : Fintype.card (bipartiteOrientableRibbonGraphs g p n) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨π, hπ⟩ ↦ ?_⟩
  obtain ⟨_, _, _, hle⟩ :=
    mem_orientableHypermaps_bounds hn (bipartiteOrientableEquivHypermap g p n ⟨π, hπ⟩).2
  omega

end Helpers

/-! ### LOE Moments and Bipartite Ribbon Graphs -/

section LOE

/-- The `n`-th moment `E[Tr(W ^ n)]` of the `(M, N)` Laguerre orthogonal ensemble
(`loeMeasure M N`). -/
@[expose] noncomputable def loeMoment (M N n : ℕ) : ℝ :=
  ∫ W : Matrix (Fin N) (Fin N) ℝ, (W ^ n).trace ∂(loeMeasure M N)

/-- Definitional formula for `loeMoment`. -/
theorem loeMoment_def (M N n : ℕ) :
    loeMoment M N n = ∫ W : Matrix (Fin N) (Fin N) ℝ, (W ^ n).trace ∂(loeMeasure M N) :=
  rfl

/-- At `n = 0`, `loeMoment M N 0 = N` since `Tr(I_N) = N` and `loeMeasure M N` is a probability
measure. -/
@[simp]
theorem loeMoment_zero (M N : ℕ) : loeMoment M N 0 = (N : ℝ) := by
  simp [loeMoment, Matrix.trace_one]

private lemma even_finRotate_two_mul {n : ℕ} (a : Fin (2 * n)) :
    Even (finRotate (2 * n) a).1 ↔ ¬ Even a.1 := by
  rw [val_finRotate_eq_ite]
  split_ifs with h
  · have hn : 0 < n := by omega
    simp [Nat.not_even_iff_odd.2 (⟨n - 1, by omega⟩ : Odd a.1)]
  · simp [Nat.even_add_one]

private lemma even_finRotate_symm_two_mul {n : ℕ} (a : Fin (2 * n)) :
    Even ((finRotate (2 * n)).symm a).1 ↔ ¬ Even a.1 := by
  have h := even_finRotate_two_mul ((finRotate (2 * n)).symm a)
  rw [Equiv.apply_symm_apply] at h
  exact ⟨fun h1 h2 ↦ (h.mp h2) h1, fun h1 ↦ by_contra fun h2 ↦ h1 (h.mpr h2)⟩

private lemma odd_to_even_bijection {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1) (a : Fin (2 * n)) :
    Even (π a).1 ↔ Odd a.1 := by
  let sOdd := (Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ Odd x.1
  let sEven := (Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ Even x.1
  have hcardOdd : sOdd.card = n := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (oddFinEquiv n)).symm.trans (Fintype.card_fin n)
  have hcardEven : sEven.card = n := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (evenFinEquiv n)).symm.trans (Fintype.card_fin n)
  have hsub : sOdd.image π ⊆ sEven := fun y hy ↦ by
    rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hodd z (Finset.mem_filter.1 hz).2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ π.injective, hcardOdd, hcardEven])
  refine ⟨fun hπa ↦ ?_, hodd a⟩
  have hm : π a ∈ sOdd.image π := by rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hπa⟩
  rcases Finset.mem_image.1 hm with ⟨z, hz, hza⟩
  rw [← π.injective hza]
  exact (Finset.mem_filter.1 hz).2

private lemma isPosBlack_embedOrientable_iff {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1)
    (x : Fin (2 * n) × Bool) :
    isPosBlack n (embedOrientable π x) ↔ isPosBlack n x := by
  rcases x with ⟨a, (_ | _)⟩
  · have hbij := odd_to_even_bijection hodd a
    simp only [isPosBlack_iff, embedOrientable_apply, Bool.not_false, Bool.true_eq, Bool.false_eq,
      decide_eq_true_eq, decide_eq_false_iff_not, ← Nat.not_even_iff_odd] at hbij ⊢
    exact hbij
  · have hbij := odd_to_even_bijection hodd a
    simp only [isPosBlack_iff, embedOrientable_apply, Bool.not_true, Bool.false_eq, Bool.true_eq,
      decide_eq_false_iff_not, decide_eq_true_eq]
    exact (not_congr hbij).trans Nat.not_odd_iff_even

private lemma orbitCount_tau2_mul_embedOrientable_split {g p n : ℕ}
    {π : Equiv.Perm (Fin (2 * n))} (hπ : π ∈ bipartiteOrientableRibbonGraphs g p n) :
    ∃ hpresW : (∀ x, isPosWhite n ((tau2 (2 * n) * embedOrientable π) x) ↔ isPosWhite n x),
    ∃ hpresB : (∀ x, isPosBlack n ((tau2 (2 * n) * embedOrientable π) x) ↔ isPosBlack n x),
      TauCeti.orbitCount ((tau2 (2 * n) * embedOrientable π).subtypePerm hpresW) = 2 * p ∧
        TauCeti.orbitCount ((tau2 (2 * n) * embedOrientable π).subtypePerm hpresB) =
          2 * (n + 1 - p - 2 * g) := by
  have hmem := (mem_bipartiteOrientableRibbonGraphs_iff).1 hπ
  have hpos := (pos_and_even_of_mem_orientableRibbonGraphs hmem.1).1
  have hn : 0 < n := by omega
  have hpm := hmem.1.1
  have hodd := hmem.2.1
  have hinvπ : π⁻¹ = π := inv_eq_self_of_isPerfectMatching hpm
  have hB_iff := isPosBlack_embedOrientable_iff hodd
  have hB : ∀ x, isPosBlack n x → isPosBlack n (embedOrientable π x) := fun x ↦ (hB_iff x).2
  have hpresW := isPosWhite_tau2_mul_iff_of_black hB
  have hpresB : ∀ x, isPosBlack n ((tau2 (2 * n) * embedOrientable π) x) ↔ isPosBlack n x :=
    fun x ↦ (isPosBlack_tau2_iff n _).trans (hB_iff x)
  let ρ := tau2 (2 * n) * embedOrientable π
  let ρW := ρ.subtypePerm hpresW
  have hP_snd : ∀ x : {x // isPosWhite n x},
      (ρW x).1.2 = false ↔ x.1.2 = false := by
    rintro ⟨⟨a, (_ | _)⟩, hx⟩ <;> simp [ρ, ρW, Equiv.Perm.mul_apply]
  have hsplitW := orbitCount_subtype_add ρW (fun x ↦ x.1.2 = false) hP_snd
  have hp_eq : TauCeti.orbitCount
      ((π⁻¹ * finRotate (2 * n)).subtypePerm (even_inv_mul_finRotate_iff_of_odd hodd)) = p :=
    hmem.2.2 (even_inv_mul_finRotate_iff_of_odd hodd)
  let eF : {x : {x // isPosWhite n x} // x.1.2 = false} ≃ {a : Fin (2 * n) // Even a.1} :=
    { toFun := fun x ↦ ⟨x.1.1.1, by
        have hw := x.1.2
        rw [isPosWhite_iff, isPosBlack_iff, x.2] at hw
        simpa using hw⟩
      invFun := fun a ↦ ⟨⟨(a.1, false), by simp [isPosWhite_iff, isPosBlack_iff, a.2]⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨a, (_ | _)⟩, hw⟩, hx⟩
        · rfl
        · exfalso; simp at hx
      right_inv := fun ⟨a, ha⟩ ↦ rfl }
  have hconjF : eF.permCongr (ρW.subtypePerm (p := fun x ↦ x.1.2 = false) hP_snd) =
      ((π⁻¹ * finRotate (2 * n)).subtypePerm (even_inv_mul_finRotate_iff_of_odd hodd))⁻¹ := by
    ext1 a
    apply Subtype.ext
    simp only [eF, ρW, ρ, Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply,
      Equiv.Perm.mul_apply, embedOrientable_apply, Equiv.Perm.inv_def]
    change (finRotate (2 * n)).symm (π a.1) = ((finRotate (2 * n))⁻¹ * π) a.1
    simp [Equiv.Perm.mul_apply]
  have hcF : TauCeti.orbitCount (ρW.subtypePerm (p := fun x ↦ x.1.2 = false) hP_snd) = p := by
    rw [← Equiv.orbitCount_permCongr eF, hconjF, Equiv.Perm.orbitCount_inv, hp_eq]
  let eT : {x : {x // isPosWhite n x} // ¬ x.1.2 = false} ≃ {a : Fin (2 * n) // Even a.1} :=
    { toFun := fun x ↦ ⟨(finRotate (2 * n)).symm x.1.1.1, by
        have hw := x.1.2
        have hb : x.1.1.2 = true := by cases h : x.1.1.2 <;> simp_all [x.2]
        rw [isPosWhite_iff, isPosBlack_iff, hb] at hw
        exact (even_finRotate_symm_two_mul _).2 (by simpa using hw)⟩
      invFun := fun a ↦ ⟨⟨(finRotate (2 * n) a.1, true), by
        have hodd_r : ¬ Even (finRotate (2 * n) a.1).1 :=
          (even_finRotate_two_mul a.1).not.2 (not_not.2 a.2)
        simpa [isPosWhite_iff, isPosBlack_iff] using hodd_r⟩, by simp⟩
      left_inv := by
        rintro ⟨⟨⟨a, (_ | _)⟩, hw⟩, hx⟩
        · exact absurd rfl hx
        · apply Subtype.ext; apply Subtype.ext
          change (finRotate (2 * n) ((finRotate (2 * n)).symm a), true) = (a, true)
          exact Prod.ext (Equiv.apply_symm_apply (finRotate (2 * n)) a) rfl
      right_inv := fun ⟨a, ha⟩ ↦
        Subtype.ext (Equiv.symm_apply_apply (finRotate (2 * n)) a) }
  have hconjT : eT.permCongr
      (ρW.subtypePerm (p := fun x ↦ ¬ x.1.2 = false) fun x ↦ not_congr (hP_snd x)) =
      (π⁻¹ * finRotate (2 * n)).subtypePerm (even_inv_mul_finRotate_iff_of_odd hodd) := by
    ext1 a
    apply Subtype.ext
    change (finRotate (2 * n)).symm
        (tau2 (2 * n) (embedOrientable π (finRotate (2 * n) a.1, true))).1 =
      (π⁻¹ * finRotate (2 * n)) a.1
    rw [embedOrientable_apply, Bool.not_true, tau2_apply_false, Equiv.symm_apply_apply,
      Equiv.Perm.mul_apply, hinvπ]
  have hcT : TauCeti.orbitCount
      (ρW.subtypePerm (p := fun x ↦ ¬ x.1.2 = false) fun x ↦ not_congr (hP_snd x)) = p := by
    rw [← Equiv.orbitCount_permCongr eT, hconjT, hp_eq]
  have hcW : TauCeti.orbitCount ρW = 2 * p := by
    rw [← hsplitW, hcF, hcT]
    omega
  have hsplitAll := orbitCount_subtype_add ρ (isPosWhite n) hpresW
  have hρ_orb : TauCeti.orbitCount ρ = 2 * (n + 1 - 2 * g) := by
    rw [orbitCount_tau2_mul_embedOrientable hpm]
    have h2 := hmem.1.2
    rw [Nat.mul_div_right _ two_pos] at h2
    omega
  have hB_eq : TauCeti.orbitCount (ρ.subtypePerm (p := fun x ↦ ¬ isPosWhite n x)
      fun x ↦ not_congr (hpresW x)) = TauCeti.orbitCount (ρ.subtypePerm hpresB) := by
    let eWB : {x // ¬ isPosWhite n x} ≃ {x // isPosBlack n x} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [isPosWhite_iff]
    rw [← Equiv.orbitCount_permCongr eWB]
    rfl
  have hle : p + 2 * g ≤ n := by
    have hhyp := (mem_bipartiteOrientableRibbonGraphs_iff_perm ⟨π, hpm, hodd⟩).1 hπ
    exact (mem_orientableHypermaps_bounds hn hhyp).2.2.2
  refine ⟨hpresW, hpresB, hcW, ?_⟩
  change TauCeti.orbitCount (ρ.subtypePerm hpresW) = 2 * p at hcW
  rw [← hB_eq]
  omega

private lemma mem_bipartiteNonorientableRibbonGraphs_bounds {k p n : ℕ}
    {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)} (hτ₁ : τ₁ ∈ bipartiteNonorientableRibbonGraphs k p n) :
    0 < n ∧ 1 ≤ k ∧ k ≤ n ∧ 1 ≤ p ∧ p ≤ n ∧ p + k ≤ n ∧
      ∃ hpresB : (∀ x, isPosBlack n ((tau2 (2 * n) * τ₁) x) ↔ isPosBlack n x),
        TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm hpresB) = 2 * (n + 1 - p - k) := by
  have hmem := (mem_bipartiteNonorientableRibbonGraphs_iff).1 hτ₁
  have hpos := (pos_and_even_of_mem_nonorientableRibbonGraphs hmem.1).1
  have hn : 0 < n := by omega
  have hpm := hmem.1.1
  have hB_iff := perm_mapsTo_iff_of_involutive hpm.involutive (isPosBlack n) hmem.2.1
  have hpresW := isPosWhite_tau2_mul_iff_of_black hmem.2.1
  have hpresB : ∀ x, isPosBlack n ((tau2 (2 * n) * τ₁) x) ↔ isPosBlack n x :=
    fun x ↦ (isPosBlack_tau2_iff n _).trans (hB_iff x)
  let τ₁B : Equiv.Perm {x // isPosBlack n x} := τ₁.subtypePerm hB_iff
  let τ₂B : Equiv.Perm {x // isPosBlack n x} := (tau2 (2 * n)).subtypePerm (isPosBlack_tau2_iff n)
  have hτ₁B : TauCeti.IsPerfectMatching τ₁B := isPerfectMatching_subtypePerm hpm hB_iff
  have hτ₂B : TauCeti.IsPerfectMatching τ₂B :=
    isPerfectMatching_subtypePerm (isPerfectMatching_tau2 (2 * n)) (isPosBlack_tau2_iff n)
  have hprodB : τ₂B * τ₁B = (tau2 (2 * n) * τ₁).subtypePerm hpresB := by ext1 x; rfl
  obtain ⟨q, hq⟩ := hτ₂B.even_orbitCount_mul hτ₁B
  rw [hprodB] at hq
  have _ : Nonempty {x // isPosBlack n x} :=
    ⟨⟨(⟨0, by omega⟩, true), by simp [isPosBlack_iff]⟩⟩
  have _ : Nonempty {x // isPosWhite n x} :=
    ⟨⟨(⟨0, by omega⟩, false), by simp [isPosWhite_iff, isPosBlack_iff]⟩⟩
  have hposB : 0 < TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm hpresB) :=
    Equiv.Perm.orbitCount_pos _
  have hposW : 0 < TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm hpresW) :=
    Equiv.Perm.orbitCount_pos _
  have hcW : TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm hpresW) = 2 * p :=
    hmem.2.2 hpresW
  have hsplit := orbitCount_subtype_add (tau2 (2 * n) * τ₁) (isPosWhite n) hpresW
  have hB_eq : TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm (p := fun x ↦ ¬ isPosWhite n x)
      fun x ↦ not_congr (hpresW x)) =
      TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm hpresB) := by
    let eWB : {x // ¬ isPosWhite n x} ≃ {x // isPosBlack n x} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [isPosWhite_iff]
    rw [← Equiv.orbitCount_permCongr eWB]
    rfl
  rw [hB_eq, hcW] at hsplit
  have hcnt := hmem.1.2.2.2.2
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hemp := nonorientableRibbonGraphs_zero_eq_empty (2 * n)
    have hmem0 := hmem.1
    rw [hemp] at hmem0
    exact hmem0
  refine ⟨hn, hk1, by omega, by omega, by omega, by omega, hpresB, ?_⟩
  omega

private lemma loeMoment_eq_sum_matching (M N : ℕ) {n : ℕ} (hn : 0 < n) :
    loeMoment M N n =
      (2 : ℝ)⁻¹ ^ n * ∑ σ : TauCeti.PerfectMatching (Fin (2 * n)),
        (M : ℝ) ^ (TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm
          fun x ↦ (isPosWhite_tau2_iff n _).trans (isPosWhite_bipartiteTau1OfMatching_iff σ x)) /
          2) *
        (N : ℝ) ^ (TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm
          fun x ↦ (isPosBlack_tau2_iff n _).trans (isPosBlack_bipartiteTau1OfMatching_iff σ x)) /
          2) := by
  classical
  rw [loeMoment_def]
  have htrace : (fun W : Matrix (Fin N) (Fin N) ℝ ↦ (W ^ n).trace) =
      fun W ↦ ∑ i : Fin n → Fin N, ∏ u : Fin n, W (i u) (i (finRotate n u)) := by
    ext W
    exact Matrix.trace_pow_eq_sum_prod W hn.ne'
  rw [htrace, integral_finsetSum Finset.univ fun i _ ↦
    integrable_prod_loe_entry M N Finset.univ i (fun u ↦ i (finRotate n u))]
  simp_rw [integral_prod_loe_entry_rotate, ← Finset.mul_sum]
  have hcomm1 : ∀ i : Fin n → Fin N,
      (∑ j : Fin n → Fin M, ∑ π : TauCeti.PerfectMatching (Fin (2 * n)),
        if ∀ k : Fin (2 * n),
            j (finProdFinEquiv.symm k).2 = j (finProdFinEquiv.symm (π.val k)).2 ∧
            (if (finProdFinEquiv.symm k).1 = 0 then i (finProdFinEquiv.symm k).2
              else i (finRotate n (finProdFinEquiv.symm k).2)) =
            (if (finProdFinEquiv.symm (π.val k)).1 = 0 then i (finProdFinEquiv.symm (π.val k)).2
              else i (finRotate n (finProdFinEquiv.symm (π.val k)).2))
        then (1 : ℝ) else 0) =
      ∑ π : TauCeti.PerfectMatching (Fin (2 * n)), ∑ j : Fin n → Fin M,
        if ∀ k : Fin (2 * n),
            j (finProdFinEquiv.symm k).2 = j (finProdFinEquiv.symm (π.val k)).2 ∧
            (if (finProdFinEquiv.symm k).1 = 0 then i (finProdFinEquiv.symm k).2
              else i (finRotate n (finProdFinEquiv.symm k).2)) =
            (if (finProdFinEquiv.symm (π.val k)).1 = 0 then i (finProdFinEquiv.symm (π.val k)).2
              else i (finRotate n (finProdFinEquiv.symm (π.val k)).2))
        then (1 : ℝ) else 0 := fun _ ↦ Finset.sum_comm
  simp_rw [hcomm1]
  rw [Finset.sum_comm]
  have hcomm2 : ∀ π : TauCeti.PerfectMatching (Fin (2 * n)),
      (∑ i : Fin n → Fin N, ∑ j : Fin n → Fin M,
        if ∀ k : Fin (2 * n),
            j (finProdFinEquiv.symm k).2 = j (finProdFinEquiv.symm (π.val k)).2 ∧
            (if (finProdFinEquiv.symm k).1 = 0 then i (finProdFinEquiv.symm k).2
              else i (finRotate n (finProdFinEquiv.symm k).2)) =
            (if (finProdFinEquiv.symm (π.val k)).1 = 0 then i (finProdFinEquiv.symm (π.val k)).2
              else i (finRotate n (finProdFinEquiv.symm (π.val k)).2))
        then (1 : ℝ) else 0) =
      ∑ j : Fin n → Fin M, ∑ i : Fin n → Fin N,
        if ∀ k : Fin (2 * n),
            j (finProdFinEquiv.symm k).2 = j (finProdFinEquiv.symm (π.val k)).2 ∧
            (if (finProdFinEquiv.symm k).1 = 0 then i (finProdFinEquiv.symm k).2
              else i (finRotate n (finProdFinEquiv.symm k).2)) =
            (if (finProdFinEquiv.symm (π.val k)).1 = 0 then i (finProdFinEquiv.symm (π.val k)).2
              else i (finRotate n (finProdFinEquiv.symm (π.val k)).2))
        then (1 : ℝ) else 0 := fun _ ↦ Finset.sum_comm
  simp_rw [hcomm2]
  congr 1
  let e : Fin (2 * n) ≃ Fin (2 * n) := finProdFinEquiv.symm.trans (bipHalfEquiv n)
  refine Fintype.sum_equiv (TauCeti.PerfectMatching.congr e) _ _ fun π ↦ ?_
  set σ := TauCeti.PerfectMatching.congr e π
  have heqv (j : Fin n → Fin M) (i : Fin n → Fin N) :
      (∀ k : Fin (2 * n),
          j (finProdFinEquiv.symm k).2 = j (finProdFinEquiv.symm (π.val k)).2 ∧
          (if (finProdFinEquiv.symm k).1 = 0 then i (finProdFinEquiv.symm k).2
            else i (finRotate n (finProdFinEquiv.symm k).2)) =
          (if (finProdFinEquiv.symm (π.val k)).1 = 0 then i (finProdFinEquiv.symm (π.val k)).2
            else i (finRotate n (finProdFinEquiv.symm (π.val k)).2))) ↔
        (∀ a : Fin (2 * n), j (bipWhiteIdx n a) = j (bipWhiteIdx n (σ.val a))) ∧
        (∀ a : Fin (2 * n), i (bipBlackIdx n a) = i (bipBlackIdx n (σ.val a))) := by
    have hstep : ∀ a : Fin (2 * n),
        (finProdFinEquiv.symm (e.symm a)).2 = bipWhiteIdx n a ∧
        (if (finProdFinEquiv.symm (e.symm a)).1 = 0 then (finProdFinEquiv.symm (e.symm a)).2
          else finRotate n (finProdFinEquiv.symm (e.symm a)).2) = bipBlackIdx n a := fun a ↦ by
      have hp : finProdFinEquiv.symm (e.symm a) = (bipHalfEquiv n).symm a := by
        simp [e]
      rw [hp]
      refine ⟨?_, ?_⟩
      · conv_rhs => rw [← (bipHalfEquiv n).apply_symm_apply a]
        exact (bipWhiteIdx_bipHalfEquiv n _).symm
      · conv_rhs => rw [← (bipHalfEquiv n).apply_symm_apply a]
        exact (bipBlackIdx_bipHalfEquiv n _).symm
    have hσ_apply (k : Fin (2 * n)) : e (π.val k) = σ.val (e k) :=
      (TauCeti.PerfectMatching.congr_val_apply_apply e π k).symm
    constructor
    · intro h
      refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
      · have hk := (h (e.symm a)).1
        have h1 := (hstep a).1
        have h2 := (hstep (σ.val a)).1
        have hπk : e.symm (σ.val a) = π.val (e.symm a) := by
          apply e.injective
          rw [e.apply_symm_apply, hσ_apply, e.apply_symm_apply]
        rw [hπk] at h2
        rw [← h1, ← h2]
        exact hk
      · have hk := (h (e.symm a)).2
        have h1 := (hstep a).2
        have h2 := (hstep (σ.val a)).2
        have hπk : e.symm (σ.val a) = π.val (e.symm a) := by
          apply e.injective
          rw [e.apply_symm_apply, hσ_apply, e.apply_symm_apply]
        rw [hπk] at h2
        have hb1 : (if (finProdFinEquiv.symm (e.symm a)).1 = 0
            then i (finProdFinEquiv.symm (e.symm a)).2
            else i (finRotate n (finProdFinEquiv.symm (e.symm a)).2)) = i (bipBlackIdx n a) := by
          rw [← h1]; split_ifs <;> rfl
        have hb2 : (if (finProdFinEquiv.symm (π.val (e.symm a))).1 = 0
            then i (finProdFinEquiv.symm (π.val (e.symm a))).2
            else i (finRotate n (finProdFinEquiv.symm (π.val (e.symm a))).2)) =
            i (bipBlackIdx n (σ.val a)) := by
          rw [← h2]; split_ifs <;> rfl
        rw [← hb1, ← hb2]
        exact hk
    · rintro ⟨hj, hi⟩ k
      have h1 := hstep (e k)
      have h2 := hstep (e (π.val k))
      simp only [Equiv.symm_apply_apply] at h1 h2
      refine ⟨?_, ?_⟩
      · rw [h1.1, h2.1, hσ_apply k]
        exact hj (e k)
      · have hb1 : (if (finProdFinEquiv.symm k).1 = 0
            then i (finProdFinEquiv.symm k).2
            else i (finRotate n (finProdFinEquiv.symm k).2)) = i (bipBlackIdx n (e k)) := by
          rw [← h1.2]; split_ifs <;> rfl
        have hb2 : (if (finProdFinEquiv.symm (π.val k)).1 = 0
            then i (finProdFinEquiv.symm (π.val k)).2
            else i (finRotate n (finProdFinEquiv.symm (π.val k)).2)) =
            i (bipBlackIdx n (e (π.val k))) := by
          rw [← h2.2]; split_ifs <;> rfl
        rw [hb1, hb2, hσ_apply k]
        exact hi (e k)
  have hsumW : (∑ j : Fin n → Fin M,
      if ∀ a : Fin (2 * n), j (bipWhiteIdx n a) = j (bipWhiteIdx n (σ.val a))
      then (1 : ℝ) else 0) =
      (M : ℝ) ^ (TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm
        fun x ↦ (isPosWhite_tau2_iff n _).trans (isPosWhite_bipartiteTau1OfMatching_iff σ x)) /
        2) :=
    sum_ite_white_eq_pow σ _
  have hsumB : (∑ i : Fin n → Fin N,
      if ∀ a : Fin (2 * n), i (bipBlackIdx n a) = i (bipBlackIdx n (σ.val a))
      then (1 : ℝ) else 0) =
      (N : ℝ) ^ (TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm
        fun x ↦ (isPosBlack_tau2_iff n _).trans (isPosBlack_bipartiteTau1OfMatching_iff σ x)) /
        2) :=
    sum_ite_black_eq_pow σ _
  rw [← hsumW, ← hsumB]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have heqv' := heqv j i
  change (if ∀ k : Fin (2 * n),
        j (finProdFinEquiv.symm k).2 = j (finProdFinEquiv.symm (π.val k)).2 ∧
        (if (finProdFinEquiv.symm k).1 = 0 then i (finProdFinEquiv.symm k).2
          else i (finRotate n (finProdFinEquiv.symm k).2)) =
        (if (finProdFinEquiv.symm (π.val k)).1 = 0 then i (finProdFinEquiv.symm (π.val k)).2
          else i (finRotate n (finProdFinEquiv.symm (π.val k)).2))
      then (1 : ℝ) else 0) =
    (if ∀ a : Fin (2 * n), j (bipWhiteIdx n a) = j (bipWhiteIdx n (σ.val a)) then (1 : ℝ) else 0) *
    (if ∀ a : Fin (2 * n), i (bipBlackIdx n a) = i (bipBlackIdx n (σ.val a)) then (1 : ℝ) else 0)
  rw [if_congr heqv' rfl rfl]
  exact ite_and_one_zero _ _

private lemma not_twisted_iff_odd_to_even {n : ℕ}
    (σ : TauCeti.PerfectMatching (Fin (2 * n))) :
    (¬ ∃ a : Fin (2 * n), (bipartiteTau1OfMatching σ (a, true)).2 = true) ↔
      ∀ a : Fin (2 * n), Odd a.1 → Even (σ.val a).1 := by
  have heqv (a : Fin (2 * n)) :
      (bipartiteTau1OfMatching σ (a, true)).2 = false ↔
        decide (Even a.1) ≠ decide (Even (σ.val a).1) := by
    rw [bipartiteTau1OfMatching_apply]
    dsimp only
    split_ifs with h <;> simp [h]
  constructor
  · intro h a ha
    have hfalse : (bipartiteTau1OfMatching σ (a, true)).2 = false := by
      cases hb : (bipartiteTau1OfMatching σ (a, true)).2
      · rfl
      · exact absurd ⟨a, hb⟩ h
    have hne := (heqv a).1 hfalse
    rw [decide_eq_false_iff_not.2 (Nat.not_even_iff_odd.2 ha)] at hne
    by_contra hnot_ev
    exact hne (decide_eq_false_iff_not.2 hnot_ev).symm
  · intro h ⟨a, ha⟩
    have hbij := odd_to_even_bijection h a
    have hne : decide (Even a.1) ≠ decide (Even (σ.val a).1) := by
      by_cases hev : Even a.1
      · have hodd : ¬ Even (σ.val a).1 := fun h1 ↦ Nat.not_even_iff_odd.2 (hbij.1 h1) hev
        simp [hev, hodd]
      · have hev' : Even (σ.val a).1 := hbij.2 (Nat.not_even_iff_odd.1 hev)
        simp [hev, hev']
    have hfalse := (heqv a).2 hne
    rw [hfalse] at ha
    exact Bool.false_ne_true ha

private lemma bipartiteTau1OfMatching_eq_embedOrientable {n : ℕ}
    {σ : TauCeti.PerfectMatching (Fin (2 * n))}
    (hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (σ.val a).1) :
    bipartiteTau1OfMatching σ = embedOrientable σ.val := by
  ext1 ⟨a, b⟩
  refine Prod.ext ?_ ?_
  · rw [bipartiteTau1OfMatching_fst, embedOrientable_apply]
  · have hbij := odd_to_even_bijection hodd a
    have hne : decide (Even a.1) ≠ decide (Even (σ.val a).1) := by
      by_cases hev : Even a.1
      · have hodd' : ¬ Even (σ.val a).1 := fun h1 ↦ Nat.not_even_iff_odd.2 (hbij.1 h1) hev
        simp [hev, hodd']
      · have hev' : Even (σ.val a).1 := hbij.2 (Nat.not_even_iff_odd.1 hev)
        simp [hev, hev']
    rw [bipartiteTau1OfMatching_apply, embedOrientable_apply]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

private lemma exists_unique_bipartiteNonorientable_of_twisted {n : ℕ} (hn : 0 < n)
    (σ : TauCeti.PerfectMatching (Fin (2 * n)))
    (htw : ∃ a : Fin (2 * n), (bipartiteTau1OfMatching σ (a, true)).2 = true) :
    ∃! kp : ℕ × ℕ, bipartiteTau1OfMatching σ ∈ bipartiteNonorientableRibbonGraphs kp.1 kp.2 n := by
  set τ₁ := bipartiteTau1OfMatching σ
  have hpm := isPerfectMatching_bipartiteTau1OfMatching σ
  have hcomm := tau0_mul_bipartiteTau1OfMatching_comm σ
  have hprod := isPerfectMatching_tau0_mul_bipartiteTau1OfMatching σ
  have hB : ∀ x, isPosBlack n x → isPosBlack n (τ₁ x) :=
    fun x hx ↦ (isPosBlack_bipartiteTau1OfMatching_iff σ x).2 hx
  have hlo : IsLocallyOrientableRibbonGraph τ₁ :=
    ⟨by omega, even_two_mul n, hpm, hcomm, hprod⟩
  set k := (ribbonSurfaceModel hlo).genus
  have hmem_nr : τ₁ ∈ nonorientableRibbonGraphs k (2 * n) :=
    (genus_ribbonSurfaceModel_nonorientable (k := k) hlo htw).2.2.2.1 rfl
  have hpresW := isPosWhite_tau2_mul_iff_of_black hB
  let τ₁W : Equiv.Perm {x // isPosWhite n x} :=
    τ₁.subtypePerm (isPosWhite_bipartiteTau1OfMatching_iff σ)
  let τ₂W : Equiv.Perm {x // isPosWhite n x} :=
    (tau2 (2 * n)).subtypePerm (isPosWhite_tau2_iff n)
  have hτ₁W : TauCeti.IsPerfectMatching τ₁W :=
    isPerfectMatching_subtypePerm hpm (isPosWhite_bipartiteTau1OfMatching_iff σ)
  have hτ₂W : TauCeti.IsPerfectMatching τ₂W :=
    isPerfectMatching_subtypePerm (isPerfectMatching_tau2 (2 * n)) (isPosWhite_tau2_iff n)
  have hprodW : τ₂W * τ₁W = (tau2 (2 * n) * τ₁).subtypePerm hpresW := by ext1 x; rfl
  obtain ⟨p, hp⟩ := hτ₂W.even_orbitCount_mul hτ₁W
  have hp' : TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm hpresW) = 2 * p := by
    rw [← hprodW, hp, two_mul]
  have hmem_bn : τ₁ ∈ bipartiteNonorientableRibbonGraphs k p n :=
    (mem_bipartiteNonorientableRibbonGraphs_iff).2 ⟨hmem_nr, hB, fun _ ↦ hp'⟩
  refine ⟨(k, p), hmem_bn, fun ⟨k', p'⟩ hmem' ↦ ?_⟩
  have hmem1 := (mem_bipartiteNonorientableRibbonGraphs_iff).1 hmem_bn
  have hmem2 := (mem_bipartiteNonorientableRibbonGraphs_iff).1 hmem'
  have hk_eq : k = k' := by
    have h1 := hmem1.1.2.2.2.2
    have h2 := hmem2.1.2.2.2.2
    dsimp only [τ₁] at h1 h2
    omega
  have hp_eq : p = p' := by
    have h1 := hmem1.2.2 hpresW
    have h2 := hmem2.2.2 hpresW
    dsimp only [τ₁] at h1 h2
    omega
  exact Prod.ext hk_eq.symm hp_eq.symm

/-- Bivariate polynomial expansion of `loeMoment M N n` for `0 < n` in terms of bipartite
orientable (`\tilde{a}_{k/2, p}(n)`) and non-orientable (`\tilde{b}_{k, p}(n)`) ribbon graphs. -/
theorem loeMoment_eq_sum_bipartite (M N : ℕ) {n : ℕ} (hn : 0 < n) :
    loeMoment M N n =
      (2 : ℝ)⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.Icc 1 n,
        (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - k) *
          ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
            else 0) +
           (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ)) := by
  classical
  rw [loeMoment_eq_sum_matching M N hn]
  congr 1
  let isTw : TauCeti.PerfectMatching (Fin (2 * n)) → Prop :=
    fun σ ↦ ∃ a : Fin (2 * n), (bipartiteTau1OfMatching σ (a, true)).2 = true
  let W_σ (σ : TauCeti.PerfectMatching (Fin (2 * n))) : ℝ :=
    (M : ℝ) ^ (TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm
      fun x ↦ (isPosWhite_tau2_iff n _).trans (isPosWhite_bipartiteTau1OfMatching_iff σ x)) / 2) *
    (N : ℝ) ^ (TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm
      fun x ↦ (isPosBlack_tau2_iff n _).trans (isPosBlack_bipartiteTau1OfMatching_iff σ x)) / 2)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isTw W_σ]
  -- 1. Untwisted part: orientable bipartite ribbon graphs
  have huntw_gp : ∀ σ ∈ Finset.univ.filter (fun σ ↦ ¬ isTw σ),
      ∃! gp : (g : Finset.range (n / 2 + 1)) × Finset.Icc 1 n,
        σ.val ∈ bipartiteOrientableRibbonGraphs gp.1.1 gp.2.1 n := fun σ hσ ↦ by
    have hodd := (not_twisted_iff_odd_to_even σ).1 (Finset.mem_filter.1 hσ).2
    let σ' : {π : Equiv.Perm (Fin (2 * n)) //
        TauCeti.IsPerfectMatching π ∧ ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1} :=
      ⟨σ.val, σ.prop, hodd⟩
    let π' := bipartiteOrientableMatchingEquivPerm n σ'
    obtain ⟨⟨g, p⟩, hmem, huniq⟩ := exists_unique_orientableHypermaps_of_pos hn π'
    obtain ⟨_, hp1, hpn, _⟩ := mem_orientableHypermaps_bounds hn hmem
    have hmem_b := (mem_bipartiteOrientableRibbonGraphs_iff_perm σ').2 hmem
    refine ⟨⟨⟨g, Finset.mem_range.2 (by omega)⟩, ⟨p, Finset.mem_Icc.2 ⟨hp1, hpn⟩⟩⟩,
      hmem_b, ?_⟩
    rintro ⟨⟨g', hg'⟩, ⟨p', hp'⟩⟩ hmem'
    have heq := huniq (g', p') ((mem_bipartiteOrientableRibbonGraphs_iff_perm σ').1 hmem')
    exact Sigma.ext (Subtype.ext (congrArg Prod.fst heq))
      (heq_of_eq (Subtype.ext (congrArg Prod.snd heq)))
  have huntw :
      (∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ isTw σ), W_σ σ) =
        ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.Icc 1 n,
          (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - k) *
            (if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
              else 0) := by
    let f : (Σ gp : (g : Finset.range (n / 2 + 1)) × Finset.Icc 1 n,
        bipartiteOrientableRibbonGraphs gp.1.1 gp.2.1 n) →
        ↥(Finset.univ.filter (fun σ ↦ ¬ isTw σ)) := fun x ↦
      have hmem := (mem_bipartiteOrientableRibbonGraphs_iff).1 x.2.2
      have hpm := (mem_orientableRibbonGraphs_iff.1 hmem.1).1
      ⟨⟨x.2.1, hpm⟩, Finset.mem_filter.2
        ⟨Finset.mem_univ _, (not_twisted_iff_odd_to_even ⟨x.2.1, hpm⟩).2 hmem.2.1⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun x y hxy ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
      · have h1 : x.2.1 = y.2.1 := congrArg (fun z ↦ z.1.1) hxy
        have hy : x.2.1 ∈ bipartiteOrientableRibbonGraphs y.1.1.1 y.1.2.1 n := h1 ▸ y.2.2
        have hmem_x := (mem_bipartiteOrientableRibbonGraphs_iff).1 x.2.2
        have hpm_x := (mem_orientableRibbonGraphs_iff.1 hmem_x.1).1
        have hσ_mem : (⟨x.2.1, hpm_x⟩ : TauCeti.PerfectMatching (Fin (2 * n))) ∈
            Finset.univ.filter (fun σ ↦ ¬ isTw σ) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (not_twisted_iff_odd_to_even ⟨x.2.1, hpm_x⟩).2 hmem_x.2.1⟩
        have heq := (huntw_gp ⟨x.2.1, hpm_x⟩ hσ_mem).unique x.2.2 hy
        rcases x with ⟨gpx, ⟨πx, hx⟩⟩
        rcases y with ⟨gpy, ⟨πy, hy'⟩⟩
        dsimp only at heq h1
        subst heq
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext h1))
      · obtain ⟨gp, hmem, _⟩ := huntw_gp σ hσ
        exact ⟨⟨gp, ⟨σ.val, hmem⟩⟩, Subtype.ext (Subtype.ext rfl)⟩
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun σ ↦ ¬ isTw σ)),
      ← (Equiv.ofBijective f hbij).sum_comp (fun σ ↦ W_σ σ.1), Fintype.sum_sigma,
      Fintype.sum_sigma]
    simp only [Equiv.ofBijective_apply]
    have hterm_gp (g p : ℕ) :
        (∑ π : bipartiteOrientableRibbonGraphs g p n,
            W_σ ⟨π.1, (mem_orientableRibbonGraphs_iff.1
              ((mem_bipartiteOrientableRibbonGraphs_iff).1 π.2).1).1⟩) =
          (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - 2 * g) *
            (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℝ) := by
      have hconst : ∀ π : bipartiteOrientableRibbonGraphs g p n,
          W_σ ⟨π.1, (mem_orientableRibbonGraphs_iff.1
            ((mem_bipartiteOrientableRibbonGraphs_iff).1 π.2).1).1⟩ =
            (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - 2 * g) := fun π ↦ by
        have hmem := (mem_bipartiteOrientableRibbonGraphs_iff).1 π.2
        let σ : TauCeti.PerfectMatching (Fin (2 * n)) :=
          ⟨π.1, (mem_orientableRibbonGraphs_iff.1 hmem.1).1⟩
        obtain ⟨hpresW, hpresB, hcW, hcB⟩ := orbitCount_tau2_mul_embedOrientable_split π.2
        have hτeq : bipartiteTau1OfMatching σ = embedOrientable π.1 :=
          bipartiteTau1OfMatching_eq_embedOrientable hmem.2.1
        have hτmul : tau2 (2 * n) * bipartiteTau1OfMatching σ =
            tau2 (2 * n) * embedOrientable π.1 := by
          rw [hτeq]
        have hW_eq : TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm
              fun x ↦
                (isPosWhite_tau2_iff n _).trans (isPosWhite_bipartiteTau1OfMatching_iff σ x)) =
            TauCeti.orbitCount ((tau2 (2 * n) * embedOrientable π.1).subtypePerm hpresW) :=
          orbitCount_subtypePerm_congr hτmul _ hpresW
        have hB_eq : TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm
              fun x ↦
                (isPosBlack_tau2_iff n _).trans (isPosBlack_bipartiteTau1OfMatching_iff σ x)) =
            TauCeti.orbitCount ((tau2 (2 * n) * embedOrientable π.1).subtypePerm hpresB) :=
          orbitCount_subtypePerm_congr hτmul _ hpresB
        have hpow :
            (M : ℝ) ^ (TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm
              fun x ↦ (isPosWhite_tau2_iff n _).trans
                (isPosWhite_bipartiteTau1OfMatching_iff σ x)) / 2) *
            (N : ℝ) ^ (TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm
              fun x ↦ (isPosBlack_tau2_iff n _).trans
                (isPosBlack_bipartiteTau1OfMatching_iff σ x)) / 2) =
            (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - 2 * g) := by
          rw [hW_eq, hB_eq, hcW, hcB, Nat.mul_div_cancel_left _ two_pos,
            Nat.mul_div_cancel_left _ two_pos]
        exact hpow
      rw [Finset.sum_congr rfl fun π _ ↦ hconst π, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm]
    have hinner :
        (∑ g : Finset.range (n / 2 + 1),
            ∑ p : Finset.Icc 1 n,
              ∑ π : bipartiteOrientableRibbonGraphs g.1 p.1 n,
                W_σ (f ⟨⟨g, p⟩, π⟩).1) =
          ∑ g ∈ Finset.range (n / 2 + 1), ∑ p ∈ Finset.Icc 1 n,
            (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - 2 * g) *
              (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℝ) := by
      have h1 :
          (∑ g : Finset.range (n / 2 + 1),
              ∑ p : Finset.Icc 1 n,
                ∑ π : bipartiteOrientableRibbonGraphs g.1 p.1 n,
                  W_σ (f ⟨⟨g, p⟩, π⟩).1) =
            ∑ g : Finset.range (n / 2 + 1),
              ∑ p : Finset.Icc 1 n,
                (M : ℝ) ^ p.1 * (N : ℝ) ^ (n + 1 - p.1 - 2 * g.1) *
                  (Fintype.card (bipartiteOrientableRibbonGraphs g.1 p.1 n) : ℝ) :=
        Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun p _ ↦ hterm_gp g.1 p.1
      rw [h1]
      trans ∑ g : Finset.range (n / 2 + 1), ∑ p ∈ Finset.Icc 1 n,
          (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - 2 * g.1) *
            (Fintype.card (bipartiteOrientableRibbonGraphs g.1 p n) : ℝ)
      · exact Finset.sum_congr rfl fun g _ ↦
          Finset.sum_coe_sort (Finset.Icc 1 n) fun p ↦
            (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - 2 * g.1) *
              (Fintype.card (bipartiteOrientableRibbonGraphs g.1 p n) : ℝ)
      · exact Finset.sum_coe_sort (Finset.range (n / 2 + 1)) fun g ↦
          ∑ p ∈ Finset.Icc 1 n, (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - 2 * g) *
            (Fintype.card (bipartiteOrientableRibbonGraphs g p n) : ℝ)
    rw [hinner]
    have hfilter_even :
        (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.Icc 1 n,
            (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - k) *
              (if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
                else 0)) =
          ∑ k ∈ (Finset.range (n + 1)).filter Even, ∑ p ∈ Finset.Icc 1 n,
            (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - k) *
              (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · simp
    rw [hfilter_even]
    refine Finset.sum_bij (fun g _ ↦ 2 * g) ?_ ?_ ?_ ?_
    · intro g hg
      have hg' : g ≤ n / 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hg)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ⟨g, by omega⟩⟩
    · intro g₁ _ g₂ _ h
      omega
    · intro k hk
      rcases Finset.mem_filter.1 hk with ⟨hk1, ⟨r, hr⟩⟩
      have hk_lt : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk1)
      refine ⟨k / 2, Finset.mem_range.2 (by omega), by omega⟩
    · intro g _
      simp [Nat.mul_div_right _ two_pos]
  -- 2. Twisted part: non-orientable bipartite ribbon graphs
  have htw_kp : ∀ σ ∈ Finset.univ.filter isTw,
      ∃! kp : (k : Finset.range (n + 1)) × Finset.Icc 1 n,
        bipartiteTau1OfMatching σ ∈ bipartiteNonorientableRibbonGraphs kp.1.1 kp.2.1 n :=
    fun σ hσ ↦ by
      obtain ⟨⟨k, p⟩, hmem, huniq⟩ :=
        exists_unique_bipartiteNonorientable_of_twisted hn σ (Finset.mem_filter.1 hσ).2
      obtain ⟨_, _, hk_le, hp1, hpn, _, _⟩ := mem_bipartiteNonorientableRibbonGraphs_bounds hmem
      refine ⟨⟨⟨k, Finset.mem_range.2 (by omega)⟩, ⟨p, Finset.mem_Icc.2 ⟨hp1, hpn⟩⟩⟩, hmem, ?_⟩
      rintro ⟨⟨k', hk'⟩, ⟨p', hp'⟩⟩ hmem'
      have heq := huniq (k', p') hmem'
      exact Sigma.ext (Subtype.ext (congrArg Prod.fst heq))
        (heq_of_eq (Subtype.ext (congrArg Prod.snd heq)))
  have htw :
      (∑ σ ∈ Finset.univ.filter isTw, W_σ σ) =
        ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.Icc 1 n,
          (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - k) *
            (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ) := by
    let f : (Σ kp : (k : Finset.range (n + 1)) × Finset.Icc 1 n,
        bipartiteNonorientableRibbonGraphs kp.1.1 kp.2.1 n) →
        ↥(Finset.univ.filter isTw) := fun x ↦
      have hmem := (mem_bipartiteNonorientableRibbonGraphs_iff).1 x.2.2
      have htw_x : isTw ((bipartiteTau1EquivMatching n).symm
          ⟨x.2.1, hmem.1.1, hmem.1.2.1, hmem.1.2.2.1, hmem.2.1⟩) := by
        dsimp only [isTw]
        rw [bipartiteTau1EquivMatching_symm_apply_tau1]
        exact hmem.1.2.2.2.1
      ⟨(bipartiteTau1EquivMatching n).symm
        ⟨x.2.1, hmem.1.1, hmem.1.2.1, hmem.1.2.2.1, hmem.2.1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, htw_x⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun x y hxy ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
      · have hτ : x.2.1 = y.2.1 := by
          have h1 := congrArg (fun z ↦ (bipartiteTau1EquivMatching n z.1).1) hxy
          have hmemx := (mem_bipartiteNonorientableRibbonGraphs_iff).1 x.2.2
          have hmemy := (mem_bipartiteNonorientableRibbonGraphs_iff).1 y.2.2
          have hx' := bipartiteTau1EquivMatching_symm_apply_tau1 n
            ⟨x.2.1, hmemx.1.1, hmemx.1.2.1, hmemx.1.2.2.1, hmemx.2.1⟩
          have hy' := bipartiteTau1EquivMatching_symm_apply_tau1 n
            ⟨y.2.1, hmemy.1.1, hmemy.1.2.1, hmemy.1.2.2.1, hmemy.2.1⟩
          change (bipartiteTau1EquivMatching n (f x).1).1 =
            (bipartiteTau1EquivMatching n (f y).1).1 at h1
          rw [bipartiteTau1EquivMatching_apply_coe, bipartiteTau1EquivMatching_apply_coe] at h1
          dsimp only [f] at h1
          rw [hx', hy'] at h1
          exact h1
        have hσx := (f x).2
        have hτeq : bipartiteTau1OfMatching (f x).1 = x.2.1 := by
          have hmemx := (mem_bipartiteNonorientableRibbonGraphs_iff).1 x.2.2
          exact bipartiteTau1EquivMatching_symm_apply_tau1 n
            ⟨x.2.1, hmemx.1.1, hmemx.1.2.1, hmemx.1.2.2.1, hmemx.2.1⟩
        have hτeq_y : bipartiteTau1OfMatching (f x).1 = y.2.1 := hτeq.trans hτ
        have hxmem : bipartiteTau1OfMatching (f x).1 ∈
            bipartiteNonorientableRibbonGraphs x.1.1.1 x.1.2.1 n := hτeq ▸ x.2.2
        have hymem : bipartiteTau1OfMatching (f x).1 ∈
            bipartiteNonorientableRibbonGraphs y.1.1.1 y.1.2.1 n := hτeq_y ▸ y.2.2
        have heq := (htw_kp (f x).1 hσx).unique hxmem hymem
        rcases x with ⟨kpx, ⟨τx, hx⟩⟩
        rcases y with ⟨kpy, ⟨τy, hy'⟩⟩
        dsimp only at heq hτ
        subst heq
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hτ))
      · obtain ⟨kp, hmem, _⟩ := htw_kp σ hσ
        refine ⟨⟨kp, ⟨bipartiteTau1OfMatching σ, hmem⟩⟩, Subtype.ext ?_⟩
        apply (bipartiteTau1EquivMatching n).injective
        apply Subtype.ext
        dsimp only [f]
        rw [Equiv.apply_symm_apply, bipartiteTau1EquivMatching_apply_coe]
    rw [← Finset.sum_coe_sort (Finset.univ.filter isTw),
      ← (Equiv.ofBijective f hbij).sum_comp (fun σ ↦ W_σ σ.1), Fintype.sum_sigma,
      Fintype.sum_sigma]
    simp only [Equiv.ofBijective_apply]
    have hterm_kp (k : Finset.range (n + 1)) (p : Finset.Icc 1 n) :
        (∑ τ₁ : bipartiteNonorientableRibbonGraphs k.1 p.1 n, W_σ (f ⟨⟨k, p⟩, τ₁⟩).1) =
          (M : ℝ) ^ p.1 * (N : ℝ) ^ (n + 1 - p.1 - k.1) *
            (Fintype.card (bipartiteNonorientableRibbonGraphs k.1 p.1 n) : ℝ) := by
      have hconst : ∀ τ₁ : bipartiteNonorientableRibbonGraphs k.1 p.1 n,
          W_σ (f ⟨⟨k, p⟩, τ₁⟩).1 = (M : ℝ) ^ p.1 * (N : ℝ) ^ (n + 1 - p.1 - k.1) := fun τ₁ ↦ by
        have hmem := (mem_bipartiteNonorientableRibbonGraphs_iff).1 τ₁.2
        let σf := (f ⟨⟨k, p⟩, τ₁⟩).1
        have hτeq : bipartiteTau1OfMatching σf = τ₁.1 :=
          bipartiteTau1EquivMatching_symm_apply_tau1 n
            ⟨τ₁.1, hmem.1.1, hmem.1.2.1, hmem.1.2.2.1, hmem.2.1⟩
        have hτmul : tau2 (2 * n) * bipartiteTau1OfMatching σf = tau2 (2 * n) * τ₁.1 := by
          rw [hτeq]
        obtain ⟨_, _, _, _, _, _, hpresB, hcB⟩ := mem_bipartiteNonorientableRibbonGraphs_bounds τ₁.2
        have hpresW := isPosWhite_tau2_mul_iff_of_black hmem.2.1
        have hcW := hmem.2.2 hpresW
        have hW_eq : TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σf).subtypePerm
              fun x ↦ (isPosWhite_tau2_iff n _).trans
                (isPosWhite_bipartiteTau1OfMatching_iff σf x)) =
            TauCeti.orbitCount ((tau2 (2 * n) * τ₁.1).subtypePerm hpresW) :=
          orbitCount_subtypePerm_congr hτmul _ hpresW
        have hB_eq : TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σf).subtypePerm
              fun x ↦ (isPosBlack_tau2_iff n _).trans
                (isPosBlack_bipartiteTau1OfMatching_iff σf x)) =
            TauCeti.orbitCount ((tau2 (2 * n) * τ₁.1).subtypePerm hpresB) :=
          orbitCount_subtypePerm_congr hτmul _ hpresB
        have hpow :
            (M : ℝ) ^ (TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σf).subtypePerm
              fun x ↦ (isPosWhite_tau2_iff n _).trans
                (isPosWhite_bipartiteTau1OfMatching_iff σf x)) / 2) *
            (N : ℝ) ^ (TauCeti.orbitCount ((tau2 (2 * n) * bipartiteTau1OfMatching σf).subtypePerm
              fun x ↦ (isPosBlack_tau2_iff n _).trans
                (isPosBlack_bipartiteTau1OfMatching_iff σf x)) / 2) =
            (M : ℝ) ^ p.1 * (N : ℝ) ^ (n + 1 - p.1 - k.1) := by
          rw [hW_eq, hB_eq, hcW, hcB, Nat.mul_div_cancel_left _ two_pos,
            Nat.mul_div_cancel_left _ two_pos]
        exact hpow
      rw [Finset.sum_congr rfl fun τ₁ _ ↦ hconst τ₁, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm]
    have h1 :
        (∑ k : Finset.range (n + 1),
            ∑ p : Finset.Icc 1 n,
              ∑ τ₁ : bipartiteNonorientableRibbonGraphs k.1 p.1 n, W_σ (f ⟨⟨k, p⟩, τ₁⟩).1) =
          ∑ k : Finset.range (n + 1),
            ∑ p : Finset.Icc 1 n,
              (M : ℝ) ^ p.1 * (N : ℝ) ^ (n + 1 - p.1 - k.1) *
                (Fintype.card (bipartiteNonorientableRibbonGraphs k.1 p.1 n) : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ hterm_kp k p
    rw [h1]
    trans ∑ k : Finset.range (n + 1), ∑ p ∈ Finset.Icc 1 n,
        (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - k.1) *
          (Fintype.card (bipartiteNonorientableRibbonGraphs k.1 p n) : ℝ)
    · exact Finset.sum_congr rfl fun k _ ↦
        Finset.sum_coe_sort (Finset.Icc 1 n) fun p ↦
          (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - k.1) *
            (Fintype.card (bipartiteNonorientableRibbonGraphs k.1 p n) : ℝ)
    · exact Finset.sum_coe_sort (Finset.range (n + 1)) fun k ↦
        ∑ p ∈ Finset.Icc 1 n, (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - k) *
          (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ)
  rw [htw, huntw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- **Proposition 4 (LOE moment Euler-genus expansion)**: for `0 < n` and `(M : ℝ) = c * (N : ℝ)`,
`loeMoment M N n = (N / 2) ^ n * ∑ k ≤ n, ∑ p = 1..n, c ^ p * N ^ (1 - k) *`
`(|ã_{k/2,p}(n)| χ_{2∣k} + |b̃_{k,p}(n)|)`. -/
theorem loeMoment_genus_expansion {M N n : ℕ} (hn : 0 < n) (c : ℝ)
    (hc : (M : ℝ) = c * (N : ℝ)) :
    loeMoment M N n =
      ((N : ℝ) / 2) ^ n * ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.Icc 1 n,
        c ^ p * (N : ℝ) ^ (1 - (k : ℤ)) *
          ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
            else 0) +
           (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ)) := by
  classical
  rw [loeMoment_eq_sum_bipartite M N hn, div_eq_mul_inv, mul_comm (N : ℝ) (2 : ℝ)⁻¹, mul_pow,
    mul_assoc ((2 : ℝ)⁻¹ ^ n)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : 1 ≤ p := (Finset.mem_Icc.1 hp).1
  by_cases hN : N = 0
  · subst hN
    have hM0 : M = 0 := by exact_mod_cast (by simpa using hc : (M : ℝ) = 0)
    subst hM0
    rw [Nat.cast_zero, zero_pow (by omega : p ≠ 0), zero_pow hn.ne']
    ring
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have hcell (hle : p + k ≤ n) :
        (M : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - k) =
          (N : ℝ) ^ n * (c ^ p * (N : ℝ) ^ (1 - (k : ℤ))) := by
      rw [hc, mul_pow]
      have hexp1 : (N : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - k) = (N : ℝ) ^ (n + 1 - k) := by
        rw [← pow_add, show p + (n + 1 - p - k) = n + 1 - k by omega]
      have hexp2 : (N : ℝ) ^ n * (N : ℝ) ^ (1 - (k : ℤ)) = (N : ℝ) ^ (n + 1 - k) := by
        rw [← zpow_natCast, ← zpow_add₀ hNr,
          show (n : ℤ) + (1 - (k : ℤ)) = ((n + 1 - k : ℕ) : ℤ) by omega, zpow_natCast]
      calc
        (c ^ p * (N : ℝ) ^ p) * (N : ℝ) ^ (n + 1 - p - k)
            = c ^ p * ((N : ℝ) ^ p * (N : ℝ) ^ (n + 1 - p - k)) := by ring
        _ = c ^ p * (N : ℝ) ^ (n + 1 - k) := by rw [hexp1]
        _ = (N : ℝ) ^ n * (c ^ p * (N : ℝ) ^ (1 - (k : ℤ))) := by rw [← hexp2]; ring
    by_cases hle : p + k ≤ n
    · rw [hcell hle]
      ring
    · have ha0 : (if Even k then
          (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ) else 0) = 0 := by
        split_ifs with hk
        · have hcard0 : Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) = 0 := by
            rw [Fintype.card_eq_zero_iff]
            refine ⟨fun ⟨π, hπ⟩ ↦ ?_⟩
            have hpm := ((mem_bipartiteOrientableRibbonGraphs_iff).1 hπ).1.1
            have hodd := ((mem_bipartiteOrientableRibbonGraphs_iff).1 hπ).2.1
            have hhyp := (mem_bipartiteOrientableRibbonGraphs_iff_perm ⟨π, hpm, hodd⟩).1 hπ
            obtain ⟨_, _, _, hle'⟩ := mem_orientableHypermaps_bounds hn hhyp
            rcases hk with ⟨r, rfl⟩
            omega
          simp [hcard0]
        · rfl
      have hb0 : (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ) = 0 := by
        have hcard0 : Fintype.card (bipartiteNonorientableRibbonGraphs k p n) = 0 := by
          rw [Fintype.card_eq_zero_iff]
          refine ⟨fun ⟨τ₁, hτ₁⟩ ↦ ?_⟩
          exact absurd (mem_bipartiteNonorientableRibbonGraphs_bounds hτ₁).2.2.2.2.2.1 hle
        simp [hcard0]
      rw [ha0, hb0]
      ring

private lemma card_bipartiteNonorientableRibbonGraphs_zero (p n : ℕ) :
    Fintype.card (bipartiteNonorientableRibbonGraphs 0 p n) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨τ₁, hτ₁⟩ ↦ ?_⟩
  have hmem := ((mem_bipartiteNonorientableRibbonGraphs_iff).1 hτ₁).1
  rw [nonorientableRibbonGraphs_zero_eq_empty] at hmem
  exact hmem

private lemma card_bipartiteNonorientableRibbonGraphs_eq_zero_of_le {k p n : ℕ} (hk : n ≤ k) :
    Fintype.card (bipartiteNonorientableRibbonGraphs k p n) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨τ₁, hτ₁⟩ ↦ ?_⟩
  obtain ⟨_, _, _, hp1, _, hle, _⟩ := mem_bipartiteNonorientableRibbonGraphs_bounds hτ₁
  omega

private lemma loeMoment_zpow_split {M N n : ℕ} (hn : 0 < n) (hN : 1 ≤ N) (c : ℝ)
    (hc : (M : ℝ) = c * (N : ℝ)) (m : ℕ) :
    loeMoment M N n -
      ∑ k ∈ (Finset.range (n + 1)).filter (· < m),
        ((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n, c ^ p *
          ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
            else 0) +
           (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ))) *
          (N : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ)) =
      ∑ k ∈ (Finset.range (n + 1)).filter (m ≤ ·),
        ((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n, c ^ p *
          ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
            else 0) +
           (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ))) *
          (N : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ)) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [loeMoment_genus_expansion hn c hc, div_eq_mul_inv, mul_comm (N : ℝ) (2 : ℝ)⁻¹, mul_pow,
    inv_pow, Finset.mul_sum]
  have hterm (k : ℕ) :
      ((2 : ℝ) ^ n)⁻¹ * (N : ℝ) ^ n * ∑ p ∈ Finset.Icc 1 n,
          c ^ p * (N : ℝ) ^ (1 - (k : ℤ)) *
            ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
              else 0) +
             (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ)) =
        ((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n, c ^ p *
            ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
              else 0) +
             (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ))) *
          (N : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ)) := by
    have hz : (N : ℝ) ^ n * (N : ℝ) ^ (1 - (k : ℤ)) =
        (N : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ hNr]
      ring_nf
    calc
      ((2 : ℝ) ^ n)⁻¹ * (N : ℝ) ^ n * ∑ p ∈ Finset.Icc 1 n,
          c ^ p * (N : ℝ) ^ (1 - (k : ℤ)) *
            ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
              else 0) +
             (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ))
          = ((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n, c ^ p *
              ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
                else 0) +
               (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ))) *
              ((N : ℝ) ^ n * (N : ℝ) ^ (1 - (k : ℤ))) := by
            rw [Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = _ := by rw [hz]
  simp_rw [hterm]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (m ≤ ·)
    fun k ↦ ((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n, c ^ p *
      ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
        else 0) +
       (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ))) *
      (N : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ))).symm
  have hnot_eq : (Finset.range (n + 1)).filter (fun k ↦ ¬ m ≤ k) =
      (Finset.range (n + 1)).filter (· < m) := by
    ext k
    simp [not_le]
  rw [hsplit, hnot_eq]
  ring

/-- **Section 3 (LOE `1/N` expansion)**: for `0 < n` and `M N` satisfying `(M N : ℝ) = c * N`
eventually, `loeMoment (M N) N n` expands as leading `N ^ (n + 1)` and `1/N`-correction `N ^ n`
terms with remainder `O(N ^ (n - 1))`. -/
theorem loeMoment_asymptotic_expansion_one_div_N {n : ℕ} (hn : 0 < n) (M : ℕ → ℕ) (c : ℝ)
    (hc : ∀ᶠ N in Filter.atTop, (M N : ℝ) = c * (N : ℝ)) :
    (fun N : ℕ ↦ loeMoment (M N) N n -
      (((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n,
          c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs 0 p n) : ℝ)) *
          (N : ℝ) ^ (n + 1) +
       ((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n,
          c ^ p * (Fintype.card (bipartiteNonorientableRibbonGraphs 1 p n) : ℝ)) *
          (N : ℝ) ^ n)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ ((n : ℤ) - 1) := by
  have htail := isBigO_tail_zpow (𝕜 := ℝ) ((Finset.range (n + 1)).filter (2 ≤ ·))
    (fun k ↦ ((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n, c ^ p *
      ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
        else 0) +
       (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ))))
    (fun k ↦ (n : ℤ) + 1 - (k : ℤ)) ((n : ℤ) - 1) (fun k hk ↦ by
      have hk2 : 2 ≤ k := (Finset.mem_filter.1 hk).2
      omega)
  refine htail.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hc, Filter.eventually_ge_atTop 1] with N hMN hN1
  have hsplit := (loeMoment_zpow_split hn hN1 c hMN 2).symm
  have hlt : (Finset.range (n + 1)).filter (· < 2) = {0, 1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hlt, Finset.sum_pair (by omega)] at hsplit
  have h0exp : (n : ℤ) + 1 - ((0 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
  have h1exp : (n : ℤ) + 1 - ((1 : ℕ) : ℤ) = (n : ℤ) := by omega
  have h0card : ∀ p, Fintype.card (bipartiteNonorientableRibbonGraphs 0 p n) = 0 :=
    fun p ↦ card_bipartiteNonorientableRibbonGraphs_zero p n
  have h1odd : ¬ Even 1 := by decide
  rw [h0exp, h1exp, zpow_natCast, zpow_natCast] at hsplit
  simp only [h0card, h1odd, Nat.zero_div, Even.zero, ite_true, ite_false, Nat.cast_zero, add_zero,
    zero_add] at hsplit
  exact hsplit

/-- **Section 3 (LOE `1/N²` expansion)**: for `0 < n` and `M N` satisfying `(M N : ℝ) = c * N`
eventually, `loeMoment (M N) N n` expands through `N ^ (n + 1)`, `N ^ n`, and `N ^ (n - 1)` with
remainder `O(N ^ (n - 2))`. -/
theorem loeMoment_asymptotic_expansion_one_div_N_sq {n : ℕ} (hn : 0 < n) (M : ℕ → ℕ) (c : ℝ)
    (hc : ∀ᶠ N in Filter.atTop, (M N : ℝ) = c * (N : ℝ)) :
    (fun N : ℕ ↦ loeMoment (M N) N n -
      (((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n,
          c ^ p * (Fintype.card (bipartiteOrientableRibbonGraphs 0 p n) : ℝ)) *
          (N : ℝ) ^ (n + 1) +
       ((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n,
          c ^ p * (Fintype.card (bipartiteNonorientableRibbonGraphs 1 p n) : ℝ)) *
          (N : ℝ) ^ n +
       ((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n,
          c ^ p * ((Fintype.card (bipartiteOrientableRibbonGraphs 1 p n) : ℝ) +
            (Fintype.card (bipartiteNonorientableRibbonGraphs 2 p n) : ℝ))) *
          (N : ℝ) ^ ((n : ℤ) - 1))) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ ((n : ℤ) - 2) := by
  have htail := isBigO_tail_zpow (𝕜 := ℝ) ((Finset.range (n + 1)).filter (3 ≤ ·))
    (fun k ↦ ((2 : ℝ) ^ n)⁻¹ * (∑ p ∈ Finset.Icc 1 n, c ^ p *
      ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p n) : ℝ)
        else 0) +
       (Fintype.card (bipartiteNonorientableRibbonGraphs k p n) : ℝ))))
    (fun k ↦ (n : ℤ) + 1 - (k : ℤ)) ((n : ℤ) - 2) (fun k hk ↦ by
      have hk3 : 3 ≤ k := (Finset.mem_filter.1 hk).2
      omega)
  refine htail.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hc, Filter.eventually_ge_atTop 1] with N hMN hN1
  have hsplit := (loeMoment_zpow_split hn hN1 c hMN 3).symm
  have hlt : (Finset.range (n + 1)).filter (· < 3) =
      if 2 ≤ n then {0, 1, 2} else {0, 1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs with hn2 <;> simp <;> omega
  have h0exp : (n : ℤ) + 1 - ((0 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
  have h1exp : (n : ℤ) + 1 - ((1 : ℕ) : ℤ) = (n : ℤ) := by omega
  have h2exp : (n : ℤ) + 1 - ((2 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have h0card : ∀ p, Fintype.card (bipartiteNonorientableRibbonGraphs 0 p n) = 0 :=
    fun p ↦ card_bipartiteNonorientableRibbonGraphs_zero p n
  have h1odd : ¬ Even 1 := by decide
  have h2even : Even 2 := by decide
  rw [hlt] at hsplit
  split_ifs at hsplit with hn2
  · rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega), h0exp, h1exp, h2exp,
      zpow_natCast, zpow_natCast] at hsplit
    simp only [h0card, h1odd, h2even, Nat.zero_div, Nat.div_self zero_lt_two, Even.zero, ite_true,
      ite_false, Nat.cast_zero, add_zero, zero_add] at hsplit
    linarith [hsplit]
  · have hn1 : n = 1 := by omega
    have ha0 : ∀ p, Fintype.card (bipartiteOrientableRibbonGraphs 1 p n) = 0 := fun p ↦
      card_bipartiteOrientableRibbonGraphs_eq_zero_of_le hn (by omega)
    have hb0 : ∀ p, Fintype.card (bipartiteNonorientableRibbonGraphs 2 p n) = 0 := fun p ↦
      card_bipartiteNonorientableRibbonGraphs_eq_zero_of_le (by omega)
    rw [Finset.sum_pair (by omega), h0exp, h1exp, zpow_natCast, zpow_natCast] at hsplit
    have hzero : (∑ p ∈ Finset.Icc 1 n, c ^ p *
        ((Fintype.card (bipartiteOrientableRibbonGraphs 1 p n) : ℝ) +
          (Fintype.card (bipartiteNonorientableRibbonGraphs 2 p n) : ℝ))) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [ha0 p, hb0 p]; simp
    simp only [h0card, h1odd, Nat.zero_div, Even.zero, ite_true, ite_false,
      Nat.cast_zero, add_zero, zero_add] at hsplit
    rw [hzero, mul_zero, zero_mul, add_zero]
    exact hsplit

end LOE

/-! ### Exact Low-Order LOE Evaluations (`n = 1`, `n = 2`) and Non-Vacuity Witness -/

section NonVacuity

private lemma card_bipartiteOrientable_one_zero_one :
    Fintype.card (bipartiteOrientableRibbonGraphs 0 1 1) = 1 := by
  rw [Fintype.card_congr (bipartiteOrientableEquivHypermap 0 1 1)]
  refine Fintype.card_eq_one_iff.2 ⟨⟨1, by decide⟩, fun x ↦ ?_⟩
  exact Subtype.ext (Subsingleton.elim _ _)

private lemma card_bipartiteNonorientable_one_one_one :
    Fintype.card (bipartiteNonorientableRibbonGraphs 1 1 1) = 0 :=
  card_bipartiteNonorientableRibbonGraphs_eq_zero_of_le (le_refl 1)

/-- Exact first LOE moment: `loeMoment M N 1 = (1 / 2) * M * N`. -/
theorem loeMoment_one (M N : ℕ) : loeMoment M N 1 = (1 / 2 : ℝ) * (M : ℝ) * (N : ℝ) := by
  rw [loeMoment_eq_sum_bipartite M N one_pos, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
  have h1odd : ¬ Even 1 := by decide
  rw [card_bipartiteOrientable_one_zero_one, card_bipartiteNonorientable_one_one_one,
    card_bipartiteNonorientableRibbonGraphs_zero]
  simp [h1odd]
  ring

private lemma card_bipartiteOrientable_two_zero_one :
    Fintype.card (bipartiteOrientableRibbonGraphs 0 1 2) = 1 := by
  rw [Fintype.card_congr (bipartiteOrientableEquivHypermap 0 1 2)]
  decide

private lemma card_bipartiteOrientable_two_zero_two :
    Fintype.card (bipartiteOrientableRibbonGraphs 0 2 2) = 1 := by
  rw [Fintype.card_congr (bipartiteOrientableEquivHypermap 0 2 2)]
  decide

private lemma card_bipartiteNonorientable_two_one_one :
    Fintype.card (bipartiteNonorientableRibbonGraphs 1 1 2) = 1 := by
  rw [Fintype.card_congr (bipartiteNonorientableEquivHypermap 1 1 2)]
  decide

private lemma card_bipartiteNonorientable_two_one_two :
    Fintype.card (bipartiteNonorientableRibbonGraphs 1 2 2) = 0 := by
  rw [Fintype.card_congr (bipartiteNonorientableEquivHypermap 1 2 2)]
  decide

private lemma card_bipartiteNonorientable_two_two (p : ℕ) :
    Fintype.card (bipartiteNonorientableRibbonGraphs 2 p 2) = 0 :=
  card_bipartiteNonorientableRibbonGraphs_eq_zero_of_le (le_refl 2)

/-- Exact second LOE moment: `loeMoment M N 2 = (1 / 4) * (M ^ 2 * N + M * N ^ 2 + M * N)`. -/
theorem loeMoment_two (M N : ℕ) :
    loeMoment M N 2 =
      (1 / 4 : ℝ) * ((M : ℝ) ^ 2 * (N : ℝ) + (M : ℝ) * (N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ)) := by
  rw [loeMoment_eq_sum_bipartite M N (by omega)]
  have hg1 : ∀ p, Fintype.card (bipartiteOrientableRibbonGraphs 1 p 2) = 0 := fun p ↦
    card_bipartiteOrientableRibbonGraphs_eq_zero_of_le (by omega) (by omega)
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have h1odd : ¬ Even 1 := by decide
  have h2even : Even 2 := by decide
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hIcc]
  simp only [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), Nat.zero_div, Even.zero, h1odd, h2even,
    Nat.div_self zero_lt_two, ite_true, ite_false,
    card_bipartiteNonorientableRibbonGraphs_zero, card_bipartiteNonorientable_two_two,
    card_bipartiteOrientable_two_zero_one, card_bipartiteOrientable_two_zero_two,
    card_bipartiteNonorientable_two_one_one, card_bipartiteNonorientable_two_one_two, hg1]
  norm_num
  ring

/-- Non-vacuity witness for Proposition 4 (`M = 2, N = 2, n = 2, c = 1`):
`loeMoment 2 2 2 = 5 ≠ 0`, agreeing with `loeMoment_genus_expansion`. -/
theorem loeMoment_fin_two_witness :
    loeMoment 2 2 2 = 5 ∧ loeMoment 2 2 2 ≠ 0 ∧
      loeMoment 2 2 2 =
        ((2 : ℝ) / 2) ^ 2 * ∑ k ∈ Finset.range (2 + 1), ∑ p ∈ Finset.Icc 1 2,
          (1 : ℝ) ^ p * (2 : ℝ) ^ (1 - (k : ℤ)) *
            ((if Even k then (Fintype.card (bipartiteOrientableRibbonGraphs (k / 2) p 2) : ℝ)
              else 0) +
             (Fintype.card (bipartiteNonorientableRibbonGraphs k p 2) : ℝ)) := by
  refine ⟨?_, ?_, loeMoment_genus_expansion (by omega) (1 : ℝ) (by norm_num)⟩
  · rw [loeMoment_two]
    norm_num
  · rw [loeMoment_two]
    norm_num

end NonVacuity

end Papers.arxiv_2510_22308
