module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00733.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Multiparameter Poisson Alternating-Parity Bound

Formalization of the multiparameter Poisson alternating-parity expectation bound (Lemma 3.2 of
Bardina–Jolis–Rovira 2000, cited in Section 3.2, lines 521–524 of Xavier Bardina and Salim
Boukfal, *Weak convergence of stochastic integrals*, `arXiv:2504.00733`).

## Main declarations

* `Papers.arxiv_2504_00733.multiparameterPoisson_alternating_parity_le`:
  Upper bound on $\left|\mathbb{E}\left[(-1)^{\sum_{j=1}^m N_\mu(u^j)}\right]\right|$ on
  $(s, t]^m$ in terms of coordinate order-statistic spacings.

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Section 3.2, lines 521–524 (citing Bardina–Jolis–Rovira 2000, Lemma 3.2):
    `multiparameterPoisson_alternating_parity_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00733

section PoissonAlternatingParity

variable {d : ℕ}

private lemma rectIncrement_grid_sum {d m : ℕ} {T : Fin d → ℝ} (hT : 0 ≤ T)
    (X : (Fin d → ℝ) → ℝ)
    (hX0 : ∀ x ∈ paramBox T, (∃ i : Fin d, x i = 0) → X x = 0)
    (g : Fin d → ℕ → ℝ) (hg0 : ∀ i : Fin d, g i 0 = 0)
    (hg_box : ∀ (i : Fin d) (k : ℕ), k ≤ m → g i k ∈ Set.Icc 0 (T i))
    (r : Fin d → ℕ) (hr : ∀ i : Fin d, r i < m) :
    ∑ α : Fin d → Fin m,
      (if ∀ i : Fin d, (α i).1 ≤ r i then
        rectIncrement X (fun i ↦ g i (α i).1) (fun i ↦ g i ((α i).1 + 1)) else 0) =
      X (fun i ↦ g i (r i + 1)) := by
  induction d with
  | zero =>
    simp only [rectIncrement_def, Finset.univ_unique, Finset.sum_singleton]
    have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
    rw [hdef, Finset.card_empty, pow_zero, one_mul]
    split_ifs with h
    · exact congrArg X (funext fun i ↦ Fin.elim0 i)
    · exact absurd (fun i ↦ Fin.elim0 i) h
  | succ d ih =>
    have hstep (s t : Fin d → ℝ) (a b : ℝ) :
        rectIncrement X (Fin.cons a s) (Fin.cons b t) =
          rectIncrement (fun y ↦ X (Fin.cons b y) - X (Fin.cons a y)) s t := by
      simp only [rectIncrement_def]
      have hsplit (f : Finset (Fin (d + 1)) → ℝ) :
          ∑ J : Finset (Fin (d + 1)), f J =
            (∑ J ∈ Finset.univ.filter
              (fun J : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∈ J), f J) +
            (∑ J ∈ Finset.univ.filter
              (fun J : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∉ J), f J) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm
      rw [hsplit]
      have h_in : ∑ J ∈ Finset.univ.filter
          (fun J : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∈ J),
          (-1 : ℝ) ^ J.card * X (rectCorner (Fin.cons a s) (Fin.cons b t) J) =
          ∑ K : Finset (Fin d), (-1 : ℝ) ^ (K.card + 1) * X (Fin.cons a (rectCorner s t K)) := by
        refine Finset.sum_nbij' (fun J ↦ J.preimage Fin.succ (Fin.succ_injective d).injOn)
          (fun K ↦ insert 0 (K.map ⟨Fin.succ, Fin.succ_injective d⟩))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun K _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
          (fun J hJ ↦ by
            ext x; cases x using Fin.cases with
            | zero => simp [(Finset.mem_filter.mp hJ).2]
            | succ i => simp)
          (fun K _ ↦ by ext i; simp)
          (fun J hJ ↦ by
            have h0J : (0 : Fin (d + 1)) ∈ J := (Finset.mem_filter.mp hJ).2
            have hcard : J.card = (J.preimage Fin.succ (Fin.succ_injective d).injOn).card + 1 := by
              have heq : insert 0 ((J.preimage Fin.succ (Fin.succ_injective d).injOn).map
                  ⟨Fin.succ, Fin.succ_injective d⟩) = J := by
                ext x; cases x using Fin.cases with
                | zero => simp [h0J]
                | succ i => simp
              conv_lhs => rw [← heq]
              rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
            have hcorn : rectCorner (Fin.cons a s) (Fin.cons b t) J =
                Fin.cons a (rectCorner s t (J.preimage Fin.succ (Fin.succ_injective d).injOn)) := by
              ext x; cases x using Fin.cases with
              | zero => simp [h0J]
              | succ i => simp
            rw [hcard, hcorn])
      have h_out : ∑ J ∈ Finset.univ.filter
          (fun J : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∉ J),
          (-1 : ℝ) ^ J.card * X (rectCorner (Fin.cons a s) (Fin.cons b t) J) =
          ∑ K : Finset (Fin d), (-1 : ℝ) ^ K.card * X (Fin.cons b (rectCorner s t K)) := by
        refine Finset.sum_nbij' (fun J ↦ J.preimage Fin.succ (Fin.succ_injective d).injOn)
          (fun K ↦ K.map ⟨Fin.succ, Fin.succ_injective d⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun K _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          (fun J hJ ↦ by
            ext x; cases x using Fin.cases with
            | zero => simp [(Finset.mem_filter.mp hJ).2]
            | succ i => simp)
          (fun K _ ↦ by ext i; simp)
          (fun J hJ ↦ by
            have h0J : (0 : Fin (d + 1)) ∉ J := (Finset.mem_filter.mp hJ).2
            have hcard : J.card = (J.preimage Fin.succ (Fin.succ_injective d).injOn).card := by
              have heq : (J.preimage Fin.succ (Fin.succ_injective d).injOn).map
                  ⟨Fin.succ, Fin.succ_injective d⟩ = J := by
                ext x; cases x using Fin.cases with
                | zero => simp [h0J]
                | succ i => simp
              conv_lhs => rw [← heq]
              rw [Finset.card_map]
            have hcorn : rectCorner (Fin.cons a s) (Fin.cons b t) J =
                Fin.cons b (rectCorner s t (J.preimage Fin.succ (Fin.succ_injective d).injOn)) := by
              ext x; cases x using Fin.cases with
              | zero => simp [h0J]
              | succ i => simp
            rw [hcard, hcorn])
      rw [h_in, h_out, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [pow_succ]; ring
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) ↦ Fin m).sum_comp]
    simp only [Fin.consEquiv_apply, Fin.forall_iff_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Fintype.sum_prod_type]
    have hinner (a₀ : Fin m) :
        ∑ α' : Fin d → Fin m,
          (if a₀.1 ≤ r 0 ∧ ∀ i : Fin d, (α' i).1 ≤ r i.succ then
            rectIncrement X (fun i ↦ g i ((Fin.cons (α := fun _ ↦ Fin m) a₀ α' i).1))
              (fun i ↦ g i ((Fin.cons (α := fun _ ↦ Fin m) a₀ α' i).1 + 1)) else 0) =
          if a₀.1 ≤ r 0 then
            X (Fin.cons (g 0 (a₀.1 + 1)) (fun i ↦ g i.succ (r i.succ + 1))) -
            X (Fin.cons (g 0 a₀.1) (fun i ↦ g i.succ (r i.succ + 1)))
          else 0 := by
      by_cases ha₀ : a₀.1 ≤ r 0
      · simp only [ha₀, true_and, ↓reduceIte]
        have hcongr : ∀ α' : Fin d → Fin m,
            rectIncrement X (fun i ↦ g i ((Fin.cons (α := fun _ ↦ Fin m) a₀ α' i).1))
              (fun i ↦ g i ((Fin.cons (α := fun _ ↦ Fin m) a₀ α' i).1 + 1)) =
            rectIncrement (fun y ↦ X (Fin.cons (g 0 (a₀.1 + 1)) y) - X (Fin.cons (g 0 a₀.1) y))
              (fun i ↦ g i.succ (α' i).1) (fun i ↦ g i.succ ((α' i).1 + 1)) := fun α' ↦ by
          have hs_eq : (fun i : Fin (d + 1) ↦ g i ((Fin.cons (α := fun _ ↦ Fin m) a₀ α' i).1)) =
              Fin.cons (g 0 a₀.1) (fun i ↦ g i.succ (α' i).1) := by
            ext i; cases i using Fin.cases <;> rfl
          have ht_eq :
              (fun i : Fin (d + 1) ↦ g i ((Fin.cons (α := fun _ ↦ Fin m) a₀ α' i).1 + 1)) =
              Fin.cons (g 0 (a₀.1 + 1)) (fun i ↦ g i.succ ((α' i).1 + 1)) := by
            ext i; cases i using Fin.cases <;> rfl
          rw [hs_eq, ht_eq, hstep]
        simp_rw [hcongr]
        refine ih (fun i ↦ hT i.succ)
          (fun y ↦ X (Fin.cons (g 0 (a₀.1 + 1)) y) - X (Fin.cons (g 0 a₀.1) y))
          (fun y hy ⟨i, hi⟩ ↦ ?_)
          (fun i k ↦ g i.succ k) (fun i ↦ hg0 i.succ) (fun i k hk ↦ hg_box i.succ k hk)
          (fun i ↦ r i.succ) (fun i ↦ hr i.succ)
        have hmem1 : Fin.cons (g 0 (a₀.1 + 1)) y ∈ paramBox T := mem_paramBox_iff.mpr fun j ↦ by
          cases j using Fin.cases with
          | zero => exact hg_box 0 (a₀.1 + 1) (by have := hr 0; omega)
          | succ l => exact mem_paramBox_iff.mp hy l
        have hmem2 : Fin.cons (g 0 a₀.1) y ∈ paramBox T := mem_paramBox_iff.mpr fun j ↦ by
          cases j using Fin.cases with
          | zero => exact hg_box 0 a₀.1 (by have := hr 0; omega)
          | succ l => exact mem_paramBox_iff.mp hy l
        rw [hX0 _ hmem1 ⟨i.succ, by simpa using hi⟩, hX0 _ hmem2 ⟨i.succ, by simpa using hi⟩,
          sub_self]
      · simp [ha₀]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k ≤ r 0 then
      X (Fin.cons (g 0 (k + 1)) (fun i ↦ g i.succ (r i.succ + 1))) -
      X (Fin.cons (g 0 k) (fun i ↦ g i.succ (r i.succ + 1))) else 0) m]
    have hrange : ∑ k ∈ Finset.range m,
        (if k ≤ r 0 then
          X (Fin.cons (g 0 (k + 1)) (fun i ↦ g i.succ (r i.succ + 1))) -
          X (Fin.cons (g 0 k) (fun i ↦ g i.succ (r i.succ + 1)))
        else 0) =
        ∑ k ∈ Finset.range (r 0 + 1),
          (X (Fin.cons (g 0 (k + 1)) (fun i ↦ g i.succ (r i.succ + 1))) -
          X (Fin.cons (g 0 k) (fun i ↦ g i.succ (r i.succ + 1)))) := by
      rw [← Finset.sum_subset (Finset.range_mono (a := r 0 + 1) (b := m) (by have := hr 0; omega))
        fun k _ hk ↦ by rw [Finset.mem_range, not_lt] at hk; simp [show ¬ k ≤ r 0 by omega]]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp [show k ≤ r 0 by omega]
    have h0_mem : Fin.cons (g 0 0) (fun i ↦ g i.succ (r i.succ + 1)) ∈ paramBox T :=
      mem_paramBox_iff.mpr fun j ↦ by
        cases j using Fin.cases with
        | zero => exact hg_box 0 0 (Nat.zero_le m)
        | succ l => exact hg_box l.succ (r l.succ + 1) (by have := hr l.succ; omega)
    rw [hrange,
      Finset.sum_range_sub (fun k ↦ X (Fin.cons (g 0 k) (fun i ↦ g i.succ (r i.succ + 1)))),
      hX0 _ h0_mem ⟨0, by simp [hg0 0]⟩, sub_zero]
    congr 1; ext i; cases i using Fin.cases <;> rfl

private def lexLt {d m : ℕ} (α β : Fin d → Fin m) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j < i → α j = β j) ∧ α i < β i

private lemma exists_lexLt_max {d m : ℕ} (S : Finset (Fin d → Fin m)) (hS : S.Nonempty) :
    ∃ β ∈ S, ∀ α ∈ S, α ≠ β → lexLt α β := by
  induction d with
  | zero =>
    obtain ⟨β, hβ⟩ := hS
    exact ⟨β, hβ, fun α _ hne ↦ absurd (Subsingleton.elim α β) hne⟩
  | succ d ih =>
    let m₀ : Fin m := (S.image fun α ↦ α 0).max' (hS.image _)
    let S₀ : Finset (Fin (d + 1) → Fin m) := S.filter fun α ↦ α 0 = m₀
    have hS₀ : S₀.Nonempty := by
      obtain ⟨β, hβS, hβ0⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hS.image fun α ↦ α 0))
      exact ⟨β, Finset.mem_filter.mpr ⟨hβS, hβ0⟩⟩
    obtain ⟨t_max, ht_mem, ht_max⟩ := ih (S₀.image Fin.tail) (hS₀.image _)
    obtain ⟨β, hβS₀, hβ_tail⟩ := Finset.mem_image.mp ht_mem
    obtain ⟨hβS, hβ0⟩ := Finset.mem_filter.mp hβS₀
    refine ⟨β, hβS, fun α hαS hne ↦ ?_⟩
    have hle : α 0 ≤ m₀ :=
      Finset.le_max' (S.image fun α ↦ α 0) (α 0) (Finset.mem_image_of_mem _ hαS)
    by_cases hα0 : α 0 = m₀
    · have hαS₀ : α ∈ S₀ := Finset.mem_filter.mpr ⟨hαS, hα0⟩
      have htail_ne : Fin.tail α ≠ Fin.tail β := fun heq ↦ hne (by
        ext i; cases i using Fin.cases with
        | zero => exact congrArg Fin.val (hα0.trans hβ0.symm)
        | succ j => exact congrArg Fin.val (congrFun heq j))
      obtain ⟨i', hi'_eq, hi'_lt⟩ :=
        ht_max (Fin.tail α) (Finset.mem_image_of_mem _ hαS₀)
          (fun h ↦ htail_ne (h.trans hβ_tail.symm))
      rw [← hβ_tail] at hi'_eq hi'_lt
      refine ⟨i'.succ, fun j hj ↦ ?_, hi'_lt⟩
      cases j using Fin.cases with
      | zero => exact hα0.trans hβ0.symm
      | succ k => exact hi'_eq k (Fin.succ_lt_succ_iff.mp hj)
    · exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), lt_of_le_of_ne (hβ0 ▸ hle) (hβ0 ▸ hα0)⟩

private lemma iIndepFun_of_lex_fil {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ}
    {𝒢 : (Fin d → Fin m) → MeasurableSpace Ω}
    {X : (Fin d → Fin m) → Ω → ℕ}
    (hInd : ∀ β : Fin d → Fin m, Indep (𝒢 β) (MeasurableSpace.comap (X β) inferInstance) P)
    (hAdapt : ∀ α β : Fin d → Fin m, lexLt α β → Measurable[𝒢 β] (X α)) :
    iIndepFun X P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S E _
  suffices h : ∀ k : ℕ, ∀ T : Finset (Fin d → Fin m), T.card = k →
      P (⋂ α ∈ T, X α ⁻¹' E α) = ∏ α ∈ T, P (X α ⁻¹' E α) from h S.card S rfl
  intro k
  induction k with
  | zero =>
    intro T hT
    rw [Finset.card_eq_zero.mp hT]; simp
  | succ k ih =>
    intro T hT
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨β, hβT, hβ_max⟩ := exists_lexLt_max T hT_ne
    let T' := T.erase β
    have hT'_card : T'.card = k := by rw [Finset.card_erase_of_mem hβT]; omega
    have h_inter : (⋂ α ∈ T, X α ⁻¹' E α) = (⋂ α ∈ T', X α ⁻¹' E α) ∩ (X β ⁻¹' E β) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff]
      refine ⟨fun h ↦ ⟨fun α hα ↦ h α (Finset.mem_of_mem_erase hα), h β hβT⟩,
        fun ⟨h1, h2⟩ α hα ↦ ?_⟩
      by_cases hαβ : α = β
      · subst hαβ; exact h2
      · exact h1 α (Finset.mem_erase.mpr ⟨hαβ, hα⟩)
    have hT'_meas : MeasurableSet[𝒢 β] (⋂ α ∈ T', X α ⁻¹' E α) :=
      Finset.measurableSet_biInter T' fun α hα ↦
        hAdapt α β (hβ_max α (Finset.mem_of_mem_erase hα) (Finset.ne_of_mem_erase hα))
          MeasurableSpace.measurableSet_top
    have hind_β : P ((⋂ α ∈ T', X α ⁻¹' E α) ∩ (X β ⁻¹' E β)) =
        P (⋂ α ∈ T', X α ⁻¹' E α) * P (X β ⁻¹' E β) := by
      have hae := (hInd β) (⋂ α ∈ T', X α ⁻¹' E α) (X β ⁻¹' E β) hT'_meas
        ⟨E β, trivial, rfl⟩
      simp only [ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply] at hae
      exact hae
    rw [h_inter, hind_β, ih T' hT'_card, ← Finset.mul_prod_erase T _ hβT, mul_comm]

/-- **Multiparameter Poisson alternating-parity expectation bound** (Lemma 3.2 of
Bardina–Jolis–Rovira 2000, cited in Section 3.2, lines 521–524 of `arXiv:2504.00733`):
for a $d$-parameter Poisson process $N_\mu$ of rate $\mu \geq 0$ on $[0, T]$,
$0 \leq s \leq t \leq T$, even $m \in \mathbb{N}$, and $u^1, \dots, u^m \in (s, t]$,
$$\left|\mathbb{E}\left[(-1)^{\sum_{j=1}^m N_\mu(u^j)}\right]\right| \leq
  \prod_{i=1}^d \exp\left(-2 \mu S_i \sum_{j=1}^{m/2} (u_i^{(2j)} - u_i^{(2j-1)})\right),$$
where $S_i = \prod_{l \neq i} s_l$ and $u_i^{(1)} \leq \dots \leq u_i^{(m)}$ are the sorted
$i$-th coordinates. -/
theorem multiparameterPoisson_alternating_parity_le {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : (Fin d → ℝ) → MeasurableSpace Ω} {T : Fin d → ℝ} {μ : ℝ≥0}
    {N : (Fin d → ℝ) → Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hN : IsMultiparameterPoissonProcess ℱ T μ N P)
    {s t : Fin d → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {m : ℕ} (hm : Even m) (u : Fin m → Fin d → ℝ)
    (hu : ∀ j : Fin m, u j ∈ openClosedRect s t) :
    |∫ ω, (-1 : ℝ) ^ (∑ j : Fin m, N (u j) ω) ∂P| ≤
      ∏ i : Fin d, Real.exp (-2 * (μ : ℝ) * (∏ l ∈ Finset.univ.erase i, s l) *
        ∑ j : Fin (m / 2),
          (u (Tuple.sort (fun p ↦ u p i) ⟨2 * j.1 + 1, by omega⟩) i -
            u (Tuple.sort (fun p ↦ u p i) ⟨2 * j.1, by omega⟩) i)) := by
  obtain ⟨r, hr⟩ := hm
  have hm2 : m = 2 * r := by omega
  clear hr
  subst hm2
  by_cases hr0 : r = 0
  · subst hr0; simp [probReal_univ]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    calc |∫ ω, (-1 : ℝ) ^ (∑ j : Fin (2 * r), N (u j) ω) ∂P|
        ≤ ∫ ω, |(-1 : ℝ) ^ (∑ j : Fin (2 * r), N (u j) ω)| ∂P := by
          rw [← Real.norm_eq_abs]
          exact (norm_integral_le_integral_norm _).trans_eq (by simp)
      _ = 1 := by simp [probReal_univ]
  have hT_nn : ∀ i : Fin d, 0 ≤ T i := fun i ↦ (hs i).trans ((hst i).trans (htT i))
  let g (i : Fin d) (k : ℕ) : ℝ :=
    if hk : 0 < k ∧ k ≤ 2 * r then u (Tuple.sort (fun p ↦ u p i) ⟨k - 1, by omega⟩) i else 0
  have hg0 : ∀ i : Fin d, g i 0 = 0 := fun i ↦ by simp [g]
  have hg_mono : ∀ (i : Fin d) {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ 2 * r → g i k₁ ≤ g i k₂ := by
    intro i k₁ k₂ hk hk₂
    by_cases hk₁ : k₁ = 0
    · subst hk₁; simp only [hg0]; dsimp only [g]; split_ifs with h
      · exact (hs i).trans ((mem_openClosedRect_iff.mp (hu _)) i).1.le
      · exact le_rfl
    · have h1 : 0 < k₁ ∧ k₁ ≤ 2 * r := ⟨by omega, by omega⟩
      have h2 : 0 < k₂ ∧ k₂ ≤ 2 * r := ⟨by omega, hk₂⟩
      simp only [g, h1, h2, and_self, ↓reduceDIte]
      exact Tuple.monotone_sort (fun p ↦ u p i) (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  have hg_box_coord : ∀ (i : Fin d) (k : ℕ), k ≤ 2 * r → g i k ∈ Set.Icc 0 (T i) := by
    intro i k hk
    by_cases h0 : k = 0
    · simp [g, h0, hT_nn i]
    · have hmem : 0 < k ∧ k ≤ 2 * r := ⟨by omega, hk⟩
      simp only [g, hmem, and_self, ↓reduceDIte]
      have hu_i := (mem_openClosedRect_iff.mp (hu (Tuple.sort (fun p ↦ u p i) ⟨k - 1, by omega⟩))) i
      exact ⟨(hs i).trans hu_i.1.le, hu_i.2.trans (htT i)⟩
  have hg_box : ∀ (α : Fin d → Fin (2 * r)) (k : ℕ), k ≤ 1 →
      (fun i : Fin d ↦ g i ((α i).1 + k)) ∈ paramBox T := fun α k hk ↦
    mem_paramBox_iff.mpr fun i ↦ hg_box_coord i ((α i).1 + k) (by have := (α i).2; omega)
  let s_cell (α : Fin d → Fin (2 * r)) : Fin d → ℝ := fun i ↦ g i (α i).1
  let t_cell (α : Fin d → Fin (2 * r)) : Fin d → ℝ := fun i ↦ g i ((α i).1 + 1)
  have hst_cell : ∀ α : Fin d → Fin (2 * r), s_cell α ≤ t_cell α := fun α i ↦
    hg_mono i (Nat.le_succ _) (by have := (α i).2; omega)
  have hspec (α : Fin d → Fin (2 * r)) :=
    hN.rectIncrement_spec (hg_box α 0 (by omega)) (hg_box α 1 (by omega)) (hst_cell α)
  let Δ (α : Fin d → Fin (2 * r)) : Ω → ℕ := Classical.choose (hspec α)
  have hΔ_eq (α : Fin d → Fin (2 * r)) (ω : Ω) :
      rectIncrement (fun x ↦ (N x ω : ℝ)) (s_cell α) (t_cell α) = (Δ α ω : ℝ) :=
    (Classical.choose_spec (hspec α)).1 ω
  have hΔ_meas (α : Fin d → Fin (2 * r)) : Measurable (Δ α) :=
    (Classical.choose_spec (hspec α)).2.1
  have hΔ_ind (α : Fin d → Fin (2 * r)) :
      Indep (coordSupFiltration ℱ T (s_cell α)) (MeasurableSpace.comap (Δ α) inferInstance) P :=
    (Classical.choose_spec (hspec α)).2.2.1
  have hΔ_law (α : Fin d → Fin (2 * r)) :=
    (Classical.choose_spec (hspec α)).2.2.2
  have hΔ_adapt : ∀ α β : Fin d → Fin (2 * r), lexLt α β →
      Measurable[coordSupFiltration ℱ T (s_cell β)] (Δ α) := by
    intro α β ⟨i, _, hi_lt⟩
    have hle_coord : t_cell α i ≤ s_cell β i :=
      hg_mono i (Nat.succ_le_of_lt hi_lt) (by have := (β i).2; omega)
    have hle_pt : t_cell α ≤ Function.update T i (s_cell β i) := fun l ↦ by
      by_cases hl : l = i
      · subst hl; simpa using hle_coord
      · simp only [Function.update_of_ne hl]
        exact ((mem_paramBox_iff.mp (hg_box α 1 (by omega))) l).2
    have hv_box : Function.update T i (s_cell β i) ∈ paramBox T := mem_paramBox_iff.mpr fun l ↦ by
      by_cases hl : l = i
      · subst hl; simpa using mem_paramBox_iff.mp (hg_box β 0 (by omega)) l
      · simp [hl, hT_nn l]
    have hΔ_Ft : Measurable[ℱ (t_cell α)] (Δ α) := by
      have hreal : Measurable[ℱ (t_cell α)]
          (fun ω ↦ rectIncrement (fun x ↦ (N x ω : ℝ)) (s_cell α) (t_cell α)) := by
        simp only [rectIncrement_def]
        refine Finset.measurable_sum _ fun J _ ↦ Measurable.const_mul ?_ _
        have hcorn_box : rectCorner (s_cell α) (t_cell α) J ∈ paramBox T :=
          mem_paramBox_iff.mpr fun l ↦
            ⟨((mem_paramBox_iff.mp (hg_box α 0 (by omega))) l).1.trans
              ((rectCorner_mem_Icc (hst_cell α) J).1 l),
              ((rectCorner_mem_Icc (hst_cell α) J).2 l).trans
              ((mem_paramBox_iff.mp (hg_box α 1 (by omega))) l).2⟩
        exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
          ((hN.adapted _ hcorn_box).mono (hN.filtration_mono hcorn_box
            (hg_box α 1 (by omega)) (rectCorner_mem_Icc (hst_cell α) J).2) le_rfl)
      have hnat_eq : (fun ω ↦ (Δ α ω : ℝ)) =
          fun ω ↦ rectIncrement (fun x ↦ (N x ω : ℝ)) (s_cell α) (t_cell α) :=
        funext fun ω ↦ (hΔ_eq α ω).symm
      intro s _
      have hpre : Δ α ⁻¹' s = (fun ω ↦ (Δ α ω : ℝ)) ⁻¹' (Set.range fun x : s ↦ (x.1 : ℝ)) := by
        ext ω; simp [Nat.cast_inj]
      rw [hpre]
      exact (hnat_eq ▸ hreal) (Set.countable_range _).measurableSet
    exact hΔ_Ft.mono ((hN.filtration_mono (hg_box α 1 (by omega)) hv_box hle_pt).trans
      (le_iSup (fun l ↦ ℱ (Function.update T l (s_cell β l))) i)) le_rfl
  let c (α : Fin d → Fin (2 * r)) : ℕ :=
    (Finset.univ.filter fun j : Fin (2 * r) ↦
      ∀ i : Fin d, (α i).1 ≤ ((Tuple.sort (fun p ↦ u p i)).symm j).1).card
  have hsum_eq : ∀ ω : Ω, ∑ j : Fin (2 * r), N (u j) ω =
      ∑ α : Fin d → Fin (2 * r), c α * Δ α ω := by
    intro ω
    have hNj (j : Fin (2 * r)) : (N (u j) ω : ℝ) =
        ∑ α : Fin d → Fin (2 * r),
          (if ∀ i : Fin d, (α i).1 ≤ ((Tuple.sort (fun p ↦ u p i)).symm j).1 then
            (Δ α ω : ℝ) else 0) := by
      let r_j (i : Fin d) : ℕ := ((Tuple.sort (fun p ↦ u p i)).symm j).1
      have hgrid := rectIncrement_grid_sum (fun i ↦ hT_nn i) (fun x ↦ (N x ω : ℝ))
        (fun x hx hax ↦ by exact_mod_cast hN.vanishes_axes x hx hax ω)
        g hg0 hg_box_coord r_j (fun i ↦ ((Tuple.sort (fun p ↦ u p i)).symm j).2)
      have hu_eq : (fun i : Fin d ↦ g i (r_j i + 1)) = u j := by
        ext i
        have hpos : 0 < r_j i + 1 ∧ r_j i + 1 ≤ 2 * r :=
          ⟨by omega, ((Tuple.sort (fun p ↦ u p i)).symm j).2⟩
        simp only [g, hpos, and_self, ↓reduceDIte, Nat.add_sub_cancel]
        exact congrArg (fun p ↦ u p i) ((Tuple.sort (fun p ↦ u p i)).apply_symm_apply j)
      rw [hu_eq] at hgrid
      rw [← hgrid]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      split_ifs with h
      · exact hΔ_eq α ω
      · rfl
    have hcast : ((∑ j : Fin (2 * r), N (u j) ω : ℕ) : ℝ) =
        ((∑ α : Fin d → Fin (2 * r), c α * Δ α ω : ℕ) : ℝ) := by
      push_cast
      simp_rw [hNj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [c, Finset.sum_ite, mul_comm]
    exact_mod_cast hcast
  have hInd_all : iIndepFun (fun α (ω : Ω) ↦ c α * Δ α ω) P :=
    (iIndepFun_of_lex_fil hΔ_ind hΔ_adapt).comp (fun α k ↦ c α * k) fun _ ↦ measurable_id
  have hpgf_prod : ∫ ω, (-1 : ℝ) ^ (∑ j : Fin (2 * r), N (u j) ω) ∂P =
      ∏ α : Fin d → Fin (2 * r), ∫ ω, (-1 : ℝ) ^ (c α * Δ α ω) ∂P := by
    have heq : (fun ω ↦ (-1 : ℝ) ^ (∑ j : Fin (2 * r), N (u j) ω)) =
        fun ω ↦ (-1 : ℝ) ^ (∑ α : Fin d → Fin (2 * r), c α * Δ α ω) :=
      funext fun ω ↦ by rw [hsum_eq ω]
    rw [heq]
    simpa [TauCeti.Probability.pgf_def] using
      TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one hInd_all Finset.univ
        (fun α _ ↦ (measurable_const.mul (hΔ_meas α)).aemeasurable) (t := -1) (by norm_num)
  rw [hpgf_prod, Finset.abs_prod]
  let z0 : Fin (2 * r) := ⟨0, Nat.mul_pos Nat.two_pos (Nat.pos_of_ne_zero hr0)⟩
  let emb (p : Fin d × Fin r) : Fin d → Fin (2 * r) :=
    Function.update (fun _ ↦ z0) p.1 ⟨2 * p.2.1 + 1, by have := p.2.2; omega⟩
  have hemb_inj : Function.Injective emb := by
    intro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    have hne0 : (⟨2 * k₁.1 + 1, by have := k₁.2; omega⟩ : Fin (2 * r)) ≠ z0 :=
      fun h ↦ by have hv := congrArg Fin.val h; dsimp only [z0] at hv; omega
    have hi : i₁ = i₂ := by
      by_contra hne
      have hval := congrFun heq i₁
      simp only [emb, Function.update_self, Function.update_of_ne hne] at hval
      exact hne0 hval
    subst hi
    have hk := congrFun heq i₁
    simp only [emb, Function.update_self] at hk
    have hk_val : 2 * k₁.1 + 1 = 2 * k₂.1 + 1 := Fin.mk.inj_iff.mp hk
    exact Prod.ext rfl (Fin.ext (by linarith))
  let S_cells : Finset (Fin d → Fin (2 * r)) := Finset.univ.image emb
  have hfactor_le_one : ∀ α : Fin d → Fin (2 * r),
      |∫ ω, (-1 : ℝ) ^ (c α * Δ α ω) ∂P| ≤ 1 := fun α ↦ by
    calc |∫ ω, (-1 : ℝ) ^ (c α * Δ α ω) ∂P|
        ≤ ∫ ω, |(-1 : ℝ) ^ (c α * Δ α ω)| ∂P := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := P) (fun ω ↦ (-1 : ℝ) ^ (c α * Δ α ω))
      _ = 1 := by simp [probReal_univ]
  calc ∏ α : Fin d → Fin (2 * r), |∫ ω, (-1 : ℝ) ^ (c α * Δ α ω) ∂P|
      = (∏ α ∈ S_cells, |∫ ω, (-1 : ℝ) ^ (c α * Δ α ω) ∂P|) *
          (∏ α ∈ Finset.univ \ S_cells, |∫ ω, (-1 : ℝ) ^ (c α * Δ α ω) ∂P|) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S_cells), mul_comm]
    _ ≤ (∏ α ∈ S_cells, |∫ ω, (-1 : ℝ) ^ (c α * Δ α ω) ∂P|) * 1 :=
        mul_le_mul_of_nonneg_left
          ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            (fun α _ ↦ hfactor_le_one α)).trans_eq (by simp))
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ = ∏ p : Fin d × Fin r, |∫ ω, (-1 : ℝ) ^ (c (emb p) * Δ (emb p) ω) ∂P| := by
        rw [mul_one]; exact Finset.prod_image fun _ _ _ _ h ↦ hemb_inj h
    _ = ∏ i : Fin d, ∏ k : Fin r, |∫ ω, (-1 : ℝ) ^ (c (emb (i, k)) * Δ (emb (i, k)) ω) ∂P| :=
        Fintype.prod_prod_type _
    _ ≤ ∏ i : Fin d, Real.exp (-2 * (μ : ℝ) * (∏ l ∈ Finset.univ.erase i, s l) *
          ∑ j : Fin ((2 * r) / 2),
            (u (Tuple.sort (fun p ↦ u p i) ⟨2 * j.1 + 1, by omega⟩) i -
              u (Tuple.sort (fun p ↦ u p i) ⟨2 * j.1, by omega⟩) i)) := by
        refine Finset.prod_le_prod₀
          (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        have hsum_idx :
            (∑ j : Fin ((2 * r) / 2),
              (u (Tuple.sort (fun p ↦ u p i) ⟨2 * j.1 + 1, by omega⟩) i -
                u (Tuple.sort (fun p ↦ u p i) ⟨2 * j.1, by omega⟩) i)) =
            ∑ k : Fin r,
              (u (Tuple.sort (fun p ↦ u p i) ⟨2 * k.1 + 1, by omega⟩) i -
                u (Tuple.sort (fun p ↦ u p i) ⟨2 * k.1, by omega⟩) i) :=
          Fintype.sum_equiv (finCongr (by omega)) _ _ fun k ↦ by simp
        rw [hsum_idx, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
        let α := emb (i, k)
        have hc_odd : Odd (c α) := by
          let σ_i := Tuple.sort (fun p ↦ u p i)
          have hfilt : (Finset.univ.filter fun j : Fin (2 * r) ↦
              ∀ l : Fin d, (α l).1 ≤ ((Tuple.sort (fun p ↦ u p l)).symm j).1) =
              Finset.univ.filter fun j : Fin (2 * r) ↦ 2 * k.1 + 1 ≤ (σ_i.symm j).1 := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun h ↦ by simpa [α, emb, σ_i] using h i, fun h l ↦ ?_⟩
            by_cases hli : l = i
            · subst hli; simpa [α, emb, σ_i] using h
            · simp [α, emb, hli, z0]
          have hcard_eq : c α = 2 * r - (2 * k.1 + 1) := by
            dsimp only [c]; rw [hfilt]
            have hbij : (Finset.univ.filter fun j : Fin (2 * r) ↦ 2 * k.1 + 1 ≤ (σ_i.symm j).1) =
                (Finset.Ico (2 * k.1 + 1) (2 * r)).attach.image
                  fun x ↦ σ_i ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
              refine ⟨fun h ↦ ⟨(σ_i.symm j).1, ⟨h, (σ_i.symm j).2⟩, σ_i.apply_symm_apply j⟩, ?_⟩
              rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
              simpa using hx1
            rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by
              have h1 := σ_i.injective h
              exact Subtype.ext (congrArg Fin.val h1)), Finset.card_attach, Nat.card_Ico]
          refine ⟨r - k.1 - 1, ?_⟩
          have := k.2; omega
        have hpow_neg : ∀ n : ℕ, (-1 : ℝ) ^ (c α * n) = (-1 : ℝ) ^ n := fun n ↦ by
          rw [pow_mul, hc_odd.neg_one_pow]
        have hpgf_α : ∫ ω, (-1 : ℝ) ^ (c α * Δ α ω) ∂P =
            Real.exp (-2 * ((μ : ℝ) * ∏ l : Fin d, (t_cell α l - s_cell α l))) := by
          simp_rw [hpow_neg]
          let rate : ℝ≥0 := μ * ⟨∏ l : Fin d, (t_cell α l - s_cell α l),
            Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (hst_cell α l)⟩
          have hlaw : HasLaw (Δ α) (poissonMeasure rate) P := hΔ_law α
          rw [← integral_map (hΔ_meas α).aemeasurable
            (measurable_of_countable (fun m_val : ℕ ↦ (-1 : ℝ) ^ m_val)).aestronglyMeasurable,
            hlaw.map_eq,
            show (∫ m_val : ℕ, (-1 : ℝ) ^ m_val ∂poissonMeasure rate) =
              TauCeti.Probability.pgf id (poissonMeasure rate) (-1) by
              simp [TauCeti.Probability.pgf_def],
            TauCeti.Probability.pgf_poissonMeasure]
          have hrate : (rate : ℝ) = (μ : ℝ) * ∏ l : Fin d, (t_cell α l - s_cell α l) := rfl
          congr 1; rw [hrate]; ring
        rw [hpgf_α, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        have hprod_α : ∏ l : Fin d, (t_cell α l - s_cell α l) =
            (u (Tuple.sort (fun p ↦ u p i) ⟨2 * k.1 + 1, by omega⟩) i -
              u (Tuple.sort (fun p ↦ u p i) ⟨2 * k.1, by omega⟩) i) *
            ∏ l ∈ Finset.univ.erase i, u (Tuple.sort (fun p ↦ u p l) ⟨0, by omega⟩) l := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hi_diff : t_cell α i - s_cell α i =
              u (Tuple.sort (fun p ↦ u p i) ⟨2 * k.1 + 1, by omega⟩) i -
              u (Tuple.sort (fun p ↦ u p i) ⟨2 * k.1, by omega⟩) i := by
            have h1 : 0 < 2 * k.1 + 1 + 1 ∧ 2 * k.1 + 1 + 1 ≤ 2 * r :=
              ⟨by omega, by have := k.2; omega⟩
            have h2 : 0 < 2 * k.1 + 1 ∧ 2 * k.1 + 1 ≤ 2 * r := ⟨by omega, by have := k.2; omega⟩
            simp only [t_cell, s_cell, α, emb, Function.update_self, g, h1, h2, and_self,
              ↓reduceDIte, Nat.add_sub_cancel]
          rw [hi_diff]; congr 1
          refine Finset.prod_congr rfl fun l hl ↦ ?_
          have hli : l ≠ i := (Finset.mem_erase.mp hl).1
          simp [t_cell, s_cell, α, emb, hli, g, z0]
        have hS_le : ∏ l ∈ Finset.univ.erase i, s l ≤
            ∏ l ∈ Finset.univ.erase i, u (Tuple.sort (fun p ↦ u p l) ⟨0, by omega⟩) l :=
          Finset.prod_le_prod₀ (fun l _ ↦ hs l) fun l _ ↦
            ((mem_openClosedRect_iff.mp (hu _)) l).1.le
        have hgap_nn : 0 ≤ u (Tuple.sort (fun p ↦ u p i) ⟨2 * k.1 + 1, by omega⟩) i -
            u (Tuple.sort (fun p ↦ u p i) ⟨2 * k.1, by omega⟩) i :=
          sub_nonneg.mpr (Tuple.monotone_sort (fun p ↦ u p i)
            (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
        have hμ_nn : (0 : ℝ) ≤ μ := μ.2
        rw [hprod_α]
        have hfac : 0 ≤ 2 * (μ : ℝ) *
            (u (Tuple.sort (fun p ↦ u p i) ⟨2 * k.1 + 1, by omega⟩) i -
              u (Tuple.sort (fun p ↦ u p i) ⟨2 * k.1, by omega⟩) i) := by positivity
        nlinarith

end PoissonAlternatingParity

end Papers.arxiv_2504_00733
