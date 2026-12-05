module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Rik
   Versendaal, "A limit theorem for the total progeny distribution of multi-type branching
   processes", arXiv:2503.22518, https://arxiv.org/abs/2503.22518v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeGood
public import Papers.arxiv_2503_22518.Defs

import Mathlib.Probability.Independence.InfinitePi

/-!
# Implicit PGF System and Lagrange Inversion for Multi-Type Total Progeny (`arXiv:2503.22518`)

Formalizes Section 3.1 of Hoogendijk, Kryven, and Versendaal (`arXiv:2503.22518`):
- Good's implicit formal power series system `G_{T^{(i)}}(s) = s_i G_{X_i}(G_{T^{(1)}}(s), ...,
  G_{T^{(m)}}(s))` for the root-indexed total progeny probability generating functions, identifying
  `totalProgenyPGF μ` with `MvPowerSeries.implicitTreeSeries (offspringPGF μ)`.
- Good's multivariate Lagrange inversion formula for `[s^α] F(G_{T^{(1)}}(s), ..., G_{T^{(m)}}(s))`
  and its specialization to the total progeny probability `P(T = n)` for any root type
  distribution `p ∈ Δ_m`.
- The arborescent multivariate Lagrange inversion formula over `0`-rooted directed arborescences
  on `{0, 1, ..., m}` for `F(G_{T^{(1)}}(s), ..., G_{T^{(m)}}(s))` and for `P(T = n)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_22518.constantCoeff_totalProgenyPGF`,
  `Papers.arxiv_2503_22518.hasSubst_totalProgenyPGF`,
  `Papers.arxiv_2503_22518.totalProgenyPGF_eq_X_mul_subst`,
  `Papers.arxiv_2503_22518.totalProgenyPGF_eq_implicitTreeSeries`:
  Good's implicit system for the root-indexed total progeny probability generating functions.
- `Papers.arxiv_2503_22518.coeff_subst_totalProgenyPGF_goodLagrange`,
  `Papers.arxiv_2503_22518.totalProgenyProb_eq_sum_goodLagrange`:
  Good's multivariate Lagrange inversion formula and total progeny probability representation.
- `Papers.arxiv_2503_22518.mul_coeff_subst_totalProgenyPGF_arborescent`,
  `Papers.arxiv_2503_22518.mul_totalProgenyProb_eq_sum_arborescence`:
  arborescent multivariate Lagrange inversion and positive tree-derivative representation of
  `P(T = n)`.

## Source correspondence

`mixing_in_multitype_bps.tex` (`\label{sec:proof}`, Section 3.1):
- `\label{lem:implicit_system}`: `totalProgenyPGF_eq_X_mul_subst`,
  `totalProgenyPGF_eq_implicitTreeSeries`.
- `\label{lem:good_lagrange}`: `coeff_subst_totalProgenyPGF_goodLagrange`.
- Remark 3.3 (lines 234–239): `totalProgenyProb_eq_sum_goodLagrange`.
- `\label{lem:arborescent_good_lagrange}`: `mul_coeff_subst_totalProgenyPGF_arborescent`,
  `mul_totalProgenyProb_eq_sum_arborescence`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2503_22518

/-! ### 1. Formal power series coefficient helpers -/

section PowerSeriesHelpers

private lemma degree_eq_zero_iff {σ : Type*} (a : σ →₀ ℕ) :
    Finsupp.degree a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  by_cases hi : i ∈ a.support
  · have hle : a i ≤ Finsupp.degree a := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
  · exact Finsupp.notMem_support_iff.mp hi

private lemma one_le_degree_of_ne_zero {σ : Type*} {a : σ →₀ ℕ} (ha : a ≠ 0) :
    1 ≤ Finsupp.degree a := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp ha
  exact (Nat.one_le_iff_ne_zero.mpr hj).trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj))

private lemma coeff_X_mul {σ : Type*} (i : σ) (f : MvPowerSeries σ ℝ) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.X i * f) =
      if α i = 0 then 0 else MvPowerSeries.coeff (α - Finsupp.single i 1) f := by
  classical
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  by_cases hi : α i = 0
  · simp [hi, show ¬ Finsupp.single i 1 ≤ α from fun h ↦ by have := h i; simp [hi] at this]
  · simp [hi, Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)]

private lemma coeff_pow_eq_zero_of_degree_lt {m : ℕ} {T : Fin m → MvPowerSeries (Fin m) ℝ}
    (hT : ∀ i, MvPowerSeries.constantCoeff (T i) = 0) (i : Fin m) :
    ∀ (r : ℕ) (β : Fin m →₀ ℕ), Finsupp.degree β < r →
      MvPowerSeries.coeff β (T i ^ r) = 0
  | 0, _, hβ => by omega
  | r + 1, β, hβ => by
    classical
    rw [pow_succ', MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp huv)
    rw [map_add Finsupp.degree] at hdeg
    by_cases hu0 : uv.1 = 0
    · rw [hu0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hT i, zero_mul]
    · have hu1 := one_le_degree_of_ne_zero hu0
      rw [coeff_pow_eq_zero_of_degree_lt hT i r uv.2 (by omega), mul_zero]

private lemma coeff_finsuppProd_eq_zero_of_degree_lt {m : ℕ}
    {T : Fin m → MvPowerSeries (Fin m) ℝ}
    (hT : ∀ i, MvPowerSeries.constantCoeff (T i) = 0) (e : Fin m →₀ ℕ) :
    ∀ β : Fin m →₀ ℕ, Finsupp.degree β < Finsupp.degree e →
      MvPowerSeries.coeff β (e.prod fun j d ↦ T j ^ d) = 0 := by
  classical
  induction e using Finsupp.induction with
  | zero => intro β hβ; simp at hβ
  | single_add j d e _ _ ih =>
    have hmul : ((Finsupp.single j d + e).prod fun k r ↦ T k ^ r) =
        T j ^ d * (e.prod fun k r ↦ T k ^ r) := by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      exact congrArg (· * _) (Finsupp.prod_single_index (pow_zero _))
    intro β hβ
    rw [map_add Finsupp.degree, Finsupp.degree_single] at hβ
    rw [hmul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp huv)
    rw [map_add Finsupp.degree] at hdeg
    rcases lt_or_ge (Finsupp.degree uv.1) d with hlt1 | hge1
    · rw [coeff_pow_eq_zero_of_degree_lt hT j d uv.1 hlt1, zero_mul]
    · rw [ih uv.2 (by omega), mul_zero]

private lemma coeff_finset_prod_general {m : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → MvPowerSeries (Fin m) ℝ) (n : Fin m →₀ ℕ) :
    MvPowerSeries.coeff n (∏ p ∈ s, g p) =
      ∑ β ∈ (s.pi fun _ ↦ Finset.Iic n).filter
          (fun β : ∀ p ∈ s, Fin m →₀ ℕ ↦ ∑ p ∈ s.attach, β p.1 p.2 = n),
        ∏ p ∈ s.attach, MvPowerSeries.coeff (β p.1 p.2) (g p.1) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, MvPowerSeries.coeff_one, Finset.attach_empty]
    by_cases hn : n = 0
    · subst hn
      rw [Finset.sum_eq_single_of_mem (Finset.Pi.empty _) (by simp)]
      · simp
      · intro β _ hβ
        exfalso; apply hβ
        ext p hp
        exact (Finset.notMem_empty p hp).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      symm; refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have h0 : ∑ p ∈ (∅ : Finset ι).attach, β p.1 p.2 = n := (Finset.mem_filter.mp hβ).2
      rw [Finset.attach_empty, Finset.sum_empty] at h0
      exact absurd h0.symm hn
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
    simp_rw [ih, Finset.mul_sum]
    rw [← Finset.sum_sigma
      (f := fun z : Σ _ : (Fin m →₀ ℕ) × (Fin m →₀ ℕ), ∀ p ∈ s, Fin m →₀ ℕ ↦
        MvPowerSeries.coeff z.1.1 (g a) *
          ∏ p ∈ s.attach, MvPowerSeries.coeff (z.2 p.1 p.2) (g p.1))]
    let S_src := (Finset.antidiagonal n).sigma fun uv ↦
      (s.pi fun _ ↦ Finset.Iic uv.2).filter
        (fun β : ∀ p ∈ s, Fin m →₀ ℕ ↦ ∑ p ∈ s.attach, β p.1 p.2 = uv.2)
    let S_tgt := ((insert a s).pi fun _ ↦ Finset.Iic n).filter
      (fun β : ∀ p ∈ insert a s, Fin m →₀ ℕ ↦ ∑ p ∈ (insert a s).attach, β p.1 p.2 = n)
    refine Finset.sum_bij
      (fun x _ (p : ι) (hp : p ∈ insert a s) ↦
        if hpa : p = a then x.1.1 else x.2 p ((Finset.mem_insert.mp hp).resolve_left hpa))
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun β hβ ↦ ?_) (fun x _ ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
        Finset.mem_pi, Finset.mem_Iic] at hx ⊢
      have hsum_ins : (∑ p ∈ (insert a s).attach,
          if hpa : p.1 = a then x.1.1
          else x.2 p.1 ((Finset.mem_insert.mp p.2).resolve_left hpa)) = n := by
        rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]),
          Finset.sum_image
            (g := fun p : {x // x ∈ s} ↦
              (⟨p.1, Finset.mem_insert_of_mem p.2⟩ : {x // x ∈ insert a s}))
            (fun p _ q _ hpq ↦ Subtype.ext (congrArg (fun z : {x // x ∈ insert a s} ↦ z.1) hpq))]
        simp only [↓reduceDIte]
        have hcongr : ∑ p ∈ s.attach,
            (if hpa : p.1 = a then x.1.1 else
              x.2 p.1 ((Finset.mem_insert.mp (Finset.mem_insert_of_mem p.2)).resolve_left hpa)) =
            ∑ p ∈ s.attach, x.2 p.1 p.2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hpa : p.1 ≠ a := fun h ↦ ha (h ▸ p.2)
          simp [hpa]
        rw [hcongr, hx.2.2, hx.1]
      refine ⟨fun p hp ↦ ?_, hsum_ins⟩
      by_cases hpa : p = a
      · simp only [hpa, ↓reduceDIte]; intro j
        have h := DFunLike.congr_fun hx.1 j; simp only [Finsupp.coe_add, Pi.add_apply] at h; omega
      · simp only [hpa, ↓reduceDIte]; intro j
        have h1 := hx.2.1 p ((Finset.mem_insert.mp hp).resolve_left hpa) j
        have h2 := DFunLike.congr_fun hx.1 j; simp only [Finsupp.coe_add, Pi.add_apply] at h2; omega
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter] at hx₁ hx₂
      have hf1 : x₁.1.1 = x₂.1.1 := by
        simpa using congrFun (congrFun heq a) (Finset.mem_insert_self a s)
      have hf2 : x₁.2 = x₂.2 := by
        ext p hp
        have hpa : p ≠ a := fun h ↦ ha (h ▸ hp)
        have h := congrFun (congrFun heq p) (Finset.mem_insert_of_mem hp)
        simp only [hpa, ↓reduceDIte] at h; exact DFunLike.congr_fun h _
      exact Sigma.ext (Prod.ext hf1 (by rw [← hx₁.2.2, ← hx₂.2.2, hf2])) (heq_of_eq hf2)
    · simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_Iic] at hβ
      let u0 := β a (Finset.mem_insert_self a s)
      let v0 := ∑ p ∈ s.attach, β p.1 (Finset.mem_insert_of_mem p.2)
      have huv0 : u0 + v0 = n := by
        have h := hβ.2
        rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]),
          Finset.sum_image
            (g := fun p : {x // x ∈ s} ↦
              (⟨p.1, Finset.mem_insert_of_mem p.2⟩ : {x // x ∈ insert a s}))
            (fun p _ q _ hpq ↦
              Subtype.ext (congrArg (fun z : {x // x ∈ insert a s} ↦ z.1) hpq))] at h
        exact h
      refine ⟨⟨(u0, v0), fun p hp ↦ β p (Finset.mem_insert_of_mem hp)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
          Finset.mem_pi, Finset.mem_Iic]
        refine ⟨huv0, ⟨fun p hp j ↦ ?_, rfl⟩⟩
        dsimp only [v0]
        have hle_sum : ∀ t : Finset {x // x ∈ s}, ⟨p, hp⟩ ∈ t →
            (β p (Finset.mem_insert_of_mem hp)) j ≤
              (∑ q ∈ t, β q.1 (Finset.mem_insert_of_mem q.2)) j := by
          intro t ht; induction t using Finset.induction_on with
          | empty => simp at ht
          | @insert q t hqt ih =>
            rw [Finset.sum_insert hqt, Finsupp.coe_add, Pi.add_apply]
            rcases Finset.mem_insert.mp ht with rfl | hmem
            · exact Nat.le_add_right _ _
            · exact (ih hmem).trans (Nat.le_add_left _ _)
        exact hle_sum s.attach (Finset.mem_attach s ⟨p, hp⟩)
      · ext p hp j
        by_cases hpa : p = a
        · subst hpa; simp [u0]
        · simp only [hpa, ↓reduceDIte]
    · rw [Finset.attach_insert, Finset.prod_insert (by simp [ha]),
        Finset.prod_image
          (g := fun p : {x // x ∈ s} ↦
            (⟨p.1, Finset.mem_insert_of_mem p.2⟩ : {x // x ∈ insert a s}))
          (fun p _ q _ hpq ↦ Subtype.ext (congrArg (fun z : {x // x ∈ insert a s} ↦ z.1) hpq))]
      simp only [↓reduceDIte]; congr 1
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hpa : p.1 ≠ a := fun h ↦ ha (h ▸ p.2); simp [hpa]

private lemma coeff_fintype_prod {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → MvPowerSeries (Fin m) ℝ) (n : Fin m →₀ ℕ) :
    MvPowerSeries.coeff n (∏ p : ι, g p) =
      ∑ β ∈ (Fintype.piFinset fun _ : ι ↦ Finset.Iic n).filter
          (fun β : ι → (Fin m →₀ ℕ) ↦ ∑ p : ι, β p = n),
        ∏ p : ι, MvPowerSeries.coeff (β p) (g p) := by
  classical
  rw [coeff_finset_prod_general Finset.univ g n]
  refine Finset.sum_bij (fun β _ (p : ι) ↦ β p (Finset.mem_univ p))
    (fun β hβ ↦ ?_) (fun β₁ _ β₂ _ heq ↦ ?_) (fun β hβ ↦ ?_) (fun β _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_pi, Fintype.mem_piFinset,
      Finset.mem_univ, forall_true_left] at hβ ⊢
    exact ⟨hβ.1, by simpa [Finset.sum_attach] using hβ.2⟩
  · funext p hp; exact congrFun heq p
  · simp only [Finset.mem_filter, Finset.mem_pi, Fintype.mem_piFinset,
      Finset.mem_univ, forall_true_left] at hβ ⊢
    exact ⟨fun p _ ↦ β p, ⟨hβ.1, by simpa [Finset.sum_attach] using hβ.2⟩, rfl⟩
  · simp

private lemma coeff_prod_pow_eq_sum_sigma {m : ℕ}
    (f : Fin m → MvPowerSeries (Fin m) ℝ) (c : Fin m → ℕ) (n : Fin m →₀ ℕ) :
    MvPowerSeries.coeff n (∏ k : Fin m, f k ^ (c k)) =
      ∑ β ∈ (Fintype.piFinset fun _ : Σ k : Fin m, Fin (c k) ↦
          Fintype.piFinset fun j : Fin m ↦ Finset.Iic (n j)).filter
          (fun β : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ) ↦ ∑ p, β p = fun j ↦ n j),
        ∏ p : Σ k : Fin m, Fin (c k),
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (β p)) (f p.1) := by
  classical
  have hprod : (∏ k : Fin m, f k ^ (c k)) = ∏ p : Σ k : Fin m, Fin (c k), f p.1 := by
    rw [Fintype.prod_sigma]; exact Finset.prod_congr rfl fun k _ ↦ by simp
  rw [hprod, coeff_fintype_prod]
  refine Finset.sum_bij (fun β _ p j ↦ β p j)
    (fun β hβ ↦ ?_) (fun β₁ _ β₂ _ heq ↦ ?_) (fun β hβ ↦ ?_) (fun β _ ↦ ?_)
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hβ ⊢
    refine ⟨fun p j ↦ hβ.1 p j, ?_⟩
    ext j; simpa [Finset.sum_apply] using DFunLike.congr_fun hβ.2 j
  · ext p j; exact congrFun (congrFun heq p) j
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hβ ⊢
    refine ⟨fun p ↦ Finsupp.equivFunOnFinite.symm (β p), ⟨fun p j ↦ ?_, ?_⟩, ?_⟩
    · simpa using hβ.1 p j
    · ext j; have hj := congrFun hβ.2 j; simpa [Finset.sum_apply] using hj
    · ext p j; simp
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    have heq : Finsupp.equivFunOnFinite.symm (fun j ↦ β p j) = β p := by ext j; simp
    rw [heq]

end PowerSeriesHelpers

/-! ### 2. Cylinder independence and finite-horizon branching trajectory laws -/

section BranchingTrajectory

private abbrev Sample (m : ℕ) :=
  ProbabilityTheory.CanonicalSubstSample (Fin m) (fun _ : Fin m ↦ Fin m → ℕ)

private abbrev ProdSample (m : ℕ) (c : Fin m → ℕ) := (Σ k : Fin m, Fin (c k)) → Sample m

private instance instIsProbabilityMeasureBranchingMeasure {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) : IsProbabilityMeasure (branchingMeasure μ) := by
  rw [branchingMeasure_def]; infer_instance

private def prodBranchingMeasure {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (c : Fin m → ℕ) :
    Measure (ProdSample m c) :=
  Measure.pi (fun _ : Σ k : Fin m, Fin (c k) ↦ branchingMeasure μ)

private instance instIsProbabilityMeasureProdBranchingMeasure {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (c : Fin m → ℕ) :
    IsProbabilityMeasure (prodBranchingMeasure μ c) := by
  dsimp only [prodBranchingMeasure]; infer_instance

private lemma measurableSet_singleton_pi_nat {ι : Type*} [Finite ι] (n : ι → ℕ) :
    MeasurableSet ({n} : Set (ι → ℕ)) := by
  rw [show ({n} : Set (ι → ℕ)) = Set.univ.pi fun i ↦ {n i} by ext x; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (n i)

private lemma measurableSet_eq_const {Ω ι : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {f : Ω → (ι → ℕ)} (hf : Measurable[mΩ] f) (n : ι → ℕ) :
    MeasurableSet[mΩ] {ω | f ω = n} :=
  hf (measurableSet_singleton_pi_nat n)

@[instance_reducible]
private def coordSigma {m : ℕ} (S : Set (ℕ × Fin m × ℕ)) : MeasurableSpace (Sample m) :=
  ⨆ u ∈ S, MeasurableSpace.comap (fun ω : Sample m ↦ ω u) MeasurableSpace.pi

private lemma coordSigma_le {m : ℕ} (S : Set (ℕ × Fin m × ℕ)) :
    coordSigma S ≤ MeasurableSpace.pi :=
  iSup₂_le fun u _ ↦ (measurable_pi_apply u).comap_le

private lemma coordSigma_mono {m : ℕ} {S₁ S₂ : Set (ℕ × Fin m × ℕ)} (h : S₁ ⊆ S₂) :
    coordSigma S₁ ≤ coordSigma S₂ :=
  biSup_mono h

private lemma measurable_eval_coordSigma {m : ℕ} {S : Set (ℕ × Fin m × ℕ)}
    {u : ℕ × Fin m × ℕ} (hu : u ∈ S) :
    Measurable[coordSigma S] (fun ω : Sample m ↦ ω u) :=
  measurable_iff_comap_le.mpr
    (le_biSup (fun u ↦ MeasurableSpace.comap (fun ω : Sample m ↦ ω u) MeasurableSpace.pi) hu)

private lemma iIndepFun_eval_branchingMeasure {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) :
    iIndepFun (fun u (ω : Sample m) ↦ ω u) (branchingMeasure μ) := by
  simpa [branchingMeasure_def, ProbabilityTheory.canonicalSubstMeasure_def] using
    iIndepFun_infinitePi
      (P := fun _ : ℕ × Fin m × ℕ ↦ Measure.pi (fun j : Fin m ↦ (offspringVecPMF μ j).toMeasure))
      (X := fun _ f ↦ f) (fun _ ↦ measurable_id)

private lemma indep_coordSigma {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    {S₁ S₂ : Set (ℕ × Fin m × ℕ)} (h : Disjoint S₁ S₂) :
    Indep (coordSigma S₁) (coordSigma S₂) (branchingMeasure μ) :=
  indep_iSup_of_disjoint (fun u ↦ (measurable_pi_apply u).comap_le)
    (iIndepFun_eval_branchingMeasure μ).iIndep h

private lemma measurable_canonicalSubstStep_coordSigma {m : ℕ}
    {S : Set (ℕ × Fin m × ℕ)} (t : ℕ) (y : Fin m → ℕ)
    (hS : ∀ (j : Fin m) (r : ℕ), (t, j, r) ∈ S) :
    Measurable[coordSigma S]
      (ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) t y) := by
  let _ : MeasurableSpace (Sample m) := coordSigma S
  refine measurable_pi_iff.mpr fun l ↦ ?_
  simp only [ProbabilityTheory.canonicalSubstStep_apply]
  refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun r _ ↦ ?_
  have h1 : Measurable (fun f : Fin m → (Fin m → ℕ) ↦ f j l) :=
    (measurable_pi_apply l).comp (measurable_pi_apply j)
  exact h1.comp (measurable_eval_coordSigma (hS j r))

private lemma measurable_branchingProcess_coordSigma {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) (t : ℕ) :
    Measurable[coordSigma {u : ℕ × Fin m × ℕ | u.1 < t}] (branchingProcess μ i t) := by
  induction t with
  | zero =>
    have h0 : branchingProcess μ i 0 = fun _ ↦ Pi.single i 1 :=
      funext fun ω ↦ branchingProcess_zero μ i ω
    rw [h0]
    exact measurable_const
  | succ t ih =>
    intro s hs
    have hpre : branchingProcess μ i (t + 1) ⁻¹' s =
        ⋃ y : Fin m → ℕ, ({ω : Sample m | branchingProcess μ i t ω = y} ∩
          (ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) t y ⁻¹' s)) := by
      ext ω
      simp only [Set.mem_preimage, branchingProcess_succ, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hy, h⟩ ↦ hy ▸ h⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun y ↦ ?_
    have h1 : MeasurableSet[coordSigma {u : ℕ × Fin m × ℕ | u.1 < t + 1}]
        {ω : Sample m | branchingProcess μ i t ω = y} :=
      coordSigma_mono (fun u hu ↦ Nat.lt_succ_of_lt hu) _ (measurableSet_eq_const ih y)
    have h2 : MeasurableSet[coordSigma {u : ℕ × Fin m × ℕ | u.1 < t + 1}]
        (ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) t y ⁻¹' s) :=
      measurable_canonicalSubstStep_coordSigma t y
        (fun _ _ ↦ Nat.lt_succ_self t) hs
    exact h1.inter h2

private lemma measurable_prodCoord {m : ℕ} {c : Fin m → ℕ}
    (q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ)) :
    Measurable (fun ω' : ProdSample m c ↦ ω' q.1 q.2) :=
  (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)

@[instance_reducible]
private def prodCoordComap {m : ℕ} {c : Fin m → ℕ}
    (q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ)) : MeasurableSpace (ProdSample m c) :=
  MeasurableSpace.comap (fun ω' : ProdSample m c ↦ ω' q.1 q.2) MeasurableSpace.pi

@[instance_reducible]
private def prodCoordSigma {m : ℕ} {c : Fin m → ℕ}
    (S : Set ((Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ))) :
    MeasurableSpace (ProdSample m c) :=
  ⨆ q ∈ S, prodCoordComap q

private lemma prodCoordSigma_le {m : ℕ} {c : Fin m → ℕ}
    (S : Set ((Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ))) :
    prodCoordSigma S ≤ MeasurableSpace.pi :=
  iSup₂_le fun q _ ↦ (measurable_prodCoord q).comap_le

private lemma prodCoordSigma_mono {m : ℕ} {c : Fin m → ℕ}
    {S₁ S₂ : Set ((Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ))} (h : S₁ ⊆ S₂) :
    prodCoordSigma S₁ ≤ prodCoordSigma S₂ :=
  biSup_mono h

private lemma measurable_eval_prodCoordSigma {m : ℕ} {c : Fin m → ℕ}
    {S : Set ((Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ))}
    {q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ)} (hq : q ∈ S) :
    Measurable[prodCoordSigma S] (fun ω' : ProdSample m c ↦ ω' q.1 q.2) :=
  measurable_iff_comap_le.mpr (le_biSup prodCoordComap hq)

private lemma iIndepFun_eval_prodBranchingMeasure {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (c : Fin m → ℕ) :
    iIndepFun (fun (q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ)) (ω' : ProdSample m c) ↦
      ω' q.1 q.2) (prodBranchingMeasure μ c) := by
  classical
  rw [iIndepFun_iff_finset]
  intro s
  refine (iIndepFun_iff_map_fun_eq_pi_map (μ := prodBranchingMeasure μ c)
    (f := s.restrict fun q (ω' : ProdSample m c) ↦ ω' q.1 q.2)
    (fun (q : s) ↦ (measurable_prodCoord q.1).aemeasurable)).mpr ?_
  have (q : s) : IsProbabilityMeasure
      ((prodBranchingMeasure μ c).map (s.restrict (fun q ω' ↦ ω' q.1 q.2) q)) :=
    ⟨by dsimp only [Finset.restrict]
        rw [Measure.map_apply (measurable_prodCoord q.1) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  symm; refine Measure.pi_eq fun E hE ↦ ?_
  dsimp only [Finset.restrict]
  rw [Measure.map_apply
    (measurable_pi_iff.mpr fun q ↦ measurable_prodCoord q.1)
    (MeasurableSet.univ_pi hE)]
  have hpre :
      (fun (ω' : ProdSample m c) (q : s) ↦ ω' q.1.1 q.1.2) ⁻¹' (Set.univ.pi E) =
        Set.univ.pi (fun p : Σ k : Fin m, Fin (c k) ↦
          ⋂ (q : s) (_ : q.1.1 = p), (fun ω : Sample m ↦ ω q.1.2) ⁻¹' E q) := by
    ext ω'
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iInter]
    exact ⟨fun h p q hp ↦ hp ▸ h q, fun h q ↦ h q.1.1 q rfl⟩
  rw [hpre, prodBranchingMeasure, Measure.pi_pi]
  have hfac (p : Σ k : Fin m, Fin (c k)) :
      (branchingMeasure μ)
        (⋂ (q : s) (_ : q.1.1 = p), (fun ω : Sample m ↦ ω q.1.2) ⁻¹' E q) =
      ∏ q ∈ Finset.univ.filter (fun q : s ↦ q.1.1 = p),
        (prodBranchingMeasure μ c).map (fun ω' : ProdSample m c ↦ ω' q.1.1 q.1.2) (E q) := by
    let sp : Finset (ℕ × Fin m × ℕ) :=
      (Finset.univ.filter (fun q : s ↦ q.1.1 = p)).image (fun q : s ↦ q.1.2)
    have hinj : Set.InjOn (fun q : s ↦ q.1.2)
        (Finset.univ.filter (fun q : s ↦ q.1.1 = p)) := by
      intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      exact Subtype.ext (Prod.ext (hq₁.trans hq₂.symm) heq)
    let Ep : (ℕ × Fin m × ℕ) → Set (Fin m → (Fin m → ℕ)) := fun u ↦
      if hu : ∃ q : s, q.1.1 = p ∧ q.1.2 = u then E hu.choose else Set.univ
    have hEp_meas (u : ℕ × Fin m × ℕ) : MeasurableSet (Ep u) := by
      dsimp only [Ep]; split_ifs with hu
      · exact hE hu.choose
      · exact MeasurableSet.univ
    have hEp_eq (q : s) (hqp : q.1.1 = p) : Ep q.1.2 = E q := by
      dsimp only [Ep]
      split_ifs with hu
      · congr 1; exact Subtype.ext (Prod.ext (hu.choose_spec.1.trans hqp.symm) hu.choose_spec.2)
      · exact absurd ⟨q, hqp, rfl⟩ hu
    have hinter_eq :
        (⋂ (q : s) (_ : q.1.1 = p), (fun ω : Sample m ↦ ω q.1.2) ⁻¹' E q) =
          ⋂ u ∈ sp, (fun ω : Sample m ↦ ω u) ⁻¹' Ep u := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, sp,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hall u ⟨q, hqp, hqu⟩
        subst hqu; rw [hEp_eq q hqp]; exact hall q hqp
      · intro hall q hqp
        have h1 := hall q.1.2 ⟨q, hqp, rfl⟩
        rwa [hEp_eq q hqp] at h1
    rw [hinter_eq,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (iIndepFun_eval_branchingMeasure μ) sp (fun u _ ↦ hEp_meas u),
      Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [hEp_eq q hq, Measure.map_apply (measurable_prodCoord q.1) (hE q)]
    have hpre_q :
        (fun ω' : ProdSample m c ↦ ω' q.1.1 q.1.2) ⁻¹' E q =
          Set.univ.pi (fun p' : Σ k : Fin m, Fin (c k) ↦
            if p' = q.1.1 then (fun ω : Sample m ↦ ω q.1.2) ⁻¹' E q else Set.univ) := by
      ext ω'
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h p' ↦ by by_cases hp' : p' = q.1.1 <;> simp [hp', h],
        fun h ↦ by simpa using h q.1.1⟩
    rw [hpre_q, prodBranchingMeasure, Measure.pi_pi,
      Finset.prod_eq_single q.1.1 (fun p' _ hp' ↦ by simp [hp'])
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
    simp
  simp_rw [hfac]
  exact Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

private lemma indep_prodCoordSigma {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (c : Fin m → ℕ)
    {S₁ S₂ : Set ((Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ))} (h : Disjoint S₁ S₂) :
    Indep (prodCoordSigma S₁) (prodCoordSigma S₂) (prodBranchingMeasure μ c) :=
  indep_iSup_of_disjoint (m := prodCoordComap)
    (fun q ↦ (measurable_prodCoord q).comap_le)
    (iIndepFun_eval_prodBranchingMeasure μ c).iIndep h

private lemma measurable_branchingProcess_prodCoordSigma {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (c : Fin m → ℕ) (p : Σ k : Fin m, Fin (c k)) (t : ℕ) :
    Measurable[prodCoordSigma {q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ) | q.2.1 < t}]
      (fun ω' : ProdSample m c ↦ branchingProcess μ p.1 t (ω' p)) := by
  refine (measurable_branchingProcess_coordSigma μ p.1 t).comp (measurable_iff_comap_le.mpr ?_)
  rw [coordSigma, MeasurableSpace.comap_iSup]
  apply iSup_le; intro u
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le; intro hu
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_eval_prodCoordSigma
    (show (p, u) ∈ {q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ) | q.2.1 < t} from hu))

private lemma measurable_canonicalSubstStep_prodCoordSigma {m : ℕ} {c : Fin m → ℕ}
    {S : Set ((Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ))}
    (p : Σ k : Fin m, Fin (c k)) (t : ℕ) (y : Fin m → ℕ)
    (hS : ∀ (j : Fin m) (r : ℕ), (p, (t, j, r)) ∈ S) :
    Measurable[prodCoordSigma S]
      (fun ω' : ProdSample m c ↦
        ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) t y (ω' p)) := by
  let _ : MeasurableSpace (ProdSample m c) := prodCoordSigma S
  refine measurable_pi_iff.mpr fun l ↦ ?_
  simp only [ProbabilityTheory.canonicalSubstStep_apply]
  refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun r _ ↦ ?_
  have h1 : Measurable (fun f : Fin m → (Fin m → ℕ) ↦ f j l) :=
    (measurable_pi_apply l).comp (measurable_pi_apply j)
  exact h1.comp (measurable_eval_prodCoordSigma (hS j r))

private def stepProb {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (y z : Fin m → ℕ) : ℝ :=
  (branchingMeasure μ).real
    {ω : Sample m | ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) 0 y ω = z}

private lemma real_canonicalSubstStep_eq_stepProb {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (t : ℕ) (y z : Fin m → ℕ) :
    (branchingMeasure μ).real
      {ω : Sample m | ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) t y ω = z} =
      stepProb μ y z := by
  let shift : ℕ × Fin m × ℕ → ℕ × Fin m × ℕ := fun u ↦ (u.1 + t, u.2.1, u.2.2)
  have hshift_inj : Function.Injective shift := fun u₁ u₂ h ↦
    Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h))
      (Prod.ext (congrArg (fun x ↦ x.2.1) h) (congrArg (fun x ↦ x.2.2) h))
  have hmap : (branchingMeasure μ).map (fun (ω : Sample m) u ↦ ω (shift u)) =
      branchingMeasure μ := by
    simpa [branchingMeasure_def, ProbabilityTheory.canonicalSubstMeasure_def] using
      Measure.map_infinitePi_infinitePi_of_inj (hf := hshift_inj)
        (P := fun _ : ℕ × Fin m × ℕ ↦
          Measure.pi (fun j : Fin m ↦ (offspringVecPMF μ j).toMeasure))
  have hset : {ω : Sample m | ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) t y ω = z} =
      (fun (ω : Sample m) u ↦ ω (shift u)) ⁻¹'
        {ω : Sample m | ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) 0 y ω = z} := by
    ext ω
    simp [shift, ProbabilityTheory.canonicalSubstStep_def]
  have hm_set : MeasurableSet
      {ω : Sample m | ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) 0 y ω = z} :=
    coordSigma_le _ _ (measurableSet_eq_const
      (measurable_canonicalSubstStep_coordSigma 0 y fun _ _ ↦ Set.mem_univ _) z)
  rw [stepProb, Measure.real, Measure.real, hset,
    ← Measure.map_apply (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (shift u)) hm_set, hmap]

private lemma real_sum_canonicalSubstStep_eq_stepProb {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (c : Fin m → ℕ) (t : ℕ)
    (y : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ)) (z : Fin m → ℕ) :
    (prodBranchingMeasure μ c).real
      {ω' : ProdSample m c |
        (∑ p, ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) t (y p) (ω' p)) = z} =
      stepProb μ (∑ p, y p) z := by
  classical
  let Y : Fin m → ℕ := ∑ p, y p
  have hcard (j : Fin m) :
      Fintype.card (Fin (Y j)) =
        Fintype.card (Σ p : Σ k : Fin m, Fin (c k), Fin (y p j)) := by
    simp [Y, Fintype.card_sigma, Finset.sum_apply]
  let e (j : Fin m) : Fin (Y j) ≃ Σ p : Σ k : Fin m, Fin (c k), Fin (y p j) :=
    Fintype.equivOfCardEq (hcard j)
  let Ix := Σ j : Fin m, Fin (Y j)
  let injProd : Ix → (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ) :=
    fun q ↦ ⟨(e q.1 q.2).1, (t, q.1, (e q.1 q.2).2.val)⟩
  let injBase : Ix → ℕ × Fin m × ℕ :=
    fun q ↦ (0, q.1, q.2.val)
  have hinjProd : Function.Injective injProd := by
    rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ h
    have hj : j₁ = j₂ := congrArg (fun x ↦ x.2.2.1) h
    subst hj
    have hp : (e j₁ u₁).1 = (e j₁ u₂).1 := congrArg Prod.fst h
    have hv : (e j₁ u₁).2.val = (e j₁ u₂).2.val := congrArg (fun x ↦ x.2.2.2) h
    have heq : e j₁ u₁ = e j₁ u₂ := by
      rcases h1 : e j₁ u₁ with ⟨p₁, r₁⟩
      rcases h2 : e j₁ u₂ with ⟨p₂, r₂⟩
      rw [h1, h2] at hp hv
      dsimp only at hp hv
      subst hp
      rw [Fin.ext hv]
    exact congrArg (Sigma.mk j₁) ((e j₁).injective heq)
  have hinjBase : Function.Injective injBase := by
    rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ h
    have hj : j₁ = j₂ := congrArg (fun x ↦ x.2.1) h
    subst hj
    have hv : u₁.val = u₂.val := congrArg (fun x ↦ x.2.2) h
    exact congrArg (Sigma.mk j₁) (Fin.ext hv)
  let P_cell : Measure (Fin m → (Fin m → ℕ)) :=
    Measure.pi (fun l : Fin m ↦ (offspringVecPMF μ l).toMeasure)
  let f_prod (q : Ix) (ω' : ProdSample m c) : Fin m → (Fin m → ℕ) :=
    ω' (injProd q).1 (injProd q).2
  have hf_prod_m (q : Ix) : Measurable (f_prod q) := measurable_prodCoord (injProd q)
  have hlaw_prod :
      (prodBranchingMeasure μ c).map (fun (ω' : ProdSample m c) (q : Ix) ↦ f_prod q ω') =
      Measure.pi (fun _ : Ix ↦ P_cell) := by
    have hind : iIndepFun f_prod (prodBranchingMeasure μ c) :=
      (iIndepFun_eval_prodBranchingMeasure μ c).precomp hinjProd
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun q ↦ (hf_prod_m q).aemeasurable).mp hind]
    congr 1; funext q
    have h1 : (prodBranchingMeasure μ c).map (fun ω' : ProdSample m c ↦ ω' (injProd q).1) =
        branchingMeasure μ :=
      (measurePreserving_eval
        (fun _ : Σ k : Fin m, Fin (c k) ↦ branchingMeasure μ) (injProd q).1).map_eq
    have h2 : (branchingMeasure μ).map (fun ω : Sample m ↦ ω (injProd q).2) = P_cell := by
      rw [branchingMeasure_def, ProbabilityTheory.canonicalSubstMeasure_def]
      exact Measure.infinitePi_map_eval (fun _ : ℕ × Fin m × ℕ ↦ P_cell) (injProd q).2
    have hcomp : f_prod q =
        (fun ω : Sample m ↦ ω (injProd q).2) ∘ (fun ω' : ProdSample m c ↦ ω' (injProd q).1) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply (injProd q).2)
      (measurable_pi_apply (injProd q).1), h1, h2]
  let f_base (q : Ix) (ω : Sample m) : Fin m → (Fin m → ℕ) := ω (injBase q)
  have hlaw_base :
      (branchingMeasure μ).map (fun (ω : Sample m) (q : Ix) ↦ f_base q ω) =
      Measure.pi (fun _ : Ix ↦ P_cell) := by
    have hind : iIndepFun f_base (branchingMeasure μ) :=
      (iIndepFun_eval_branchingMeasure μ).precomp hinjBase
    rw [(iIndepFun_iff_map_fun_eq_pi_map
      fun q ↦ (measurable_pi_apply (injBase q)).aemeasurable).mp hind]
    congr 1; funext q
    rw [branchingMeasure_def, ProbabilityTheory.canonicalSubstMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ × Fin m × ℕ ↦ P_cell) (injBase q)
  let readout : (Ix → (Fin m → (Fin m → ℕ))) → (Fin m → ℕ) :=
    fun f ↦ ∑ j : Fin m, ∑ u : Fin (Y j), f ⟨j, u⟩ j
  have hread_prod (ω' : ProdSample m c) :
      readout (fun q : Ix ↦ f_prod q ω') =
        ∑ p, ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) t (y p) (ω' p) := by
    ext l
    simp only [readout, f_prod, injProd, ProbabilityTheory.canonicalSubstStep_apply,
      Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_equiv (e j)
      (fun u : Fin (Y j) ↦ ω' (e j u).1 (t, j, (e j u).2.val) j l)
      (fun s : Σ p : Σ k : Fin m, Fin (c k), Fin (y p j) ↦ ω' s.1 (t, j, s.2.val) j l)
      (fun _ ↦ rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_range]
  have hread_base (ω : Sample m) :
      readout (fun q : Ix ↦ f_base q ω) =
        ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) 0 Y ω := by
    ext l
    simp only [readout, f_base, injBase, ProbabilityTheory.canonicalSubstStep_apply,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_range]
  have hm_read_fn : Measurable readout := by
    dsimp only [readout]
    refine measurable_pi_iff.mpr fun l ↦ ?_
    simp only [Finset.sum_apply]
    refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun u _ ↦ ?_
    have h1 : Measurable (fun g : Fin m → (Fin m → ℕ) ↦ g j l) :=
      (measurable_pi_apply l).comp (measurable_pi_apply j)
    exact h1.comp (measurable_pi_apply (⟨j, u⟩ : Ix))
  have hm_read : MeasurableSet (readout ⁻¹' ({z} : Set (Fin m → ℕ))) :=
    hm_read_fn (measurableSet_singleton_pi_nat z)
  have hm_prod_map : Measurable (fun (ω' : ProdSample m c) (q : Ix) ↦ f_prod q ω') :=
    measurable_pi_iff.mpr hf_prod_m
  have hm_base_map : Measurable (fun (ω : Sample m) (q : Ix) ↦ f_base q ω) :=
    measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (injBase q)
  have hset_prod : {ω' : ProdSample m c |
      (∑ p, ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) t (y p) (ω' p)) = z} =
      (fun (ω' : ProdSample m c) (q : Ix) ↦ f_prod q ω') ⁻¹' (readout ⁻¹' {z}) := by
    ext ω'; simp [hread_prod]
  have hset_base : {ω : Sample m |
      ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) 0 Y ω = z} =
      (fun (ω : Sample m) (q : Ix) ↦ f_base q ω) ⁻¹' (readout ⁻¹' {z}) := by
    ext ω; simp [hread_base]
  rw [stepProb, Measure.real, Measure.real, hset_prod, hset_base,
    ← Measure.map_apply hm_prod_map hm_read,
    ← Measure.map_apply hm_base_map hm_read,
    hlaw_prod, hlaw_base]

private def trajProb {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (c : Fin m → ℕ)
    (T : ℕ) (z : Fin (T + 1) → (Fin m → ℕ)) : ℝ :=
  (if z 0 = c then 1 else 0) * ∏ s : Fin T, stepProb μ (z s.castSucc) (z s.succ)

private lemma real_eval_zero_eq_offspringVecPMF {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) (c : Fin m → ℕ) :
    (branchingMeasure μ).real {ω : Sample m | ω (0, i, 0) i = c} =
      (offspringVecPMF μ i c).toReal := by
  let P_cell : Measure (Fin m → (Fin m → ℕ)) :=
    Measure.pi (fun j : Fin m ↦ (offspringVecPMF μ j).toMeasure)
  have hmap1 : (branchingMeasure μ).map (fun ω : Sample m ↦ ω (0, i, 0)) = P_cell := by
    simpa [branchingMeasure_def, ProbabilityTheory.canonicalSubstMeasure_def, P_cell] using
      Measure.infinitePi_map_eval (fun _ : ℕ × Fin m × ℕ ↦ P_cell) (0, i, 0)
  have hmap2 : P_cell.map (fun f : Fin m → (Fin m → ℕ) ↦ f i) =
      (offspringVecPMF μ i).toMeasure :=
    (measurePreserving_eval (fun j : Fin m ↦ (offspringVecPMF μ j).toMeasure) i).map_eq
  have hmap12 : (branchingMeasure μ).map (fun ω : Sample m ↦ ω (0, i, 0) i) =
      (offspringVecPMF μ i).toMeasure := by
    rw [show (fun ω : Sample m ↦ ω (0, i, 0) i) =
        (fun f : Fin m → (Fin m → ℕ) ↦ f i) ∘ (fun ω : Sample m ↦ ω (0, i, 0)) from rfl,
      ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply (0, i, 0)), hmap1, hmap2]
  have hm0 : Measurable (fun ω : Sample m ↦ ω (0, i, 0) i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply (0, i, 0))
  have hset : {ω : Sample m | ω (0, i, 0) i = c} =
      (fun ω : Sample m ↦ ω (0, i, 0) i) ⁻¹' {c} := rfl
  rw [Measure.real, hset, ← Measure.map_apply hm0 (measurableSet_singleton_pi_nat c),
    hmap12, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton_pi_nat c)]

private lemma branchingProcess_one_apply {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (i : Fin m) (ω : Sample m) :
    branchingProcess μ i 1 ω = ω (0, i, 0) i := by
  ext l
  simp only [branchingProcess_succ, branchingProcess_zero,
    ProbabilityTheory.canonicalSubstStep_apply]
  refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)).trans ?_
  · simp [Pi.single_eq_of_ne hki]
  · simp

private lemma real_root_trajectory_eq {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (i : Fin m) (c : Fin m → ℕ) :
    ∀ (T : ℕ) (z : Fin (T + 1) → (Fin m → ℕ)),
      (branchingMeasure μ).real
        ({ω : Sample m | ω (0, i, 0) i = c} ∩
          {ω : Sample m | ∀ s : Fin (T + 1), branchingProcess μ i (s.val + 1) ω = z s}) =
        (offspringVecPMF μ i c).toReal * trajProb μ c T z
  | 0, z => by
    have hset : ({ω : Sample m | ω (0, i, 0) i = c} ∩
        {ω : Sample m | ∀ s : Fin 1, branchingProcess μ i (s.val + 1) ω = z s}) =
        if z 0 = c then {ω : Sample m | ω (0, i, 0) i = c} else ∅ := by
      split_ifs with hz
      · ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro hc s; fin_cases s; exact (branchingProcess_one_apply μ i ω).trans (hc.trans hz.symm)
      · ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_forall]
        intro hc; refine ⟨0, ?_⟩
        change ¬ branchingProcess μ i 1 ω = z 0
        rw [branchingProcess_one_apply, hc]; exact Ne.symm hz
    rw [hset, trajProb, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    split_ifs with hz
    · rw [real_eval_zero_eq_offspringVecPMF, mul_one]
    · simp [Measure.real]
  | T + 1, z => by
    let z_prev : Fin (T + 1) → (Fin m → ℕ) := fun s ↦ z s.castSucc
    let A : Set (Sample m) := {ω : Sample m | ω (0, i, 0) i = c} ∩
      {ω : Sample m | ∀ s : Fin (T + 1), branchingProcess μ i (s.val + 1) ω = z_prev s}
    let B : Set (Sample m) := {ω : Sample m |
      ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) (T + 1) (z (Fin.last T).castSucc) ω =
        z (Fin.last (T + 1))}
    have hsplit : ({ω : Sample m | ω (0, i, 0) i = c} ∩
        {ω : Sample m | ∀ s : Fin (T + 2), branchingProcess μ i (s.val + 1) ω = z s}) = A ∩ B := by
      ext ω; simp only [A, B, z_prev, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hc, hall⟩; refine ⟨⟨hc, fun s ↦ hall s.castSucc⟩, ?_⟩
        have hlast := hall (Fin.last (T + 1)); have hprev := hall (Fin.last T).castSucc
        simp only [Fin.val_castSucc, Fin.val_last] at hprev hlast
        rw [branchingProcess_succ] at hlast; rwa [hprev] at hlast
      · rintro ⟨⟨hc, hprev⟩, hstep⟩; refine ⟨hc, fun s ↦ ?_⟩
        refine Fin.lastCases ?_ (fun s' ↦ hprev s') s
        have hlast_prev := hprev (Fin.last T); simp only [Fin.val_last] at hlast_prev ⊢
        rw [branchingProcess_succ, hlast_prev]; exact hstep
    have hAm : MeasurableSet[coordSigma {u : ℕ × Fin m × ℕ | u.1 ≤ T}] A := by
      refine MeasurableSet.inter ?_ ?_
      · exact ((measurable_pi_apply i).comp
          (measurable_eval_coordSigma
            (show (0, i, 0) ∈ {u : ℕ × Fin m × ℕ | u.1 ≤ T} from Nat.zero_le T)))
          (measurableSet_singleton_pi_nat c)
      · rw [show {ω : Sample m | ∀ s : Fin (T + 1), branchingProcess μ i (s.val + 1) ω = z_prev s} =
            ⋂ s : Fin (T + 1), {ω : Sample m | branchingProcess μ i (s.val + 1) ω = z_prev s} by
          ext ω; simp]
        refine MeasurableSet.iInter fun s ↦ coordSigma_mono (fun u hu ↦ ?_) _
          (measurableSet_eq_const
            (measurable_branchingProcess_coordSigma μ i (s.val + 1)) (z_prev s))
        have hs : s.val < T + 1 := s.isLt
        simp only [Set.mem_ofPred_eq] at hu ⊢
        omega
    have hBm : MeasurableSet[coordSigma {u : ℕ × Fin m × ℕ | u.1 = T + 1}] B :=
      measurableSet_eq_const
        (measurable_canonicalSubstStep_coordSigma (T + 1) (z (Fin.last T).castSucc) fun _ _ ↦ rfl) _
    have hdisj : Disjoint {u : ℕ × Fin m × ℕ | u.1 ≤ T} {u : ℕ × Fin m × ℕ | u.1 = T + 1} :=
      Set.disjoint_left.mpr fun u hu1 hu2 ↦ by simp only [Set.mem_ofPred_eq] at hu1 hu2; omega
    have hind : (branchingMeasure μ) (A ∩ B) = (branchingMeasure μ) A * (branchingMeasure μ) B := by
      simpa using (indep_coordSigma μ hdisj) A B hAm hBm
    rw [hsplit, Measure.real, hind, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
      real_root_trajectory_eq μ i c T z_prev, real_canonicalSubstStep_eq_stepProb]
    simp only [trajProb, z_prev, Fin.castSucc_zero, Fin.prod_univ_castSucc, Fin.succ_last,
      Fin.castSucc_succ]
    by_cases hz : z 0 = c <;> simp only [hz, ↓reduceIte] <;> ring

private lemma prod_branchingProcess_zero {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (c : Fin m → ℕ) (ω' : ProdSample m c) :
    (∑ p : Σ k : Fin m, Fin (c k), branchingProcess μ p.1 0 (ω' p)) = c := by
  ext j; simp only [branchingProcess_zero, Finset.sum_apply, Pi.single_apply, Fintype.sum_sigma]
  refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
    (fun hnot ↦ (hnot (Finset.mem_univ j)).elim)).trans ?_
  · exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hkj)
  · simp

private lemma real_prod_trajectory_eq {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (c : Fin m → ℕ) :
    ∀ (T : ℕ) (z : Fin (T + 1) → (Fin m → ℕ)),
      (prodBranchingMeasure μ c).real
        {ω' : ProdSample m c |
          ∀ s : Fin (T + 1), (∑ p, branchingProcess μ p.1 s.val (ω' p)) = z s} =
        trajProb μ c T z
  | 0, z => by
    have hset : {ω' : ProdSample m c |
        ∀ s : Fin 1, (∑ p, branchingProcess μ p.1 s.val (ω' p)) = z s} =
        if z 0 = c then Set.univ else ∅ := by
      split_ifs with hz
      · ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro s; fin_cases s; exact (prod_branchingProcess_zero μ c ω').trans hz.symm
      · ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        refine ⟨0, ?_⟩; change (∑ p, branchingProcess μ p.1 0 (ω' p)) ≠ z 0
        rw [prod_branchingProcess_zero]; exact Ne.symm hz
    rw [hset, trajProb, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    split_ifs with hz <;> simp [Measure.real]
  | T + 1, z => by
    classical
    let z_prev : Fin (T + 1) → (Fin m → ℕ) := fun s ↦ z s.castSucc
    let S_sum (t : ℕ) (ω' : ProdSample m c) : Fin m → ℕ :=
      ∑ p, branchingProcess μ p.1 t (ω' p)
    let A' : Set (ProdSample m c) :=
      {ω' : ProdSample m c | ∀ s : Fin (T + 1), S_sum s.val ω' = z_prev s}
    let ValidY := (Fintype.piFinset fun _ : Σ k : Fin m, Fin (c k) ↦
        Fintype.piFinset fun j : Fin m ↦ Finset.Iic (z (Fin.last T).castSucc j)).filter
      (fun y : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ) ↦ ∑ p, y p = z (Fin.last T).castSucc)
    let E_past (y : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ)) : Set (ProdSample m c) :=
      A' ∩ {ω' : ProdSample m c | ∀ p, branchingProcess μ p.1 T (ω' p) = y p}
    let E_step (y : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ)) : Set (ProdSample m c) :=
      {ω' : ProdSample m c |
        (∑ p, ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) T (y p) (ω' p)) =
          z (Fin.last (T + 1))}
    have hA'_part : A' = ⋃ y ∈ ValidY, E_past y := by
      ext ω'
      simp only [A', E_past, ValidY, z_prev, S_sum, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion, exists_prop, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
      constructor
      · intro hall
        refine ⟨fun p ↦ branchingProcess μ p.1 T (ω' p), ⟨⟨fun p j ↦ ?_, ?_⟩, hall, fun _ ↦ rfl⟩⟩
        · have hT := hall (Fin.last T); simp only [Fin.val_last] at hT
          rw [← hT, Finset.sum_apply]
          exact Finset.single_le_sum (f := fun p ↦ branchingProcess μ p.1 T (ω' p) j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
        · simpa using hall (Fin.last T)
      · rintro ⟨_, _, hall, _⟩; exact hall
    have hsplit : {ω' : ProdSample m c | ∀ s : Fin (T + 2), S_sum s.val ω' = z s} =
        ⋃ y ∈ ValidY, E_past y ∩ E_step y := by
      ext ω'; simp only [Set.mem_iUnion, exists_prop, Set.mem_inter_iff]
      constructor
      · intro hall; have hA' : ω' ∈ A' := fun s ↦ hall s.castSucc
        rw [hA'_part, Set.mem_iUnion] at hA'
        rcases hA' with ⟨y, hy⟩; rw [Set.mem_iUnion] at hy; rcases hy with ⟨hyV, hyP⟩
        refine ⟨y, hyV, hyP, ?_⟩
        have hlast := hall (Fin.last (T + 1))
        simp only [S_sum, Fin.val_last, branchingProcess_succ] at hlast
        have hcongr : (∑ p, ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) T
            (branchingProcess μ p.1 T (ω' p)) (ω' p)) =
            ∑ p, ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) T (y p) (ω' p) :=
          Finset.sum_congr rfl fun p _ ↦ by rw [hyP.2 p]
        rwa [hcongr] at hlast
      · rintro ⟨y, _, hyP, hyS⟩ s
        refine Fin.lastCases ?_ (fun s' ↦ hyP.1 s') s
        simp only [S_sum, Fin.val_last, branchingProcess_succ]
        have hcongr : (∑ p, ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) T
            (branchingProcess μ p.1 T (ω' p)) (ω' p)) =
            ∑ p, ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) T (y p) (ω' p) :=
          Finset.sum_congr rfl fun p _ ↦ by rw [hyP.2 p]
        rw [hcongr]; exact hyS
    have hm_past (y : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ)) :
        MeasurableSet[prodCoordSigma
          {q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ) | q.2.1 < T}] (E_past y) := by
      refine MeasurableSet.inter ?_ ?_
      · rw [show A' = ⋂ s : Fin (T + 1), {ω' : ProdSample m c | S_sum s.val ω' = z_prev s} by
          ext ω'; simp [A']]
        refine MeasurableSet.iInter fun s ↦ ?_
        have hsum_m : Measurable[prodCoordSigma
            {q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ) | q.2.1 < T}] (S_sum s.val) := by
          let _ : MeasurableSpace (ProdSample m c) :=
            prodCoordSigma {q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ) | q.2.1 < T}
          refine measurable_pi_iff.mpr fun j ↦ ?_
          rw [show (fun ω' : ProdSample m c ↦ S_sum s.val ω' j) =
              fun ω' ↦ ∑ p, branchingProcess μ p.1 s.val (ω' p) j by
            ext ω'; simp [S_sum, Finset.sum_apply]]
          refine Finset.measurable_sum _ fun p _ ↦ (measurable_pi_apply j).comp
            ((measurable_branchingProcess_prodCoordSigma μ c p s.val).mono
              (prodCoordSigma_mono fun q hq ↦
                show q.2.1 < T by have := s.isLt; simp only [Set.mem_ofPred_eq] at hq; omega)
              le_rfl)
        exact measurableSet_eq_const hsum_m (z_prev s)
      · rw [show {ω' : ProdSample m c | ∀ p, branchingProcess μ p.1 T (ω' p) = y p} =
            ⋂ p : Σ k : Fin m, Fin (c k),
              {ω' : ProdSample m c | branchingProcess μ p.1 T (ω' p) = y p} by ext ω'; simp]
        exact MeasurableSet.iInter fun p ↦
          measurableSet_eq_const (measurable_branchingProcess_prodCoordSigma μ c p T) (y p)
    have hm_step (y : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ)) :
        MeasurableSet[prodCoordSigma
          {q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ) | q.2.1 = T}] (E_step y) := by
      have hsum_m : Measurable[prodCoordSigma
          {q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ) | q.2.1 = T}]
          (fun ω' : ProdSample m c ↦
            ∑ p, ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) T (y p) (ω' p)) := by
        let _ : MeasurableSpace (ProdSample m c) :=
          prodCoordSigma {q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ) | q.2.1 = T}
        refine measurable_pi_iff.mpr fun j ↦ ?_
        rw [show (fun ω' : ProdSample m c ↦
            (∑ p, ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) T (y p) (ω' p)) j) =
            fun ω' ↦ ∑ p, ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) T (y p) (ω' p) j by
          ext ω'; simp [Finset.sum_apply]]
        refine Finset.measurable_sum _ fun p _ ↦ (measurable_pi_apply j).comp
          (measurable_canonicalSubstStep_prodCoordSigma p T (y p) fun _ _ ↦ rfl)
      exact measurableSet_eq_const hsum_m (z (Fin.last (T + 1)))
    have hdisj_idx :
        Disjoint {q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ) | q.2.1 < T}
          {q : (Σ k : Fin m, Fin (c k)) × (ℕ × Fin m × ℕ) | q.2.1 = T} :=
      Set.disjoint_left.mpr fun q hq1 hq2 ↦ by simp only [Set.mem_ofPred_eq] at hq1 hq2; omega
    have hdisj_past : (ValidY : Set ((Σ k : Fin m, Fin (c k)) → (Fin m → ℕ))).PairwiseDisjoint
        E_past := fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun ω' h1 h2 ↦
      hne (funext fun p ↦ (h1.2 p).symm.trans (h2.2 p))
    have hdisj_inter : (ValidY : Set ((Σ k : Fin m, Fin (c k)) → (Fin m → ℕ))).PairwiseDisjoint
        (fun y ↦ E_past y ∩ E_step y) := fun y₁ hy₁ y₂ hy₂ hne ↦
      (hdisj_past hy₁ hy₂ hne).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_union : (prodBranchingMeasure μ c) (⋃ y ∈ ValidY, E_past y ∩ E_step y) =
        ∑ y ∈ ValidY, (prodBranchingMeasure μ c) (E_past y ∩ E_step y) :=
      measure_biUnion_finset hdisj_inter fun y _ ↦
        (prodCoordSigma_le _ _ (hm_past y)).inter (prodCoordSigma_le _ _ (hm_step y))
    have hmeas_A' : (prodBranchingMeasure μ c) A' =
        ∑ y ∈ ValidY, (prodBranchingMeasure μ c) (E_past y) := by
      rw [hA'_part]
      exact measure_biUnion_finset hdisj_past fun y _ ↦ prodCoordSigma_le _ _ (hm_past y)
    rw [hsplit, Measure.real, hmeas_union, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hterm : ∀ y ∈ ValidY,
        ((prodBranchingMeasure μ c) (E_past y ∩ E_step y)).toReal =
          ((prodBranchingMeasure μ c) (E_past y)).toReal *
            stepProb μ (z (Fin.last T).castSucc) (z (Fin.last (T + 1))) := by
      intro y hy
      have hind : (prodBranchingMeasure μ c) (E_past y ∩ E_step y) =
          (prodBranchingMeasure μ c) (E_past y) * (prodBranchingMeasure μ c) (E_step y) := by
        simpa using
          (indep_prodCoordSigma μ c hdisj_idx) (E_past y) (E_step y) (hm_past y) (hm_step y)
      rw [hind, ENNReal.toReal_mul]
      change (prodBranchingMeasure μ c).real (E_past y) *
        (prodBranchingMeasure μ c).real (E_step y) = _
      rw [real_sum_canonicalSubstStep_eq_stepProb]
      simp only [ValidY, Finset.mem_filter] at hy; rw [hy.2]; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      ← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ← hmeas_A', ← Measure.real,
      real_prod_trajectory_eq μ c T z_prev]
    simp only [trajProb, z_prev, Fin.castSucc_zero, Fin.prod_univ_castSucc, Fin.succ_last,
      Fin.castSucc_succ]
    by_cases hz : z 0 = c <;> simp only [hz, ↓reduceIte] <;> ring

private lemma real_root_event_eq_prod_event {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (i : Fin m) (c n : Fin m → ℕ) :
    (branchingMeasure μ).real
      ({ω : Sample m | ω (0, i, 0) i = c} ∩
        {ω : Sample m |
          (∑ s ∈ Finset.range (totalSize n + 1), branchingProcess μ i (s + 1) ω = n) ∧
          branchingProcess μ i (totalSize n + 2) ω = 0}) =
      (offspringVecPMF μ i c).toReal *
        (prodBranchingMeasure μ c).real
          {ω' : ProdSample m c |
            (∑ s ∈ Finset.range (totalSize n + 1),
              ∑ p, branchingProcess μ p.1 s (ω' p)) = n ∧
            (∑ p, branchingProcess μ p.1 (totalSize n + 1) (ω' p)) = 0} := by
  classical
  set K := totalSize n
  let Box := Fintype.piFinset fun _ : Fin (K + 2) ↦
    Fintype.piFinset fun j : Fin m ↦ Finset.Iic (n j)
  let GoodTraj := Box.filter fun z : Fin (K + 2) → (Fin m → ℕ) ↦
    (∑ s : Fin (K + 1), z s.castSucc) = n ∧ z (Fin.last (K + 1)) = 0
  let E_root (z : Fin (K + 2) → (Fin m → ℕ)) : Set (Sample m) :=
    {ω : Sample m | ω (0, i, 0) i = c} ∩
      {ω : Sample m | ∀ s : Fin (K + 2), branchingProcess μ i (s.val + 1) ω = z s}
  let E_prod (z : Fin (K + 2) → (Fin m → ℕ)) : Set (ProdSample m c) :=
    {ω' : ProdSample m c | ∀ s : Fin (K + 2),
      (∑ p, branchingProcess μ p.1 s.val (ω' p)) = z s}
  have hroot_union :
      ({ω : Sample m | ω (0, i, 0) i = c} ∩
        {ω : Sample m |
          (∑ s ∈ Finset.range (K + 1), branchingProcess μ i (s + 1) ω = n) ∧
          branchingProcess μ i (K + 2) ω = 0}) =
        ⋃ z ∈ GoodTraj, E_root z := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, E_root,
      GoodTraj, Box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
    constructor
    · rintro ⟨hc, hsum, hext⟩
      refine ⟨fun s : Fin (K + 2) ↦ branchingProcess μ i (s.val + 1) ω,
        ⟨⟨fun s j ↦ ?_, ⟨?_, ?_⟩⟩, hc, fun _ ↦ rfl⟩⟩
      · dsimp only
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp s.isLt) with hlt | heq
        · rw [← hsum, Finset.sum_apply]
          exact Finset.single_le_sum (f := fun t ↦ branchingProcess μ i (t + 1) ω j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlt)
        · have hsz : s.val + 1 = K + 2 := by omega
          rw [hsz, hext]; simp
      · convert hsum using 1
        exact Fin.sum_univ_eq_sum_range (fun s ↦ branchingProcess μ i (s + 1) ω) (K + 1)
      · simpa [Fin.val_last] using hext
    · rintro ⟨z, ⟨_, hsum_z, hext_z⟩, hc, hall⟩
      refine ⟨hc, ?_, ?_⟩
      · rw [← Fin.sum_univ_eq_sum_range]; convert hsum_z using 1
        refine Finset.sum_congr rfl fun s _ ↦ hall s.castSucc
      · have hlast := hall (Fin.last (K + 1)); simp only [Fin.val_last] at hlast
        exact hlast.trans hext_z
  have hprod_union :
      {ω' : ProdSample m c |
        (∑ s ∈ Finset.range (K + 1), ∑ p, branchingProcess μ p.1 s (ω' p)) = n ∧
        (∑ p, branchingProcess μ p.1 (K + 1) (ω' p)) = 0} =
        ⋃ z ∈ GoodTraj, E_prod z := by
    ext ω'
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, E_prod,
      GoodTraj, Box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
    constructor
    · rintro ⟨hsum, hext⟩
      refine ⟨fun s : Fin (K + 2) ↦ ∑ p, branchingProcess μ p.1 s.val (ω' p),
        ⟨⟨fun s j ↦ ?_, ⟨?_, ?_⟩⟩, fun _ ↦ rfl⟩⟩
      · dsimp only
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp s.isLt) with hlt | heq
        · rw [← hsum]; simp only [Finset.sum_apply]
          exact Finset.single_le_sum (f := fun s ↦ ∑ p, branchingProcess μ p.1 s (ω' p) j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlt)
        · rw [heq, hext]; simp
      · convert hsum using 1
        exact Fin.sum_univ_eq_sum_range (fun s ↦ ∑ p, branchingProcess μ p.1 s (ω' p)) (K + 1)
      · simpa [Fin.val_last] using hext
    · rintro ⟨z, ⟨_, hsum_z, hext_z⟩, hall⟩
      refine ⟨?_, ?_⟩
      · rw [← Fin.sum_univ_eq_sum_range]; convert hsum_z using 1
        refine Finset.sum_congr rfl fun s _ ↦ hall s.castSucc
      · have hlast := hall (Fin.last (K + 1)); simp only [Fin.val_last] at hlast
        exact hlast.trans hext_z
  have hdisj_root : (GoodTraj : Set (Fin (K + 2) → (Fin m → ℕ))).PairwiseDisjoint E_root :=
    fun z₁ _ z₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne (funext fun s ↦ (h1.2 s).symm.trans (h2.2 s))
  have hdisj_prod : (GoodTraj : Set (Fin (K + 2) → (Fin m → ℕ))).PairwiseDisjoint E_prod :=
    fun z₁ _ z₂ _ hne ↦ Set.disjoint_left.mpr fun ω' h1 h2 ↦
      hne (funext fun s ↦ (h1 s).symm.trans (h2 s))
  have hm_root (z : Fin (K + 2) → (Fin m → ℕ)) : MeasurableSet (E_root z) := by
    have hm0 : Measurable (fun ω : Sample m ↦ ω (0, i, 0) i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply (0, i, 0))
    refine MeasurableSet.inter (hm0 (measurableSet_singleton_pi_nat c)) ?_
    rw [show {ω : Sample m | ∀ s : Fin (K + 2), branchingProcess μ i (s.val + 1) ω = z s} =
          ⋂ s : Fin (K + 2), {ω : Sample m | branchingProcess μ i (s.val + 1) ω = z s} by
        ext ω; simp]
    exact MeasurableSet.iInter fun s ↦ coordSigma_le _ _
      (measurableSet_eq_const (measurable_branchingProcess_coordSigma μ i (s.val + 1)) (z s))
  have hm_prod (z : Fin (K + 2) → (Fin m → ℕ)) : MeasurableSet (E_prod z) := by
    rw [show E_prod z = ⋂ s : Fin (K + 2),
        {ω' : ProdSample m c | (∑ p, branchingProcess μ p.1 s.val (ω' p)) = z s} by
      ext ω'; simp [E_prod]]
    refine MeasurableSet.iInter fun s ↦ ?_
    have hsum_m :
        Measurable (fun ω' : ProdSample m c ↦ ∑ p, branchingProcess μ p.1 s.val (ω' p)) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      rw [show (fun ω' : ProdSample m c ↦ (∑ p, branchingProcess μ p.1 s.val (ω' p)) j) =
          fun ω' ↦ ∑ p, branchingProcess μ p.1 s.val (ω' p) j by ext ω'; simp [Finset.sum_apply]]
      refine Finset.measurable_sum _ fun p _ ↦ (measurable_pi_apply j).comp
        ((measurable_branchingProcess_prodCoordSigma μ c p s.val).mono (prodCoordSigma_le _) le_rfl)
    exact measurableSet_eq_const hsum_m (z s)
  rw [hroot_union, hprod_union, Measure.real, Measure.real,
    measure_biUnion_finset hdisj_root (fun z _ ↦ hm_root z),
    measure_biUnion_finset hdisj_prod (fun z _ ↦ hm_prod z),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change (branchingMeasure μ).real (E_root z) =
    (offspringVecPMF μ i c).toReal * (prodBranchingMeasure μ c).real (E_prod z)
  rw [real_root_trajectory_eq, real_prod_trajectory_eq]

private lemma measurableSet_totalProgenyAtRootEvent {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) (n : Fin m → ℕ) :
    MeasurableSet (totalProgenyAtRootEvent μ i n) := by
  have hset : totalProgenyAtRootEvent μ i n =
      {ω : Sample m | ∑ t ∈ Finset.range (totalSize n + 1), branchingProcess μ i t ω = n} ∩
        {ω : Sample m | branchingProcess μ i (totalSize n + 1) ω = 0} := by
    ext ω; exact mem_totalProgenyAtRootEvent_iff μ i n ω
  rw [hset]
  have hm_sum : Measurable (fun ω : Sample m ↦
      ∑ t ∈ Finset.range (totalSize n + 1), branchingProcess μ i t ω) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    rw [show (fun ω : Sample m ↦
        (∑ t ∈ Finset.range (totalSize n + 1), branchingProcess μ i t ω) j) =
        fun ω ↦ ∑ t ∈ Finset.range (totalSize n + 1), branchingProcess μ i t ω j by
      ext ω; simp [Finset.sum_apply]]
    refine Finset.measurable_sum _ fun t _ ↦ (measurable_pi_apply j).comp
      ((measurable_branchingProcess_coordSigma μ i t).mono (coordSigma_le _) le_rfl)
  have hm_end : Measurable (branchingProcess μ i (totalSize n + 1)) :=
    (measurable_branchingProcess_coordSigma μ i (totalSize n + 1)).mono (coordSigma_le _) le_rfl
  exact (measurableSet_eq_const hm_sum n).inter (measurableSet_eq_const hm_end 0)

private lemma real_prod_event_eq_sum_sigma {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (c n : Fin m → ℕ) :
    (prodBranchingMeasure μ c).real
      {ω' : ProdSample m c |
        (∑ s ∈ Finset.range (totalSize n + 1),
          ∑ p, branchingProcess μ p.1 s (ω' p)) = n ∧
        (∑ p, branchingProcess μ p.1 (totalSize n + 1) (ω' p)) = 0} =
      ∑ β ∈ (Fintype.piFinset fun _ : Σ k : Fin m, Fin (c k) ↦
          Fintype.piFinset fun j : Fin m ↦ Finset.Iic (n j)).filter
          (fun β : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ) ↦ ∑ p, β p = n),
        ∏ p : Σ k : Fin m, Fin (c k), totalProgenyProbAtRoot μ p.1 (β p) := by
  classical
  set K := totalSize n
  let ValidBeta := (Fintype.piFinset fun _ : Σ k : Fin m, Fin (c k) ↦
      Fintype.piFinset fun j : Fin m ↦ Finset.Iic (n j)).filter
    (fun β : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ) ↦ ∑ p, β p = n)
  let Cyl (β : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ)) : Set (ProdSample m c) :=
    Set.univ.pi fun p ↦ totalProgenyAtRootEvent μ p.1 (β p)
  have hs_of_le (ω' : ProdSample m c) (β : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ))
      (p : Σ k : Fin m, Fin (c k)) (hp : ω' p ∈ totalProgenyAtRootEvent μ p.1 (β p))
      {M : ℕ} (hM : totalSize (β p) ≤ M) :
      (∑ s ∈ Finset.range (M + 1), branchingProcess μ p.1 s (ω' p)) = β p := by
    rw [mem_totalProgenyAtRootEvent_iff] at hp
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hM 1), hp.1]
    have htail : ∑ s ∈ Finset.Ico (totalSize (β p) + 1) (M + 1),
        branchingProcess μ p.1 s (ω' p) = 0 :=
      Finset.sum_eq_zero fun s hs ↦
        branchingProcess_eq_zero_of_le μ p.1 hp.2 (Finset.mem_Ico.mp hs).1
    rw [htail, add_zero]
  have hunion :
      {ω' : ProdSample m c |
        (∑ s ∈ Finset.range (K + 1), ∑ p, branchingProcess μ p.1 s (ω' p)) = n ∧
        (∑ p, branchingProcess μ p.1 (K + 1) (ω' p)) = 0} =
        ⋃ β ∈ ValidBeta, Cyl β := by
    ext ω'
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, ValidBeta, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_Iic]
    constructor
    · rintro ⟨hsum, _⟩
      let β : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ) :=
        fun p ↦ ∑ s ∈ Finset.range (K + 1), branchingProcess μ p.1 s (ω' p)
      have hβ_sum : ∑ p, β p = n := by dsimp only [β]; rw [Finset.sum_comm]; exact hsum
      refine ⟨β, ⟨fun p j ↦ ?_, hβ_sum⟩, ?_⟩
      · rw [← hβ_sum, Finset.sum_apply]
        exact Finset.single_le_sum (f := fun p ↦ β p j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
      · rw [Set.mem_pi]; intro p _
        rw [mem_totalProgenyAtRootEvent_iff]
        have htot_le : totalSize (β p) ≤ K :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [← hβ_sum, Finset.sum_apply]
            exact Finset.single_le_sum (f := fun p ↦ β p j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
        have hp_ext_M : branchingProcess μ p.1 (totalSize (β p) + 1) (ω' p) = 0 := by
          by_contra hne
          have hpos (s : ℕ) (hs : s ∈ Finset.range (totalSize (β p) + 1)) :
              1 ≤ totalSize (branchingProcess μ p.1 s (ω' p)) := by
            have hs_ne : branchingProcess μ p.1 s (ω' p) ≠ 0 := fun h0 ↦
              hne (branchingProcess_eq_zero_of_le μ p.1 h0
                (Nat.le_of_lt (Finset.mem_range.mp hs)))
            obtain ⟨j, hj⟩ := Function.ne_iff.mp hs_ne
            exact (Finset.single_le_sum (f := fun j ↦ branchingProcess μ p.1 s (ω' p) j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans'
              (Nat.one_le_iff_ne_zero.mpr hj)
          have hsum_ge : totalSize (β p) + 1 ≤
              ∑ s ∈ Finset.range (totalSize (β p) + 1),
                totalSize (branchingProcess μ p.1 s (ω' p)) := by
            simpa using Finset.sum_le_sum hpos
          have hsum_le : ∑ s ∈ Finset.range (totalSize (β p) + 1),
              totalSize (branchingProcess μ p.1 s (ω' p)) ≤ totalSize (β p) := by
            have hβ_tot : totalSize (β p) =
                ∑ s ∈ Finset.range (K + 1), totalSize (branchingProcess μ p.1 s (ω' p)) := by
              dsimp only [β]; simp only [totalSize_def, Finset.sum_apply]; exact Finset.sum_comm
            rw [hβ_tot] at htot_le ⊢
            exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right htot_le 1))
          omega
        refine ⟨?_, hp_ext_M⟩
        conv_rhs => dsimp only [β]
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right htot_le 1)]
        have htail : ∑ s ∈ Finset.Ico (totalSize (β p) + 1) (K + 1),
            branchingProcess μ p.1 s (ω' p) = 0 :=
          Finset.sum_eq_zero fun s hs ↦
            branchingProcess_eq_zero_of_le μ p.1 hp_ext_M (Finset.mem_Ico.mp hs).1
        rw [htail, add_zero]
    · rintro ⟨β, ⟨hβ_le, hβ_sum⟩, hall⟩
      rw [Set.mem_pi] at hall
      have htot_le (p : Σ k : Fin m, Fin (c k)) : totalSize (β p) ≤ K :=
        Finset.sum_le_sum fun j _ ↦ hβ_le p j
      have hp_ext (p : Σ k : Fin m, Fin (c k)) :
          branchingProcess μ p.1 (K + 1) (ω' p) = 0 := by
        have hp := hall p trivial; rw [mem_totalProgenyAtRootEvent_iff] at hp
        exact branchingProcess_eq_zero_of_le μ p.1 hp.2 (Nat.add_le_add_right (htot_le p) 1)
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_comm]; simp_rw [fun p ↦ hs_of_le ω' β p (hall p trivial) (htot_le p)]
        exact hβ_sum
      · simp_rw [hp_ext]; simp
  have hdisj : (ValidBeta : Set ((Σ k : Fin m, Fin (c k)) → (Fin m → ℕ))).PairwiseDisjoint Cyl :=
    fun β₁ _ β₂ _ hne ↦ Set.disjoint_left.mpr fun ω' h1 h2 ↦ hne (funext fun p ↦
      (hs_of_le ω' β₁ p (h1 p trivial) (le_max_left _ _)).symm.trans
        (hs_of_le ω' β₂ p (h2 p trivial) (le_max_right _ _)))
  have hm_cyl (β : (Σ k : Fin m, Fin (c k)) → (Fin m → ℕ)) : MeasurableSet (Cyl β) :=
    MeasurableSet.univ_pi fun p ↦ measurableSet_totalProgenyAtRootEvent μ p.1 (β p)
  rw [hunion, Measure.real, measure_biUnion_finset hdisj (fun β _ ↦ hm_cyl β),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  dsimp only [Cyl, prodBranchingMeasure]; rw [Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma totalProgenyProbAtRoot_eq_zero_of_apply_eq_zero {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) (n : Fin m → ℕ) (hni : n i = 0) :
    totalProgenyProbAtRoot μ i n = 0 := by
  rw [totalProgenyProbAtRoot_def]
  have hemp : totalProgenyAtRootEvent μ i n = ∅ := by
    ext ω; simp only [Set.mem_empty_iff_false, iff_false]; intro hω
    obtain ⟨hsum, _⟩ := (mem_totalProgenyAtRootEvent_iff μ i n ω).mp hω
    have hi := congrFun hsum i; simp only [Finset.sum_apply, hni] at hi
    have hle : branchingProcess μ i 0 ω i ≤
        ∑ t ∈ Finset.range (totalSize n + 1), branchingProcess μ i t ω i :=
      Finset.single_le_sum (f := fun t ↦ branchingProcess μ i t ω i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    rw [branchingProcess_zero, Pi.single_eq_same, hi] at hle; omega
  rw [hemp]; simp [Measure.real]

end BranchingTrajectory

/-! ### 3. Good's implicit system for total progeny PGFs (Lemma 3.1) -/

/-- The constant coefficient of each root-indexed total progeny PGF `totalProgenyPGF μ i` is `0`
because the root individual itself contributes at least `1` to total progeny. -/
@[simp, grind =]
theorem constantCoeff_totalProgenyPGF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) :
    MvPowerSeries.constantCoeff (totalProgenyPGF μ i) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_totalProgenyPGF]
  exact totalProgenyProbAtRoot_eq_zero_of_apply_eq_zero μ i _ rfl

/-- Because each component of `totalProgenyPGF μ` has zero constant term, it may be substituted
into arbitrary multivariate formal power series over `ℝ`. -/
theorem hasSubst_totalProgenyPGF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) :
    MvPowerSeries.HasSubst (totalProgenyPGF μ) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_totalProgenyPGF μ)

/-- **Good's implicit system for total progeny PGFs (Good 1955).** For any discrete-time
multi-type Galton–Watson branching process with offspring distributions `μ`, the root-indexed total
progeny probability generating functions satisfy
$$G_{T^{(i)}}(s) = s_i G_{X_i}\bigl(G_{T^{(1)}}(s), \dots, G_{T^{(m)}}(s)\bigr)$$
in the ring of multivariate formal power series `ℝ⟦s_0, ..., s_{m-1}⟧`. -/
theorem totalProgenyPGF_eq_X_mul_subst {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) :
    totalProgenyPGF μ i =
      MvPowerSeries.X i * (offspringPGF μ i).subst (totalProgenyPGF μ) := by
  classical
  ext α
  rw [coeff_totalProgenyPGF, coeff_X_mul]
  by_cases hαi : α i = 0
  · simp only [hαi, ↓reduceIte]; exact totalProgenyProbAtRoot_eq_zero_of_apply_eq_zero μ i _ hαi
  · simp only [hαi, ↓reduceIte]
    let n : Fin m →₀ ℕ := α - Finsupp.single i 1
    let nFun : Fin m → ℕ := fun j ↦ n j
    have hα_eq : (fun j : Fin m ↦ α j) = nFun + Pi.single i 1 := by
      ext j
      simp only [nFun, n, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply,
        Pi.single_apply]
      by_cases hij : j = i
      · subst hij; simp; omega
      · have hij' : i ≠ j := Ne.symm hij; simp [hij, hij']
    have htot_α : totalSize (fun j ↦ α j) = totalSize nFun + 1 := by
      rw [hα_eq, totalSize_add, totalSize_single]
    let C_n := (Fintype.piFinset fun _ : Fin m ↦ Finset.Iic (totalSize nFun)).filter
      (fun c : Fin m → ℕ ↦ totalSize c ≤ totalSize nFun)
    have hlhs_decomp :
        totalProgenyAtRootEvent μ i (fun j ↦ α j) =
          ⋃ c ∈ C_n, ({ω : Sample m | ω (0, i, 0) i = c} ∩
            {ω : Sample m |
              (∑ s ∈ Finset.range (totalSize nFun + 1), branchingProcess μ i (s + 1) ω = nFun) ∧
              branchingProcess μ i (totalSize nFun + 2) ω = 0}) := by
      ext ω; rw [mem_totalProgenyAtRootEvent_iff, htot_α, hα_eq]
      simp only [Set.mem_iUnion, exists_prop, Set.mem_inter_iff, Set.mem_ofPred_eq, C_n,
        Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
      constructor
      · rintro ⟨hsum, hext⟩
        have hsum_split :
            (∑ s ∈ Finset.range (totalSize nFun + 1), branchingProcess μ i (s + 1) ω) = nFun := by
          rw [Finset.sum_range_succ' (fun t ↦ branchingProcess μ i t ω) (totalSize nFun + 1),
            branchingProcess_zero] at hsum
          exact add_right_cancel hsum
        have h0_le (j : Fin m) : ω (0, i, 0) i j ≤ nFun j := by
          rw [← branchingProcess_one_apply μ i ω, ← hsum_split, Finset.sum_apply]
          exact Finset.single_le_sum (f := fun s ↦ branchingProcess μ i (s + 1) ω j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
        refine ⟨ω (0, i, 0) i, ⟨⟨fun j ↦ (h0_le j).trans (le_totalSize nFun j),
          Finset.sum_le_sum fun j _ ↦ h0_le j⟩, rfl, hsum_split, hext⟩⟩
      · rintro ⟨c, _, hc, hsum_split, hext⟩; refine ⟨?_, hext⟩
        rw [Finset.sum_range_succ' (fun t ↦ branchingProcess μ i t ω) (totalSize nFun + 1),
          branchingProcess_zero, hsum_split, add_comm]
    have hdisj_c : (C_n : Set (Fin m → ℕ)).PairwiseDisjoint
        (fun c ↦ {ω : Sample m | ω (0, i, 0) i = c} ∩
          {ω : Sample m |
            (∑ s ∈ Finset.range (totalSize nFun + 1), branchingProcess μ i (s + 1) ω = nFun) ∧
            branchingProcess μ i (totalSize nFun + 2) ω = 0}) :=
      fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hm_c (c : Fin m → ℕ) :
        MeasurableSet ({ω : Sample m | ω (0, i, 0) i = c} ∩
          {ω : Sample m |
            (∑ s ∈ Finset.range (totalSize nFun + 1), branchingProcess μ i (s + 1) ω = nFun) ∧
            branchingProcess μ i (totalSize nFun + 2) ω = 0}) := by
      have hm0 : Measurable (fun ω : Sample m ↦ ω (0, i, 0) i) :=
        (measurable_pi_apply i).comp (measurable_pi_apply (0, i, 0))
      refine MeasurableSet.inter (hm0 (measurableSet_singleton_pi_nat c)) ?_
      have hm_sum : Measurable (fun ω : Sample m ↦
          ∑ s ∈ Finset.range (totalSize nFun + 1), branchingProcess μ i (s + 1) ω) := by
        refine measurable_pi_iff.mpr fun j ↦ ?_
        rw [show (fun ω : Sample m ↦
            (∑ s ∈ Finset.range (totalSize nFun + 1), branchingProcess μ i (s + 1) ω) j) =
            fun ω ↦ ∑ s ∈ Finset.range (totalSize nFun + 1), branchingProcess μ i (s + 1) ω j by
          ext ω; simp [Finset.sum_apply]]
        refine Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply j).comp
          ((measurable_branchingProcess_coordSigma μ i (s + 1)).mono (coordSigma_le _) le_rfl)
      have hm_end : Measurable (branchingProcess μ i (totalSize nFun + 2)) :=
        (measurable_branchingProcess_coordSigma μ i (totalSize nFun + 2)).mono
          (coordSigma_le _) le_rfl
      exact (measurableSet_eq_const hm_sum nFun).inter (measurableSet_eq_const hm_end 0)
    have hlhs : totalProgenyProbAtRoot μ i (fun j ↦ α j) =
        ∑ c ∈ C_n, (offspringVecPMF μ i c).toReal *
          MvPowerSeries.coeff n (∏ k : Fin m, totalProgenyPGF μ k ^ (c k)) := by
      rw [totalProgenyProbAtRoot_def, hlhs_decomp, Measure.real,
        measure_biUnion_finset hdisj_c (fun c _ ↦ hm_c c),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change (branchingMeasure μ).real _ = _
      rw [real_root_event_eq_prod_event, real_prod_event_eq_sum_sigma,
        coeff_prod_pow_eq_sum_sigma]; rfl
    have hrhs : MvPowerSeries.coeff n ((offspringPGF μ i).subst (totalProgenyPGF μ)) =
        ∑ c ∈ C_n, (offspringVecPMF μ i c).toReal *
          MvPowerSeries.coeff n (∏ k : Fin m, totalProgenyPGF μ k ^ (c k)) := by
      rw [MvPowerSeries.coeff_subst (hasSubst_totalProgenyPGF μ)]
      let E_n := C_n.map Finsupp.equivFunOnFinite.symm.toEmbedding
      rw [finsum_eq_sum_of_support_subset _ (s := E_n)]
      · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Equiv.coe_toEmbedding, smul_eq_mul, coeff_offspringPGF,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        congr 2
        simp [Finsupp.prod_of_support_subset (Finsupp.equivFunOnFinite.symm c)
          (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      · intro e he
        rw [Function.mem_support, ne_eq, smul_eq_mul] at he; rw [Finset.mem_coe, Finset.mem_map]
        have hdeg_le : Finsupp.degree e ≤ Finsupp.degree n := by
          by_contra hlt
          exact he (by rw [coeff_finsuppProd_eq_zero_of_degree_lt
            (constantCoeff_totalProgenyPGF μ) e n (Nat.lt_of_not_le hlt), mul_zero])
        have hdeg_e : Finsupp.degree e = totalSize (fun j ↦ e j) := by
          rw [Finsupp.degree_apply, totalSize_def]
          exact Finset.sum_subset (Finset.subset_univ _) fun _ _ ↦ Finsupp.notMem_support_iff.mp
        have hdeg_n : Finsupp.degree n = totalSize nFun := by
          rw [Finsupp.degree_apply, totalSize_def]
          exact Finset.sum_subset (Finset.subset_univ _) fun _ _ ↦ Finsupp.notMem_support_iff.mp
        rw [hdeg_e, hdeg_n] at hdeg_le
        refine ⟨fun j ↦ e j, ?_, Finsupp.ext fun j ↦ by simp⟩
        simp only [C_n, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
        exact ⟨fun j ↦ (le_totalSize (fun j ↦ e j) j).trans hdeg_le, hdeg_le⟩
    exact hlhs.trans hrhs.symm

/-- Identification of the root-indexed total progeny probability generating function vector
`totalProgenyPGF μ` with `MvPowerSeries.implicitTreeSeries (offspringPGF μ)`. -/
theorem totalProgenyPGF_eq_implicitTreeSeries {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) :
    totalProgenyPGF μ = MvPowerSeries.implicitTreeSeries (offspringPGF μ) :=
  (MvPowerSeries.eq_implicitTreeSeries_iff (offspringPGF μ)).mpr (totalProgenyPGF_eq_X_mul_subst μ)

/-! ### 4. Good's Lagrange inversion and arborescent Lagrange inversion (Lemmas 3.2–3.4) -/

/-- **Good's multivariate Lagrange inversion for total progeny PGFs (Good 1960;
Bergeron–Labelle–Leroux 1998).** When every marginal zero-offspring probability `(μ i j 0).toReal`
is strictly positive, for any multivariate formal power series `F` and exponent `α : Fin m →₀ ℕ`,
$$[s^\alpha] F\bigl(G_{T^{(1)}}(s), \dots, G_{T^{(m)}}(s)\bigr) =
[r^\alpha]\Bigl(F(r) \det K(r) \prod_{i=1}^m G_{X_i}(r)^{\alpha_i}\Bigr).$$ -/
theorem coeff_subst_totalProgenyPGF_goodLagrange {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (h0 : ∀ i j : Fin m, 0 < (μ i j 0).toReal) (F : MvPowerSeries (Fin m) ℝ)
    (α : Fin m →₀ ℕ) :
    MvPowerSeries.coeff α (F.subst (totalProgenyPGF μ)) =
      MvPowerSeries.coeff α
        (F * (MvPowerSeries.goodLagrangeJacobian (offspringPGF μ)
          (fun i ↦ isUnit_constantCoeff_offspringPGF (h0 i))).det *
          ∏ i : Fin m, offspringPGF μ i ^ (α i)) := by
  rw [totalProgenyPGF_eq_implicitTreeSeries μ]
  exact MvPowerSeries.coeff_subst_implicitTreeSeries (offspringPGF μ)
    (fun i ↦ isUnit_constantCoeff_offspringPGF (h0 i)) F α

/-- **Exact total progeny probability via Good's Lagrange inversion.** Specializing
`coeff_subst_totalProgenyPGF_goodLagrange` to `F(s) = ∑_{k=1}^m p_k s_k` yields
$$\mathbb{P}(\mathbf{T} = \mathbf{n}) = \sum_{k=1}^m p_k [r^{\mathbf{n}}]
\Bigl(r_k \det K(r) \prod_{i=1}^m G_{X_i}(r)^{n_i}\Bigr).$$ -/
theorem totalProgenyProb_eq_sum_goodLagrange {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (h0 : ∀ i j : Fin m, 0 < (μ i j 0).toReal) (p : StdSimplex ℝ (Fin m))
    (n : Fin m → ℕ) :
    totalProgenyProb μ p n =
      ∑ k : Fin m, p.weights k *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
          (MvPowerSeries.X k *
            (MvPowerSeries.goodLagrangeJacobian (offspringPGF μ)
              (fun i ↦ isUnit_constantCoeff_offspringPGF (h0 i))).det *
            ∏ i : Fin m, offspringPGF μ i ^ (n i)) := by
  rw [totalProgenyProb_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  have hcoeff : totalProgenyProbAtRoot μ k n =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
        (((MvPowerSeries.X k : MvPowerSeries (Fin m) ℝ)).subst (totalProgenyPGF μ)) := by
    rw [MvPowerSeries.subst_X (hasSubst_totalProgenyPGF μ), coeff_totalProgenyPGF]; rfl
  rw [hcoeff, coeff_subst_totalProgenyPGF_goodLagrange μ h0]; simp

/-- **Arborescent multivariate Lagrange inversion for total progeny PGFs (Bender–Richmond 1998;
Bousquet–Chauve–Labelle–Leroux 2003).** When every marginal zero-offspring probability is strictly
positive and `α i ≥ 1` for all `i : Fin m`,
$$\Bigl(\prod_{i=1}^m \alpha_i\Bigr) [s^\alpha] F\bigl(G_{T^{(1)}}(s), \dots, G_{T^{(m)}}(s)\bigr)
= [r^{\alpha - \mathbf{1}}] \sum_{\mathcal{T}}
  \frac{\partial(F, G_{X_1}^{\alpha_1}, \dots, G_{X_m}^{\alpha_m})}{\partial \mathcal{T}},$$
where the sum ranges over all `0`-rooted directed arborescences on `{0, 1, ..., m}`. -/
theorem mul_coeff_subst_totalProgenyPGF_arborescent {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (h0 : ∀ i j : Fin m, 0 < (μ i j 0).toReal) (F : MvPowerSeries (Fin m) ℝ)
    (α : Fin m →₀ ℕ) (hα : ∀ i : Fin m, 1 ≤ α i) :
    (∏ i : Fin m, (α i : ℝ)) * MvPowerSeries.coeff α (F.subst (totalProgenyPGF μ)) =
      MvPowerSeries.coeff (α - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1))
        (∑ T : Combinatorics.DirectedArborescence m,
          Combinatorics.treeDerivative m T.parent
            (Fin.cons F (fun i ↦ offspringPGF μ i ^ (α i)))) := by
  rw [totalProgenyPGF_eq_implicitTreeSeries μ]
  exact MvPowerSeries.mul_coeff_subst_implicitTreeSeries_eq_sum_arborescence (offspringPGF μ)
    (fun i ↦ isUnit_constantCoeff_offspringPGF (h0 i)) F α hα

private lemma subst_finset_sum {σ τ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {a : σ → MvPowerSeries τ S} (ha : MvPowerSeries.HasSubst a)
    {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ R) :
    (∑ k ∈ s, f k).subst a = ∑ k ∈ s, (f k).subst a := by
  classical
  induction s using Finset.induction_on with
  | empty => ext α; simp [MvPowerSeries.coeff_subst ha]
  | @insert x s hx ih => simp [Finset.sum_insert hx, MvPowerSeries.subst_add ha, ih]

/-- **Arborescent Lagrange representation of the total progeny probability.** For any root type
distribution `p ∈ Δ_m` and every `n : Fin m → ℕ` with `n i ≥ 1` for all `i : Fin m`,
$$\Bigl(\prod_{i=1}^m n_i\Bigr) \mathbb{P}(\mathbf{T} = \mathbf{n}) =
[r^{\mathbf{n} - \mathbf{1}}] \sum_{\mathcal{T}}
  \frac{\partial\bigl(\sum_{k=1}^m p_k r_k, G_{X_1}^{n_1}, \dots, G_{X_m}^{n_m}\bigr)}
    {\partial \mathcal{T}}.$$ -/
theorem mul_totalProgenyProb_eq_sum_arborescence {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (h0 : ∀ i j : Fin m, 0 < (μ i j 0).toReal) (p : StdSimplex ℝ (Fin m))
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 1 ≤ n i) :
    (∏ i : Fin m, (n i : ℝ)) * totalProgenyProb μ p n =
      MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1))
        (∑ T : Combinatorics.DirectedArborescence m,
          Combinatorics.treeDerivative m T.parent
            (Fin.cons (∑ k : Fin m, MvPowerSeries.C (p.weights k) * MvPowerSeries.X k)
              (fun i ↦ offspringPGF μ i ^ (n i)))) := by
  let F : MvPowerSeries (Fin m) ℝ :=
    ∑ k : Fin m, MvPowerSeries.C (p.weights k) * MvPowerSeries.X k
  let α : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm n
  have hF_subst : F.subst (totalProgenyPGF μ) =
      ∑ k : Fin m, MvPowerSeries.C (p.weights k) * totalProgenyPGF μ k := by
    dsimp only [F]; rw [subst_finset_sum (hasSubst_totalProgenyPGF μ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MvPowerSeries.subst_mul (hasSubst_totalProgenyPGF μ), MvPowerSeries.subst_C,
      MvPowerSeries.subst_X (hasSubst_totalProgenyPGF μ)]
  have hcoeff : MvPowerSeries.coeff α (F.subst (totalProgenyPGF μ)) = totalProgenyProb μ p n := by
    rw [hF_subst, map_sum, totalProgenyProb_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MvPowerSeries.coeff_C_mul, coeff_totalProgenyPGF]; rfl
  simpa [α, hcoeff] using mul_coeff_subst_totalProgenyPGF_arborescent μ h0 F α
    (fun i ↦ by simpa [α] using hn i)

end Papers.arxiv_2503_22518
