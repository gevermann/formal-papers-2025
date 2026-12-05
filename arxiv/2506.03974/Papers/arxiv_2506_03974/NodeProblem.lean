module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Elvira, Théo Guyard, Cédric Herzet,
   "A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary
   Material", arXiv:2506.03974, https://arxiv.org/abs/2506.03974. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Papers.arxiv_2506_03974.NodeDefs

import PaperLib.Optimization.VariationalAnalysis.OriginConjugate
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Branch-and-Bound Node Objective Properties and Problem Equivalence

Structural properties of the extended-real branch-and-bound node objective $F^\nu$ (properness,
lower semicontinuity, coercivity, and convexity at leaf nodes), existence of global and node
minimizers, monotonic comparison across refined nodes, and equivalence between constrained node
subproblems over $\mathcal{X}^\nu$ and unconstrained minimization of $F^\nu$ over $\mathbb{R}^n$
for the generic branch-and-bound framework of Elvira, Guyard, and Herzet (`arXiv:2506.03974`).

## Main declarations

- **Properties of $F^\nu$ and minimizer existence**: `nodeObjFun_isProperPotential`,
  `lowerSemicontinuous_nodeObjFun`, `isCoercive_nodeObjFun`, `convex_epigraph_nodeObjFun`,
  `nodeObjFun_properties`, `exists_isMinOn_nodeObjFun`, `exists_isMinOn_globalObjFun`,
  `nodeInf_empty_empty_eq_min`.
- **Node comparison and problem equivalence**: `nodeObjFun_le_of_subset`,
  `nodeObjFun_eq_of_mem_nodeRegion`, `nodeObjFun_eq_of_mem_closure_nodeRegion`,
  `nodeInf_eq_min_nodeObjFun`, `nodeInf_eq_iInf_nodeObjFun`.

## Source correspondence

- `sections/bnb.tex`:
  `\label{sec:bnb:lower-bounding}`, `\label{prob:prob-node}`.
- `sections/proofs-existence.tex`:
  `\label{lemma:properties-F-node}`, `\label{lemma:compararison function fnu}`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2506_03974

/-! ### Private algebraic, topological, and variational helpers -/

section PrivateHelpers

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (φ : ι → EReal)
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) : (∑ i ∈ s, φ i) ≠ ⊥ :=
  Finset.sum_induction φ (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (by simp) hφ

private lemma sum_ereal_nonneg {ι : Type*} (s : Finset ι) (φ : ι → EReal)
    (hφ : ∀ i ∈ s, 0 ≤ φ i) : 0 ≤ ∑ i ∈ s, φ i :=
  Finset.sum_induction φ (0 ≤ ·) (fun _ _ ha hb ↦ add_nonneg ha hb) le_rfl hφ

private lemma sum_ereal_coe {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, (g i : EReal)) = ((∑ i ∈ s, g i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma single_le_sum_ereal {ι : Type*} (s : Finset ι) (φ : ι → EReal)
    (hφ : ∀ i ∈ s, 0 ≤ φ i) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    φ i₀ ≤ ∑ i ∈ s, φ i := by
  classical
  rw [← Finset.add_sum_erase s φ hi₀]
  exact le_add_of_nonneg_right
    (sum_ereal_nonneg (s.erase i₀) φ fun i hi ↦ hφ i (Finset.mem_of_mem_erase hi))

private lemma lsc_add_of_ne_bot {E : Type*} [TopologicalSpace E] {u v : E → EReal}
    (hu : LowerSemicontinuous u) (hv : LowerSemicontinuous v)
    (hub : ∀ x, u x ≠ ⊥) (hvb : ∀ x, v x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ u x + v x) :=
  hu.add' hv fun x ↦ EReal.continuousAt_add (.inr (hvb x)) (.inl (hub x))

private lemma lsc_sum_of_ne_bot {E ι : Type*} [TopologicalSpace E] (s : Finset ι)
    (φ : ι → E → EReal) (hlsc : ∀ i ∈ s, LowerSemicontinuous (φ i))
    (hbot : ∀ i ∈ s, ∀ x, φ i x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (continuous_const (y := (0 : EReal))).lowerSemicontinuous
  | @insert a s ha ih =>
    have hs_lsc := ih (fun i hi ↦ hlsc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
    have hs_bot : ∀ x, (∑ i ∈ s, φ i x) ≠ ⊥ := fun x ↦
      sum_ereal_ne_bot s (fun i ↦ φ i x) fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi) x
    have heq : (fun x ↦ ∑ i ∈ insert a s, φ i x) = fun x ↦ φ a x + ∑ i ∈ s, φ i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact lsc_add_of_ne_bot (hlsc a (Finset.mem_insert_self a s)) hs_lsc
      (hbot a (Finset.mem_insert_self a s)) hs_bot

private lemma lsc_indicator_zero :
    LowerSemicontinuous (fun x : ℝ ↦ if x = 0 then (0 : EReal) else ⊤) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · convert isClosed_univ; ext x; simp
  · rcases le_or_gt (0 : EReal) a with ha0 | ha0
    · convert isClosed_singleton (x := (0 : ℝ))
      ext x
      by_cases hx : x = 0 <;> simp [hx, ha0, ha_top]
    · convert isClosed_empty
      ext x
      by_cases hx : x = 0
      · simpa [hx] using ha0.not_ge
      · simp [hx, ha_top]

private lemma isCoercive_indicator_zero :
    VariationalAnalysis.IsCoercive (fun x : ℝ ↦ if x = 0 then (0 : EReal) else ⊤) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  intro M
  refine ⟨1, fun x hx ↦ ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  simp [hx0]

private lemma isCoercive_of_le {E : Type*} [Norm E] {u v : E → EReal}
    (hu : VariationalAnalysis.IsCoercive u) (huv : ∀ x, u x ≤ v x) :
    VariationalAnalysis.IsCoercive v := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists] at hu ⊢
  intro M
  obtain ⟨R, hR⟩ := hu M
  exact ⟨R, fun x hx ↦ (hR x hx).trans (huv x)⟩

private lemma exists_coord_le_norm_of_le {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : Real.sqrt n * r ≤ ‖x‖) :
    ∃ i : Fin n, r ≤ ‖x i‖ := by
  by_contra hlt
  push Not at hlt
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum_lt : (∑ i : Fin n, ‖x i‖ ^ 2) < ∑ _i : Fin n, r ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
      pow_lt_pow_left₀ (hlt i) (norm_nonneg _) two_ne_zero
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  have hr_sq : (Real.sqrt n * r) ^ 2 = ∑ _i : Fin n, r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsq_le : (Real.sqrt n * r) ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg n) hr) hx 2
  linarith

private lemma isCoercive_add_sum_coords {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (φ : Fin n → ℝ → EReal) (hf_bdd : ∃ C : ℝ, ∀ w, (C : EReal) ≤ f w)
    (hφ_nonneg : ∀ i y, 0 ≤ φ i y)
    (hφ_coer : ∀ i, VariationalAnalysis.IsCoercive (φ i)) :
    VariationalAnalysis.IsCoercive
      (fun x : EuclideanSpace ℝ (Fin n) ↦ f (A x) + ∑ i : Fin n, φ i (x i)) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  obtain ⟨C, hC⟩ := hf_bdd
  intro M
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun x hx ↦ ?_⟩
    have hx0 : ‖x‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
    linarith
  · choose R hR using fun i : Fin n ↦
      VariationalAnalysis.isCoercive_iff_forall_exists.1 (hφ_coer i) (M - C)
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set R₀ : ℝ := max 0 (Finset.univ.sup' hne R)
    refine ⟨Real.sqrt n * R₀, fun x hx ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := exists_coord_le_norm_of_le hn (le_max_left 0 _) hx
    have hRi₀ : R i₀ ≤ ‖x i₀‖ :=
      (Finset.le_sup' R (Finset.mem_univ i₀)).trans ((le_max_right 0 _).trans hi₀)
    have hφ_le : ((M - C : ℝ) : EReal) ≤ ∑ i : Fin n, φ i (x i) :=
      (hR i₀ (x i₀) hRi₀).trans (single_le_sum_ereal Finset.univ (fun i ↦ φ i (x i))
        (fun i _ ↦ hφ_nonneg i (x i)) (Finset.mem_univ i₀))
    have hM_eq : (M : EReal) = (C : EReal) + ((M - C : ℝ) : EReal) := by
      rw [← EReal.coe_add, add_sub_cancel]
    rw [hM_eq]
    exact add_le_add (hC (A x)) hφ_le

private lemma convex_epigraph_add {E : Type*} [AddCommMonoid E] [SMul ℝ E] {u v : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ (p.2 : EReal)})
    (hv : Convex ℝ {p : E × ℝ | v p.1 ≤ (p.2 : EReal)})
    (hub : ∀ x, u x ≠ ⊥) (hvb : ∀ x, v x ≠ ⊥) :
    Convex ℝ {p : E × ℝ | u p.1 + v p.1 ≤ (p.2 : EReal)} := by
  have h_ne_top : ∀ {x : E} {r : ℝ}, u x + v x ≤ (r : EReal) → u x ≠ ⊤ ∧ v x ≠ ⊤ := by
    intro x r hxr
    refine ⟨fun htop ↦ EReal.coe_ne_top r (top_le_iff.1 ?_),
      fun htop ↦ EReal.coe_ne_top r (top_le_iff.1 ?_)⟩
    · rwa [htop, EReal.top_add_of_ne_bot (hvb x)] at hxr
    · rwa [htop, EReal.add_top_of_ne_bot (hub x)] at hxr
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  obtain ⟨hu1, hv1⟩ := h_ne_top hx₁
  obtain ⟨hu2, hv2⟩ := h_ne_top hx₂
  have hu_comb := TauCeti.le_coe_of_convex_epigraph hu hu1 hu2 ha hb hab
  have hv_comb := TauCeti.le_coe_of_convex_epigraph hv hv1 hv2 ha hb hab
  refine (add_le_add hu_comb hv_comb).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hle1 : (u x₁).toReal + (v x₁).toReal ≤ r₁ := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hu1 (hub x₁),
      EReal.coe_toReal hv1 (hvb x₁)]
  have hle2 : (u x₂).toReal + (v x₂).toReal ≤ r₂ := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hu2 (hub x₂),
      EReal.coe_toReal hv2 (hvb x₂)]
  nlinarith

private lemma convex_epigraph_sum {E ι : Type*} [AddCommMonoid E] [SMul ℝ E] (s : Finset ι)
    (φ : ι → E → EReal)
    (hconv : ∀ i ∈ s, Convex ℝ {p : E × ℝ | φ i p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ i ∈ s, ∀ x, φ i x ≠ ⊥) :
    Convex ℝ {p : E × ℝ | (∑ i ∈ s, φ i p.1) ≤ (p.2 : EReal)} := by
  classical
  induction s using Finset.induction with
  | empty =>
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb _
    simp only [Finset.sum_empty, Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      EReal.coe_nonneg] at hx₁ hx₂ ⊢
    nlinarith
  | @insert a s ha ih =>
    have hs_conv := ih (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
    have hs_bot : ∀ x, (∑ i ∈ s, φ i x) ≠ ⊥ := fun x ↦
      sum_ereal_ne_bot s (fun i ↦ φ i x) fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi) x
    have hadd := convex_epigraph_add (hconv a (Finset.mem_insert_self a s)) hs_conv
      (hbot a (Finset.mem_insert_self a s)) hs_bot
    have heq : {p : E × ℝ | (∑ i ∈ insert a s, φ i p.1) ≤ (p.2 : EReal)} =
        {p : E × ℝ | φ a p.1 + (∑ i ∈ s, φ i p.1) ≤ (p.2 : EReal)} := by
      ext p; simp [Finset.sum_insert ha]
    rwa [heq]

private lemma convex_epigraph_indicator_zero :
    Convex ℝ {p : ℝ × ℝ | (if p.1 = 0 then (0 : EReal) else ⊤) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  have hx1_zero : x₁ = 0 := by by_contra hne; simp [hne] at hx₁
  have hx2_zero : x₂ = 0 := by by_contra hne; simp [hne] at hx₂
  subst hx1_zero hx2_zero
  simp only [mul_zero, add_zero, ↓reduceIte, EReal.coe_nonneg] at hx₁ hx₂ ⊢
  nlinarith

private lemma convex_epigraph_add_const {φ : ℝ → EReal}
    (hφ : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)}) (lam : ℝ) :
    Convex ℝ {p : ℝ × ℝ | φ p.1 + (lam : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  have hle1 : φ x₁ ≤ ((r₁ - lam : ℝ) : EReal) := by
    rwa [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))]
  have hle2 : φ x₂ ≤ ((r₂ - lam : ℝ) : EReal) := by
    rwa [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))]
  have hcomb := hφ (x := (x₁, r₁ - lam)) (y := (x₂, r₂ - lam)) hle1 hle2 ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
  rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_sub]
  have hr_eq : a * r₁ + b * r₂ - lam = a * (r₁ - lam) + b * (r₂ - lam) := by
    linear_combination lam * hab
  rwa [hr_eq]

private lemma convex_epigraph_comp_linear {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {f : F → EReal}
    (hf : Convex ℝ {p : F × ℝ | f p.1 ≤ (p.2 : EReal)}) (L : E →ₗ[ℝ] F) :
    Convex ℝ {p : E × ℝ | f (L p.1) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, map_add, map_smul]
    at hx₁ hx₂ ⊢
  simpa using hf (x := (L x₁, r₁)) (y := (L x₂, r₂)) hx₁ hx₂ ha hb hab

end PrivateHelpers

/-! ### Properties of $F^\nu$ and existence of minimizers -/

section NodeObjectiveProperties

private lemma lowerSemicontinuous_nodeRegFun {h : ℝ → EReal} (hlsc : LowerSemicontinuous h)
    {lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ} (S₀ S₁ : Finset (Fin n)) (i : Fin n) :
    LowerSemicontinuous (nodeRegFun h lam S₀ S₁ i) := by
  by_cases hi₀ : i ∈ S₀
  · rw [funext (nodeRegFun_of_mem_left h lam hi₀)]
    exact lsc_indicator_zero
  · by_cases hi₁ : i ∈ S₁
    · rw [funext (nodeRegFun_of_mem_right h lam hi₀ hi₁)]
      exact hlsc.add' continuous_const.lowerSemicontinuous
        fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot lam)) (.inr (EReal.coe_ne_top lam))
    · rw [funext (nodeRegFun_of_notMem h lam hi₀ hi₁)]
      exact lowerSemicontinuous_regFun hlsc hlam

private lemma isCoercive_nodeRegFun {h : ℝ → EReal} (hcoer : VariationalAnalysis.IsCoercive h)
    {lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ} (S₀ S₁ : Finset (Fin n)) (i : Fin n) :
    VariationalAnalysis.IsCoercive (nodeRegFun h lam S₀ S₁ i) := by
  by_cases hi₀ : i ∈ S₀
  · rw [funext (nodeRegFun_of_mem_left h lam hi₀)]
    exact isCoercive_indicator_zero
  · by_cases hi₁ : i ∈ S₁
    · refine isCoercive_of_le hcoer fun x ↦ ?_
      rw [nodeRegFun_of_mem_right h lam hi₀ hi₁ x]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.2 hlam)
    · refine isCoercive_of_le hcoer fun x ↦ ?_
      rw [nodeRegFun_of_notMem h lam hi₀ hi₁ x]
      exact le_regFun hlam x

/-- Under `DataFitAssumptions f` and `IsZeroMinimized h`, the node objective $F^\nu$ is a proper
potential on $\mathbb{R}^n$. -/
theorem nodeObjFun_isProperPotential {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (lam : ℝ) (S₀ S₁ : Finset (Fin n)) :
    VariationalAnalysis.IsProperPotential (nodeObjFun f A h lam S₀ S₁) := by
  rw [VariationalAnalysis.isProperPotential_iff]
  refine ⟨fun x ↦ ?_, 0, ?_⟩
  · rw [nodeObjFun_apply]
    exact EReal.add_ne_bot_iff.2 ⟨hf.ne_bot (A x),
      sum_ereal_ne_bot Finset.univ (fun i ↦ nodeRegFun h lam S₀ S₁ i (x i))
        fun i _ ↦ nodeRegFun_ne_bot hh lam S₀ S₁ i (x i)⟩
  · rw [nodeObjFun_apply, map_zero]
    refine EReal.add_ne_top hf.zero_ne_top ?_
    refine Finset.sum_induction (fun i : Fin n ↦ nodeRegFun h lam S₀ S₁ i 0) (· ≠ ⊤)
      (fun _ _ ha hb ↦ EReal.add_ne_top ha hb) (by simp) fun i _ ↦ ?_
    rw [nodeRegFun_apply]
    by_cases hi₀ : i ∈ S₀ <;> by_cases hi₁ : i ∈ S₁ <;> simp [hi₀, hi₁, hh.apply_zero]

/-- Under `DataFitAssumptions f`, `IsZeroMinimized h`, lower semicontinuity of $h$, and
$\lambda \ge 0$, the node objective $F^\nu$ is lower semicontinuous on $\mathbb{R}^n$. -/
theorem lowerSemicontinuous_nodeObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) {lam : ℝ} (hlam : 0 ≤ lam) (S₀ S₁ : Finset (Fin n)) :
    LowerSemicontinuous (nodeObjFun f A h lam S₀ S₁) := by
  rw [nodeObjFun_eq]
  have hfA : LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin n) ↦ f (A x)) :=
    hf.lowerSemicontinuous.comp A.continuous
  have hsum : LowerSemicontinuous
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, nodeRegFun h lam S₀ S₁ i (x i)) :=
    lsc_sum_of_ne_bot (E := EuclideanSpace ℝ (Fin n)) Finset.univ
      (fun i (x : EuclideanSpace ℝ (Fin n)) ↦ nodeRegFun h lam S₀ S₁ i (x i))
      (fun i _ ↦ (lowerSemicontinuous_nodeRegFun hlsc hlam S₀ S₁ i).comp
        (EuclideanSpace.proj i).continuous)
      (fun i _ x ↦ nodeRegFun_ne_bot hh lam S₀ S₁ i (x i))
  exact lsc_add_of_ne_bot hfA hsum (fun x ↦ hf.ne_bot (A x)) fun x ↦
    sum_ereal_ne_bot Finset.univ (fun i ↦ nodeRegFun h lam S₀ S₁ i (x i))
      fun i _ ↦ nodeRegFun_ne_bot hh lam S₀ S₁ i (x i)

/-- Under `DataFitAssumptions f`, `IsZeroMinimized h`, coercivity of $h$, and $\lambda \ge 0$, the
node objective $F^\nu$ is coercive on $\mathbb{R}^n$. -/
theorem isCoercive_nodeObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hcoer : VariationalAnalysis.IsCoercive h) {lam : ℝ} (hlam : 0 ≤ lam)
    (S₀ S₁ : Finset (Fin n)) :
    VariationalAnalysis.IsCoercive (nodeObjFun f A h lam S₀ S₁) := by
  rw [nodeObjFun_eq]
  exact isCoercive_add_sum_coords f A (nodeRegFun h lam S₀ S₁) hf.bddBelow
    (nodeRegFun_nonneg hh hlam S₀ S₁) (isCoercive_nodeRegFun hcoer hlam S₀ S₁)

/-- When $\mathcal{S}_0 \cup \mathcal{S}_1 = \{1, \dots, n\}$ and $h$ has convex epigraph, the
node objective $F^\nu$ has convex real epigraph. -/
theorem convex_epigraph_nodeObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) (lam : ℝ)
    {S₀ S₁ : Finset (Fin n)} (huniv : S₀ ∪ S₁ = Finset.univ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      nodeObjFun f A h lam S₀ S₁ p.1 ≤ (p.2 : EReal)} := by
  rw [nodeObjFun_eq]
  have hfA : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f (A p.1) ≤ (p.2 : EReal)} :=
    convex_epigraph_comp_linear hf.convex_epigraph A.toLinearMap
  have hcoord : ∀ i : Fin n, Convex ℝ
      {p : EuclideanSpace ℝ (Fin n) × ℝ | nodeRegFun h lam S₀ S₁ i (p.1 i) ≤ (p.2 : EReal)} :=
    fun i ↦ by
      have hi_mem : i ∈ S₀ ∪ S₁ := huniv ▸ Finset.mem_univ i
      have h1d : Convex ℝ {p : ℝ × ℝ | nodeRegFun h lam S₀ S₁ i p.1 ≤ (p.2 : EReal)} := by
        by_cases hi₀ : i ∈ S₀
        · have hset : {p : ℝ × ℝ | nodeRegFun h lam S₀ S₁ i p.1 ≤ (p.2 : EReal)} =
              {p : ℝ × ℝ | (if p.1 = 0 then (0 : EReal) else ⊤) ≤ (p.2 : EReal)} := by
            ext p
            simp [nodeRegFun_of_mem_left h lam hi₀ p.1]
          rw [hset]
          exact convex_epigraph_indicator_zero
        · have hi₁ : i ∈ S₁ := (Finset.mem_union.1 hi_mem).resolve_left hi₀
          have hset : {p : ℝ × ℝ | nodeRegFun h lam S₀ S₁ i p.1 ≤ (p.2 : EReal)} =
              {p : ℝ × ℝ | h p.1 + (lam : EReal) ≤ (p.2 : EReal)} := by
            ext p
            simp [nodeRegFun_of_mem_right h lam hi₀ hi₁ p.1]
          rw [hset]
          exact convex_epigraph_add_const hconv lam
      exact convex_epigraph_comp_linear h1d (EuclideanSpace.proj i).toLinearMap
  have hsum : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      (∑ i : Fin n, nodeRegFun h lam S₀ S₁ i (p.1 i)) ≤ (p.2 : EReal)} :=
    convex_epigraph_sum (E := EuclideanSpace ℝ (Fin n)) Finset.univ
      (fun i (x : EuclideanSpace ℝ (Fin n)) ↦ nodeRegFun h lam S₀ S₁ i (x i))
      (fun i _ ↦ hcoord i) (fun i _ x ↦ nodeRegFun_ne_bot hh lam S₀ S₁ i (x i))
  exact convex_epigraph_add hfA hsum (fun x ↦ hf.ne_bot (A x)) fun x ↦
    sum_ereal_ne_bot Finset.univ (fun i ↦ nodeRegFun h lam S₀ S₁ i (x i))
      fun i _ ↦ nodeRegFun_ne_bot hh lam S₀ S₁ i (x i)

/-- Combined structural properties of $F^\nu$: properness, lower semicontinuity, coercivity, and
convexity when $\mathcal{S}_0 \cup \mathcal{S}_1 = \{1, \dots, n\}$. -/
theorem nodeObjFun_properties {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hcoer : VariationalAnalysis.IsCoercive h) {lam : ℝ} (hlam : 0 ≤ lam)
    (S₀ S₁ : Finset (Fin n)) :
    VariationalAnalysis.IsProperPotential (nodeObjFun f A h lam S₀ S₁) ∧
      LowerSemicontinuous (nodeObjFun f A h lam S₀ S₁) ∧
      VariationalAnalysis.IsCoercive (nodeObjFun f A h lam S₀ S₁) ∧
      (S₀ ∪ S₁ = Finset.univ →
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
          nodeObjFun f A h lam S₀ S₁ p.1 ≤ (p.2 : EReal)}) :=
  ⟨nodeObjFun_isProperPotential f A hf hh lam S₀ S₁,
   lowerSemicontinuous_nodeObjFun f A hf hh hlsc hlam S₀ S₁,
   isCoercive_nodeObjFun f A hf hh hcoer hlam S₀ S₁,
   fun huniv ↦ convex_epigraph_nodeObjFun f A hf hh hconv lam huniv⟩

/-- Existence of a global minimizer on $\mathbb{R}^n$ for the node objective $F^\nu$. -/
theorem exists_isMinOn_nodeObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hcoer : VariationalAnalysis.IsCoercive h)
    {lam : ℝ} (hlam : 0 ≤ lam) (S₀ S₁ : Finset (Fin n)) :
    ∃ xmin : EuclideanSpace ℝ (Fin n), IsMinOn (nodeObjFun f A h lam S₀ S₁) Set.univ xmin :=
  PaperLib.VariationalAnalysis.exists_isMinOn_of_isCoercive_lsc
    (nodeObjFun_isProperPotential f A hf hh lam S₀ S₁)
    (lowerSemicontinuous_nodeObjFun f A hf hh hlsc hlam S₀ S₁)
    (isCoercive_nodeObjFun f A hf hh hcoer hlam S₀ S₁)

/-- Existence of a global minimizer on $\mathbb{R}^n$ for the unconstrained $\ell_0$-penalized
problem. -/
theorem exists_isMinOn_globalObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hcoer : VariationalAnalysis.IsCoercive h)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ xmin : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun x ↦ f (A x) + ∑ i : Fin n, regFun h lam (x i)) Set.univ xmin := by
  obtain ⟨xmin, hxmin⟩ := exists_isMinOn_nodeObjFun f A hf hh hlsc hcoer hlam ∅ ∅
  exact ⟨xmin, fun x hx ↦ by simpa only [nodeObjFun_empty_empty] using hxmin hx⟩

/-- At the root node $(\emptyset, \emptyset)$, the global infimum $p^\star$ is attained by a
global minimizer on $\mathbb{R}^n$. -/
theorem nodeInf_empty_empty_eq_min {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hcoer : VariationalAnalysis.IsCoercive h)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ xmin : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun x ↦ f (A x) + ∑ i : Fin n, regFun h lam (x i)) Set.univ xmin ∧
      nodeInf f A h lam ∅ ∅ = f (A xmin) + ∑ i : Fin n, regFun h lam (xmin i) := by
  obtain ⟨xmin, hxmin⟩ := exists_isMinOn_globalObjFun f A hf hh hlsc hcoer hlam
  exact ⟨xmin, hxmin, le_antisymm (nodeInf_le f A h lam ∅ ∅ (by simp))
    (le_nodeInf f A h lam ∅ ∅ fun x _ ↦ hxmin (Set.mem_univ x))⟩

end NodeObjectiveProperties

/-! ### Node objective comparison and problem equivalence -/

section NodeEquivalence

/-- Monotonicity of node objectives under node refinement: if $\mathcal{S}_0 \subseteq
\mathcal{S}_0'$ and $\mathcal{S}_1 \subseteq \mathcal{S}_1'$ with
$\mathcal{S}_0' \cap \mathcal{S}_1' = \emptyset$, then $F^\nu(x) \le F^{\nu'}(x)$ for all
$x \in \mathbb{R}^n$. -/
theorem nodeObjFun_le_of_subset {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hh : IsZeroMinimized h) {lam : ℝ} (hlam : 0 ≤ lam)
    {S₀ S₁ S₀' S₁' : Finset (Fin n)} (hdisj' : Disjoint S₀' S₁')
    (hsub₀ : S₀ ⊆ S₀') (hsub₁ : S₁ ⊆ S₁') (x : EuclideanSpace ℝ (Fin n)) :
    nodeObjFun f A h lam S₀ S₁ x ≤ nodeObjFun f A h lam S₀' S₁' x := by
  rw [nodeObjFun_apply, nodeObjFun_apply]
  exact add_le_add_right
    (Finset.sum_le_sum fun i _ ↦ nodeRegFun_le_of_subset hh hlam hdisj' hsub₀ hsub₁ i (x i))
    (f (A x))

private lemma nodeObjFun_eq_of_zero_ne {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (lam : ℝ)
    {S₀ S₁ S₀' S₁' : Finset (Fin n)} (hdisj' : Disjoint S₀' S₁')
    (hsub₀ : S₀ ⊆ S₀') (hsub₁ : S₁ ⊆ S₁') {x : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ∀ i ∈ S₀', x i = 0) (hx_ne : ∀ i ∈ S₁' \ S₁, x i ≠ 0) :
    nodeObjFun f A h lam S₀ S₁ x = nodeObjFun f A h lam S₀' S₁' x := by
  rw [nodeObjFun_apply, nodeObjFun_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi₀ : i ∈ S₀
  · rw [nodeRegFun_of_mem_left h lam hi₀ (x i), nodeRegFun_of_mem_left h lam (hsub₀ hi₀) (x i)]
  · by_cases hi₁ : i ∈ S₁
    · rw [nodeRegFun_of_mem_right h lam hi₀ hi₁ (x i),
        nodeRegFun_of_mem_right h lam (Finset.disjoint_right.1 hdisj' (hsub₁ hi₁))
          (hsub₁ hi₁) (x i)]
    · rw [nodeRegFun_of_notMem h lam hi₀ hi₁ (x i)]
      by_cases hi₀' : i ∈ S₀'
      · rw [nodeRegFun_of_mem_left h lam hi₀' (x i), hx₀ i hi₀']
        simp [hh.apply_zero]
      · by_cases hi₁' : i ∈ S₁'
        · rw [nodeRegFun_of_mem_right h lam hi₀' hi₁' (x i),
            regFun_of_ne_zero h lam (hx_ne i (Finset.mem_sdiff.2 ⟨hi₁', hi₁⟩)), add_comm]
        · rw [nodeRegFun_of_notMem h lam hi₀' hi₁' (x i)]

/-- Equality of node objectives $F^\nu(x) = F^{\nu'}(x)$ for every point $x \in \mathcal{X}^{\nu'}$
in the refined feasible region. -/
theorem nodeObjFun_eq_of_mem_nodeRegion {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (lam : ℝ)
    {S₀ S₁ S₀' S₁' : Finset (Fin n)} (hdisj' : Disjoint S₀' S₁')
    (hsub₀ : S₀ ⊆ S₀') (hsub₁ : S₁ ⊆ S₁')
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nodeRegion S₀' S₁') :
    nodeObjFun f A h lam S₀ S₁ x = nodeObjFun f A h lam S₀' S₁' x := by
  rw [mem_nodeRegion_iff] at hx
  exact nodeObjFun_eq_of_zero_ne f A hh lam hdisj' hsub₀ hsub₁ hx.1
    fun i hi ↦ hx.2 i (Finset.sdiff_subset hi)

/-- Equality of node objectives $F^\nu(x) = F^{\nu'}(x)$ for every point
$x \in \mathrm{cl}(\mathcal{X}^{\nu'})$ satisfying $x_i \ne 0$ on
$\mathcal{S}_1' \setminus \mathcal{S}_1$. -/
theorem nodeObjFun_eq_of_mem_closure_nodeRegion {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hh : IsZeroMinimized h) (lam : ℝ)
    {S₀ S₁ S₀' S₁' : Finset (Fin n)} (hdisj' : Disjoint S₀' S₁')
    (hsub₀ : S₀ ⊆ S₀') (hsub₁ : S₁ ⊆ S₁')
    {x : EuclideanSpace ℝ (Fin n)} (hx_cl : x ∈ closure (nodeRegion S₀' S₁'))
    (hx_ne : ∀ i ∈ S₁' \ S₁, x i ≠ 0) :
    nodeObjFun f A h lam S₀ S₁ x = nodeObjFun f A h lam S₀' S₁' x := by
  rw [closure_nodeRegion_eq hdisj', Set.mem_ofPred_eq] at hx_cl
  exact nodeObjFun_eq_of_zero_ne f A hh lam hdisj' hsub₀ hsub₁ hx_cl hx_ne

private lemma coord_nodeRegFun_ne_top {m n : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) {S₀ S₁ : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : nodeObjFun f A h lam S₀ S₁ x ≠ ⊤) (i : Fin n) :
    nodeRegFun h lam S₀ S₁ i (x i) ≠ ⊤ := fun htop ↦ hx <| by
  have hsum : (∑ j : Fin n, nodeRegFun h lam S₀ S₁ j (x j)) = ⊤ :=
    top_le_iff.1 (htop ▸ single_le_sum_ereal Finset.univ _
      (fun j _ ↦ nodeRegFun_nonneg hh hlam S₀ S₁ j (x j)) (Finset.mem_univ i))
  rw [nodeObjFun_apply, hsum, EReal.add_top_of_ne_bot (hf.ne_bot (A x))]

/-- Equivalence between the constrained node problem `nodeInf` over $\mathcal{X}^\nu$ and the
unconstrained minimization of the extended-real node objective $F^\nu$ over $\mathbb{R}^n$:
$p^\nu = \min_{x \in \mathbb{R}^n} F^\nu(x)$. -/
theorem nodeInf_eq_min_nodeObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hcoer : VariationalAnalysis.IsCoercive h) {lam : ℝ} (hlam : 0 ≤ lam)
    {S₀ S₁ : Finset (Fin n)} (hdisj : Disjoint S₀ S₁) :
    ∃ xmin : EuclideanSpace ℝ (Fin n),
      IsMinOn (nodeObjFun f A h lam S₀ S₁) Set.univ xmin ∧
      nodeInf f A h lam S₀ S₁ = nodeObjFun f A h lam S₀ S₁ xmin := by
  classical
  obtain ⟨xmin, hxmin⟩ := exists_isMinOn_nodeObjFun f A hf hh hlsc hcoer hlam S₀ S₁
  refine ⟨xmin, hxmin, le_antisymm ?_ ?_⟩
  · have hprop := nodeObjFun_isProperPotential f A hf hh lam S₀ S₁
    have hxmin_ne_top : nodeObjFun f A h lam S₀ S₁ xmin ≠ ⊤ :=
      ne_top_of_le_ne_top hprop.exists_ne_top.choose_spec
        (hxmin (Set.mem_univ hprop.exists_ne_top.choose))
    have hxmin_ne_bot : nodeObjFun f A h lam S₀ S₁ xmin ≠ ⊥ := hprop.ne_bot xmin
    have hf_xmin_ne_top : f (A xmin) ≠ ⊤ := fun htop ↦ hxmin_ne_top <| by
      rw [nodeObjFun_apply, htop,
        EReal.top_add_of_ne_bot (sum_ereal_ne_bot Finset.univ
          (fun i ↦ nodeRegFun h lam S₀ S₁ i (xmin i))
          fun i _ ↦ nodeRegFun_ne_bot hh lam S₀ S₁ i (xmin i))]
    have hxmin_S₀ : ∀ i ∈ S₀, xmin i = 0 := fun i hi ↦ by
      by_contra hne
      exact coord_nodeRegFun_ne_top hf hh hlam hxmin_ne_top i
        (nodeRegFun_of_mem_left_ne_zero h lam hi hne)
    let S₀' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ xmin i = 0) \ S₁
    let S₁' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ xmin i ≠ 0) ∪ S₁
    have hdisj' : Disjoint S₀' S₁' := by
      rw [Finset.disjoint_left]
      intro i hi₀' hi₁'
      simp only [S₀', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀'
      simp only [S₁', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁'
      exact hi₁'.elim (fun hne ↦ hne hi₀'.1) hi₀'.2
    have hsub₀ : S₀ ⊆ S₀' := fun i hi ↦
      Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ i, hxmin_S₀ i hi⟩,
        Finset.disjoint_left.1 hdisj hi⟩
    have hsub₁ : S₁ ⊆ S₁' := Finset.subset_union_right
    have hxmin_cl : xmin ∈ closure (nodeRegion S₀' S₁') := by
      rw [closure_nodeRegion_eq hdisj']
      exact fun i hi ↦ (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi).1).2
    have hxmin_ne : ∀ i ∈ S₁' \ S₁, xmin i ≠ 0 := fun i hi ↦
      (Finset.mem_filter.1 ((Finset.mem_union.1 (Finset.mem_sdiff.1 hi).1).resolve_right
        (Finset.mem_sdiff.1 hi).2)).2
    have heq_obj : nodeObjFun f A h lam S₀ S₁ xmin = nodeObjFun f A h lam S₀' S₁' xmin :=
      nodeObjFun_eq_of_mem_closure_nodeRegion f A hh lam hdisj' hsub₀ hsub₁ hxmin_cl hxmin_ne
    have hobj'_ne_top : nodeObjFun f A h lam S₀' S₁' xmin ≠ ⊤ := heq_obj ▸ hxmin_ne_top
    refine (nodeInf_le_of_subset f A h lam hsub₀ hsub₁).trans ?_
    rw [heq_obj]
    obtain ⟨y₀, hy₀_pos, hy₀_top⟩ := hh.exists_pos_ne_top
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.1 isOpen_interior 0 hf.zero_mem_interior_dom
    let w : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S₁' ∧ xmin i = 0 then y₀ else 0)
    set c : ℝ := min 1 (r / (2 * (‖A w‖ + 1)))
    have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
    have hcw_mem : c • A w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le]
      have h2 : c * ‖A w‖ ≤ (r / (2 * (‖A w‖ + 1))) * ‖A w‖ :=
        mul_le_mul_of_nonneg_right (min_le_right 1 _) (norm_nonneg (A w))
      have h3 : (r / (2 * (‖A w‖ + 1))) * ‖A w‖ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (A w)]
      exact h2.trans_lt h3
    have hcw_ne_top : f (c • A w) ≠ ⊤ := interior_subset (hr_ball hcw_mem)
    have h0_top : h 0 ≠ ⊤ := by simp [hh.apply_zero]
    have hcy₀_ne_top : h (c * y₀) ≠ ⊤ := by
      have hcomb := TauCeti.le_coe_of_convex_epigraph hconv h0_top hy₀_top
        (sub_nonneg.2 (min_le_left 1 _)) hc_pos.le (sub_add_cancel 1 c)
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hcomb
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
    let C_coord : Fin n → ℝ := fun i ↦
      if i ∈ S₀' then 0
      else if xmin i = 0 then (h (c * y₀)).toReal + lam
      else (h 0).toReal + lam
    have hC_coord_all : ∀ (i : Fin n) {ε : ℝ}, 0 < ε → ε < 1 →
        nodeRegFun h lam S₀' S₁' i (((1 - ε) • xmin + (ε * c) • w) i) ≤
          (((1 - ε) * (nodeRegFun h lam S₀' S₁' i (xmin i)).toReal +
            ε * C_coord i : ℝ) : EReal) := by
      intro i ε hε0 hε1
      by_cases hi₀' : i ∈ S₀'
      · have hC0 : C_coord i = 0 := by simp [C_coord, hi₀']
        have hxi0 : xmin i = 0 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi₀').1).2
        have hwi0 : w i = 0 := by simp [w, Finset.disjoint_left.1 hdisj' hi₀']
        have hzi0 : ((1 - ε) • xmin + (ε * c) • w) i = 0 := by
          simp [PiLp.add_apply, PiLp.smul_apply, hxi0, hwi0]
        rw [hzi0, nodeRegFun_of_mem_left_zero h lam hi₀', hxi0,
          nodeRegFun_of_mem_left_zero h lam hi₀', hC0]
        simp
      · have hi₁' : i ∈ S₁' := by
          by_cases hi₁ : i ∈ S₁
          · exact Finset.mem_union_right _ hi₁
          · by_cases hxi0 : xmin i = 0
            · exact absurd (Finset.mem_sdiff.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ i, hxi0⟩, hi₁⟩) hi₀'
            · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hxi0⟩)
        have hxi_top : h (xmin i) ≠ ⊤ := fun htop ↦ by
          have hgi := coord_nodeRegFun_ne_top hf hh hlam hobj'_ne_top i
          rw [nodeRegFun_of_mem_right h lam hi₀' hi₁' (xmin i), htop,
            EReal.top_add_of_ne_bot (EReal.coe_ne_bot lam)] at hgi
          exact hgi rfl
        have hgi_coe : nodeRegFun h lam S₀' S₁' i (xmin i) =
            (((h (xmin i)).toReal + lam : ℝ) : EReal) := by
          rw [nodeRegFun_of_mem_right h lam hi₀' hi₁' (xmin i), EReal.coe_add,
            EReal.coe_toReal hxi_top (hh.ne_bot (xmin i))]
        have hgi_val :
            (nodeRegFun h lam S₀' S₁' i (xmin i)).toReal = (h (xmin i)).toReal + lam := by
          rw [hgi_coe, EReal.toReal_coe]
        by_cases hxi0 : xmin i = 0
        · have hCi : C_coord i = (h (c * y₀)).toReal + lam := by simp [C_coord, hi₀', hxi0]
          have hwi : w i = y₀ := by simp [w, hi₁', hxi0]
          have hzi_eq : ((1 - ε) • xmin + (ε * c) • w) i =
              (1 - ε) • (0 : ℝ) + ε • (c * y₀) := by
            simp [PiLp.add_apply, PiLp.smul_apply, hxi0, hwi, smul_eq_mul]
            ring
          have hconv_h := TauCeti.le_coe_of_convex_epigraph hconv h0_top hcy₀_ne_top
            (sub_nonneg.2 hε1.le) hε0.le (sub_add_cancel 1 ε)
          rw [← hzi_eq] at hconv_h
          rw [nodeRegFun_of_mem_right h lam hi₀' hi₁', hgi_val, hCi, hxi0]
          refine (add_le_add hconv_h (le_rfl : (lam : EReal) ≤ (lam : EReal))).trans ?_
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          ring_nf
          rfl
        · have hCi : C_coord i = (h 0).toReal + lam := by simp [C_coord, hi₀', hxi0]
          have hwi : w i = 0 := by simp [w, hxi0]
          have hzi_eq : ((1 - ε) • xmin + (ε * c) • w) i =
              (1 - ε) • xmin i + ε • (0 : ℝ) := by
            simp [PiLp.add_apply, PiLp.smul_apply, hwi, smul_eq_mul]
          have hconv_h := TauCeti.le_coe_of_convex_epigraph hconv hxi_top h0_top
            (sub_nonneg.2 hε1.le) hε0.le (sub_add_cancel 1 ε)
          rw [← hzi_eq] at hconv_h
          rw [nodeRegFun_of_mem_right h lam hi₀' hi₁', hgi_val, hCi]
          refine (add_le_add hconv_h (le_rfl : (lam : EReal) ≤ (lam : EReal))).trans ?_
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          ring_nf
          rfl
    set M₀ : ℝ := (nodeObjFun f A h lam S₀' S₁' xmin).toReal
    set C₀ : ℝ := (f (c • A w)).toReal + ∑ i : Fin n, C_coord i
    have hM₀_eq : nodeObjFun f A h lam S₀' S₁' xmin = (M₀ : EReal) :=
      (EReal.coe_toReal hobj'_ne_top (heq_obj ▸ hxmin_ne_bot)).symm
    have hM₀_sum : M₀ = (f (A xmin)).toReal +
        ∑ i : Fin n, (nodeRegFun h lam S₀' S₁' i (xmin i)).toReal := by
      have hsum_coe : (∑ i : Fin n, nodeRegFun h lam S₀' S₁' i (xmin i)) =
          ((∑ i : Fin n, (nodeRegFun h lam S₀' S₁' i (xmin i)).toReal : ℝ) : EReal) :=
        (Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal
          (coord_nodeRegFun_ne_top hf hh hlam hobj'_ne_top i)
          (nodeRegFun_ne_bot hh lam S₀' S₁' i (xmin i))).symm).trans (sum_ereal_coe _ _)
      have hf_coe : f (A xmin) = ((f (A xmin)).toReal : EReal) :=
        (EReal.coe_toReal hf_xmin_ne_top (hf.ne_bot (A xmin))).symm
      rw [← EReal.coe_eq_coe_iff, ← hM₀_eq, nodeObjFun_apply]
      conv_lhs => rw [hf_coe, hsum_coe, ← EReal.coe_add]
    have hinf_eps : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        nodeInf f A h lam S₀' S₁' ≤ (((1 - ε) * M₀ + ε * C₀ : ℝ) : EReal) := by
      intro ε hε0 hε1
      let z : EuclideanSpace ℝ (Fin n) := (1 - ε) • xmin + (ε * c) • w
      have hz_mem : z ∈ nodeRegion S₀' S₁' := by
        rw [mem_nodeRegion_iff]
        refine ⟨fun i hi₀' ↦ ?_, fun i hi₁' ↦ ?_⟩
        · have hxi0 : xmin i = 0 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi₀').1).2
          have hwi0 : w i = 0 := by simp [w, Finset.disjoint_left.1 hdisj' hi₀']
          simp [z, PiLp.add_apply, PiLp.smul_apply, hxi0, hwi0]
        · by_cases hxi0 : xmin i = 0
          · have hwi : w i = y₀ := by simp [w, hi₁', hxi0]
            have hzi : z i = (ε * c) * y₀ := by
              simp [z, PiLp.add_apply, PiLp.smul_apply, hxi0, hwi, smul_eq_mul]
            rw [hzi]
            exact mul_ne_zero (mul_ne_zero hε0.ne' hc_pos.ne') hy₀_pos.ne'
          · have hwi : w i = 0 := by simp [w, hxi0]
            have hzi : z i = (1 - ε) * xmin i := by
              simp [z, PiLp.add_apply, PiLp.smul_apply, hwi, smul_eq_mul]
            rw [hzi]
            exact mul_ne_zero (sub_pos.2 hε1).ne' hxi0
      have hle_obj : nodeInf f A h lam S₀' S₁' ≤ nodeObjFun f A h lam S₀' S₁' z := by
        refine (nodeInf_le f A h lam S₀' S₁' hz_mem).trans_eq ?_
        rw [← nodeObjFun_empty_empty]
        exact nodeObjFun_eq_of_mem_nodeRegion f A hh lam hdisj'
          (Finset.empty_subset S₀') (Finset.empty_subset S₁') hz_mem
      have hf_z : f (A z) ≤
          (((1 - ε) * (f (A xmin)).toReal + ε * (f (c • A w)).toReal : ℝ) : EReal) := by
        have hAz : A z = (1 - ε) • A xmin + ε • (c • A w) := by
          simp only [z, map_add, map_smul, smul_smul]
        rw [hAz]
        exact TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph hf_xmin_ne_top hcw_ne_top
          (sub_nonneg.2 hε1.le) hε0.le (sub_add_cancel 1 ε)
      have hsum_z : (∑ i : Fin n, nodeRegFun h lam S₀' S₁' i (z i)) ≤
          (((1 - ε) * (∑ i : Fin n, (nodeRegFun h lam S₀' S₁' i (xmin i)).toReal) +
            ε * (∑ i : Fin n, C_coord i) : ℝ) : EReal) := by
        refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hC_coord_all i hε0 hε1).trans_eq ?_
        rw [sum_ereal_coe]
        congr 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      refine hle_obj.trans ?_
      rw [nodeObjFun_apply]
      refine (add_le_add hf_z hsum_z).trans ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, hM₀_sum]
      dsimp only [C₀]
      ring_nf
      rfl
    rw [hM₀_eq]
    by_contra hnot
    rw [not_le] at hnot
    obtain ⟨δ, hδ_pos, hlt_inf⟩ : ∃ δ : ℝ, 0 < δ ∧
        ((M₀ + δ : ℝ) : EReal) < nodeInf f A h lam S₀' S₁' := by
      rcases eq_or_ne (nodeInf f A h lam S₀' S₁') ⊤ with htop | hne_top
      · exact ⟨1, zero_lt_one, htop ▸ EReal.coe_lt_top _⟩
      · have hne_bot : nodeInf f A h lam S₀' S₁' ≠ ⊥ := fun hbot ↦
          not_lt_of_gt (EReal.bot_lt_coe M₀) (hbot ▸ hnot)
        set V : ℝ := (nodeInf f A h lam S₀' S₁').toReal
        have hV_eq : nodeInf f A h lam S₀' S₁' = (V : EReal) :=
          (EReal.coe_toReal hne_top hne_bot).symm
        rw [hV_eq, EReal.coe_lt_coe_iff] at hnot
        refine ⟨(V - M₀) / 2, by linarith, ?_⟩
        rw [hV_eq, EReal.coe_lt_coe_iff]
        linarith
    set ε : ℝ := min (1 / 2) (δ / (2 * (|C₀ - M₀| + 1)))
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1 : (1 - ε) * M₀ + ε * C₀ < M₀ + δ := by
      have hmul1 : ε * (C₀ - M₀) ≤ ε * |C₀ - M₀| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
      have hmul2 : ε * |C₀ - M₀| ≤ (δ / (2 * (|C₀ - M₀| + 1))) * |C₀ - M₀| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      have hmul3 : (δ / (2 * (|C₀ - M₀| + 1))) * |C₀ - M₀| ≤ δ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg (C₀ - M₀)]
      linarith
    exact not_le_of_gt (hlt_inf.trans' (EReal.coe_lt_coe_iff.2 h1)) (hinf_eps hε0 hε1)
  · refine le_nodeInf f A h lam S₀ S₁ fun x hx ↦ ?_
    have heq : nodeObjFun f A h lam ∅ ∅ x = nodeObjFun f A h lam S₀ S₁ x :=
      nodeObjFun_eq_of_mem_nodeRegion f A hh lam hdisj
        (Finset.empty_subset S₀) (Finset.empty_subset S₁) hx
    rw [← nodeObjFun_empty_empty, heq]
    exact hxmin (Set.mem_univ x)

/-- Infimum formulation of node problem equivalence: the optimal value $p^\nu$ over
$\mathcal{X}^\nu$ equals the unconstrained global infimum $\inf_{x \in \mathbb{R}^n} F^\nu(x)$. -/
theorem nodeInf_eq_iInf_nodeObjFun {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h : ℝ → EReal} (hf : DataFitAssumptions f) (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hcoer : VariationalAnalysis.IsCoercive h) {lam : ℝ} (hlam : 0 ≤ lam)
    {S₀ S₁ : Finset (Fin n)} (hdisj : Disjoint S₀ S₁) :
    nodeInf f A h lam S₀ S₁ = ⨅ x : EuclideanSpace ℝ (Fin n), nodeObjFun f A h lam S₀ S₁ x := by
  obtain ⟨xmin, hxmin, heq⟩ :=
    nodeInf_eq_min_nodeObjFun f A hf hh hlsc hconv hcoer hlam hdisj
  rw [heq]
  exact le_antisymm (le_iInf fun x ↦ hxmin (Set.mem_univ x))
    (iInf_le (nodeObjFun f A h lam S₀ S₁) xmin)

end NodeEquivalence

end Papers.arxiv_2506_03974
