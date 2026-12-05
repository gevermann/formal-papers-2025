module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Puchert, Marcel Schmidt, "Nonlinear
   resistance forms", arXiv:2507.03426v1, https://arxiv.org/abs/2507.03426. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03426.ResistanceDefs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Finite-Subset Moreau--Yosida Approximants and Normal-Contraction Reductions

Formalization of Sections 3.3 and 4.2 of *Nonlinear resistance forms* by Simon Puchert and
Marcel Schmidt (`arXiv:2507.03426v1`), under standard Lean axioms: finite-subset Moreau--Yosida
approximants $\mathcal{E}_p^{(\alpha, K)}$ (`approxForm_isGroundedConvex`,
`continuous_approxForm`, `approxForm_even`, `approxForm_isPosHomogeneous`), pointwise lower
semicontinuity characterizations (`lowerSemicontinuous_iff_iSup_approxForm`,
`lowerSemicontinuous_iff_iSup_finite`), contraction compatibility
(`operatesOn_approxForm_of_operatesOn`, `operatesOn_iff_forall_operatesOn_approxForm`, plus the
Lemma 4.8 counterexample `lemma4_8_printed_counterexample`), nonlinear Beurling--Deny reductions
(`operatesOn_all_iff_*`), Kigami's quadratic criterion
(`operatesOn_iff_truncOne_le_of_parallelogram`), and Dirichlet boundary restrictions
(`isNonlinearResistanceForm_dirichletRestriction`).

Erratum: in `arXiv:2507.03426v1`, Lemma 4.8 (`\label{lemma:reduction to continuous case}`,
line 1639) prints `"Assume that C is lower semicontinuous"` in place of `"Assume that \mathcal{E}
is lower semicontinuous"`; `(ii) \Rightarrow (i)` fails without `LowerSemicontinuous ℰ`
(`lemma4_8_printed_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_03426

open Filter Set Topology
open scoped ENNReal NNReal

universe u

/-! ### 1. Basic Properties of Finite-Subset Moreau--Yosida Approximants -/

section ApproxFormBasic

private lemma le_add_iInf_two {ι : Type*} {L : ℝ≥0∞} {A B : ι → ℝ≥0∞}
    (h : ∀ i j : ι, L ≤ A i + B j) : L ≤ (⨅ i, A i) + (⨅ j, B j) := by
  rw [← tsub_le_iff_right, le_iInf_iff]; intro i
  rw [tsub_le_iff_right, add_comm, ← tsub_le_iff_right, le_iInf_iff]; intro j
  rw [tsub_le_iff_right, add_comm]; exact h i j

private lemma ofReal_mul_iInf {ι : Type*} [Nonempty ι] {c : ℝ} (F : ι → ℝ≥0∞) :
    ENNReal.ofReal c * (⨅ i, F i) = ⨅ i, ENNReal.ofReal c * F i :=
  ENNReal.mul_iInf fun h ↦ absurd h ENNReal.ofReal_ne_top

private lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  exact (Real.rpow_le_rpow (abs_nonneg _) htri (zero_le_one.trans hp)).trans
    ((convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (abs_nonneg y)) ha hb hab)

private lemma penalty_nonneg {X : Type*} {α p : ℝ} (hα : 0 ≤ α) (K : Finset X) (u v : X → ℝ) :
    0 ≤ α * ∑ x ∈ K, |u x - v x| ^ p :=
  mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

private lemma isGroundedConvex_of_pos_combo {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : V → ℝ≥0∞} (h0 : ρ 0 = 0) (hpos : ∀ ⦃x y : V⦄ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
      ρ (a • x + b • y) ≤ ENNReal.ofReal a * ρ x + ENNReal.ofReal b * ρ y) :
    Convex.IsGroundedConvex ρ := by
  rw [Convex.isGroundedConvex_iff]; refine ⟨h0, fun x y a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | hapos
  · rw [show b = 1 by linarith]; simp
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · rw [show a = 1 by linarith]; simp
    · exact hpos hapos hbpos hab

private lemma extendFromFinset_ops {X : Type*} (K : Finset X) :
    extendFromFinset K 0 = 0 ∧
      (∀ u v : K → ℝ, extendFromFinset K (u + v) = extendFromFinset K u + extendFromFinset K v) ∧
      (∀ u v : K → ℝ, extendFromFinset K (u - v) = extendFromFinset K u - extendFromFinset K v) ∧
      (∀ (c : ℝ) (u : K → ℝ), extendFromFinset K (c • u) = c • extendFromFinset K u) ∧
      (∀ {φ : ℝ → ℝ}, φ 0 = 0 →
        ∀ u : K → ℝ, extendFromFinset K (φ ∘ u) = φ ∘ extendFromFinset K u) :=
  ⟨by ext x; by_cases hx : x ∈ K <;> simp [hx],
   fun _ _ ↦ by ext x; by_cases hx : x ∈ K <;> simp [hx],
   fun _ _ ↦ by ext x; by_cases hx : x ∈ K <;> simp [hx],
   fun _ _ ↦ by ext x; by_cases hx : x ∈ K <;> simp [hx],
   fun hφ _ ↦ by ext x; by_cases hx : x ∈ K <;> simp [hx, hφ]⟩

/-- For $1 \le p$, every finite-subset Moreau--Yosida approximant $\mathcal{E}_p^{(\alpha, K)}$
is bounded above by $\mathcal{E}$. -/
theorem approxForm_le {X : Type*} {p : ℝ} (hp : 1 ≤ p) (α : ℝ) (K : Finset X)
    (ℰ : (X → ℝ) → ℝ≥0∞) (f : X → ℝ) : approxForm p α K ℰ f ≤ ℰ f := by
  rw [approxForm_apply]
  exact (iInf_le _ f).trans_eq (by simp [Real.zero_rpow (zero_lt_one.trans_le hp).ne'])

/-- If $\mathcal{E}$ is grounded convex and $1 \le p$, then $\mathcal{E}_p^{(\alpha, K)}(0) = 0$. -/
theorem approxForm_zero {X : Type*} {p : ℝ} (hp : 1 ≤ p) (α : ℝ) (K : Finset X)
    {ℰ : (X → ℝ) → ℝ≥0∞} (hℰ : Convex.IsGroundedConvex ℰ) : approxForm p α K ℰ 0 = 0 :=
  nonpos_iff_eq_zero.mp ((approxForm_le hp α K ℰ 0).trans_eq hℰ.map_zero)

/-- Every finite-subset Moreau--Yosida approximant of a grounded convex functional is finite
everywhere on $X \to \mathbb{R}$. -/
theorem approxForm_lt_top {X : Type*} (p α : ℝ) (K : Finset X) {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (f : X → ℝ) : approxForm p α K ℰ f < ⊤ := by
  rw [approxForm_apply]
  exact (iInf_le _ 0).trans_lt (by rw [hℰ.map_zero, zero_add]; exact ENNReal.ofReal_lt_top)

/-- Monotonicity of $\mathcal{E}_p^{(\alpha, K)}$ in the penalty parameter $\alpha \ge 0$ and the
finite set $K \subseteq L$. -/
theorem approxForm_mono {X : Type*} (p : ℝ) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    {K L : Finset X} (hKL : K ⊆ L) (ℰ : (X → ℝ) → ℝ≥0∞) (f : X → ℝ) :
    approxForm p α K ℰ f ≤ approxForm p β L ℰ f := by
  rw [approxForm_apply, approxForm_apply]
  refine iInf_mono fun g ↦ add_le_add_right (ENNReal.ofReal_le_ofReal ?_) (ℰ g)
  have hnn : ∀ x : X, 0 ≤ |f x - g x| ^ p := fun x ↦ Real.rpow_nonneg (abs_nonneg _) p
  exact mul_le_mul hαβ (Finset.sum_le_sum_of_subset_of_nonneg hKL fun x _ _ ↦ hnn x)
    (Finset.sum_nonneg fun _ _ ↦ hnn _) (hα.trans hαβ)

/-- The value $\mathcal{E}_p^{(\alpha, K)}(f)$ depends only on the restriction $f|_K$. -/
theorem approxForm_congr_on_finset {X : Type*} (p α : ℝ) (K : Finset X) (ℰ : (X → ℝ) → ℝ≥0∞)
    {f₁ f₂ : X → ℝ} (h : ∀ x ∈ K, f₁ x = f₂ x) :
    approxForm p α K ℰ f₁ = approxForm p α K ℰ f₂ := by
  rw [approxForm_apply, approxForm_apply]
  exact iInf_congr fun g ↦ congrArg (ℰ g + ·) (congrArg ENNReal.ofReal (congrArg (α * ·)
    (Finset.sum_congr rfl fun x hx ↦ by rw [h x hx])))

/-- Evaluating $\mathcal{E}_p^{(\alpha, K)}$ on the zero-extension of $f|_K$ recovers
$\mathcal{E}_p^{(\alpha, K)}(f)$. -/
theorem approxForm_extendFromFinset_restrict {X : Type*} (p α : ℝ) (K : Finset X)
    (ℰ : (X → ℝ) → ℝ≥0∞) (f : X → ℝ) :
    approxForm p α K ℰ (extendFromFinset K (fun x : K ↦ f x.1)) = approxForm p α K ℰ f :=
  approxForm_congr_on_finset p α K ℰ fun _ hx ↦ extendFromFinset_of_mem K _ hx

/-- For $1 \le p$ and $\alpha \ge 0$, the finite-subset Moreau--Yosida approximant
$\mathcal{E}_p^{(\alpha, K)}$ of a grounded convex functional is grounded convex. -/
theorem approxForm_isGroundedConvex {X : Type*} {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α)
    (K : Finset X) {ℰ : (X → ℝ) → ℝ≥0∞} (hℰ : Convex.IsGroundedConvex ℰ) :
    Convex.IsGroundedConvex (approxForm p α K ℰ) := by
  refine isGroundedConvex_of_pos_combo (approxForm_zero hp α K hℰ) fun f₁ f₂ a b ha hb hab ↦ ?_
  rw [approxForm_apply (f := f₁), approxForm_apply (f := f₂), ofReal_mul_iInf, ofReal_mul_iInf]
  refine le_add_iInf_two fun g₁ g₂ ↦ ?_
  rw [approxForm_apply]; refine (iInf_le _ (a • g₁ + b • g₂)).trans ?_
  have hsum : ∑ x ∈ K, |(a • f₁ + b • f₂) x - (a • g₁ + b • g₂) x| ^ p ≤
      a * ∑ x ∈ K, |f₁ x - g₁ x| ^ p + b * ∑ x ∈ K, |f₂ x - g₂ x| ^ p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [show (a • f₁ + b • f₂) x - (a • g₁ + b • g₂) x =
      a * (f₁ x - g₁ x) + b * (f₂ x - g₂ x) by simp; ring]
    exact (convexOn_abs_rpow hp).2 (mem_univ _) (mem_univ _) ha.le hb.le hab
  have hpen : ENNReal.ofReal (α * ∑ x ∈ K, |(a • f₁ + b • f₂) x - (a • g₁ + b • g₂) x| ^ p) ≤
      ENNReal.ofReal a * ENNReal.ofReal (α * ∑ x ∈ K, |f₁ x - g₁ x| ^ p) +
        ENNReal.ofReal b * ENNReal.ofReal (α * ∑ x ∈ K, |f₂ x - g₂ x| ^ p) := by
    rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul hb.le,
      ← ENNReal.ofReal_add (mul_nonneg ha.le (penalty_nonneg hα K f₁ g₁))
        (mul_nonneg hb.le (penalty_nonneg hα K f₂ g₂))]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hsum hα).trans_eq (by ring))
  exact (add_le_add (hℰ.convex_combo ha.le hb.le hab) hpen).trans_eq (by ring)

private lemma convexOn_toReal_extendFromFinset {X : Type*} {p : ℝ} (hp : 1 ≤ p) {α : ℝ}
    (hα : 0 ≤ α) (K : Finset X) {ℰ : (X → ℝ) → ℝ≥0∞} (hℰ : Convex.IsGroundedConvex ℰ) :
    ConvexOn ℝ Set.univ (fun u : K → ℝ ↦ (approxForm p α K ℰ (extendFromFinset K u)).toReal) := by
  have ⟨_, hadd, _, hsmul, _⟩ := extendFromFinset_ops K
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [hadd, hsmul, hsmul]
  have hle := (approxForm_isGroundedConvex hp hα K hℰ).convex_combo
    (x := extendFromFinset K u) (y := extendFromFinset K v) ha hb hab
  rw [← ENNReal.ofReal_toReal (approxForm_lt_top p α K hℰ (extendFromFinset K u)).ne,
    ← ENNReal.ofReal_toReal (approxForm_lt_top p α K hℰ (extendFromFinset K v)).ne,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add
      (mul_nonneg ha ENNReal.toReal_nonneg) (mul_nonneg hb ENNReal.toReal_nonneg)] at hle
  exact ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (mul_nonneg ha ENNReal.toReal_nonneg) (mul_nonneg hb ENNReal.toReal_nonneg)) hle

/-- Real-valued continuity of $\mathcal{E}_p^{(\alpha, K)}$ with respect to the product topology
of pointwise convergence on $X \to \mathbb{R}$. -/
theorem continuous_toReal_approxForm {X : Type*} {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α)
    (K : Finset X) {ℰ : (X → ℝ) → ℝ≥0∞} (hℰ : Convex.IsGroundedConvex ℰ) :
    Continuous (fun f : X → ℝ ↦ (approxForm p α K ℰ f).toReal) :=
  ((convexOn_toReal_extendFromFinset hp hα K hℰ).locallyLipschitz.continuous.comp
    (continuous_pi fun x ↦ continuous_apply x.1)).congr fun f ↦
      congrArg ENNReal.toReal (approxForm_extendFromFinset_restrict p α K ℰ f)

/-- Extended-real continuity of $\mathcal{E}_p^{(\alpha, K)} : (X \to \mathbb{R}) \to [0, \infty]$
with respect to pointwise convergence. -/
theorem continuous_approxForm {X : Type*} {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α)
    (K : Finset X) {ℰ : (X → ℝ) → ℝ≥0∞} (hℰ : Convex.IsGroundedConvex ℰ) :
    Continuous (approxForm p α K ℰ) :=
  (ENNReal.continuous_ofReal.comp (continuous_toReal_approxForm hp hα K hℰ)).congr fun f ↦
    ENNReal.ofReal_toReal (approxForm_lt_top p α K hℰ f).ne

/-- Symmetry of $\mathcal{E}_p^{(\alpha, K)}$ when $\mathcal{E}$ is symmetric
($\mathcal{E}(-f) = \mathcal{E}(f)$). -/
theorem approxForm_even {X : Type*} (p α : ℝ) (K : Finset X) {ℰ : (X → ℝ) → ℝ≥0∞}
    (heven : ∀ f, ℰ (-f) = ℰ f) (f : X → ℝ) :
    approxForm p α K ℰ (-f) = approxForm p α K ℰ f := by
  rw [approxForm_apply, approxForm_apply, ← (Equiv.neg (X → ℝ)).iInf_comp]
  refine iInf_congr fun g ↦ ?_; simp only [Equiv.neg_apply, heven g, Pi.neg_apply]
  exact congrArg (ℰ g + ·) (congrArg ENNReal.ofReal (congrArg (α * ·)
    (Finset.sum_congr rfl fun x _ ↦ by rw [show -f x - -g x = -(f x - g x) by ring, abs_neg])))

/-- Positive $p$-homogeneity of $\mathcal{E}_p^{(\alpha, K)}$ ($1 \le p$, $\alpha \ge 0$) when
$\mathcal{E}$ is positively $p$-homogeneous. -/
theorem approxForm_isPosHomogeneous {X : Type*} {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (_hα : 0 ≤ α)
    (K : Finset X) {ℰ : (X → ℝ) → ℝ≥0∞} (hhom : Convex.IsPosHomogeneous p ℰ) :
    Convex.IsPosHomogeneous p (approxForm p α K ℰ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [Convex.isPosHomogeneous_iff]; intro f c hc
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · have hE0 : ℰ 0 = 0 := by simpa [Real.zero_rpow hp0.ne'] using hhom.smul 0 le_rfl
    simp [nonpos_iff_eq_zero.mp ((approxForm_le hp α K ℰ 0).trans_eq hE0), Real.zero_rpow hp0.ne']
  · let e : (X → ℝ) ≃ (X → ℝ) := ⟨(c • ·), (c⁻¹ • ·),
      fun g ↦ inv_smul_smul₀ hcpos.ne' g, fun g ↦ smul_inv_smul₀ hcpos.ne' g⟩
    rw [approxForm_apply, approxForm_apply, ofReal_mul_iInf, ← e.iInf_comp]
    refine iInf_congr fun g ↦ ?_
    change ℰ (c • g) + ENNReal.ofReal (α * ∑ x ∈ K, |(c • f) x - (c • g) x| ^ p) =
      ENNReal.ofReal (c ^ p) * (ℰ g + ENNReal.ofReal (α * ∑ x ∈ K, |f x - g x| ^ p))
    rw [hhom.smul g hcpos.le, mul_add, ← ENNReal.ofReal_mul (Real.rpow_nonneg hcpos.le p)]
    refine congrArg (ENNReal.ofReal (c ^ p) * ℰ g + ·) (congrArg ENNReal.ofReal ?_)
    have hsum : ∑ x ∈ K, |(c • f) x - (c • g) x| ^ p = c ^ p * ∑ x ∈ K, |f x - g x| ^ p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
          abs_of_pos hcpos, Real.mul_rpow hcpos.le (abs_nonneg _)]
    rw [hsum]; ring

end ApproxFormBasic

/-! ### 2. Lower Semicontinuity via Suprema of Finite-Subset Approximants -/

section LSCCharacterization

private lemma isDirected_approxPair (X : Type*) :
    let _ : Preorder ({r : ℝ // 0 < r} × Finset X) :=
      { le a b := a.1.1 ≤ b.1.1 ∧ a.2 ⊆ b.2
        le_refl _ := ⟨le_rfl, Subset.rfl⟩
        le_trans _ _ _ hij hjk := ⟨hij.1.trans hjk.1, hij.2.trans hjk.2⟩ }
    IsDirected ({r : ℝ // 0 < r} × Finset X) (· ≤ ·) := by
  classical
  exact ⟨fun i j ↦ ⟨(⟨max i.1.1 j.1.1, lt_max_of_lt_left i.1.2⟩, i.2 ∪ j.2),
    ⟨le_max_left _ _, Finset.subset_union_left⟩, ⟨le_max_right _ _, Finset.subset_union_right⟩⟩⟩

/-- A grounded convex functional $\mathcal{E} : (X \to \mathbb{R}) \to [0, \infty]$ is pointwise
lower semicontinuous if and only if, for a given $1 \le p$, it coincides with the supremum of its
approximants $\mathcal{E}_p^{(\alpha, K)}$ over all finite $K \subset X$ and $\alpha > 0$. -/
theorem lowerSemicontinuous_iff_iSup_approxForm {X : Type*} {p : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hp : 1 ≤ p) :
    LowerSemicontinuous ℰ ↔
      ∀ f : X → ℝ, ℰ f = ⨆ (K : Finset X) (α : {r : ℝ // 0 < r}), approxForm p α.1 K ℰ f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨fun hlsc f ↦ ?_, fun hsup ↦ ?_⟩
  · set C : ℝ≥0∞ := ⨆ (K : Finset X) (α : {r : ℝ // 0 < r}), approxForm p α.1 K ℰ f
    refine le_antisymm ?_ (iSup₂_le fun K α ↦ approxForm_le hp α.1 K ℰ f)
    by_cases hCtop : C = ⊤
    · rw [hCtop]; exact le_top
    have hClt : C < ⊤ := lt_top_iff_ne_top.mpr hCtop
    let _ : Preorder ({r : ℝ // 0 < r} × Finset X) :=
      { le a b := a.1.1 ≤ b.1.1 ∧ a.2 ⊆ b.2
        le_refl _ := ⟨le_rfl, Subset.rfl⟩
        le_trans _ _ _ hij hjk := ⟨hij.1.trans hjk.1, hij.2.trans hjk.2⟩ }
    have : IsDirected ({r : ℝ // 0 < r} × Finset X) (· ≤ ·) := isDirected_approxPair X
    have hex : ∀ i : {r : ℝ // 0 < r} × Finset X, ∃ g : X → ℝ,
        ℰ g + ENNReal.ofReal (i.1.1 * ∑ x ∈ i.2, |f x - g x| ^ p) <
          approxForm p i.1.1 i.2 ℰ f + ENNReal.ofReal (1 / i.1.1) := fun i ↦ by
      have hlt := ENNReal.lt_add_right (approxForm_lt_top p i.1.1 i.2 hℰ f).ne
        (ENNReal.ofReal_pos.mpr (one_div_pos.mpr i.1.2)).ne'
      rw [approxForm_apply] at hlt ⊢; exact iInf_lt_iff.mp hlt
    choose g hg using hex
    have hleC : ∀ i : {r : ℝ // 0 < r} × Finset X, approxForm p i.1.1 i.2 ℰ f ≤ C := fun i ↦
      le_iSup₂ (f := fun (K : Finset X) (α : {r : ℝ // 0 < r}) ↦ approxForm p α.1 K ℰ f) i.2 i.1
    have htend : Tendsto g atTop (𝓝 f) := by
      rw [tendsto_pi_nhds]; intro x; rw [Metric.tendsto_nhds]; intro ε hε
      have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
      filter_upwards [eventually_ge_atTop
        (⟨max 1 ((C.toReal + 2) / ε ^ p), lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩, {x})]
        with i ⟨hαM, hxK⟩
      have hsingle : |f x - g i x| ^ p ≤ ∑ y ∈ i.2, |f y - g i y| ^ p :=
        Finset.single_le_sum (f := fun y ↦ |f y - g i y| ^ p)
          (fun y _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (hxK (Finset.mem_singleton_self x))
      have hterm : ENNReal.ofReal (i.1.1 * |f x - g i x| ^ p) ≤ ENNReal.ofReal (C.toReal + 1) :=
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsingle i.1.2.le)).trans
          (le_add_self.trans ((hg i).le.trans ((add_le_add (hleC i)
            (ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ ((le_max_left 1 _).trans hαM)
              i.1.2.le))).trans_eq (by
                rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
                  ENNReal.ofReal_toReal hClt.ne]))))
      have hpow_lt : |f x - g i x| ^ p < ε ^ p := lt_of_mul_lt_mul_left (by
        calc ((C.toReal + 2) / ε ^ p) * |f x - g i x| ^ p ≤ i.1.1 * |f x - g i x| ^ p :=
              mul_le_mul_of_nonneg_right ((le_max_right 1 _).trans hαM)
                (Real.rpow_nonneg (abs_nonneg _) p)
          _ ≤ C.toReal + 1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hterm
          _ < C.toReal + 2 := by linarith
          _ = ((C.toReal + 2) / ε ^ p) * ε ^ p := by rw [div_mul_cancel₀ _ hεp.ne']) (by positivity)
      rw [Real.dist_eq, abs_sub_comm]; by_contra! hge
      exact not_le_of_gt hpow_lt (Real.rpow_le_rpow hε.le hge hp0.le)
    by_contra! hgt
    obtain ⟨δ, hδpos, hmid⟩ : ∃ δ : ℝ, 0 < δ ∧ C + ENNReal.ofReal δ < ℰ f := by
      by_cases hftop : ℰ f = ⊤
      · exact ⟨1, zero_lt_one, by
          rw [hftop, ENNReal.ofReal_one]; exact ENNReal.add_lt_top.mpr ⟨hClt, ENNReal.one_lt_top⟩⟩
      · have htr : C.toReal < (ℰ f).toReal := (ENNReal.toReal_lt_toReal hClt.ne hftop).mpr hgt
        set δ : ℝ := ((ℰ f).toReal - C.toReal) / 2
        have hδpos : 0 < δ := by dsimp [δ]; linarith
        refine ⟨δ, hδpos, ?_⟩
        rw [← ENNReal.ofReal_toReal hClt.ne, ← ENNReal.ofReal_toReal hftop,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδpos.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt htr)).mpr
          (by dsimp [δ]; linarith)
    have hev₁ := htend.eventually (hlsc f (C + ENNReal.ofReal δ) hmid)
    have hev₂ : ∀ᶠ i in atTop, ℰ (g i) ≤ C + ENNReal.ofReal δ := by
      filter_upwards [eventually_ge_atTop (⟨1 / δ, one_div_pos.mpr hδpos⟩, (∅ : Finset X))]
        with i hi
      exact le_self_add.trans ((hg i).le.trans (add_le_add (hleC i) (ENNReal.ofReal_le_ofReal
        ((one_div_le i.1.2 hδpos).mpr (by simpa only [one_div] using hi.1)))))
    obtain ⟨i, hi₁, hi₂⟩ := (hev₁.and hev₂).exists; exact (hi₁.trans_le hi₂).false
  · rw [show ℰ = fun f ↦ ⨆ (K : Finset X) (α : {r : ℝ // 0 < r}), approxForm p α.1 K ℰ f from
      funext hsup]
    exact lowerSemicontinuous_iSup fun K ↦ lowerSemicontinuous_iSup fun α ↦
      (continuous_approxForm hp α.2.le K hℰ).lowerSemicontinuous

/-- Existential-$p$ characterization of pointwise lower semicontinuity via finite-subset
approximants $\mathcal{E}_p^{(\alpha, K)}$ for some $1 \le p < \infty$. -/
theorem lowerSemicontinuous_iff_exists_approxForm {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) :
    LowerSemicontinuous ℰ ↔
      ∃ p : ℝ, 1 ≤ p ∧
        ∀ f : X → ℝ, ℰ f = ⨆ (K : Finset X) (α : {r : ℝ // 0 < r}), approxForm p α.1 K ℰ f :=
  ⟨fun hlsc ↦ ⟨1, le_rfl, (lowerSemicontinuous_iff_iSup_approxForm hℰ le_rfl).mp hlsc⟩,
    fun ⟨_, hp, hsup⟩ ↦ (lowerSemicontinuous_iff_iSup_approxForm hℰ hp).mpr hsup⟩

/-- Universal-$p$ characterization of pointwise lower semicontinuity via finite-subset approximants
$\mathcal{E}_p^{(\alpha, K)}$ for every $1 \le p < \infty$. -/
theorem lowerSemicontinuous_iff_forall_approxForm {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) :
    LowerSemicontinuous ℰ ↔
      ∀ p : ℝ, 1 ≤ p →
        ∀ f : X → ℝ, ℰ f = ⨆ (K : Finset X) (α : {r : ℝ // 0 < r}), approxForm p α.1 K ℰ f :=
  ⟨fun hlsc _ hp ↦ (lowerSemicontinuous_iff_iSup_approxForm hℰ hp).mp hlsc,
    fun hall ↦ (lowerSemicontinuous_iff_iSup_approxForm hℰ le_rfl).mpr (hall 1 le_rfl)⟩

/-- Characterization of pointwise lower semicontinuity via suprema of pullbacks of continuous
grounded convex real-valued functionals on finite subsets. -/
theorem lowerSemicontinuous_iff_iSup_finite {X : Type u} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) :
    LowerSemicontinuous ℰ ↔
      ∃ (ι : Type u) (_ : Nonempty ι) (K : ι → Type u) (_ : ∀ i, Finite (K i))
        (ℰi : ∀ i, (K i → ℝ) → ℝ) (Φ : ∀ i, K i → X),
        (∀ i, Continuous (ℰi i)) ∧ (∀ i, ConvexOn ℝ Set.univ (ℰi i)) ∧
          (∀ i, (∀ u, 0 ≤ ℰi i u) ∧ ℰi i 0 = 0) ∧ (∀ i, Function.Injective (Φ i)) ∧
          ∀ f : X → ℝ, ℰ f = ⨆ i : ι, ENNReal.ofReal (ℰi i (f ∘ Φ i)) := by
  refine ⟨fun hlsc ↦ ?_, fun ⟨ι, _, K, _, ℰi, Φ, hcont, _, _, _, hsup⟩ ↦ ?_⟩
  · refine ⟨{r : ℝ // 0 < r} × Finset X, ⟨(⟨1, zero_lt_one⟩, ∅)⟩, fun i ↦ {x : X // x ∈ i.2},
      fun _ ↦ inferInstance, fun i u ↦ (approxForm 1 i.1.1 i.2 ℰ (extendFromFinset i.2 u)).toReal,
      fun _ ↦ Subtype.val,
      fun i ↦ (convexOn_toReal_extendFromFinset le_rfl i.1.2.le i.2 hℰ).locallyLipschitz.continuous,
      fun i ↦ convexOn_toReal_extendFromFinset le_rfl i.1.2.le i.2 hℰ,
      fun i ↦ ⟨fun _ ↦ ENNReal.toReal_nonneg, by
        dsimp only; rw [(extendFromFinset_ops i.2).1, approxForm_zero le_rfl i.1.1 i.2 hℰ,
          ENNReal.toReal_zero]⟩,
      fun _ ↦ Subtype.val_injective, fun f ↦ ?_⟩
    rw [(lowerSemicontinuous_iff_iSup_approxForm hℰ le_rfl).mp hlsc f]
    have hval : ∀ (α : {r : ℝ // 0 < r}) (S : Finset X),
        ENNReal.ofReal (approxForm 1 α.1 S ℰ (extendFromFinset S (f ∘ Subtype.val))).toReal =
          approxForm 1 α.1 S ℰ f := fun α S ↦ by
      rw [show (f ∘ Subtype.val : S → ℝ) = fun x : S ↦ f x.1 from rfl,
        approxForm_extendFromFinset_restrict 1 α.1 S ℰ f,
        ENNReal.ofReal_toReal (approxForm_lt_top 1 α.1 S hℰ f).ne]
    exact le_antisymm (iSup₂_le fun S α ↦ le_iSup_of_le (α, S) (hval α S).ge)
      (iSup_le fun i ↦ (hval i.1 i.2).le.trans (le_iSup₂
        (f := fun (S : Finset X) (α : {r : ℝ // 0 < r}) ↦ approxForm 1 α.1 S ℰ f) i.2 i.1))
  · rw [show ℰ = fun f ↦ ⨆ i : ι, ENNReal.ofReal (ℰi i (f ∘ Φ i)) from funext hsup]
    exact lowerSemicontinuous_iSup fun i ↦ (ENNReal.continuous_ofReal.comp
      ((hcont i).comp (continuous_pi fun k ↦ continuous_apply (Φ i k)))).lowerSemicontinuous

end LSCCharacterization

/-! ### 3. Reduction of Normal Contractions to Finite Approximants & Counterexample -/

section ContractionReductionLemma

/-- Unconditional forward direction: if a normal contraction $C$ operates on $\mathcal{E}$, then $C$
operates on every finite-subset Moreau--Yosida approximant $\mathcal{E}_p^{(\alpha, K)}$
($1 \le p$, $\alpha \ge 0$). -/
theorem operatesOn_approxForm_of_operatesOn {X : Type*} {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α)
    (K : Finset X) {ℰ : (X → ℝ) → ℝ≥0∞} {C : ℝ → ℝ}
    (hC : ProbabilityTheory.IsNormalContraction C) (hop : Convex.OperatesOn ℰ C) :
    Convex.OperatesOn (approxForm p α K ℰ) C := by
  rw [Convex.operatesOn_iff] at hop ⊢; intro f g
  rw [approxForm_apply (f := f + g), approxForm_apply (f := f - g)]
  refine le_add_iInf_two fun g₁ g₂ ↦ ?_
  set h : X → ℝ := (1 / 2 : ℝ) • (g₁ + g₂); set h' : X → ℝ := (1 / 2 : ℝ) • (g₁ - g₂)
  have hg₁ : h + h' = g₁ := by ext x; simp [h, h']; ring
  have hg₂ : h - h' = g₂ := by ext x; simp [h, h']; ring
  have hE : ℰ (h + C ∘ h') + ℰ (h - C ∘ h') ≤ ℰ g₁ + ℰ g₂ := by rw [← hg₁, ← hg₂]; exact hop h h'
  have hpen : ENNReal.ofReal (α * ∑ x ∈ K, |(f + C ∘ g) x - (h + C ∘ h') x| ^ p) +
        ENNReal.ofReal (α * ∑ x ∈ K, |(f - C ∘ g) x - (h - C ∘ h') x| ^ p) ≤
      ENNReal.ofReal (α * ∑ x ∈ K, |(f + g) x - g₁ x| ^ p) +
        ENNReal.ofReal (α * ∑ x ∈ K, |(f - g) x - g₂ x| ^ p) := by
    rw [← ENNReal.ofReal_add (penalty_nonneg hα K _ _) (penalty_nonneg hα K _ _),
      ← ENNReal.ofReal_add (penalty_nonneg hα K _ _) (penalty_nonneg hα K _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) hα
    set u : ℝ := f x - h x; set v : ℝ := g x - h' x; set w : ℝ := C (g x) - C (h' x)
    let c : ℝ := if v = 0 then 0 else w / v
    have hc : |c| ≤ 1 := by
      simp only [c]; by_cases hv : v = 0
      · simp [hv]
      · simp only [hv, ↓reduceIte, abs_div]
        exact (div_le_one (abs_pos.mpr hv)).mpr (hC.abs_sub_le (g x) (h' x))
    have hcv : c • v = w := by
      simp only [c, smul_eq_mul]; by_cases hv : v = 0
      · simp [hv, w, sub_eq_zero.mp hv]
      · simp [hv, div_mul_cancel₀ w hv]
    have hconv := (convexOn_abs_rpow hp).add_smul_add_sub_smul_le u v hc
    rw [hcv] at hconv
    rw [show (f + C ∘ g) x - (h + C ∘ h') x = u + w by simp [u, w]; ring,
      show (f - C ∘ g) x - (h - C ∘ h') x = u - w by simp [u, w]; ring,
      show (f + g) x - g₁ x = u + v by rw [← hg₁]; simp [u, v]; ring,
      show (f - g) x - g₂ x = u - v by rw [← hg₂]; simp [u, v]; ring]
    exact hconv
  rw [approxForm_apply (f := f + C ∘ g), approxForm_apply (f := f - C ∘ g)]
  refine (add_le_add (iInf_le _ (h + C ∘ h')) (iInf_le _ (h - C ∘ h'))).trans ?_
  calc (ℰ (h + C ∘ h') + ENNReal.ofReal (α * ∑ x ∈ K, |(f + C ∘ g) x - (h + C ∘ h') x| ^ p)) +
          (ℰ (h - C ∘ h') + ENNReal.ofReal (α * ∑ x ∈ K, |(f - C ∘ g) x - (h - C ∘ h') x| ^ p))
      = (ℰ (h + C ∘ h') + ℰ (h - C ∘ h')) + _ := by ring
    _ ≤ (ℰ g₁ + ℰ g₂) + _ := add_le_add hE hpen
    _ = (ℰ g₁ + ENNReal.ofReal (α * ∑ x ∈ K, |(f + g) x - g₁ x| ^ p)) +
          (ℰ g₂ + ENNReal.ofReal (α * ∑ x ∈ K, |(f - g) x - g₂ x| ^ p)) := by ring

/-- For a pointwise lower semicontinuous grounded convex functional $\mathcal{E}$ and $1 \le p$, a
normal contraction $C$ operates on $\mathcal{E}$ if and only if $C$ operates on
$\mathcal{E}_p^{(\alpha, K)}$ for all $\alpha > 0$ and all finite $K \subset X$. -/
theorem operatesOn_iff_forall_operatesOn_approxForm {X : Type*} {p : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) (hp : 1 ≤ p)
    {C : ℝ → ℝ} (hC : ProbabilityTheory.IsNormalContraction C) :
    Convex.OperatesOn ℰ C ↔
      ∀ (α : ℝ), 0 < α → ∀ (K : Finset X), Convex.OperatesOn (approxForm p α K ℰ) C := by
  refine ⟨fun hop α hα K ↦ operatesOn_approxForm_of_operatesOn hp hα.le K hC hop, fun happrox ↦ ?_⟩
  classical
  rw [Convex.operatesOn_iff]; intro f g
  have hsup := (lowerSemicontinuous_iff_iSup_approxForm hℰ hp).mp hlsc
  rw [hsup (f + C ∘ g), hsup (f - C ∘ g)]
  simp only [ENNReal.iSup_add, ENNReal.add_iSup, iSup_le_iff]; intro K₂ α₂ K₁ α₁
  set α : ℝ := max α₁.1 α₂.1; set K : Finset X := K₁ ∪ K₂
  calc approxForm p α₁.1 K₁ ℰ (f + C ∘ g) + approxForm p α₂.1 K₂ ℰ (f - C ∘ g)
      ≤ approxForm p α K ℰ (f + C ∘ g) + approxForm p α K ℰ (f - C ∘ g) := add_le_add
        (approxForm_mono p α₁.2.le (le_max_left _ _) Finset.subset_union_left ℰ _)
        (approxForm_mono p α₂.2.le (le_max_right _ _) Finset.subset_union_right ℰ _)
    _ ≤ approxForm p α K ℰ (f + g) + approxForm p α K ℰ (f - g) :=
        (Convex.operatesOn_iff _ _).mp (happrox α (lt_max_of_lt_left α₁.2) K) f g
    _ ≤ ℰ (f + g) + ℰ (f - g) := add_le_add (approxForm_le hp α K ℰ _) (approxForm_le hp α K ℰ _)

/-- Indicator functional on $\mathbb{N} \to \mathbb{R}$ of the subspace of sequences that are
eventually antisymmetric on adjacent dyadic pairs $(2n, 2n + 1)$, serving as a counterexample when
pointwise lower semicontinuity of $\mathcal{E}$ is omitted. -/
def tailAntisymForm (u : ℕ → ℝ) : ℝ≥0∞ := by
  classical
  exact if ∃ N : ℕ, ∀ n ≥ N, u (2 * n) + u (2 * n + 1) = 0 then 0 else ⊤

private lemma tailAntisymForm_of_exists {u : ℕ → ℝ}
    (h : ∃ N : ℕ, ∀ n ≥ N, u (2 * n) + u (2 * n + 1) = 0) : tailAntisymForm u = 0 := by
  classical
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

private lemma tailAntisymForm_of_not_exists {u : ℕ → ℝ}
    (h : ¬ ∃ N : ℕ, ∀ n ≥ N, u (2 * n) + u (2 * n + 1) = 0) : tailAntisymForm u = ⊤ := by
  classical
  exact ite_eq_right_iff.mpr fun hex ↦ (h hex).elim

/-- `tailAntisymForm` is a grounded convex functional on $\mathbb{N} \to \mathbb{R}$. -/
theorem isGroundedConvex_tailAntisymForm : Convex.IsGroundedConvex tailAntisymForm := by
  refine isGroundedConvex_of_pos_combo (tailAntisymForm_of_exists ⟨0, fun _ _ ↦ by simp⟩)
    fun u v a b ha hb _ ↦ ?_
  by_cases hu : ∃ N : ℕ, ∀ n ≥ N, u (2 * n) + u (2 * n + 1) = 0
  · by_cases hv : ∃ N : ℕ, ∀ n ≥ N, v (2 * n) + v (2 * n + 1) = 0
    · obtain ⟨N₁, hN₁⟩ := hu; obtain ⟨N₂, hN₂⟩ := hv
      rw [tailAntisymForm_of_exists ⟨max N₁ N₂, fun n hn ↦ by
        have h1 := hN₁ n ((le_max_left _ _).trans hn)
        have h2 := hN₂ n ((le_max_right _ _).trans hn)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination a * h1 + b * h2⟩]
      exact bot_le
    · rw [tailAntisymForm_of_not_exists hv,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb).ne', add_top]; exact le_top
  · rw [tailAntisymForm_of_not_exists hu,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne', top_add]; exact le_top

/-- Every finite-subset Moreau--Yosida approximant ($1 \le p$) of `tailAntisymForm` vanishes
identically. -/
theorem approxForm_tailAntisymForm_eq_zero {p : ℝ} (hp : 1 ≤ p) (α : ℝ) (K : Finset ℕ)
    (f : ℕ → ℝ) : approxForm p α K tailAntisymForm f = 0 := by
  set N : ℕ := K.sup id + 1
  let g : ℕ → ℝ := fun k ↦ if k < 2 * N then f k else 0
  have hg_tail : tailAntisymForm g = 0 := tailAntisymForm_of_exists ⟨N, fun n hn ↦ by
    simp [g, show ¬ (2 * n < 2 * N) by omega, show ¬ (2 * n + 1 < 2 * N) by omega]⟩
  have hsum : ∑ x ∈ K, |f x - g x| ^ p = 0 := Finset.sum_eq_zero fun x hx ↦ by
    have hxle : x ≤ K.sup id := Finset.le_sup (f := id) hx
    simp [g, show x < 2 * N by omega, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  rw [approxForm_apply]
  exact nonpos_iff_eq_zero.mp ((iInf_le _ g).trans_eq (by simp [hg_tail, hsum]))

/-- Every map $C : \mathbb{R} \to \mathbb{R}$ operates on all finite-subset approximants
$\mathcal{E}_p^{(\alpha, K)}$ ($1 \le p$) of `tailAntisymForm`. -/
theorem operatesOn_approxForm_tailAntisymForm {p : ℝ} (hp : 1 ≤ p) (α : ℝ) (K : Finset ℕ)
    (C : ℝ → ℝ) : Convex.OperatesOn (approxForm p α K tailAntisymForm) C :=
  (Convex.operatesOn_iff _ _).mpr fun _ _ ↦ by simp [approxForm_tailAntisymForm_eq_zero hp α K]

/-- The normal contraction `abs : ℝ → ℝ` does not operate on `tailAntisymForm`. -/
theorem not_operatesOn_tailAntisymForm_abs : ¬ Convex.OperatesOn tailAntisymForm abs := by
  rw [Convex.operatesOn_iff]; intro hop
  let g : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 1 else -1
  have hfg := hop 0 g
  have hg_pos : tailAntisymForm (0 + g) = 0 := tailAntisymForm_of_exists ⟨0, fun n _ ↦ by
    simp [g, show (2 * n) % 2 = 0 by omega, show (2 * n + 1) % 2 = 1 by omega]⟩
  have hg_neg : tailAntisymForm (0 - g) = 0 := tailAntisymForm_of_exists ⟨0, fun n _ ↦ by
    simp [g, show (2 * n) % 2 = 0 by omega, show (2 * n + 1) % 2 = 1 by omega]⟩
  have habs_top : tailAntisymForm (0 + abs ∘ g) = ⊤ :=
    tailAntisymForm_of_not_exists fun ⟨N, hN⟩ ↦ by
      have hval : ∀ k : ℕ, (0 + abs ∘ g) k = 1 := fun k ↦ by
        simp only [Pi.add_apply, Pi.zero_apply, zero_add, Function.comp_apply, g]
        split_ifs <;> norm_num
      have hNN := hN N le_rfl; rw [hval (2 * N), hval (2 * N + 1)] at hNN; norm_num at hNN
  rw [habs_top, hg_pos, hg_neg, top_add, add_zero] at hfg
  exact ENNReal.top_ne_zero (nonpos_iff_eq_zero.mp hfg)

/-- Counterexample showing that the printed hypothesis of lower semicontinuity of $C$ (without
pointwise lower semicontinuity of $\mathcal{E}$) does not suffice for the finite-approximation
characterization of operating normal contractions on $X = \mathbb{N}$. -/
theorem lemma4_8_printed_counterexample :
    Convex.IsGroundedConvex tailAntisymForm ∧ ProbabilityTheory.IsNormalContraction (abs : ℝ → ℝ) ∧
      LowerSemicontinuous (abs : ℝ → ℝ) ∧
      (∀ (α : ℝ), 0 < α → ∀ K : Finset ℕ,
        Convex.OperatesOn (approxForm 1 α K tailAntisymForm) abs) ∧
      ¬ Convex.OperatesOn tailAntisymForm abs :=
  ⟨isGroundedConvex_tailAntisymForm, ProbabilityTheory.isNormalContraction_abs,
    continuous_abs.lowerSemicontinuous,
    fun α _ K ↦ operatesOn_approxForm_tailAntisymForm le_rfl α K abs,
    not_operatesOn_tailAntisymForm_abs⟩

end ContractionReductionLemma

/-! ### 4. Nonlinear Beurling--Deny Contraction Reductions -/

section NonlinearBeurlingDeny

/-- For a pointwise lower semicontinuous grounded convex functional $\mathcal{E}$, all normal
contractions operate on $\mathcal{E}$ if and only if all positive upper truncations
`Convex.truncContraction α` ($\alpha > 0$) operate on $\mathcal{E}$. -/
theorem operatesOn_all_iff_truncContraction {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) :
    (∀ ⦃C : ℝ → ℝ⦄, ProbabilityTheory.IsNormalContraction C → Convex.OperatesOn ℰ C) ↔
      ∀ α : ℝ, 0 < α → Convex.OperatesOn ℰ (Convex.truncContraction α) := by
  refine ⟨fun hall α hα ↦ hall (Convex.isNormalContraction_truncContraction hα.le),
    fun htrunc C hC ↦ ?_⟩
  rw [operatesOn_iff_forall_operatesOn_approxForm hℰ hlsc le_rfl hC]; intro γ hγ K
  let ΦK : (K → ℝ) → ℝ≥0∞ := fun u ↦ approxForm 1 γ K ℰ (extendFromFinset K u)
  have ⟨_, hadd, hsub, hsmul, hcomp⟩ := extendFromFinset_ops K
  have hconvK : ∀ u v : K → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ΦK (a • u + b • v) ≤ ENNReal.ofReal a * ΦK u + ENNReal.ofReal b * ΦK v := fun u v a b ha hb
      hab ↦ by simp only [ΦK, hadd, hsmul]
               exact (approxForm_isGroundedConvex le_rfl hγ.le K hℰ).convex_combo ha hb hab
  have htruncK : ∀ α : ℝ, 0 < α → Convex.OperatesOn ΦK (Convex.truncContraction α) := fun α hα ↦
    (Convex.operatesOn_iff _ _).mpr fun u v ↦ by
      have hnc := Convex.isNormalContraction_truncContraction hα.le
      simp only [ΦK, hadd, hsub, hcomp hnc.map_zero]
      exact (Convex.operatesOn_iff _ _).mp
        (operatesOn_approxForm_of_operatesOn le_rfl hγ.le K hnc (htrunc α hα)) _ _
  have hopK := (Convex.operatesOn_iff _ _).mp
    (Convex.operatesOn_all_of_operatesOn_truncContraction_of_finite hconvK
      (fun u ↦ approxForm_lt_top 1 γ K hℰ _) htruncK hC)
  rw [Convex.operatesOn_iff]; intro f g
  rw [← approxForm_extendFromFinset_restrict 1 γ K ℰ (f + C ∘ g),
    ← approxForm_extendFromFinset_restrict 1 γ K ℰ (f - C ∘ g),
    ← approxForm_extendFromFinset_restrict 1 γ K ℰ (f + g),
    ← approxForm_extendFromFinset_restrict 1 γ K ℰ (f - g)]
  exact hopK (fun x ↦ f x.1) (fun x ↦ g x.1)

/-- For a pointwise lower semicontinuous grounded convex functional $\mathcal{E}$, all normal
contractions operate on $\mathcal{E}$ if and only if all shifted-modulus contractions
`Convex.absShiftContraction β` ($\beta \in \mathbb{R}$) operate on $\mathcal{E}$. -/
theorem operatesOn_all_iff_absShiftContraction {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) :
    (∀ ⦃C : ℝ → ℝ⦄, ProbabilityTheory.IsNormalContraction C → Convex.OperatesOn ℰ C) ↔
      ∀ β : ℝ, Convex.OperatesOn ℰ (Convex.absShiftContraction β) := by
  refine ⟨fun hall β ↦ hall (Convex.isNormalContraction_absShiftContraction β), fun habs ↦ ?_⟩
  rw [operatesOn_all_iff_truncContraction hℰ hlsc]
  exact fun α hα ↦ Convex.operatesOn_truncContraction_of_absShiftContraction
    (fun _ _ _ _ ha hb hab ↦ hℰ.convex_combo ha hb hab) habs hα.le

/-- Equivalence between operating of all positive upper truncations `Convex.truncContraction α`
($\alpha > 0$) and operating of all shifted-modulus contractions `Convex.absShiftContraction β`
($\beta \in \mathbb{R}$) for pointwise lower semicontinuous grounded convex functionals. -/
theorem operatesOn_truncContraction_iff_absShiftContraction_of_lsc {X : Type*}
    {ℰ : (X → ℝ) → ℝ≥0∞} (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) :
    (∀ α : ℝ, 0 < α → Convex.OperatesOn ℰ (Convex.truncContraction α)) ↔
      ∀ β : ℝ, Convex.OperatesOn ℰ (Convex.absShiftContraction β) :=
  (operatesOn_all_iff_truncContraction hℰ hlsc).symm.trans
    (operatesOn_all_iff_absShiftContraction hℰ hlsc)

/-- If $\mathcal{E}$ is positively $p$-homogeneous and `Convex.truncContraction 1` operates on
$\mathcal{E}$, then `Convex.truncContraction α` operates on $\mathcal{E}$ for every $\alpha > 0$. -/
theorem operatesOn_truncContraction_of_truncOne_of_isPosHomogeneous {X : Type*} {p : ℝ}
    {ℰ : (X → ℝ) → ℝ≥0∞} (hhom : Convex.IsPosHomogeneous p ℰ)
    (h1 : Convex.OperatesOn ℰ (Convex.truncContraction 1)) {α : ℝ} (hα : 0 < α) :
    Convex.OperatesOn ℰ (Convex.truncContraction α) := by
  rw [Convex.operatesOn_iff] at h1 ⊢; intro f g
  have hsc : Convex.truncContraction α ∘ g = α • (Convex.truncContraction 1 ∘ (α⁻¹ • g)) := by
    ext x
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Convex.truncContraction_apply]
    rw [mul_min_of_nonneg _ _ hα.le, mul_inv_cancel_left₀ hα.ne', mul_one]
  have hid : ∀ u : X → ℝ, α • (α⁻¹ • u) = u := fun u ↦ smul_inv_smul₀ hα.ne' u
  rw [show f + Convex.truncContraction α ∘ g = α • (α⁻¹ • f + Convex.truncContraction 1 ∘
        (α⁻¹ • g)) by rw [hsc, smul_add, hid],
    show f - Convex.truncContraction α ∘ g = α • (α⁻¹ • f - Convex.truncContraction 1 ∘
        (α⁻¹ • g)) by rw [hsc, smul_sub, hid],
    show f + g = α • (α⁻¹ • f + α⁻¹ • g) by rw [smul_add, hid, hid],
    show f - g = α • (α⁻¹ • f - α⁻¹ • g) by rw [smul_sub, hid, hid],
    hhom.smul _ hα.le, hhom.smul _ hα.le, hhom.smul _ hα.le, hhom.smul _ hα.le,
    ← mul_add, ← mul_add]
  exact mul_le_mul_right (h1 (α⁻¹ • f) (α⁻¹ • g)) _

/-- For a pointwise lower semicontinuous grounded convex functional $\mathcal{E}$ that is
positively $p$-homogeneous, all normal contractions operate on $\mathcal{E}$ if and only if the
unit upper truncation `Convex.truncContraction 1` operates on $\mathcal{E}$. -/
theorem operatesOn_all_iff_truncOne_of_isPosHomogeneous {X : Type*} {p : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (hhom : Convex.IsPosHomogeneous p ℰ) :
    (∀ ⦃C : ℝ → ℝ⦄, ProbabilityTheory.IsNormalContraction C → Convex.OperatesOn ℰ C) ↔
      Convex.OperatesOn ℰ (Convex.truncContraction 1) := by
  rw [operatesOn_all_iff_truncContraction hℰ hlsc]
  exact ⟨fun h ↦ h 1 zero_lt_one,
    fun h1 α hα ↦ operatesOn_truncContraction_of_truncOne_of_isPosHomogeneous hhom h1 hα⟩

/-- For a pointwise lower semicontinuous grounded convex functional $\mathcal{E}$ that is
positively $p$-homogeneous, all normal contractions operate on $\mathcal{E}$ if and only if the
unit shifted-modulus contraction `Convex.absShiftContraction 1` operates on $\mathcal{E}$. -/
theorem operatesOn_all_iff_absShiftOne_of_isPosHomogeneous {X : Type*} {p : ℝ}
    {ℰ : (X → ℝ) → ℝ≥0∞} (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (hhom : Convex.IsPosHomogeneous p ℰ) :
    (∀ ⦃C : ℝ → ℝ⦄, ProbabilityTheory.IsNormalContraction C → Convex.OperatesOn ℰ C) ↔
      Convex.OperatesOn ℰ (Convex.absShiftContraction 1) := by
  refine ⟨fun hall ↦ hall (Convex.isNormalContraction_absShiftContraction 1), fun habs1 ↦ ?_⟩
  rw [operatesOn_all_iff_truncOne_of_isPosHomogeneous hℰ hlsc hhom, Convex.operatesOn_iff]
  intro f g
  have hmid : ∀ s : ℝ, (1 / 2 : ℝ) • (f + s • g) + (1 / 2 : ℝ) •
      (f + s • ((-Convex.absShiftContraction 1) ∘ g)) =
        f + s • (Convex.truncContraction 1 ∘ g) := fun s ↦ by
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.neg_apply,
      Convex.truncContraction_eq_half_id_sub_absShiftContraction zero_le_one]; ring
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h1 := hℰ.convex_combo (x := f + g) (y := f + (-Convex.absShiftContraction 1) ∘ g)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hℰ.convex_combo (x := f - g) (y := f - (-Convex.absShiftContraction 1) ∘ g)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hadd := hmid 1; have hsub := hmid (-1)
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at hadd hsub
  rw [hadd, hhalf] at h1; rw [hsub, hhalf] at h2
  have hneg := (Convex.operatesOn_iff _ _).mp
    ((Convex.operatesOn_neg_iff ℰ (Convex.absShiftContraction 1)).mpr habs1) f g
  refine (add_le_add h1 h2).trans ?_
  calc (1 / 2 : ℝ≥0∞) * ℰ (f + g) + (1 / 2 : ℝ≥0∞) * ℰ (f + (-Convex.absShiftContraction 1) ∘ g) +
          ((1 / 2 : ℝ≥0∞) * ℰ (f - g) +
            (1 / 2 : ℝ≥0∞) * ℰ (f - (-Convex.absShiftContraction 1) ∘ g))
      = (1 / 2 : ℝ≥0∞) * (ℰ (f + g) + ℰ (f - g)) + (1 / 2 : ℝ≥0∞) *
          (ℰ (f + (-Convex.absShiftContraction 1) ∘ g) +
            ℰ (f - (-Convex.absShiftContraction 1) ∘ g)) := by ring
    _ ≤ (1 / 2 : ℝ≥0∞) * (ℰ (f + g) + ℰ (f - g)) +
          (1 / 2 : ℝ≥0∞) * (ℰ (f + g) + ℰ (f - g)) := by gcongr
    _ = ℰ (f + g) + ℰ (f - g) := by rw [← add_mul, ENNReal.add_halves, one_mul]

end NonlinearBeurlingDeny

/-! ### 5. Quadratic-Form Contraction Criterion & Dirichlet Boundary Restrictions -/

section QuadraticAndDirichlet

/-- For a pointwise lower semicontinuous grounded convex $2$-homogeneous functional $\mathcal{E}$
satisfying the parallelogram identity
$\mathcal{E}(f + g) + \mathcal{E}(f - g) = 2\mathcal{E}(f) + 2\mathcal{E}(g)$, all normal
contractions operate on $\mathcal{E}$ if and only if
$\mathcal{E}(\min(g, 1)) \le \mathcal{E}(g)$ for every $g \in \mathcal{F}(X)$. -/
theorem operatesOn_iff_truncOne_le_of_parallelogram {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (hhom : Convex.IsPosHomogeneous 2 ℰ)
    (hpar : ∀ f g : X → ℝ, ℰ (f + g) + ℰ (f - g) = 2 * ℰ f + 2 * ℰ g) :
    (∀ ⦃C : ℝ → ℝ⦄, ProbabilityTheory.IsNormalContraction C → Convex.OperatesOn ℰ C) ↔
      ∀ g : X → ℝ, ℰ (Convex.truncContraction 1 ∘ g) ≤ ℰ g := by
  rw [operatesOn_all_iff_truncOne_of_isPosHomogeneous hℰ hlsc hhom, Convex.operatesOn_iff]
  refine ⟨fun hop g ↦ ?_, fun hle f g ↦ ?_⟩
  · have h0 := hop 0 g
    rw [hpar 0 _, hpar 0 g, hℰ.map_zero, mul_zero, zero_add, zero_add] at h0
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h0
  · rw [hpar f (Convex.truncContraction 1 ∘ g), hpar f g]; gcongr; exact hle g

private lemma le_dirichletRestriction {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (F : Set X) (f : X → ℝ) :
    ℰ f ≤ dirichletRestriction ℰ F f := by
  by_cases hf : ∀ x ∈ F, f x = 0
  · rw [dirichletRestriction_of_eq_zero ℰ F hf]
  · rw [dirichletRestriction_of_ne_zero ℰ F hf]; exact le_top

/-- Grounded convexity of `dirichletRestriction ℰ F` when $\mathcal{E}$ is grounded convex. -/
theorem dirichletRestriction_isGroundedConvex {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (F : Set X) :
    Convex.IsGroundedConvex (dirichletRestriction ℰ F) := by
  refine isGroundedConvex_of_pos_combo
    (by rw [dirichletRestriction_of_eq_zero ℰ F (fun _ _ ↦ Pi.zero_apply _), hℰ.map_zero])
    fun f g a b ha hb hab ↦ ?_
  by_cases hf : ∀ x ∈ F, f x = 0
  · by_cases hg : ∀ x ∈ F, g x = 0
    · rw [dirichletRestriction_of_eq_zero ℰ F (fun x hx ↦ by simp [hf x hx, hg x hx]),
        dirichletRestriction_of_eq_zero ℰ F hf, dirichletRestriction_of_eq_zero ℰ F hg]
      exact hℰ.convex_combo ha.le hb.le hab
    · rw [dirichletRestriction_of_ne_zero ℰ F hg,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb).ne', add_top]; exact le_top
  · rw [dirichletRestriction_of_ne_zero ℰ F hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne', top_add]; exact le_top

/-- Pointwise lower semicontinuity of `dirichletRestriction ℰ F` when $\mathcal{E}$ is pointwise
lower semicontinuous. -/
theorem dirichletRestriction_lowerSemicontinuous {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hlsc : LowerSemicontinuous ℰ) (F : Set X) :
    LowerSemicontinuous (dirichletRestriction ℰ F) := by
  let S : Set (X → ℝ) := {f : X → ℝ | ∀ x ∈ F, f x = 0}
  have hS : IsClosed S := by
    rw [show S = ⋂ x ∈ F, (fun f : X → ℝ ↦ f x) ⁻¹' {(0 : ℝ)} by ext f; simp [S]]
    exact isClosed_biInter fun x _ ↦ isClosed_singleton.preimage (continuous_apply x)
  intro f y hy
  by_cases hf : f ∈ S
  · rw [dirichletRestriction_of_eq_zero ℰ F hf] at hy
    filter_upwards [hlsc f y hy] with g hg; exact hg.trans_le (le_dirichletRestriction ℰ F g)
  · rw [dirichletRestriction_of_ne_zero ℰ F hf] at hy
    filter_upwards [hS.isOpen_compl.mem_nhds hf] with g hg
    rw [dirichletRestriction_of_ne_zero ℰ F hg]; exact hy

/-- Imposing Dirichlet boundary conditions $\mathcal{E}_F$ on any subset $F \subseteq X$ preserves
the nonlinear resistance form axioms. -/
theorem isNonlinearResistanceForm_dirichletRestriction {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : IsNonlinearResistanceForm ℰ) (F : Set X) :
    IsNonlinearResistanceForm (dirichletRestriction ℰ F) where
  groundedConvex := dirichletRestriction_isGroundedConvex hℰ.groundedConvex F
  lowerSemicontinuous := dirichletRestriction_lowerSemicontinuous hℰ.lowerSemicontinuous F
  elementaryResistance_lt_top x y := by
    refine lt_of_le_of_lt ?_ (hℰ.elementaryResistance_lt_top x y)
    rw [elementaryResistance_apply, elementaryResistance_apply]
    exact iSup_mono fun f ↦ iSup_le fun hf ↦
      le_iSup_of_le ((le_dirichletRestriction ℰ F f).trans hf) le_rfl
  operatesOn {C} hC := (Convex.operatesOn_iff _ _).mpr fun f g ↦ by
    by_cases h1 : ∀ x ∈ F, (f + g) x = 0
    · by_cases h2 : ∀ x ∈ F, (f - g) x = 0
      · have h0 : ∀ x ∈ F, f x = 0 ∧ g x = 0 := fun x hx ↦ by
          have a := h1 x hx; have b := h2 x hx
          simp only [Pi.add_apply, Pi.sub_apply] at a b; exact ⟨by linarith, by linarith⟩
        rw [dirichletRestriction_of_eq_zero ℰ F fun x hx ↦ by
            simp [(h0 x hx).1, (h0 x hx).2, hC.map_zero],
          dirichletRestriction_of_eq_zero ℰ F fun x hx ↦ by
            simp [(h0 x hx).1, (h0 x hx).2, hC.map_zero],
          dirichletRestriction_of_eq_zero ℰ F h1, dirichletRestriction_of_eq_zero ℰ F h2]
        exact (Convex.operatesOn_iff _ _).mp (hℰ.operatesOn hC) f g
      · rw [dirichletRestriction_of_ne_zero ℰ F h2, add_top]; exact le_top
    · rw [dirichletRestriction_of_ne_zero ℰ F h1, top_add]; exact le_top

/-- When $F \ne \emptyset$, the kernel of `dirichletRestriction ℰ F` does not equal the constant
submodule $\mathbb{R} \cdot \mathbf{1}$. -/
theorem ker_dirichletRestriction_ne_constSubmodule {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) {F : Set X}
    (hF : F.Nonempty) :
    {f : X → ℝ | dirichletRestriction ℰ F f = 0} ≠ (constSubmodule X : Set (X → ℝ)) := by
  intro heq; obtain ⟨x₀, hx₀⟩ := hF
  have hmem : Function.const X (1 : ℝ) ∈ (constSubmodule X : Set (X → ℝ)) :=
    (mem_constSubmodule_iff _).mpr ⟨1, rfl⟩
  rw [← heq] at hmem; change dirichletRestriction ℰ F (Function.const X 1) = 0 at hmem
  rw [dirichletRestriction_of_ne_zero ℰ F (fun h ↦ one_ne_zero (h x₀ hx₀))] at hmem
  exact ENNReal.top_ne_zero hmem

/-- Every function in the effective domain $D(\mathcal{E}_F)$ vanishes identically on $F$, so
$D(\mathcal{E}_F)$ cannot separate distinct points of $F$. -/
theorem eq_on_of_mem_modularDomain_dirichletRestriction {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    {F : Set X} {f : X → ℝ} (hf : f ∈ Convex.modularDomain (dirichletRestriction ℰ F))
    {x y : X} (hx : x ∈ F) (hy : y ∈ F) : f x = f y := by
  have hlt : dirichletRestriction ℰ F f < ⊤ := (Convex.mem_modularDomain_iff _ f).mp hf
  have hf0 : ∀ z ∈ F, f z = 0 := by
    by_contra hnot; rw [dirichletRestriction_of_ne_zero ℰ F hnot] at hlt; exact lt_irrefl ⊤ hlt
  rw [hf0 x hx, hf0 y hy]

end QuadraticAndDirichlet

end Papers.arxiv_2507_03426
