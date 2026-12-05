module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10182.SecantLines

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure

/-!
# Quadric Ruling Lines and Exhaustive Classification of `VAL(L)`

This module completes Section 4 ("The case of lines") of Shkolnikov–Petrov (`arXiv:2503.10182`):

- **Lines contained in $Q(\mathbb{K})$** (`val_image_quadric_line`, p. 6): if a projective line
  $L \subset \mathbb{K}P^3$ lies entirely in $Q(\mathbb{K})$, then $\mathrm{VAL}(L)$ equals
  `quadricLineCone l` ($\{\infty\} \times l$) for a projective line $l \subset Q(\mathbb{C})$.
- **Projective Line–Quadric Trichotomy** (`projLine_quadric_trichotomy`): over any algebraically
  closed field $K$ of characteristic zero, every projective line in $\mathbb{P}(\mathrm{Mat}_2(K))$
  either lies inside $Q(K)$, meets $Q(K)$ in a single point, or meets $Q(K)$ in two distinct
  points.
- **Exhaustive Classification of `VAL(L)`** (`val_image_projLine_classification`): combining
  Theorems 1 and 2 with `val_image_quadric_line`, the image $\mathrm{VAL}(L)$ of any projective
  line $L \subset \mathbb{K}P^3$ falls into one of the five explicit cone shapes.
-/

namespace Papers.arxiv_2503_10182

open Matrix
open scoped LinearAlgebra.Projectivization

public section

/-! ### Part 1: Polymorphic Ruling Factorization on $Q(K)$ -/

private def outerProdK {K : Type*} [Field K] (u v : Fin 2 → K) : Mat2 K :=
  Matrix.of fun i j => u i * v j

@[simp]
private theorem outerProdK_apply {K : Type*} [Field K] (u v : Fin 2 → K) (i j : Fin 2) :
    outerProdK u v i j = u i * v j := rfl

private theorem outerProdK_smul_left {K : Type*} [Field K] (c : K) (u v : Fin 2 → K) :
    outerProdK (c • u) v = c • outerProdK u v := by
  ext i j; simp [mul_assoc]

private theorem outerProdK_smul_right {K : Type*} [Field K] (c : K) (u v : Fin 2 → K) :
    outerProdK u (c • v) = c • outerProdK u v := by
  ext i j; simp; ring

private theorem outerProdK_add_left {K : Type*} [Field K] (u₁ u₂ v : Fin 2 → K) :
    outerProdK (u₁ + u₂) v = outerProdK u₁ v + outerProdK u₂ v := by
  ext i j; simp [add_mul]

private theorem outerProdK_add_right {K : Type*} [Field K] (u v₁ v₂ : Fin 2 → K) :
    outerProdK u (v₁ + v₂) = outerProdK u v₁ + outerProdK u v₂ := by
  ext i j; simp [mul_add]

private theorem det_outerProdK {K : Type*} [Field K] (u v : Fin 2 → K) :
    (outerProdK u v).det = 0 := by
  simp [Matrix.det_fin_two]; ring

private theorem det_outerProdK_add {K : Type*} [Field K] (u₁ v₁ u₂ v₂ : Fin 2 → K) :
    (outerProdK u₁ v₁ + outerProdK u₂ v₂).det =
      (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by
  simp [Matrix.det_fin_two]; ring

private theorem outerProdK_ne_zero {K : Type*} [Field K] {u v : Fin 2 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) : outerProdK u v ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hij := congrArg (fun M : Mat2 K => M i j) h0
  simp only [outerProdK_apply, Matrix.zero_apply, mul_eq_zero] at hij
  exact hij.elim hi hj

private theorem exists_outerProdK_of_det_zero {K : Type*} [Field K] {B : Mat2 K}
    (hB : B ≠ 0) (hdet : B.det = 0) :
    ∃ u v : Fin 2 → K, u ≠ 0 ∧ v ≠ 0 ∧ B = outerProdK u v := by
  rw [Matrix.det_fin_two] at hdet
  have hex : ∃ i j : Fin 2, B i j ≠ 0 := by
    by_contra h; push Not at h; exact hB (by ext i j; exact h i j)
  rcases hex with ⟨i, j, hij⟩
  refine ⟨fun r => B r j, fun s => B i s / B i j, fun hu => hij (congrFun hu i), fun hv => ?_, ?_⟩
  · have := congrFun hv j; simp [div_self hij] at this
  · ext r s
    simp only [outerProdK_apply]
    rw [← mul_div_assoc, eq_div_iff hij]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    all_goals first | ring1 | linear_combination hdet | linear_combination -hdet

private theorem exists_smul_eq_of_det2_zero {K : Type*} [Field K] {u₁ u₂ : Fin 2 → K}
    (hu₁ : u₁ ≠ 0) (h : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0) :
    ∃ c : K, u₂ = c • u₁ := by
  by_cases h0 : u₁ 0 = 0
  · have h1 : u₁ 1 ≠ 0 := fun h1 => hu₁ (by ext i; fin_cases i <;> assumption)
    have hu₂0 : u₂ 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left h1
    refine ⟨u₂ 1 / u₁ 1, ?_⟩
    ext i; fin_cases i
    · change u₂ 0 = (u₂ 1 / u₁ 1) * u₁ 0; simp [h0, hu₂0]
    · change u₂ 1 = (u₂ 1 / u₁ 1) * u₁ 1; simp [div_mul_cancel₀ _ h1]
  · refine ⟨u₂ 0 / u₁ 0, ?_⟩
    ext i; fin_cases i
    · change u₂ 0 = (u₂ 0 / u₁ 0) * u₁ 0; simp [div_mul_cancel₀ _ h0]
    · change u₂ 1 = (u₂ 0 / u₁ 0) * u₁ 1; field_simp [h0]; linear_combination h

private theorem exists_lin_comb_fin2K {K : Type*} [Field K] {w₁ w₂ : Fin 2 → K}
    (hdet : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 ≠ 0) (w : Fin 2 → K) :
    ∃ α β : K, α • w₁ + β • w₂ = w := by
  let d := w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0
  refine ⟨(w 0 * w₂ 1 - w 1 * w₂ 0) / d, (w₁ 0 * w 1 - w₁ 1 * w 0) / d, ?_⟩
  ext i; fin_cases i
  · change ((w 0 * w₂ 1 - w 1 * w₂ 0) / d) * w₁ 0 +
      ((w₁ 0 * w 1 - w₁ 1 * w 0) / d) * w₂ 0 = w 0
    field_simp [d, hdet]; ring
  · change ((w 0 * w₂ 1 - w 1 * w₂ 0) / d) * w₁ 1 +
      ((w₁ 0 * w 1 - w₁ 1 * w 0) / d) * w₂ 1 = w 1
    field_simp [d, hdet]; ring
private theorem line_subset_quadric_rulingK {K : Type*} [Field K]
    {L : Projectivization.Subspace K (Mat2 K)}
    (hL : IsProjLine K L) (hsub : (L : Set (ℙ K (Mat2 K))) ⊆ quadric K) :
    (∃ (u : Fin 2 → K) (hu : u ≠ 0), ∀ x : ℙ K (Mat2 K),
      x ∈ L ↔ ∃ (v : Fin 2 → K) (hv : v ≠ 0),
        x = Projectivization.mk K (outerProdK u v) (outerProdK_ne_zero hu hv)) ∨
    (∃ (v : Fin 2 → K) (hv : v ≠ 0), ∀ x : ℙ K (Mat2 K),
      x ∈ L ↔ ∃ (u : Fin 2 → K) (hu : u ≠ 0),
        x = Projectivization.mk K (outerProdK u v) (outerProdK_ne_zero hu hv)) := by
  let b : Module.Basis (Fin 2) K L.submodule :=
    Module.finBasisOfFinrankEq K L.submodule ((isProjLine_iff K L).mp hL)
  let A : Mat2 K := (b 0 : Mat2 K)
  let B : Mat2 K := (b 1 : Mat2 K)
  have hli : ∀ α β : K, α • A + β • B = 0 → α = 0 ∧ β = 0 := fun α β h => by
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent ![α, β]
    have hsum : ∑ i : Fin 2, ![α, β] i • b i = 0 := by
      rw [Fin.sum_univ_two]; exact Subtype.ext h
    exact ⟨hlin hsum 0, hlin hsum 1⟩
  have hA_ne : A ≠ 0 := fun h0 => one_ne_zero (hli 1 0 (by simp [h0])).1
  have hB_ne : B ≠ 0 := fun h0 => one_ne_zero (hli 0 1 (by simp [h0])).2
  have hmem_det : ∀ {M : Mat2 K}, M ∈ L.submodule → M.det = 0 := fun {M} hM => by
    by_cases hM0 : M = 0
    · simp [hM0]
    · exact (mem_quadric_mk_iff hM0).mp
        (hsub ((Projectivization.Subspace.mem_submodule_iff L hM0).mp hM))
  have hspan : ∀ M : Mat2 K, M ∈ L.submodule ↔ ∃ α β : K, α • A + β • B = M := fun M => by
    refine ⟨fun hM => ?_, fun ⟨α, β, h⟩ => h ▸ L.submodule.add_mem
      (L.submodule.smul_mem α (b 0).2) (L.submodule.smul_mem β (b 1).2)⟩
    have hrepr := b.sum_repr ⟨M, hM⟩
    rw [Fin.sum_univ_two] at hrepr
    exact ⟨(b.repr ⟨M, hM⟩) 0, (b.repr ⟨M, hM⟩) 1, congrArg Subtype.val hrepr⟩
  obtain ⟨u₁, v₁, hu₁, hv₁, hA_eq⟩ := exists_outerProdK_of_det_zero hA_ne (hmem_det (b 0).2)
  obtain ⟨u₂, v₂, _, _, hB_eq⟩ := exists_outerProdK_of_det_zero hB_ne (hmem_det (b 1).2)
  have hdetAB : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 := by
    rw [← det_outerProdK_add, ← hA_eq, ← hB_eq]
    exact hmem_det (L.submodule.add_mem (b 0).2 (b 1).2)
  have hmem_rep : ∀ x : ℙ K (Mat2 K), x ∈ L ↔ x.rep ∈ L.submodule := fun x => by
    rw [Projectivization.Subspace.mem_submodule_iff L x.rep_ne_zero, Projectivization.mk_rep]
  rcases mul_eq_zero.mp hdetAB with hu_det | hv_det
  · left
    obtain ⟨c, hc⟩ := exists_smul_eq_of_det2_zero hu₁ hu_det
    let v₂' : Fin 2 → K := c • v₂
    have hB_eq' : B = outerProdK u₁ v₂' := by
      rw [hB_eq, hc, outerProdK_smul_left, ← outerProdK_smul_right]
    have hv_indep : v₁ 0 * v₂' 1 - v₁ 1 * v₂' 0 ≠ 0 := fun h0 => by
      obtain ⟨d, hd⟩ := exists_smul_eq_of_det2_zero hv₁ h0
      exact one_ne_zero
        (hli (-d) 1 (by rw [hA_eq, hB_eq', hd, outerProdK_smul_right]; ext i j; simp)).2
    refine ⟨u₁, hu₁, fun x => ?_⟩
    rw [hmem_rep, hspan]
    constructor
    · rintro ⟨α, β, hcomb⟩
      let v : Fin 2 → K := α • v₁ + β • v₂'
      have hexp : outerProdK u₁ v = x.rep := by
        rw [outerProdK_add_right, outerProdK_smul_right, outerProdK_smul_right,
          ← hA_eq, ← hB_eq', hcomb]
      have hv_ne : v ≠ 0 := fun hv0 => x.rep_ne_zero (by rw [← hexp, hv0]; ext i j; simp)
      refine ⟨v, hv_ne, ?_⟩
      rw [← Projectivization.mk_rep x, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by rw [one_smul, hexp]⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨α, β, hαβ⟩ := exists_lin_comb_fin2K hv_indep v
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K (outerProdK u₁ v)
        (outerProdK_ne_zero hu₁ hv)
      refine ⟨(u : K) * α, (u : K) * β, ?_⟩
      rw [← hu, Units.smul_def, ← hαβ, outerProdK_add_right, outerProdK_smul_right,
        outerProdK_smul_right, smul_add, smul_smul, smul_smul, hA_eq, hB_eq']
  · right
    obtain ⟨c, hc⟩ := exists_smul_eq_of_det2_zero hv₁ hv_det
    let u₂' : Fin 2 → K := c • u₂
    have hB_eq' : B = outerProdK u₂' v₁ := by
      rw [hB_eq, hc, outerProdK_smul_right, ← outerProdK_smul_left]
    have hu_indep : u₁ 0 * u₂' 1 - u₁ 1 * u₂' 0 ≠ 0 := fun h0 => by
      obtain ⟨d, hd⟩ := exists_smul_eq_of_det2_zero hu₁ h0
      exact one_ne_zero
        (hli (-d) 1 (by rw [hA_eq, hB_eq', hd, outerProdK_smul_left]; ext i j; simp)).2
    refine ⟨v₁, hv₁, fun x => ?_⟩
    rw [hmem_rep, hspan]
    constructor
    · rintro ⟨α, β, hcomb⟩
      let u : Fin 2 → K := α • u₁ + β • u₂'
      have hexp : outerProdK u v₁ = x.rep := by
        rw [outerProdK_add_left, outerProdK_smul_left, outerProdK_smul_left,
          ← hA_eq, ← hB_eq', hcomb]
      have hu_ne : u ≠ 0 := fun hu0 => x.rep_ne_zero (by rw [← hexp, hu0]; ext i j; simp)
      refine ⟨u, hu_ne, ?_⟩
      rw [← Projectivization.mk_rep x, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by rw [one_smul, hexp]⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨α, β, hαβ⟩ := exists_lin_comb_fin2K hu_indep u
      obtain ⟨w, hw⟩ := Projectivization.exists_smul_eq_mk_rep K (outerProdK u v₁)
        (outerProdK_ne_zero hu hv₁)
      refine ⟨(w : K) * α, (w : K) * β, ?_⟩
      rw [← hw, Units.smul_def, ← hαβ, outerProdK_add_left, outerProdK_smul_left,
        outerProdK_smul_left, smul_add, smul_smul, smul_smul, hA_eq, hB_eq']

/-! ### Part 2: Valuation of Projective Lines Contained in $Q(\mathbb{K})$ -/

private theorem coeff_neg_eq_zero_of_topExp_lt {x : PuiseuxC} (_hx : x ≠ 0) {r : ℚ}
    (hlt : puiseuxTopExp x < r) :
    (x : HahnSeries ℚ ℂ).coeff (-r) = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [puiseuxTopExp_def] at hlt
  linarith

private noncomputable def puiseuxVecLead (u : Fin 2 → PuiseuxC) : Fin 2 → ℂ :=
  fun i => matLead (outerProdK u ![1, 0]) i 0

private theorem puiseuxVecLead_spec {u : Fin 2 → PuiseuxC} (hu : u ≠ 0) :
    let U := outerProdK u ![1, 0]
    puiseuxVecLead u ≠ 0 ∧
      (∀ i : Fin 2, u i = 0 ∨ (u i ≠ 0 ∧ puiseuxTopExp (u i) ≤ matTopExp U)) ∧
      (∀ i : Fin 2, puiseuxVecLead u i = (u i : HahnSeries ℚ ℂ).coeff (-matTopExp U)) := by
  intro U
  have h10_ne : (![(1 : PuiseuxC), 0] : Fin 2 → PuiseuxC) ≠ 0 := fun h0 => by
    have h1 := congrFun h0 0; simp at h1
  have hU_ne : U ≠ 0 := outerProdK_ne_zero hu h10_ne
  have hU_col1 : ∀ i : Fin 2, U i 1 = 0 := fun i => by simp [U]
  have hU_col0 : ∀ i : Fin 2, U i 0 = u i := fun i => by simp [U]
  have hlead_ne : puiseuxVecLead u ≠ 0 := by
    intro h0
    apply matLead_ne_zero hU_ne
    ext i j; fin_cases j
    · exact congrFun h0 i
    · simp only [Fin.mk_one, Matrix.zero_apply, matLead_apply, hU_col1 i,
        ZeroMemClass.coe_zero, HahnSeries.coeff_zero]
  refine ⟨hlead_ne, fun i => ?_, fun i => ?_⟩
  · by_cases hi : u i = 0
    · exact Or.inl hi
    · refine Or.inr ⟨hi, ?_⟩
      have hmin := matMinOrder_le_orderTop hU_ne i 0
      rw [hU_col0] at hmin
      have hlc : (u i : HahnSeries ℚ ℂ).coeff (u i : HahnSeries ℚ ℂ).order ≠ 0 := by
        rw [← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr (ZeroMemClass.coe_eq_zero.not.mpr hi)
      have hle_ord := HahnSeries.orderTop_le_of_coeff_ne_zero hlc
      have h1 : matMinOrder U ≤ (u i : HahnSeries ℚ ℂ).order :=
        WithTop.coe_le_coe.mp (le_trans hmin hle_ord)
      rw [puiseuxTopExp_def, matTopExp_def]; linarith
  · change matLead U i 0 = (u i : HahnSeries ℚ ℂ).coeff (-matTopExp U)
    rw [matLead_apply, hU_col0, matTopExp_def, neg_neg]

private theorem orderTop_ge_of_eq_zero_or_topExp_le {x : PuiseuxC} {m : ℚ}
    (h : x = 0 ∨ x ≠ 0 ∧ puiseuxTopExp x ≤ m) :
    ((-m : ℚ) : WithTop ℚ) ≤ (x : HahnSeries ℚ ℂ).orderTop := by
  rcases h with rfl | ⟨hx, hle⟩
  · simp
  · have hzc : (x : HahnSeries ℚ ℂ) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hx
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hzc)
    have hcu : (x : HahnSeries ℚ ℂ).coeff u ≠ 0 := fun h0 =>
      HahnSeries.orderTop_ne_of_coeff_eq_zero h0 hu.symm
    have h1 : (x : HahnSeries ℚ ℂ).order ≤ u := HahnSeries.order_le_of_coeff_ne_zero hcu
    rw [puiseuxTopExp_def] at hle
    rw [← hu]; exact WithTop.coe_le_coe.mpr (by linarith)

private theorem puiseuxVecLead_const {u₀ : Fin 2 → ℂ} (hu₀ : u₀ ≠ 0) :
    puiseuxVecLead (fun i => algebraMap ℂ PuiseuxC (u₀ i)) = u₀ := by
  let u : Fin 2 → PuiseuxC := fun i => algebraMap ℂ PuiseuxC (u₀ i)
  let U := outerProdK u ![1, 0]
  have hcoeff : ∀ i j : Fin 2, ((U i j : PuiseuxC) : HahnSeries ℚ ℂ).coeff (-(0 : ℚ)) =
      outerProd u₀ ![1, 0] i j := fun i j => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, U, u, outerProdK_apply, outerProd_apply,
        Matrix.cons_val_zero, mul_one, neg_zero]
      by_cases h0 : u₀ i = 0
      · simp [h0]
      · have hexp := puiseuxTopExp_algebraMap (u₀ i)
        have hlead := puiseuxLead_algebraMap (u₀ i)
        rw [puiseuxLead_def, hexp, neg_zero] at hlead
        exact hlead
    · simp [U]
  have hle : ∀ i j : Fin 2, U i j = 0 ∨ (U i j ≠ 0 ∧ puiseuxTopExp (U i j) ≤ 0) := fun i j => by
    fin_cases j
    · by_cases h0 : u₀ i = 0
      · exact Or.inl (by simp [U, u, h0])
      · refine Or.inr ⟨?_, ?_⟩
        · simp only [Fin.zero_eta, Fin.isValue, U, u, outerProdK_apply, Matrix.cons_val_zero,
            mul_one]
          intro hc
          have hl := congrArg puiseuxLead hc
          rw [puiseuxLead_algebraMap, puiseuxLead_def] at hl
          simp only [ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at hl
          exact h0 hl
        · simp only [Fin.zero_eta, Fin.isValue, U, u, outerProdK_apply, Matrix.cons_val_zero,
            mul_one, puiseuxTopExp_algebraMap, le_refl]
    · exact Or.inl (by simp [U])
  have h10_ne : (![(1 : ℂ), 0] : Fin 2 → ℂ) ≠ 0 := fun h0 => by
    have h1 := congrFun h0 0; simp at h1
  obtain ⟨_, _, hleadU⟩ :=
    matTopExp_and_matLead_of_coeff (outerProd_ne_zero hu₀ h10_ne)
      (fun i j => orderTop_ge_of_eq_zero_or_topExp_le (hle i j)) hcoeff
  ext i
  change matLead U i 0 = u₀ i
  rw [hleadU]; simp

private theorem matLead_outerProdK {u v : Fin 2 → PuiseuxC} (hu : u ≠ 0) (hv : v ≠ 0) :
    matLead (outerProdK u v) = outerProd (puiseuxVecLead u) (puiseuxVecLead v) := by
  obtain ⟨hu₀_ne, hu_le, hu_c⟩ := puiseuxVecLead_spec hu
  obtain ⟨hv₀_ne, hv_le, hv_c⟩ := puiseuxVecLead_spec hv
  set r₁ := matTopExp (outerProdK u ![1, 0])
  set r₂ := matTopExp (outerProdK v ![1, 0])
  have hle : ∀ i j : Fin 2, outerProdK u v i j = 0 ∨
      (outerProdK u v i j ≠ 0 ∧ puiseuxTopExp (outerProdK u v i j) ≤ r₁ + r₂) := fun i j => by
    simp only [outerProdK_apply]
    rcases hu_le i with hui0 | ⟨hui, hui_le⟩
    · exact Or.inl (by rw [hui0, zero_mul])
    · rcases hv_le j with hvj0 | ⟨hvj, hvj_le⟩
      · exact Or.inl (by rw [hvj0, mul_zero])
      · refine Or.inr ⟨mul_ne_zero hui hvj, ?_⟩
        rw [puiseuxTopExp_mul hui hvj]; linarith
  have hcoeff : ∀ i j : Fin 2, ((outerProdK u v i j : PuiseuxC) : HahnSeries ℚ ℂ).coeff
      (-(r₁ + r₂)) = outerProd (puiseuxVecLead u) (puiseuxVecLead v) i j := fun i j => by
    simp only [outerProdK_apply, outerProd_apply]
    rcases hu_le i with hui0 | ⟨hui, hui_le⟩
    · have hc0 : puiseuxVecLead u i = 0 := by rw [hu_c i, hui0]; simp
      rw [hui0, hc0, zero_mul, zero_mul, ZeroMemClass.coe_zero, HahnSeries.coeff_zero]
    · rcases hv_le j with hvj0 | ⟨hvj, hvj_le⟩
      · have hc0 : puiseuxVecLead v j = 0 := by rw [hv_c j, hvj0]; simp
        rw [hvj0, hc0, mul_zero, mul_zero, ZeroMemClass.coe_zero, HahnSeries.coeff_zero]
      · rcases lt_or_eq_of_le hui_le with hui_lt | hui_eq
        · have hc0 : puiseuxVecLead u i = 0 :=
            (hu_c i).trans (coeff_neg_eq_zero_of_topExp_lt hui hui_lt)
          have hlt_prod : puiseuxTopExp (u i * v j) < r₁ + r₂ := by
            rw [puiseuxTopExp_mul hui hvj]; linarith
          rw [coeff_neg_eq_zero_of_topExp_lt (mul_ne_zero hui hvj) hlt_prod, hc0, zero_mul]
        · rcases lt_or_eq_of_le hvj_le with hvj_lt | hvj_eq
          · have hc0 : puiseuxVecLead v j = 0 :=
              (hv_c j).trans (coeff_neg_eq_zero_of_topExp_lt hvj hvj_lt)
            have hlt_prod : puiseuxTopExp (u i * v j) < r₁ + r₂ := by
              rw [puiseuxTopExp_mul hui hvj]; linarith
            rw [coeff_neg_eq_zero_of_topExp_lt (mul_ne_zero hui hvj) hlt_prod, hc0, mul_zero]
          · have hexp_prod : puiseuxTopExp (u i * v j) = r₁ + r₂ := by
              rw [puiseuxTopExp_mul hui hvj, hui_eq, hvj_eq]
            have hlead_prod := puiseuxLead_mul (u i) (v j)
            rw [puiseuxLead_def, hexp_prod] at hlead_prod
            rw [hlead_prod, hu_c i, hv_c j, ← hui_eq, ← hvj_eq, ← puiseuxLead_def,
              ← puiseuxLead_def]
  exact (matTopExp_and_matLead_of_coeff (outerProd_ne_zero hu₀_ne hv₀_ne)
    (fun i j => orderTop_ge_of_eq_zero_or_topExp_le (hle i j)) hcoeff).2.2

/-- Valuation image of a projective line contained in $Q(\mathbb{K})$ (Section 4, p. 6):
if $L \subset Q(\mathbb{K})$, then $\mathrm{VAL}(L) = \{\infty\} \times l$ (`quadricLineCone l`)
for a projective line $l \subset Q(\mathbb{C})$. -/
theorem val_image_quadric_line (L : Projectivization.Subspace PuiseuxC (Mat2 PuiseuxC))
    (hL : IsProjLine PuiseuxC L) (hsub : (L : Set KP3) ⊆ quadric PuiseuxC) :
    ∃ l : Projectivization.Subspace ℂ (Mat2 ℂ),
      IsProjLine ℂ l ∧ (l : Set CP3) ⊆ quadric ℂ ∧
        VAL '' (L : Set KP3) = quadricLineCone l := by
  rcases line_subset_quadric_rulingK hL hsub with ⟨u, hu, hparam⟩ | ⟨v, hv, hparam⟩
  · set u₀ := puiseuxVecLead u
    have hu₀ : u₀ ≠ 0 := (puiseuxVecLead_spec hu).1
    let E₀ := outerProd u₀ ![1, 0]
    let E₁ := outerProd u₀ ![0, 1]
    have hli : ∀ c₁ c₂ : ℂ, c₁ • E₀ + c₂ • E₁ = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ h0 => by
      have h1 : outerProd u₀ ![c₁, c₂] = 0 := by
        ext i j; have hij := congrFun (congrFun h0 i) j
        fin_cases j <;> simp [E₀, E₁] at hij ⊢ <;> tauto
      have hc := (outerProd_eq_zero_iff u₀ ![c₁, c₂]).mp h1
      have hc0 := hc.resolve_left hu₀
      exact ⟨by simpa using congrFun hc0 (0 : Fin 2), by simpa using congrFun hc0 (1 : Fin 2)⟩
    let l := spanLine2 E₀ E₁
    have hl_sub : (l : Set CP3) ⊆ quadric ℂ := by
      intro x hx
      rcases (mem_spanLine2_iff_rep E₀ E₁ x).mp hx with ⟨c₁, c₂, hrep⟩
      have heq : c₁ • E₀ + c₂ • E₁ = outerProd u₀ ![c₁, c₂] := by
        ext i j; fin_cases j <;> simp [E₀, E₁] <;> ring
      rw [mem_quadric_iff, ← hrep, heq, det_outerProd]
    refine ⟨l, isProjLine_spanLine2 hli, hl_sub, ?_⟩
    ext z; simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hxL, rfl⟩
      obtain ⟨v, hv, rfl⟩ := (hparam x).mp hxL
      set v₀ := puiseuxVecLead v
      have hv₀ : v₀ ≠ 0 := (puiseuxVecLead_spec hv).1
      rw [VAL_mk_of_det_zero (outerProdK_ne_zero hu hv) (det_outerProdK u v)]
      refine ⟨⟨Projectivization.mk ℂ (outerProd u₀ v₀) (outerProd_ne_zero hu₀ hv₀),
        (mem_quadric_mk_iff _).mpr (det_outerProd _ _)⟩, ?_, ?_⟩
      · rw [mk_mem_spanLine2_iff]
        refine ⟨v₀ 0, v₀ 1, ?_⟩
        ext i j; fin_cases j <;> simp [E₀, E₁] <;> ring
      · congr 1; apply Subtype.ext; dsimp only []
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨1, by rw [one_smul, matLead_outerProdK hu hv]⟩
    · rintro ⟨q, hql, rfl⟩
      rcases (mem_spanLine2_iff_rep E₀ E₁ q.1).mp hql with ⟨c₁, c₂, hrep⟩
      let v₀ : Fin 2 → ℂ := ![c₁, c₂]
      have hrep_op : outerProd u₀ v₀ = q.1.rep := by
        rw [← hrep]; ext i j; fin_cases j <;> simp [E₀, E₁, v₀] <;> ring
      have hv₀ : v₀ ≠ 0 := fun h0 => q.1.rep_ne_zero (by rw [← hrep_op, h0]; simp)
      let v : Fin 2 → PuiseuxC := fun j => algebraMap ℂ PuiseuxC (v₀ j)
      have hv : v ≠ 0 := fun h0 => by
        have := puiseuxVecLead_const hv₀
        have hv0_lead : puiseuxVecLead v = 0 := by ext j; rw [h0]; simp [puiseuxVecLead]
        exact hv₀ (this.symm.trans hv0_lead)
      refine ⟨_, (hparam _).mpr ⟨v, hv, rfl⟩, ?_⟩
      rw [VAL_mk_of_det_zero (outerProdK_ne_zero hu hv) (det_outerProdK u v)]
      congr 1; apply Subtype.ext; dsimp only []
      rw [← Projectivization.mk_rep q.1, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by rw [one_smul, ← hrep_op, matLead_outerProdK hu hv, puiseuxVecLead_const hv₀]⟩
  · set v₀ := puiseuxVecLead v
    have hv₀ : v₀ ≠ 0 := (puiseuxVecLead_spec hv).1
    let F₀ := outerProd ![1, 0] v₀
    let F₁ := outerProd ![0, 1] v₀
    have hli : ∀ c₁ c₂ : ℂ, c₁ • F₀ + c₂ • F₁ = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ h0 => by
      have h1 : outerProd ![c₁, c₂] v₀ = 0 := by
        ext i j; have hij := congrFun (congrFun h0 i) j
        fin_cases i <;> simp [F₀, F₁] at hij ⊢ <;> tauto
      have hc := (outerProd_eq_zero_iff ![c₁, c₂] v₀).mp h1
      have hc0 := hc.resolve_right hv₀
      exact ⟨by simpa using congrFun hc0 (0 : Fin 2), by simpa using congrFun hc0 (1 : Fin 2)⟩
    let l := spanLine2 F₀ F₁
    have hl_sub : (l : Set CP3) ⊆ quadric ℂ := by
      intro x hx
      rcases (mem_spanLine2_iff_rep F₀ F₁ x).mp hx with ⟨c₁, c₂, hrep⟩
      have heq : c₁ • F₀ + c₂ • F₁ = outerProd ![c₁, c₂] v₀ := by
        ext i j; fin_cases i <;> simp [F₀, F₁]
      rw [mem_quadric_iff, ← hrep, heq, det_outerProd]
    refine ⟨l, isProjLine_spanLine2 hli, hl_sub, ?_⟩
    ext z; simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hxL, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (hparam x).mp hxL
      set u₀ := puiseuxVecLead u
      have hu₀ : u₀ ≠ 0 := (puiseuxVecLead_spec hu).1
      rw [VAL_mk_of_det_zero (outerProdK_ne_zero hu hv) (det_outerProdK u v)]
      refine ⟨⟨Projectivization.mk ℂ (outerProd u₀ v₀) (outerProd_ne_zero hu₀ hv₀),
        (mem_quadric_mk_iff _).mpr (det_outerProd _ _)⟩, ?_, ?_⟩
      · rw [mk_mem_spanLine2_iff]
        refine ⟨u₀ 0, u₀ 1, ?_⟩
        ext i j; fin_cases i <;> simp [F₀, F₁]
      · congr 1; apply Subtype.ext; dsimp only []
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨1, by rw [one_smul, matLead_outerProdK hu hv]⟩
    · rintro ⟨q, hql, rfl⟩
      rcases (mem_spanLine2_iff_rep F₀ F₁ q.1).mp hql with ⟨c₁, c₂, hrep⟩
      let u₀ : Fin 2 → ℂ := ![c₁, c₂]
      have hrep_op : outerProd u₀ v₀ = q.1.rep := by
        rw [← hrep]; ext i j; fin_cases i <;> simp [F₀, F₁, u₀]
      have hu₀ : u₀ ≠ 0 := fun h0 => q.1.rep_ne_zero (by rw [← hrep_op, h0]; simp)
      let u : Fin 2 → PuiseuxC := fun i => algebraMap ℂ PuiseuxC (u₀ i)
      have hu : u ≠ 0 := fun h0 => by
        have := puiseuxVecLead_const hu₀
        have hu0_lead : puiseuxVecLead u = 0 := by ext i; rw [h0]; simp [puiseuxVecLead]
        exact hu₀ (this.symm.trans hu0_lead)
      refine ⟨_, (hparam _).mpr ⟨u, hu, rfl⟩, ?_⟩
      rw [VAL_mk_of_det_zero (outerProdK_ne_zero hu hv) (det_outerProdK u v)]
      congr 1; apply Subtype.ext; dsimp only []
      rw [← Projectivization.mk_rep q.1, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by rw [one_smul, ← hrep_op, matLead_outerProdK hu hv, puiseuxVecLead_const hu₀]⟩

/-! ### Part 3: Projective Line–Quadric Trichotomy and Exhaustive Classification -/

/-- Over any algebraically closed field $K$ of characteristic zero, every projective line
$L \subset \mathbb{P}(\mathrm{Mat}_2(K))$ either lies inside $Q(K)$, meets $Q(K)$ in a single
point, or meets $Q(K)$ in two distinct points. -/
theorem projLine_quadric_trichotomy {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (L : Projectivization.Subspace K (Mat2 K)) (hL : IsProjLine K L) :
    (L : Set (ℙ K (Mat2 K))) ⊆ quadric K ∨
    (∃ pK : ℙ K (Mat2 K), (L : Set (ℙ K (Mat2 K))) ∩ quadric K = {pK}) ∨
    (∃ pK qK : ℙ K (Mat2 K), pK ≠ qK ∧ (L : Set (ℙ K (Mat2 K))) ∩ quadric K = {pK, qK}) := by
  let b : Module.Basis (Fin 2) K L.submodule :=
    Module.finBasisOfFinrankEq K L.submodule ((isProjLine_iff K L).mp hL)
  let M₁ : Mat2 K := (b 0 : Mat2 K)
  let M₂ : Mat2 K := (b 1 : Mat2 K)
  have hli : ∀ u v : K, u • M₁ + v • M₂ = 0 → u = 0 ∧ v = 0 := fun u v h => by
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent ![u, v]
    have hsum : ∑ i : Fin 2, ![u, v] i • b i = 0 := by
      rw [Fin.sum_univ_two]; exact Subtype.ext h
    exact ⟨hlin hsum 0, hlin hsum 1⟩
  have hM₁ : M₁ ≠ 0 := left_ne_zero_of_li hli
  have hmk_mem : ∀ {M : Mat2 K} (hM : M ≠ 0) {u v : K}, u • M₁ + v • M₂ = M →
      Projectivization.mk K M hM ∈ L := fun {M} hM {u v} huv =>
    (Projectivization.Subspace.mem_submodule_iff L hM).mp
      (huv ▸ L.submodule.add_mem (L.submodule.smul_mem u (b 0).2) (L.submodule.smul_mem v (b 1).2))
  have hspan_rep : ∀ x : ℙ K (Mat2 K), x ∈ L → ∃ u v : K, u • M₁ + v • M₂ = x.rep :=
    fun x hx => by
      have hx' : x.rep ∈ L.submodule :=
        (Projectivization.Subspace.mem_submodule_iff L x.rep_ne_zero).mpr
          ((Projectivization.mk_rep x).symm ▸ hx)
      have hrepr := b.sum_repr ⟨x.rep, hx'⟩
      rw [Fin.sum_univ_two] at hrepr
      exact ⟨(b.repr ⟨x.rep, hx'⟩) 0, (b.repr ⟨x.rep, hx'⟩) 1, congrArg Subtype.val hrepr⟩
  let P : K → ℙ K (Mat2 K) := fun r =>
    Projectivization.mk K (r • M₁ + M₂) (smul_add_right_ne_zero_of_li hli r)
  have hP_mem : ∀ r : K, P r ∈ L := fun r =>
    hmk_mem (smul_add_right_ne_zero_of_li hli r) (u := r) (v := 1) (by rw [one_smul])
  have hM₁_mem : Projectivization.mk K M₁ hM₁ ∈ L :=
    hmk_mem hM₁ (u := 1) (v := 0) (by simp)
  have heq_M₁ : ∀ {x : ℙ K (Mat2 K)} {u v : K}, u • M₁ + v • M₂ = x.rep →
      (x = Projectivization.mk K M₁ hM₁ ↔ v = 0) := fun {x u v} huv => by
    constructor
    · intro hx
      have hm := (Projectivization.mk_rep x).trans hx
      rw [Projectivization.mk_eq_mk_iff] at hm
      rcases hm with ⟨w, hw⟩
      rw [Units.smul_def, ← huv] at hw
      have h0 : (u - (w : K)) • M₁ + v • M₂ = 0 := by
        rw [sub_smul, ← sub_eq_zero.mpr hw.symm]; abel
      exact (hli _ _ h0).2
    · intro hv0
      rw [hv0, zero_smul, add_zero] at huv
      have hu : u ≠ 0 := fun hu0 => x.rep_ne_zero (by rw [← huv, hu0, zero_smul])
      rw [← Projectivization.mk_rep x, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 u hu, by rw [Units.smul_def, Units.val_mk0, huv]⟩
  have heq_P : ∀ (r : K) {x : ℙ K (Mat2 K)} {u v : K}, u • M₁ + v • M₂ = x.rep →
      (x = P r ↔ u = r * v) := fun r {x u v} huv => by
    constructor
    · intro hx
      have hm := (Projectivization.mk_rep x).trans hx
      rw [Projectivization.mk_eq_mk_iff] at hm
      rcases hm with ⟨w, hw⟩
      rw [Units.smul_def, smul_add, ← huv] at hw
      have h0 : (u - (w : K) * r) • M₁ + (v - (w : K)) • M₂ = 0 := by
        rw [sub_smul, sub_smul, mul_smul, ← sub_eq_zero.mpr hw.symm]; abel
      obtain ⟨hu0, hv0⟩ := hli _ _ h0
      rw [sub_eq_zero.mp hu0, sub_eq_zero.mp hv0, mul_comm]
    · intro hurv
      have hv_eq : v • (r • M₁ + M₂) = x.rep := by
        rw [smul_add, smul_smul, mul_comm, ← hurv, huv]
      have hv : v ≠ 0 := fun hv0 => x.rep_ne_zero (by rw [← hv_eq, hv0, zero_smul])
      rw [← Projectivization.mk_rep x, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 v hv, by rw [Units.smul_def, Units.val_mk0, hv_eq]⟩
  have hP_ne_M₁ : ∀ r : K, Projectivization.mk K M₁ hM₁ ≠ P r := fun r heq => by
    have hm := heq.symm
    rw [Projectivization.mk_eq_mk_iff] at hm
    rcases hm with ⟨w, hw⟩
    rw [Units.smul_def] at hw
    have h0 : (r - (w : K)) • M₁ + (1 : K) • M₂ = 0 := by
      rw [sub_smul, one_smul, ← sub_eq_zero.mpr hw.symm]; abel
    exact one_ne_zero (hli _ _ h0).2
  set a := M₁.det
  set c := M₂.det
  set b₀ := M₁ 0 0 * M₂ 1 1 + M₂ 0 0 * M₁ 1 1 - M₁ 0 1 * M₂ 1 0 - M₂ 0 1 * M₁ 1 0
  have hdet_uv : ∀ u v : K, (u • M₁ + v • M₂).det = a * u ^ 2 + b₀ * u * v + c * v ^ 2 := by
    intro u v; dsimp [a, b₀, c]; simp [Matrix.det_fin_two]; ring
  by_cases hall0 : a = 0 ∧ b₀ = 0 ∧ c = 0
  · left
    intro x hx
    obtain ⟨u, v, huv⟩ := hspan_rep x hx
    rw [mem_quadric_iff, ← huv, hdet_uv, hall0.1, hall0.2.1, hall0.2.2]; ring
  · by_cases hdisc : b₀ ^ 2 - 4 * a * c = 0
    · right; left
      by_cases ha : a = 0
      · have hb₀0 : b₀ = 0 := sq_eq_zero_iff.mp (by linear_combination hdisc + 4 * c * ha)
        have hc_ne : c ≠ 0 := fun hc0 => hall0 ⟨ha, hb₀0, hc0⟩
        refine ⟨Projectivization.mk K M₁ hM₁, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
        refine ⟨fun ⟨hxL, hdet⟩ => ?_, fun h => h ▸ ⟨hM₁_mem, (mem_quadric_mk_iff hM₁).mpr ha⟩⟩
        obtain ⟨u, v, huv⟩ := hspan_rep x hxL
        rw [mem_quadric_iff, ← huv, hdet_uv, ha, hb₀0] at hdet
        have hv0 : v = 0 := sq_eq_zero_iff.mp
          ((mul_eq_zero.mp (by linear_combination hdet)).resolve_left hc_ne)
        exact (heq_M₁ huv).mpr hv0
      · let r := -(b₀ / (2 * a))
        have h2 : (2 : K) ≠ 0 := two_ne_zero
        have hfac : ∀ u v : K, a * u ^ 2 + b₀ * u * v + c * v ^ 2 = a * (u - r * v) ^ 2 := by
          intro u v; dsimp [r]; field_simp [ha, h2]; linear_combination -v ^ 2 * hdisc
        refine ⟨P r, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hxL, hdet⟩
          obtain ⟨u, v, huv⟩ := hspan_rep x hxL
          rw [mem_quadric_iff, ← huv, hdet_uv, hfac] at hdet
          have hurv : u = r * v :=
            sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hdet).resolve_left ha))
          exact (heq_P r huv).mpr hurv
        · rintro rfl
          refine ⟨hP_mem r, (mem_quadric_mk_iff _).mpr ?_⟩
          have hd := hdet_uv r 1
          rw [one_smul] at hd; rw [hd, hfac]; ring
    · right; right
      by_cases ha : a = 0
      · have hb₀ : b₀ ≠ 0 := fun hb₀0 => hdisc (by rw [ha, hb₀0]; ring)
        let r := -(c / b₀)
        have hfac : ∀ u v : K, a * u ^ 2 + b₀ * u * v + c * v ^ 2 = v * b₀ * (u - r * v) := by
          intro u v; rw [ha]; dsimp [r]; field_simp [hb₀]; ring
        refine ⟨Projectivization.mk K M₁ hM₁, P r, hP_ne_M₁ r, ?_⟩
        ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨hxL, hdet⟩
          obtain ⟨u, v, huv⟩ := hspan_rep x hxL
          rw [mem_quadric_iff, ← huv, hdet_uv, hfac] at hdet
          rcases mul_eq_zero.mp hdet with hvb0 | hurv
          · exact Or.inl ((heq_M₁ huv).mpr ((mul_eq_zero.mp hvb0).resolve_right hb₀))
          · exact Or.inr ((heq_P r huv).mpr (sub_eq_zero.mp hurv))
        · rintro (rfl | rfl)
          · exact ⟨hM₁_mem, (mem_quadric_mk_iff hM₁).mpr ha⟩
          · refine ⟨hP_mem r, (mem_quadric_mk_iff _).mpr ?_⟩
            have hd := hdet_uv r 1
            rw [one_smul] at hd; rw [hd, hfac]; ring
      · obtain ⟨δ, hδ_sq⟩ :=
          IsAlgClosed.exists_pow_nat_eq (b₀ ^ 2 - 4 * a * c) (by norm_num : 0 < 2)
        have hδ_ne : δ ≠ 0 := fun h0 => hdisc (by rw [← hδ_sq, h0, zero_pow (by norm_num)])
        have h2 : (2 : K) ≠ 0 := two_ne_zero
        let r₁ := (-b₀ + δ) / (2 * a)
        let r₂ := (-b₀ - δ) / (2 * a)
        have hr_ne : r₁ ≠ r₂ := fun heq => by
          have h1 : 2 * δ = 0 := by
            have := congrArg ((2 * a) * ·) heq
            dsimp [r₁, r₂] at this
            rw [mul_div_cancel₀ _ (mul_ne_zero h2 ha),
              mul_div_cancel₀ _ (mul_ne_zero h2 ha)] at this
            linear_combination this
          exact mul_ne_zero h2 hδ_ne h1
        have hfac : ∀ u v : K,
            a * u ^ 2 + b₀ * u * v + c * v ^ 2 = a * (u - r₁ * v) * (u - r₂ * v) := by
          intro u v; dsimp only [r₁, r₂]; field_simp [ha, h2]; linear_combination v ^ 2 * hδ_sq
        refine ⟨P r₁, P r₂, fun h => hr_ne (spanLine_param_unique hli h), ?_⟩
        ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨hxL, hdet⟩
          obtain ⟨u, v, huv⟩ := hspan_rep x hxL
          rw [mem_quadric_iff, ← huv, hdet_uv, hfac] at hdet
          rcases mul_eq_zero.mp hdet with ha1 | hur2
          · exact Or.inl ((heq_P r₁ huv).mpr
              (sub_eq_zero.mp ((mul_eq_zero.mp ha1).resolve_left ha)))
          · exact Or.inr ((heq_P r₂ huv).mpr (sub_eq_zero.mp hur2))
        · rintro (rfl | rfl)
          · refine ⟨hP_mem r₁, (mem_quadric_mk_iff _).mpr ?_⟩
            have hd := hdet_uv r₁ 1
            rw [one_smul] at hd; rw [hd, hfac]; ring
          · refine ⟨hP_mem r₂, (mem_quadric_mk_iff _).mpr ?_⟩
            have hd := hdet_uv r₂ 1
            rw [one_smul] at hd; rw [hd, hfac]; ring

/-- **Exhaustive Classification of `VAL(L)` for Projective Lines** (Section 4, combining
Theorems 1 and 2 with `val_image_quadric_line` and `projLine_quadric_trichotomy`):
for every projective line $L \subset \mathbb{K}P^3$, $\mathrm{VAL}(L)$ equals one of the five
explicit cone-image shapes (`quadricLineCone`, `tangentLineConePos`, `tangentLineConeZero`,
`secantLineConePos`, or `secantLineConeZero`). -/
theorem val_image_projLine_classification
    (L : Projectivization.Subspace PuiseuxC (Mat2 PuiseuxC))
    (hL : IsProjLine PuiseuxC L) :
    (∃ l : Projectivization.Subspace ℂ (Mat2 ℂ),
      IsProjLine ℂ l ∧ (l : Set CP3) ⊆ quadric ℂ ∧
        VAL '' (L : Set KP3) = quadricLineCone l) ∨
    (∃ (r : ℚ) (hr : 0 < r) (l : Projectivization.Subspace ℂ (Mat2 ℂ))
        (p : QuadricC) (σ : QuadricC → CircleBundle),
      IsProjLine ℂ l ∧ (l : Set CP3) ⊆ quadric ℂ ∧ p.1 ∈ l ∧
        (∀ x : QuadricC, x.1 ∈ l → x ≠ p → circleBundleProj (σ x) = x) ∧
        VAL '' (L : Set KP3) = tangentLineConePos r hr l p σ) ∨
    (∃ (l : Projectivization.Subspace ℂ (Mat2 ℂ)) (p : QuadricC),
      IsProjLine ℂ l ∧ (l : Set CP3) ∩ quadric ℂ = {p.1} ∧
        VAL '' (L : Set KP3) = tangentLineConeZero l p) ∨
    (∃ (r : ℚ) (hr : 0 < r) (l : Projectivization.Subspace ℂ (Mat2 ℂ))
        (p q : QuadricC) (σ : QuadricC → CircleBundle),
      IsProjLine ℂ l ∧ (l : Set CP3) ⊆ quadric ℂ ∧ p ≠ q ∧ p.1 ∈ l ∧ q.1 ∈ l ∧
        (∀ x : QuadricC, x.1 ∈ l → x ≠ p → x ≠ q → circleBundleProj (σ x) = x) ∧
        VAL '' (L : Set KP3) = secantLineConePos r hr l p q σ) ∨
    (∃ (l : Projectivization.Subspace ℂ (Mat2 ℂ)) (p q : QuadricC),
      IsProjLine ℂ l ∧ p ≠ q ∧ (l : Set CP3) ∩ quadric ℂ = {p.1, q.1} ∧
        VAL '' (L : Set KP3) = secantLineConeZero l p q) := by
  rcases projLine_quadric_trichotomy L hL with hquad | htan | hsec
  · exact Or.inl (val_image_quadric_line L hL hquad)
  · rcases val_image_tangent_line L hL htan with hpos | hzero
    · exact Or.inr (Or.inl hpos)
    · exact Or.inr (Or.inr (Or.inl hzero))
  · rcases val_image_secant_line L hL hsec with hspos | hszero | htpos | htzero
    · exact Or.inr (Or.inr (Or.inr (Or.inl hspos)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hszero)))
    · exact Or.inr (Or.inl htpos)
    · exact Or.inr (Or.inr (Or.inl htzero))

end

end Papers.arxiv_2503_10182
