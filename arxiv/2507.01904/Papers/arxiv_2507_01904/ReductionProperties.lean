module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. B. Alkalaev, Semyon Mandrygin,
   "Multipoint conformal integrals in $D$ dimensions. Part II: Polygons and basis functions",
   arXiv:2507.01904 (v2), https://arxiv.org/abs/2507.01904. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01904.BoxPentagon
public import Papers.arxiv_2507_01904.Hexagon

import Papers.arxiv_2507_01904.HexagonReconstruction

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

/-!
# Reduction Properties of Conformal Integrals, Basis Functions, and Reconstructions

Formalizes Sections 2.1, 3.4.2, and 4 of Alkalaev–Mandrygin (`arXiv:2507.01904v2`, `Arxiv_4.tex`):
1. Conformal integral reduction `\eqref{in_reduction}` and subset/tower reduction to
   `\eqref{star-triangle}`.
2. Chamber cardinality shift $L_n^{(j)} \to L_{n-1}^{(j)} = L_n^{(j)} - 1$, triangle-factor
   `\eqref{reduction_prefactors1}`, leg-factor `\eqref{reduction_prefactors2}`, and basis-function
   `\eqref{Phi_reduction}` reductions ($k \neq n$).
3. Exact vanishing at $a_n = 0$ and $a_n \to 0^+$ limit for $k = n$ (`Arxiv_4.tex:1127`).
4. Universal $n+1 \to n$ and explicit $n = 4 \to 3, 5 \to 4, 6 \to 5$ reconstruction reductions
   (and the role of $\langle 135\rangle$).
-/

public section

namespace Papers.arxiv_2507_01904

open Filter
open scoped Topology

/-! ### 1. Conformal Integral Reduction (`\eqref{in_reduction}`) -/

section IntegralReduction

/-- Propagator-power reduction at `Fin.last n` (`\eqref{in_reduction}`). -/
theorem conformalIntegral_reduction_last {D n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : a (Fin.last n) = 0) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) :
    conformalIntegral D (n + 1) a x =
      conformalIntegral D n (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
  rw [conformalIntegral_apply, conformalIntegral_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only; rw [Fin.prod_univ_castSucc, ha, neg_zero, Real.rpow_zero, mul_one]

/-- Subset propagator-power reduction along `ι : Fin m ↪ Fin n` when `a` vanishes outside
`Set.range ι`. -/
theorem conformalIntegral_reduction_subset {D m n : ℕ} (ι : Fin m ↪ Fin n) {a : Fin n → ℝ}
    (ha : ∀ j ∉ Set.range ι, a j = 0) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    conformalIntegral D n a x = conformalIntegral D m (a ∘ ι) (x ∘ ι) := by
  rw [conformalIntegral_apply, conformalIntegral_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  have hprod : (∏ j : Fin n, (‖x₀ - x j‖ ^ 2) ^ (-a j)) =
      ∏ j ∈ (Finset.univ : Finset (Fin m)).map ι, (‖x₀ - x j‖ ^ 2) ^ (-a j) :=
    (Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [ha j fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩),
        neg_zero, Real.rpow_zero]).symm
  rw [hprod, Finset.prod_map]; rfl

/-- Conformality weights `IsConformalWeights` are preserved along `ι` when `a` vanishes
outside `Set.range ι`. -/
theorem isConformalWeights_reduction_subset {D m n : ℕ} (ι : Fin m ↪ Fin n) {a : Fin n → ℝ}
    (ha_zero : ∀ j ∉ Set.range ι, a j = 0) (ha : IsConformalWeights (D := D) a) :
    IsConformalWeights (D := D) (a ∘ ι) := by
  rw [isConformalWeights_iff] at ha ⊢
  rw [← ha, (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
    ha_zero j fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)).symm,
    Finset.sum_map]; rfl

/-- Tower reduction down to the three-point star-triangle relation (`\eqref{star-triangle}`). -/
theorem conformalIntegral_reduction_to_three {D n : ℕ} (hD : 0 < D) (ι : Fin 3 ↪ Fin n)
    {a : Fin n → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin D)}
    (ha_zero : ∀ j ∉ Set.range ι, a j = 0) (ha : IsConformalWeights (D := D) a)
    (hx : Function.Injective (x ∘ ι)) (ha_pos : ∀ i, 0 < a (ι i))
    (ha_lt : ∀ i, a (ι i) < (D : ℝ) / 2) :
    conformalIntegral D n a x =
      triangleFactor (D : ℝ) (a ∘ ι) ⟨0, 1, 2, by decide, by decide⟩ *
        legFactor ⟨0, 1, 2, by decide, by decide⟩ (a ∘ ι) (x ∘ ι) := by
  rw [conformalIntegral_reduction_subset ι ha_zero x]
  exact (triangleFactor_mul_legFactor_three_eq_conformalIntegral hD hx ha_pos ha_lt
    (isConformalWeights_reduction_subset ι ha_zero ha)).symm

end IntegralReduction

/-! ### 2. Chambers, Triangle-Factors, Leg-Factors, and Basis Function Reductions -/

section FactorReduction

private theorem castSucc_eq_mk {n : ℕ} (t : OrderedTriple n) :
    t.castSucc = ⟨t.i.castSucc, t.j.castSucc, t.k.castSucc,
      Fin.castSucc_lt_castSucc_iff.mpr t.hij, Fin.castSucc_lt_castSucc_iff.mpr t.hjk⟩ := by
  apply OrderedTriple.toFinset_injective
  rw [OrderedTriple.castSucc_toFinset, OrderedTriple.toFinset_def, OrderedTriple.toFinset_def]
  simp [Finset.image_insert]

@[simp] theorem OrderedTriple.castSucc_i {n : ℕ} (t : OrderedTriple n) :
    t.castSucc.i = t.i.castSucc := congrArg OrderedTriple.i (castSucc_eq_mk t)
@[simp] theorem OrderedTriple.castSucc_j {n : ℕ} (t : OrderedTriple n) :
    t.castSucc.j = t.j.castSucc := congrArg OrderedTriple.j (castSucc_eq_mk t)
@[simp] theorem OrderedTriple.castSucc_k {n : ℕ} (t : OrderedTriple n) :
    t.castSucc.k = t.k.castSucc := congrArg OrderedTriple.k (castSucc_eq_mk t)

private theorem triple_castSucc_eq {n : ℕ} (t₀ : OrderedTriple n) (t : OrderedTriple (n + 1))
    (hi : t₀.i.castSucc = t.i) (hj : t₀.j.castSucc = t.j) (hk : t₀.k.castSucc = t.k) :
    t₀.castSucc = t :=
  OrderedTriple.ext (OrderedTriple.castSucc_i t₀ ▸ hi)
    (OrderedTriple.castSucc_j t₀ ▸ hj) (OrderedTriple.castSucc_k t₀ ▸ hk)

/-- Characterization of `(t.k : ℕ) + 1 < n + 1` as `t.k ≠ Fin.last n`. -/
theorem OrderedTriple.k_lt_last_iff {n : ℕ} (t : OrderedTriple (n + 1)) :
    (t.k : ℕ) + 1 < n + 1 ↔ t.k ≠ Fin.last n := by
  rw [ne_eq, Fin.ext_iff, Fin.val_last]; have hk := t.k.isLt; omega

/-- The last index `Fin.last n` is outside `t.toFinset` iff `t.k ≠ Fin.last n`. -/
theorem OrderedTriple.last_notMem_toFinset_iff {n : ℕ} (t : OrderedTriple (n + 1)) :
    Fin.last n ∉ t.toFinset ↔ t.k ≠ Fin.last n := by
  rw [OrderedTriple.mem_toFinset]
  have hi : (t.i : ℕ) < t.k := t.hik; have hj : (t.j : ℕ) < t.k := t.hjk; have hk := t.k.isLt
  refine ⟨fun h hlast ↦ h (Or.inr (Or.inr hlast.symm)), ?_⟩
  rintro h (h1 | h2 | h3)
  · have : (Fin.last n : Fin (n + 1)).1 = t.i.1 := congrArg Fin.val h1; simp at this; omega
  · have : (Fin.last n : Fin (n + 1)).1 = t.j.1 := congrArg Fin.val h2; simp at this; omega
  · exact h h3.symm

/-- Reduction of cyclic interval sums along `castSucc` when `a (Fin.last n) = 0`. -/
theorem cycIntervalSum_castSucc {n : ℕ} (t₀ : OrderedTriple n) {a : Fin (n + 1) → ℝ}
    (ha : a (Fin.last n) = 0) :
    cycIntervalSum a t₀.i.castSucc t₀.j.castSucc =
        cycIntervalSum (fun l ↦ a l.castSucc) t₀.i t₀.j ∧
      cycIntervalSum a t₀.j.castSucc t₀.k.castSucc =
        cycIntervalSum (fun l ↦ a l.castSucc) t₀.j t₀.k ∧
      cycIntervalSum a t₀.k.castSucc t₀.i.castSucc =
        cycIntervalSum (fun l ↦ a l.castSucc) t₀.k t₀.i := by
  let a₀ : Fin n → ℝ := fun l ↦ a l.castSucc
  have hIcc (u v : Fin n) (huv : u ≤ v) :
      cycIntervalSum a u.castSucc v.castSucc = cycIntervalSum a₀ u v := by
    rw [cycIntervalSum_of_le a (Fin.castSucc_le_castSucc_iff.mpr huv), cycIntervalSum_of_le a₀ huv]
    have himg : Finset.Icc u.castSucc v.castSucc = (Finset.Icc u v).image Fin.castSucc :=
      Finset.ext fun x ↦ by simp only [Finset.mem_Icc, Finset.mem_image]; exact
        ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x.1, lt_of_le_of_lt h2 v.isLt⟩, ⟨h1, h2⟩, Fin.ext rfl⟩,
          fun ⟨_, h, hx⟩ ↦ hx ▸ h⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
  have hki : cycIntervalSum a t₀.k.castSucc t₀.i.castSucc = cycIntervalSum a₀ t₀.k t₀.i := by
    rw [cycIntervalSum_of_lt a (Fin.castSucc_lt_castSucc_iff.mpr t₀.hik),
      cycIntervalSum_of_lt a₀ t₀.hik]
    have hIic : Finset.Iic t₀.i.castSucc = (Finset.Iic t₀.i).image Fin.castSucc :=
      Finset.ext fun x ↦ by simp only [Finset.mem_Iic, Finset.mem_image]; exact
        ⟨fun h ↦ ⟨⟨x.1, lt_of_le_of_lt h t₀.i.isLt⟩, h, Fin.ext rfl⟩, fun ⟨_, hl, hx⟩ ↦ hx ▸ hl⟩
    have hIci : Finset.Ici t₀.k.castSucc =
        insert (Fin.last n) ((Finset.Ici t₀.k).image Fin.castSucc) := by
      ext x; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_image]
      refine ⟨fun h ↦ ?_, by rintro (rfl | ⟨_, hl, rfl⟩); exacts [Fin.le_last _, hl]⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp x.isLt) with hlt | heq
      exacts [Or.inr ⟨⟨x.1, hlt⟩, h, Fin.ext rfl⟩, Or.inl (Fin.ext heq)]
    rw [hIic, hIci, Finset.sum_insert fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨l, _, hl⟩; exact Fin.castSucc_ne_last l hl,
      ha, zero_add, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h),
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
  exact ⟨hIcc t₀.i t₀.j t₀.hij.le, hIcc t₀.j t₀.k t₀.hjk.le, hki⟩

/-- Reduction of dual cyclic interval sums along `castSucc` when `a (Fin.last n) = 0`. -/
theorem cycIntervalDualSum_castSucc (D : ℝ) {n : ℕ} (t₀ : OrderedTriple n) {a : Fin (n + 1) → ℝ}
    (ha : a (Fin.last n) = 0) :
    cycIntervalDualSum D a t₀.i.castSucc t₀.j.castSucc =
        cycIntervalDualSum D (fun l ↦ a l.castSucc) t₀.i t₀.j ∧
      cycIntervalDualSum D a t₀.j.castSucc t₀.k.castSucc =
        cycIntervalDualSum D (fun l ↦ a l.castSucc) t₀.j t₀.k ∧
      cycIntervalDualSum D a t₀.k.castSucc t₀.i.castSucc =
        cycIntervalDualSum D (fun l ↦ a l.castSucc) t₀.k t₀.i := by
  obtain ⟨h1, h2, h3⟩ := cycIntervalSum_castSucc t₀ ha
  simp only [cycIntervalDualSum_apply, h1, h2, h3, and_self]

private theorem castSucc_image_Ioo {n : ℕ} (s₁ : Finset (Fin (n + 1))) (s₀ : Finset (Fin n))
    {u v : Fin n} (h₁ : ∀ x, x ∈ s₁ ↔ u.castSucc < x ∧ x < v.castSucc)
    (h₀ : ∀ l, l ∈ s₀ ↔ u < l ∧ l < v) : s₁ = s₀.image Fin.castSucc := by
  ext x; rcases Fin.eq_castSucc_or_eq_last x with ⟨l, rfl⟩ | rfl
  · simp only [h₁, Fin.castSucc_lt_castSucc_iff, Finset.mem_image, h₀]
    exact ⟨fun h ↦ ⟨l, h, rfl⟩, fun ⟨_, h, hy⟩ ↦ Fin.castSucc_inj.mp hy ▸ h⟩
  · simp only [h₁, Finset.mem_image, h₀]
    refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun ⟨y, _, hy⟩ ↦ absurd hy (Fin.castSucc_ne_last y)⟩
    have : n < v.1 := by simpa [Fin.lt_def] using hlt
    omega

/-- The 0-th open chamber of `t₀.castSucc` is the image of `openChamber t₀ 0`. -/
theorem openChamber_castSucc_zero {n : ℕ} (t₀ : OrderedTriple n) :
    openChamber t₀.castSucc 0 = (openChamber t₀ 0).image Fin.castSucc :=
  castSucc_image_Ioo _ _
    (fun x ↦ by rw [mem_openChamber_zero_iff, OrderedTriple.castSucc_j, OrderedTriple.castSucc_k])
    (mem_openChamber_zero_iff t₀)

/-- The 2nd open chamber of `t₀.castSucc` is the image of `openChamber t₀ 2`. -/
theorem openChamber_castSucc_two {n : ℕ} (t₀ : OrderedTriple n) :
    openChamber t₀.castSucc 2 = (openChamber t₀ 2).image Fin.castSucc :=
  castSucc_image_Ioo _ _
    (fun x ↦ by rw [mem_openChamber_two_iff, OrderedTriple.castSucc_i, OrderedTriple.castSucc_j])
    (mem_openChamber_two_iff t₀)

/-- Open chamber 1 of `t₀.castSucc` inserts `Fin.last n` (`Arxiv_4.tex:1112`). -/
theorem openChamber_castSucc_one {n : ℕ} (t₀ : OrderedTriple n) :
    openChamber t₀.castSucc 1 = insert (Fin.last n) ((openChamber t₀ 1).image Fin.castSucc) := by
  ext x; rcases Fin.eq_castSucc_or_eq_last x with ⟨l, rfl⟩ | rfl
  · simp only [mem_openChamber_one_iff, OrderedTriple.castSucc_k, OrderedTriple.castSucc_i,
      Fin.castSucc_lt_castSucc_iff, Finset.mem_insert, Finset.mem_image]
    exact ⟨fun h ↦ Or.inr ⟨l, h, rfl⟩, fun h ↦ h.elim (fun hlast ↦ absurd hlast
      (Fin.castSucc_ne_last l)) (fun ⟨_, hy, hy_eq⟩ ↦ Fin.castSucc_inj.mp hy_eq ▸ hy)⟩
  · simp only [mem_openChamber_one_iff, OrderedTriple.castSucc_k, Finset.mem_insert,
      Finset.mem_image, true_or, iff_true]
    exact Or.inl (Fin.castSucc_lt_last t₀.k)

/-- Chamber cardinality shifts under `castSucc` (`Arxiv_4.tex:1112`). -/
theorem chamberCard_castSucc {n : ℕ} (t₀ : OrderedTriple n) :
    chamberCard t₀.castSucc 0 = chamberCard t₀ 0 ∧
      chamberCard t₀.castSucc 1 = chamberCard t₀ 1 + 1 ∧
      chamberCard t₀.castSucc 2 = chamberCard t₀ 2 := by
  have hnot : Fin.last n ∉ (openChamber t₀ 1).image Fin.castSucc := fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨y, _, hy⟩; exact Fin.castSucc_ne_last y hy
  simp only [chamberCard_apply, openChamber_castSucc_zero, openChamber_castSucc_one,
    openChamber_castSucc_two, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (Fin.castSucc_injective (n := n)), and_self]

/-- Triangle-factor reduction (`\eqref{reduction_prefactors1}`) along `castSucc`. -/
theorem triangleFactor_reduction_castSucc (D : ℝ) {n : ℕ} (t₀ : OrderedTriple n)
    {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0) :
    triangleFactor D a t₀.castSucc = triangleFactor D (fun l ↦ a l.castSucc) t₀ := by
  obtain ⟨h1, h2, h3⟩ := cycIntervalDualSum_castSucc D t₀ ha
  rw [triangleFactor_def, triangleFactor_def, OrderedTriple.castSucc_i,
    OrderedTriple.castSucc_j, OrderedTriple.castSucc_k, h1, h2, h3]

/-- Triangle-factor reduction (`\eqref{reduction_prefactors1}`) along `castPred`. -/
theorem triangleFactor_reduction_castPred (D : ℝ) {n : ℕ} (t : OrderedTriple (n + 1))
    (hk : (t.k : ℕ) + 1 < n + 1) {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0) :
    triangleFactor D a t = triangleFactor D (fun l ↦ a l.castSucc) (t.castPred hk) := by
  conv_lhs => rw [← OrderedTriple.castSucc_castPred t hk]
  exact triangleFactor_reduction_castSucc D (t.castPred hk) ha

/-- Master-triple triangle-factor reduction (`\eqref{reduction_prefactors1}`). -/
theorem triangleFactor_reduction (D : ℝ) {n : ℕ} (hn : 3 ≤ n)
    {t : OrderedTriple (n + 1)} (ht : t ∈ masterTripleSet (n + 1))
    {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0) :
    triangleFactor D a t = triangleFactor D (fun l ↦ a l.castSucc)
      (t.castPred (masterTripleSet_k_lt_pred (by omega) ht)) :=
  triangleFactor_reduction_castPred D t (masterTripleSet_k_lt_pred (by omega) ht) ha

/-- Leg-factor reduction (`\eqref{reduction_prefactors2}`) along `castSucc`. -/
theorem legFactor_reduction_castSucc (D : ℕ) {n : ℕ} (t₀ : OrderedTriple n)
    {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) :
    legFactor t₀.castSucc a x =
      legFactor t₀ (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
  obtain ⟨h1, h2, h3⟩ := cycIntervalDualSum_castSucc (D : ℝ) t₀ ha
  have hnot : Fin.last n ∉ (openChamber t₀ 1).image Fin.castSucc := fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨y, _, hy⟩; exact Fin.castSucc_ne_last y hy
  rw [legFactor_apply, legFactor_apply, OrderedTriple.castSucc_i, OrderedTriple.castSucc_j,
    OrderedTriple.castSucc_k, h1, h2, h3, openChamber_castSucc_zero, openChamber_castSucc_one,
    openChamber_castSucc_two, Finset.prod_insert hnot, ha, neg_zero, Real.rpow_zero, one_mul,
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h),
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h),
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
  simp only [sqDist_apply]

/-- Leg-factor reduction (`\eqref{reduction_prefactors2}`) along `castPred`. -/
theorem legFactor_reduction_castPred (D : ℕ) {n : ℕ} (t : OrderedTriple (n + 1))
    (hk : (t.k : ℕ) + 1 < n + 1) {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) :
    legFactor t a x =
      legFactor (t.castPred hk) (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
  conv_lhs => rw [← OrderedTriple.castSucc_castPred t hk]
  exact legFactor_reduction_castSucc D (t.castPred hk) ha x

/-- Master-triple leg-factor reduction (`\eqref{reduction_prefactors2}`). -/
theorem legFactor_reduction (D : ℕ) {n : ℕ} (hn : 3 ≤ n)
    {t : OrderedTriple (n + 1)} (ht : t ∈ masterTripleSet (n + 1))
    {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) :
    legFactor t a x = legFactor (t.castPred (masterTripleSet_k_lt_pred (by omega) ht))
      (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) :=
  legFactor_reduction_castPred D t (masterTripleSet_k_lt_pred (by omega) ht) ha x

/-- Evaluated polygonal function reduction along `castSucc` when `a (Fin.last n) = 0`. -/
theorem polygonalFunctionEval_reduction_castSucc (D : ℕ) {n : ℕ} (t₀ : OrderedTriple n)
    {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) :
    polygonalFunctionEval D t₀.castSucc a x =
      polygonalFunctionEval D t₀ (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
  rw [polygonalFunctionEval_apply, polygonalFunctionEval_apply]
  refine polygonalFunction_reduction_castSucc (D : ℝ) t₀ ha _ _ fun p ↦ ?_
  rw [polygonalCrossRatioVec_apply, polygonalCrossRatioVec_apply]
  simp_rw [Fin.getElem_fin, Fin.val_castLE]
  rw [algCrossRatios_prefix t₀ p.1 p.isLt, CrossRatioDiagram.eval_map]

/-- Basis function reduction (`\eqref{Phi_reduction}`) along `castSucc`. -/
theorem basisFunction_reduction_castSucc (D : ℕ) {n : ℕ} (t₀ : OrderedTriple n)
    {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t₀.castSucc a x =
      basisFunction D t₀ (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
  rw [basisFunction_apply, basisFunction_apply, triangleFactor_reduction_castSucc (D : ℝ) t₀ ha,
    legFactor_reduction_castSucc D t₀ ha x, polygonalFunctionEval_reduction_castSucc D t₀ ha x]

/-- Basis function reduction (`\eqref{Phi_reduction}`) along `castPred`. -/
theorem basisFunction_reduction_castPred (D : ℕ) {n : ℕ} (t : OrderedTriple (n + 1))
    (hk : (t.k : ℕ) + 1 < n + 1) {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t a x =
      basisFunction D (t.castPred hk) (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
  rw [basisFunction_apply, basisFunction_apply, triangleFactor_reduction_castPred (D : ℝ) t hk ha,
    legFactor_reduction_castPred D t hk ha x, polygonalFunctionEval_reduction_castPred D t hk ha x]

/-- Master-triple basis function reduction (`\eqref{Phi_reduction}`). -/
theorem basisFunction_reduction (D : ℕ) {n : ℕ} (hn : 3 ≤ n)
    {t : OrderedTriple (n + 1)} (ht : t ∈ masterTripleSet (n + 1))
    {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t a x = basisFunction D (t.castPred (masterTripleSet_k_lt_pred (by omega) ht))
      (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) :=
  basisFunction_reduction_castPred D t (masterTripleSet_k_lt_pred (by omega) ht) ha x

end FactorReduction

/-! ### 3. Exact and Analytic Vanishing for `t.k = Fin.last n` (`Arxiv_4.tex:1127`) -/

section VanishingLast

/-- Exact vanishing of `triangleFactor` when `t.k = Fin.last n` and `a (Fin.last n) = 0`. -/
theorem triangleFactor_eq_zero_of_k_eq_last (D : ℝ) {n : ℕ} {t : OrderedTriple (n + 1)}
    (hk : t.k = Fin.last n) {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0) :
    triangleFactor D a t = 0 := by
  rw [triangleFactor_def, hk, ha, Real.Gamma_zero, mul_zero, div_zero]

/-- Exact vanishing of `basisFunction` when `t.k = Fin.last n` and `a (Fin.last n) = 0`. -/
theorem basisFunction_eq_zero_of_k_eq_last (D : ℕ) {n : ℕ} {t : OrderedTriple (n + 1)}
    (hk : t.k = Fin.last n) {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) = 0)
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t a x = 0 := by
  rw [basisFunction_apply, triangleFactor_eq_zero_of_k_eq_last (D : ℝ) hk ha, zero_mul, zero_mul]

/-- Reciprocal Gamma vanishing $(\Gamma(\varepsilon))^{-1} \to 0^+$ (`Arxiv_4.tex:1127`). -/
theorem tendsto_inv_Gamma_zero_right :
    Filter.Tendsto (fun ε : ℝ ↦ (Real.Gamma ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hdiff1 : DifferentiableAt ℝ Real.Gamma 1 :=
    Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcont : ContinuousAt (fun ε : ℝ ↦ Real.Gamma (ε + 1)) 0 :=
    hdiff1.continuousAt.comp_of_eq (continuous_add_const 1).continuousAt (zero_add 1)
  have hnum : Filter.Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Filter.Tendsto (fun ε : ℝ ↦ Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add, Real.Gamma_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ ε / Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using hnum.div hden one_ne_zero
  refine hlim.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  rw [Real.Gamma_add_one hε.ne', div_mul_eq_div_div, div_self hε.ne', one_div]

private theorem cycIntervalDualSum_update_last (D : ℝ) {n : ℕ} {t : OrderedTriple (n + 1)}
    (hk : t.k = Fin.last n) (a : Fin (n + 1) → ℝ) (ε : ℝ) :
    cycIntervalDualSum D (Function.update a (Fin.last n) ε) t.i t.j =
        cycIntervalDualSum D a t.i t.j ∧
      cycIntervalDualSum D (Function.update a (Fin.last n) ε) t.j t.k =
        cycIntervalDualSum D (Function.update a (Fin.last n) 0) t.j t.k - ε ∧
      cycIntervalDualSum D (Function.update a (Fin.last n) ε) t.k t.i =
        cycIntervalDualSum D (Function.update a (Fin.last n) 0) t.k t.i - ε := by
  have hij : cycIntervalDualSum D (Function.update a (Fin.last n) ε) t.i t.j =
      cycIntervalDualSum D a t.i t.j := by
    rw [cycIntervalDualSum_apply, cycIntervalDualSum_apply,
      cycIntervalSum_of_le _ t.hij.le, cycIntervalSum_of_le _ t.hij.le]
    exact congrArg (D / 2 - ·) (Finset.sum_congr rfl fun l hl ↦
      Function.update_of_ne (lt_of_le_of_lt (Finset.mem_Icc.mp hl).2 (hk ▸ t.hjk)).ne ε a)
  have hsum_mem (u v : Fin (n + 1)) (hmem : Fin.last n ∈ cycArcClosed u v) :
      cycIntervalSum (Function.update a (Fin.last n) ε) u v =
        cycIntervalSum (Function.update a (Fin.last n) 0) u v + ε := by
    rw [cycIntervalSum_def, cycIntervalSum_def, ← Finset.add_sum_erase _ _ hmem,
      ← Finset.add_sum_erase _ _ hmem, Function.update_self, Function.update_self, zero_add,
      add_comm]
    congr 1; exact Finset.sum_congr rfl fun l hl ↦ by
      simp only [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  refine ⟨hij, ?_, ?_⟩
  · simp only [cycIntervalDualSum_apply, hsum_mem _ _ (by
      rw [cycArcClosed_of_le t.hjk.le, Finset.mem_Icc]; exact ⟨hk ▸ t.hjk.le, hk ▸ le_rfl⟩)]
    ring
  · simp only [cycIntervalDualSum_apply, hsum_mem _ _ (by
      rw [cycArcClosed_of_lt t.hik, Finset.mem_union, Finset.mem_Ici]; exact Or.inl (hk ▸ le_rfl))]
    ring

private theorem tendsto_Gamma_add_zero_right {s : ℝ} (hs : ∀ k : ℕ, s ≠ -(k : ℝ)) :
    Filter.Tendsto (fun ε : ℝ ↦ Real.Gamma (s + ε)) (𝓝[>] 0) (𝓝 (Real.Gamma s)) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ Real.Gamma (s + ε)) 0 :=
    (Real.differentiableAt_Gamma hs).continuousAt.comp_of_eq
      (continuous_const_add s).continuousAt (add_zero s)
  simpa only [add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Analytic vanishing of `triangleFactor` as $a_n \to 0^+$ when $k = n$ (`Arxiv_4.tex:1127`). -/
theorem tendsto_triangleFactor_update_last_zero_right (D : ℝ) {n : ℕ}
    {t : OrderedTriple (n + 1)} (hk : t.k = Fin.last n) (a : Fin (n + 1) → ℝ)
    (hjk : ∀ k : ℕ,
      -cycIntervalDualSum D (Function.update a (Fin.last n) 0) t.j t.k ≠ -(k : ℝ))
    (hki : ∀ k : ℕ,
      -cycIntervalDualSum D (Function.update a (Fin.last n) 0) t.k t.i ≠ -(k : ℝ)) :
    Filter.Tendsto (fun ε : ℝ ↦ triangleFactor D (Function.update a (Fin.last n) ε) t)
      (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := Real.Gamma (-cycIntervalDualSum D a t.i t.j) /
    (Real.Gamma (a t.i) * Real.Gamma (a t.j))
  let sjk : ℝ := -cycIntervalDualSum D (Function.update a (Fin.last n) 0) t.j t.k
  let ski : ℝ := -cycIntervalDualSum D (Function.update a (Fin.last n) 0) t.k t.i
  have heq : (fun ε : ℝ ↦ triangleFactor D (Function.update a (Fin.last n) ε) t) =
      fun ε : ℝ ↦ c * Real.Gamma (sjk + ε) * Real.Gamma (ski + ε) * (Real.Gamma ε)⁻¹ := by
    funext ε; obtain ⟨h1, h2, h3⟩ := cycIntervalDualSum_update_last D hk a ε
    rw [triangleFactor_def, h1, h2, h3,
      show -(cycIntervalDualSum D (Function.update a (Fin.last n) 0) t.j t.k - ε) = sjk + ε
        by simp only [sjk]; ring,
      show -(cycIntervalDualSum D (Function.update a (Fin.last n) 0) t.k t.i - ε) = ski + ε
        by simp only [ski]; ring,
      Function.update_of_ne (hk ▸ t.hik).ne, Function.update_of_ne (hk ▸ t.hjk).ne,
      hk, Function.update_self]
    dsimp only [c]; ring
  rw [heq]
  simpa only [mul_zero] using (((tendsto_const_nhds (x := c)).mul
    (tendsto_Gamma_add_zero_right hjk)).mul (tendsto_Gamma_add_zero_right hki)).mul
    tendsto_inv_Gamma_zero_right

private theorem tendsto_const_rpow_sub_zero_right {b : ℝ} (hb : b ≠ 0) (s : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ b ^ (s - ε)) (𝓝[>] 0) (𝓝 (b ^ (s - 0))) :=
  ((Real.continuousAt_const_rpow hb).comp
    (continuous_const.sub continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds

/-- Convergence of `legFactor` as $a_n \to 0^+$ when `t.k = Fin.last n` (`Arxiv_4.tex:1127`). -/
theorem tendsto_legFactor_update_last_zero_right (D : ℕ) {n : ℕ} {t : OrderedTriple (n + 1)}
    (hk : t.k = Fin.last n) (a : Fin (n + 1) → ℝ)
    {x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x) :
    Filter.Tendsto (fun ε : ℝ ↦ legFactor t (Function.update a (Fin.last n) ε) x)
      (𝓝[>] 0) (𝓝 (legFactor t (Function.update a (Fin.last n) 0) x)) := by
  have hcham (s : Fin 3) : Fin.last n ∉ openChamber t s :=
    Finset.disjoint_left.mp (disjoint_openChamber_toFinset t s).symm
      (by rw [OrderedTriple.mem_toFinset]; exact Or.inr (Or.inr hk.symm))
  have hprod_const (s : Fin 3) (v : Fin (n + 1)) (ε : ℝ) :
      (∏ p ∈ openChamber t s, (sqDist x v p) ^ (-Function.update a (Fin.last n) ε p)) =
        ∏ p ∈ openChamber t s, (sqDist x v p) ^ (-Function.update a (Fin.last n) 0 p) :=
    Finset.prod_congr rfl fun p hp ↦ by
      have hp_ne : p ≠ Fin.last n := fun h ↦ hcham s (h ▸ hp)
      simp only [Function.update_of_ne hp_ne]
  let sjk := cycIntervalDualSum (D : ℝ) (Function.update a (Fin.last n) 0) t.j t.k
  let ski := cycIntervalDualSum (D : ℝ) (Function.update a (Fin.last n) 0) t.k t.i
  let F : ℝ → ℝ := fun ε ↦
    (sqDist x t.i t.j) ^ cycIntervalDualSum (D : ℝ) a t.i t.j *
      (sqDist x t.j t.k) ^ (sjk - ε) * (sqDist x t.k t.i) ^ (ski - ε) *
      (∏ p ∈ openChamber t 0, (sqDist x t.i p) ^ (-Function.update a (Fin.last n) 0 p)) *
      (∏ s ∈ openChamber t 1, (sqDist x t.j s) ^ (-Function.update a (Fin.last n) 0 s)) *
      (∏ l ∈ openChamber t 2, (sqDist x t.k l) ^ (-Function.update a (Fin.last n) 0 l))
  have heq : (fun ε : ℝ ↦ legFactor t (Function.update a (Fin.last n) ε) x) = F := by
    funext ε; obtain ⟨h1, h2, h3⟩ := cycIntervalDualSum_update_last (D : ℝ) hk a ε
    rw [legFactor_apply, h1, h2, h3, hprod_const 0, hprod_const 1, hprod_const 2]
  rw [heq, congrFun heq 0]
  have hjk_lim := tendsto_const_rpow_sub_zero_right (sqDist_pos_of_ne (hx.ne t.hjk.ne)).ne' sjk
  have hki_lim := tendsto_const_rpow_sub_zero_right (sqDist_pos_of_ne (hx.ne t.hik.ne')).ne' ski
  exact ((((tendsto_const_nhds.mul hjk_lim).mul hki_lim).mul tendsto_const_nhds).mul
    tendsto_const_nhds).mul tendsto_const_nhds

/-- Analytic vanishing of `triangleFactor * legFactor` as $a_n \to 0^+$ (`Arxiv_4.tex:1127`). -/
theorem tendsto_triangleFactor_mul_legFactor_update_last_zero_right (D : ℕ) {n : ℕ}
    {t : OrderedTriple (n + 1)} (hk : t.k = Fin.last n) (a : Fin (n + 1) → ℝ)
    {x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (hjk : ∀ k : ℕ,
      -cycIntervalDualSum (D : ℝ) (Function.update a (Fin.last n) 0) t.j t.k ≠ -(k : ℝ))
    (hki : ∀ k : ℕ,
      -cycIntervalDualSum (D : ℝ) (Function.update a (Fin.last n) 0) t.k t.i ≠ -(k : ℝ)) :
    Filter.Tendsto (fun ε : ℝ ↦
      triangleFactor (D : ℝ) (Function.update a (Fin.last n) ε) t *
        legFactor t (Function.update a (Fin.last n) ε) x) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_mul] using (tendsto_triangleFactor_update_last_zero_right
    (D : ℝ) hk a hjk hki).mul (tendsto_legFactor_update_last_zero_right D hk a hx)

/-- Analytic vanishing of `basisFunction` as $a_n \to 0^+$ (`Arxiv_4.tex:1127`). -/
theorem tendsto_basisFunction_update_last_zero_right (D : ℕ) {n : ℕ}
    {t : OrderedTriple (n + 1)} (hk : t.k = Fin.last n) (a : Fin (n + 1) → ℝ)
    {x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (hjk : ∀ k : ℕ,
      -cycIntervalDualSum (D : ℝ) (Function.update a (Fin.last n) 0) t.j t.k ≠ -(k : ℝ))
    (hki : ∀ k : ℕ,
      -cycIntervalDualSum (D : ℝ) (Function.update a (Fin.last n) 0) t.k t.i ≠ -(k : ℝ))
    {c : ℝ} (hH : Filter.Tendsto
      (fun ε : ℝ ↦ polygonalFunctionEval D t (Function.update a (Fin.last n) ε) x)
      (𝓝[>] 0) (𝓝 c)) :
    Filter.Tendsto (fun ε : ℝ ↦ basisFunction D t (Function.update a (Fin.last n) ε) x)
      (𝓝[>] 0) (𝓝 0) := by
  simp_rw [basisFunction_apply]
  simpa only [zero_mul] using (tendsto_triangleFactor_mul_legFactor_update_last_zero_right
    D hk a hx hjk hki).mul hH

end VanishingLast

/-! ### 4. Universal and Explicit Reconstruction Reductions (`n = 4, 5, 6`) -/

section ReconstructionReduction

/-- Universal $n+1 \to n$ reconstruction reduction when `a (Fin.last n) = 0`. -/
theorem nonRepeatingReconstructionSum_reduction (D n : ℕ) {a : Fin (n + 1) → ℝ}
    (ha : a (Fin.last n) = 0) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D (n + 1) a x =
      nonRepeatingReconstructionSum D n (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
  let S : Finset (OrderedTriple (n + 1)) := Finset.univ.image OrderedTriple.castSucc
  have hcast_inj : Function.Injective (OrderedTriple.castSucc (n := n)) := fun _ _ h ↦
    OrderedTriple.ext (Fin.castSucc_inj.mp (by simpa using congrArg OrderedTriple.i h))
      (Fin.castSucc_inj.mp (by simpa using congrArg OrderedTriple.j h))
      (Fin.castSucc_inj.mp (by simpa using congrArg OrderedTriple.k h))
  have hsub : ∑ t : OrderedTriple (n + 1), basisFunction D t a x =
      ∑ t ∈ S, basisFunction D t a x :=
    (Finset.sum_subset (Finset.subset_univ S) fun t _ ht ↦ basisFunction_eq_zero_of_k_eq_last D (by
      by_contra hne; have hk_lt := (OrderedTriple.k_lt_last_iff t).mpr hne
      exact ht (Finset.mem_image.mpr
        ⟨t.castPred hk_lt, Finset.mem_univ _, OrderedTriple.castSucc_castPred t hk_lt⟩))
      ha x).symm
  rw [nonRepeatingReconstructionSum_eq_sum_orderedTriple,
    nonRepeatingReconstructionSum_eq_sum_orderedTriple, hsub, Finset.sum_image fun _ _ _ _ ↦
      hcast_inj.eq_iff.mp]
  exact Finset.sum_congr rfl fun t₀ _ ↦ basisFunction_reduction_castSucc D t₀ ha x

/-- Arbitrary-leg reconstruction reduction: if `a m = 0`, cyclic rotation reduces to `n`. -/
theorem nonRepeatingReconstructionSum_reduction_at (D n : ℕ) (m : Fin (n + 1))
    {a : Fin (n + 1) → ℝ} (ha : a m = 0) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D (n + 1) a x =
      nonRepeatingReconstructionSum D n
        (fun l ↦ permConfig (cycShift (n + 1) ^ (m.1 + 1)) a l.castSucc)
        (fun l ↦ permConfig (cycShift (n + 1) ^ (m.1 + 1)) x l.castSucc) := by
  have hm_last : permConfig (cycShift (n + 1) ^ (m.1 + 1)) a (Fin.last n) = 0 := by
    rw [permConfig_apply, show (cycShift (n + 1) ^ (m.1 + 1)) (Fin.last n) = m from Fin.ext (by
      rw [val_cycShift_pow, Fin.val_last, show n + (m.1 + 1) = m.1 + (n + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]), ha]
  rw [← nonRepeatingReconstructionSum_cycAction (m.1 + 1) D (n + 1) a x]
  exact nonRepeatingReconstructionSum_reduction D n hm_last _

/-! #### Box ($n = 4 \to 3$, `Arxiv_4.tex:1357`) -/

/-- When $a_4 = 0$, the three non-master box basis functions vanish identically. -/
theorem basisFunction_box_vanish_of_a4_zero (D : ℕ) {a : Fin 4 → ℝ} (ha : a 3 = 0)
    (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_4_234 a x = 0 ∧ basisFunction D t_4_134 a x = 0 ∧
      basisFunction D t_4_124 a x = 0 :=
  ⟨basisFunction_eq_zero_of_k_eq_last D t_4_234_k ha x,
    basisFunction_eq_zero_of_k_eq_last D t_4_134_k ha x,
    basisFunction_eq_zero_of_k_eq_last D t_4_124_k ha x⟩

/-- Reduction of $\Phi_4^{\langle 123 \rangle}$ at $a_4 = 0$ to $n = 3$ (`Arxiv_4.tex:1357`). -/
theorem basisFunction_box_123_reduction_to_three (D : ℕ) {a : Fin 4 → ℝ} (ha : a 3 = 0)
    (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_4_123 a x =
        triangleFactor (D : ℝ) (fun l ↦ a l.castSucc) ⟨0, 1, 2, by decide, by decide⟩ *
          legFactor ⟨0, 1, 2, by decide, by decide⟩ (fun l ↦ a l.castSucc)
            (fun l ↦ x l.castSucc) ∧
      (0 < D → Function.Injective (fun l : Fin 3 ↦ x l.castSucc) →
        (∀ l : Fin 3, 0 < a l.castSucc) → (∀ l : Fin 3, a l.castSucc < (D : ℝ) / 2) →
        IsConformalWeights (D := D) a →
        basisFunction D t_4_123 a x =
          conformalIntegral D 3 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc)) := by
  let t₃ : OrderedTriple 3 := ⟨0, 1, 2, by decide, by decide⟩
  have hred : basisFunction D t_4_123 a x =
      triangleFactor (D : ℝ) (fun l ↦ a l.castSucc) t₃ *
        legFactor t₃ (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
    rw [← triple_castSucc_eq t₃ t_4_123 (by simp [t₃, t_4_123_i]) (by simp [t₃, t_4_123_j])
        (by simp [t₃, t_4_123_k]),
      basisFunction_reduction_castSucc D t₃ ha x,
        basisFunction_three_eq_triangleFactor_mul_legFactor]
  refine ⟨hred, fun hD hx ha_pos ha_lt ha_conf ↦ ?_⟩
  rw [hred]; refine triangleFactor_mul_legFactor_three_eq_conformalIntegral hD hx ha_pos ha_lt ?_
  rw [isConformalWeights_iff] at ha_conf ⊢
  rwa [Fin.sum_univ_castSucc, show a (Fin.last 3) = 0 from ha, add_zero] at ha_conf

/-- Explicit $n = 4 \to 3$ reconstruction reduction at $a_4 = 0$ (`Arxiv_4.tex:1357`). -/
theorem nonRepeatingReconstructionSum_four_reduction_to_three (D : ℕ) {a : Fin 4 → ℝ}
    (ha : a 3 = 0) (x : Fin 4 → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D 4 a x =
        nonRepeatingReconstructionSum D 3 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) ∧
      nonRepeatingReconstructionSum D 4 a x = basisFunction D t_4_123 a x ∧
      (0 < D → Function.Injective (fun l : Fin 3 ↦ x l.castSucc) →
        (∀ l : Fin 3, 0 < a l.castSucc) → (∀ l : Fin 3, a l.castSucc < (D : ℝ) / 2) →
        IsConformalWeights (D := D) a →
        nonRepeatingReconstructionSum D 4 a x =
          conformalIntegral D 3 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc)) := by
  obtain ⟨hv1, hv2, hv3⟩ := basisFunction_box_vanish_of_a4_zero D ha x
  have hbox : nonRepeatingReconstructionSum D 4 a x = basisFunction D t_4_123 a x := by
    rw [nonRepeatingReconstructionSum_four_eq, hv1, hv2, hv3, add_zero, add_zero, add_zero]
  refine ⟨nonRepeatingReconstructionSum_reduction D 3 ha x, hbox, fun hD hx ha_pos ha_lt ha_c ↦ ?_⟩
  rw [hbox]; exact (basisFunction_box_123_reduction_to_three D ha x).2 hD hx ha_pos ha_lt ha_c

/-! #### Pentagon ($n = 5 \to 4$, `Arxiv_4.tex:1622`) -/

/-- When $a_5 = 0$, the 6 pentagon basis functions with $k = 5$ vanish (`Arxiv_4.tex:1622`). -/
theorem pentagon_vanish_of_a5_zero (D : ℕ) {a : Fin 5 → ℝ} (ha : a 4 = 0)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_5_345 a x = 0 ∧ basisFunction D t_5_145 a x = 0 ∧
      basisFunction D t_5_125 a x = 0 ∧ basisFunction D t_5_235 a x = 0 ∧
      basisFunction D t_5_245 a x = 0 ∧ basisFunction D t_5_135 a x = 0 := by
  let z {t : OrderedTriple 5} (hk : t.k = 4) := basisFunction_eq_zero_of_k_eq_last D hk ha x
  exact ⟨z t_5_345_k, z t_5_145_k, z t_5_125_k, z t_5_235_k, z t_5_245_k, z t_5_135_k⟩

/-- When $a_5 = 0$, the remaining 4 pentagon terms reduce to box terms (`Arxiv_4.tex:1622`). -/
theorem pentagon_reduce_of_a5_zero (D : ℕ) {a : Fin 5 → ℝ} (ha : a 4 = 0)
    (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_5_123 a x =
        basisFunction D t_4_123 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) ∧
      basisFunction D t_5_234 a x =
        basisFunction D t_4_234 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) ∧
      basisFunction D t_5_134 a x =
        basisFunction D t_4_134 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) ∧
      basisFunction D t_5_124 a x =
        basisFunction D t_4_124 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) :=
  ⟨t_4_123_castSucc ▸ basisFunction_reduction_castSucc D t_4_123 ha x,
    (triple_castSucc_eq t_4_234 t_5_234 (by simp [t_4_234_i, t_5_234_i])
      (by simp [t_4_234_j, t_5_234_j]) (by simp [t_4_234_k, t_5_234_k])) ▸
      basisFunction_reduction_castSucc D t_4_234 ha x,
    (triple_castSucc_eq t_4_134 t_5_134 (by simp [t_4_134_i, t_5_134_i])
      (by simp [t_4_134_j, t_5_134_j]) (by simp [t_4_134_k, t_5_134_k])) ▸
      basisFunction_reduction_castSucc D t_4_134 ha x,
    t_4_124_castSucc ▸ basisFunction_reduction_castSucc D t_4_124 ha x⟩

/-- Explicit $n = 5 \to 4$ reconstruction reduction at $a_5 = 0$ (`Arxiv_4.tex:1622`). -/
theorem nonRepeatingReconstructionSum_five_reduction_to_four (D : ℕ) {a : Fin 5 → ℝ}
    (ha : a 4 = 0) (x : Fin 5 → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D 5 a x =
      nonRepeatingReconstructionSum D 4 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) :=
  nonRepeatingReconstructionSum_reduction D 4 ha x

/-! #### Hexagon ($n = 6 \to 5$, `Arxiv_4.tex:509, 2109`) -/

/-- When $a_6 = 0$, all 10 hexagon basis functions with `t.k = 5` vanish (`Arxiv_4.tex:2109`). -/
theorem hexagon_vanish_of_a6_zero (D : ℕ) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_6_456 a x = 0 ∧ basisFunction D t_6_156 a x = 0 ∧
      basisFunction D t_6_126 a x = 0 ∧ basisFunction D t_6_346 a x = 0 ∧
      basisFunction D t_6_256 a x = 0 ∧ basisFunction D t_6_136 a x = 0 ∧
      basisFunction D t_6_236 a x = 0 ∧ basisFunction D t_6_356 a x = 0 ∧
      basisFunction D t_6_146 a x = 0 ∧ basisFunction D t_6_246 a x = 0 := by
  let z {t : OrderedTriple 6} (hk : t.k = 5) := basisFunction_eq_zero_of_k_eq_last D hk ha x
  exact ⟨z t_6_456_k, z t_6_156_k, z t_6_126_k, z t_6_346_k, z t_6_256_k,
    z t_6_136_k, z t_6_236_k, z t_6_356_k, z t_6_146_k, z t_6_246_k⟩

/-- At $a_6 = 0$, $\Phi_6^{\langle 135 \rangle}$ reduces onto $n = 5$ (`Arxiv_4.tex:509, 2109`). -/
theorem hexagon_reduce_135_of_a6_zero (D : ℕ) {a : Fin 6 → ℝ} (ha : a 5 = 0)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    basisFunction D t_6_135 a x =
      basisFunction D t_5_135 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) :=
  (triple_castSucc_eq t_5_135 t_6_135 (by simp [t_5_135_i, t_6_135_i])
    (by simp [t_5_135_j, t_6_135_j]) (by simp [t_5_135_k, t_6_135_k])) ▸
    basisFunction_reduction_castSucc D t_5_135 ha x

/-- Explicit $n = 6 \to 5$ reconstruction reduction at $a_6 = 0$ (`Arxiv_4.tex:2109`). -/
theorem nonRepeatingReconstructionSum_six_reduction_to_five (D : ℕ) {a : Fin 6 → ℝ}
    (ha : a 5 = 0) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D 6 a x =
      nonRepeatingReconstructionSum D 5 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) :=
  nonRepeatingReconstructionSum_reduction D 5 ha x

/-- Omitting $\{\langle 135 \rangle, \langle 246 \rangle\}$ leaves the 18-term hexagon sum off by
$-\Phi_5^{\langle 135 \rangle}$ at $a_6 = 0$ (`Arxiv_4.tex:509`), with a witness at $D = 6$. -/
theorem omitted_135_orbit_violates_pentagon_reduction :
    (∀ (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)), a 5 = 0 →
      (nonRepeatingReconstructionSum D 6 a x -
          (basisFunction D t_6_135 a x + basisFunction D t_6_246 a x)) -
        nonRepeatingReconstructionSum D 5 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) =
        -basisFunction D t_5_135 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc)) ∧
    (let a : Fin 6 → ℝ := ![2, 0, 2, 0, 2, 0]
     let x : Fin 6 → EuclideanSpace ℝ (Fin 6) :=
       WithLp.toLp 2 ∘ fun i k : Fin 6 ↦ if k = i then (1 : ℝ) else 0
     IsConformalWeights (D := 6) a ∧ a 5 = 0 ∧ Function.Injective x ∧
       nonRepeatingReconstructionSum 6 6 a x -
           (basisFunction 6 t_6_135 a x + basisFunction 6 t_6_246 a x) ≠
         nonRepeatingReconstructionSum 6 5 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc)) := by
  have hgen : ∀ (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)), a 5 = 0 →
      (nonRepeatingReconstructionSum D 6 a x -
          (basisFunction D t_6_135 a x + basisFunction D t_6_246 a x)) -
        nonRepeatingReconstructionSum D 5 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) =
        -basisFunction D t_5_135 (fun l ↦ a l.castSucc) (fun l ↦ x l.castSucc) := by
    intro D a x ha
    rw [nonRepeatingReconstructionSum_six_reduction_to_five D ha x,
      hexagon_reduce_135_of_a6_zero D ha x,
      basisFunction_eq_zero_of_k_eq_last D t_6_246_k ha x, add_zero]
    ring
  refine ⟨hgen, ?_⟩
  dsimp only
  obtain ⟨hconf, _, hinj, hB135, _, _⟩ := disproof_basisFunction_boundary
  have ha5 : (![2, 0, 2, 0, 2, 0] : Fin 6 → ℝ) 5 = 0 := rfl
  refine ⟨hconf, ha5, hinj, fun heq ↦ ?_⟩
  have hdiff := hgen 6 ![2, 0, 2, 0, 2, 0]
    (WithLp.toLp 2 ∘ fun i k : Fin 6 ↦ if k = i then (1 : ℝ) else 0) ha5
  rw [heq, sub_self, ← hexagon_reduce_135_of_a6_zero 6 ha5 _, hB135] at hdiff
  norm_num at hdiff

end ReconstructionReduction

end Papers.arxiv_2507_01904
