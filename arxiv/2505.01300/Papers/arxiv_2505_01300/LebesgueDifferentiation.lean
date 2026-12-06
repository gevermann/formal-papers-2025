module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2505_01300.ComponentwiseMeasurability
public import Papers.arxiv_2505_01300.QuadrantDerivative
public import Papers.arxiv_2505_01300.QuadrantDini

import Mathlib.MeasureTheory.Group.Integral

/-!
# Lebesgue Differentiation Theorem for Jointly Monotone Functions

This module formalizes the clamped extension `clampRect`, the finite-difference integral identity
on shifted rectangles, Fatou's lemma bound on the lower Dini derivative, the Lebesgue
differentiation theorem for jointly monotone functions (Theorem 1.1), and almost-everywhere
existence and equality of all quadrant joint derivatives (Proposition 1.2).

## Main declarations

* `Papers.arxiv_2505_01300.clampRect`,
  `Papers.arxiv_2505_01300.clampRect_mem_Icc`,
  `Papers.arxiv_2505_01300.clampRect_eq_self`,
  `Papers.arxiv_2505_01300.monotone_clampRect`,
  `Papers.arxiv_2505_01300.isJointMonotoneOn_comp_clampRect`.
* `Papers.arxiv_2505_01300.IsJointMonotoneOn.ae_jointDifferentiableAt`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.ae_nonneg_jointDeriv`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.aestronglyMeasurable_jointDeriv`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.integrableOn_jointDeriv`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.integral_jointDeriv_le`.
* `Papers.arxiv_2505_01300.IsJointMonotoneOn.ae_quadrantJointDifferentiableAt`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.ae_quadrantJointDeriv_eq`.

## Source correspondence

Formalized from `main.tex` (Section 1, Theorem 1.1 and
Proposition 1.2 at lines 111–137; Section 2.1 at lines 412–495; Section 2.2 at lines 497–572).
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal Function

namespace Papers.arxiv_2505_01300

section ClampedExtension

/-! ### Clamped extension, anchor increment, and integral identity -/

/-- Coordinatewise clamping of `x` into the closed rectangle `[a, b]`. -/
def clampRect {n : ℕ} (a b x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ max (a i) (min (b i) (x i))

theorem clampRect_def {n : ℕ} (a b x : Fin n → ℝ) :
    clampRect a b x = fun i ↦ max (a i) (min (b i) (x i)) := by
  ext i; rw [clampRect]

@[simp, grind =]
theorem clampRect_apply {n : ℕ} (a b x : Fin n → ℝ) (i : Fin n) :
    clampRect a b x i = max (a i) (min (b i) (x i)) := by
  rw [clampRect]

/-- Clamping into `[a, b]` maps every point into `Icc a b` when `a ≤ b`. -/
theorem clampRect_mem_Icc {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) (x : Fin n → ℝ) :
    clampRect a b x ∈ Icc a b :=
  ⟨fun _ ↦ le_max_left _ _, fun i ↦ max_le (hab i) (min_le_left _ _)⟩

/-- Clamping acts as the identity on points already in `Icc a b`. -/
theorem clampRect_eq_self {n : ℕ} {a b x : Fin n → ℝ} (hx : x ∈ Icc a b) :
    clampRect a b x = x := by
  ext i
  rw [clampRect_apply, min_eq_right (hx.2 i), max_eq_right (hx.1 i)]

/-- Coordinatewise clamping is componentwise monotone increasing on `Fin n → ℝ`. -/
theorem monotone_clampRect {n : ℕ} (a b : Fin n → ℝ) : Monotone (clampRect a b) := by
  intro x y hxy i
  rw [clampRect_apply, clampRect_apply]
  exact max_le_max_left _ (min_le_min_left _ (hxy i))

/-- Composing a jointly monotone function on `Icc a b` (`a ≤ b`) with `clampRect a b` produces
a globally jointly monotone function. -/
theorem isJointMonotoneOn_comp_clampRect {n : ℕ} {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointMonotoneOn f (Icc a b)) (hab : a ≤ b) :
    IsJointMonotoneOn (fun x ↦ f (clampRect a b x)) univ := by
  rw [isJointMonotoneOn_iff]
  intro u v _ _ huv
  simp_rw [clampRect_def]
  rw [jointIncrement_comp_coord f (fun i t ↦ max (a i) (min (b i) t)) u v]
  exact hf.nonneg (clampRect_mem_Icc hab u) (clampRect_mem_Icc hab v) (monotone_clampRect a b huv)

private lemma clampRect_sub_one {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    clampRect a b (a - fun _ ↦ 1) = a := by
  ext i
  rw [clampRect_apply, Pi.sub_apply]
  have h1 : a i - 1 ≤ b i := by linarith [hab i]
  rw [min_eq_right h1, max_eq_left (by linarith)]

private def clampIncrement {n : ℕ} (f : (Fin n → ℝ) → ℝ) (a b x : Fin n → ℝ) : ℝ :=
  jointIncrement (fun y ↦ f (clampRect a b y)) (a - fun _ ↦ 1) x

private lemma clampIncrement_eq {n : ℕ} (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    (hab : a ≤ b) (x : Fin n → ℝ) :
    clampIncrement f a b x = jointIncrement f a (clampRect a b x) := by
  rw [clampIncrement]
  have h1 : (fun y ↦ f (clampRect a b y)) = fun y ↦ f (fun i ↦ max (a i) (min (b i) (y i))) := by
    simp_rw [clampRect_def]
  rw [h1, jointIncrement_comp_coord f (fun i t ↦ max (a i) (min (b i) t)) (a - fun _ ↦ 1) x]
  simp_rw [← clampRect_def]
  rw [clampRect_sub_one hab]

private lemma clampIncrement_eq_zero_of_le {n : ℕ} (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    (hab : a ≤ b) {x : Fin n → ℝ} {i : Fin n} (hx : x i ≤ a i) :
    clampIncrement f a b x = 0 := by
  rw [clampIncrement_eq f hab]
  refine jointIncrement_eq_zero_of_eq f (i := i) ?_
  rw [clampRect_apply, min_eq_right (hx.trans (hab i)), max_eq_left hx]

private lemma clampIncrement_eq_of_le {n : ℕ} (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    (hab : a ≤ b) {x : Fin n → ℝ} (hx : b ≤ x) :
    clampIncrement f a b x = jointIncrement f a b := by
  rw [clampIncrement_eq f hab]
  congr 1
  ext i
  rw [clampRect_apply, min_eq_left (hx i), max_eq_right (hab i)]

private lemma monotone_clampIncrement {n : ℕ} {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointMonotoneOn f (Icc a b)) (hab : a ≤ b) :
    Monotone (clampIncrement f a b) := by
  intro u v huv
  rw [clampIncrement_eq f hab, clampIncrement_eq f hab]
  exact monotoneOn_jointIncrement_left hf (clampRect_mem_Icc hab u) (clampRect_mem_Icc hab v)
    (monotone_clampRect a b huv)

private lemma clampIncrement_nonneg_le {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b)) (hab : a ≤ b) (x : Fin n → ℝ) :
    0 ≤ clampIncrement f a b x ∧ clampIncrement f a b x ≤ jointIncrement f a b := by
  rw [clampIncrement_eq f hab]
  have hx := clampRect_mem_Icc hab x
  refine ⟨hf.nonneg (left_mem_Icc.mpr hab) hx hx.1, ?_⟩
  exact monotoneOn_jointIncrement_left hf hx (right_mem_Icc.mpr hab) hx.2

private lemma jointIncrement_clampIncrement {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (a b x y : Fin n → ℝ) :
    jointIncrement (clampIncrement f a b) x y =
      jointIncrement (fun z ↦ f (clampRect a b z)) x y :=
  jointIncrement_jointIncrement_left _ _ _ _

private lemma integrableOn_shift_clampIncrement {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b)) (hab : a ≤ b)
    (c d v : Fin n → ℝ) :
    IntegrableOn (fun x ↦ clampIncrement f a b (x + v)) (Icc c d) volume := by
  have hmono : MonotoneOn (fun x ↦ clampIncrement f a b (x + v)) (Icc c d) :=
    fun x _ y _ hxy ↦ monotone_clampIncrement hf hab (add_le_add_left hxy v)
  have hmeas := monotoneOn_aestronglyMeasurable_Icc hmono
  have hvol : volume (Icc c d) < ⊤ := by
    rw [Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hvol hmeas (jointIncrement f a b) (ae_of_all _ fun x ↦ ?_)
  have hb := clampIncrement_nonneg_le hf hab (x + v)
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

private lemma jointIncrement_prod :
    ∀ (n : ℕ) (u v : Fin n → ℝ),
      jointIncrement (fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i) u v = ∏ i : Fin n, (v i - u i)
  | 0, u, v => by
    rw [jointIncrement_def]
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext s; simp [Finset.eq_empty_of_isEmpty]
    rw [huniv, Finset.sum_singleton, Finset.card_empty]
    simp
  | n + 1, u, v => by
    rw [jointIncrement_succ]
    have hfn : ∀ c : ℝ, (fun x : Fin n → ℝ ↦ ∏ i, Fin.snoc x c i) =
        c • (fun x : Fin n → ℝ ↦ ∏ i, x i) := by
      intro c; ext x
      rw [Pi.smul_apply, smul_eq_mul, Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.snoc_castSucc]
    rw [hfn (v (Fin.last n)), hfn (u (Fin.last n)), jointIncrement_smul, jointIncrement_smul,
      jointIncrement_prod n (Fin.init u) (Fin.init v), Fin.prod_univ_castSucc, mul_comm (∏ j, _)]
    have hinit : ∀ j : Fin n, Fin.init v j - Fin.init u j = v j.castSucc - u j.castSucc :=
      fun _ ↦ rfl
    simp_rw [hinit]
    ring

private lemma tendsto_inv_add_two :
    Tendsto (fun N : ℕ ↦ 1 / ((N + 2 : ℕ) : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun N ↦ div_pos one_pos (by positivity)⟩
  have hnat : Tendsto (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat

private lemma clampIncrement_diff_mul_eq_sum {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (a b : Fin n → ℝ) (N : ℕ) :
    (fun x ↦ ((N + 2 : ℕ) : ℝ) ^ n *
        jointIncrement (clampIncrement f a b) x (x + fun _ ↦ 1 / ((N + 2 : ℕ) : ℝ))) =
      fun x ↦ ∑ s : Finset (Fin n),
        (((N + 2 : ℕ) : ℝ) ^ n * (-1 : ℝ) ^ (n + s.card)) *
          clampIncrement f a b (x + fun i ↦ if i ∈ s then 1 / ((N + 2 : ℕ) : ℝ) else 0) := by
  ext x
  simp only [jointIncrement_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpt : (fun i : Fin n ↦
      if i ∈ s then (x + fun _ : Fin n ↦ 1 / ((N + 2 : ℕ) : ℝ)) i else x i) =
      x + fun i ↦ if i ∈ s then 1 / ((N + 2 : ℕ) : ℝ) else 0 := by
    ext i
    rw [Pi.add_apply, Pi.add_apply]
    by_cases his : i ∈ s <;> simp [his]
  rw [hpt]; ring

private lemma integral_shift_Icc_eq_indicator_Ico {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (a₁ b w : Fin n → ℝ) :
    ∫ x in Icc a₁ b, g (x + w) =
      ∫ y, (Set.univ.pi fun i ↦ Ico (a₁ i + w i) (b i + w i)).indicator g y := by
  have hpt : (fun x ↦ (Icc a₁ b).indicator (fun z ↦ g (z + w)) x) =
      fun x ↦ (Icc (a₁ + w) (b + w)).indicator g (x + w) := by
    ext x
    by_cases hx : x ∈ Icc a₁ b
    · have hx' : x + w ∈ Icc (a₁ + w) (b + w) :=
        ⟨fun i ↦ by rw [Pi.add_apply, Pi.add_apply]; gcongr; exact hx.1 i,
         fun i ↦ by rw [Pi.add_apply, Pi.add_apply]; gcongr; exact hx.2 i⟩
      rw [indicator_of_mem hx, indicator_of_mem hx']
    · have hx' : x + w ∉ Icc (a₁ + w) (b + w) := by
        intro hmem
        apply hx
        refine ⟨fun i ↦ le_of_add_le_add_right (a := w i) ?_,
          fun i ↦ le_of_add_le_add_right (a := w i) ?_⟩
        · have h := hmem.1 i; simpa [Pi.add_apply] using h
        · have h := hmem.2 i; simpa [Pi.add_apply] using h
      rw [indicator_of_notMem hx, indicator_of_notMem hx']
  have hae_ico : (Icc (a₁ + w) (b + w)) =ᵐ[volume]
      Set.univ.pi fun i ↦ Ico (a₁ i + w i) (b i + w i) := by
    rw [volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc.symm
  calc
    ∫ x in Icc a₁ b, g (x + w)
        = ∫ x, (Icc a₁ b).indicator (fun z ↦ g (z + w)) x :=
      (integral_indicator measurableSet_Icc).symm
    _ = ∫ x, (Icc (a₁ + w) (b + w)).indicator g (x + w) := by rw [hpt]
    _ = ∫ y, (Icc (a₁ + w) (b + w)).indicator g y :=
      integral_add_right_eq_self (fun y ↦ (Icc (a₁ + w) (b + w)).indicator g y) w
    _ = ∫ y in Icc (a₁ + w) (b + w), g y := integral_indicator measurableSet_Icc
    _ = ∫ y in Set.univ.pi fun i ↦ Ico (a₁ i + w i) (b i + w i), g y := by
      rw [Measure.restrict_congr_set hae_ico]
    _ = ∫ y, (Set.univ.pi fun i ↦ Ico (a₁ i + w i) (b i + w i)).indicator g y :=
      (integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)).symm

private lemma clampIncrement_indicator_comb {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} (hab : a ≤ b) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let a₁ := a - fun _ ↦ 1
    let v : Finset (Fin n) → Fin n → ℝ := fun s i ↦ if i ∈ s then r else 0
    let C : Finset (Fin n) → Set (Fin n → ℝ) :=
      fun s ↦ Set.univ.pi fun i ↦ Ico (a₁ i + v s i) (b i + v s i)
    (fun y : Fin n → ℝ ↦
        ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * (C s).indicator (clampIncrement f a b) y) =
      (Set.univ.pi fun i ↦ Ico (b i) (b i + r)).indicator (fun _ ↦ jointIncrement f a b) := by
  intro a₁ v C
  ext y
  let u₀ : Fin n → ℝ := fun i ↦ (Ico (a₁ i) (b i)).indicator (1 : ℝ → ℝ) (y i)
  let v₀ : Fin n → ℝ := fun i ↦ (Ico (a₁ i + r) (b i + r)).indicator (1 : ℝ → ℝ) (y i)
  have hprod_id :
      (∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * (C s).indicator (clampIncrement f a b) y) =
        (∏ i : Fin n, (v₀ i - u₀ i)) * clampIncrement f a b y := by
    have hterm : ∀ s : Finset (Fin n),
        (-1 : ℝ) ^ (n + s.card) * (C s).indicator (clampIncrement f a b) y =
          ((-1 : ℝ) ^ (n + s.card) * ∏ i : Fin n, (if i ∈ s then v₀ i else u₀ i)) *
            clampIncrement f a b y := by
      intro s
      by_cases hyC : y ∈ C s
      · have hy_prod : (∏ i : Fin n, (if i ∈ s then v₀ i else u₀ i)) = 1 := by
          refine Finset.prod_eq_one fun i _ ↦ ?_
          have hyi := hyC i trivial
          by_cases his : i ∈ s
          · simp only [his, ↓reduceIte, v₀]
            simp only [v, his, ↓reduceIte] at hyi
            rw [indicator_of_mem hyi, Pi.one_apply]
          · simp only [his, ↓reduceIte, u₀]
            simp only [v, his, ↓reduceIte, add_zero] at hyi
            rw [indicator_of_mem hyi, Pi.one_apply]
        rw [indicator_of_mem hyC, hy_prod, mul_one]
      · have hy_prod : (∏ i : Fin n, (if i ∈ s then v₀ i else u₀ i)) = 0 := by
          simp only [C, mem_univ_pi, not_forall] at hyC
          rcases hyC with ⟨i, hyi⟩
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          by_cases his : i ∈ s
          · simp only [his, ↓reduceIte, v₀]
            simp only [v, his, ↓reduceIte] at hyi
            rw [indicator_of_notMem hyi]
          · simp only [his, ↓reduceIte, u₀]
            simp only [v, his, ↓reduceIte, add_zero] at hyi
            rw [indicator_of_notMem hyi]
        rw [indicator_of_notMem hyC, hy_prod, mul_zero, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    simpa only [jointIncrement_def] using jointIncrement_prod n u₀ v₀
  rw [hprod_id]
  by_cases hyR : y ∈ Set.univ.pi fun i ↦ Ico (b i) (b i + r)
  · rw [indicator_of_mem hyR]
    have hby : b ≤ y := fun i ↦ (hyR i trivial).1
    rw [clampIncrement_eq_of_le f hab hby]
    have hfac : ∀ i : Fin n, v₀ i - u₀ i = 1 := fun i ↦ by
      have hyi := hyR i trivial
      have ha₁r : a₁ i + r ≤ b i := by
        dsimp only [a₁]; rw [Pi.sub_apply]; linarith [hab i]
      have hv1 : y i ∈ Ico (a₁ i + r) (b i + r) := ⟨ha₁r.trans hyi.1, hyi.2⟩
      have hu0 : y i ∉ Ico (a₁ i) (b i) := fun h ↦ (not_le_of_gt h.2) hyi.1
      simp only [v₀, u₀, indicator_of_mem hv1, indicator_of_notMem hu0, Pi.one_apply, sub_zero]
    simp [hfac]
  · rw [indicator_of_notMem hyR]
    by_cases hyL : ∃ i : Fin n, y i ∈ Ico (a₁ i) (a₁ i + r)
    · rcases hyL with ⟨i, hyi⟩
      have hle_a : y i ≤ a i := by
        dsimp only [a₁] at hyi; rw [Pi.sub_apply] at hyi; linarith [hyi.2]
      rw [clampIncrement_eq_zero_of_le f hab hle_a, mul_zero]
    · push Not at hyL
      simp only [mem_univ_pi, not_forall] at hyR
      rcases hyR with ⟨i, hyi⟩
      have hfac : v₀ i - u₀ i = 0 := by
        have hyLi := hyL i
        dsimp only [v₀, u₀]
        rcases lt_or_ge (y i) (a₁ i) with hlt | hge
        · have hv0 : y i ∉ Ico (a₁ i + r) (b i + r) := fun h ↦ by linarith [h.1]
          have hu0 : y i ∉ Ico (a₁ i) (b i) := fun h ↦ by linarith [h.1]
          simp [indicator_of_notMem hv0, indicator_of_notMem hu0]
        · have ha₁r_le : a₁ i + r ≤ y i := by
            by_contra hlt
            exact hyLi ⟨hge, lt_of_not_ge hlt⟩
          rcases lt_or_ge (y i) (b i) with hyb | hyb
          · have hv1 : y i ∈ Ico (a₁ i + r) (b i + r) := ⟨ha₁r_le, by linarith⟩
            have hu1 : y i ∈ Ico (a₁ i) (b i) := ⟨hge, hyb⟩
            simp [indicator_of_mem hv1, indicator_of_mem hu1]
          · have hybr : b i + r ≤ y i := by
              by_contra hlt
              exact hyi ⟨hyb, lt_of_not_ge hlt⟩
            have hv0 : y i ∉ Ico (a₁ i + r) (b i + r) := fun h ↦ by linarith [h.2]
            have hu0 : y i ∉ Ico (a₁ i) (b i) := fun h ↦ by linarith [h.2]
            simp [indicator_of_notMem hv0, indicator_of_notMem hu0]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hfac, zero_mul]

private lemma integral_shift_jointIncrement_clampIncrement {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b))
    (hab : a ≤ b) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ x in Icc (a - fun _ ↦ 1) b,
        jointIncrement (clampIncrement f a b) x (x + fun _ ↦ r) =
      r ^ n * jointIncrement f a b := by
  let a₁ := a - fun _ ↦ 1
  let g := clampIncrement f a b
  let v : Finset (Fin n) → Fin n → ℝ := fun s i ↦ if i ∈ s then r else 0
  let C : Finset (Fin n) → Set (Fin n → ℝ) :=
    fun s ↦ Set.univ.pi fun i ↦ Ico (a₁ i + v s i) (b i + v s i)
  have hg_int : ∀ s : Finset (Fin n), IntegrableOn (fun x ↦ g (x + v s)) (Icc a₁ b) volume :=
    fun s ↦ integrableOn_shift_clampIncrement hf hab a₁ b (v s)
  have hC_int : ∀ s : Finset (Fin n), Integrable (fun y ↦ (C s).indicator g y) volume := by
    intro s
    have h0 : IntegrableOn g (Icc (a₁ + v s) (b + v s)) volume := by
      simpa only [g, add_zero] using
        integrableOn_shift_clampIncrement hf hab (a₁ + v s) (b + v s) 0
    refine (h0.mono_set fun y hy ↦
      ⟨fun i ↦ by rw [Pi.add_apply]; exact (hy i trivial).1,
       fun i ↦ by rw [Pi.add_apply]; exact (hy i trivial).2.le⟩).integrable_indicator
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
  have hshift_eq : ∀ s : Finset (Fin n),
      ∫ x in Icc a₁ b, g (x + v s) = ∫ y, (C s).indicator g y :=
    fun s ↦ integral_shift_Icc_eq_indicator_Ico g a₁ b (v s)
  have hdecomp :
      (fun x ↦ jointIncrement g x (x + fun _ ↦ r)) =
        fun x ↦ ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * g (x + v s) := by
    ext x
    rw [jointIncrement_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 2
    ext i
    rw [Pi.add_apply]
    by_cases his : i ∈ s <;> simp [v, his]
  have hpt_comb := clampIncrement_indicator_comb (f := f) hab hr0 hr1
  calc
    ∫ x in Icc a₁ b, jointIncrement g x (x + fun _ ↦ r)
        = ∫ x in Icc a₁ b, ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * g (x + v s) := by
      rw [hdecomp]
    _ = ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * ∫ x in Icc a₁ b, g (x + v s) := by
      rw [integral_finsetSum _ (fun s _ ↦ (hg_int s).integrable.const_mul _)]
      refine Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
    _ = ∑ s : Finset (Fin n), ∫ y, (-1 : ℝ) ^ (n + s.card) * (C s).indicator g y := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hshift_eq s, ← integral_const_mul]
    _ = ∫ y, ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * (C s).indicator g y :=
      (integral_finsetSum _ fun s _ ↦ (hC_int s).const_mul _).symm
    _ = ∫ y, (Set.univ.pi fun i ↦ Ico (b i) (b i + r)).indicator
        (fun _ ↦ jointIncrement f a b) y := by
      rw [hpt_comb]
    _ = ∫ _ in Set.univ.pi fun i ↦ Ico (b i) (b i + r), jointIncrement f a b :=
      integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
    _ = volume.real (Set.univ.pi fun i ↦ Ico (b i) (b i + r)) * jointIncrement f a b := by
      rw [setIntegral_const, smul_eq_mul]
    _ = r ^ n * jointIncrement f a b := by
      have hle_b : b ≤ fun i ↦ b i + r := fun i ↦ by linarith
      rw [measureReal_def, Real.volume_pi_Ico_toReal hle_b]
      have hdiff : ∀ i : Fin n, b i + r - b i = r := fun _ ↦ by ring
      simp_rw [hdiff, Finset.prod_const, Finset.card_fin]

private lemma lintegral_eLowerQuadrantDini_clamp_le {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b))
    (hab : a ≤ b) :
    let f_ext : (Fin n → ℝ) → ℝ := fun x ↦ f (clampRect a b x)
    let L : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦ Filter.liminf
      (fun N : ℕ ↦ ENNReal.ofReal
        (((N + 2 : ℕ) : ℝ) ^ n *
          jointIncrement (clampIncrement f a b) x (x + fun _ ↦ 1 / ((N + 2 : ℕ) : ℝ))))
      atTop
    (∀ x, eLowerQuadrantDini f_ext (fun _ ↦ true) x ≤ L x) ∧
      AEMeasurable L (volume.restrict (Icc (a - fun _ ↦ 1) b)) ∧
      ∫⁻ x in Icc (a - fun _ ↦ 1) b, L x ∂volume ≤ ENNReal.ofReal (jointIncrement f a b) := by
  intro f_ext L
  let a₁ := a - fun _ ↦ 1
  let hSeq : ℕ → ℝ := fun N ↦ 1 / ((N + 2 : ℕ) : ℝ)
  let φ : ℕ → (Fin n → ℝ) → ℝ := fun N x ↦
    ((N + 2 : ℕ) : ℝ) ^ n * jointIncrement (clampIncrement f a b) x (x + fun _ ↦ hSeq N)
  have hle_L : ∀ x, eLowerQuadrantDini f_ext (fun _ ↦ true) x ≤ L x := by
    intro x
    rw [eLowerQuadrantDini_def]
    have hcomp : (fun N : ℕ ↦ ENNReal.ofReal (φ N x)) =
        (fun h : ℝ ↦
          ENNReal.ofReal (jointIncrement f_ext (quadrantLower x (fun _ ↦ true) h)
            (quadrantUpper x (fun _ ↦ true) h) / h ^ n)) ∘ hSeq := by
      ext N
      simp only [Function.comp_apply, quadrantLower_true, quadrantUpper_true, φ, hSeq,
        jointIncrement_clampIncrement]
      congr 1
      have hpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      rw [one_div, div_eq_mul_inv, inv_pow, inv_inv, mul_comm]
    change Filter.liminf _ (𝓝[>] (0 : ℝ)) ≤
      Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal (φ N x)) atTop
    rw [hcomp]
    exact tendsto_inv_add_two.liminf_le_liminf_comp
  have hφ_int : ∀ N : ℕ, IntegrableOn (φ N) (Icc a₁ b) volume := by
    intro N
    change IntegrableOn (fun x ↦ ((N + 2 : ℕ) : ℝ) ^ n *
      jointIncrement (clampIncrement f a b) x (x + fun _ ↦ 1 / ((N + 2 : ℕ) : ℝ)))
      (Icc a₁ b) volume
    rw [clampIncrement_diff_mul_eq_sum f a b N]
    refine integrable_finsetSum _ fun s _ ↦ ?_
    exact (integrableOn_shift_clampIncrement hf hab a₁ b _).const_mul _
  have hφ_meas : ∀ N : ℕ,
      AEMeasurable (fun x ↦ ENNReal.ofReal (φ N x)) (volume.restrict (Icc a₁ b)) :=
    fun N ↦ ENNReal.measurable_ofReal.comp_aemeasurable (hφ_int N).aestronglyMeasurable.aemeasurable
  have hL_meas : AEMeasurable L (volume.restrict (Icc a₁ b)) := by
    have hL_eq : (fun x ↦ Filter.liminf (fun N ↦ ENNReal.ofReal (φ N x)) atTop) =
        fun x ↦ ⨆ N : ℕ, ⨅ (k : ℕ) (_ : N ≤ k), ENNReal.ofReal (φ k x) := by
      ext x; exact Filter.liminf_eq_iSup_iInf_of_nat
    change AEMeasurable (fun x ↦ Filter.liminf (fun N ↦ ENNReal.ofReal (φ N x)) atTop) _
    rw [hL_eq]
    refine AEMeasurable.iSup fun N ↦ .biInf {k | N ≤ k} (to_countable _) fun k _ ↦ hφ_meas k
  have hfatou : ∫⁻ x in Icc a₁ b, L x ∂volume ≤ ENNReal.ofReal (jointIncrement f a b) := by
    have hlint_eq : ∀ N : ℕ,
        ∫⁻ x in Icc a₁ b, ENNReal.ofReal (φ N x) ∂volume =
          ENNReal.ofReal (jointIncrement f a b) := by
      intro N
      have hφ_nn : ∀ x, 0 ≤ φ N x := fun x ↦ by
        dsimp only [φ]
        rw [jointIncrement_clampIncrement]
        have hle : x ≤ x + fun _ ↦ hSeq N := fun i ↦ by
          rw [Pi.add_apply]; exact le_add_of_nonneg_right (div_nonneg zero_le_one (by positivity))
        have hmon := (isJointMonotoneOn_comp_clampRect hf hab).nonneg (mem_univ x) (mem_univ _) hle
        exact mul_nonneg (pow_nonneg (by positivity) n) hmon
      rw [← ofReal_integral_eq_lintegral_ofReal (hφ_int N).integrable (ae_of_all _ hφ_nn)]
      have hint_val : ∫ x in Icc a₁ b, φ N x = jointIncrement f a b := by
        dsimp only [φ]
        rw [integral_const_mul]
        have hhr0 : 0 ≤ hSeq N := div_nonneg zero_le_one (by positivity)
        have hhr1 : hSeq N ≤ 1 := by
          dsimp [hSeq]
          exact div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
        rw [integral_shift_jointIncrement_clampIncrement hf hab hhr0 hhr1]
        have hpos : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        dsimp only [hSeq]
        rw [← mul_assoc, ← mul_pow, mul_one_div_cancel hpos, one_pow, one_mul]
      rw [hint_val]
    calc
      ∫⁻ x in Icc a₁ b, L x ∂volume
          ≤ Filter.liminf (fun N : ℕ ↦ ∫⁻ x in Icc a₁ b, ENNReal.ofReal (φ N x) ∂volume) atTop :=
        lintegral_liminf_le' hφ_meas
      _ = Filter.liminf (fun _ : ℕ ↦ ENNReal.ofReal (jointIncrement f a b)) atTop := by
        simp_rw [hlint_eq]
      _ = ENNReal.ofReal (jointIncrement f a b) := Filter.liminf_const _
  exact ⟨hle_L, hL_meas, hfatou⟩

end ClampedExtension

section MainTheorems

/-! ### Lebesgue differentiation theorem and quadrant joint derivatives -/

/-- If `f` is jointly monotone increasing on `Icc a b`, then `f` is jointly differentiable almost
everywhere on `Icc a b`. -/
theorem IsJointMonotoneOn.ae_jointDifferentiableAt {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b)) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), JointDifferentiableAt f x := by
  by_cases hab : a ≤ b
  · let f_ext : (Fin n → ℝ) → ℝ := fun x ↦ f (clampRect a b x)
    obtain ⟨hle_L, hL_meas, hL_int⟩ := lintegral_eLowerQuadrantDini_clamp_le hf hab
    have hL_lt_top : ∀ᵐ x ∂(volume.restrict (Icc (a - fun _ ↦ 1) b)), _ < ⊤ :=
      ae_lt_top' hL_meas (hL_int.trans_lt ENNReal.ofReal_lt_top).ne
    have hIcc_sub : Icc a b ⊆ Icc (a - fun _ ↦ 1) b := fun x hx ↦
      ⟨fun i ↦ by rw [Pi.sub_apply]; linarith [hx.1 i], hx.2⟩
    have hL_lt_top' : ∀ᵐ x ∂(volume.restrict (Icc a b)), _ < ⊤ :=
      ae_mono (Measure.restrict_mono hIcc_sub le_rfl) hL_lt_top
    have hcmp_ae := ae_eUpperQuadrantDini_le_eLowerQuadrantDini hf (fun _ ↦ true) (fun _ ↦ true)
    filter_upwards [ae_restrict_interior_Icc a b, hL_lt_top', hcmp_ae] with x hx_int hx_L hcmp
    have hf_eq : EqOn f f_ext (Icc a b) := fun y hy ↦ by
      dsimp only [f_ext]; rw [clampRect_eq_self hy]
    have hcongr := (eQuadrantDini_congr_of_eqOn hf_eq (ε := fun _ ↦ true) hx_int).1
    have hlow_lt : eLowerQuadrantDini f (fun _ ↦ true) x < ⊤ := by
      rw [hcongr]
      exact (hle_L x).trans_lt hx_L
    have heq : eLowerQuadrantDini f (fun _ ↦ true) x = eUpperQuadrantDini f (fun _ ↦ true) x :=
      le_antisymm (eLowerQuadrantDini_le_eUpperQuadrantDini f _ x) hcmp
    have hquad := hasQuadrantJointDerivAt_of_eDini_eq hf hx_int heq hlow_lt
    rw [jointDifferentiableAt_iff]
    exact ⟨_, (hasQuadrantJointDerivAt_true_iff f _ x).mp hquad⟩
  · rw [Set.Icc_eq_empty hab, Measure.restrict_empty]
    simp [ae_zero]

/-- If `f` is jointly monotone increasing on `Icc a b`, then `0 ≤ jointDeriv f x` almost
everywhere on `Icc a b`. -/
theorem IsJointMonotoneOn.ae_nonneg_jointDeriv {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b)) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), 0 ≤ jointDeriv f x := by
  filter_upwards [ae_restrict_interior_Icc a b] with x hx_int
  exact jointDeriv_nonneg_of_isJointMonotoneOn hf hx_int

/-- If `f` is jointly monotone increasing on `Icc a b`, then `jointDeriv f` is almost-everywhere
strongly measurable on `Icc a b`. -/
theorem IsJointMonotoneOn.aestronglyMeasurable_jointDeriv {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b)) :
    AEStronglyMeasurable (jointDeriv f) (volume.restrict (Icc a b)) := by
  by_cases hab : a ≤ b
  · let hSeq : ℕ → ℝ := fun N ↦ 1 / ((N + 2 : ℕ) : ℝ)
    let φ : ℕ → (Fin n → ℝ) → ℝ := fun N x ↦
      ((N + 2 : ℕ) : ℝ) ^ n * jointIncrement (clampIncrement f a b) x (x + fun _ ↦ hSeq N)
    have hφ_meas : ∀ N : ℕ, AEStronglyMeasurable (φ N) (volume.restrict (Icc a b)) := by
      intro N
      change AEStronglyMeasurable (fun x ↦ ((N + 2 : ℕ) : ℝ) ^ n *
        jointIncrement (clampIncrement f a b) x (x + fun _ ↦ 1 / ((N + 2 : ℕ) : ℝ)))
        (volume.restrict (Icc a b))
      rw [clampIncrement_diff_mul_eq_sum f a b N]
      refine Finset.aestronglyMeasurable_fun_sum _ fun s _ ↦ ?_
      exact (integrableOn_shift_clampIncrement hf hab a b _).aestronglyMeasurable.const_mul _
    have hlim : ∀ᵐ x ∂(volume.restrict (Icc a b)),
        Tendsto (fun N ↦ φ N x) atTop (𝓝 (jointDeriv f x)) := by
      filter_upwards [hf.ae_jointDifferentiableAt, ae_restrict_interior_Icc a b]
        with x hx_diff hx_int
      have htend := (hasJointDerivAt_iff f (jointDeriv f x) x).mp hx_diff.hasJointDerivAt
      have htend_seq := htend.comp tendsto_inv_add_two
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
      have hev_mem : ∀ᶠ N in atTop, hSeq N ∈ Ioo 0 ρ :=
        tendsto_inv_add_two.eventually (Ioo_mem_nhdsGT hρ)
      refine htend_seq.congr' ?_
      filter_upwards [hev_mem] with N hN
      have hsub := (quadrant_Icc_subset_ball x (fun _ ↦ true) hN.1 hN.2).trans hball
      simp only [quadrantLower_true, quadrantUpper_true] at hsub
      have hle : x ≤ x + fun _ ↦ hSeq N := fun i ↦ by
        rw [Pi.add_apply]; exact le_add_of_nonneg_right hN.1.le
      have hcongr : jointIncrement f x (x + fun _ ↦ hSeq N) =
          jointIncrement (fun y ↦ f (clampRect a b y)) x (x + fun _ ↦ hSeq N) :=
        jointIncrement_congr hle (fun y hy ↦ congrArg f (clampRect_eq_self (hsub hy)).symm)
      simp only [Function.comp_apply, φ, jointIncrement_clampIncrement]
      rw [hcongr]
      have hpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      dsimp only [hSeq]
      rw [one_div, div_eq_mul_inv, inv_pow, inv_inv, mul_comm]
    exact aestronglyMeasurable_of_tendsto_ae atTop hφ_meas hlim
  · rw [Set.Icc_eq_empty hab, Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure _

private lemma lintegral_ofReal_jointDeriv_le {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b))
    (hab : a ≤ b) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (jointDeriv f x) ∂volume ≤
      ENNReal.ofReal (jointIncrement f a b) := by
  let f_ext : (Fin n → ℝ) → ℝ := fun x ↦ f (clampRect a b x)
  obtain ⟨hle_L, _, hL_int⟩ := lintegral_eLowerQuadrantDini_clamp_le hf hab
  have hae : ∀ᵐ x ∂(volume.restrict (Icc a b)),
      ENNReal.ofReal (jointDeriv f x) ≤
        Filter.liminf
          (fun N : ℕ ↦ ENNReal.ofReal
            (((N + 2 : ℕ) : ℝ) ^ n *
              jointIncrement (clampIncrement f a b) x (x + fun _ ↦ 1 / ((N + 2 : ℕ) : ℝ))))
          atTop := by
    filter_upwards [hf.ae_jointDifferentiableAt, ae_restrict_interior_Icc a b]
      with x hx_diff hx_int
    have hquad := (hasQuadrantJointDerivAt_true_iff f (jointDeriv f x) x).mpr
      hx_diff.hasJointDerivAt
    have hdini := (eQuadrantDini_eq_ofReal_of_hasQuadrantJointDerivAt hquad).1
    have hf_eq : EqOn f f_ext (Icc a b) := fun y hy ↦ by
      dsimp only [f_ext]; rw [clampRect_eq_self hy]
    have hcongr := (eQuadrantDini_congr_of_eqOn hf_eq (ε := fun _ ↦ true) hx_int).1
    rw [← hdini, hcongr]
    exact hle_L x
  have hIcc_sub : Icc a b ⊆ Icc (a - fun _ ↦ 1) b := fun x hx ↦
    ⟨fun i ↦ by rw [Pi.sub_apply]; linarith [hx.1 i], hx.2⟩
  calc
    ∫⁻ x in Icc a b, ENNReal.ofReal (jointDeriv f x) ∂volume
        ≤ ∫⁻ x in Icc a b, _ ∂volume := lintegral_mono_ae hae
    _ ≤ ∫⁻ x in Icc (a - fun _ ↦ 1) b, _ ∂volume := lintegral_mono_set hIcc_sub
    _ ≤ ENNReal.ofReal (jointIncrement f a b) := hL_int

/-- If `f` is jointly monotone increasing on `Icc a b`, then `jointDeriv f` is integrable on
`Icc a b`. -/
theorem IsJointMonotoneOn.integrableOn_jointDeriv {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b)) :
    IntegrableOn (jointDeriv f) (Icc a b) volume := by
  by_cases hab : a ≤ b
  · refine ⟨hf.aestronglyMeasurable_jointDeriv, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hf.ae_nonneg_jointDeriv]
    exact (lintegral_ofReal_jointDeriv_le hf hab).trans_lt ENNReal.ofReal_lt_top
  · rw [Set.Icc_eq_empty hab]
    exact integrableOn_empty

/-- **Lebesgue differentiation theorem for jointly monotone functions**:
if `f` is jointly monotone increasing on `Icc a b` (`a ≤ b`), then
`∫ x in Icc a b, jointDeriv f x ≤ jointIncrement f a b`. -/
theorem IsJointMonotoneOn.integral_jointDeriv_le {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b))
    (hab : a ≤ b) :
    ∫ x in Icc a b, jointDeriv f x ≤ jointIncrement f a b := by
  have h_enn :
      ENNReal.ofReal (∫ x in Icc a b, jointDeriv f x) ≤ ENNReal.ofReal (jointIncrement f a b) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrableOn_jointDeriv hf.ae_nonneg_jointDeriv]
    exact lintegral_ofReal_jointDeriv_le hf hab
  have hinc_nn : 0 ≤ jointIncrement f a b :=
    hf.nonneg (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  exact (ENNReal.ofReal_le_ofReal_iff hinc_nn).mp h_enn

/-- If `f` is jointly monotone increasing on `Icc a b`, then for every quadrant `ε : Fin n → Bool`,
`f` is quadrant jointly differentiable in quadrant `ε` almost everywhere on `Icc a b`. -/
theorem IsJointMonotoneOn.ae_quadrantJointDifferentiableAt {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b))
    (ε : Fin n → Bool) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), QuadrantJointDifferentiableAt f ε x := by
  let a' : Fin n → ℝ := fun i ↦ if ε i then a i else -b i
  let b' : Fin n → ℝ := fun i ↦ if ε i then b i else -a i
  let f' : (Fin n → ℝ) → ℝ := fun y ↦ quadrantSign ε * f (quadrantReflect ε y)
  have hf' : IsJointMonotoneOn f' (Icc a' b') := isJointMonotoneOn_quadrantReflect_Icc hf ε
  have hae' : ∀ᵐ y ∂volume, y ∈ Icc a' b' → JointDifferentiableAt f' y :=
    (ae_restrict_iff' measurableSet_Icc).mp hf'.ae_jointDifferentiableAt
  have hae : ∀ᵐ x ∂volume, quadrantReflect ε x ∈ Icc a' b' →
      JointDifferentiableAt f' (quadrantReflect ε x) :=
    (measurePreserving_quadrantReflect ε).quasiMeasurePreserving.ae hae'
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hae] with x hx hx_mem
  rw [quadrantJointDifferentiableAt_iff_jointDifferentiableAt]
  exact hx ((quadrantReflect_mem_Icc_iff ε a b x).mpr hx_mem)

/-- If `f` is jointly monotone increasing on `Icc a b`, then for any two quadrants
`ε, ε' : Fin n → Bool`, `quadrantJointDeriv f ε x = quadrantJointDeriv f ε' x` for almost every
`x ∈ Icc a b`. -/
theorem IsJointMonotoneOn.ae_quadrantJointDeriv_eq {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointMonotoneOn f (Icc a b))
    (ε ε' : Fin n → Bool) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), quadrantJointDeriv f ε x = quadrantJointDeriv f ε' x := by
  by_cases hab : a ≤ b
  · have hcmp₁ := ae_eUpperQuadrantDini_le_eLowerQuadrantDini hf ε ε'
    have hcmp₂ := ae_eUpperQuadrantDini_le_eLowerQuadrantDini hf ε' ε
    filter_upwards [hf.ae_quadrantJointDifferentiableAt ε,
      hf.ae_quadrantJointDifferentiableAt ε', ae_restrict_interior_Icc a b,
      hcmp₁, hcmp₂] with x hdiff₁ hdiff₂ hx_int hc₁ hc₂
    have hnn₁ := quadrantJointDeriv_nonneg_of_isJointMonotoneOn hf hx_int (ε := ε)
    have hnn₂ := quadrantJointDeriv_nonneg_of_isJointMonotoneOn hf hx_int (ε := ε')
    have hd₁ := eQuadrantDini_eq_ofReal_of_hasQuadrantJointDerivAt hdiff₁.hasQuadrantJointDerivAt
    have hd₂ := eQuadrantDini_eq_ofReal_of_hasQuadrantJointDerivAt hdiff₂.hasQuadrantJointDerivAt
    have heq_enn : ENNReal.ofReal (quadrantJointDeriv f ε x) =
        ENNReal.ofReal (quadrantJointDeriv f ε' x) := by
      refine le_antisymm ?_ ?_
      · rw [← hd₁.2, ← hd₂.1]; exact hc₂
      · rw [← hd₂.2, ← hd₁.1]; exact hc₁
    exact (ENNReal.toReal_ofReal hnn₁).symm.trans
      ((congrArg ENNReal.toReal heq_enn).trans (ENNReal.toReal_ofReal hnn₂))
  · rw [Set.Icc_eq_empty hab, Measure.restrict_empty]
    simp [ae_zero]

end MainTheorems

end Papers.arxiv_2505_01300
