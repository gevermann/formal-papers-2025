module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.YangBaxter
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Contour Integrals, Proposition A.1 Vanishing, and Initial Condition

Formalization of `\eqref{1227pm824}` and Appendix A of Eunghyun Lee, *Multispecies totally
asymmetric simple exclusion process with long-range swap* (`arXiv:2509.00830v1`), under standard
Lean axioms.

## Main declarations

* `mem_inversions_iff`, `dashCircleIntegral`, `iteratedContourIntegral`,
  `iteratedContourIntegral_prod`, `iteratedContourIntegral_sum`: inversion bridge and normalized
  iterated contour integrals.
* `leftInvFactor`, `rightInvFactor`, `termFactor`, `contourMatrix`, `contourMatrix_eq_sum_prod`:
  `\eqref{1227pm824}` and permutation-separated product expansion.
* `dashCircleIntegral_zpow`, `dashCircleIntegral_eq_zero_of_poly_agree`,
  `dashCircleIntegral_eq_zero_of_exterior_sq`: 1D Cauchy residue and vanishing lemmas.
* `prop_A_2_contour_vanish`, `contourMatrix_eq_zero_of_lt`, `contourMatrix_zero`: Proposition A.1
  (`\label{105pm824}`, lines 2088–2167), support vanishing for $x_i < y_i$, and `t = 0` initial
  condition (lines 1883–1937).

## Source correspondence

* Section 3.3, Theorem 3.14 (`\label{352pm830}`, `\eqref{1227pm824}`,
  `Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:1883-1937`) and
  Appendix A, Proposition A.1 (`\label{105pm824}`, `lines 2088-2167`): `mem_inversions_iff`,
  `contourMatrix`, `contourMatrix_eq_sum_prod`, `prop_A_2_contour_vanish`,
  `contourMatrix_eq_zero_of_lt`, `contourMatrix_zero`.

## Formalization Notes

* Line 1931 in the proof sketch of Theorem `\label{352pm830}` writes $\xi_i^{x_i - y_i - 1}$
  instead of $\xi_{\sigma(i)}^{x_i - y_{\sigma(i)} - 1}$; the theorem statement `\eqref{1227pm824}`
  and Appendix A Proposition `\label{105pm824}` (`line 2095`) carry the correct index.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix BigOperators Finset TauCeti

/-! ### Inversions bridge and permutation index bounds -/

/-- Bridge between `Finset.univ.inversions σ` and Appendix A's `i < j ∧ σ j < σ i`. -/
theorem mem_inversions_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ Finset.univ.inversions σ ↔ p.1 < p.2 ∧ σ p.2 < σ p.1 := by simp [Finset.mem_inversions]

private theorem strictMono_add_nat_sub_le {n : ℕ} {f : Fin n → ℤ} (hf : StrictMono f)
    {a b : Fin n} (hab : a ≤ b) : f a + ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) ≤ f b := by
  have h : ∀ d : ℕ, ∀ x y : Fin n, (y : ℕ) = (x : ℕ) + d → f x + (d : ℤ) ≤ f y := by
    intro d; induction d with
    | zero => intro x y hxy; rw [show x = y from Fin.ext (by omega)]; simp
    | succ d ih =>
        intro x y hxy; let z : Fin n := ⟨(x : ℕ) + d, by omega⟩
        have h1 := ih x z rfl
        have h2 := Int.add_one_le_of_lt (hf (show z < y by change (x : ℕ) + d < y; omega))
        omega
  have := h ((b : ℕ) - (a : ℕ)) a b (by have : (a : ℕ) ≤ b := hab; omega); omega

private theorem filter_fst_inversions_eq_empty_of_min {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : Fin n} (hmin : ∀ r : Fin n, i ≤ r → σ i ≤ σ r) :
    (Finset.univ.inversions σ).filter (fun p ↦ σ p.1 = σ i) = ∅ := by
  ext p
  simp only [Finset.mem_filter, mem_inversions_iff, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hp1, hp2⟩ hσ; obtain rfl := σ.injective hσ; exact not_le_of_gt hp2 (hmin p.2 hp1.le)

private theorem filter_snd_inversions_eq_empty_of_max {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : Fin n} (hmax : ∀ r : Fin n, r ≤ i → σ r ≤ σ i) :
    (Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = σ i) = ∅ := by
  ext p
  simp only [Finset.mem_filter, mem_inversions_iff, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hp1, hp2⟩ hσ; obtain rfl := σ.injective hσ; exact not_le_of_gt hp2 (hmax p.1 hp1.le)

private theorem card_filter_snd_inversions_le_of_min {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : Fin n} (hmin : ∀ r : Fin n, i ≤ r → σ i ≤ σ r) :
    ((Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = σ i)).card ≤ (i : ℕ) - (σ i : ℕ) := by
  let S := (Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = σ i)
  have hsub : (Finset.Iio (σ i)).image σ.symm ⊆ Finset.Iio i := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨w, hw, rfl⟩
    rw [Finset.mem_Iio] at hw ⊢; by_contra hnot
    exact not_le_of_gt hw (by simpa using hmin (σ.symm w) (not_lt.mp hnot))
  have hinj : Set.InjOn Prod.fst (S : Set (Fin n × Fin n)) := fun p hp q hq hpq ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, S] at hp hq
    exact Prod.ext hpq (σ.injective (hp.2.trans hq.2.symm))
  have hmaps : Set.MapsTo Prod.fst (S : Set (Fin n × Fin n))
      ((Finset.Iio i \ (Finset.Iio (σ i)).image σ.symm : Finset (Fin n)) : Set (Fin n)) :=
    fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, mem_inversions_iff, S] at hp
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_image]
      refine ⟨σ.injective hp.2 ▸ hp.1.1, ?_⟩
      rintro ⟨w, hw, hpw⟩; rw [Finset.mem_Iio] at hw
      exact not_lt_of_gt hp.1.2 (hp.2 ▸ (show σ p.1 = w from hpw ▸ σ.apply_symm_apply w) ▸ hw)
  have hle := Finset.card_le_card_of_injOn Prod.fst hmaps hinj
  rwa [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ σ.symm.injective,
    Fin.card_Iio, Fin.card_Iio] at hle

private theorem card_filter_fst_inversions_le_of_max_le {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : Fin n} (hmax : ∀ r : Fin n, r ≤ i → σ r ≤ σ i) :
    ((Finset.univ.inversions σ).filter (fun p ↦ σ p.1 = σ i)).card ≤ (σ i : ℕ) - (i : ℕ) := by
  let S := (Finset.univ.inversions σ).filter (fun p ↦ σ p.1 = σ i)
  have hsub : (Finset.Iio i).image σ ⊆ Finset.Iio (σ i) := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨r, hr, rfl⟩
    rw [Finset.mem_Iio] at hr ⊢
    exact lt_of_le_of_ne (hmax r hr.le) fun h ↦ ne_of_lt hr (σ.injective h)
  have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ σ p.2) (S : Set (Fin n × Fin n)) :=
    fun p hp q hq hpq ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, S] at hp hq
      exact Prod.ext (σ.injective (hp.2.trans hq.2.symm)) (σ.injective hpq)
  have hmaps : Set.MapsTo (fun p : Fin n × Fin n ↦ σ p.2) (S : Set (Fin n × Fin n))
      ((Finset.Iio (σ i) \ (Finset.Iio i).image σ : Finset (Fin n)) : Set (Fin n)) :=
    fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, mem_inversions_iff, S] at hp
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_image]
      refine ⟨hp.2 ▸ hp.1.2, ?_⟩
      rintro ⟨r, hr, hpr⟩; rw [Finset.mem_Iio] at hr
      rw [σ.injective hp.2, σ.injective hpr.symm] at hp; exact not_lt_of_gt hp.1.1 hr
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ σ.injective,
    Fin.card_Iio, Fin.card_Iio] at hle

private theorem exists_min_moved_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ i : Fin n, i < σ i ∧ (∀ m : Fin n, m < i → σ m = m) := by
  let A : Finset (Fin n) := Finset.univ.filter (fun m ↦ σ m ≠ m)
  have hA : A.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    exact hσ (Equiv.ext fun m ↦ by_contra fun hm ↦
      Finset.notMem_empty m (hem ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩))
  let i := A.min' hA
  have hi : σ i ≠ i := (Finset.mem_filter.mp (A.min'_mem hA)).2
  have hfix : ∀ m : Fin n, m < i → σ m = m := fun m hm ↦ by_contra fun hne ↦
    not_le_of_gt hm (A.min'_le m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩))
  rcases lt_trichotomy (σ i) i with hlt | heq | hgt
  · exact absurd (σ.injective (hfix (σ i) hlt)) hi
  · exact absurd heq hi
  · exact ⟨i, hgt, hfix⟩

/-! ### Normalized circle integrals and iterated contour integrals -/

/-- Normalized contour integral $(2\pi i)^{-1} \oint_{C(0, R)} f(z)\,dz$. -/
noncomputable def dashCircleIntegral (f : ℂ → ℂ) (R : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, R), f z)

theorem dashCircleIntegral_def (f : ℂ → ℂ) (R : ℝ) :
    dashCircleIntegral f R = (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, R), f z) := by rfl

@[simp] theorem dashCircleIntegral_zero_fun (R : ℝ) :
    dashCircleIntegral (fun _ ↦ 0) R = 0 := by simp [dashCircleIntegral, circleIntegral]

@[simp] theorem dashCircleIntegral_radius_zero (f : ℂ → ℂ) :
    dashCircleIntegral f 0 = 0 := by simp [dashCircleIntegral]

theorem dashCircleIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (R : ℝ) :
    dashCircleIntegral (fun z ↦ c * f z) R = c * dashCircleIntegral f R := by
  rw [dashCircleIntegral, circleIntegral.integral_const_mul, dashCircleIntegral, mul_left_comm]

theorem dashCircleIntegral_mul_const (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    dashCircleIntegral (fun z ↦ f z * c) R = dashCircleIntegral f R * c := by
  simpa only [mul_comm] using dashCircleIntegral_const_mul c f R

theorem dashCircleIntegral_congr {f g : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (h : Set.EqOn f g (Metric.sphere 0 R)) :
    dashCircleIntegral f R = dashCircleIntegral g R := by
  rw [dashCircleIntegral, circleIntegral.integral_congr hR h, dashCircleIntegral]

private theorem dashCircleIntegral_congr_abs {f g : ℂ → ℂ} {R : ℝ}
    (h : Set.EqOn f g (Metric.sphere 0 |R|)) :
    dashCircleIntegral f R = dashCircleIntegral g R := by
  rw [dashCircleIntegral, dashCircleIntegral]; congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by simp [h (circleMap_mem_sphere' 0 R θ)]

theorem dashCircleIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (R : ℝ)
    (hf : ∀ i ∈ s, CircleIntegrable (f i) 0 R) :
    dashCircleIntegral (fun z ↦ ∑ i ∈ s, f i z) R = ∑ i ∈ s, dashCircleIntegral (f i) R := by
  simp only [dashCircleIntegral, circleIntegral.integral_fun_sum hf, Finset.mul_sum]

/-- Recursive $n$-fold normalized contour integral over circles of radius `R` centered at `0`. -/
noncomputable def iteratedContourIntegral : ∀ n : ℕ, ((Fin n → ℂ) → ℂ) → ℝ → ℂ
  | 0, f, _ => f Fin.elim0
  | n + 1, f, R =>
      dashCircleIntegral (fun z ↦ iteratedContourIntegral n (fun tail ↦ f (Fin.cons z tail)) R) R

@[simp] theorem iteratedContourIntegral_zero (f : (Fin 0 → ℂ) → ℂ) (R : ℝ) :
    iteratedContourIntegral 0 f R = f Fin.elim0 := by rfl

@[simp] theorem iteratedContourIntegral_succ (n : ℕ) (f : (Fin (n + 1) → ℂ) → ℂ) (R : ℝ) :
    iteratedContourIntegral (n + 1) f R =
      dashCircleIntegral
        (fun z ↦ iteratedContourIntegral n (fun tail ↦ f (Fin.cons z tail)) R) R := by rfl

theorem iteratedContourIntegral_congr {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hfg : ∀ ξ : Fin n → ℂ, (∀ k, ξ k ∈ Metric.sphere 0 R) → f ξ = g ξ) :
    iteratedContourIntegral n f R = iteratedContourIntegral n g R := by
  induction n with
  | zero => exact hfg Fin.elim0 fun k ↦ k.elim0
  | succ n ih =>
      exact dashCircleIntegral_congr hR fun z hz ↦ ih fun tail htail ↦ hfg _ (Fin.cases hz htail)

theorem iteratedContourIntegral_const_mul {n : ℕ} (c : ℂ) (f : (Fin n → ℂ) → ℂ) (R : ℝ) :
    iteratedContourIntegral n (fun ξ ↦ c * f ξ) R = c * iteratedContourIntegral n f R := by
  induction n with
  | zero => simp
  | succ n ih => simp only [iteratedContourIntegral_succ, ih, dashCircleIntegral_const_mul]

theorem iteratedContourIntegral_mul_const {n : ℕ} (f : (Fin n → ℂ) → ℂ) (c : ℂ) (R : ℝ) :
    iteratedContourIntegral n (fun ξ ↦ f ξ * c) R = iteratedContourIntegral n f R * c := by
  simpa only [mul_comm] using iteratedContourIntegral_const_mul c f R

/-- Iterated contour integral of a separable product factors into 1D contour integrals. -/
theorem iteratedContourIntegral_prod {n : ℕ} (g : Fin n → ℂ → ℂ) (R : ℝ) :
    iteratedContourIntegral n (fun ξ ↦ ∏ k : Fin n, g k (ξ k)) R =
      ∏ k : Fin n, dashCircleIntegral (g k) R := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [iteratedContourIntegral_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        iteratedContourIntegral_const_mul, ih (fun k ↦ g k.succ), dashCircleIntegral_mul_const]

private theorem continuous_fin_cons {P : Type*} [TopologicalSpace P] {n : ℕ}
    {z : P → ℂ} {tail : P → (Fin n → ℂ)} (hz : Continuous z) (htail : Continuous tail) :
    Continuous (fun p ↦ (Fin.cons (z p) (tail p) : Fin (n + 1) → ℂ)) :=
  continuous_pi_iff.mpr <| Fin.cases (by simpa only [Fin.cons_zero] using hz)
    fun j ↦ by simp only [Fin.cons_succ]; exact (continuous_apply j).comp htail

private theorem continuousOn_iteratedContourIntegral {P : Type*} [TopologicalSpace P] {n : ℕ}
    {F : P → (Fin n → ℂ) → ℂ} {U : Set P} {R : ℝ}
    (hF : ContinuousOn (fun q : P × (Fin n → ℂ) ↦ F q.1 q.2)
      (U ×ˢ {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|})) :
    ContinuousOn (fun p ↦ iteratedContourIntegral n (F p) R) U := by
  induction n generalizing P with
  | zero =>
      simp only [iteratedContourIntegral_zero]
      exact hF.comp (Continuous.prodMk continuous_id
        (continuous_const (y := (Fin.elim0 : Fin 0 → ℂ)))).continuousOn
        fun p hp ↦ ⟨hp, fun k ↦ k.elim0⟩
  | succ n ih =>
      simp only [iteratedContourIntegral_succ, dashCircleIntegral]
      refine continuousOn_const.mul ?_
      have hsub := ih (P := P × ℂ) (F := fun q tail ↦ F q.1 (Fin.cons q.2 tail))
        (U := U ×ˢ Metric.sphere (0 : ℂ) |R|) (hF.comp (Continuous.prodMk
          (continuous_fst.comp continuous_fst) (continuous_fin_cons
            (continuous_snd.comp continuous_fst) continuous_snd)).continuousOn
          fun ⟨⟨p, z⟩, tail⟩ ⟨⟨hp, hz⟩, htail⟩ ↦ ⟨hp, Fin.cases hz htail⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      let G : U → ℝ → ℂ := fun p θ ↦ (circleMap 0 R θ * Complex.I) *
        iteratedContourIntegral n (fun tail ↦ F p.1 (Fin.cons (circleMap 0 R θ) tail)) R
      have hG : Continuous (Function.uncurry G) :=
        (((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const).mul
          (hsub.comp_continuous (Continuous.prodMk continuous_subtype_val.fst'
            ((continuous_circleMap 0 R).comp continuous_snd))
            fun q ↦ ⟨q.1.2, circleMap_mem_sphere' 0 R q.2⟩)
      have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) hG 0 (2 * Real.pi)
      rwa [show (U.domRestrict fun p ↦ ∮ z in C(0, R),
            iteratedContourIntegral n (fun tail ↦ F p (Fin.cons z tail)) R) =
          fun p : U ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, G p θ from funext fun p ↦ by
            simp [Set.domRestrict, circleIntegral, G, deriv_circleMap, smul_eq_mul]]

/-- Iterated contour integral commutes with finite sums of torus-continuous functions. -/
theorem iteratedContourIntegral_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    (f : ι → (Fin n → ℂ) → ℂ) (R : ℝ)
    (hf : ∀ i ∈ s,
      ContinuousOn (f i) {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|}) :
    iteratedContourIntegral n (fun ξ ↦ ∑ i ∈ s, f i ξ) R =
      ∑ i ∈ s, iteratedContourIntegral n (f i) R := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [iteratedContourIntegral_succ]
      have hcongr : Set.EqOn
          (fun z ↦ iteratedContourIntegral n (fun tail ↦ ∑ i ∈ s, f i (Fin.cons z tail)) R)
          (fun z ↦ ∑ i ∈ s, iteratedContourIntegral n (fun tail ↦ f i (Fin.cons z tail)) R)
          (Metric.sphere 0 |R|) := fun z hz ↦
        ih (fun i tail ↦ f i (Fin.cons z tail)) fun i hi ↦
          (hf i hi).comp
            (continuous_fin_cons (continuous_const (y := z)) continuous_id).continuousOn
            fun tail htail ↦ Fin.cases hz htail
      rw [dashCircleIntegral_congr_abs hcongr, dashCircleIntegral_sum]
      exact fun i hi ↦ ContinuousOn.circleIntegrable' <|
        continuousOn_iteratedContourIntegral (P := ℂ) (U := Metric.sphere (0 : ℂ) |R|) <|
          (hf i hi).comp (continuous_fin_cons continuous_fst continuous_snd).continuousOn
            fun ⟨z, tail⟩ ⟨hz, htail⟩ ↦ Fin.cases hz htail

/-! ### Contour matrix representation and separable expansion -/

/-- Factor of `scatterFactor z ξα a b` depending only on the first parameter `z = ξ_β`. -/
noncomputable def leftInvFactor (z : ℂ) {N : ℕ} (a b : Fin N) : ℂ :=
  if a = b then -(z / (1 - z)) else if b < a then z else 1

theorem leftInvFactor_def (z : ℂ) {N : ℕ} (a b : Fin N) :
    leftInvFactor z a b = if a = b then -(z / (1 - z)) else if b < a then z else 1 := by rfl

/-- Factor of `scatterFactor ξβ z a b` depending only on the second parameter `z = ξ_α`. -/
noncomputable def rightInvFactor (z : ℂ) {N : ℕ} (a b : Fin N) : ℂ :=
  if a = b then (1 - z) / z else if b < a then 1 else z⁻¹

theorem rightInvFactor_def (z : ℂ) {N : ℕ} (a b : Fin N) :
    rightInvFactor z a b = if a = b then (1 - z) / z else if b < a then 1 else z⁻¹ := by rfl

theorem scatterFactor_eq_leftInvFactor_mul_rightInvFactor (ξβ ξα : ℂ) {N : ℕ} (a b : Fin N) :
    scatterFactor ξβ ξα a b = leftInvFactor ξβ a b * rightInvFactor ξα a b := by
  rw [scatterFactor_def, leftInvFactor_def, rightInvFactor_def]; split_ifs
  · rw [neg_mul, div_mul_div_comm, neg_div, mul_comm ξβ]
  · rw [mul_one]
  · rw [one_mul]

/-- Single-variable factor in the `σ`-summand of `contourMatrix` at coordinate `k = σ i`. -/
noncomputable def termFactor {n N : ℕ} (X : PosVec n) (Y : OrderedPos n) (t : ℝ)
    (σ : Equiv.Perm (Fin n)) (ν : Word n N) (k : Fin n) (z : ℂ) : ℂ :=
  z ^ (X (σ⁻¹ k) - Y.1 k - 1) * Complex.exp (betheEps z * (t : ℂ)) *
    (∏ p ∈ (Finset.univ.inversions σ).filter (fun p ↦ σ p.1 = k),
      leftInvFactor z (ν (σ p.2)) (ν k)) *
    (∏ p ∈ (Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = k),
      rightInvFactor z (ν k) (ν (σ p.1)))

theorem termFactor_def {n N : ℕ} (X : PosVec n) (Y : OrderedPos n) (t : ℝ)
    (σ : Equiv.Perm (Fin n)) (ν : Word n N) (k : Fin n) (z : ℂ) :
    termFactor X Y t σ ν k z =
      z ^ (X (σ⁻¹ k) - Y.1 k - 1) * Complex.exp (betheEps z * (t : ℂ)) *
        (∏ p ∈ (Finset.univ.inversions σ).filter (fun p ↦ σ p.1 = k),
          leftInvFactor z (ν (σ p.2)) (ν k)) *
        (∏ p ∈ (Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = k),
          rightInvFactor z (ν k) (ν (σ p.1))) := by rfl

private theorem differentiableOn_termFactor {n N : ℕ} (X : PosVec n) (Y : OrderedPos n) (t : ℝ)
    (σ : Equiv.Perm (Fin n)) (ν : Word n N) (k : Fin n) :
    DifferentiableOn ℂ (termFactor X Y t σ ν k) {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
  rw [funext (termFactor_def X Y t σ ν k)]
  refine (((?_: DifferentiableOn ℂ _ _).mul ?_).mul ?_).mul ?_
  · exact fun z (hz : z ≠ 0 ∧ z ≠ 1) ↦ (hasDerivAt_zpow (X (σ⁻¹ k) - Y.1 k - 1) z
      (Or.inl hz.1)).differentiableAt.differentiableWithinAt
  · refine DifferentiableOn.cexp ?_
    simp_rw [betheEps_def]
    exact ((differentiableOn_id.inv fun _ (hz : _ ∧ _) ↦ hz.1).sub
      (differentiableOn_const _)).mul (differentiableOn_const _)
  · refine DifferentiableOn.fun_finsetProd fun p _ ↦ ?_
    rw [show (fun z ↦ leftInvFactor z (ν (σ p.2)) (ν k)) =
        if ν (σ p.2) = ν k then (fun z ↦ -(z / (1 - z)))
        else if ν k < ν (σ p.2) then (fun z ↦ z) else (fun _ ↦ 1) from
        funext fun z ↦ by rw [leftInvFactor_def]; split_ifs <;> rfl]
    split_ifs <;> [exact (differentiableOn_id.div
      ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id)
      fun _ (hz : _ ∧ _) ↦ sub_ne_zero.mpr (Ne.symm hz.2)).neg;
      exact differentiableOn_id; exact differentiableOn_const _]
  · refine DifferentiableOn.fun_finsetProd fun p _ ↦ ?_
    rw [show (fun z ↦ rightInvFactor z (ν k) (ν (σ p.1))) =
        if ν k = ν (σ p.1) then (fun z ↦ (1 - z) / z)
        else if ν (σ p.1) < ν k then (fun _ ↦ 1) else (fun z ↦ z⁻¹) from
        funext fun z ↦ by rw [rightInvFactor_def]; split_ifs <;> rfl]
    split_ifs <;> [exact ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).div
      differentiableOn_id fun _ (hz : _ ∧ _) ↦ hz.1;
      exact differentiableOn_const _; exact differentiableOn_id.inv fun _ (hz : _ ∧ _) ↦ hz.1]

/-- Contour-integral representation `\eqref{1227pm824}` of $\mathbf{P}_Y(X; t)$. -/
noncomputable def contourMatrix (n N : ℕ) (R : ℝ) (Y : OrderedPos n) (X : PosVec n) (t : ℝ) :
    Matrix (Word n N) (Word n N) ℂ :=
  Matrix.of fun π ν ↦
    iteratedContourIntegral n
      (fun ξ ↦ betheAnsatz n N ξ X t π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1)) R

theorem contourMatrix_def (n N : ℕ) (R : ℝ) (Y : OrderedPos n) (X : PosVec n) (t : ℝ) :
    contourMatrix n N R Y X t = Matrix.of fun π ν ↦
      iteratedContourIntegral n
        (fun ξ ↦ betheAnsatz n N ξ X t π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1)) R := by rfl

@[simp] theorem contourMatrix_apply (n N : ℕ) (R : ℝ) (Y : OrderedPos n) (X : PosVec n) (t : ℝ)
    (π ν : Word n N) : contourMatrix n N R Y X t π ν =
      iteratedContourIntegral n
        (fun ξ ↦ betheAnsatz n N ξ X t π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1)) R := by rfl

private theorem single_scatter_mul_prod_eq {n N : ℕ} (Y : OrderedPos n) (X : PosVec n) (t : ℝ)
    (σ : Equiv.Perm (Fin n)) (π ν : Word n N) {ξ : Fin n → ℂ} (hξ : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1) :
    (∏ i : Fin n, ξ (σ i) ^ X i * Complex.exp (betheEps (ξ i) * (t : ℂ))) *
        scatterA n N σ ξ π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1) =
      (if π = ν ∘ σ then (1 : ℂ) else 0) * ∏ k : Fin n, termFactor X Y t σ ν k (ξ k) := by
  rw [scatterA_apply σ hξ π ν]; split_ifs with hπ
  · have hsplit :
        (∏ p ∈ Finset.univ.inversions σ,
          scatterFactor (ξ (σ p.1)) (ξ (σ p.2)) (ν (σ p.2)) (ν (σ p.1))) =
        (∏ k : Fin n, ∏ p ∈ (Finset.univ.inversions σ).filter (fun p ↦ σ p.1 = k),
          leftInvFactor (ξ k) (ν (σ p.2)) (ν k)) *
        (∏ k : Fin n, ∏ p ∈ (Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = k),
          rightInvFactor (ξ k) (ν k) (ν (σ p.1))) := by
      simp_rw [scatterFactor_eq_leftInvFactor_mul_rightInvFactor, Finset.prod_mul_distrib]
      congr 1
      · rw [← Finset.prod_fiberwise (Finset.univ.inversions σ) (fun p ↦ σ p.1)]
        exact Finset.prod_congr rfl fun _ _ ↦
          Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      · rw [← Finset.prod_fiberwise (Finset.univ.inversions σ) (fun p ↦ σ p.2)]
        exact Finset.prod_congr rfl fun _ _ ↦
          Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    have hxpow : (∏ i : Fin n, ξ (σ i) ^ X i * Complex.exp (betheEps (ξ i) * (t : ℂ))) *
        (∏ i : Fin n, ξ i ^ (-Y.1 i - 1)) =
        ∏ k : Fin n, ξ k ^ (X (σ⁻¹ k) - Y.1 k - 1) * Complex.exp (betheEps (ξ k) * (t : ℂ)) := by
      rw [Finset.prod_mul_distrib]
      have hperm : (∏ i : Fin n, ξ (σ i) ^ X i) = ∏ k : Fin n, ξ k ^ X (σ⁻¹ k) := by
        rw [← Equiv.prod_comp σ.symm (fun i ↦ ξ (σ i) ^ X i)]
        exact Finset.prod_congr rfl fun k _ ↦ by rw [σ.apply_symm_apply]; rfl
      rw [hperm, mul_assoc, mul_comm (∏ i : Fin n, Complex.exp (betheEps (ξ i) * (t : ℂ))),
        ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [← zpow_add₀ (hξ k).1]; congr 2; ring
    rw [mul_right_comm _ (∏ p ∈ Finset.univ.inversions σ, _), hxpow, hsplit, one_mul]
    simp_rw [termFactor_def, ← Finset.prod_mul_distrib, mul_assoc]
  · simp

/-- Expansion of `contourMatrix` into a sum over permutations $\sigma \in \mathcal{S}_n$ of
products of 1D contour integrals of `termFactor`. -/
theorem contourMatrix_eq_sum_prod {n N : ℕ} {R : ℝ} (hR : 1 < R) (Y : OrderedPos n)
    (X : PosVec n) (t : ℝ) (π ν : Word n N) :
    contourMatrix n N R Y X t π ν =
      ∑ σ : Equiv.Perm (Fin n),
        (if π = ν ∘ σ then (1 : ℂ) else 0) *
          ∏ k : Fin n, dashCircleIntegral (termFactor X Y t σ ν k) R := by
  have hR0 : 0 ≤ R := by linarith
  have hcongr := iteratedContourIntegral_congr (n := n)
    (f := fun ξ ↦ betheAnsatz n N ξ X t π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1))
    (g := fun ξ ↦ ∑ σ : Equiv.Perm (Fin n),
      (if π = ν ∘ σ then (1 : ℂ) else 0) * ∏ k : Fin n, termFactor X Y t σ ν k (ξ k)) hR0
    fun ξ hξ ↦ by
      rw [betheAnsatz_def]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ single_scatter_mul_prod_eq Y X t σ π ν fun a ↦ ?_
      have ha : ‖ξ a‖ = R := by simpa using hξ a
      exact ⟨fun h0 ↦ by simp [h0] at ha; linarith, fun h1 ↦ by simp [h1] at ha; linarith⟩
  rw [contourMatrix_apply, hcongr, iteratedContourIntegral_sum]
  · exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [iteratedContourIntegral_const_mul, iteratedContourIntegral_prod]
  · intro σ _
    refine continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun k _ ↦ ?_)
    exact ((differentiableOn_termFactor X Y t σ ν k).continuousOn.mono fun z hz ↦ by
      have hz' : ‖z‖ = |R| := by simpa using hz
      rw [abs_of_nonneg hR0] at hz'
      exact ⟨fun h0 ↦ by simp [h0] at hz'; linarith, fun h1 ↦ by simp [h1] at hz'; linarith⟩).comp
      (continuous_apply k).continuousOn fun ξ hξ ↦ hξ k

/-! ### 1D Cauchy residue and large-radius vanishing lemmas -/

theorem dashCircleIntegral_zpow {R : ℝ} (hR : R ≠ 0) (m : ℤ) :
    dashCircleIntegral (fun z ↦ z ^ m) R = if m = -1 then 1 else 0 := by
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  split_ifs with hm
  · subst hm
    rw [dashCircleIntegral, show (fun z : ℂ ↦ z ^ (-1 : ℤ)) = fun z ↦ (z - 0)⁻¹ from
      funext fun z ↦ by simp, circleIntegral.integral_sub_center_inv 0 hR, inv_mul_cancel₀ hne]
  · rw [dashCircleIntegral, show (fun z : ℂ ↦ z ^ m) = fun z ↦ (z - 0) ^ m from
      funext fun z ↦ by simp, circleIntegral.integral_sub_zpow_of_ne hm 0 0 R, mul_zero]

theorem dashCircleIntegral_eq_zero_of_poly_agree {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (heq : Set.EqOn g f (Metric.sphere 0 R)) (hcont : ContinuousOn f (Metric.closedBall 0 R))
    (hdiff : DifferentiableOn ℂ f (Metric.ball 0 R)) : dashCircleIntegral g R = 0 := by
  have hdc : DiffContOnCl ℂ f (Metric.ball 0 R) := ⟨hdiff, by rwa [closure_ball (0 : ℂ) hR.ne']⟩
  rw [dashCircleIntegral_congr hR.le heq, dashCircleIntegral, hdc.circleIntegral_eq_zero hR.le,
    mul_zero]

theorem dashCircleIntegral_eq_zero_of_exterior_sq {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn g {z : ℂ | R ≤ ‖z‖}) (hd : DifferentiableOn ℂ g {z : ℂ | R < ‖z‖})
    (hbdd : ∃ C : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖g z‖ ≤ C / ‖z‖ ^ 2) :
    dashCircleIntegral g R = 0 := by
  rcases hbdd with ⟨C, hC⟩; by_contra hne
  let ε : ℝ := ‖dashCircleIntegral g R‖
  have hε : 0 < ε := norm_pos_iff.mpr hne
  let M : ℝ := max R (C / ε + 1)
  have hRM : R ≤ M := le_max_left _ _; have hM0 : 0 < M := hR.trans_le hRM
  have hCM : C / M < ε := by
    have hlt : C / ε < M := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    rw [div_lt_iff₀ hε] at hlt; exact (div_lt_iff₀ hM0).mpr (by linarith)
  have hann : (∮ z in C(0, M), g z) = ∮ z in C(0, R), g z := by
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hR hRM
      Set.countable_empty
      (hc.mono fun z hz ↦ by simpa [Metric.mem_ball, dist_zero_right] using hz.2) fun z hz ↦ ?_
    have hzR : R < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1.2
    exact (hd z hzR).differentiableAt (IsOpen.mem_nhds
      (isOpen_lt continuous_const continuous_norm) hzR)
  have hle : ‖dashCircleIntegral g M‖ ≤ C / M := by
    have hnorm := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (c := (0 : ℂ)) hM0.le fun z hz ↦ by
        have hnz : ‖z‖ = M := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        simpa [hnz] using hC z (by linarith)
    rw [show ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(0, M), g z) =
        dashCircleIntegral g M from rfl] at hnorm
    calc ‖dashCircleIntegral g M‖ ≤ M * (C / M ^ 2) := hnorm
      _ = C / M := by field_simp [hM0.ne']
  linarith [show ε ≤ C / M by simpa [ε, dashCircleIntegral, hann] using hle]

/-! ### Proposition A.1 and initial-condition vanishing -/

private noncomputable def rightInvPoly {N : ℕ} (a b : Fin N) (z : ℂ) : ℂ :=
  if a = b then 1 - z else 1

private def rightInvDeg {N : ℕ} (a b : Fin N) : ℕ := if b < a then 0 else 1

private theorem rightInvFactor_eq_poly_mul_zpow {N : ℕ} (a b : Fin N) {z : ℂ} (_hz : z ≠ 0) :
    rightInvFactor z a b = rightInvPoly a b z * z ^ (-(rightInvDeg a b : ℤ)) := by
  rw [rightInvFactor_def, rightInvPoly, rightInvDeg]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [ne_of_lt hlt, not_lt_of_gt hlt]
  · simp [div_eq_mul_inv]
  · simp [ne_of_gt hgt, hgt]

private theorem rightInvDeg_le_one {N : ℕ} (a b : Fin N) : rightInvDeg a b ≤ 1 := by
  rw [rightInvDeg]; split_ifs <;> omega

private theorem prod_zpow_const {ι : Type*} (S : Finset ι) {z : ℂ} (hz : z ≠ 0) (e : ι → ℤ) :
    (∏ p ∈ S, z ^ e p) = z ^ (∑ p ∈ S, e p) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hz]

private theorem dashCircleIntegral_termFactor_eq_zero_of_no_left {n N : ℕ} {R : ℝ} (hR : 1 < R)
    (X : PosVec n) (Y : OrderedPos n) (σ : Equiv.Perm (Fin n)) (ν : Word n N) (k : Fin n)
    (hL : (Finset.univ.inversions σ).filter (fun p ↦ σ p.1 = k) = ∅)
    (hdeg : (∑ p ∈ (Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = k),
      (rightInvDeg (ν k) (ν (σ p.1)) : ℤ)) ≤ X (σ⁻¹ k) - Y.1 k - 1) :
    dashCircleIntegral (termFactor X Y 0 σ ν k) R = 0 := by
  let S := (Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = k)
  let m : ℕ := ((X (σ⁻¹ k) - Y.1 k - 1) -
    ∑ p ∈ S, (rightInvDeg (ν k) (ν (σ p.1)) : ℤ)).toNat
  let poly : ℂ → ℂ := fun z ↦ (∏ p ∈ S, rightInvPoly (ν k) (ν (σ p.1)) z) * z ^ m
  have hm : (m : ℤ) = (X (σ⁻¹ k) - Y.1 k - 1) -
      ∑ p ∈ S, (rightInvDeg (ν k) (ν (σ p.1)) : ℤ) := Int.toNat_of_nonneg (sub_nonneg.mpr hdeg)
  have heq : Set.EqOn (termFactor X Y 0 σ ν k) poly (Metric.sphere 0 R) := fun z hz ↦ by
    have hnz : ‖z‖ = R := by simpa using hz
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hnz; linarith
    rw [termFactor_def, hL, Finset.prod_empty, mul_one]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    simp_rw [rightInvFactor_eq_poly_mul_zpow _ _ hz0, Finset.prod_mul_distrib,
      prod_zpow_const _ hz0, Finset.sum_neg_distrib]
    rw [mul_left_comm (z ^ _), ← zpow_add₀ hz0, ← sub_eq_add_neg, ← hm, zpow_natCast]
  have hdiff : Differentiable ℂ poly := by
    refine (Differentiable.fun_finsetProd fun p _ ↦ ?_).mul (differentiable_id.pow m)
    rw [show rightInvPoly (ν k) (ν (σ p.1)) =
        if ν k = ν (σ p.1) then (fun z ↦ 1 - z) else (fun _ ↦ 1) from
        funext fun z ↦ by rw [rightInvPoly]; split_ifs <;> rfl]
    split_ifs
    · exact (differentiable_const _).sub differentiable_id
    · exact differentiable_const _
  exact dashCircleIntegral_eq_zero_of_poly_agree (by linarith) heq
    hdiff.continuous.continuousOn hdiff.differentiableOn

private theorem norm_leftInvFactor_le {N : ℕ} {R : ℝ} (hR : 1 < R) (a b : Fin N) {z : ℂ}
    (hz : R ≤ ‖z‖) : ‖leftInvFactor z a b‖ ≤ (R / (R - 1)) * (if b < a then ‖z‖ else 1) := by
  have hz1 : 1 < ‖z‖ := hR.trans_le hz
  have hR1 : 1 ≤ R / (R - 1) := (one_le_div (sub_pos.mpr hR)).mpr (by linarith)
  have h1z : ‖z‖ - 1 ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le z 1; rw [norm_one, norm_sub_rev] at this; exact this
  rw [leftInvFactor_def]; by_cases hab : a = b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h,
      ite_eq_right_iff.mpr fun h ↦ absurd (hab ▸ h) (lt_irrefl _), mul_one, norm_neg, norm_div]
    calc ‖z‖ / ‖1 - z‖ ≤ ‖z‖ / (‖z‖ - 1) :=
          div_le_div_of_nonneg_left (norm_nonneg z) (sub_pos.mpr hz1) h1z
      _ ≤ R / (R - 1) := (div_le_div_iff₀ (sub_pos.mpr hz1) (sub_pos.mpr hR)).mpr (by nlinarith)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    by_cases hba : b < a
    · simp only [hba, ↓reduceIte]; exact le_mul_of_one_le_left (norm_nonneg z) hR1
    · simp only [hba, ↓reduceIte, mul_one, norm_one]; exact hR1

private theorem dashCircleIntegral_termFactor_eq_zero_of_bound {n N : ℕ} {R : ℝ} (hR : 1 < R)
    (X : PosVec n) (Y : OrderedPos n) (t : ℝ) (σ : Equiv.Perm (Fin n)) (ν : Word n N)
    {i : Fin n} (hR_empty : (Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = σ i) = ∅)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) {d : ℕ} (hexp : X i - Y.1 (σ i) - 1 + (d : ℤ) ≤ -2)
    (hprod : ∀ z : ℂ, R ≤ ‖z‖ →
      ‖∏ p ∈ (Finset.univ.inversions σ).filter (fun p ↦ σ p.1 = σ i),
        leftInvFactor z (ν (σ p.2)) (ν (σ i))‖ ≤ C₁ * ‖z‖ ^ d) :
    dashCircleIntegral (termFactor X Y t σ ν (σ i)) R = 0 := by
  have hsub : ∀ z : ℂ, R ≤ ‖z‖ → z ≠ 0 ∧ z ≠ 1 := fun z hz ↦ by
    have hlt : 1 < ‖z‖ := hR.trans_le hz
    exact ⟨fun h0 ↦ by simp [h0] at hlt; norm_num at hlt, fun h1 ↦ by simp [h1] at hlt⟩
  have hdiff := differentiableOn_termFactor X Y t σ ν (σ i)
  refine dashCircleIntegral_eq_zero_of_exterior_sq (by linarith)
    (hdiff.continuousOn.mono fun z (hz : R ≤ ‖z‖) ↦ hsub z hz)
    (hdiff.mono fun z (hz : R < ‖z‖) ↦ hsub z hz.le) ⟨Real.exp (2 * |t|) * C₁, fun z hz ↦ ?_⟩
  have hnz1 : 1 ≤ ‖z‖ := by linarith
  have hexp_le : ‖Complex.exp (betheEps z * (t : ℂ))‖ ≤ Real.exp (2 * |t|) := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    calc (betheEps z * (t : ℂ)).re ≤ ‖betheEps z * (t : ℂ)‖ := Complex.re_le_norm _
      _ = ‖z⁻¹ - 1‖ * |t| := by rw [betheEps_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (1 + 1) * |t| := by
        gcongr; refine (norm_sub_le (z⁻¹) 1).trans ?_
        rw [norm_one, add_le_add_iff_right, norm_inv, inv_le_one_iff₀]; exact Or.inr hnz1
      _ = 2 * |t| := by ring
  rw [termFactor_def, hR_empty, Finset.prod_empty, mul_one,
    show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, norm_mul, norm_mul, norm_zpow]
  calc ‖z‖ ^ (X i - Y.1 (σ i) - 1) * ‖Complex.exp (betheEps z * (t : ℂ))‖ *
        ‖∏ p ∈ (Finset.univ.inversions σ).filter (fun p ↦ σ p.1 = σ i),
          leftInvFactor z (ν (σ p.2)) (ν (σ i))‖
      ≤ ‖z‖ ^ (X i - Y.1 (σ i) - 1) * Real.exp (2 * |t|) * (C₁ * ‖z‖ ^ d) := by
        have := hprod z hz; gcongr
    _ = (Real.exp (2 * |t|) * C₁) * ‖z‖ ^ (X i - Y.1 (σ i) - 1 + (d : ℤ)) := by
        rw [← zpow_natCast ‖z‖ d, mul_assoc, mul_left_comm (‖z‖ ^ _), ← mul_assoc,
          zpow_add₀ (norm_ne_zero_iff.mpr (hsub z hz).1)]; ring
    _ ≤ (Real.exp (2 * |t|) * C₁) * ‖z‖ ^ (-2 : ℤ) := by gcongr
    _ = (Real.exp (2 * |t|) * C₁) / ‖z‖ ^ 2 := by
        rw [_root_.zpow_neg, zpow_two, ← sq, div_eq_mul_inv]

private theorem prod_dashCircleIntegral_termFactor_eq_zero_of_le {n N : ℕ} {R : ℝ} (hR : 1 < R)
    (X Y : OrderedPos n) (hYX : ∀ i, Y.1 i ≤ X.1 i) {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1)
    (ν : Word n N) :
    ∏ k : Fin n, dashCircleIntegral (termFactor X.1 Y 0 σ ν k) R = 0 := by
  by_cases hXY : X = Y
  · subst hXY
    obtain ⟨i, hi_lt, hfix⟩ := exists_min_moved_of_ne_one hσ
    let S_L := (Finset.univ.inversions σ).filter (fun p ↦ σ p.1 = σ i)
    let S_z := S_L.filter (fun p ↦ ν (σ i) < ν (σ p.2))
    have hmax_i : ∀ r : Fin n, r ≤ i → σ r ≤ σ i := fun r hr ↦ by
      rcases eq_or_lt_of_le hr with rfl | hlt
      · exact le_rfl
      · exact (lt_trans (by rw [hfix r hlt]; exact hlt) hi_lt).le
    have hS_L : S_L.card ≤ (σ i : ℕ) - (i : ℕ) := card_filter_fst_inversions_le_of_max_le σ hmax_i
    have hSz_le : S_z.card ≤ S_L.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hik : (i : ℕ) ≤ σ i := hi_lt.le
    by_cases hcase2a : S_z.card < (σ i : ℕ) - (i : ℕ)
    · refine Finset.prod_eq_zero (Finset.mem_univ (σ i)) ?_
      have hX_bnd := strictMono_add_nat_sub_le X.2 hi_lt.le
      refine dashCircleIntegral_termFactor_eq_zero_of_bound hR X.1 X 0 σ ν
        (filter_snd_inversions_eq_empty_of_max σ hmax_i)
        (C₁ := (R / (R - 1)) ^ S_L.card) (d := S_z.card)
        (pow_nonneg (div_nonneg (by linarith) (by linarith)) _) (by omega) fun z hz ↦ ?_
      rw [norm_prod]
      calc ∏ p ∈ S_L, ‖leftInvFactor z (ν (σ p.2)) (ν (σ i))‖
          ≤ ∏ p ∈ S_L, ((R / (R - 1)) * (if p ∈ S_z then ‖z‖ else 1)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ by
              simpa [S_z, hp] using norm_leftInvFactor_le hR (ν (σ p.2)) (ν (σ i)) hz
        _ = (R / (R - 1)) ^ S_L.card * ‖z‖ ^ S_z.card := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.prod_const]
    · have hSz_eq : S_z = S_L :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      obtain ⟨j, hj_mem, hj_min⟩ :=
        Finset.exists_min_image (Finset.Ioi i) σ ⟨σ i, Finset.mem_Ioi.mpr hi_lt⟩
      have hij : i < j := Finset.mem_Ioi.mp hj_mem
      have hinv_mem : σ.symm i ∈ Finset.Ioi i := Finset.mem_Ioi.mpr <| by
        by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
        · exact ne_of_lt hi_lt (by simpa using congrArg σ heq)
        · exact ne_of_lt hlt (by have h1 := σ.apply_symm_apply i; rwa [hfix (σ.symm i) hlt] at h1)
      have hσj_le_i : σ j ≤ i := by simpa using hj_min (σ.symm i) hinv_mem
      have hσj_lt_j : σ j < j := lt_of_le_of_lt hσj_le_i hij
      have hmin_j : ∀ r : Fin n, j ≤ r → σ j ≤ σ r := fun r hr ↦
        hj_min r (Finset.mem_Ioi.mpr (lt_of_lt_of_le hij hr))
      let S_R' := (Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = σ j)
      have hS_R'_card : S_R'.card ≤ (j : ℕ) - (σ j : ℕ) :=
        card_filter_snd_inversions_le_of_min σ hmin_j
      have hmem : (i, j) ∈ Finset.univ.inversions σ :=
        (mem_inversions_iff σ (i, j)).mpr ⟨hij, lt_of_le_of_lt hσj_le_i hi_lt⟩
      have hν_lt : ν (σ i) < ν (σ j) := (Finset.mem_filter.mp
        (hSz_eq ▸ Finset.mem_filter.mpr ⟨hmem, rfl⟩ : (i, j) ∈ S_z)).2
      have hij_R' : (i, j) ∈ S_R' := Finset.mem_filter.mpr ⟨hmem, rfl⟩
      have hjle : (σ j : ℕ) ≤ j := hσj_lt_j.le
      have hdeg_sum : (∑ p ∈ S_R', (rightInvDeg (ν (σ j)) (ν (σ p.1)) : ℤ)) ≤
          ((j : ℕ) : ℤ) - ((σ j : ℕ) : ℤ) - 1 := by
        rw [← Finset.add_sum_erase S_R' _ hij_R',
          show rightInvDeg (ν (σ j)) (ν (σ i)) = 0 by simp [rightInvDeg, hν_lt],
          Nat.cast_zero, zero_add]
        have h1 : (∑ p ∈ S_R'.erase (i, j), (rightInvDeg (ν (σ j)) (ν (σ p.1)) : ℤ)) ≤
            ((S_R'.card - 1 : ℕ) : ℤ) := by
          have h2 := Finset.sum_le_sum (s := S_R'.erase (i, j))
            (f := fun p ↦ (rightInvDeg (ν (σ j)) (ν (σ p.1)) : ℤ))
            (g := fun _ ↦ (1 : ℤ)) fun p _ ↦ by
              exact_mod_cast rightInvDeg_le_one (ν (σ j)) (ν (σ p.1))
          simpa [Finset.card_erase_of_mem hij_R'] using h2
        have hpos : 1 ≤ S_R'.card := Finset.card_pos.mpr ⟨(i, j), hij_R'⟩; omega
      have hX_j := strictMono_add_nat_sub_le X.2 hσj_lt_j.le
      refine Finset.prod_eq_zero (Finset.mem_univ (σ j))
        (dashCircleIntegral_termFactor_eq_zero_of_no_left hR X.1 X σ ν (σ j)
          (filter_fst_inversions_eq_empty_of_min σ hmin_j) ?_)
      rw [show σ⁻¹ (σ j) = j from σ.symm_apply_apply j]; dsimp only [S_R'] at hdeg_sum; omega
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, Y.1 i₀ < X.1 i₀ := by
      by_contra hall; push Not at hall
      exact hXY (Subtype.ext (funext fun i ↦ le_antisymm (hall i) (hYX i)))
    obtain ⟨i, hi_mem, hi_min⟩ :=
      Finset.exists_min_image (Finset.Ici i₀) σ ⟨i₀, Finset.mem_Ici.mpr le_rfl⟩
    have hi₀_le_i : i₀ ≤ i := Finset.mem_Ici.mp hi_mem
    have hmin_i : ∀ r : Fin n, i ≤ r → σ i ≤ σ r := fun r hr ↦
      hi_min r (Finset.mem_Ici.mpr (hi₀_le_i.trans hr))
    have hσi_le_i₀ : σ i ≤ i₀ := by
      have hle := Finset.card_le_card_of_injOn σ
        (fun r hr ↦ Finset.mem_Ici.mpr (hi_min r hr) :
          Set.MapsTo σ (Finset.Ici i₀ : Set (Fin n)) (Finset.Ici (σ i) : Set (Fin n)))
        σ.injective.injOn
      simp only [Fin.card_Ici] at hle; change (σ i : ℕ) ≤ i₀; have := i₀.2; have := (σ i).2; omega
    have hR_card := card_filter_snd_inversions_le_of_min σ hmin_i
    have hle_i : (σ i : ℕ) ≤ i := hσi_le_i₀.trans hi₀_le_i
    have hdeg_sum : (∑ p ∈ (Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = σ i),
        (rightInvDeg (ν (σ i)) (ν (σ p.1)) : ℤ)) ≤ ((i : ℕ) : ℤ) - ((σ i : ℕ) : ℤ) := by
      have h1 := Finset.sum_le_sum
        (s := (Finset.univ.inversions σ).filter (fun p ↦ σ p.2 = σ i))
        (f := fun p ↦ (rightInvDeg (ν (σ i)) (ν (σ p.1)) : ℤ))
        (g := fun _ ↦ (1 : ℤ)) fun p _ ↦ by
          exact_mod_cast rightInvDeg_le_one (ν (σ i)) (ν (σ p.1))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1; omega
    have hY_bnd := strictMono_add_nat_sub_le Y.2 hσi_le_i₀
    have hX_bnd := strictMono_add_nat_sub_le X.2 hi₀_le_i
    refine Finset.prod_eq_zero (Finset.mem_univ (σ i))
      (dashCircleIntegral_termFactor_eq_zero_of_no_left hR X.1 Y σ ν (σ i)
        (filter_fst_inversions_eq_empty_of_min σ hmin_i) ?_)
    rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]; omega

/-- Proposition `\label{105pm824}` (Appendix A): when $y_i \le x_i$ for all $i$ and
$\sigma \ne \mathrm{id}$, the $\sigma$-summand of `contourMatrix n N R Y X.1 0` vanishes. -/
theorem prop_A_2_contour_vanish {n N : ℕ} {R : ℝ} (hR : 1 < R) (X Y : OrderedPos n)
    (hYX : ∀ i, Y.1 i ≤ X.1 i) {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) (π ν : Word n N) :
    iteratedContourIntegral n (fun ξ ↦
      ((∏ i : Fin n, ξ (σ i) ^ X.1 i) • scatterA n N σ ξ) π ν *
        ∏ i : Fin n, ξ i ^ (-Y.1 i - 1)) R = 0 := by
  rw [iteratedContourIntegral_congr (n := n)
    (g := fun ξ ↦ (if π = ν ∘ σ then (1 : ℂ) else 0) *
      ∏ k : Fin n, termFactor X.1 Y 0 σ ν k (ξ k)) (by linarith) fun ξ hξ ↦ by
      have hξ' : ∀ a, ξ a ≠ 0 ∧ ξ a ≠ 1 := fun a ↦ by
        have ha : ‖ξ a‖ = R := by simpa using hξ a
        exact ⟨fun h0 ↦ by simp [h0] at ha; linarith, fun h1 ↦ by simp [h1] at ha; linarith⟩
      simpa [Matrix.smul_apply, smul_eq_mul] using single_scatter_mul_prod_eq Y X.1 0 σ π ν hξ']
  rw [iteratedContourIntegral_const_mul, iteratedContourIntegral_prod,
    prod_dashCircleIntegral_termFactor_eq_zero_of_le hR X Y hYX hσ ν, mul_zero]

/-- Support vanishing for all times `t : ℝ`: if `1 < R` and $x_{i_0} < y_{i_0}$ for some $i_0$,
then `contourMatrix n N R Y X.1 t = 0`. -/
theorem contourMatrix_eq_zero_of_lt {n N : ℕ} {R : ℝ} (hR : 1 < R) (X Y : OrderedPos n)
    (hlt : ∃ i₀ : Fin n, X.1 i₀ < Y.1 i₀) (t : ℝ) : contourMatrix n N R Y X.1 t = 0 := by
  ext π ν; rw [contourMatrix_eq_sum_prod hR Y X.1 t π ν, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_; rcases hlt with ⟨i₀, hi₀⟩
  obtain ⟨i, hi_mem, hi_max⟩ :=
    Finset.exists_max_image (Finset.Iic i₀) σ ⟨i₀, Finset.mem_Iic.mpr le_rfl⟩
  have hi_le_i₀ : i ≤ i₀ := Finset.mem_Iic.mp hi_mem
  have hmax_i : ∀ r : Fin n, r ≤ i → σ r ≤ σ i := fun r hr ↦
    hi_max r (Finset.mem_Iic.mpr (hr.trans hi_le_i₀))
  have hi₀_le_σi : i₀ ≤ σ i := by
    have hle := Finset.card_le_card_of_injOn σ (fun r hr ↦ Finset.mem_Iic.mpr (hi_max r hr) :
      Set.MapsTo σ (Finset.Iic i₀ : Set (Fin n)) (Finset.Iic (σ i) : Set (Fin n)))
      σ.injective.injOn
    simp only [Fin.card_Iic] at hle; change (i₀ : ℕ) ≤ σ i; omega
  let S_L := (Finset.univ.inversions σ).filter (fun p ↦ σ p.1 = σ i)
  have hS_L : S_L.card ≤ (σ i : ℕ) - (i : ℕ) := card_filter_fst_inversions_le_of_max_le σ hmax_i
  have hX_bnd := strictMono_add_nat_sub_le X.2 hi_le_i₀
  have hY_bnd := strictMono_add_nat_sub_le Y.2 hi₀_le_σi
  have hik : (i : ℕ) ≤ σ i := hi_le_i₀.trans hi₀_le_σi
  rw [Finset.prod_eq_zero (Finset.mem_univ (σ i)) ?_, mul_zero]
  refine dashCircleIntegral_termFactor_eq_zero_of_bound hR X.1 Y t σ ν
    (filter_snd_inversions_eq_empty_of_max σ hmax_i) (C₁ := (R / (R - 1)) ^ S_L.card)
    (d := S_L.card) (pow_nonneg (div_nonneg (by linarith) (by linarith)) _) (by omega)
    fun z hz ↦ ?_
  rw [norm_prod]
  calc ∏ p ∈ S_L, ‖leftInvFactor z (ν (σ p.2)) (ν (σ i))‖
      ≤ ∏ _p ∈ S_L, ((R / (R - 1)) * ‖z‖) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun p _ ↦ (norm_leftInvFactor_le hR (ν (σ p.2)) (ν (σ i)) hz).trans
          (mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
            (div_nonneg (by linarith) (by linarith)))
    _ = (R / (R - 1)) ^ S_L.card * ‖z‖ ^ S_L.card := by rw [Finset.prod_const, mul_pow]

/-- Initial condition at `t = 0`: `contourMatrix n N R Y X.1 0 = if X = Y then 1 else 0`
for every radius `1 < R` and all ordered positions `X Y : OrderedPos n`. -/
theorem contourMatrix_zero {n N : ℕ} {R : ℝ} (hR : 1 < R) (X Y : OrderedPos n) :
    contourMatrix n N R Y X.1 0 = if X = Y then 1 else 0 := by
  by_cases hlt : ∃ i, X.1 i < Y.1 i
  · rcases hlt with ⟨i, hi⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h fun heq ↦ by subst heq; exact lt_irrefl _ hi]
    exact contourMatrix_eq_zero_of_lt hR X Y ⟨i, hi⟩ 0
  · push Not at hlt; ext π ν
    rw [contourMatrix_eq_sum_prod hR Y X.1 0 π ν, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · by_cases hXY : X = Y
      · subst hXY
        have hterm : ∀ k : Fin n, dashCircleIntegral (termFactor X.1 X 0 1 ν k) R = 1 :=
          fun k ↦ by
            rw [show termFactor X.1 X 0 1 ν k = fun z ↦ z ^ (-1 : ℤ) from
              funext fun z ↦ by simp [termFactor_def], dashCircleIntegral_zpow (by linarith)]
            simp
        simp [hterm, Matrix.one_apply]
      · obtain ⟨k, hk⟩ : ∃ k : Fin n, Y.1 k < X.1 k := by
          by_contra hall; push Not at hall
          exact hXY (Subtype.ext (funext fun i ↦ le_antisymm (hall i) (hlt i)))
        have hk0 : dashCircleIntegral (termFactor X.1 Y 0 1 ν k) R = 0 := by
          rw [show termFactor X.1 Y 0 1 ν k = fun z ↦ z ^ (X.1 k - Y.1 k - 1) from
            funext fun z ↦ by simp [termFactor_def], dashCircleIntegral_zpow (by linarith)]
          exact ite_eq_right_iff.mpr fun h ↦ by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hXY, Matrix.zero_apply,
          Finset.prod_eq_zero (Finset.mem_univ k) hk0, mul_zero]
    · intro σ _ hσ
      rw [prod_dashCircleIntegral_termFactor_eq_zero_of_le hR X Y hlt hσ ν, mul_zero]
    · intro h; exact absurd (Finset.mem_univ 1) h

end Papers.arxiv_2509_00830
