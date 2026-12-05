module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.PositiveCFRationals
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

import TauCeti.RingTheory.LaurentSeries.Convergence

/-!
# Metric on $\mathbb{Z}[[q]][q^{-1}]$ and Ring Embeddings

Develops the $q$-adic valuation metric `laurentDist` on `LaurentSeries ℤ`, its equivalence with
convergence in `LaurentSeries ℚ` (`intLaurentToRat`), Cauchy criteria, and canonical ring
embeddings of $\mathbb{Z}[X]$, $\mathbb{Z}[q, q^{-1}]$, and $\Lambda$ into `LaurentSeries ℤ`.

## Main declarations

* `laurentDist`, `laurentDist_comm`, `laurentDist_triangle_max`,
  `le_orderTop_sub_iff_laurentDist_le`.
* `intLaurentToRat`, `tendsto_laurentDist_iff_orderTop_sub`,
  `tendsto_laurentDist_iff_tendsto_rat`, `tendsto_laurentDist_iff_coeff`,
  `eventually_orderTop_eq_of_tendsto_laurentDist_ne_zero`,
  `cauchySeq_intLaurentToRat_of_orderTop_sub`.
* `polyToLaurentZ`, `invPowerSeriesOfEvalZeroOne`, `lambdaToLaurentZ`,
  `intLaurentToRat_lambdaToLaurentZ`, `lambdaToLaurentZ_injective`.

## Source correspondence

* Section 4.1 (lines 1233–1250) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open Filter Topology HahnSeries WithZero
open scoped LaurentSeries WithZero Polynomial LaurentPolynomial RatFunc

/-! ### 1. Metric on `LaurentSeries ℤ` and Convergence Equivalences -/

/-- Valuation distance `d(f, g) = 2 ^ (-order(f - g))` on `LaurentSeries ℤ` (`d(f, f) = 0`). -/
noncomputable def laurentDist (f g : LaurentSeries ℤ) : ℝ :=
  @ite ℝ (f = g) (Classical.propDecidable (f = g)) 0 ((2 : ℝ) ^ (-(f - g).order))

theorem laurentDist_def (f g : LaurentSeries ℤ) [Decidable (f = g)] :
    laurentDist f g = if f = g then 0 else (2 : ℝ) ^ (-(f - g).order) := by
  dsimp only [laurentDist]
  congr 1

@[simp, grind =]
theorem laurentDist_self (f : LaurentSeries ℤ) : laurentDist f f = 0 := by
  classical
  simp [laurentDist_def]

theorem laurentDist_nonneg (f g : LaurentSeries ℤ) : 0 ≤ laurentDist f g := by
  classical
  rw [laurentDist_def]
  split_ifs
  · exact le_rfl
  · positivity

theorem laurentDist_eq_zero_iff (f g : LaurentSeries ℤ) : laurentDist f g = 0 ↔ f = g := by
  classical
  rw [laurentDist_def]
  split_ifs with h
  · simp [h]
  · refine ⟨fun h0 ↦ absurd h0 (zpow_ne_zero _ (by norm_num)), fun hfg ↦ (h hfg).elim⟩

theorem orderTop_neg_eq {R : Type*} [Ring R] {x : LaurentSeries R} :
    (-x).orderTop = x.orderTop := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    have hsup : (-x).support = x.support := by
      ext k; simp
    rw [HahnSeries.orderTop_of_ne_zero hx, HahnSeries.orderTop_of_ne_zero hnx]
    simp_rw [hsup]

theorem laurentDist_comm (f g : LaurentSeries ℤ) : laurentDist f g = laurentDist g f := by
  classical
  rw [laurentDist_def, laurentDist_def]
  by_cases h : f = g
  · subst h; simp
  · have hne : g ≠ f := fun hgf ↦ h hgf.symm
    rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim]
    have hfg : f - g ≠ 0 := sub_ne_zero.mpr h
    have hgf : g - f ≠ 0 := sub_ne_zero.mpr hne
    have hord : (f - g).order = (g - f).order := by
      apply WithTop.coe_injective
      rw [HahnSeries.order_eq_orderTop_of_ne_zero hfg,
        HahnSeries.order_eq_orderTop_of_ne_zero hgf, show g - f = -(f - g) by ring,
        orderTop_neg_eq]
    rw [hord]

theorem laurentDist_triangle_max (f g h : LaurentSeries ℤ) :
    laurentDist f h ≤ max (laurentDist f g) (laurentDist g h) := by
  classical
  by_cases hfh : f = h
  · rw [hfh, laurentDist_self]
    exact le_max_of_le_left (laurentDist_nonneg _ _)
  · by_cases hfg : f = g
    · rw [hfg]; exact le_max_right _ _
    · by_cases hgh : g = h
      · rw [← hgh]; exact le_max_left _ _
      · have h1 : f - g ≠ 0 := sub_ne_zero.mpr hfg
        have h2 : g - h ≠ 0 := sub_ne_zero.mpr hgh
        have h3 : f - h ≠ 0 := sub_ne_zero.mpr hfh
        have hmin : min ((f - g).orderTop) ((g - h).orderTop) ≤ (f - h).orderTop := by
          have hadd := HahnSeries.min_orderTop_le_orderTop_add (x := f - g) (y := g - h)
          simpa [sub_add_sub_cancel] using hadd
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero h1,
          ← HahnSeries.order_eq_orderTop_of_ne_zero h2,
          ← HahnSeries.order_eq_orderTop_of_ne_zero h3] at hmin
        have hmin_int : min (f - g).order (g - h).order ≤ (f - h).order := by
          exact_mod_cast hmin
        have hneg : -(f - h).order ≤ max (-(f - g).order) (-(g - h).order) := by omega
        rw [laurentDist_def, ite_eq_right_iff.mpr fun hc ↦ (hfh hc).elim,
          laurentDist_def, ite_eq_right_iff.mpr fun hc ↦ (hfg hc).elim,
          laurentDist_def, ite_eq_right_iff.mpr fun hc ↦ (hgh hc).elim]
        rcases le_max_iff.mp hneg with hle | hle
        · exact le_max_of_le_left (zpow_le_zpow_right₀ (by norm_num) hle)
        · exact le_max_of_le_right (zpow_le_zpow_right₀ (by norm_num) hle)

theorem laurentDist_triangle (f g h : LaurentSeries ℤ) :
    laurentDist f h ≤ laurentDist f g + laurentDist g h :=
  (laurentDist_triangle_max f g h).trans
    (max_le (le_add_of_nonneg_right (laurentDist_nonneg _ _))
      (le_add_of_nonneg_left (laurentDist_nonneg _ _)))

theorem le_orderTop_sub_iff_laurentDist_le (f g : LaurentSeries ℤ) (D : ℤ) :
    (D : WithTop ℤ) ≤ (f - g).orderTop ↔ laurentDist f g ≤ (2 : ℝ) ^ (-D) := by
  classical
  by_cases h : f = g
  · subst h
    simp only [sub_self, HahnSeries.orderTop_zero, le_top, laurentDist_self, true_iff]
    positivity
  · have hfg : f - g ≠ 0 := sub_ne_zero.mpr h
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hfg, WithTop.coe_le_coe,
      laurentDist_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    constructor
    · intro hle
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · intro hle
      have hord : -(f - g).order ≤ -D := by
        by_contra hlt
        have hgt : -D < -(f - g).order := by omega
        have := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hgt
        linarith
      omega

/-- Coefficientwise ring embedding `LaurentSeries ℤ →+* LaurentSeries ℚ`. -/
noncomputable def intLaurentToRat : LaurentSeries ℤ →+* LaurentSeries ℚ :=
  HahnSeries.mapRingHom (Int.castRingHom ℚ)

theorem intLaurentToRat_def :
    intLaurentToRat = HahnSeries.mapRingHom (Int.castRingHom ℚ) := by rfl

@[simp, grind =]
theorem coeff_intLaurentToRat (f : LaurentSeries ℤ) (k : ℤ) :
    (intLaurentToRat f).coeff k = (f.coeff k : ℚ) := by
  rw [intLaurentToRat_def, HahnSeries.coeff_mapRingHom]
  rfl

theorem intLaurentToRat_injective : Function.Injective intLaurentToRat :=
  HahnSeries.mapRingHom_injective Int.cast_injective

@[simp]
theorem orderTop_intLaurentToRat (f : LaurentSeries ℤ) :
    (intLaurentToRat f).orderTop = f.orderTop := by
  rw [intLaurentToRat_def, HahnSeries.mapRingHom_apply]
  exact HahnSeries.orderTop_map_of_injective f Int.cast_injective

@[simp]
theorem order_intLaurentToRat (f : LaurentSeries ℤ) :
    (intLaurentToRat f).order = f.order := by
  rw [intLaurentToRat_def, HahnSeries.mapRingHom_apply]
  exact HahnSeries.order_map_of_injective f Int.cast_injective

@[simp]
theorem intLaurentToRat_single (n : ℤ) (a : ℤ) :
    intLaurentToRat (HahnSeries.single n a) = HahnSeries.single n (a : ℚ) := by
  ext k; simp [HahnSeries.coeff_single]

theorem tendsto_laurentDist_iff_orderTop_sub {ι : Type*} {l : Filter ι}
    (f : ι → LaurentSeries ℤ) (g : LaurentSeries ℤ) :
    Tendsto (fun i ↦ laurentDist (f i) g) l (nhds 0) ↔
      ∀ D : ℤ, ∀ᶠ i in l, (D : WithTop ℤ) ≤ (f i - g).orderTop := by
  constructor
  · intro ht D
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-D) := by positivity
    filter_upwards [ht (Iic_mem_nhds hpos)] with i hi
    exact (le_orderTop_sub_iff_laurentDist_le (f i) g D).mpr hi
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [h (N : ℤ)] with i hi
    have hle := (le_orderTop_sub_iff_laurentDist_le (f i) g N).mp hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (laurentDist_nonneg _ _)]
    have hpow : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 2 : ℝ) ^ N := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    linarith

theorem tendsto_laurentDist_iff_tendsto_rat {ι : Type*} {l : Filter ι}
    (f : ι → LaurentSeries ℤ) (g : LaurentSeries ℤ) :
    Tendsto (fun i ↦ laurentDist (f i) g) l (nhds 0) ↔
      Tendsto (fun i ↦ intLaurentToRat (f i)) l (nhds (intLaurentToRat g)) := by
  rw [tendsto_laurentDist_iff_orderTop_sub, TauCeti.tendsto_laurentSeries_iff_orderTop_sub]
  refine forall_congr' fun D ↦ eventually_congr (Eventually.of_forall fun i ↦ ?_)
  rw [← map_sub, orderTop_intLaurentToRat]

theorem tendsto_laurentDist_iff_coeff {ι : Type*} {l : Filter ι}
    (f : ι → LaurentSeries ℤ) (g : LaurentSeries ℤ) :
    Tendsto (fun i ↦ laurentDist (f i) g) l (nhds 0) ↔
      (∃ B : ℤ, ∀ᶠ i in l, (B : WithTop ℤ) ≤ (f i).orderTop) ∧
        ∀ k : ℤ, ∀ᶠ i in l, (f i).coeff k = g.coeff k := by
  rw [tendsto_laurentDist_iff_tendsto_rat, TauCeti.tendsto_laurentSeries_iff_coeff]
  refine and_congr ?_ (forall_congr' fun k ↦ eventually_congr (Eventually.of_forall fun i ↦ ?_))
  · refine exists_congr fun B ↦ eventually_congr (Eventually.of_forall fun i ↦ ?_)
    rw [HahnSeries.le_orderTop_iff_forall]
    refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
    · have := h z (WithTop.coe_lt_coe.mp hz)
      rw [coeff_intLaurentToRat, Int.cast_eq_zero] at this
      exact this
    · rw [coeff_intLaurentToRat, h z (WithTop.coe_lt_coe.mpr hz), Int.cast_zero]
  · rw [coeff_intLaurentToRat, coeff_intLaurentToRat, Int.cast_inj]

theorem eventually_orderTop_eq_of_tendsto_laurentDist_ne_zero {ι : Type*} {l : Filter ι}
    {f : ι → LaurentSeries ℤ} {g : LaurentSeries ℤ}
    (ht : Tendsto (fun i ↦ laurentDist (f i) g) l (nhds 0)) (hg : g ≠ 0) :
    ∀ᶠ i in l, (f i).orderTop = g.orderTop ∧ (f i).leadingCoeff = g.leadingCoeff := by
  have hord := (tendsto_laurentDist_iff_orderTop_sub f g).mp ht (g.order + 1)
  filter_upwards [hord] with i hi
  have hdiff : ∀ k : ℤ, k ≤ g.order → (f i).coeff k = g.coeff k := fun k hk ↦ by
    have hz := (HahnSeries.le_orderTop_iff_forall.mp hi) k
      (by exact_mod_cast (by omega : k < g.order + 1))
    rw [HahnSeries.coeff_sub, sub_eq_zero] at hz
    exact hz
  have hne : (f i).coeff g.order ≠ 0 := by
    rw [hdiff g.order le_rfl, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hg
  have htop : (f i).orderTop = (g.order : WithTop ℤ) := by
    apply le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hne)
    rw [HahnSeries.le_orderTop_iff_forall]
    intro k hk
    have hk' : k < g.order := WithTop.coe_lt_coe.mp hk
    rw [hdiff k hk'.le]
    exact HahnSeries.coeff_eq_zero_of_lt_order hk'
  have htop_g : g.orderTop = (g.order : WithTop ℤ) :=
    (HahnSeries.order_eq_orderTop_of_ne_zero hg).symm
  have hfi_ne : f i ≠ 0 := fun h0 ↦ by simp [h0] at htop
  have hord_eq : (f i).order = g.order := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hfi_ne, htop]
  refine ⟨htop.trans htop_g.symm, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hord_eq]
  exact hdiff g.order le_rfl

theorem tendsto_laurentDist_add {ι : Type*} {l : Filter ι} {f₁ f₂ : ι → LaurentSeries ℤ}
    {g₁ g₂ : LaurentSeries ℤ} (h₁ : Tendsto (fun i ↦ laurentDist (f₁ i) g₁) l (nhds 0))
    (h₂ : Tendsto (fun i ↦ laurentDist (f₂ i) g₂) l (nhds 0)) :
    Tendsto (fun i ↦ laurentDist (f₁ i + f₂ i) (g₁ + g₂)) l (nhds 0) := by
  rw [tendsto_laurentDist_iff_orderTop_sub] at h₁ h₂ ⊢
  intro D
  filter_upwards [h₁ D, h₂ D] with i hi₁ hi₂
  have heq : (f₁ i + f₂ i) - (g₁ + g₂) = (f₁ i - g₁) + (f₂ i - g₂) := by ring
  rw [heq]
  exact (le_min hi₁ hi₂).trans HahnSeries.min_orderTop_le_orderTop_add

theorem tendsto_laurentDist_sub {ι : Type*} {l : Filter ι} {f₁ f₂ : ι → LaurentSeries ℤ}
    {g₁ g₂ : LaurentSeries ℤ} (h₁ : Tendsto (fun i ↦ laurentDist (f₁ i) g₁) l (nhds 0))
    (h₂ : Tendsto (fun i ↦ laurentDist (f₂ i) g₂) l (nhds 0)) :
    Tendsto (fun i ↦ laurentDist (f₁ i - f₂ i) (g₁ - g₂)) l (nhds 0) := by
  rw [tendsto_laurentDist_iff_orderTop_sub] at h₁ h₂ ⊢
  intro D
  filter_upwards [h₁ D, h₂ D] with i hi₁ hi₂
  have heq : (f₁ i - f₂ i) - (g₁ - g₂) = (f₁ i - g₁) - (f₂ i - g₂) := by ring
  rw [heq, sub_eq_add_neg]
  refine (le_min hi₁ ?_).trans HahnSeries.min_orderTop_le_orderTop_add
  rwa [orderTop_neg_eq]

theorem tendsto_laurentDist_mul_single_add {ι : Type*} {l : Filter ι} {f : ι → LaurentSeries ℤ}
    {g : LaurentSeries ℤ} (k : ℤ) (c : LaurentSeries ℤ)
    (h : Tendsto (fun i ↦ laurentDist (f i) g) l (nhds 0)) :
    Tendsto (fun i ↦ laurentDist (HahnSeries.single k 1 * f i + c)
      (HahnSeries.single k 1 * g + c)) l (nhds 0) := by
  rw [tendsto_laurentDist_iff_orderTop_sub] at h ⊢
  intro D
  filter_upwards [h (D - k)] with i hi
  have heq : (HahnSeries.single k 1 * f i + c) - (HahnSeries.single k 1 * g + c) =
      HahnSeries.single k (1 : ℤ) * (f i - g) := by ring
  rw [heq]
  refine le_trans ?_ HahnSeries.orderTop_add_le_mul
  rw [HahnSeries.orderTop_single one_ne_zero]
  have hle : (k : WithTop ℤ) + ((D - k : ℤ) : WithTop ℤ) ≤
      (k : WithTop ℤ) + (f i - g).orderTop := add_le_add_right hi (k : WithTop ℤ)
  rwa [← WithTop.coe_add, show k + (D - k) = D by omega] at hle

theorem cauchySeq_intLaurentToRat_of_orderTop_sub {f : ℕ → LaurentSeries ℤ}
    (h : ∀ D : ℤ, ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n → (D : WithTop ℤ) ≤ (f m - f n).orderTop) :
    CauchySeq (fun n ↦ intLaurentToRat (f n)) := by
  rw [cauchySeq_iff_tendsto]
  refine (Valued.hasBasis_uniformity ℚ⸨X⸩ ℤᵐ⁰).tendsto_right_iff.mpr fun γ _ ↦ ?_
  let D : ℤ := 1 - log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)
  have hD : exp (-D) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    rw [← lt_log_iff_exp_lt (by simp), neg_sub]
    omega
  obtain ⟨N, hN⟩ := h D
  rw [Filter.eventually_atTop]
  refine ⟨(N, N), fun p hp ↦ ?_⟩
  have hle := hN p.2 hp.2 p.1 hp.1
  have hcoe : (D : WithTop ℤ) ≤ (intLaurentToRat (f p.2) - intLaurentToRat (f p.1)).orderTop := by
    rwa [← map_sub, orderTop_intLaurentToRat]
  rw [HahnSeries.le_orderTop_iff_forall] at hcoe
  rw [Set.mem_ofPred_eq, Valued.v.restrict_lt_iff_lt_embedding]
  refine lt_of_le_of_lt ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℚ).mpr fun z hz ↦ ?_) hD
  exact hcoe z (WithTop.coe_lt_coe.mpr hz)

/-! ### 2. Ring Embeddings and Order Helpers -/

/-- Canonical embedding `ℤ[X] →+* LaurentSeries ℤ`. -/
noncomputable def polyToLaurentZ : ℤ[X] →+* LaurentSeries ℤ :=
  (HahnSeries.ofPowerSeries ℤ ℤ).comp Polynomial.coeToPowerSeries.ringHom

theorem polyToLaurentZ_def : polyToLaurentZ =
    (HahnSeries.ofPowerSeries ℤ ℤ).comp Polynomial.coeToPowerSeries.ringHom := by rfl

theorem polyToLaurentZ_apply (p : ℤ[X]) :
    polyToLaurentZ p = ((p : PowerSeries ℤ) : LaurentSeries ℤ) := by rfl

@[simp]
theorem polyToLaurentZ_X : polyToLaurentZ Polynomial.X = HahnSeries.single 1 1 := by
  simp [polyToLaurentZ_def]

theorem polyToLaurentZ_C (c : ℤ) : polyToLaurentZ (Polynomial.C c) = HahnSeries.C c := by
  simp [polyToLaurentZ_def]

@[simp]
theorem coeff_polyToLaurentZ (p : ℤ[X]) (k : ℤ) :
    (polyToLaurentZ p).coeff k = if k < 0 then 0 else p.coeff k.toNat := by
  rw [polyToLaurentZ_apply, PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · have hnat : k.natAbs = k.toNat := by omega
    rw [hnat, Polynomial.coeff_coe]

@[simp]
theorem intLaurentToRat_polyToLaurentZ (p : ℤ[X]) :
    intLaurentToRat (polyToLaurentZ p) = (polyIntToRatFunc p : LaurentSeries ℚ) := by
  rw [polyToLaurentZ_apply, intLaurentToRat_def, HahnSeries.mapRingHom_apply,
    HahnSeries.map_ofPowerSeries, polyIntToRatFunc_eq_algebraMap]
  have hmap : PowerSeries.map (Int.castRingHom ℚ) (p : PowerSeries ℤ) =
      ((p.map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) := by
    ext n; simp
  rw [hmap, RatFunc.coe_coe]
  rfl

/-- Multiplicative inverse in `PowerSeries ℤ` of an integer polynomial with constant term `1`. -/
noncomputable def invPowerSeriesOfEvalZeroOne (p : ℤ[X]) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (p : PowerSeries ℤ) 1

theorem invPowerSeriesOfEvalZeroOne_def (p : ℤ[X]) :
    invPowerSeriesOfEvalZeroOne p = PowerSeries.invOfUnit (p : PowerSeries ℤ) 1 := by rfl

theorem mul_invPowerSeriesOfEvalZeroOne {p : ℤ[X]} (hp : p.eval 0 = 1) :
    (p : PowerSeries ℤ) * invPowerSeriesOfEvalZeroOne p = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hp)

theorem invPowerSeriesOfEvalZeroOne_mul {p : ℤ[X]} (hp : p.eval 0 = 1) :
    invPowerSeriesOfEvalZeroOne p * (p : PowerSeries ℤ) = 1 :=
  PowerSeries.invOfUnit_mul _ 1 (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hp)

@[simp]
theorem constantCoeff_invPowerSeriesOfEvalZeroOne (p : ℤ[X]) :
    PowerSeries.constantCoeff (invPowerSeriesOfEvalZeroOne p) = 1 := by
  simp [invPowerSeriesOfEvalZeroOne_def]

theorem intLaurentToRat_invPowerSeries {p : ℤ[X]} (hp : p.eval 0 = 1) :
    intLaurentToRat ((invPowerSeriesOfEvalZeroOne p : PowerSeries ℤ) : LaurentSeries ℤ) =
      ((polyIntToRatFunc p)⁻¹ : RatFunc ℚ) := by
  have hmul : (polyIntToRatFunc p : LaurentSeries ℚ) *
      intLaurentToRat ((invPowerSeriesOfEvalZeroOne p : PowerSeries ℤ) : LaurentSeries ℤ) =
      1 := by
    rw [← intLaurentToRat_polyToLaurentZ, polyToLaurentZ_apply, ← map_mul,
      ← PowerSeries.coe_mul, mul_invPowerSeriesOfEvalZeroOne hp, PowerSeries.coe_one, map_one]
  rw [map_inv₀]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma isUnit_toLaurentSeries_tLaurent :
    IsUnit (LaurentPolynomial.toLaurentSeries tLaurent : LaurentSeries ℤ) := by
  have ht : (LaurentPolynomial.toLaurentSeries tLaurent : LaurentSeries ℤ) =
      ((tPoly : PowerSeries ℤ) : LaurentSeries ℤ) := by
    rw [← toLaurent_tPoly, LaurentPolynomial.toLaurentSeries_toLaurent]
  rw [ht]
  have h0 : tPoly.eval 0 = 1 := by simp [tPoly_eval]
  refine ⟨⟨((tPoly : PowerSeries ℤ) : LaurentSeries ℤ),
    ((invPowerSeriesOfEvalZeroOne tPoly : PowerSeries ℤ) : LaurentSeries ℤ), ?_, ?_⟩, rfl⟩
  · rw [← PowerSeries.coe_mul, mul_invPowerSeriesOfEvalZeroOne h0, PowerSeries.coe_one]
  · rw [← PowerSeries.coe_mul, invPowerSeriesOfEvalZeroOne_mul h0, PowerSeries.coe_one]

/-- Canonical ring embedding `Λ = ℤ[q, q⁻¹]_t →+* LaurentSeries ℤ`. -/
noncomputable def lambdaToLaurentZ : LambdaRing →+* LaurentSeries ℤ :=
  IsLocalization.Away.lift tLaurent isUnit_toLaurentSeries_tLaurent

theorem lambdaToLaurentZ_laurentToLambda (p : ℤ[T;T⁻¹]) :
    lambdaToLaurentZ (laurentToLambda p) = LaurentPolynomial.toLaurentSeries p := by
  simp [lambdaToLaurentZ, laurentToLambda_def]

@[simp]
theorem lambdaToLaurentZ_qElem : lambdaToLaurentZ qElem = HahnSeries.single 1 1 := by
  rw [qElem_def, lambdaToLaurentZ_laurentToLambda, LaurentPolynomial.toLaurentSeries_T]

@[simp]
theorem lambdaToLaurentZ_toLaurent (p : ℤ[X]) :
    lambdaToLaurentZ (laurentToLambda (Polynomial.toLaurent p)) = polyToLaurentZ p := by
  rw [lambdaToLaurentZ_laurentToLambda, LaurentPolynomial.toLaurentSeries_toLaurent,
    polyToLaurentZ_apply]

theorem intLaurentToRat_toLaurentSeries (p : ℤ[T;T⁻¹]) :
    intLaurentToRat (LaurentPolynomial.toLaurentSeries p) =
      (laurentToRatFunc p : LaurentSeries ℚ) := by
  obtain ⟨m, q, hq⟩ := p.exists_T_pow
  have hTm_ne : (HahnSeries.single (m : ℤ) (1 : ℚ) : LaurentSeries ℚ) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  have hmul : intLaurentToRat (LaurentPolynomial.toLaurentSeries p) *
      HahnSeries.single (m : ℤ) (1 : ℚ) =
      (laurentToRatFunc p : LaurentSeries ℚ) * HahnSeries.single (m : ℤ) (1 : ℚ) := by
    calc
      intLaurentToRat (LaurentPolynomial.toLaurentSeries p) * HahnSeries.single (m : ℤ) (1 : ℚ)
        = intLaurentToRat (LaurentPolynomial.toLaurentSeries p *
            LaurentPolynomial.toLaurentSeries (LaurentPolynomial.T (m : ℤ))) := by
          rw [map_mul, LaurentPolynomial.toLaurentSeries_T, intLaurentToRat_single]
          simp
      _ = intLaurentToRat (polyToLaurentZ q) := by
          rw [← map_mul, ← hq, LaurentPolynomial.toLaurentSeries_toLaurent, polyToLaurentZ_apply]
      _ = ((polyIntToRatFunc q : RatFunc ℚ) : LaurentSeries ℚ) :=
          intLaurentToRat_polyToLaurentZ q
      _ = ((laurentToRatFunc (p * LaurentPolynomial.T (m : ℤ)) : RatFunc ℚ) :
            LaurentSeries ℚ) := by
          rw [← hq, laurentToRatFunc_toLaurent, polyIntToRatFunc_eq_algebraMap]
      _ = (laurentToRatFunc p : LaurentSeries ℚ) * HahnSeries.single (m : ℤ) (1 : ℚ) := by
          rw [map_mul, laurentToRatFunc_T, map_mul, map_zpow₀, zpow_natCast]
          have hs : ((RatFunc.X : RatFunc ℚ) : LaurentSeries ℚ) ^ m =
              HahnSeries.single (m : ℤ) (1 : ℚ) := by
            rw [RatFunc.coe_X, ← RatFunc.single_one_eq_pow]
          change (laurentToRatFunc p : LaurentSeries ℚ) *
              ((RatFunc.X : RatFunc ℚ) : LaurentSeries ℚ) ^ m = _
          rw [hs]
  exact mul_right_cancel₀ hTm_ne hmul

theorem intLaurentToRat_lambdaToLaurentZ (x : LambdaRing) :
    intLaurentToRat (lambdaToLaurentZ x) = (toRatFunc x : LaurentSeries ℚ) := by
  have h : (intLaurentToRat.comp lambdaToLaurentZ).comp (algebraMap ℤ[T;T⁻¹] LambdaRing) =
      ((algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).comp toRatFunc).comp
        (algebraMap ℤ[T;T⁻¹] LambdaRing) :=
    RingHom.ext fun p ↦ by
      simp [RingHom.comp_apply, ← laurentToLambda_def, lambdaToLaurentZ_laurentToLambda,
        intLaurentToRat_toLaurentSeries]
  exact DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers tLaurent) h) x

theorem lambdaToLaurentZ_injective : Function.Injective lambdaToLaurentZ := fun x y h ↦
  toRatFunc_injective <| (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective <| by
    rw [← intLaurentToRat_lambdaToLaurentZ, ← intLaurentToRat_lambdaToLaurentZ, h]

theorem orderTop_coe_powerSeries_nonneg (F : PowerSeries ℤ) :
    (0 : WithTop ℤ) ≤ ((F : PowerSeries ℤ) : LaurentSeries ℤ).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro k hk
  have hk0 : k < 0 := WithTop.coe_lt_coe.mp hk
  rw [PowerSeries.coeff_coe, ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]

theorem orderTop_coe_powerSeries_pos_of_const_zero {F : PowerSeries ℤ}
    (h0 : PowerSeries.constantCoeff F = 0) :
    (1 : WithTop ℤ) ≤ ((F : PowerSeries ℤ) : LaurentSeries ℤ).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro k hk
  have hk1 : k < 1 := WithTop.coe_lt_coe.mp hk
  rw [PowerSeries.coeff_coe]
  split_ifs with hlt
  · rfl
  · have hk0 : k = 0 := by omega
    subst hk0
    simpa using h0

theorem powerSeries_of_orderTop_nonneg {f : LaurentSeries ℤ}
    (hf : (0 : WithTop ℤ) ≤ f.orderTop) :
    ∃ F : PowerSeries ℤ, ((F : PowerSeries ℤ) : LaurentSeries ℤ) = f := by
  refine ⟨PowerSeries.mk fun n ↦ f.coeff n, ?_⟩
  ext k
  rw [PowerSeries.coeff_coe]
  split_ifs with hk
  · exact ((HahnSeries.le_orderTop_iff_forall.mp hf) k (WithTop.coe_lt_coe.mpr hk)).symm
  · have hnat : k.natAbs = k.toNat := by omega
    rw [PowerSeries.coeff_mk, show (k.natAbs : ℤ) = k by omega]

end Papers.arxiv_2503_02122
