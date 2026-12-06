module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jéfferson L. R. Bastos, Danilo Caprio,
   Oyran Raizzaro, "Backward Julia sets for a class of p-adic Hénon like maps",
   arXiv:2511.20535 (v1), https://arxiv.org/abs/2511.20535. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20535.Defs

import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Infinite Haar Measure of Backward Julia Sets for Large Parameters

Formalizes the infinite product Haar measure of the backward filled Julia set
$\mathcal{K}^-(f_c)$ whenever $|c|_p > p$ for any prime $p$, together with Haar scaling under
nonzero multiplication on $\mathbb{Q}_p$, the Jacobian-type measure lower bound for
`henonLikeMap c`, and the exact product Haar measure of the annular product sets `largeParamT`,
under standard Lean axioms.

## Main declarations

- `padicHaar_image_mul`: scaling of `padicHaar p` under multiplication by a nonzero element of
  $\mathbb{Q}_p$.
- `measurableSet_henonLikeMap_image`: Borel measurability of `henonLikeMap c '' E` when `E` is
  measurable and avoids `{z | z.1 = 0}`.
- `padicPlaneHaar_henonLikeMap_image_eq` and `padicPlaneHaar_le_henonLikeMap_image`: exact slice
  integral and lower bound for `padicPlaneHaar p (henonLikeMap c '' E)`.
- `largeParamT` and `padicPlaneHaar_largeParamT`: exact product Haar measure
  $(p - 1)^2 p^{(k - 1) F_{n + 2} - 2}$ of the annular sets $T_n$, and
  `largeParamT_subset_backwardJuliaSet` for $k \ge 3$.
- `largeParamSeedTwo`: positive-measure seed in $\mathcal{K}^-(f_c)$ for $|c|_p = p^2$.
- `padicPlaneHaar_backwardJuliaSet_eq_top`: $\mu_2(\mathcal{K}^-(f_c)) = \infty$ whenever
  $|c|_p > p$.

## Source correspondence

- `artigo_24_11_2025.tex`: Theorem 3.2(c) (`line 277`) and Section 5 (`lines 835–857`), proof of
  the infinite Haar measure of $\mathcal{K}^-(f_c)$ for $|c|_p > p$ (whereas the Abstract,
  Section 1, and Section 7 at `lines 98, 141, 953` loosely summarize the condition as $|c|_p > 1$).

## Formalization Notes

- For $|c|_p = p^2$ ($k = 2$), the set $T_1 = \{(x, y) : |x|_p = p^2,\, |y|_p = p\}$ meets
  $\{|x|_p = |c|_p\}$, so $f_c^{-1}(T_1) \not\subseteq T_0$ and $T_1 \not\subseteq \mathcal{K}^-$.
  The proof here replaces $T_0$ in the $k = 2$ case by `largeParamSeedTwo` while preserving the
  argument via `largeParamT` for $k \ge 3$.
- The exact product Haar measure of $T_n$ is $(p - 1)^2 p^{(k - 1) F_{n + 2} - 2}$ rather than
  $p^{(k - 1) F_{n + 2}}$, since the factors are $p$-adic spheres rather than closed balls.
-/

public section

namespace Papers.arxiv_2511_20535

open scoped Topology ENNReal NNReal Pointwise
open MeasureTheory Set Filter

section HaarScaling

variable {p : ℕ} [hp : Fact p.Prime]

private lemma padicPlaneHaar_eq_prod :
    padicPlaneHaar p = (padicHaar p).prod (padicHaar p) :=
  (Measure.prod_eq fun s t _ _ ↦ padicPlaneHaar_prod p s t).symm

/-- Multiplication by a nonzero $p$-adic scalar `y` as a topological additive automorphism of
$\mathbb{Q}_p$. -/
private noncomputable def mulLeftContinuousAddEquiv {y : ℚ_[p]} (hy : y ≠ 0) :
    ℚ_[p] ≃ₜ+ ℚ_[p] where
  toFun t := y * t
  invFun x := y⁻¹ * x
  left_inv t := by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hy, one_mul]
  right_inv x := by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hy, one_mul]
  map_add' a b := mul_add y a b
  continuous_toFun := continuous_const_mul y
  continuous_invFun := continuous_const_mul y⁻¹

private lemma mulLeftContinuousAddEquiv_image_closedBall_one {y : ℚ_[p]} (hy : y ≠ 0) :
    (fun t : ℚ_[p] ↦ y * t) '' Metric.closedBall (0 : ℚ_[p]) 1 =
      Metric.closedBall (0 : ℚ_[p]) ‖y‖ := by
  ext x
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg y) ht
  · intro hx
    refine ⟨y⁻¹ * x, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hy, one_mul]⟩
    rw [norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ hx (norm_nonneg y)

/-- Scaling of the normalized $p$-adic Haar measure `padicHaar p` under multiplication by a nonzero
element `y : ℚ_[p]`. -/
theorem padicHaar_image_mul {y : ℚ_[p]} (hy : y ≠ 0) {s : Set ℚ_[p]} (hs : MeasurableSet s) :
    padicHaar p ((fun t ↦ y * t) '' s) = ENNReal.ofReal ‖y‖ * padicHaar p s := by
  let e : ℚ_[p] ≃ₜ+ ℚ_[p] := mulLeftContinuousAddEquiv hy
  have himg_eq : ∀ t : Set ℚ_[p], (fun u ↦ y * u) '' t = e.symm ⁻¹' t := fun t ↦ by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    change (∃ u ∈ t, y * u = x) ↔ y⁻¹ * x ∈ t
    exact ⟨fun ⟨u, hu, heq⟩ ↦ by rwa [← heq, ← mul_assoc, inv_mul_cancel₀ hy, one_mul],
      fun hx ↦ ⟨y⁻¹ * x, hx, by rw [← mul_assoc, mul_inv_cancel₀ hy, one_mul]⟩⟩
  have hpre_eq : ∀ t : Set ℚ_[p], e ⁻¹' ((fun u ↦ y * u) '' t) = t := fun t ↦ by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    change (∃ u ∈ t, y * u = y * x) ↔ x ∈ t
    exact ⟨fun ⟨u, hu, heq⟩ ↦ (mul_left_cancel₀ hy heq) ▸ hu, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hscale : ∀ {t : Set ℚ_[p]}, MeasurableSet t →
      padicHaar p ((fun u ↦ y * u) '' t) =
        (addEquivAddHaarChar e : ℝ≥0∞) * padicHaar p t := fun {t} ht ↦ by
    have ht_img : MeasurableSet ((fun u ↦ y * u) '' t) := by
      rw [himg_eq]; exact e.symm.continuous.measurable ht
    have hmap_eq := addEquivAddHaarChar_smul_map (padicHaar p) e
    have happly := congrArg (fun μ : Measure ℚ_[p] ↦ μ ((fun u ↦ y * u) '' t)) hmap_eq
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.map_apply (map_continuous e).measurable ht_img, hpre_eq] at happly
    exact happly.symm
  have hchar : (addEquivAddHaarChar e : ℝ≥0∞) = ENNReal.ofReal ‖y‖ := by
    have hball := hscale (Metric.isClosed_closedBall (x := (0 : ℚ_[p])) (ε := 1)).measurableSet
    rw [padicHaar_closedBall_one p, mulLeftContinuousAddEquiv_image_closedBall_one hy,
      padicHaar_closedBall_of_mem_range_norm p 0 ⟨y, rfl⟩, mul_one] at hball
    exact hball.symm
  rw [hscale hs, hchar]

private lemma measurable_backwardStep (c : ℚ_[p]) : Measurable (backwardStep c) := by
  have heq : backwardStep c = fun z : ℚ_[p] × ℚ_[p] ↦ (z.2, (z.1 - c) / z.2) := by
    ext z <;> simp [backwardStep_fst, backwardStep_snd]
  rw [heq]
  exact measurable_snd.prodMk ((measurable_fst.sub measurable_const).div measurable_snd)

private lemma henonLikeMap_image_eq {c : ℚ_[p]} {E : Set (ℚ_[p] × ℚ_[p])}
    (h0 : ∀ z ∈ E, z.1 ≠ 0) :
    henonLikeMap c '' E = {w : ℚ_[p] × ℚ_[p] | w.2 ≠ 0} ∩ backwardStep c ⁻¹' E := by
  ext w
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : z.1 ≠ 0 := h0 z hz
    refine ⟨?_, ?_⟩
    · simpa using hz1
    · rwa [backwardStep_henonLikeMap_of_fst_ne_zero hz1]
  · rintro ⟨hw2, hwE⟩
    exact ⟨backwardStep c w, hwE, henonLikeMap_backwardStep_of_snd_ne_zero hw2⟩

/-- If `E` is measurable and avoids `{z | z.1 = 0}`, then `henonLikeMap c '' E` is measurable. -/
theorem measurableSet_henonLikeMap_image {c : ℚ_[p]} {E : Set (ℚ_[p] × ℚ_[p])}
    (hE : MeasurableSet E) (h0 : ∀ z ∈ E, z.1 ≠ 0) :
    MeasurableSet (henonLikeMap c '' E) := by
  rw [henonLikeMap_image_eq h0]
  have hopen : IsOpen {w : ℚ_[p] × ℚ_[p] | w.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  exact hopen.measurableSet.inter (measurable_backwardStep c hE)

private lemma preimage_fst_henonLikeMap_image {c : ℚ_[p]} {E : Set (ℚ_[p] × ℚ_[p])}
    (h0 : ∀ z ∈ E, z.1 ≠ 0) {y : ℚ_[p]} (hy : y ≠ 0) :
    (fun x : ℚ_[p] ↦ (x, y)) ⁻¹' (henonLikeMap c '' E) =
      c +ᵥ ((fun t : ℚ_[p] ↦ y * t) '' (Prod.mk y ⁻¹' E)) := by
  rw [henonLikeMap_image_eq h0]
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
  constructor
  · intro hx
    refine ⟨x - c, ⟨(x - c) / y, ?_, mul_div_cancel₀ _ hy⟩, add_sub_cancel c x⟩
    simpa [backwardStep_apply] using hx.2
  · rintro ⟨u, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨hy, ?_⟩
    simpa [backwardStep_apply, hy] using ht

/-- Exact slice-integral formula for the product Haar measure of `henonLikeMap c '' E` when `E`
avoids `{z | z.1 = 0}`. -/
theorem padicPlaneHaar_henonLikeMap_image_eq {c : ℚ_[p]} {E : Set (ℚ_[p] × ℚ_[p])}
    (hE : MeasurableSet E) (h0 : ∀ z ∈ E, z.1 ≠ 0) :
    padicPlaneHaar p (henonLikeMap c '' E) =
      ∫⁻ y : ℚ_[p], ENNReal.ofReal ‖y‖ * padicHaar p (Prod.mk y ⁻¹' E) ∂(padicHaar p) := by
  have himg := measurableSet_henonLikeMap_image (c := c) hE h0
  rw [padicPlaneHaar_eq_prod, Measure.prod_apply_symm himg]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y = 0
  · subst hy
    have hempty : (fun x : ℚ_[p] ↦ (x, (0 : ℚ_[p]))) ⁻¹' (henonLikeMap c '' E) = ∅ := by
      rw [henonLikeMap_image_eq h0]
      ext x
      simp
    simp [hempty]
  · rw [preimage_fst_henonLikeMap_image h0 hy, measure_vadd,
      padicHaar_image_mul hy (measurable_prodMk_left hE)]

/-- If `E` is measurable and `1 ≤ ‖z.1‖` on `E`, then `henonLikeMap c` does not decrease
`padicPlaneHaar p`. -/
theorem padicPlaneHaar_le_henonLikeMap_image {c : ℚ_[p]} {E : Set (ℚ_[p] × ℚ_[p])}
    (hE : MeasurableSet E) (hnorm : ∀ z ∈ E, 1 ≤ ‖z.1‖) :
    padicPlaneHaar p E ≤ padicPlaneHaar p (henonLikeMap c '' E) := by
  have h0 : ∀ z ∈ E, z.1 ≠ 0 := fun z hz ↦ norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hnorm z hz))
  rw [padicPlaneHaar_henonLikeMap_image_eq hE h0, padicPlaneHaar_eq_prod, Measure.prod_apply hE]
  refine lintegral_mono fun y ↦ ?_
  by_cases hyE : (Prod.mk y ⁻¹' E).Nonempty
  · obtain ⟨t, ht⟩ := hyE
    have hy1 : 1 ≤ ‖y‖ := hnorm (y, t) ht
    have hof : 1 ≤ ENNReal.ofReal ‖y‖ := ENNReal.one_le_ofReal.mpr hy1
    calc padicHaar p (Prod.mk y ⁻¹' E)
        = 1 * padicHaar p (Prod.mk y ⁻¹' E) := (one_mul _).symm
      _ ≤ ENNReal.ofReal ‖y‖ * padicHaar p (Prod.mk y ⁻¹' E) := by gcongr
  · rw [Set.not_nonempty_iff_eq_empty] at hyE
    simp [hyE]

end HaarScaling

section LargeParamSets

variable {p : ℕ} [hp : Fact p.Prime]

private lemma largeParamJ0_subset_backwardJuliaSet {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    largeParamJ0 c ⊆ backwardJuliaSet c := by
  let S : Set (ℚ_[p] × ℚ_[p]) := {z | ‖z.1‖ < ‖c‖ ∧ 1 < ‖z.2‖ ∧ ‖z.2‖ < ‖c‖}
  have hS_maps : Set.MapsTo (backwardStep c) S S := by
    rintro ⟨x, y⟩ ⟨hx, hy1, hyc⟩
    have hxc : ‖x - c‖ = ‖c‖ := by
      rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by simpa [norm_neg] using hx.ne), norm_neg,
        max_eq_right hx.le]
    refine ⟨hyc, ?_, ?_⟩
    · simp only [backwardStep_snd, norm_div, hxc]
      exact (one_lt_div (lt_trans zero_lt_one hy1)).mpr hyc
    · simp only [backwardStep_snd, norm_div, hxc]
      exact div_lt_self (lt_trans zero_lt_one hc) hy1
  have hS_Q : S ⊆ backwardDomain c := fun z hz ↦ by
    rw [mem_backwardDomain_iff]
    intro n
    have hn := hS_maps.iterate n hz
    exact norm_pos_iff.mp (lt_trans zero_lt_one hn.2.1)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℚ_[p] × ℚ_[p])]
    refine ⟨‖c‖, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hz.1.le hz.2.2.le
  intro z hz
  rw [mem_largeParamJ0_iff] at hz
  exact subset_backwardJuliaSet_of_mapsTo_isBounded hS_Q hS_maps hS_bdd ⟨hz.2.1, hz.2.2.1, hz.2.2.2⟩

private lemma exists_norm_eq_pow_of_prime_lt {c : ℚ_[p]} (hc : (p : ℝ) < ‖c‖) :
    ∃ k : ℕ, 2 ≤ k ∧ ‖c‖ = (p : ℝ) ^ k := by
  have hc0 : c ≠ 0 := norm_pos_iff.mp (lt_trans (by exact_mod_cast hp.out.pos) hc)
  obtain ⟨m, hm⟩ := exists_norm_eq_zpow hc0
  have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hm1 : 1 < m := by
    rw [hm] at hc
    nth_rw 1 [← zpow_one (p : ℝ)] at hc
    exact (zpow_lt_zpow_iff_right₀ h1p).mp hc
  refine ⟨m.toNat, by omega, ?_⟩
  rw [hm, ← zpow_natCast, show (m.toNat : ℤ) = m by omega]

private lemma paperFib_succ_strictMono : StrictMono fun n : ℕ ↦ paperFib (n + 1) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [paperFib_add_two]
    exact lt_add_of_pos_right _ (paperFib_pos n)

end LargeParamSets

section AnnularSets

variable (p : ℕ) [hp : Fact p.Prime]

/-- The annular product sets `T_n = {x | ‖x‖ = p^((k-1)F_{n+1})} ×ˢ {y | ‖y‖ = p^((k-1)F_n)}`
for `k ≥ 2`. -/
@[expose] noncomputable def largeParamT (k n : ℕ) : Set (ℚ_[p] × ℚ_[p]) :=
  {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ ((k - 1) * paperFib (n + 1))} ×ˢ
    {y : ℚ_[p] | ‖y‖ = (p : ℝ) ^ ((k - 1) * paperFib n)}

theorem largeParamT_def (k n : ℕ) :
    largeParamT p k n =
      {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ ((k - 1) * paperFib (n + 1))} ×ˢ
        {y : ℚ_[p] | ‖y‖ = (p : ℝ) ^ ((k - 1) * paperFib n)} := rfl

@[simp, grind =]
theorem mem_largeParamT_iff (k n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamT p k n ↔
      ‖z.1‖ = (p : ℝ) ^ ((k - 1) * paperFib (n + 1)) ∧
        ‖z.2‖ = (p : ℝ) ^ ((k - 1) * paperFib n) := by
  simp [largeParamT_def]

theorem measurableSet_largeParamT (k n : ℕ) : MeasurableSet (largeParamT p k n) := by
  have h1 : IsClosed {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ ((k - 1) * paperFib (n + 1))} :=
    isClosed_eq continuous_norm continuous_const
  have h2 : IsClosed {y : ℚ_[p] | ‖y‖ = (p : ℝ) ^ ((k - 1) * paperFib n)} :=
    isClosed_eq continuous_norm continuous_const
  exact h1.measurableSet.prod h2.measurableSet

/-- Exact product Haar measure of `largeParamT p k n` for `k ≥ 2`, accounting for both `p`-adic
spheres. -/
theorem padicPlaneHaar_largeParamT {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    padicPlaneHaar p (largeParamT p k n) =
      ENNReal.ofReal (((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ ((k - 1) * paperFib (n + 2) - 2)) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have ha1 : 1 ≤ (k - 1) * paperFib (n + 1) :=
    Nat.mul_pos (by omega) (paperFib_pos (n + 1))
  have ha2 : 1 ≤ (k - 1) * paperFib n :=
    Nat.mul_pos (by omega) (paperFib_pos n)
  have he1 : {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ ((k - 1) * paperFib (n + 1))} =
      {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ (((k - 1) * paperFib (n + 1) : ℕ) : ℤ)} := by
    ext x; simp only [Set.mem_ofPred_eq, zpow_natCast]
  have he2 : {y : ℚ_[p] | ‖y‖ = (p : ℝ) ^ ((k - 1) * paperFib n)} =
      {y : ℚ_[p] | ‖y‖ = (p : ℝ) ^ (((k - 1) * paperFib n : ℕ) : ℤ)} := by
    ext y; simp only [Set.mem_ofPred_eq, zpow_natCast]
  rw [largeParamT_def, padicPlaneHaar_prod, he1, he2,
    padicHaar_setOf_norm_eq_zpow p (((k - 1) * paperFib (n + 1) : ℕ) : ℤ),
    padicHaar_setOf_norm_eq_zpow p (((k - 1) * paperFib n : ℕ) : ℤ)]
  have hp1_nonneg : 0 ≤ (p : ℝ) - 1 := sub_nonneg.mpr (mod_cast hp.out.one_le)
  have hm1 : 0 ≤ ((p : ℝ) - 1) * (p : ℝ) ^ ((((k - 1) * paperFib (n + 1) : ℕ) : ℤ) - 1) :=
    mul_nonneg hp1_nonneg (zpow_nonneg hp_pos.le _)
  rw [← ENNReal.ofReal_mul hm1]
  congr 1
  have hz1 : (((k - 1) * paperFib (n + 1) : ℕ) : ℤ) - 1 =
      (((k - 1) * paperFib (n + 1) - 1 : ℕ) : ℤ) := by omega
  have hz2 : (((k - 1) * paperFib n : ℕ) : ℤ) - 1 =
      (((k - 1) * paperFib n - 1 : ℕ) : ℤ) := by omega
  rw [hz1, hz2, zpow_natCast, zpow_natCast]
  have hexp : ((k - 1) * paperFib (n + 1) - 1) + ((k - 1) * paperFib n - 1) =
      (k - 1) * paperFib (n + 2) - 2 := by
    rw [paperFib_add_two, mul_add]; omega
  calc (((p : ℝ) - 1) * (p : ℝ) ^ ((k - 1) * paperFib (n + 1) - 1)) *
        (((p : ℝ) - 1) * (p : ℝ) ^ ((k - 1) * paperFib n - 1))
      = ((p : ℝ) - 1) ^ 2 *
          ((p : ℝ) ^ ((k - 1) * paperFib (n + 1) - 1) *
            (p : ℝ) ^ ((k - 1) * paperFib n - 1)) := by ring
    _ = ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ ((k - 1) * paperFib (n + 2) - 2) := by
        rw [← pow_add, hexp]

end AnnularSets

section LargeParamSets

variable {p : ℕ} [hp : Fact p.Prime]

theorem largeParamT_zero_subset_backwardJuliaSet {c : ℚ_[p]} {k : ℕ} (hk : 2 ≤ k)
    (hc : ‖c‖ = (p : ℝ) ^ k) :
    largeParamT p k 0 ⊆ backwardJuliaSet c := by
  have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hc1 : 1 < ‖c‖ := by rw [hc]; exact one_lt_pow₀ h1p (by omega)
  refine Subset.trans ?_ (largeParamJ0_subset_backwardJuliaSet hc1)
  intro z hz
  rw [mem_largeParamT_iff, paperFib_zero, paperFib_one, mul_one] at hz
  have hlt : (p : ℝ) ^ (k - 1) < (p : ℝ) ^ k := pow_lt_pow_right₀ h1p (by omega)
  have hgt : 1 < (p : ℝ) ^ (k - 1) := one_lt_pow₀ h1p (by omega)
  have hz2_ne : z.2 ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (hz.2 ▸ hgt))
  have hQ : z ∈ backwardDomain c := by
    rw [mem_backwardDomain_iff_snd_ne_zero_and_fst_ne]
    refine ⟨hz2_ne, fun n hfst ↦ ?_⟩
    suffices hinv : ∀ m : ℕ, ‖((backwardStep c)^[m] z).1‖ < ‖c‖ ∧
        ‖((backwardStep c)^[m] z).2‖ = (p : ℝ) ^ (if Even m then k - 1 else 1) by
      exact (hinv n).1.ne (congrArg norm hfst)
    intro m; induction m with
    | zero =>
      simpa [hz.1, hz.2, hc] using hlt
    | succ m ih =>
      rw [Function.iterate_succ_apply', backwardStep_fst, backwardStep_snd, norm_div]
      have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
      have hxc : ‖((backwardStep c)^[m] z).1 - c‖ = ‖c‖ := by
        rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by simpa [norm_neg] using ih.1.ne),
          norm_neg, max_eq_right ih.1.le]
      rw [hxc, ih.2, hc]
      by_cases he : Even m
      · have hne : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, ↓reduceIte, hne]
        refine ⟨hlt, ?_⟩
        rw [div_eq_iff (pow_ne_zero _ hp_pos.ne'), ← pow_add, show 1 + (k - 1) = k by omega]
      · have he1 : Even (m + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, ↓reduceIte, he1]
        refine ⟨?_, ?_⟩
        · rw [pow_one]; nth_rw 1 [← pow_one (p : ℝ)]; exact pow_lt_pow_right₀ h1p (by omega)
        · rw [div_eq_iff (pow_ne_zero _ hp_pos.ne'), ← pow_add, show k - 1 + 1 = k by omega]
  rw [mem_largeParamJ0_iff]
  exact ⟨hQ, by rw [hz.1, hc]; exact hlt, by rw [hz.2]; exact hgt, by rw [hz.2, hc]; exact hlt⟩

/-- For `‖c‖ = p^k` with `k ≥ 3`, forward iteration maps `largeParamT p k 0` into
`largeParamT p k n`. -/
theorem henonLikeMap_iterate_mem_largeParamT {c : ℚ_[p]} {k : ℕ} (hk : 3 ≤ k)
    (hc : ‖c‖ = (p : ℝ) ^ k) {z : ℚ_[p] × ℚ_[p]} (hz : z ∈ largeParamT p k 0) (n : ℕ) :
    (henonLikeMap c)^[n] z ∈ largeParamT p k n := by
  have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [mem_largeParamT_iff] at ih
    rw [Function.iterate_succ_apply', mem_largeParamT_iff, henonLikeMap_fst, henonLikeMap_snd]
    have hmul : ‖((henonLikeMap c)^[n] z).1 * ((henonLikeMap c)^[n] z).2‖ =
        (p : ℝ) ^ ((k - 1) * paperFib (n + 2)) := by
      rw [norm_mul, ih.1, ih.2, ← pow_add, ← mul_add, ← paperFib_add_two]
    have hfib2 : 2 ≤ paperFib (n + 2) := by
      simpa only [paperFib_two] using paperFib_mono (by omega : 2 ≤ n + 2)
    have hexp_lt : k < (k - 1) * paperFib (n + 2) := by
      calc k < (k - 1) * 2 := by omega
        _ ≤ (k - 1) * paperFib (n + 2) := Nat.mul_le_mul_left (k - 1) hfib2
    have hgt_c : ‖c‖ < ‖((henonLikeMap c)^[n] z).1 * ((henonLikeMap c)^[n] z).2‖ := by
      rw [hc, hmul]; exact pow_lt_pow_right₀ h1p hexp_lt
    refine ⟨?_, ih.1⟩
    rw [Padic.add_eq_max_of_ne hgt_c.ne', max_eq_left hgt_c.le, hmul]

/-- For `‖c‖ = p^k` with `k ≥ 3`, every `largeParamT p k n` is contained in
`backwardJuliaSet c`. -/
theorem largeParamT_subset_backwardJuliaSet {c : ℚ_[p]} {k : ℕ} (hk : 3 ≤ k)
    (hc : ‖c‖ = (p : ℝ) ^ k) (n : ℕ) :
    largeParamT p k n ⊆ backwardJuliaSet c := by
  have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  induction n with
  | zero => exact largeParamT_zero_subset_backwardJuliaSet (by omega) hc
  | succ n ih =>
    intro w hw
    rw [mem_largeParamT_iff] at hw
    have hexp_lt : k < (k - 1) * paperFib (n + 2) := by
      have hfib2 : 2 ≤ paperFib (n + 2) := by
        simpa only [paperFib_two] using paperFib_mono (by omega : 2 ≤ n + 2)
      calc k < (k - 1) * 2 := by omega
        _ ≤ (k - 1) * paperFib (n + 2) := Nat.mul_le_mul_left (k - 1) hfib2
    have hw1_gt : ‖c‖ < ‖w.1‖ := by rw [hw.1, hc]; exact pow_lt_pow_right₀ h1p hexp_lt
    have hw2_ne : w.2 ≠ 0 :=
      norm_pos_iff.mp (by rw [hw.2]; exact pow_pos hp_pos _)
    have hw_bs : backwardStep c w ∈ largeParamT p k n := by
      rw [mem_largeParamT_iff, backwardStep_fst, backwardStep_snd, norm_div, sub_eq_add_neg,
        Padic.add_eq_max_of_ne (by simpa [norm_neg] using hw1_gt.ne'), norm_neg,
        max_eq_left hw1_gt.le, hw.1, hw.2]
      refine ⟨rfl, ?_⟩
      rw [div_eq_iff (pow_ne_zero _ hp_pos.ne'), ← pow_add, ← mul_add, add_comm (paperFib n),
        ← paperFib_add_two]
    have hpre : backwardStep c w ∈ backwardJuliaSet c := ih hw_bs
    have hQ : w ∈ backwardDomain c :=
      (backwardStep_mem_backwardDomain_iff hw2_ne).mp
        (backwardJuliaSet_subset_backwardDomain c hpre)
    exact (backwardStep_iterate_mem_backwardJuliaSet_iff hQ 1).mp (by simpa using hpre)

/-- Positive-measure seed in `backwardJuliaSet c` when `‖c‖ = p^2`:
`{x | ‖x‖ = p} ×ˢ Metric.closedBall (c + (p : ℚ_[p])⁻¹) 1`. -/
@[expose] noncomputable def largeParamSeedTwo (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {x : ℚ_[p] | ‖x‖ = (p : ℝ)} ×ˢ Metric.closedBall (c + (p : ℚ_[p])⁻¹) 1

theorem largeParamSeedTwo_def (c : ℚ_[p]) :
    largeParamSeedTwo c =
      {x : ℚ_[p] | ‖x‖ = (p : ℝ)} ×ˢ Metric.closedBall (c + (p : ℚ_[p])⁻¹) 1 := rfl

@[simp, grind =]
theorem mem_largeParamSeedTwo_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamSeedTwo c ↔
      ‖z.1‖ = (p : ℝ) ∧ ‖z.2 - (c + (p : ℚ_[p])⁻¹)‖ ≤ 1 := by
  simp [largeParamSeedTwo_def, Metric.mem_closedBall, dist_eq_norm]

theorem measurableSet_largeParamSeedTwo (c : ℚ_[p]) :
    MeasurableSet (largeParamSeedTwo c) :=
  (isClosed_eq continuous_norm continuous_const).measurableSet.prod
    Metric.isClosed_closedBall.measurableSet

theorem padicPlaneHaar_largeParamSeedTwo (c : ℚ_[p]) :
    padicPlaneHaar p (largeParamSeedTwo c) = ENNReal.ofReal ((p : ℝ) - 1) := by
  have he : {x : ℚ_[p] | ‖x‖ = (p : ℝ)} = {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ (1 : ℤ)} := by
    ext x; simp
  have hb : (1 : ℝ) = (p : ℝ) ^ (0 : ℤ) := by simp
  rw [largeParamSeedTwo_def, padicPlaneHaar_prod, he, padicHaar_setOf_norm_eq_zpow p 1,
    hb, padicHaar_closedBall_zpow p _ 0, zpow_zero, ENNReal.ofReal_one, mul_one]
  simp

private lemma norm_pinv_eq : ‖(p : ℚ_[p])⁻¹‖ = (p : ℝ) := by
  rw [norm_inv, show (p : ℚ_[p]) = (p : ℚ_[p]) ^ (1 : ℤ) by simp, Padic.norm_p_zpow, zpow_neg_one,
    inv_inv]

theorem largeParamSeedTwo_subset_backwardJuliaSet {c : ℚ_[p]} (hc : ‖c‖ = (p : ℝ) ^ 2) :
    largeParamSeedTwo c ⊆ backwardJuliaSet c := by
  have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hc1 : 1 < ‖c‖ := by rw [hc]; exact one_lt_pow₀ h1p (by omega)
  have hJ0 := largeParamJ0_subset_backwardJuliaSet hc1
  intro z hz
  rcases z with ⟨x, y⟩
  rw [mem_largeParamSeedTwo_iff] at hz
  rcases hz with ⟨hx, hyball⟩
  have hpinv : ‖(p : ℚ_[p])⁻¹‖ = (p : ℝ) := norm_pinv_eq
  have hyc : ‖y - c‖ = (p : ℝ) := by
    have hsplit : y - c = (y - (c + (p : ℚ_[p])⁻¹)) + (p : ℚ_[p])⁻¹ := by ring
    have hlt : ‖y - (c + (p : ℚ_[p])⁻¹)‖ < ‖(p : ℚ_[p])⁻¹‖ := by
      rw [hpinv]; exact lt_of_le_of_lt hyball h1p
    rw [hsplit, Padic.add_eq_max_of_ne hlt.ne, max_eq_right hlt.le, hpinv]
  have hy_norm : ‖y‖ = (p : ℝ) ^ 2 := by
    have hsplit : y = (y - c) + c := by ring
    have hlt : ‖y - c‖ < ‖c‖ := by
      rw [hyc, hc]; nth_rw 1 [← pow_one (p : ℝ)]; exact pow_lt_pow_right₀ h1p (by omega)
    rw [hsplit, Padic.add_eq_max_of_ne hlt.ne, max_eq_right hlt.le, hc]
  have hy_ne : y ≠ 0 := norm_pos_iff.mp (by rw [hy_norm]; positivity)
  let z1 := backwardStep c (x, y)
  have hz1_fst : z1.1 = y := rfl
  have hz1_snd_norm : ‖z1.2‖ = 1 := by
    have hxc : ‖x - c‖ = (p : ℝ) ^ 2 := by
      have hlt : ‖x‖ < ‖c‖ := by
        rw [hx, hc]; nth_rw 1 [← pow_one (p : ℝ)]
        exact pow_lt_pow_right₀ h1p (by omega)
      rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by simpa [norm_neg] using hlt.ne), norm_neg,
        max_eq_right hlt.le, hc]
    simp only [z1, backwardStep_snd, norm_div, hxc, hy_norm]
    exact div_self (pow_ne_zero 2 (by exact_mod_cast hp.out.ne_zero))
  have hz1_snd_ne : z1.2 ≠ 0 := norm_pos_iff.mp (by rw [hz1_snd_norm]; exact zero_lt_one)
  let z2 := backwardStep c z1
  have hz2_mem : z2 ∈ largeParamJ0 c := by
    have hz2_fst : ‖z2.1‖ = 1 := by simp only [z2, backwardStep_fst, hz1_snd_norm]
    have hz2_snd : ‖z2.2‖ = (p : ℝ) := by
      simp only [z2, backwardStep_snd, norm_div, hz1_fst, hyc, hz1_snd_norm, div_one]
    have hQ : z2 ∈ backwardDomain c := by
      rw [mem_backwardDomain_iff_snd_ne_zero_and_fst_ne]
      refine ⟨norm_pos_iff.mp (by rw [hz2_snd]; exact_mod_cast hp.out.pos), fun n hfst ↦ ?_⟩
      suffices hinv : ∀ m : ℕ, ‖((backwardStep c)^[m] z2).1‖ < ‖c‖ ∧
          1 < ‖((backwardStep c)^[m] z2).2‖ ∧ ‖((backwardStep c)^[m] z2).2‖ < ‖c‖ by
        exact (hinv n).1.ne (congrArg norm hfst)
      intro m; induction m with
      | zero =>
        simp only [Function.iterate_zero_apply, hz2_fst, hz2_snd, hc]
        exact ⟨one_lt_pow₀ h1p (by omega), h1p,
          by nth_rw 1 [← pow_one (p : ℝ)]; exact pow_lt_pow_right₀ h1p (by omega)⟩
      | succ m ih =>
        have hxc : ‖((backwardStep c)^[m] z2).1 - c‖ = ‖c‖ := by
          rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by simpa [norm_neg] using ih.1.ne),
            norm_neg, max_eq_right ih.1.le]
        rw [Function.iterate_succ_apply', backwardStep_fst, backwardStep_snd, norm_div, hxc]
        exact ⟨ih.2.2, (one_lt_div (lt_trans zero_lt_one ih.2.1)).mpr ih.2.2,
          div_lt_self (lt_trans zero_lt_one hc1) ih.2.1⟩
    rw [mem_largeParamJ0_iff]
    refine ⟨hQ, by rw [hz2_fst]; exact hc1, by rw [hz2_snd]; exact h1p, ?_⟩
    rw [hz2_snd, hc]
    nth_rw 1 [← pow_one (p : ℝ)]
    exact pow_lt_pow_right₀ h1p (by omega)
  have hz2_J : z2 ∈ backwardJuliaSet c := hJ0 hz2_mem
  have hz1_Q : z1 ∈ backwardDomain c :=
    (backwardStep_mem_backwardDomain_iff hz1_snd_ne).mp
      (backwardJuliaSet_subset_backwardDomain c hz2_J)
  have hz_Q : (x, y) ∈ backwardDomain c :=
    (backwardStep_mem_backwardDomain_iff (by simpa using hy_ne)).mp hz1_Q
  exact (backwardStep_iterate_mem_backwardJuliaSet_iff hz_Q 2).mp
    (by simpa [Function.iterate_succ_apply', z1, z2] using hz2_J)

private def lucasTwoSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => lucasTwoSeq (n + 1) + lucasTwoSeq n

private lemma lucasTwoSeq_pos (n : ℕ) : 1 ≤ lucasTwoSeq n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  match n with
  | 0 => exact le_rfl
  | 1 => decide
  | m + 2 =>
    rw [lucasTwoSeq]
    exact le_trans (ih (m + 1) (by omega)) (Nat.le_add_right _ _)

private lemma lucasTwoSeq_strictMono : StrictMono lucasTwoSeq :=
  strictMono_nat_of_lt_succ fun n ↦ by
    cases n with
    | zero => decide
    | succ m =>
      rw [lucasTwoSeq]
      exact lt_add_of_pos_right _ (lucasTwoSeq_pos m)

private lemma henonLikeMap_iterate_norm_seedTwo {c : ℚ_[p]} (hc : ‖c‖ = (p : ℝ) ^ 2)
    {z : ℚ_[p] × ℚ_[p]} (hz : z ∈ largeParamSeedTwo c) (n : ℕ) :
    ‖((henonLikeMap c)^[n] z).1‖ = (p : ℝ) ^ lucasTwoSeq n := by
  have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpinv : ‖(p : ℚ_[p])⁻¹‖ = (p : ℝ) := norm_pinv_eq
  rw [mem_largeParamSeedTwo_iff] at hz
  have hy_norm : ‖z.2‖ = (p : ℝ) ^ 2 := by
    have hlt1 : ‖z.2 - (c + (p : ℚ_[p])⁻¹)‖ < ‖(p : ℚ_[p])⁻¹‖ := by
      rw [hpinv]; exact lt_of_le_of_lt hz.2 h1p
    have hyc : ‖z.2 - c‖ = (p : ℝ) := by
      have hsplit : z.2 - c = (z.2 - (c + (p : ℚ_[p])⁻¹)) + (p : ℚ_[p])⁻¹ := by ring
      rw [hsplit, Padic.add_eq_max_of_ne hlt1.ne, max_eq_right hlt1.le, hpinv]
    have hlt2 : ‖z.2 - c‖ < ‖c‖ := by
      rw [hyc, hc]; nth_rw 1 [← pow_one (p : ℝ)]; exact pow_lt_pow_right₀ h1p (by omega)
    have hsplit : z.2 = (z.2 - c) + c := by ring
    rw [hsplit, Padic.add_eq_max_of_ne hlt2.ne, max_eq_right hlt2.le, hc]
  suffices hpair : ∀ m : ℕ, ‖((henonLikeMap c)^[m] z).1‖ = (p : ℝ) ^ lucasTwoSeq m ∧
      ‖((henonLikeMap c)^[m] z).2‖ = (p : ℝ) ^ (if m = 0 then 2 else lucasTwoSeq (m - 1)) from
    (hpair n).1
  intro m; induction m with
  | zero =>
    simp [hz.1, hy_norm, lucasTwoSeq]
  | succ m ih =>
    rw [Function.iterate_succ_apply', henonLikeMap_fst, henonLikeMap_snd]
    cases m with
    | zero =>
      simp only [Function.iterate_zero_apply, ↓reduceIte] at ih ⊢
      have hmul : ‖z.1 * z.2‖ = (p : ℝ) ^ 3 := by
        rw [norm_mul, ih.1, ih.2, lucasTwoSeq, ← pow_add]
      have hgt : ‖c‖ < ‖z.1 * z.2‖ := by
        rw [hc, hmul]; exact pow_lt_pow_right₀ h1p (by omega)
      refine ⟨?_, by simpa [lucasTwoSeq] using ih.1⟩
      rw [Padic.add_eq_max_of_ne hgt.ne', max_eq_left hgt.le, hmul, lucasTwoSeq]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at ih ⊢
      have hmul : ‖((henonLikeMap c)^[m + 1] z).1 * ((henonLikeMap c)^[m + 1] z).2‖ =
          (p : ℝ) ^ lucasTwoSeq (m + 2) := by
        rw [norm_mul, ih.1, ih.2, ← pow_add, lucasTwoSeq]
      have hexp : 2 < lucasTwoSeq (m + 2) := by
        have h3 : lucasTwoSeq 1 ≤ lucasTwoSeq (m + 2) :=
          lucasTwoSeq_strictMono.monotone (by omega)
        have h1eq : lucasTwoSeq 1 = 3 := rfl
        omega
      have hgt : ‖c‖ < ‖((henonLikeMap c)^[m + 1] z).1 * ((henonLikeMap c)^[m + 1] z).2‖ := by
        rw [hc, hmul]; exact pow_lt_pow_right₀ h1p hexp
      refine ⟨?_, ih.1⟩
      rw [Padic.add_eq_max_of_ne hgt.ne', max_eq_left hgt.le, hmul]

private lemma padicPlaneHaar_backwardJuliaSet_eq_top_of_seed {c : ℚ_[p]}
    {E₀ : Set (ℚ_[p] × ℚ_[p])} (hmeas₀ : MeasurableSet E₀) (hsub₀ : E₀ ⊆ backwardJuliaSet c)
    (hpos₀ : 0 < padicPlaneHaar p E₀) {a : ℕ → ℕ} (ha_mono : StrictMono a)
    (hnorm : ∀ n : ℕ, ∀ z ∈ E₀, ‖((henonLikeMap c)^[n] z).1‖ = (p : ℝ) ^ a n) :
    padicPlaneHaar p (backwardJuliaSet c) = ⊤ := by
  have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
  let E : ℕ → Set (ℚ_[p] × ℚ_[p]) := fun n ↦ (henonLikeMap c)^[n] '' E₀
  have hstep : ∀ n : ℕ, E (n + 1) = henonLikeMap c '' E n := fun n ↦ by
    simp only [E, Function.iterate_succ', Set.image_comp]
  have hnormE : ∀ n : ℕ, ∀ w ∈ E n, ‖w.1‖ = (p : ℝ) ^ a n := by
    rintro n _ ⟨z, hz, rfl⟩
    exact hnorm n z hz
  have hge1 : ∀ n : ℕ, ∀ w ∈ E n, 1 ≤ ‖w.1‖ := fun n w hw ↦ by
    rw [hnormE n w hw]
    exact one_le_pow₀ h1p.le
  have hsub : ∀ n : ℕ, E n ⊆ backwardJuliaSet c := fun n ↦ by
    induction n with
    | zero => simpa [E] using hsub₀
    | succ n ih =>
      rw [hstep]
      rintro _ ⟨w, hw, rfl⟩
      have hw1 : w.1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hge1 n w hw))
      exact henonLikeMap_mem_backwardJuliaSet (ih hw) hw1
  have hmeas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦ by
    induction n with
    | zero => simpa [E] using hmeas₀
    | succ n ih =>
      rw [hstep]
      exact measurableSet_henonLikeMap_image ih fun w hw ↦
        norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hge1 n w hw))
  have hmono_meas : ∀ n : ℕ, padicPlaneHaar p E₀ ≤ padicPlaneHaar p (E n) := fun n ↦ by
    induction n with
    | zero => simp [E]
    | succ n ih =>
      rw [hstep]
      exact ih.trans (padicPlaneHaar_le_henonLikeMap_image (hmeas n) (hge1 n))
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro m n hmn
    change Disjoint (E m) (E n)
    rw [Set.disjoint_iff]
    rintro w ⟨hwm, hwn⟩
    have hm := hnormE m w hwm
    have hn := hnormE n w hwn
    have hpow_inj : Function.Injective (fun k : ℕ ↦ (p : ℝ) ^ k) :=
      (pow_right_strictMono₀ h1p).injective
    exact hmn (ha_mono.injective (hpow_inj (hm.symm.trans hn)))
  have htsum_top : (∑' _ : ℕ, padicPlaneHaar p E₀) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero hpos₀.ne'
  rw [eq_top_iff, ← htsum_top]
  calc (∑' _ : ℕ, padicPlaneHaar p E₀)
      ≤ ∑' n : ℕ, padicPlaneHaar p (E n) := tsum_le_tsum hmono_meas
    _ = padicPlaneHaar p (⋃ n : ℕ, E n) := (measure_iUnion hdisj hmeas).symm
    _ ≤ padicPlaneHaar p (backwardJuliaSet c) := measure_mono (Set.iUnion_subset hsub)

/-- Whenever `(p : ℝ) < ‖c‖`, the backward filled Julia set `backwardJuliaSet c` has infinite
normalized product Haar measure `padicPlaneHaar p`. -/
theorem padicPlaneHaar_backwardJuliaSet_eq_top {c : ℚ_[p]} (hc : (p : ℝ) < ‖c‖) :
    padicPlaneHaar p (backwardJuliaSet c) = ⊤ := by
  obtain ⟨k, hk, hck⟩ := exists_norm_eq_pow_of_prime_lt hc
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
    linarith
  rcases eq_or_lt_of_le hk with rfl | hk3
  · refine padicPlaneHaar_backwardJuliaSet_eq_top_of_seed
      (measurableSet_largeParamSeedTwo c)
      (largeParamSeedTwo_subset_backwardJuliaSet hck)
      (by rw [padicPlaneHaar_largeParamSeedTwo]; exact ENNReal.ofReal_pos.mpr hp_sub_pos)
      lucasTwoSeq_strictMono
      (fun n z hz ↦ henonLikeMap_iterate_norm_seedTwo hck hz n)
  · have hposT : 0 < padicPlaneHaar p (largeParamT p k 0) := by
      rw [padicPlaneHaar_largeParamT p hk 0]
      refine ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hp_sub_pos 2) ?_)
      exact pow_pos (by exact_mod_cast hp.out.pos) _
    have ha_mono : StrictMono fun n : ℕ ↦ (k - 1) * paperFib (n + 1) :=
      paperFib_succ_strictMono.const_mul (by omega : 0 < k - 1)
    refine padicPlaneHaar_backwardJuliaSet_eq_top_of_seed
      (measurableSet_largeParamT p k 0)
      (largeParamT_subset_backwardJuliaSet hk3 hck 0)
      hposT ha_mono
      (fun n z hz ↦ by
        have hmem := henonLikeMap_iterate_mem_largeParamT hk3 hck hz n
        rw [mem_largeParamT_iff] at hmem
        exact hmem.1)

end LargeParamSets

end Papers.arxiv_2511_20535
