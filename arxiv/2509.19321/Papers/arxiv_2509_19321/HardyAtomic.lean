module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Tutberidze, "Maximal operators of $T$
   means with respect to the Vilenkin system", arXiv:2509.19321 (v1),
   https://arxiv.org/abs/2509.19321. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19321.Defs
public import Papers.arxiv_2509_19321.Prelims
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Baire.Lemmas

/-! # Weisz's Atomic Characterization of $H_p(G_m)$ (`arXiv:2509.19321v1`, Prop. 1) -/

public section

open Filter MeasureTheory Set PaperLib.Vilenkin
open Vilenkin hiding eWeakLpNorm
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2509_19321

/-! ### Section 1: Cylinder, summability, and martingale Hardy space helpers -/

private lemma rpow_nat_comm {x : ℝ} (hx : 0 ≤ x) (p : ℝ) (j : ℕ) : (x ^ j) ^ p = (x ^ p) ^ j := by
  rw [← Real.rpow_natCast x j, ← Real.rpow_mul hx, mul_comm (j : ℝ) p, Real.rpow_mul hx]; simp
private lemma rpow_one_div_cancel {x : ℝ} (hx : 0 ≤ x) {p : ℝ} (hp : p ≠ 0) :
    (x ^ (1 / p)) ^ p = x := by rw [← Real.rpow_mul hx, one_div_mul_cancel hp, Real.rpow_one]
private lemma ennreal_tsum_nat_succ (u : ℕ → ℝ≥0∞) : ∑' k, u k = u 0 + ∑' k, u (k + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun K ↦ ?_) (iSup_le fun K ↦ ?_)
  · cases K with
    | zero => exact le_iSup_of_le 0 (by simp)
    | succ K => exact le_iSup_of_le K (by rw [Finset.sum_range_succ', add_comm])
  · exact le_iSup_of_le (K + 1) (by rw [Finset.sum_range_succ', add_comm])
private lemma measurable_martingaleMaximal {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : ℕ → Group m → ℂ} (hf : Martingale f (cylinderFiltration m) (haarMeasure m hm)) :
    Measurable (martingaleMaximal f) := Measurable.iSup fun n ↦
  ((hf.stronglyMeasurable n).mono (cylinderFiltration_le m n)).measurable.eNorm
private lemma dependsOn_martingale {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {f : ℕ → Group m → ℂ}
    (hf : Martingale f (cylinderFiltration m) (haarMeasure m hm)) (n : ℕ) :
    DependsOn (f n) (Finset.range n) :=
  (stronglyMeasurable_cylinderFiltration_iff_dependsOn m n (f n)).1 (hf.stronglyMeasurable n)
private lemma enorm_le_of_dependsOn {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p) {n : ℕ}
    {g : Group m → ℂ} (hg : DependsOn g (Finset.range n)) (x : Group m) :
    ‖g x‖ₑ ≤ (radix m n : ℝ≥0∞) ^ (1 / p) * (∫⁻ y, ‖g y‖ₑ ^ p ∂haarMeasure m hm) ^ (1 / p) := by
  have hcon : Set.EqOn (fun y ↦ ‖g y‖ₑ ^ p) (fun _ ↦ ‖g x‖ₑ ^ p) (cylinder m n x) := fun y hy ↦
    congrArg (· ^ p)
      (congrArg eNorm (hg fun k hk ↦ mem_cylinder_iff.1 hy k (Finset.mem_range.1 hk)))
  have hle : (radix m n : ℝ≥0∞)⁻¹ * ‖g x‖ₑ ^ p ≤ ∫⁻ y, ‖g y‖ₑ ^ p ∂haarMeasure m hm := by
    rw [← haarMeasure_cylinder hm n x, mul_comm, ← setLIntegral_const,
      ← setLIntegral_congr_fun (measurableSet_cylinder m n x) hcon]
    exact setLIntegral_le_lintegral _ _
  have hpow := mul_le_mul_of_nonneg_left hle (bot_le : 0 ≤ (radix m n : ℝ≥0∞))
  rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (radix_ne_zero
    (fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)) n)) (ENNReal.natCast_ne_top _), one_mul] at hpow
  have hrpow := (ENNReal.rpow_le_rpow hpow (one_div_nonneg.2 hp.le)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp.le))
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hrpow
private lemma summable_atomic_series {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {μ : ℕ → ℂ} (hμ : ∑' k, ‖μ k‖ₑ ^ p < ⊤) {a : ℕ → Group m → ℂ}
    (ha : ∀ k, IsPAtom m hm p (a k)) (n : ℕ) (x : Group m) :
    Summable fun k ↦ μ k * partialSum m hm (radix m n) (a k) x := by
  have hs_fin : {k | ¬ ‖μ k‖ₑ ≤ ‖μ k‖ₑ ^ p}.Finite := eventually_cofinite.1
    (((ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hμ.ne).eventually
      (gt_mem_nhds zero_lt_one)).mono fun k hk ↦ by
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge
        (by_contra fun hnot ↦ (not_lt.2 hk.le) (ENNReal.one_lt_rpow (not_le.1 hnot) hp)) hp1)
  have hμ_sum : Summable fun k ↦ ‖μ k‖ := NNReal.summable_coe.2
    (ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa only [eNorm_eq_nnNorm] using (by
      rw [← sum_add_tsum_compl hs_fin.toFinset (fun k ↦ ‖μ k‖ₑ)]
      exact ENNReal.add_ne_top.2 ⟨(ENNReal.sum_lt_top.2 fun k _ ↦ eNorm_lt_top).ne,
        ne_top_of_le_ne_top hμ.ne ((tsum_le_tsum fun k ↦ not_not.1 fun hnot ↦
          k.2 (hs_fin.mem_toFinset.2 hnot)).trans
          (tsum_comp_le_tsum_of_injective Subtype.coe_injective _))⟩ : ∑' k, ‖μ k‖ₑ ≠ ⊤)))
  refine Summable.of_norm_bounded (hμ_sum.mul_right ((radix m n : ℝ≥0∞) ^ (1 / p)).toReal)
    fun k ↦ (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
  have hle1 : ‖partialSum m hm (radix m n) (a k) x‖ₑ ≤ (radix m n : ℝ≥0∞) ^ (1 / p) := by
    simpa only [ENNReal.one_rpow, mul_one] using
      (enorm_le_of_dependsOn hm hp (dependsOn_partialSum hm le_rfl (a k)) x).trans
        (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ((lintegral_mono fun y ↦
          ENNReal.rpow_le_rpow (le_iSup (fun r ↦ ‖partialSum m hm (radix m r) (a k) y‖ₑ) n)
            hp.le).trans (lintegral_martingaleMaximal_partialSum_radix_le_one hm (ha k)))
          (one_div_nonneg.2 hp.le)) bot_le)
  exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le)
    (ENNReal.natCast_ne_top _)) hle1

/-! ### Section 2: Zero-initial martingale Hardy space `HardyZero` and completeness -/

private structure HardyZero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (hp : 0 < p)
    (hp1 : p ≤ 1) where
  f : ℕ → Group m → ℂ
  mem : MemMartingaleHardy m hm p f
  zero_init : ∀ x, f 0 x = 0
private noncomputable def edistHZ (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (f g : ℕ → Group m → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, martingaleMaximal (fun n y ↦ f n y - g n y) x ^ p ∂haarMeasure m hm
private lemma edistHZ_comm (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f g : ℕ → Group m → ℂ) :
    edistHZ m hm p f g = edistHZ m hm p g f := by
  simp only [edistHZ, martingaleMaximal_def, eNorm_sub_rev]
private lemma edistHZ_zero_right (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : ℕ → Group m → ℂ) :
    edistHZ m hm p f 0 = ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm := by
  simp only [edistHZ, Pi.zero_apply, sub_zero]
private lemma edistHZ_triangle {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {f g h : ℕ → Group m → ℂ} (hmeas : Measurable (martingaleMaximal (fun n y ↦ f n y - g n y))) :
    edistHZ m hm p f h ≤ edistHZ m hm p f g + edistHZ m hm p g h := by
  refine (lintegral_mono fun x ↦ ?_).trans_eq (lintegral_add_left (hmeas.pow_const p) _)
  have hmax : martingaleMaximal (fun n y ↦ f n y - h n y) x ≤ martingaleMaximal (fun n y ↦ f n y -
      g n y) x + martingaleMaximal (fun n y ↦ g n y - h n y) x := iSup_le fun n ↦ by
    dsimp only; rw [show f n x - h n x = (f n x - g n x) + (g n x - h n x) by ring]
    exact (eNorm_add_le _ _).trans (add_le_add (le_iSup (fun r ↦ ‖f r x - g r x‖ₑ) n)
      (le_iSup (fun r ↦ ‖g r x - h r x‖ₑ) n))
  exact (ENNReal.rpow_le_rpow hmax hp.le).trans (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1)
private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    ∑ i ∈ Finset.range d, r ^ i ≤ 1 / (1 - r) :=
  (one_div (1 - r)).symm ▸ (tsum_geometric_of_lt_one hr0 hr1 ▸
    (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range d) fun i _ ↦ pow_nonneg hr0 i)

section HardyZeroAux
variable {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {p : ℝ} {hp : 0 < p} {hp1 : p ≤ 1}

private lemma hardyZero_ext {u v : HardyZero m hm p hp hp1} (h : u.f = v.f) : u = v := by
  rcases u with ⟨f, _, _⟩; rcases v with ⟨g, _, _⟩; subst h; rfl
private lemma edistHZ_ne_top (u v : HardyZero m hm p hp hp1) : edistHZ m hm p u.f v.f ≠ ⊤ := by
  have hmeas : Measurable (martingaleMaximal (fun n y ↦ u.f n y - (0 : ℕ → Group m → ℂ) n y)) := by
    simpa only [Pi.zero_apply, sub_zero] using measurable_martingaleMaximal hm u.mem.2.1
  have hle := edistHZ_triangle hm hp hp1 (f := u.f) (g := 0) (h := v.f) hmeas
  rw [edistHZ_comm m hm p 0 v.f, edistHZ_zero_right, edistHZ_zero_right] at hle
  exact (hle.trans_lt (ENNReal.add_lt_top.2 ⟨u.mem.2.2, v.mem.2.2⟩)).ne
private noncomputable def distHZ (u v : HardyZero m hm p hp hp1) : ℝ :=
  (edistHZ m hm p u.f v.f).toReal
@[instance_reducible]
private noncomputable def instMetricSpaceHardyZero : MetricSpace (HardyZero m hm p hp hp1) where
  dist := distHZ
  dist_self u := by simp only [distHZ, edistHZ, sub_self, eNorm_zero, martingaleMaximal_def,
    iSup_const, ENNReal.zero_rpow_of_pos hp, lintegral_zero, ENNReal.toReal_zero]
  dist_comm u v := by simp only [distHZ, edistHZ_comm]
  dist_triangle u v w := (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨edistHZ_ne_top u v,
    edistHZ_ne_top v w⟩) (edistHZ_triangle hm hp hp1 (f := u.f) (g := v.f) (h := w.f)
    (measurable_martingaleMaximal hm (u.mem.2.1.sub v.mem.2.1)))).trans_eq
    (ENNReal.toReal_add (edistHZ_ne_top u v) (edistHZ_ne_top v w))
  eq_of_dist_eq_zero {u v} h := by
    have hed0 : edistHZ m hm p u.f v.f = 0 := by
      rw [← ENNReal.ofReal_toReal (edistHZ_ne_top u v), ← distHZ, h, ENNReal.ofReal_zero]
    have hae : ∀ n, ∀ᵐ y ∂haarMeasure m hm, u.f n y = v.f n y := fun n ↦
      ((lintegral_eq_zero_iff ((measurable_martingaleMaximal hm
        (u.mem.2.1.sub v.mem.2.1)).pow_const p)).1 hed0).mono fun y hy ↦ sub_eq_zero.1
        (eNorm_eq_zero.1 (le_antisymm ((le_iSup (fun r ↦ ‖u.f r y - v.f r y‖ₑ) n).trans_eq (by
          rcases ENNReal.rpow_eq_zero_iff.1 hy with ⟨h0, _⟩ | ⟨_, hneg⟩ <;>
            [exact h0; linarith])) bot_le))
    exact hardyZero_ext (funext fun n ↦ funext (eq_of_ae_eq_of_dependsOn hm
      (dependsOn_martingale hm u.mem.2.1 n) (dependsOn_martingale hm v.mem.2.1 n) (hae n)))
  edist u v := edistHZ m hm p u.f v.f
  edist_dist u v := (ENNReal.ofReal_toReal (edistHZ_ne_top u v)).symm
private noncomputable def zeroHZ : HardyZero m hm p hp hp1 := ⟨0, ⟨hp, martingale_zero ℂ
  (cylinderFiltration m) (haarMeasure m hm), by simp only [martingaleMaximal_def, Pi.zero_apply,
  eNorm_zero, iSup_const, ENNReal.zero_rpow_of_pos hp, lintegral_zero, ENNReal.zero_lt_top]⟩,
  fun _ ↦ rfl⟩
private noncomputable def negHZ (u : HardyZero m hm p hp hp1) : HardyZero m hm p hp hp1 :=
  ⟨fun n x ↦ -u.f n x, ⟨hp, u.mem.2.1.neg, by simpa only [martingaleMaximal_def, eNorm_neg] using
    u.mem.2.2⟩, fun x ↦ by simp only [u.zero_init x, neg_zero]⟩
private noncomputable def subHZ (u v : HardyZero m hm p hp hp1) : HardyZero m hm p hp hp1 :=
  ⟨fun n x ↦ u.f n x - v.f n x, ⟨hp, u.mem.2.1.sub v.mem.2.1, (edistHZ_ne_top u v).lt_top⟩,
    fun x ↦ by simp only [u.zero_init x, v.zero_init x, sub_zero]⟩
private noncomputable def smulHZ (c : ℝ) (u : HardyZero m hm p hp hp1) :
    HardyZero m hm p hp hp1 :=
  ⟨fun n x ↦ (c : ℂ) * u.f n x, ⟨hp, (by ext n x; exact Complex.real_smul :
      (c • u.f) = fun n x ↦ (c : ℂ) * u.f n x) ▸ u.mem.2.1.smul c, by
    have hpt : ∀ x, martingaleMaximal (fun n y ↦ (c : ℂ) * u.f n y) x ^ p =
        ‖(c : ℂ)‖ₑ ^ p * martingaleMaximal u.f x ^ p := fun x ↦ by
      simp only [martingaleMaximal_def, eNorm_mul, ← ENNReal.mul_iSup]
      exact ENNReal.mul_rpow_of_nonneg _ _ hp.le
    simp_rw [hpt]; rw [lintegral_const_mul _ ((measurable_martingaleMaximal hm
      u.mem.2.1).pow_const p)]; exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le
      eNorm_lt_top.ne) u.mem.2.2⟩, fun x ↦ by simp only [u.zero_init x, mul_zero]⟩
private lemma smulHZ_zero (c : ℝ) : smulHZ c (zeroHZ : HardyZero m hm p hp hp1) = zeroHZ :=
  hardyZero_ext (funext fun _ ↦ funext fun _ ↦ mul_zero _)

section HardyZeroBaire
attribute [local instance] instMetricSpaceHardyZero

private lemma dist_subHZ_zero (u v : HardyZero m hm p hp hp1) :
    dist (subHZ u v) zeroHZ = dist u v := by
  simp only [dist, distHZ, edistHZ, subHZ, zeroHZ, Pi.zero_apply, sub_zero]
private lemma hardyZero_diff_pointwise_le (f₁ f₂ : HardyZero m hm p hp hp1) (n : ℕ)
    (x : Group m) :
    ‖f₁.f n x - f₂.f n x‖ ≤ ((radix m n : ℝ≥0∞) ^ (1 / p)).toReal * (dist f₁ f₂) ^ (1 / p) := by
  have hed_eq : edist f₁ f₂ = ENNReal.ofReal (dist f₁ f₂) :=
    (ENNReal.ofReal_toReal (edistHZ_ne_top f₁ f₂)).symm
  have hint : ∫⁻ y, ‖f₁.f n y - f₂.f n y‖ₑ ^ p ∂haarMeasure m hm ≤ ENNReal.ofReal (dist f₁ f₂) := by
    rw [← hed_eq]; exact lintegral_mono fun y ↦
      ENNReal.rpow_le_rpow (le_iSup (fun r ↦ ‖f₁.f r y - f₂.f r y‖ₑ) n) hp.le
  have hen := (enorm_le_of_dependsOn hm hp (n := n) (fun y z hyz ↦ by simp only
    [dependsOn_martingale hm f₁.mem.2.1 n hyz, dependsOn_martingale hm f₂.mem.2.1 n hyz]) x).trans
    (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hint (one_div_nonneg.2 hp.le)) bot_le)
  rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm, ← ENNReal.toReal_ofReal
    (Real.rpow_nonneg dist_nonneg _), ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg
    (one_div_nonneg.2 hp.le), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2
    hp.le) (ENNReal.natCast_ne_top _)) (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le)
    ENNReal.ofReal_ne_top)) hen
private lemma hardyZero_pointwise_limit_properties {u : ℕ → HardyZero m hm p hp hp1}
    (hu_step : ∀ k, dist (u (k + 1)) (u k) < (1 / 2 : ℝ) ^ k) :
    ∃ F : ℕ → Group m → ℂ, (∀ n x, Tendsto (fun k ↦ (u k).f n x) atTop (𝓝 (F n x))) ∧
      Martingale F (cylinderFiltration m) (haarMeasure m hm) ∧ (∀ x, F 0 x = 0) := by
  let rp : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  have hrp_nn : 0 ≤ rp := by positivity
  have hrp_lt : rp < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.2 hp)
  have hstep_norm : ∀ j n x, ‖(u j).f n x - (u (j + 1)).f n x‖ ≤
      ((radix m n : ℝ≥0∞) ^ (1 / p)).toReal * rp ^ j := fun j n x ↦ by
    have h1 := (hardyZero_diff_pointwise_le (u j) (u (j + 1)) n x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (dist_comm (u j) (u (j + 1)) ▸ (hu_step j).le)
        (one_div_nonneg.2 hp.le)) ENNReal.toReal_nonneg)
    rwa [rpow_nat_comm (by norm_num) (1 / p) j] at h1
  let F : ℕ → Group m → ℂ := fun n x ↦ Filter.limUnder atTop fun k ↦ (u k).f n x
  have hF_tendsto : ∀ n x, Tendsto (fun k ↦ (u k).f n x) atTop (𝓝 (F n x)) := fun n x ↦ by
    have hcauchy : CauchySeq (fun k ↦ (u k).f n x) :=
      cauchySeq_of_le_geometric rp ((radix m n : ℝ≥0∞) ^ (1 / p)).toReal hrp_lt fun k ↦
        (dist_eq_norm ((u k).f n x) ((u (k + 1)).f n x)).trans_le (hstep_norm k n x)
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hlim : F n x = z := hz.limUnder_eq; rwa [hlim]
  have hF_err : ∀ n x k, ‖(u k).f n x - F n x‖ ≤
      ((radix m n : ℝ≥0∞) ^ (1 / p)).toReal * (rp ^ k / (1 - rp)) := fun n x k ↦ by
    have hle_j : ∀ j ≥ k, ‖(u k).f n x - (u j).f n x‖ ≤
        ((radix m n : ℝ≥0∞) ^ (1 / p)).toReal * (rp ^ k / (1 - rp)) := fun j hkj ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      rw [show (u k).f n x - (u (k + d)).f n x = ∑ i ∈ Finset.range d, ((u (k + i)).f n x -
        (u (k + i + 1)).f n x) by simpa only [add_zero, add_assoc] using
        (Finset.sum_range_sub' (fun i ↦ (u (k + i)).f n x) d).symm]
      have h1 := (norm_sum_le (Finset.range d) _).trans
        (Finset.sum_le_sum fun i _ ↦ hstep_norm (k + i) n x)
      simp_rw [pow_add, ← mul_assoc, ← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hrp_nn hrp_lt d)
        (pow_nonneg hrp_nn k)
      have h3 := mul_le_mul_of_nonneg_left h2
        (ENNReal.toReal_nonneg (a := (radix m n : ℝ≥0∞) ^ (1 / p)))
      rw [← mul_assoc] at h3; exact h1.trans (h3.trans_eq (by ring))
    exact le_of_tendsto ((continuous_const.sub continuous_id').norm.tendsto _ |>.comp
      (hF_tendsto n x)) (eventually_atTop.2 ⟨k, hle_j⟩)
  have hdep_F : ∀ n, DependsOn (F n) (Finset.range n) := fun n x y hxy ↦ tendsto_nhds_unique
    (hF_tendsto n x) ((funext fun k ↦ dependsOn_martingale hm (u k).mem.2.1 n hxy) ▸ hF_tendsto n y)
  have hsucc_F : ∀ n (z : Group m), ∫ x in cylinder m n z, F (n + 1) x ∂haarMeasure m hm =
      ∫ x in cylinder m n z, F n x ∂haarMeasure m hm := fun n z ↦ by
    have htend_int : ∀ r, Tendsto (fun k ↦ ∫ x in cylinder m n z, (u k).f r x ∂haarMeasure m hm)
        atTop (𝓝 (∫ x in cylinder m n z, F r x ∂haarMeasure m hm)) := fun r ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let bound : ℕ → ℝ := fun k ↦ ((radix m r : ℝ≥0∞) ^ (1 / p)).toReal * (rp ^ k / (1 - rp))
      have hbound0 : Tendsto bound atTop (𝓝 0) := by
        simpa [bound] using tendsto_const_nhds.mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hrp_nn hrp_lt).div_const (1 - rp))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound0
      have hint_uk : IntegrableOn ((u k).f r) (cylinder m n z) (haarMeasure m hm) :=
        (integrable_of_dependsOn_range hm (dependsOn_martingale hm (u k).mem.2.1 r)).integrableOn
      have hint_F : IntegrableOn (F r) (cylinder m n z) (haarMeasure m hm) :=
        (integrable_of_dependsOn_range hm (hdep_F r)).integrableOn
      have hconst : ∫ _ in cylinder m n z, bound k ∂haarMeasure m hm ≤ bound k := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) measureReal_le_one
      rw [← integral_sub hint_uk hint_F]
      exact ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hint_uk.sub
        hint_F).norm integrableOn_const (measurableSet_cylinder m n z) fun x _ ↦
        hF_err r x k)).trans hconst
    exact tendsto_nhds_unique (htend_int (n + 1)) ((htend_int n).congr fun k ↦
      (u k).mem.2.1.setIntegral_eq (Nat.le_succ n) (measurableSet_cylinder_fil m n z))
  exact ⟨F, hF_tendsto, martingale_cylinderFiltration_of_setIntegral_succ hm hdep_F hsucc_F, fun x ↦
    tendsto_nhds_unique (hF_tendsto 0 x) ((funext fun k ↦ (u k).zero_init x) ▸ tendsto_const_nhds)⟩

private lemma completeSpace_hardyZero : CompleteSpace (HardyZero m hm p hp hp1) := by
  refine Metric.complete_of_cauchySeq_tendsto fun v hv ↦ ?_
  choose N hN using fun k : ℕ ↦ Metric.cauchySeq_iff.1 hv ((1 / 2 : ℝ) ^ k) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_le : ∀ k, N k ≤ φ k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
  let u : ℕ → HardyZero m hm p hp hp1 := fun k ↦ v (φ k)
  have hu_step : ∀ k, dist (u (k + 1)) (u k) < (1 / 2 : ℝ) ^ k := fun k ↦
    hN k (φ (k + 1)) ((hN_le k).trans (hφ_strict (Nat.lt_succ_self k)).le) _ (hN_le k)
  obtain ⟨F, hF_tendsto, hmart_F, hF0⟩ := hardyZero_pointwise_limit_properties hu_step
  have hed_u_F : ∀ k, edistHZ m hm p (u k).f F ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := fun k ↦ by
    have hpt : ∀ x, martingaleMaximal (fun n y ↦ (u k).f n y - F n y) x ^ p ≤ Filter.liminf
        (fun j ↦ martingaleMaximal (fun n y ↦ (u k).f n y - (u j).f n y) x ^ p) atTop := fun x ↦ by
      have hmax : martingaleMaximal (fun n y ↦ (u k).f n y - F n y) x ≤ Filter.liminf
          (fun j ↦ martingaleMaximal (fun n y ↦ (u k).f n y - (u j).f n y) x) atTop := iSup_le
        fun n ↦ (tendsto_const_nhds.sub (hF_tendsto n x)).eNorm.liminf_eq ▸ Filter.liminf_le_liminf
          (Eventually.of_forall fun j ↦ le_iSup (fun r ↦ ‖(u k).f r x - (u j).f r x‖ₑ) n)
      have hmono : Monotone (fun r : ℝ≥0∞ ↦ r ^ p) := fun _ _ h ↦ ENNReal.rpow_le_rpow h hp.le
      exact (ENNReal.rpow_le_rpow hmax hp.le).trans_eq
        (hmono.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt)
    have htail : ∀ j ≥ k, edistHZ m hm p (u k).f (u j).f ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) :=
      fun j hkj ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
        refine (ENNReal.ofReal_toReal (edistHZ_ne_top (u k) (u (k + d)))).symm ▸
          ENNReal.ofReal_le_ofReal ?_
        have h0 := (dist_le_range_sum_dist (fun i ↦ u (k + i)) d).trans (Finset.sum_le_sum
          (g := fun i ↦ (1 / 2 : ℝ) ^ (k + i)) fun i _ ↦ dist_comm (u (k + i)) (u (k + i + 1)) ▸
            (add_assoc k i 1 ▸ (hu_step (k + i)).le))
        simp_rw [pow_add, ← Finset.mul_sum] at h0
        refine h0.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub
          (by norm_num) (by norm_num) d) (by positivity)) (by ring))
    exact (lintegral_mono hpt).trans ((MeasureTheory.lintegral_liminf_le fun j ↦
      (measurable_martingaleMaximal hm ((u k).mem.2.1.sub (u j).mem.2.1)).pow_const p).trans
      (Filter.liminf_le_of_frequently_le' ((eventually_atTop.2 ⟨k, htail⟩).frequently)))
  have hF_lint : ∫⁻ x, martingaleMaximal F x ^ p ∂haarMeasure m hm < ⊤ := by
    have htri := edistHZ_triangle hm hp hp1 (h := 0)
      (measurable_martingaleMaximal hm (hmart_F.sub (u 0).mem.2.1))
    rw [edistHZ_zero_right, edistHZ_zero_right] at htri
    exact htri.trans_lt (ENNReal.add_lt_top.2
      ⟨(edistHZ_comm m hm p F (u 0).f ▸ hed_u_F 0).trans_lt ENNReal.ofReal_lt_top, (u 0).mem.2.2⟩)
  let F_hz : HardyZero m hm p hp hp1 := ⟨F, ⟨hp, hmart_F, hF_lint⟩, hF0⟩
  have hu_tendsto : Tendsto u atTop (𝓝 F_hz) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hed_u_F k)).trans_eq (ENNReal.toReal_ofReal (by positivity))) hlim
  exact ⟨F_hz, tendsto_nhds_of_cauchySeq_of_subseq hv hφ_strict.tendsto_atTop hu_tendsto⟩

/-! ### Section 3: Baire category / open-mapping uniform atomic decomposition on `HardyZero` -/

private def atomicBallReal (R : ℝ≥0∞) : Set (HardyZero m hm p hp hp1) :=
  {f | ∃ (μ : ℕ → ℝ) (a : ℕ → Group m → ℂ), (∀ k, IsMeanZeroPAtom m hm p (a k)) ∧
    (∑' k, ‖(μ k : ℂ)‖ₑ ^ p ≤ R) ∧
    ∀ n x, ∑' k, (μ k : ℂ) * partialSum m hm (radix m n) (a k) x = f.f n x}
private lemma tsum_enorm_real_mul_rpow {p : ℝ} (hp : 0 ≤ p) (c : ℝ) (μ : ℕ → ℝ) :
    (∑' k, ‖((c * μ k : ℝ) : ℂ)‖ₑ ^ p) = ENNReal.ofReal (|c| ^ p) * ∑' k, ‖(μ k : ℂ)‖ₑ ^ p := by
  rw [← show ‖(c : ℂ)‖ₑ ^ p = ENNReal.ofReal (|c| ^ p) by rw [← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg c) hp], ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [Complex.ofReal_mul, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp]
private lemma subHZ_mem_atomicBallReal {R₁ R₂ : ℝ≥0∞} (hR₁ : R₁ < ⊤) (hR₂ : R₂ < ⊤)
    {u₁ u₂ : HardyZero m hm p hp hp1} (hu₁ : u₁ ∈ atomicBallReal R₁)
    (hu₂ : u₂ ∈ atomicBallReal R₂) : subHZ u₁ u₂ ∈ atomicBallReal (R₁ + R₂) := by
  rcases hu₁ with ⟨μ₁, a₁, ha₁, hμ₁, hrec₁⟩; rcases hu₂ with ⟨μ₂, a₂, ha₂, hμ₂, hrec₂⟩
  let e : ℕ ⊕ ℕ ≃ ℕ := Equiv.natSumNatEquivNat
  refine ⟨Sum.elim μ₁ (-μ₂) ∘ e.symm, Sum.elim a₁ a₂ ∘ e.symm, fun k ↦ ?_, ?_, fun n x ↦ ?_⟩ <;>
    dsimp only [Function.comp_apply]
  · rcases e.symm k with i | i <;> [exact ha₁ i; exact ha₂ i]
  · rw [Equiv.tsum_eq e.symm (fun s : ℕ ⊕ ℕ ↦ ‖((Sum.elim μ₁ (-μ₂) s : ℝ) : ℂ)‖ₑ ^ p),
      CompleteLattice.summable.tsum_sum CompleteLattice.summable]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Complex.ofReal_neg, eNorm_neg]
    exact add_le_add hμ₁ hμ₂
  · let t₁ : ℕ → ℂ := fun i ↦ (μ₁ i : ℂ) * partialSum m hm (radix m n) (a₁ i) x
    let t₂ : ℕ → ℂ := fun i ↦ ((-μ₂ i : ℝ) : ℂ) * partialSum m hm (radix m n) (a₂ i) x
    have ht₁ : Summable t₁ :=
      summable_atomic_series hm hp hp1 (hμ₁.trans_lt hR₁) (fun i ↦ (ha₁ i).isPAtom) n x
    have hμ₂' : ∑' k, ‖((-μ₂ k : ℝ) : ℂ)‖ₑ ^ p < ⊤ := by
      simpa only [Complex.ofReal_neg, eNorm_neg] using hμ₂.trans_lt hR₂
    have ht₂ : Summable t₂ := summable_atomic_series hm hp hp1 hμ₂' (fun i ↦ (ha₂ i).isPAtom) n x
    let f_sum : ℕ ⊕ ℕ → ℂ := fun s ↦
      ((Sum.elim μ₁ (-μ₂) s : ℝ) : ℂ) * partialSum m hm (radix m n) (Sum.elim a₁ a₂ s) x
    have h1 : (∑' k, f_sum (e.symm k)) = ∑' s, f_sum s := Equiv.tsum_eq e.symm f_sum
    have h2 : (∑' s, f_sum s) = (∑' i, t₁ i) + ∑' i, t₂ i :=
      (show f_sum = Sum.elim t₁ t₂ from funext fun s ↦ by cases s <;> rfl) ▸ ht₁.tsum_sum ht₂
    refine h1.trans (h2.trans ?_)
    rw [hrec₁ n x, show t₂ = fun i ↦ -((μ₂ i : ℂ) * partialSum m hm (radix m n) (a₂ i) x)
      from funext fun i ↦ by simp [t₂], tsum_neg, hrec₂ n x]; rfl
private lemma smulHZ_mem_atomicBallReal {R : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    {u : HardyZero m hm p hp hp1} (hu : u ∈ atomicBallReal R) :
    smulHZ c u ∈ atomicBallReal (ENNReal.ofReal (c ^ p) * R) := by
  rcases hu with ⟨μ, a, ha, hμ, hrec⟩
  refine ⟨fun k ↦ c * μ k, a, ha, ?_, fun n x ↦ ?_⟩
  · rw [tsum_enorm_real_mul_rpow hp.le c μ, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hμ bot_le
  · rw [show (fun k ↦ ((c * μ k : ℝ) : ℂ) * partialSum m hm (radix m n) (a k) x) =
      fun k ↦ (c : ℂ) * ((μ k : ℂ) * partialSum m hm (radix m n) (a k) x) from
      funext fun k ↦ by push_cast; ring, tsum_mul_left, hrec n x]; rfl
private lemma hardyZero_smul_dist {c : ℝ} (hc : 0 ≤ c) (u v : HardyZero m hm p hp hp1) :
    dist (smulHZ c u) (smulHZ c v) = c ^ p * dist u v := by
  have hed : edistHZ m hm p (smulHZ c u).f (smulHZ c v).f =
      ENNReal.ofReal (c ^ p) * edistHZ m hm p u.f v.f := by
    have hpt : ∀ x, martingaleMaximal (fun n y ↦ (smulHZ c u).f n y - (smulHZ c v).f n y) x ^ p =
        ENNReal.ofReal (c ^ p) * martingaleMaximal (fun n y ↦ u.f n y - v.f n y) x ^ p := fun x ↦ by
      simp only [smulHZ, martingaleMaximal_def, ← mul_sub, eNorm_mul, ← ENNReal.mul_iSup]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hc, ENNReal.ofReal_rpow_of_nonneg hc hp.le]
    simp only [edistHZ, hpt]
    exact lintegral_const_mul _
      ((measurable_martingaleMaximal hm (u.mem.2.1.sub v.mem.2.1)).pow_const p)
  exact (congrArg ENNReal.toReal hed).trans
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc p)]; rfl)
private lemma exists_ball_subset_closure_atomicBallReal (hbdd : IsBounded m) :
    ∃ (N₀ : ℕ) (r : ℝ), 0 < r ∧ ∀ g : HardyZero m hm p hp hp1, dist g zeroHZ < r →
      g ∈ closure (atomicBallReal (2 * (N₀ : ℝ≥0∞))) := by
  have : CompleteSpace (HardyZero m hm p hp hp1) := completeSpace_hardyZero
  have : Nonempty (HardyZero m hm p hp hp1) := ⟨zeroHZ⟩
  let B : ℕ → Set (HardyZero m hm p hp hp1) := fun N ↦ atomicBallReal (N : ℝ≥0∞)
  obtain ⟨N₀, f₀, hf₀_int⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure)
    (Set.eq_univ_of_forall fun f ↦ by
      obtain ⟨a, μ, _, _, ha, _, _, htsum_lt, hrec⟩ :=
        exists_meanZeroAtomicDecomp_of_fzero hm hbdd hp f.mem f.zero_init
      let N : ℕ := Nat.ceil (∑' k, ‖(μ k : ℂ)‖ₑ ^ p).toReal
      refine Set.mem_iUnion.2 ⟨N, subset_closure ⟨μ, a, ha, (ENNReal.ofReal_toReal htsum_lt.ne ▸
        (ENNReal.ofReal_le_ofReal (Nat.le_ceil _)).trans_eq (ENNReal.ofReal_natCast N)), hrec⟩⟩ :
      (⋃ N : ℕ, closure (B N)) = Set.univ)
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hf₀_int)
  have hball_cl : Metric.ball f₀ r ⊆ closure (B N₀) := hball.trans interior_subset
  refine ⟨N₀, r, hr_pos, fun g hg ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨v₁, hv₁B, hv₁d⟩ := Metric.mem_closure_iff.1 (hball_cl (by simpa only [Metric.mem_ball,
    dist, distHZ, edistHZ, subHZ, negHZ, zeroHZ, sub_neg_eq_add, add_sub_cancel_left,
    Pi.zero_apply, sub_zero] using hg : subHZ f₀ (negHZ g) ∈ Metric.ball f₀ r))
    (ε / 2) (half_pos hε)
  obtain ⟨v₂, hv₂B, hv₂d⟩ :=
    Metric.mem_closure_iff.1 (hball_cl (Metric.mem_ball_self hr_pos)) (ε / 2) (half_pos hε)
  refine ⟨subHZ v₁ v₂, two_mul (N₀ : ℝ≥0∞) ▸ subHZ_mem_atomicBallReal
    (ENNReal.natCast_lt_top N₀) (ENNReal.natCast_lt_top N₀) hv₁B hv₂B, ?_⟩
  have heq : edistHZ m hm p (subHZ (subHZ f₀ (negHZ g)) f₀).f (subHZ v₁ v₂).f =
      edistHZ m hm p (subHZ (subHZ f₀ (negHZ g)) v₁).f (subHZ f₀ v₂).f := lintegral_congr
    fun x ↦ congrArg (· ^ p) (iSup_congr fun n ↦ congrArg eNorm (by dsimp only [subHZ]; ring))
  have htri := dist_triangle (subHZ (subHZ f₀ (negHZ g)) v₁) zeroHZ (subHZ f₀ v₂)
  rw [dist_comm zeroHZ, dist_subHZ_zero, dist_subHZ_zero] at htri
  rw [show g = subHZ (subHZ f₀ (negHZ g)) f₀ from hardyZero_ext (funext fun _ ↦ funext fun _ ↦ by
    simp only [subHZ, negHZ, sub_neg_eq_add, add_sub_cancel_left]), show dist (subHZ (subHZ f₀
    (negHZ g)) f₀) (subHZ v₁ v₂) = dist (subHZ (subHZ f₀ (negHZ g)) v₁) (subHZ f₀ v₂) from
    congrArg ENNReal.toReal heq]
  simpa only [add_halves] using htri.trans_lt (add_lt_add hv₁d hv₂d)
private lemma exists_meanZeroAtomicDecomp_of_dist_lt {N₀ : ℕ} {r : ℝ} (hr_pos : 0 < r)
    (hball0_cl : ∀ g : HardyZero m hm p hp hp1, dist g zeroHZ < r →
      g ∈ closure (atomicBallReal (2 * (N₀ : ℝ≥0∞))))
    {g : HardyZero m hm p hp hp1} (hg : dist g zeroHZ < r) :
    ∃ (μ : ℕ → ℝ) (a : ℕ → Group m → ℂ), (∀ k, IsMeanZeroPAtom m hm p (a k)) ∧
      (∑' k, ‖(μ k : ℂ)‖ₑ ^ p ≤ 4 * (N₀ : ℝ≥0∞)) ∧
      ∀ n x, ∑' k, (μ k : ℂ) * partialSum m hm (radix m n) (a k) x = g.f n x := by
  let α : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  have hex_step : ∀ (j : ℕ) (w : HardyZero m hm p hp hp1), dist w zeroHZ < r * (1 / 2 : ℝ) ^ j →
      ∃ h : HardyZero m hm p hp hp1, dist w h < r * (1 / 2 : ℝ) ^ (j + 1) ∧ h ∈ atomicBallReal
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ j) * (2 * (N₀ : ℝ≥0∞))) := fun j w hw ↦ by
      let β : ℝ := (2 : ℝ) ^ (1 / p)
      have hαβ : α * β = 1 := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hw_sc : dist (smulHZ (β ^ j) w) zeroHZ < r := by
        rw [← smulHZ_zero (β ^ j), hardyZero_smul_dist (by positivity) w _, rpow_nat_comm
          (by positivity) p j, rpow_one_div_cancel (by norm_num) hp.ne']
        exact (mul_lt_mul_of_pos_left hw (by positivity)).trans_eq
          (by rw [mul_left_comm, ← mul_pow]; norm_num)
      obtain ⟨u, hu_mem, hu_dist⟩ :=
        Metric.mem_closure_iff.1 (hball0_cl (smulHZ (β ^ j) w) hw_sc) (r / 2) (half_pos hr_pos)
      have hpow_α : (α ^ j) ^ p = (1 / 2 : ℝ) ^ j := by
        rw [rpow_nat_comm (by positivity) p j, rpow_one_div_cancel (by norm_num) hp.ne']
      refine ⟨smulHZ (α ^ j) u, ?_, hpow_α ▸ smulHZ_mem_atomicBallReal (by positivity) hu_mem⟩
      rw [show w = smulHZ (α ^ j) (smulHZ (β ^ j) w) from hardyZero_ext (funext fun _ ↦ funext
        fun _ ↦ by simp only [smulHZ, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, hαβ, one_pow,
        Complex.ofReal_one, one_mul]), hardyZero_smul_dist (by positivity) (smulHZ (β ^ j) w) u,
        hpow_α]
      exact (mul_lt_mul_of_pos_left hu_dist (by positivity)).trans_eq (by rw [pow_succ]; ring)
  let rem_sub : ∀ j : ℕ, {w : HardyZero m hm p hp hp1 // dist w zeroHZ < r * (1 / 2 : ℝ) ^ j} :=
    Nat.rec ⟨g, by simpa using hg⟩ fun j ⟨w, hw⟩ ↦ ⟨subHZ w (Classical.choose (hex_step j w hw)),
      (dist_subHZ_zero w _).trans_lt (Classical.choose_spec (hex_step j w hw)).1⟩
  let h : ℕ → HardyZero m hm p hp hp1 :=
    fun j ↦ Classical.choose (hex_step j (rem_sub j).1 (rem_sub j).2)
  choose μ_seq a_seq ha_seq hμ_seq hrec_seq using
    fun j ↦ (Classical.choose_spec (hex_step j (rem_sub j).1 (rem_sub j).2)).2
  let μ : ℕ → ℝ := fun q ↦ μ_seq (Nat.pairEquiv.symm q).1 (Nat.pairEquiv.symm q).2
  let a : ℕ → Group m → ℂ := fun q ↦ a_seq (Nat.pairEquiv.symm q).1 (Nat.pairEquiv.symm q).2
  have htsum_bound : (∑' q, ‖(μ q : ℂ)‖ₑ ^ p) ≤ 4 * (N₀ : ℝ≥0∞) := by
    rw [Equiv.tsum_eq Nat.pairEquiv.symm (fun jk : ℕ × ℕ ↦ ‖(μ_seq jk.1 jk.2 : ℂ)‖ₑ ^ p),
      tsum_prod (f := fun j k ↦ ‖(μ_seq j k : ℂ)‖ₑ ^ p)]
    refine (tsum_le_tsum hμ_seq).trans_eq ?_
    rw [ENNReal.tsum_mul_right, show (∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j)) = 2 by rw [show
      (fun j : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ j)) = fun j ↦ (2⁻¹ : ℝ≥0∞) ^ j from funext fun j
      ↦ by rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat], ENNReal.tsum_geometric_two]]; ring
  refine ⟨μ, a, fun q ↦ ha_seq _ _, htsum_bound, fun n x ↦ ?_⟩
  have htsum_lt : (∑' q, ‖(μ q : ℂ)‖ₑ ^ p) < ⊤ :=
    htsum_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.natCast_lt_top N₀))
  have hterm_sum : Summable fun jk : ℕ × ℕ ↦ (μ_seq jk.1 jk.2 : ℂ) * partialSum m hm (radix m n)
      (a_seq jk.1 jk.2) x := (Equiv.summable_iff Nat.pairEquiv.symm).1
    (summable_atomic_series hm hp hp1 htsum_lt (fun q ↦ (ha_seq _ _).isPAtom) n x)
  rw [(Equiv.tsum_eq Nat.pairEquiv.symm _).trans
    (hterm_sum.tsum_prod.trans (tsum_congr fun j ↦ hrec_seq j n x))]
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.2 hp)
  let M : ℝ := ((radix m n : ℝ≥0∞) ^ (1 / p)).toReal * r ^ (1 / p)
  have hrem_norm : ∀ j, ‖(rem_sub j).1.f n x‖ ≤ M * α ^ j := fun j ↦ by
    have h1 := (hardyZero_diff_pointwise_le (rem_sub j).1 zeroHZ n x).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (rem_sub j).2.le
        (one_div_nonneg.2 hp.le)) ENNReal.toReal_nonneg)
    simp only [zeroHZ, Pi.zero_apply, sub_zero] at h1
    rw [Real.mul_rpow hr_pos.le (by positivity), rpow_nat_comm (by norm_num) (1 / p) j] at h1
    exact h1.trans_eq (by ring)
  have hh_eq : ∀ j, (h j).f n x = (rem_sub j).1.f n x - (rem_sub (j + 1)).1.f n x :=
    fun j ↦ (sub_sub_cancel ((rem_sub j).1.f n x) ((h j).f n x)).symm
  have hh_sum : Summable fun j ↦ (h j).f n x := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hα_pos.le hα_lt).mul_left (2 * M)) fun j ↦ hh_eq j ▸
      (norm_sub_le _ _).trans ((add_le_add (hrem_norm j) ((hrem_norm (j + 1)).trans
        (mul_le_mul_of_nonneg_left (pow_succ α j ▸ mul_le_of_le_one_right (by positivity)
          hα_lt.le) (by positivity)))).trans_eq (by ring))
  have hpartial : ∀ J, (∑ j ∈ Finset.range J, (h j).f n x) = g.f n x - (rem_sub J).1.f n x :=
    fun J ↦ by simp_rw [hh_eq]; exact Finset.sum_range_sub' (fun j ↦ (rem_sub j).1.f n x) J
  have hrem_zero : Tendsto (fun J ↦ (rem_sub J).1.f n x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hrem_norm (by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt)))
  exact tendsto_nhds_unique hh_sum.hasSum.tendsto_sum_nat
    (by simp_rw [hpartial]; simpa using tendsto_const_nhds.sub hrem_zero)
private lemma exists_uniform_meanZeroAtomicDecomp_hardyZero (hbdd : IsBounded m) :
    ∃ C₀ : ℝ≥0∞, C₀ < ⊤ ∧ ∀ f : HardyZero m hm p hp hp1,
      ∃ (μ : ℕ → ℝ) (a : ℕ → Group m → ℂ), (∀ k, IsMeanZeroPAtom m hm p (a k)) ∧
        (∑' k, ‖(μ k : ℂ)‖ₑ ^ p ≤ C₀ * ∫⁻ x, martingaleMaximal f.f x ^ p ∂haarMeasure m hm) ∧
        ∀ n x, ∑' k, (μ k : ℂ) * partialSum m hm (radix m n) (a k) x = f.f n x := by
  obtain ⟨N₀, r, hr_pos, hball0_cl⟩ := exists_ball_subset_closure_atomicBallReal (p := p) hbdd
  refine ⟨ENNReal.ofReal (8 * (N₀ : ℝ) / r), ENNReal.ofReal_lt_top, fun f ↦ ?_⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := f) (y := zeroHZ)) with hd0 | hd_pos
  · exact ⟨0, 0, fun _ ↦ IsMeanZeroPAtom.zero m hm hp, by simp [ENNReal.zero_rpow_of_pos hp],
      fun n x ↦ by simp [eq_of_dist_eq_zero hd0.symm, zeroHZ]⟩
  · let c : ℝ := ((r / 2) / dist f zeroHZ) ^ (1 / p)
    have hc_pos : 0 < c := by positivity
    have hc_pow : c ^ p = (r / 2) / dist f zeroHZ := rpow_one_div_cancel (by positivity) hp.ne'
    have hg_dist : dist (smulHZ c f) zeroHZ < r := by
      rw [← smulHZ_zero c, hardyZero_smul_dist hc_pos.le f _, hc_pow, div_mul_cancel₀ _ hd_pos.ne']
      exact half_lt_self hr_pos
    obtain ⟨μ', a, ha, hμ', hrec'⟩ :=
      exists_meanZeroAtomicDecomp_of_dist_lt hr_pos hball0_cl hg_dist
    refine ⟨fun k ↦ c⁻¹ * μ' k, a, ha, ?_, fun n x ↦ ?_⟩
    · have hc_inv_en : ENNReal.ofReal (|c⁻¹| ^ p) = ENNReal.ofReal (2 / r) *
          ∫⁻ x, martingaleMaximal f.f x ^ p ∂haarMeasure m hm := by
        rw [abs_of_pos (inv_pos.2 hc_pos), Real.inv_rpow hc_pos.le, hc_pow, inv_div,
          show dist f zeroHZ / (r / 2) = (2 / r) * dist f zeroHZ by ring, ENNReal.ofReal_mul
          (by positivity)]
        congr 1; simpa [dist, distHZ, edistHZ, zeroHZ] using
          ENNReal.ofReal_toReal (edistHZ_ne_top f zeroHZ)
      have h8 : ENNReal.ofReal (2 / r) * (4 * (N₀ : ℝ≥0∞)) = ENNReal.ofReal (8 * (N₀ : ℝ) / r) := by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_natCast N₀,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      rw [tsum_enorm_real_mul_rpow hp.le c⁻¹ μ', hc_inv_en]
      exact (mul_le_mul_of_nonneg_left hμ' bot_le).trans_eq (by rw [mul_right_comm, h8])
    · rw [show (fun k ↦ ((c⁻¹ * μ' k : ℝ) : ℂ) * partialSum m hm (radix m n) (a k) x) =
        fun k ↦ (c : ℂ)⁻¹ * ((μ' k : ℂ) * partialSum m hm (radix m n) (a k) x) from
        funext fun k ↦ by push_cast; ring, tsum_mul_left, hrec' n x]
      exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hc_pos.ne') (f.f n x)
end HardyZeroBaire
end HardyZeroAux

/-! ### Section 4: Uniform atomic decomposition for general martingales in $H_p(G_m)$ -/

private theorem exists_uniform_atomicDecomp_aux {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f →
      ∃ (μ : ℕ → ℂ) (a : ℕ → Group m → ℂ),
        ((f 0 0).im = 0 → ∀ k, (μ k).im = 0) ∧ (∀ k, IsPAtom m hm p (a k)) ∧
        (∑' k, ‖μ k‖ₑ ^ p < ⊤) ∧
        (∀ n x, ∑' k, μ k * partialSum m hm (radix m n) (a k) x = f n x) ∧
        (∑' k, ‖μ k‖ₑ ^ p) ^ (1 / p) ≤ C * eMartingaleHardyNorm m hm p f := by
  obtain ⟨C₀, hC₀_lt, hHZ⟩ := exists_uniform_meanZeroAtomicDecomp_hardyZero
    (m := m) (hm := hm) (p := p) (hp := hp) (hp1 := hp1) hbdd
  let C : ℝ≥0∞ := (1 + C₀ * (2 : ℝ≥0∞) ^ p) ^ (1 / p)
  have h1C₀_lt : 1 + C₀ * (2 : ℝ≥0∞) ^ p < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
    ENNReal.mul_lt_top hC₀_lt (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofNat_ne_top)⟩
  refine ⟨C, ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp.le) h1C₀_lt.ne, fun f hf ↦ ?_⟩
  rcases hf with ⟨_, hf_mart, hf_lint⟩
  let c₀ : ℂ := f 0 0
  have hf0_const : ∀ x, f 0 x = c₀ := fun x ↦ dependsOn_martingale hm hf_mart 0 (by simp)
  let g_fun : ℕ → Group m → ℂ := fun n x ↦ f n x - c₀
  have hg_max_le : ∀ x, martingaleMaximal g_fun x ≤ 2 * martingaleMaximal f x := fun x ↦
    iSup_le fun n ↦ ((by rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add
      (norm_nonneg _) (norm_nonneg _)]; exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _) :
      ‖g_fun n x‖ₑ ≤ ‖f n x‖ₑ + ‖c₀‖ₑ).trans (add_le_add (le_iSup (fun k ↦ ‖f k x‖ₑ) n)
      (hf0_const x ▸ le_iSup (fun k ↦ ‖f k x‖ₑ) 0))).trans_eq (two_mul _).symm
  have hg_lint : ∫⁻ x, martingaleMaximal g_fun x ^ p ∂haarMeasure m hm ≤
      (2 : ℝ≥0∞) ^ p * ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm :=
    (lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow (hg_max_le x) hp.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg 2 (martingaleMaximal f x) hp.le)).trans_eq
      (lintegral_const_mul _ ((measurable_martingaleMaximal hm hf_mart).pow_const p))
  obtain ⟨μ', a', ha', hbound', hrecon'⟩ := hHZ ⟨g_fun, ⟨hp, hf_mart.sub (martingale_const
    (cylinderFiltration m) (haarMeasure m hm) c₀), hg_lint.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofNat_ne_top) hf_lint)⟩, fun x ↦
    sub_eq_zero.2 (hf0_const x)⟩
  let μ : ℕ → ℂ := fun k ↦ if k = 0 then c₀ else (μ' (k - 1) : ℂ)
  let a : ℕ → Group m → ℂ := fun k ↦ if k = 0 then (fun _ ↦ 1) else a' (k - 1)
  have ha_atom : ∀ k, IsPAtom m hm p (a k) := fun k ↦
    Nat.rec (IsPAtom.const_one m hm hp) (fun k _ ↦ (ha' k).isPAtom) k
  have hc₀_le : ‖c₀‖ₑ ^ p ≤ ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm := (by
    rw [lintegral_const, measure_univ, mul_one] : ‖c₀‖ₑ ^ p = ∫⁻ _, ‖c₀‖ₑ ^ p ∂haarMeasure m hm)
    |>.trans_le (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hf0_const x ▸ le_iSup (fun n ↦
      ‖f n x‖ₑ) 0) hp.le)
  have htsum_split : (∑' k, ‖μ k‖ₑ ^ p) = ‖c₀‖ₑ ^ p + ∑' k, ‖(μ' k : ℂ)‖ₑ ^ p :=
    ennreal_tsum_nat_succ _
  have hupper_pow : (∑' k, ‖μ k‖ₑ ^ p) ≤ (1 + C₀ * (2 : ℝ≥0∞) ^ p) *
      ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm := by
    rw [htsum_split]; exact (add_le_add hc₀_le (hbound'.trans (mul_le_mul_of_nonneg_left hg_lint
      bot_le))).trans_eq (by rw [add_mul, one_mul, mul_assoc])
  have htsum_lt : ∑' k, ‖μ k‖ₑ ^ p < ⊤ := hupper_pow.trans_lt (ENNReal.mul_lt_top h1C₀_lt hf_lint)
  refine ⟨μ, a, fun him k ↦ by cases k with | zero => exact him | succ k => simp [μ],
    ha_atom, htsum_lt, fun n x ↦ ?_, ?_⟩
  · rw [(summable_atomic_series hm hp hp1 htsum_lt ha_atom n x).tsum_eq_zero_add]
    simp only [μ, a, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
      partialSum_radix_const_one m hm n x, mul_one, hrecon' n x, g_fun]; exact add_sub_cancel c₀ _
  · rw [eMartingaleHardyNorm_def]; exact (ENNReal.rpow_le_rpow hupper_pow
      (one_div_nonneg.2 hp.le)).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp.le))

/-! ### Section 5: Main Theorems (Weisz's Proposition 1) -/

/-- Weisz's atomic characterization of `H_p(G_m)` (`0 < p ≤ 1`) on bounded Vilenkin groups
(`G.Tuttberidze.tex:246-257`, Proposition 1 `\label{prop1}`) with uniform `C < ⊤`. -/
theorem proposition1_weisz {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∀ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ↔
      ∃ (μ : ℕ → ℂ) (a : ℕ → Group m → ℂ), (∀ k, IsPAtom m hm p (a k)) ∧
        (∑' k, ‖μ k‖ₑ ^ p < ⊤) ∧
        ∀ n x, ∑' k, μ k * partialSum m hm (radix m n) (a k) x = f n x) ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f →
      (∀ (μ : ℕ → ℂ) (a : ℕ → Group m → ℂ), (∀ k, IsPAtom m hm p (a k)) →
        (∑' k, ‖μ k‖ₑ ^ p < ⊤) →
        (∀ n x, ∑' k, μ k * partialSum m hm (radix m n) (a k) x = f n x) →
        eMartingaleHardyNorm m hm p f ≤ (∑' k, ‖μ k‖ₑ ^ p) ^ (1 / p)) ∧
      ∃ (μ : ℕ → ℂ) (a : ℕ → Group m → ℂ), (∀ k, IsPAtom m hm p (a k)) ∧
        (∑' k, ‖μ k‖ₑ ^ p < ⊤) ∧
        (∀ n x, ∑' k, μ k * partialSum m hm (radix m n) (a k) x = f n x) ∧
        (∑' k, ‖μ k‖ₑ ^ p) ^ (1 / p) ≤ C * eMartingaleHardyNorm m hm p f) := by
  refine ⟨memMartingaleHardy_iff_atomic hm hbdd hp hp1, ?_⟩
  obtain ⟨C, hC_lt, hdecomp⟩ := exists_uniform_atomicDecomp_aux hm hbdd hp hp1
  refine ⟨C, hC_lt, fun f hf ↦ ⟨fun μ a ha hμ hrecon ↦ (eMartingaleHardyNorm_def m hm p f).symm ▸
    ENNReal.rpow_le_rpow ((show martingaleMaximal f = martingaleMaximal (fun n x ↦ ∑' k, μ k *
      partialSum m hm (radix m n) (a k) x) from funext fun x ↦ iSup_congr fun n ↦ congrArg
      eNorm (hrecon n x).symm) ▸ (memMartingaleHardy_of_atomic hm hp hp1 ha hμ).2)
    (one_div_nonneg.2 hp.le), let ⟨μ, a, _, ha, hμ, hrecon, hupper⟩ := hdecomp f hf;
    ⟨μ, a, ha, hμ, hrecon, hupper⟩⟩⟩

/-- Real-coefficient version of Weisz's atomic characterization of `H_p(G_m)` (`0 < p ≤ 1`)
for `(f 0 0).im = 0` (`G.Tuttberidze.tex:246-257`, Proposition 1 `\label{prop1}`). -/
theorem proposition1_weisz_real {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∀ f : ℕ → Group m → ℂ, (f 0 0).im = 0 →
      (MemMartingaleHardy m hm p f ↔
        ∃ (μ : ℕ → ℝ) (a : ℕ → Group m → ℂ), (∀ k, IsPAtom m hm p (a k)) ∧
          (∑' k, ‖(μ k : ℂ)‖ₑ ^ p < ⊤) ∧
          ∀ n x, ∑' k, (μ k : ℂ) * partialSum m hm (radix m n) (a k) x = f n x)) ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℕ → Group m → ℂ, (f 0 0).im = 0 → MemMartingaleHardy m hm p f →
      ∃ (μ : ℕ → ℝ) (a : ℕ → Group m → ℂ), (∀ k, IsPAtom m hm p (a k)) ∧
        (∑' k, ‖(μ k : ℂ)‖ₑ ^ p < ⊤) ∧
        (∀ n x, ∑' k, (μ k : ℂ) * partialSum m hm (radix m n) (a k) x = f n x) ∧
        (∑' k, ‖(μ k : ℂ)‖ₑ ^ p) ^ (1 / p) ≤ C * eMartingaleHardyNorm m hm p f) := by
  obtain ⟨C, hC_lt, hdecomp⟩ := exists_uniform_atomicDecomp_aux hm hbdd hp hp1
  have hreal_mem : ∀ f : ℕ → Group m → ℂ, (f 0 0).im = 0 → MemMartingaleHardy m hm p f →
      ∃ (μ : ℕ → ℝ) (a : ℕ → Group m → ℂ), (∀ k, IsPAtom m hm p (a k)) ∧ (∑' k, ‖(μ k : ℂ)‖ₑ ^ p
        < ⊤) ∧ (∀ n x, ∑' k, (μ k : ℂ) * partialSum m hm (radix m n) (a k) x = f n x) ∧
        (∑' k, ‖(μ k : ℂ)‖ₑ ^ p) ^ (1 / p) ≤ C * eMartingaleHardyNorm m hm p f := fun f him hf ↦ by
    obtain ⟨μ, a, him_k, ha, hμ, hrecon, hupper⟩ := hdecomp f hf
    have hcoe : ∀ k, ((μ k).re : ℂ) = μ k := fun k ↦ Complex.ext rfl (him_k him k).symm
    refine ⟨fun k ↦ (μ k).re, a, ha, ?_, ?_, ?_⟩ <;> simp only [hcoe] <;> assumption
  exact ⟨fun f him ↦ ⟨fun hf ↦ let ⟨μ, a, ha, hμ, hrecon, _⟩ := hreal_mem f him hf
      ⟨μ, a, ha, hμ, hrecon⟩, fun ⟨μ, a, ha, hμ, hrecon⟩ ↦ (funext fun n ↦ funext fun x ↦
      hrecon n x) ▸ (memMartingaleHardy_of_atomic hm hp hp1 ha hμ).1⟩, C, hC_lt, hreal_mem⟩

end Papers.arxiv_2509_19321
