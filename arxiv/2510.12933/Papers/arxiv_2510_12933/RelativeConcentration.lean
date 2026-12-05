module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Matthew Kwan, Lisa Sauermann,
   Mehtaab Sawhney, "On random matrices with large corank", arXiv:2510.12933,
   https://arxiv.org/abs/2510.12933. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12933.Defs
public import Papers.arxiv_2510_12933.Compression
public import Papers.arxiv_2510_12933.FourierReduction
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# High-Dimensional Relative Anticoncentration on Subspaces

Formalization of Proposition 2.1 (`prop:relative`) of *On random matrices with large corank*
under standard Lean axioms:

- `fourier_halfCos_integral_le`: Fourier integral comparison
  $\int_{\mathbb{T}^k} \prod_{j=1}^n |\cos(\pi \theta^T w_j)|\,d\theta \le \gamma^k
  \int_{\mathbb{T}^k} \prod_{j=1}^n (1 - 2p + 2p \cos(2\pi \theta^T w_j))\,d\theta$
  via level-set slicing, binomial subset counting, pigeonholing into half-measure boxes, and
  high-dimensional torus doubling (`torus_doubling_of_subset_closed_half_ennreal`).
- `relative_subspace_concentration`: Proposition 2.1 (`prop:relative`), showing that there exist
  constants $\gamma < 1$ and $k_0 \ge 1$ such that for all $p \in (0, 1/32]$, $k \ge k_0$ with
  $k \le n$, and every $(n - k)$-dimensional linear subspace $V \subseteq \mathbb{Q}^n$,
  $\sup_{t \in \mathbb{Q}^n} \mathbf{P}_{X \sim \mu_{1/2}^{\otimes n}}[X + t \in V] \le
  \gamma^k \cdot \mathbf{P}_{Y \sim \mu_p^{\otimes n}}[Y \in V]$.
- `relative_subspace_concentration_gamma_ge_half`: sharpness lower bound $\gamma \ge 1 / 2$
  from the remark following Proposition 2.1 (`draft.tex:223`), witnessed by $V = \{0\}$.
-/

public section

namespace Papers.arxiv_2510_12933

open MeasureTheory Set
open scoped ENNReal Pointwise

section FinsetProdHelpers

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have ha1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hsg := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

private lemma finset_prod_le_prod_of_subset_of_le_one_real {ι : Type*} {s t : Finset ι}
    (hst : s ⊆ t) {f : ι → ℝ} (hf0 : ∀ i ∈ t, 0 ≤ f i) (hf1 : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ hf0 i (hst hi)
  have hd1 : ∏ i ∈ t \ s, f i ≤ 1 := finset_prod_le_one_of_nonneg (t \ s)
    (fun i hi ↦ hf0 i (Finset.mem_sdiff.mp hi).1)
    (fun i hi ↦ hf1 i (Finset.mem_sdiff.mp hi).1)
  nlinarith

end FinsetProdHelpers

section CoordinateBoxes

/-- Half-circle region `{z : UnitAddCircle | (fourier Z z).re ≤ 0}` where `|cos(π Z z)| ≤ 2⁻¹/²`. -/
private def negRealFourierSet (Z : ℤ) : Set UnitAddCircle :=
  {z | (fourier Z z).re ≤ 0}

/-- Complementary half-circle region `{z : UnitAddCircle | 0 ≤ (fourier Z z).re}`. -/
private def posRealFourierSet (Z : ℤ) : Set UnitAddCircle :=
  {z | 0 ≤ (fourier Z z).re}

private lemma isClosed_negRealFourierSet (Z : ℤ) : IsClosed (negRealFourierSet Z) :=
  isClosed_le (Complex.continuous_re.comp (fourier Z).continuous) continuous_const

private lemma isClosed_posRealFourierSet (Z : ℤ) : IsClosed (posRealFourierSet Z) :=
  isClosed_le continuous_const (Complex.continuous_re.comp (fourier Z).continuous)

private lemma fourier_re_eq_cos_of_coe (Z : ℤ) (x : ℝ) :
    (fourier Z (x : UnitAddCircle)).re = Real.cos (2 * Real.pi * (Z : ℝ) * x) := by
  simp only [fourier_coe_apply]
  have harg : (2 * ↑Real.pi * Complex.I * ↑Z * ↑x / ↑(1 : ℝ)) =
      ↑(2 * Real.pi * (Z : ℝ) * x) * Complex.I := by
    push_cast; simp only [div_one]; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma fourier_re_neg_of_add_half_inv {Z : ℤ} (hZ : Z ≠ 0) (z : UnitAddCircle) :
    (fourier Z (z + ((1 / (2 * (Z : ℝ)) : ℝ) : UnitAddCircle))).re = -(fourier Z z).re := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← AddCircle.coe_add, fourier_re_eq_cos_of_coe, fourier_re_eq_cos_of_coe]
  have hZ' : (Z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hZ
  have harg : 2 * Real.pi * (Z : ℝ) * (x + 1 / (2 * (Z : ℝ))) =
      2 * Real.pi * (Z : ℝ) * x + Real.pi := by
    field_simp
  rw [harg, Real.cos_add_pi]

private lemma volume_negRealFourierSet_eq_pos {Z : ℤ} (hZ : Z ≠ 0) :
    volume (negRealFourierSet Z) = volume (posRealFourierSet Z) := by
  let δ : UnitAddCircle := ((1 / (2 * (Z : ℝ)) : ℝ) : UnitAddCircle)
  have hmp : MeasurePreserving (fun z : UnitAddCircle ↦ z + δ) volume volume :=
    measurePreserving_add_right volume δ
  have hpre : (fun z : UnitAddCircle ↦ z + δ) ⁻¹' posRealFourierSet Z = negRealFourierSet Z := by
    ext z
    simp only [mem_preimage, posRealFourierSet, negRealFourierSet, mem_ofPred_eq]
    rw [fourier_re_neg_of_add_half_inv hZ]
    constructor <;> intro h <;> linarith
  rw [← hpre, hmp.measure_preimage (isClosed_posRealFourierSet Z).measurableSet.nullMeasurableSet]

private lemma volume_fourier_re_eq_zero {Z : ℤ} (hZ : Z ≠ 0) :
    volume {z : UnitAddCircle | (fourier Z z).re = 0} = 0 := by
  let K : Finset ℤ := Finset.Icc (-((4 * Z.natAbs + 1 : ℕ) : ℤ)) ((4 * Z.natAbs + 1 : ℕ) : ℤ)
  let pts : Finset UnitAddCircle := K.image fun k : ℤ ↦
    (((2 * (k : ℝ) + 1) / (4 * (Z : ℝ)) : ℝ) : UnitAddCircle)
  have hsub : {z : UnitAddCircle | (fourier Z z).re = 0} ⊆ (pts : Set UnitAddCircle) := by
    intro z hz
    set x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
    have hx0 : 0 ≤ x := (AddCircle.equivIco (1 : ℝ) 0 z).2.1
    have hx1 : x < 1 := by simpa [x] using (AddCircle.equivIco (1 : ℝ) 0 z).2.2
    have hz_coe : ((x : ℝ) : UnitAddCircle) = z := AddCircle.coe_equivIco
    rw [← hz_coe] at hz
    simp only [mem_ofPred_eq, fourier_re_eq_cos_of_coe, Real.cos_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    have hZ' : (Z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hZ
    have h4Z : 4 * (Z : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hZ'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hx_eq : x = (2 * (k : ℝ) + 1) / (4 * (Z : ℝ)) := by
      have h1 : (2 * (Z : ℝ) * x) * Real.pi = ((2 * (k : ℝ) + 1) / 2) * Real.pi := by linarith
      have h2 : 2 * (Z : ℝ) * x = (2 * (k : ℝ) + 1) / 2 := mul_right_cancel₀ hpi h1
      rw [eq_div_iff h4Z]
      linarith
    have hk_bound : k ∈ K := by
      rw [Finset.mem_Icc]
      have hZ_abs : |(Z : ℝ)| = (Z.natAbs : ℝ) := by
        rcases Int.natAbs_eq Z with h | h
        · have h' : (Z : ℝ) = (Z.natAbs : ℝ) := by
            simpa using congrArg (Int.cast : ℤ → ℝ) h
          rw [h', abs_of_nonneg (Nat.cast_nonneg _)]
        · have h' : (Z : ℝ) = -(Z.natAbs : ℝ) := by
            simpa using congrArg (Int.cast : ℤ → ℝ) h
          rw [h', abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      have habs : |(2 * (k : ℝ) + 1)| ≤ 4 * (Z.natAbs : ℝ) := by
        have hmul : 2 * (k : ℝ) + 1 = 4 * (Z : ℝ) * x := by
          rw [hx_eq]; field_simp
        rw [hmul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_nonneg hx0, hZ_abs]
        have hz_nn : (0 : ℝ) ≤ (Z.natAbs : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hz_nn : (0 : ℝ) ≤ (Z.natAbs : ℝ) := Nat.cast_nonneg _
      rw [abs_le] at habs
      have hlo : (-((4 * Z.natAbs + 1 : ℕ) : ℤ)) ≤ k := by
        apply (Int.cast_le (R := ℝ)).mp
        push_cast
        linarith
      have hhi : k ≤ ((4 * Z.natAbs + 1 : ℕ) : ℤ) := by
        apply (Int.cast_le (R := ℝ)).mp
        push_cast
        linarith
      exact ⟨hlo, hhi⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨k, hk_bound, ?_⟩
    rw [← hx_eq, hz_coe]
  refine measure_mono_null hsub ?_
  have hunion : (pts : Set UnitAddCircle) = ⋃ z ∈ pts, ({z} : Set UnitAddCircle) := by
    ext y; simp
  rw [hunion]
  refine le_antisymm ?_ bot_le
  refine (measure_biUnion_finset_le (μ := volume) pts
    (fun z ↦ ({z} : Set UnitAddCircle))).trans_eq ?_
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
  simp

private lemma volumeReal_negRealFourierSet_le_half {Z : ℤ} (hZ : Z ≠ 0) :
    volume.real (negRealFourierSet Z) ≤ 1 / 2 := by
  have hunion : negRealFourierSet Z ∪ posRealFourierSet Z = Set.univ := by
    ext z; simp only [mem_union, negRealFourierSet, posRealFourierSet, mem_ofPred_eq, mem_univ,
      iff_true]; exact le_total _ _
  have hinter : negRealFourierSet Z ∩ posRealFourierSet Z =
      {z : UnitAddCircle | (fourier Z z).re = 0} := by
    ext z
    simp only [mem_inter_iff, negRealFourierSet, posRealFourierSet, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
  have hsum := measure_union_add_inter (μ := volume) (negRealFourierSet Z)
    (isClosed_posRealFourierSet Z).measurableSet
  rw [hunion, hinter, measure_univ, volume_fourier_re_eq_zero hZ, add_zero,
    ← volume_negRealFourierSet_eq_pos hZ, ← two_mul] at hsum
  have hle : volume (negRealFourierSet Z) ≤ ENNReal.ofReal (1 / 2) := by
    have hhalf :
        (2 : ℝ≥0∞) * volume (negRealFourierSet Z) ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
      rw [← hsum, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hhalf
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [Measure.real_def]
  rwa [ENNReal.toReal_ofReal (by norm_num)] at hreal

private lemma volumeReal_posRealFourierSet_le_half {Z : ℤ} (hZ : Z ≠ 0) :
    volume.real (posRealFourierSet Z) ≤ 1 / 2 := by
  rw [Measure.real_def, ← volume_negRealFourierSet_eq_pos hZ, ← Measure.real_def]
  exact volumeReal_negRealFourierSet_le_half hZ

private lemma abs_cos_pi_mul_unitCoord_sq (Z : ℤ) (z : UnitAddCircle) :
    |Real.cos (Real.pi * (Z : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 z : ℝ))| ^ 2 =
      (1 + (fourier Z z).re) / 2 := by
  have hcoe : (((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) : UnitAddCircle)) = z :=
    AddCircle.coe_equivIco
  conv_rhs => rw [← hcoe, fourier_re_eq_cos_of_coe]
  set α : ℝ := Real.pi * (Z : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have h2 : 2 * Real.pi * (Z : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) = 2 * α := by
    dsimp [α]; ring
  rw [h2, Real.cos_two_mul, sq_abs]
  ring

private lemma abs_cos_pi_mul_unitCoord_sq_le_half_of_mem_neg {Z : ℤ} {z : UnitAddCircle}
    (hz : z ∈ negRealFourierSet Z) :
    |Real.cos (Real.pi * (Z : ℝ) *
      (AddCircle.equivIco (1 : ℝ) 0 z : ℝ))| ^ 2 ≤ 1 / 2 := by
  rw [abs_cos_pi_mul_unitCoord_sq]
  have hre : (fourier Z z).re ≤ 0 := hz
  linarith

/-- Coordinate box $B_I \subseteq \mathbb{T}^k$ of points $\theta$ with
$\theta_i \in E_{\mathrm{neg}}$ for $i \in I$ and $\theta_i \in E_{\mathrm{pos}}$ for $i \notin I$.
-/
private def coordBox {k : ℕ} (Z : ℤ) (I : Finset (Fin k)) : Set (UnitAddTorus (Fin k)) :=
  Set.univ.pi fun i ↦ if i ∈ I then negRealFourierSet Z else posRealFourierSet Z

private lemma isClosed_coordBox {k : ℕ} (Z : ℤ) (I : Finset (Fin k)) :
    IsClosed (coordBox Z I) := by
  refine isClosed_set_pi fun i _ ↦ ?_
  split_ifs
  · exact isClosed_negRealFourierSet Z
  · exact isClosed_posRealFourierSet Z

private lemma volumeReal_coordBox_factor_le_half {k : ℕ} {Z : ℤ} (hZ : Z ≠ 0)
    (I : Finset (Fin k)) (i : Fin k) :
    volume.real (if i ∈ I then negRealFourierSet Z else posRealFourierSet Z) ≤ 1 / 2 := by
  split_ifs
  · exact volumeReal_negRealFourierSet_le_half hZ
  · exact volumeReal_posRealFourierSet_le_half hZ

private lemma card_powerset_card_le (k : ℕ) :
    (((Finset.univ : Finset (Fin k)).powerset.filter fun I ↦ I.card ≤ k / 8).card : ℝ) ≤
      (3 / 2 : ℝ) ^ k := by
  let F := (Finset.univ : Finset (Fin k)).powerset.filter fun I ↦ I.card ≤ k / 8
  have hterm : ∀ I ∈ F, ((1 / 7 : ℝ) ^ (k / 8)) ≤ (1 / 7 : ℝ) ^ I.card := fun I hI ↦ by
    have hcard : I.card ≤ k / 8 := (Finset.mem_filter.mp hI).2
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  have hsum1 : (F.card : ℝ) * (1 / 7 : ℝ) ^ (k / 8) ≤
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset, (1 / 7 : ℝ) ^ I.card := by
    calc (F.card : ℝ) * (1 / 7 : ℝ) ^ (k / 8)
        = ∑ _I ∈ F, (1 / 7 : ℝ) ^ (k / 8) := by simp
      _ ≤ ∑ I ∈ F, (1 / 7 : ℝ) ^ I.card := Finset.sum_le_sum hterm
      _ ≤ ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset, (1 / 7 : ℝ) ^ I.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  have hbinom : (∑ I ∈ (Finset.univ : Finset (Fin k)).powerset, (1 / 7 : ℝ) ^ I.card) =
      (8 / 7 : ℝ) ^ k := by
    have h := (add_pow (1 / 7 : ℝ) (1 : ℝ) k).symm
    have h1 : (1 / 7 : ℝ) + 1 = 8 / 7 := by norm_num
    rw [h1] at h
    simp only [one_pow, mul_one] at h
    rw [← h, ← Finset.sum_fiberwise_of_maps_to
      (g := Finset.card) (t := Finset.range (k + 1))
      (fun I _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ I).trans_eq (Fintype.card_fin k))))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.powersetCard_eq_filter]
    have hcongr : ∑ x ∈ Finset.powersetCard m (Finset.univ : Finset (Fin k)),
        ((7 : ℝ) ^ x.card)⁻¹ =
        ∑ _x ∈ Finset.powersetCard m (Finset.univ : Finset (Fin k)), ((7 : ℝ) ^ m)⁻¹ :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_powersetCard.mp hx).2]
    simpa [mul_comm] using hcongr
  rw [hbinom] at hsum1
  have hF_le : (F.card : ℝ) ≤ (7 : ℝ) ^ (k / 8) * (8 / 7 : ℝ) ^ k := by
    have hmul := mul_le_mul_of_nonneg_right hsum1 (by positivity : 0 ≤ (7 : ℝ) ^ (k / 8))
    have hcancel : (1 / 7 : ℝ) ^ (k / 8) * (7 : ℝ) ^ (k / 8) = 1 := by
      rw [← mul_pow]; norm_num
    linarith [show (F.card : ℝ) * (1 / 7 : ℝ) ^ (k / 8) * (7 : ℝ) ^ (k / 8) = (F.card : ℝ) by
      rw [mul_assoc, hcancel, mul_one]]
  have hpow8 : (F.card : ℝ) ^ 8 ≤ ((3 / 2 : ℝ) ^ k) ^ 8 := by
    have h1 : ((7 : ℝ) ^ (k / 8) * (8 / 7 : ℝ) ^ k) ^ 8 ≤ ((3 / 2 : ℝ) ^ 8) ^ k := by
      rw [mul_pow]
      have h7 : (7 : ℝ) ^ (k / 8 * 8) ≤ (7 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self k 8)
      calc ((7 : ℝ) ^ (k / 8)) ^ 8 * ((8 / 7 : ℝ) ^ k) ^ 8
          = (7 : ℝ) ^ (k / 8 * 8) * ((8 / 7 : ℝ) ^ 8) ^ k := by
              rw [← pow_mul,
                show ((8 / 7 : ℝ) ^ k) ^ 8 = ((8 / 7 : ℝ) ^ 8) ^ k by
                  rw [← pow_mul, mul_comm, pow_mul]]
        _ ≤ (7 : ℝ) ^ k * ((8 / 7 : ℝ) ^ 8) ^ k :=
              mul_le_mul_of_nonneg_right h7 (by positivity)
        _ = (7 * (8 / 7 : ℝ) ^ 8) ^ k := (mul_pow _ _ _).symm
        _ ≤ ((3 / 2 : ℝ) ^ 8) ^ k := by
              gcongr
              norm_num
    calc (F.card : ℝ) ^ 8
        ≤ ((7 : ℝ) ^ (k / 8) * (8 / 7 : ℝ) ^ k) ^ 8 := pow_le_pow_left₀ (by positivity) hF_le 8
      _ ≤ ((3 / 2 : ℝ) ^ 8) ^ k := h1
      _ = ((3 / 2 : ℝ) ^ k) ^ 8 := by rw [← pow_mul, mul_comm 8 k, pow_mul]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hpow8

end CoordinateBoxes

section FourierComparison

/-- Pointwise half-angle cosine product `∏ j, |cos(π θ^T w_j)|` on `UnitAddTorus (Fin k)`. -/
private noncomputable def prodHalfCos {k n : ℕ} (w : Fin n → Fin k → ℤ)
    (θ : UnitAddTorus (Fin k)) : ℝ :=
  ∏ j : Fin n, torusHalfCosAbs (w j) θ

/-- Pointwise lazy Rademacher Fourier product `∏ j, (1 - 2p + 2p cos(2π θ^T w_j))` on
`UnitAddTorus (Fin k)`. -/
private noncomputable def prodLazyFourier {k n : ℕ} (p : ℝ) (w : Fin n → Fin k → ℤ)
    (θ : UnitAddTorus (Fin k)) : ℝ :=
  ∏ j : Fin n, (1 - 2 * p + 2 * p * (UnitAddTorus.mFourier (w j) θ).re)

private lemma mFourier_re_abs_le_one {k : ℕ} (w : Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    |(UnitAddTorus.mFourier w θ).re| ≤ 1 := by
  have hnorm : ‖UnitAddTorus.mFourier w θ‖ = 1 := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
      Circle.norm_coe, Finset.prod_const_one]
  exact (Complex.abs_re_le_norm (UnitAddTorus.mFourier w θ)).trans_eq hnorm

private lemma torusHalfCosAbs_nonneg {k : ℕ} (w : Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    0 ≤ torusHalfCosAbs w θ := by
  rw [torusHalfCosAbs_apply]; exact abs_nonneg _

private lemma torusHalfCosAbs_le_one {k : ℕ} (w : Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    torusHalfCosAbs w θ ≤ 1 := by
  rw [torusHalfCosAbs_apply]; exact Real.abs_cos_le_one _

private lemma prodHalfCos_nonneg {k n : ℕ} (w : Fin n → Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    0 ≤ prodHalfCos w θ :=
  Finset.prod_nonneg fun j _ ↦ torusHalfCosAbs_nonneg (w j) θ

private lemma prodHalfCos_le_one {k n : ℕ} (w : Fin n → Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    prodHalfCos w θ ≤ 1 :=
  finset_prod_le_one_of_nonneg Finset.univ
    (fun j _ ↦ torusHalfCosAbs_nonneg (w j) θ)
    (fun j _ ↦ torusHalfCosAbs_le_one (w j) θ)

private lemma continuous_prodHalfCos {k n : ℕ} (w : Fin n → Fin k → ℤ) :
    Continuous (prodHalfCos w) :=
  continuous_finsetProd Finset.univ fun j _ ↦ continuous_torusHalfCosAbs (w j)

private lemma prodLazyFourier_factor_nonneg {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 4)
    (w : Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    0 ≤ 1 - 2 * p + 2 * p * (UnitAddTorus.mFourier w θ).re := by
  have hre := (abs_le.mp (mFourier_re_abs_le_one w θ)).1
  nlinarith

private lemma prodLazyFourier_factor_le_one {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (w : Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    1 - 2 * p + 2 * p * (UnitAddTorus.mFourier w θ).re ≤ 1 := by
  have hre := (abs_le.mp (mFourier_re_abs_le_one w θ)).2
  nlinarith

private lemma prodLazyFourier_nonneg {k n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 4)
    (w : Fin n → Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    0 ≤ prodLazyFourier p w θ :=
  Finset.prod_nonneg fun j _ ↦ prodLazyFourier_factor_nonneg hp0 hp (w j) θ

private lemma prodLazyFourier_le_one {k n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 4)
    (w : Fin n → Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    prodLazyFourier p w θ ≤ 1 :=
  finset_prod_le_one_of_nonneg Finset.univ
    (fun j _ ↦ prodLazyFourier_factor_nonneg hp0 hp (w j) θ)
    (fun j _ ↦ prodLazyFourier_factor_le_one hp0 (w j) θ)

private lemma continuous_prodLazyFourier {k n : ℕ} (p : ℝ) (w : Fin n → Fin k → ℤ) :
    Continuous (prodLazyFourier p w) :=
  continuous_finsetProd Finset.univ fun j _ ↦ by fun_prop

private lemma sqrt_torusHalfCosAbs_mul_le {k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    (w : Fin k → ℤ) (θ θ' : UnitAddTorus (Fin k)) :
    Real.sqrt (torusHalfCosAbs w θ) * Real.sqrt (torusHalfCosAbs w θ') ≤
      1 - 2 * p + 2 * p * (UnitAddTorus.mFourier w (θ + θ')).re := by
  choose x hx using fun i : Fin k ↦ QuotientAddGroup.mk_surjective (θ i)
  choose y hy using fun i : Fin k ↦ QuotientAddGroup.mk_surjective (θ' i)
  have hθ : θ = fun i ↦ (x i : UnitAddCircle) := funext fun i ↦ (hx i).symm
  have hθ' : θ' = fun i ↦ (y i : UnitAddCircle) := funext fun i ↦ (hy i).symm
  subst hθ hθ'
  have hsum : (fun i : Fin k ↦ (x i : UnitAddCircle)) + (fun i : Fin k ↦ (y i : UnitAddCircle)) =
      fun i ↦ ((x i + y i : ℝ) : UnitAddCircle) := by
    ext i; simp
  rw [hsum, torusHalfCosAbs_mk, torusHalfCosAbs_mk]
  have hm : (UnitAddTorus.mFourier w (fun i ↦ ((x i + y i : ℝ) : UnitAddCircle))).re =
      Real.cos (2 * Real.pi * ∑ i : Fin k, (w i : ℝ) * (x i + y i)) := by
    have h1 : UnitAddTorus.mFourier w (fun i ↦ ((x i + y i : ℝ) : UnitAddCircle)) =
        Complex.exp (↑(2 * Real.pi * ∑ i : Fin k, (w i : ℝ) * (x i + y i)) * Complex.I) := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
      rw [← Complex.exp_sum]; congr 1; push_cast
      rw [mul_assoc, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [div_one]; ring
    rw [h1, Complex.exp_ofReal_mul_I_re]
  rw [hm]
  set φ : ℝ := Real.pi * ∑ i : Fin k, (w i : ℝ) * x i
  set φ' : ℝ := Real.pi * ∑ i : Fin k, (w i : ℝ) * y i
  have harg : 2 * Real.pi * ∑ i : Fin k, (w i : ℝ) * (x i + y i) = 2 * φ + 2 * φ' := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  rw [harg]
  have htrig := abs_cos_mul_abs_cos_le hp0 hp φ φ'
  have hrhs_nn : 0 ≤ 1 - 2 * p + 2 * p * Real.cos (2 * φ + 2 * φ') := by
    have hcos := Real.neg_one_le_cos (2 * φ + 2 * φ')
    nlinarith
  rw [← Real.sqrt_mul (abs_nonneg _), ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt htrig

private lemma sqrt_prodHalfCos_mul_le {k n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    (w : Fin n → Fin k → ℤ) (θ θ' : UnitAddTorus (Fin k)) :
    Real.sqrt (prodHalfCos w θ) * Real.sqrt (prodHalfCos w θ') ≤
      prodLazyFourier p w (θ + θ') := by
  dsimp [prodHalfCos, prodLazyFourier]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj,
      Real.sqrt_mul (torusHalfCosAbs_nonneg _ _), Real.sqrt_mul (torusHalfCosAbs_nonneg _ _)]
    have hlhs :
        (Real.sqrt (torusHalfCosAbs (w j) θ) * Real.sqrt (∏ i ∈ s, torusHalfCosAbs (w i) θ)) *
          (Real.sqrt (torusHalfCosAbs (w j) θ') *
            Real.sqrt (∏ i ∈ s, torusHalfCosAbs (w i) θ')) =
        (Real.sqrt (torusHalfCosAbs (w j) θ) * Real.sqrt (torusHalfCosAbs (w j) θ')) *
          (Real.sqrt (∏ i ∈ s, torusHalfCosAbs (w i) θ) *
            Real.sqrt (∏ i ∈ s, torusHalfCosAbs (w i) θ')) := by ring
    rw [hlhs]
    exact mul_le_mul (sqrt_torusHalfCosAbs_mul_le hp0 hp (w j) θ θ') ih
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (prodLazyFourier_factor_nonneg hp0.le (hp.trans (by norm_num)) (w j) (θ + θ'))

private lemma prodHalfCos_zero {k n : ℕ} (w : Fin n → Fin k → ℤ) :
    prodHalfCos w 0 = 1 := by
  dsimp [prodHalfCos]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have h0 : (0 : UnitAddTorus (Fin k)) = fun _ ↦ ((0 : ℝ) : UnitAddCircle) := by ext; simp
  rw [h0, torusHalfCosAbs_mk]
  simp

private lemma sqrt_prodHalfCos_le_prodLazyFourier {k n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    (w : Fin n → Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    Real.sqrt (prodHalfCos w θ) ≤ prodLazyFourier p w θ := by
  have h := sqrt_prodHalfCos_mul_le hp0 hp w θ 0
  rwa [add_zero, prodHalfCos_zero, Real.sqrt_one, mul_one] at h

private lemma superlevel_prodHalfCos_add_subset {k n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    (w : Fin n → Fin k → ℤ) {η : ℝ} (hη : 0 ≤ η) :
    {θ : UnitAddTorus (Fin k) | η ≤ prodHalfCos w θ} +
      {θ : UnitAddTorus (Fin k) | η ≤ prodHalfCos w θ} ⊆
        {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} := by
  rintro _ ⟨θ, hθ, θ', hθ', rfl⟩
  simp only [mem_ofPred_eq] at hθ hθ' ⊢
  calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη).symm
    _ ≤ Real.sqrt (prodHalfCos w θ) * Real.sqrt (prodHalfCos w θ') :=
        mul_le_mul (Real.sqrt_le_sqrt hθ) (Real.sqrt_le_sqrt hθ') (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ ≤ prodLazyFourier p w (θ + θ') := sqrt_prodHalfCos_mul_le hp0 hp w θ θ'

private lemma superlevel_prodHalfCos_volume_le {k n : ℕ} (hk : k ≤ n) {Z : ℤ} (hZ : 0 < Z)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32) {w : Fin n → Fin k → ℤ}
    (hw_diag : ∀ i j : Fin k, w (Fin.castLE hk j) i = if i = j then Z else 0)
    {η : ℝ} (hη_low : Real.exp (-(k : ℝ) / 32) ≤ η) :
    volume {θ : UnitAddTorus (Fin k) | η ≤ prodHalfCos w θ} ≤
      ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
        volume {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} := by
  classical
  let S : Set (UnitAddTorus (Fin k)) := {θ | η ≤ prodHalfCos w θ}
  have hS_closed : IsClosed S := isClosed_le continuous_const (continuous_prodHalfCos w)
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.exp_pos _) hη_low
  let badIdx (θ : UnitAddTorus (Fin k)) : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ θ i ∈ negRealFourierSet Z
  have hbad_card : ∀ θ ∈ S, (badIdx θ).card ≤ k / 8 := by
    intro θ hθ
    have hdiag_le : prodHalfCos w θ ≤
        ∏ i : Fin k, |Real.cos (Real.pi * (Z : ℝ) *
          (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ))| := by
      let emb : Fin k ↪ Fin n := Fin.castLEEmb hk
      have hsub_univ : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
      have hprod_le : prodHalfCos w θ ≤ ∏ j ∈ Finset.univ.map emb, torusHalfCosAbs (w j) θ :=
        finset_prod_le_prod_of_subset_of_le_one_real hsub_univ
          (fun j _ ↦ torusHalfCosAbs_nonneg (w j) θ)
          (fun j _ ↦ torusHalfCosAbs_le_one (w j) θ)
      rw [Finset.prod_map] at hprod_le
      refine hprod_le.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
      simp only [emb, Fin.castLEEmb_apply, torusHalfCosAbs_apply]
      congr 2
      have hsum_i :
          ∑ r : Fin k, (w (Fin.castLE hk i) r : ℝ) *
            (AddCircle.equivIco (1 : ℝ) 0 (θ r) : ℝ) =
          (Z : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ) := by
        rw [Finset.sum_eq_single i]
        · simp [hw_diag i i]
        · intro r _ hr
          simp [hw_diag r i, hr]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum_i, mul_assoc]
    have hsq_bound :
        (∏ i : Fin k, |Real.cos (Real.pi * (Z : ℝ) *
          (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ))|) ^ 2 ≤
        (1 / 2 : ℝ) ^ (badIdx θ).card := by
      rw [← Finset.prod_pow]
      calc ∏ i : Fin k,
            |Real.cos (Real.pi * (Z : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ))| ^ 2
          ≤ ∏ i : Fin k, (if i ∈ badIdx θ then (1 / 2 : ℝ) else 1) :=
            finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ by
              split_ifs with hi
              · exact abs_cos_pi_mul_unitCoord_sq_le_half_of_mem_neg (Finset.mem_filter.mp hi).2
              · exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
        _ = (1 / 2 : ℝ) ^ (badIdx θ).card := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ badIdx θ)]
            have h1 : (∏ i ∈ Finset.univ.filter (fun i ↦ i ∈ badIdx θ),
                if i ∈ badIdx θ then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) ^ (badIdx θ).card := by
              have hfilt : Finset.univ.filter (fun i ↦ i ∈ badIdx θ) = badIdx θ :=
                Finset.filter_mem_eq_inter.trans (Finset.univ_inter _)
              simp [hfilt]
            have h2 : (∏ i ∈ Finset.univ.filter (fun i ↦ i ∉ badIdx θ),
                if i ∈ badIdx θ then (1 / 2 : ℝ) else 1) = 1 :=
              Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
            rw [h1, h2, mul_one]
    have hexp_half : (1 / 2 : ℝ) ^ (badIdx θ).card ≤ Real.exp (-((badIdx θ).card : ℝ) / 2) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2)]
      calc (1 / 2 : ℝ) ^ (badIdx θ).card
          ≤ (Real.exp (-1 / 2)) ^ (badIdx θ).card := pow_le_pow_left₀ (by norm_num) h1 _
        _ = Real.exp (((badIdx θ).card : ℝ) * (-1 / 2)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((badIdx θ).card : ℝ) / 2) := by ring_nf
    have hlow_sq : Real.exp (-(k : ℝ) / 16) ≤ Real.exp (-((badIdx θ).card : ℝ) / 2) := by
      have hchain : Real.exp (-(k : ℝ) / 32) ≤
          ∏ i : Fin k, |Real.cos (Real.pi * (Z : ℝ) *
            (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ))| :=
        hη_low.trans ((show η ≤ prodHalfCos w θ from hθ).trans hdiag_le)
      have hsq := pow_le_pow_left₀ (Real.exp_nonneg _) hchain 2
      rw [← Real.exp_nat_mul] at hsq
      have harg : (2 : ℕ) * (-(k : ℝ) / 32) = -(k : ℝ) / 16 := by push_cast; ring
      rw [harg] at hsq
      exact hsq.trans (hsq_bound.trans hexp_half)
    have hlin := Real.exp_le_exp.mp hlow_sq
    have hcard_mul : ((badIdx θ).card * 8 : ℕ) ≤ k := by
      have hreal : (((badIdx θ).card * 8 : ℕ) : ℝ) ≤ (k : ℝ) := by
        push_cast; linarith
      exact_mod_cast hreal
    omega
  let F := (Finset.univ : Finset (Fin k)).powerset.filter fun I ↦ I.card ≤ k / 8
  have hS_sub : S ⊆ ⋃ I ∈ F, (S ∩ coordBox Z I) := by
    intro θ hθ
    refine mem_iUnion₂.mpr ⟨badIdx θ, ?_, hθ, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hbad_card θ hθ⟩
    · rw [coordBox, mem_univ_pi]
      intro i
      by_cases hi : i ∈ badIdx θ
      · simp [hi, (Finset.mem_filter.mp hi).2]
      · simp only [hi, ↓reduceIte, posRealFourierSet, mem_ofPred_eq]
        have hnot : ¬(θ i ∈ negRealFourierSet Z) := fun hmem ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
        exact le_of_not_ge hnot
  have hvol_sum : volume S ≤ ∑ I ∈ F, volume (S ∩ coordBox Z I) :=
    (measure_mono hS_sub).trans (measure_biUnion_finset_le F _)
  have hmax_le : ∑ I ∈ F, volume (S ∩ coordBox Z I) ≤
      (F.card : ℝ≥0∞) * volume {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} /
        (2 : ℝ≥0∞) ^ k := by
    have hterm : ∀ I ∈ F,
        volume (S ∩ coordBox Z I) ≤
          volume {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} / (2 : ℝ≥0∞) ^ k := by
      intro I _
      have h2ne : ((2 : ℝ≥0∞) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
      have h2top : ((2 : ℝ≥0∞) ^ k) ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
      rw [ENNReal.le_div_iff_mul_le (Or.inl h2ne) (Or.inl h2top), mul_comm]
      have hdouble := torus_doubling_of_subset_closed_half_ennreal
        (fun i : Fin k ↦ if i ∈ I then negRealFourierSet Z else posRealFourierSet Z)
        (fun i ↦ by
          split_ifs
          · exact isClosed_negRealFourierSet Z
          · exact isClosed_posRealFourierSet Z)
        (fun i ↦ volumeReal_coordBox_factor_le_half hZ.ne' I i)
        (hS_closed.inter (isClosed_coordBox Z I))
        Set.inter_subset_right
      have hadd_sub : (S ∩ coordBox Z I) + (S ∩ coordBox Z I) ⊆
          {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} :=
        (Set.add_subset_add Set.inter_subset_left Set.inter_subset_left).trans
          (superlevel_prodHalfCos_add_subset hp0 hp w hη_pos.le)
      exact hdouble.trans (measure_mono hadd_sub)
    calc ∑ I ∈ F, volume (S ∩ coordBox Z I)
        ≤ ∑ _I ∈ F,
            volume {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} / (2 : ℝ≥0∞) ^ k :=
          Finset.sum_le_sum hterm
      _ = (F.card : ℝ≥0∞) *
            (volume {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} / (2 : ℝ≥0∞) ^ k) := by
          simp
      _ = (F.card : ℝ≥0∞) *
            volume {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} / (2 : ℝ≥0∞) ^ k := by
          simp only [ENNReal.div_eq_inv_mul]; ring
  have hF_enn : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ k) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (card_powerset_card_le k)
  have h2pow : ((2 : ℝ≥0∞) ^ k) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hratio : ENNReal.ofReal ((3 / 2 : ℝ) ^ k) / ENNReal.ofReal ((2 : ℝ) ^ k) =
      ENNReal.ofReal ((3 / 4 : ℝ) ^ k) := by
    rw [← ENNReal.ofReal_div_of_pos (by positivity), ← div_pow]
    norm_num
  calc volume S
      ≤ ∑ I ∈ F, volume (S ∩ coordBox Z I) := hvol_sum
    _ ≤ (F.card : ℝ≥0∞) *
          volume {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} / (2 : ℝ≥0∞) ^ k := hmax_le
    _ = ((F.card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) *
          volume {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} := by
        simp only [ENNReal.div_eq_inv_mul]; ring
    _ ≤ (ENNReal.ofReal ((3 / 2 : ℝ) ^ k) / ENNReal.ofReal ((2 : ℝ) ^ k)) *
          volume {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} := by
        rw [h2pow]
        gcongr
    _ = ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
          volume {θ : UnitAddTorus (Fin k) | η ≤ prodLazyFourier p w θ} := by rw [hratio]

/-- Fourier integral comparison (`eq:to-show-Fourier` in `draft.tex`, line 333). -/
theorem fourier_halfCos_integral_le {k n : ℕ} (hk : k ≤ n) (hk_ge : 200 ≤ k) {Z : ℤ} (hZ : 0 < Z)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32) {w : Fin n → Fin k → ℤ}
    (hw_diag : ∀ i j : Fin k, w (Fin.castLE hk j) i = if i = j then Z else 0) :
    (∫ θ : UnitAddTorus (Fin k), ∏ j : Fin n, torusHalfCosAbs (w j) θ) ≤
      (Real.exp (-1 / 128)) ^ k *
        ∫ θ : UnitAddTorus (Fin k),
          ∏ j : Fin n, (1 - 2 * p + 2 * p * (UnitAddTorus.mFourier (w j) θ).re) := by
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin k))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let f : UnitAddTorus (Fin k) → ℝ := prodHalfCos w
  let g : UnitAddTorus (Fin k) → ℝ := prodLazyFourier p w
  have hf_cont : Continuous f := continuous_prodHalfCos w
  have hg_cont : Continuous g := continuous_prodLazyFourier p w
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let τ : ℝ := Real.exp (-(k : ℝ) / 32)
  have hτ_pos : 0 < τ := Real.exp_pos _
  have hτ_lt_one : τ < 1 := by
    rw [Real.exp_lt_one_iff]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    linarith
  let f₁ : UnitAddTorus (Fin k) → ℝ := fun θ ↦ min (f θ) τ
  let f₂ : UnitAddTorus (Fin k) → ℝ := fun θ ↦ max (f θ - τ) 0
  have hf₁_int : Integrable f₁ := (hf_cont.min continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hf₂_int : Integrable f₂ :=
    ((hf_cont.sub continuous_const).max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf_split : ∫ θ : UnitAddTorus (Fin k), f θ =
      (∫ θ : UnitAddTorus (Fin k), f₁ θ) + ∫ θ : UnitAddTorus (Fin k), f₂ θ := by
    rw [← integral_add hf₁_int hf₂_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp [f₁, f₂]
    rcases le_total (f θ) τ with hle | hge
    · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), add_zero]
    · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge), add_sub_cancel]
  have hint1 :
      ∫ θ : UnitAddTorus (Fin k), f₁ θ ≤ Real.sqrt τ * ∫ θ : UnitAddTorus (Fin k), g θ := by
    rw [← integral_const_mul]
    refine integral_mono hf₁_int (hg_int.const_mul (Real.sqrt τ)) fun θ ↦ ?_
    have hmin_le : f₁ θ ≤ Real.sqrt τ * Real.sqrt (f θ) := by
      dsimp [f₁]
      rcases le_total (f θ) τ with hle | hge
      · rw [min_eq_left hle]
        calc f θ = Real.sqrt (f θ) * Real.sqrt (f θ) :=
              (Real.mul_self_sqrt (prodHalfCos_nonneg w θ)).symm
          _ ≤ Real.sqrt τ * Real.sqrt (f θ) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)
      · rw [min_eq_right hge]
        calc τ = Real.sqrt τ * Real.sqrt τ := (Real.mul_self_sqrt hτ_pos.le).symm
          _ ≤ Real.sqrt τ * Real.sqrt (f θ) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hge) (Real.sqrt_nonneg _)
    exact hmin_le.trans (mul_le_mul_of_nonneg_left
      (sqrt_prodHalfCos_le_prodLazyFourier hp0 hp w θ) (Real.sqrt_nonneg _))
  have hint2 : ∫ θ : UnitAddTorus (Fin k), f₂ θ ≤
      (3 / 4 : ℝ) ^ k * ∫ θ : UnitAddTorus (Fin k), g θ := by
    have hf₂_eq : ∫ θ : UnitAddTorus (Fin k), f₂ θ =
        (∫⁻ θ : UnitAddTorus (Fin k), ENNReal.ofReal (f₂ θ)).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
        hf₂_int.aestronglyMeasurable
    have hg_eq : ∫ θ : UnitAddTorus (Fin k), g θ =
        (∫⁻ θ : UnitAddTorus (Fin k), ENNReal.ofReal (g θ)).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun θ ↦
          prodLazyFourier_nonneg hp0.le (hp.trans (by norm_num)) w θ)
        hg_int.aestronglyMeasurable
    rw [hf₂_eq, hg_eq]
    have hlc_f₂ : ∫⁻ θ : UnitAddTorus (Fin k), ENNReal.ofReal (f₂ θ) =
        ∫⁻ t in Ioi (0 : ℝ), volume {θ : UnitAddTorus (Fin k) | t ≤ f₂ θ} :=
      lintegral_eq_lintegral_meas_le volume
        (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
        hf₂_int.aemeasurable
    have hlc_g : ∫⁻ θ : UnitAddTorus (Fin k), ENNReal.ofReal (g θ) =
        ∫⁻ η in Ioi (0 : ℝ), volume {θ : UnitAddTorus (Fin k) | η ≤ g θ} :=
      lintegral_eq_lintegral_meas_le volume
        (Filter.Eventually.of_forall fun θ ↦
          prodLazyFourier_nonneg hp0.le (hp.trans (by norm_num)) w θ)
        hg_int.aemeasurable
    have hsplit_Ioi : (Ioi (0 : ℝ)) = Ioc (0 : ℝ) (1 - τ) ∪ Ioi (1 - τ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have htail_zero : ∫⁻ t in Ioi (1 - τ), volume {θ : UnitAddTorus (Fin k) | t ≤ f₂ θ} = 0 := by
      have hemp : ∀ t ∈ Ioi (1 - τ), {θ : UnitAddTorus (Fin k) | t ≤ f₂ θ} = ∅ := by
        intro t ht
        ext θ
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, f₂, max_lt_iff]
        have hf1 := prodHalfCos_le_one w θ
        have ht1 : 1 - τ < t := ht
        exact ⟨by linarith, by linarith⟩
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0)
        (fun t ht ↦ by simp [hemp t ht]), lintegral_zero]
    have hlc_f₂_ioc : ∫⁻ θ : UnitAddTorus (Fin k), ENNReal.ofReal (f₂ θ) =
        ∫⁻ t in Ioc (0 : ℝ) (1 - τ), volume {θ : UnitAddTorus (Fin k) | t + τ ≤ f θ} := by
      rw [hlc_f₂, hsplit_Ioi, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl),
        htail_zero, add_zero]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      congr 1
      ext θ
      simp only [mem_ofPred_eq, f₂, le_max_iff]
      have ht0 : 0 < t := ht.1
      constructor
      · rintro (h | h) <;> linarith
      · intro h; exact Or.inl (by linarith)
    have hshift_ioc :
        (∫⁻ t in Ioc (0 : ℝ) (1 - τ), volume {θ : UnitAddTorus (Fin k) | t + τ ≤ g θ}) =
          ∫⁻ η in Ioc τ 1, volume {θ : UnitAddTorus (Fin k) | η ≤ g θ} := by
      have hmp : MeasurePreserving (fun t : ℝ ↦ t + τ) volume volume :=
        measurePreserving_add_right volume τ
      have hpre : (fun t : ℝ ↦ t + τ) ⁻¹' Ioc τ 1 = Ioc (0 : ℝ) (1 - τ) := by
        ext t; simp only [mem_preimage, mem_Ioc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      symm
      rw [← lintegral_indicator measurableSet_Ioc,
        ← hmp.lintegral_comp_emb (measurableEmbedding_addRight τ),
        ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Ioc (0 : ℝ) (1 - τ)
      · have ht' : t + τ ∈ Ioc τ 1 := by
          have : t ∈ (fun s : ℝ ↦ s + τ) ⁻¹' Ioc τ 1 := hpre.symm ▸ ht
          exact this
        rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht]
      · have ht' : t + τ ∉ Ioc τ 1 := fun hmem ↦
          ht (hpre ▸ (show t ∈ (fun s : ℝ ↦ s + τ) ⁻¹' Ioc τ 1 from hmem))
        rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
    have hlc_bound :
        ∫⁻ t in Ioc (0 : ℝ) (1 - τ), volume {θ : UnitAddTorus (Fin k) | t + τ ≤ f θ} ≤
          ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
            ∫⁻ η in Ioi (0 : ℝ), volume {θ : UnitAddTorus (Fin k) | η ≤ g θ} := by
      calc ∫⁻ t in Ioc (0 : ℝ) (1 - τ), volume {θ : UnitAddTorus (Fin k) | t + τ ≤ f θ}
          ≤ ∫⁻ t in Ioc (0 : ℝ) (1 - τ),
              ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
                volume {θ : UnitAddTorus (Fin k) | t + τ ≤ g θ} := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
            exact superlevel_prodHalfCos_volume_le hk hZ hp0 hp hw_diag (by linarith [ht.1])
        _ = ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
              ∫⁻ t in Ioc (0 : ℝ) (1 - τ), volume {θ : UnitAddTorus (Fin k) | t + τ ≤ g θ} :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
              ∫⁻ η in Ioc τ 1, volume {θ : UnitAddTorus (Fin k) | η ≤ g θ} := by rw [hshift_ioc]
        _ ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
              ∫⁻ η in Ioi (0 : ℝ), volume {θ : UnitAddTorus (Fin k) | η ≤ g θ} := by
            gcongr
            exact Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hτ_pos.le)
    have hg_lt_top : ∫⁻ θ : UnitAddTorus (Fin k), ENNReal.ofReal (g θ) < ⊤ := by
      have hle1 : ∫⁻ θ : UnitAddTorus (Fin k), ENNReal.ofReal (g θ) ≤
          ∫⁻ _ : UnitAddTorus (Fin k), (1 : ℝ≥0∞) :=
        lintegral_mono fun θ ↦ ENNReal.ofReal_le_one.mpr
          (prodLazyFourier_le_one hp0.le (hp.trans (by norm_num)) w θ)
      simp only [lintegral_const, measure_univ, mul_one] at hle1
      exact hle1.trans_lt ENNReal.one_lt_top
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_lt_top.ne)
      (hlc_f₂_ioc.trans_le (hlc_bound.trans_eq (by rw [← hlc_g])))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hg_int_nn : 0 ≤ ∫ θ : UnitAddTorus (Fin k), g θ :=
    integral_nonneg fun θ ↦ prodLazyFourier_nonneg hp0.le (hp.trans (by norm_num)) w θ
  have hconst_le : Real.sqrt τ + (3 / 4 : ℝ) ^ k ≤ (Real.exp (-1 / 128)) ^ k := by
    have hk_real : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hsqrt_τ : Real.sqrt τ = (Real.exp (-1 / 64)) ^ k := by
      dsimp [τ]
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_nat_mul]
      congr 1; ring
    have hterm1 : (Real.exp (-1 / 64)) ^ k ≤ (1 / 2 : ℝ) * (Real.exp (-1 / 128)) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have hsplit : (k : ℝ) * (-1 / 64) = (k : ℝ) * (-1 / 128) + (k : ℝ) * (-1 / 128) := by ring
      rw [hsplit, Real.exp_add]
      have hexp_half : Real.exp ((k : ℝ) * (-1 / 128)) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp ((k : ℝ) * (1 / 128)) := by
          linarith [Real.add_one_le_exp ((k : ℝ) * (1 / 128))]
        rw [show (k : ℝ) * (-1 / 128) = -((k : ℝ) * (1 / 128)) by ring, Real.exp_neg]
        have hinv : (Real.exp ((k : ℝ) * (1 / 128)))⁻¹ ≤ (2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) h1
        linarith
      exact mul_le_mul_of_nonneg_right hexp_half (Real.exp_nonneg _)
    have hterm2 : (3 / 4 : ℝ) ^ k ≤ (1 / 2 : ℝ) * (Real.exp (-1 / 128)) ^ k := by
      have hbase : (3 / 4 : ℝ) ≤ (4 / 5 : ℝ) * Real.exp (-1 / 128) := by
        have h1 : (127 / 128 : ℝ) ≤ Real.exp (-1 / 128) := by
          linarith [Real.add_one_le_exp (-1 / 128)]
        linarith
      have hpow4 : (4 / 5 : ℝ) ^ k ≤ 1 / 2 := by
        calc (4 / 5 : ℝ) ^ k ≤ (4 / 5 : ℝ) ^ 200 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge
          _ ≤ 1 / 2 := by norm_num
      calc (3 / 4 : ℝ) ^ k ≤ ((4 / 5 : ℝ) * Real.exp (-1 / 128)) ^ k :=
            pow_le_pow_left₀ (by norm_num) hbase k
        _ = (4 / 5 : ℝ) ^ k * (Real.exp (-1 / 128)) ^ k := mul_pow _ _ k
        _ ≤ (1 / 2 : ℝ) * (Real.exp (-1 / 128)) ^ k :=
            mul_le_mul_of_nonneg_right hpow4 (by positivity)
    linarith
  calc ∫ θ : UnitAddTorus (Fin k), f θ
      = (∫ θ : UnitAddTorus (Fin k), f₁ θ) + ∫ θ : UnitAddTorus (Fin k), f₂ θ := hf_split
    _ ≤ Real.sqrt τ * (∫ θ : UnitAddTorus (Fin k), g θ) +
          (3 / 4 : ℝ) ^ k * ∫ θ : UnitAddTorus (Fin k), g θ := add_le_add hint1 hint2
    _ = (Real.sqrt τ + (3 / 4 : ℝ) ^ k) * ∫ θ : UnitAddTorus (Fin k), g θ := by ring
    _ ≤ (Real.exp (-1 / 128)) ^ k * ∫ θ : UnitAddTorus (Fin k), g θ :=
        mul_le_mul_of_nonneg_right hconst_le hg_int_nn

end FourierComparison

section MainProposition

/-- **Proposition 2.1 (`prop:relative`)**: There exist absolute constants $\gamma < 1$ and
$k_0 \ge 1$ such that for every $p \in (0, 1/32]$, every $k \ge k_0$ with $k \le n$, and every
$(n - k)$-dimensional linear subspace $V \subseteq \mathbb{Q}^n$,
$\sup_{t \in \mathbb{Q}^n} \mathbf{P}_{X \sim \mu_{1/2}^{\otimes n}}[X + t \in V] \le
\gamma^k \cdot \mathbf{P}_{Y \sim \mu_p^{\otimes n}}[Y \in V]$. -/
theorem relative_subspace_concentration :
    ∃ (γ : ℝ) (k₀ : ℕ), 0 < γ ∧ γ < 1 ∧ 1 ≤ k₀ ∧
      ∀ {n k : ℕ}, k₀ ≤ k → k ≤ n →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 / 32 →
        ∀ (V : Submodule ℚ (Fin n → ℚ)), Module.finrank ℚ V = n - k →
        ∀ (t : Fin n → ℚ),
          (lazyRademacherVecLaw n (1 / 2)).real {x | x + t ∈ V} ≤
            γ ^ k * (lazyRademacherVecLaw n p).real (V : Set (Fin n → ℚ)) := by
  refine ⟨Real.exp (-1 / 128), 200, Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num),
    by norm_num, ?_⟩
  intro n k hk_ge hk_le p hp0 hp V hV t
  obtain ⟨σ, Z, L, hZ_pos, hL_diag, hVL⟩ := exists_orth_int_matrix hk_le V hV
  have h1 := prob_add_mem_subspace_le_integral hVL t
  have h2 := fourier_halfCos_integral_le hk_le hk_ge hZ_pos hp0 hp (w := fun j i ↦ L i j) hL_diag
  have h3 := prob_lazy_mem_subspace_eq_integral hp0.le (hp.trans (by norm_num)) hVL
  exact h1.trans (h2.trans_eq (by rw [h3]))

/-- Supremum formulation of **Proposition 2.1 (`prop:relative`)**:
$\sup_{t \in \mathbb{Q}^n} \mathbf{P}_{X \sim \mu_{1/2}^{\otimes n}}[X + t \in V] \le
\gamma^k \cdot \mathbf{P}_{Y \sim \mu_p^{\otimes n}}[Y \in V]$. -/
theorem relative_subspace_concentration_iSup :
    ∃ (γ : ℝ) (k₀ : ℕ), 0 < γ ∧ γ < 1 ∧ 1 ≤ k₀ ∧
      ∀ {n k : ℕ}, k₀ ≤ k → k ≤ n →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 / 32 →
        ∀ (V : Submodule ℚ (Fin n → ℚ)), Module.finrank ℚ V = n - k →
          (⨆ t : Fin n → ℚ, (lazyRademacherVecLaw n (1 / 2)).real {x | x + t ∈ V}) ≤
            γ ^ k * (lazyRademacherVecLaw n p).real (V : Set (Fin n → ℚ)) := by
  obtain ⟨γ, k₀, hγ0, hγ1, hk₀, hbound⟩ := relative_subspace_concentration
  exact ⟨γ, k₀, hγ0, hγ1, hk₀, fun {n k} hk_ge hk_le {p} hp0 hp V hV ↦
    ciSup_le fun t ↦ hbound hk_ge hk_le hp0 hp V hV t⟩

/-- Sharpness lower bound from the remark after **Proposition 2.1 (`draft.tex:223`)**: taking
$V = \{\vec{0}\} \subseteq \mathbb{Q}^n$ (so $k = n$ and $\dim V = 0$) and $t = (1, \dots, 1)$
shows that any $\gamma \ge 0$ satisfying `prop:relative` for some $p \in [0, 1 / 2]$ and $n \ge 1$
must obey $1 / 2 \le \gamma$. -/
theorem relative_subspace_concentration_gamma_ge_half {n : ℕ} (hn : 1 ≤ n) {p γ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hγ0 : 0 ≤ γ)
    (hrel : ∀ (V : Submodule ℚ (Fin n → ℚ)), Module.finrank ℚ V = n - n →
      ∀ t : Fin n → ℚ,
        (lazyRademacherVecLaw n (1 / 2)).real {x | x + t ∈ V} ≤
          γ ^ n * (lazyRademacherVecLaw n p).real (V : Set (Fin n → ℚ))) :
    1 / 2 ≤ γ := by
  have hbot_rank : Module.finrank ℚ (⊥ : Submodule ℚ (Fin n → ℚ)) = n - n := by simp
  have h := hrel ⊥ hbot_rank (fun _ ↦ 1)
  have hshift_eq :
      {x : Fin n → ℚ | x + (fun _ ↦ (1 : ℚ)) ∈ (⊥ : Submodule ℚ (Fin n → ℚ))} =
        {fun _ ↦ (-1 : ℚ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Submodule.mem_bot, Set.mem_singleton_iff, funext_iff,
      Pi.add_apply, Pi.zero_apply]
    exact ⟨fun hx i ↦ eq_neg_of_add_eq_zero_left (hx i), fun hx i ↦ by rw [hx i]; norm_num⟩
  have hprob_lhs :
      (lazyRademacherVecLaw n (1 / 2)).real
        {x : Fin n → ℚ | x + (fun _ ↦ 1) ∈ (⊥ : Submodule ℚ (Fin n → ℚ))} = (1 / 2 : ℝ) ^ n := by
    rw [hshift_eq, lazyRademacherVecLaw_real_apply_singleton, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin,
      lazyRademacherRatMeasure_real_singleton_neg_one (by norm_num)]
  have hprob_rhs :
      (lazyRademacherVecLaw n p).real ((⊥ : Submodule ℚ (Fin n → ℚ)) : Set _) ≤ 1 := by
    have : IsProbabilityMeasure (lazyRademacherVecLaw n p) :=
      isProbabilityMeasure_lazyRademacherVecLaw n hp0 hp1
    exact measureReal_le_one
  rw [hprob_lhs] at h
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ γ ^ n :=
    h.trans (mul_le_of_le_one_right (pow_nonneg hγ0 n) hprob_rhs)
  exact (pow_le_pow_iff_left₀ (by norm_num) hγ0 (by omega : n ≠ 0)).mp hpow_le

end MainProposition

end Papers.arxiv_2510_12933
