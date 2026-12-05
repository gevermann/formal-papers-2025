module

public import Papers.arxiv_2506_10354.Basic
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Statistics.HighDimensional.SparsePacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic

/-!
# Minimax Lower Bounds for Gaussian Sequence Estimation over $\ell_p$ and $\ell_0$ Balls

Establishes nonasymptotic minimax lower bounds matching `arXiv:2506.10354` for all
$p \in (0, \infty]$ and $p = 0$, with universal constant $c_\ell = 1 / 868$:
- Assouad hypercube lower bounds (`assouad_hypercube_minimaxMSE`,
  `minimaxMSE_unitLpBall_lower_hypercube`, `minimaxMSE_unitLpBall_lower_two_le`),
- Fano and hypercube sparse lower bounds (`hardSparse_minimaxMSE_ge`,
  `minimaxMSE_hardSparseBall_lower`),
- Full lower bound (`minimaxMSE_unitLpBall_lower_lt_two`, `minimaxMSE_unitLpBall_lower`).

Corresponds to `main.tex` (`arXiv:2506.10354`, Section 2.1
`eqn:minimax-risk-p` and Appendix B.1 `thm:known-result-GSM`). Intermediate steps in the
Appendix B.1 $p < 2$ proof (`main.tex:2278,2311,2320,2340`) contain arithmetic slips
($c/4 < 1/868$ and a ceiling factor failing for $p < 2/3$); we prove `thm:known-result-GSM`
and `eqn:minimax-risk-p` directly with $c_\ell = 1 / 868$.
-/

open scoped ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2506_10354

open Convex (lpNorm)

public section

private lemma min_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (min x y) ^ 2 = min (x ^ 2) (y ^ 2) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ hx h 2)]
  · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hy h 2)]

/-! ### Assouad Hypercube Lower Bound -/

/-- Embedded signed hypercube vector of amplitude `a` along coordinates `emb : Fin s ↪ Fin d`. -/
noncomputable def signedHypercubeVec {d s : ℕ} (emb : Fin s ↪ Fin d) (a : ℝ)
    (u : Fin s → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Function.extend emb (fun j ↦ if u j then a else -a) (fun _ ↦ (0 : ℝ)))

lemma signedHypercubeVec_def {d s : ℕ} (emb : Fin s ↪ Fin d) (a : ℝ) (u : Fin s → Bool) :
    signedHypercubeVec emb a u = WithLp.toLp 2
      (Function.extend emb (fun j ↦ if u j then a else -a) (fun _ ↦ (0 : ℝ))) := by rfl

@[simp]
lemma signedHypercubeVec_apply_emb {d s : ℕ} (emb : Fin s ↪ Fin d) (a : ℝ)
    (u : Fin s → Bool) (j : Fin s) :
    signedHypercubeVec emb a u (emb j) = if u j then a else -a :=
  emb.injective.extend_apply (fun j ↦ if u j then a else -a) (fun _ ↦ (0 : ℝ)) j

@[simp]
lemma signedHypercubeVec_apply_of_notMem {d s : ℕ} (emb : Fin s ↪ Fin d) (a : ℝ)
    (u : Fin s → Bool) {i : Fin d} (hi : i ∉ Set.range emb) :
    signedHypercubeVec emb a u i = 0 :=
  Function.extend_apply' (fun j ↦ if u j then a else -a) (fun _ ↦ (0 : ℝ)) i
    (by simpa [Set.mem_range] using hi)

lemma signedHypercubeVec_mem_hardSparseBall {d s : ℕ} (emb : Fin s ↪ Fin d) (a : ℝ)
    (u : Fin s → Bool) : signedHypercubeVec emb a u ∈ hardSparseBall d s := by
  rw [mem_hardSparseBall_iff]
  have hsub : (Finset.univ.filter fun i : Fin d ↦ signedHypercubeVec emb a u i ≠ 0) ⊆
      Finset.univ.image emb := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hi ⊢
    by_contra hnone
    exact hi (signedHypercubeVec_apply_of_notMem emb a u (by simpa using hnone))
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

lemma lpNorm_top_signedHypercubeVec_le {d s : ℕ} (emb : Fin s ↪ Fin d) {a : ℝ} (ha : 0 ≤ a)
    (u : Fin s → Bool) : lpNorm ∞ (signedHypercubeVec emb a u) ≤ a := by
  rw [lpNorm_top_le_iff ha]; intro i
  by_cases hi : i ∈ Set.range emb
  · rcases hi with ⟨j, rfl⟩
    rw [signedHypercubeVec_apply_emb]; split_ifs <;> simp [abs_neg, abs_of_nonneg ha]
  · rw [signedHypercubeVec_apply_of_notMem emb a u hi, abs_zero]; exact ha

private lemma sum_hypercube_eq_sum_filter_false {s : ℕ} (j : Fin s)
    (f : (Fin s → Bool) → ℝ≥0∞) :
    (∑ u : Fin s → Bool, f u) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin s → Bool ↦ u j = false),
        (f u + f (hypercubeFlip u j)) := by
  set H₀ := Finset.univ.filter (fun u : Fin s → Bool ↦ u j = false)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin s → Bool ↦ u j = false) f).symm
  have hbij : ∑ v ∈ Finset.univ.filter (fun u : Fin s → Bool ↦ ¬ u j = false), f v =
      ∑ u ∈ H₀, f (hypercubeFlip u j) :=
    (Finset.sum_nbij' (fun u ↦ hypercubeFlip u j) (fun v ↦ hypercubeFlip v j)
      (fun _ hu ↦ by simp_all [H₀]) (fun _ hv ↦ by simp_all [H₀, Bool.not_eq_false])
      (fun u _ ↦ hypercubeFlip_hypercubeFlip u j)
      (fun v _ ↦ hypercubeFlip_hypercubeFlip v j) (fun _ _ ↦ rfl)).symm
  rw [hsplit, hbij, Finset.sum_add_distrib]

private lemma two_mul_card_filter_false_eq {s : ℕ} (j : Fin s) :
    2 * (Finset.univ.filter (fun u : Fin s → Bool ↦ u j = false)).card = 2 ^ s := by
  have h := sum_hypercube_eq_sum_filter_false j (fun _ ↦ (1 : ℝ≥0∞))
  simp only [one_add_one_eq_two, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [mul_comm] at h; exact_mod_cast h.symm

private lemma norm_sq_signedHypercubeVec_sub_flip {d s : ℕ} (emb : Fin s ↪ Fin d) (a : ℝ)
    (u : Fin s → Bool) (j : Fin s) :
    ‖signedHypercubeVec emb a (hypercubeFlip u j) - signedHypercubeVec emb a u‖ ^ 2 =
      4 * a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single (emb j)]
  · change (signedHypercubeVec emb a (hypercubeFlip u j) (emb j) -
      signedHypercubeVec emb a u (emb j)) ^ 2 = 4 * a ^ 2
    rw [signedHypercubeVec_apply_emb, signedHypercubeVec_apply_emb, hypercubeFlip_self]
    cases u j <;> simp <;> ring
  · intro i _ hij
    change (signedHypercubeVec emb a (hypercubeFlip u j) i -
      signedHypercubeVec emb a u i) ^ 2 = 0
    rcases em (i ∈ Set.range emb) with ⟨k, rfl⟩ | hi
    · rw [signedHypercubeVec_apply_emb, signedHypercubeVec_apply_emb,
        hypercubeFlip_of_ne u (fun h ↦ hij (congrArg emb h)), sub_self, zero_pow two_ne_zero]
    · simp [signedHypercubeVec_apply_of_notMem _ _ _ hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Assouad's hypercube minimax lower bound** for `minimaxMSE` on `EuclideanSpace ℝ (Fin d)`. -/
theorem assouad_hypercube_minimaxMSE {d s : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (emb : Fin s ↪ Fin d) {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    (hΘ : ∀ u : Fin s → Bool, signedHypercubeVec emb a u ∈ Θ) :
    ENNReal.ofReal ((s : ℝ) * (a ^ 2 / 2) * (1 - a / σ)) ≤ minimaxMSE Θ σ := by
  by_cases haσ : a ≤ σ
  · rw [minimaxMSE_def]; refine le_iInf₂ fun θhat hmeas ↦ ?_
    let θ := signedHypercubeVec emb a
    let A : (Fin s → Bool) → Fin s → Set (EuclideanSpace ℝ (Fin d)) :=
      fun u j ↦ {y | a ≤ dist (θhat y (emb j)) (θ u (emb j))}
    have hcm : ∀ j : Fin s, Measurable (fun y ↦ θhat y (emb j)) := fun j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (emb j)).measurable.comp hmeas
    have hpair : ∀ (j : Fin s) (u : Fin s → Bool), u j = false →
        ENNReal.ofReal (a ^ 2 * (1 - a / σ)) ≤ ENNReal.ofReal (a ^ 2) *
          ((isoGaussian d (θ u) σ) (A u j) +
            (isoGaussian d (θ (hypercubeFlip u j)) σ) (A (hypercubeFlip u j) j)) := by
      intro j u huj
      have hsep : 2 * a ≤ dist (θ u (emb j)) (θ (hypercubeFlip u j) (emb j)) := by
        simp only [θ, signedHypercubeVec_apply_emb, hypercubeFlip_self, huj, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, Real.dist_eq]
        rw [abs_of_nonpos (by linarith)]; linarith
      have htv := two_hypotheses_tv_sum_lower_bound (isoGaussian d (θ u) σ)
        (isoGaussian d (θ (hypercubeFlip u j)) σ) hsep (fun y ↦ θhat y (emb j))
        (measurableSet_le measurable_const ((hcm j).dist measurable_const))
      have hpin : probTvDist (isoGaussian d (θ u) σ)
          (isoGaussian d (θ (hypercubeFlip u j)) σ) ≤ a / σ := by
        rw [probTvDist_comm]
        refine (probTvDist_le_sqrt_half_klDiv (klDiv_isoGaussian_ne_top _ _ hσ.ne')).trans ?_
        rw [klDiv_isoGaussian _ _ hσ.ne', ENNReal.toReal_ofReal (by positivity),
          norm_sq_signedHypercubeVec_sub_flip,
          show 4 * a ^ 2 / (2 * σ ^ 2) / 2 = (a / σ) ^ 2 by field_simp [hσ.ne']; ring,
          Real.sqrt_sq (div_nonneg ha hσ.le)]
      rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ _),
        ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
        ← ENNReal.ofReal_mul (sq_nonneg a)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a))
    have hcoord : ∀ j : Fin s,
        ((2 ^ s : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((a ^ 2 / 2) * (1 - a / σ)) ≤
          ∑ u : Fin s → Bool, ENNReal.ofReal (a ^ 2) * (isoGaussian d (θ u) σ) (A u j) := by
      intro j; set H₀ := Finset.univ.filter (fun u : Fin s → Bool ↦ u j = false)
      rw [sum_hypercube_eq_sum_filter_false j, ← two_mul_card_filter_false_eq j, Nat.cast_mul,
        Nat.cast_ofNat]
      have h2eq : (2 : ℝ≥0∞) * ENNReal.ofReal ((a ^ 2 / 2) * (1 - a / σ)) =
          ENNReal.ofReal (a ^ 2 * (1 - a / σ)) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
      calc (2 : ℝ≥0∞) * H₀.card * ENNReal.ofReal ((a ^ 2 / 2) * (1 - a / σ))
          = ∑ _u ∈ H₀, ENNReal.ofReal (a ^ 2 * (1 - a / σ)) := by
            rw [mul_assoc, mul_left_comm, h2eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun u hu ↦
            (hpair j u (Finset.mem_filter.mp hu).2).trans_eq (mul_add _ _ _)
    have hmarkov : ∀ u : Fin s → Bool,
        ∑ j : Fin s, ENNReal.ofReal (a ^ 2) * (isoGaussian d (θ u) σ) (A u j) ≤
          estimatorRisk θhat (θ u) σ := fun u ↦ by
      have hm : ∀ j : Fin s,
          Measurable fun y ↦ ENNReal.ofReal ((θhat y (emb j) - θ u (emb j)) ^ 2) := fun j ↦
        (((hcm j).sub measurable_const).pow_const 2).ennreal_ofReal
      calc ∑ j : Fin s, ENNReal.ofReal (a ^ 2) * (isoGaussian d (θ u) σ) (A u j)
          ≤ ∑ j : Fin s, ∫⁻ y, ENNReal.ofReal ((θhat y (emb j) - θ u (emb j)) ^ 2)
              ∂(isoGaussian d (θ u) σ) := Finset.sum_le_sum fun j _ ↦
            calc ENNReal.ofReal (a ^ 2) * (isoGaussian d (θ u) σ) (A u j)
                = ∫⁻ _ in A u j, ENNReal.ofReal (a ^ 2) ∂(isoGaussian d (θ u) σ) :=
                  (setLIntegral_const _ _).symm
              _ ≤ ∫⁻ y in A u j, ENNReal.ofReal ((θhat y (emb j) - θ u (emb j)) ^ 2)
                    ∂(isoGaussian d (θ u) σ) :=
                  setLIntegral_mono_ae (hm j).aemeasurable (.of_forall fun y hy ↦ by
                    change a ≤ dist (θhat y (emb j)) (θ u (emb j)) at hy; rw [Real.dist_eq] at hy
                    exact ENNReal.ofReal_le_ofReal (by
                      simpa [sq_abs] using pow_le_pow_left₀ ha hy 2))
              _ ≤ _ := setLIntegral_le_lintegral _ _
        _ = ∫⁻ y, ∑ j : Fin s, ENNReal.ofReal ((θhat y (emb j) - θ u (emb j)) ^ 2)
              ∂(isoGaussian d (θ u) σ) := (lintegral_finsetSum _ (fun j _ ↦ hm j)).symm
        _ ≤ estimatorRisk θhat (θ u) σ := by
            rw [estimatorRisk_def]; refine lintegral_mono fun y ↦ ?_
            rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
              EuclideanSpace.real_norm_sq_eq]
            refine ENNReal.ofReal_le_ofReal ?_
            have himg : ∑ j : Fin s, (θhat y (emb j) - θ u (emb j)) ^ 2 =
                ∑ i ∈ Finset.univ.image emb, (θhat y - θ u).ofLp i ^ 2 := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]; rfl
            exact himg.symm ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    refine (ENNReal.mul_le_mul_iff_right (by positivity : ((2 ^ s : ℕ) : ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top _)).mp ?_
    calc ((2 ^ s : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((s : ℝ) * (a ^ 2 / 2) * (1 - a / σ))
        = ∑ _j : Fin s, ((2 ^ s : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((a ^ 2 / 2) * (1 - a / σ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
            ← ENNReal.ofReal_natCast s, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
      _ ≤ ∑ j : Fin s, ∑ u : Fin s → Bool,
            ENNReal.ofReal (a ^ 2) * (isoGaussian d (θ u) σ) (A u j) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = ∑ u : Fin s → Bool, ∑ j : Fin s,
            ENNReal.ofReal (a ^ 2) * (isoGaussian d (θ u) σ) (A u j) := Finset.sum_comm
      _ ≤ ∑ u : Fin s → Bool, estimatorRisk θhat (θ u) σ := Finset.sum_le_sum fun u _ ↦ hmarkov u
      _ ≤ ((2 ^ s : ℕ) : ℝ≥0∞) * supRisk θhat Θ σ :=
          (Finset.sum_le_sum fun u _ ↦ supRisk_def θhat Θ σ ▸
            le_iSup₂ (f := fun θ' (_ : θ' ∈ Θ) ↦ estimatorRisk θhat θ' σ)
              (θ u) (hΘ u)).trans_eq (by simp)
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr ((one_le_div hσ).mpr (not_le.mp haσ).le)))]
    exact bot_le

/-- Hypercube minimax lower bound for `unitLpBall d p` for ALL `p ≠ 0` (`p ∈ (0, ∞]`). -/
theorem minimaxMSE_unitLpBall_lower_hypercube {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 16 : ℝ) *
        min (σ ^ 2 * (d : ℝ)) (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal))) ≤
      minimaxMSE (unitLpBall d p) σ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let r : ℝ := if p = ∞ then 1 else (d : ℝ) ^ (-(p.toReal)⁻¹)
  let a : ℝ := min (σ / 2) r
  have hr_pos : 0 < r := by dsimp [r]; split_ifs <;> positivity
  have ha_pos : 0 < a := lt_min (by positivity) hr_pos
  have hmem : ∀ u : Fin d → Bool, signedHypercubeVec (Function.Embedding.refl (Fin d)) a u ∈
      unitLpBall d p := fun u ↦ by
    rw [mem_unitLpBall_iff]
    have htop := (lpNorm_top_signedHypercubeVec_le (Function.Embedding.refl (Fin d))
      ha_pos.le u).trans (min_le_right _ _)
    by_cases hptop : p = ∞
    · subst hptop; simpa [r] using htop
    · exact (lpNorm_le_d_rpow_mul_lpNorm_top hp0 hptop _).trans
        ((mul_le_mul_of_nonneg_left htop (Real.rpow_nonneg hd_pos.le _)).trans_eq (by
          simp [r, hptop, ← Real.rpow_add hd_pos]))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (assouad_hypercube_minimaxMSE (unitLpBall d p)
    (Function.Embedding.refl (Fin d)) ha_pos.le hσ hmem)
  have h1m : (1 / 2 : ℝ) ≤ 1 - a / σ := by
    linarith [(div_le_iff₀ hσ).mpr (by linarith [min_le_left (σ / 2) r] : a ≤ 1 / 2 * σ)]
  have ha2 : a ^ 2 = min (σ ^ 2 / 4) (r ^ 2) := by
    dsimp [a]; rw [min_sq_of_nonneg (by positivity) hr_pos.le]; congr 1; ring
  have hr2 : (d : ℝ) * r ^ 2 = if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal) := by
    dsimp [r]; split_ifs with hptop
    · ring
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat, mul_comm (d : ℝ),
        ← Real.rpow_add_one hd_pos.ne']; congr 1; ring
  rw [← hr2]
  have hle : (1 / 16 : ℝ) * min (σ ^ 2 * (d : ℝ)) ((d : ℝ) * r ^ 2) ≤
      (d : ℝ) * (a ^ 2 / 2) * (1 / 2) := by
    rw [ha2, ← min_div_div_right zero_le_two, mul_min_of_nonneg _ _ hd_pos.le,
      min_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    exact min_le_min (by linarith) (by nlinarith [mul_nonneg hd_pos.le (sq_nonneg r)])
  exact hle.trans (mul_le_mul_of_nonneg_left h1m (by positivity))

/-- Minimax lower bound for `unitLpBall d p` when `2 ≤ p`. -/
theorem minimaxMSE_unitLpBall_lower_two_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 2 ≤ p)
    {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 16 : ℝ) * controlFn d p σ) ≤ minimaxMSE (unitLpBall d p) σ := by
  rw [controlFn_of_two_le hp]
  exact minimaxMSE_unitLpBall_lower_hypercube hd (lt_of_lt_of_le (by norm_num) hp).ne' hσ

/-! ### Sparse Packing and Fano Lower Bound -/

private def ternaryCoord (δ : ℝ) (c : Fin 3) : ℝ :=
  if c = 0 then 0 else if c = 1 then δ else -δ

private noncomputable def ternaryVec {d : ℕ} (δ : ℝ) (u : Fin d → Fin 3) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ ternaryCoord δ (u j)

private lemma ternaryVec_mem_hardSparseBall {d s : ℕ} (δ : ℝ) {u : Fin d → Fin 3}
    (hu : u ∈ sparseVectors d s 2) : ternaryVec δ u ∈ hardSparseBall d s := by
  rw [mem_hardSparseBall_iff]
  have hsub : (Finset.univ.filter fun j : Fin d ↦ ternaryVec δ u j ≠ 0) ⊆
      Finset.univ.filter fun j : Fin d ↦ u j ≠ 0 := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact fun h0 ↦ hj (by simp [ternaryVec, ternaryCoord, h0])
  exact (Finset.card_le_card hsub).trans_eq (by simpa [hammingNorm] using mem_sparseVectors.mp hu)

private lemma lpNorm_top_ternaryVec_le {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (u : Fin d → Fin 3) :
    lpNorm ∞ (ternaryVec δ u) ≤ δ := by
  rw [lpNorm_top_le_iff hδ]; intro j
  change |ternaryCoord δ (u j)| ≤ δ; dsimp [ternaryCoord]
  split_ifs <;> simp [abs_neg, abs_of_nonneg hδ, hδ]

private lemma norm_sq_ternaryVec {d s : ℕ} (δ : ℝ) {u : Fin d → Fin 3}
    (hu : u ∈ sparseVectors d s 2) : ‖ternaryVec δ u‖ ^ 2 = (s : ℝ) * δ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ j : Fin d, (ternaryVec δ u).ofLp j ^ 2 = if u j ≠ 0 then δ ^ 2 else 0 :=
    fun j ↦ by
      change (ternaryCoord δ (u j)) ^ 2 = _; have hx := u j; fin_cases hx <;> simp [ternaryCoord]
  simp_rw [hterm]
  simp [Finset.sum_ite, (by simpa [hammingNorm] using mem_sparseVectors.mp hu :
    (Finset.univ.filter fun j : Fin d ↦ u j ≠ 0).card = s)]

private lemma hammingDist_mul_sq_le_norm_sq_ternaryVec {d : ℕ} (δ : ℝ) (u v : Fin d → Fin 3) :
    (hammingDist u v : ℝ) * δ ^ 2 ≤ ‖ternaryVec δ u - ternaryVec δ v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, hammingDist, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases huv : u j = v j
  · simp [huv, sq_nonneg]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h), Nat.cast_one, one_mul, WithLp.ofLp_sub,
      Pi.sub_apply]
    change δ ^ 2 ≤ (ternaryCoord δ (u j) - ternaryCoord δ (v j)) ^ 2
    have hfin : ∀ x y : Fin 3, x ≠ y → δ ^ 2 ≤ (ternaryCoord δ x - ternaryCoord δ y) ^ 2 :=
      fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all [ternaryCoord] <;>
        nlinarith [sq_nonneg δ]
    exact hfin _ _ huv

private lemma ternaryVec_injective {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Function.Injective (ternaryVec (d := d) δ) := fun u v heq ↦ by
  have h := hammingDist_mul_sq_le_norm_sq_ternaryVec δ u v
  rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at h
  exact hammingDist_eq_zero.mp (by_contra fun hne ↦ by
    have : (0 : ℝ) < (hammingDist u v : ℝ) * δ ^ 2 :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (sq_pos_of_pos hδ)
    linarith)

private lemma log_e_div_nonneg {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    0 ≤ Real.log (Real.exp 1 * d / s) :=
  Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hs1)).mpr
    (by nlinarith [Real.exp_one_gt_d9, (by exact_mod_cast hsd : (s : ℝ) ≤ d)]))

private lemma log_three_lt_nine_div_eight : Real.log 3 < 9 / 8 := by
  refine (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (lt_of_pow_lt_pow_left₀ 8 (Real.exp_pos _).le ?_)
  have h9 : (3 : ℝ) ^ 8 < (Real.exp 1) ^ 9 := by
    have : (2.7 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    linarith [show (3 : ℝ) ^ 8 < (2.7 : ℝ) ^ 9 by norm_num]
  calc (3 : ℝ) ^ 8 < (Real.exp 1) ^ 9 := h9
    _ = Real.exp (((8 : ℕ) : ℝ) * (9 / 8 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
    _ = (Real.exp (9 / 8 : ℝ)) ^ 8 := by rw [Real.exp_nat_mul]

private lemma assouad_hardSparse_of_log_le {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hlog : Real.log (Real.exp 1 * d / s) ≤ 17 / 8)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hΘ : ∀ x ∈ hardSparseBall d s, lpNorm ∞ x ≤ a → x ∈ Θ) :
    ENNReal.ofReal (min ((s : ℝ) * a ^ 2 / 4)
        ((1 / 34 : ℝ) * σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s))) ≤
      minimaxMSE Θ σ := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  let e : Fin s ↪ Fin d := Fin.castLEEmb hsd; let c : ℝ := min a (σ / 2)
  have hc_pos : 0 < c := lt_min ha (by positivity)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (assouad_hypercube_minimaxMSE Θ e hc_pos.le hσ
    fun u ↦ hΘ _ (signedHypercubeVec_mem_hardSparseBall e c u)
      ((lpNorm_top_signedHypercubeVec_le e hc_pos.le u).trans (min_le_left _ _)))
  have hcσ : (1 / 2 : ℝ) ≤ 1 - c / σ := by
    linarith [(div_le_iff₀ hσ).mpr (by linarith [min_le_right a (σ / 2)] : c ≤ 1 / 2 * σ)]
  have hc2 : c ^ 2 = min (a ^ 2) (σ ^ 2 / 4) := by
    simpa [c, show (σ / 2) ^ 2 = σ ^ 2 / 4 by ring] using
      min_sq_of_nonneg ha.le (by positivity : 0 ≤ σ / 2)
  have h1 : (1 / 34 : ℝ) * σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) ≤
      (1 / 16 : ℝ) * σ ^ 2 * (s : ℝ) := by
    have := mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ σ ^ 2 * s); linarith
  calc min ((s : ℝ) * a ^ 2 / 4) ((1 / 34 : ℝ) * σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s))
      ≤ min ((s : ℝ) * a ^ 2 / 4) ((1 / 16 : ℝ) * σ ^ 2 * (s : ℝ)) := min_le_min le_rfl h1
    _ = (s : ℝ) * (c ^ 2 / 2) * (1 / 2) := by
        rw [hc2, ← min_div_div_right zero_le_two, mul_min_of_nonneg _ _ hs_pos.le,
          min_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1 <;> ring
    _ ≤ (s : ℝ) * (c ^ 2 / 2) * (1 - c / σ) := mul_le_mul_of_nonneg_left hcσ (by positivity)

private lemma fano_sparseVectors_packing {d s k : ℕ} {A : Finset (Fin d → Fin 3)}
    (hs1 : 1 ≤ s) (hk1 : 1 ≤ k) (hA8 : 8 ≤ A.card) (hAsub : A ⊆ sparseVectors d s 2)
    (hAsep : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → k ≤ hammingDist u v)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hΘ : ∀ x ∈ hardSparseBall d s, lpNorm ∞ x ≤ a → x ∈ Θ) :
    ENNReal.ofReal (min ((k : ℝ) * a ^ 2 / 12)
        ((k : ℝ) / (18 * (s : ℝ)) * σ ^ 2 * Real.log (A.card : ℝ))) ≤
      minimaxMSE Θ σ := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hlog3 : 3 * Real.log 2 ≤ Real.log (A.card : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity)
      (by exact_mod_cast hA8 : (2 : ℝ) ^ (3 : ℕ) ≤ A.card)
  have hlog_pos : 0 < Real.log (A.card : ℝ) := by linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  let δ0 : ℝ := Real.sqrt ((2 / 3 : ℝ) * (σ ^ 2 / (s : ℝ)) * Real.log (A.card : ℝ))
  let δ : ℝ := min a δ0
  have hδ0_pos : 0 < δ0 := Real.sqrt_pos.mpr (by positivity)
  have hδ_pos : 0 < δ := lt_min ha hδ0_pos
  let S : Finset (EuclideanSpace ℝ (Fin d)) := A.image (ternaryVec δ)
  have hScard : S.card = A.card := Finset.card_image_of_injective _ (ternaryVec_injective hδ_pos)
  have hSΘ : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Θ := fun x hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
    exact hΘ _ (ternaryVec_mem_hardSparseBall δ (hAsub hu))
      ((lpNorm_top_ternaryVec_le hδ_pos.le u).trans (min_le_left _ _))
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Real.sqrt (k : ℝ) * δ ≤ ‖x - y‖ := by
    rintro _ hx _ hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt hk_pos.le]
    exact (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hAsep u hu v hv (fun h ↦ hxy (congrArg _ h))) (sq_nonneg δ)).trans
      (hammingDist_mul_sq_le_norm_sq_ternaryVec δ u v)
  have hkl : ∀ x ∈ S, ‖x - (0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (2 * σ ^ 2) ≤
      (1 / 3 : ℝ) * Real.log (S.card : ℝ) := fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [sub_zero, norm_sq_ternaryVec δ (hAsub hu), hScard, div_le_iff₀ (by positivity)]
    have hδ2 := (pow_le_pow_left₀ hδ_pos.le (min_le_right a δ0) 2).trans_eq
      (Real.sq_sqrt (by positivity))
    have h1 := mul_le_mul_of_nonneg_left hδ2 hs_pos.le
    rw [show (s : ℝ) * (2 / 3 * (σ ^ 2 / (s : ℝ)) * Real.log (A.card : ℝ)) =
      2 / 3 * σ ^ 2 * Real.log (A.card : ℝ) by field_simp [hs_pos.ne']] at h1; linarith
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (fano_minimaxMSE (by omega : 2 ≤ S.card) hSΘ (by positivity) hsep 0 hσ hkl)
  have hfac : (1 / 3 : ℝ) ≤ 1 - ((1 / 3 : ℝ) * Real.log (S.card : ℝ) + Real.log 2) /
      Real.log (S.card : ℝ) := by
    rw [hScard, add_div, mul_div_assoc, div_self hlog_pos.ne', mul_one]
    linarith [(div_le_iff₀ hlog_pos).mpr (by linarith : Real.log 2 ≤ 1 / 3 * Real.log A.card)]
  have hδ2 : δ ^ 2 = min (a ^ 2) (δ0 ^ 2) := min_sq_of_nonneg ha.le hδ0_pos.le
  rw [Real.sq_sqrt (by positivity)] at hδ2
  have hle : min ((k : ℝ) * a ^ 2 / 12)
      ((k : ℝ) / (18 * (s : ℝ)) * σ ^ 2 * Real.log (A.card : ℝ)) =
      ((Real.sqrt (k : ℝ) * δ) ^ 2 / 4) * (1 / 3) := by
    rw [mul_pow, Real.sq_sqrt hk_pos.le, hδ2, mul_min_of_nonneg _ _ (by positivity),
      ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 4),
      min_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    congr 1 <;> field_simp [hs_pos.ne'] <;> ring
  exact hle.le.trans (mul_le_mul_of_nonneg_left hfac (by positivity))

private noncomputable def cSparse (s : ℕ) : ℝ :=
  if s = 1 then 1 / 36 else if s = 2 then 1 / 72 else 1 / 372

private lemma fano_sparse_ge_three {d s : ℕ} (hs3 : 3 ≤ s) (h2s : 2 * s ≤ d)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hΘ : ∀ x ∈ hardSparseBall d s, lpNorm ∞ x ≤ a → x ∈ Θ) :
    ENNReal.ofReal (min ((s : ℝ) * a ^ 2 / 60)
        ((1 / 372 : ℝ) * σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s))) ≤
      minimaxMSE Θ σ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  obtain ⟨A, hAsub, hAsep, hA1, hAlog⟩ := exists_sparsePacking_log_card_ge_of_le (d := d)
    (s := s) (N := 2) (r := s / 5) (by omega) (Nat.div_le_self s 5) (by omega) (by norm_num)
  have hds_pos : (0 : ℝ) < ((d - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ds_nn : 0 ≤ Real.log (((d - s : ℕ) : ℝ) / s) :=
    Real.log_nonneg ((one_le_div hs_pos).mpr (by exact_mod_cast (by omega : s ≤ d - s)))
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hr_r : (5 : ℝ) * ((s / 5 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.mul_div_le s 5
  have h35 : (3 / 5 : ℝ) * s ≤ ((s - s / 5 : ℕ) : ℝ) ∧
      (3 / 5 : ℝ) * s ≤ ((s - s / 5 : ℕ) : ℝ) - ((s / 5 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_self s 5)]; constructor <;> linarith
  have hA8 : 8 ≤ A.card := by
    have hcast : ((s - s / 5 : ℕ) : ℝ) - ((s / 5 : ℕ) : ℝ) = ((s - 2 * (s / 5) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * (s / 5) ≤ s), Nat.cast_sub (Nat.div_le_self s 5)]
      push_cast; ring
    have h3 : (3 : ℝ) ≤ ((s - s / 5 : ℕ) : ℝ) - ((s / 5 : ℕ) : ℝ) := by
      rw [hcast]; exact_mod_cast (by omega : 3 ≤ s - 2 * (s / 5))
    have hlog3 : 3 * Real.log 2 ≤ Real.log (A.card : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right h3 hlog2_nn,
        mul_nonneg (Nat.cast_nonneg (s - s / 5)) hlog_ds_nn]
    by_contra hlt
    have hlt_log := Real.log_lt_log (by exact_mod_cast hA1)
      (by exact_mod_cast (by omega : A.card < 8) : (A.card : ℝ) < (2 : ℝ) ^ (3 : ℕ))
    rw [Real.log_pow, Nat.cast_ofNat] at hlt_log; linarith
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (fano_sparseVectors_packing (k := s / 5 + 1) (by omega) (by omega) hA8 hAsub hAsep Θ ha hσ hΘ)
  have hlog_main : ((3 / 5 : ℝ) * Real.log 2 / (1 + Real.log 2)) * (s : ℝ) *
      Real.log (Real.exp 1 * d / s) ≤ Real.log (A.card : ℝ) := by
    have h1 : (3 / 5 : ℝ) * s * Real.log (2 * (((d - s : ℕ) : ℝ) / s)) ≤
        Real.log (A.card : ℝ) := by
      rw [Real.log_mul (by norm_num) (div_pos hds_pos hs_pos).ne', mul_add]
      linarith [mul_le_mul_of_nonneg_right h35.1 hlog_ds_nn,
        mul_le_mul_of_nonneg_right h35.2 hlog2_nn]
    have h2 : Real.log ((d : ℝ) / s) ≤ Real.log (2 * (((d - s : ℕ) : ℝ) / s)) :=
      Real.log_le_log (div_pos hd_pos hs_pos) (by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hs_pos]
        exact_mod_cast (by omega : d ≤ 2 * (d - s)))
    have hlog2_le : Real.log 2 ≤ Real.log ((d : ℝ) / s) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ hs_pos).mpr (by exact_mod_cast h2s))
    have hratio : Real.log 2 / (1 + Real.log 2) * Real.log (Real.exp 1 * d / s) ≤
        Real.log ((d : ℝ) / s) := by
      rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hd_pos hs_pos).ne',
        Real.log_exp, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    calc _ = (3 / 5 : ℝ) * s * (Real.log 2 / (1 + Real.log 2) * Real.log (Real.exp 1 * d / s)) :=
            by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hratio.trans h2) (by positivity)).trans h1
  have hc3 : (1 / 372 : ℝ) ≤ (1 / 90 : ℝ) * ((3 / 5 : ℝ) * Real.log 2 / (1 + Real.log 2)) := by
    have hl2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; nlinarith
  have hk_ge : (s : ℝ) < 5 * ((s / 5 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s < 5*(s/5+1))
  have h1 : (1 / 90 : ℝ) ≤ ((s / 5 + 1 : ℕ) : ℝ) / (18 * (s : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hlogA_nn : 0 ≤ Real.log (A.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A.card))
  have hlog_nn := log_e_div_nonneg (d := d) (s := s) (by omega) (by omega)
  have hs1 := mul_le_mul_of_nonneg_right hc3
    (mul_nonneg (mul_nonneg (sq_nonneg σ) hs_pos.le) hlog_nn)
  have hs2 := mul_le_mul_of_nonneg_left hlog_main (by positivity : 0 ≤ (1 / 90 : ℝ) * σ ^ 2)
  have hs3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)) hlogA_nn
  exact min_le_min (by nlinarith [sq_nonneg a]) (by linarith)

private lemma hardSparse_minimaxMSE_ge_aux {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hΘ : ∀ x ∈ hardSparseBall d s, lpNorm ∞ x ≤ a → x ∈ Θ) :
    ENNReal.ofReal (min ((s : ℝ) * a ^ 2 / 60)
        (cSparse s * σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s))) ≤
      minimaxMSE Θ σ := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le hs1 hsd)
  have hlog_nn := log_e_div_nonneg hs1 hsd
  have hc_le34 : cSparse s ≤ 1 / 34 := by dsimp [cSparse]; split_ifs <;> norm_num
  have hsep_1 : ∀ (s' : ℕ) (u v : Fin d → Fin 3), u ∈ sparseVectors d s' 2 →
      v ∈ sparseVectors d s' 2 → u ≠ v → 1 ≤ hammingDist u v := fun _ _ _ _ _ huv ↦
    Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp huv)
  by_cases h2s : 2 * s ≤ d
  · rcases (by omega : s = 1 ∨ s = 2 ∨ 3 ≤ s) with rfl | rfl | hs3
    · by_cases hd4 : d < 4
      · have hlog_le : Real.log (Real.exp 1 * d / (1 : ℕ)) ≤ 17 / 8 := by
          rw [Nat.cast_one, div_one, Real.log_mul (Real.exp_pos 1).ne' hd_pos.ne', Real.log_exp]
          linarith [Real.log_le_log hd_pos (by exact_mod_cast (by omega : d ≤ 3) : (d : ℝ) ≤ 3),
            log_three_lt_nine_div_eight]
        refine le_trans (ENNReal.ofReal_le_ofReal ?_)
          (assouad_hardSparse_of_log_le hs1 hsd hlog_le Θ ha hσ hΘ)
        have := mul_le_mul_of_nonneg_right hc_le34
          (by positivity : 0 ≤ σ ^ 2 * ((1 : ℕ) : ℝ) * Real.log (Real.exp 1 * d / (1 : ℕ)))
        exact min_le_min (by nlinarith [sq_nonneg a]) (by linarith)
      · have hA8 : 8 ≤ (sparseVectors d 1 2).card := by rw [card_sparseVectors]; simp; omega
        refine le_trans (ENNReal.ofReal_le_ofReal ?_)
          (fano_sparseVectors_packing (k := 1) le_rfl le_rfl hA8 Finset.Subset.rfl
            (fun u hu v hv ↦ hsep_1 1 u v hu hv) Θ ha hσ hΘ)
        have hlog_cmp :
            Real.log (Real.exp 1 * d) ≤ 2 * Real.log ((sparseVectors d 1 2).card : ℝ) := by
          rw [card_sparseVectors, Nat.choose_one_right, pow_one, Nat.cast_mul, Nat.cast_ofNat,
            show (2 : ℝ) * Real.log ((d : ℝ) * 2) = Real.log (((d : ℝ) * 2) ^ 2) by
              rw [Real.log_pow]; norm_num]
          refine Real.log_le_log (by positivity) ?_
          have := Real.exp_one_lt_d9; have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
          nlinarith
        simp only [Nat.cast_one, one_mul, div_one, cSparse, ↓reduceIte]
        have := mul_le_mul_of_nonneg_left hlog_cmp (by positivity : 0 ≤ (1 / 36 : ℝ) * σ ^ 2)
        exact min_le_min (by nlinarith [sq_nonneg a]) (by linarith)
    · have hd4 : 4 ≤ d := by omega
      have hA8 : 8 ≤ (sparseVectors d 2 2).card := by
        rw [card_sparseVectors]
        have : 6 ≤ d.choose 2 := (show 6 = Nat.choose 4 2 by decide) ▸ Nat.choose_le_choose 2 hd4
        omega
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (fano_sparseVectors_packing (k := 1) (by omega) le_rfl hA8 Finset.Subset.rfl
          (fun u hu v hv ↦ hsep_1 2 u v hu hv) Θ ha hσ hΘ)
      have hlog_cmp : Real.log (Real.exp 1 * d / 2) ≤
          Real.log ((sparseVectors d 2 2).card : ℝ) := by
        refine Real.log_le_log (by positivity) ?_
        have hch2 : d.choose 2 * 2 = d * (d - 1) := by
          rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self d).two_dvd]
        have hnat : ((2 * (d * (d - 1)) : ℕ) : ℝ) ≤ ((sparseVectors d 2 2).card : ℝ) := by
          exact_mod_cast (show 2 * (d * (d - 1)) ≤ (sparseVectors d 2 2).card by
            rw [card_sparseVectors, show d.choose 2 * 2 ^ 2 = 2 * (d.choose 2 * 2) by ring, hch2])
        push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at hnat
        have hexp := Real.exp_one_lt_d9
        have hd4r : (4 : ℝ) ≤ d := by exact_mod_cast hd4
        nlinarith
      simp only [Nat.cast_ofNat, cSparse, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      have := mul_le_mul_of_nonneg_left hlog_cmp (by positivity : 0 ≤ (1 / 36 : ℝ) * σ ^ 2)
      exact min_le_min (by nlinarith [sq_nonneg a]) (by linarith)
    · rw [show cSparse s = 1 / 372 by dsimp [cSparse]; split_ifs <;> first | omega | rfl]
      exact fano_sparse_ge_three hs3 h2s Θ ha hσ hΘ
  · have hlog_le : Real.log (Real.exp 1 * d / s) ≤ 17 / 8 := by
      have hlt : Real.exp 1 * (d : ℝ) / s < Real.exp 2 := by
        have hd_lt : (d : ℝ) < 2 * (s : ℝ) := by exact_mod_cast (by omega : d < 2 * s)
        have h2lt : 2 * Real.exp 1 < Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
        rw [div_lt_iff₀ hs_pos]; nlinarith [Real.exp_pos 1]
      linarith [(Real.log_lt_iff_lt_exp (by positivity)).mpr hlt]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (assouad_hardSparse_of_log_le hs1 hsd hlog_le Θ ha hσ hΘ)
    exact min_le_min (by nlinarith [hs_pos, sq_nonneg a])
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        hc_le34 (sq_nonneg σ)) hs_pos.le) hlog_nn)

/-- General sparse-hypercube minimax lower bound (`hardSparse_minimaxMSE_ge`): if every `s`-sparse
vector with `lpNorm ∞ x ≤ a` belongs to `Θ` (`1 ≤ s ≤ d`), then
`minimaxMSE Θ σ ≥ (1 / 868) * min (s * a^2) (σ^2 * s * log (e * d / s))`. -/
theorem hardSparse_minimaxMSE_ge {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hΘ : ∀ x ∈ hardSparseBall d s, lpNorm ∞ x ≤ a → x ∈ Θ) :
    ENNReal.ofReal ((1 / 868 : ℝ) *
        min ((s : ℝ) * a ^ 2) (σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s))) ≤
      minimaxMSE Θ σ := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hc_ge : (1 / 868 : ℝ) ≤ cSparse s := by dsimp [cSparse]; split_ifs <;> norm_num
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hardSparse_minimaxMSE_ge_aux hs1 hsd Θ ha hσ hΘ)
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  have := mul_le_mul_of_nonneg_right hc_ge
    (mul_nonneg (mul_nonneg (sq_nonneg σ) hs_pos.le) (log_e_div_nonneg hs1 hsd))
  exact min_le_min (by nlinarith [hs_pos, sq_nonneg a]) (by linarith)

/-- Minimax lower bound for the hard-sparse ball `hardSparseBall d s` (`eqn:minimax-risk-p-0`). -/
theorem minimaxMSE_hardSparseBall_lower {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d)
    {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 868 : ℝ) * (σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s))) ≤
      minimaxMSE (hardSparseBall d s) σ := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * d / s) :=
    (Real.le_log_iff_exp_le (div_pos (mul_pos (Real.exp_pos 1) hd_pos) hs_pos)).mpr
      ((le_div_iff₀ hs_pos).mpr (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hsd) (Real.exp_pos 1).le))
  let a : ℝ := σ * Real.sqrt (Real.log (Real.exp 1 * d / s))
  have ha_pos : 0 < a := mul_pos hσ (Real.sqrt_pos.mpr (by linarith))
  have ha2 : (s : ℝ) * a ^ 2 = σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  simpa [ha2, min_self] using hardSparse_minimaxMSE_ge hs1 hsd (hardSparseBall d s)
    ha_pos hσ (fun _ hx _ ↦ hx)

/-! ### Minimax Lower Bound for `unitLpBall` when $p \in (0, 2)$ and Unified Statement -/

private lemma sparse_linfty_mem_unitLpBall {d s : ℕ} (hs1 : 1 ≤ s) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ hardSparseBall d s) (htop : lpNorm ∞ y ≤ (s : ℝ) ^ (-(p.toReal)⁻¹)) :
    y ∈ unitLpBall d p := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  rw [mem_hardSparseBall_iff] at hy; rw [mem_unitLpBall_iff, lpNorm_of_pos_of_ne_top hp0 hptop]
  set T := Finset.univ.filter fun i : Fin d ↦ y i ≠ 0
  have hsum : ∑ i : Fin d, |y i| ^ p.toReal = ∑ i ∈ T, |y i| ^ p.toReal :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp_all [T, Real.zero_rpow hp.ne']).symm
  have hap : ((s : ℝ) ^ (-(p.toReal)⁻¹)) ^ p.toReal = (s : ℝ)⁻¹ := by
    rw [← Real.rpow_mul hs_pos.le, neg_mul, inv_mul_cancel₀ hp.ne', Real.rpow_neg_one]
  have hle1 : ∑ i ∈ T, |y i| ^ p.toReal ≤ 1 :=
    (Finset.sum_le_sum fun i _ ↦ (Real.rpow_le_rpow (abs_nonneg _)
      ((abs_le_lpNorm_top y i).trans htop) hp.le).trans_eq hap).trans (by
      simpa [mul_inv_cancel₀ hs_pos.ne'] using mul_le_mul_of_nonneg_right
        (by exact_mod_cast hy : (T.card : ℝ) ≤ s) (inv_nonneg.mpr hs_pos.le))
  rw [hsum]
  exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hle1 (inv_nonneg.mpr hp.le)).trans_eq (Real.one_rpow _)

private lemma mid_noise_ratio_le {x : ℝ} {d s : ℕ} (hs : s = min ⌊x⌋₊ (d / 2))
    (hs1 : 1 ≤ s) (hx1 : 1 < x) (hxd : x ≤ d) :
    (1 / 868 : ℝ) ≤ cSparse s * ((s : ℝ) / x) := by
  have hfl_lt := Nat.lt_floor_add_one x
  have hchoice : s = ⌊x⌋₊ ∨ s = d / 2 := hs ▸ min_choice ⌊x⌋₊ (d / 2)
  rcases (by omega : s = 1 ∨ s = 2 ∨ 3 ≤ s) with rfl | rfl | hs3
  · have hx3 : x ≤ 3 := hchoice.elim (fun h ↦ by rw [← h, Nat.cast_one] at hfl_lt; linarith)
      (fun h ↦ hxd.trans (by exact_mod_cast (by omega : d ≤ 3)))
    have hdiv := (le_div_iff₀ (by linarith : 0 < x)).mpr (by linarith : 1 / 3 * x ≤ (1 : ℕ))
    rw [show cSparse 1 = 1 / 36 by norm_num [cSparse]]; linarith
  · have hx5 : x ≤ 5 := hchoice.elim (fun h ↦ by rw [← h, Nat.cast_ofNat] at hfl_lt; linarith)
      (fun h ↦ hxd.trans (by exact_mod_cast (by omega : d ≤ 5)))
    have hdiv := (le_div_iff₀ (by linarith : 0 < x)).mpr (by linarith : 2 / 5 * x ≤ (2 : ℕ))
    rw [show cSparse 2 = 1 / 72 by norm_num [cSparse]]; linarith
  · have hs3_r : (3 : ℝ) ≤ s := by exact_mod_cast hs3
    have hx73 : x ≤ (7 / 3 : ℝ) * s := hchoice.elim (fun h ↦ by rw [← h] at hfl_lt; linarith)
      (fun h ↦ by
        have : (d : ℝ) ≤ 2 * s + 1 := by exact_mod_cast (by omega : d ≤ 2 * s + 1)
        linarith)
    have hdiv := (le_div_iff₀ (by linarith : 0 < x)).mpr (by linarith : (3 / 7 : ℝ) * x ≤ s)
    rw [show cSparse s = 1 / 372 by dsimp [cSparse]; split_ifs <;> first | omega | rfl]; linarith

private lemma mid_noise_lower {d : ℕ} (hd2 : 2 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp2 : p < 2)
    {σ : ℝ} (hσ : 0 < σ) (hlo : (d : ℝ) ^ (-(2 / p.toReal)) ≤ σ ^ 2)
    (hhi : σ ^ 2 < (1 + Real.log (d : ℝ))⁻¹) :
    ENNReal.ofReal ((1 / 868 : ℝ) *
        (σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal)) ^ (1 - p.toReal / 2)) ≤
      minimaxMSE (unitLpBall d p) σ := by
  have hptop : p ≠ ∞ := (lt_of_lt_of_le hp2 (by simp)).ne
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hp_lt2 : p.toReal < 2 := by simpa using ENNReal.toReal_strict_mono (by norm_num) hp2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hσ_lt1 : σ < 1 := by
    have := Real.log_pos (by exact_mod_cast (by omega : 1 < d) : (1 : ℝ) < d)
    nlinarith [lt_of_lt_of_le hhi (inv_le_one_of_one_le₀ (by linarith))]
  have hdp_ge1 : 1 ≤ (d : ℝ) * σ ^ p.toReal := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hlo
      (by positivity : 0 ≤ p.toReal / 2)
    rw [← Real.rpow_mul hd_pos.le, show -(2 / p.toReal) * (p.toReal / 2) = -1 by
      field_simp [hp.ne'], Real.rpow_neg_one, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le,
      Nat.cast_ofNat, show (2 : ℝ) * (p.toReal / 2) = p.toReal by ring] at h1
    exact (mul_inv_cancel₀ hd_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left h1 hd_pos.le)
  let L : ℝ := Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal)
  have hL_ge1 : 1 ≤ L := by
    dsimp [L]; rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hdp_ge1]
  have hL_lt : L < 1 + Real.log (d : ℝ) := by
    have hL_eq : L = 1 + Real.log (d : ℝ) + Real.log (σ ^ p.toReal) := by
      dsimp [L]; rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
        Real.log_mul hd_pos.ne' (Real.rpow_pos_of_pos hσ _).ne', add_assoc]
    linarith [Real.log_neg (Real.rpow_pos_of_pos hσ p.toReal) (Real.rpow_lt_one hσ.le hσ_lt1 hp)]
  let τ : ℝ := σ * Real.sqrt L
  have hτ_ge_σ : σ ≤ τ := le_mul_of_one_le_right hσ.le (Real.one_le_sqrt.mpr hL_ge1)
  have hτ_pos : 0 < τ := lt_of_lt_of_le hσ hτ_ge_σ
  have hτ2_eq : τ ^ 2 = σ ^ 2 * L := by dsimp [τ]; rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hτ_lt1 : τ < 1 := by
    have : τ ^ 2 < 1 := hτ2_eq ▸ (mul_lt_mul' hhi.le hL_lt (by linarith)
      (inv_pos.mpr (by linarith))).trans_eq (inv_mul_cancel₀ (by linarith))
    nlinarith
  have hm_eq : (σ ^ 2 * L) ^ (1 - p.toReal / 2) = τ ^ (2 - p.toReal) := by
    rw [← hτ2_eq, ← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ_pos.le, Nat.cast_ofNat]; congr 1; ring
  let x : ℝ := τ ^ (-p.toReal)
  have hx_gt1 : 1 < x := by
    dsimp [x]; rw [Real.rpow_neg hτ_pos.le, one_lt_inv₀ (Real.rpow_pos_of_pos hτ_pos _)]
    exact Real.rpow_lt_one hτ_pos.le hτ_lt1 hp
  have hx_le_d : x ≤ (d : ℝ) := (Real.rpow_le_rpow_of_nonpos hσ hτ_ge_σ (by linarith)).trans
    (by rw [Real.rpow_neg hσ.le, inv_le_comm₀ (Real.rpow_pos_of_pos hσ _) hd_pos]
        rwa [← div_le_iff₀' hd_pos, one_div] at hdp_ge1)
  let s : ℕ := min (Nat.floor x) (d / 2)
  have hs1 : 1 ≤ s := le_min (Nat.le_floor (by simpa using hx_gt1.le)) (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hs_le_x : (s : ℝ) ≤ x :=
    le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by linarith))
  have hsa2 : τ ^ (2 - p.toReal) ≤ (s : ℝ) * ((s : ℝ) ^ (-(p.toReal)⁻¹)) ^ 2 := by
    have h1 : τ ^ (2 - p.toReal) = x ^ (1 - 2 / p.toReal) := by
      dsimp [x]; rw [← Real.rpow_mul hτ_pos.le]; congr 1; field_simp [hp.ne']; ring
    have h2p : 1 < 2 * (p.toReal)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_lt_div hp).mpr hp_lt2
    have h2 : (s : ℝ) ^ (1 - 2 / p.toReal) = (s : ℝ) * ((s : ℝ) ^ (-(p.toReal)⁻¹)) ^ 2 := by
      rw [← Real.rpow_natCast ((s : ℝ) ^ _), ← Real.rpow_mul hs_pos.le, Nat.cast_ofNat,
        ← Real.rpow_one_add' hs_pos.le (by linarith)]
      congr 1; ring
    rw [h1, ← h2]
    exact Real.rpow_le_rpow_of_nonpos hs_pos hs_le_x (by linarith [(one_lt_div hp).mpr hp_lt2])
  have hs_log_ge : (s : ℝ) / x * τ ^ (2 - p.toReal) ≤
      σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) := by
    have hlog_ge_L : L ≤ Real.log (Real.exp 1 * d / x) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_eq_mul_inv, show x⁻¹ = τ ^ p.toReal by
        dsimp [x]; rw [Real.rpow_neg hτ_pos.le, inv_inv]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hσ.le hτ_ge_σ hp.le) (by positivity)
    have hx_log : τ ^ (2 - p.toReal) ≤ σ ^ 2 * x * Real.log (Real.exp 1 * d / x) := by
      have hτ_eq : τ ^ (2 - p.toReal) = σ ^ 2 * x * L := by
        rw [show τ ^ (2 - p.toReal) = τ ^ 2 * τ ^ (-p.toReal) by
          rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτ_pos, Nat.cast_ofNat, sub_eq_add_neg],
          hτ2_eq]; ring
      rw [hτ_eq]; exact mul_le_mul_of_nonneg_left hlog_ge_L (by positivity)
    have hlog_s := Real.log_le_log (by positivity : 0 < Real.exp 1 * d / x)
      (div_le_div_of_nonneg_left (by positivity) hs_pos hs_le_x)
    calc (s : ℝ) / x * τ ^ (2 - p.toReal)
        ≤ (s : ℝ) / x * (σ ^ 2 * x * Real.log (Real.exp 1 * d / x)) :=
          mul_le_mul_of_nonneg_left hx_log (by positivity)
      _ = σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / x) := by
          field_simp [hs_pos.ne', (by linarith : x ≠ 0)]
      _ ≤ σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) :=
          mul_le_mul_of_nonneg_left hlog_s (by positivity)
  have hconst := mid_noise_ratio_le rfl hs1 hx_gt1 hx_le_d
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (hardSparse_minimaxMSE_ge_aux hs1 (by omega : s ≤ d) (unitLpBall d p)
      (Real.rpow_pos_of_pos hs_pos _) hσ
      fun _ hy htop ↦ sparse_linfty_mem_unitLpBall hs1 hp0 hptop hy htop)
  rw [hm_eq]; have hc_nn : 0 ≤ cSparse s := by dsimp [cSparse]; split_ifs <;> norm_num
  refine le_min (by nlinarith [hsa2, Real.rpow_nonneg hτ_pos.le (2 - p.toReal)]) ?_
  calc (1 / 868 : ℝ) * τ ^ (2 - p.toReal)
      ≤ cSparse s * ((s : ℝ) / x) * τ ^ (2 - p.toReal) :=
        mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hτ_pos.le _)
    _ ≤ cSparse s * (σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs_log_ge hc_nn
    _ = cSparse s * σ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) := by ring

/-- Minimax lower bound for `unitLpBall d p` when $p \in (0, 2)$ (`0 < p.toReal < 2`), with
explicit universal constant `1 / 868`. -/
theorem minimaxMSE_unitLpBall_lower_lt_two {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp2 : p < 2) {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 868 : ℝ) * controlFn d p σ) ≤ minimaxMSE (unitLpBall d p) σ := by
  have hptop : p ≠ ∞ := (lt_of_lt_of_le hp2 (by simp)).ne
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  by_cases hd1 : d = 1
  · subst hd1
    have hhyp := minimaxMSE_unitLpBall_lower_hypercube (d := 1) le_rfl hp0 hσ
    simp only [Nat.cast_one, hptop, ↓reduceIte, Real.one_rpow, mul_one] at hhyp
    have hctrl_le : controlFn 1 p σ ≤ min (σ ^ 2) 1 := by
      rw [controlFn_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp2)]
      simp only [Nat.cast_one, Real.log_one, add_zero, inv_one, mul_one]
      split_ifs with h1 h2
      · exact le_min h1 le_rfl
      · exfalso; exact h1 (by simpa using h2)
      · exact le_min le_rfl (lt_of_not_ge h1).le
    exact le_trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (by norm_num) hctrl_le (controlFn_pos le_rfl hp0 hσ).le (by norm_num))) hhyp
  · have hd2 : 2 ≤ d := by omega
    by_cases hhi : (1 + Real.log (d : ℝ))⁻¹ ≤ σ ^ 2
    · rw [controlFn_high_noise hp2 hhi]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (hardSparse_minimaxMSE_ge_aux (d := d) (s := 1) le_rfl (by omega)
          (unitLpBall d p) zero_lt_one hσ fun x hx htop ↦
            sparse_linfty_mem_unitLpBall le_rfl hp0 hptop hx (by simpa using htop))
      have hlog1 : 1 ≤ σ ^ 2 * Real.log (Real.exp 1 * d) := by
        rw [Real.log_mul (Real.exp_pos 1).ne' hd_pos.ne', Real.log_exp]
        linarith [(inv_le_iff_one_le_mul₀ (by positivity : 0 < 1 + Real.log (d : ℝ))).mp hhi]
      simp only [Nat.cast_one, one_mul, div_one, cSparse, ↓reduceIte]
      exact le_min (by norm_num) (by nlinarith)
    · push Not at hhi
      by_cases hlo : σ ^ 2 < (d : ℝ) ^ (-(2 / p.toReal))
      · rw [controlFn_low_noise hp2 hhi hlo]
        have hhyp := minimaxMSE_unitLpBall_lower_hypercube hd hp0 hσ
        simp only [hptop, ↓reduceIte] at hhyp
        have hmin : σ ^ 2 * (d : ℝ) ≤ (d : ℝ) ^ (1 - 2 / p.toReal) := by
          have h1 := (mul_lt_mul_of_pos_right hlo hd_pos).le
          rwa [show (d : ℝ) ^ (-(2 / p.toReal)) * (d : ℝ) = (d : ℝ) ^ (1 - 2 / p.toReal) by
            rw [← Real.rpow_add_one hd_pos.ne']; congr 1; ring] at h1
        rw [min_eq_left hmin] at hhyp
        exact le_trans (ENNReal.ofReal_le_ofReal (by gcongr; norm_num)) hhyp
      · push Not at hlo; rw [controlFn_mid_noise hp2 hlo hhi]
        exact mid_noise_lower hd2 hp0 hp2 hσ hlo hhi

/-- Complete minimax lower bound for `unitLpBall d p` for ALL $d \ge 1$, $p \in (0, \infty]$,
and $\sigma > 0$, with explicit constant `c_ℓ = 1 / 868`. -/
theorem minimaxMSE_unitLpBall_lower {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 868 : ℝ) * controlFn d p σ) ≤ minimaxMSE (unitLpBall d p) σ := by
  rcases le_or_gt 2 p with hp2 | hp2
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (minimaxMSE_unitLpBall_lower_two_le hd hp2 hσ)
    exact mul_le_mul_of_nonneg_right (by norm_num) (controlFn_pos hd hp0 hσ).le
  · exact minimaxMSE_unitLpBall_lower_lt_two hd hp0 hp2 hσ

end

end Papers.arxiv_2506_10354
