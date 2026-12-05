module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2509_24173.BlockDesignDefs
public import Papers.arxiv_2509_24173.Defs
public import Papers.arxiv_2509_24173.ExtremalAndFisher
public import Papers.arxiv_2509_24173.ExtremalScores
public import Papers.arxiv_2509_24173.ExtremalULDP
public import Papers.arxiv_2509_24173.SaddleClosedForm
public import Papers.arxiv_2509_24173.SubspaceDecomp
public import Papers.arxiv_2509_24173.UBDDefs

/-!
# Achievability: Score-Based uBD Estimators, Estimation Error, and Communication Efficiency

Formalizes Section VI and Appendix D of `arXiv:2509.24173v1` under standard Lean axioms:

## Main declarations & source correspondence

- Section VI-A, Prop. 10 (`\label{prop:scoreEstLinear}`, ll. 773–779) & Appendix D-A
  (ll. 1213–1300): `expect_projH1_scoreVec_uBDMech`, `expect_projH2_scoreVec_uBDMech`,
  `expect_projH3_scoreVec_uBDMech`, `scoreEstLinear_uBDMech`.
- Section VI-A, Def. 10 (`\label{def:uBDEstimator}`, ll. 784–796): `uBDEstimator1`,
  `uBDEstimator`, `uBDEstimator1_eq_score_formula`, `continuousOn_uBDEstimator1`,
  `isUnbiasedEstimator1_uBDEstimator1`.
- Section VI-B, Prop. 11 (`\label{prop:uBDEstError}`, ll. 801–831) & Appendix D-B/C
  (ll. 1304–1397): `mseAt_uBDEstimator_one_le_distPAlpha`, `mseAt_uBDEstimator_one_distPAlpha`,
  `worstCaseMSE_uBDEstimator_eq_div`, `asymptoticError_uBDEstimator_eq`,
  `worstCaseMSE_uBDEstimator_eq_sSup`, `asymptoticError_uBDEstimator_eq_sSup`.
- Section VI-C, Prop. 13 (`\label{prop:simpleuBDEstInvarOverAlpha}`, ll. 855–872):
  `simpleUBDEstimator1`, `simpleUBDEstimator`, `uBDEstimator1_pointMass_eq_simple`,
  `uBDEstimator1_pointMass_invar_on_support`, `isUnbiasedEstimator1_simpleUBDEstimator1`,
  `asymptoticError_simpleUBD_eq`.
- Section VI-C, Remark 7 (`\label{cor:comm_eff_uBD}`, ll. 900–905): `mechCommCost`,
  `card_mechSupport_uBDMech_pointMass`, `mechCommCost_uBDMech_pointMass_symm`,
  `mechCommCost_uBDMech_completeBD_one`, `card_mechSupport_ge_of_unbiased`,
  `mechCommCost_ge_logb_two_of_unbiased`, `card_mechSupport_ge_of_consistent`,
  `mechCommCost_ge_logb_two_of_consistent`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2509_24173

/-! ### Private Helpers -/

private lemma uBDLayerK_pos {v : ℕ} (j : Fin v) {ε : ℝ} (hε : 0 < ε) :
    0 < (j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ) := by
  have h1 : (j.1 + 1 : ℝ) ≤ v := (by exact_mod_cast j.2)
  have h2 := Real.one_lt_exp_iff.mpr hε; have h3 : (0 : ℝ) < j.1 + 1 := (by positivity); nlinarith

private lemma uBDLayerL_pos {v : ℕ} (hv : 1 ≤ v) (k : ℝ) (hk : 0 ≤ k) {ε α : ℝ} (hε : 0 < ε)
    (hα : 0 ≤ α) : 0 < α * k * (Real.exp ε - 1) + (v : ℝ) := by
  have : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε); positivity

private lemma sum_uBDGamma_lt_one {v : ℕ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} {ε : ℝ} (hε : 0 < ε) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (hFam : IsUBDFamily v t E b r lam) : ∑ y' : ProtOut v, uBDGamma v E b r ε t y' < 1 := by
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have heq : 1 - ∑ y' : ProtOut v, uBDGamma v E b r ε t y' =
      (Real.exp ε - 1) * uldpDenom2 v ε t := by
    rw [one_sub_sum_uBDGamma_eq ε ht hFam, uldpDenom2_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [heq, mul_pos hexp (uldpDenom2_pos ht hε)]

private lemma sum_finset_outputMarginal_mul {w v : ℕ} (hv : 1 ≤ v) {ε : ℝ} {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) (P : Fin w → ℝ) (s : Finset (ProtOut v))
    (f : ProtOut v → ℝ) (c : ℝ) (hf : ∀ yp ∈ s, 0 < uBDGamma v E b r ε t yp → f yp = c) :
    ∑ yp ∈ s, outputMarginal (uBDMech w v E b r ε t) P (Sum.inl yp) * f yp =
      (∑ yp ∈ s, outputMarginal (uBDMech w v E b r ε t) P (Sum.inl yp)) * c := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun yp hyp ↦ ?_
  by_cases hγ : 0 < uBDGamma v E b r ε t yp
  · rw [hf yp hyp hγ]
  · have h0 := le_antisymm (not_lt.mp hγ)
      ((isExtremalULDPGamma_iff.mp (isExtremalULDPGamma_uBDGamma (w := w) hv ε ht hFam)).1 yp)
    have hm : outputMarginal (uBDMech w v E b r ε t) P (Sum.inl yp) = 0 := (by
      rw [outputMarginal_apply]; exact Finset.sum_eq_zero fun x _ ↦ by
        rw [uBDMech_apply_inl, h0]; split_ifs <;> simp)
    rw [hm, zero_mul, zero_mul]

private lemma sum_outputMarginal_uBDMech_inr_eq {w v : ℕ} {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (hFam : IsUBDFamily v t E b r lam) (P : Fin w → ℝ) :
    ∑ x₀ : InvOut w v, outputMarginal (uBDMech w v E b r ε t) P (Sum.inr x₀) =
      nonSensitiveMass w v P * ((Real.exp ε - 1) * uldpDenom2 v ε t) := by
  rw [sum_outputMarginal_uBDMech_inr ε ht hFam P, uldpDenom2_def]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_finset_ite_eq {w : ℕ} {s : Finset (Fin w)} {x : Fin w} (hx : x ∈ s)
    (P : Fin w → ℝ) (a b : ℝ) : ∑ x' ∈ s, P x' * (if x' = x then a else b) =
      a * P x + b * ((∑ x' ∈ s, P x') - P x) := by
  rw [← Finset.add_sum_erase s _ hx]; simp only [↓reduceIte]
  rw [show ∑ x' ∈ s.erase x, P x' * (if x' = x then a else b) = b * ∑ x' ∈ s.erase x, P x' from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' hx' ↦ by
        simp [(Finset.mem_erase.mp hx').1, mul_comm], ← Finset.add_sum_erase s P hx]; ring

private lemma sum_sensitiveSet_eq_fin {w v : ℕ} (hvw : v ≤ w) (f : Fin w → ℝ) :
    ∑ x ∈ sensitiveSet w v, f x = ∑ i : Fin v, f ⟨i.1, Nat.lt_of_lt_of_le i.2 hvw⟩ := by
  rw [show sensitiveSet w v = Finset.map (Fin.castLEEmb hvw) Finset.univ from by
      ext x; simp only [mem_sensitiveSet_iff, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩, Finset.sum_map]; rfl

private lemma sum_fin_ite_mem {v : ℕ} (y : Finset (Fin v)) (a b : ℝ) :
    ∑ i : Fin v, (if i ∈ y then a else b) = (y.card : ℝ) * a + ((v : ℝ) - (y.card : ℝ)) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    show (Finset.univ.filter (· ∈ y)).card = y.card from by simp,
    show (Finset.univ.filter (· ∉ y)).card = v - y.card from by
      rw [show Finset.univ.filter (· ∉ y) = yᶜ from by ext; simp, Finset.card_compl,
        Fintype.card_fin], Nat.cast_sub ((Finset.card_le_univ y).trans (Fintype.card_fin v).le)]

private lemma sum_sensitive_add_nonSensitive {w : ℕ} (v : ℕ) (f : Fin w → ℝ) :
    (∑ x ∈ sensitiveSet w v, f x) + (∑ x ∈ nonSensitiveSet w v, f x) = ∑ x : Fin w, f x := by
  rw [← Finset.sum_union (disjoint_sensitiveSet_nonSensitiveSet w v),
    sensitiveSet_union_nonSensitiveSet]

private lemma sum_sq_ite_lt {w v : ℕ} (hvw : v ≤ w) (a b : ℝ) :
    ∑ x : Fin w, (if x.1 < v then a else b) ^ 2 = (v : ℝ) * a ^ 2 + ((w : ℝ) - v) * b ^ 2 := by
  have h1 : ∑ x ∈ sensitiveSet w v, (if x.1 < v then a else b) ^ 2 = (v : ℝ) * a ^ 2 := by
    rw [show (∑ x ∈ sensitiveSet w v, (if x.1 < v then a else b) ^ 2) =
        ∑ _ ∈ sensitiveSet w v, a ^ 2 from Finset.sum_congr rfl fun x hx ↦ by
          simp [mem_sensitiveSet_iff.mp hx], Finset.sum_const, card_sensitiveSet hvw, nsmul_eq_mul]
  have h2 : ∑ x ∈ nonSensitiveSet w v, (if x.1 < v then a else b) ^ 2 = ((w : ℝ) - v) * b ^ 2 :=
    (by rw [show (∑ x ∈ nonSensitiveSet w v, (if x.1 < v then a else b) ^ 2) =
          ∑ _ ∈ nonSensitiveSet w v, b ^ 2 from Finset.sum_congr rfl fun x hx ↦ by
            simp [Nat.not_lt.mpr (mem_nonSensitiveSet_iff.mp hx)],
        Finset.sum_const, card_nonSensitiveSet hvw, nsmul_eq_mul, Nat.cast_sub hvw])
  rw [← sum_sensitive_add_nonSensitive v, h1, h2]

private lemma sum_nonSens_erase_const {w v : ℕ} (hvw : v < w) (x₀ : InvOut w v)
    (f : Fin w → ℝ) (c : ℝ) (hf : ∀ x ∈ nonSensitiveSet w v, x ≠ x₀.1 → f x = c) :
    ∑ x ∈ nonSensitiveSet w v, f x = f x₀.1 + ((w : ℝ) - (v : ℝ) - 1) * c := by
  have hx₀ : x₀.1 ∈ nonSensitiveSet w v := mem_nonSensitiveSet_iff.mpr x₀.2
  rw [← Finset.add_sum_erase (nonSensitiveSet w v) f hx₀,
    show ∑ x ∈ (nonSensitiveSet w v).erase x₀.1, f x = ((w : ℝ) - v - 1) * c from by
      rw [show ((w : ℝ) - v - 1) = (((nonSensitiveSet w v).erase x₀.1).card : ℝ) from by
          rw [Finset.card_erase_of_mem hx₀, card_nonSensitiveSet hvw.le, Nat.cast_sub (by omega),
            Nat.cast_sub hvw.le, Nat.cast_one], ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx ↦
        hf x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1]

private lemma projH1_eq_zero_of_eq_one (w : ℕ) {v : ℕ} (hv : v = 1) (hw : 1 ≤ w)
    (z : Fin w → ℝ) (x : Fin w) : projH1 w v z x = 0 := by
  subst hv; by_cases hx : x.1 < 1
  · have hx0 : x = ⟨0, hw⟩ := Fin.ext (show x.1 = 0 by omega)
    rw [projH1_of_lt _ hx, show Finset.univ.filter (fun i : Fin w ↦ i.1 < 1) = {⟨0, hw⟩} from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega, Finset.sum_singleton, ← hx0]; simp
  · exact projH1_of_le _ (Nat.not_lt.mp hx)

private lemma projH2_eq_zero_of_sub_eq_one {w v : ℕ} (hvw : v < w) (hwv1 : w - v = 1)
    (z : Fin w → ℝ) (x : Fin w) : projH2 w v z x = 0 := by
  by_cases hx : v ≤ x.1
  · rcases Finset.card_eq_one.mp (by rw [card_nonSensitiveSet hvw.le, hwv1]) with ⟨x₁, hx₁⟩
    have hmem : x ∈ nonSensitiveSet w v := mem_nonSensitiveSet_iff.mpr hx
    rw [hx₁, Finset.mem_singleton] at hmem; subst hmem
    have hwv_r : (w : ℝ) - v = 1 := (by rw [← Nat.cast_sub hvw.le, hwv1, Nat.cast_one])
    rw [projH2_of_le _ hx, ← nonSensitiveSet_def, hx₁, Finset.sum_singleton, hwv_r]; simp
  · exact projH2_of_lt _ (Nat.not_le.mp hx)

private lemma simplexPointMass_ne_last {v k : ℕ} (hk1 : 1 ≤ k) (hkv : k < v) :
    simplexPointMass v ⟨k - 1, by omega⟩ ≠ simplexPointMass v ⟨v - 1, by omega⟩ := by
  intro heq; have h1 := congrFun heq ⟨k - 1, by omega⟩
  simp only [simplexPointMass_apply, ↓reduceIte] at h1; split_ifs at h1 with h2
  · simp only [Fin.ext_iff] at h2; omega
  · norm_num at h1

private lemma sum_sq_block_ge_distPAlpha {w : ℕ} (s : Finset (Fin w)) (P Pβ Pα : Fin w → ℝ)
    (M m a : ℝ) (hsum : ∑ x ∈ s, P x = M) (hcard : (s.card : ℝ) * m = M)
    (hPβ : ∀ x ∈ s, Pβ x = m) (hPα : ∀ x ∈ s, Pα x = a) :
    ∑ x ∈ s, (Pβ x - Pα x) ^ 2 ≤ ∑ x ∈ s, (P x - Pα x) ^ 2 := by
  have h1 : ∀ f : Fin w → ℝ, ∑ x ∈ s, (f x - Pα x) ^ 2 = ∑ x ∈ s, (f x - a) ^ 2 :=
    fun f ↦ Finset.sum_congr rfl fun x hx ↦ by rw [hPα x hx]
  have h0 : ∑ x ∈ s, (P x - m) = 0 :=
    (by rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, hcard, sub_self])
  have hdiff : ∑ x ∈ s, (P x - a) ^ 2 - ∑ _x ∈ s, (m - a) ^ 2 = ∑ x ∈ s, (P x - m) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun x _ ↦
        (by ring : (P x - a) ^ 2 - (m - a) ^ 2 = (P x - m) ^ 2 + 2 * (m - a) * (P x - m)),
      Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero]
  rw [h1 P, h1 Pβ, Finset.sum_congr rfl fun x hx ↦ by rw [hPβ x hx]]
  linarith [Finset.sum_nonneg (s := s) fun x _ ↦ sq_nonneg (P x - m)]

private lemma uBD_layerHitMiss_sum {w v : ℕ} (Q : Fin w → ExtremalOut w v → ℝ) (P : Fin w → ℝ)
    (j : Fin v) (x₀ : Fin v) (a b s : ℝ) :
    (∑ yp ∈ protOutLayerHit v j x₀, outputMarginal Q P (Sum.inl yp)) * (a * s) +
        (∑ yp ∈ protOutLayerMiss v j x₀, outputMarginal Q P (Sum.inl yp)) * (b * s) =
      s * ∑ x' : Fin w, P x' * (a * ∑ yp ∈ protOutLayerHit v j x₀, Q x' (Sum.inl yp) +
        b * ∑ yp ∈ protOutLayerMiss v j x₀, Q x' (Sum.inl yp)) := by
  simp_rw [outputMarginal_apply]
  rw [Finset.sum_comm (s := protOutLayerHit v j x₀), Finset.sum_comm (s := protOutLayerMiss v j x₀),
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x' _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

private lemma ubd_projH3_layer_eq (tj side k e v w α β K L : ℝ) (hw : w ≠ 0) (h1a : 1 - α ≠ 0)
    (hK : K ≠ 0) (hL : L ≠ 0) (hKe : K = k * e + v) (hLe : L = α * k * e + v) :
    (tj * (k * e * β + v) / K) * (side * k * e / (w * L)) +
      (1 - β) * e * (tj * (k / K)) * (-side / (w * (1 - α))) =
      (e / (w * (1 - α)) * (β - α) * side) * (tj * (k / L)) := by
  field_simp [hw, h1a, hK, hL]; rw [hKe, hLe]; ring

private lemma protOutLayerIdx_eq_of_uBDGamma_pos_pointMass {v : ℕ} {i₀ : Fin v}
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} {ε : ℝ} {t : Fin v → ℝ}
    (ht : t = simplexPointMass v i₀) (ht_mem : t ∈ probSimplex v) (hFam : IsUBDFamily v t E b r lam)
    {yp : ProtOut v} (hγ : 0 < uBDGamma v E b r ε t yp) :
    yp.1 ∈ E i₀ ∧ protOutLayerIdx yp = i₀ := by
  have hpos := (uBDGamma_pos_iff ε ht_mem hFam yp).mp hγ
  have hidx : protOutLayerIdx yp = i₀ := by
    by_contra hne
    have : t (protOutLayerIdx yp) = 0 := by rw [ht, simplexPointMass_apply]; simp [hne]
    linarith [hpos.2]
  exact ⟨hidx ▸ hpos.1, hidx⟩

private noncomputable def supportEvalMap {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (S : Finset Y) :
    (Fin w → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun c y := ∑ x : Fin w, c x * Q x y.1
  map_add' c₁ c₂ := by ext y; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by ext y; simp [mul_assoc, Finset.mul_sum]

/-! ### Section 1: Score-Vector Linear Expectation Identities (Proposition 10) -/

/-- $\mathcal{H}_1$ expectation identity in Proposition 10 (`prop:scoreEstLinear`). -/
theorem expect_projH1_scoreVec_uBDMech {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) (P : Fin w → ℝ) (x : Fin w) :
    ∑ y : ExtremalOut w v, outputMarginal (uBDMech w v E b r ε t) P y *
        projH1 w v (scoreVec (uBDMech w v E b r ε t) (distPAlpha w v α) y) x =
      ((v : ℝ) - 1) / uldpM1 v ε α t * projH1 w v (P - distPAlpha w v α) x := by
  let Q := uBDMech w v E b r ε t; let Pα := distPAlpha w v α
  have hinv : ∑ x₀ : InvOut w v, outputMarginal Q P (Sum.inr x₀) *
      projH1 w v (scoreVec Q Pα (Sum.inr x₀)) x = 0 := Finset.sum_eq_zero fun x₀ _ ↦ by
    simp [Q, Pα, uBDMech_def, projH1_scoreVec_extremalULDPMech_inr]
  rw [Fintype.sum_sum_type, hinv, add_zero]; by_cases hx : x.1 < v
  · by_cases hv1 : v = 1
    · simp_rw [projH1_eq_zero_of_eq_one w hv1 (by omega)]; simp
    · have hv2 : 2 ≤ v := (by omega); have hα0 := hα.1.le; let x₀ : Fin v := ⟨x.1, hx⟩
      have hv1_ne : (v : ℝ) - 1 ≠ 0 := by linarith [show (1 : ℝ) < v from by exact_mod_cast hv2]
      have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
      have hlayer : ∀ j : Fin v, ∑ yp ∈ protOutLayer v j, outputMarginal Q P (Sum.inl yp) *
            projH1 w v (scoreVec Q Pα (Sum.inl yp)) x = (v : ℝ) * (Real.exp ε - 1) ^ 2 /
          ((v : ℝ) - 1) * (t j * ((j.1 + 1 : ℝ) * ((v : ℝ) - (j.1 + 1 : ℝ)) /
            ((α * (j.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) *
              ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ))))) *
          projH1 w v (P - Pα) x := fun j ↦ by
        let k : ℝ := j.1 + 1; let L : ℝ := α * k * (Real.exp ε - 1) + v
        let K : ℝ := k * Real.exp ε + v - k
        have hL_ne := (uBDLayerL_pos hv k (by positivity) hε hα0).ne'
        have hK_ne := (uBDLayerK_pos j hε).ne'
        have hL' : (v : ℝ) + k * Real.exp ε * α - k * α ≠ 0 :=
          fun h ↦ hL_ne (by linear_combination h)
        have hhit := sum_finset_outputMarginal_mul (ε := ε) hv ht hFam P (protOutLayerHit v j x₀)
          (fun yp ↦ projH1 w v (scoreVec Q Pα (Sum.inl yp)) x)
          (((v : ℝ) - k) * ((Real.exp ε - 1) / L)) fun yp hyp hγ ↦ by
          have hcr : (yp.1.card : ℝ) = k :=
            (by dsimp only [k]; exact_mod_cast (mem_protOutLayerHit_iff.mp hyp).1)
          have hx₀ : (⟨x.1, hx⟩ : Fin v) ∈ yp.1 := (mem_protOutLayerHit_iff.mp hyp).2
          dsimp only [Q, Pα, L]
          rw [uBDMech_def, projH1_scoreVec_extremalULDPMech_inl hv hvw hε.le hα0 hγ x]
          simp only [hx, ↓reduceDIte, hx₀, ↓reduceIte, hcr]; field_simp [hL', hL_ne]
        have hmiss := sum_finset_outputMarginal_mul (ε := ε) hv ht hFam P
          (protOutLayerMiss v j x₀) (fun yp ↦ projH1 w v (scoreVec Q Pα (Sum.inl yp)) x)
          ((-k) * ((Real.exp ε - 1) / L)) fun yp hyp hγ ↦ by
          have hcr : (yp.1.card : ℝ) = k :=
            (by dsimp only [k]; exact_mod_cast (mem_protOutLayerMiss_iff.mp hyp).1)
          have hx₀ : (⟨x.1, hx⟩ : Fin v) ∉ yp.1 := (mem_protOutLayerMiss_iff.mp hyp).2
          dsimp only [Q, Pα, L]
          rw [uBDMech_def, projH1_scoreVec_extremalULDPMech_inl hv hvw hε.le hα0 hγ x]
          simp only [hx, ↓reduceDIte, hx₀, ↓reduceIte, hcr]; field_simp [hL', hL_ne]
        have hns : ∑ x' ∈ nonSensitiveSet w v, P x' * (((v : ℝ) - k) *
            ∑ yp ∈ protOutLayerHit v j x₀, Q x' (Sum.inl yp) + (-k) *
            ∑ yp ∈ protOutLayerMiss v j x₀, Q x' (Sum.inl yp)) = 0 :=
          Finset.sum_eq_zero fun x' hx' ↦ by
            dsimp only [Q]; rw [sum_uBDMech_layerHit_nonSens ε hFam j x₀
              (mem_nonSensitiveSet_iff.mp hx'), sum_uBDMech_layerMiss_nonSens ε hFam j x₀
              (mem_nonSensitiveSet_iff.mp hx')]; dsimp only [k, K]; ring
        have hsens : ∑ x' ∈ sensitiveSet w v, P x' * (((v : ℝ) - k) *
            ∑ yp ∈ protOutLayerHit v j x₀, Q x' (Sum.inl yp) + (-k) *
            ∑ yp ∈ protOutLayerMiss v j x₀, Q x' (Sum.inl yp)) =
            (t j * k * ((v : ℝ) - k) * (Real.exp ε - 1) / (((v : ℝ) - 1) * K)) *
              ((v : ℝ) * (P x - sensitiveMass w v P / v)) := by
          let c := t j * k * ((v : ℝ) - k) * (Real.exp ε - 1)
          have hterm : ∀ x' ∈ sensitiveSet w v, P x' * (((v : ℝ) - k) *
                ∑ yp ∈ protOutLayerHit v j x₀, Q x' (Sum.inl yp) + (-k) *
                ∑ yp ∈ protOutLayerMiss v j x₀, Q x' (Sum.inl yp)) =
              P x' * (if x' = x then c / K else -(c / (((v : ℝ) - 1) * K))) := fun x' hx' ↦ by
            let x₁ : Fin v := ⟨x'.1, mem_sensitiveSet_iff.mp hx'⟩; by_cases heq : x' = x
            · simp only [heq, ↓reduceIte]; dsimp only [Q, c]
              rw [show x = Fin.castLE hvw.le x₀ from Fin.ext rfl, sum_uBDMech_layerHit_self hvw.le
                ε hFam j x₀, sum_uBDMech_layerMiss_self hvw.le ε hFam j x₀]
              dsimp only [k, K]; field_simp [hK_ne]; ring
            · simp only [heq, ↓reduceIte]; dsimp only [Q, c]
              have hne : x₀ ≠ x₁ := fun h ↦ heq (Fin.ext (congrArg Fin.val h).symm)
              rw [show x' = Fin.castLE hvw.le x₁ from Fin.ext rfl, sum_uBDMech_layerHit_ne hvw.le
                ε hFam j hne, sum_uBDMech_layerMiss_ne hvw.le ε hFam j hne]
              dsimp only [k, K]; field_simp [hv1_ne, hK_ne]; ring
          rw [Finset.sum_congr rfl hterm, sum_finset_ite_eq (mem_sensitiveSet_iff.mpr hx),
            ← sensitiveMass_def]; dsimp only [c]; field_simp [hv1_ne, hK_ne]; ring
        rw [← sum_protOutLayerHit_add_miss v j x₀, hhit, hmiss, uBD_layerHitMiss_sum,
          ← sum_sensitive_add_nonSensitive v, hns, add_zero, hsens,
          projH1_sub_distPAlpha hv hvw.le P α x]
        simp only [hx, ↓reduceIte, ← sensitiveSet_def, ← sensitiveMass_def]
        dsimp only [k, L, K]; field_simp [hv1_ne, hL_ne, hK_ne]
      rw [sum_protOut_eq_sum_protOutLayer, Finset.sum_congr rfl fun j _ ↦ hlayer j,
        ← Finset.sum_mul, ← Finset.mul_sum, ← uldpDenom1_def]
      by_cases ht_eq : t = simplexPointMass v ⟨v - 1, by omega⟩
      · simp [uldpM1_def, hv1, (uldpDenom1_eq_zero_iff hv ht hε hα0).mpr ht_eq]
      · have hd1_ne := ((uldpDenom1_pos_iff hv2 ht hε hα0).mpr ht_eq).ne'
        rw [uldpM1_def]; simp only [hv1, ↓reduceIte]; field_simp [hv1_ne, hd1_ne]; ring
  · rw [projH1_sub_distPAlpha hv hvw.le P α x]; simp only [hx, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun yp _ ↦ by simp [projH1_of_le _ (Nat.not_lt.mp hx)]

/-- $\mathcal{H}_2$ expectation identity in Proposition 10 (`prop:scoreEstLinear`). -/
theorem expect_projH2_scoreVec_uBDMech {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) (P : Fin w → ℝ) (x : Fin w) :
    ∑ y : ExtremalOut w v, outputMarginal (uBDMech w v E b r ε t) P y *
        projH2 w v (scoreVec (uBDMech w v E b r ε t) (distPAlpha w v α) y) x =
      ((w : ℝ) - (v : ℝ) - 1) / uldpM2 w v ε α t * projH2 w v (P - distPAlpha w v α) x := by
  have _ := hv; let Q := uBDMech w v E b r ε t; let Pα := distPAlpha w v α
  have hprot : ∑ yp : ProtOut v, outputMarginal Q P (Sum.inl yp) *
      projH2 w v (scoreVec Q Pα (Sum.inl yp)) x = 0 := Finset.sum_eq_zero fun yp _ ↦ by
    simp [Q, Pα, uBDMech_def, projH2_scoreVec_extremalULDPMech_inl]
  rw [Fintype.sum_sum_type, hprot, zero_add]; by_cases hx : v ≤ x.1
  · have hwv_pos : (0 : ℝ) < w - v := sub_pos.mpr (Nat.cast_lt.mpr hvw)
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2; have hγsum := sum_uBDGamma_lt_one hε ht hFam
    have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    have hd2_pos := uldpDenom2_pos ht hε
    have hd2_mul : (∑ j : Fin v, t j * ((j.1 + 1 : ℝ) * (Real.exp ε - 1)) /
        ((j.1 + 1 : ℝ) * Real.exp ε + v - (j.1 + 1 : ℝ))) = (Real.exp ε - 1) * uldpDenom2 v ε t :=
      (by rw [uldpDenom2_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring)
    have hterm : ∀ x₀ : InvOut w v, outputMarginal Q P (Sum.inr x₀) *
          projH2 w v (scoreVec Q Pα (Sum.inr x₀)) x = ((Real.exp ε - 1) * uldpDenom2 v ε t /
          (1 - α)) * (P x₀.1 * (if x₀.1 = x then (w : ℝ) - v - 1 else -1)) := fun x₀ ↦ by
      dsimp only [Q, Pα]; rw [outputMarginal_uBDMech_inr ε ht hFam P x₀, hd2_mul, uBDMech_def,
        projH2_scoreVec_extremalULDPMech_inr hvw ε hα.2 hγsum x₀ x]
      simp only [Nat.not_lt.mpr hx, ↓reduceIte, eq_comm (a := x)]; split_ifs <;> field_simp
    have hinv : ∑ x₀ : InvOut w v, P x₀.1 * (if x₀.1 = x then (w : ℝ) - v - 1 else -1) =
        ∑ x' ∈ nonSensitiveSet w v, P x' * (if x' = x then (w : ℝ) - v - 1 else -1) :=
      Finset.sum_bij (fun x₀ _ ↦ x₀.1) (fun x₀ _ ↦ mem_nonSensitiveSet_iff.mpr x₀.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x' hx' ↦ ⟨⟨x', mem_nonSensitiveSet_iff.mp hx'⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl fun x₀ _ ↦ hterm x₀, ← Finset.mul_sum, hinv,
      sum_finset_ite_eq (mem_nonSensitiveSet_iff.mpr hx), ← nonSensitiveMass_def,
      projH2_sub_distPAlpha hvw P α x]
    simp only [hx, ↓reduceIte, ← nonSensitiveSet_def, ← nonSensitiveMass_def]
    by_cases hwv1 : w - v = 1
    · have hwv_r : (w : ℝ) - v = 1 :=
        (by linarith [show (w : ℝ) = v + 1 from by exact_mod_cast (by omega : w = v + 1)])
      have hsub := projH2_eq_zero_of_sub_eq_one hvw hwv1 (P - Pα) x
      rw [projH2_sub_distPAlpha hvw P α x] at hsub
      simp only [hx, ↓reduceIte, ← nonSensitiveSet_def, ← nonSensitiveMass_def, hwv_r,
        div_one] at hsub
      rw [show (w : ℝ) - v - 1 = 0 by linarith, show nonSensitiveMass w v P - P x = 0 by linarith]
      simp [hwv_r, hsub]
    · have hwv1_ne : (w : ℝ) - v - 1 ≠ 0 :=
        (by linarith [show (v : ℝ) + 1 < w from by exact_mod_cast (by omega : v + 1 < w)])
      rw [uldpM2_def]; field_simp [hd2_pos.ne', hwv1_ne]; ring
  · rw [projH2_sub_distPAlpha hvw P α x]; simp only [hx, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun x₀ _ ↦ by simp [projH2_of_lt _ (Nat.not_le.mp hx)]

/-- $\mathcal{H}_3$ expectation identity in Proposition 10 (`prop:scoreEstLinear`). -/
theorem expect_projH3_scoreVec_uBDMech {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) {P : Fin w → ℝ} (hP : P ∈ probSimplex w) (x : Fin w) :
    ∑ y : ExtremalOut w v, outputMarginal (uBDMech w v E b r ε t) P y *
        projH3 w v (scoreVec (uBDMech w v E b r ε t) (distPAlpha w v α) y) x =
      (1 / uldpM3 w v ε α t) * projH3 w v (P - distPAlpha w v α) x := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv; have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < w - v := sub_pos.mpr (Nat.cast_lt.mpr hvw)
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hγsum := sum_uBDGamma_lt_one hε ht hFam; have hd3_pos := uldpDenom3_pos ht hε hα.1.le
  let β : ℝ := sensitiveMass w v P; let side : ℝ := if x.1 < v then (w : ℝ) - v else -(v : ℝ)
  have hns : nonSensitiveMass w v P = 1 - β :=
    (by have := sensitiveMass_add_nonSensitiveMass_eq_one (v := v) hP; dsimp only [β]; linarith)
  have hinv_c : ∀ x₀ : InvOut w v, projH3 w v (scoreVec (uBDMech w v E b r ε t) (distPAlpha w v α)
      (Sum.inr x₀)) x = -side / (w * (1 - α)) := fun x₀ ↦ by
    rw [uBDMech_def, projH3_scoreVec_extremalULDPMech_inr hvw ε hα.2 hγsum x₀ x]
    by_cases hx : x.1 < v <;> simp only [side, hx, ↓reduceIte]; ring
  have hinv : ∑ x₀ : InvOut w v, outputMarginal (uBDMech w v E b r ε t) P (Sum.inr x₀) *
      projH3 w v (scoreVec (uBDMech w v E b r ε t) (distPAlpha w v α) (Sum.inr x₀)) x =
      (1 - β) * (Real.exp ε - 1) * uldpDenom2 v ε t * (-side / (w * (1 - α))) := by
    rw [Finset.sum_congr rfl fun x₀ _ ↦ congrArg _ (hinv_c x₀), ← Finset.sum_mul,
      sum_outputMarginal_uBDMech_inr_eq ε ht hFam P, hns]; ring
  have hlayer : ∀ j : Fin v, ∑ yp ∈ protOutLayer v j,
      outputMarginal (uBDMech w v E b r ε t) P (Sum.inl yp) *
        projH3 w v (scoreVec (uBDMech w v E b r ε t) (distPAlpha w v α) (Sum.inl yp)) x =
      (t j * ((j.1 + 1 : ℝ) * (Real.exp ε - 1) * β + v) /
        ((j.1 + 1 : ℝ) * Real.exp ε + v - (j.1 + 1 : ℝ))) * (side * (j.1 + 1 : ℝ) *
        (Real.exp ε - 1) / (w * (α * (j.1 + 1 : ℝ) * (Real.exp ε - 1) + v))) := fun j ↦ by
    rw [sum_finset_outputMarginal_mul hv ht hFam P (protOutLayer v j) _
        (side * (j.1 + 1 : ℝ) * (Real.exp ε - 1) /
          (w * (α * (j.1 + 1 : ℝ) * (Real.exp ε - 1) + v))) fun yp hyp hγ ↦ by
        have hc : (yp.1.card : ℝ) = j.1 + 1 := (by exact_mod_cast mem_protOutLayer_iff.mp hyp)
        rw [uBDMech_def, projH3_scoreVec_extremalULDPMech_inl hv hvw hε.le hα.1.le hγ x, hc]
        by_cases hx : x.1 < v <;> simp only [side, hx, ↓reduceIte] <;> ring,
      outputMarginal_uBDMech_layer ε hFam hP j]
  have hrhs : projH3 w v (P - distPAlpha w v α) x = side * (β - α) / (v * (w - v)) := by
    rw [projH3_sub_distPAlpha hv hvw hP α x, ← sensitiveSet_def, ← sensitiveMass_def]
    by_cases hx : x.1 < v <;>
      (simp only [side, β, hx, ↓reduceIte]; field_simp [hv_pos.ne', hwv_pos.ne'])
  rw [Fintype.sum_sum_type, sum_protOut_eq_sum_protOutLayer, hinv,
    Finset.sum_congr rfl fun j _ ↦ hlayer j, uldpDenom2_def, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  have hsum : ∑ j : Fin v, ((t j * ((j.1 + 1 : ℝ) * (Real.exp ε - 1) * β + v) /
        ((j.1 + 1 : ℝ) * Real.exp ε + v - (j.1 + 1 : ℝ))) * (side * (j.1 + 1 : ℝ) *
          (Real.exp ε - 1) / (w * (α * (j.1 + 1 : ℝ) * (Real.exp ε - 1) + v))) +
        (1 - β) * (Real.exp ε - 1) * (t j * ((j.1 + 1 : ℝ) /
          ((j.1 + 1 : ℝ) * Real.exp ε + v - (j.1 + 1 : ℝ)))) * (-side / (w * (1 - α)))) =
      ((Real.exp ε - 1) / (w * (1 - α)) * (β - α) * side) * uldpDenom3 v ε α t := by
    rw [uldpDenom3_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ ubd_projH3_layer_eq (t j) side (j.1 + 1 : ℝ)
      (Real.exp ε - 1) v w α β ((j.1 + 1 : ℝ) * Real.exp ε + v - (j.1 + 1 : ℝ))
      (α * (j.1 + 1 : ℝ) * (Real.exp ε - 1) + v) hw_pos.ne' h1α_pos.ne'
      (uBDLayerK_pos j hε).ne' (uBDLayerL_pos hv (j.1 + 1 : ℝ) (by positivity) hε hα.1.le).ne'
      (by ring) rfl
  rw [hsum, hrhs, uldpM3_def]; field_simp [hd3_pos.ne']

/-- **Proposition 10 (`prop:scoreEstLinear`)**: coordinatewise expectation ($i = 1, 2, 3$). -/
theorem scoreEstLinear_uBDMech {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ} (hε : 0 < ε)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) {P : Fin w → ℝ} (hP : P ∈ probSimplex w) (x : Fin w) :
    (∑ y : ExtremalOut w v, outputMarginal (uBDMech w v E b r ε t) P y *
        projH1 w v (scoreVec (uBDMech w v E b r ε t) (distPAlpha w v α) y) x =
      ((v : ℝ) - 1) / uldpM1 v ε α t * projH1 w v (P - distPAlpha w v α) x) ∧
    (∑ y : ExtremalOut w v, outputMarginal (uBDMech w v E b r ε t) P y *
        projH2 w v (scoreVec (uBDMech w v E b r ε t) (distPAlpha w v α) y) x =
      ((w : ℝ) - (v : ℝ) - 1) / uldpM2 w v ε α t * projH2 w v (P - distPAlpha w v α) x) ∧
    (∑ y : ExtremalOut w v, outputMarginal (uBDMech w v E b r ε t) P y *
        projH3 w v (scoreVec (uBDMech w v E b r ε t) (distPAlpha w v α) y) x =
      (1 / uldpM3 w v ε α t) * projH3 w v (P - distPAlpha w v α) x) :=
  ⟨expect_projH1_scoreVec_uBDMech hv hvw hε hα ht hFam P x,
   expect_projH2_scoreVec_uBDMech hv hvw hε hα ht hFam P x,
   expect_projH3_scoreVec_uBDMech hv hvw hε hα ht hFam hP x⟩

/-! ### Section 2: Score-Based uBD Estimator (Definition 10) -/

private noncomputable def uBDEstComp1 (v : ℕ) (E : Fin v → Finset (Finset (Fin v)))
    (b r : Fin v → ℕ) (ε α : ℝ) (t : Fin v → ℝ) {w : ℕ} (y : ExtremalOut w v) (x : Fin w) : ℝ :=
  match y with
  | Sum.inl yp => if 0 < uBDGamma v E b r ε t yp then
      let k : ℝ := yp.1.card; let Lk : ℝ := α * k * (Real.exp ε - 1) + v
      if hx : x.1 < v then if v = 1 then 0 else if ⟨x.1, hx⟩ ∈ yp.1 then
          ((v : ℝ) - 1) * (v - k) / (v * (Real.exp ε - 1) * uldpDenom1 v ε α t * Lk)
        else -(((v : ℝ) - 1) * k / (v * (Real.exp ε - 1) * uldpDenom1 v ε α t * Lk))
      else 0 else 0
  | Sum.inr _ => 0

private noncomputable def uBDEstComp2 (w v : ℕ) (ε : ℝ) (t : Fin v → ℝ) (y : ExtremalOut w v)
    (x : Fin w) : ℝ :=
  match y with
  | Sum.inl _ => 0
  | Sum.inr x₀ => if v ≤ x.1 then (if x = x₀.1 then (w : ℝ) - v - 1 else -1) /
      (((w : ℝ) - v) * (Real.exp ε - 1) * uldpDenom2 v ε t) else 0

private noncomputable def uBDEstComp3 (w v : ℕ) (E : Fin v → Finset (Finset (Fin v)))
    (b r : Fin v → ℕ) (ε α : ℝ) (t : Fin v → ℝ) (y : ExtremalOut w v) (x : Fin w) : ℝ :=
  match y with
  | Sum.inl yp => if 0 < uBDGamma v E b r ε t yp then
      let k : ℝ := yp.1.card; let Lk : ℝ := α * k * (Real.exp ε - 1) + v
      if x.1 < v then (1 - α) * k / (v * uldpDenom3 v ε α t * Lk)
      else -((1 - α) * k / (((w : ℝ) - v) * uldpDenom3 v ε α t * Lk)) else 0
  | Sum.inr _ => if x.1 < v then -(1 / (v * (Real.exp ε - 1) * uldpDenom3 v ε α t))
    else 1 / (((w : ℝ) - v) * (Real.exp ε - 1) * uldpDenom3 v ε α t)

/-- One-sample uBD estimator $\hat{P}^{(\alpha)}_1$ (Def. 10, `def:uBDEstimator`),
valid on $\alpha \in [0, 1]$. -/
noncomputable def uBDEstimator1 (w v : ℕ) (E : Fin v → Finset (Finset (Fin v)))
    (b r : Fin v → ℕ) (ε α : ℝ) (t : Fin v → ℝ) (y : ExtremalOut w v) (x : Fin w) : ℝ :=
  distPAlpha w v α x + uBDEstComp1 v E b r ε α t y x + uBDEstComp2 w v ε t y x +
    uBDEstComp3 w v E b r ε α t y x

/-- Evaluation of `uBDEstimator1` on a protected output `Sum.inl yp`. -/
@[simp, grind =] lemma uBDEstimator1_apply_inl (w v : ℕ) (E : Fin v → Finset (Finset (Fin v)))
    (b r : Fin v → ℕ) (ε α : ℝ) (t : Fin v → ℝ) (yp : ProtOut v) (x : Fin w) :
    uBDEstimator1 w v E b r ε α t (Sum.inl yp) x = if 0 < uBDGamma v E b r ε t yp then
        let k : ℝ := (yp.1.card : ℝ); let Lk : ℝ := α * k * (Real.exp ε - 1) + (v : ℝ)
        if hx : x.1 < v then α / (v : ℝ) + (if v = 1 then 0
            else if ⟨x.1, hx⟩ ∈ yp.1 then ((v : ℝ) - 1) * ((v : ℝ) - k) /
              ((v : ℝ) * (Real.exp ε - 1) * uldpDenom1 v ε α t * Lk)
            else -(((v : ℝ) - 1) * k / ((v : ℝ) * (Real.exp ε - 1) * uldpDenom1 v ε α t * Lk))) +
          (1 - α) * k / ((v : ℝ) * uldpDenom3 v ε α t * Lk)
        else (1 - α) / ((w : ℝ) - (v : ℝ)) -
          (1 - α) * k / (((w : ℝ) - (v : ℝ)) * uldpDenom3 v ε α t * Lk)
      else distPAlpha w v α x := by
  unfold uBDEstimator1 uBDEstComp1 uBDEstComp2 uBDEstComp3
  by_cases hγ : 0 < uBDGamma v E b r ε t yp
  · by_cases hx : x.1 < v
    · simp only [hγ, ↓reduceIte, hx, ↓reduceDIte, distPAlpha_of_lt α hx]; split_ifs <;> ring
    · simp only [hγ, ↓reduceIte, hx, ↓reduceDIte, distPAlpha_of_le α (Nat.not_lt.mp hx)]; ring
  · simp only [hγ, ↓reduceIte]; ring

/-- Evaluation of `uBDEstimator1` on an invertible output `Sum.inr x₀`. -/
@[simp, grind =] lemma uBDEstimator1_apply_inr (w v : ℕ) (E : Fin v → Finset (Finset (Fin v)))
    (b r : Fin v → ℕ) (ε α : ℝ) (t : Fin v → ℝ) (x₀ : InvOut w v) (x : Fin w) :
    uBDEstimator1 w v E b r ε α t (Sum.inr x₀) x =
      if x.1 < v then α / (v : ℝ) - 1 / ((v : ℝ) * (Real.exp ε - 1) * uldpDenom3 v ε α t)
      else (1 - α) / ((w : ℝ) - (v : ℝ)) + (if x = x₀.1 then (w : ℝ) - (v : ℝ) - 1 else -1) /
          (((w : ℝ) - (v : ℝ)) * (Real.exp ε - 1) * uldpDenom2 v ε t) +
        1 / (((w : ℝ) - (v : ℝ)) * (Real.exp ε - 1) * uldpDenom3 v ε α t) := by
  unfold uBDEstimator1 uBDEstComp1 uBDEstComp2 uBDEstComp3; by_cases hx : x.1 < v
  · simp only [hx, Nat.not_le_of_gt hx, ↓reduceIte, distPAlpha_of_lt α hx]; ring
  · simp only [hx, Nat.not_lt.mp hx, ↓reduceIte, distPAlpha_of_le α (Nat.not_lt.mp hx)]; ring

/-- Empirical-average $n$-sample uBD estimator sequence $\hat{P}^{(\alpha)}_n$ (Definition 10). -/
noncomputable def uBDEstimator (w v : ℕ) (E : Fin v → Finset (Finset (Fin v))) (b r : Fin v → ℕ)
    (ε α : ℝ) (t : Fin v → ℝ) (n : ℕ) : (Fin n → ExtremalOut w v) → Fin w → ℝ :=
  empAvgEstimator (uBDEstimator1 w v E b r ε α t) n

/-- Definitional unfolding of `uBDEstimator`. -/
lemma uBDEstimator_def (w v : ℕ) (E : Fin v → Finset (Finset (Fin v))) (b r : Fin v → ℕ)
    (ε α : ℝ) (t : Fin v → ℝ) (n : ℕ) :
    uBDEstimator w v E b r ε α t n = empAvgEstimator (uBDEstimator1 w v E b r ε α t) n := by rfl

/-- Pointwise evaluation of `uBDEstimator`. -/
@[simp, grind =] lemma uBDEstimator_apply (w v : ℕ) (E : Fin v → Finset (Finset (Fin v)))
    (b r : Fin v → ℕ) (ε α : ℝ) (t : Fin v → ℝ) (n : ℕ) (yn : Fin n → ExtremalOut w v)
    (x : Fin w) : uBDEstimator w v E b r ε α t n yn x =
      empAvgEstimator (uBDEstimator1 w v E b r ε α t) n yn x := by rfl

/-- Faithfulness to Definition 10(i) (`eq:uBDEstimator`) for $\alpha \in (0, 1)$. -/
theorem uBDEstimator1_eq_score_formula {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} (hFam : IsUBDFamily v t E b r lam)
    (y : ExtremalOut w v) (x : Fin w) : let Q := uBDMech w v E b r ε t; let Pα := distPAlpha w v α
    uBDEstimator1 w v E b r ε α t y x = Pα x +
      (if v = 1 then 0 else uldpM1 v ε α t / ((v : ℝ) - 1) * projH1 w v (scoreVec Q Pα y) x) +
      (if w - v = 1 then 0 else uldpM2 w v ε α t / ((w : ℝ) - (v : ℝ) - 1) *
        projH2 w v (scoreVec Q Pα y) x) + uldpM3 w v ε α t * projH3 w v (scoreVec Q Pα y) x := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < w - v := sub_pos.mpr (Nat.cast_lt.mpr hvw)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2; have hγsum := sum_uBDGamma_lt_one hε ht hFam
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hd2_ne := (uldpDenom2_pos ht hε).ne'; have hd3_ne := (uldpDenom3_pos ht hε hα.1.le).ne'
  unfold uBDEstimator1 uBDEstComp1 uBDEstComp2 uBDEstComp3; cases y with
  | inl yp =>
    by_cases hγ : 0 < uBDGamma v E b r ε t yp
    · simp only [hγ, ↓reduceIte, uBDMech_def]
      rw [projH1_scoreVec_extremalULDPMech_inl hv hvw hε.le hα.1.le hγ x,
        projH2_scoreVec_extremalULDPMech_inl, Pi.zero_apply, mul_zero,
        projH3_scoreVec_extremalULDPMech_inl hv hvw hε.le hα.1.le hγ x]
      simp only [ite_self, add_zero]; by_cases hx : x.1 < v
      · simp only [hx, ↓reduceDIte, ↓reduceIte, uldpM3_def]; by_cases hv1 : v = 1
        · have : (0 : ℝ) < (w : ℝ) - 1 := by simpa [hv1] using hwv_pos
          simp only [hv1, ↓reduceIte, add_zero, Nat.cast_one]; field_simp [hd3_ne]
        · have hv2 : 2 ≤ v := (by omega)
          have hv1_ne : (v : ℝ) - 1 ≠ 0 := by linarith [show (1 : ℝ) < v from by exact_mod_cast hv2]
          have hd1_ne := ((uldpDenom1_pos_iff hv2 ht hε hα.1.le).mpr (ht_ne hv2)).ne'
          simp only [hv1, ↓reduceIte, uldpM1_def]; by_cases hmem : ⟨x.1, hx⟩ ∈ yp.1 <;>
            (simp only [hmem, ↓reduceIte]; field_simp [hv1_ne, hd1_ne, hd3_ne])
      · simp only [hx, ↓reduceDIte, ↓reduceIte, mul_zero, uldpM3_def]
        split_ifs <;> field_simp [hd3_ne]
    · have hγ0 := le_antisymm (not_lt.mp hγ)
        ((isExtremalULDPGamma_iff.mp (isExtremalULDPGamma_uBDGamma (w := w) hv ε ht hFam)).1 yp)
      have hscore0 : scoreVec (uBDMech w v E b r ε t) (distPAlpha w v α) (Sum.inl yp) = 0 :=
        (by ext x'; rw [scoreVec_apply, uBDMech_apply_inl, hγ0]; split_ifs <;> simp)
      simp only [hγ, ↓reduceIte, hscore0, projH1_zero, projH2_zero, projH3_zero, Pi.zero_apply,
        mul_zero, add_zero, ite_self]
  | inr x₀ =>
    simp only [uBDMech_def]; rw [projH1_scoreVec_extremalULDPMech_inr, Pi.zero_apply, mul_zero,
      projH2_scoreVec_extremalULDPMech_inr hvw ε hα.2 hγsum x₀ x,
      projH3_scoreVec_extremalULDPMech_inr hvw ε hα.2 hγsum x₀ x]
    by_cases hx : x.1 < v
    · simp only [hx, Nat.not_le_of_gt hx, ↓reduceIte, ite_self, uldpM3_def, mul_zero, add_zero]
      field_simp [hd3_ne]
    · simp only [hx, Nat.not_lt.mp hx, ↓reduceIte, ite_self, uldpM2_def, uldpM3_def]
      by_cases hwv1 : w - v = 1
      · have hxx₀ : x = x₀.1 := Fin.ext (by have := x.2; have := x₀.2; omega)
        have hwv1_r : (w : ℝ) - v - 1 = 0 :=
          (by linarith [show (w : ℝ) = (v : ℝ) + 1 from by exact_mod_cast (by omega : w = v + 1)])
        simp only [hwv1, ↓reduceIte, hxx₀, hwv1_r, zero_div, add_zero]; field_simp [hd3_ne]
      · have hwv1_ne : (w : ℝ) - v - 1 ≠ 0 :=
          (by linarith [show (v : ℝ) + 1 < w from by exact_mod_cast (by omega : v + 1 < w)])
        simp only [hwv1, ↓reduceIte]; by_cases hxx₀ : x = x₀.1 <;>
          (simp only [hxx₀, ↓reduceIte]; field_simp [hwv1_ne, hd2_ne, hd3_ne])

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun a ↦ ∑ i ∈ t, f i a) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_uBDLinear (v : ℕ) (ε k : ℝ) :
    ContinuousOn (fun a ↦ a * k * (Real.exp ε - 1) + (v : ℝ)) (Set.Icc (0 : ℝ) 1) :=
  ((continuousOn_id.mul continuousOn_const).mul continuousOn_const).add continuousOn_const

/-- Continuity of $\alpha \mapsto \hat{P}^{(\alpha)}_1(y)_x$ on $[0, 1]$, extending
`eq:uBDEstimator` to $\alpha \in \{0, 1\}$ (Definition 10(ii)). -/
theorem continuousOn_uBDEstimator1 {w v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 < ε) {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) {E : Fin v → Finset (Finset (Fin v))} {b r : Fin v → ℕ}
    (y : ExtremalOut w v) (x : Fin w) :
    ContinuousOn (fun a ↦ uBDEstimator1 w v E b r ε a t y x) (Set.Icc (0 : ℝ) 1) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_ne : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
  have hcD1 : ContinuousOn (fun a ↦ uldpDenom1 v ε a t) (Set.Icc (0 : ℝ) 1) := by
    simp_rw [uldpDenom1_def]; exact continuousOn_sum_finset Finset.univ fun i _ ↦
      continuousOn_const.mul (continuousOn_const.div ((continuousOn_uBDLinear v ε _).mul
        continuousOn_const) fun a ha ↦ (mul_pos (uBDLayerL_pos (Nat.zero_lt_of_lt i.2) _
          (by positivity) hε ha.1) (uBDLayerK_pos i hε)).ne')
  have hcD3 : ContinuousOn (fun a ↦ uldpDenom3 v ε a t) (Set.Icc (0 : ℝ) 1) := by
    simp_rw [uldpDenom3_def]; exact continuousOn_sum_finset Finset.univ fun i _ ↦
      continuousOn_const.mul (continuousOn_const.div (continuousOn_uBDLinear v ε _) fun a ha ↦
        (uBDLayerL_pos (Nat.zero_lt_of_lt i.2) _ (by positivity) hε ha.1).ne')
  have hD3_ne : ∀ a ∈ Set.Icc (0 : ℝ) 1, uldpDenom3 v ε a t ≠ 0 :=
    fun a ha ↦ (uldpDenom3_pos ht hε ha.1).ne'
  have hc0 : ContinuousOn (fun a ↦ distPAlpha w v a x) (Set.Icc (0 : ℝ) 1) := by
    simp_rw [distPAlpha_apply]; split_ifs <;> (first
      | exact continuousOn_id.div_const _
      | exact (continuousOn_const.sub continuousOn_id).div_const _)
  have hc1 : ContinuousOn (fun a ↦ uBDEstComp1 v E b r ε a t y x) (Set.Icc (0 : ℝ) 1) := by
    cases y with
    | inr _ => simpa [uBDEstComp1] using continuousOn_const
    | inl yp =>
      have hc_d1 : 2 ≤ v → ∀ c k : ℝ, 0 ≤ k → ContinuousOn (fun a ↦ c / ((v : ℝ) *
          (Real.exp ε - 1) * uldpDenom1 v ε a t * (a * k * (Real.exp ε - 1) + v)))
          (Set.Icc (0 : ℝ) 1) := fun hv2 c k hk ↦ by
        by_cases ht_eq : t = simplexPointMass v ⟨v - 1, by omega⟩
        · exact (continuousOn_const (c := (0 : ℝ))).congr fun a ha ↦ by
            simp [(uldpDenom1_eq_zero_iff hv ht hε ha.1).mpr ht_eq]
        · exact continuousOn_const.div ((continuousOn_const.mul hcD1).mul
            (continuousOn_uBDLinear v ε k)) fun a ha ↦ mul_ne_zero (mul_ne_zero
            (mul_ne_zero hv_ne hexp_ne) ((uldpDenom1_pos_iff hv2 ht hε ha.1).mpr ht_eq).ne')
            (uBDLayerL_pos hv k hk hε ha.1).ne'
      simp only [uBDEstComp1]; split_ifs <;> (first
        | exact continuousOn_const
        | exact hc_d1 (by omega) _ _ (Nat.cast_nonneg _)
        | exact (hc_d1 (by omega) _ _ (Nat.cast_nonneg _)).neg)
  have hc3 : ContinuousOn (fun a ↦ uBDEstComp3 w v E b r ε a t y x) (Set.Icc (0 : ℝ) 1) := by
    cases y with
    | inl yp =>
      have hc_d3L : ∀ d k : ℝ, 0 ≤ k → ContinuousOn (fun a ↦ (1 - a) * k /
          (d * uldpDenom3 v ε a t * (a * k * (Real.exp ε - 1) + v)))
          (Set.Icc (0 : ℝ) 1) := fun d k hk ↦ by
        by_cases hd : d = 0
        · exact (continuousOn_const (c := (0 : ℝ))).congr fun a _ ↦ by simp [hd]
        · exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).div
            ((continuousOn_const.mul hcD3).mul (continuousOn_uBDLinear v ε k)) fun a ha ↦
            mul_ne_zero (mul_ne_zero hd (hD3_ne a ha)) (uBDLayerL_pos hv k hk hε ha.1).ne'
      simp only [uBDEstComp3]; split_ifs <;> (first
        | exact hc_d3L _ _ (Nat.cast_nonneg _)
        | exact (hc_d3L _ _ (Nat.cast_nonneg _)).neg
        | exact continuousOn_const)
    | inr x₀ =>
      have hc_d3inv : ∀ d : ℝ, ContinuousOn (fun a ↦ 1 / (d * (Real.exp ε - 1) *
          uldpDenom3 v ε a t)) (Set.Icc (0 : ℝ) 1) := fun d ↦ by
        by_cases hd : d = 0
        · exact (continuousOn_const (c := (0 : ℝ))).congr fun a _ ↦ by simp [hd]
        · exact continuousOn_const.div (continuousOn_const.mul hcD3) fun a ha ↦
            mul_ne_zero (mul_ne_zero hd hexp_ne) (hD3_ne a ha)
      simp only [uBDEstComp3]; split_ifs <;> first | exact (hc_d3inv _).neg | exact hc_d3inv _
  unfold uBDEstimator1; exact ((hc0.add hc1).add continuousOn_const).add hc3

/-- For $\alpha \in [0, 1]$, `uBDEstimator1` is an unbiased $1$-sample estimator for
`uBDMech w v E b r ε t`. -/
theorem isUnbiasedEstimator1_uBDEstimator1 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) :
    IsUnbiasedEstimator1 (uBDMech w v E b r ε t) (uBDEstimator1 w v E b r ε α t) := by
  let Q := uBDMech w v E b r ε t; have hQ := isMechanism_uBDMech hv hvw hε ht hFam
  have hIoo : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ P ∈ probSimplex w, ∀ x : Fin w,
      ∑ y : ExtremalOut w v, outputMarginal Q P y * uBDEstimator1 w v E b r ε a t y x = P x := by
    intro a ha P hP x; let Pa := distPAlpha w v a; have h1a : 0 < 1 - a := sub_pos.mpr ha.2
    have hPa : Pa ∈ probSimplex w := distPAlpha_mem_stdSimplex hv hvw ha.1.le ha.2.le
    have hdecomp := congrFun (eq_projH1_add_projH2_add_projH3_of_mem_directionSubspace hv hvw
      (sub_mem_directionSubspace_of_mem_stdSimplex hP hPa)) x
    simp only [Pi.add_apply, Pi.sub_apply] at hdecomp
    rw [Finset.sum_congr rfl fun y _ ↦ (by
        dsimp only [Pa]; rw [uBDEstimator1_eq_score_formula hv hvw hε ha ht ht_ne hFam y x]
        split_ifs <;> ring : outputMarginal Q P y * uBDEstimator1 w v E b r ε a t y x =
        outputMarginal Q P y * Pa x + (if v = 1 then 0 else uldpM1 v ε a t / ((v : ℝ) - 1)) *
        (outputMarginal Q P y * projH1 w v (scoreVec Q Pa y) x) + (if w - v = 1 then 0 else
        uldpM2 w v ε a t / ((w : ℝ) - v - 1)) * (outputMarginal Q P y *
        projH2 w v (scoreVec Q Pa y) x) + uldpM3 w v ε a t * (outputMarginal Q P y *
        projH3 w v (scoreVec Q Pa y) x))]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_outputMarginal_eq_one hQ hP, one_mul]; dsimp only [Q, Pa]
    rw [expect_projH1_scoreVec_uBDMech hv hvw hε ha ht hFam P x,
      expect_projH2_scoreVec_uBDMech hv hvw hε ha ht hFam P x,
      expect_projH3_scoreVec_uBDMech hv hvw hε ha ht hFam hP x]
    have hexp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    have hwv : (0 : ℝ) < w - v := sub_pos.mpr (Nat.cast_lt.mpr hvw)
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
    have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
    have hm1 : (if v = 1 then 0 else uldpM1 v ε a t / ((v : ℝ) - 1)) *
        (((v : ℝ) - 1) / uldpM1 v ε a t * projH1 w v (P - Pa) x) = projH1 w v (P - Pa) x := by
      by_cases hv1 : v = 1
      · rw [projH1_eq_zero_of_eq_one w hv1 (by omega)]; simp [hv1]
      · have hv2 : 2 ≤ v := (by omega)
        have hv1_ne : (v : ℝ) - 1 ≠ 0 := by linarith [show (1 : ℝ) < v from by exact_mod_cast hv2]
        have hd1 := (uldpDenom1_pos_iff hv2 ht hε ha.1.le).mpr (ht_ne hv2)
        have hm1_ne : uldpM1 v ε a t ≠ 0 :=
          (by rw [uldpM1_def]; simp only [hv1, ↓reduceIte]; positivity)
        simp only [hv1, ↓reduceIte]; field_simp [hv1_ne, hm1_ne]
    have hm2 : (if w - v = 1 then 0 else uldpM2 w v ε a t / ((w : ℝ) - v - 1)) *
        (((w : ℝ) - v - 1) / uldpM2 w v ε a t * projH2 w v (P - Pa) x) =
        projH2 w v (P - Pa) x := by
      by_cases hwv1 : w - v = 1
      · simp [hwv1, projH2_eq_zero_of_sub_eq_one hvw hwv1 (P - Pa) x]
      · have hwv1_ne : (w : ℝ) - v - 1 ≠ 0 :=
          (by linarith [show (v : ℝ) + 1 < w from by exact_mod_cast (by omega : v + 1 < w)])
        have hd2 := uldpDenom2_pos ht hε
        have hm2_ne : uldpM2 w v ε a t ≠ 0 := (by rw [uldpM2_def]; positivity)
        simp only [hwv1, ↓reduceIte]; field_simp [hwv1_ne, hm2_ne]
    have hm3 : uldpM3 w v ε a t * ((1 / uldpM3 w v ε a t) * projH3 w v (P - Pa) x) =
        projH3 w v (P - Pa) x := by
      have hd3 := uldpDenom3_pos ht hε ha.1.le
      have hm3_ne : uldpM3 w v ε a t ≠ 0 := (by rw [uldpM3_def]; positivity)
      field_simp [hm3_ne]
    rw [hm1, hm2, hm3]; linarith
  rw [isUnbiasedEstimator1_iff]; intro P hP x
  exact Set.EqOn.of_subset_closure (fun a ha ↦ hIoo a ha P hP x) (continuousOn_sum_finset
    Finset.univ fun y _ ↦ continuousOn_const.mul (continuousOn_uBDEstimator1 hv hε ht y x))
    continuousOn_const Set.Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one' ℝ)]) hα

/-! ### Section 3: Estimation Error of uBD Schemes (Proposition 11) -/

private lemma uBDEstComp1_mem_subspaceH1 {w v : ℕ} (hvw : v ≤ w)
    (E : Fin v → Finset (Finset (Fin v)))
    (b r : Fin v → ℕ) (ε α : ℝ) (t : Fin v → ℝ) (y : ExtremalOut w v) :
    uBDEstComp1 v E b r ε α t y ∈ subspaceH1 w v := by
  rw [mem_subspaceH1]; cases y with
  | inr _ => simp [uBDEstComp1]
  | inl yp =>
    refine ⟨fun x hx ↦ by simp [uBDEstComp1, Nat.not_lt.mpr hx], ?_⟩
    by_cases hγ : 0 < uBDGamma v E b r ε t yp
    · by_cases hv1 : v = 1
      · simp [uBDEstComp1, hv1]
      · rw [← sensitiveSet_def, sum_sensitiveSet_eq_fin hvw, Finset.sum_congr rfl fun i _ ↦ (by
          simp only [uBDEstComp1, hγ, ↓reduceIte, i.2, ↓reduceDIte, hv1] :
            uBDEstComp1 v E b r ε α t (Sum.inl yp) ⟨i.1, Nat.lt_of_lt_of_le i.2 hvw⟩ =
              if i ∈ yp.1 then ((v : ℝ) - 1) * ((v : ℝ) - yp.1.card) / ((v : ℝ) *
                (Real.exp ε - 1) * uldpDenom1 v ε α t * (α * yp.1.card * (Real.exp ε - 1) + v))
              else -(((v : ℝ) - 1) * yp.1.card / ((v : ℝ) * (Real.exp ε - 1) *
                uldpDenom1 v ε α t * (α * yp.1.card * (Real.exp ε - 1) + v)))),
          sum_fin_ite_mem yp.1]; ring
    · simp only [uBDEstComp1, hγ, ↓reduceIte, Finset.sum_const_zero]

private lemma uBDEstComp2_mem_subspaceH2 {w v : ℕ} (hvw : v < w) (ε : ℝ) (t : Fin v → ℝ)
    (y : ExtremalOut w v) : uBDEstComp2 w v ε t y ∈ subspaceH2 w v := by
  rw [mem_subspaceH2]; cases y with
  | inl _ => simp [uBDEstComp2]
  | inr x₀ =>
    refine ⟨fun x hx ↦ by simp [uBDEstComp2, Nat.not_le_of_gt hx], ?_⟩
    rw [← nonSensitiveSet_def, sum_nonSens_erase_const hvw x₀ _ (-1 / (((w : ℝ) - v) *
      (Real.exp ε - 1) * uldpDenom2 v ε t)) fun x hx hne ↦ by
        simp [uBDEstComp2, mem_nonSensitiveSet_iff.mp hx, hne]]
    simp [uBDEstComp2, x₀.2]; ring

private lemma uBDEstComp3_mem_subspaceH3 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    (E : Fin v → Finset (Finset (Fin v))) (b r : Fin v → ℕ) (ε α : ℝ) (t : Fin v → ℝ)
    (y : ExtremalOut w v) : uBDEstComp3 w v E b r ε α t y ∈ subspaceH3 w v := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwv_ne : (w : ℝ) - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
  have hcast : ((w - v : ℕ) : ℝ) = (w : ℝ) - v := Nat.cast_sub hvw.le
  rw [mem_subspaceH3_iff]; cases y with
  | inl yp =>
    by_cases hγ : 0 < uBDGamma v E b r ε t yp
    · refine ⟨(1 - α) * (yp.1.card : ℝ) / ((v : ℝ) * (w - v) * uldpDenom3 v ε α t *
          (α * yp.1.card * (Real.exp ε - 1) + v)), ?_⟩
      ext x; simp only [Pi.smul_apply, smul_eq_mul, vecH3_def, hcast, uBDEstComp3, hγ, ↓reduceIte]
      by_cases hx : x.1 < v <;> simp only [hx, ↓reduceIte] <;> field_simp [hv_ne, hwv_ne]
    · exact ⟨0, by ext x; simp only [uBDEstComp3, hγ, ↓reduceIte, zero_smul, Pi.zero_apply]⟩
  | inr x₀ =>
    refine ⟨-(1 / ((v : ℝ) * (w - v) * (Real.exp ε - 1) * uldpDenom3 v ε α t)), ?_⟩
    ext x; simp only [Pi.smul_apply, smul_eq_mul, vecH3_def, hcast, uBDEstComp3]
    by_cases hx : x.1 < v <;> simp only [hx, ↓reduceIte] <;> field_simp [hv_ne, hwv_ne]

private lemma mseAt_empAvgEstimator_one_eq_sub {w : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {Phat1 : Y → Fin w → ℝ}
    (hunb : IsUnbiasedEstimator1 Q Phat1) {P : Fin w → ℝ} (hP : ∑ x : Fin w, P x = 1)
    (P₀ : Fin w → ℝ) : mseAt Q (empAvgEstimator Phat1 1) P =
      (∑ y : Y, outputMarginal Q P y * ∑ x : Fin w, (Phat1 y x - P₀ x) ^ 2) -
        ∑ x : Fin w, (P x - P₀ x) ^ 2 := by
  have hsum_marg : ∑ y : Y, outputMarginal Q P y = 1 := by
    simp_rw [outputMarginal_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.sum_eq_one, mul_one, hP]
  have hmean : ∀ x : Fin w, ∑ y : Y, outputMarginal Q P y * Phat1 y x = P x := fun x ↦ by
    simp_rw [outputMarginal_apply, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hunb.sum_mul_eq_pointMass, pointMass_apply]; simp
  rw [mseAt_empAvgEstimator_one]; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Y)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_congr rfl fun y _ ↦ (by ring : outputMarginal Q P y * (Phat1 y x - P x) ^ 2 =
      outputMarginal Q P y * (Phat1 y x - P₀ x) ^ 2 - 2 * (P x - P₀ x) *
        (outputMarginal Q P y * Phat1 y x - outputMarginal Q P y * P₀ x) +
        outputMarginal Q P y * (P x - P₀ x) ^ 2), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hmean x,
    hsum_marg]; ring

private lemma outputMarginal_uBDMech_layer_distPAlpha {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} (ε : ℝ) {t : Fin v → ℝ}
    (hFam : IsUBDFamily v t E b r lam) (β : ℝ) (j : Fin v) :
    ∑ y ∈ protOutLayer v j, outputMarginal (uBDMech w v E b r ε t) (distPAlpha w v β)
        (Sum.inl y) = t j * ((j.1 + 1 : ℝ) * (Real.exp ε - 1) * β + (v : ℝ)) /
      ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) := by
  simp_rw [outputMarginal_apply]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  have hsens : ∑ x ∈ sensitiveSet w v, distPAlpha w v β x *
      ∑ y ∈ protOutLayer v j, uBDMech w v E b r ε t x (Sum.inl y) = β * t j := by
    conv_rhs => rw [← sensitiveMass_distPAlpha hv hvw.le β, sensitiveMass_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [sum_uBDMech_layer_of_lt ε hFam j (mem_sensitiveSet_iff.mp hx)]
  have hns : ∑ x ∈ nonSensitiveSet w v, distPAlpha w v β x *
      ∑ y ∈ protOutLayer v j, uBDMech w v E b r ε t x (Sum.inl y) =
      (1 - β) * (t j * v / ((j.1 + 1 : ℝ) * Real.exp ε + v - (j.1 + 1 : ℝ))) := by
    conv_rhs => rw [← nonSensitiveMass_distPAlpha hvw β, nonSensitiveMass_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [sum_uBDMech_layer_of_le ε hFam j (mem_nonSensitiveSet_iff.mp hx)]
  have hden : (j.1 + 1 : ℝ) * Real.exp ε + v - (j.1 + 1 : ℝ) ≠ 0 := by
    have : (j.1 + 1 : ℝ) ≤ v := (by exact_mod_cast j.2)
    have : 0 < (j.1 + 1 : ℝ) * Real.exp ε := (by positivity); linarith
  rw [← sum_sensitive_add_nonSensitive v, hsens, hns, eq_div_iff hden, add_mul,
    mul_assoc (1 - β), div_mul_cancel₀ _ hden]; ring

private lemma ubd_m1_layer_split (v tj k e α β D1 K L : ℝ) (hv : v ≠ 0) (he : e ≠ 0)
    (hD1 : D1 ≠ 0) (hK : K ≠ 0) (hL : L ≠ 0) (hLe : L = α * k * e + v) :
    (tj * (k * e * β + v) / K) * ((v - 1) ^ 2 * k * (v - k) / (v * e ^ 2 * D1 ^ 2 * L ^ 2)) =
      (v - 1) ^ 2 / (v * e ^ 2 * D1 ^ 2) * (tj * (k * (v - k) / (L * K))) +
      (β - α) * (-(v - 1) ^ 2 / (v * e ^ 2 * D1 ^ 2)) * (-(tj * (k ^ 2 * (v - k) * e) /
        (L ^ 2 * K))) := by field_simp [hv, he, hD1, hK, hL]; rw [hLe]; ring

private lemma ubd_m3_layer_split (w v tj k e α β D3 K L : ℝ) (hv : v ≠ 0) (hwv : w - v ≠ 0)
    (he : e ≠ 0) (hD3 : D3 ≠ 0) (hK : K ≠ 0) (hL : L ≠ 0) (hKe : K = k * e + v)
    (hLe : L = α * k * e + v) :
    (tj * (k * e * β + v) / K) * (w * (1 - α) ^ 2 * k ^ 2 / (v * (w - v) * D3 ^ 2 * L ^ 2)) +
      (1 - β) * e * (tj * (k / K)) * (w / (v * (w - v) * e ^ 2 * D3 ^ 2)) =
    (w * (1 - α) / (v * (w - v) * e * D3 ^ 2)) * (tj * (k / L)) +
      (β - α) * (-w / (v * (w - v) * e * D3 ^ 2)) * (tj * (k / L)) +
      (β - α) * (-w * (1 - α) / (v * (w - v) * e * D3 ^ 2)) * (-(tj * (k ^ 2 * e) / L ^ 2)) := by
  field_simp [hv, hwv, he, hD3, hK, hL]; rw [hKe, hLe]; ring

private lemma sum_outputMarginal_mul_sq_uBDEstimator1_sub {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} (hFam : IsUBDFamily v t E b r lam)
    (P' : Fin w → ℝ) (β : ℝ) (hL : ∀ j : Fin v, ∑ y ∈ protOutLayer v j,
        outputMarginal (uBDMech w v E b r ε t) P' (Sum.inl y) = t j * ((j.1 + 1 : ℝ) *
        (Real.exp ε - 1) * β + (v : ℝ)) / ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)))
    (hR : ∑ x₀ : InvOut w v, outputMarginal (uBDMech w v E b r ε t) P' (Sum.inr x₀) =
      (1 - β) * (Real.exp ε - 1) * uldpDenom2 v ε t) :
    ∑ y : ExtremalOut w v, outputMarginal (uBDMech w v E b r ε t) P' y *
          ∑ x : Fin w, (uBDEstimator1 w v E b r ε α t y x - distPAlpha w v α x) ^ 2 =
      uldpObjective w v ε α t + (β - α) * uldpObjectiveDeriv w v ε α t := by
  let Q := uBDMech w v E b r ε t; have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hwv_pos : (0 : ℝ) < w - v := sub_pos.mpr (Nat.cast_lt.mpr hvw)
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hd2_ne := (uldpDenom2_pos ht hε).ne'; have hd3_ne := (uldpDenom3_pos ht hε hα.1).ne'
  have hLmul : ∀ (j : Fin v) (f : ProtOut v → ℝ) (g : ℝ → ℝ),
      (∀ yp ∈ protOutLayer v j, 0 < uBDGamma v E b r ε t yp → f yp = g (j.1 + 1 : ℝ)) →
      ∑ yp ∈ protOutLayer v j, outputMarginal Q P' (Sum.inl yp) * f yp = (t j * ((j.1 + 1 : ℝ) *
        (Real.exp ε - 1) * β + v) / ((j.1 + 1 : ℝ) * Real.exp ε + v - (j.1 + 1 : ℝ))) *
        g (j.1 + 1 : ℝ) := fun j f g hf ↦
    (by dsimp only [Q]; rw [sum_finset_outputMarginal_mul hv ht hFam P' _ f _ hf, hL j])
  have horth : ∀ y : ExtremalOut w v, ∑ x : Fin w,
      (uBDEstimator1 w v E b r ε α t y x - distPAlpha w v α x) ^ 2 =
        (∑ x : Fin w, (uBDEstComp1 v E b r ε α t y x) ^ 2) +
        (∑ x : Fin w, (uBDEstComp2 w v ε t y x) ^ 2) +
        (∑ x : Fin w, (uBDEstComp3 w v E b r ε α t y x) ^ 2) := fun y ↦ by
    let c₁ := uBDEstComp1 v E b r ε α t y; let c₂ := uBDEstComp2 w v ε t y
    let c₃ := uBDEstComp3 w v E b r ε α t y
    have h1 := uBDEstComp1_mem_subspaceH1 hvw.le E b r ε α t y
    have h2 := uBDEstComp2_mem_subspaceH2 hvw ε t y
    have h3 := uBDEstComp3_mem_subspaceH3 hv hvw E b r ε α t y
    have h12 := dotProduct_eq_zero_of_mem_subspaceH1_subspaceH2 h1 h2
    have h13 := dotProduct_eq_zero_of_mem_subspaceH1_subspaceH3 h1 h3
    have h23 := dotProduct_eq_zero_of_mem_subspaceH2_subspaceH3 h2 h3
    unfold dotProduct at h12 h13 h23
    simp_rw [show ∀ x : Fin w, (uBDEstimator1 w v E b r ε α t y x - distPAlpha w v α x) ^ 2 =
      c₁ x ^ 2 + c₂ x ^ 2 + c₃ x ^ 2 + 2 * (c₁ x * c₂ x) + 2 * (c₁ x * c₃ x) +
        2 * (c₂ x * c₃ x) from fun x ↦ by unfold uBDEstimator1; dsimp [c₁, c₂, c₃]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]; rw [h12, h13, h23]; ring
  simp_rw [horth, mul_add, Finset.sum_add_distrib]
  let M1' : ℝ := if v = 1 then 0 else -((v - 1 : ℝ) ^ 2 * ∑ i : Fin v, -(t i *
    ((i.1 + 1 : ℝ) ^ 2 * ((v : ℝ) - (i.1 + 1 : ℝ)) * (Real.exp ε - 1)) /
    ((α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) ^ 2 *
      ((i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ))))) /
    ((v : ℝ) * (Real.exp ε - 1) ^ 2 * (uldpDenom1 v ε α t) ^ 2)
  let M2' : ℝ := -(w - v - 1 : ℝ) / ((w - v : ℝ) * (Real.exp ε - 1) * uldpDenom2 v ε t)
  let M3' : ℝ := (-(w : ℝ) * uldpDenom3 v ε α t - (w : ℝ) * (1 - α) * ∑ i : Fin v, -(t i *
    ((i.1 + 1 : ℝ) ^ 2 * (Real.exp ε - 1)) /
    (α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) ^ 2)) /
    ((v : ℝ) * (w - v : ℝ) * (Real.exp ε - 1) * (uldpDenom3 v ε α t) ^ 2)
  have hM1 : ∑ y : ExtremalOut w v, outputMarginal Q P' y *
      ∑ x : Fin w, (uBDEstComp1 v E b r ε α t y x) ^ 2 = uldpM1 v ε α t + (β - α) * M1' := by
    by_cases hv1 : v = 1
    · simp [uldpM1_def, M1', hv1, uBDEstComp1]
    · have hv2 : 2 ≤ v := (by omega)
      have hd1_ne := ((uldpDenom1_pos_iff hv2 ht hε hα.1).mpr (ht_ne hv2)).ne'
      have hsq1 : ∀ yp : ProtOut v, 0 < uBDGamma v E b r ε t yp →
          ∑ x : Fin w, (uBDEstComp1 v E b r ε α t (Sum.inl yp) x) ^ 2 =
            ((v : ℝ) - 1) ^ 2 * (yp.1.card : ℝ) * ((v : ℝ) - yp.1.card) / ((v : ℝ) *
              (Real.exp ε - 1) ^ 2 * uldpDenom1 v ε α t ^ 2 *
              (α * yp.1.card * (Real.exp ε - 1) + v) ^ 2) := fun yp hγ ↦ by
        have hns : ∑ x ∈ nonSensitiveSet w v, (uBDEstComp1 v E b r ε α t (Sum.inl yp) x) ^ 2 = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            simp [uBDEstComp1, Nat.not_lt.mpr (mem_nonSensitiveSet_iff.mp hx)]
        rw [← sum_sensitive_add_nonSensitive v, hns, add_zero, sum_sensitiveSet_eq_fin hvw.le,
          Finset.sum_congr rfl fun i _ ↦ (by
            simp only [uBDEstComp1, hγ, ↓reduceIte, i.2, ↓reduceDIte, hv1]; split_ifs <;> rfl :
            (uBDEstComp1 v E b r ε α t (Sum.inl yp) ⟨i.1, Nat.lt_of_lt_of_le i.2 hvw.le⟩) ^ 2 =
              if i ∈ yp.1 then (((v : ℝ) - 1) * (v - yp.1.card) / ((v : ℝ) * (Real.exp ε - 1) *
                uldpDenom1 v ε α t * (α * yp.1.card * (Real.exp ε - 1) + v))) ^ 2
              else (-(((v : ℝ) - 1) * yp.1.card / ((v : ℝ) * (Real.exp ε - 1) *
                uldpDenom1 v ε α t * (α * yp.1.card * (Real.exp ε - 1) + v)))) ^ 2),
          sum_fin_ite_mem yp.1]; field_simp [hd1_ne]; ring
      have hinv0 : ∑ x₀ : InvOut w v, outputMarginal Q P' (Sum.inr x₀) *
          ∑ x : Fin w, (uBDEstComp1 v E b r ε α t (Sum.inr x₀) x) ^ 2 = 0 :=
        Finset.sum_eq_zero fun x₀ _ ↦ by simp [uBDEstComp1]
      rw [Fintype.sum_sum_type, hinv0, add_zero, sum_protOut_eq_sum_protOutLayer,
        Finset.sum_congr rfl fun j _ ↦ hLmul j _ (fun k : ℝ ↦ ((v : ℝ) - 1) ^ 2 * k * (v - k) /
          (v * (Real.exp ε - 1) ^ 2 * uldpDenom1 v ε α t ^ 2 *
            (α * k * (Real.exp ε - 1) + v) ^ 2)) fun yp hyp hγ ↦ by
          have hc : (yp.1.card : ℝ) = j.1 + 1 := (by exact_mod_cast mem_protOutLayer_iff.mp hyp)
          rw [hsq1 yp hγ, hc]]
      simp_rw [fun j : Fin v ↦ ubd_m1_layer_split v (t j) (j.1 + 1) (Real.exp ε - 1) α β
          (uldpDenom1 v ε α t) ((j.1 + 1 : ℝ) * Real.exp ε + v - (j.1 + 1 : ℝ))
          (α * (j.1 + 1 : ℝ) * (Real.exp ε - 1) + v) hv_pos.ne' hexp_pos.ne' hd1_ne
          (uBDLayerK_pos j hε).ne' (uBDLayerL_pos hv (j.1 + 1 : ℝ) (by positivity) hε hα.1).ne'
          rfl, Finset.sum_add_distrib, ← Finset.mul_sum, ← uldpDenom1_def]
      dsimp only [M1']; rw [uldpM1_def]; simp only [hv1, ↓reduceIte]; field_simp [hd1_ne]
  have hM2 : ∑ y : ExtremalOut w v, outputMarginal Q P' y *
      ∑ x : Fin w, (uBDEstComp2 w v ε t y x) ^ 2 = uldpM2 w v ε α t + (β - α) * M2' := by
    have hsq2 : ∀ x₀ : InvOut w v, ∑ x : Fin w, (uBDEstComp2 w v ε t (Sum.inr x₀) x) ^ 2 =
        ((w : ℝ) - v - 1) / (((w : ℝ) - v) * (Real.exp ε - 1) ^ 2 * uldpDenom2 v ε t ^ 2) :=
      fun x₀ ↦ by
        have hsens : ∑ x ∈ sensitiveSet w v, (uBDEstComp2 w v ε t (Sum.inr x₀) x) ^ 2 = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            simp [uBDEstComp2, Nat.not_le_of_gt (mem_sensitiveSet_iff.mp hx)]
        rw [← sum_sensitive_add_nonSensitive v, hsens, zero_add, sum_nonSens_erase_const hvw x₀ _
          ((-1 / (((w : ℝ) - v) * (Real.exp ε - 1) * uldpDenom2 v ε t)) ^ 2) fun x hx hne ↦ by
            simp [uBDEstComp2, mem_nonSensitiveSet_iff.mp hx, hne]]
        simp only [uBDEstComp2, x₀.2, ↓reduceIte]; field_simp [hd2_ne]; ring
    have hprot0 : ∑ yp : ProtOut v, outputMarginal Q P' (Sum.inl yp) *
        ∑ x : Fin w, (uBDEstComp2 w v ε t (Sum.inl yp) x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun yp _ ↦ by simp [uBDEstComp2]
    rw [Fintype.sum_sum_type, hprot0, zero_add, Finset.sum_congr rfl fun x₀ _ ↦ congrArg _
        (hsq2 x₀), ← Finset.sum_mul, hR, uldpM2_def]; dsimp only [M2']; field_simp [hd2_ne]; ring
  have hM3 : ∑ y : ExtremalOut w v, outputMarginal Q P' y *
      ∑ x : Fin w, (uBDEstComp3 w v E b r ε α t y x) ^ 2 = uldpM3 w v ε α t + (β - α) * M3' := by
    have hsq3_inl : ∀ yp : ProtOut v, 0 < uBDGamma v E b r ε t yp →
        ∑ x : Fin w, (uBDEstComp3 w v E b r ε α t (Sum.inl yp) x) ^ 2 =
          (w : ℝ) * (1 - α) ^ 2 * (yp.1.card : ℝ) ^ 2 / ((v : ℝ) * ((w : ℝ) - v) *
            uldpDenom3 v ε α t ^ 2 * (α * (yp.1.card : ℝ) * (Real.exp ε - 1) + v) ^ 2) :=
      fun yp hγ ↦ by
        simp only [uBDEstComp3, hγ, ↓reduceIte]; rw [sum_sq_ite_lt hvw.le]; field_simp [hd3_ne]
        ring
    have hsq3_inr : ∀ x₀ : InvOut w v, ∑ x : Fin w,
        (uBDEstComp3 w v E b r ε α t (Sum.inr x₀) x) ^ 2 =
          (w : ℝ) / ((v : ℝ) * ((w : ℝ) - v) * (Real.exp ε - 1) ^ 2 * uldpDenom3 v ε α t ^ 2) :=
      fun x₀ ↦ by simp only [uBDEstComp3]; rw [sum_sq_ite_lt hvw.le]; field_simp [hd3_ne]; ring
    rw [Fintype.sum_sum_type, sum_protOut_eq_sum_protOutLayer, Finset.sum_congr rfl fun x₀ _ ↦
        congrArg _ (hsq3_inr x₀), ← Finset.sum_mul, hR,
      Finset.sum_congr rfl fun j _ ↦ hLmul j _ (fun k : ℝ ↦ (w : ℝ) * (1 - α) ^ 2 * k ^ 2 /
        (v * (w - v) * uldpDenom3 v ε α t ^ 2 * (α * k * (Real.exp ε - 1) + v) ^ 2))
        fun yp hyp hγ ↦ by
          have hc : (yp.1.card : ℝ) = j.1 + 1 := (by exact_mod_cast mem_protOutLayer_iff.mp hyp)
          rw [hsq3_inl yp hγ, hc],
      uldpDenom2_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp_rw [fun j : Fin v ↦ ubd_m3_layer_split w v (t j) (j.1 + 1) (Real.exp ε - 1) α β
        (uldpDenom3 v ε α t) ((j.1 + 1 : ℝ) * Real.exp ε + v - (j.1 + 1 : ℝ))
        (α * (j.1 + 1 : ℝ) * (Real.exp ε - 1) + v) hv_pos.ne' hwv_pos.ne' hexp_pos.ne' hd3_ne
        (uBDLayerK_pos j hε).ne' (uBDLayerL_pos hv (j.1 + 1 : ℝ) (by positivity) hε hα.1).ne'
        (by ring) rfl, Finset.sum_add_distrib, ← Finset.mul_sum, ← uldpDenom3_def]
    dsimp only [M3']; rw [uldpM3_def]; field_simp [hd3_ne]; ring
  have hF : uldpObjectiveDerivFormula w v ε α t = M1' + M2' + M3' := rfl
  rw [hM1, hM2, hM3, uldpObjectiveDeriv_eq_formula hv hvw ht ht_ne hε hα.1, hF,
    uldpObjective_def]; ring

/-- **Equation (`eq:uBDworstInPAlpha`)**: $R_1(Q, \hat{P}^{(\alpha)}_1; P) \le
R_1(Q, \hat{P}^{(\alpha)}_1; P^{(\beta)})$ for $\beta = P(\mathcal{X}_{\mathrm{S}})$. -/
theorem mseAt_uBDEstimator_one_le_distPAlpha {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) {P : Fin w → ℝ} (hP : P ∈ probSimplex w) :
    mseAt (uBDMech w v E b r ε t) (uBDEstimator w v E b r ε α t 1) P ≤
      mseAt (uBDMech w v E b r ε t) (uBDEstimator w v E b r ε α t 1)
        (distPAlpha w v (sensitiveMass w v P)) := by
  let Q := uBDMech w v E b r ε t; let Pα := distPAlpha w v α
  let β : ℝ := sensitiveMass w v P; let Pβ := distPAlpha w v β
  have hβ_mem : Pβ ∈ probSimplex w :=
    distPAlpha_mem_stdSimplex hv hvw (sensitiveMass_nonneg hP) (sensitiveMass_le_one hP)
  have hQ := isMechanism_uBDMech hv hvw hε ht hFam
  have hunb := isUnbiasedEstimator1_uBDEstimator1 hv hvw hε hα ht ht_ne hFam
  have hns : nonSensitiveMass w v P = 1 - β :=
    (by have := sensitiveMass_add_nonSensitiveMass_eq_one (v := v) hP; dsimp only [β]; linarith)
  have hE1 := sum_outputMarginal_mul_sq_uBDEstimator1_sub hv hvw hε hα ht ht_ne hFam P β
    (fun j ↦ outputMarginal_uBDMech_layer ε hFam hP j)
    (by rw [sum_outputMarginal_uBDMech_inr_eq ε ht hFam P, hns]; ring)
  have hE2 := sum_outputMarginal_mul_sq_uBDEstimator1_sub hv hvw hε hα ht ht_ne hFam Pβ β
    (fun j ↦ outputMarginal_uBDMech_layer_distPAlpha hv hvw ε hFam β j)
    (by rw [sum_outputMarginal_uBDMech_inr_eq ε ht hFam Pβ, nonSensitiveMass_distPAlpha hvw β]
        ring)
  rw [uBDEstimator_def, mseAt_empAvgEstimator_one_eq_sub hQ hunb hP.sum_eq_one Pα,
    mseAt_empAvgEstimator_one_eq_sub hQ hunb hβ_mem.sum_eq_one Pα]
  dsimp only [Q, Pα, Pβ] at hE1 hE2 ⊢; rw [hE1, hE2]
  have hs_le := sum_sq_block_ge_distPAlpha (sensitiveSet w v) P Pβ Pα β (β / v) (α / v)
    (sensitiveMass_def w v P).symm
    (by rw [card_sensitiveSet hvw.le, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))])
    (fun x hx ↦ distPAlpha_of_lt β (mem_sensitiveSet_iff.mp hx))
    (fun x hx ↦ distPAlpha_of_lt α (mem_sensitiveSet_iff.mp hx))
  have hwv_ne : (w : ℝ) - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
  have hns_le := sum_sq_block_ge_distPAlpha (nonSensitiveSet w v) P Pβ Pα (1 - β)
    ((1 - β) / (w - v)) ((1 - α) / (w - v)) (by rw [← nonSensitiveMass_def, hns])
    (by rw [card_nonSensitiveSet hvw.le, Nat.cast_sub hvw.le, mul_div_cancel₀ _ hwv_ne])
    (fun x hx ↦ distPAlpha_of_le β (mem_nonSensitiveSet_iff.mp hx))
    (fun x hx ↦ distPAlpha_of_le α (mem_nonSensitiveSet_iff.mp hx))
  linarith [sum_sensitive_add_nonSensitive v fun x ↦ (Pβ x - Pα x) ^ 2,
    sum_sensitive_add_nonSensitive v fun x ↦ (P x - Pα x) ^ 2, add_le_add hs_le hns_le]

/-- **Equation (`eq:uBDMSEAtPAlpha`)**: exact quadratic formula in $\beta$ for
$R_1(Q, \hat{P}^{(\alpha)}_1; P^{(\beta)})$ for all $\alpha \in [0, 1], \beta \in \mathbb{R}$. -/
theorem mseAt_uBDEstimator_one_distPAlpha {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) (β : ℝ) :
    mseAt (uBDMech w v E b r ε t) (uBDEstimator w v E b r ε α t 1) (distPAlpha w v β) =
      -((w : ℝ) / ((v : ℝ) * ((w : ℝ) - (v : ℝ)))) * (β - α) ^ 2 +
        (β - α) * uldpObjectiveDeriv w v ε α t + uldpObjective w v ε α t := by
  let Q := uBDMech w v E b r ε t; let Pα := distPAlpha w v α; let Pβ := distPAlpha w v β
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwv_ne : (w : ℝ) - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
  have hQ := isMechanism_uBDMech hv hvw hε ht hFam
  have hunb := isUnbiasedEstimator1_uBDEstimator1 hv hvw hε hα ht ht_ne hFam
  have hPβ_sum : ∑ x : Fin w, Pβ x = 1 := by
    rw [← sensitiveMass_add_nonSensitiveMass w v, sensitiveMass_distPAlpha hv hvw.le β,
      nonSensitiveMass_distPAlpha hvw β, add_sub_cancel]
  have hPβ_norm : ∑ x : Fin w, (Pβ x - Pα x) ^ 2 = (w : ℝ) / (v * (w - v)) * (β - α) ^ 2 := by
    rw [Finset.sum_congr rfl fun x _ ↦ (by
        dsimp [Pβ, Pα]; simp [distPAlpha_apply]; split_ifs <;> rfl
      : (Pβ x - Pα x) ^ 2 = (if x.1 < v then β / v - α / v
        else (1 - β) / ((w : ℝ) - v) - (1 - α) / ((w : ℝ) - v)) ^ 2),
      sum_sq_ite_lt hvw.le]; field_simp [hv_ne, hwv_ne]; ring
  have hE := sum_outputMarginal_mul_sq_uBDEstimator1_sub hv hvw hε hα ht ht_ne hFam Pβ β
    (fun j ↦ outputMarginal_uBDMech_layer_distPAlpha hv hvw ε hFam β j)
    (by rw [sum_outputMarginal_uBDMech_inr_eq ε ht hFam Pβ, nonSensitiveMass_distPAlpha hvw β]
        ring)
  rw [uBDEstimator_def, mseAt_empAvgEstimator_one_eq_sub hQ hunb hPβ_sum Pα]
  dsimp only [Q, Pα, Pβ] at hE hPβ_norm ⊢; rw [hE, hPβ_norm]; ring

/-- **Proposition 11 (`prop:uBDEstError`)**, finite-sample scaling (`eq:CanonicalEstMSE`). -/
theorem worstCaseMSE_uBDEstimator_eq_div {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) {n : ℕ} (hn : 1 ≤ n) :
    worstCaseMSE (uBDMech w v E b r ε t) (uBDEstimator w v E b r ε α t n) =
      worstCaseMSE (uBDMech w v E b r ε t) (uBDEstimator w v E b r ε α t 1) / (n : ℝ) :=
  worstCaseMSE_empAvgEstimator_eq_div (isMechanism_uBDMech hv hvw hε ht hFam)
    (isUnbiasedEstimator1_uBDEstimator1 hv hvw hε hα ht ht_ne hFam) hn

/-- **Proposition 11 (`prop:uBDEstError`)**, asymptotic error (`eq:CanonicalEstMSE`). -/
theorem asymptoticError_uBDEstimator_eq {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) :
    asymptoticError (uBDMech w v E b r ε t) (uBDEstimator w v E b r ε α t) =
      ENNReal.ofReal (worstCaseMSE (uBDMech w v E b r ε t) (uBDEstimator w v E b r ε α t 1)) :=
  asymptoticError_empAvgEstimator_eq (isMechanism_uBDMech hv hvw hε ht hFam)
    (isUnbiasedEstimator1_uBDEstimator1 hv hvw hε hα ht ht_ne hFam)

/-- **Proposition 11 (`prop:uBDEstError`)**, worst-case MSE representation (`eq:uBDLoss`). -/
theorem worstCaseMSE_uBDEstimator_eq_sSup {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) :
    worstCaseMSE (uBDMech w v E b r ε t) (uBDEstimator w v E b r ε α t 1) =
      sSup ((fun β : ℝ ↦ -((w : ℝ) / ((v : ℝ) * ((w : ℝ) - (v : ℝ)))) * (β - α) ^ 2 +
          (β - α) * uldpObjectiveDeriv w v ε α t + uldpObjective w v ε α t) ''
        Set.Icc (0 : ℝ) 1) := by
  let Q := uBDMech w v E b r ε t; let Phat := uBDEstimator w v E b r ε α t
  let φ : ℝ → ℝ := fun β ↦ -((w : ℝ) / ((v : ℝ) * ((w : ℝ) - (v : ℝ)))) * (β - α) ^ 2 +
    (β - α) * uldpObjectiveDeriv w v ε α t + uldpObjective w v ε α t
  have hQ := isMechanism_uBDMech hv hvw hε ht hFam
  have hbdd_φ : BddAbove (φ '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨|uldpObjectiveDeriv w v ε α t| + uldpObjective w v ε α t, ?_⟩; rintro _ ⟨β, hβ, rfl⟩
    have hq : 0 ≤ (w : ℝ) / (v * (w - v)) * (β - α) ^ 2 :=
      (by have : (0 : ℝ) < w - v := sub_pos.mpr (Nat.cast_lt.mpr hvw); positivity)
    have hlin : (β - α) * uldpObjectiveDeriv w v ε α t ≤ |uldpObjectiveDeriv w v ε α t| := by
      refine (le_abs_self _).trans ?_; rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hβ.1, hα.2], by linarith [hβ.2, hα.1]⟩)
    dsimp only [φ]; linarith
  refine le_antisymm ?_ (csSup_le ⟨φ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_)
  · rw [worstCaseMSE_def]
    refine csSup_le ⟨_, pointMass w ⟨0, by omega⟩, pointMass_mem_stdSimplex _, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    exact ((mseAt_uBDEstimator_one_le_distPAlpha hv hvw hε hα ht ht_ne hFam hP).trans_eq
      (mseAt_uBDEstimator_one_distPAlpha hv hvw hε hα ht ht_ne hFam _)).trans
      (le_csSup hbdd_φ ⟨_, ⟨sensitiveMass_nonneg hP, sensitiveMass_le_one hP⟩, rfl⟩)
  · rintro _ ⟨β, hβ, rfl⟩; dsimp only [φ]
    rw [← mseAt_uBDEstimator_one_distPAlpha hv hvw hε hα ht ht_ne hFam β]
    exact le_worstCaseMSE hQ (Phat 1) (distPAlpha_mem_stdSimplex hv hvw hβ.1 hβ.2)

/-- **Proposition 11 (`prop:uBDEstError`)**, asymptotic error representation (`eq:uBDLoss`). -/
theorem asymptoticError_uBDEstimator_eq_sSup {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v t E b r lam) :
    asymptoticError (uBDMech w v E b r ε t) (uBDEstimator w v E b r ε α t) =
      ENNReal.ofReal (sSup ((fun β : ℝ ↦
        -((w : ℝ) / ((v : ℝ) * ((w : ℝ) - (v : ℝ)))) * (β - α) ^ 2 +
          (β - α) * uldpObjectiveDeriv w v ε α t + uldpObjective w v ε α t) ''
        Set.Icc (0 : ℝ) 1)) := by
  rw [asymptoticError_uBDEstimator_eq hv hvw hε hα ht ht_ne hFam,
    worstCaseMSE_uBDEstimator_eq_sSup hv hvw hε hα ht ht_ne hFam]

/-! ### Section 4: Simple uBD Estimator and Invariance over $\alpha$ (Proposition 13) -/

/-- $\alpha$-independent one-sample estimator for a $(w, v, \epsilon, k)$-simple uBD mechanism
(`prop:simpleuBDEstInvarOverAlpha`). -/
noncomputable def simpleUBDEstimator1 (w v k : ℕ) (ε : ℝ) (y : ExtremalOut w v) (x : Fin w) : ℝ :=
  match y with
  | Sum.inl yp => if hx : x.1 < v then
      if ⟨x.1, hx⟩ ∈ yp.1 then 1 + ((v : ℝ) - 1) / ((k : ℝ) * (Real.exp ε - 1))
      else -((((k : ℝ) - 1) * (Real.exp ε - 1) + ((v : ℝ) - 1)) /
        (((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1))) else 0
  | Sum.inr x₀ => if x.1 < v then -(1 / ((k : ℝ) * (Real.exp ε - 1)))
    else if x = x₀.1 then ((k : ℝ) * (Real.exp ε - 1) + (v : ℝ)) / ((k : ℝ) * (Real.exp ε - 1))
    else 0

/-- Evaluation of `simpleUBDEstimator1` on `Sum.inl yp`. -/
@[simp, grind =] lemma simpleUBDEstimator1_apply_inl (w v k : ℕ) (ε : ℝ) (yp : ProtOut v)
    (x : Fin w) : simpleUBDEstimator1 w v k ε (Sum.inl yp) x = if hx : x.1 < v then
      if ⟨x.1, hx⟩ ∈ yp.1 then 1 + ((v : ℝ) - 1) / ((k : ℝ) * (Real.exp ε - 1))
      else -((((k : ℝ) - 1) * (Real.exp ε - 1) + ((v : ℝ) - 1)) /
        (((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1))) else 0 := by rfl

/-- Evaluation of `simpleUBDEstimator1` on `Sum.inr x₀`. -/
@[simp, grind =] lemma simpleUBDEstimator1_apply_inr (w v k : ℕ) (ε : ℝ) (x₀ : InvOut w v)
    (x : Fin w) : simpleUBDEstimator1 w v k ε (Sum.inr x₀) x = if x.1 < v then -(1 / ((k : ℝ) *
      (Real.exp ε - 1))) else if x = x₀.1 then ((k : ℝ) * (Real.exp ε - 1) + (v : ℝ)) /
      ((k : ℝ) * (Real.exp ε - 1)) else 0 := by rfl

/-- $n$-sample empirical-average estimator associated with `simpleUBDEstimator1`. -/
noncomputable def simpleUBDEstimator (w v k : ℕ) (ε : ℝ) (n : ℕ) :
    (Fin n → ExtremalOut w v) → Fin w → ℝ := empAvgEstimator (simpleUBDEstimator1 w v k ε) n

/-- Definitional unfolding of `simpleUBDEstimator`. -/
lemma simpleUBDEstimator_def (w v k : ℕ) (ε : ℝ) (n : ℕ) :
    simpleUBDEstimator w v k ε n = empAvgEstimator (simpleUBDEstimator1 w v k ε) n := by rfl

/-- Pointwise evaluation of `simpleUBDEstimator`. -/
@[simp, grind =] lemma simpleUBDEstimator_apply (w v k : ℕ) (ε : ℝ) (n : ℕ)
    (yn : Fin n → ExtremalOut w v) (x : Fin w) : simpleUBDEstimator w v k ε n yn x =
      empAvgEstimator (simpleUBDEstimator1 w v k ε) n yn x := by rfl

/-- **Proposition 13 (`prop:simpleuBDEstInvarOverAlpha`)**: on $\mathrm{supp}(Q)$ for a simple uBD
scheme, `uBDEstimator1` equals the $\alpha$-independent `simpleUBDEstimator1`. -/
theorem uBDEstimator1_pointMass_eq_simple {w v k : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hk1 : 1 ≤ k) (hkv : k ≤ v) (hkv_lt : 2 ≤ v → k < v)
    {t : Fin v → ℝ} (ht : t = simplexPointMass v ⟨k - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} (hFam : IsUBDFamily v t E b r lam)
    {y : ExtremalOut w v} (hy : y ∈ mechSupport (uBDMech w v E b r ε t)) (x : Fin w) :
    uBDEstimator1 w v E b r ε α t y x = simpleUBDEstimator1 w v k ε y x := by
  let i₀ : Fin v := ⟨k - 1, by omega⟩; have hα0 := hα.1
  have hi₀_nat : i₀.1 + 1 = k := (by simp only [i₀]; omega)
  have hi₀_val : (i₀.1 + 1 : ℝ) = (k : ℝ) := (by exact_mod_cast hi₀_nat)
  have ht_mem : t ∈ probSimplex v := ht ▸ simplexPointMass_mem_stdSimplex v i₀
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hwv_pos : (0 : ℝ) < w - v := sub_pos.mpr (Nat.cast_lt.mpr hvw)
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hK_ne : (k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ) ≠ 0 :=
    (by simpa [hi₀_val] using uBDLayerK_pos i₀ hε : 0 < (k : ℝ) * Real.exp ε + v - k).ne'
  have hD1 : uldpDenom1 v ε α t = (k : ℝ) * ((v : ℝ) - k) / ((α * k * (Real.exp ε - 1) + v) *
      (k * Real.exp ε + v - k)) := (by rw [uldpDenom1_def, ht, sum_simplexPointMass_mul i₀,
        hi₀_val])
  have hD2 : uldpDenom2 v ε t = (k : ℝ) / (k * Real.exp ε + v - k) :=
    (by rw [uldpDenom2_def, ht, sum_simplexPointMass_mul i₀, hi₀_val])
  have hD3 : uldpDenom3 v ε α t = (k : ℝ) / (α * k * (Real.exp ε - 1) + v) :=
    (by rw [uldpDenom3_def, ht, sum_simplexPointMass_mul i₀, hi₀_val])
  cases y with
  | inl yp =>
    rw [uBDMech_def] at hy
    have hγ := (mem_mechSupport_extremalULDPMech_inl (by omega) ε _ yp).mp hy
    have hcard_nat : yp.1.card = k := (protOutLayerIdx_eq_iff.mp
      (protOutLayerIdx_eq_of_uBDGamma_pos_pointMass ht ht_mem hFam hγ).2).trans hi₀_nat
    have hcard : (yp.1.card : ℝ) = (k : ℝ) := (by exact_mod_cast hcard_nat)
    simp only [uBDEstimator1_apply_inl, hγ, ↓reduceIte, simpleUBDEstimator1_apply_inl, hcard, hD1,
      hD3]; by_cases hx : x.1 < v
    · simp only [hx, ↓reduceDIte]; by_cases hv1 : v = 1
      · have hk1_eq : k = 1 := (by omega)
        have hmem : ⟨x.1, hx⟩ ∈ yp.1 :=
          (by simp [Finset.eq_univ_of_card yp.1 (by simp [hv1, hcard_nat, hk1_eq])])
        simp only [hv1, ↓reduceIte, hmem, hk1_eq, Nat.cast_one]; field_simp; ring
      · have hvk_ne : (v : ℝ) - k ≠ 0 :=
          sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr (hkv_lt (by omega))))
        simp only [hv1, ↓reduceIte]; by_cases hmem : ⟨x.1, hx⟩ ∈ yp.1 <;>
          (simp only [hmem, ↓reduceIte]; field_simp [hvk_ne, hK_ne]; ring)
    · simp only [hx, ↓reduceDIte]; field_simp; ring
  | inr x₀ =>
    simp only [uBDEstimator1_apply_inr, simpleUBDEstimator1_apply_inr, hD2, hD3]
    by_cases hx : x.1 < v
    · simp only [hx, ↓reduceIte]; field_simp; ring
    · simp only [hx, ↓reduceIte]
      by_cases hxx₀ : x = x₀.1 <;> (simp only [hxx₀, ↓reduceIte]; field_simp [hK_ne]; ring)

/-- Invariance over $\alpha, \alpha' \in [0, 1]$ on $\mathrm{supp}(Q)$ for a simple uBD scheme. -/
theorem uBDEstimator1_pointMass_invar_on_support {w v k : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α α' : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα' : α' ∈ Set.Icc (0 : ℝ) 1)
    (hk1 : 1 ≤ k) (hkv : k ≤ v) (hkv_lt : 2 ≤ v → k < v)
    {t : Fin v → ℝ} (ht : t = simplexPointMass v ⟨k - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} (hFam : IsUBDFamily v t E b r lam)
    {y : ExtremalOut w v} (hy : y ∈ mechSupport (uBDMech w v E b r ε t)) (x : Fin w) :
    uBDEstimator1 w v E b r ε α t y x = uBDEstimator1 w v E b r ε α' t y x :=
  (uBDEstimator1_pointMass_eq_simple hv hvw hε hα hk1 hkv hkv_lt ht hFam hy x).trans
    (uBDEstimator1_pointMass_eq_simple hv hvw hε hα' hk1 hkv hkv_lt ht hFam hy x).symm

/-- `simpleUBDEstimator1 w v k ε` is unbiased for `uBDMech w v E b r ε (simplexPointMass v _)`. -/
theorem isUnbiasedEstimator1_simpleUBDEstimator1 {w v k : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hkv : k ≤ v) (hkv_lt : 2 ≤ v → k < v)
    {t : Fin v → ℝ} (ht : t = simplexPointMass v ⟨k - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} (hFam : IsUBDFamily v t E b r lam) :
    IsUnbiasedEstimator1 (uBDMech w v E b r ε t) (simpleUBDEstimator1 w v k ε) := by
  let Q := uBDMech w v E b r ε t
  have ht_mem := ht ▸ simplexPointMass_mem_stdSimplex v ⟨k - 1, by omega⟩
  have hQ := isMechanism_uBDMech hv hvw hε ht_mem hFam
  have hunb0 := isUnbiasedEstimator1_uBDEstimator1 hv hvw hε ⟨le_rfl, zero_le_one⟩ ht_mem
    (fun h ↦ ht ▸ simplexPointMass_ne_last hk1 (hkv_lt h)) hFam
  rw [isUnbiasedEstimator1_iff]; intro P hP x; rw [← isUnbiasedEstimator1_iff.mp hunb0 P hP x]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; by_cases hy : y ∈ mechSupport Q
  · rw [uBDEstimator1_pointMass_eq_simple hv hvw hε ⟨le_rfl, zero_le_one⟩ hk1 hkv hkv_lt ht hFam
      hy x]
  · rw [outputMarginal_eq_zero_of_notMem_mechSupport hQ P hy, zero_mul, zero_mul]

/-- Equivalence of `mseAt`, `worstCaseMSE`, and `asymptoticError` between `uBDEstimator` and
`simpleUBDEstimator` on a simple uBD mechanism. -/
theorem asymptoticError_simpleUBD_eq {w v k : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hk1 : 1 ≤ k) (hkv : k ≤ v) (hkv_lt : 2 ≤ v → k < v)
    {t : Fin v → ℝ} (ht : t = simplexPointMass v ⟨k - 1, by omega⟩)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ} (hFam : IsUBDFamily v t E b r lam) :
    (∀ P ∈ probSimplex w, ∀ n ≥ 1, mseAt (uBDMech w v E b r ε t)
        (uBDEstimator w v E b r ε α t n) P =
      mseAt (uBDMech w v E b r ε t) (simpleUBDEstimator w v k ε n) P) ∧
    (∀ n ≥ 1, worstCaseMSE (uBDMech w v E b r ε t) (uBDEstimator w v E b r ε α t n) =
      worstCaseMSE (uBDMech w v E b r ε t) (simpleUBDEstimator w v k ε n)) ∧
    asymptoticError (uBDMech w v E b r ε t) (uBDEstimator w v E b r ε α t) =
      asymptoticError (uBDMech w v E b r ε t) (simpleUBDEstimator w v k ε) := by
  let Q := uBDMech w v E b r ε t
  have ht_mem := ht ▸ simplexPointMass_mem_stdSimplex v ⟨k - 1, by omega⟩
  have hQ := isMechanism_uBDMech hv hvw hε ht_mem hFam
  have hunb_a := isUnbiasedEstimator1_uBDEstimator1 hv hvw hε hα ht_mem
    (fun h ↦ ht ▸ simplexPointMass_ne_last hk1 (hkv_lt h)) hFam
  have hunb_s := isUnbiasedEstimator1_simpleUBDEstimator1 hv hvw hε hk1 hkv hkv_lt ht hFam
  have hmse1 : ∀ P : Fin w → ℝ, mseAt Q (uBDEstimator w v E b r ε α t 1) P =
      mseAt Q (simpleUBDEstimator w v k ε 1) P := fun P ↦ by
    rw [uBDEstimator_def, simpleUBDEstimator_def, mseAt_empAvgEstimator_one,
      mseAt_empAvgEstimator_one]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ mechSupport Q
    · congr 1; exact Finset.sum_congr rfl fun x _ ↦
        congrArg (· - P x) (uBDEstimator1_pointMass_eq_simple hv hvw hε hα hk1 hkv hkv_lt ht
          hFam hy x) ▸ rfl
    · rw [outputMarginal_eq_zero_of_notMem_mechSupport hQ P hy, zero_mul, zero_mul]
  have hwcm1 : worstCaseMSE Q (uBDEstimator w v E b r ε α t 1) = worstCaseMSE Q
      (simpleUBDEstimator w v k ε 1) := by
    rw [worstCaseMSE_def, worstCaseMSE_def]
    exact congrArg (fun f : (Fin w → ℝ) → ℝ ↦ sSup (f '' probSimplex w)) (funext hmse1)
  refine ⟨fun P hP n hn ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · rw [uBDEstimator_def, simpleUBDEstimator_def, mseAt_empAvgEstimator_eq_div hQ hunb_a hP hn,
      mseAt_empAvgEstimator_eq_div hQ hunb_s hP hn, ← uBDEstimator_def, ← simpleUBDEstimator_def,
      hmse1 P]
  · rw [uBDEstimator_def, simpleUBDEstimator_def, worstCaseMSE_empAvgEstimator_eq_div hQ hunb_a hn,
      worstCaseMSE_empAvgEstimator_eq_div hQ hunb_s hn, ← uBDEstimator_def,
      ← simpleUBDEstimator_def, hwcm1]
  · change asymptoticError Q (empAvgEstimator (uBDEstimator1 w v E b r ε α t)) =
      asymptoticError Q (empAvgEstimator (simpleUBDEstimator1 w v k ε))
    rw [asymptoticError_empAvgEstimator_eq hQ hunb_a, asymptoticError_empAvgEstimator_eq hQ hunb_s,
      ← uBDEstimator_def, ← simpleUBDEstimator_def, hwcm1]

/-! ### Section 5: Communication Cost and Minimal-Communication Converse (Remark 7) -/

/-- Communication cost $\log_2 |\mathrm{supp}(Q)|$ (bits per client, `cor:comm_eff_uBD`). -/
noncomputable def mechCommCost {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ) : ℝ :=
  Real.logb 2 ((Finset.univ.filter (fun y ↦ ∃ x : Fin w, 0 < Q x y)).card : ℝ)

/-- Definitional unfolding of `mechCommCost`. -/
lemma mechCommCost_def {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ) : mechCommCost Q =
    Real.logb 2 ((Finset.univ.filter (fun y ↦ ∃ x : Fin w, 0 < Q x y)).card : ℝ) := by rfl

/-- Characterization of `mechCommCost` using any `DecidablePred (· ∈ mechSupport Q)`. -/
lemma mechCommCost_eq_logb_card_filter {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    [DecidablePred (· ∈ mechSupport Q)] :
    mechCommCost Q = Real.logb 2 ((Finset.univ.filter (· ∈ mechSupport Q)).card : ℝ) := by
  rw [mechCommCost_def]; exact congrArg (fun n : ℕ ↦ Real.logb 2 (n : ℝ))
    (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ mem_mechSupport_iff.symm))

/-- Support cardinality of a simple uBD mechanism: $|\mathrm{supp}(Q)| = b_k + (w - v)$. -/
theorem card_mechSupport_uBDMech_pointMass {w v k : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hkv : k ≤ v) {t : Fin v → ℝ}
    (ht : t = simplexPointMass v ⟨k - 1, by omega⟩) {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (hFam : IsUBDFamily v t E b r lam)
    [DecidablePred (· ∈ mechSupport (uBDMech w v E b r ε t))] :
    (Finset.univ.filter (· ∈ mechSupport (uBDMech w v E b r ε t))).card =
      b ⟨k - 1, by omega⟩ + (w - v) := by
  have _ := hv; have hw_pos : 0 < w := (by omega); let i₀ : Fin v := ⟨k - 1, by omega⟩
  obtain ⟨_, hBD⟩ := (isUBDFamily_iff.mp hFam) i₀ (by rw [ht]; simp [i₀])
  have ht_mem : t ∈ probSimplex v := ht ▸ simplexPointMass_mem_stdSimplex v i₀
  have hγsum := sum_uBDGamma_lt_one hε ht_mem hFam
  have hL : (Finset.univ.filter (fun yp : ProtOut v ↦
      Sum.inl yp ∈ mechSupport (uBDMech w v E b r ε t))).card = b i₀ := by
    rw [← hBD.card_eq]; refine Finset.card_bij (fun yp _ ↦ yp.1) (fun yp hyp ↦ by
      rw [Finset.mem_filter, uBDMech_def, mem_mechSupport_extremalULDPMech_inl hw_pos] at hyp
      exact (protOutLayerIdx_eq_of_uBDGamma_pos_pointMass ht ht_mem hFam hyp.2).1)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
    let yp : ProtOut v := ⟨e, Finset.card_pos.mp (by have := hBD.card_block_eq he; omega)⟩
    have hidx : protOutLayerIdx yp = i₀ := protOutLayerIdx_eq_iff.mpr (hBD.card_block_eq he)
    refine ⟨yp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [uBDMech_def, mem_mechSupport_extremalULDPMech_inl hw_pos, uBDGamma_pos_iff ε ht_mem hFam]
    exact ⟨hidx ▸ he, by rw [hidx, ht]; simp [i₀]⟩
  have hR : (Finset.univ.filter (fun x₀ : InvOut w v ↦
      Sum.inr x₀ ∈ mechSupport (uBDMech w v E b r ε t))).card = w - v := by
    have hall : Finset.univ.filter (fun x₀ : InvOut w v ↦
        Sum.inr x₀ ∈ mechSupport (uBDMech w v E b r ε t)) = Finset.univ :=
      (by ext x₀; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, uBDMech_def,
        mem_mechSupport_extremalULDPMech_inr] using hγsum)
    rw [hall, Finset.card_univ, Fintype.card_subtype, ← nonSensitiveSet_def,
      card_nonSensitiveSet hvw.le]
  have hsplit : (Finset.univ.filter (· ∈ mechSupport (uBDMech w v E b r ε t))).card =
      (Finset.univ.filter (fun yp : ProtOut v ↦
        Sum.inl yp ∈ mechSupport (uBDMech w v E b r ε t))).card +
      (Finset.univ.filter (fun x₀ : InvOut w v ↦
        Sum.inr x₀ ∈ mechSupport (uBDMech w v E b r ε t))).card :=
    (by simp only [Finset.card_filter, Fintype.sum_sum_type])
  rw [hsplit, hL, hR]

/-- For a symmetric simple uBD mechanism ($b_k = v$), `mechCommCost Q = log₂ w`. -/
theorem mechCommCost_uBDMech_pointMass_symm {w v k : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hkv : k ≤ v) {t : Fin v → ℝ}
    (ht : t = simplexPointMass v ⟨k - 1, by omega⟩) {E : Fin v → Finset (Finset (Fin v))}
    {b r lam : Fin v → ℕ} (hFam : IsUBDFamily v t E b r lam) (hbv : b ⟨k - 1, by omega⟩ = v) :
    mechCommCost (uBDMech w v E b r ε t) = Real.logb 2 (w : ℝ) := by
  classical
  rw [mechCommCost_eq_logb_card_filter,
    card_mechSupport_uBDMech_pointMass hv hvw hε hk1 hkv ht hFam, hbv, Nat.add_sub_cancel' hvw.le]

/-- Concrete $\log_2 w$ communication bound for $k = 1$ (`completeBlockDesign v 1`). -/
theorem mechCommCost_uBDMech_completeBD_one {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 < ε) {t : Fin v → ℝ} (ht : t = simplexPointMass v ⟨0, hv⟩) :
    mechCommCost (uBDMech w v (fun j ↦ completeBlockDesign v (j.1 + 1))
      (fun j ↦ completeBDBlocks v (j.1 + 1)) (fun j ↦ completeBDRep v (j.1 + 1)) ε t) =
      Real.logb 2 (w : ℝ) :=
  mechCommCost_uBDMech_pointMass_symm hv hvw hε le_rfl hv ht (isUBDFamily_completeBlockDesign v t)
    (by simp [completeBDBlocks_def, Nat.choose_one_right])

/-- Minimal-communication converse (unbiased form, `cor:comm_eff_uBD`):
$w \le |\mathrm{supp}(Q)|$. -/
theorem card_mechSupport_ge_of_unbiased {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) (hunb : ∃ Phat1, IsUnbiasedEstimator1 Q Phat1)
    [DecidablePred (· ∈ mechSupport Q)] : w ≤ (Finset.univ.filter (· ∈ mechSupport Q)).card := by
  rcases hunb with ⟨Phat1, hPhat1⟩; let S := Finset.univ.filter (· ∈ mechSupport Q)
  let R : (S → ℝ) →ₗ[ℝ] (Fin w → ℝ) :=
    { toFun := fun g x ↦ ∑ y : S, g y * Phat1 y.1 x
      map_add' := fun g₁ g₂ ↦ by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by ext x; simp [mul_assoc, Finset.mul_sum] }
  have hleft : ∀ c : Fin w → ℝ, R (supportEvalMap Q S c) = c := fun c ↦ by
    ext x; change ∑ y : S, (∑ x' : Fin w, c x' * Q x' y.1) * Phat1 y.1 x = c x
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    have hcol : ∀ x' : Fin w, ∑ y : S, c x' * (Q x' y.1 * Phat1 y.1 x) =
        c x' * pointMass w x' x := fun x' ↦ by
      rw [← Finset.mul_sum, Finset.sum_coe_sort S (fun y ↦ Q x' y * Phat1 y x),
        show ∑ y ∈ S, Q x' y * Phat1 y x = ∑ y : Y, Q x' y * Phat1 y x from by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ ↦ by
            by_cases hy : y ∈ mechSupport Q <;> simp [hy, eq_zero_of_notMem_mechSupport hQ],
        hPhat1.sum_mul_eq_pointMass x' x]
    simp_rw [hcol, pointMass_apply]; simp
  have hinj : Function.Injective (supportEvalMap Q S) := fun c₁ c₂ h ↦
    (by have := congrArg R h; rwa [hleft, hleft] at this)
  simpa only [Module.finrank_pi ℝ, Fintype.card_fin, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hinj

/-- Minimal-communication converse in bits per client (unbiased form, `cor:comm_eff_uBD`). -/
theorem mechCommCost_ge_logb_two_of_unbiased {w : ℕ} (hw : 1 ≤ w) {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) (hunb : ∃ Phat1, IsUnbiasedEstimator1 Q Phat1) :
    Real.logb 2 (w : ℝ) ≤ mechCommCost Q := by
  classical
  rw [mechCommCost_eq_logb_card_filter]; exact Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr hw) (by exact_mod_cast card_mechSupport_ge_of_unbiased hQ hunb)

/-- Minimal-communication converse (consistent estimation form, `cor:comm_eff_uBD`). -/
theorem card_mechSupport_ge_of_consistent {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {Phat : (n : ℕ) → (Fin n → Y) → Fin w → ℝ}
    (hcons : Filter.Tendsto (fun n ↦ worstCaseMSE Q (Phat n)) Filter.atTop (nhds 0))
    [DecidablePred (· ∈ mechSupport Q)] : w ≤ (Finset.univ.filter (· ∈ mechSupport Q)).card := by
  rcases Nat.eq_zero_or_pos w with rfl | hw; · exact Nat.zero_le _
  · by_contra! hlt; let S := Finset.univ.filter (· ∈ mechSupport Q)
    have hnot_inj : ¬ Function.Injective (supportEvalMap Q S) := fun hinj ↦ by
      have hdim := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_pi ℝ, Fintype.card_fin, Fintype.card_coe] at hdim
      dsimp only [S] at hdim; omega
    obtain ⟨h, hh0, hh_ker⟩ : ∃ h : Fin w → ℝ, h ≠ 0 ∧ supportEvalMap Q S h = 0 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj; push Not at hnot_inj
      rcases hnot_inj with ⟨h, hhker, hhne⟩; exact ⟨h, hhne, LinearMap.mem_ker.mp hhker⟩
    have hh_orth : ∀ y : Y, ∑ x : Fin w, h x * Q x y = 0 := fun y ↦ by
      by_cases hy : y ∈ mechSupport Q
      · exact congrFun hh_ker ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
      · exact Finset.sum_eq_zero fun x _ ↦ by rw [eq_zero_of_notMem_mechSupport hQ hy x, mul_zero]
    have hh_sum : ∑ x : Fin w, h x = 0 := by
      calc ∑ x : Fin w, h x = ∑ x : Fin w, h x * ∑ y : Y, Q x y := by simp [hQ.sum_eq_one]
        _ = ∑ y : Y, ∑ x : Fin w, h x * Q x y := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun y _ ↦ hh_orth y
    let hmax : ℝ := Finset.univ.sup' ⟨⟨0, hw⟩, Finset.mem_univ _⟩ (fun x ↦ |h x|)
    rcases Function.ne_iff.mp hh0 with ⟨x₀, hx₀⟩
    have hhmax_pos : 0 < hmax :=
      (abs_pos.mpr hx₀).trans_le (Finset.le_sup' (fun x ↦ |h x|) (Finset.mem_univ x₀))
    let δ : ℝ := 1 / (2 * (w : ℝ) * hmax); have hδ_pos : 0 < δ := (by positivity)
    let P₀ : Fin w → ℝ := fun _ ↦ 1 / (w : ℝ); let P₁ : Fin w → ℝ := fun x ↦ P₀ x + δ * h x
    have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw; have hw_ne := hw_pos.ne'
    have hP₀ : P₀ ∈ probSimplex w :=
      mem_probSimplex_iff.mpr ⟨fun _ ↦ by positivity, by simp [P₀, mul_inv_cancel₀ hw_ne]⟩
    have hP₁ : P₁ ∈ probSimplex w := mem_probSimplex_iff.mpr ⟨fun x ↦ by
      have hδh : |δ * h x| ≤ 1 / (2 * (w : ℝ)) := by
        rw [abs_mul, abs_of_pos hδ_pos, show 1 / (2 * (w : ℝ)) = δ * hmax from by
          dsimp [δ]; field_simp [hw_ne, hhmax_pos.ne']]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i ↦ |h i|) (Finset.mem_univ x))
          hδ_pos.le
      have := (abs_le.mp hδh).1
      have := one_div_le_one_div_of_le hw_pos (by linarith : (w : ℝ) ≤ 2 * (w : ℝ))
      dsimp only [P₁, P₀]; linarith, by simp only [P₁, Finset.sum_add_distrib, ← Finset.mul_sum,
        hh_sum, mul_zero, add_zero, hP₀.sum_eq_one]⟩
    have hmarg : ∀ y : Y, outputMarginal Q P₁ y = outputMarginal Q P₀ y := fun y ↦ by
      simp only [outputMarginal_apply, P₁, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum, hh_orth y, mul_zero, add_zero]
    have hlb : ∀ n : ℕ, δ ^ 2 * (∑ x : Fin w, (h x) ^ 2) / 4 ≤ worstCaseMSE Q (Phat n) := fun n ↦ by
      have hsamp : ∀ yn : Fin n → Y, sampleProb Q P₁ n yn = sampleProb Q P₀ n yn := fun yn ↦
        (by simp only [sampleProb_apply]; exact Finset.prod_congr rfl fun i _ ↦ hmarg (yn i))
      have hsum_add : δ ^ 2 * (∑ x : Fin w, (h x) ^ 2) / 2 ≤
          mseAt Q (Phat n) P₀ + mseAt Q (Phat n) P₁ := by
        rw [mseAt_def, mseAt_def]
        simp_rw [hsamp, ← Finset.sum_add_distrib, ← mul_add, ← Finset.sum_add_distrib]
        rw [show δ ^ 2 * (∑ x : Fin w, (h x) ^ 2) / 2 = ∑ yn : Fin n → Y, sampleProb Q P₀ n yn *
            (δ ^ 2 * (∑ x : Fin w, (h x) ^ 2) / 2) from by
              rw [← Finset.sum_mul, sum_sampleProb_eq_one hQ hP₀ n, one_mul]]
        refine Finset.sum_le_sum fun yn _ ↦ mul_le_mul_of_nonneg_left (by
          rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_le_sum fun x _ ↦ by
            nlinarith [sq_nonneg (2 * Phat n yn x - (P₀ x + P₁ x)),
              show P₁ x - P₀ x = δ * h x from by dsimp [P₁]; ring])
          (sampleProb_nonneg hQ hP₀ n yn)
      linarith [le_worstCaseMSE hQ (Phat n) hP₀, le_worstCaseMSE hQ (Phat n) hP₁]
    have hc_pos : 0 < ∑ x : Fin w, (h x) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ _, sq_pos_of_ne_zero hx₀⟩
    have hlim_pos : 0 < δ ^ 2 * (∑ x : Fin w, (h x) ^ 2) / 4 := (by positivity)
    linarith [ge_of_tendsto hcons (Filter.Eventually.of_forall hlb)]

/-- Minimal-communication converse in bits per client (`cor:comm_eff_uBD`). -/
theorem mechCommCost_ge_logb_two_of_consistent {w : ℕ} (hw : 1 ≤ w) {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {Phat : (n : ℕ) → (Fin n → Y) → Fin w → ℝ}
    (hcons : Filter.Tendsto (fun n ↦ worstCaseMSE Q (Phat n)) Filter.atTop (nhds 0)) :
    Real.logb 2 (w : ℝ) ≤ mechCommCost Q := by
  classical
  rw [mechCommCost_eq_logb_card_filter]; exact Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr hw) (by exact_mod_cast card_mechSupport_ge_of_consistent hQ hcons)

end Papers.arxiv_2509_24173
