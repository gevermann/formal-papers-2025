module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnuan Tian, Rob Shone, "Stochastic
   dynamic job scheduling with interruptible setup and processing times: An approach based on
   queueing control", arXiv:2509.06578, https://arxiv.org/abs/2509.06578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06578.HomogeneousBellman

/-!
# Fluid-Block Switch Potential for Homogeneous Networks

Scale-separated big-queue switch potential `swPot`, perturbation tolerance `ptEta`, queue
threshold `qThr`, and per-switch potential decrease `swPot_step_le` for `arXiv:2509.06578`.

## Main declarations

* `Papers.arxiv_2509_06578.swPot`: minimum switch-to-queue ratio potential over candidate
  sequences hitting `D_big`.
* `Papers.arxiv_2509_06578.swPot_step_le`: strict potential drop along `kStopPolicy K`
  switching steps on any connected homogeneous network.

## Source correspondence

* Appendix E (`\label{App_homsystem}`, L1270–1275) of
  `Tian_Shone_2025.tex`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2509_06578
open SimpleGraph

section SwitchPotential
variable {V : Type*} [Fintype V]


private noncomputable def bigCand (P : SchedulingNetwork V) (K : ℕ)
    (D_big : Finset P.DemandPoint) (v : V) : Finset (List P.DemandPoint) := by
  classical
  exact (P.candidateSeqs K ⟨v, 0⟩).filter fun s ↦ ∃ j ∈ D_big, j ∈ s

private lemma mem_bigCand_iff (P : SchedulingNetwork V) {K : ℕ}
    {D_big : Finset P.DemandPoint} {v : V} {s : List P.DemandPoint} :
    s ∈ bigCand P K D_big v ↔ s ∈ P.candidateSeqs K ⟨v, 0⟩ ∧ ∃ j ∈ D_big, j ∈ s := by
  classical
  simp [bigCand]

private lemma singleton_mem_bigCand (P : SchedulingNetwork V) {K : ℕ} (hK : 1 ≤ K)
    {D_big : Finset P.DemandPoint} {v : V} {j : P.DemandPoint} (hj : j ∈ D_big)
    (hne : (j : V) ≠ v) : [j] ∈ bigCand P K D_big v :=
  (mem_bigCand_iff P).mpr
    ⟨P.singleton_mem_candidateSeqs_iff.mpr ⟨hK, hne⟩, j, hj, List.mem_singleton.mpr rfl⟩

private lemma bigCand_nonempty (P : SchedulingNetwork V) {K : ℕ} (hK : 1 ≤ K)
    {D_big : Finset P.DemandPoint} (hD : D_big.Nonempty) {v : V}
    (hv : ∀ j ∈ D_big, (j : V) ≠ v) : (bigCand P K D_big v).Nonempty :=
  let ⟨j, hj⟩ := hD; ⟨[j], singleton_mem_bigCand P hK hj (hv j hj)⟩

private noncomputable def swRat (P : SchedulingNetwork V) (x₀ : State P) (v : V)
    (s : List P.DemandPoint) : ℝ :=
  P.maxQueueReal x₀ * P.seqSwitchTime ⟨v, 0⟩ s / P.homQueueTerm x₀ s

/-- Minimum normalized switch-to-queue ratio potential at location `v` relative to `D_big` and
`x₀`. -/
noncomputable def swPot (P : SchedulingNetwork V) (K : ℕ) (x₀ : State P)
    (D_big : Finset P.DemandPoint) (v : V) : ℝ := by
  classical
  exact if h : (bigCand P K D_big v).Nonempty ∧ ∀ j ∈ D_big, (j : V) ≠ v then
    ((bigCand P K D_big v).image (swRat P x₀ v)).min' (h.1.image _) else 0

private lemma swPot_of_valid (P : SchedulingNetwork V) (K : ℕ) (x₀ : State P)
    (D_big : Finset P.DemandPoint) (v : V) (hne : (bigCand P K D_big v).Nonempty)
    (hv : ∀ j ∈ D_big, (j : V) ≠ v) :
    swPot P K x₀ D_big v = ((bigCand P K D_big v).image (swRat P x₀ v)).min' (hne.image _) := by
  classical
  unfold swPot; exact dite_eq_left ⟨hne, hv⟩

private lemma swPot_of_not_valid (P : SchedulingNetwork V) (K : ℕ) (x₀ : State P)
    (D_big : Finset P.DemandPoint) (v : V) (h : ¬ ∀ j ∈ D_big, (j : V) ≠ v) :
    swPot P K x₀ D_big v = 0 := by
  classical
  unfold swPot; exact dite_eq_right fun hc ↦ h hc.2

private lemma homQueueTerm_le_of_forall_le {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu)
    (x : State P) {B : ℝ} (hB : 0 ≤ B) {s : List P.DemandPoint} (hnodup : s.Nodup)
    (hle : ∀ i ∈ s, (x.queue i : ℝ) ≤ B) : P.homQueueTerm x s ≤
      (P.numDemandPoints : ℝ) * P.homRatio ^ P.numDemandPoints * (B / (P.homMu - P.homLam)) := by
  have hden := sub_pos.mpr hlt; have h1 := (P.one_lt_homRatio hlt).le
  have hslen := P.length_le_numDemandPoints_of_nodup hnodup; rw [P.homQueueTerm_def]
  have hbd : ∀ k ∈ Finset.range s.length, P.homRatio ^ (s.length - 1 - k) *
      ((P.seqStopQueue x s k : ℝ) / (P.homMu - P.homLam)) ≤
      P.homRatio ^ P.numDemandPoints * (B / (P.homMu - P.homLam)) := fun k hk ↦ by
    have hklt := Finset.mem_range.mp hk; rw [P.seqStopQueue_of_lt x s hklt]
    exact mul_le_mul (pow_le_pow_right₀ h1 (by omega))
      (div_le_div_of_nonneg_right (hle s[k] (List.getElem_mem hklt)) hden.le)
      (div_nonneg (Nat.cast_nonneg _) hden.le) (pow_nonneg (P.homRatio_pos hlt).le _)
  have hsum : ∑ k ∈ Finset.range s.length, P.homRatio ^ (s.length - 1 - k) *
        ((P.seqStopQueue x s k : ℝ) / (P.homMu - P.homLam)) ≤
      (s.length : ℝ) * (P.homRatio ^ P.numDemandPoints * (B / (P.homMu - P.homLam))) := by
    simpa using Finset.sum_le_card_nsmul (Finset.range s.length) _ _ hbd
  rw [mul_assoc]; exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hslen)
    (mul_nonneg (pow_nonneg (P.homRatio_pos hlt).le _) (div_nonneg hB hden.le)))

private lemma homQueueTerm_sub_abs_le {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu)
    {x x₀ : State P} {B : ℝ} (hB : 0 ≤ B) (hq : ∀ i, |(x.queue i : ℝ) - (x₀.queue i : ℝ)| ≤ B)
    {s : List P.DemandPoint} (hnodup : s.Nodup) :
    |P.homQueueTerm x s - P.homQueueTerm x₀ s| ≤ P.homComplexity * (B / (P.homMu - P.homLam)) := by
  have hden := sub_pos.mpr hlt; have h1 := (P.one_lt_homRatio hlt).le
  have hslen := P.length_le_numDemandPoints_of_nodup hnodup
  rw [P.homQueueTerm_def, P.homQueueTerm_def, ← Finset.sum_sub_distrib]
  have hbd : ∀ k ∈ Finset.range s.length,
      |P.homRatio ^ (s.length - 1 - k) * ((P.seqStopQueue x s k : ℝ) / (P.homMu - P.homLam)) -
        P.homRatio ^ (s.length - 1 - k) * ((P.seqStopQueue x₀ s k : ℝ) / (P.homMu - P.homLam))| ≤
      P.homRatio ^ P.numDemandPoints * (B / (P.homMu - P.homLam)) := fun k hk ↦ by
    have hklt := Finset.mem_range.mp hk
    rw [P.seqStopQueue_of_lt x s hklt, P.seqStopQueue_of_lt x₀ s hklt, ← mul_sub, ← sub_div,
      abs_mul, abs_div, abs_of_pos (pow_pos (P.homRatio_pos hlt) _), abs_of_pos hden]
    exact mul_le_mul (pow_le_pow_right₀ h1 (by omega))
      (div_le_div_of_nonneg_right (hq s[k]) hden.le)
      (div_nonneg (abs_nonneg _) hden.le) (pow_nonneg (P.homRatio_pos hlt).le _)
  have hsum : ∑ k ∈ Finset.range s.length,
      |P.homRatio ^ (s.length - 1 - k) * ((P.seqStopQueue x s k : ℝ) / (P.homMu - P.homLam)) -
        P.homRatio ^ (s.length - 1 - k) * ((P.seqStopQueue x₀ s k : ℝ) / (P.homMu - P.homLam))| ≤
      (s.length : ℝ) * (P.homRatio ^ P.numDemandPoints * (B / (P.homMu - P.homLam))) := by
    simpa using Finset.sum_le_card_nsmul (Finset.range s.length) _ _ hbd
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
  rw [P.homComplexity_def, ← mul_assoc]
  have hlen : (s.length : ℝ) ≤ (P.numDemandPoints : ℝ) * (P.maxNodeDist : ℝ) :=
    (by exact_mod_cast hslen : (s.length : ℝ) ≤ P.numDemandPoints).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast P.one_le_maxNodeDist))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen
    (pow_nonneg (P.homRatio_pos hlt).le P.numDemandPoints)) (div_nonneg hB hden.le)

lemma swPot_bounds {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu) {K : ℕ}
    (hK : 1 ≤ K) (x₀ : State P) {D_big : Finset P.DemandPoint}
    (hmax : ∃ j ∈ D_big, (x₀.queue j : ℝ) = P.maxQueueReal x₀) (hX : 0 < P.maxQueueReal x₀)
    (v : V) : 0 ≤ swPot P K x₀ D_big v ∧
      swPot P K x₀ D_big v ≤ (P.maxNodeDist : ℝ) * (P.homMu - P.homLam) / P.switchRate := by
  classical
  have hden := sub_pos.mpr hlt; unfold swPot; split_ifs with h
  · refine ⟨?_, ?_⟩
    · obtain ⟨y, hy⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.1.image (swRat P x₀ v)))
      rw [← hy.2]; exact div_nonneg (mul_nonneg hX.le (P.seqSwitchTime_nonneg ⟨v, 0⟩ y))
        (P.homQueueTerm_nonneg hlt x₀ y)
    · obtain ⟨j, hjD, hjX⟩ := hmax
      refine (Finset.min'_le _ _ (Finset.mem_image_of_mem _
        (singleton_mem_bigCand P hK hjD (h.2 j hjD)))).trans ?_
      have hQ : P.homQueueTerm x₀ [j] = P.maxQueueReal x₀ / (P.homMu - P.homLam) := by
        rw [P.homQueueTerm_def, List.length_singleton, Finset.sum_range_one,
          P.seqStopQueue_of_lt x₀ [j] Nat.zero_lt_one]; simp [hjX]
      have hW : P.seqSwitchTime ⟨v, 0⟩ [j] ≤ (P.maxNodeDist : ℝ) / P.switchRate := by
        rw [P.seqSwitchTime_def, List.length_singleton, Finset.sum_range_one,
          P.stepSwitchTime_of_lt ⟨v, 0⟩ [j] Nat.zero_lt_one, seqPrevNode_zero]
        exact div_le_div_of_nonneg_right (by exact_mod_cast P.dist_le_maxNodeDist v j)
          P.switchRate_pos.le
      rw [swRat, hQ, show P.maxQueueReal x₀ * P.seqSwitchTime ⟨v, 0⟩ [j] /
          (P.maxQueueReal x₀ / (P.homMu - P.homLam)) =
          P.seqSwitchTime ⟨v, 0⟩ [j] * (P.homMu - P.homLam) by
        field_simp [ne_of_gt hX, ne_of_gt hden]]
      exact (mul_le_mul_of_nonneg_right hW hden.le).trans (le_of_eq (by ring))
  · exact ⟨le_rfl, div_nonneg (mul_nonneg (Nat.cast_nonneg _) hden.le) P.switchRate_pos.le⟩

/-- Geometric queue-scale separation ratio `1 / (8 * homComplexity)`. -/
noncomputable def scEps (P : SchedulingNetwork V) : ℝ := 1 / (8 * P.homComplexity)

lemma scEps_pos_lt_one {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu) :
    0 < scEps P ∧ scEps P < 1 := by
  have h1 := P.one_le_homComplexity hlt; unfold scEps
  exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Fluid-block relative queue perturbation tolerance. -/
noncomputable def ptEta (P : SchedulingNetwork V) : ℝ :=
  scEps P ^ (P.numDemandPoints + 1) / (32 * P.homComplexity ^ 2)

lemma ptEta_pos {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu) : 0 < ptEta P :=
  div_pos (pow_pos (scEps_pos_lt_one hlt).1 _)
    (mul_pos (by norm_num) (sq_pos_of_pos (P.homComplexity_pos hlt)))

private lemma ptEta_le_pow_div4 {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu) {m : ℕ}
    (hm : m ≤ P.numDemandPoints + 1) : ptEta P ≤ scEps P ^ m / 4 := by
  have hε := scEps_pos_lt_one hlt; have hC2 : 1 ≤ P.homComplexity ^ 2 :=
    one_le_pow₀ (P.one_le_homComplexity hlt)
  have h1 : ptEta P ≤ scEps P ^ (P.numDemandPoints + 1) / 32 :=
    div_le_div_of_nonneg_left (pow_nonneg hε.1.le _) (by norm_num) (by linarith)
  linarith [pow_le_pow_of_le_one hε.1.le hε.2.le hm, pow_nonneg hε.1.le m]

/-- High-queue threshold above which fluid-block switching decreases `swPot`. -/
noncomputable def qThr (P : SchedulingNetwork V) : ℝ :=
  (2 + 128 * P.homComplexity ^ 2 * (P.homMu - P.homLam) /
    (P.switchRate * (1 - P.trafficIntensity))) / scEps P ^ P.numDemandPoints

lemma qThr_pos {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu)
    (hρ : P.trafficIntensity < 1) : 0 < qThr P := by
  have hεd := pow_pos (scEps_pos_lt_one hlt).1 P.numDemandPoints
  have hden := sub_pos.mpr hlt; have h1ρ := sub_pos.mpr hρ; have hC := P.homComplexity_pos hlt
  have hτ := P.switchRate_pos; unfold qThr; positivity

lemma qThr_scaled {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu)
    (hρ : P.trafficIntensity < 1) {x₀ : State P} (hX : qThr P ≤ P.maxQueueReal x₀)
    {r : ℕ} (hr : r ≤ P.numDemandPoints) :
    0 < P.maxQueueReal x₀ ∧ 2 ≤ scEps P ^ r * P.maxQueueReal x₀ ∧
      128 * P.homComplexity ^ 2 * (P.homMu - P.homLam) ≤
        scEps P ^ r * P.maxQueueReal x₀ * (P.switchRate * (1 - P.trafficIntensity)) := by
  have hε := scEps_pos_lt_one hlt; have hεd := pow_pos hε.1 P.numDemandPoints
  have hden := sub_pos.mpr hlt; have h1ρ := sub_pos.mpr hρ; have hC := P.homComplexity_pos hlt
  have hτ := P.switchRate_pos
  have hnn : 0 ≤ 128 * P.homComplexity ^ 2 * (P.homMu - P.homLam) /
      (P.switchRate * (1 - P.trafficIntensity)) := by positivity
  have hmul : 2 + 128 * P.homComplexity ^ 2 * (P.homMu - P.homLam) /
      (P.switchRate * (1 - P.trafficIntensity)) ≤
      scEps P ^ P.numDemandPoints * P.maxQueueReal x₀ := by
    unfold qThr at hX; linarith [(div_le_iff₀ hεd).mp hX]
  have hXpos := lt_of_lt_of_le (qThr_pos hlt hρ) hX
  have hεr := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε.1.le hε.2.le hr) hXpos.le
  have hsc := (div_le_iff₀ (mul_pos hτ h1ρ)).mp (by linarith :
    128 * P.homComplexity ^ 2 * (P.homMu - P.homLam) / (P.switchRate * (1 - P.trafficIntensity)) ≤
      scEps P ^ P.numDemandPoints * P.maxQueueReal x₀)
  exact ⟨hXpos, by linarith, hsc.trans (mul_le_mul_of_nonneg_right hεr (mul_pos hτ h1ρ).le)⟩

/-- Guaranteed per-switch potential decrease quantum. -/
noncomputable def potDr (P : SchedulingNetwork V) : ℝ :=
  (P.maxNodeDist : ℝ) * (P.homMu - P.homLam) / (8 * P.switchRate * P.homComplexity)

lemma potDr_def (P : SchedulingNetwork V) : potDr P =
    (P.maxNodeDist : ℝ) * (P.homMu - P.homLam) / (8 * P.switchRate * P.homComplexity) := by rfl

private lemma potDr_eq (P : SchedulingNetwork V) (hlt : P.homLam < P.homMu) :
    potDr P = (P.homMu - P.homLam) /
      (8 * P.switchRate * (P.numDemandPoints : ℝ) * P.homRatio ^ P.numDemandPoints) := by
  unfold potDr; rw [P.homComplexity_def]
  have hM := ne_of_gt (Nat.cast_pos.mpr P.one_le_maxNodeDist : (0 : ℝ) < P.maxNodeDist)
  have hd := ne_of_gt (Nat.cast_pos.mpr P.numDemandPoints_pos : (0 : ℝ) < P.numDemandPoints)
  field_simp [hM, hd, ne_of_gt (pow_pos (P.homRatio_pos hlt) P.numDemandPoints),
    ne_of_gt P.switchRate_pos]

lemma potDr_pos {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu) : 0 < potDr P := by
  have hM : (0 : ℝ) < P.maxNodeDist := Nat.cast_pos.mpr P.one_le_maxNodeDist
  have hden := sub_pos.mpr hlt; have hC := P.homComplexity_pos hlt; have hτ := P.switchRate_pos
  unfold potDr; positivity

private lemma potDr_le_div_homQueueTerm {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu)
    {x₀ : State P} (hXpos : 0 < P.maxQueueReal x₀) {s : List P.DemandPoint} (hnodup : s.Nodup)
    (hQpos : 0 < P.homQueueTerm x₀ s) :
    4 * potDr P ≤ P.maxQueueReal x₀ * (1 / (2 * P.switchRate)) / P.homQueueTerm x₀ s := by
  have hden := sub_pos.mpr hlt; have hτ := P.switchRate_pos
  have hd := ne_of_gt (Nat.cast_pos.mpr P.numDemandPoints_pos : (0 : ℝ) < P.numDemandPoints)
  have hq := ne_of_gt (pow_pos (P.homRatio_pos hlt) P.numDemandPoints)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left
    (mul_nonneg hXpos.le (div_nonneg zero_le_one (mul_nonneg zero_le_two hτ.le))) hQpos
    (homQueueTerm_le_of_forall_le hlt x₀ hXpos.le hnodup fun i _ ↦ P.queue_le_maxQueueReal x₀ i))
  rw [potDr_eq P hlt]; field_simp [ne_of_gt hXpos, hd, hq, ne_of_gt hτ, ne_of_gt hden]; ring

private lemma bigCand_subset_kStopSigma1 {P : SchedulingNetwork V} (hhom : P.IsHomogeneous)
    (hρ : P.trafficIntensity < 1) {K : ℕ} {x₀ : State P} {r : ℕ} (hr : r ≤ P.numDemandPoints)
    {D_big : Finset P.DemandPoint}
    (hbig_lo : ∀ j ∈ D_big, scEps P ^ r * P.maxQueueReal x₀ ≤ (x₀.queue j : ℝ))
    (hX : qThr P ≤ P.maxQueueReal x₀) {x : State P}
    (hball : ∀ i, |(x.queue i : ℝ) - (x₀.queue i : ℝ)| ≤ ptEta P * P.maxQueueReal x₀)
    {s : List P.DemandPoint} (hs : s ∈ bigCand P K D_big x.loc) : s ∈ P.kStopSigma1 K x := by
  have hsub := P.lam_lt_mu_of_trafficIntensity_lt_one hρ; have hlt := hhom.homLam_lt_homMu hsub
  have hden := sub_pos.mpr hlt; have hτ := P.switchRate_pos; have h1ρ := sub_pos.mpr hρ
  have hρ_le1 : 1 - P.trafficIntensity ≤ 1 := by linarith [P.trafficIntensity_pos]
  have hC1 := P.one_le_homComplexity hlt
  rcases qThr_scaled hlt hρ hX hr with ⟨hXpos, _, hX_sc⟩
  have hη_le_r := ptEta_le_pow_div4 hlt (show r ≤ P.numDemandPoints + 1 by omega)
  rcases (mem_bigCand_iff P).mp hs with ⟨hcand0, j, hjD, hjs⟩
  have hcand : s ∈ P.candidateSeqs K x :=
    (P.candidateSeqs_congr_loc K (x := x) (y := ⟨x.loc, 0⟩) rfl).symm ▸ hcand0
  rcases P.mem_candidateSeqs_iff.mp hcand with ⟨_, _, hnodup, _⟩
  have hQx : P.homComplexity / (P.switchRate * (1 - P.trafficIntensity)) ≤ P.homQueueTerm x s := by
    have hjx : (3 / 4 : ℝ) * (scEps P ^ r * P.maxQueueReal x₀) ≤ (x.queue j : ℝ) := by
      linarith [hbig_lo j hjD, (abs_le.mp (hball j)).1, mul_le_mul_of_nonneg_right hη_le_r hXpos.le]
    refine le_trans ?_
      ((div_le_div_of_nonneg_right hjx hden.le).trans (P.homQueueTerm_ge_of_mem hlt x hjs))
    rw [le_div_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hτ h1ρ)]
    have hC_sq : P.homComplexity ≤ P.homComplexity ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hC_sq hden.le,
      mul_nonneg (sq_nonneg P.homComplexity) hden.le]
  have hQx_pos := lt_of_lt_of_le (div_pos (by linarith) (mul_pos hτ h1ρ)) hQx
  have hWy_le : ∀ y : State P, P.seqSwitchTime y s ≤ P.homComplexity / P.switchRate := fun y ↦
    (P.seqSwitchTime_le y hnodup).trans (div_le_div_of_nonneg_right (by
      rw [P.homComplexity_def]
      exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (one_le_pow₀ (P.one_lt_homRatio hlt).le)) hτ.le)
  have hgamma_for : ∀ y : State P, y.queue = x.queue →
      P.gammaThreshold y s 0 ≤ P.seqAvgReward y s 0 := fun y hyq ↦ by
    have hQy := P.homQueueTerm_congr_queue hyq s
    have hEy : P.homQueueTerm x s ≤ P.seqTotalTime y s 0 := by
      rw [hhom.seqTotalTime_zero_eq hsub y s, hQy]; linarith [P.homSwitchAmp_nonneg hlt y s]
    have hEy_pos := lt_of_lt_of_le hQx_pos hEy
    have hserv_pos : 0 < ∑ k ∈ Finset.range s.length, P.fluidServiceTime y s 0 k := by
      rw [P.sum_fluidServiceTime_eq_seqTotalTime_sub, sub_zero,
        hhom.seqTotalTime_zero_eq hsub y s, hQy]; linarith [P.homSwitchAmp_ge_seqSwitchTime hlt y s]
    rw [hhom.gammaThreshold_eq y s 0 hserv_pos, hhom.seqAvgReward_eq y s 0 (ne_of_gt hEy_pos),
      zero_add]; refine mul_le_mul_of_nonneg_left ?_ (mul_pos P.homCost_pos P.homMu_pos).le
    have h2 := mul_le_mul_of_nonneg_left hQx h1ρ.le
    rw [show (1 - P.trafficIntensity) *
        (P.homComplexity / (P.switchRate * (1 - P.trafficIntensity))) =
        P.homComplexity / P.switchRate by field_simp [ne_of_gt h1ρ, ne_of_gt hτ]] at h2
    have hdiv_le : P.seqSwitchTime y s / P.seqTotalTime y s 0 ≤ 1 - P.trafficIntensity := by
      rw [div_le_iff₀ hEy_pos]; linarith [hWy_le y, mul_le_mul_of_nonneg_left hEy h1ρ.le]
    linarith
  rw [P.kStopSigma1_def, P.mem_sigma1On_iff]; refine ⟨hcand, ?_, hgamma_for x rfl, ?_⟩
  · have hB := P.seqTotalTime_zero_pos_of_mem_candidateSeqs hsub hcand
    rw [hhom.deriv_seqAvgReward_zero_nonpos_iff hsub x s hB, hhom.seqTotalTime_zero_eq hsub x s]
    have h1 : P.homRatio ^ s.length * P.seqSwitchTime x s ≤ P.homComplexity / P.switchRate :=
      (mul_le_mul (pow_le_pow_right₀ (P.one_lt_homRatio hlt).le
          (P.length_le_numDemandPoints_of_nodup hnodup)) (P.seqSwitchTime_le x hnodup)
        (P.seqSwitchTime_nonneg x s) (pow_nonneg (P.homRatio_pos hlt).le _)).trans
        (le_of_eq (by rw [P.homComplexity_def]; ring))
    have h2 : P.homComplexity / P.switchRate ≤ P.homQueueTerm x s :=
      (div_le_div_of_nonneg_left (by linarith) (mul_pos hτ h1ρ)
        (mul_le_of_le_one_right hτ.le hρ_le1)).trans hQx
    linarith [P.homSwitchAmp_nonneg hlt x s]
  · by_cases h1 : s.length = 1
    · exact Or.inl h1
    · rcases P.mem_candidateSeqs_iff.mp hcand with ⟨hs1, _, _, _⟩
      exact Or.inr ⟨by omega, fun i _ ↦ hgamma_for (x.moveTo P i) (State.moveTo_queue P x i)⟩

private lemma mem_bigCand_of_ge_singleton {P : SchedulingNetwork V} (hhom : P.IsHomogeneous)
    (hρ : P.trafficIntensity < 1) {K : ℕ} {x₀ : State P} {r : ℕ} (hr : r ≤ P.numDemandPoints)
    {D_big : Finset P.DemandPoint}
    (hbig_lo : ∀ j ∈ D_big, scEps P ^ r * P.maxQueueReal x₀ ≤ (x₀.queue j : ℝ))
    (hsmall_hi : ∀ j ∉ D_big, (x₀.queue j : ℝ) ≤ scEps P ^ (r + 1) * P.maxQueueReal x₀)
    (hX : qThr P ≤ P.maxQueueReal x₀) {x : State P}
    (hball : ∀ i, |(x.queue i : ℝ) - (x₀.queue i : ℝ)| ≤ ptEta P * P.maxQueueReal x₀)
    {j_max : P.DemandPoint} (hj_maxD : j_max ∈ D_big) (hj_cand : [j_max] ∈ P.candidateSeqs K x)
    {s : List P.DemandPoint} (hs_cand : s ∈ P.candidateSeqs K x)
    (hpsi : P.seqAvgReward x [j_max] 0 ≤ P.seqAvgReward x s 0) :
    s ∈ bigCand P K D_big x.loc := by
  have hsub := P.lam_lt_mu_of_trafficIntensity_lt_one hρ; have hlt := hhom.homLam_lt_homMu hsub
  have hden := sub_pos.mpr hlt; have hτ := P.switchRate_pos; have h1ρ := sub_pos.mpr hρ
  have hρ_le1 : 1 - P.trafficIntensity ≤ 1 := by linarith [P.trafficIntensity_pos]
  have hC1 := P.one_le_homComplexity hlt; have hε := scEps_pos_lt_one hlt
  rcases qThr_scaled hlt hρ hX hr with ⟨hXpos, _, hX_sc⟩
  have hη_r1 := ptEta_le_pow_div4 hlt (Nat.add_le_add_right hr 1)
  have hη_r := ptEta_le_pow_div4 hlt (show r ≤ P.numDemandPoints + 1 by omega)
  set S_sc := scEps P ^ r * P.maxQueueReal x₀; set M_d : ℝ := (P.maxNodeDist : ℝ)
  rw [mem_bigCand_iff]
  refine ⟨(P.candidateSeqs_congr_loc K (x := x) (y := ⟨x.loc, 0⟩) rfl) ▸ hs_cand, ?_⟩
  by_contra! hnone
  rcases P.mem_candidateSeqs_iff.mp hs_cand with ⟨_, _, hnodup, _⟩
  have hE_s := P.seqTotalTime_zero_pos_of_mem_candidateSeqs hsub hs_cand
  have hE_j := P.seqTotalTime_zero_pos_of_mem_candidateSeqs hsub hj_cand
  rw [hhom.seqAvgReward_eq x [j_max] 0 (ne_of_gt hE_j),
    hhom.seqAvgReward_eq x s 0 (ne_of_gt hE_s), zero_add, zero_add] at hpsi
  have hdiv_le : P.seqSwitchTime x s / P.seqTotalTime x s 0 ≤
      P.seqSwitchTime x [j_max] / P.seqTotalTime x [j_max] 0 := by
    linarith [le_of_mul_le_mul_left hpsi (mul_pos P.homCost_pos P.homMu_pos)]
  have hW_j : P.seqSwitchTime x [j_max] ≤ M_d / P.switchRate := by
    rw [P.seqSwitchTime_def, List.length_singleton, Finset.sum_range_one,
      P.stepSwitchTime_of_lt x [j_max] Nat.zero_lt_one, seqPrevNode_zero]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (P.dist_le_maxNodeDist x.loc j_max)) hτ.le
  have hjx : (3 / 4 : ℝ) * S_sc ≤ (x.queue j_max : ℝ) := by
    linarith [hbig_lo j_max hj_maxD, (abs_le.mp (hball j_max)).1,
      mul_le_mul_of_nonneg_right hη_r hXpos.le]
  have hE_j_ge : (3 / 4 : ℝ) * S_sc / (P.homMu - P.homLam) ≤ P.seqTotalTime x [j_max] 0 := by
    rw [hhom.seqTotalTime_zero_eq hsub x [j_max]]
    linarith [P.homQueueTerm_ge_of_mem hlt x (List.mem_singleton.mpr rfl : j_max ∈ [j_max]),
      P.homSwitchAmp_nonneg hlt x [j_max], div_le_div_of_nonneg_right hjx hden.le]
  have hQ_s_le : P.homQueueTerm x s ≤ (5 / 32 : ℝ) * S_sc / (M_d * (P.homMu - P.homLam)) := by
    refine (homQueueTerm_le_of_forall_le hlt x
      (B := (5 / 4 : ℝ) * scEps P ^ (r + 1) * P.maxQueueReal x₀)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hε.1.le (r + 1))) hXpos.le) hnodup
      fun i hi ↦ by
        linarith [hsmall_hi i (fun hiD ↦ hnone i hiD hi), (abs_le.mp (hball i)).2,
          mul_le_mul_of_nonneg_right hη_r1 hXpos.le]).trans (le_of_eq ?_)
    dsimp [S_sc, M_d]; unfold scEps; rw [P.homComplexity_def, pow_succ']
    have hd := ne_of_gt (Nat.cast_pos.mpr P.numDemandPoints_pos : (0 : ℝ) < P.numDemandPoints)
    have hM := ne_of_gt (Nat.cast_pos.mpr P.one_le_maxNodeDist : (0 : ℝ) < P.maxNodeDist)
    field_simp [hd, hM, ne_of_gt (pow_pos (P.homRatio_pos hlt) P.numDemandPoints), ne_of_gt hden]
    ring
  have hamp_le : P.homSwitchAmp x s ≤ (1 / 4 : ℝ) * S_sc / (M_d * (P.homMu - P.homLam)) := by
    refine (P.homSwitchAmp_le_complexity hlt x hnodup).trans ?_
    rw [div_le_div_iff₀ hτ (mul_pos (Nat.cast_pos.mpr P.one_le_maxNodeDist) hden)]
    have hM_le_C : M_d ≤ P.homComplexity := by
      dsimp [M_d]; rw [P.homComplexity_def]; calc (P.maxNodeDist : ℝ) = 1 * _ * 1 := by ring
        _ ≤ (P.numDemandPoints : ℝ) * (P.maxNodeDist : ℝ) * P.homRatio ^ P.numDemandPoints :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast P.numDemandPoints_pos)
            (Nat.cast_nonneg _)) (one_le_pow₀ (P.one_lt_homRatio hlt).le) zero_le_one
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hCM : P.homComplexity * (M_d * (P.homMu - P.homLam)) ≤
        P.homComplexity ^ 2 * (P.homMu - P.homLam) := by
      simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM_le_C (by linarith)) hden.le
    linarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hτ.le hρ_le1)
      (mul_nonneg (pow_nonneg hε.1.le r) hXpos.le), mul_nonneg (sq_nonneg P.homComplexity) hden.le]
  have hE_s_le : P.seqTotalTime x s 0 ≤ (13 / 32 : ℝ) * S_sc / (M_d * (P.homMu - P.homLam)) := by
    rw [hhom.seqTotalTime_zero_eq hsub x s]; linarith [show (1 / 4 : ℝ) * S_sc /
      (M_d * (P.homMu - P.homLam)) + (5 / 32 : ℝ) * S_sc / (M_d * (P.homMu - P.homLam)) =
      (13 / 32 : ℝ) * S_sc / (M_d * (P.homMu - P.homLam)) by ring]
  have h1 : (1 / P.switchRate) * ((3 / 4 : ℝ) * S_sc / (P.homMu - P.homLam)) ≤
      (M_d / P.switchRate) * ((13 / 32 : ℝ) * S_sc / (M_d * (P.homMu - P.homLam))) :=
    (mul_le_mul (P.seqSwitchTime_ge_of_mem_candidateSeqs hs_cand) hE_j_ge
        (div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hε.1.le r) hXpos.le)) hden.le)
        (P.seqSwitchTime_nonneg x s)).trans (((div_le_div_iff₀ hE_s hE_j).mp hdiv_le).trans
          (mul_le_mul hW_j hE_s_le hE_s.le (div_nonneg (Nat.cast_nonneg _) hτ.le)))
  have hM_ne : M_d ≠ 0 := ne_of_gt (Nat.cast_pos.mpr P.one_le_maxNodeDist)
  rw [show (M_d / P.switchRate) * ((13 / 32 : ℝ) * S_sc / (M_d * (P.homMu - P.homLam))) =
      (1 / P.switchRate) * ((13 / 32 : ℝ) * S_sc / (P.homMu - P.homLam)) by
    field_simp [hM_ne, ne_of_gt hτ, ne_of_gt hden]] at h1
  have h2 := (div_le_div_iff_of_pos_right hden).mp (le_of_mul_le_mul_left h1 (div_pos one_pos hτ))
  linarith [mul_pos (pow_pos hε.1 r) hXpos]

private lemma swRat_le_pot_add_drop {P : SchedulingNetwork V} (hhom : P.IsHomogeneous)
    (hρ : P.trafficIntensity < 1) {K : ℕ} (hK : 1 ≤ K) {x₀ : State P} {r : ℕ}
    (hr : r ≤ P.numDemandPoints) {D_big : Finset P.DemandPoint}
    (hmax : ∃ j ∈ D_big, (x₀.queue j : ℝ) = P.maxQueueReal x₀)
    (hbig_lo : ∀ j ∈ D_big, scEps P ^ r * P.maxQueueReal x₀ ≤ (x₀.queue j : ℝ))
    (hX : qThr P ≤ P.maxQueueReal x₀) {x : State P}
    (hball : ∀ i, |(x.queue i : ℝ) - (x₀.queue i : ℝ)| ≤ ptEta P * P.maxQueueReal x₀)
    (hv_not_big : ∀ j ∈ D_big, (j : V) ≠ x.loc) {sStar : List P.DemandPoint}
    (hsStar_big : sStar ∈ bigCand P K D_big x.loc)
    (hmax_psi : ∀ s ∈ bigCand P K D_big x.loc, P.seqAvgReward x s 0 ≤ P.seqAvgReward x sStar 0) :
    swRat P x₀ x.loc sStar ≤ swPot P K x₀ D_big x.loc + potDr P := by
  have hsub := P.lam_lt_mu_of_trafficIntensity_lt_one hρ; have hlt := hhom.homLam_lt_homMu hsub
  have hden := sub_pos.mpr hlt; have hτ := P.switchRate_pos; have h1ρ := sub_pos.mpr hρ
  have hρ_le1 : 1 - P.trafficIntensity ≤ 1 := by linarith [P.trafficIntensity_pos]
  have hC1 := P.one_le_homComplexity hlt; have hε := scEps_pos_lt_one hlt
  rcases qThr_scaled hlt hρ hX le_rfl with ⟨hXpos, _, hX_sc⟩
  obtain ⟨j_max, hj_maxD, hj_maxX⟩ := hmax
  have hbig_ne := bigCand_nonempty P hK ⟨j_max, hj_maxD⟩ hv_not_big
  have hpot_eq := swPot_of_valid P K x₀ D_big x.loc hbig_ne hv_not_big
  obtain ⟨sMin, hsMin_big, hsMin_val⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ (hbig_ne.image (swRat P x₀ x.loc)))
  set ξ : ℝ := 1 / (32 * P.homComplexity)
  have hξ : 0 < ξ ∧ ξ ≤ 1 / 32 := ⟨div_pos zero_lt_one (by linarith),
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)⟩
  have hpert : ∀ s ∈ bigCand P K D_big x.loc, 0 < P.homQueueTerm x₀ s ∧
      (1 - ξ) * P.homQueueTerm x₀ s ≤ P.homQueueTerm x s ∧
      P.seqTotalTime x s 0 ≤ (1 + 2 * ξ) * P.homQueueTerm x₀ s := fun s hsB ↦ by
    rcases (mem_bigCand_iff P).mp hsB with ⟨hc0, jB, hjBD, hjBs⟩
    rcases P.mem_candidateSeqs_iff.mp hc0 with ⟨_, _, hnd, _⟩
    have hQ0_ge : scEps P ^ P.numDemandPoints * P.maxQueueReal x₀ / (P.homMu - P.homLam) ≤
        P.homQueueTerm x₀ s :=
      (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hε.1.le hε.2.le hr) hXpos.le).trans (hbig_lo jB hjBD)) hden.le).trans
        (P.homQueueTerm_ge_of_mem hlt x₀ hjBs)
    have hQ0_pos := lt_of_lt_of_le
      (div_pos (mul_pos (pow_pos hε.1 P.numDemandPoints) hXpos) hden) hQ0_ge
    have hdiff_ξ : |P.homQueueTerm x s - P.homQueueTerm x₀ s| ≤ ξ * P.homQueueTerm x₀ s := by
      refine (homQueueTerm_sub_abs_le hlt (mul_nonneg (ptEta_pos hlt).le hXpos.le) hball hnd).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_left hQ0_ge hξ.1.le))
      dsimp [ξ, ptEta]; rw [pow_succ', show P.homComplexity *
          (scEps P * scEps P ^ P.numDemandPoints / (32 * P.homComplexity ^ 2) *
            P.maxQueueReal x₀ / (P.homMu - P.homLam)) =
          scEps P * (1 / (32 * P.homComplexity) * (scEps P ^ P.numDemandPoints *
            P.maxQueueReal x₀ / (P.homMu - P.homLam))) by
        field_simp [ne_of_gt (by linarith : 0 < P.homComplexity), ne_of_gt hden]]
      exact mul_le_of_le_one_left (mul_nonneg hξ.1.le
        (div_nonneg (mul_nonneg (pow_nonneg hε.1.le P.numDemandPoints) hXpos.le) hden.le)) hε.2.le
    have hamp_ξ : P.homSwitchAmp x s ≤ ξ * P.homQueueTerm x₀ s := by
      refine (P.homSwitchAmp_le_complexity hlt x hnd).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_left hQ0_ge hξ.1.le))
      dsimp [ξ]; rw [mul_div_assoc', div_le_div_iff₀ hτ hden]
      refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 32 * P.homComplexity)
      rw [show 32 * P.homComplexity * (P.homComplexity * (P.homMu - P.homLam)) =
          32 * P.homComplexity ^ 2 * (P.homMu - P.homLam) by ring,
        show 32 * P.homComplexity * (1 / (32 * P.homComplexity) *
          (scEps P ^ P.numDemandPoints * P.maxQueueReal x₀) * P.switchRate) =
          (scEps P ^ P.numDemandPoints * P.maxQueueReal x₀) * P.switchRate by
        field_simp [ne_of_gt (by linarith : 0 < P.homComplexity)]]
      linarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hτ.le hρ_le1)
        (mul_nonneg (pow_nonneg hε.1.le P.numDemandPoints) hXpos.le),
        mul_nonneg (sq_nonneg P.homComplexity) hden.le]
    have habs := abs_le.mp hdiff_ξ
    exact ⟨hQ0_pos, by linarith, by rw [hhom.seqTotalTime_zero_eq hsub x s]; linarith⟩
  have hpsi_min := hmax_psi sMin hsMin_big
  have hsMin_c : sMin ∈ P.candidateSeqs K x :=
    (P.candidateSeqs_congr_loc K (x := x) (y := ⟨x.loc, 0⟩) rfl).symm ▸
      ((mem_bigCand_iff P).mp hsMin_big).1
  have hsStar_c : sStar ∈ P.candidateSeqs K x :=
    (P.candidateSeqs_congr_loc K (x := x) (y := ⟨x.loc, 0⟩) rfl).symm ▸
      ((mem_bigCand_iff P).mp hsStar_big).1
  have hE_min := P.seqTotalTime_zero_pos_of_mem_candidateSeqs hsub hsMin_c
  have hE_star := P.seqTotalTime_zero_pos_of_mem_candidateSeqs hsub hsStar_c
  rw [hhom.seqAvgReward_eq x sMin 0 (ne_of_gt hE_min),
    hhom.seqAvgReward_eq x sStar 0 (ne_of_gt hE_star), zero_add, zero_add] at hpsi_min
  have hdiv_le : P.seqSwitchTime x sStar / P.seqTotalTime x sStar 0 ≤
      P.seqSwitchTime x sMin / P.seqTotalTime x sMin 0 := by
    linarith [le_of_mul_le_mul_left hpsi_min (mul_pos P.homCost_pos P.homMu_pos)]
  rcases hpert sStar hsStar_big with ⟨hQ0_s, _, hp_s2⟩
  rcases hpert sMin hsMin_big with ⟨hQ0_m, hp_m1, _⟩
  have hE_ge : P.homQueueTerm x sMin ≤ P.seqTotalTime x sMin 0 := by
    rw [hhom.seqTotalTime_zero_eq hsub x sMin]; linarith [P.homSwitchAmp_nonneg hlt x sMin]
  have hcomb := ((div_le_div_of_nonneg_left (P.seqSwitchTime_nonneg x sStar) hE_star hp_s2).trans
    hdiv_le).trans (div_le_div_of_nonneg_left (P.seqSwitchTime_nonneg x sMin)
      (mul_pos (by linarith [hξ.2]) hQ0_m) (hp_m1.trans hE_ge))
  rw [P.seqSwitchTime_congr_loc (x := x) (y := ⟨x.loc, 0⟩) rfl,
    P.seqSwitchTime_congr_loc (x := x) (y := ⟨x.loc, 0⟩) rfl] at hcomb
  have hrat : swRat P x₀ x.loc sStar ≤ ((1 + 2 * ξ) / (1 - ξ)) * swRat P x₀ x.loc sMin := by
    have hm := mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg hXpos.le (by linarith [hξ.1] : 0 ≤ 1 + 2 * ξ))
    have hL : P.maxQueueReal x₀ * (1 + 2 * ξ) *
        (P.seqSwitchTime ⟨x.loc, 0⟩ sStar / ((1 + 2 * ξ) * P.homQueueTerm x₀ sStar)) =
        swRat P x₀ x.loc sStar := by
      unfold swRat; field_simp [ne_of_gt (by linarith [hξ.1] : 0 < 1 + 2 * ξ), ne_of_gt hQ0_s]
    have hR : P.maxQueueReal x₀ * (1 + 2 * ξ) *
        (P.seqSwitchTime ⟨x.loc, 0⟩ sMin / ((1 - ξ) * P.homQueueTerm x₀ sMin)) =
        ((1 + 2 * ξ) / (1 - ξ)) * swRat P x₀ x.loc sMin := by
      unfold swRat; field_simp [ne_of_gt (by linarith [hξ.2] : 0 < 1 - ξ), ne_of_gt hQ0_m]
    rwa [hL, hR] at hm
  rw [hsMin_val, ← hpot_eq] at hrat
  have hpot_bds := swPot_bounds hlt hK x₀ ⟨j_max, hj_maxD, hj_maxX⟩ hXpos x.loc
  have h3ξ : (1 + 2 * ξ) / (1 - ξ) - 1 ≤ 4 * ξ := by
    rw [div_sub_one (ne_of_gt (by linarith [hξ.2])), div_le_iff₀ (by linarith [hξ.2])]
    nlinarith [hξ.1, hξ.2]
  have herr : 4 * ξ * ((P.maxNodeDist : ℝ) * (P.homMu - P.homLam) / P.switchRate) = potDr P := by
    dsimp [ξ, potDr]; field_simp [ne_of_gt (by linarith : 0 < P.homComplexity), ne_of_gt hτ]; ring
  linarith [mul_le_mul h3ξ hpot_bds.2 hpot_bds.1 (by positivity)]

private lemma swPot_shortestPathNext_le [LinearOrder V] {P : SchedulingNetwork V}
    (hlt : P.homLam < P.homMu) {K : ℕ} (hK : 1 ≤ K) {x₀ : State P} (hXpos : 0 < P.maxQueueReal x₀)
    {r : ℕ} {D_big : Finset P.DemandPoint} (hD_ne : D_big.Nonempty)
    (hbig_lo : ∀ j ∈ D_big, scEps P ^ r * P.maxQueueReal x₀ ≤ (x₀.queue j : ℝ))
    (hsmall_hi : ∀ j ∉ D_big, (x₀.queue j : ℝ) ≤ scEps P ^ (r + 1) * P.maxQueueReal x₀)
    {v : V} (hv_not_big : ∀ j ∈ D_big, (j : V) ≠ v) {i₀ : P.DemandPoint}
    {tail : List P.DemandPoint} (hs_big : (i₀ :: tail) ∈ bigCand P K D_big v)
    (hpot_le : swPot P K x₀ D_big v ≤ swRat P x₀ v (i₀ :: tail)) :
    swPot P K x₀ D_big (P.shortestPathNext v (i₀ : V)) ≤
      swRat P x₀ v (i₀ :: tail) - 2 * potDr P := by
  have hden := sub_pos.mpr hlt; have hτ := P.switchRate_pos; have hε := scEps_pos_lt_one hlt
  rcases (mem_bigCand_iff P).mp hs_big with ⟨hcand, jS, hjSD, hjSs⟩
  rcases P.mem_candidateSeqs_iff.mp hcand with ⟨hs1, hsK, hnodup, _⟩
  have hi₀_ne : (i₀ : V) ≠ v := by simpa using P.head_ne_loc_of_mem_candidateSeqs hcand hs1
  set u' := P.shortestPathNext v (i₀ : V)
  have hdist_step : P.graph.dist v (i₀ : V) = P.graph.dist u' (i₀ : V) + 1 :=
    (P.dist_shortestPathNext_add_one hi₀_ne.symm).symm
  have hQ0_pos : 0 < P.homQueueTerm x₀ (i₀ :: tail) := lt_of_lt_of_le
    (div_pos (lt_of_lt_of_le (mul_pos (pow_pos hε.1 r) hXpos) (hbig_lo jS hjSD)) hden)
    (P.homQueueTerm_ge_of_mem hlt x₀ hjSs)
  have hstep_drop : 2 * potDr P ≤
      P.maxQueueReal x₀ * (1 / (2 * P.switchRate)) / P.homQueueTerm x₀ (i₀ :: tail) :=
    (by linarith [potDr_pos hlt] : 2 * potDr P ≤ 4 * potDr P).trans
      (potDr_le_div_homQueueTerm hlt hXpos hnodup hQ0_pos)
  by_cases hu'_big : ∀ j ∈ D_big, (j : V) ≠ u'
  · have hu'_ne := bigCand_nonempty P hK hD_ne hu'_big
    have hpot_u' := swPot_of_valid P K x₀ D_big u' hu'_ne hu'_big
    by_cases hu'_i0 : u' = (i₀ : V)
    · have hi0_not_big : i₀ ∉ D_big := fun h ↦ hu'_big i₀ h hu'_i0.symm
      have htail_j : ∃ j ∈ D_big, j ∈ tail := by
        rcases List.mem_cons.mp hjSs with rfl | hm
        · exact absurd hjSD hi0_not_big
        · exact ⟨jS, hjSD, hm⟩
      rcases tail with _ | ⟨i₁, tail'⟩
      · rcases htail_j with ⟨_, _, hm⟩; cases hm
      · have hi1_ne : (i₁ : V) ≠ u' := by
          rw [hu'_i0]; intro heq
          exact (List.nodup_cons.mp hnodup).1 (Subtype.ext heq ▸ List.mem_cons_self)
        have htail_cand : (i₁ :: tail') ∈ P.candidateSeqs K ⟨u', 0⟩ := by
          rw [P.mem_candidateSeqs_iff]; simp only [List.length_cons] at hsK ⊢
          refine ⟨by simp, by omega, (List.nodup_cons.mp hnodup).2, fun a ha ↦ ?_⟩
          simp only [List.head?_cons, Option.some.injEq] at ha; exact ha ▸ hi1_ne
        have hmin_le : swPot P K x₀ D_big u' ≤ swRat P x₀ u' (i₁ :: tail') := by
          rw [hpot_u']; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
            ((mem_bigCand_iff P).mpr ⟨htail_cand, htail_j⟩))
        have hdist1 : P.graph.dist v (i₀ : V) = 1 := by
          have hd0 : P.graph.dist u' (i₀ : V) = 0 := by simp [hu'_i0]
          omega
        have hW_rel : P.seqSwitchTime ⟨v, 0⟩ (i₀ :: i₁ :: tail') =
            1 / P.switchRate + P.seqSwitchTime ⟨u', 0⟩ (i₁ :: tail') := by
          have hm : (⟨v, 0⟩ : State P).moveTo P i₀ = ⟨u', 0⟩ := by ext1 <;> simp [hu'_i0]
          simpa [hdist1, hm] using P.seqSwitchTime_cons ⟨v, 0⟩ i₀ (i₁ :: tail')
        rcases htail_j with ⟨jT, hjTD, hjTs⟩
        have hQ_tail_ge := (div_le_div_of_nonneg_right (hbig_lo jT hjTD) hden.le).trans
          (P.homQueueTerm_ge_of_mem hlt x₀ hjTs)
        have hQ_tail_pos :=
          lt_of_lt_of_le (div_pos (mul_pos (pow_pos hε.1 r) hXpos) hden) hQ_tail_ge
        have hQ_cons_le : P.homQueueTerm x₀ (i₀ :: i₁ :: tail') ≤
            (1 + P.homRatio ^ P.numDemandPoints * scEps P) * P.homQueueTerm x₀ (i₁ :: tail') := by
          rw [P.homQueueTerm_cons]
          have hpow := pow_le_pow_right₀ (P.one_lt_homRatio hlt).le
            (P.length_le_numDemandPoints_of_nodup (List.nodup_cons.mp hnodup).2)
          have hterm : P.homRatio ^ (i₁ :: tail').length *
              ((x₀.queue i₀ : ℝ) / (P.homMu - P.homLam)) ≤
              (P.homRatio ^ P.numDemandPoints * scEps P) *
                (scEps P ^ r * P.maxQueueReal x₀ / (P.homMu - P.homLam)) :=
            (mul_le_mul hpow (div_le_div_of_nonneg_right (hsmall_hi i₀ hi0_not_big) hden.le)
              (div_nonneg (Nat.cast_nonneg _) hden.le)
              (pow_nonneg (P.homRatio_pos hlt).le _)).trans (le_of_eq (by rw [pow_succ']; ring))
          linarith [mul_le_mul_of_nonneg_left hQ_tail_ge
            (mul_nonneg (pow_nonneg (P.homRatio_pos hlt).le P.numDemandPoints) hε.1.le)]
        have hq_eps_W : P.homRatio ^ P.numDemandPoints * scEps P *
            P.seqSwitchTime ⟨u', 0⟩ (i₁ :: tail') ≤ 1 / (8 * P.switchRate) := by
          refine (mul_le_mul_of_nonneg_left
            (P.seqSwitchTime_le ⟨u', 0⟩ (List.nodup_cons.mp hnodup).2)
            (mul_nonneg (pow_nonneg (P.homRatio_pos hlt).le P.numDemandPoints) hε.1.le)).trans
            (le_of_eq ?_)
          unfold scEps; rw [P.homComplexity_def]
          have hd := ne_of_gt (Nat.cast_pos.mpr P.numDemandPoints_pos : (0 : ℝ) < P.numDemandPoints)
          have hM := ne_of_gt (Nat.cast_pos.mpr P.one_le_maxNodeDist : (0 : ℝ) < P.maxNodeDist)
          field_simp [hd, hM, ne_of_gt (pow_pos (P.homRatio_pos hlt) P.numDemandPoints),
            ne_of_gt hτ]
        have hrat_tail : swRat P x₀ u' (i₁ :: tail') ≤ swRat P x₀ v (i₀ :: i₁ :: tail') -
            P.maxQueueReal x₀ * (1 / (2 * P.switchRate)) /
              P.homQueueTerm x₀ (i₀ :: i₁ :: tail') := by
          unfold swRat; rw [← sub_div, div_le_div_iff₀ hQ_tail_pos hQ0_pos]
          refine (mul_le_mul_of_nonneg_left hQ_cons_le
            (mul_nonneg hXpos.le (P.seqSwitchTime_nonneg ⟨u', 0⟩ (i₁ :: tail')))).trans ?_
          have h18 : 1 / (8 * P.switchRate) + 1 / (2 * P.switchRate) ≤ 1 / P.switchRate := by
            rw [show 1 / (8 * P.switchRate) + 1 / (2 * P.switchRate) =
              (5 / 8 : ℝ) * (1 / P.switchRate) by ring]; linarith [div_pos zero_lt_one hτ]
          have h2 : P.seqSwitchTime ⟨u', 0⟩ (i₁ :: tail') *
              (1 + P.homRatio ^ P.numDemandPoints * scEps P) ≤
              P.seqSwitchTime ⟨v, 0⟩ (i₀ :: i₁ :: tail') - 1 / (2 * P.switchRate) := by
            rw [hW_rel]; linarith [show P.seqSwitchTime ⟨u', 0⟩ (i₁ :: tail') *
              (1 + P.homRatio ^ P.numDemandPoints * scEps P) =
              P.seqSwitchTime ⟨u', 0⟩ (i₁ :: tail') + P.homRatio ^ P.numDemandPoints *
                scEps P * P.seqSwitchTime ⟨u', 0⟩ (i₁ :: tail') by ring]
          linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hXpos.le)
            hQ_tail_pos.le]
        linarith
    · have hs_u'_cand : (i₀ :: tail) ∈ P.candidateSeqs K ⟨u', 0⟩ := by
        rw [P.mem_candidateSeqs_iff]; refine ⟨hs1, hsK, hnodup, fun a ha ↦ ?_⟩
        simp only [List.head?_cons, Option.some.injEq] at ha; exact ha ▸ Ne.symm hu'_i0
      have hmin_le : swPot P K x₀ D_big u' ≤ swRat P x₀ u' (i₀ :: tail) := by
        rw [hpot_u']; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
          ((mem_bigCand_iff P).mpr ⟨hs_u'_cand, jS, hjSD, hjSs⟩))
      have hW_diff : P.seqSwitchTime ⟨v, 0⟩ (i₀ :: tail) =
          1 / P.switchRate + P.seqSwitchTime ⟨u', 0⟩ (i₀ :: tail) := by
        rw [P.seqSwitchTime_cons, P.seqSwitchTime_cons,
          P.seqSwitchTime_congr_loc (x := (⟨v, 0⟩ : State P).moveTo P i₀)
            (y := (⟨u', 0⟩ : State P).moveTo P i₀) (by simp) tail]
        dsimp only; rw [hdist_step, Nat.cast_add, Nat.cast_one, add_div]; ring
      have hrat_diff : swRat P x₀ u' (i₀ :: tail) ≤ swRat P x₀ v (i₀ :: tail) -
          P.maxQueueReal x₀ * (1 / (2 * P.switchRate)) / P.homQueueTerm x₀ (i₀ :: tail) := by
        unfold swRat; rw [hW_diff, ← sub_div]; refine div_le_div_of_nonneg_right ?_ hQ0_pos.le
        rw [show P.maxQueueReal x₀ * (1 / P.switchRate + P.seqSwitchTime ⟨u', 0⟩ (i₀ :: tail)) -
          P.maxQueueReal x₀ * (1 / (2 * P.switchRate)) = P.maxQueueReal x₀ *
            P.seqSwitchTime ⟨u', 0⟩ (i₀ :: tail) + P.maxQueueReal x₀ * (1 / (2 * P.switchRate)) by
          ring]
        linarith [mul_nonneg hXpos.le (div_nonneg zero_le_one (mul_nonneg zero_le_two hτ.le))]
      linarith
  · rw [swPot_of_not_valid P K x₀ D_big u' hu'_big]
    have hbig_ne := bigCand_nonempty P hK hD_ne hv_not_big
    obtain ⟨sMin, hsMin_big, hsMin_val⟩ :=
      Finset.mem_image.mp (Finset.min'_mem _ (hbig_ne.image (swRat P x₀ v)))
    rcases (mem_bigCand_iff P).mp hsMin_big with ⟨hcMin, jM, hjMD, hjMs⟩
    rcases P.mem_candidateSeqs_iff.mp hcMin with ⟨_, _, hndMin, _⟩
    have hQ_min_pos := lt_of_lt_of_le
      (div_pos (lt_of_lt_of_le (mul_pos (pow_pos hε.1 r) hXpos) (hbig_lo jM hjMD)) hden)
      (P.homQueueTerm_ge_of_mem hlt x₀ hjMs)
    have hpot_ge : 2 * potDr P ≤ swPot P K x₀ D_big v := by
      rw [swPot_of_valid P K x₀ D_big v hbig_ne hv_not_big, ← hsMin_val]
      refine (by linarith [potDr_pos hlt] : 2 * potDr P ≤ 4 * potDr P).trans
        ((potDr_le_div_homQueueTerm hlt hXpos hndMin hQ_min_pos).trans ?_)
      unfold swRat; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_left zero_le_one hτ (by linarith)).trans
          (P.seqSwitchTime_ge_of_mem_candidateSeqs hcMin)) hXpos.le) hQ_min_pos.le
    linarith

lemma swPot_step_le [LinearOrder V] {P : SchedulingNetwork V} (hhom : P.IsHomogeneous)
    (hρ : P.trafficIntensity < 1) {K : ℕ} (hK : 1 ≤ K) {x₀ : State P} {r : ℕ}
    (hr : r ≤ P.numDemandPoints) {D_big : Finset P.DemandPoint}
    (hmax : ∃ j ∈ D_big, (x₀.queue j : ℝ) = P.maxQueueReal x₀)
    (hbig_lo : ∀ j ∈ D_big, scEps P ^ r * P.maxQueueReal x₀ ≤ (x₀.queue j : ℝ))
    (hsmall_hi : ∀ j ∉ D_big, (x₀.queue j : ℝ) ≤ scEps P ^ (r + 1) * P.maxQueueReal x₀)
    (hX : qThr P ≤ P.maxQueueReal x₀) {x : State P}
    (hball : ∀ i, |(x.queue i : ℝ) - (x₀.queue i : ℝ)| ≤ ptEta P * P.maxQueueReal x₀)
    (hcase2 : x.loc ∉ P.demandPoints ∨ ∃ hD : x.loc ∈ P.demandPoints, x.queue ⟨x.loc, hD⟩ = 0) :
    P.graph.Adj x.loc (P.kStopPolicy K x) ∧
      swPot P K x₀ D_big (P.kStopPolicy K x) ≤ swPot P K x₀ D_big x.loc - potDr P := by
  have hsub := P.lam_lt_mu_of_trafficIntensity_lt_one hρ; have hlt := hhom.homLam_lt_homMu hsub
  rcases qThr_scaled hlt hρ hX hr with ⟨hXpos, hX2, _⟩
  have hη_r := ptEta_le_pow_div4 hlt (show r ≤ P.numDemandPoints + 1 by omega)
  obtain ⟨j_max, hj_maxD, hj_maxX⟩ := hmax
  have hv_not_big : ∀ j ∈ D_big, (j : V) ≠ x.loc := fun j hj heq ↦ by
    have hge1 : (1 : ℝ) ≤ (x.queue j : ℝ) := by
      linarith [hbig_lo j hj, (abs_le.mp (hball j)).1, mul_le_mul_of_nonneg_right hη_r hXpos.le]
    rcases hcase2 with hnotD | ⟨hD, hq0⟩
    · exact hnotD (heq ▸ j.2)
    · have hj_eq : j = ⟨x.loc, hD⟩ := Subtype.ext heq; rw [hj_eq, hq0, Nat.cast_zero] at hge1
      linarith
  have hsing_big := singleton_mem_bigCand P hK hj_maxD (hv_not_big j_max hj_maxD)
  have hsing_sig1 := bigCand_subset_kStopSigma1 hhom hρ hr hbig_lo hX hball hsing_big
  have hsig1_ne : (P.sigma1On (P.candidateSeqs K x) x).Nonempty := by
    rw [← P.kStopSigma1_def]; exact ⟨[j_max], hsing_sig1⟩
  have helig_eq : P.eligibleSeqsOn (P.candidateSeqs K x) x = P.kStopSigma1 K x := by
    rcases hcase2 with hnotD | ⟨hD, hq0⟩
    · rw [P.eligibleSeqsOn_of_notMem_demandPoints _ hnotD, ite_eq_left hsig1_ne, P.kStopSigma1_def]
    · rw [P.eligibleSeqsOn_of_demand_zero _ hD hq0, ite_eq_left hsig1_ne, P.kStopSigma1_def]
  have helig_ne : (P.eligibleSeqsOn (P.candidateSeqs K x) x).Nonempty := by
    rw [helig_eq, P.kStopSigma1_def]; exact hsig1_ne
  set sStar := P.selectBestSeq x (P.eligibleSeqsOn (P.candidateSeqs K x) x) helig_ne
  have hsStar_mem : sStar ∈ P.kStopSigma1 K x := helig_eq ▸ P.selectBestSeq_mem x _ helig_ne
  have hsStar_cand := (P.mem_sigma1On_iff.mp (P.kStopSigma1_def K x ▸ hsStar_mem)).1
  have hcand_j := (P.mem_sigma1On_iff.mp (P.kStopSigma1_def K x ▸ hsing_sig1)).1
  have hmax_psi : ∀ s ∈ bigCand P K D_big x.loc,
      P.seqAvgReward x s 0 ≤ P.seqAvgReward x sStar 0 := fun s hsB ↦
    P.seqAvgReward_le_selectBestSeq x _ helig_ne
      (helig_eq.symm ▸ bigCand_subset_kStopSigma1 hhom hρ hr hbig_lo hX hball hsB)
  have hsStar_big := mem_bigCand_of_ge_singleton hhom hρ hr hbig_lo hsmall_hi hX hball
    hj_maxD hcand_j hsStar_cand (hmax_psi [j_max] hsing_big)
  have hrat_le := swRat_le_pot_add_drop hhom hρ hK hr ⟨j_max, hj_maxD, hj_maxX⟩
    hbig_lo hX hball hv_not_big hsStar_big hmax_psi
  rcases P.mem_candidateSeqs_iff.mp hsStar_cand with ⟨hsStar1, _, _, _⟩
  cases hsStar_eq : sStar with
  | nil => simp [hsStar_eq] at hsStar1
  | cons i₀ tail =>
    have hact : P.kStopPolicy K x = P.shortestPathNext x.loc (i₀ : V) := by
      rw [P.kStopPolicy_apply, P.seqHeuristicActionOn_def, dite_eq_left helig_ne]
      change (match sStar.head? with | some j => P.shortestPathNext x.loc (j : V) | none => x.loc)
        = _; simp [hsStar_eq]
    have hi₀_ne : (i₀ : V) ≠ x.loc := by
      simpa [hsStar_eq] using P.head_ne_loc_of_mem_candidateSeqs hsStar_cand hsStar1
    have hbig_ne := bigCand_nonempty P hK ⟨j_max, hj_maxD⟩ hv_not_big
    have hpot_le_rat : swPot P K x₀ D_big x.loc ≤ swRat P x₀ x.loc (i₀ :: tail) := by
      rw [swPot_of_valid P K x₀ D_big x.loc hbig_ne hv_not_big]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (hsStar_eq ▸ hsStar_big))
    have hdrop := swPot_shortestPathNext_le hlt hK hXpos ⟨j_max, hj_maxD⟩
      hbig_lo hsmall_hi hv_not_big (hsStar_eq ▸ hsStar_big) hpot_le_rat
    rw [hsStar_eq] at hrat_le
    exact ⟨hact ▸ P.adj_shortestPathNext_of_ne hi₀_ne.symm, by rw [hact]; linarith⟩
end SwitchPotential
end Papers.arxiv_2509_06578
