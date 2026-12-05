module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lambert, David Simmons, Jiajie Zheng,
   "McMullen's game for equicontinuously-twisted badly approximable points in continued
   fractions and beta expansions", arXiv:2512.04236 (v1), https://arxiv.org/abs/2512.04236.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04236.SystemII

/-! # Section 2.3–2.4: Block Schedule, Inductive Invariants, and Separation for System II

Complete verification of Alice's System II strategy `sysIIStrategy` for `0 < β < 1 / 3`
(`arXiv:2512.04236v1`, `main-4.tex:509-749`): step specs (`cfDigit_eq_of_mem_vertexFree_ball` to
`clear_sysIIOrderVertex_of_threshold`), block schedule (`sysIIPlayState`, `sysIIPlayConstants`,
`sysII_block_step`, `sysIILevelRound`, `sysIILevelBall`, `sysIILevelBall_def`,
`two_le_sysIILevelRound`, `monotone_sysIILevelRound`, `sysIILevelBall_zero`,
`sysIILevelBall_subset_of_le`, `isInteriorBall_sysIILevelBall`,
`not_isOrderVertex_sysIILevelBall`), and invariants/Prop 5 (`sysII_statement_s1`,
`sysII_lemmanoconsec2`, `sysII_statement_ih2`, `sysII_statement_ih3_window`,
`sysII_statement_ih3`, `sysII_indlemma`, `sysII_resultprop`). -/

public section

namespace Papers.arxiv_2512_04236

open Filter Function Metric Set Topology MetricSchmidtGame McMullenGame

/-! ### Cylinder comparison, strategy helper specifications, and step lemmas -/
/-- Every point `x` in an order-`m` vertex-free `IsInteriorBall P` shares the first `m`
continued-fraction partial quotients of `P.center`. -/
theorem cfDigit_eq_of_mem_vertexFree_ball {m : ℕ} {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z)
    {x : UnitInterval} (hx : x ∈ P.toSet) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    GenContFract.cfDigit (x : ℝ) j = GenContFract.cfDigit (P.center : ℝ) j :=
  let ⟨ha, hs⟩ := subset_openCylinder_of_vertexFree_ball hP hfree
  (GenContFract.cfDigit_eq_of_mem_openCylinder ha (hs ⟨x, hx, rfl⟩)).2 j hj1 hjm
/-- Endpoints and `systemIIMap^[m]`-image diameter comparison for nested vertex-free balls. -/
theorem diam_iterate_systemIIMap_subset_bounds {m : ℕ} {P Q : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hQpos : IsPosBall Q) (hsub : Q.toSet ⊆ P.toSet)
    (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z) :
    sysIIImageLeft m P ≤ sysIIImageLeft m Q ∧ sysIIImageRight m Q ≤ sysIIImageRight m P ∧
      Metric.diam (systemIIMap^[m] '' Q.toSet) ≤ Metric.diam (systemIIMap^[m] '' P.toSet) ∧
      ∀ {c : ℝ}, 0 ≤ c → c * P.radius ≤ Q.radius →
        (c / 4) * Metric.diam (systemIIMap^[m] '' P.toSet) ≤
          Metric.diam (systemIIMap^[m] '' Q.toSet) := by
  obtain ⟨hQ, _, _, _⟩ := hP.of_subset hQpos hsub
  have hfreeQ : ∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap m z := fun z hz ↦ hfree z (hsub hz)
  obtain ⟨_, _, _, _, _, himgP⟩ := image_coe_iterate_systemIIMap hP hfree
  obtain ⟨_, hltQ, _, _, _, himgQ⟩ := image_coe_iterate_systemIIMap hQ hfreeQ
  have hIcc : Set.Icc (sysIIImageLeft m Q) (sysIIImageRight m Q) ⊆
      Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) :=
    himgQ ▸ himgP ▸ Set.image_mono (Set.image_mono hsub)
  obtain ⟨hdP, _, hhiP⟩ := diam_image_iterate_systemIIMap hP hfree
  obtain ⟨hdQ, hloQ, _⟩ := diam_image_iterate_systemIIMap hQ hfreeQ
  rw [GenContFract.cfDenSeq_congr fun j hj1 hjm ↦ cfDigit_eq_of_mem_vertexFree_ball hP hfree
    (hsub (ClosedBall.center_mem_toSet hQpos.radius_nonneg)) hj1 hjm] at hloQ
  refine ⟨(hIcc ⟨le_rfl, hltQ.le⟩).1, (hIcc ⟨hltQ.le, le_rfl⟩).2,
    by rw [hdQ, hdP]; linarith [(hIcc ⟨le_rfl, hltQ.le⟩).1, (hIcc ⟨hltQ.le, le_rfl⟩).2],
    fun {c} hc hrad ↦ ?_⟩
  rw [hdQ, hdP]; set q := (GenContFract.cfDenSeq (GenContFract.cfDigit (P.center : ℝ)) m : ℝ)
  linarith [(mul_le_mul_of_nonneg_left hhiP (div_nonneg hc (by norm_num))).trans_eq
    (by ring : (c / 4) * (4 * q ^ 2 * (2 * P.radius)) = q ^ 2 * (2 * (c * P.radius))), hloQ,
    mul_le_mul_of_nonneg_left (show 2 * (c * P.radius) ≤ 2 * Q.radius by linarith) (sq_nonneg q)]
/-- Multi-step cylinder expansion comparing `systemIIMap^[m]` and `systemIIMap^[m + d]`. -/
theorem diam_iterate_systemIIMap_add_ge {m d : ℕ} {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap (m + d) z) :
    Metric.diam (systemIIMap^[m] '' P.toSet) ≤ Metric.diam (systemIIMap^[m + d] '' P.toSet) ∧
      ((1 / sysIIPsi) * sysIIPsi ^ d) * Metric.diam (systemIIMap^[m] '' P.toSet) ≤
        Metric.diam (systemIIMap^[m + d] '' P.toSet) := by
  have hfree_m : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z :=
    fun z hz hv ↦ hfree z hz (hv.mono_systemIIMap (Nat.le_add_right m d))
  obtain ⟨ha, hsub⟩ := subset_openCylinder_of_vertexFree_ball hP hfree
  set a := GenContFract.cfDigit (P.center : ℝ); let b : ℕ → ℕ := fun i ↦ a (m + i)
  have hb : ∀ j, 1 ≤ j → j ≤ d → 1 ≤ b j := fun j h1 h2 ↦ ha (m + j) (by omega) (by omega)
  have hgm_mem : ∀ x ∈ GenContFract.openCylinder a (m + d),
      GenContFract.gaussMap^[m] x ∈ GenContFract.openCylinder b d := fun x hx ↦ by
    rw [GenContFract.openCylinder_eq_image ha] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    let y := GenContFract.cylinderParamEval b d t
    have hy_mem : y ∈ GenContFract.openCylinder b d :=
      (GenContFract.openCylinder_eq_image hb).symm ▸ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hy_Ioo := GenContFract.openCylinder_subset_Ioo_zero_one hb hy_mem
    have ha_m : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
    have hsplit : GenContFract.cylinderParamEval a (m + d) t =
        GenContFract.cylinderParamEval a m y := by
      rw [GenContFract.cylinderParamEval_eq_foldr ha ht0.le,
        GenContFract.cylinderParamEval_eq_foldr ha_m hy_Ioo.1.le, List.range_add,
        List.map_append, List.foldr_append, List.map_map]; congr 1
      rw [show List.map ((fun i ↦ (a (i + 1) : ℝ)) ∘ fun x ↦ m + x) (List.range d) =
          List.map (fun i ↦ (b (i + 1) : ℝ)) (List.range d) from
        List.map_congr_left fun i _ ↦ by dsimp [b]; rw [show m + i + 1 = m + (i + 1) by omega],
        ← GenContFract.cylinderParamEval_eq_foldr hb ht0.le]
    rw [hsplit, (GenContFract.cfDigit_eq_of_cylinderParamEval ha_m hy_Ioo.1.le hy_Ioo.2
      (Or.inr (Or.inl hy_Ioo.1))).1]; exact hy_mem
  obtain ⟨hlo, _⟩ := abs_sub_iterate_gaussMap_bounds hb
    (hgm_mem _ (hsub ⟨hP.leftUnit, hP.leftUnit_mem, hP.coe_leftUnit⟩))
    (hgm_mem _ (hsub ⟨hP.rightUnit, hP.rightUnit_mem, hP.coe_rightUnit⟩))
  obtain ⟨_, hlt_m, _, _, _, _⟩ := image_coe_iterate_systemIIMap hP hfree_m
  have habs_eq k (hkf : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap k z) :
      |GenContFract.gaussMap^[k] (ballRight P) - GenContFract.gaussMap^[k] (ballLeft P)| =
        sysIIImageRight k P - sysIIImageLeft k P := by
    obtain ⟨_, hlt_k, _, hev_k, hod_k, _⟩ := image_coe_iterate_systemIIMap hP hkf
    rw [← hP.coe_leftUnit, ← hP.coe_rightUnit, ← coe_iterate_systemIIMap,
      ← coe_iterate_systemIIMap]
    rcases Nat.even_or_odd k with he | ho
    · rw [← (hev_k he).1, ← (hev_k he).2, abs_of_pos (sub_pos.mpr hlt_k)]
    · rw [← (hod_k ho).1, ← (hod_k ho).2, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt_k)]
  have hit_add (x : ℝ) : GenContFract.gaussMap^[d] (GenContFract.gaussMap^[m] x) =
      GenContFract.gaussMap^[m + d] x := by rw [Nat.add_comm m d, Function.iterate_add_apply]
  rw [hit_add, hit_add, habs_eq m hfree_m, habs_eq (m + d) hfree,
    (diam_image_iterate_systemIIMap hP hfree_m).1,
    (diam_image_iterate_systemIIMap hP hfree).1] at *
  have hnn : 0 ≤ sysIIImageRight m P - sysIIImageLeft m P := (sub_pos.mpr hlt_m).le
  have hq : (1 : ℝ) ≤ (GenContFract.cfDenSeq b d : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast GenContFract.one_le_cfDenSeq hb)
  exact ⟨by nlinarith,
    (mul_le_mul_of_nonneg_right (sysIIPsi_pow_le_cfDenSeq_sq hb) hnn).trans hlo⟩
/-- `sysIIClampPoint m P y` lies in `P.toSet` and achieves the continuant lower bound. -/
theorem sysIIClampPoint_mem_and_bound {m : ℕ} {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z)
    (y : UnitInterval) : sysIIClampPoint m P y ∈ P.toSet ∧ ∀ x ∈ P.toSet,
      (GenContFract.cfDenSeq (GenContFract.cfDigit (P.center : ℝ)) m : ℝ) ^ 2 *
        dist x (sysIIClampPoint m P y) ≤ dist (systemIIMap^[m] x) y := by
  classical
  obtain ⟨ha, hsub⟩ := subset_openCylinder_of_vertexFree_ball hP hfree
  obtain ⟨_, hlt, _, _, _, himg⟩ := image_coe_iterate_systemIIMap hP hfree
  have hex : ∃ z ∈ P.toSet, (systemIIMap^[m] z : ℝ) =
      max (sysIIImageLeft m P) (min (sysIIImageRight m P) (y : ℝ)) :=
    let ⟨_, ⟨z, hz, rfl⟩, hz_eq⟩ := himg ▸ show max (sysIIImageLeft m P)
      (min (sysIIImageRight m P) (y : ℝ)) ∈ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P)
      from ⟨le_max_left _ _, max_le hlt.le (min_le_left _ _)⟩; ⟨z, hz, hz_eq⟩
  obtain ⟨hz_mem, hz_val⟩ := hex.choose_spec
  rw [sysIIClampPoint_def, dite_eq_left_of_eq_true (eq_true hex)]; refine ⟨hz_mem, fun x hx ↦ ?_⟩
  obtain ⟨hlo, _⟩ := abs_sub_iterate_gaussMap_bounds ha
    (hsub ⟨hex.choose, hz_mem, rfl⟩) (hsub ⟨x, hx, rfl⟩)
  rw [dist_unitInterval_eq, dist_unitInterval_eq, ← coe_iterate_systemIIMap,
    ← coe_iterate_systemIIMap, hz_val] at *
  have hx_Icc : (systemIIMap^[m] x : ℝ) ∈ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) :=
    himg ▸ ⟨systemIIMap^[m] x, ⟨x, hx, rfl⟩, rfl⟩
  exact hlo.trans (abs_sub_clamp_le hx_Icc.1 hx_Icc.2 (y := (y : ℝ))).2.2
/-- `nextSysIINonTypeILevel m P` is the first level `≥ m` where `P` meets an order vertex. -/
theorem nextSysIINonTypeILevel_spec (m : ℕ) {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) :
    m ≤ nextSysIINonTypeILevel m P ∧
      (∀ j, m ≤ j → j < nextSysIINonTypeILevel m P → IsSysIITypeI j P) ∧
      (∃ z ∈ P.toSet, IsOrderVertex systemIIMap (nextSysIINonTypeILevel m P + 1) z) := by
  classical
  have hex : ∃ d : ℕ, ∃ z ∈ P.toSet, IsOrderVertex systemIIMap (m + d + 1) z := by
    by_contra hno; push Not at hno; by_cases hvm : ∃ z ∈ P.toSet, IsOrderVertex systemIIMap m z
    · obtain ⟨z, hz, hv⟩ := hvm; exact hno 0 z hz (hv.mono_systemIIMap (by omega))
    · have hrpos : 0 < 2 * P.radius := by linarith [hP.isPosBall.radius_pos]
      obtain ⟨D, hD⟩ := exists_nat_gt (sysIIPsi / (2 * P.radius))
      have h2D := hD.trans ((by exact_mod_cast Nat.lt_two_pow_self (n := D) :
        (D : ℝ) < (2 : ℝ) ^ D).trans_le ((pow_le_pow_left₀ (by norm_num) two_lt_sysIIPsi.le D
        ).trans (pow_le_pow_right₀ (by linarith [two_lt_sysIIPsi]) (by omega : D ≤ m + D + 1))))
      obtain ⟨_, hlo, _⟩ := diam_image_iterate_systemIIMap hP (hno D)
      obtain ⟨_, _, hv1, _, _, _⟩ := image_coe_iterate_systemIIMap hP (hno D)
      have hpsi :=
        sysIIPsi_pow_le_cfDenSeq_sq (subset_openCylinder_of_vertexFree_ball hP (hno D)).1
      have hgt1 : 1 < ((1 / sysIIPsi) * sysIIPsi ^ (m + D + 1)) * (2 * P.radius) := by
        rw [show ((1 / sysIIPsi) * sysIIPsi ^ (m + D + 1)) * (2 * P.radius) =
          (sysIIPsi ^ (m + D + 1) * (2 * P.radius)) / sysIIPsi by ring, one_lt_div sysIIPsi_pos]
        exact (div_lt_iff₀ hrpos).mp h2D
      nlinarith
  rw [nextSysIINonTypeILevel_def, dite_eq_left_of_eq_true (eq_true hex)]
  refine ⟨Nat.le_add_right m _, fun j hmj hjlt ↦ ?_, Nat.find_spec hex⟩
  rw [isSysIITypeI_iff]; have hmin := Nat.find_min hex (show j - m < Nat.find hex by omega)
  push Not at hmin; simpa [show m + (j - m) + 1 = j + 1 by omega] using hmin
/-- If `P` contains an order-`k` vertex, `pickSysIIOrderVertexOrCenter k P` selects one. -/
theorem pickSysIIOrderVertexOrCenter_spec (k : ℕ) (P : ClosedBall UnitInterval)
    (hex : ∃ z ∈ P.toSet, IsOrderVertex systemIIMap k z) :
    pickSysIIOrderVertexOrCenter k P ∈ P.toSet ∧
      IsOrderVertex systemIIMap k (pickSysIIOrderVertexOrCenter k P) := by classical
  rw [pickSysIIOrderVertexOrCenter_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec
/-- Membership in `buildSysIITargets` for every index in `[m + 1 - 2 ^ expK, m]`. -/
theorem mem_buildSysIITargets_of_mem_Icc (f : ℕ → UnitInterval → UnitInterval)
    (hist : ℕ → ClosedBall UnitInterval) {m expK j : ℕ}
    (hj : j ∈ Finset.Icc (m + 1 - 2 ^ expK) m) :
    sysIIClampPoint j (hist j) (f j (hist j).center) ∈ buildSysIITargets f hist m expK := by
  classical
  rw [buildSysIITargets_def]; exact Finset.mem_image_of_mem _ hj
/-- Cardinality bound `(buildSysIITargets f hist m expK).card < 2 ^ (expK + 1)`. -/
theorem card_buildSysIITargets_lt (f : ℕ → UnitInterval → UnitInterval)
    (hist : ℕ → ClosedBall UnitInterval) (m expK : ℕ) :
    (buildSysIITargets f hist m expK).card < 2 ^ (expK + 1) := by classical
  rw [buildSysIITargets_def]
  have hle := Finset.card_image_le (s := Finset.Icc (m + 1 - 2 ^ expK) m)
    (f := fun j ↦ sysIIClampPoint j (hist j) (f j (hist j).center))
  rw [Nat.card_Icc] at hle; have hpos : 1 ≤ 2 ^ expK := Nat.one_le_two_pow; rw [pow_succ]; omega
/-- Left-endpoint trimming step for Case III: shifts `sysIIImageLeft m` right by
`(β / 8) * (v - u)`, preserves `(β / 4)` of image diameter, and forces
`(β / 16) / N < sysIIImageLeft m Q`. -/
theorem sysII_leftTrim_step {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {m : ℕ}
    {P Q : ClosedBall UnitInterval} (hP : IsInteriorBall P)
    (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z)
    (hQ : IsLegalAbsBobMove β P ⟨sysIILeftPreimageEndpoint m P, β * P.radius⟩ Q) :
    sysIIImageLeft m P + (β / 8) * (sysIIImageRight m P - sysIIImageLeft m P) ≤
        sysIIImageLeft m Q ∧
      (β / 4) * (sysIIImageRight m P - sysIIImageLeft m P) ≤
        sysIIImageRight m Q - sysIIImageLeft m Q ∧
      ∀ {N : ℕ}, 2 ≤ N → 1 / (N : ℝ) ∈ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) →
        (β / 16) / (N : ℝ) < sysIIImageLeft m Q := by
  obtain ⟨_, hPL, hPR⟩ := isInteriorBall_iff.mp hP
  obtain ⟨hQi, _, _, _⟩ := hP.of_subset hQ.1 (hQ.2.1.trans Set.sdiff_subset)
  have hfreeQ : ∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap m z :=
    fun z hz ↦ hfree z ((hQ.2.1.trans Set.sdiff_subset) hz)
  obtain ⟨ha, hsub⟩ := subset_openCylinder_of_vertexFree_ball hP hfree
  obtain ⟨_, hltP, _, hevP, hodP, _⟩ := image_coe_iterate_systemIIMap hP hfree
  obtain ⟨_, _, _, hevQ, hodQ, _⟩ := image_coe_iterate_systemIIMap hQi hfreeQ
  obtain ⟨hdP, _, hhiP⟩ := diam_image_iterate_systemIIMap hP hfree
  obtain ⟨hdQ, _, _⟩ := diam_image_iterate_systemIIMap hQi hfreeQ
  have hdiam_ge := (diam_iterate_systemIIMap_subset_bounds hP hQ.1
    (hQ.2.1.trans Set.sdiff_subset) hfree).2.2.2 hβ0.le hQ.2.2; rw [hdP, hdQ] at hdiam_ge
  set q := (GenContFract.cfDenSeq (GenContFract.cfDigit (P.center : ℝ)) m : ℝ)
  have hβr_pos : 0 < β * P.radius := mul_pos hβ0 hP.isPosBall.radius_pos
  have hgap_u : q ^ 2 * (β * P.radius) ≤ sysIIImageLeft m Q - sysIIImageLeft m P := by
    rcases Nat.even_or_odd m with he | ho
    · have hend : sysIILeftPreimageEndpoint m P = hP.leftUnit := Subtype.ext <| by
        rw [sysIILeftPreimageEndpoint_def]; simp only [he, ↓reduceIte]
        exact (coe_clampToUnit_of_mem hPL.le (hP.ballLeft_lt_ballRight.trans hPR).le).trans
          hP.coe_leftUnit.symm
      rw [hend] at hQ; have htrim := hP.ballLeft_Trim_lt hQ
      obtain ⟨hLP, _⟩ := hevP he; obtain ⟨hLQ, _⟩ := hevQ he
      have hLP_o := hsub ⟨hP.leftUnit, hP.leftUnit_mem, hP.coe_leftUnit⟩
      have hLQ_o := hsub ⟨hQi.leftUnit, (hQ.2.1.trans Set.sdiff_subset) hQi.leftUnit_mem,
        hQi.coe_leftUnit⟩; obtain ⟨hlo, _⟩ := abs_sub_iterate_gaussMap_bounds ha hLP_o hLQ_o
      have hord := (strictMono_or_strictAnti_on_openCylinder ha hLP_o hLQ_o (by linarith)).1 he
      rw [← hP.coe_leftUnit, ← hQi.coe_leftUnit, ← coe_iterate_systemIIMap,
        ← coe_iterate_systemIIMap, ← hLP, ← hLQ] at hlo hord
      rw [hP.coe_leftUnit, hQi.coe_leftUnit] at hlo
      rw [abs_of_pos (by linarith), abs_of_pos (sub_pos.mpr hord)] at hlo
      exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg q)).trans hlo
    · have hend : sysIILeftPreimageEndpoint m P = hP.rightUnit := Subtype.ext <| by
        rw [sysIILeftPreimageEndpoint_def]; simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
        exact (coe_clampToUnit_of_mem (hPL.trans hP.ballLeft_lt_ballRight).le hPR.le).trans
          hP.coe_rightUnit.symm
      rw [hend] at hQ; have htrim := hP.ballRight_Trim_lt hQ
      obtain ⟨hLP, _⟩ := hodP ho; obtain ⟨hLQ, _⟩ := hodQ ho
      have hRP_o := hsub ⟨hP.rightUnit, hP.rightUnit_mem, hP.coe_rightUnit⟩
      have hRQ_o := hsub ⟨hQi.rightUnit, (hQ.2.1.trans Set.sdiff_subset) hQi.rightUnit_mem,
        hQi.coe_rightUnit⟩; obtain ⟨hlo, _⟩ := abs_sub_iterate_gaussMap_bounds ha hRQ_o hRP_o
      have hord := (strictMono_or_strictAnti_on_openCylinder ha hRQ_o hRP_o (by linarith)).2 ho
      rw [← hP.coe_rightUnit, ← hQi.coe_rightUnit, ← coe_iterate_systemIIMap,
        ← coe_iterate_systemIIMap, ← hLP, ← hLQ] at hlo hord
      rw [hP.coe_rightUnit, hQi.coe_rightUnit] at hlo
      rw [abs_of_pos (by linarith : 0 < ballRight P - ballRight Q),
        abs_sub_comm (sysIIImageLeft m P), abs_of_pos (sub_pos.mpr hord)] at hlo
      exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg q)).trans hlo
  have h1 := (mul_le_mul_of_nonneg_left hhiP (by positivity : 0 ≤ β / 8)).trans_eq
    (by ring : (β / 8) * (4 * q ^ 2 * (2 * P.radius)) = q ^ 2 * (β * P.radius))
  refine ⟨by linarith, hdiam_ge, fun {N} hN2 hN_mem ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  by_cases hu_big : 1 / (2 * (N : ℝ)) ≤ sysIIImageLeft m P
  · have hlt_half : (β / 16) / (N : ℝ) < 1 / (2 * (N : ℝ)) := by
      rw [div_lt_div_iff₀ hNpos (by positivity)]; nlinarith
    linarith [mul_pos (by positivity : 0 < β / 8) (sub_pos.mpr hltP)]
  · push Not at hu_big
    have hdiv : 1 / (N : ℝ) - 1 / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by field_simp; ring
    have hmul := mul_lt_mul_of_pos_left (by linarith [hN_mem.2] :
      1 / (2 * (N : ℝ)) < sysIIImageRight m P - sysIIImageLeft m P) (by positivity : 0 < β / 8)
    have hid : (β / 16) / (N : ℝ) = (β / 8) * (1 / (2 * (N : ℝ))) := by ring
    linarith [(image_coe_iterate_systemIIMap hP hfree).1]
/-- Once `(β / 16) / N < sysIIImageLeft m Q` and `diam < sysIIThreshold β N`, `Q` contains at
most one order-`(m + 1)` vertex, so removing `pickSysIIOrderVertexOrCenter` clears all of `P'`. -/
theorem clear_sysIIOrderVertex_of_threshold {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 3)
    {m N : ℕ} (hN2 : 2 ≤ N) {Q P' : ClosedBall UnitInterval}
    (hQ : IsInteriorBall Q) (hfree : ∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap m z)
    (hu_gt : (β / 16) / (N : ℝ) < sysIIImageLeft m Q)
    (hthr : sysIIImageRight m Q - sysIIImageLeft m Q < sysIIThreshold β N)
    (hP' : IsLegalAbsBobMove β Q ⟨pickSysIIOrderVertexOrCenter (m + 1) Q, β * Q.radius⟩ P') :
    ∀ z ∈ P'.toSet, ¬ IsOrderVertex systemIIMap (m + 1) z := by
  obtain ⟨hinj, hv_iff, _⟩ := isOrderVertex_succ_iff_on_vertexFree_ball hQ hfree
  obtain ⟨_, _, _, _, _, himg⟩ := image_coe_iterate_systemIIMap hQ hfree
  have hsub_vert z₁ (hz₁ : z₁ ∈ Q.toSet) z₂ (hz₂ : z₂ ∈ Q.toSet)
      (hv₁ : IsOrderVertex systemIIMap (m + 1) z₁)
      (hv₂ : IsOrderVertex systemIIMap (m + 1) z₂) : z₁ = z₂ := by
    by_contra hne; obtain ⟨k₁, hk₁2, hk₁_eq⟩ := (hv_iff z₁ hz₁).mp hv₁
    obtain ⟨k₂, hk₂2, hk₂_eq⟩ := (hv_iff z₂ hz₂).mp hv₂
    have hm₁ : 1 / (k₁ : ℝ) ∈ Set.Icc (sysIIImageLeft m Q) (sysIIImageRight m Q) :=
      hk₁_eq ▸ himg ▸ ⟨systemIIMap^[m] z₁, ⟨z₁, hz₁, rfl⟩, rfl⟩
    have hm₂ : 1 / (k₂ : ℝ) ∈ Set.Icc (sysIIImageLeft m Q) (sysIIImageRight m Q) :=
      hk₂_eq ▸ himg ▸ ⟨systemIIMap^[m] z₂, ⟨z₂, hz₂, rfl⟩, rfl⟩
    have hkne : k₁ ≠ k₂ := fun h ↦ hne <| hinj hz₁ hz₂ <| Subtype.ext (by rw [hk₁_eq, hk₂_eq, h])
    obtain ⟨a, b, ha2, hab, ha_mem, hb_mem⟩ : ∃ a b : ℕ, 2 ≤ a ∧ a < b ∧
        1 / (a : ℝ) ∈ Set.Icc (sysIIImageLeft m Q) (sysIIImageRight m Q) ∧
        1 / (b : ℝ) ∈ Set.Icc (sysIIImageLeft m Q) (sysIIImageRight m Q) :=
      if hlt : k₁ < k₂ then ⟨k₁, k₂, hk₁2, hlt, hm₁, hm₂⟩ else ⟨k₂, k₁, hk₂2, by omega, hm₂, hm₁⟩
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hb_ub : (b : ℝ) < (16 / β) * N := by
      have h1 := lt_of_lt_of_le hu_gt hb_mem.1
      rw [div_lt_div_iff₀ hN_pos hb_pos] at h1; rw [div_mul_eq_mul_div, lt_div_iff₀ hβ0]; linarith
    have hb1_pos : (0 : ℝ) < b - 1 := by
      linarith [show (3 : ℝ) ≤ b by exact_mod_cast (by omega : 3 ≤ b)]
    have h1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < a)
      (by linarith [show (a : ℝ) + 1 ≤ b by exact_mod_cast hab] : (a : ℝ) ≤ (b : ℝ) - 1)
    have h2 : 1 / ((b : ℝ) - 1) - 1 / (b : ℝ) = 1 / (((b : ℝ) - 1) * b) := by
      field_simp [hb1_pos.ne', hb_pos.ne']; ring
    have h3 := one_div_lt_one_div_of_lt (mul_pos hb1_pos hb_pos)
      (by nlinarith : ((b : ℝ) - 1) * b < (b : ℝ) ^ 2)
    have hgap_gt_thr : sysIIThreshold β N < 1 / (b : ℝ) ^ 2 := by
      have hmul : (b : ℝ) ^ 2 * β ^ 2 < 256 * (N : ℝ) ^ 2 :=
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hb_ub hb_pos.le (by decide))
          (pow_pos hβ0 2)).trans_eq (by field_simp [hβ0.ne']; ring)
      rw [sysIIThreshold_def]
      calc (β ^ 3 / 256) / (N : ℝ) ^ 2
          < (β ^ 2 / 256) / (N : ℝ) ^ 2 :=
            div_lt_div_of_pos_right (by nlinarith [pow_pos hβ0 2]) (pow_pos hN_pos 2)
        _ < 1 / (b : ℝ) ^ 2 := by
            rw [div_lt_div_iff₀ (pow_pos hN_pos 2) (pow_pos hb_pos 2)]; linarith
    linarith [ha_mem.2, hb_mem.1]
  intro z hz hv; have hz_sdiff := hP'.2.1 hz
  obtain ⟨hw_mem, hw_v⟩ := pickSysIIOrderVertexOrCenter_spec (m + 1) Q ⟨z, hz_sdiff.1, hv⟩
  exact hz_sdiff.2 ((hsub_vert z hz_sdiff.1 _ hw_mem hv hw_v) ▸
    ClosedBall.center_mem_toSet (mul_pos hβ0 hQ.isPosBall.radius_pos).le)
/-! ### Play trajectory, `sysIIPlayConstants`, and single-block transition `sysII_block_step` -/
/-- Machine state trajectory along a play `B` against `sysIIStrategy`. -/
noncomputable def sysIIPlayState (β : ℝ) (f : ℕ → UnitInterval → UnitInterval) (hβ0 : 0 < β)
    (B : ℕ → ClosedBall UnitInterval) (t : ℕ) : SysIIState β :=
  machineState (sysIIInitState β) (sysIIStep β f hβ0) B t
private lemma sysII_init_round_two {β : ℝ} {f : ℕ → UnitInterval → UnitInterval} (hβ0 : 0 < β)
    {B : ℕ → ClosedBall UnitInterval} (hplay : IsLegalAbsPlay β B
      (playAlice (sysIIStrategy β f hβ0) B)) :
    sysIIPlayState β f hβ0 B 2 = ⟨.atLevelStart, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩⟩ ∧
      IsInteriorBall (B 2) ∧ β ^ 2 * (B 0).radius ≤ (B 2).radius ∧
      (∀ z ∈ (B 2).toSet, ¬ IsOrderVertex systemIIMap 0 z) := by
  obtain ⟨hB0, _, hBob⟩ := (isLegalAbsPlay_iff _ _ _).mp hplay
  have hs0 : sysIIPlayState β f hβ0 B 0 = ⟨.trimZero, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩⟩ := by
    rw [sysIIPlayState, machineState_zero, sysIIInitState_def]
  have hs1 : sysIIPlayState β f hβ0 B 1 = ⟨.trimOne, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩⟩ := by
    rw [sysIIPlayState, machineState_succ, ← sysIIPlayState, hs0, sysIIStep_trimZero]
  have hmv0 := hBob 0; have hmv1 := hBob 1
  rw [sysIIStrategy_def, playAlice_machineStrategy, ← sysIIPlayState, hs0,
    sysIIStep_trimZero] at hmv0
  rw [sysIIStrategy_def, playAlice_machineStrategy, ← sysIIPlayState, hs1,
    sysIIStep_trimOne] at hmv1
  obtain ⟨hInt2, hrad2⟩ := isInteriorBall_after_boundary_trim hβ0 hB0 hmv0 hmv1
  refine ⟨by rw [sysIIPlayState, machineState_succ, ← sysIIPlayState, hs1, sysIIStep_trimOne],
    hInt2, hrad2, fun z hz hv ↦ ?_⟩; rw [isOrderVertex_iff, Function.iterate_zero_apply] at hv
  linarith [(hInt2.coe_mem_Ioo hz).1, show (z : ℝ) = 0 by simpa using congrArg Subtype.val hv]
private lemma isInteriorBall_of_two_le {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) {B : ℕ → ClosedBall UnitInterval} (hplay : IsLegalAbsPlay β B
      (playAlice (sysIIStrategy β f hβ0) B)) {t : ℕ} (ht : 2 ≤ t) : IsInteriorBall (B t) :=
  ((sysII_init_round_two hβ0 hplay).2.1.of_subset (hplay.isPosBall_bob t)
    (hplay.antitone_bob ht)).1
private lemma radius_pow_le_of_steps {β : ℝ} {A B : ℕ → ClosedBall UnitInterval} (hβ0 : 0 < β)
    (hplay : IsLegalAbsPlay β B A) (t : ℕ) : ∀ r : ℕ, β ^ r * (B t).radius ≤ (B (t + r)).radius
  | 0 => by simp | r + 1 => by
      obtain ⟨_, _, hBob⟩ := (isLegalAbsPlay_iff _ _ _).mp hplay
      exact (by rw [pow_succ']; ring :
          β ^ (r + 1) * (B t).radius = β * (β ^ r * (B t).radius)).le.trans
        ((mul_le_mul_of_nonneg_left (radius_pow_le_of_steps hβ0 hplay t r) hβ0.le).trans
          (by rw [← Nat.add_assoc]; exact (hBob (t + r)).2.2))
/-- Canonical `SysIIConstants β (2 * (B 2).radius)` selected by Alice upon observing `B 2`. -/
noncomputable def sysIIPlayConstants {β : ℝ} {f : ℕ → UnitInterval → UnitInterval} (hβ0 : 0 < β)
    {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) :
    SysIIConstants β (2 * (B 2).radius) :=
  (chooseSysIIRhoExpK_of_pos hβ0 (sysII_init_round_two hβ0 hplay).2.1.isPosBall.radius_pos).choose
private lemma sysII_init_rho_expK_eq {β : ℝ} {f : ℕ → UnitInterval → UnitInterval} (hβ0 : 0 < β)
    {B : ℕ → ClosedBall UnitInterval} (hplay : IsLegalAbsPlay β B
      (playAlice (sysIIStrategy β f hβ0) B)) {t₀ m₀ ek₀ : ℕ} {rh₀ : ℝ}
    (hRk : (m₀ = 0 → t₀ = 2) ∧ (m₀ ≠ 0 → rh₀ = (sysIIPlayConstants hβ0 hplay).rho ∧
      ek₀ = (sysIIPlayConstants hβ0 hplay).expK)) :
    (if m₀ = 0 then (chooseSysIIRhoExpK β hβ0 (B t₀)).1 else rh₀) =
        (sysIIPlayConstants hβ0 hplay).rho ∧
      (if m₀ = 0 then (chooseSysIIRhoExpK β hβ0 (B t₀)).2 else ek₀) =
        (sysIIPlayConstants hβ0 hplay).expK := by
  have hB2 := (chooseSysIIRhoExpK_of_pos hβ0
    (sysII_init_round_two hβ0 hplay).2.1.isPosBall.radius_pos).choose_spec
  split_ifs with hm; · rw [hRk.1 hm, hB2]; exact ⟨rfl, rfl⟩
  · exact hRk.2 hm
private lemma sysII_caseIII_shrink_terminates {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B))
    {t₁ m' N : ℕ} {F : Finset UnitInterval} {hi₁ : ℕ → ClosedBall UnitInterval} (ht₁ : 2 ≤ t₁)
    (hst : sysIIPlayState β f hβ0 B t₁ = ⟨.caseIIIShrink F N, m',
      (sysIIPlayConstants hβ0 hplay).rho, (sysIIPlayConstants hβ0 hplay).expK, hi₁⟩)
    (hfree : ∀ z ∈ (B t₁).toSet, ¬ IsOrderVertex systemIIMap m' z)
    (hcard : F.card < 2 ^ ((sysIIPlayConstants hβ0 hplay).expK + 1)) (hN2 : 2 ≤ N)
    (hge_thr : sysIIThreshold β N ≤ sysIIImageRight m' (B t₁) - sysIIImageLeft m' (B t₁)) :
    let pSys := sysIIPlayConstants hβ0 hplay; ∃ H : ℕ, 1 ≤ H ∧
      sysIIPlayState β f hβ0 B (t₁ + H) = ⟨.caseIIIShrink F N, m', pSys.rho, pSys.expK, hi₁⟩ ∧
      sysIIImageRight m' (B (t₁ + H)) - sysIIImageLeft m' (B (t₁ + H)) < sysIIThreshold β N ∧
      activeTargets β (B (t₁ + H)) F = ∅ ∧ (β ^ (pSys.expK + 5) / 1024) / (N : ℝ) ^ 2 ≤
        sysIIImageRight m' (B (t₁ + H)) - sysIIImageLeft m' (B (t₁ + H)) := by classical
  intro pSys; obtain ⟨_, _, hBob⟩ := (isLegalAbsPlay_iff _ _ _).mp hplay
  let stopAt (s : ℕ) : Prop :=
    sysIIImageRight m' (B (t₁ + s)) - sysIIImageLeft m' (B (t₁ + s)) < sysIIThreshold β N ∧
      activeTargets β (B (t₁ + s)) F = ∅
  have hstay (s : ℕ) : (∀ r < s, ¬ stopAt r) → sysIIPlayState β f hβ0 B (t₁ + s) =
      ⟨.caseIIIShrink F N, m', pSys.rho, pSys.expK, hi₁⟩ := by
    induction s with | zero => intro _; simpa using hst | succ r ih =>
      intro hno; rw [Nat.add_succ, sysIIPlayState, machineState_succ, ← sysIIPlayState,
        ih fun j hj ↦ hno j (Nat.lt_succ_of_lt hj), sysIIStep_caseIIIShrink]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hno r (Nat.lt_succ_self r)) h]
  have hfree_s : ∀ s : ℕ, ∀ z ∈ (B (t₁ + s)).toSet, ¬ IsOrderVertex systemIIMap m' z :=
    fun s z hz ↦ hfree z (hplay.antitone_bob (Nat.le_add_right t₁ s) hz)
  have hstep_move (s : ℕ) (hnot : ¬ stopAt s) (hst_s : sysIIPlayState β f hβ0 B (t₁ + s) =
      ⟨.caseIIIShrink F N, m', pSys.rho, pSys.expK, hi₁⟩) :
      (activeTargets β (B (t₁ + s + 1)) F).card ≤ (activeTargets β (B (t₁ + s)) F).card / 2 ∧
        (activeTargets β (B (t₁ + s)) F = ∅ →
          (B (t₁ + s + 1)).radius ≤ (1 / 2) * (B (t₁ + s)).radius) := by
    have hInt_s := isInteriorBall_of_two_le hβ0 hplay (by omega : 2 ≤ t₁ + s)
    have hmv := hBob (t₁ + s); rw [sysIIStrategy_def, playAlice_machineStrategy,
      ← sysIIPlayState, hst_s, sysIIStep_caseIIIShrink] at hmv; dsimp only at hmv
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hnot h] at hmv; refine ⟨?_, fun hemp ↦ ?_⟩
    · by_cases hne : (activeTargets β (B (t₁ + s)) F).Nonempty
      · simp only [hne, ↓reduceIte] at hmv; exact card_activeTargets_le_half hβ0 hInt_s F hmv
      · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
        have hsub := activeTargets_subset_of_nested hβ0.le hInt_s
          (hplay.isPosBall_bob (t₁ + s + 1)) (hplay.antitone_bob (Nat.le_succ _)) F
        rw [hemp, Finset.subset_empty] at hsub; simp [hsub, hemp]
    · simp only [show ¬ (activeTargets β (B (t₁ + s)) F).Nonempty by simp [hemp],
        ↓reduceIte] at hmv
      exact (radius_le_half_of_center_move hβ0 hInt_s hmv).trans
        (mul_le_mul_of_nonneg_right (by linarith) hInt_s.isPosBall.radius_pos.le)
  have hact_empty_after (s₀ : ℕ) (hno : ∀ r < s₀ + (pSys.expK + 1), ¬ stopAt r) :
      activeTargets β (B (t₁ + (s₀ + (pSys.expK + 1)))) F = ∅ :=
    Finset.card_eq_zero.mp <| eq_zero_of_halving_steps
      (c := fun k ↦ (activeTargets β (B (t₁ + (s₀ + k))) F).card) (fun k hk ↦ by
        have hk1 : k < pSys.expK + 1 := hk; simpa [Nat.add_assoc] using (hstep_move (s₀ + k)
          (hno (s₀ + k) (by omega)) (hstay (s₀ + k) fun r hr ↦ hno r (by omega))).1)
      (lt_of_le_of_lt (Finset.card_le_card fun _ hz ↦ (mem_activeTargets_iff.mp hz).1) hcard)
  have hex_stop : ∃ s : ℕ, stopAt s := by
    by_contra hno_all; push Not at hno_all; let s₁ := pSys.expK + 1
    have hemp_from (d : ℕ) : activeTargets β (B (t₁ + (s₁ + d))) F = ∅ := by
      have h0 := hact_empty_after 0 fun r _ ↦ hno_all r; rw [Nat.zero_add] at h0
      exact Finset.subset_empty.mp <| h0 ▸ activeTargets_subset_of_nested hβ0.le
        (isInteriorBall_of_two_le hβ0 hplay (by omega : 2 ≤ t₁ + s₁))
        (hplay.isPosBall_bob (t₁ + (s₁ + d))) (hplay.antitone_bob (by omega)) F
    have hrad_shrink (d : ℕ) : (B (t₁ + (s₁ + d))).radius ≤
        (1 / 2 : ℝ) ^ d * (B (t₁ + s₁)).radius := by
      induction d with | zero => simp | succ d ih =>
        rw [show t₁ + (s₁ + (d + 1)) = t₁ + (s₁ + d) + 1 by omega]; exact
          ((hstep_move (s₁ + d) (hno_all _) (hstay _ fun _ _ ↦ hno_all _)).2 (hemp_from d)).trans
            ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
    set q := (GenContFract.cfDenSeq (GenContFract.cfDigit ((B t₁).center : ℝ)) m' : ℝ)
    have hthr_pos : 0 < sysIIThreshold β N := by
      have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rw [sysIIThreshold_def]; positivity
    obtain ⟨D, hD⟩ := exists_nat_gt ((8 * q ^ 2 * (B (t₁ + s₁)).radius) / sysIIThreshold β N)
    have h2D := hD.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := D)).le :
      (D : ℝ) ≤ (2 : ℝ) ^ D)
    have hInt_D := isInteriorBall_of_two_le hβ0 hplay (by omega : 2 ≤ t₁ + (s₁ + D))
    obtain ⟨_, _, hhi_D⟩ := diam_image_iterate_systemIIMap hInt_D (hfree_s (s₁ + D))
    rw [congrArg Nat.cast <| GenContFract.cfDenSeq_congr fun j hj1 hjm ↦
      cfDigit_eq_of_mem_vertexFree_ball (isInteriorBall_of_two_le hβ0 hplay ht₁) hfree
        (hplay.antitone_bob (by omega)
          (ClosedBall.center_mem_toSet hInt_D.isPosBall.radius_nonneg)) hj1 hjm] at hhi_D
    have h1 : 8 * q ^ 2 * ((1 / 2 : ℝ) ^ D * (B (t₁ + s₁)).radius) < sysIIThreshold β N := by
      rw [one_div, inv_pow, show 8 * q ^ 2 * (((2 : ℝ) ^ D)⁻¹ * (B (t₁ + s₁)).radius) =
        (8 * q ^ 2 * (B (t₁ + s₁)).radius) / (2 : ℝ) ^ D by ring, div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ hthr_pos).mp h2D]
    exact hno_all (s₁ + D) ⟨hhi_D.trans_lt <| (by nlinarith [hrad_shrink D, sq_nonneg q] :
      4 * q ^ 2 * (2 * (B (t₁ + (s₁ + D))).radius) ≤ 8 * q ^ 2 *
        ((1 / 2 : ℝ) ^ D * (B (t₁ + s₁)).radius)).trans_lt h1, hemp_from D⟩
  let H := Nat.find hex_stop; have hH_spec : stopAt H := Nat.find_spec hex_stop
  have hH_ge1 : 1 ≤ H := Nat.pos_of_ne_zero fun h0 ↦ by
    have hlt0 := (h0 ▸ hH_spec).1; simp only [Nat.add_zero] at hlt0; linarith
  have hex_lt : ∃ s : ℕ, sysIIImageRight m' (B (t₁ + s)) - sysIIImageLeft m' (B (t₁ + s)) <
      sysIIThreshold β N := ⟨H, hH_spec.1⟩
  let L := Nat.find hex_lt; have hL_le_H := Nat.find_min' hex_lt hH_spec.1
  have hH_le : H ≤ L + (pSys.expK + 1) := by
    by_contra hgt; push Not at hgt
    have hInt_L := isInteriorBall_of_two_le hβ0 hplay (by omega : 2 ≤ t₁ + L)
    have hsub := (diam_iterate_systemIIMap_subset_bounds hInt_L
      (hplay.isPosBall_bob (t₁ + (L + (pSys.expK + 1))))
      (hplay.antitone_bob (by omega : t₁ + L ≤ t₁ + (L + (pSys.expK + 1)))) (hfree_s L)).2.2.1
    rw [(diam_image_iterate_systemIIMap (isInteriorBall_of_two_le hβ0 hplay
        (by omega : 2 ≤ t₁ + (L + (pSys.expK + 1)))) (hfree_s (L + (pSys.expK + 1)))).1,
      (diam_image_iterate_systemIIMap hInt_L (hfree_s L)).1] at hsub
    exact Nat.find_min hex_stop hgt ⟨by linarith [Nat.find_spec hex_lt],
      hact_empty_after L fun r hr ↦ Nat.find_min hex_stop (by omega)⟩
  let s₀ := L - 1; have hL_ge1 : 1 ≤ L := by
    by_contra h0; have hL0 : L = 0 := by omega
    have hlt0 := Nat.find_spec hex_lt
    change sysIIImageRight m' (B (t₁ + L)) - sysIIImageLeft m' (B (t₁ + L)) <
      sysIIThreshold β N at hlt0; rw [hL0, Nat.add_zero] at hlt0; linarith
  have hs₀_ge := not_lt.mp (Nat.find_min hex_lt (show s₀ < L by omega))
  have hInt_s0 := isInteriorBall_of_two_le hβ0 hplay (by omega : 2 ≤ t₁ + s₀)
  have hInt_H := isInteriorBall_of_two_le hβ0 hplay (by omega : 2 ≤ t₁ + H)
  have hrad_H : β ^ (pSys.expK + 2) * (B (t₁ + s₀)).radius ≤ (B (t₁ + H)).radius :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hβ0.le (by linarith)
      (by omega : H - s₀ ≤ pSys.expK + 2)) hInt_s0.isPosBall.radius_nonneg).trans (by
      have h1 := radius_pow_le_of_steps hβ0 hplay (t₁ + s₀) (H - s₀)
      rw [show t₁ + s₀ + (H - s₀) = t₁ + H by omega] at h1; exact h1)
  have hdiam_H := (diam_iterate_systemIIMap_subset_bounds hInt_s0 hInt_H.isPosBall
    (hplay.antitone_bob (by omega : t₁ + s₀ ≤ t₁ + H)) (hfree_s s₀)).2.2.2
    (pow_nonneg hβ0.le (pSys.expK + 2)) hrad_H
  rw [(diam_image_iterate_systemIIMap hInt_s0 (hfree_s s₀)).1,
    (diam_image_iterate_systemIIMap hInt_H (hfree_s H)).1] at hdiam_H
  refine ⟨H, hH_ge1, hstay H (fun r hr ↦ Nat.find_min hex_stop hr), hH_spec.1, hH_spec.2,
    ((by rw [sysIIThreshold_def]; ring : (β ^ (pSys.expK + 5) / 1024) / (N : ℝ) ^ 2 =
      (β ^ (pSys.expK + 2) / 4) * sysIIThreshold β N).le.trans
        (mul_le_mul_of_nonneg_left hs₀_ge (by positivity))).trans hdiam_H⟩
private lemma sysII_block_caseIII_sep {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B))
    {m' N tH t₁ : ℕ} {hi₁ : ℕ → ClosedBall UnitInterval} {F : Finset UnitInterval}
    (hInt_H : IsInteriorBall (B tH))
    (hFree_H : ∀ z ∈ (B tH).toSet, ¬ IsOrderVertex systemIIMap m' z)
    (hle : tH + 1 ≤ t₁) (hAct_H : activeTargets β (B tH) F = ∅)
    (hF_eq : F = buildSysIITargets f hi₁ m' (sysIIPlayConstants hβ0 hplay).expK)
    (hlo_H : (β ^ ((sysIIPlayConstants hβ0 hplay).expK + 5) / 1024) / (N : ℝ) ^ 2 ≤
      sysIIImageRight m' (B tH) - sysIIImageLeft m' (B tH)) :
    let pSys := sysIIPlayConstants hβ0 hplay
    ∀ j ∈ Finset.Icc (m' + 1 - 2 ^ pSys.expK) m', IsInteriorBall (hi₁ j) →
      (∀ z ∈ (hi₁ j).toSet, ¬ IsOrderVertex systemIIMap j z) →
      ∀ x ∈ (B t₁).toSet, x ∈ (hi₁ j).toSet → ((β ^ (pSys.expK + 6) / 16384) / (N : ℝ) ^ 2) *
        ((GenContFract.cfDenSeq (GenContFract.cfDigit (x : ℝ)) j : ℝ) /
          (GenContFract.cfDenSeq (GenContFract.cfDigit (x : ℝ)) m' : ℝ)) ^ 2 ≤
        dist (systemIIMap^[j] x) (f j (hi₁ j).center) := by
  intro pSys j hj hInt_j hFree_j x hx_t1 hx_j
  have hx_tH := hplay.antitone_bob (Nat.le_of_succ_le hle) hx_t1
  have hqm'_eq := GenContFract.cfDenSeq_congr fun i hi1 him ↦
    cfDigit_eq_of_mem_vertexFree_ball hInt_H hFree_H hx_tH hi1 him
  obtain ⟨_, _, hhi_H⟩ := diam_image_iterate_systemIIMap hInt_H hFree_H; rw [← hqm'_eq] at hhi_H
  have hclamp := (sysIIClampPoint_mem_and_bound hInt_j hFree_j (f j (hi₁ j).center)).2 x hx_j
  rw [← GenContFract.cfDenSeq_congr fun i hi1 hij ↦
    cfDigit_eq_of_mem_vertexFree_ball hInt_j hFree_j hx_j hi1 hij] at hclamp
  set qj := (GenContFract.cfDenSeq (GenContFract.cfDigit (x : ℝ)) j : ℝ)
  set qm := (GenContFract.cfDenSeq (GenContFract.cfDigit (x : ℝ)) m' : ℝ)
  have hqm_pos : 0 < qm := Nat.cast_pos.mpr <| hqm'_eq ▸
    GenContFract.cfDenSeq_pos (subset_openCylinder_of_vertexFree_ball hInt_H hFree_H).1
  have hrad_H_ge : ((β ^ (pSys.expK + 6) / 16384) / (N : ℝ) ^ 2) / qm ^ 2 ≤
      (β / 2) * (B tH).radius := (div_le_iff₀' (pow_pos hqm_pos 2)).mpr (by
    have h1 := mul_le_mul_of_nonneg_left (hlo_H.trans hhi_H) (by positivity : 0 ≤ β / 16)
    have hidL : (β ^ (pSys.expK + 6) / 16384) / (N : ℝ) ^ 2 =
        (β / 16) * ((β ^ (pSys.expK + 5) / 1024) / (N : ℝ) ^ 2) := by rw [pow_succ]; ring
    have hidR : qm ^ 2 * ((β / 2) * (B tH).radius) =
        (β / 16) * (4 * qm ^ 2 * (2 * (B tH).radius)) := by ring
    linarith)
  exact (by ring : ((β ^ (pSys.expK + 6) / 16384) / (N : ℝ) ^ 2) * (qj / qm) ^ 2 = qj ^ 2 *
      (((β ^ (pSys.expK + 6) / 16384) / (N : ℝ) ^ 2) / qm ^ 2)).le.trans <|
    ((mul_le_mul_of_nonneg_left hrad_H_ge (sq_nonneg qj)).trans (mul_le_mul_of_nonneg_left
      (dist_gt_of_activeTargets_empty hβ0 hInt_H.isPosBall.radius_pos hAct_H
        (hF_eq ▸ mem_buildSysIITargets_of_mem_Icc f hi₁ hj) hx_tH).le (sq_nonneg qj))).trans
      hclamp
/-- Single-block transition from `.atLevelStart` at `m₀` to `.atLevelStart` at `m' + 1`. -/
theorem sysII_block_step {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B))
    {t₀ m₀ ek₀ : ℕ} {rh₀ : ℝ} {hi₀ : ℕ → ClosedBall UnitInterval} (ht₀ : 2 ≤ t₀)
    (hst₀ : sysIIPlayState β f hβ0 B t₀ = ⟨.atLevelStart, m₀, rh₀, ek₀, hi₀⟩)
    (hFree₀ : ∀ z ∈ (B t₀).toSet, ¬ IsOrderVertex systemIIMap m₀ z)
    (hRk : (m₀ = 0 → t₀ = 2) ∧ (m₀ ≠ 0 → rh₀ = (sysIIPlayConstants hβ0 hplay).rho ∧
      ek₀ = (sysIIPlayConstants hβ0 hplay).expK)) :
    let pSys := sysIIPlayConstants hβ0 hplay; let m' := nextSysIINonTypeILevel m₀ (B t₀)
    let hi₁ := sysIIExtendHist hi₀ m₀ (B t₀); let N := sysIIRightmostDenom m' (B t₀)
    ∃ t₁ : ℕ, t₀ < t₁ ∧
      sysIIPlayState β f hβ0 B t₁ = ⟨.atLevelStart, m' + 1, pSys.rho, pSys.expK, hi₁⟩ ∧
      (IsInteriorBall (B t₁) ∧ (B t₁).toSet ⊆ (B t₀).toSet) ∧
      (∀ z ∈ (B t₁).toSet, ¬ IsOrderVertex systemIIMap (m' + 1) z) ∧
      (sysIIImageRight m' (B t₀) - sysIIImageLeft m' (B t₀) < β ^ 2 / (4 * (N : ℝ) ^ 2) →
        IsSysIITypeII β m' (B t₀) ∧ t₁ = t₀ + 1 ∧ β * (B t₀).radius ≤ (B t₁).radius) ∧
      (β ^ 2 / (4 * (N : ℝ) ^ 2) ≤ sysIIImageRight m' (B t₀) - sysIIImageLeft m' (B t₀) →
        IsSysIITypeIII β m' (B t₀) ∧
        pSys.rho ≤ Metric.diam (systemIIMap^[m' + 1] '' (B t₁).toSet) ∧
        ∀ j ∈ Finset.Icc (m' + 1 - 2 ^ pSys.expK) m', IsInteriorBall (hi₁ j) →
          (∀ z ∈ (hi₁ j).toSet, ¬ IsOrderVertex systemIIMap j z) →
          ∀ x ∈ (B t₁).toSet, x ∈ (hi₁ j).toSet → ((β ^ (pSys.expK + 6) / 16384) / (N : ℝ) ^ 2) *
            ((GenContFract.cfDenSeq (GenContFract.cfDigit (x : ℝ)) j : ℝ) /
              (GenContFract.cfDenSeq (GenContFract.cfDigit (x : ℝ)) m' : ℝ)) ^ 2 ≤
            dist (systemIIMap^[j] x) (f j (hi₁ j).center)) := by classical
  intro pSys m' hi₁ N; obtain ⟨_, _, hBob⟩ := (isLegalAbsPlay_iff _ _ _).mp hplay
  have hInt₀ := isInteriorBall_of_two_le hβ0 hplay ht₀
  obtain ⟨hm₀_le, hTypeI_lt, hex_v⟩ := nextSysIINonTypeILevel_spec m₀ hInt₀
  have hFree_m' : ∀ z ∈ (B t₀).toSet, ¬ IsOrderVertex systemIIMap m' z := by
    rcases eq_or_lt_of_le hm₀_le with heq | _
    · intro z hz; change ¬ IsOrderVertex systemIIMap (nextSysIINonTypeILevel m₀ (B t₀)) z
      rw [← heq]; exact hFree₀ z hz
    · simpa [show m' - 1 + 1 = m' by omega] using hTypeI_lt (m' - 1) (by omega) (by omega)
  obtain ⟨hN2, hN_mem, _, _, hv_lt_2N⟩ := sysIIRightmostDenom_spec hInt₀ hFree_m' hex_v
  obtain ⟨hd_m', _, _⟩ := diam_image_iterate_systemIIMap hInt₀ hFree_m'
  obtain ⟨hrho_eq, hek_eq⟩ := sysII_init_rho_expK_eq hβ0 hplay hRk
  by_cases hII : sysIIImageRight m' (B t₀) - sysIIImageLeft m' (B t₀) < β ^ 2 / (4 * (N : ℝ) ^ 2)
  · have hTypeII : IsSysIITypeII β m' (B t₀) := by
      rcases sysII_trichotomy hβ0 hβ1 hInt₀ hFree_m' with h1 | h2 | h3
      · exact absurd hex_v.choose_spec.2 (isSysIITypeI_iff.mp h1 _ hex_v.choose_spec.1)
      · exact h2
      · have hd := (isSysIITypeIII_iff.mp h3).2.2; rw [hd_m'] at hd; linarith
    have hstep : sysIIStep β f hβ0 (sysIIPlayState β f hβ0 B t₀) (B t₀) =
        (pickSysIIOrderVertexOrCenter (m' + 1) (B t₀),
          ⟨.atLevelStart, m' + 1, pSys.rho, pSys.expK, hi₁⟩) := by
      rw [hst₀, sysIIStep_atLevelStart]; dsimp only
      rw [hrho_eq, hek_eq, ite_eq_left_iff.mpr fun h ↦ absurd hII h]
    have hmv₀ := hBob t₀
    rw [sysIIStrategy_def, playAlice_machineStrategy, ← sysIIPlayState, hstep] at hmv₀
    obtain ⟨_, _, huniq⟩ := (isSysIITypeII_iff.mp hTypeII).2.1
    have hp_eq := huniq _ (pickSysIIOrderVertexOrCenter_spec (m' + 1) (B t₀) hex_v)
    refine ⟨t₀ + 1, Nat.lt_succ_self t₀,
      by rw [sysIIPlayState, machineState_succ, ← sysIIPlayState, hstep],
      ⟨isInteriorBall_of_two_le hβ0 hplay (by omega), hplay.antitone_bob (Nat.le_succ t₀)⟩,
      fun z hz hv ↦ (hmv₀.2.1 hz).2 (((huniq z ⟨(hmv₀.2.1 hz).1, hv⟩).trans hp_eq.symm) ▸
        ClosedBall.center_mem_toSet (mul_pos hβ0 hInt₀.isPosBall.radius_pos).le),
      fun _ ↦ ⟨hTypeII, rfl, hmv₀.2.2⟩, fun hge ↦ absurd hII (not_lt.mpr hge)⟩
  · have hge := not_lt.mp hII; let F := buildSysIITargets f hi₁ m' pSys.expK
    have hstep₀ : sysIIStep β f hβ0 (sysIIPlayState β f hβ0 B t₀) (B t₀) =
        (sysIILeftPreimageEndpoint m' (B t₀),
          ⟨.caseIIIShrink F N, m', pSys.rho, pSys.expK, hi₁⟩) := by
      rw [hst₀, sysIIStep_atLevelStart]; dsimp only
      rw [hrho_eq, hek_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hII]
    have hmv₀ := hBob t₀
    rw [sysIIStrategy_def, playAlice_machineStrategy, ← sysIIPlayState, hstep₀] at hmv₀
    obtain ⟨_, hdiam_1, hu1_gt⟩ := sysII_leftTrim_step hβ0 hβ1 hInt₀ hFree_m' hmv₀
    have hFree_1 : ∀ z ∈ (B (t₀ + 1)).toSet, ¬ IsOrderVertex systemIIMap m' z :=
      fun z hz ↦ hFree_m' z (hplay.antitone_bob (Nat.le_succ t₀) hz)
    have hthr_le_1 : sysIIThreshold β N ≤
        sysIIImageRight m' (B (t₀ + 1)) - sysIIImageLeft m' (B (t₀ + 1)) := by
      rw [sysIIThreshold_def]; have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      exact (div_le_div_of_nonneg_right (by nlinarith [pow_pos hβ0 3]) (by positivity)).trans
        ((by ring : (β ^ 3 / 16) / (N : ℝ) ^ 2 = (β / 4) * (β ^ 2 / (4 * (N : ℝ) ^ 2))).le.trans
          ((mul_le_mul_of_nonneg_left hge (by positivity)).trans hdiam_1))
    obtain ⟨H, _, hst_H, hlt_H, hAct_H, hlo_H⟩ := sysII_caseIII_shrink_terminates hβ0 hβ1 hplay
      (by omega : 2 ≤ t₀ + 1) (by rw [sysIIPlayState, machineState_succ, ← sysIIPlayState,
        hstep₀]) hFree_1 (card_buildSysIITargets_lt f hi₁ m' pSys.expK) hN2 hthr_le_1
    let tH := t₀ + 1 + H; let t₁ := tH + 1
    have hInt_H := isInteriorBall_of_two_le hβ0 hplay (by omega : 2 ≤ tH)
    have hFree_H : ∀ z ∈ (B tH).toSet, ¬ IsOrderVertex systemIIMap m' z :=
      fun z hz ↦ hFree_1 z (hplay.antitone_bob (Nat.le_add_right _ H) hz)
    have hstep_H : sysIIStep β f hβ0 (sysIIPlayState β f hβ0 B tH) (B tH) =
        (pickSysIIOrderVertexOrCenter (m' + 1) (B tH),
          ⟨.atLevelStart, m' + 1, pSys.rho, pSys.expK, hi₁⟩) := by
      rw [hst_H, sysIIStep_caseIIIShrink]; dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨hlt_H, hAct_H⟩ h]
    have hmv_H := hBob tH
    rw [sysIIStrategy_def, playAlice_machineStrategy, ← sysIIPlayState, hstep_H] at hmv_H
    have hFree_t1 := clear_sysIIOrderVertex_of_threshold hβ0 hβ1 hN2 hInt_H hFree_H
      (lt_of_lt_of_le (hu1_gt hN2 hN_mem) ((diam_iterate_systemIIMap_subset_bounds
        (isInteriorBall_of_two_le hβ0 hplay (by omega)) hInt_H.isPosBall
        (hplay.antitone_bob (Nat.le_add_right _ H)) hFree_1).1)) hlt_H hmv_H
    have hInt_t1 := isInteriorBall_of_two_le hβ0 hplay (by omega : 2 ≤ t₁)
    refine ⟨t₁, by omega, by rw [sysIIPlayState, machineState_succ, ← sysIIPlayState, hstep_H],
      ⟨hInt_t1, hplay.antitone_bob (by omega)⟩, hFree_t1, fun hlt ↦ absurd hlt hII,
      fun _ ↦ ⟨isSysIITypeIII_iff.mpr ⟨hFree_m', hex_v, hd_m' ▸ hge⟩, ?_,
        sysII_block_caseIII_sep hβ0 hplay hInt_H hFree_H le_rfl hAct_H rfl hlo_H⟩⟩
    have hFree_t1_m' : ∀ z ∈ (B t₁).toSet, ¬ IsOrderVertex systemIIMap m' z :=
      fun z hz hv ↦ hFree_t1 z hz (hv.mono_systemIIMap (Nat.le_succ m'))
    obtain ⟨hu_t1, huv_t1, _, _, _, _⟩ := image_coe_iterate_systemIIMap hInt_t1 hFree_t1_m'
    have hdiam_t1 := (diam_iterate_systemIIMap_subset_bounds hInt_H hInt_t1.isPosBall
      (hplay.antitone_bob (Nat.le_succ tH)) hFree_H).2.2.2 hβ0.le hmv_H.2.2
    rw [(diam_image_iterate_systemIIMap hInt_H hFree_H).1,
      (diam_image_iterate_systemIIMap hInt_t1 hFree_t1_m').1] at hdiam_t1
    rw [(diam_succ_eq_div_mul_on_vertexFree_ball hInt_t1 hFree_t1).2.2]
    have hv_t1_lt : sysIIImageRight m' (B t₁) < 2 / (N : ℝ) := lt_of_le_of_lt
      ((diam_iterate_systemIIMap_subset_bounds hInt₀ hInt_t1.isPosBall
        (hplay.antitone_bob (by omega)) hFree_m').2.1) hv_lt_2N
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact pSys.proj_bound.trans ((le_div_iff₀ (mul_pos hu_t1 (hu_t1.trans huv_t1))).mpr <|
      (mul_le_mul_of_nonneg_left ((mul_lt_mul'' (huv_t1.trans hv_t1_lt) hv_t1_lt hu_t1.le
        (hu_t1.trans huv_t1).le).trans_eq (by ring)).le (by positivity)).trans <|
      (by ring : (β ^ (pSys.expK + 6) / 16384) * (4 / (N : ℝ) ^ 2) =
        (β / 4) * ((β ^ (pSys.expK + 5) / 1024) / (N : ℝ) ^ 2)).le.trans <|
        (mul_le_mul_of_nonneg_left hlo_H (by positivity)).trans hdiam_t1)
/-! ### Block sequence & level-indexed starting schedule (`sysIILevelRound`, `sysIILevelBall`) -/
section BlockSchedule
variable {β : ℝ} {f : ℕ → UnitInterval → UnitInterval} (hβ0 : 0 < β) (hβ1 : β < 1 / 3)
  {B : ℕ → ClosedBall UnitInterval}
  (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B))
private def IsSysIIBlockStart (t m : ℕ) (rh : ℝ) (ek : ℕ) (hi : ℕ → ClosedBall UnitInterval) :
    Prop := 2 ≤ t ∧ sysIIPlayState β f hβ0 B t = ⟨.atLevelStart, m, rh, ek, hi⟩ ∧
  (∀ z ∈ (B t).toSet, ¬ IsOrderVertex systemIIMap m z) ∧
  ((m = 0 → t = 2) ∧ (m ≠ 0 → rh = (sysIIPlayConstants hβ0 hplay).rho ∧
    ek = (sysIIPlayConstants hβ0 hplay).expK))
private noncomputable def sysIIBlockSeq :
    ℕ → { q : ℕ × ℕ × ℝ × ℕ × (ℕ → ClosedBall UnitInterval) //
      IsSysIIBlockStart hβ0 hplay q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 }
  | 0 => ⟨(2, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩), let h0 := sysII_init_round_two hβ0 hplay
      ⟨le_rfl, h0.1, h0.2.2.2, ⟨fun _ ↦ rfl, fun hne ↦ absurd rfl hne⟩⟩⟩
  | b + 1 => let prev := sysIIBlockSeq b; let pSys := sysIIPlayConstants hβ0 hplay
    let m' := nextSysIINonTypeILevel prev.1.2.1 (B prev.1.1)
    let hi₁ := sysIIExtendHist prev.1.2.2.2.2 prev.1.2.1 (B prev.1.1)
    have ht₁ :=
      (sysII_block_step hβ0 hβ1 hplay prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2).choose_spec
    ⟨(_, m' + 1, pSys.rho, pSys.expK, hi₁), ⟨prev.2.1.trans (Nat.le_of_lt ht₁.1), ht₁.2.1,
      ht₁.2.2.2.1, ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero m'), fun _ ↦ ⟨rfl, rfl⟩⟩⟩⟩
private noncomputable def sysIIBlockRound (b : ℕ) : ℕ := (sysIIBlockSeq hβ0 hβ1 hplay b).1.1
private noncomputable def sysIIBlockLevel (b : ℕ) : ℕ := (sysIIBlockSeq hβ0 hβ1 hplay b).1.2.1
private noncomputable def sysIIBlockHist (b : ℕ) := (sysIIBlockSeq hβ0 hβ1 hplay b).1.2.2.2.2
private lemma strictMono_sysIIBlockLevel : StrictMono (sysIIBlockLevel hβ0 hβ1 hplay) :=
  strictMono_nat_of_lt_succ fun b ↦ Nat.lt_succ_of_le (nextSysIINonTypeILevel_spec _
    (isInteriorBall_of_two_le hβ0 hplay (sysIIBlockSeq hβ0 hβ1 hplay b).2.1)).1
private lemma strictMono_sysIIBlockRound : StrictMono (sysIIBlockRound hβ0 hβ1 hplay) :=
  strictMono_nat_of_lt_succ fun b ↦ let prev := sysIIBlockSeq hβ0 hβ1 hplay b
    (sysII_block_step hβ0 hβ1 hplay prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2).choose_spec.1
private noncomputable def sysIILevelBlock (m : ℕ) : ℕ := by classical
  exact Nat.find (⟨m, (Nat.lt_succ_self m).trans_le ((strictMono_sysIIBlockLevel hβ0 hβ1
    hplay).id_le (m + 1))⟩ : ∃ b : ℕ, m < sysIIBlockLevel hβ0 hβ1 hplay (b + 1))
private lemma sysIILevelBlock_spec (m : ℕ) :
    sysIIBlockLevel hβ0 hβ1 hplay (sysIILevelBlock hβ0 hβ1 hplay m) ≤ m ∧
      m < sysIIBlockLevel hβ0 hβ1 hplay (sysIILevelBlock hβ0 hβ1 hplay m + 1) := by classical
  set hex : ∃ b : ℕ, m < sysIIBlockLevel hβ0 hβ1 hplay (b + 1) :=
    ⟨m, (Nat.lt_succ_self m).trans_le ((strictMono_sysIIBlockLevel hβ0 hβ1 hplay).id_le (m + 1))⟩
  refine ⟨?_, Nat.find_spec hex⟩; rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · change sysIIBlockLevel hβ0 hβ1 hplay (Nat.find hex) ≤ m; rw [h0]; exact Nat.zero_le m
  · obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' hpos; change sysIIBlockLevel hβ0 hβ1 hplay
      (Nat.find hex) ≤ m; rw [hb']; exact not_lt.mp (Nat.find_min hex (by omega))
private lemma sysIILevelBlock_eq_iff {m b : ℕ} : sysIILevelBlock hβ0 hβ1 hplay m = b ↔
    sysIIBlockLevel hβ0 hβ1 hplay b ≤ m ∧ m < sysIIBlockLevel hβ0 hβ1 hplay (b + 1) := by
  have hsm := (strictMono_sysIIBlockLevel hβ0 hβ1 hplay).monotone
  obtain ⟨hlo, hhi⟩ := sysIILevelBlock_spec hβ0 hβ1 hplay m
  refine ⟨fun h ↦ h ▸ ⟨hlo, hhi⟩, fun ⟨hb_lo, hb_hi⟩ ↦ ?_⟩
  rcases lt_trichotomy (sysIILevelBlock hβ0 hβ1 hplay m) b with hlt | rfl | hgt
  · exact absurd (hb_lo.trans' (hsm (Nat.succ_le_of_lt hlt))) (not_le.mpr hhi)
  · rfl
  · exact absurd (hlo.trans' (hsm (Nat.succ_le_of_lt hgt))) (not_le.mpr hb_hi)
end BlockSchedule
/-- Game round `t ≥ 2` at which `B t` serves as the starting ball of `0`-indexed level `m`. -/
noncomputable def sysIILevelRound {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) (m : ℕ) : ℕ :=
  sysIIBlockRound hβ0 hβ1 hplay (sysIILevelBlock hβ0 hβ1 hplay m)
/-- Starting Bob ball `B (sysIILevelRound ... m)` at `0`-indexed level `m`. -/
noncomputable def sysIILevelBall {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) (m : ℕ) :
    ClosedBall UnitInterval := B (sysIILevelRound hβ0 hβ1 hplay m)
/-- Definitional equation for `sysIILevelBall`. -/
theorem sysIILevelBall_def {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) (m : ℕ) :
    sysIILevelBall hβ0 hβ1 hplay m = B (sysIILevelRound hβ0 hβ1 hplay m) := by rfl
/-- Every level-start round satisfies `2 ≤ sysIILevelRound ... m`. -/
theorem two_le_sysIILevelRound {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) (m : ℕ) :
    2 ≤ sysIILevelRound hβ0 hβ1 hplay m :=
  (sysIIBlockSeq hβ0 hβ1 hplay (sysIILevelBlock hβ0 hβ1 hplay m)).2.1
/-- `sysIILevelRound` is monotone in the level `m`. -/
theorem monotone_sysIILevelRound {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) :
    Monotone (sysIILevelRound hβ0 hβ1 hplay) := fun m₁ m₂ hm ↦
  (strictMono_sysIIBlockRound hβ0 hβ1 hplay).monotone <| by
    by_contra hgt; push Not at hgt
    have := (sysIILevelBlock_spec hβ0 hβ1 hplay m₁).1
    have := (sysIILevelBlock_spec hβ0 hβ1 hplay m₂).2
    have hle := (strictMono_sysIIBlockLevel hβ0 hβ1 hplay).monotone (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_eq_add_one] at hle; omega
/-- At level `0`, `sysIILevelBall` equals `B 2`. -/
theorem sysIILevelBall_zero {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) :
    sysIILevelBall hβ0 hβ1 hplay 0 = B 2 :=
  congrArg (B ∘ sysIIBlockRound hβ0 hβ1 hplay) <| (sysIILevelBlock_eq_iff hβ0 hβ1 hplay).mpr
    ⟨le_rfl, strictMono_sysIIBlockLevel hβ0 hβ1 hplay Nat.zero_lt_one⟩
/-- Level-start balls are nested along `m₁ ≤ m₂`. -/
theorem sysIILevelBall_subset_of_le {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B))
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (sysIILevelBall hβ0 hβ1 hplay m₂).toSet ⊆ (sysIILevelBall hβ0 hβ1 hplay m₁).toSet :=
  hplay.antitone_bob (monotone_sysIILevelRound hβ0 hβ1 hplay hm)
/-- Every level-start ball `sysIILevelBall ... m` is an `IsInteriorBall`. -/
theorem isInteriorBall_sysIILevelBall {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) (m : ℕ) :
    IsInteriorBall (sysIILevelBall hβ0 hβ1 hplay m) :=
  isInteriorBall_of_two_le hβ0 hplay (two_le_sysIILevelRound hβ0 hβ1 hplay m)
/-- Every level-start ball `sysIILevelBall ... m` is free of order-`m` vertices. -/
theorem not_isOrderVertex_sysIILevelBall {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) (m : ℕ) :
    ∀ z ∈ (sysIILevelBall hβ0 hβ1 hplay m).toSet, ¬ IsOrderVertex systemIIMap m z := by
  obtain ⟨hlo, hhi⟩ := sysIILevelBlock_spec hβ0 hβ1 hplay m
  set b := sysIILevelBlock hβ0 hβ1 hplay m
  change m < nextSysIINonTypeILevel (sysIIBlockLevel hβ0 hβ1 hplay b)
    (B (sysIIBlockRound hβ0 hβ1 hplay b)) + 1 at hhi
  change ∀ z ∈ (B (sysIIBlockRound hβ0 hβ1 hplay b)).toSet, _
  rcases eq_or_lt_of_le hlo with heq | hlt
  · exact fun z hz ↦ (heq ▸ (sysIIBlockSeq hβ0 hβ1 hplay b).2.2.2.1 z hz)
  · have hm1 : 1 ≤ m := Nat.one_le_of_lt hlt
    have hI := (nextSysIINonTypeILevel_spec (sysIIBlockLevel hβ0 hβ1 hplay b)
      (isInteriorBall_of_two_le hβ0 hplay (sysIIBlockSeq hβ0 hβ1 hplay b).2.1)).2.1
      (m - 1) (Nat.le_sub_of_add_le hlt) ((Nat.sub_lt_iff_lt_add hm1).mpr hhi)
    rwa [isSysIITypeI_iff, show m - 1 + 1 = m by omega] at hI
section LevelSteps
variable {β : ℝ} {f : ℕ → UnitInterval → UnitInterval} (hβ0 : 0 < β) (hβ1 : β < 1 / 3)
  {B : ℕ → ClosedBall UnitInterval}
  (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B))
private lemma sysIIBlockHist_eq_sysIILevelBall : ∀ (b j : ℕ),
    j < sysIIBlockLevel hβ0 hβ1 hplay b →
    sysIIBlockHist hβ0 hβ1 hplay b j = sysIILevelBall hβ0 hβ1 hplay j
  | 0, _, hj => absurd hj (Nat.not_lt_zero _) | b + 1, j, hj => by
    change sysIIExtendHist (sysIIBlockHist hβ0 hβ1 hplay b) (sysIIBlockLevel hβ0 hβ1 hplay b)
      (B (sysIIBlockRound hβ0 hβ1 hplay b)) j = _; rw [sysIIExtendHist_def]; split_ifs with hlt
    · exact sysIIBlockHist_eq_sysIILevelBall b j hlt
    · exact congrArg (B ∘ sysIIBlockRound hβ0 hβ1 hplay)
        ((sysIILevelBlock_eq_iff hβ0 hβ1 hplay).mpr ⟨not_lt.mp hlt, hj⟩).symm
private lemma sysIILevelBall_blockLevel (b : ℕ) : sysIILevelBall hβ0 hβ1 hplay
    (sysIIBlockLevel hβ0 hβ1 hplay b) = B (sysIIBlockRound hβ0 hβ1 hplay b) :=
  congrArg (B ∘ sysIIBlockRound hβ0 hβ1 hplay) <| (sysIILevelBlock_eq_iff hβ0 hβ1 hplay).mpr
    ⟨le_rfl, strictMono_sysIIBlockLevel hβ0 hβ1 hplay (Nat.lt_succ_self b)⟩
private lemma eq_nextSysIINonTypeILevel_of_not_typeI {m : ℕ}
    (hnotI : ¬ IsSysIITypeI m (sysIILevelBall hβ0 hβ1 hplay m)) :
    let b := sysIILevelBlock hβ0 hβ1 hplay m
    m = nextSysIINonTypeILevel (sysIIBlockLevel hβ0 hβ1 hplay b)
          (B (sysIIBlockRound hβ0 hβ1 hplay b)) ∧
      sysIILevelBall hβ0 hβ1 hplay (m + 1) = B (sysIIBlockRound hβ0 hβ1 hplay (b + 1)) := by
  obtain ⟨hlo, hhi⟩ := sysIILevelBlock_spec hβ0 hβ1 hplay m
  set b := sysIILevelBlock hβ0 hβ1 hplay m
  change m < nextSysIINonTypeILevel (sysIIBlockLevel hβ0 hβ1 hplay b)
    (B (sysIIBlockRound hβ0 hβ1 hplay b)) + 1 at hhi
  have hm_eq : m = nextSysIINonTypeILevel (sysIIBlockLevel hβ0 hβ1 hplay b)
      (B (sysIIBlockRound hβ0 hβ1 hplay b)) := by
    by_contra hne
    have hspec := (nextSysIINonTypeILevel_spec (sysIIBlockLevel hβ0 hβ1 hplay b)
      (isInteriorBall_of_two_le hβ0 hplay (sysIIBlockSeq hβ0 hβ1 hplay b).2.1)).2.1
    change ∀ j, _ → j < nextSysIINonTypeILevel (sysIIBlockLevel hβ0 hβ1 hplay b)
      (B (sysIIBlockRound hβ0 hβ1 hplay b)) → _ at hspec; exact hnotI (hspec m hlo (by omega))
  exact ⟨hm_eq, by rw [show m + 1 = sysIIBlockLevel hβ0 hβ1 hplay (b + 1) from
    congrArg (· + 1) hm_eq, sysIILevelBall_blockLevel]⟩
private lemma sysII_typeI_step {m : ℕ} (hI : IsSysIITypeI m (sysIILevelBall hβ0 hβ1 hplay m)) :
    sysIILevelBall hβ0 hβ1 hplay (m + 1) = sysIILevelBall hβ0 hβ1 hplay m := by
  obtain ⟨hlo, hhi⟩ := sysIILevelBlock_spec hβ0 hβ1 hplay m
  set b := sysIILevelBlock hβ0 hβ1 hplay m
  change m < nextSysIINonTypeILevel (sysIIBlockLevel hβ0 hβ1 hplay b)
    (B (sysIIBlockRound hβ0 hβ1 hplay b)) + 1 at hhi
  obtain ⟨_, _, z, hz, hv⟩ := nextSysIINonTypeILevel_spec (sysIIBlockLevel hβ0 hβ1 hplay b)
    (isInteriorBall_of_two_le hβ0 hplay (sysIIBlockSeq hβ0 hβ1 hplay b).2.1)
  have hm_ne : m ≠ nextSysIINonTypeILevel (sysIIBlockLevel hβ0 hβ1 hplay b)
      (B (sysIIBlockRound hβ0 hβ1 hplay b)) := fun heq ↦ isSysIITypeI_iff.mp hI z hz (heq ▸ hv)
  have hlt : m + 1 < nextSysIINonTypeILevel (sysIIBlockLevel hβ0 hβ1 hplay b)
      (B (sysIIBlockRound hβ0 hβ1 hplay b)) + 1 := Nat.succ_lt_of_lt_pred (lt_of_le_of_ne
    (Nat.lt_succ_iff.mp hhi) hm_ne)
  exact congrArg (B ∘ sysIIBlockRound hβ0 hβ1 hplay) <| (sysIILevelBlock_eq_iff hβ0 hβ1 hplay).mpr
    ⟨hlo.trans (Nat.le_succ m), hlt⟩
private lemma sysII_typeII_step {m : ℕ}
    (hII : IsSysIITypeII β m (sysIILevelBall hβ0 hβ1 hplay m)) :
    β * (sysIILevelBall hβ0 hβ1 hplay m).radius ≤
      (sysIILevelBall hβ0 hβ1 hplay (m + 1)).radius := by
  have hnotI : ¬ IsSysIITypeI m (sysIILevelBall hβ0 hβ1 hplay m) := fun hI ↦
    let ⟨_, ⟨z, ⟨hz, hv⟩, _⟩, _⟩ := isSysIITypeII_iff.mp hII; isSysIITypeI_iff.mp hI z hz hv
  obtain ⟨hm_eq, hbm1⟩ := eq_nextSysIINonTypeILevel_of_not_typeI hβ0 hβ1 hplay hnotI
  set b := sysIILevelBlock hβ0 hβ1 hplay m; let prev := sysIIBlockSeq hβ0 hβ1 hplay b
  have hd_lt := (isSysIITypeII_iff.mp hII).2.2
  rw [(diam_image_iterate_systemIIMap (isInteriorBall_sysIILevelBall hβ0 hβ1 hplay m)
    (not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay m)).1] at hd_lt
  have hbm_eq : sysIILevelBall hβ0 hβ1 hplay m = B (sysIIBlockRound hβ0 hβ1 hplay b) := rfl
  rw [hbm_eq, hm_eq] at hd_lt; rw [hbm1]
  exact ((sysII_block_step hβ0 hβ1 hplay prev.2.1 prev.2.2.1 prev.2.2.2.1
    prev.2.2.2.2).choose_spec.2.2.2.2.1 hd_lt).2.2
private lemma sysII_typeIII_step {m : ℕ}
    (hIII : IsSysIITypeIII β m (sysIILevelBall hβ0 hβ1 hplay m)) :
    let pSys := sysIIPlayConstants hβ0 hplay; let B_start := sysIILevelBall hβ0 hβ1 hplay
    pSys.rho ≤ Metric.diam (systemIIMap^[m + 1] '' (B_start (m + 1)).toSet) ∧
      ∀ j ∈ Finset.Icc (m + 1 - 2 ^ pSys.expK) m, ∀ x ∈ (B_start (m + 1)).toSet,
        ((β ^ (pSys.expK + 6) / 16384) / (sysIIRightmostDenom m (B_start m) : ℝ) ^ 2) *
          ((GenContFract.cfDenSeq (GenContFract.cfDigit (x : ℝ)) j : ℝ) /
            (GenContFract.cfDenSeq (GenContFract.cfDigit (x : ℝ)) m : ℝ)) ^ 2 ≤
          dist (systemIIMap^[j] x) (f j (B_start j).center) := by
  intro pSys B_start; have hnotI : ¬ IsSysIITypeI m (B_start m) := fun hI ↦
    let ⟨_, ⟨z, hz, hv⟩, _⟩ := isSysIITypeIII_iff.mp hIII; isSysIITypeI_iff.mp hI z hz hv
  obtain ⟨hm_eq, hbm1⟩ := eq_nextSysIINonTypeILevel_of_not_typeI hβ0 hβ1 hplay hnotI
  set b := sysIILevelBlock hβ0 hβ1 hplay m; let prev := sysIIBlockSeq hβ0 hβ1 hplay b
  set m' := nextSysIINonTypeILevel (sysIIBlockLevel hβ0 hβ1 hplay b)
    (B (sysIIBlockRound hβ0 hβ1 hplay b)); have hd_ge := (isSysIITypeIII_iff.mp hIII).2.2
  rw [(diam_image_iterate_systemIIMap (isInteriorBall_sysIILevelBall hβ0 hβ1 hplay m)
    (not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay m)).1] at hd_ge
  have hbm_eq : B_start m = B (sysIIBlockRound hβ0 hβ1 hplay b) := rfl
  change β ^ 2 / (4 * (sysIIRightmostDenom m (B_start m) : ℝ) ^ 2) ≤
      sysIIImageRight m (B_start m) - sysIIImageLeft m (B_start m) at hd_ge
  rw [hbm_eq, hm_eq] at hd_ge
  obtain ⟨_, hproj, hsep⟩ := (sysII_block_step hβ0 hβ1 hplay prev.2.1 prev.2.2.1 prev.2.2.2.1
    prev.2.2.2.2).choose_spec.2.2.2.2.2 hd_ge
  refine ⟨by dsimp only [B_start]; rw [hbm1, hm_eq]; exact hproj, fun j hj x hx ↦ ?_⟩
  have hhi_eq : sysIIBlockHist hβ0 hβ1 hplay (b + 1) j = B_start j :=
    sysIIBlockHist_eq_sysIILevelBall hβ0 hβ1 hplay (b + 1) j <| by
      have := (Finset.mem_Icc.mp hj).2
      change j < nextSysIINonTypeILevel (sysIIBlockLevel hβ0 hβ1 hplay b)
        (B (sysIIBlockRound hβ0 hβ1 hplay b)) + 1; omega
  have hInt_j : IsInteriorBall (sysIIBlockHist hβ0 hβ1 hplay (b + 1) j) :=
    hhi_eq.symm ▸ isInteriorBall_sysIILevelBall hβ0 hβ1 hplay j
  have hFree_j : ∀ z ∈ (sysIIBlockHist hβ0 hβ1 hplay (b + 1) j).toSet,
      ¬ IsOrderVertex systemIIMap j z :=
    hhi_eq.symm ▸ not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay j
  have hx_j : x ∈ (sysIIBlockHist hβ0 hβ1 hplay (b + 1) j).toSet :=
    hhi_eq.symm ▸ sysIILevelBall_subset_of_le hβ0 hβ1 hplay
      ((Finset.mem_Icc.mp hj).2.trans (Nat.le_succ m)) hx
  have hj' : j ∈ Finset.Icc (m' + 1 - 2 ^ pSys.expK) m' := hm_eq ▸ hj
  have hbound := hsep j hj' hInt_j hFree_j x (hbm1 ▸ hx) hx_j
  change ((β ^ (pSys.expK + 6) / 16384) / (sysIIRightmostDenom m' (B
    (sysIIBlockRound hβ0 hβ1 hplay b)) : ℝ) ^ 2) * ((GenContFract.cfDenSeq (GenContFract.cfDigit
      (x : ℝ)) j : ℝ) / (GenContFract.cfDenSeq (GenContFract.cfDigit (x : ℝ)) m' : ℝ)) ^ 2 ≤
      dist (systemIIMap^[j] x) (f j (sysIIBlockHist hβ0 hβ1 hplay (b + 1) j).center) at hbound
  rwa [← hm_eq, ← hbm_eq, hhi_eq] at hbound
end LevelSteps
/-! ### Level invariants, non-consecutive Type-II lemma, and Proposition 5 -/
/-- **Statement 1 (`s1`) for System II**: every level `m` is Type I, Type II, or Type III. -/
theorem sysII_statement_s1 {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) (m : ℕ) :
    let B_start := sysIILevelBall hβ0 hβ1 hplay
    IsSysIITypeI m (B_start m) ∨ IsSysIITypeII β m (B_start m) ∨ IsSysIITypeIII β m (B_start m) :=
  sysII_trichotomy hβ0 hβ1 (isInteriorBall_sysIILevelBall hβ0 hβ1 hplay m)
    (not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay m)
private lemma isSysIITypeIII_of_inv_gap_gt_three {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 3)
    {m : ℕ} {P : ClosedBall UnitInterval} (hP : IsInteriorBall P)
    (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z)
    (hgap : 3 < 1 / sysIIImageLeft m P - 1 / sysIIImageRight m P) : IsSysIITypeIII β m P := by
  obtain ⟨hu0, huv, hv1, _, _, himg⟩ := image_coe_iterate_systemIIMap hP hfree
  obtain ⟨_, hv_iff, _⟩ := isOrderVertex_succ_iff_on_vertexFree_ball hP hfree
  set u := sysIIImageLeft m P; set v := sysIIImageRight m P; have hv0 : 0 < v := hu0.trans huv
  let k₁ := ⌊v⁻¹⌋₊ + 1; let k₂ := ⌊v⁻¹⌋₊ + 2; have hk₁2 : 2 ≤ k₁ := by
    have := Nat.le_floor (by exact_mod_cast ((one_lt_inv₀ hv0).mpr hv1).le : ((1 : ℕ) : ℝ) ≤ v⁻¹)
    omega
  have hk₁_gt : 1 / v < (k₁ : ℝ) := by rw [one_div]; exact_mod_cast Nat.lt_floor_add_one v⁻¹
  have hk₂_lt : (k₂ : ℝ) < 1 / u := by
    have : (⌊v⁻¹⌋₊ : ℝ) ≤ 1 / v := by rw [one_div]; exact Nat.floor_le (inv_nonneg.mpr hv0.le)
    have : (k₂ : ℝ) = (⌊v⁻¹⌋₊ : ℝ) + 2 := by push_cast [k₂]; ring
    linarith
  have hk₁_lt_k₂ : (k₁ : ℝ) < k₂ := by exact_mod_cast (by omega : k₁ < k₂)
  have hm₁ : 1 / (k₁ : ℝ) ∈ Set.Icc u v := ⟨one_div (k₁ : ℝ) ▸ (le_inv_comm₀ hu0
      (by positivity)).mpr (by rw [← one_div]; exact (hk₁_lt_k₂.trans hk₂_lt).le),
    by rw [one_div] at hk₁_gt ⊢; exact (inv_le_comm₀ (by positivity) hv0).mpr hk₁_gt.le⟩
  have hm₂ : 1 / (k₂ : ℝ) ∈ Set.Icc u v :=
    ⟨by rw [one_div] at hk₂_lt ⊢; exact (le_inv_comm₀ hu0 (by positivity)).mpr hk₂_lt.le,
     one_div (k₂ : ℝ) ▸ (inv_le_comm₀ (by positivity) hv0).mpr
       (by rw [← one_div]; exact (hk₁_gt.trans hk₁_lt_k₂).le)⟩
  rw [← himg] at hm₁ hm₂
  obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz₁_eq⟩ := hm₁; obtain ⟨_, ⟨z₂, hz₂, rfl⟩, hz₂_eq⟩ := hm₂
  have hv₁ := (hv_iff z₁ hz₁).mpr ⟨k₁, hk₁2, hz₁_eq⟩
  have hv₂ := (hv_iff z₂ hz₂).mpr ⟨k₂, by omega, hz₂_eq⟩; have hzne : z₁ ≠ z₂ := fun heq ↦ by
    have hk_eq : (1 / (k₁ : ℝ)) = 1 / (k₂ : ℝ) := by rw [← hz₁_eq, ← hz₂_eq, heq]
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, one_mul] at hk_eq
    exact (by exact_mod_cast (by omega : k₁ ≠ k₂) : (k₁ : ℝ) ≠ k₂) hk_eq.symm
  rcases sysII_trichotomy hβ0 hβ1 hP hfree with hI | hII | hIII
  · exact absurd hv₁ (isSysIITypeI_iff.mp hI z₁ hz₁)
  · obtain ⟨_, ⟨z₀, _, hz₀_uniq⟩, _⟩ := isSysIITypeII_iff.mp hII
    exact absurd ((hz₀_uniq z₁ ⟨hz₁, hv₁⟩).trans (hz₀_uniq z₂ ⟨hz₂, hv₂⟩).symm) hzne
  · exact hIII
private lemma reciprocal_gap_gt_three {β d a₀ b₀ : ℝ} {N : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1 / 3)
    (ha0 : 0 < a₀) (hab : a₀ < b₀) (hb_le : b₀ ≤ d)
    (hd_lt : d < β ^ 2 / (4 * (N : ℝ) ^ 2)) (hba : (β / 4) * d ≤ b₀ - a₀) (hNpos : (0 : ℝ) < N) :
    3 < (b₀ - a₀) / ((N : ℝ) ^ 2 * a₀ * b₀) := by
  have hd_pos : 0 < d := lt_of_lt_of_le (lt_trans ha0 hab) hb_le
  have hab_prod : a₀ * b₀ < (β ^ 2 / (4 * (N : ℝ) ^ 2)) * d :=
    (mul_le_mul_of_nonneg_left hb_le ha0.le).trans_lt
      (mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_trans hab.le hb_le) hd_lt) hd_pos)
  have hden_lt : (N : ℝ) ^ 2 * a₀ * b₀ < (β ^ 2 / 4) * d := by
    have hid : (N : ℝ) ^ 2 * ((β ^ 2 / (4 * (N : ℝ) ^ 2)) * d) = (β ^ 2 / 4) * d := by
      field_simp [hNpos.ne']
    simpa [mul_assoc, hid] using mul_lt_mul_of_pos_left hab_prod (pow_pos hNpos 2)
  rw [lt_div_iff₀ (mul_pos (mul_pos (pow_pos hNpos 2) ha0) (lt_trans ha0 hab))]
  nlinarith [mul_pos hβ0 hd_pos]
private lemma mobius_gap_left {N : ℕ} {u' v' w₀ w₁ : ℝ} (hNpos : (0 : ℝ) < N) (hu'0 : 0 < u')
    (huv' : u' < v') (hv'_lt : v' < 1 / (N : ℝ)) (hw₀ : w₀ = 1 / v' - (N : ℝ))
    (hw₁ : w₁ = 1 / u' - (N : ℝ)) : 1 / w₀ - 1 / w₁ =
      (v' - u') / ((N : ℝ) ^ 2 * (1 / (N : ℝ) - v') * (1 / (N : ℝ) - u')) := by
  have hv'0 : 0 < v' := hu'0.trans huv'; have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have ha0 : 1 - (N : ℝ) * v' ≠ 0 := by
    linarith [(mul_lt_mul_of_pos_left hv'_lt hNpos).trans_eq (mul_one_div_cancel hNne)]
  have hb0 : 1 - (N : ℝ) * u' ≠ 0 := by
    linarith [(mul_lt_mul_of_pos_left (huv'.trans hv'_lt) hNpos).trans_eq
      (mul_one_div_cancel hNne)]
  rw [hw₀, hw₁, show 1 / v' - (N : ℝ) = (1 - (N : ℝ) * v') / v' by field_simp [hv'0.ne'],
    show 1 / u' - (N : ℝ) = (1 - (N : ℝ) * u') / u' by field_simp [hu'0.ne'],
    show 1 / (N : ℝ) - v' = (1 - (N : ℝ) * v') / (N : ℝ) by field_simp [hNne],
    show 1 / (N : ℝ) - u' = (1 - (N : ℝ) * u') / (N : ℝ) by field_simp [hNne]]
  field_simp [hNne, ha0, hb0]; ring
private lemma mobius_gap_right {N : ℕ} {u' v' w₀ w₁ z₀ z₁ : ℝ} (hNpos : (0 : ℝ) < N)
    (hu'0 : 0 < u') (huv' : u' < v') (hu'_gt : 1 / (N : ℝ) < u')
    (hw₀ : w₀ = 1 / v' - ((N : ℝ) - 1)) (hw₁ : w₁ = 1 / u' - ((N : ℝ) - 1))
    (hw₀_pos : 0 < w₀) (hw₁_pos : 0 < w₁) (hz₀ : z₀ = 1 / w₁ - 1) (hz₁ : z₁ = 1 / w₀ - 1) :
    1 / z₀ - 1 / z₁ =
      (v' - u') / ((N : ℝ) ^ 2 * (u' - 1 / (N : ℝ)) * (v' - 1 / (N : ℝ))) := by
  have hv'0 : 0 < v' := hu'0.trans huv'; have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have ha0 : (N : ℝ) * u' - 1 ≠ 0 := by
    have h := mul_lt_mul_of_pos_left hu'_gt hNpos; rw [mul_one_div_cancel hNne] at h; linarith
  have hb0 : (N : ℝ) * v' - 1 ≠ 0 := by
    have h := mul_lt_mul_of_pos_left (hu'_gt.trans huv') hNpos
    rw [mul_one_div_cancel hNne] at h; linarith
  have hw1_eq : w₁ = (1 - ((N : ℝ) - 1) * u') / u' := by rw [hw₁]; field_simp [hu'0.ne']
  have hw0_eq : w₀ = (1 - ((N : ℝ) - 1) * v') / v' := by rw [hw₀]; field_simp [hv'0.ne']
  have hc0 : 1 - ((N : ℝ) - 1) * u' ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hw1_eq; linarith
  have hd0 : 1 - ((N : ℝ) - 1) * v' ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hw0_eq; linarith
  rw [show z₀ = ((N : ℝ) * u' - 1) / (1 - ((N : ℝ) - 1) * u') by
      rw [hz₀, hw1_eq, one_div_div, div_sub_one hc0]; ring,
    show z₁ = ((N : ℝ) * v' - 1) / (1 - ((N : ℝ) - 1) * v') by
      rw [hz₁, hw0_eq, one_div_div, div_sub_one hd0]; ring,
    show u' - 1 / (N : ℝ) = ((N : ℝ) * u' - 1) / (N : ℝ) by field_simp [hNne],
    show v' - 1 / (N : ℝ) = ((N : ℝ) * v' - 1) / (N : ℝ) by field_simp [hNne]]
  field_simp [hNne, ha0, hb0]; ring
private lemma typeIII_succ_or_add_two_of_typeII {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval} (hplay : IsLegalAbsPlay β B
      (playAlice (sysIIStrategy β f hβ0) B)) {n : ℕ}
    (hn : IsSysIITypeII β n (sysIILevelBall hβ0 hβ1 hplay n)) :
    let B_start := sysIILevelBall hβ0 hβ1 hplay; IsSysIITypeIII β (n + 1) (B_start (n + 1)) ∨
      (IsSysIITypeI (n + 1) (B_start (n + 1)) ∧ IsSysIITypeIII β (n + 2) (B_start (n + 2))) := by
  intro B_start; set P := B_start n; set Q := B_start (n + 1)
  have hIntP := isInteriorBall_sysIILevelBall hβ0 hβ1 hplay n
  have hFreeP := not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay n
  have hIntQ := isInteriorBall_sysIILevelBall hβ0 hβ1 hplay (n + 1)
  have hFreeQ1 := not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay (n + 1)
  have hsubPQ := sysIILevelBall_subset_of_le hβ0 hβ1 hplay (Nat.le_succ n)
  have hFreeQ0 : ∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap n z := fun z hz ↦ hFreeP z (hsubPQ hz)
  obtain ⟨_, ⟨v₀, hv₀, _⟩, hdP_lt⟩ := isSysIITypeII_iff.mp hn
  rw [(diam_image_iterate_systemIIMap hIntP hFreeP).1] at hdP_lt
  set N := sysIIRightmostDenom n P; set u := sysIIImageLeft n P; set v := sysIIImageRight n P
  set u' := sysIIImageLeft n Q; set v' := sysIIImageRight n Q
  obtain ⟨hN2, hN_mem, _, _, _⟩ := sysIIRightmostDenom_spec hIntP hFreeP ⟨v₀, hv₀⟩
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hSub := diam_iterate_systemIIMap_subset_bounds hIntP hIntQ.isPosBall hsubPQ hFreeP
  have hba_ge := hSub.2.2.2 hβ0.le (sysII_typeII_step hβ0 hβ1 hplay hn)
  rw [(diam_image_iterate_systemIIMap hIntP hFreeP).1,
    (diam_image_iterate_systemIIMap hIntQ hFreeQ0).1] at hba_ge
  obtain ⟨hu'0, huv', _, _, _, _⟩ := image_coe_iterate_systemIIMap hIntQ hFreeQ0
  have hd_lt_36 := hdP_lt.trans <| (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    (by nlinarith [show β ^ 2 < 1 / 9 by nlinarith, sq_pos_of_pos hNpos] :
      β ^ 2 * (36 * (N : ℝ) ^ 2) < 1 * (4 * (N : ℝ) ^ 2))
  by_cases hv'_lt : v' < 1 / (N : ℝ)
  · left; let a₀ := 1 / (N : ℝ) - v'; let b₀ := 1 / (N : ℝ) - u'
    have hu'_gt_succ : 1 / ((N : ℝ) + 1) < u' := by
      have : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
        field_simp [hNpos.ne']; ring
      have := one_div_lt_one_div_of_lt (by positivity)
        (by nlinarith : (N : ℝ) * ((N : ℝ) + 1) < 36 * (N : ℝ) ^ 2); linarith [hN_mem.2]
    have hk₀_eq : ⌊(v')⁻¹⌋₊ = N := (Nat.floor_eq_iff (inv_nonneg.mpr (hu'0.trans huv').le)).mpr
      ⟨by rw [one_div] at hv'_lt; exact (le_inv_comm₀ (hu'0.trans huv') hNpos).mp hv'_lt.le,
       by rw [inv_lt_comm₀ (hu'0.trans huv') (by positivity), ← one_div]
          exact hu'_gt_succ.trans huv'⟩
    obtain ⟨hw₀_eq, hw₁_eq, _⟩ := diam_succ_eq_div_mul_on_vertexFree_ball hIntQ hFreeQ1
    rw [hk₀_eq] at hw₀_eq hw₁_eq
    exact isSysIITypeIII_of_inv_gap_gt_three hβ0 hβ1 hIntQ hFreeQ1 (by
      rw [mobius_gap_left hNpos hu'0 huv' hv'_lt hw₀_eq hw₁_eq,
        show v' - u' = b₀ - a₀ by dsimp [a₀, b₀]; ring]
      exact reciprocal_gap_gt_three (a₀ := a₀) (b₀ := b₀) hβ0 hβ1 (sub_pos.mpr hv'_lt)
        (by dsimp [a₀, b₀]; linarith) (by dsimp [b₀]; linarith [hSub.1, hN_mem.2]) hdP_lt
        (by dsimp [a₀, b₀]; linarith) hNpos)
  · right; have hu'_gt : 1 / (N : ℝ) < u' := by
      by_contra hle; push Not at hle hv'_lt
      have ⟨z, hz, hv⟩ := (isOrderVertex_succ_iff_on_vertexFree_ball hIntQ hFreeQ0).2.2.mpr
        ⟨N, hN2, hle, hv'_lt⟩; exact hFreeQ1 z hz hv
    let a₀ := u' - 1 / (N : ℝ); let b₀ := v' - 1 / (N : ℝ)
    have hb_le : b₀ ≤ v - u := by dsimp [b₀]; linarith [hSub.2.1, hN_mem.1]
    have hv'_lt_pred : v' < 1 / ((N : ℝ) - 1) := by
      have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      have : 1 / ((N : ℝ) - 1) - 1 / (N : ℝ) = 1 / (((N : ℝ) - 1) * (N : ℝ)) := by
        field_simp [hNpos.ne', hN1_pos.ne']; ring
      have := one_div_lt_one_div_of_lt (mul_pos hN1_pos hNpos)
        (by nlinarith : ((N : ℝ) - 1) * (N : ℝ) < 36 * (N : ℝ) ^ 2); dsimp [b₀] at hb_le; linarith
    have hcast_pred : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_of_lt hN2), Nat.cast_one]
    have hk₀_eq : ⌊(v')⁻¹⌋₊ = N - 1 :=
      (Nat.floor_eq_iff (inv_nonneg.mpr (hu'0.trans huv').le)).mpr
      ⟨by rw [hcast_pred, one_div] at *; exact (le_inv_comm₀ (hu'0.trans huv')
          (by linarith)).mp hv'_lt_pred.le,
       by rw [hcast_pred, sub_add_cancel, inv_lt_comm₀ (hu'0.trans huv') hNpos, ← one_div]
          exact hu'_gt.trans huv'⟩
    obtain ⟨hw₀_eq, hw₁_eq, _⟩ := diam_succ_eq_div_mul_on_vertexFree_ball hIntQ hFreeQ1
    rw [hk₀_eq, hcast_pred] at hw₀_eq hw₁_eq
    obtain ⟨hw₀_pos, hw_lt, hw₁_lt1, _, _, _⟩ := image_coe_iterate_systemIIMap hIntQ hFreeQ1
    set w₀ := sysIIImageLeft (n + 1) Q; set w₁ := sysIIImageRight (n + 1) Q
    have hw₀_gt_half : 1 / 2 < w₀ := by
      have h1 : (N : ℝ) * b₀ < (1 / 2) * (1 / (N : ℝ)) := by
        rw [show (1 / 2 : ℝ) * (1 / (N : ℝ)) = 1 / (2 * (N : ℝ)) by ring]
        rw [lt_div_iff₀ (by positivity)]
        nlinarith only [(lt_div_iff₀ (by positivity : (0 : ℝ) < 36 * (N : ℝ) ^ 2)).mp
          (hb_le.trans_lt hd_lt_36), hN_ge2]
      have h1w : (1 - w₀) * v' = (N : ℝ) * b₀ := by
        rw [hw₀_eq, sub_mul, one_mul, sub_mul, one_div_mul_cancel (hu'0.trans huv').ne']
        dsimp only [b₀]; rw [mul_sub, mul_one_div_cancel hNpos.ne']; ring
      nlinarith only [h1w, h1.trans (mul_lt_mul_of_pos_left (hu'_gt.trans huv') (by norm_num)),
        hu'0.trans huv']
    have hTypeI_n1 : IsSysIITypeI (n + 1) Q := by
      rw [isSysIITypeI_iff]; intro z hz hv
      obtain ⟨k, hk2, hk_mem⟩ :=
        (isOrderVertex_succ_iff_on_vertexFree_ball hIntQ hFreeQ1).2.2.mp ⟨z, hz, hv⟩
      linarith [hk_mem.1, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast hk2 : (2 : ℝ) ≤ k)]
    have hQn2_eq : B_start (n + 2) = Q := sysII_typeI_step hβ0 hβ1 hplay hTypeI_n1
    have hFreeQ2 : ∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap (n + 2) z :=
      hQn2_eq ▸ not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay (n + 2)
    have hk₁_eq : ⌊w₁⁻¹⌋₊ = 1 := (Nat.floor_eq_iff (inv_nonneg.mpr (hw₀_pos.trans hw_lt).le)).mpr
      ⟨by rw [Nat.cast_one, le_inv_comm₀ one_pos (hw₀_pos.trans hw_lt), inv_one]
          exact hw₁_lt1.le,
       by rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num,
            inv_lt_comm₀ (hw₀_pos.trans hw_lt) (by norm_num), ← one_div]
          exact hw₀_gt_half.trans hw_lt⟩
    obtain ⟨hz₀_eq, hz₁_eq, _⟩ := diam_succ_eq_div_mul_on_vertexFree_ball hIntQ hFreeQ2
    rw [hk₁_eq, Nat.cast_one] at hz₀_eq hz₁_eq; refine ⟨hTypeI_n1, ?_⟩; rw [hQn2_eq]
    exact isSysIITypeIII_of_inv_gap_gt_three hβ0 hβ1 hIntQ hFreeQ2 (by
      rw [mobius_gap_right hNpos hu'0 huv' hu'_gt hw₀_eq hw₁_eq hw₀_pos (hw₀_pos.trans hw_lt)
          hz₀_eq hz₁_eq, show v' - u' = b₀ - a₀ by dsimp [a₀, b₀]; ring]
      exact reciprocal_gap_gt_three (a₀ := a₀) (b₀ := b₀) hβ0 hβ1 (sub_pos.mpr hu'_gt)
        (by dsimp [a₀, b₀]; linarith) hb_le hdP_lt (by dsimp [a₀, b₀]; linarith) hNpos)
/-- **Lemma 2 (`lemmanoconsec2`) for System II**: between any two Type-II levels `n < m` lies a
Type-III level `k` (`n < k < m`). -/
theorem sysII_lemmanoconsec2 {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) {n m : ℕ} (hnm : n < m)
    (hn : IsSysIITypeII β n (sysIILevelBall hβ0 hβ1 hplay n))
    (hm : IsSysIITypeII β m (sysIILevelBall hβ0 hβ1 hplay m)) :
    ∃ k : ℕ, n < k ∧ k < m ∧ IsSysIITypeIII β k (sysIILevelBall hβ0 hβ1 hplay k) := by
  let B_start := sysIILevelBall hβ0 hβ1 hplay
  have hnot_II_III (j : ℕ) : IsSysIITypeII β j (B_start j) → ¬ IsSysIITypeIII β j (B_start j) :=
    fun h2 h3 ↦ not_le_of_gt (isSysIITypeII_iff.mp h2).2.2 (isSysIITypeIII_iff.mp h3).2.2
  rcases typeIII_succ_or_add_two_of_typeII hβ0 hβ1 hplay hn with h3_1 | ⟨h1_1, h3_2⟩
  · exact ⟨n + 1, Nat.lt_succ_self n,
      by have : m ≠ n + 1 := fun heq ↦ hnot_II_III m hm (heq ▸ h3_1); omega, h3_1⟩
  · have : m ≠ n + 1 := fun heq ↦
      let ⟨_, ⟨z, ⟨hz, hv⟩, _⟩, _⟩ := isSysIITypeII_iff.mp (heq ▸ hm)
      isSysIITypeI_iff.mp h1_1 z hz hv
    have : m ≠ n + 2 := fun heq ↦ hnot_II_III m hm (heq ▸ h3_2)
    exact ⟨n + 2, by omega, by omega, h3_2⟩
private lemma radius_and_ball_without_typeIII {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) {a d : ℕ}
    (hnoIII : ∀ k, a ≤ k → k < a + d → ¬ IsSysIITypeIII β k (sysIILevelBall hβ0 hβ1 hplay k)) :
    let B_start := sysIILevelBall hβ0 hβ1 hplay
    ((∀ k, a ≤ k → k < a + d → ¬ IsSysIITypeII β k (B_start k)) → B_start (a + d) = B_start a) ∧
      (∀ k₂, a ≤ k₂ → k₂ < a + d → IsSysIITypeII β k₂ (B_start k₂) →
        B_start k₂ = B_start a ∧ B_start (a + d) = B_start (k₂ + 1)) ∧
      β * (B_start a).radius ≤ (B_start (a + d)).radius := by
  intro B_start
  have hpure (s t : ℕ) (h3 : ∀ k, s ≤ k → k < s + t → ¬ IsSysIITypeIII β k (B_start k))
      (h2 : ∀ k, s ≤ k → k < s + t → ¬ IsSysIITypeII β k (B_start k)) :
      B_start (s + t) = B_start s := by
    induction t with | zero => simp | succ j ih =>
      have hIj : IsSysIITypeI (s + j) (B_start (s + j)) := by
        rcases sysII_statement_s1 hβ0 hβ1 hplay (s + j) with hI | hII | hIII
        · exact hI
        · exact absurd hII (h2 (s + j) (by omega) (by omega))
        · exact absurd hIII (h3 (s + j) (by omega) (by omega))
      have hstep : B_start (s + j + 1) = B_start (s + j) := sysII_typeI_step hβ0 hβ1 hplay hIj
      rw [show s + (j + 1) = s + j + 1 by omega, hstep,
        ih (fun k h1 _ ↦ h3 k h1 (by omega)) (fun k h1 _ ↦ h2 k h1 (by omega))]
  have hsplit : ∀ k₂, a ≤ k₂ → k₂ < a + d → IsSysIITypeII β k₂ (B_start k₂) →
      B_start k₂ = B_start a ∧ B_start (a + d) = B_start (k₂ + 1) := by
    intro k₂ _ _ hk₂_II
    have hnoII_other : ∀ k, a ≤ k → k < a + d → k ≠ k₂ → ¬ IsSysIITypeII β k (B_start k) :=
      fun k _ _ hne hk_II ↦ match lt_or_gt_of_ne hne with
      | Or.inl hlt => let ⟨k₃, _, _, h3⟩ := sysII_lemmanoconsec2 hβ0 hβ1 hplay hlt hk_II hk₂_II
          hnoIII k₃ (by omega) (by omega) h3
      | Or.inr hgt => let ⟨k₃, _, _, h3⟩ := sysII_lemmanoconsec2 hβ0 hβ1 hplay hgt hk₂_II hk_II
          hnoIII k₃ (by omega) (by omega) h3
    exact ⟨(show a + (k₂ - a) = k₂ by omega) ▸ hpure a (k₂ - a)
        (fun k h1 _ ↦ hnoIII k h1 (by omega)) (fun k h1 _ ↦ hnoII_other k h1 (by omega) (by omega)),
      (show k₂ + 1 + (a + d - (k₂ + 1)) = a + d by omega) ▸ hpure (k₂ + 1)
        (a + d - (k₂ + 1)) (fun k _ _ ↦ hnoIII k (by omega) (by omega))
        (fun k _ _ ↦ hnoII_other k (by omega) (by omega) (by omega))⟩
  refine ⟨hpure a d hnoIII, hsplit, ?_⟩
  by_cases hexII : ∃ k, a ≤ k ∧ k < a + d ∧ IsSysIITypeII β k (B_start k)
  · obtain ⟨k₂, hk₂_a, hk₂_ad, hk₂_II⟩ := hexII
    obtain ⟨hleft, hright⟩ := hsplit k₂ hk₂_a hk₂_ad hk₂_II
    rw [hright, ← hleft]; exact sysII_typeII_step hβ0 hβ1 hplay hk₂_II
  · push Not at hexII; rw [hpure a d hnoIII hexII]
    have hr := (isInteriorBall_sysIILevelBall hβ0 hβ1 hplay a).isPosBall.radius_pos; nlinarith
/-- **Statement 2 (`ih.2`) for System II**: `pSys.rho` or `β * pSys.rho` lower bound on
`Metric.diam (systemIIMap^[m] '' (B_start m).toSet)`. -/
theorem sysII_statement_ih2 {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) (m : ℕ) :
    let pSys := sysIIPlayConstants hβ0 hplay; let B_start := sysIILevelBall hβ0 hβ1 hplay
    (¬ (∃ k₂ < m, IsSysIITypeII β k₂ (B_start k₂) ∧
        ∀ k₃, k₂ < k₃ → k₃ < m → ¬ IsSysIITypeIII β k₃ (B_start k₃)) →
      pSys.rho ≤ Metric.diam (systemIIMap^[m] '' (B_start m).toSet)) ∧
    β * pSys.rho ≤ Metric.diam (systemIIMap^[m] '' (B_start m).toSet) := by classical
  intro pSys B_start
  have hanchor : ∃ a ≤ m, pSys.rho ≤ Metric.diam (systemIIMap^[a] '' (B_start a).toSet) ∧
      (∀ k, a ≤ k → k < m → ¬ IsSysIITypeIII β k (B_start k)) := by
    let S3 := (Finset.range m).filter (fun k ↦ IsSysIITypeIII β k (B_start k))
    by_cases hS3 : S3.Nonempty
    · have hj₀ := Finset.max'_mem S3 hS3
      refine ⟨S3.max' hS3 + 1, Finset.mem_range.mp (Finset.mem_filter.mp hj₀).1,
        (sysII_typeIII_step hβ0 hβ1 hplay (Finset.mem_filter.mp hj₀).2).1, fun k _ hk2 h3 ↦
        absurd (Finset.le_max' S3 k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2, h3⟩))
          (by omega)⟩
    · refine ⟨0, Nat.zero_le m, ?_, fun k _ hk h3 ↦
          hS3 ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, h3⟩⟩⟩
      rw [Function.iterate_zero, Set.image_id,
        (isInteriorBall_sysIILevelBall hβ0 hβ1 hplay 0).diam_toSet, sysIILevelBall_zero]
      exact pSys.rho_le_d0
  obtain ⟨a, ha_le, ha_rho, hno3⟩ := hanchor
  have hrb := radius_and_ball_without_typeIII hβ0 hβ1 hplay (a := a) (d := m - a)
    (fun k h1 _ ↦ hno3 k h1 (by omega))
  have hInt_m := isInteriorBall_sysIILevelBall hβ0 hβ1 hplay m
  have hexp_m : Metric.diam (systemIIMap^[a] '' (B_start m).toSet) ≤
      Metric.diam (systemIIMap^[m] '' (B_start m).toSet) := by
    have h := (diam_iterate_systemIIMap_add_ge (m := a) (d := m - a) hInt_m fun z hz ↦ by
      rw [Nat.add_sub_of_le ha_le]; exact not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay m z hz).1
    rwa [Nat.add_sub_of_le ha_le] at h
  refine ⟨fun hnotII ↦ by
    have hbeq : B_start m = B_start a := (Nat.add_sub_of_le ha_le) ▸ hrb.1 fun k h1 h2 hkII ↦
      hnotII ⟨k, by omega, hkII, fun k₃ hk₃_1 hk₃_2 ↦ hno3 k₃ (by omega) hk₃_2⟩
    exact ha_rho.trans ((by rw [hbeq] : Metric.diam (systemIIMap^[a] '' (B_start a).toSet) =
      Metric.diam (systemIIMap^[a] '' (B_start m).toSet)) ▸ hexp_m), ?_⟩
  by_cases hexII : ∃ k, a ≤ k ∧ k < m ∧ IsSysIITypeII β k (B_start k)
  · obtain ⟨k₂, hk₂_a, hk₂_m, hk₂_II⟩ := hexII
    obtain ⟨hk₂_eq, hm_eq⟩ := (Nat.add_sub_of_le ha_le) ▸ hrb.2.1 k₂ hk₂_a (by omega) hk₂_II
    have hInt_k2 := isInteriorBall_sysIILevelBall hβ0 hβ1 hplay k₂
    have hFree_k2 := not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay k₂
    have hstep_II := diam_succ_ge_beta_mul_of_typeII hβ0 hβ1 hInt_k2
      (isInteriorBall_sysIILevelBall hβ0 hβ1 hplay (k₂ + 1)).isPosBall
      (sysIILevelBall_subset_of_le hβ0 hβ1 hplay (Nat.le_succ k₂))
      (sysII_typeII_step hβ0 hβ1 hplay hk₂_II) hk₂_II
      (not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay (k₂ + 1))
    have hexp_a_k2 : Metric.diam (systemIIMap^[a] '' (B_start a).toSet) ≤
        Metric.diam (systemIIMap^[k₂] '' (B_start k₂).toSet) := by
      have h := (diam_iterate_systemIIMap_add_ge (m := a) (d := k₂ - a) hInt_k2 fun z hz ↦ by
        rw [Nat.add_sub_of_le hk₂_a]; exact hFree_k2 z hz).1
      rw [Nat.add_sub_of_le hk₂_a] at h
      exact (congrArg (fun S : ClosedBall UnitInterval ↦
        Metric.diam (systemIIMap^[a] '' S.toSet)) hk₂_eq.symm).trans_le h
    have hexp_k2_m : Metric.diam (systemIIMap^[k₂ + 1] '' (B_start (k₂ + 1)).toSet) ≤
        Metric.diam (systemIIMap^[m] '' (B_start m).toSet) := by
      have h := (diam_iterate_systemIIMap_add_ge (m := k₂ + 1) (d := m - (k₂ + 1)) hInt_m
        fun z hz ↦ by rw [Nat.add_sub_of_le (by omega : k₂ + 1 ≤ m)]
                      exact not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay m z hz).1
      rw [Nat.add_sub_of_le (by omega : k₂ + 1 ≤ m)] at h
      exact (congrArg (fun S : ClosedBall UnitInterval ↦
        Metric.diam (systemIIMap^[k₂ + 1] '' S.toSet)) hm_eq.symm).trans_le h
    exact ((mul_le_mul_of_nonneg_left (ha_rho.trans hexp_a_k2) hβ0.le).trans hstep_II).trans
      hexp_k2_m
  · push Not at hexII
    have hbeq : B_start m = B_start a := (Nat.add_sub_of_le ha_le) ▸ hrb.1 fun k h1 _ hkII ↦
      hexII k h1 (by omega) hkII
    have hrho_m : pSys.rho ≤ Metric.diam (systemIIMap^[m] '' (B_start m).toSet) :=
      ha_rho.trans ((by rw [hbeq] : Metric.diam (systemIIMap^[a] '' (B_start a).toSet) =
        Metric.diam (systemIIMap^[a] '' (B_start m).toSet)) ▸ hexp_m)
    exact (mul_le_of_le_one_left pSys.rho_pos.le (by linarith)).trans hrho_m
private lemma expansion_contradiction_at_window {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval} (hplay : IsLegalAbsPlay β B
      (playAlice (sysIIStrategy β f hβ0) B)) {m₀ : ℕ}
    (hge : (β / 4) * (sysIIPlayConstants hβ0 hplay).rho ≤ Metric.diam (systemIIMap^[m₀] ''
      (sysIILevelBall hβ0 hβ1 hplay
        (m₀ + (2 ^ (sysIIPlayConstants hβ0 hplay).expK - 1))).toSet)) : False := by
  let pSys := sysIIPlayConstants hβ0 hplay; let d := 2 ^ pSys.expK - 1
  have hInt := isInteriorBall_sysIILevelBall hβ0 hβ1 hplay (m₀ + d)
  have hFree := not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay (m₀ + d)
  obtain ⟨_, _, hv1, _, _, _⟩ := image_coe_iterate_systemIIMap hInt hFree
  obtain ⟨hd_eq, _, _⟩ := diam_image_iterate_systemIIMap hInt hFree
  have hpsi_pos : 0 < (1 / sysIIPsi) * sysIIPsi ^ d :=
    mul_pos (div_pos one_pos sysIIPsi_pos) (pow_pos sysIIPsi_pos d)
  have hgt4 := pSys.expand_bound
  have hgt1 : 1 < Metric.diam (systemIIMap^[m₀ + d] ''
      (sysIILevelBall hβ0 hβ1 hplay (m₀ + d)).toSet) := (by linarith :
      (1 : ℝ) < ((1 / sysIIPsi) * sysIIPsi ^ d) * ((β / 4) * pSys.rho)).trans_le <|
    (mul_le_mul_of_nonneg_left hge hpsi_pos.le).trans
      (diam_iterate_systemIIMap_add_ge hInt hFree).2
  rw [hd_eq] at hgt1; linarith
private lemma exists_typeIII_of_diam_ge_rho {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval} (hplay : IsLegalAbsPlay β B
      (playAlice (sysIIStrategy β f hβ0) B)) {m₀ : ℕ} (hrho : (sysIIPlayConstants hβ0 hplay).rho ≤
      Metric.diam (systemIIMap^[m₀] '' (sysIILevelBall hβ0 hβ1 hplay m₀).toSet)) :
    ∃ k : ℕ, m₀ ≤ k ∧ k < m₀ + (2 ^ (sysIIPlayConstants hβ0 hplay).expK - 1) ∧
      IsSysIITypeIII β k (sysIILevelBall hβ0 hβ1 hplay k) := by
  let pSys := sysIIPlayConstants hβ0 hplay; let d := 2 ^ pSys.expK - 1
  by_contra hnoIII; push Not at hnoIII; exact expansion_contradiction_at_window hβ0 hβ1 hplay
    ((mul_le_mul_of_nonneg_left hrho (by positivity)).trans
      ((diam_iterate_systemIIMap_subset_bounds (isInteriorBall_sysIILevelBall hβ0 hβ1 hplay m₀)
        (isInteriorBall_sysIILevelBall hβ0 hβ1 hplay (m₀ + d)).isPosBall
        (sysIILevelBall_subset_of_le hβ0 hβ1 hplay (Nat.le_add_right m₀ d))
        (not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay m₀)).2.2.2 hβ0.le
        (radius_and_ball_without_typeIII hβ0 hβ1 hplay (a := m₀) (d := d) hnoIII).2.2))
/-- Windowed Type-III existence: `[m, m + 2 ^ pSys.expK)` always contains a Type-III level. -/
theorem sysII_statement_ih3_window {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ k < m + 2 ^ (sysIIPlayConstants hβ0 hplay).expK ∧
      IsSysIITypeIII β k (sysIILevelBall hβ0 hβ1 hplay k) := by classical
  let pSys := sysIIPlayConstants hβ0 hplay; let B_start := sysIILevelBall hβ0 hβ1 hplay
  have h2pos : 1 ≤ 2 ^ pSys.expK := Nat.one_le_two_pow
  by_cases hII_prev : ∃ k₂ < m, IsSysIITypeII β k₂ (B_start k₂) ∧
      ∀ k₃, k₂ < k₃ → k₃ < m → ¬ IsSysIITypeIII β k₃ (B_start k₃)
  · obtain ⟨k₂, _, hk₂_II, hk₂_no3⟩ := hII_prev; let d := 2 ^ pSys.expK - 1
    by_contra hnoIII; push Not at hnoIII
    have hno3_d : ∀ k, m ≤ k → k < m + d → ¬ IsSysIITypeIII β k (B_start k) := fun k h1 h2 ↦
      hnoIII k h1 (by dsimp only [d] at h2; change k < m + 2 ^ pSys.expK; omega)
    have hno2_d : ∀ k, m ≤ k → k < m + d → ¬ IsSysIITypeII β k (B_start k) := fun k _ _ hk_II ↦
      let ⟨k₃, hk₃_1, _, hk₃_III⟩ := sysII_lemmanoconsec2 hβ0 hβ1 hplay (by omega) hk₂_II hk_II
      if hlt_m : k₃ < m then hk₂_no3 k₃ hk₃_1 hlt_m hk₃_III
      else hno3_d k₃ (by omega) (by omega) hk₃_III
    have hqtr : (β / 4) * pSys.rho ≤ β * pSys.rho := by
      rw [show (β / 4) * pSys.rho = (1 / 4) * (β * pSys.rho) by ring]
      linarith [mul_pos hβ0 pSys.rho_pos]
    exact expansion_contradiction_at_window hβ0 hβ1 hplay
      (((radius_and_ball_without_typeIII hβ0 hβ1 hplay (a := m) (d := d) hno3_d).1 hno2_d).symm ▸
        hqtr.trans (sysII_statement_ih2 hβ0 hβ1 hplay m).2)
  · obtain ⟨k, hk1, hk2, hk3⟩ := exists_typeIII_of_diam_ge_rho hβ0 hβ1 hplay
      ((sysII_statement_ih2 hβ0 hβ1 hplay m).1 hII_prev); exact ⟨k, hk1, by omega, hk3⟩
/-- **Statement 3 (`ih.3`) for System II**: bounded Type-III gaps along `sysIILevelBall`. -/
theorem sysII_statement_ih3 {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) :
    let pSys := sysIIPlayConstants hβ0 hplay; let B_start := sysIILevelBall hβ0 hβ1 hplay
    (∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k < m + 2 ^ pSys.expK ∧ IsSysIITypeIII β k (B_start k)) ∧
    (∀ n m : ℕ, IsSysIITypeIII β n (B_start n) → IsSysIITypeIII β m (B_start m) →
      2 ^ pSys.expK ≤ m - n → ∃ k : ℕ, n < k ∧ k < m ∧ IsSysIITypeIII β k (B_start k)) := by
  intro pSys B_start; refine ⟨sysII_statement_ih3_window hβ0 hβ1 hplay, fun n m hn _ hgap ↦ ?_⟩
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_typeIII_of_diam_ge_rho hβ0 hβ1 hplay
    (sysII_typeIII_step hβ0 hβ1 hplay hn).1; change k < n + 1 + (2 ^ pSys.expK - 1) at hk2
  have : 1 ≤ 2 ^ pSys.expK := Nat.one_le_two_pow; exact ⟨k, by omega, by omega, hk3⟩
/-- Combined inductive invariant (**Lemma 1**, `indlemma`) for System II. -/
theorem sysII_indlemma {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) :
    let pSys := sysIIPlayConstants hβ0 hplay; let B_start := sysIILevelBall hβ0 hβ1 hplay
    (∀ m : ℕ, IsSysIITypeI m (B_start m) ∨ IsSysIITypeII β m (B_start m) ∨
      IsSysIITypeIII β m (B_start m)) ∧
    (∀ m : ℕ, (¬ (∃ k₂ < m, IsSysIITypeII β k₂ (B_start k₂) ∧
          ∀ k₃, k₂ < k₃ → k₃ < m → ¬ IsSysIITypeIII β k₃ (B_start k₃)) →
        pSys.rho ≤ Metric.diam (systemIIMap^[m] '' (B_start m).toSet)) ∧
      β * pSys.rho ≤ Metric.diam (systemIIMap^[m] '' (B_start m).toSet)) ∧
    (∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k < m + 2 ^ pSys.expK ∧ IsSysIITypeIII β k (B_start k)) ∧
    (∀ n m : ℕ, IsSysIITypeIII β n (B_start n) → IsSysIITypeIII β m (B_start m) →
      2 ^ pSys.expK ≤ m - n → ∃ k : ℕ, n < k ∧ k < m ∧ IsSysIITypeIII β k (B_start k)) :=
  let h3 := sysII_statement_ih3 hβ0 hβ1 hplay
  ⟨sysII_statement_s1 hβ0 hβ1 hplay, sysII_statement_ih2 hβ0 hβ1 hplay, h3.1, h3.2⟩
private lemma imageLeft_gt_diam_of_not_typeIII {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 3)
    {r : ℕ} {P : ClosedBall UnitInterval} (hP : IsInteriorBall P)
    (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap r z) (hno3 : ¬ IsSysIITypeIII β r P) :
    sysIIImageRight r P - sysIIImageLeft r P < sysIIImageLeft r P := by
  obtain ⟨hu, huv, hv1, _, _, _⟩ := image_coe_iterate_systemIIMap hP hfree
  obtain ⟨hd_r, _, _⟩ := diam_image_iterate_systemIIMap hP hfree
  rcases sysII_trichotomy hβ0 hβ1 hP hfree with hI | hII | hIII
  · obtain ⟨hk1, _, _, _⟩ := gaussMap_on_reciprocalFree_Icc hu huv hv1 fun j hj2 hm ↦
      let ⟨z, hz, hv⟩ := (isOrderVertex_succ_iff_on_vertexFree_ball hP hfree).2.2.mpr ⟨j, hj2, hm⟩
      isSysIITypeI_iff.mp hI z hz hv
    set k₀ := ⌊(sysIIImageRight r P)⁻¹⌋₊; have hk_ge1 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk1
    have hdiff : 1 / (k₀ : ℝ) - 1 / ((k₀ : ℝ) + 1) = 1 / ((k₀ : ℝ) * (k₀ + 1)) := by
      field_simp [(by linarith : (0 : ℝ) < k₀).ne']; ring
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k₀ : ℝ) + 1)
      (by nlinarith : (k₀ : ℝ) + 1 ≤ k₀ * (k₀ + 1))]
  · obtain ⟨_, ⟨z₀, hz₀, _⟩, hd_lt⟩ := isSysIITypeII_iff.mp hII; rw [hd_r] at hd_lt
    obtain ⟨hNr2, hNr_mem, _, _, _⟩ := sysIIRightmostDenom_spec hP hfree ⟨z₀, hz₀⟩
    set Nr := sysIIRightmostDenom r P; have hNr_ge2 : (2 : ℝ) ≤ Nr := by exact_mod_cast hNr2
    have hlt_2Nr : β ^ 2 / (4 * (Nr : ℝ) ^ 2) < 1 / (2 * (Nr : ℝ)) :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith [show β ^ 2 < 1 / 9 by nlinarith])
    have hid : 1 / (Nr : ℝ) - 1 / (2 * (Nr : ℝ)) = 1 / (2 * (Nr : ℝ)) := by
      field_simp [(by linarith : (Nr : ℝ) ≠ 0)]; ring
    linarith [hNr_mem.1, hNr_mem.2]
  · exact absurd hIII hno3
private lemma sysII_exit_cf_lower_bound {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval} (hplay : IsLegalAbsPlay β B
      (playAlice (sysIIStrategy β f hβ0) B)) {m k : ℕ}
    (hmk : m ≤ k) (hk_lt : k < m + 2 ^ (sysIIPlayConstants hβ0 hplay).expK)
    (hk_III : IsSysIITypeIII β k (sysIILevelBall hβ0 hβ1 hplay k))
    (hno3 : ∀ r, m ≤ r → r < k → ¬ IsSysIITypeIII β r (sysIILevelBall hβ0 hβ1 hplay r)) :
    let pSys := sysIIPlayConstants hβ0 hplay; let B_start := sysIILevelBall hβ0 hβ1 hplay
    let M : ℝ := 4 / (β * pSys.rho) + 1
    let c₀ : ℝ := (β ^ (pSys.expK + 8) * pSys.rho ^ 2) / 1048576; ∀ x ∈ (B_start (k + 1)).toSet,
      c₀ / (M ^ (2 ^ pSys.expK)) ^ 2 ≤ dist (systemIIMap^[m] x) (f m (B_start m).center) := by
  intro pSys B_start M c₀ x hx; have hsep := (sysII_typeIII_step hβ0 hβ1 hplay hk_III).2 m
    (Finset.mem_Icc.mpr ⟨by have h1 : k < m + 2 ^ pSys.expK := hk_lt; omega, hmk⟩)
  set N := sysIIRightmostDenom k (B_start k)
  have hInt_k := isInteriorBall_sysIILevelBall hβ0 hβ1 hplay k
  have hFree_k := not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay k
  obtain ⟨hN2, _, _, _, _⟩ := sysIIRightmostDenom_spec hInt_k hFree_k
    (isSysIITypeIII_iff.mp hk_III).2.1
  obtain ⟨hu_k, _, _, _, _, _⟩ := image_coe_iterate_systemIIMap hInt_k hFree_k
  obtain ⟨hd_k, _, _⟩ := diam_image_iterate_systemIIMap hInt_k hFree_k
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide) hN2)
  have hN_ub : (N : ℝ) < 8 / (β * pSys.rho) := by
    have hih2_k := (sysII_statement_ih2 hβ0 hβ1 hplay k).2; rw [hd_k] at hih2_k
    rw [lt_div_iff₀ (mul_pos hβ0 pSys.rho_pos)]
    linarith [(lt_div_iff₀' hNpos).mp (by linarith : β * pSys.rho < 2 / (N : ℝ))]
  have hc₀_le : c₀ ≤ (β ^ (pSys.expK + 6) / 16384) / (N : ℝ) ^ 2 :=
    (le_div_iff₀ (pow_pos hNpos 2)).mpr <| (mul_le_mul_of_nonneg_left (pow_lt_pow_left₀ hN_ub
      hNpos.le (by decide)).le (by dsimp [c₀]; positivity [pSys.rho_pos])).trans_eq (by
        dsimp [c₀]; rw [show pSys.expK + 8 = (pSys.expK + 6) + 2 by omega, pow_add]
        field_simp [hβ0.ne', pSys.rho_pos.ne']; ring)
  set ax := GenContFract.cfDigit (x : ℝ); have hInt_k1 := isInteriorBall_sysIILevelBall hβ0 hβ1
    hplay (k + 1); have hFree_k1 := not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay (k + 1)
  have hx_Ioo := hInt_k1.coe_mem_Ioo hx
  have hax_pos (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) : 1 ≤ ax j := by
    dsimp only [ax]; rw [cfDigit_eq_of_mem_vertexFree_ball hInt_k1 hFree_k1 hx hj1 hjk]
    exact (subset_openCylinder_of_vertexFree_ball hInt_k1 hFree_k1).1 j hj1 hjk
  have hM_ge1 : (1 : ℝ) ≤ M := by
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) (mul_pos hβ0 pSys.rho_pos)]
  have hdig_ub (r : ℕ) (hmr : m ≤ r) (hrk : r < k) : (ax (r + 1) : ℝ) ≤ 4 / (β * pSys.rho) := by
    have hInt_r := isInteriorBall_sysIILevelBall hβ0 hβ1 hplay r
    have hFree_r := not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay r
    have hih2_r := (sysII_statement_ih2 hβ0 hβ1 hplay r).2
    rw [(diam_image_iterate_systemIIMap hInt_r hFree_r).1] at hih2_r
    have hu_gt := imageLeft_gt_diam_of_not_typeIII hβ0 hβ1 hInt_r hFree_r (hno3 r hmr hrk)
    have hy_mem : GenContFract.gaussMap^[r] (x : ℝ) ∈
        Set.Icc (sysIIImageLeft r (B_start r)) (sysIIImageRight r (B_start r)) := by
      rw [← coe_iterate_systemIIMap, ← (image_coe_iterate_systemIIMap hInt_r hFree_r).2.2.2.2.2]
      exact ⟨_, ⟨x, sysIILevelBall_subset_of_le hβ0 hβ1 hplay (by omega : r ≤ k + 1) hx, rfl⟩,
        rfl⟩
    have hgd_le : (ax (r + 1) : ℝ) ≤ (GenContFract.gaussMap^[r] (x : ℝ))⁻¹ := by
      rw [GenContFract.cfDigit_succ_cast_real ⟨hx_Ioo.1.le, hx_Ioo.2⟩ r]
      linarith [GenContFract.gaussDigit_add_gaussMap (GenContFract.gaussMap^[r] (x : ℝ)),
        GenContFract.gaussMap_nonneg (GenContFract.gaussMap^[r] (x : ℝ))]
    have hqtr : (β / 4) * pSys.rho ≤ β * pSys.rho := by
      rw [show (β / 4) * pSys.rho = (1 / 4) * (β * pSys.rho) by ring]
      linarith [mul_pos hβ0 pSys.rho_pos]
    rw [show (4 : ℝ) / (β * pSys.rho) = ((β / 4) * pSys.rho)⁻¹ by field_simp]
    exact hgd_le.trans (inv_anti₀ (mul_pos (by positivity) pSys.rho_pos) (by linarith [hy_mem.1]))
  have hden_growth : ∀ s ≤ k - m, (GenContFract.cfDenSeq ax (m + s) : ℝ) ≤
      M ^ s * (GenContFract.cfDenSeq ax m : ℝ) := fun s ↦ by
    induction s with | zero => intro _; simp | succ j ih =>
      intro hle; have hrec : (GenContFract.cfDenSeq ax (m + j + 1) : ℝ) = (ax (m + j + 1) : ℝ) *
          GenContFract.cfDenSeq ax (m + j) + GenContFract.cfDenPrev ax (m + j) := by
        exact_mod_cast GenContFract.cfDenSeq_succ_eq_mul_add_prev ax (m + j)
      have hprev : (GenContFract.cfDenPrev ax (m + j) : ℝ) ≤
          GenContFract.cfDenSeq ax (m + j) := by
        exact_mod_cast GenContFract.cfDenPrev_le_cfDenSeq fun i h1 _ ↦ hax_pos i h1 (by omega)
      have hdig := hdig_ub (m + j) (Nat.le_add_right m j) (by omega)
      have hstep_q : (GenContFract.cfDenSeq ax (m + j + 1) : ℝ) ≤
          M * (GenContFract.cfDenSeq ax (m + j) : ℝ) := by
        dsimp [M]; nlinarith [Nat.cast_nonneg (α := ℝ) (GenContFract.cfDenSeq ax (m + j))]
      rw [show m + (j + 1) = m + j + 1 by omega, pow_succ']
      exact hstep_q.trans <| (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans_eq
        (by ring)
  have h1 : 1 / M ^ (2 ^ pSys.expK) ≤
      (GenContFract.cfDenSeq ax m : ℝ) / (GenContFract.cfDenSeq ax k : ℝ) :=
    (div_le_div_iff₀ (pow_pos (by linarith) _) (Nat.cast_pos.mpr
      (GenContFract.cfDenSeq_pos fun i h1 _ ↦ hax_pos i h1 (by omega)))).mpr <|
      (by have hkm : k - m ≤ 2 ^ pSys.expK :=
            Nat.sub_le_of_le_add ((Nat.add_comm _ m).symm ▸ hk_lt.le)
          simpa [Nat.add_sub_of_le hmk, mul_comm] using (hden_growth (k - m) le_rfl).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_ge1 hkm) (Nat.cast_nonneg _)))
  have hratio_ge := (one_div_pow (M ^ (2 ^ pSys.expK)) 2) ▸ pow_le_pow_left₀ (by positivity) h1 2
  exact (by ring : c₀ / (M ^ (2 ^ pSys.expK)) ^ 2 = c₀ * (1 / (M ^ (2 ^ pSys.expK)) ^ 2)).le.trans
    ((mul_le_mul hc₀_le hratio_ge (by positivity) (by positivity)).trans (hsep x hx))
/-- **Proposition 5 (`Iresultprop`) for System II**: uniform target separation `δ > 0` on
Type-III exit balls and `⋂ t, (B t).toSet`, with `(B_start m).radius → 0` and
`(B_start m).center → x`. -/
theorem sysII_resultprop {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) :
    let pSys := sysIIPlayConstants hβ0 hplay; let B_start := sysIILevelBall hβ0 hβ1 hplay
    ∃ δ : ℝ, 0 < δ ∧
      (∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k < m + 2 ^ pSys.expK ∧ IsSysIITypeIII β k (B_start k) ∧
        ∀ x ∈ (B_start (k + 1)).toSet,
          δ ≤ dist (systemIIMap^[m] x) (f m (B_start m).center)) ∧
      (∀ x ∈ ⋂ t : ℕ, (B t).toSet, ∀ m : ℕ,
        δ ≤ dist (systemIIMap^[m] x) (f m (B_start m).center)) ∧
      Filter.Tendsto (fun m ↦ (B_start m).radius) atTop (𝓝 0) ∧
      (∀ x ∈ ⋂ t : ℕ, (B t).toSet, Filter.Tendsto (fun m ↦ (B_start m).center) atTop (𝓝 x)) := by
  classical
  intro pSys B_start; let M : ℝ := 4 / (β * pSys.rho) + 1
  let c₀ : ℝ := (β ^ (pSys.expK + 8) * pSys.rho ^ 2) / 1048576
  let δ : ℝ := c₀ / (M ^ (2 ^ pSys.expK)) ^ 2
  have hexit (m : ℕ) : ∃ k : ℕ, m ≤ k ∧ k < m + 2 ^ pSys.expK ∧ IsSysIITypeIII β k (B_start k) ∧
      ∀ x ∈ (B_start (k + 1)).toSet, δ ≤ dist (systemIIMap^[m] x) (f m (B_start m).center) := by
    have hex_d : ∃ d : ℕ, d < 2 ^ pSys.expK ∧ IsSysIITypeIII β (m + d) (B_start (m + d)) := by
      obtain ⟨k, hmk, hkm, hk3⟩ := sysII_statement_ih3_window hβ0 hβ1 hplay m
      have hkm' : k < m + 2 ^ (sysIIPlayConstants hβ0 hplay).expK := hkm
      exact ⟨k - m, by change k - m < 2 ^ (sysIIPlayConstants hβ0 hplay).expK; omega,
        by rwa [Nat.add_sub_of_le hmk]⟩
    let d₀ := Nat.find hex_d; obtain ⟨hd₀_lt, hk_III⟩ := Nat.find_spec hex_d
    have : d₀ < 2 ^ (sysIIPlayConstants hβ0 hplay).expK := hd₀_lt
    refine ⟨m + d₀, Nat.le_add_right m d₀, by omega, hk_III,
      sysII_exit_cf_lower_bound hβ0 hβ1 hplay (Nat.le_add_right m d₀) (by omega) hk_III
        fun r hmr hrk _ ↦ Nat.find_min hex_d (show r - m < d₀ by omega)
          ⟨by omega, by rwa [Nat.add_sub_of_le hmr]⟩⟩
  have hrad_tendsto : Filter.Tendsto (fun m ↦ (B_start m).radius) atTop (𝓝 0) := by
    refine squeeze_zero
      (fun m ↦ (isInteriorBall_sysIILevelBall hβ0 hβ1 hplay m).isPosBall.radius_nonneg)
      (fun m ↦ ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg zero_le_one sysIIPsi_pos.le)
        ((div_lt_one sysIIPsi_pos).mpr (by linarith [two_lt_sysIIPsi]))).const_mul (sysIIPsi / 2))
    have hInt_m := isInteriorBall_sysIILevelBall hβ0 hβ1 hplay m
    have hFree_m := not_isOrderVertex_sysIILevelBall hβ0 hβ1 hplay m
    obtain ⟨_, _, hv1, _, _, _⟩ := image_coe_iterate_systemIIMap hInt_m hFree_m
    obtain ⟨_, hlo_m, _⟩ := diam_image_iterate_systemIIMap hInt_m hFree_m
    have hprod_le1 : ((1 / sysIIPsi) * sysIIPsi ^ m) * (2 * (B_start m).radius) ≤ 1 :=
      ((mul_le_mul_of_nonneg_right (sysIIPsi_pow_le_cfDenSeq_sq
        (subset_openCylinder_of_vertexFree_ball hInt_m hFree_m).1)
        (by linarith [hInt_m.isPosBall.radius_nonneg])).trans hlo_m).trans (by linarith)
    rw [show ((1 / sysIIPsi) * sysIIPsi ^ m) * (2 * (B_start m).radius) = (B_start m).radius /
        ((sysIIPsi / 2) * (sysIIPsi ^ m)⁻¹) by
      field_simp [sysIIPsi_pos.ne', (pow_pos sysIIPsi_pos m).ne'], div_le_one (mul_pos
        (by linarith [sysIIPsi_pos]) (inv_pos.mpr (pow_pos sysIIPsi_pos m)))] at hprod_le1
    simpa [one_div, inv_pow] using hprod_le1
  have hδ_pos : 0 < δ := by
    have : 0 < M := by dsimp [M]; positivity [pSys.rho_pos]
    dsimp [δ, c₀]; positivity [pSys.rho_pos]
  refine ⟨δ, hδ_pos, hexit, fun x hx m ↦ (hexit m).choose_spec.2.2.2 x (Set.mem_iInter.mp hx
    (sysIILevelRound hβ0 hβ1 hplay _)), hrad_tendsto, fun x hx ↦
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ by
      rw [dist_comm]; exact ClosedBall.mem_toSet_iff.mp
        (Set.mem_iInter.mp hx (sysIILevelRound hβ0 hβ1 hplay m))) hrad_tendsto⟩
end Papers.arxiv_2512_04236
