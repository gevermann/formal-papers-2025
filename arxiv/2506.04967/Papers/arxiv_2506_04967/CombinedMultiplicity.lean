module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudianor O. Alves, Rui Ding, Chao Ji,
   "Existence and multiplicity of normalized solutions for the generalized
   Kadomtsev-Petviashvili equation in $\mathbb{R}^2$", arXiv:2506.04967,
   https://arxiv.org/abs/2506.04967. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04967.CombinedLocal
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.ProfileSplitting
import PaperLib.Analysis.Variational.SphereMinimax

/-!
# Mountain-Pass Multiplicity for Combined Nonlinearities (`arXiv:2506.04967v1`, Section 5)

Formalizes **Lemma 5.9**, the second part of **Theorem 1.4**, and the complete
statement of **Theorem 1.4** (`\label{Th3}`, lines 309--312 & 1371--1422) of Alves, Ding, and Ji
(`arXiv:2506.04967v1`) under standard Lean axioms for
`f(t) = μ * |t| ^ (q - 2) * t + |t| ^ (p - 2) * t` with `0 < μ` and `2 < q < 10 / 3 < p < 6`:

* Auxiliary scaled functional `tildeCombinedEnergy`, mountain-pass target `combinedMPTarget`,
  path family `combinedMPPaths`, and minimax level `combinedMPLevel`.
* **Lemma 5.9** (`\label{Mp}`, `\eqref{Eq5-3}`): `combinedMPPaths_nonempty`,
  `combinedMPLevel_pos_and_sep`, `exists_pos_le_combinedMPLevel_sep`, and `combinedMPLevel_pos`.
* Mountain-pass Palais--Smale--Pohozaev sequence, boundedness, negative multiplier separation, and
  profile extraction: `augSphereMountainPassLevelTo_eq_combinedMPLevel`,
  `exists_mp_ps_seq_combined`, `combined_mp_ps_seq_bdd_and_neg_multiplier`, and
  `exists_second_solution_le_combined`.
* **Theorem 1.4**: `exists_second_solution_seq_combined`,
  `exists_normalized_solutions_combined`, and `combined_nonvacuity_witness`.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_04967

open Filter MeasureTheory Metric Set PlanarKP TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Auxiliary scaled functional and mountain-pass path family -/

/-- Auxiliary scaling-augmented functional `\tilde{J}_μ(u, t) = J_μ(\mathcal{H}(u, t))` on
`PlanarKPEnergy × ℝ`. -/
def tildeCombinedEnergy (μ q p : ℝ) (x : PlanarKPEnergy × ℝ) : ℝ :=
  combinedEnergy μ q p (kpScale x.1 x.2)

/-- Definitional unfolding lemma for `tildeCombinedEnergy`. -/
theorem tildeCombinedEnergy_def (μ q p : ℝ) (x : PlanarKPEnergy × ℝ) :
    tildeCombinedEnergy μ q p x = combinedEnergy μ q p (kpScale x.1 x.2) := by rfl

/-- Evaluation of `tildeCombinedEnergy` on a pair `(u, t)`. -/
@[simp] theorem tildeCombinedEnergy_mk (μ q p : ℝ) (u : PlanarKPEnergy) (t : ℝ) :
    tildeCombinedEnergy μ q p (u, t) = combinedEnergy μ q p (kpScale u t) := by rfl

/-- Restricting `tildeCombinedEnergy` to `t = 0` recovers `combinedEnergy`. -/
theorem tildeCombinedEnergy_zero_snd (μ q p : ℝ) (u : PlanarKPEnergy) :
    tildeCombinedEnergy μ q p (u, 0) = combinedEnergy μ q p u := by
  rw [tildeCombinedEnergy_mk, kpScale_zero]

/-- $C^1$ regularity of `combinedEnergy μ q p` on `PlanarKPEnergy` for `2 < q ≤ p < 6`. -/
theorem contDiff_combinedEnergy (μ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) :
    ContDiff ℝ 1 (combinedEnergy μ q p) := by
  rw [combinedEnergy_eq_kpCombinedFunctional μ hq hqp hp]
  exact contDiff_kpCombinedFunctional μ 1 hq hqp hp

/-- Continuity of `combinedEnergy μ q p` on `PlanarKPEnergy` for `2 < q ≤ p < 6`. -/
theorem continuous_combinedEnergy (μ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) :
    Continuous (combinedEnergy μ q p) :=
  (contDiff_combinedEnergy μ hq hqp hp).continuous

/-- Joint $C^1$ regularity of `tildeCombinedEnergy μ q p` on `PlanarKPEnergy × ℝ` for
`2 < q ≤ p < 6`. -/
theorem contDiff_tildeCombinedEnergy (μ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) : ContDiff ℝ 1 (tildeCombinedEnergy μ q p) := by
  have heq : tildeCombinedEnergy μ q p =
      fun x : PlanarKPEnergy × ℝ ↦ kpCombinedFunctional μ 1 q p (kpScale x.1 x.2) := by
    ext ⟨u, t⟩
    rw [tildeCombinedEnergy_mk, combinedEnergy_eq_kpCombinedFunctional μ hq hqp hp]
  rw [heq]
  exact contDiff_kpCombinedFunctional_kpScale μ 1 hq hqp hp

/-- Target right-endpoint set `{w ∈ X : J_μ(w) < 2 m(a)}` (`\eqref{Eq5-Gamma}`). -/
def combinedMPTarget (μ q p a : ℝ) : Set PlanarKPEnergy :=
  {w : PlanarKPEnergy | combinedEnergy μ q p w < 2 * localMinLevel μ q p a}

/-- Definitional unfolding lemma for `combinedMPTarget`. -/
theorem combinedMPTarget_def (μ q p a : ℝ) :
    combinedMPTarget μ q p a =
      {w : PlanarKPEnergy | combinedEnergy μ q p w < 2 * localMinLevel μ q p a} := by rfl

/-- Membership characterization for `combinedMPTarget μ q p a`. -/
@[simp] theorem mem_combinedMPTarget_iff {μ q p a : ℝ} {w : PlanarKPEnergy} :
    w ∈ combinedMPTarget μ q p a ↔ combinedEnergy μ q p w < 2 * localMinLevel μ q p a := by
  rfl

/-- Mountain-pass path family
`Γ_a = {γ ∈ C([0, 1], S(a)) : γ(0) = u_a, J_μ(γ(1)) < 2 m(a)}` (`\eqref{Eq5-Gamma}`). -/
def combinedMPPaths (μ q p a : ℝ) (u_a : PlanarKPEnergy) :
    Set C(Icc (0 : ℝ) 1, PlanarKPEnergy) :=
  Variational.spherePathsTo valCLM a u_a (combinedMPTarget μ q p a)

/-- Definitional unfolding lemma for `combinedMPPaths`. -/
theorem combinedMPPaths_def (μ q p a : ℝ) (u_a : PlanarKPEnergy) :
    combinedMPPaths μ q p a u_a =
      Variational.spherePathsTo valCLM a u_a (combinedMPTarget μ q p a) := by rfl

/-- Membership characterization for `combinedMPPaths μ q p a u_a`. -/
theorem mem_combinedMPPaths_iff {μ q p a : ℝ} {u_a : PlanarKPEnergy}
    {γ : C(Icc (0 : ℝ) 1, PlanarKPEnergy)} :
    γ ∈ combinedMPPaths μ q p a u_a ↔
      (∀ t, ‖(γ t).val‖ = a) ∧ γ ⟨0, by simp⟩ = u_a ∧
        combinedEnergy μ q p (γ ⟨1, by simp⟩) < 2 * localMinLevel μ q p a := by
  rw [combinedMPPaths_def, Variational.mem_spherePathsTo_iff, mem_combinedMPTarget_iff]
  simp only [valCLM_apply]

/-- Mountain-pass minimax level `M(a) = inf_{γ ∈ Γ_a} max_{t ∈ [0, 1]} J_μ(γ(t))`
(`\eqref{Eq5-3}`). -/
def combinedMPLevel (μ q p a : ℝ) (u_a : PlanarKPEnergy) : ℝ :=
  Variational.sphereMountainPassLevelTo valCLM a u_a (combinedMPTarget μ q p a)
    (combinedEnergy μ q p)

/-- Definitional unfolding lemma for `combinedMPLevel`. -/
theorem combinedMPLevel_def (μ q p a : ℝ) (u_a : PlanarKPEnergy) :
    combinedMPLevel μ q p a u_a =
      Variational.sphereMountainPassLevelTo valCLM a u_a (combinedMPTarget μ q p a)
        (combinedEnergy μ q p) := by rfl

/-! ### Lemma 5.9: Mountain-pass geometry and level separation -/

private lemma tendsto_combinedEnergy_kpScale_atTop_atBot (μ : ℝ) {q p : ℝ} (hq2 : 2 < q)
    (hqp : q < p) (hp10 : 10 / 3 < p) (hp6 : p < 6) {u : PlanarKPEnergy} (hu : u ≠ 0) :
    Tendsto (fun t : ℝ ↦ combinedEnergy μ q p (kpScale u t)) atTop atBot := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hIp_pos : 0 < ∫ z : E₂, |u.val z| ^ p :=
    integral_abs_rpow_val_pos hu (hq2.le.trans hqp.le) hp6.le
  let c₀ : ℝ := (1 / (2 * p)) * ∫ z : E₂, |u.val z| ^ p
  have hc₀ : 0 < c₀ := by positivity
  have hlim_kin : Tendsto (fun t : ℝ ↦
      (1 / 2 : ℝ) * Real.exp ((10 / 3 - p) * t) * homoNormSq u) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp ((10 / 3 - p) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using (h0.const_mul (1 / 2 : ℝ)).mul_const (homoNormSq u)
  have hlim_q : Tendsto (fun t : ℝ ↦
      (μ / q) * Real.exp ((q - p) * t) * ∫ z : E₂, |u.val z| ^ q) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp ((q - p) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using (h0.const_mul (μ / q)).mul_const (∫ z : E₂, |u.val z| ^ q)
  have hdec : Tendsto (fun t : ℝ ↦
      (1 / 2 : ℝ) * Real.exp ((10 / 3 - p) * t) * homoNormSq u -
        (μ / q) * Real.exp ((q - p) * t) * (∫ z : E₂, |u.val z| ^ q) -
        (1 / p) * ∫ z : E₂, |u.val z| ^ p)
      atTop (𝓝 (-(1 / p) * ∫ z : E₂, |u.val z| ^ p)) := by
    simpa [zero_sub, neg_mul] using (hlim_kin.sub hlim_q).sub tendsto_const_nhds
  have hlt : -(1 / p) * (∫ z : E₂, |u.val z| ^ p) < -c₀ := by
    dsimp only [c₀]
    have h1 : 1 / (2 * p) < 1 / p := div_lt_div_of_pos_left one_pos hp0 (by linarith)
    nlinarith
  have hev : ∀ᶠ t : ℝ in atTop,
      combinedEnergy μ q p (kpScale u t) ≤ -c₀ * Real.exp ((p - 2) * t) := by
    filter_upwards [hdec.eventually (gt_mem_nhds hlt)] with t ht
    rw [combinedEnergy_kpScale μ hq2.le hqp.le hp6.le u t,
      show Real.exp (4 / 3 * t) = Real.exp ((p - 2) * t) * Real.exp ((10 / 3 - p) * t) by
        rw [← Real.exp_add]; congr 1; ring,
      show Real.exp ((q - 2) * t) = Real.exp ((p - 2) * t) * Real.exp ((q - p) * t) by
        rw [← Real.exp_add]; congr 1; ring]
    have hexp_pos : 0 < Real.exp ((p - 2) * t) := Real.exp_pos _
    nlinarith
  have hbot : Tendsto (fun t : ℝ ↦ -c₀ * Real.exp ((p - 2) * t)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₀)
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith : 0 < p - 2)))
  exact tendsto_atBot_mono' atTop hev hbot

/-- Nonemptiness of `combinedMPPaths μ q p a u_a` via scaling `t ↦ kpScale u_a (t * T)` with
large `T > 0`. -/
theorem combinedMPPaths_nonempty (μ : ℝ) {q p a : ℝ} (hq2 : 2 < q) (hqp : q < p)
    (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha : 0 < a) {u_a : PlanarKPEnergy}
    (hu_sph : u_a ∈ sphere a) :
    (combinedMPPaths μ q p a u_a).Nonempty := by
  have hu_ne : u_a ≠ 0 := ne_zero_of_mem_sphere ha hu_sph
  have hbot := tendsto_combinedEnergy_kpScale_atTop_atBot μ hq2 hqp hp10 hp6 hu_ne
  obtain ⟨T, -, hT_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hbot.eventually (eventually_lt_atBot (2 * localMinLevel μ q p a)))).exists
  let γ : C(Icc (0 : ℝ) 1, PlanarKPEnergy) :=
    ⟨fun t ↦ kpScale u_a ((t : ℝ) * T),
      (continuous_kpScale_right u_a).comp (continuous_subtype_val.mul continuous_const)⟩
  refine ⟨γ, mem_combinedMPPaths_iff.mpr ⟨fun t ↦ ?_, ?_, ?_⟩⟩
  · change ‖(kpScale u_a ((t : ℝ) * T)).val‖ = a
    rw [norm_kpScale_val, norm_val_of_mem_sphere ha.le hu_sph]
  · change kpScale u_a (((0 : ℝ) * T)) = u_a
    rw [zero_mul, kpScale_zero]
  · change combinedEnergy μ q p (kpScale u_a ((1 : ℝ) * T)) < 2 * localMinLevel μ q p a
    rwa [one_mul]

private lemma bddAbove_combinedEnergy_comp (μ : ℝ) {q p : ℝ} (hq2 : 2 < q) (hqp : q ≤ p)
    (hp6 : p < 6) (γ : C(Icc (0 : ℝ) 1, PlanarKPEnergy)) :
    BddAbove (range fun t ↦ combinedEnergy μ q p (γ t)) :=
  (isCompact_range ((continuous_combinedEnergy μ hq2 hqp hp6).comp γ.continuous)).bddAbove

private lemma sInf_localBasinBoundary_le_iSup_of_mem_combinedMPPaths {μ q p a : ℝ} (hμ : 0 < μ)
    (hq2 : 2 < q) (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) {u_a : PlanarKPEnergy}
    (hu_mem : u_a ∈ localBasin μ q p a) {γ : C(Icc (0 : ℝ) 1, PlanarKPEnergy)}
    (hγ : γ ∈ combinedMPPaths μ q p a u_a) :
    sInf (combinedEnergy μ q p '' localBasinBoundary μ q p a) ≤
      ⨆ t, combinedEnergy μ q p (γ t) := by
  have hqp : q ≤ p := by linarith
  obtain ⟨_, _, _, hbdd_bd, hm_neg, _⟩ :=
    localMinLevel_lt_zero_and_pos_sInf_boundary hμ hq2 hq hp10 hp6 ha
  obtain ⟨hγ_val, hγ0, hγ1⟩ := mem_combinedMPPaths_iff.mp hγ
  have hγ1_sph : γ ⟨1, by simp⟩ ∈ sphere a := (mem_sphere_iff_norm_val ha.1.le).mpr (hγ_val _)
  have hγ1_not : γ ⟨1, by simp⟩ ∉ localBasin μ q p a := fun hmem ↦ by
    have hm_le : localMinLevel μ q p a ≤ combinedEnergy μ q p (γ ⟨1, by simp⟩) := by
      rw [localMinLevel_def]
      exact csInf_le (bddBelow_combinedEnergy_localBasin μ hq2 hqp hp6 ha.1.le) ⟨_, hmem, rfl⟩
    linarith
  have hγ1_ge : combinedRhoZero μ q p ≤ homoNorm (γ ⟨1, by simp⟩) :=
    not_lt.mp fun hlt ↦ hγ1_not (mem_localBasin_iff.mpr ⟨hγ1_sph, hlt⟩)
  have hγ0_lt : homoNorm (γ ⟨0, by simp⟩) < combinedRhoZero μ q p := by
    rw [hγ0]; exact (mem_localBasin_iff.mp hu_mem).2
  let g : ℝ → ℝ := fun s ↦ homoNorm (γ (projIcc 0 1 zero_le_one s))
  have hg_cont : Continuous g :=
    continuous_homoNorm.comp (γ.continuous.comp continuous_projIcc)
  have hmem_Icc : combinedRhoZero μ q p ∈ Icc (g 0) (g 1) := by
    dsimp only [g]
    rw [projIcc_of_le_left zero_le_one le_rfl, projIcc_of_right_le zero_le_one le_rfl]
    exact ⟨hγ0_lt.le, hγ1_ge⟩
  obtain ⟨s₀, -, hs₀⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hmem_Icc
  let t₀ : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one s₀
  have ht₀_bd : γ t₀ ∈ localBasinBoundary μ q p a :=
    mem_localBasinBoundary_iff.mpr ⟨(mem_sphere_iff_norm_val ha.1.le).mpr (hγ_val t₀), hs₀⟩
  exact (csInf_le hbdd_bd (mem_image_of_mem _ ht₀_bd)).trans
    (le_ciSup (bddAbove_combinedEnergy_comp μ hq2 hqp hp6 γ) t₀)

/-- **Lemma 5.9** (`\label{Mp}`, `\eqref{Eq5-3}`, lines 1373--1391): setting
`κ = inf_{u ∈ ∂V(a)} J_μ(u)`, we have `0 < κ ≤ combinedMPLevel μ q p a u_a`, and every path
`γ ∈ combinedMPPaths μ q p a u_a` satisfies `max (J_μ (γ 0)) (J_μ (γ 1)) < κ ≤ ⨆ t, J_μ (γ t)`
under standard Lean axioms. -/
theorem combinedMPLevel_pos_and_sep {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p))
    {u_a : PlanarKPEnergy} (hu_mem : u_a ∈ localBasin μ q p a)
    (hu_min : combinedEnergy μ q p u_a = localMinLevel μ q p a) :
    let κ := sInf (combinedEnergy μ q p '' localBasinBoundary μ q p a)
    0 < κ ∧ κ ≤ combinedMPLevel μ q p a u_a ∧
      ∀ γ ∈ combinedMPPaths μ q p a u_a,
        max (combinedEnergy μ q p (γ ⟨0, by simp⟩)) (combinedEnergy μ q p (γ ⟨1, by simp⟩)) < κ ∧
          κ ≤ ⨆ t, combinedEnergy μ q p (γ t) := by
  intro κ
  obtain ⟨_, _, _, _, hm_neg, hκ_pos⟩ :=
    localMinLevel_lt_zero_and_pos_sInf_boundary hμ hq2 hq hp10 hp6 ha
  obtain ⟨η₀, hη₀⟩ :=
    combinedMPPaths_nonempty μ hq2 (hq.trans hp10) hp10 hp6 ha.1 (mem_localBasin_iff.mp hu_mem).1
  have hκ_le : κ ≤ combinedMPLevel μ q p a u_a := by
    rw [combinedMPLevel_def, Variational.sphereMountainPassLevelTo_def]
    refine le_csInf ⟨⨆ t, combinedEnergy μ q p (η₀ t), η₀, hη₀, rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact sInf_localBasinBoundary_le_iSup_of_mem_combinedMPPaths hμ hq2 hq hp10 hp6 ha hu_mem hγ
  refine ⟨hκ_pos, hκ_le, fun γ hγ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨-, hγ0, hγ1⟩ := mem_combinedMPPaths_iff.mp hγ
    have h0_neg : combinedEnergy μ q p (γ ⟨0, by simp⟩) < 0 := by rw [hγ0, hu_min]; exact hm_neg
    have h1_neg : combinedEnergy μ q p (γ ⟨1, by simp⟩) < 0 := by linarith
    exact (max_lt h0_neg h1_neg).trans hκ_pos
  · exact sInf_localBasinBoundary_le_iSup_of_mem_combinedMPPaths hμ hq2 hq hp10 hp6 ha hu_mem hγ

/-- Existential formulation of **Lemma 5.9** (`\label{Mp}`, `\eqref{Eq5-3}`) matching the TeX
statement `∃ κ > 0, κ ≤ M(a) ∧ ...` under standard Lean axioms. -/
theorem exists_pos_le_combinedMPLevel_sep {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) {u_a : PlanarKPEnergy}
    (hu_mem : u_a ∈ localBasin μ q p a)
    (hu_min : combinedEnergy μ q p u_a = localMinLevel μ q p a) :
    ∃ κ > 0, κ ≤ combinedMPLevel μ q p a u_a ∧
      ∀ γ ∈ combinedMPPaths μ q p a u_a,
        max (combinedEnergy μ q p (γ ⟨0, by simp⟩)) (combinedEnergy μ q p (γ ⟨1, by simp⟩)) < κ ∧
          κ ≤ ⨆ t, combinedEnergy μ q p (γ t) :=
  ⟨_, combinedMPLevel_pos_and_sep hμ hq2 hq hp10 hp6 ha hu_mem hu_min⟩

/-- Strict positivity `0 < combinedMPLevel μ q p a u_a` under the hypotheses of Lemma 5.9. -/
theorem combinedMPLevel_pos {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p))
    {u_a : PlanarKPEnergy} (hu_mem : u_a ∈ localBasin μ q p a)
    (hu_min : combinedEnergy μ q p u_a = localMinLevel μ q p a) :
    0 < combinedMPLevel μ q p a u_a :=
  have ⟨hκ_pos, hκ_le, _⟩ := combinedMPLevel_pos_and_sep hμ hq2 hq hp10 hp6 ha hu_mem hu_min
  hκ_pos.trans_le hκ_le

/-! ### Mountain-pass Palais--Smale--Pohozaev sequence, boundedness, and profile extraction -/

/-- Agreement between the augmented mountain-pass level on `S(a) × ℝ` and
`combinedMPLevel μ q p a u_a`. -/
theorem augSphereMountainPassLevelTo_eq_combinedMPLevel (μ : ℝ) {q p a : ℝ} (hq2 : 2 < q)
    (hqp : q < p) (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha : 0 < a) {u_a : PlanarKPEnergy}
    (hu_sph : u_a ∈ sphere a) :
    Variational.augSphereMountainPassLevelTo valCLM a u_a (combinedMPTarget μ q p a)
        (tildeCombinedEnergy μ q p) =
      combinedMPLevel μ q p a u_a := by
  have hcont_tilde : Continuous (tildeCombinedEnergy μ q p) :=
    (contDiff_tildeCombinedEnergy μ hq2 hqp.le hp6).continuous
  obtain ⟨η₀, hη₀⟩ := combinedMPPaths_nonempty μ hq2 hqp hp10 hp6 ha hu_sph
  have hbdd_aug : BddBelow {s | ∃ γ ∈ Variational.augSpherePathsTo valCLM a u_a
      (combinedMPTarget μ q p a), s = ⨆ t, tildeCombinedEnergy μ q p (γ t)} := by
    refine ⟨combinedEnergy μ q p u_a, ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    have hγ0 := (Variational.mem_augSpherePathsTo_iff.mp hγ).2.1
    rw [← tildeCombinedEnergy_zero_snd μ q p u_a, ← hγ0]
    exact le_ciSup (isCompact_range (hcont_tilde.comp γ.continuous)).bddAbove ⟨0, by simp⟩
  have hbdd_sph : BddBelow {s | ∃ η ∈ combinedMPPaths μ q p a u_a,
      s = ⨆ t, combinedEnergy μ q p (η t)} := by
    refine ⟨combinedEnergy μ q p u_a, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    rw [← (mem_combinedMPPaths_iff.mp hη).2.1]
    exact le_ciSup (bddAbove_combinedEnergy_comp μ hq2 hqp.le hp6 η) ⟨0, by simp⟩
  refine le_antisymm ?_ ?_
  · rw [Variational.augSphereMountainPassLevelTo_def, combinedMPLevel_def,
      Variational.sphereMountainPassLevelTo_def]
    refine le_csInf ⟨⨆ t, combinedEnergy μ q p (η₀ t), η₀, hη₀, rfl⟩ ?_
    rintro _ ⟨η, hη, rfl⟩
    have hη' : η ∈ Variational.spherePathsTo valCLM a u_a (combinedMPTarget μ q p a) := by
      rwa [← combinedMPPaths_def]
    have hsup : (⨆ t, combinedEnergy μ q p (η t)) =
        ⨆ t, tildeCombinedEnergy μ q p (Variational.liftSpherePath η t) :=
      iSup_congr fun t ↦ by rw [Variational.liftSpherePath_apply, tildeCombinedEnergy_zero_snd]
    rw [hsup]
    exact csInf_le hbdd_aug
      ⟨Variational.liftSpherePath η, Variational.liftSpherePath_mem_augSpherePathsTo hη', rfl⟩
  · rw [Variational.augSphereMountainPassLevelTo_def, combinedMPLevel_def,
      Variational.sphereMountainPassLevelTo_def]
    have hη₀' : η₀ ∈ Variational.spherePathsTo valCLM a u_a (combinedMPTarget μ q p a) := by
      rwa [← combinedMPPaths_def]
    refine le_csInf ⟨⨆ t, tildeCombinedEnergy μ q p (Variational.liftSpherePath η₀ t),
        Variational.liftSpherePath η₀, Variational.liftSpherePath_mem_augSpherePathsTo hη₀',
        rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hγ_sph, hγ0, hγ1_mem, hγ1_snd⟩ := Variational.mem_augSpherePathsTo_iff.mp hγ
    let η : C(Icc (0 : ℝ) 1, PlanarKPEnergy) :=
      ⟨fun t ↦ kpScale (γ t).1 (γ t).2, continuous_kpScale.comp γ.continuous⟩
    have hη_mem : η ∈ combinedMPPaths μ q p a u_a := by
      rw [mem_combinedMPPaths_iff]
      refine ⟨fun t ↦ ?_, ?_, ?_⟩
      · change ‖(kpScale (γ t).1 (γ t).2).val‖ = a
        rw [norm_kpScale_val, ← valCLM_apply]; exact hγ_sph t
      · change kpScale (γ ⟨0, by simp⟩).1 (γ ⟨0, by simp⟩).2 = u_a
        rw [hγ0, kpScale_zero]
      · change combinedEnergy μ q p (kpScale (γ ⟨1, by simp⟩).1 (γ ⟨1, by simp⟩).2) <
          2 * localMinLevel μ q p a
        rw [hγ1_snd, kpScale_zero]
        exact mem_combinedMPTarget_iff.mp hγ1_mem
    have hsup : (⨆ t, tildeCombinedEnergy μ q p (γ t)) = ⨆ t, combinedEnergy μ q p (η t) :=
      iSup_congr fun t ↦ rfl
    exact csInf_le hbdd_sph ⟨η, hη_mem, hsup⟩

/-- Existence of a mountain-pass Palais--Smale--Pohozaev sequence `(u n) ⊂ S(a)` at level
`combinedMPLevel μ q p a u_a` with `combinedPohozaev μ q p (u n) → 0` (Theorem 1.4 Part 2,
lines 1393--1397). -/
theorem exists_mp_ps_seq_combined {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq : q < 10 / 3)
    (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p))
    {u_a : PlanarKPEnergy} (hu_mem : u_a ∈ localBasin μ q p a)
    (hu_min : combinedEnergy μ q p u_a = localMinLevel μ q p a) :
    ∃ u : ℕ → PlanarKPEnergy,
      IsSpherePSSeq (combinedEnergy μ q p) a (combinedMPLevel μ q p a u_a) u ∧
      Tendsto (fun n ↦ combinedPohozaev μ q p (u n)) atTop (𝓝 0) := by
  have hqp : q ≤ p := by linarith
  have hu_sph : u_a ∈ sphere a := (mem_localBasin_iff.mp hu_mem).1
  have hne : (Variational.spherePathsTo valCLM a u_a (combinedMPTarget μ q p a)).Nonempty := by
    rw [← combinedMPPaths_def]
    exact combinedMPPaths_nonempty μ hq2 (hq.trans hp10) hp10 hp6 ha.1 hu_sph
  have hc_eq := augSphereMountainPassLevelTo_eq_combinedMPLevel μ hq2 (hq.trans hp10) hp10 hp6
    ha.1 hu_sph
  have hfun0 : (fun x ↦ tildeCombinedEnergy μ q p (x, 0)) = combinedEnergy μ q p := by
    ext x; exact tildeCombinedEnergy_zero_snd μ q p x
  have hc_eq' : Variational.augSphereMountainPassLevelTo valCLM a u_a (combinedMPTarget μ q p a)
      (tildeCombinedEnergy μ q p) =
      Variational.sphereMountainPassLevelTo valCLM a u_a (combinedMPTarget μ q p a)
        (fun x ↦ tildeCombinedEnergy μ q p (x, 0)) := by
    rw [hfun0, ← combinedMPLevel_def, hc_eq]
  have hm_neg := (localMinLevel_lt_zero_and_pos_sInf_boundary hμ hq2 hq hp10 hp6 ha).2.2.2.2.1
  have hM_pos := combinedMPLevel_pos hμ hq2 hq hp10 hp6 ha hu_mem hu_min
  have hgap : ∃ α < Variational.augSphereMountainPassLevelTo valCLM a u_a
        (combinedMPTarget μ q p a) (tildeCombinedEnergy μ q p),
      tildeCombinedEnergy μ q p (u_a, 0) ≤ α ∧
        ∀ u₁ ∈ combinedMPTarget μ q p a, tildeCombinedEnergy μ q p (u₁, 0) ≤ α := by
    refine ⟨0, hc_eq ▸ hM_pos, ?_, fun u₁ hu₁ ↦ ?_⟩
    · rw [tildeCombinedEnergy_zero_snd, hu_min]; exact hm_neg.le
    · rw [tildeCombinedEnergy_zero_snd]
      exact (mem_combinedMPTarget_iff.mp hu₁).le.trans (by linarith)
  obtain ⟨v, s, hv_sph, hs_lim, hJ_lim, htan_lim, hder_lim⟩ :=
    Variational.exists_ps_seq_augSphereTo ha.1 (contDiff_tildeCombinedEnergy μ hq2 hqp hp6)
      hne hc_eq' hgap
  let u : ℕ → PlanarKPEnergy := fun n ↦ kpScale (v n) (s n)
  refine ⟨u, (isSpherePSSeq_iff _ _ _ _).mpr ⟨fun n ↦ ?_, ?_, ?_⟩, ?_⟩
  · refine kpScale_mem_sphere ((mem_sphere_iff_norm_val ha.1.le).mpr ?_) (s n)
    have hv := hv_sph n; rwa [valCLM_apply] at hv
  · rw [← hc_eq]; exact hJ_lim.congr fun n ↦ tildeCombinedEnergy_mk μ q p (v n) (s n)
  · let g_exp : ℝ → ℝ := fun r ↦ max (1 : ℝ) (Real.exp (2 / 3 * (-r)))
    have hg_cont : Continuous g_exp :=
      continuous_const.max (Real.continuous_exp.comp (continuous_const.mul continuous_neg))
    have hg0 : g_exp 0 = 1 := by
      dsimp only [g_exp]; rw [neg_zero, mul_zero, Real.exp_zero, max_self]
    have hmax_lim : Tendsto (fun n ↦ max (1 : ℝ) (Real.exp (2 / 3 * (-s n)))) atTop (𝓝 1) := by
      have hc := (hg_cont.tendsto 0).comp hs_lim; rwa [hg0] at hc
    have hprod_lim := hmax_lim.mul htan_lim
    rw [mul_zero] at hprod_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod_lim
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hJ_diff : DifferentiableAt ℝ (combinedEnergy μ q p) (kpScale (v n) (s n)) :=
      ((contDiff_combinedEnergy μ hq2 hqp hp6).differentiable one_ne_zero) _
    refine (norm_sphereDeriv_kpScale_le hJ_diff).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_left _ _))
    have hfun : (fun x ↦ combinedEnergy μ q p (kpScale x (s n))) =
        fun x ↦ tildeCombinedEnergy μ q p (x, s n) := by
      ext x; rw [tildeCombinedEnergy_mk]
    let K_sub : Submodule ℝ PlanarKPEnergy :=
      LinearMap.ker (((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂))
        (valCLM (v n)) : _ →L[ℝ] ℝ).comp valCLM) : PlanarKPEnergy →ₗ[ℝ] ℝ)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    have hw_ker : w.1 ∈ K_sub := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        valCLM_apply, valCLM_apply, InnerProductSpace.toDual_apply_apply]
      exact mem_sphereTangent_iff.mp w.2
    let w' : K_sub := ⟨w.1, hw_ker⟩
    have hnorm_eq : ‖w'‖ = ‖w‖ := rfl
    calc ‖((fderiv ℝ (fun x ↦ combinedEnergy μ q p (kpScale x (s n))) (v n)).comp
            (sphereTangent (v n)).subtypeL) w‖
        = ‖fderiv ℝ (fun x ↦ combinedEnergy μ q p (kpScale x (s n))) (v n) w.1‖ := by
          rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      _ = ‖fderiv ℝ (fun x ↦ tildeCombinedEnergy μ q p (x, s n)) (v n) w'.1‖ := by
          rw [hfun]
      _ = ‖((fderiv ℝ (fun x ↦ tildeCombinedEnergy μ q p (x, s n)) (v n)).comp
            K_sub.subtypeL) w'‖ := by
          rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      _ ≤ ‖(fderiv ℝ (fun x ↦ tildeCombinedEnergy μ q p (x, s n)) (v n)).comp
            K_sub.subtypeL‖ * ‖w'‖ := ContinuousLinearMap.le_opNorm _ w'
      _ = ‖(fderiv ℝ (fun x ↦ tildeCombinedEnergy μ q p (x, s n)) (v n)).comp
            K_sub.subtypeL‖ * ‖w‖ := by rw [hnorm_eq]
  · refine hder_lim.congr fun n ↦ ?_
    have hfun : (fun r ↦ tildeCombinedEnergy μ q p (v n, r)) =
        fun r ↦ combinedEnergy μ q p (kpScale (v n) r) := by
      ext r; rw [tildeCombinedEnergy_mk]
    rw [hfun]
    exact (hasDerivAt_combinedEnergy_kpScale μ hq2 hqp hp6 (v n) (s n)).deriv

/-- Boundedness and negative Lagrange multiplier separation for positive-level
Palais--Smale--Pohozaev sequences of `combinedEnergy μ q p` on `sphere a` (`0 < μ`,
`2 < q < 10 / 3 < p < 6`, `0 < a`, `0 < M`) under standard Lean axioms. -/
theorem combined_mp_ps_seq_bdd_and_neg_multiplier {μ q p a M : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha : 0 < a) (hM : 0 < M)
    {u : ℕ → PlanarKPEnergy} (hu_ps : IsSpherePSSeq (combinedEnergy μ q p) a M u)
    (hu_poh : Tendsto (fun n ↦ combinedPohozaev μ q p (u n)) atTop (𝓝 0)) :
    (∃ B : ℝ, ∀ n, ‖u n‖ ≤ B) ∧
      ∃ η > 0, ∀ᶠ n in atTop, sphereMultiplier (combinedEnergy μ q p) (u n) ≤ -η := by
  have hqp : q ≤ p := by linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨hu_sph, hu_E, hu_deriv⟩ := (isSpherePSSeq_iff _ _ _ _).mp hu_ps
  have hid1 (n : ℕ) : (p - 2) * combinedEnergy μ q p (u n) - combinedPohozaev μ q p (u n) =
      ((3 * p - 10) / 6) * homoNormSq (u n) -
        (μ * (p - q) / q) * ∫ z : E₂, |(u n).val z| ^ q := by
    rw [combinedEnergy_def, combinedPohozaev_def]; field_simp [hq0.ne', hp0.ne']; ring
  have hcomb1_lim : Tendsto (fun n ↦
      (p - 2) * combinedEnergy μ q p (u n) - combinedPohozaev μ q p (u n)) atTop
      (𝓝 ((p - 2) * M)) := by
    simpa only [sub_zero] using (hu_E.const_mul (p - 2)).sub hu_poh
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_order.1 hcomb1_lim).2 ((p - 2) * M + 1) (by linarith))
  let C₀ : ℝ := max 1 (max ((p - 2) * M + 1) ((Finset.range (N₀ + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
    fun n ↦ (p - 2) * combinedEnergy μ q p (u n) - combinedPohozaev μ q p (u n)))
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hC₀_ub (n : ℕ) :
      (p - 2) * combinedEnergy μ q p (u n) - combinedPohozaev μ q p (u n) ≤ C₀ := by
    rcases le_or_gt n N₀ with hn | hn
    · exact (Finset.le_sup' (fun k ↦
        (p - 2) * combinedEnergy μ q p (u k) - combinedPohozaev μ q p (u k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hN₀ n hn.le).le.trans ((le_max_left _ _).trans (le_max_right _ _))
  let c₁ : ℝ := (3 * p - 10) / 6
  let c₂ : ℝ := (μ * (p - q) / q) * gnConst q * a ^ ((1 - gnBeta q) * q)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith
  have hc₂ : 0 ≤ c₂ := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hμ.le (by linarith))
    hq0.le) (gnConst_pos q).le) (Real.rpow_nonneg ha.le _)
  let α : ℝ := q * gnBeta q
  have hα_lt : α < 2 := mul_gnBeta_lt_two_of_lt_ten_thirds hq0 hq
  let R₀ : ℝ := max 1 ((2 * c₂ / c₁) ^ (1 / (2 - α)))
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge1
  have hhomo_le (n : ℕ) : homoNormSq (u n) ≤ max (R₀ ^ 2) (2 * C₀ / c₁) := by
    let ρ : ℝ := homoNorm (u n)
    have hgn : (μ * (p - q) / q) * (∫ z : E₂, |(u n).val z| ^ q) ≤ c₂ * ρ ^ α := by
      have h1 := gagliardo_nirenberg_of_mem_sphere ⟨hq2.le, (hqp.trans hp6.le)⟩ ha.le (hu_sph n)
      exact (mul_le_mul_of_nonneg_left h1
        (div_nonneg (mul_nonneg hμ.le (by linarith)) hq0.le)).trans_eq (by dsimp [c₂, ρ, α]; ring)
    have hquad : c₁ * ρ ^ 2 ≤ C₀ + c₂ * ρ ^ α := by
      have hsq : ρ ^ 2 = homoNormSq (u n) := sq_homoNorm (u n)
      dsimp only [c₁]; rw [hsq]; linarith [hid1 n, hC₀_ub n]
    rw [← sq_homoNorm (u n)]
    rcases le_or_gt ρ R₀ with hρ | hρ
    · exact (sq_le_sq' (by linarith [homoNorm_nonneg (u n), hR₀_pos]) hρ).trans (le_max_left _ _)
    · have hρ1 : 1 ≤ ρ := hR₀_ge1.trans hρ.le
      have hpow1 : (2 * c₂ / c₁) ^ (1 / (2 - α)) ≤ ρ := (le_max_right _ _).trans hρ.le
      have hpow2 : 2 * c₂ / c₁ ≤ ρ ^ (2 - α) := by
        have hp := Real.rpow_le_rpow (by positivity) hpow1 (by linarith : 0 ≤ 2 - α)
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 2 - α ≠ 0),
          Real.rpow_one] at hp
      have hhalf : c₂ * ρ ^ α ≤ (c₁ / 2) * ρ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow2 (half_pos hc₁).le)
          (Real.rpow_nonneg (homoNorm_nonneg (u n)) α)
        have hid_l : (c₁ / 2) * (2 * c₂ / c₁) * ρ ^ α = c₂ * ρ ^ α := by
          field_simp [hc₁.ne']
        have hid_r : (c₁ / 2) * ρ ^ (2 - α) * ρ ^ α = (c₁ / 2) * ρ ^ 2 := by
          rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hρ1), sub_add_cancel,
            ← Real.rpow_natCast ρ 2]; norm_num
        linarith
      have h1 : ρ ^ 2 * (c₁ / 2) ≤ C₀ := by linarith
      have h2 : ρ ^ 2 ≤ C₀ / (c₁ / 2) := (le_div_iff₀ (half_pos hc₁)).mpr h1
      have hρ_sq : ρ ^ 2 ≤ 2 * C₀ / c₁ := h2.trans_eq (by field_simp [hc₁.ne'])
      exact hρ_sq.trans (le_max_right _ _)
  let B : ℝ := Real.sqrt (a ^ 2 + max (R₀ ^ 2) (2 * C₀ / c₁))
  have hu_bdd : ∀ n, ‖u n‖ ≤ B := fun n ↦ Real.le_sqrt_of_sq_le <| by
    rw [norm_sq_eq_val_add_homoNormSq, norm_val_of_mem_sphere ha.le (hu_sph n)]
    exact add_le_add le_rfl (hhomo_le n)
  refine ⟨⟨B, hu_bdd⟩, ?_⟩
  have hid2 (n : ℕ) : combinedEnergy μ q p (u n) - (3 / 4 : ℝ) * combinedPohozaev μ q p (u n) =
      (μ * (3 * q - 10) / (4 * q)) * (∫ z : E₂, |(u n).val z| ^ q) +
        ((3 * p - 10) / (4 * p)) * ∫ z : E₂, |(u n).val z| ^ p := by
    rw [combinedEnergy_def, combinedPohozaev_def]; field_simp [hq0.ne', hp0.ne']; ring
  have hcomb2_lim : Tendsto (fun n ↦
      combinedEnergy μ q p (u n) - (3 / 4 : ℝ) * combinedPohozaev μ q p (u n)) atTop (𝓝 M) := by
    simpa only [mul_zero, sub_zero] using hu_E.sub (hu_poh.const_mul (3 / 4 : ℝ))
  have hp_lb : ∀ᶠ n in atTop, M / 2 ≤ ((3 * p - 10) / (4 * p)) * ∫ z : E₂, |(u n).val z| ^ p := by
    filter_upwards [(tendsto_order.1 hcomb2_lim).1 (M / 2) (half_lt_self hM)] with n hn
    have hq_np : (μ * (3 * q - 10) / (4 * q)) * (∫ z : E₂, |(u n).val z| ^ q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith))
          (by positivity))
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    linarith [hid2 n]
  have hfderiv_eq (n : ℕ) : fderiv ℝ (combinedEnergy μ q p) (u n) (u n) =
      (3 / 2 : ℝ) * combinedPohozaev μ q p (u n) +
        (μ * (q - 6) / (2 * q)) * (∫ z : E₂, |(u n).val z| ^ q) +
        ((p - 6) / (2 * p)) * ∫ z : E₂, |(u n).val z| ^ p := by
    rw [combinedEnergy_eq_kpCombinedFunctional μ hq2 hqp hp6,
      fderiv_kpCombinedFunctional_apply μ 1 hq2 hqp hp6, homoInner_self,
      kpCombinedNonlin_self_integral_eq μ 1 hq2 hqp hp6, combinedPohozaev_def]
    field_simp [hq0.ne', hp0.ne']; ring
  let c : ℝ := ((6 - p) / (3 * p - 10)) * M
  have hc_pos : 0 < c := by
    dsimp [c]; exact mul_pos (div_pos (by linarith) (by linarith)) hM
  let err : ℕ → ℝ := fun n ↦
    ‖sphereDeriv (combinedEnergy μ q p) (u n)‖ * B + (3 / 2 : ℝ) * combinedPohozaev μ q p (u n)
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      (hu_deriv.mul_const B).add (hu_poh.const_mul (3 / 2 : ℝ))
  refine ⟨c / (2 * a ^ 2), div_pos hc_pos (mul_pos two_pos (sq_pos_of_pos ha)), ?_⟩
  filter_upwards [hp_lb, (tendsto_order.1 herr_lim).2 (c / 2) (half_pos hc_pos)] with
    n hn_p hn_err
  have hmul_err : sphereMultiplier (combinedEnergy μ q p) (u n) * a ^ 2 ≤
      fderiv ℝ (combinedEnergy μ q p) (u n) (u n) +
        ‖sphereDeriv (combinedEnergy μ q p) (u n)‖ * B := by
    have h1 : sphereMultiplier (combinedEnergy μ q p) (u n) * a ^ 2 -
        fderiv ℝ (combinedEnergy μ q p) (u n) (u n) ≤
        ‖sphereDeriv (combinedEnergy μ q p) (u n)‖ * ‖u n‖ := by
      calc sphereMultiplier (combinedEnergy μ q p) (u n) * a ^ 2 -
            fderiv ℝ (combinedEnergy μ q p) (u n) (u n)
          ≤ |sphereMultiplier (combinedEnergy μ q p) (u n) * a ^ 2 -
              fderiv ℝ (combinedEnergy μ q p) (u n) (u n)| := le_abs_self _
        _ = |fderiv ℝ (combinedEnergy μ q p) (u n) (u n) -
              sphereMultiplier (combinedEnergy μ q p) (u n) * a ^ 2| := abs_sub_comm _ _
        _ ≤ ‖sphereDeriv (combinedEnergy μ q p) (u n)‖ * ‖u n‖ :=
            abs_fderiv_self_sub_sphereMultiplier_mul_sq_le ha (hu_sph n) (combinedEnergy μ q p)
    have h2 : ‖sphereDeriv (combinedEnergy μ q p) (u n)‖ * ‖u n‖ ≤
        ‖sphereDeriv (combinedEnergy μ q p) (u n)‖ * B :=
      mul_le_mul_of_nonneg_left (hu_bdd n) (norm_nonneg _)
    linarith
  have hq_np : (μ * (q - 6) / (2 * q)) * (∫ z : E₂, |(u n).val z| ^ q) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith))
        (by positivity))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hp_ub : ((p - 6) / (2 * p)) * (∫ z : E₂, |(u n).val z| ^ p) ≤ -c := by
    have h3p : 3 * p - 10 ≠ 0 := by linarith
    have hcoef_eq : -(2 * (6 - p) / (3 * p - 10)) * ((3 * p - 10) / (4 * p)) =
        (p - 6) / (2 * p) := by
      rw [neg_mul, div_mul_div_cancel₀ h3p]; ring
    have hscale : ((p - 6) / (2 * p)) * (∫ z : E₂, |(u n).val z| ^ p) =
        -(2 * (6 - p) / (3 * p - 10)) *
          (((3 * p - 10) / (4 * p)) * ∫ z : E₂, |(u n).val z| ^ p) := by
      rw [← mul_assoc, hcoef_eq]
    have hcoef_pos : 0 < 2 * (6 - p) / (3 * p - 10) := div_pos (by linarith) (by linarith)
    rw [hscale]
    calc -(2 * (6 - p) / (3 * p - 10)) *
          (((3 * p - 10) / (4 * p)) * ∫ z : E₂, |(u n).val z| ^ p)
        ≤ -(2 * (6 - p) / (3 * p - 10)) * (M / 2) := by nlinarith
      _ = -c := by dsimp [c]; ring
  have hsq_le : sphereMultiplier (combinedEnergy μ q p) (u n) * a ^ 2 ≤
      -(c / (2 * a ^ 2)) * a ^ 2 := by
    have heq : -(c / (2 * a ^ 2)) * a ^ 2 = -(c / 2) := by field_simp [ha.ne']
    rw [heq]
    have hbound : sphereMultiplier (combinedEnergy μ q p) (u n) * a ^ 2 ≤ -c + err n := by
      dsimp only [err]; linarith [hfderiv_eq n]
    linarith
  exact (le_of_mul_le_mul_right hsq_le (sq_pos_of_pos ha))

/-- For any `a ∈ (0, combinedMassThreshold μ q p)`, mountain-pass Palais--Smale--Pohozaev profile
splitting extracts a positive-energy normalized solution `(u, lam)` at some mass `b ∈ (0, a]`
with `lam < 0` under standard Lean axioms. -/
theorem exists_second_solution_le_combined {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6)
    (ha : a ∈ Ioo 0 (combinedMassThreshold μ q p)) :
    ∃ (b : ℝ) (u : PlanarKPEnergy) (lam : ℝ),
      b ∈ Ioc 0 a ∧ u ≠ 0 ∧ lam < 0 ∧ 0 < combinedEnergy μ q p u ∧
      IsNormalizedSolution (combinedNonlin μ q p) b u lam := by
  have hqp : q ≤ p := by linarith
  obtain ⟨u_a, _, hua_mem, _, hua_min, _, _, _⟩ :=
    exists_local_ground_state_combined hμ hq2 hq hp10 hp6 ha
  have hM_pos := combinedMPLevel_pos hμ hq2 hq hp10 hp6 ha hua_mem hua_min
  obtain ⟨u, hu_ps, hu_poh⟩ :=
    exists_mp_ps_seq_combined hμ hq2 hq hp10 hp6 ha hua_mem hua_min
  obtain ⟨hu_bdd, η, hη, hlam_neg⟩ :=
    combined_mp_ps_seq_bdd_and_neg_multiplier hμ hq2 hq hp10 hp6 ha.1 hM_pos hu_ps hu_poh
  obtain ⟨hu_sph, hu_E, hu_deriv⟩ := (isSpherePSSeq_iff _ _ _ _).mp hu_ps
  have hJ_eq := combinedEnergy_eq_kpCombinedFunctional μ hq2 hqp hp6
  have hu_E' : Tendsto (fun n ↦ kpCombinedFunctional μ 1 q p (u n)) atTop
      (𝓝 (combinedMPLevel μ q p a u_a)) :=
    hu_E.congr fun n ↦ congrFun hJ_eq (u n)
  have hlam_neg' : ∀ᶠ n in atTop, Variational.lagrangeMultiplier
      (fderiv ℝ (kpCombinedFunctional μ 1 q p) (u n))
      ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂))
        (u n).val : _ →L[ℝ] ℝ).comp valCLM) ≤ -η := by
    refine hlam_neg.mono fun n hn ↦ ?_
    rw [← kpValDual_def, ← hJ_eq, ← sphereMultiplier_def]
    exact hn
  have hPS_tan : Tendsto (fun n ↦ ‖(fderiv ℝ (kpCombinedFunctional μ 1 q p) (u n)).comp
      (LinearMap.ker (((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂))
        (u n).val : _ →L[ℝ] ℝ).comp valCLM) : PlanarKPEnergy →ₗ[ℝ] ℝ)).subtypeL‖)
      atTop (𝓝 0) := by
    refine hu_deriv.congr fun n ↦ ?_
    rw [← kpValDual_def, ← sphereTangent_def, ← sphereDeriv_def, ← hJ_eq]
  obtain ⟨N, w, _, _, lam₀, _, _, hlam₀_le, _, hw_ne, hw_pde, _, _, _, hval_sum, hJ_sum⟩ :=
    PaperLib.PlanarKP.exists_profile_decomposition_of_tangent_ps μ 1 hq2 hqp hp6 ha.1 hη
      (fun n ↦ norm_val_of_mem_sphere ha.1.le (hu_sph n)) hu_bdd hu_E' hlam_neg' hPS_tan
  have hE_sum : ∑ j : Fin N, combinedEnergy μ q p (w j) = combinedMPLevel μ q p a u_a := by
    simpa [← hJ_eq] using hJ_sum
  have hex_pos : ∃ j₀ : Fin N, 0 < combinedEnergy μ q p (w j₀) := by
    by_contra! hnp
    have hle : ∑ j : Fin N, combinedEnergy μ q p (w j) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hnp j
    linarith
  obtain ⟨j₀, hj₀_pos⟩ := hex_pos
  let b : ℝ := ‖(w j₀).val‖
  have hb_pos : 0 < b := norm_pos_iff.mpr fun h0 ↦ hw_ne j₀ (ext_val (by simpa using h0))
  have hb_sq_le : b ^ 2 ≤ a ^ 2 := by
    have hle := Finset.single_le_sum (f := fun j : Fin N ↦ ‖(w j).val‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    linarith
  have hb_le : b ≤ a := le_of_sq_le_sq hb_sq_le ha.1.le
  have hsol : IsNormalizedSolution (combinedNonlin μ q p) b (w j₀) lam₀ := by
    refine (isNormalizedSolution_iff _ _ _ _).mpr
      ⟨(mem_sphere_iff_norm_val hb_pos.le).mpr rfl,
        (isWeakSolution_iff_inner _ _ _).mpr fun v ↦ ?_⟩
    rw [combinedNonlin_eq_kpCombinedNonlin]
    exact hw_pde j₀ v
  exact ⟨b, w j₀, lam₀, ⟨hb_pos, hb_le⟩, hw_ne j₀, hlam₀_le.trans_lt (neg_lt_zero.mpr hη),
    hj₀_pos, hsol⟩

/-! ### Theorem 1.4 and joint non-vacuity witness -/

private def combinedPosSolData (μ q p a : ℝ) : Prop :=
  ∃ (u : PlanarKPEnergy) (lam : ℝ),
    u ≠ 0 ∧ lam < 0 ∧ 0 < combinedEnergy μ q p u ∧
      IsNormalizedSolution (combinedNonlin μ q p) a u lam

/-- Full explicit-threshold statement of **Theorem 1.4** (`\label{Th3}`, lines 309--312 &
1362--1422): with `a₀ = combinedMassThreshold μ q p > 0`, every `a ∈ (0, a₀)` admits a
negative-energy normalized ground state in `localBasin μ q p a` with `lam < 0`, and there is a
strictly decreasing sequence `a_seq n ∈ (0, a₀)` with `a_seq (n + 1) ≤ min (1 / (n + 2))
(a_seq n / 2)` and `a_seq n → 0` along which problem `\eqref{Equation}` admits two distinct
normalized solutions `u₁, u₂` (`lam₁, lam₂ < 0`, `J_μ(u₁) < 0 < J_μ(u₂)`), proved under standard
Lean axioms. -/
theorem exists_second_solution_seq_combined {μ q p : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6) :
    0 < combinedMassThreshold μ q p ∧
    (∀ a ∈ Ioo 0 (combinedMassThreshold μ q p), ∃ (u : PlanarKPEnergy) (lam : ℝ),
      u ∈ localBasin μ q p a ∧ lam < 0 ∧
      combinedEnergy μ q p u = localMinLevel μ q p a ∧
      combinedEnergy μ q p u < 0 ∧
      IsNormalizedSolution (combinedNonlin μ q p) a u lam ∧
      IsNormalizedGroundState (combinedNonlin μ q p) (combinedEnergy μ q p) a u) ∧
    (∃ a_seq : ℕ → ℝ,
      (∀ n, a_seq n ∈ Ioo 0 (combinedMassThreshold μ q p)) ∧
      (∀ n, a_seq (n + 1) ≤ min (1 / ((n : ℝ) + 2)) (a_seq n / 2)) ∧
      StrictAnti a_seq ∧
      Tendsto a_seq atTop (𝓝 0) ∧
      ∀ n, ∃ (u₁ u₂ : PlanarKPEnergy) (lam₁ lam₂ : ℝ),
        u₁ ≠ u₂ ∧ lam₁ < 0 ∧ lam₂ < 0 ∧
        combinedEnergy μ q p u₁ < 0 ∧ 0 < combinedEnergy μ q p u₂ ∧
        IsNormalizedSolution (combinedNonlin μ q p) (a_seq n) u₁ lam₁ ∧
        IsNormalizedGroundState (combinedNonlin μ q p) (combinedEnergy μ q p) (a_seq n) u₁ ∧
        IsNormalizedSolution (combinedNonlin μ q p) (a_seq n) u₂ lam₂) := by
  have ha₀ : 0 < combinedMassThreshold μ q p := combinedMassThreshold_pos hμ hq2 hq hp10
  refine ⟨ha₀, fun a ha ↦ exists_local_ground_state_combined hμ hq2 hq hp10 hp6 ha, ?_⟩
  let S : Type := {r : ℝ // r ∈ Ioo 0 (combinedMassThreshold μ q p) ∧ combinedPosSolData μ q p r}
  have h0 : ∃ r : S, True := by
    obtain ⟨b, u, lam, hb, hu_ne, hlam, hE, hsol⟩ := exists_second_solution_le_combined hμ hq2 hq
      hp10 hp6 ⟨half_pos ha₀, half_lt_self ha₀⟩
    exact ⟨⟨b, ⟨hb.1, hb.2.trans_lt (half_lt_self ha₀)⟩, u, lam, hu_ne, hlam, hE, hsol⟩, trivial⟩
  have hstep (n : ℕ) (x : S) :
      ∃ y : S, y.1 ≤ min (1 / ((n : ℝ) + 2)) (x.1 / 2) := by
    let ub : ℝ := min (1 / ((n : ℝ) + 2)) (x.1 / 2)
    have hub_pos : 0 < ub := lt_min (by positivity) (half_pos x.2.1.1)
    have hub_lt : ub < combinedMassThreshold μ q p :=
      (min_le_right _ _).trans_lt ((half_lt_self x.2.1.1).trans x.2.1.2)
    obtain ⟨b, u, lam, hb, hu_ne, hlam, hE, hsol⟩ :=
      exists_second_solution_le_combined hμ hq2 hq hp10 hp6 ⟨hub_pos, hub_lt⟩
    exact ⟨⟨b, ⟨hb.1, hb.2.trans_lt hub_lt⟩, u, lam, hu_ne, hlam, hE, hsol⟩, hb.2⟩
  let seq : ℕ → S := Nat.rec h0.choose fun n prev ↦ (hstep n prev).choose
  let a_seq : ℕ → ℝ := fun n ↦ (seq n).1
  have ha_mem (n : ℕ) : a_seq n ∈ Ioo 0 (combinedMassThreshold μ q p) := (seq n).2.1
  have ha_step (n : ℕ) : a_seq (n + 1) ≤ min (1 / ((n : ℝ) + 2)) (a_seq n / 2) :=
    (hstep n (seq n)).choose_spec
  have ha_anti : StrictAnti a_seq := strictAnti_nat_of_succ_lt fun n ↦
    (ha_step n).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (ha_mem n).1))
  have ha_lim_shift : Tendsto (fun n ↦ a_seq (n + 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_add_atTop_iff_nat 1).2
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop
          (𝓝 0))
      exact h.congr fun n ↦ by push_cast; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun n ↦ (ha_mem (n + 1)).1.le) fun n ↦ (ha_step n).trans (min_le_left _ _)
  have ha_lim : Tendsto a_seq atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).1 ha_lim_shift
  refine ⟨a_seq, ha_mem, ha_step, ha_anti, ha_lim, fun n ↦ ?_⟩
  obtain ⟨u₁, lam₁, _, hlam₁, _, hE₁, hsol₁, hgs₁⟩ :=
    exists_local_ground_state_combined hμ hq2 hq hp10 hp6 (ha_mem n)
  obtain ⟨u₂, lam₂, _, hlam₂, hE₂, hsol₂⟩ := (seq n).2.2
  have hne : u₁ ≠ u₂ := fun heq ↦ by linarith [heq ▸ hE₁]
  exact ⟨u₁, u₂, lam₁, lam₂, hne, hlam₁, hlam₂, hE₁, hE₂, hsol₁, hgs₁, hsol₂⟩

/-- **Theorem 1.4** (`\label{Th3}`, lines 309--312): for `0 < μ` and `2 < q < 10 / 3 < p < 6`,
there exists `a₀ > 0` such that for every `a ∈ (0, a₀)` problem `\eqref{Equation}` admits a
negative-energy normalized ground state `(u, λ)` with `λ < 0`, and there exists a sequence
`(a_n) ⊂ (0, a₀)` with `a_n → 0` such that problem `\eqref{Equation}` at mass `a_n` admits a
second normalized solution with positive energy and negative multiplier under standard Lean
axioms. -/
theorem exists_normalized_solutions_combined {μ q p : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6) :
    ∃ a₀ : ℝ, 0 < a₀ ∧
      (∀ a ∈ Ioo 0 a₀, ∃ (u : PlanarKPEnergy) (lam : ℝ),
        lam < 0 ∧ combinedEnergy μ q p u < 0 ∧
        IsNormalizedSolution (combinedNonlin μ q p) a u lam ∧
        IsNormalizedGroundState (combinedNonlin μ q p) (combinedEnergy μ q p) a u) ∧
      (∃ a_seq : ℕ → ℝ,
        (∀ n, a_seq n ∈ Ioo 0 a₀) ∧ Tendsto a_seq atTop (𝓝 0) ∧
        ∀ n, ∃ (u₁ u₂ : PlanarKPEnergy) (lam₁ lam₂ : ℝ),
          u₁ ≠ u₂ ∧ lam₁ < 0 ∧ lam₂ < 0 ∧
          combinedEnergy μ q p u₁ < 0 ∧ 0 < combinedEnergy μ q p u₂ ∧
          IsNormalizedSolution (combinedNonlin μ q p) (a_seq n) u₁ lam₁ ∧
          IsNormalizedGroundState (combinedNonlin μ q p) (combinedEnergy μ q p) (a_seq n) u₁ ∧
          IsNormalizedSolution (combinedNonlin μ q p) (a_seq n) u₂ lam₂) := by
  obtain ⟨ha₀, hpart1, a_seq, ha_mem, _, _, ha_lim, hpart2⟩ :=
    exists_second_solution_seq_combined hμ hq2 hq hp10 hp6
  refine ⟨combinedMassThreshold μ q p, ha₀, fun a ha ↦ ?_,
    ⟨a_seq, ha_mem, ha_lim, hpart2⟩⟩
  obtain ⟨u, lam, _, hlam, _, hE, hsol, hgs⟩ := hpart1 a ha
  exact ⟨u, lam, hlam, hE, hsol, hgs⟩

/-! ### Joint Non-Vacuity Verification -/

/-- Joint intended-domain non-vacuity witness instantiating `exists_second_solution_seq_combined`
at `μ = 1`, `q = 3 ∈ (2, 10 / 3)`, and `p = 4 ∈ (10 / 3, 6)` on `TauCeti.PlanarKPEnergy` under
standard Lean axioms. -/
theorem combined_nonvacuity_witness :
    let a₀ := combinedMassThreshold 1 3 4
    let a₁ := a₀ / 2
    0 < a₀ ∧ a₁ ∈ Ioo 0 a₀ ∧
    (∃ (u : PlanarKPEnergy) (lam : ℝ),
      u ∈ localBasin 1 3 4 a₁ ∧ lam < 0 ∧
      combinedEnergy 1 3 4 u = localMinLevel 1 3 4 a₁ ∧
      combinedEnergy 1 3 4 u < 0 ∧
      IsNormalizedSolution (combinedNonlin 1 3 4) a₁ u lam ∧
      IsNormalizedGroundState (combinedNonlin 1 3 4) (combinedEnergy 1 3 4) a₁ u) ∧
    (∃ a_seq : ℕ → ℝ,
      (∀ n, a_seq n ∈ Ioo 0 a₀) ∧ StrictAnti a_seq ∧ Tendsto a_seq atTop (𝓝 0) ∧
      ∀ n, ∃ (u₁ u₂ : PlanarKPEnergy) (lam₁ lam₂ : ℝ),
        u₁ ≠ u₂ ∧ lam₁ < 0 ∧ lam₂ < 0 ∧
        combinedEnergy 1 3 4 u₁ < 0 ∧ 0 < combinedEnergy 1 3 4 u₂ ∧
        IsNormalizedSolution (combinedNonlin 1 3 4) (a_seq n) u₁ lam₁ ∧
        IsNormalizedGroundState (combinedNonlin 1 3 4) (combinedEnergy 1 3 4) (a_seq n) u₁ ∧
        IsNormalizedSolution (combinedNonlin 1 3 4) (a_seq n) u₂ lam₂) := by
  intro a₀ a₁
  obtain ⟨ha₀, hpart1, a_seq, ha_mem, _, ha_anti, ha_lim, hpart2⟩ :=
    exists_second_solution_seq_combined (μ := 1) (q := 3) (p := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha₁ : a₁ ∈ Ioo 0 a₀ := ⟨half_pos ha₀, half_lt_self ha₀⟩
  exact ⟨ha₀, ha₁, hpart1 a₁ ha₁, ⟨a_seq, ha_mem, ha_anti, ha_lim, hpart2⟩⟩

end Papers.arxiv_2506_04967
