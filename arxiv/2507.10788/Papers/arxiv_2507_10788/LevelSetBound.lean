module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "A note on the Muckenhoupt class $A_1(\mathbb{R})$", arXiv:2507.10788,
   https://arxiv.org/abs/2507.10788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10788.Basic

import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Superlevel Sets of the Hardy–Littlewood Maximal Function on $(0, 1)$

This module formalizes the superlevel sets $E_\lambda = \{x \in (0, 1) : \mathcal{M}\varphi(x) >
\lambda\}$ of the interval Hardy–Littlewood maximal operator on $(0, 1)$, their decomposition
into at most countably many disjoint open intervals, and the level-set integral bound
$\int_{E_\lambda} \varphi(x)\,dx \le \lambda |E_\lambda|$ for $\lambda \ge \int_0^1 \varphi$.

## Main declarations

* `Papers.arxiv_2507_10788.superlevelSet`: the superlevel set
  $E_\lambda = \{x \in (0, 1) : \mathcal{M}\varphi(x) > \lambda\}$.
* `Papers.arxiv_2507_10788.superlevelSet_eq_Ioo_of_lt_integral`: $E_\lambda = (0, 1)$ whenever
  $0 < \lambda < \int_0^1 \varphi$.
* `Papers.arxiv_2507_10788.isOpen_superlevelSet`: openness of $E_\lambda$ in $\mathbb{R}$.
* `Papers.arxiv_2507_10788.connectedComponentIn_eq_Ioo_csInf_csSup`,
  `Papers.arxiv_2507_10788.endpoint_notMem_of_connectedComponentIn_ne_Ioo`,
  `Papers.arxiv_2507_10788.countable_connectedComponentIn_image`: connected-component
  decomposition of an open subset $U \subseteq (0, 1)$ into countably many disjoint open
  intervals whose interior endpoints lie outside $U$.
* `Papers.arxiv_2507_10788.setIntegral_superlevelSet_le`,
  `Papers.arxiv_2507_10788.lintegral_superlevelSet_le`: the level-set integral inequality
  $\int_{E_\lambda} \varphi \le \lambda |E_\lambda|$ for $\lambda \ge \int_0^1 \varphi$.

## Source correspondence

* `weights.tex` (`arXiv:2507.10788`): Section 2, `\label{eq:2p1}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_10788

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

public section

/-! ### 1. Superlevel Sets of `unitMaximalFunction` -/

section SuperlevelSet

/-- The superlevel set $E_\lambda = \{x \in (0, 1) : \mathcal{M}\varphi(x) > \lambda\}$ of the
Hardy–Littlewood maximal function on $(0, 1)$. -/
@[expose] noncomputable def superlevelSet (φ : ℝ → ℝ) (lam : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ENNReal.ofReal lam < unitMaximalFunction φ x}

/-- Definitional unfolding of `superlevelSet`. -/
theorem superlevelSet_def (φ : ℝ → ℝ) (lam : ℝ) :
    superlevelSet φ lam =
      {x ∈ Ioo (0 : ℝ) 1 | ENNReal.ofReal lam < unitMaximalFunction φ x} := rfl

/-- Membership characterization for `superlevelSet`. -/
@[simp, grind =]
theorem mem_superlevelSet_iff {φ : ℝ → ℝ} {lam x : ℝ} :
    x ∈ superlevelSet φ lam ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ ENNReal.ofReal lam < unitMaximalFunction φ x := Iff.rfl

/-- Every superlevel set $E_\lambda$ is contained in $(0, 1)$. -/
theorem superlevelSet_subset_Ioo (φ : ℝ → ℝ) (lam : ℝ) :
    superlevelSet φ lam ⊆ Ioo (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

private lemma setLAverage_enorm_Ioo_eq_ofReal {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo a b, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo a b)) :
    (⨍⁻ x in Ioo a b, ‖φ x‖ₑ) = ENNReal.ofReal (⨍ x in Ioo a b, φ x) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hvol_univ : (volume.restrict (Ioo a b)) univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  have hreal_univ : volume.real (Ioo a b) = b - a := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba_pos.le]
  have hae : ∀ᵐ x ∂volume.restrict (Ioo a b), ‖φ x‖ₑ = ENNReal.ofReal (φ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nonneg x hx)]
  have hlint : (∫⁻ x in Ioo a b, ‖φ x‖ₑ) = ENNReal.ofReal (∫ x in Ioo a b, φ x) := by
    rw [lintegral_congr_ae hae, ofReal_integral_eq_lintegral_ofReal hφ_int]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hφ_nonneg x hx
  rw [laverage_eq, setAverage_eq, hvol_univ, hreal_univ, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hba_pos.le), ENNReal.ofReal_inv_of_pos hba_pos,
    hlint, div_eq_mul_inv, mul_comm]

/-- When $0 < \lambda < \int_0^1 \varphi(x)\,dx$, the superlevel set $E_\lambda$ is all of
$(0, 1)$. -/
theorem superlevelSet_eq_Ioo_of_lt_integral {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < ∫ x in Ioo (0 : ℝ) 1, φ x) :
    superlevelSet φ lam = Ioo (0 : ℝ) 1 := by
  refine Subset.antisymm (superlevelSet_subset_Ioo φ lam) fun x hx ↦ ⟨hx, ?_⟩
  have havg_eq : (⨍ y in Ioo (0 : ℝ) 1, φ y) = ∫ y in Ioo (0 : ℝ) 1, φ y := by
    rw [setAverage_eq, Measure.real, Real.volume_Ioo]
    simp
  have hint_pos : 0 < ∫ y in Ioo (0 : ℝ) 1, φ y := hlam_pos.trans hlam_lt
  calc ENNReal.ofReal lam
      < ENNReal.ofReal (∫ y in Ioo (0 : ℝ) 1, φ y) :=
        (ENNReal.ofReal_lt_ofReal_iff hint_pos).mpr hlam_lt
    _ = ENNReal.ofReal (⨍ y in Ioo (0 : ℝ) 1, φ y) := by rw [havg_eq]
    _ = ⨍⁻ y in Ioo (0 : ℝ) 1, ‖φ y‖ₑ :=
        (setLAverage_enorm_Ioo_eq_ofReal zero_lt_one hφ_nonneg hφ_int).symm
    _ ≤ unitMaximalFunction φ x :=
        setLAverage_Ioo_le_intervalMaximalFunction zero_lt_one Subset.rfl hx

/-- Every superlevel set $E_\lambda$ is open in $\mathbb{R}$. -/
theorem isOpen_superlevelSet (φ : ℝ → ℝ) (lam : ℝ) :
    IsOpen (superlevelSet φ lam) := by
  have heq : superlevelSet φ lam =
      Ioo (0 : ℝ) 1 ∩ {x : ℝ | ENNReal.ofReal lam <
        TauCeti.uncenteredMaximalFunction (volume.restrict (Ioo (0 : ℝ) 1)) φ x} := by
    ext x
    simp only [mem_superlevelSet_iff, mem_inter_iff, mem_ofPred_eq]
    refine and_congr_right fun hx ↦ ?_
    exact iff_of_eq (congrArg (ENNReal.ofReal lam < ·)
      (intervalMaximalFunction_Ioo_eq_uncenteredMaximalFunction φ hx))
  rw [heq]
  exact isOpen_Ioo.inter
    ((TauCeti.lowerSemicontinuous_uncenteredMaximalFunction
      (volume.restrict (Ioo (0 : ℝ) 1)) φ).isOpen_preimage (ENNReal.ofReal lam))

/-- Every superlevel set $E_\lambda$ is Borel measurable. -/
theorem measurableSet_superlevelSet (φ : ℝ → ℝ) (lam : ℝ) :
    MeasurableSet (superlevelSet φ lam) :=
  (isOpen_superlevelSet φ lam).measurableSet

end SuperlevelSet

/-! ### 2. Connected Component Decomposition of Open Subsets of `(0, 1)` -/

section OpenComponentDecomposition

private lemma csInf_notMem_of_isOpen {C : Set ℝ} (hC_open : IsOpen C) (hC_bdd : BddBelow C) :
    sInf C ∉ C := by
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open (sInf C) hmem
  have hsub_mem : sInf C - ε / 2 ∈ C := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have : |sInf C - ε / 2 - sInf C| = ε / 2 := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  linarith [csInf_le hC_bdd hsub_mem]

private lemma csSup_notMem_of_isOpen {C : Set ℝ} (hC_open : IsOpen C) (hC_bdd : BddAbove C) :
    sSup C ∉ C := by
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open (sSup C) hmem
  have hadd_mem : sSup C + ε / 2 ∈ C := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have : |sSup C + ε / 2 - sSup C| = ε / 2 := by
      rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  linarith [le_csSup hC_bdd hadd_mem]

/-- Every connected component $C = \mathrm{connectedComponentIn}\;U\;x$ of an open subset
$U \subseteq (0, 1)$ is a non-empty open interval $(\inf C, \sup C)$ with
$0 \le \inf C < \sup C \le 1$. -/
theorem connectedComponentIn_eq_Ioo_csInf_csSup {U : Set ℝ} (hU_open : IsOpen U)
    (hU_sub : U ⊆ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ U) :
    let C := connectedComponentIn U x
    C = Ioo (sInf C) (sSup C) ∧ 0 ≤ sInf C ∧ sInf C < sSup C ∧ sSup C ≤ 1 := by
  intro C
  have hC_open : IsOpen C := hU_open.connectedComponentIn
  have hC_ne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hC_conn : IsConnected C := ⟨hC_ne, isPreconnected_connectedComponentIn⟩
  have hC_sub_Ioo : C ⊆ Ioo (0 : ℝ) 1 := (connectedComponentIn_subset U x).trans hU_sub
  have hC_bddBelow : BddBelow C := ⟨0, fun y hy ↦ (hC_sub_Ioo hy).1.le⟩
  have hC_bddAbove : BddAbove C := ⟨1, fun y hy ↦ (hC_sub_Ioo hy).2.le⟩
  have hC_eq : C = Ioo (sInf C) (sSup C) := by
    refine Subset.antisymm ?_ (hC_conn.Ioo_csInf_csSup_subset hC_bddBelow hC_bddAbove)
    intro y hy
    have hy_icc : y ∈ Icc (sInf C) (sSup C) := subset_Icc_csInf_csSup hC_bddBelow hC_bddAbove hy
    refine ⟨lt_of_le_of_ne hy_icc.1 ?_, lt_of_le_of_ne hy_icc.2 ?_⟩
    · rintro rfl
      exact csInf_notMem_of_isOpen hC_open hC_bddBelow hy
    · rintro rfl
      exact csSup_notMem_of_isOpen hC_open hC_bddAbove hy
  have hx_ioo : x ∈ Ioo (sInf C) (sSup C) := hC_eq ▸ mem_connectedComponentIn hx
  refine ⟨hC_eq, le_csInf hC_ne fun y hy ↦ (hC_sub_Ioo hy).1.le, hx_ioo.1.trans hx_ioo.2,
    csSup_le hC_ne fun y hy ↦ (hC_sub_Ioo hy).2.le⟩

/-- If a connected component $C$ of an open set $U \subseteq (0, 1)$ is not all of $(0, 1)$, then
at least one endpoint of $C$ lies in $(0, 1) \setminus U$. -/
theorem endpoint_notMem_of_connectedComponentIn_ne_Ioo {U : Set ℝ} (hU_open : IsOpen U)
    (hU_sub : U ⊆ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ U)
    (hne : connectedComponentIn U x ≠ Ioo (0 : ℝ) 1) :
    (0 < sInf (connectedComponentIn U x) ∧
        sInf (connectedComponentIn U x) ∈ Ioo (0 : ℝ) 1 \ U) ∨
      (sSup (connectedComponentIn U x) < 1 ∧
        sSup (connectedComponentIn U x) ∈ Ioo (0 : ℝ) 1 \ U) := by
  let C := connectedComponentIn U x
  change C ≠ Ioo (0 : ℝ) 1 at hne
  change (0 < sInf C ∧ sInf C ∈ Ioo (0 : ℝ) 1 \ U) ∨ (sSup C < 1 ∧ sSup C ∈ Ioo (0 : ℝ) 1 \ U)
  obtain ⟨hC_eq, ha0, hab, hb1⟩ :
      C = Ioo (sInf C) (sSup C) ∧ 0 ≤ sInf C ∧ sInf C < sSup C ∧ sSup C ≤ 1 :=
    connectedComponentIn_eq_Ioo_csInf_csSup hU_open hU_sub hx
  have hnot_both : ¬ (sInf C = 0 ∧ sSup C = 1) := by
    rintro ⟨ha, hb⟩
    exact hne (by rw [hC_eq, ha, hb])
  rcases ha0.eq_or_lt with ha_eq | ha_pos
  · right
    have hb_lt : sSup C < 1 := lt_of_le_of_ne hb1 fun hb_eq ↦ hnot_both ⟨ha_eq.symm, hb_eq⟩
    refine ⟨hb_lt, ⟨lt_of_le_of_lt ha0 hab, hb_lt⟩, fun hbU ↦ ?_⟩
    let Cb := connectedComponentIn U (sSup C)
    have hCb_open : IsOpen Cb := hU_open.connectedComponentIn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCb_open (sSup C) (mem_connectedComponentIn hbU)
    let y : ℝ := max ((sInf C + sSup C) / 2) (sSup C - ε / 2)
    have hy_gt : sInf C < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hy_lt : y < sSup C := max_lt (by linarith) (by linarith)
    have hyC : y ∈ C := by rw [hC_eq]; exact ⟨hy_gt, hy_lt⟩
    have hyCb : y ∈ Cb := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt), neg_sub]
      have : sSup C - ε / 2 ≤ y := le_max_right _ _
      linarith
    have hCb_eq_C : Cb = C :=
      (connectedComponentIn_eq hyCb).trans (connectedComponentIn_eq hyC).symm
    have hbC : sSup C ∈ C := by
      have hbCb : sSup C ∈ Cb := mem_connectedComponentIn hbU
      rwa [hCb_eq_C] at hbCb
    have hbC' : sSup C ∈ Ioo (sInf C) (sSup C) := by rwa [← hC_eq]
    exact lt_irrefl (sSup C) hbC'.2
  · left
    refine ⟨ha_pos, ⟨ha_pos, hab.trans_le hb1⟩, fun haU ↦ ?_⟩
    let Ca := connectedComponentIn U (sInf C)
    have hCa_open : IsOpen Ca := hU_open.connectedComponentIn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCa_open (sInf C) (mem_connectedComponentIn haU)
    let y : ℝ := min ((sInf C + sSup C) / 2) (sInf C + ε / 2)
    have hy_gt : sInf C < y := lt_min (by linarith) (by linarith)
    have hy_lt : y < sSup C := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hyC : y ∈ C := by rw [hC_eq]; exact ⟨hy_gt, hy_lt⟩
    have hyCa : y ∈ Ca := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
      have : y ≤ sInf C + ε / 2 := min_le_right _ _
      linarith
    have hCa_eq_C : Ca = C :=
      (connectedComponentIn_eq hyCa).trans (connectedComponentIn_eq hyC).symm
    have haC : sInf C ∈ C := by
      have haCa : sInf C ∈ Ca := mem_connectedComponentIn haU
      rwa [hCa_eq_C] at haCa
    have haC' : sInf C ∈ Ioo (sInf C) (sSup C) := by rwa [← hC_eq]
    exact lt_irrefl (sInf C) haC'.1

/-- Distinct connected components of `U` are disjoint. -/
theorem pairwiseDisjoint_connectedComponentIn_image (U : Set ℝ) :
    (connectedComponentIn U '' U).PairwiseDisjoint id := by
  rintro C₁ ⟨x₁, _, rfl⟩ C₂ ⟨x₂, _, rfl⟩ hne
  dsimp only [Function.onFun, id_eq]
  rw [disjoint_left]
  intro z hz₁ hz₂
  exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)

/-- Every subset `U ⊆ ℝ` is the union of its connected components. -/
theorem sUnion_connectedComponentIn_image (U : Set ℝ) :
    ⋃₀ (connectedComponentIn U '' U) = U := by
  ext z
  simp only [mem_sUnion, mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨x, _, hz⟩ ↦ connectedComponentIn_subset U x hz,
    fun hz ↦ ⟨z, hz, mem_connectedComponentIn hz⟩⟩

/-- An open subset $U \subseteq (0, 1)$ has at most countably many connected components. -/
theorem countable_connectedComponentIn_image {U : Set ℝ} (hU_open : IsOpen U)
    (hU_sub : U ⊆ Ioo (0 : ℝ) 1) :
    (connectedComponentIn U '' U).Countable := by
  have hex : ∀ C : connectedComponentIn U '' U, ∃ q : ℚ, (q : ℝ) ∈ (C : Set ℝ) := by
    rintro ⟨C, x, hx, rfl⟩
    obtain ⟨hC_eq, _, hab, _⟩ := connectedComponentIn_eq_Ioo_csInf_csSup hU_open hU_sub hx
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
    dsimp only
    rw [hC_eq]
    exact ⟨q, hqa, hqb⟩
  classical
  let f : connectedComponentIn U '' U → ℚ := fun C ↦ Classical.choose (hex C)
  have hf_mem : ∀ C : connectedComponentIn U '' U, (f C : ℝ) ∈ (C : Set ℝ) :=
    fun C ↦ Classical.choose_spec (hex C)
  have hf_inj : Function.Injective f := by
    intro C₁ C₂ hq
    by_contra hne
    have hdisj : Disjoint (C₁ : Set ℝ) (C₂ : Set ℝ) :=
      pairwiseDisjoint_connectedComponentIn_image U C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr hne)
    exact disjoint_left.mp hdisj (hf_mem C₁) (hq ▸ hf_mem C₂)
  exact hf_inj.countable

end OpenComponentDecomposition

/-! ### 3. Interval Expansion Bound and Superlevel Inequality `\eqref{eq:2p1}` -/

section LevelSetInequality

private lemma setIntegral_Ioo_le_of_enlarged_notMem {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    {lam a b a' b' z : ℝ} (hlam_pos : 0 < lam)
    (ha' : 0 ≤ a') (ha'b' : a' < b') (hb' : b' ≤ 1)
    (hsub_ab : Ioo a b ⊆ Ioo a' b') (hz : z ∈ Ioo a' b') (hz_not : z ∉ superlevelSet φ lam) :
    (∫ x in Ioo a b, φ x) ≤ lam * (b' - a') := by
  have hsub_Ioo : Ioo a' b' ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha' hb'
  have hz_Ioo : z ∈ Ioo (0 : ℝ) 1 := hsub_Ioo hz
  have hmax_le : unitMaximalFunction φ z ≤ ENNReal.ofReal lam := by
    by_contra hlt
    push Not at hlt
    exact hz_not ⟨hz_Ioo, hlt⟩
  have havg_enn : ENNReal.ofReal (⨍ x in Ioo a' b', φ x) ≤ ENNReal.ofReal lam := by
    rw [← setLAverage_enorm_Ioo_eq_ofReal ha'b'
      (fun x hx ↦ hφ_nonneg x (hsub_Ioo hx)) (hφ_int.mono_set hsub_Ioo)]
    exact (setLAverage_Ioo_le_intervalMaximalFunction ha'b' hsub_Ioo hz).trans hmax_le
  have havg_le : (⨍ x in Ioo a' b', φ x) ≤ lam :=
    (ENNReal.ofReal_le_ofReal_iff hlam_pos.le).mp havg_enn
  have hb'a'_pos : 0 < b' - a' := sub_pos.mpr ha'b'
  have hint_le : (∫ x in Ioo a' b', φ x) ≤ lam * (b' - a') := by
    rw [setAverage_eq, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal hb'a'_pos.le] at havg_le
    exact ((inv_mul_le_iff₀ hb'a'_pos).mp havg_le).trans_eq (mul_comm _ _)
  have hint_mono : (∫ x in Ioo a b, φ x) ≤ ∫ x in Ioo a' b', φ x := by
    refine setIntegral_mono_set (hφ_int.mono_set hsub_Ioo) ?_ (Eventually.of_forall hsub_ab)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx ↦ hφ_nonneg x (hsub_Ioo hx)
  exact hint_mono.trans hint_le

/-- If $(a, b) \subseteq (0, 1)$ has an interior boundary endpoint $a \in (0, 1) \setminus
E_\lambda$ or $b \in (0, 1) \setminus E_\lambda$, then expanding $(a, b)$ slightly to include
that endpoint yields $\int_a^b \varphi(x)\,dx \le \lambda (b - a)$. -/
theorem setIntegral_Ioo_le_of_endpoint_notMem_superlevelSet {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    {lam a b : ℝ} (hlam_pos : 0 < lam) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hend : (0 < a ∧ a ∉ superlevelSet φ lam) ∨ (b < 1 ∧ b ∉ superlevelSet φ lam)) :
    (∫ x in Ioo a b, φ x) ≤ lam * (b - a) := by
  rcases hend with ⟨ha_pos, ha_not⟩ | ⟨hb_lt, hb_not⟩
  · have hbound : ∀ n : ℕ, (∫ x in Ioo a b, φ x) ≤ lam * (b - (a - a / (n + 2 : ℝ))) := by
      intro n
      have hn_pos : (0 : ℝ) < n + 2 := by positivity
      have hstep_pos : 0 < a / (n + 2 : ℝ) := div_pos ha_pos hn_pos
      have hstep_lt : a / (n + 2 : ℝ) < a := div_lt_self ha_pos (by linarith)
      let a' : ℝ := a - a / (n + 2 : ℝ)
      have ha'0 : 0 ≤ a' := by dsimp [a']; linarith
      have ha'a : a' < a := by dsimp [a']; linarith
      exact setIntegral_Ioo_le_of_enlarged_notMem hφ_nonneg hφ_int hlam_pos
        ha'0 (ha'a.trans hab) hb (Ioo_subset_Ioo ha'a.le le_rfl) ⟨ha'a, hab⟩ ha_not
    have htend : Tendsto (fun n : ℕ ↦ lam * (b - (a - a / (n + 2 : ℝ)))) atTop
        (𝓝 (lam * (b - a))) := by
      have h0 : Tendsto (fun n : ℕ ↦ a / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlen : Tendsto (fun n : ℕ ↦ b - (a - a / (n + 2 : ℝ))) atTop (𝓝 (b - a)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.sub h0)
      exact tendsto_const_nhds.mul hlen
    exact ge_of_tendsto' htend hbound
  · have hbound : ∀ n : ℕ,
        (∫ x in Ioo a b, φ x) ≤ lam * (b + (1 - b) / (n + 2 : ℝ) - a) := by
      intro n
      have h1b_pos : 0 < 1 - b := sub_pos.mpr hb_lt
      have hn_pos : (0 : ℝ) < n + 2 := by positivity
      have hstep_pos : 0 < (1 - b) / (n + 2 : ℝ) := div_pos h1b_pos hn_pos
      have hstep_lt : (1 - b) / (n + 2 : ℝ) < 1 - b := div_lt_self h1b_pos (by linarith)
      let b' : ℝ := b + (1 - b) / (n + 2 : ℝ)
      have hbb' : b < b' := by dsimp [b']; linarith
      have hb'1 : b' ≤ 1 := by dsimp [b']; linarith
      exact setIntegral_Ioo_le_of_enlarged_notMem hφ_nonneg hφ_int hlam_pos
        ha (hab.trans hbb') hb'1 (Ioo_subset_Ioo le_rfl hbb'.le) ⟨hab, hbb'⟩ hb_not
    have htend : Tendsto (fun n : ℕ ↦ lam * (b + (1 - b) / (n + 2 : ℝ) - a)) atTop
        (𝓝 (lam * (b - a))) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 - b) / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlen : Tendsto (fun n : ℕ ↦ b + (1 - b) / (n + 2 : ℝ) - a) atTop (𝓝 (b - a)) := by
        simpa using (tendsto_const_nhds.add h0).sub tendsto_const_nhds
      exact tendsto_const_nhds.mul hlen
    exact ge_of_tendsto' htend hbound

/-- On any connected component $C \ne (0, 1)$ of $E_\lambda$, the integral of $\varphi$ satisfies
$\int_C \varphi(x)\,dx \le \lambda |C|$. -/
theorem setIntegral_connectedComponentIn_superlevelSet_le {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    {lam x : ℝ} (hlam_pos : 0 < lam) (hx : x ∈ superlevelSet φ lam)
    (hne : connectedComponentIn (superlevelSet φ lam) x ≠ Ioo (0 : ℝ) 1) :
    (∫ y in connectedComponentIn (superlevelSet φ lam) x, φ y) ≤
      lam * volume.real (connectedComponentIn (superlevelSet φ lam) x) := by
  let U := superlevelSet φ lam
  let C := connectedComponentIn U x
  change C ≠ Ioo (0 : ℝ) 1 at hne
  change (∫ y in C, φ y) ≤ lam * volume.real C
  have hU_open : IsOpen U := isOpen_superlevelSet φ lam
  have hU_sub : U ⊆ Ioo (0 : ℝ) 1 := superlevelSet_subset_Ioo φ lam
  obtain ⟨hC_eq, ha0, hab, hb1⟩ :
      C = Ioo (sInf C) (sSup C) ∧ 0 ≤ sInf C ∧ sInf C < sSup C ∧ sSup C ≤ 1 :=
    connectedComponentIn_eq_Ioo_csInf_csSup hU_open hU_sub hx
  have hend := endpoint_notMem_of_connectedComponentIn_ne_Ioo hU_open hU_sub hx hne
  have hend' : (0 < sInf C ∧ sInf C ∉ U) ∨ (sSup C < 1 ∧ sSup C ∉ U) := by
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2.2⟩
    · exact Or.inr ⟨h1, h2.2⟩
  have hvol : volume.real C = sSup C - sInf C := by
    have hvol0 : volume.real C = volume.real (Ioo (sInf C) (sSup C)) := congrArg volume.real hC_eq
    rw [hvol0, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  rw [hvol]
  have hgoal : (∫ y in Ioo (sInf C) (sSup C), φ y) ≤ lam * (sSup C - sInf C) :=
    setIntegral_Ioo_le_of_endpoint_notMem_superlevelSet hφ_nonneg hφ_int hlam_pos
      ha0 hab hb1 hend'
  rwa [← hC_eq] at hgoal

/-- **Level-set integral inequality (`\eqref{eq:2p1}`)**: for every nonnegative integrable
function $\varphi$ on $(0, 1)$ and every $\lambda \ge \int_0^1 \varphi(x)\,dx$ with
$\lambda > 0$,
$$\int_{E_\lambda} \varphi(x)\,dx \le \lambda |E_\lambda|.$$ -/
theorem setIntegral_superlevelSet_le {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_ge : (∫ x in Ioo (0 : ℝ) 1, φ x) ≤ lam) :
    (∫ x in superlevelSet φ lam, φ x) ≤ lam * volume.real (superlevelSet φ lam) := by
  set U := superlevelSet φ lam
  have hU_open : IsOpen U := isOpen_superlevelSet φ lam
  have hU_sub : U ⊆ Ioo (0 : ℝ) 1 := superlevelSet_subset_Ioo φ lam
  by_cases hU_eq : U = Ioo (0 : ℝ) 1
  · rw [hU_eq, Measure.real, Real.volume_Ioo]
    simpa using hlam_ge
  · let 𝒞 := connectedComponentIn U '' U
    have h𝒞_count : Countable 𝒞 :=
      (countable_connectedComponentIn_image hU_open hU_sub).to_subtype
    have h𝒞_union : (⋃ C : 𝒞, (C : Set ℝ)) = U := by
      rw [← sUnion_eq_iUnion, sUnion_connectedComponentIn_image]
    have h𝒞_disj : Pairwise (fun C₁ C₂ : 𝒞 ↦ Disjoint (C₁ : Set ℝ) (C₂ : Set ℝ)) :=
      fun C₁ C₂ hne ↦ pairwiseDisjoint_connectedComponentIn_image U C₁.2 C₂.2
        (Subtype.coe_ne_coe.mpr hne)
    have h𝒞_meas : ∀ C : 𝒞, MeasurableSet (C : Set ℝ) := by
      rintro ⟨C, x, _, rfl⟩
      exact hU_open.connectedComponentIn.measurableSet
    have hU_int : IntegrableOn φ U := hφ_int.mono_set hU_sub
    have h_int_sum : HasSum (fun C : 𝒞 ↦ ∫ x in (C : Set ℝ), φ x) (∫ x in U, φ x) := by
      have h := hasSum_integral_iUnion h𝒞_meas h𝒞_disj (h𝒞_union.symm ▸ hU_int)
      rwa [h𝒞_union] at h
    have hvol_U : volume U = ∑' C : 𝒞, volume (C : Set ℝ) := by
      rw [← h𝒞_union, measure_iUnion h𝒞_disj h𝒞_meas]
    have hvol_U_ne_top : volume U ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono hU_sub)
    have hvol_C_ne_top : ∀ C : 𝒞, volume (C : Set ℝ) ≠ ⊤ :=
      fun C ↦ ne_top_of_le_ne_top hvol_U_ne_top (measure_mono (h𝒞_union ▸ subset_iUnion _ C))
    have hvol_sum : Summable (fun C : 𝒞 ↦ volume.real (C : Set ℝ)) := by
      refine ENNReal.summable_toReal ?_
      rw [← hvol_U]
      exact hvol_U_ne_top
    have hvol_real_eq : volume.real U = ∑' C : 𝒞, volume.real (C : Set ℝ) := by
      rw [Measure.real, hvol_U, ENNReal.tsum_toReal_eq hvol_C_ne_top]
      rfl
    have hterm_le : ∀ C : 𝒞, (∫ x in (C : Set ℝ), φ x) ≤ lam * volume.real (C : Set ℝ) := by
      rintro ⟨C, x, hxU, rfl⟩
      have hC_ne : connectedComponentIn U x ≠ Ioo (0 : ℝ) 1 := by
        intro hC_Ioo
        apply hU_eq
        refine Subset.antisymm hU_sub ?_
        rw [← hC_Ioo]
        exact connectedComponentIn_subset U x
      exact setIntegral_connectedComponentIn_superlevelSet_le hφ_nonneg hφ_int hlam_pos hxU hC_ne
    calc ∫ x in U, φ x
        = ∑' C : 𝒞, ∫ x in (C : Set ℝ), φ x := h_int_sum.tsum_eq.symm
      _ ≤ ∑' C : 𝒞, lam * volume.real (C : Set ℝ) :=
          h_int_sum.summable.tsum_le_tsum hterm_le (hvol_sum.mul_left lam)
      _ = lam * ∑' C : 𝒞, volume.real (C : Set ℝ) := tsum_mul_left
      _ = lam * volume.real U := by rw [← hvol_real_eq]

/-- Extended-nonnegative-real version of the level-set integral inequality (`\eqref{eq:2p1}`):
$$\int_{E_\lambda}^- \varphi(x)\,dx \le \lambda \cdot \mathrm{vol}(E_\lambda).$$ -/
theorem lintegral_superlevelSet_le {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_ge : (∫ x in Ioo (0 : ℝ) 1, φ x) ≤ lam) :
    (∫⁻ x in superlevelSet φ lam, ENNReal.ofReal (φ x)) ≤
      ENNReal.ofReal lam * volume (superlevelSet φ lam) := by
  have hU_sub : superlevelSet φ lam ⊆ Ioo (0 : ℝ) 1 := superlevelSet_subset_Ioo φ lam
  have hU_int : IntegrableOn φ (superlevelSet φ lam) := hφ_int.mono_set hU_sub
  have hU_nonneg : ∀ᵐ x ∂volume.restrict (superlevelSet φ lam), 0 ≤ φ x := by
    rw [ae_restrict_iff' (measurableSet_superlevelSet φ lam)]
    exact Eventually.of_forall fun x hx ↦ hφ_nonneg x (hU_sub hx)
  have hvol_ne_top : volume (superlevelSet φ lam) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono hU_sub)
  rw [← ofReal_integral_eq_lintegral_ofReal hU_int hU_nonneg]
  calc ENNReal.ofReal (∫ x in superlevelSet φ lam, φ x)
      ≤ ENNReal.ofReal (lam * volume.real (superlevelSet φ lam)) :=
        ENNReal.ofReal_le_ofReal (setIntegral_superlevelSet_le hφ_nonneg hφ_int hlam_pos hlam_ge)
    _ = ENNReal.ofReal lam * ENNReal.ofReal (volume.real (superlevelSet φ lam)) :=
        ENNReal.ofReal_mul hlam_pos.le
    _ = ENNReal.ofReal lam * volume (superlevelSet φ lam) := by
        rw [Measure.real, ENNReal.ofReal_toReal hvol_ne_top]

end LevelSetInequality

end

end Papers.arxiv_2507_10788
