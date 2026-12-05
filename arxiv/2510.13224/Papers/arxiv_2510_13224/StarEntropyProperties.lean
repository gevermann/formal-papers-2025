module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Expansiveness for
   flows on noncompact spaces", arXiv:2510.13224, https://arxiv.org/abs/2510.13224. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13224.Defs
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover

import Papers.arxiv_2510_13224.DowkerAndLemmas
import Papers.arxiv_2510_13224.MainTheorems
import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Properties of the Noncompact Entropy-Like Invariant `e*(ϕ)`

Formalization of Theorem 3 from *Expansiveness for flows on noncompact spaces*
(`arXiv:2510.13224`):
1. `starEntropy_eq_of_isConjugateFlows`: `e*(ϕ)` is invariant under topological conjugacy.
2. `starEntropy_eq_flowTopEntropy_of_compactSpace`: on a compact metric space `X`, `e*(ϕ) = e(ϕ)`.
3. `starEntropy_smul_time`: for `a > 0` and `φ_t = ϕ_{a t}`, `e*(φ) = a e*(ϕ)`.
4. `starEntropy_eq_iSup_varSpan`: Bowen-Dinaburg spanning-set characterization of `e*(ϕ)`.
5. `theorem_sa`: combined statement of Theorem 3.

## Main declarations

- `Papers.arxiv_2510_13224.timeRescaleFlow`: time-rescaled flow `t ↦ ϕ (a * t)`.
- `Papers.arxiv_2510_13224.starEntropy_eq_of_isConjugateFlows`: Theorem 3(1).
- `Papers.arxiv_2510_13224.starEntropy_eq_flowTopEntropy_of_compactSpace`: Theorem 3(2).
- `Papers.arxiv_2510_13224.flowTopEntropy_eq_akmEntropy`: equality of `e(ϕ)` with the
  Adler-Konheim-McAndrew open-cover topological entropy of `ϕ 1` on compact metric spaces.
- `Papers.arxiv_2510_13224.starEntropy_eq_akmEntropy_of_compactSpace`: Theorem 3(2) in terms of
  the Adler-Konheim-McAndrew open-cover topological entropy of `ϕ 1`.
- `Papers.arxiv_2510_13224.starEntropy_smul_time`: Theorem 3(3).
- `Papers.arxiv_2510_13224.starEntropy_eq_iSup_varSpan`: Theorem 3(4).
- `Papers.arxiv_2510_13224.theorem_sa`: combined statement of Theorem 3.

## Source correspondence

Corresponds to Theorem 3 in Sections 1 and 3 of
`expansiveness_flows_noncompact_spaces_arXiv1.tex` (`arXiv:2510.13224`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13224

open Set Filter Topology ENNReal EReal

/-! ### Time-rescaled flow definition and private helpers -/

/-- Time-rescaled flow `φ_t = ϕ_{a * t}` for `a : ℝ`. -/
def timeRescaleFlow {X : Type*} [TopologicalSpace X] (a : ℝ) (ϕ : Flow ℝ X) : Flow ℝ X where
  toFun t x := ϕ (a * t) x
  cont' := by fun_prop
  map_add' t s x := by rw [mul_add, ϕ.map_add]
  map_zero' x := by rw [mul_zero, ϕ.map_zero_apply]

section Helpers

private lemma varSepMaxcard_empty {X : Type*} [PseudoMetricSpace X]
    (ϕ : Flow ℝ X) (t : ℝ) (δ : PosContMap X) :
    varSepMaxcard ϕ t δ ∅ = 0 := by
  rw [varSepMaxcard_def]
  refine le_antisymm (iSup₂_le fun E hE ↦ ?_) bot_le
  have hE0 : E = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hE.1)
  simp [hE0]

private lemma starEntropyCompact_empty {X : Type*} [PseudoMetricSpace X] (ϕ : Flow ℝ X) :
    starEntropyCompact ϕ ∅ = ⊥ := by
  rw [starEntropyCompact_def]
  refine le_antisymm (iSup_le fun δ ↦ ?_) bot_le
  have hev : (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t δ ∅ : ℝ≥0∞) /
      ENNReal.ofReal (varMinScale ϕ t δ ∅)) / (t : EReal)) =ᶠ[atTop] fun _ ↦ (⊥ : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [varSepMaxcard_empty, ENat.toENNReal_zero, ENNReal.zero_div, ENNReal.log_zero,
      div_eq_mul_inv, ← EReal.coe_inv, EReal.bot_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ht))]
  rw [limsup_congr hev, limsup_const]

private lemma flow_iterate_one_apply {X : Type*} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (n : ℕ) (x : X) :
    (ϕ 1)^[n] x = ϕ (n : ℝ) x := by
  induction n with
  | zero => simp [ϕ.map_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_add_one, add_comm, ϕ.map_add]

private lemma pos_real_mul_le_iff (a : ℝ) (ha : 0 < a) (x y : EReal) :
    (a : EReal) * x ≤ y ↔ x ≤ ((a⁻¹ : ℝ) : EReal) * y := by
  induction x with
  | bot =>
    rw [mul_comm (a : EReal) ⊥, EReal.bot_mul_of_pos (EReal.coe_pos.mpr ha)]
    simp
  | top =>
    rw [mul_comm (a : EReal) ⊤, EReal.top_mul_of_pos (EReal.coe_pos.mpr ha)]
    induction y with
    | bot =>
      rw [mul_comm ((a⁻¹ : ℝ) : EReal) ⊥,
        EReal.bot_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ha))]
    | coe s =>
      rw [← EReal.coe_mul a⁻¹ s]
      simp only [top_le_iff, EReal.coe_ne_top]
    | top =>
      rw [mul_comm ((a⁻¹ : ℝ) : EReal) ⊤,
        EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ha))]
  | coe r =>
    induction y with
    | bot =>
      rw [← EReal.coe_mul a r, mul_comm ((a⁻¹ : ℝ) : EReal) ⊥,
        EReal.bot_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ha))]
      simp only [le_bot_iff, EReal.coe_ne_bot]
    | coe s =>
      rw [← EReal.coe_mul a r, ← EReal.coe_mul a⁻¹ s, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff]
      exact (le_inv_mul_iff₀ ha).symm
    | top =>
      rw [mul_comm ((a⁻¹ : ℝ) : EReal) ⊤,
        EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ha))]
      simp

private lemma pos_real_mul_iSup {ι : Sort*} (a : ℝ) (ha : 0 < a) (f : ι → EReal) :
    (a : EReal) * (⨆ i, f i) = ⨆ i, (a : EReal) * f i := by
  apply le_antisymm
  · rw [pos_real_mul_le_iff a ha]
    refine iSup_le fun i ↦ ?_
    rw [← pos_real_mul_le_iff a ha]
    exact le_iSup (fun j ↦ (a : EReal) * f j) i
  · refine iSup_le fun i ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_iSup f i) (EReal.coe_nonneg.mpr ha.le)

private lemma pos_real_mul_limsup_le {α : Type*} {l : Filter α} (a : ℝ) (ha : 0 < a)
    (f : α → EReal) :
    Filter.limsup (fun x ↦ (a : EReal) * f x) l ≤ (a : EReal) * Filter.limsup f l := by
  have hinv_eq : (((a⁻¹)⁻¹ : ℝ) : EReal) = (a : EReal) := by simp
  have hgal : ((a⁻¹ : ℝ) : EReal) * Filter.limsup (fun x ↦ (a : EReal) * f x) l ≤
      Filter.limsup f l := by
    conv_rhs => rw [Filter.limsup_eq]
    refine le_sInf fun c hc ↦ ?_
    have hle_ac : Filter.limsup (fun x ↦ (a : EReal) * f x) l ≤ (a : EReal) * c := by
      conv_lhs => rw [Filter.limsup_eq]
      refine sInf_le ?_
      filter_upwards [hc] with x hx
      exact mul_le_mul_of_nonneg_left hx (EReal.coe_nonneg.mpr ha.le)
    exact (pos_real_mul_le_iff a⁻¹ (inv_pos.mpr ha)
      (Filter.limsup (fun x ↦ (a : EReal) * f x) l) c).mpr (hinv_eq.symm ▸ hle_ac)
  have hres := (pos_real_mul_le_iff a⁻¹ (inv_pos.mpr ha)
    (Filter.limsup (fun x ↦ (a : EReal) * f x) l) (Filter.limsup f l)).mp hgal
  rwa [hinv_eq] at hres

private lemma tendsto_const_log_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ ENNReal.log (ENNReal.ofReal c) / (t : EReal)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun t : ℝ ↦ Real.log c / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hcast : Tendsto (fun t : ℝ ↦ ((Real.log c / t : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
  refine hcast.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  rw [ENNReal.log_ofReal_of_pos hc]
  rfl

end Helpers

/-! ### Theorem 3(1): topological conjugacy invariance of `e*(ϕ)` -/

section Item1

private lemma starEntropy_le_of_isConjugateFlows
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {ϕ : Flow ℝ X} {φ : Flow ℝ Y}
    (hconj : IsConjugateFlows ϕ φ) :
    starEntropy φ ≤ starEntropy ϕ := by
  classical
  obtain ⟨h, hcomm⟩ := hconj
  refine iSup₂_le fun K hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [starEntropyCompact_empty]
    exact bot_le
  have hhK_comp : IsCompact (h '' K) := hK.image h.continuous
  have hhK_ne : (h '' K).Nonempty := hKne.image h
  refine le_trans ?_ (le_iSup₂ (f := fun (L : Set X) (_ : IsCompact L) ↦ starEntropyCompact ϕ L)
    (h '' K) hhK_comp)
  rw [starEntropyCompact_def]
  refine iSup_le fun δ ↦ ?_
  obtain ⟨δ₁, hδ₁⟩ := exists_posCont_uniform_modulus_of_continuous h.symm.continuous δ
  let δhat : PosContMap X :=
    posContScale (1 / 2) (by norm_num) (posContMin δ₁ (posContComp δ ⟨h.symm, h.symm.continuous⟩))
  refine le_trans ?_ (le_iSup (fun γ : PosContMap X ↦ Filter.limsup
    (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t γ (h '' K) : ℝ≥0∞) /
      ENNReal.ofReal (varMinScale ϕ t γ (h '' K))) / (t : EReal)) Filter.atTop) δhat)
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hsep_le : (varSepMaxcard φ t δ K : ℝ≥0∞) ≤ varSepMaxcard ϕ t δhat (h '' K) := by
    refine ENat.toENNReal_mono ?_
    rw [varSepMaxcard_def]
    refine iSup₂_le fun E hE ↦ ?_
    let E' : Finset X := E.image h
    have hE'_sep : IsVarSeparated ϕ t δhat (h '' K) E' := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_image] at hx
        obtain ⟨y, hyE, rfl⟩ := hx
        exact Set.mem_image_of_mem h (hE.1 hyE)
      · intro x hx x' hx' hxx'
        rw [Finset.mem_coe, Finset.mem_image] at hx hx'
        obtain ⟨y, hyE, rfl⟩ := hx
        obtain ⟨y', hy'E, rfl⟩ := hx'
        have hyy' : y ≠ y' := fun heq ↦ hxx' (by rw [heq])
        obtain ⟨s, hs, hsep⟩ := hE.2 hyE hy'E hyy'
        refine ⟨s, hs, ?_⟩
        by_contra! hlt
        have hlt₁ : dist (ϕ s (h y)) (ϕ s (h y')) < δ₁.1 (ϕ s (h y)) := by
          have hle1 : δhat.1 (ϕ s (h y)) ≤ δ₁.1 (ϕ s (h y)) := by
            dsimp [δhat]
            have hpos := δ₁.2 (ϕ s (h y))
            have hmin := min_le_left (δ₁.1 (ϕ s (h y))) (δ.1 (h.symm (ϕ s (h y))))
            linarith
          exact lt_of_lt_of_le hlt hle1
        have hback := hδ₁ (ϕ s (h y)) (ϕ s (h y')) hlt₁
        rw [hcomm s y, hcomm s y', Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
          at hback
        linarith
    have hcard : E'.card = E.card := Finset.card_image_of_injective E h.injective
    rw [← hcard]
    exact le_iSup₂ (f := fun (F : Finset X) (_ : IsVarSeparated ϕ t δhat (h '' K) F) ↦
      (F.card : ℕ∞)) E' hE'_sep
  have hβ_le : varMinScale ϕ t δhat (h '' K) ≤ varMinScale φ t δ K := by
    refine le_csInf ((hKne.prod ⟨0, left_mem_Icc.mpr ht.le⟩).image _) fun _ ⟨p, hp, hpeq⟩ ↦ ?_
    rw [← hpeq]
    have h1 := varMinScale_le (ϕ := ϕ) (K := h '' K) δhat
      (Set.mem_image_of_mem h hp.1) hp.2
    rw [hcomm p.2 p.1] at h1
    have h2 : δhat.1 (h (φ p.2 p.1)) ≤ δ.1 (φ p.2 p.1) := by
      dsimp [δhat]
      have hpos := δ.2 (φ p.2 p.1)
      have hmin := min_le_right (δ₁.1 (h (φ p.2 p.1))) (δ.1 (h.symm (h (φ p.2 p.1))))
      rw [Homeomorph.symm_apply_apply] at *
      linarith
    exact le_trans h1 h2
  have hβ_pos : 0 < varMinScale ϕ t δhat (h '' K) :=
    varMinScale_pos ht.le δhat hhK_comp hhK_ne
  have hratio : (varSepMaxcard φ t δ K : ℝ≥0∞) / ENNReal.ofReal (varMinScale φ t δ K) ≤
      (varSepMaxcard ϕ t δhat (h '' K) : ℝ≥0∞) /
        ENNReal.ofReal (varMinScale ϕ t δhat (h '' K)) := by
    calc (varSepMaxcard φ t δ K : ℝ≥0∞) / ENNReal.ofReal (varMinScale φ t δ K)
        ≤ (varSepMaxcard ϕ t δhat (h '' K) : ℝ≥0∞) / ENNReal.ofReal (varMinScale φ t δ K) :=
          ENNReal.div_le_div_right hsep_le _
      _ ≤ (varSepMaxcard ϕ t δhat (h '' K) : ℝ≥0∞) /
            ENNReal.ofReal (varMinScale ϕ t δhat (h '' K)) :=
          ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hβ_le) _
  exact EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr ht.le)
    (ENNReal.log_monotone hratio)

/-- Theorem 3(1): `e*(ϕ)` is invariant under topological conjugacy. -/
theorem starEntropy_eq_of_isConjugateFlows
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {ϕ : Flow ℝ X} {φ : Flow ℝ Y}
    (hconj : IsConjugateFlows ϕ φ) :
    starEntropy ϕ = starEntropy φ :=
  le_antisymm (starEntropy_le_of_isConjugateFlows hconj.symm)
    (starEntropy_le_of_isConjugateFlows hconj)

end Item1

/-! ### Theorem 3(2): equality with classical topological entropy on compact spaces -/

section Item2

private lemma starEntropy_eq_starEntropyCompact_univ
    {X : Type*} [MetricSpace X] [CompactSpace X] (ϕ : Flow ℝ X) :
    starEntropy ϕ = starEntropyCompact ϕ Set.univ := by
  apply le_antisymm
  · refine iSup₂_le fun K _ ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · rw [starEntropyCompact_empty]
      exact bot_le
    rw [starEntropyCompact_def]
    refine iSup_mono fun δ ↦ limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsep : (varSepMaxcard ϕ t δ K : ℝ≥0∞) ≤ varSepMaxcard ϕ t δ Set.univ := by
      refine ENat.toENNReal_mono ?_
      rw [varSepMaxcard_def]
      refine iSup₂_le fun E hE ↦ ?_
      exact le_iSup₂ (f := fun (F : Finset X) (_ : IsVarSeparated ϕ t δ Set.univ F) ↦
        (F.card : ℕ∞)) E ⟨Set.subset_univ _, hE.2⟩
    have hβ : varMinScale ϕ t δ Set.univ ≤ varMinScale ϕ t δ K := by
      refine le_csInf ((hKne.prod ⟨0, left_mem_Icc.mpr ht.le⟩).image _) fun _ ⟨p, hp, hpeq⟩ ↦ ?_
      rw [← hpeq]
      exact varMinScale_le δ (Set.mem_univ p.1) hp.2
    have hratio : (varSepMaxcard ϕ t δ K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ K) ≤
        (varSepMaxcard ϕ t δ Set.univ : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ Set.univ) :=
      le_trans (ENNReal.div_le_div_right hsep _)
        (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hβ) _)
    exact EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr ht.le)
      (ENNReal.log_monotone hratio)
  · exact le_iSup₂ (f := fun (L : Set X) (_ : IsCompact L) ↦ starEntropyCompact ϕ L)
      Set.univ isCompact_univ

private lemma limsup_floor_succ_div_mul_le
    (g : ℕ → EReal) :
    Filter.limsup (fun t : ℝ ↦ (((⌊t⌋₊ + 1 : ℝ) / t : ℝ) : EReal) * g (⌊t⌋₊ + 1)) atTop ≤
      Filter.limsup g atTop := by
  conv_rhs => rw [Filter.limsup_eq]
  refine le_sInf fun c hc ↦ ?_
  have ht_tendsto : Tendsto (fun t : ℝ ↦ ⌊t⌋₊ + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun t ht ↦ Nat.le_add_right_of_le (Nat.le_floor ht)⟩
  have hev_g : ∀ᶠ t : ℝ in atTop, g (⌊t⌋₊ + 1) ≤ c := ht_tendsto.eventually hc
  cases c with
  | top => exact le_top
  | bot =>
    conv_lhs => rw [Filter.limsup_eq]
    refine sInf_le ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_g] with t ht hgt
    have hpos : (0 : ℝ) < (⌊t⌋₊ + 1 : ℝ) / t := div_pos (by positivity) ht
    have hbot : g (⌊t⌋₊ + 1) = ⊥ := le_bot_iff.mp hgt
    rw [hbot, mul_comm _ ⊥, EReal.bot_mul_of_pos (EReal.coe_pos.mpr hpos)]
  | coe r =>
    by_cases hr : r < 0
    · conv_lhs => rw [Filter.limsup_eq]
      refine sInf_le ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hev_g] with t ht hgt
      have hge1 : (1 : ℝ) ≤ (⌊t⌋₊ + 1 : ℝ) / t := by
        rw [le_div_iff₀ ht, one_mul]
        exact (Nat.lt_floor_add_one t).le
      have hneg : g (⌊t⌋₊ + 1) ≤ 0 := le_trans hgt (EReal.coe_le_coe_iff.mpr hr.le)
      calc (((⌊t⌋₊ + 1 : ℝ) / t : ℝ) : EReal) * g (⌊t⌋₊ + 1)
          ≤ (1 : EReal) * g (⌊t⌋₊ + 1) :=
            EReal.mul_le_mul_of_nonpos_right (EReal.coe_le_coe_iff.mpr hge1) hneg
        _ = g (⌊t⌋₊ + 1) := one_mul _
        _ ≤ (r : EReal) := hgt
    · push Not at hr
      refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      obtain ⟨u, hru, huc⟩ := exists_between hc
      cases u with
      | bot => exact absurd hru not_lt_bot
      | top => exact absurd huc not_top_lt
      | coe r' =>
        have hrr' : r < r' := EReal.coe_lt_coe_iff.mp hru
        set δ₀ : ℝ := r' - r
        have hδ₀ : 0 < δ₀ := sub_pos.mpr hrr'
        have hδ'_pos : 0 < δ₀ / (r + 1) := div_pos hδ₀ (by linarith)
        refine le_trans ?_ huc.le
        conv_lhs => rw [Filter.limsup_eq]
        refine sInf_le ?_
        filter_upwards [eventually_gt_atTop (max 1 ((r + 1) / δ₀)), hev_g] with t ht_max hgt
        have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht_max
        have ht : 0 < t := lt_trans zero_lt_one ht1
        have hratio_le : (⌊t⌋₊ + 1 : ℝ) / t ≤ 1 + δ₀ / (r + 1) := by
          have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht.le
          have h1 : (⌊t⌋₊ + 1 : ℝ) / t ≤ (t + 1) / t :=
            div_le_div_of_nonneg_right (by linarith) ht.le
          have h2 : (t + 1) / t = 1 + 1 / t := by field_simp [ht.ne']
          have h3 : 1 / t ≤ δ₀ / (r + 1) := by
            rw [div_le_div_iff₀ ht (by linarith : (0 : ℝ) < r + 1)]
            have hgt2 : (r + 1) / δ₀ < t := lt_of_le_of_lt (le_max_right _ _) ht_max
            have hmul := (div_lt_iff₀ hδ₀).mp hgt2
            linarith
          linarith
        have hnonneg : (0 : EReal) ≤ (((⌊t⌋₊ + 1 : ℝ) / t : ℝ) : EReal) :=
          EReal.coe_nonneg.mpr (div_nonneg (by positivity) ht.le)
        calc (((⌊t⌋₊ + 1 : ℝ) / t : ℝ) : EReal) * g (⌊t⌋₊ + 1)
            ≤ (((⌊t⌋₊ + 1 : ℝ) / t : ℝ) : EReal) * (r : EReal) :=
              mul_le_mul_of_nonneg_left hgt hnonneg
          _ ≤ (((1 + δ₀ / (r + 1) : ℝ) : EReal)) * (r : EReal) :=
              mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr hratio_le)
                (EReal.coe_nonneg.mpr hr)
          _ = (((1 + δ₀ / (r + 1)) * r : ℝ) : EReal) := by rw [← EReal.coe_mul]
          _ ≤ (r' : EReal) := by
              rw [EReal.coe_le_coe_iff]
              have hmul_le : (δ₀ / (r + 1)) * r ≤ δ₀ := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < r + 1)]
                nlinarith
              dsimp [δ₀] at hmul_le ⊢
              linarith

/-- Theorem 3(2): on a compact metric space `X`, `e*(ϕ) = e(ϕ)`. -/
theorem starEntropy_eq_flowTopEntropy_of_compactSpace
    {X : Type*} [MetricSpace X] [CompactSpace X] (ϕ : Flow ℝ X) :
    starEntropy ϕ = flowTopEntropy ϕ := by
  rw [starEntropy_eq_starEntropyCompact_univ]
  rcases isEmpty_or_nonempty X with hemp | hne
  · have huniv : (Set.univ : Set X) = ∅ := Set.univ_eq_empty_iff.mpr hemp
    rw [flowTopEntropy_def, huniv, starEntropyCompact_empty, Dynamics.coverEntropy_empty]
  rw [flowTopEntropy_def, starEntropyCompact_def]
  rw [Dynamics.coverEntropy_eq_iSup_basis_netEntropyEntourage Metric.uniformity_basis_dist
    (ϕ 1) Set.univ]
  apply le_antisymm
  · refine iSup_le fun δ ↦ ?_
    obtain ⟨z₀, _, hz₀_min⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty δ.1.continuous.continuousOn
    set ρ : ℝ := δ.1 z₀
    have hρ_pos : 0 < ρ := δ.2 z₀
    have hρ_le : ∀ z : X, ρ ≤ δ.1 z := fun z ↦ hz₀_min (Set.mem_univ z)
    have huc : UniformContinuousOn (fun p : X × ℝ ↦ ϕ p.2 p.1)
        (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_univ.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (by fun_prop)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨ε, hε, hε_mod⟩ := huc (ρ / 2) (half_pos hρ_pos)
    refine le_trans ?_ (le_iSup₂
      (f := fun (r : ℝ) (_ : 0 < r) ↦ Dynamics.netEntropyEntourage (ϕ 1) Set.univ
        {p : X × X | dist p.1 p.2 < r}) (ε / 2) (half_pos hε))
    dsimp [Dynamics.netEntropyEntourage, ExpGrowth.expGrowthSup]
    let u : ℕ → ℝ≥0∞ := fun n ↦
      Dynamics.netMaxcard (ϕ 1) Set.univ {p : X × X | dist p.1 p.2 < ε / 2} n
    have hev1 : ∀ᶠ t : ℝ in atTop,
        ENNReal.log ((varSepMaxcard ϕ t δ Set.univ : ℝ≥0∞) /
          ENNReal.ofReal (varMinScale ϕ t δ Set.univ)) / (t : EReal) ≤
        ENNReal.log (ENNReal.ofReal ρ⁻¹) / (t : EReal) +
          (((⌊t⌋₊ + 1 : ℝ) / t : ℝ) : EReal) *
            (ENNReal.log (u (⌊t⌋₊ + 1)) / ((⌊t⌋₊ + 1 : ℕ) : EReal)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
      have ht : 0 < t := lt_trans zero_lt_one ht1
      have hβ_ge : ρ ≤ varMinScale ϕ t δ Set.univ :=
        le_csInf ((Set.univ_nonempty.prod ⟨0, left_mem_Icc.mpr ht.le⟩).image _)
          fun _ ⟨p, _, hpeq⟩ ↦ hpeq ▸ hρ_le _
      let n : ℕ := ⌊t⌋₊ + 1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsep_le_net : (varSepMaxcard ϕ t δ Set.univ : ℝ≥0∞) ≤ u n := by
        refine ENat.toENNReal_mono ?_
        rw [varSepMaxcard_def]
        refine iSup₂_le fun E hE ↦ ?_
        have hE_net :
            Dynamics.IsDynNetIn (ϕ 1) Set.univ {p : X × X | dist p.1 p.2 < ε / 2} n E := by
          refine ⟨Set.subset_univ _, fun x hx y hy hxy ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
          obtain ⟨s, hs, hsep⟩ := hE.2 hx hy hxy
          have hfloor_lt : ⌊s⌋₊ < n := by
            have hlt_n : s < (n : ℝ) := by
              dsimp [n]
              rw [Nat.cast_add_one]
              exact lt_of_le_of_lt hs.2 (Nat.lt_floor_add_one t)
            exact (Nat.floor_lt hs.1).mpr hlt_n
          rw [SetRel.mem_ball, SetRel.mem_inv, Dynamics.mem_dynEntourage]
            at hzx hzy
          have hzx_k := hzx ⌊s⌋₊ hfloor_lt
          have hzy_k := hzy ⌊s⌋₊ hfloor_lt
          dsimp at hzx_k hzy_k
          rw [flow_iterate_one_apply, flow_iterate_one_apply] at hzx_k hzy_k
          have hdist_k : dist (ϕ (⌊s⌋₊ : ℝ) x) (ϕ (⌊s⌋₊ : ℝ) y) < ε := by
            calc dist (ϕ (⌊s⌋₊ : ℝ) x) (ϕ (⌊s⌋₊ : ℝ) y)
                ≤ dist (ϕ (⌊s⌋₊ : ℝ) x) (ϕ (⌊s⌋₊ : ℝ) z) +
                  dist (ϕ (⌊s⌋₊ : ℝ) z) (ϕ (⌊s⌋₊ : ℝ) y) := dist_triangle _ _ _
              _ = dist (ϕ (⌊s⌋₊ : ℝ) x) (ϕ (⌊s⌋₊ : ℝ) z) +
                  dist (ϕ (⌊s⌋₊ : ℝ) y) (ϕ (⌊s⌋₊ : ℝ) z) := by
                    rw [dist_comm (ϕ (⌊s⌋₊ : ℝ) z) (ϕ (⌊s⌋₊ : ℝ) y)]
              _ < ε / 2 + ε / 2 := _root_.add_lt_add hzx_k hzy_k
              _ = ε := add_halves ε
          have hr_mem : s - (⌊s⌋₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨sub_nonneg.mpr (Nat.floor_le hs.1),
             by linarith [(Nat.lt_floor_add_one s).le]⟩
          have hp_dist : dist (ϕ (⌊s⌋₊ : ℝ) x, s - (⌊s⌋₊ : ℝ))
              (ϕ (⌊s⌋₊ : ℝ) y, s - (⌊s⌋₊ : ℝ)) < ε := by
            rw [Prod.dist_eq, dist_self]
            exact max_lt hdist_k hε
          have hclose_s := hε_mod (ϕ (⌊s⌋₊ : ℝ) x, s - (⌊s⌋₊ : ℝ)) ⟨Set.mem_univ _, hr_mem⟩
            (ϕ (⌊s⌋₊ : ℝ) y, s - (⌊s⌋₊ : ℝ)) ⟨Set.mem_univ _, hr_mem⟩ hp_dist
          dsimp at hclose_s
          rw [← ϕ.map_add, ← ϕ.map_add] at hclose_s
          simp only [_root_.sub_add_cancel] at hclose_s
          linarith [hρ_le (ϕ s x)]
        exact hE_net.card_le_netMaxcard
      have hdiv_le : (varSepMaxcard ϕ t δ Set.univ : ℝ≥0∞) /
          ENNReal.ofReal (varMinScale ϕ t δ Set.univ) ≤
          ENNReal.ofReal ρ⁻¹ * u n := by
        calc (varSepMaxcard ϕ t δ Set.univ : ℝ≥0∞) /
              ENNReal.ofReal (varMinScale ϕ t δ Set.univ)
            ≤ u n / ENNReal.ofReal (varMinScale ϕ t δ Set.univ) :=
              ENNReal.div_le_div_right hsep_le_net _
          _ ≤ u n / ENNReal.ofReal ρ :=
              ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hβ_ge) _
          _ = ENNReal.ofReal ρ⁻¹ * u n := by
              rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hρ_pos, mul_comm]
      have hlog := ENNReal.log_monotone hdiv_le
      rw [ENNReal.log_mul_add] at hlog
      have hdiv_t := EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr ht.le) hlog
      dsimp only at hdiv_t
      have hadd_div_t : ∀ (x y : EReal),
          (x + y) / (t : EReal) = x / (t : EReal) + y / (t : EReal) := by
        intro x y
        induction x <;> induction y <;>
          simp [div_eq_mul_inv, ← EReal.coe_inv, ← EReal.coe_mul, ← EReal.coe_add,
            EReal.bot_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ht)),
            EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ht)),
            add_mul]
      rw [hadd_div_t] at hdiv_t
      have hterm2 : (ENNReal.log (u n) / (t : EReal)) =
          (((n : ℝ) / t : ℝ) : EReal) * (ENNReal.log (u n) / ((n : ℝ) : EReal)) := by
        have ht_inv : ((t : EReal))⁻¹ = ((t⁻¹ : ℝ) : EReal) := (EReal.coe_inv t).symm
        have hn_inv : (((n : ℝ) : EReal))⁻¹ = (((n : ℝ)⁻¹ : ℝ) : EReal) :=
          (EReal.coe_inv (n : ℝ)).symm
        have hcancel : (((n : ℝ) : EReal) * (((n : ℝ)⁻¹ : ℝ) : EReal)) = 1 := by
          rw [← EReal.coe_mul, mul_inv_cancel₀ hn_pos.ne', EReal.coe_one]
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, EReal.coe_mul, ht_inv, hn_inv]
        calc ENNReal.log (u n) * ((t⁻¹ : ℝ) : EReal)
            = ENNReal.log (u n) * (1 * ((t⁻¹ : ℝ) : EReal)) := by rw [one_mul]
          _ = ENNReal.log (u n) *
                ((((n : ℝ) : EReal) * (((n : ℝ)⁻¹ : ℝ) : EReal)) * ((t⁻¹ : ℝ) : EReal)) := by
              rw [hcancel]
          _ = (((n : ℝ) : EReal) * ((t⁻¹ : ℝ) : EReal)) *
                (ENNReal.log (u n) * (((n : ℝ)⁻¹ : ℝ) : EReal)) := by
              ac_rfl
      refine le_trans hdiv_t ?_
      have hcast_n : ((n : ℝ) : EReal) = ((⌊t⌋₊ + 1 : ℕ) : EReal) := rfl
      have hcast_r : (n : ℝ) = (⌊t⌋₊ : ℝ) + 1 := by
        dsimp [n]
        exact Nat.cast_add_one ⌊t⌋₊
      rw [hterm2, hcast_n, hcast_r]
    calc Filter.limsup (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t δ Set.univ : ℝ≥0∞) /
            ENNReal.ofReal (varMinScale ϕ t δ Set.univ)) / (t : EReal)) atTop
        ≤ Filter.limsup (fun t : ℝ ↦ ENNReal.log (ENNReal.ofReal ρ⁻¹) / (t : EReal) +
            (((⌊t⌋₊ + 1 : ℝ) / t : ℝ) : EReal) *
              (ENNReal.log (u (⌊t⌋₊ + 1)) / ((⌊t⌋₊ + 1 : ℕ) : EReal))) atTop :=
          limsup_le_limsup hev1
      _ ≤ Filter.limsup (fun t : ℝ ↦ ENNReal.log (ENNReal.ofReal ρ⁻¹) / (t : EReal)) atTop +
            Filter.limsup (fun t : ℝ ↦ (((⌊t⌋₊ + 1 : ℝ) / t : ℝ) : EReal) *
              (ENNReal.log (u (⌊t⌋₊ + 1)) / ((⌊t⌋₊ + 1 : ℕ) : EReal))) atTop :=
          limsup_add_le
            (Or.inl (by
              rw [(tendsto_const_log_div_atTop (inv_pos.mpr hρ_pos)).limsup_eq]
              exact EReal.zero_ne_bot))
            (Or.inl (by
              rw [(tendsto_const_log_div_atTop (inv_pos.mpr hρ_pos)).limsup_eq]
              exact EReal.zero_ne_top))
      _ = 0 + Filter.limsup (fun t : ℝ ↦ (((⌊t⌋₊ + 1 : ℝ) / t : ℝ) : EReal) *
            (ENNReal.log (u (⌊t⌋₊ + 1)) / ((⌊t⌋₊ + 1 : ℕ) : EReal))) atTop := by
          rw [(tendsto_const_log_div_atTop (inv_pos.mpr hρ_pos)).limsup_eq]
      _ = Filter.limsup (fun t : ℝ ↦ (((⌊t⌋₊ + 1 : ℝ) / t : ℝ) : EReal) *
            (ENNReal.log (u (⌊t⌋₊ + 1)) / ((⌊t⌋₊ + 1 : ℕ) : EReal))) atTop := zero_add _
      _ ≤ Filter.limsup (fun n : ℕ ↦ ENNReal.log (u n) / (n : EReal)) atTop :=
          limsup_floor_succ_div_mul_le fun n ↦ ENNReal.log (u n) / (n : EReal)
  · refine iSup₂_le fun ε hε ↦ ?_
    let δ : PosContMap X := posContConst (ε / 2) (half_pos hε)
    refine le_trans ?_ (le_iSup (fun γ : PosContMap X ↦ Filter.limsup
      (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t γ Set.univ : ℝ≥0∞) /
        ENNReal.ofReal (varMinScale ϕ t γ Set.univ)) / (t : EReal)) Filter.atTop) δ)
    dsimp [Dynamics.netEntropyEntourage, ExpGrowth.expGrowthSup]
    let u : ℕ → ℝ≥0∞ := fun n ↦
      Dynamics.netMaxcard (ϕ 1) Set.univ {p : X × X | dist p.1 p.2 < ε} n
    let f : ℝ → EReal := fun t ↦
      ENNReal.log ((varSepMaxcard ϕ t δ Set.univ : ℝ≥0∞) /
        ENNReal.ofReal (varMinScale ϕ t δ Set.univ)) / (t : EReal)
    let c_seq : ℕ → EReal := fun n ↦ ENNReal.log (ENNReal.ofReal (ε / 2)) / ((n : ℝ) : EReal)
    have hc_tendsto : Tendsto c_seq atTop (𝓝 0) :=
      (tendsto_const_log_div_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
    have hcomp : Filter.limsup (fun n : ℕ ↦ f (n : ℝ)) atTop ≤ Filter.limsup f atTop := by
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun c hc ↦ tendsto_natCast_atTop_atTop.eventually hc
    have hev2 : ∀ᶠ n : ℕ in atTop,
        ENNReal.log (u n) / (n : EReal) ≤ f (n : ℝ) + c_seq n := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
      have hβ_eq : varMinScale ϕ (n : ℝ) δ Set.univ = ε / 2 := by
        apply le_antisymm
        · exact varMinScale_le δ (Set.mem_univ hne.some) (left_mem_Icc.mpr hn_pos.le)
        · exact le_csInf ((Set.univ_nonempty.prod ⟨0, left_mem_Icc.mpr hn_pos.le⟩).image _)
            fun _ ⟨p, _, hpeq⟩ ↦ hpeq ▸ le_rfl
      have hu_enat : Dynamics.netMaxcard (ϕ 1) Set.univ {p : X × X | dist p.1 p.2 < ε} n ≤
          varSepMaxcard ϕ (n : ℝ) δ Set.univ := by
        dsimp [Dynamics.netMaxcard]
        refine iSup₂_le fun E hE ↦ ?_
        have hE_sep : IsVarSeparated ϕ (n : ℝ) δ Set.univ E := by
          refine ⟨Set.subset_univ _, fun x hx y hy hxy ↦ ?_⟩
          by_contra! hclose
          have hdisj := hE.2 hx hy hxy
          have hx_not := Set.disjoint_left.mp hdisj
          refine hx_not (a := x) ?_ ?_
          · rw [SetRel.mem_ball, SetRel.mem_inv, Dynamics.mem_dynEntourage]
            intro k _
            simp only [Set.mem_ofPred_eq, dist_self]
            exact hε
          · rw [SetRel.mem_ball, SetRel.mem_inv, Dynamics.mem_dynEntourage]
            intro k hk
            dsimp
            rw [flow_iterate_one_apply, flow_iterate_one_apply, dist_comm]
            have hlt := hclose (k : ℝ) ⟨Nat.cast_nonneg k, Nat.cast_le.mpr hk.le⟩
            dsimp [δ] at hlt
            linarith
        exact le_iSup₂ (f := fun (F : Finset X) (_ : IsVarSeparated ϕ (n : ℝ) δ Set.univ F) ↦
          (F.card : ℕ∞)) E hE_sep
      have hu_le : u n ≤ (varSepMaxcard ϕ (n : ℝ) δ Set.univ : ℝ≥0∞) :=
        ENat.toENNReal_mono hu_enat
      have hu_mul : u n ≤
          ((varSepMaxcard ϕ (n : ℝ) δ Set.univ : ℝ≥0∞) /
            ENNReal.ofReal (varMinScale ϕ (n : ℝ) δ Set.univ)) *
            ENNReal.ofReal (ε / 2) := by
        rw [hβ_eq, div_eq_mul_inv, mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (half_pos hε)).ne' ENNReal.ofReal_ne_top,
          mul_one]
        exact hu_le
      have hlog := ENNReal.log_monotone hu_mul
      rw [ENNReal.log_mul_add] at hlog
      have hdiv := EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr hn_pos.le) hlog
      dsimp only at hdiv
      change ENNReal.log (u n) / ((n : ℝ) : EReal) ≤ f (n : ℝ) + c_seq n
      have hadd_div_n : ∀ (x y : EReal),
          (x + y) / ((n : ℝ) : EReal) = x / ((n : ℝ) : EReal) + y / ((n : ℝ) : EReal) := by
        intro x y
        have hn_inv : (((n : ℝ) : EReal))⁻¹ = (((n : ℝ)⁻¹ : ℝ) : EReal) :=
          (EReal.coe_inv (n : ℝ)).symm
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hn_inv]
        induction x <;> induction y <;>
          simp [← EReal.coe_mul, ← EReal.coe_add,
            EReal.bot_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn_pos)),
            EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn_pos)),
            add_mul]
      rw [hadd_div_n] at hdiv
      exact hdiv
    calc Filter.limsup (fun n : ℕ ↦ ENNReal.log (u n) / (n : EReal)) atTop
        ≤ Filter.limsup (fun n : ℕ ↦ f (n : ℝ) + c_seq n) atTop :=
          limsup_le_limsup hev2
      _ ≤ Filter.limsup (fun n : ℕ ↦ f (n : ℝ)) atTop + Filter.limsup c_seq atTop :=
          limsup_add_le
            (Or.inr (by rw [hc_tendsto.limsup_eq]; exact EReal.zero_ne_top))
            (Or.inr (by rw [hc_tendsto.limsup_eq]; exact EReal.zero_ne_bot))
      _ = Filter.limsup (fun n : ℕ ↦ f (n : ℝ)) atTop + 0 := by rw [hc_tendsto.limsup_eq]
      _ = Filter.limsup (fun n : ℕ ↦ f (n : ℝ)) atTop := add_zero _
      _ ≤ Filter.limsup f atTop := hcomp

/-- On a compact metric space `X`, `flowTopEntropy ϕ` equals the Adler-Konheim-McAndrew
open-cover topological entropy `Dynamics.akmEntropy (ϕ 1) Set.univ` of the time-1 map `ϕ 1`. -/
theorem flowTopEntropy_eq_akmEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X] (ϕ : Flow ℝ X) :
    flowTopEntropy ϕ = Dynamics.akmEntropy (ϕ 1) Set.univ :=
  (Dynamics.akmEntropy_eq_coverEntropy isCompact_univ (Set.mapsTo_univ _ _)).symm

/-- Theorem 3(2) (`\label{sa}`, Adler-Konheim-McAndrew form): on a compact metric space `X`,
`e*(ϕ)` equals the Adler-Konheim-McAndrew topological entropy of the time-1 map `ϕ 1`. -/
theorem starEntropy_eq_akmEntropy_of_compactSpace
    {X : Type*} [MetricSpace X] [CompactSpace X] (ϕ : Flow ℝ X) :
    starEntropy ϕ = Dynamics.akmEntropy (ϕ 1) Set.univ :=
  (starEntropy_eq_flowTopEntropy_of_compactSpace ϕ).trans (flowTopEntropy_eq_akmEntropy ϕ)

end Item2

/-! ### Theorem 3(3): time-scaling homogeneity `e*(ϕ_{a ·}) = a e*(ϕ)` -/

section Item3

private lemma starEntropy_timeRescaleFlow_le
    {X : Type*} [MetricSpace X] (ϕ : Flow ℝ X) {a : ℝ} (ha : 0 < a) :
    starEntropy (timeRescaleFlow a ϕ) ≤ (a : EReal) * starEntropy ϕ := by
  rw [starEntropy_def, starEntropy_def]
  rw [pos_real_mul_iSup a ha]
  refine iSup_mono fun K ↦ ?_
  rw [pos_real_mul_iSup a ha]
  refine iSup_le fun hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [starEntropyCompact_empty]
    exact bot_le
  refine le_trans ?_
    (le_iSup (fun _ : IsCompact K ↦ (a : EReal) * starEntropyCompact ϕ K) hK)
  rw [starEntropyCompact_def, starEntropyCompact_def]
  rw [pos_real_mul_iSup a ha]
  refine iSup_le fun δ ↦ ?_
  refine le_trans ?_ (le_iSup (fun γ : PosContMap X ↦ (a : EReal) * Filter.limsup
    (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t γ K : ℝ≥0∞) /
      ENNReal.ofReal (varMinScale ϕ t γ K)) / (t : EReal)) Filter.atTop) δ)
  let g : ℝ → EReal := fun u ↦
    ENNReal.log ((varSepMaxcard ϕ u δ K : ℝ≥0∞) /
      ENNReal.ofReal (varMinScale ϕ u δ K)) / (u : EReal)
  have hcomp : Filter.limsup (fun t : ℝ ↦ g (a * t)) atTop ≤ Filter.limsup g atTop := by
    rw [Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun c hc ↦ (Tendsto.const_mul_atTop ha tendsto_id).eventually hc
  refine le_trans ?_ (le_trans (pos_real_mul_limsup_le a ha fun t ↦ g (a * t))
    (mul_le_mul_of_nonneg_left hcomp (EReal.coe_nonneg.mpr ha.le)))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hat : 0 < a * t := mul_pos ha ht
  have hsep_le : (varSepMaxcard (timeRescaleFlow a ϕ) t δ K : ℝ≥0∞) ≤
      varSepMaxcard ϕ (a * t) δ K := by
    refine ENat.toENNReal_mono ?_
    rw [varSepMaxcard_def]
    refine iSup₂_le fun E hE ↦ ?_
    have hE2 : IsVarSeparated ϕ (a * t) δ K E := by
      refine ⟨hE.1, fun x hx y hy hxy ↦ ?_⟩
      obtain ⟨s, hs, hsep⟩ := hE.2 hx hy hxy
      exact ⟨a * s, ⟨mul_nonneg ha.le hs.1, mul_le_mul_of_nonneg_left hs.2 ha.le⟩, hsep⟩
    exact le_iSup₂ (f := fun (F : Finset X) (_ : IsVarSeparated ϕ (a * t) δ K F) ↦
      (F.card : ℕ∞)) E hE2
  have hβ_le : varMinScale ϕ (a * t) δ K ≤ varMinScale (timeRescaleFlow a ϕ) t δ K := by
    refine le_csInf ((hKne.prod ⟨0, left_mem_Icc.mpr ht.le⟩).image _) fun _ ⟨p, hp, hpeq⟩ ↦ ?_
    rw [← hpeq]
    exact varMinScale_le δ hp.1 ⟨mul_nonneg ha.le hp.2.1, mul_le_mul_of_nonneg_left hp.2.2 ha.le⟩
  have hratio : (varSepMaxcard (timeRescaleFlow a ϕ) t δ K : ℝ≥0∞) /
      ENNReal.ofReal (varMinScale (timeRescaleFlow a ϕ) t δ K) ≤
      (varSepMaxcard ϕ (a * t) δ K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ (a * t) δ K) :=
    le_trans (ENNReal.div_le_div_right hsep_le _)
      (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hβ_le) _)
  have hlog := EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr ht.le)
    (ENNReal.log_monotone hratio)
  dsimp only at hlog
  refine le_trans hlog ?_
  dsimp [g]
  have ha_inv : ((a : EReal))⁻¹ = ((a⁻¹ : ℝ) : EReal) := (EReal.coe_inv a).symm
  have ht_inv : ((t : EReal))⁻¹ = ((t⁻¹ : ℝ) : EReal) := (EReal.coe_inv t).symm
  have hat_inv : (((a * t : ℝ) : EReal))⁻¹ = (((a * t)⁻¹ : ℝ) : EReal) :=
    (EReal.coe_inv (a * t)).symm
  have hcancel : ((a : EReal) * ((a⁻¹ : ℝ) : EReal)) = 1 := by
    rw [← EReal.coe_mul, mul_inv_cancel₀ ha.ne', EReal.coe_one]
  rw [← EReal.coe_mul a t]
  change ENNReal.log ((varSepMaxcard ϕ (a * t) δ K : ℝ≥0∞) /
        ENNReal.ofReal (varMinScale ϕ (a * t) δ K)) * ((t : EReal))⁻¹ ≤
      (a : EReal) * (ENNReal.log ((varSepMaxcard ϕ (a * t) δ K : ℝ≥0∞) /
        ENNReal.ofReal (varMinScale ϕ (a * t) δ K)) * (((a * t : ℝ) : EReal))⁻¹)
  rw [ht_inv, hat_inv, mul_inv_rev, EReal.coe_mul]
  refine le_of_eq ?_
  calc ENNReal.log ((varSepMaxcard ϕ (a * t) δ K : ℝ≥0∞) /
        ENNReal.ofReal (varMinScale ϕ (a * t) δ K)) * ((t⁻¹ : ℝ) : EReal)
      = 1 * (ENNReal.log ((varSepMaxcard ϕ (a * t) δ K : ℝ≥0∞) /
          ENNReal.ofReal (varMinScale ϕ (a * t) δ K)) * ((t⁻¹ : ℝ) : EReal)) := by rw [one_mul]
    _ = ((a : EReal) * ((a⁻¹ : ℝ) : EReal)) *
          (ENNReal.log ((varSepMaxcard ϕ (a * t) δ K : ℝ≥0∞) /
            ENNReal.ofReal (varMinScale ϕ (a * t) δ K)) * ((t⁻¹ : ℝ) : EReal)) := by rw [hcancel]
    _ = (a : EReal) * (ENNReal.log ((varSepMaxcard ϕ (a * t) δ K : ℝ≥0∞) /
          ENNReal.ofReal (varMinScale ϕ (a * t) δ K)) *
          (((t⁻¹ : ℝ) : EReal) * ((a⁻¹ : ℝ) : EReal))) := by ac_rfl

/-- Theorem 3(3): for `a > 0` and `φ_t = ϕ_{a * t}`, `e*(φ) = a * e*(ϕ)`. -/
theorem starEntropy_smul_time
    {X : Type*} [MetricSpace X] (ϕ : Flow ℝ X) {a : ℝ} (ha : 0 < a) :
    starEntropy (timeRescaleFlow a ϕ) = (a : EReal) * starEntropy ϕ := by
  apply le_antisymm (starEntropy_timeRescaleFlow_le ϕ ha)
  have hinv_flow : timeRescaleFlow a⁻¹ (timeRescaleFlow a ϕ) = ϕ := by
    ext t x
    dsimp [timeRescaleFlow]
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hback := starEntropy_timeRescaleFlow_le (timeRescaleFlow a ϕ) (inv_pos.mpr ha)
  rw [hinv_flow] at hback
  exact (pos_real_mul_le_iff a ha _ _).mpr hback

end Item3

/-! ### Theorem 3(4): Bowen-Dinaburg spanning-set characterization of `e*(ϕ)` -/

section Item4

/-- Theorem 3(4): Bowen-Dinaburg spanning-set characterization of `e*(ϕ)`. -/
theorem starEntropy_eq_iSup_varSpan
    {X : Type*} [MetricSpace X] (ϕ : Flow ℝ X) :
    starEntropy ϕ =
      ⨆ (K : Set X) (_ : IsCompact K) (δ : PosContMap X), Filter.limsup
        (fun t : ℝ ↦ ENNReal.log ((varSpanMincard ϕ t δ K : ℝ≥0∞) /
          ENNReal.ofReal (varMinScale ϕ t δ K)) / (t : EReal)) Filter.atTop := by
  apply le_antisymm
  · refine iSup₂_le fun K hK ↦ ?_
    rw [starEntropyCompact_def]
    refine iSup_le fun δ ↦ ?_
    obtain ⟨δ', hδ'⟩ := exists_posCont_varSep_div_le_varSpan_div (ϕ := ϕ) δ
    refine le_trans (limsup_le_limsup ?_)
      (le_iSup₂ (f := fun (L : Set X) (_ : IsCompact L) ↦ ⨆ (γ : PosContMap X), Filter.limsup
        (fun t : ℝ ↦ ENNReal.log ((varSpanMincard ϕ t γ L : ℝ≥0∞) /
          ENNReal.ofReal (varMinScale ϕ t γ L)) / (t : EReal)) Filter.atTop) K hK |>.trans'
        (le_iSup (fun γ : PosContMap X ↦ Filter.limsup
          (fun t : ℝ ↦ ENNReal.log ((varSpanMincard ϕ t γ K : ℝ≥0∞) /
            ENNReal.ofReal (varMinScale ϕ t γ K)) / (t : EReal)) Filter.atTop) δ'))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr ht.le)
      (ENNReal.log_monotone (hδ' hK ht))
  · refine iSup₂_le fun K hK ↦ iSup_le fun δ ↦ ?_
    obtain ⟨δ', hδ'⟩ := exists_posCont_varSpan_div_le_varSep_div (ϕ := ϕ) δ
    refine le_trans (limsup_le_limsup ?_)
      ((le_iSup₂ (f := fun (L : Set X) (_ : IsCompact L) ↦ starEntropyCompact ϕ L) K hK).trans'
        (le_iSup (fun γ : PosContMap X ↦ Filter.limsup
          (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t γ K : ℝ≥0∞) /
            ENNReal.ofReal (varMinScale ϕ t γ K)) / (t : EReal)) Filter.atTop) δ'))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr ht.le)
      (ENNReal.log_monotone (hδ' hK ht))

end Item4

/-! ### Combined statement of Theorem 3 -/

/-- Theorem 3: basic properties of the noncompact entropy-like invariant `e*(ϕ)`. -/
theorem theorem_sa
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (ϕ : Flow ℝ X) (φ : Flow ℝ Y) {a : ℝ} (ha : 0 < a) :
    (IsConjugateFlows ϕ φ → starEntropy ϕ = starEntropy φ) ∧
    (CompactSpace X → starEntropy ϕ = flowTopEntropy ϕ) ∧
    starEntropy (timeRescaleFlow a ϕ) = (a : EReal) * starEntropy ϕ ∧
    starEntropy ϕ =
      ⨆ (K : Set X) (_ : IsCompact K) (δ : PosContMap X), Filter.limsup
        (fun t : ℝ ↦ ENNReal.log ((varSpanMincard ϕ t δ K : ℝ≥0∞) /
          ENNReal.ofReal (varMinScale ϕ t δ K)) / (t : EReal)) Filter.atTop :=
  ⟨fun hconj ↦ starEntropy_eq_of_isConjugateFlows hconj,
   fun _ ↦ starEntropy_eq_flowTopEntropy_of_compactSpace ϕ,
   starEntropy_smul_time ϕ ha,
   starEntropy_eq_iSup_varSpan ϕ⟩

/-- Bowen-Walters periodic orbit growth rate inequality on compact metric spaces (consequence of
Theorems 1, 3(2), and 4). -/
theorem periodicOrbitGrowthRate_le_flowTopEntropy_of_compactSpace
    {X : Type*} [MetricSpace X] [CompactSpace X] {ϕ : Flow ℝ X}
    (hϕ : IsExpansiveFlow ϕ) :
    periodicOrbitGrowthRate ϕ ≤ flowTopEntropy ϕ := by
  rw [← starEntropy_eq_flowTopEntropy_of_compactSpace ϕ]
  exact periodicOrbitGrowthRate_le_starEntropy
    hϕ.isTopologicalExpansiveFlow (isDynamicallyIsolatedAtInfinity_of_compactSpace ϕ)

end Papers.arxiv_2510_13224
