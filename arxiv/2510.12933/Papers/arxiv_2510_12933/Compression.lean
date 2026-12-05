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

import PaperLib.Combinatorics.Additive.CircleSumset
public import Papers.arxiv_2510_12933.Defs
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Coordinate Compression and High-Dimensional Doubling on the Torus

Formalization of Section 4 of *On random matrices with large corank* under standard Lean axioms:

- `isClosed_torusCompress`, `volume_torusCompress`: coordinate compression $\pi_i(S)$ preserves
  closedness and Haar measure (`torusCompress_mono` is exported from `Defs.lean`).
- `torusCompress_add_subset`, `volume_torusCompress_add_le`: sumset contraction
  $\pi_i(S) + \pi_i(S) \subseteq \pi_i(S + S)$ and $\mu(\pi_i(S) + \pi_i(S)) \le \mu(S + S)$ via
  Raikov's inequality on `UnitAddCircle` (`AddCircle.haarAddCircle_real_add_ge_min` from
  `PaperLib.Combinatorics.Additive.CircleSumset`).
- `closedUnitInterval`, `torusCompressAll`, `torusCompress_pi`, `torusCompressAll_pi`: iterated
  coordinate compression sends a closed product $A_1 \times \dots \times A_k$ to
  $[0, \mu(A_1)] \times \dots \times [0, \mu(A_k)]$.
- `torus_doubling_of_subset_closed_half_ennreal`, `torus_doubling_of_subset_closed_half`:
  high-dimensional doubling $\mu(S + S) \ge 2^k \mu(S)$ for closed $S \subseteq A_1 \times \dots
  \times A_k$ with $\mu(A_i) \le 1/2$, reduced via compression to $[0, 1/2)^k$ and concluded via
  the Brunn–Minkowski inequality (`TauCeti.volume_rpow_add_volume_rpow_le`).
-/

public section

namespace Papers.arxiv_2510_12933

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology

section UnitCircleHelpers

/-- Canonical $[0, 1)$-representative of a point in `UnitAddCircle`. -/
private noncomputable def unitCoord (z : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)

private lemma unitCoord_eq :
    unitCoord = fun z : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) := by rfl

private lemma unitCoord_nonneg (z : UnitAddCircle) : 0 ≤ unitCoord z :=
  (AddCircle.equivIco (1 : ℝ) 0 z).2.1

private lemma unitCoord_lt_one (z : UnitAddCircle) : unitCoord z < 1 := by
  simpa [unitCoord] using (AddCircle.equivIco (1 : ℝ) 0 z).2.2

private lemma coe_unitCoord (z : UnitAddCircle) : (unitCoord z : UnitAddCircle) = z :=
  AddCircle.coe_equivIco

private lemma unitCoord_coe_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    unitCoord (x : UnitAddCircle) = x := by
  have hx' : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hx
  simp [unitCoord, AddCircle.equivIco_coe_eq hx']

private lemma unitCoord_zero : unitCoord (0 : UnitAddCircle) = 0 :=
  unitCoord_coe_of_mem_Ico ⟨le_rfl, zero_lt_one⟩

private lemma measurable_unitCoord : Measurable unitCoord :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

private lemma continuousAt_unitCoord {z : UnitAddCircle} (hz : z ≠ 0) :
    ContinuousAt unitCoord z :=
  continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco (1 : ℝ) 0 (by simpa using hz))

private lemma unitCoord_add_le_min (z₁ z₂ : UnitAddCircle) :
    unitCoord (z₁ + z₂) ≤ min (unitCoord z₁ + unitCoord z₂) 1 := by
  set a := unitCoord z₁
  set b := unitCoord z₂
  have ha0 : 0 ≤ a := unitCoord_nonneg z₁
  have ha1 : a < 1 := unitCoord_lt_one z₁
  have hb0 : 0 ≤ b := unitCoord_nonneg z₂
  have hb1 : b < 1 := unitCoord_lt_one z₂
  have hsum : z₁ + z₂ = ((a + b : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, coe_unitCoord, coe_unitCoord]
  by_cases hab : a + b < 1
  · have hmem : a + b ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, hab⟩
    rw [hsum, unitCoord_coe_of_mem_Ico hmem]
    exact le_min le_rfl hab.le
  · push Not at hab
    have hmem : a + b - 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hcoe : ((a + b : ℝ) : UnitAddCircle) = ((a + b - 1 : ℝ) : UnitAddCircle) := by
      have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
      have hsub : ((a + b - 1 : ℝ) : UnitAddCircle) =
          ((a + b : ℝ) : UnitAddCircle) - ((1 : ℝ) : UnitAddCircle) :=
        AddCircle.coe_sub (1 : ℝ) (a + b) 1
      rw [hsub, h1, sub_zero]
    rw [hsum, hcoe, unitCoord_coe_of_mem_Ico hmem]
    exact le_min (by linarith) (by linarith)

private lemma volume_unitCoord_le {r : ℝ} (hr1 : r ≤ 1) :
    volume {z : UnitAddCircle | unitCoord z ≤ r} = ENNReal.ofReal r := by
  have hset : {z : UnitAddCircle | unitCoord z ≤ r} = unitCoord ⁻¹' Set.Iic r := rfl
  rw [hset, ← Measure.map_apply measurable_unitCoord measurableSet_Iic, unitCoord_eq,
    AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0,
    Measure.restrict_apply measurableSet_Iic, zero_add]
  refine le_antisymm ?_ ?_
  · calc volume (Set.Iic r ∩ Set.Ico 0 1)
        ≤ volume (Set.Icc (0 : ℝ) r) := measure_mono fun x hx ↦ ⟨hx.2.1, hx.1⟩
      _ = ENNReal.ofReal r := by rw [Real.volume_Icc, sub_zero]
  · calc ENNReal.ofReal r
        = volume (Set.Ico (0 : ℝ) r) := by rw [Real.volume_Ico, sub_zero]
      _ ≤ volume (Set.Iic r ∩ Set.Ico 0 1) :=
          measure_mono fun x hx ↦ ⟨hx.2.le, hx.1, hx.2.trans_le hr1⟩

end UnitCircleHelpers

section CompressionProperties

/-- Coordinate compression $\pi_i(S)$ preserves closedness (`fct:comp`). -/
theorem isClosed_torusCompress {k : ℕ} (i : Fin k) {S : Set (UnitAddTorus (Fin k))}
    (hS : IsClosed S) : IsClosed (torusCompress i S) := by
  refine IsSeqClosed.isClosed fun u θ hu hθ ↦ ?_
  rw [mem_torusCompress_iff]
  refine ⟨?_, ?_⟩
  · choose z hz using fun n ↦ (mem_torusCompress_iff.mp (hu n)).1
    obtain ⟨z₀, _, φ, hφ_mono, hφ_tendsto⟩ :=
      isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ (z n))
    have hupd : Tendsto (fun m ↦ Function.update (u (φ m)) i (z (φ m))) atTop
        (𝓝 (Function.update θ i z₀)) := by
      refine tendsto_pi_nhds.mpr fun j ↦ ?_
      by_cases hj : j = i
      · subst hj; simpa [Function.comp_def] using hφ_tendsto
      · simp only [Function.update_of_ne hj]
        exact ((continuous_apply j).tendsto θ).comp (hθ.comp hφ_mono.tendsto_atTop)
    refine ⟨z₀, mem_torusSlice_iff.mpr (hS.mem_of_tendsto hupd (Eventually.of_forall fun m ↦ ?_))⟩
    exact mem_torusSlice_iff.mp (hz (φ m))
  · by_cases hθi : θ i = 0
    · change unitCoord (θ i) ≤ volume.real (torusSlice i θ S)
      rw [hθi, unitCoord_zero]
      exact measureReal_nonneg
    · let F : ℕ → Set UnitAddCircle := fun N ↦ closure (⋃ n ≥ N, torusSlice i (u n) S)
      have hF_anti : Antitone F := fun N M hNM ↦
        closure_mono (Set.iUnion₂_mono' fun n hn ↦ ⟨n, hNM.trans hn, Subset.rfl⟩)
      have hF_meas : ∀ N, NullMeasurableSet (F N) volume := fun _ ↦
        isClosed_closure.nullMeasurableSet
      have hF_fin : ∃ N, volume (F N) ≠ ∞ := ⟨0, measure_ne_top volume _⟩
      have hInter : (⋂ N, F N) ⊆ torusSlice i θ S := by
        intro w hw
        have hstep : ∀ N : ℕ, ∃ n ≥ N, ∃ y ∈ torusSlice i (u n) S,
            dist y w < 1 / ((N : ℝ) + 1) := by
          intro N
          have hwN : w ∈ closure (⋃ n ≥ N, torusSlice i (u n) S) := Set.mem_iInter.mp hw N
          obtain ⟨y, hy_mem, hy_dist⟩ :=
            Metric.mem_closure_iff.mp hwN (1 / ((N : ℝ) + 1)) (by positivity)
          rcases Set.mem_iUnion₂.mp hy_mem with ⟨n, hn, hyn⟩
          exact ⟨n, hn, y, hyn, by rwa [dist_comm]⟩
        choose n hn y hy_slice hy_dist using hstep
        have hn_top : Tendsto n atTop atTop :=
          tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun M hNM ↦ hNM.trans (hn M)⟩
        have hy_tendsto : Tendsto y atTop (𝓝 w) := by
          refine tendsto_iff_dist_tendsto_zero.mpr ?_
          refine squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ (hy_dist N).le) ?_
          exact tendsto_one_div_add_atTop_nhds_zero_nat
        have hupd : Tendsto (fun N ↦ Function.update (u (n N)) i (y N)) atTop
            (𝓝 (Function.update θ i w)) := by
          refine tendsto_pi_nhds.mpr fun j ↦ ?_
          by_cases hj : j = i
          · subst hj; simpa using hy_tendsto
          · simp only [Function.update_of_ne hj]
            exact ((continuous_apply j).tendsto θ).comp (hθ.comp hn_top)
        exact mem_torusSlice_iff.mpr
          (hS.mem_of_tendsto hupd
            (Eventually.of_forall fun N ↦ mem_torusSlice_iff.mp (hy_slice N)))
      have hlim : Tendsto (fun N ↦ volume (F N)) atTop (𝓝 (volume (⋂ N, F N))) :=
        tendsto_measure_iInter_atTop hF_meas hF_anti hF_fin
      have hcoord : Tendsto (fun n ↦ ENNReal.ofReal (unitCoord (u n i))) atTop
          (𝓝 (ENNReal.ofReal (unitCoord (θ i)))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          ((continuousAt_unitCoord hθi).tendsto.comp (((continuous_apply i).tendsto θ).comp hθ))
      have hbound_N : ∀ N : ℕ, ENNReal.ofReal (unitCoord (θ i)) ≤ volume (F N) := by
        intro N
        refine le_of_tendsto hcoord ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hle : unitCoord (u n i) ≤ volume.real (torusSlice i (u n) S) :=
          (mem_torusCompress_iff.mp (hu n)).2
        calc ENNReal.ofReal (unitCoord (u n i))
            ≤ ENNReal.ofReal (volume.real (torusSlice i (u n) S)) := ENNReal.ofReal_le_ofReal hle
          _ = volume (torusSlice i (u n) S) := by
              rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top volume _)]
          _ ≤ volume (F N) := measure_mono (subset_closure.trans'
              (Set.subset_iUnion₂_of_subset n hn Subset.rfl))
      have hbound : ENNReal.ofReal (unitCoord (θ i)) ≤ volume (torusSlice i θ S) :=
        (ge_of_tendsto' hlim hbound_N).trans (measure_mono hInter)
      have hreal := ENNReal.toReal_mono (measure_ne_top volume _) hbound
      rwa [ENNReal.toReal_ofReal (unitCoord_nonneg (θ i))] at hreal

/-- Coordinate compression $\pi_i(S)$ preserves Haar volume on $\mathbb{T}^k$ (`fct:comp`). -/
theorem volume_torusCompress {k : ℕ} (i : Fin k) {S : Set (UnitAddTorus (Fin k))}
    (hS : IsClosed S) : volume (torusCompress i S) = volume S := by
  have hpi : (volume : Measure (UnitAddTorus (Fin k))) =
      Measure.pi fun _ : Fin k ↦ (volume : Measure UnitAddCircle) := volume_pi
  have hslice : ∀ θ : UnitAddTorus (Fin k),
      volume (torusSlice i θ (torusCompress i S)) = volume (torusSlice i θ S) := by
    intro θ
    by_cases hne : (torusSlice i θ S).Nonempty
    · have heq : torusSlice i θ (torusCompress i S) =
          {z : UnitAddCircle | unitCoord z ≤ volume.real (torusSlice i θ S)} := by
        ext z
        simp only [mem_torusSlice_iff, mem_torusCompress_iff, torusSlice_update_self,
          Function.update_self, hne, true_and]
        rfl
      rw [heq, volume_unitCoord_le measureReal_le_one,
        Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top volume _)]
    · have hempty : torusSlice i θ S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hempty' : torusSlice i θ (torusCompress i S) = ∅ := by
        ext z
        simp only [mem_torusSlice_iff, mem_torusCompress_iff, torusSlice_update_self, hne,
          false_and, mem_empty_iff_false]
      rw [hempty, hempty']
  have hmeas_E (E : Set (UnitAddTorus (Fin k))) (hE : MeasurableSet E) :
      volume E = ∫⁻ θ : UnitAddTorus (Fin k), volume (torusSlice i θ E) := by
    rw [hpi]
    have h1 := TauCeti.lintegral_pi_update (fun _ : Fin k ↦ (volume : Measure UnitAddCircle))
      (measurable_one.indicator hE) i
    rw [lintegral_indicator_one hE] at h1
    refine h1.symm.trans (lintegral_congr fun θ ↦ ?_)
    have hslice_meas : MeasurableSet (torusSlice i θ E) := by
      have hcont : Continuous (fun z : UnitAddCircle ↦ Function.update θ i z) := by
        refine continuous_pi fun j ↦ ?_
        by_cases hj : j = i
        · subst hj
          have heq : (fun z : UnitAddCircle ↦ Function.update θ j z j) = id :=
            funext fun z ↦ Function.update_self j z θ
          rw [heq]; exact continuous_id
        · simp [hj, continuous_const]
      rw [torusSlice_def]
      exact hE.preimage hcont.measurable
    rw [← lintegral_indicator_one hslice_meas]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ torusSlice i θ E
    · simp [hz, mem_torusSlice_iff.mp hz]
    · simp [hz, mt mem_torusSlice_iff.mpr hz]
  rw [hmeas_E _ (isClosed_torusCompress i hS).measurableSet, hmeas_E _ hS.measurableSet]
  exact lintegral_congr hslice

/-- Sumset contraction under coordinate compression: $\pi_i(S) + \pi_i(S) \subseteq \pi_i(S + S)$
(`lem:compression`). -/
theorem torusCompress_add_subset {k : ℕ} (i : Fin k) {S : Set (UnitAddTorus (Fin k))}
    (hS : IsClosed S) : torusCompress i S + torusCompress i S ⊆ torusCompress i (S + S) := by
  rintro _ ⟨θ, hθ, ψ, hψ, rfl⟩
  rcases mem_torusCompress_iff.mp hθ with ⟨hθ_ne, hθ_le⟩
  rcases mem_torusCompress_iff.mp hψ with ⟨hψ_ne, hψ_le⟩
  rw [mem_torusCompress_iff]
  refine ⟨(hθ_ne.add hψ_ne).mono (torusSlice_add_superset i θ ψ S S), ?_⟩
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hraikov0 := AddCircle.haarAddCircle_real_add_ge_min (T := (1 : ℝ))
    (IsClosed.torusSlice hS).isCompact (IsClosed.torusSlice hS).isCompact hθ_ne hψ_ne
  rw [← hvol_eq] at hraikov0
  have hraikov : min (volume.real (torusSlice i θ S) + volume.real (torusSlice i ψ S)) 1 ≤
      volume.real (torusSlice i θ S + torusSlice i ψ S) := by
    simpa [min_comm] using hraikov0
  have hmono : volume.real (torusSlice i θ S + torusSlice i ψ S) ≤
      volume.real (torusSlice i (θ + ψ) (S + S)) :=
    measureReal_mono (torusSlice_add_superset i θ ψ S S)
  have hcoord : unitCoord ((θ + ψ) i) ≤ min (unitCoord (θ i) + unitCoord (ψ i)) 1 :=
    unitCoord_add_le_min (θ i) (ψ i)
  have hmin : min (unitCoord (θ i) + unitCoord (ψ i)) 1 ≤
      min (volume.real (torusSlice i θ S) + volume.real (torusSlice i ψ S)) 1 :=
    min_le_min (add_le_add hθ_le hψ_le) le_rfl
  exact (hcoord.trans hmin).trans (hraikov.trans hmono)

/-- Sumset volume inequality $\mu(\pi_i(S) + \pi_i(S)) \le \mu(S + S)$ (`lem:compression`). -/
theorem volume_torusCompress_add_le {k : ℕ} (i : Fin k) {S : Set (UnitAddTorus (Fin k))}
    (hS : IsClosed S) : volume (torusCompress i S + torusCompress i S) ≤ volume (S + S) := by
  have hSS : IsClosed (S + S) := (hS.isCompact.add hS.isCompact).isClosed
  calc volume (torusCompress i S + torusCompress i S)
      ≤ volume (torusCompress i (S + S)) := measure_mono (torusCompress_add_subset i hS)
    _ = volume (S + S) := volume_torusCompress i hSS

end CompressionProperties

section ProductContainer

/-- The image of $[0, r]$ in `UnitAddCircle`. -/
def closedUnitInterval (r : ℝ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 r

lemma closedUnitInterval_def (r : ℝ) :
    closedUnitInterval r = ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 r := by rfl

@[simp]
lemma mem_closedUnitInterval_iff (r : ℝ) (z : UnitAddCircle) :
    z ∈ closedUnitInterval r ↔ ∃ t ∈ Set.Icc (0 : ℝ) r, (t : UnitAddCircle) = z :=
  Iff.rfl

private lemma isClosed_closedUnitInterval (r : ℝ) : IsClosed (closedUnitInterval r) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' (1 : ℝ))).isClosed

private lemma nonempty_closedUnitInterval {r : ℝ} (hr : 0 ≤ r) :
    (closedUnitInterval r).Nonempty :=
  ⟨0, 0, left_mem_Icc.mpr hr, rfl⟩

private lemma closedUnitInterval_mono {r s : ℝ} (hrs : r ≤ s) :
    closedUnitInterval r ⊆ closedUnitInterval s :=
  Set.image_mono (Set.Icc_subset_Icc_right hrs)

private lemma unitCoord_le_iff_mem_closedUnitInterval {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (z : UnitAddCircle) : unitCoord z ≤ r ↔ z ∈ closedUnitInterval r := by
  refine ⟨fun h ↦ ⟨unitCoord z, ⟨unitCoord_nonneg z, h⟩, coe_unitCoord z⟩, ?_⟩
  rintro ⟨t, ⟨ht0, htr⟩, rfl⟩
  by_cases ht1 : t < 1
  · rw [unitCoord_coe_of_mem_Ico ⟨ht0, ht1⟩]; exact htr
  · have ht_eq : t = 1 := le_antisymm (htr.trans hr1) (not_lt.mp ht1)
    subst ht_eq
    have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
    rw [h1, unitCoord_zero]; exact hr0

/-- Iterated coordinate compression $\pi_0 \circ \dots \circ \pi_{k-1}(S)$ on $\mathbb{T}^k$. -/
noncomputable def torusCompressAll {k : ℕ} (S : Set (UnitAddTorus (Fin k))) :
    Set (UnitAddTorus (Fin k)) :=
  (List.finRange k).foldr torusCompress S

lemma torusCompressAll_def {k : ℕ} (S : Set (UnitAddTorus (Fin k))) :
    torusCompressAll S = (List.finRange k).foldr torusCompress S := by rfl

private lemma isClosed_foldr_torusCompress {k : ℕ} (L : List (Fin k))
    {S : Set (UnitAddTorus (Fin k))} (hS : IsClosed S) :
    IsClosed (L.foldr torusCompress S) := by
  induction L with
  | nil => exact hS
  | cons i L ih => exact isClosed_torusCompress i ih

private lemma volume_foldr_torusCompress {k : ℕ} (L : List (Fin k))
    {S : Set (UnitAddTorus (Fin k))} (hS : IsClosed S) :
    volume (L.foldr torusCompress S) = volume S := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons]
    rw [volume_torusCompress i (isClosed_foldr_torusCompress L hS), ih]

private lemma volume_foldr_torusCompress_add_le {k : ℕ} (L : List (Fin k))
    {S : Set (UnitAddTorus (Fin k))} (hS : IsClosed S) :
    volume (L.foldr torusCompress S + L.foldr torusCompress S) ≤ volume (S + S) := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih =>
    simp only [List.foldr_cons]
    exact (volume_torusCompress_add_le i (isClosed_foldr_torusCompress L hS)).trans ih

private lemma foldr_torusCompress_mono {k : ℕ} (L : List (Fin k))
    {S T : Set (UnitAddTorus (Fin k))} (hST : S ⊆ T) :
    L.foldr torusCompress S ⊆ L.foldr torusCompress T := by
  induction L with
  | nil => exact hST
  | cons i L ih => exact torusCompress_mono i ih

/-- Single-coordinate compression of a product of nonempty closed sets replaces the $\ell$-th
factor $B_\ell$ by $[0, \mu(B_\ell)] \bmod 1$ (`lem:container`). -/
theorem torusCompress_pi {k : ℕ} (ℓ : Fin k) (B : Fin k → Set UnitAddCircle)
    (hB : ∀ j, IsClosed (B j) ∧ (B j).Nonempty) :
    torusCompress ℓ (Set.univ.pi B) =
      Set.univ.pi (Function.update B ℓ (closedUnitInterval (volume.real (B ℓ)))) := by
  ext θ
  simp only [mem_torusCompress_iff, mem_univ_pi]
  by_cases hother : ∀ j, j ≠ ℓ → θ j ∈ B j
  · have hslice : torusSlice ℓ θ (Set.univ.pi B) = B ℓ :=
      torusSlice_pi_of_forall_mem ℓ θ B hother
    rw [hslice]
    have hne : (B ℓ).Nonempty := (hB ℓ).2
    simp only [hne, true_and]
    change unitCoord (θ ℓ) ≤ volume.real (B ℓ) ↔
      ∀ j, θ j ∈ Function.update B ℓ (closedUnitInterval (volume.real (B ℓ))) j
    rw [unitCoord_le_iff_mem_closedUnitInterval measureReal_nonneg measureReal_le_one]
    refine ⟨fun hℓ j ↦ ?_, fun h ↦ by simpa using h ℓ⟩
    by_cases hj : j = ℓ
    · subst hj; simpa using hℓ
    · simpa [hj] using hother j hj
  · push Not at hother
    rcases hother with ⟨j, hj_ne, hj_mem⟩
    have hslice : torusSlice ℓ θ (Set.univ.pi B) = ∅ :=
      torusSlice_pi_eq_empty ℓ θ B hj_ne hj_mem
    rw [hslice]
    simp only [Set.not_nonempty_empty, false_and, false_iff, not_forall]
    exact ⟨j, by simpa [hj_ne] using hj_mem⟩

private lemma foldr_torusCompress_pi {k : ℕ} (L : List (Fin k)) (hL : L.Nodup)
    (A : Fin k → Set UnitAddCircle) (hA : ∀ j, IsClosed (A j) ∧ (A j).Nonempty) :
    L.foldr torusCompress (Set.univ.pi A) =
      Set.univ.pi (fun j ↦ if j ∈ L then closedUnitInterval (volume.real (A j)) else A j) := by
  induction L with
  | nil => simp
  | cons ℓ L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.foldr_cons, ih hL.2]
    let B : Fin k → Set UnitAddCircle := fun j ↦
      if j ∈ L then closedUnitInterval (volume.real (A j)) else A j
    have hB : ∀ j, IsClosed (B j) ∧ (B j).Nonempty := by
      intro j
      dsimp [B]
      split_ifs
      · exact ⟨isClosed_closedUnitInterval _, nonempty_closedUnitInterval measureReal_nonneg⟩
      · exact hA j
    rw [torusCompress_pi ℓ B hB]
    congr 1
    funext j
    have hBℓ : B ℓ = A ℓ := by simp [B, hL.1]
    by_cases hj : j = ℓ
    · subst hj; simp [hBℓ]
    · simp [B, hj]

/-- Iterated compression sends $A_1 \times \dots \times A_k$ to
$[0, \mu(A_1)] \times \dots \times [0, \mu(A_k)]$ (`lem:container`). -/
theorem torusCompressAll_pi {k : ℕ} (A : Fin k → Set UnitAddCircle)
    (hA : ∀ j, IsClosed (A j) ∧ (A j).Nonempty) :
    torusCompressAll (Set.univ.pi A) =
      Set.univ.pi (fun j ↦ closedUnitInterval (volume.real (A j))) := by
  rw [torusCompressAll_def, foldr_torusCompress_pi _ (List.nodup_finRange k) A hA]
  congr 1
  funext j
  simp

end ProductContainer

section HighDimensionalDoubling

private noncomputable def toTorus {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    UnitAddTorus (Fin k) :=
  fun i ↦ ((x.ofLp i : ℝ) : UnitAddCircle)

private noncomputable def fromTorus {k : ℕ} (θ : UnitAddTorus (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ unitCoord (θ i))

private def halfOpenUnitCube (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ i, x.ofLp i ∈ Set.Ico (0 : ℝ) 1}

private def halfOpenHalfCube (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ i, x.ofLp i ∈ Set.Ico (0 : ℝ) (1 / 2)}

private lemma measurableSet_halfOpenUnitCube (k : ℕ) : MeasurableSet (halfOpenUnitCube k) := by
  have heq : halfOpenUnitCube k =
      ⋂ i : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x.ofLp i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext x; simp [halfOpenUnitCube]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable

private lemma measurableSet_halfOpenHalfCube (k : ℕ) : MeasurableSet (halfOpenHalfCube k) := by
  have heq : halfOpenHalfCube k =
      ⋂ i : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x.ofLp i) ⁻¹' Set.Ico (0 : ℝ) (1 / 2) := by
    ext x; simp [halfOpenHalfCube]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable

private lemma measurable_toTorus (k : ℕ) : Measurable (@toTorus k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact AddCircle.measurable_mk'.comp
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable

private lemma measurable_fromTorus (k : ℕ) : Measurable (@fromTorus k) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_unitCoord.comp (measurable_pi_apply i))

private lemma fromTorus_toTorus_of_mem_cube {k : ℕ} {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ halfOpenUnitCube k) : fromTorus (toTorus x) = x := by
  ext i
  exact unitCoord_coe_of_mem_Ico (hx i)

private lemma toTorus_fromTorus {k : ℕ} (θ : UnitAddTorus (Fin k)) :
    toTorus (fromTorus θ) = θ := by
  ext i
  exact coe_unitCoord (θ i)

private lemma toTorus_add {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    toTorus (x + y) = toTorus x + toTorus y := by
  ext i
  simp [toTorus]

private lemma toTorus_image_eq_preimage_of_subset_cube {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU_sub : U ⊆ halfOpenUnitCube k) :
    toTorus '' U = fromTorus ⁻¹' U := by
  ext θ
  simp only [mem_image, mem_preimage]
  refine ⟨?_, fun h ↦ ⟨fromTorus θ, h, toTorus_fromTorus θ⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [fromTorus_toTorus_of_mem_cube (hU_sub hx)]

private lemma volume_toTorus_image_eq {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU_meas : MeasurableSet U) (hU_sub : U ⊆ halfOpenUnitCube k) :
    volume (toTorus '' U) = volume U := by
  let coordMap : UnitAddTorus (Fin k) → (Fin k → ℝ) := fun θ i ↦ unitCoord (θ i)
  have hcoord_meas : Measurable coordMap :=
    measurable_pi_iff.mpr fun i ↦ measurable_unitCoord.comp (measurable_pi_apply i)
  have hmap : (volume : Measure (UnitAddTorus (Fin k))).map coordMap =
      (volume : Measure (Fin k → ℝ)).restrict
        (Set.univ.pi fun _ : Fin k ↦ Set.Ico (0 : ℝ) 1) := by
    rw [volume_pi, Measure.pi_map_pi (fun _ ↦ measurable_unitCoord.aemeasurable),
      volume_pi, Measure.restrict_pi_pi]
    congr 1; funext _
    rw [unitCoord_eq]
    simpa [zero_add] using AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0
  let V : Set (Fin k → ℝ) := (WithLp.toLp 2) ⁻¹' U
  have hV_meas : MeasurableSet V := hU_meas.preimage (PiLp.continuous_toLp 2 _).measurable
  have hV_sub : V ⊆ Set.univ.pi fun _ : Fin k ↦ Set.Ico (0 : ℝ) 1 := fun _ hv i _ ↦ hU_sub hv i
  rw [toTorus_image_eq_preimage_of_subset_cube hU_sub,
    show fromTorus ⁻¹' U = coordMap ⁻¹' V from rfl,
    ← Measure.map_apply hcoord_meas hV_meas, hmap, Measure.restrict_apply hV_meas,
    Set.inter_eq_left.mpr hV_sub,
    ← (PiLp.volume_preserving_toLp (Fin k)).measure_preimage hU_meas.nullMeasurableSet]

/-- High-dimensional torus doubling in `ℝ≥0∞` (`lem:frieman-check`): if $A_1, \dots, A_k \subseteq
\mathbb{T}$ are closed with $\mu(A_i) \le 1/2$ and $S \subseteq A_1 \times \dots \times A_k$ is
closed, then $2^k \mu(S) \le \mu(S + S)$. -/
theorem torus_doubling_of_subset_closed_half_ennreal {k : ℕ} (A : Fin k → Set UnitAddCircle)
    (hA_closed : ∀ i, IsClosed (A i)) (hA_vol : ∀ i, volume.real (A i) ≤ 1 / 2)
    {S : Set (UnitAddTorus (Fin k))} (hS_closed : IsClosed S) (hS_sub : S ⊆ Set.univ.pi A) :
    (2 : ℝ≥0∞) ^ k * volume S ≤ volume (S + S) := by
  by_cases hS_zero : volume S = 0
  · simp [hS_zero]
  by_cases hk_zero : k = 0
  · subst hk_zero
    have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hS_zero (by simp [h])
    have hSuniv : S = Set.univ := Subsingleton.eq_univ_of_nonempty hSne
    have hSSuniv : S + S = Set.univ := Subsingleton.eq_univ_of_nonempty (hSne.add hSne)
    have hvolS : volume S = 1 := by rw [hSuniv]; exact measure_univ
    have hvolSS : volume (S + S) = 1 := by rw [hSSuniv]; exact measure_univ
    rw [hvolS, hvolSS]; norm_num
  have hk_ne : k ≠ 0 := hk_zero
  have hA_ne : ∀ i, (A i).Nonempty := by
    intro i
    refine nonempty_iff_ne_empty.mpr fun hi ↦ hS_zero ?_
    have hemp : Set.univ.pi A = ∅ := by
      ext θ
      simp only [mem_univ_pi, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i, by simp [hi]⟩
    rw [hemp] at hS_sub; rw [Set.subset_empty_iff.mp hS_sub, measure_empty]
  let S' := torusCompressAll S
  have hS'_closed : IsClosed S' := isClosed_foldr_torusCompress _ hS_closed
  have hS'_vol : volume S' = volume S := volume_foldr_torusCompress _ hS_closed
  have hS'_add : volume (S' + S') ≤ volume (S + S) :=
    volume_foldr_torusCompress_add_le _ hS_closed
  have hS'_sub : S' ⊆ Set.univ.pi (fun _ : Fin k ↦ closedUnitInterval (1 / 2)) := by
    calc S' = torusCompressAll S := rfl
      _ ⊆ torusCompressAll (Set.univ.pi A) := foldr_torusCompress_mono _ hS_sub
      _ = Set.univ.pi (fun j ↦ closedUnitInterval (volume.real (A j))) :=
          torusCompressAll_pi A fun j ↦ ⟨hA_closed j, hA_ne j⟩
      _ ⊆ Set.univ.pi (fun _ : Fin k ↦ closedUnitInterval (1 / 2)) :=
          Set.pi_mono fun j _ ↦ closedUnitInterval_mono (hA_vol j)
  let G : Set (EuclideanSpace ℝ (Fin k)) := halfOpenHalfCube k ∩ toTorus ⁻¹' S'
  have hG_meas : MeasurableSet G :=
    (measurableSet_halfOpenHalfCube k).inter
      (hS'_closed.measurableSet.preimage (measurable_toTorus k))
  have hG_cube : G ⊆ halfOpenUnitCube k := fun x hx i ↦
    ⟨(hx.1 i).1, (hx.1 i).2.trans (by norm_num)⟩
  have hG_diff_null : volume (S' \ toTorus '' G) = 0 := by
    have hsub_union : S' \ toTorus '' G ⊆
        ⋃ i : Fin k, {θ : UnitAddTorus (Fin k) | θ i = ((1 / 2 : ℝ) : UnitAddCircle)} := by
      rintro θ ⟨hθS', hθG⟩
      have hnotG : fromTorus θ ∉ G := fun hmem ↦ hθG ⟨fromTorus θ, hmem, toTorus_fromTorus θ⟩
      have hnotHalf : ¬(fromTorus θ ∈ halfOpenHalfCube k) := fun hhalf ↦
        hnotG ⟨hhalf, by rwa [mem_preimage, toTorus_fromTorus]⟩
      simp only [halfOpenHalfCube, mem_ofPred_eq, not_forall] at hnotHalf
      rcases hnotHalf with ⟨i, hi⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rcases hS'_sub hθS' i (Set.mem_univ i) with ⟨t, ⟨ht0, ht1⟩, hteq⟩
      have ht_half : t = 1 / 2 := by
        by_contra hne_half
        have ht_lt : t < 1 / 2 := lt_of_le_of_ne ht1 hne_half
        have hcoord_eq : (fromTorus θ).ofLp i = t := by
          change unitCoord (θ i) = t; rw [← hteq]
          exact unitCoord_coe_of_mem_Ico ⟨ht0, ht_lt.trans (by norm_num)⟩
        exact hi (by rw [hcoord_eq]; exact ⟨ht0, ht_lt⟩)
      change θ i = ((1 / 2 : ℝ) : UnitAddCircle); rw [← hteq, ht_half]
    refine measure_mono_null hsub_union (measure_iUnion_null fun i ↦ ?_)
    have hsing : volume ({((1 / 2 : ℝ) : UnitAddCircle)} : Set UnitAddCircle) = 0 := by
      rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]; simp
    have hpre_eq : {θ : UnitAddTorus (Fin k) | θ i = ((1 / 2 : ℝ) : UnitAddCircle)} =
        (fun θ : UnitAddTorus (Fin k) ↦ θ i) ⁻¹' {((1 / 2 : ℝ) : UnitAddCircle)} := rfl
    rw [hpre_eq, volume_pi]; exact Measure.pi_eval_preimage_null _ hsing
  have hG_img_meas : MeasurableSet (toTorus '' G) := by
    rw [toTorus_image_eq_preimage_of_subset_cube hG_cube]
    exact hG_meas.preimage (measurable_fromTorus k)
  have hG_img_vol : volume (toTorus '' G) = volume S' := by
    have himg_sub : toTorus '' G ⊆ S' := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
    have hunion : toTorus '' G ∪ (S' \ toTorus '' G) = S' := Set.union_sdiff_cancel himg_sub
    calc volume (toTorus '' G)
        = volume (toTorus '' G) + volume (S' \ toTorus '' G) := by rw [hG_diff_null, add_zero]
      _ = volume (toTorus '' G ∪ (S' \ toTorus '' G)) :=
          (measure_union disjoint_sdiff_self_right
            (hS'_closed.measurableSet.diff hG_img_meas)).symm
      _ = volume S' := by rw [hunion]
  have hG_vol : volume G = volume S := by
    rw [← volume_toTorus_image_eq hG_meas hG_cube, hG_img_vol, hS'_vol]
  have hG_ne : G.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hS_zero (by rw [← hG_vol, h]; simp)
  have hS'_add_closed : IsClosed (S' + S') :=
    (hS'_closed.isCompact.add hS'_closed.isCompact).isClosed
  let H : Set (EuclideanSpace ℝ (Fin k)) := halfOpenUnitCube k ∩ toTorus ⁻¹' (S' + S')
  have hH_meas : MeasurableSet H :=
    (measurableSet_halfOpenUnitCube k).inter
      (hS'_add_closed.measurableSet.preimage (measurable_toTorus k))
  have hH_cube : H ⊆ halfOpenUnitCube k := fun _ hx ↦ hx.1
  have hGG_sub_H : G + G ⊆ H := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨fun i ↦ ⟨add_nonneg (hx.1 i).1 (hy.1 i).1, ?_⟩, ?_⟩
    · have hxi : x.ofLp i < 1 / 2 := (hx.1 i).2
      have hyi : y.ofLp i < 1 / 2 := (hy.1 i).2
      change x.ofLp i + y.ofLp i < 1; linarith
    · rw [mem_preimage, toTorus_add]; exact Set.add_mem_add hx.2 hy.2
  have hGG_vol : volume (G + G) ≤ volume (S' + S') := by
    calc volume (G + G)
        ≤ volume H := measure_mono hGG_sub_H
      _ = volume (toTorus '' H) := (volume_toTorus_image_eq hH_meas hH_cube).symm
      _ ≤ volume (S' + S') := measure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) ≠ 0 := by
    rw [finrank_euclideanSpace_fin]; exact hk_ne
  have hbm := TauCeti.volume_rpow_add_volume_rpow_le hfinrank hG_ne hG_ne
    hG_meas.nullMeasurableSet
  rw [finrank_euclideanSpace_fin, ← two_mul] at hbm
  have hpow := ENNReal.rpow_le_rpow hbm (Nat.cast_nonneg k)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg k), ENNReal.rpow_natCast,
    ENNReal.rpow_inv_rpow (Nat.cast_ne_zero.mpr hk_ne),
    ENNReal.rpow_inv_rpow (Nat.cast_ne_zero.mpr hk_ne), hG_vol] at hpow
  exact hpow.trans (hGG_vol.trans hS'_add)

/-- Real-valued high-dimensional torus doubling (`lem:frieman-check`): if $A_1, \dots, A_k
\subseteq \mathbb{T}$ are closed with $\mu(A_i) \le 1/2$ and $S \subseteq A_1 \times \dots \times
A_k$ is closed, then $2^k \mu(S) \le \mu(S + S)$. -/
theorem torus_doubling_of_subset_closed_half {k : ℕ} (A : Fin k → Set UnitAddCircle)
    (hA_closed : ∀ i, IsClosed (A i)) (hA_vol : ∀ i, volume.real (A i) ≤ 1 / 2)
    {S : Set (UnitAddTorus (Fin k))} (hS_closed : IsClosed S) (hS_sub : S ⊆ Set.univ.pi A) :
    (2 : ℝ) ^ k * volume.real S ≤ volume.real (S + S) := by
  have h := torus_doubling_of_subset_closed_half_ennreal A hA_closed hA_vol hS_closed hS_sub
  have hfin : volume (S + S) ≠ ∞ := measure_ne_top volume (S + S)
  have hreal := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at hreal
  simpa [Measure.real] using hreal

end HighDimensionalDoubling

end Papers.arxiv_2510_12933
