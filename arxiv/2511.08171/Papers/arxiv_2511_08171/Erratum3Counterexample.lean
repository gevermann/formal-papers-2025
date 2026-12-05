module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangti Jin, Fengru Wang, Jun Zou, "A Stable
   Iterative Direct Sampling Method for Elliptic Inverse Problems with Partial Cauchy Data",
   arXiv:2511.08171, https://arxiv.org/abs/2511.08171. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08171.AuxiliaryIndex
public import Papers.arxiv_2511_08171.ResolverStability

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Erratum 3 Counterexample: BFG Spectral Bound Breakdown under Unguarded Safeguard

Exhibits a concrete unit-disk system satisfying the coarse-mesh invariance condition
`𝒮 ℛ⁰ 𝒮 = ℛ⁰` and strictly positive initial denominators (`⟨ζ₁, u⟩ = π / 2 > 0`,
`⟨ζ₁, ℛ⁰ ζ₁⟩ = 9 π > 0`) in which the unguarded safeguard weight `auxEtaWeight` (`eqn25`) yields
`υ = 1` and `⟨ζ₁, η₁⟩ = -7 π / 2 < 0`, allowing a calibrated `C_λ > 0` with `1 + λ_{0,2} = 1 / 10`
whose stabilized BFG resolver `ℛ̃¹` violates the uniform spectral bound `thm1` (`eqn19`).

## Main declarations

* `Papers.«arxiv-2511.08171».erratum3_thm1_bfg_unguarded_counterexample`: unit-disk BFG
  counterexample to `thm1` under the unguarded `eqn25` weight.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.08171v1`) Section 4.3
(`eqn19`, `eqn24`, `eqn25`, `eqn30`, `eqn33`, `eqn:BFG`, `thm1`), and establishes the BFG spectral
bound counterexample under unguarded `eqn25` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_08171

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

private lemma twoCell_fin_cases {d : ℕ} {Ω : Opens (Euclid d)} (Q : CoarsePartition Ω)
    (hQ2 : Q.numCells = 2) (i0 i1 : Fin Q.numCells) (hi_ne : i0 ≠ i1) (j : Fin Q.numCells) :
    j = i0 ∨ j = i1 := by
  have huniv : ({i0, i1} : Finset (Fin Q.numCells)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hi_ne, Fintype.card_fin, hQ2])
  have hmem : j ∈ ({i0, i1} : Finset (Fin Q.numCells)) := huniv ▸ Finset.mem_univ j
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma twoCell_eLpNorm_two_eq {d : ℕ} {Ω : Opens (Euclid d)} (Q : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (hQ2 : Q.numCells = 2)
    (i0 i1 : Fin Q.numCells) (hi_ne : i0 ≠ i1)
    (hQvol0 : Q.cellVol i0 = Real.pi / 2) (hQvol1 : Q.cellVol i1 = Real.pi / 2) (a b : ℝ) :
    let χpos := Q.cellInd i0
    let χneg := Q.cellInd i1
    (eLpNorm (⇑(a • χneg + b • χpos)) 2 (VolMeasure Ω)).toReal =
      Real.sqrt ((a ^ 2 + b ^ 2) * (Real.pi / 2)) := by
  intro χpos χneg
  let f : LinftySpace Ω := a • χneg + b • χpos
  let f2 : L2VolSpace Ω := (memLp_linftySpace hfin f 2).toLp f
  have hdisj := Q.pairwise_disjoint hi_ne
  have hS0 := Q.measurableSet_cells i0
  have hS1 := Q.measurableSet_cells i1
  have hae_sq : (fun x ↦ ‖f2 x‖ ^ 2) =ᵐ[VolMeasure Ω]
      fun x ↦ (Q.cells i1).indicator (fun _ ↦ a ^ 2) x +
        (Q.cells i0).indicator (fun _ ↦ b ^ 2) x := by
    filter_upwards [(memLp_linftySpace hfin f 2).coeFn_toLp,
      Lp.coeFn_add (a • χneg) (b • χpos), Lp.coeFn_smul a χneg, Lp.coeFn_smul b χpos,
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) hS0,
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) hS1,
      Q.ae_mem_union] with x hf2 hadd hsm1 hsm2 hp hn ⟨j, hj⟩
    rw [hf2, Real.norm_eq_abs, sq_abs]
    have hfx : f x = a * χneg x + b * χpos x := by
      dsimp only [f]
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases twoCell_fin_cases Q hQ2 i0 i1 hi_ne j with rfl | rfl
    · have hn1 := Set.disjoint_left.mp hdisj hj
      have hfb : f x = b := hfx.trans <| by
        dsimp only [χneg, χpos]
        rw [CoarsePartition.cellInd_def, CoarsePartition.cellInd_def, hp, hn,
          indicator_of_mem hj, indicator_of_notMem hn1, Pi.one_apply, mul_zero, mul_one, zero_add]
      rw [hfb, indicator_of_mem hj, indicator_of_notMem hn1, zero_add]
    · have hn0 := Set.disjoint_right.mp hdisj hj
      have hfa : f x = a := hfx.trans <| by
        dsimp only [χneg, χpos]
        rw [CoarsePartition.cellInd_def, CoarsePartition.cellInd_def, hp, hn,
          indicator_of_mem hj, indicator_of_notMem hn0, Pi.one_apply, mul_one, mul_zero, add_zero]
      rw [hfa, indicator_of_mem hj, indicator_of_notMem hn0, add_zero]
  have hi1 : Integrable ((Q.cells i1).indicator (fun _ ↦ a ^ 2)) (VolMeasure Ω) :=
    (integrableOn_const (Q.vol_lt_top i1).ne).integrable_indicator hS1
  have hi0 : Integrable ((Q.cells i0).indicator (fun _ ↦ b ^ 2)) (VolMeasure Ω) :=
    (integrableOn_const (Q.vol_lt_top i0).ne).integrable_indicator hS0
  have hnorm_sq : ‖f2‖ ^ 2 = (a ^ 2 + b ^ 2) * (Real.pi / 2) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq f2, integral_congr_ae hae_sq, integral_add hi1 hi0,
      integral_indicator_const _ hS1, integral_indicator_const _ hS0, smul_eq_mul, smul_eq_mul,
      Measure.real_def, Measure.real_def, ← CoarsePartition.cellVol_def,
      ← CoarsePartition.cellVol_def, hQvol0, hQvol1]
    ring
  rw [← Lp.norm_toLp (⇑f) (memLp_linftySpace hfin f 2)]
  change ‖f2‖ = _
  rw [← Real.sqrt_sq (norm_nonneg f2), hnorm_sq]

private lemma twoCell_pairing_basis {d : ℕ} {Ω : Opens (Euclid d)} (Q : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (hQ2 : Q.numCells = 2)
    (i0 i1 : Fin Q.numCells) (hi_ne : i0 ≠ i1)
    (hQvol0 : Q.cellVol i0 = Real.pi / 2) (hQvol1 : Q.cellVol i1 = Real.pi / 2)
    (a b c e : ℝ) :
    let χpos := Q.cellInd i0
    let χneg := Q.cellInd i1
    linftyToDual hfin (a • χneg + b • χpos) (c • χneg + e • χpos) =
      (a * c + b * e) * (Real.pi / 2) := by
  intro χpos χneg
  have hdisj := Q.pairwise_disjoint hi_ne
  have hS0 := Q.measurableSet_cells i0
  have hS1 := Q.measurableSet_cells i1
  have hae : (fun x ↦ (a • χneg + b • χpos) x * (c • χneg + e • χpos) x) =ᵐ[VolMeasure Ω]
      fun x ↦ (Q.cells i1).indicator (fun _ ↦ a * c) x +
        (Q.cells i0).indicator (fun _ ↦ b * e) x := by
    filter_upwards [Lp.coeFn_add (a • χneg) (b • χpos), Lp.coeFn_add (c • χneg) (e • χpos),
      Lp.coeFn_smul a χneg, Lp.coeFn_smul b χpos, Lp.coeFn_smul c χneg, Lp.coeFn_smul e χpos,
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) hS0,
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) hS1,
      Q.ae_mem_union] with x ha1 ha2 hs1 hs2 hs3 hs4 hp hn ⟨j, hj⟩
    rw [ha1, ha2, Pi.add_apply, Pi.add_apply, hs1, hs2, hs3, hs4, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    dsimp only [χneg, χpos]
    rw [CoarsePartition.cellInd_def, CoarsePartition.cellInd_def, hp, hn]
    rcases twoCell_fin_cases Q hQ2 i0 i1 hi_ne j with rfl | rfl
    · have hn1 := Set.disjoint_left.mp hdisj hj
      simp [hj, hn1]
    · have hn0 := Set.disjoint_right.mp hdisj hj
      simp [hj, hn0]
  have hi1 : Integrable ((Q.cells i1).indicator (fun _ ↦ a * c)) (VolMeasure Ω) :=
    (integrableOn_const (Q.vol_lt_top i1).ne).integrable_indicator hS1
  have hi0 : Integrable ((Q.cells i0).indicator (fun _ ↦ b * e)) (VolMeasure Ω) :=
    (integrableOn_const (Q.vol_lt_top i0).ne).integrable_indicator hS0
  rw [linftyToDual_apply, integral_congr_ae hae, integral_add hi1 hi0,
    integral_indicator_const _ hS1, integral_indicator_const _ hS0, smul_eq_mul, smul_eq_mul,
    Measure.real_def, Measure.real_def, ← CoarsePartition.cellVol_def,
    ← CoarsePartition.cellVol_def, hQvol0, hQvol1]
  ring

private lemma twoCell_one_eq_sum {d : ℕ} {Ω : Opens (Euclid d)} (Q : CoarsePartition Ω)
    (hQ2 : Q.numCells = 2) (i0 i1 : Fin Q.numCells) (hi_ne : i0 ≠ i1) :
    let χpos := Q.cellInd i0
    let χneg := Q.cellInd i1
    (1 : LinftySpace Ω) = (1 : ℝ) • χneg + (1 : ℝ) • χpos := by
  intro χpos χneg
  rw [one_smul, one_smul, add_comm]
  have htot := sum_cellInd_eq_one Q
  have huniv : ({i0, i1} : Finset (Fin Q.numCells)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hi_ne, Fintype.card_fin, hQ2])
  rw [← huniv, Finset.sum_pair hi_ne] at htot
  exact htot.symm

private lemma twoCell_mem_admissibleSet {d : ℕ} {Ω : Opens (Euclid d)} (Q : CoarsePartition Ω)
    (hQ2 : Q.numCells = 2) (i0 i1 : Fin Q.numCells) (hi_ne : i0 ≠ i1)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    a • Q.cellInd i1 + b • Q.cellInd i0 ∈ admissibleSet Ω 0 1 := by
  let χpos := Q.cellInd i0
  let χneg := Q.cellInd i1
  have hdisj := Q.pairwise_disjoint hi_ne
  rw [mem_admissibleSet_iff_ae]
  filter_upwards [Lp.coeFn_add (a • χneg) (b • χpos), Lp.coeFn_smul a χneg, Lp.coeFn_smul b χpos,
    TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (Q.measurableSet_cells i0),
    TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (Q.measurableSet_cells i1),
    Q.ae_mem_union] with x hadd hs1 hs2 hp hn ⟨j, hj⟩
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  dsimp only [χneg, χpos]
  rw [CoarsePartition.cellInd_def, CoarsePartition.cellInd_def, hp, hn]
  rcases twoCell_fin_cases Q hQ2 i0 i1 hi_ne j with rfl | rfl
  · rw [indicator_of_mem hj, indicator_of_notMem (Set.disjoint_left.mp hdisj hj), Pi.one_apply,
      mul_zero, mul_one, zero_add]
    exact hb
  · rw [indicator_of_mem hj, indicator_of_notMem (Set.disjoint_right.mp hdisj hj), Pi.one_apply,
      mul_one, mul_zero, add_zero]
    exact ha

private lemma twoCell_auxTildeEta {d : ℕ} {Ω : Opens (Euclid d)} (Q : CoarsePartition Ω)
    (hQ2 : Q.numCells = 2) (i0 i1 : Fin Q.numCells) (hi_ne : i0 ≠ i1)
    (uneg upos rneg rpos : ℝ) :
    let χpos := Q.cellInd i0
    let χneg := Q.cellInd i1
    let fn := fun u r : ℝ ↦ if u = 1 then max 1 r else if u = 0 then min 0 r else u
    auxTildeEta 0 1 (uneg • χneg + upos • χpos) (rneg • χneg + rpos • χpos) =
      fn uneg rneg • χneg + fn upos rpos • χpos := by
  intro χpos χneg fn
  let u := uneg • χneg + upos • χpos
  let r := rneg • χneg + rpos • χpos
  let o := fn uneg rneg • χneg + fn upos rpos • χpos
  have hdisj := Q.pairwise_disjoint hi_ne
  have hS0 := Q.measurableSet_cells i0
  have hS1 := Q.measurableSet_cells i1
  refine Lp.ext ?_
  filter_upwards [coeFn_auxTildeEta 0 1 u r,
    Lp.coeFn_add (uneg • χneg) (upos • χpos), Lp.coeFn_smul uneg χneg, Lp.coeFn_smul upos χpos,
    Lp.coeFn_add (rneg • χneg) (rpos • χpos), Lp.coeFn_smul rneg χneg, Lp.coeFn_smul rpos χpos,
    Lp.coeFn_add (fn uneg rneg • χneg) (fn upos rpos • χpos),
    Lp.coeFn_smul (fn uneg rneg) χneg, Lp.coeFn_smul (fn upos rpos) χpos,
    TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) hS0,
    TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) hS1,
    Q.ae_mem_union] with x htil hu hs1 hs2 hr hs3 hs4 ho hs5 hs6 hp hn ⟨j, hj⟩
  rw [htil]
  have hux : u x = uneg * χneg x + upos * χpos x := by
    dsimp only [u]
    rw [hu, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hrx : r x = rneg * χneg x + rpos * χpos x := by
    dsimp only [r]
    rw [hr, Pi.add_apply, hs3, hs4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hox : o x = fn uneg rneg * χneg x + fn upos rpos * χpos x := by
    dsimp only [o]
    rw [ho, Pi.add_apply, hs5, hs6, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rcases twoCell_fin_cases Q hQ2 i0 i1 hi_ne j with rfl | rfl
  · have hn1 := Set.disjoint_left.mp hdisj hj
    have hc1 : χpos x = 1 := by
      dsimp only [χpos]; rw [CoarsePartition.cellInd_def, hp, indicator_of_mem hj, Pi.one_apply]
    have hc0 : χneg x = 0 := by
      dsimp only [χneg]; rw [CoarsePartition.cellInd_def, hn, indicator_of_notMem hn1]
    rw [hux, hrx, hox, hc1, hc0]; simp only [mul_zero, mul_one, zero_add, fn]
  · have hn0 := Set.disjoint_right.mp hdisj hj
    have hc1 : χneg x = 1 := by
      dsimp only [χneg]; rw [CoarsePartition.cellInd_def, hn, indicator_of_mem hj, Pi.one_apply]
    have hc0 : χpos x = 0 := by
      dsimp only [χpos]; rw [CoarsePartition.cellInd_def, hp, indicator_of_notMem hn0]
    rw [hux, hrx, hox, hc1, hc0]; simp only [mul_zero, mul_one, add_zero, fn]

private lemma smul2_sub_smul2 {M : Type*} [AddCommGroup M] [Module ℝ M]
    (a b c d : ℝ) (x y : M) :
    (a • x + b • y) - (c • x + d • y) = (a - c) • x + (b - d) • y := by
  module

private lemma bfg_w_combo {M : Type*} [AddCommGroup M] [Module ℝ M]
    (a b r d e : ℝ) (x y : M) :
    (2 : ℝ) • (a • x + b • y) - r • (d • x + e • y) =
      (2 * a - r * d) • x + (2 * b - r * e) • y := by
  module

private lemma stabilizedResolver_one_bfg_eval {d : ℕ} {Ω : Opens (Euclid d)}
    (P : CoarsePartition Ω) (hfin : volume (Ω : Set (Euclid d)) < ⊤) (D : LinftySpace Ω)
    (p pstar : ℝ≥0∞) (cLam : ℝ) (ζseq : ℕ → StrongDual ℝ (LinftySpace Ω))
    (ηseq : ℕ → LinftySpace Ω) {ζ₁ : StrongDual ℝ (LinftySpace Ω)} {η₁ : LinftySpace Ω}
    (hζ0 : ζseq 0 = ζ₁) (hη0 : ηseq 0 = η₁) (ξ : StrongDual ℝ (LinftySpace Ω))
    {v0 vd lamVal : ℝ} (h0 : ξ (initialResolver P D ξ) = v0)
    (hd : ξ (stabilizerConjugate P hfin (bfgDelta ζ₁ η₁ (initialResolver P D ζ₁)) ξ) = vd)
    (hl : 1 + bfgDamping Ω p pstar cLam ζ₁ η₁ (initialResolver P D ζ₁) = lamVal) :
    ξ (stabilizedResolver .bfg P hfin D p pstar cLam ζseq ηseq 1 ξ) = v0 + lamVal⁻¹ * vd := by
  have hR := stabilizedResolver_zero .bfg P hfin D p pstar cLam ζseq ηseq
  have hcorr : resolverCorrection .bfg (ζseq 0) (ηseq 0)
      (stabilizedResolver .bfg P hfin D p pstar cLam ζseq ηseq 0 (ζseq 0)) =
      bfgDelta ζ₁ η₁ (initialResolver P D ζ₁) := by rw [hR, hζ0, hη0, resolverCorrection_def]
  have hdamp : resolverDamping Ω .bfg p pstar cLam (ζseq 0) (ηseq 0)
      (stabilizedResolver .bfg P hfin D p pstar cLam ζseq ηseq 0 (ζseq 0)) =
      bfgDamping Ω p pstar cLam ζ₁ η₁ (initialResolver P D ζ₁) := by
    rw [hR, hζ0, hη0, resolverDamping_def]
  have hstep : ∀ (R₀ R' T : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) (l l' : ℝ),
      R' = R₀ → l = l' → ξ (R₀ ξ) = v0 → ξ (T ξ) = vd → 1 + l' = lamVal →
      ξ ((R₀ + (1 + l)⁻¹ • (R' - R₀ + T)) ξ) = v0 + lamVal⁻¹ * vd := by
    rintro R₀ R' T l l' rfl rfl hr0 hT hlam
    rw [sub_self, zero_add, add_apply, smul_apply, map_add, map_smul, smul_eq_mul, hr0, hlam, hT]
  rw [stabilizedResolver_succ]; dsimp only
  refine hstep _ _ _ _ _ hR hdamp h0 ?_ hl
  rwa [hcorr]

private lemma erratum3_bfg_setup {d : ℕ} {Ω : Opens (Euclid d)} (P Q : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (hP1 : P.numCells = 1)
    (hPvol : ∀ j, P.cellVol j = Real.pi)
    (hV : (VolMeasure Ω Set.univ).toReal = Real.pi) (hQ2 : Q.numCells = 2)
    (i0 i1 : Fin Q.numCells) (hi_ne : i0 ≠ i1)
    (hQvol0 : Q.cellVol i0 = Real.pi / 2) (hQvol1 : Q.cellVol i1 = Real.pi / 2) :
    let χpos := Q.cellInd i0
    let χneg := Q.cellInd i1
    let D : LinftySpace Ω := 1
    let u : LinftySpace Ω := (1 / 2 : ℝ) • χneg + (1 : ℝ) • χpos
    let ζ₁ := linftyToDual hfin ((10 : ℝ) • χneg - (4 : ℝ) • χpos)
    let r₁ : LinftySpace Ω := initialResolver P D ζ₁
    let ηtilde := auxTildeEta 0 1 u r₁
    let υ := auxEtaWeight ζ₁ u r₁ ηtilde
    let η₁ := auxEtaConvex υ ηtilde u
    let cLam : ℝ := (9 / 10 : ℝ) * ((5 / 196 : ℝ) * Real.sqrt 46657 * Real.pi)⁻¹
    let ξ := linftyToDual hfin 1
    stabilizerConjugate P hfin (initialResolver P D) = initialResolver P D ∧
      u ∈ admissibleSet Ω 0 1 ∧
      ζ₁ u = Real.pi / 2 ∧ 0 < ζ₁ u ∧
      ζ₁ r₁ = 9 * Real.pi ∧ 0 < ζ₁ r₁ ∧
      υ = 1 ∧ ζ₁ η₁ = -(7 / 2 : ℝ) * Real.pi ∧ ζ₁ η₁ < 0 ∧
      0 < cLam ∧ 1 + bfgDamping Ω 2 2 cLam ζ₁ η₁ r₁ = 1 / 10 ∧
      ξ (initialResolver P D ξ) = Real.pi ∧
      ξ (stabilizerConjugate P hfin (bfgDelta ζ₁ η₁ r₁) ξ) = (35 / 8 : ℝ) * Real.pi := by
  intro χpos χneg D u ζ₁ r₁ ηtilde υ η₁ cLam ξ
  have hcoarse : stabilizerConjugate P hfin (initialResolver P D) = initialResolver P D :=
    stabilizerConjugate_initialResolver_one P hfin
  let j0 : Fin P.numCells := ⟨0, P.numCells_pos⟩
  have hj0_eq : ∀ j : Fin P.numCells, j = j0 := fun j ↦
    Fin.ext (Nat.lt_one_iff.mp (j.isLt.trans_eq hP1))
  have hcell0 : P.cellInd j0 = 1 := by
    have htot := sum_cellInd_eq_one P
    rwa [Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (hj0_eq j) hj) (by simp)] at htot
  have hR0_eq : ∀ z : StrongDual ℝ (LinftySpace Ω),
      initialResolver P D z = (Real.pi⁻¹ * z 1) • (1 : LinftySpace Ω) := fun z ↦ by
    change initialResolver P 1 z = _
    rw [initialResolver_one, stabilizer_apply,
      Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (hj0_eq j) hj) (by simp), hcell0, hPvol j0]
  have h1_sum : (1 : LinftySpace Ω) = (1 : ℝ) • χneg + (1 : ℝ) • χpos :=
    twoCell_one_eq_sum Q hQ2 i0 i1 hi_ne
  have hζ₁_sub : ((10 : ℝ) • χneg - (4 : ℝ) • χpos) = (10 : ℝ) • χneg + (-4 : ℝ) • χpos := by
    rw [sub_eq_add_neg, neg_smul]
  have hu_mem : u ∈ admissibleSet Ω 0 1 :=
    twoCell_mem_admissibleSet Q hQ2 i0 i1 hi_ne ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
  have hζ₁u : ζ₁ u = Real.pi / 2 := by
    dsimp only [ζ₁, u]
    rw [hζ₁_sub, twoCell_pairing_basis Q hfin hQ2 i0 i1 hi_ne hQvol0 hQvol1 10 (-4) (1 / 2) 1]
    ring
  have hζ₁u_pos : 0 < ζ₁ u := by rw [hζ₁u]; positivity
  have hζ₁_1 : ζ₁ 1 = 3 * Real.pi := by
    dsimp only [ζ₁]
    rw [hζ₁_sub, h1_sum, twoCell_pairing_basis Q hfin hQ2 i0 i1 hi_ne hQvol0 hQvol1 10 (-4) 1 1]
    ring
  have hr₁_eq : r₁ = (3 : ℝ) • (1 : LinftySpace Ω) := by
    dsimp only [r₁]; rw [hR0_eq ζ₁, hζ₁_1]; congr 1; field_simp [Real.pi_ne_zero]
  have hζ₁r₁ : ζ₁ r₁ = 9 * Real.pi := by
    rw [hr₁_eq, map_smul, smul_eq_mul, hζ₁_1]; ring
  have hζ₁r₁_pos : 0 < ζ₁ r₁ := by rw [hζ₁r₁]; positivity
  have hr₁_basis : r₁ = (3 : ℝ) • χneg + (3 : ℝ) • χpos := by
    rw [hr₁_eq, h1_sum, smul_add, smul_smul, smul_smul]; norm_num
  have hηtil_eq : ηtilde = (1 / 2 : ℝ) • χneg + (3 : ℝ) • χpos := by
    dsimp only [ηtilde, u]
    rw [hr₁_basis, twoCell_auxTildeEta Q hQ2 i0 i1 hi_ne]
    have hc1 : (if (1 / 2 : ℝ) = 1 then max 1 (3 : ℝ)
        else if (1 / 2 : ℝ) = 0 then min 0 3 else (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    have hc2 : (if (1 : ℝ) = 1 then max 1 (3 : ℝ)
        else if (1 : ℝ) = 0 then min 0 3 else (1 : ℝ)) = 3 := by norm_num
    dsimp only
    rw [hc1, hc2]
  have hζηtil : ζ₁ ηtilde = -(7 / 2 : ℝ) * Real.pi := by
    dsimp only [ζ₁]
    rw [hζ₁_sub, hηtil_eq,
      twoCell_pairing_basis Q hfin hQ2 i0 i1 hi_ne hQvol0 hQvol1 10 (-4) (1 / 2) 3]
    ring
  have hυ : υ = 1 := by
    dsimp only [υ]; rw [auxEtaWeight_def]; split_ifs with hcond
    · exfalso; linarith [hcond.1, Real.pi_pos, hζ₁u, hζ₁r₁]
    · rfl
  have hη₁_eq : η₁ = (1 / 2 : ℝ) • χneg + (3 : ℝ) • χpos := by
    dsimp only [η₁]
    rw [hυ, auxEtaConvex_apply, sub_self, zero_smul, add_zero, one_smul, hηtil_eq]
  have hζη₁ : ζ₁ η₁ = -(7 / 2 : ℝ) * Real.pi := by
    dsimp only [η₁]
    rw [auxEtaConvex_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hυ, hζηtil]
    ring
  have hζη₁_neg : ζ₁ η₁ < 0 := by rw [hζη₁]; linarith [Real.pi_pos]
  have hdiff_eq : η₁ - r₁ = (-5 / 2 : ℝ) • χneg + (0 : ℝ) • χpos := by
    rw [hη₁_eq, hr₁_basis, smul2_sub_smul2]; norm_num
  have hζ₁_diff : ζ₁ (η₁ - r₁) = -(25 / 2 : ℝ) * Real.pi := by
    dsimp only [ζ₁]
    rw [hζ₁_sub, hdiff_eq,
      twoCell_pairing_basis Q hfin hQ2 i0 i1 hi_ne hQvol0 hQvol1 10 (-4) (-5 / 2) 0]
    ring
  have hw_eq : (2 : ℝ) • (η₁ - r₁) - (ζ₁ (η₁ - r₁) / ζ₁ η₁) • η₁ =
      (-95 / 14 : ℝ) • χneg + (-150 / 14 : ℝ) • χpos := by
    have hrat : ζ₁ (η₁ - r₁) / ζ₁ η₁ = 25 / 7 := by
      rw [hζ₁_diff, hζη₁]; field_simp [Real.pi_ne_zero]
    rw [hrat, hdiff_eq, hη₁_eq, bfg_w_combo]; norm_num
  have hM_pos : 0 < (5 / 196 : ℝ) * Real.sqrt 46657 * Real.pi := by positivity
  have hcLam_pos : 0 < cLam := mul_pos (by norm_num) (inv_pos.mpr hM_pos)
  have hinv_2 : invConjExp (2 : ℝ≥0∞) = 1 / 2 := by
    rw [invConjExp_def, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hbfg_val : bfgDamping Ω 2 2 cLam ζ₁ η₁ r₁ =
      -(cLam * ((5 / 196 : ℝ) * Real.sqrt 46657 * Real.pi)) := by
    rw [bfgDamping_def]; dsimp only
    rw [hw_eq, hζη₁, hη₁_eq, twoCell_eLpNorm_two_eq Q hfin hQ2 i0 i1 hi_ne hQvol0 hQvol1 (1 / 2) 3,
      twoCell_eLpNorm_two_eq Q hfin hQ2 i0 i1 hi_ne hQvol0 hQvol1 (-95 / 14) (-150 / 14),
      hinv_2, hV]
    have hpow : Real.pi ^ (2 * (1 / 2 : ℝ)) = Real.pi := by
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have hsqrt_prod :
        Real.sqrt (((1 / 2 : ℝ) ^ 2 + 3 ^ 2) * (Real.pi / 2)) *
          Real.sqrt (((-95 / 14 : ℝ) ^ 2 + (-150 / 14 : ℝ) ^ 2) * (Real.pi / 2)) =
          (5 / 56 : ℝ) * Real.sqrt 46657 * Real.pi := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : (((1 / 2 : ℝ) ^ 2 + 3 ^ 2) * (Real.pi / 2)) *
            (((-95 / 14 : ℝ) ^ 2 + (-150 / 14 : ℝ) ^ 2) * (Real.pi / 2)) =
          ((5 / 56 : ℝ) * Real.pi) ^ 2 * 46657 := by ring
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    rw [hpow, show cLam * Real.pi *
        (Real.sqrt (((1 / 2 : ℝ) ^ 2 + 3 ^ 2) * (Real.pi / 2)) / (-(7 / 2 : ℝ) * Real.pi)) *
        Real.sqrt (((-95 / 14 : ℝ) ^ 2 + (-150 / 14 : ℝ) ^ 2) * (Real.pi / 2)) =
        cLam * Real.pi / (-(7 / 2 : ℝ) * Real.pi) *
          (Real.sqrt (((1 / 2 : ℝ) ^ 2 + 3 ^ 2) * (Real.pi / 2)) *
            Real.sqrt (((-95 / 14 : ℝ) ^ 2 + (-150 / 14 : ℝ) ^ 2) * (Real.pi / 2))) by ring,
      hsqrt_prod]
    field_simp [Real.pi_ne_zero]; ring
  have h1lam : 1 + bfgDamping Ω 2 2 cLam ζ₁ η₁ r₁ = 1 / 10 := by
    rw [hbfg_val]; dsimp only [cLam]
    rw [mul_assoc, inv_mul_cancel₀ hM_pos.ne', mul_one]; norm_num
  have hξ1 : ξ (1 : LinftySpace Ω) = Real.pi := by
    dsimp only [ξ]; rw [h1_sum, twoCell_pairing_basis Q hfin hQ2 i0 i1 hi_ne hQvol0 hQvol1 1 1 1 1]
    ring
  have hSξ : stabilizer P ξ = (1 : LinftySpace Ω) := by
    rw [stabilizer_apply, Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (hj0_eq j) hj) (by simp),
      hcell0, hPvol j0, hξ1, inv_mul_cancel₀ Real.pi_ne_zero, one_smul]
  have hξ_eq : linftyToDual hfin (stabilizer P ξ) = ξ := by rw [hSξ]
  have hξ_R0 : ξ (initialResolver P D ξ) = Real.pi := by
    rw [hR0_eq ξ, map_smul, smul_eq_mul, hξ1]; field_simp [Real.pi_ne_zero]
  have hξ_η₁ : ξ η₁ = (7 / 4 : ℝ) * Real.pi := by
    dsimp only [ξ]
    rw [h1_sum, hη₁_eq, twoCell_pairing_basis Q hfin hQ2 i0 i1 hi_ne hQvol0 hQvol1 1 1 (1 / 2) 3]
    ring
  have hξ_diff : ξ (η₁ - r₁) = -(5 / 4 : ℝ) * Real.pi := by
    dsimp only [ξ]
    rw [h1_sum, hdiff_eq,
      twoCell_pairing_basis Q hfin hQ2 i0 i1 hi_ne hQvol0 hQvol1 1 1 (-5 / 2) 0]
    ring
  have hξ_delta :
      ξ (stabilizerConjugate P hfin (bfgDelta ζ₁ η₁ r₁) ξ) = (35 / 8 : ℝ) * Real.pi := by
    rw [stabilizerConjugate_pairing_eq, hξ_eq, bfgDelta_apply, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, hξ_η₁, hξ_diff, hζη₁, hζ₁_diff]
    field_simp [Real.pi_ne_zero]; ring
  exact ⟨hcoarse, hu_mem, hζ₁u, hζ₁u_pos, hζ₁r₁, hζ₁r₁_pos, hυ, hζη₁, hζη₁_neg, hcLam_pos,
    h1lam, hξ_R0, hξ_delta⟩

private lemma erratum3_bfg_core {d : ℕ} {Ω : Opens (Euclid d)} (P Q : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (hP1 : P.numCells = 1)
    (hPvol : ∀ j, P.cellVol j = Real.pi) (hPmesh : P.meshFloor = Real.pi)
    (hV : (VolMeasure Ω Set.univ).toReal = Real.pi) (hQ2 : Q.numCells = 2)
    (i0 i1 : Fin Q.numCells) (hi_ne : i0 ≠ i1)
    (hQvol0 : Q.cellVol i0 = Real.pi / 2) (hQvol1 : Q.cellVol i1 = Real.pi / 2)
    (hD_norm : ‖(1 : LinftySpace Ω)‖ = 1)
    (hξ_norm : ‖linftyToDual hfin (1 : LinftySpace Ω)‖ = Real.pi) :
    let χpos := Q.cellInd i0
    let χneg := Q.cellInd i1
    let D : LinftySpace Ω := 1
    let u : LinftySpace Ω := (1 / 2 : ℝ) • χneg + (1 : ℝ) • χpos
    let ζ₁ := linftyToDual hfin ((10 : ℝ) • χneg - (4 : ℝ) • χpos)
    let r₁ : LinftySpace Ω := initialResolver P D ζ₁
    let ηtilde := auxTildeEta 0 1 u r₁
    let υ := auxEtaWeight ζ₁ u r₁ ηtilde
    let η₁ := auxEtaConvex υ ηtilde u
    let cLam : ℝ := (9 / 10 : ℝ) * ((5 / 196 : ℝ) * Real.sqrt 46657 * Real.pi)⁻¹
    let ζseq : ℕ → StrongDual ℝ (LinftySpace Ω) := fun _ ↦ ζ₁
    let ηseq : ℕ → LinftySpace Ω := fun _ ↦ η₁
    let ξ := linftyToDual hfin 1
    stabilizerConjugate P hfin (initialResolver P D) = initialResolver P D ∧
      u ∈ admissibleSet Ω 0 1 ∧
      ζ₁ u = Real.pi / 2 ∧ 0 < ζ₁ u ∧
      ζ₁ r₁ = 9 * Real.pi ∧ 0 < ζ₁ r₁ ∧
      υ = 1 ∧ ζ₁ η₁ = -(7 / 2 : ℝ) * Real.pi ∧ ζ₁ η₁ < 0 ∧
      0 < cLam ∧ 1 + bfgDamping Ω 2 2 cLam ζ₁ η₁ r₁ = 1 / 10 ∧
      ξ (stabilizedResolver .bfg P hfin D 2 2 cLam ζseq ηseq 1 ξ) = (179 / 4 : ℝ) * Real.pi ∧
      (P.meshFloor⁻¹ * ‖D‖ + (cLam * P.meshFloor ^ 2)⁻¹) * ‖ξ‖ ^ 2 =
        (1 + (25 / 882 : ℝ) * Real.sqrt 46657) * Real.pi ∧
      (P.meshFloor⁻¹ * ‖D‖ + (cLam * P.meshFloor ^ 2)⁻¹) * ‖ξ‖ ^ 2 <
        ξ (stabilizedResolver .bfg P hfin D 2 2 cLam ζseq ηseq 1 ξ) := by
  intro χpos χneg D u ζ₁ r₁ ηtilde υ η₁ cLam ζseq ηseq ξ
  obtain ⟨hcoarse, hu_mem, hζ₁u, hζ₁u_pos, hζ₁r₁, hζ₁r₁_pos, hυ, hζη₁, hζη₁_neg, hcLam_pos,
      h1lam, hξ_R0, hξ_delta⟩ :=
    erratum3_bfg_setup P Q hfin hP1 hPvol hV hQ2 i0 i1 hi_ne hQvol0 hQvol1
  have hR1_val : ξ (stabilizedResolver .bfg P hfin D 2 2 cLam ζseq ηseq 1 ξ) =
      (179 / 4 : ℝ) * Real.pi := by
    have h0 := stabilizedResolver_one_bfg_eval P hfin D 2 2 cLam ζseq ηseq rfl rfl ξ hξ_R0
      hξ_delta h1lam
    rw [h0]; ring
  have hrhs_val : (P.meshFloor⁻¹ * ‖D‖ + (cLam * P.meshFloor ^ 2)⁻¹) * ‖ξ‖ ^ 2 =
      (1 + (25 / 882 : ℝ) * Real.sqrt 46657) * Real.pi := by
    rw [hPmesh, hD_norm, hξ_norm]
    dsimp only [cLam]
    field_simp [Real.pi_ne_zero]; ring
  have hlt_bound : (1 + (25 / 882 : ℝ) * Real.sqrt 46657) * Real.pi < (179 / 4 : ℝ) * Real.pi := by
    have hsqrt_lt : Real.sqrt 46657 < 217 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  refine ⟨hcoarse, hu_mem, hζ₁u, hζ₁u_pos, hζ₁r₁, hζ₁r₁_pos, hυ, hζη₁, hζη₁_neg, hcLam_pos,
    h1lam, hR1_val, hrhs_val, ?_⟩
  rw [hrhs_val, hR1_val]
  exact hlt_bound

private lemma unitDiskOneCellPartition_numCells_eq : unitDiskOneCellPartition.numCells = 1 := by
  let P := unitDiskOneCellPartition
  let ξ := linftyToDual unitDisk_volume_lt_top (1 : LinftySpace unitDisk)
  have h11 : ξ 1 = Real.pi := by
    change linftyToDual unitDisk_volume_lt_top 1 1 = Real.pi
    rw [linftyToDual_apply]
    have hae : (fun x ↦ (1 : LinftySpace unitDisk) x * (1 : LinftySpace unitDisk) x) =ᵐ[
        VolMeasure unitDisk] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_one (E := ℝ) (μ := VolMeasure unitDisk)] with x h1
      rw [h1, Pi.one_apply, mul_one]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      unitDisk_volume_eq]
  have hsum : (∑ j : Fin P.numCells, P.cellVol j) = Real.pi := by
    calc (∑ j : Fin P.numCells, P.cellVol j)
        = ∑ j : Fin P.numCells, ξ (P.cellInd j) :=
          Finset.sum_congr rfl fun j _ ↦ (linftyToDual_one_cellInd P _ j).symm
      _ = ξ (∑ j : Fin P.numCells, P.cellInd j) := (map_sum _ _ _).symm
      _ = ξ 1 := by rw [sum_cellInd_eq_one]
      _ = Real.pi := h11
  simp only [P, unitDiskOneCellPartition_cellVol, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (hsum.trans (one_mul Real.pi).symm)

private lemma norm_linftyToDual_one_unitDisk :
    ‖linftyToDual unitDisk_volume_lt_top 1‖ = Real.pi := by
  rw [linftyToDual_def, ContinuousLinearMap.comp_apply, norm_l1ToDual]
  exact (linftyToL1_one_norm unitDisk_volume_lt_top).trans unitDisk_volume_eq

/-- **Erratum 3 counterexample (BFG spectral bound violation under unguarded `auxEtaWeight`)**: on
`unitDisk` with `P = unitDiskOneCellPartition` (which satisfies `𝒮 ℛ⁰ 𝒮 = ℛ⁰`), bounded positive
weight `D = 1`, `p = p* = 2`, `u = (1/2) χ_{S₋} + χ_{S₊} ∈ [0, 1]`, and
`ζ₁ = linftyToDual (10 χ_{S₋} - 4 χ_{S₊})`, the initial pairings are strictly positive
(`⟨ζ₁, u⟩ = π/2 > 0`, `⟨ζ₁, ℛ⁰ ζ₁⟩ = 9π > 0`), yet the unguarded `auxEtaWeight` returns `υ = 1`
and `⟨ζ₁, η₁⟩ = -7π/2 < 0`. With `cLam = (9/10) ((5/196) √46657 π)⁻¹ > 0`, the BFG damping
denominator stays strictly positive (`1 + λ_{0,2} = 1/10 > 0`), yet at `ξ = linftyToDual 1` we have
`⟨ξ, ℛ̃¹ ξ⟩ = (179/4) π > (1 + (25/882) √46657) π = (h⁻¹ ‖D‖ + (cLam h²)⁻¹) ‖ξ‖²`, directly
refuting Theorem 1 without the repaired safeguard. -/
theorem erratum3_thm1_bfg_unguarded_counterexample :
    let P := unitDiskOneCellPartition
    let hi0 : unitDiskHalfPartition.numCells = 2 := unitDiskHalfPartition_numCells
    let χpos := unitDiskHalfPartition.cellInd ⟨0, unitDiskHalfPartition.numCells_pos⟩
    let χneg := unitDiskHalfPartition.cellInd ⟨1, by omega⟩
    let D : LinftySpace unitDisk := 1
    let u : LinftySpace unitDisk := (1 / 2 : ℝ) • χneg + (1 : ℝ) • χpos
    let ζ₁ := linftyToDual unitDisk_volume_lt_top ((10 : ℝ) • χneg - (4 : ℝ) • χpos)
    let r₁ : LinftySpace unitDisk := initialResolver P D ζ₁
    let ηtilde := auxTildeEta 0 1 u r₁
    let υ := auxEtaWeight ζ₁ u r₁ ηtilde
    let η₁ := auxEtaConvex υ ηtilde u
    let cLam : ℝ := (9 / 10 : ℝ) * ((5 / 196 : ℝ) * Real.sqrt 46657 * Real.pi)⁻¹
    let ζseq : ℕ → StrongDual ℝ (LinftySpace unitDisk) := fun _ ↦ ζ₁
    let ηseq : ℕ → LinftySpace unitDisk := fun _ ↦ η₁
    let ξ := linftyToDual unitDisk_volume_lt_top 1
    stabilizerConjugate P unitDisk_volume_lt_top (initialResolver P D) = initialResolver P D ∧
      u ∈ admissibleSet unitDisk 0 1 ∧
      ζ₁ u = Real.pi / 2 ∧ 0 < ζ₁ u ∧
      ζ₁ r₁ = 9 * Real.pi ∧ 0 < ζ₁ r₁ ∧
      υ = 1 ∧ ζ₁ η₁ = -(7 / 2 : ℝ) * Real.pi ∧ ζ₁ η₁ < 0 ∧
      0 < cLam ∧ 1 + bfgDamping unitDisk 2 2 cLam ζ₁ η₁ r₁ = 1 / 10 ∧
      ξ (stabilizedResolver .bfg P unitDisk_volume_lt_top D 2 2 cLam ζseq ηseq 1 ξ) =
        (179 / 4 : ℝ) * Real.pi ∧
      (P.meshFloor⁻¹ * ‖D‖ + (cLam * P.meshFloor ^ 2)⁻¹) * ‖ξ‖ ^ 2 =
        (1 + (25 / 882 : ℝ) * Real.sqrt 46657) * Real.pi ∧
      (P.meshFloor⁻¹ * ‖D‖ + (cLam * P.meshFloor ^ 2)⁻¹) * ‖ξ‖ ^ 2 <
        ξ (stabilizedResolver .bfg P unitDisk_volume_lt_top D 2 2 cLam ζseq ηseq 1 ξ) := by
  exact erratum3_bfg_core unitDiskOneCellPartition unitDiskHalfPartition unitDisk_volume_lt_top
    unitDiskOneCellPartition_numCells_eq unitDiskOneCellPartition_cellVol
    unitDiskOneCellPartition_meshFloor unitDisk_volume_eq unitDiskHalfPartition_numCells
    ⟨0, unitDiskHalfPartition.numCells_pos⟩ ⟨1, by have := unitDiskHalfPartition_numCells; omega⟩
    (by intro h; have hv := congrArg Fin.val h; norm_num at hv)
    (unitDiskHalfPartition_cellVol _) (unitDiskHalfPartition_cellVol _)
    (by have _inst : NeZero (VolMeasure unitDisk) := ⟨unitDisk_volMeasure_ne_zero⟩; simp)
    norm_linftyToDual_one_unitDisk

end Papers.arxiv_2511_08171
