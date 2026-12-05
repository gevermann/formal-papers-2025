module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Bogatyi, E. A. Reznichenko, A. A.
   Tuzhilin, "Surjective Mappings in the Hyers--Ulam Theorem and the Gromov--Hausdorff
   Distance", arXiv:2512.22776 (v1), https://arxiv.org/abs/2512.22776v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_22776/README.md.
-/

public import Papers.arxiv_2512_22776.CardinalHomogeneousGH
public import Papers.arxiv_2512_22776.DeltaSurjective

/-!
# Bijections from $\delta$-Surjective $d$-Isometries

Formalization of the second half of Section 5 (Theorem `\ref{thm:sur}`, Proposition
`\ref{prop:Hhat}`, Proposition `\ref{prop:sur2}`, and Theorem `\ref{thm:sur2}`) of S. A. Bogatyĭ,
E. A. Reznichenko, and A. A. Tuzhilin, *Surjective Mappings in the Hyers--Ulam Theorem and the
Gromov--Hausdorff Distance* (`arXiv:2512.22776`,
`ghm-10english.tex`, staged `2025-12-28`).

## Main declarations

- **Theorem `\ref{thm:sur}` & near-bijection refinement**:
  `Papers.arxiv_2512_22776.exists_equiv_isDIsometry_of_isDeltaSurjective_lift`,
  `Papers.arxiv_2512_22776.exists_equiv_isDIsometry_of_isDeltaSurjective`,
  `Papers.arxiv_2512_22776.exists_equiv_isDIsometry_near_of_isDeltaSurjective_lift`,
  `Papers.arxiv_2512_22776.exists_equiv_isDIsometry_near_of_isDeltaSurjective`.
- **Propositions `\ref{prop:Hhat}` and `\ref{prop:sur2}`**:
  `Papers.arxiv_2512_22776.exists_map_subtype_bounds_of_isDeltaSurjectiveOnto`,
  `Papers.arxiv_2512_22776.exists_isDeltaSurjective_isDIsometry_subtype_of_isDeltaSurjectiveOnto`.
- **Theorem `\ref{thm:sur2}`**:
  `Papers.arxiv_2512_22776.exists_equiv_subtype_isDIsometry_of_isDeltaSurjectiveOnto_lift`,
  `Papers.arxiv_2512_22776.exists_equiv_subtype_isDIsometry_of_isDeltaSurjectiveOnto`.
- **Non-vacuity witnesses**:
  `Papers.arxiv_2512_22776.exists_equiv_isDIsometry_real_witness`,
  `Papers.arxiv_2512_22776.exists_equiv_subtype_isDIsometry_Ioo_witness`.

## Source correspondence

In `ghm-10english.tex`, Section 5 (lines 506–536):

- Theorem `\label{thm:sur}` (lines 506–511): `exists_equiv_isDIsometry_of_isDeltaSurjective_lift`,
  `exists_equiv_isDIsometry_of_isDeltaSurjective`,
  `exists_equiv_isDIsometry_near_of_isDeltaSurjective_lift`,
  `exists_equiv_isDIsometry_near_of_isDeltaSurjective`, `exists_equiv_isDIsometry_real_witness`.
- Proposition `\label{prop:Hhat}` (lines 513–522):
  `exists_map_subtype_bounds_of_isDeltaSurjectiveOnto`.
- Proposition `\label{prop:sur2}` (lines 524–529):
  `exists_isDeltaSurjective_isDIsometry_subtype_of_isDeltaSurjectiveOnto`.
- Theorem `\label{thm:sur2}` (lines 531–536):
  `exists_equiv_subtype_isDIsometry_of_isDeltaSurjectiveOnto_lift`,
  `exists_equiv_subtype_isDIsometry_of_isDeltaSurjectiveOnto`,
  `exists_equiv_subtype_isDIsometry_Ioo_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_22776

open Metric PaperLib
open scoped Cardinal ENNReal NNReal

section SurjectiveBijections

universe u v

private lemma ofReal_two_mul (x : ℝ) : 2 * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]

/-- If $X$ and $Y$ are equicardinal cardinality-homogeneous pseudoemetric spaces and
$f : X \to Y$ is a $\delta$-surjective $d$-isometry, then there exists a bijective
$(d + 2\delta)$-isometry $f' : X \simeq Y$ (cross-universe version). -/
theorem exists_equiv_isDIsometry_of_isDeltaSurjective_lift {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : TopologicalSpace.IsCardinalityHomogeneous X)
    (hY : TopologicalSpace.IsCardinalityHomogeneous Y)
    (hcardXY : Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y)
    {d δ : ℝ} {f : X → Y} (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    ∃ f' : X ≃ Y, IsDIsometry (d + 2 * δ) (f' : X → Y) := by
  have hδpos : 0 < δ := hδ.pos
  have hH_lt : hausdorffEDist (Set.range f) Set.univ < ENNReal.ofReal δ :=
    isDeltaSurjective_iff.mp hδ
  have hH_ne : hausdorffEDist (Set.range f) Set.univ ≠ ⊤ := (hH_lt.trans ENNReal.ofReal_lt_top).ne
  let r : ℝ := (hausdorffEDist (Set.range f) Set.univ).toReal
  have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
  have hr_lt : r < δ :=
    (ENNReal.ofReal_lt_ofReal_iff hδpos).mp (by rwa [ENNReal.ofReal_toReal hH_ne])
  let δ' : ℝ := (r + δ) / 2
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; linarith
  have hδ'_lt : δ' < δ := by dsimp only [δ']; linarith
  have hr_lt_δ' : r < δ' := by dsimp only [δ']; linarith
  have hδ' : IsDeltaSurjective δ' f := by
    rw [isDeltaSurjective_iff, ← ENNReal.ofReal_toReal hH_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ'_pos).mpr hr_lt_δ'
  obtain ⟨g, -, -, -, -, hle, hpair⟩ := exists_map_bounds_of_isDeltaSurjective hδ'
  have hd_nonneg : 0 ≤ d := hd.nonneg
  have hdiv : ENNReal.ofReal d / 2 = ENNReal.ofReal (d / 2) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_div_of_pos (by norm_num)]
  have hegh_lt : eghDist X Y < ENNReal.ofReal (d / 2 + δ) := by
    have hsum_le :
        emetricDistortion f / 2 + ENNReal.ofReal δ' ≤ ENNReal.ofReal (d / 2 + δ') := by
      calc
        emetricDistortion f / 2 + ENNReal.ofReal δ'
          ≤ ENNReal.ofReal d / 2 + ENNReal.ofReal δ' := by gcongr; exact (isDIsometry_iff.mp hd).2
        _ = ENNReal.ofReal (d / 2) + ENNReal.ofReal δ' := by rw [hdiv]
        _ = ENNReal.ofReal (d / 2 + δ') := (ENNReal.ofReal_add (by positivity) hδ'_pos.le).symm
    calc
      eghDist X Y ≤ eghDistPair f g := hle
      _ ≤ emetricDistortion f / 2 + ENNReal.ofReal δ' := hpair
      _ ≤ ENNReal.ofReal (d / 2 + δ') := hsum_le
      _ < ENNReal.ofReal (d / 2 + δ) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨h1, h2, h3, h4, hinv_eq⟩ :=
    eghDist_eq_chain_of_isCardinalityHomogeneous_lift hX hY hcardXY
  have hchain : eghDist X Y = eghDistInv X Y := h1.trans (h2.trans (h3.trans h4))
  rw [hchain, hinv_eq, ENNReal.iInf_div_of_ne two_ne_zero ENNReal.ofNat_ne_top] at hegh_lt
  obtain ⟨f', hf'⟩ := iInf_lt_iff.mp hegh_lt
  refine ⟨f', isDIsometry_iff.mpr ⟨by linarith, ?_⟩⟩
  rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)] at hf'
  have h2_eq : ENNReal.ofReal (d / 2 + δ) * 2 = ENNReal.ofReal (d + 2 * δ) := by
    rw [mul_comm, ofReal_two_mul]; congr 1; ring
  exact hf'.le.trans h2_eq.le

/-- If $X$ and $Y$ are equicardinal cardinality-homogeneous pseudoemetric spaces and
$f : X \to Y$ is a $\delta$-surjective $d$-isometry, then there exists a bijective
$(d + 2\delta)$-isometry $f' : X \simeq Y$ (same-universe version). -/
theorem exists_equiv_isDIsometry_of_isDeltaSurjective {X Y : Type u}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : TopologicalSpace.IsCardinalityHomogeneous X)
    (hY : TopologicalSpace.IsCardinalityHomogeneous Y)
    (hcardXY : #X = #Y)
    {d δ : ℝ} {f : X → Y} (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    ∃ f' : X ≃ Y, IsDIsometry (d + 2 * δ) (f' : X → Y) :=
  exists_equiv_isDIsometry_of_isDeltaSurjective_lift hX hY (by rw [hcardXY]) hδ hd

/-- Near-bijection approximation for a $\delta$-surjective $d$-isometry between equicardinal
cardinality-homogeneous pseudoemetric spaces (cross-universe version): for every $\varepsilon > 0$,
there exists a bijection $f' : X \simeq Y$ that is a $(d + 2\delta + 2\varepsilon)$-isometry and
satisfies $\mathrm{edist}(f(x), f'(x)) \le \mathrm{ofReal}(d + \delta + \varepsilon)$ for all
$x \in X$. -/
theorem exists_equiv_isDIsometry_near_of_isDeltaSurjective_lift {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : TopologicalSpace.IsCardinalityHomogeneous X)
    (hY : TopologicalSpace.IsCardinalityHomogeneous Y)
    (hcardXY : Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y)
    {d δ ε : ℝ} (hε : 0 < ε) {f : X → Y}
    (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    ∃ f' : X ≃ Y,
      IsDIsometry (d + 2 * δ + 2 * ε) (f' : X → Y) ∧
      ∀ x : X, edist (f x) (f' x) ≤ ENNReal.ofReal (d + δ + ε) := by
  have hδpos : 0 < δ := hδ.pos
  have hdnonneg : 0 ≤ d := hd.nonneg
  obtain ⟨g, -, -, hcoPlus, -, -, hpair⟩ := exists_map_bounds_of_isDeltaSurjective hδ
  obtain ⟨f', hf'_branch, hf'_dist⟩ :=
    exists_equiv_emetricDistortion_le_of_eball_cover hX hY hcardXY hε f g
  have hf'_dis : IsDIsometry (d + 2 * δ + 2 * ε) (f' : X → Y) := by
    refine isDIsometry_iff.mpr ⟨by linarith, ?_⟩
    have hdiv : ENNReal.ofReal d / 2 = ENNReal.ofReal (d / 2) := by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_div_of_pos (by norm_num)]
    have hhalf : emetricDistortion (f' : X → Y) / 2 ≤ ENNReal.ofReal (d / 2 + δ + ε) := by
      calc
        emetricDistortion (f' : X → Y) / 2
          ≤ eghDistPair f g + ENNReal.ofReal ε := hf'_dist
        _ ≤ (emetricDistortion f / 2 + ENNReal.ofReal δ) + ENNReal.ofReal ε := by gcongr
        _ ≤ (ENNReal.ofReal d / 2 + ENNReal.ofReal δ) + ENNReal.ofReal ε := by
            gcongr; exact (isDIsometry_iff.mp hd).2
        _ = ENNReal.ofReal (d / 2) + ENNReal.ofReal δ + ENNReal.ofReal ε := by rw [hdiv]
        _ = ENNReal.ofReal (d / 2 + δ + ε) := by
            rw [← ENNReal.ofReal_add (by positivity) hδpos.le,
              ← ENNReal.ofReal_add (by positivity) hε.le]
    have hmul :
        emetricDistortion (f' : X → Y) ≤ ENNReal.ofReal (d / 2 + δ + ε) * 2 :=
      (ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mp hhalf
    refine hmul.trans_eq ?_
    rw [mul_comm, ofReal_two_mul]; congr 1; ring
  refine ⟨f', hf'_dis, fun x ↦ ?_⟩
  let r : ℝ := ε / 2
  let ℒX : Set (Set X) := Set.range fun z : X ↦ eball z (ENNReal.ofReal r)
  let ℒY : Set (Set Y) := Set.range fun z : Y ↦ eball z (ENNReal.ofReal r)
  have hdiam_eq : 2 * ENNReal.ofReal r = ENNReal.ofReal ε := by
    rw [ofReal_two_mul]; congr 1; dsimp only [r]; ring
  have hℒX : ∀ V ∈ ℒX, ediam V ≤ ENNReal.ofReal ε := by
    rintro V ⟨z, rfl⟩; exact ediam_eball_le.trans hdiam_eq.le
  have hℒY : ∀ U ∈ ℒY, ediam U ≤ ENNReal.ofReal ε := by
    rintro U ⟨z, rfl⟩; exact ediam_eball_le.trans hdiam_eq.le
  rcases hf'_branch x with hxI | hxII
  · exact (edist_map_approxBijection_le_of_branchI hℒY hxI).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  · calc
      edist (f x) (f' x)
        ≤ ecodistPlus f g + ENNReal.ofReal ε := edist_map_approxBijection_le_of_branchII hℒX hxII
      _ ≤ (edistPlus f + ENNReal.ofReal δ) + ENNReal.ofReal ε := by gcongr
      _ ≤ (emetricDistortion f + ENNReal.ofReal δ) + ENNReal.ofReal ε := by
          gcongr; exact edistPlus_le_emetricDistortion f
      _ ≤ (ENNReal.ofReal d + ENNReal.ofReal δ) + ENNReal.ofReal ε := by
          gcongr; exact (isDIsometry_iff.mp hd).2
      _ = ENNReal.ofReal (d + δ + ε) := by
          rw [← ENNReal.ofReal_add hdnonneg hδpos.le, ← ENNReal.ofReal_add (by positivity) hε.le]

/-- Near-bijection approximation for a $\delta$-surjective $d$-isometry between equicardinal
cardinality-homogeneous pseudoemetric spaces (same-universe version): for every $\varepsilon > 0$,
there exists a bijection $f' : X \simeq Y$ that is a $(d + 2\delta + 2\varepsilon)$-isometry and
satisfies $\mathrm{edist}(f(x), f'(x)) \le \mathrm{ofReal}(d + \delta + \varepsilon)$ for all
$x \in X$. -/
theorem exists_equiv_isDIsometry_near_of_isDeltaSurjective {X Y : Type u}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : TopologicalSpace.IsCardinalityHomogeneous X)
    (hY : TopologicalSpace.IsCardinalityHomogeneous Y)
    (hcardXY : #X = #Y)
    {d δ ε : ℝ} (hε : 0 < ε) {f : X → Y}
    (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    ∃ f' : X ≃ Y,
      IsDIsometry (d + 2 * δ + 2 * ε) (f' : X → Y) ∧
      ∀ x : X, edist (f x) (f' x) ≤ ENNReal.ofReal (d + δ + ε) :=
  exists_equiv_isDIsometry_near_of_isDeltaSurjective_lift hX hY (by rw [hcardXY]) hε hδ hd

/-- Given a map $f : X \to Y$ that is $\delta$-surjective onto $L \subseteq Y$, there exists a
map $\hat{f} : X \to L$ pointwise within $\mathrm{ofReal}(\delta)$ of $f$ that is
$(2\delta)$-surjective onto $L$ with one-sided distortions bounded by $d_f^\pm + 2\delta$. -/
theorem exists_map_subtype_bounds_of_isDeltaSurjectiveOnto {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {δ : ℝ} {f : X → Y} {L : Set Y}
    (hf : IsDeltaSurjectiveOnto δ f L) :
    ∃ fHat : X → L,
      (∀ x : X, edist (fHat x : Y) (f x) < ENNReal.ofReal δ) ∧
      hausdorffEDist ((Subtype.val : L → Y) '' Set.range fHat) L ≤ 2 * ENNReal.ofReal δ ∧
      edistPlus fHat ≤ edistPlus f + 2 * ENNReal.ofReal δ ∧
      edistMinus fHat ≤ edistMinus f + 2 * ENNReal.ofReal δ ∧
      IsDeltaSurjective (2 * δ) fHat ∧
      IsDeltaSurjectiveOnto (2 * δ) (Subtype.val ∘ fHat) L := by
  classical
  have hδpos : 0 < δ := hf.pos
  let fHat : X → L := fun x ↦ ⟨(hf.exists_mem_edist_lt x).choose,
    (hf.exists_mem_edist_lt x).choose_spec.1⟩
  have hfHat_lt : ∀ x : X, edist (fHat x : Y) (f x) < ENNReal.ofReal δ := fun x ↦ by
    rw [edist_comm]; exact (hf.exists_mem_edist_lt x).choose_spec.2
  have hfHat_plus : edistPlus fHat ≤ edistPlus f + 2 * ENNReal.ofReal δ := by
    rw [edistPlus_le_iff]
    intro x x'
    refine tsub_le_iff_left.mpr ?_
    calc
      edist (fHat x) (fHat x') = edist (fHat x : Y) (fHat x' : Y) := Subtype.edist_eq _ _
      _ ≤ edist (fHat x : Y) (f x) + edist (f x) (f x') + edist (f x') (fHat x' : Y) :=
          edist_triangle4 _ _ _ _
      _ ≤ ENNReal.ofReal δ + (edist x x' + edistPlus f) + ENNReal.ofReal δ := by
          rw [edist_comm (f x') (fHat x' : Y)]
          gcongr
          exacts [(hfHat_lt x).le, edist_map_le_edist_add_edistPlus f x x', (hfHat_lt x').le]
      _ = edist x x' + (edistPlus f + 2 * ENNReal.ofReal δ) := by rw [two_mul]; ac_rfl
  have hfHat_minus : edistMinus fHat ≤ edistMinus f + 2 * ENNReal.ofReal δ := by
    rw [edistMinus_le_iff]
    intro x x'
    refine tsub_le_iff_left.mpr ?_
    calc
      edist x x' ≤ edist (f x) (f x') + edistMinus f := edist_le_edist_map_add_edistMinus f x x'
      _ ≤ (edist (f x) (fHat x : Y) + edist (fHat x : Y) (fHat x' : Y) +
            edist (fHat x' : Y) (f x')) + edistMinus f := by
          gcongr; exact edist_triangle4 _ _ _ _
      _ ≤ (ENNReal.ofReal δ + edist (fHat x) (fHat x') + ENNReal.ofReal δ) + edistMinus f := by
          rw [Subtype.edist_eq, edist_comm (f x) (fHat x : Y)]
          gcongr
          exacts [(hfHat_lt x).le, (hfHat_lt x').le]
      _ = edist (fHat x) (fHat x') + (edistMinus f + 2 * ENNReal.ofReal δ) := by
          rw [two_mul]; ac_rfl
  have hH_lt : hausdorffEDist (Set.range f) L < ENNReal.ofReal δ := isDeltaSurjectiveOnto_iff.mp hf
  have hH_ne : hausdorffEDist (Set.range f) L ≠ ⊤ := (hH_lt.trans ENNReal.ofReal_lt_top).ne
  let r : ℝ := (hausdorffEDist (Set.range f) L).toReal
  have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
  have hr_lt : r < δ :=
    (ENNReal.ofReal_lt_ofReal_iff hδpos).mp (by rwa [ENNReal.ofReal_toReal hH_ne])
  let δ' : ℝ := (r + δ) / 2
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; linarith
  have hr_lt_δ' : r < δ' := by dsimp only [δ']; linarith
  have hδ'_onto : IsDeltaSurjectiveOnto δ' f L := by
    rw [isDeltaSurjectiveOnto_iff, ← ENNReal.ofReal_toReal hH_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ'_pos).mpr hr_lt_δ'
  have hsum_lt : ENNReal.ofReal (δ' + δ) < ENNReal.ofReal (2 * δ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp only [δ']; linarith)
  have hfHat_sur : IsDeltaSurjective (2 * δ) fHat := by
    rw [isDeltaSurjective_iff]
    refine (hausdorffEDist_le_of_mem_edist ?_ ?_).trans_lt hsum_lt
    · rintro y _; exact ⟨y, Set.mem_univ y, by simp⟩
    · rintro y _
      obtain ⟨x, hx⟩ := hδ'_onto.exists_edist_lt y.2
      refine ⟨fHat x, Set.mem_range_self x, ?_⟩
      calc
        edist y (fHat x) = edist (y : Y) (fHat x : Y) := Subtype.edist_eq _ _
        _ ≤ edist (y : Y) (f x) + edist (f x) (fHat x : Y) := edist_triangle _ _ _
        _ ≤ ENNReal.ofReal δ' + ENNReal.ofReal δ := by
            rw [edist_comm (y : Y) (f x), edist_comm (f x) (fHat x : Y)]
            exact add_le_add hx.le (hfHat_lt x).le
        _ = ENNReal.ofReal (δ' + δ) := (ENNReal.ofReal_add hδ'_pos.le hδpos.le).symm
  have himg_lt :
      hausdorffEDist ((Subtype.val : L → Y) '' Set.range fHat) L < ENNReal.ofReal (2 * δ) := by
    have hL_img : (Subtype.val : L → Y) '' Set.univ = L := Set.image_univ.trans Subtype.range_coe
    calc
      hausdorffEDist ((Subtype.val : L → Y) '' Set.range fHat) L
        = hausdorffEDist ((Subtype.val : L → Y) '' Set.range fHat)
            ((Subtype.val : L → Y) '' Set.univ) := by rw [hL_img]
      _ = hausdorffEDist (Set.range fHat) Set.univ := hausdorffEDist_image isometry_subtype_coe
      _ < ENNReal.ofReal (2 * δ) := isDeltaSurjective_iff.mp hfHat_sur
  have hcomp_sur : IsDeltaSurjectiveOnto (2 * δ) (Subtype.val ∘ fHat) L := by
    rwa [isDeltaSurjectiveOnto_iff, Set.range_comp]
  exact ⟨fHat, hfHat_lt, himg_lt.le.trans_eq (ofReal_two_mul δ).symm,
    hfHat_plus, hfHat_minus, hfHat_sur, hcomp_sur⟩

/-- If $f : X \to Y$ is a $d$-isometry mapping $X$ $\delta$-surjectively onto $L \subseteq Y$,
then there exists a $(2\delta)$-surjective $(d + 2\delta)$-isometry $\hat{f} : X \to L$ pointwise
within $\mathrm{ofReal}(\delta)$ of $f$. -/
theorem exists_isDeltaSurjective_isDIsometry_subtype_of_isDeltaSurjectiveOnto {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {d δ : ℝ} {f : X → Y} {L : Set Y}
    (hδ : IsDeltaSurjectiveOnto δ f L) (hd : IsDIsometry d f) :
    ∃ fHat : X → L,
      IsDeltaSurjective (2 * δ) fHat ∧
      IsDIsometry (d + 2 * δ) fHat ∧
      ∀ x : X, edist (fHat x : Y) (f x) < ENNReal.ofReal δ := by
  obtain ⟨fHat, hfHat_lt, -, hfHat_plus, hfHat_minus, hfHat_sur, -⟩ :=
    exists_map_subtype_bounds_of_isDeltaSurjectiveOnto hδ
  have hd_nonneg : 0 ≤ d := hd.nonneg
  have hδ_pos : 0 < δ := hδ.pos
  have hfHat_dis : IsDIsometry (d + 2 * δ) fHat := by
    refine isDIsometry_iff.mpr ⟨by linarith, ?_⟩
    rw [emetricDistortion_def]
    have hle : emetricDistortion f + 2 * ENNReal.ofReal δ ≤ ENNReal.ofReal (d + 2 * δ) := by
      calc
        emetricDistortion f + 2 * ENNReal.ofReal δ
          ≤ ENNReal.ofReal d + ENNReal.ofReal (2 * δ) := by
              rw [ofReal_two_mul]; gcongr; exact (isDIsometry_iff.mp hd).2
        _ = ENNReal.ofReal (d + 2 * δ) := (ENNReal.ofReal_add hd_nonneg (by positivity)).symm
    exact max_le
      (hfHat_plus.trans ((add_le_add (edistPlus_le_emetricDistortion f) le_rfl).trans hle))
      (hfHat_minus.trans ((add_le_add (edistMinus_le_emetricDistortion f) le_rfl).trans hle))
  exact ⟨fHat, hfHat_sur, hfHat_dis, hfHat_lt⟩

/-- If $f : X \to Y$ is a $d$-isometry mapping $X$ $\delta$-surjectively onto $L \subseteq Y$ and
both $X$ and $L$ are cardinality homogeneous of equal lifted cardinality, then there exists a
bijective $(d + 6\delta)$-isometry $f' : X \simeq L$ (cross-universe version). -/
theorem exists_equiv_subtype_isDIsometry_of_isDeltaSurjectiveOnto_lift {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {L : Set Y}
    (hX : TopologicalSpace.IsCardinalityHomogeneous X)
    (hL : TopologicalSpace.IsCardinalityHomogeneous L)
    (hcardXL : Cardinal.lift.{v} #X = Cardinal.lift.{u} #L)
    {d δ : ℝ} {f : X → Y} (hδ : IsDeltaSurjectiveOnto δ f L) (hd : IsDIsometry d f) :
    ∃ f' : X ≃ L, IsDIsometry (d + 6 * δ) (f' : X → L) := by
  obtain ⟨fHat, hfHat_sur, hfHat_dis, -⟩ :=
    exists_isDeltaSurjective_isDIsometry_subtype_of_isDeltaSurjectiveOnto hδ hd
  obtain ⟨f', hf'⟩ :=
    exists_equiv_isDIsometry_of_isDeltaSurjective_lift hX hL hcardXL hfHat_sur hfHat_dis
  refine ⟨f', ?_⟩
  have hconst : (d + 2 * δ) + 2 * (2 * δ) = d + 6 * δ := by ring
  rwa [hconst] at hf'

/-- If $f : X \to Y$ is a $d$-isometry mapping $X$ $\delta$-surjectively onto $L \subseteq Y$ and
both $X$ and $L$ are cardinality homogeneous with $\#X = \#L$, then there exists a bijective
$(d + 6\delta)$-isometry $f' : X \simeq L$ (same-universe version). -/
theorem exists_equiv_subtype_isDIsometry_of_isDeltaSurjectiveOnto {X Y : Type u}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {L : Set Y}
    (hX : TopologicalSpace.IsCardinalityHomogeneous X)
    (hL : TopologicalSpace.IsCardinalityHomogeneous L)
    (hcardXL : #X = #L)
    {d δ : ℝ} {f : X → Y} (hδ : IsDeltaSurjectiveOnto δ f L) (hd : IsDIsometry d f) :
    ∃ f' : X ≃ L, IsDIsometry (d + 6 * δ) (f' : X → L) :=
  exists_equiv_subtype_isDIsometry_of_isDeltaSurjectiveOnto_lift hX hL (by rw [hcardXL]) hδ hd

/-- Concrete witness on $\mathbb{R}$: the non-injective, non-surjective $1$-surjective
$(1/2)$-isometry $f(x) = \text{if } x = 0 \text{ then } 0 \text{ else } x + 1/2$ admits a
bijective $(5/2)$-isometry $\mathbb{R} \simeq \mathbb{R}$. -/
theorem exists_equiv_isDIsometry_real_witness :
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x + 1 / 2
    ¬ Function.Injective f ∧ ¬ Function.Surjective f ∧
      IsDeltaSurjective 1 f ∧ IsDIsometry (1 / 2) f ∧
      ∃ f' : ℝ ≃ ℝ, IsDIsometry (1 / 2 + 2 * 1) (f' : ℝ → ℝ) := by
  intro f
  have hninj : ¬ Function.Injective f := fun hinj ↦ by
    have heq : f 0 = f (-1 / 2) := by simp [f]; norm_num
    have hzero : (0 : ℝ) = -1 / 2 := hinj heq; norm_num at hzero
  have hnsur : ¬ Function.Surjective f := fun hsur ↦ by
    obtain ⟨x, hx⟩ := hsur (1 / 2); dsimp only [f] at hx
    split_ifs at hx with hx0
    · norm_num at hx
    · exact hx0 (by linarith)
  have hδ : IsDeltaSurjective 1 f := by
    rw [isDeltaSurjective_iff]
    refine (hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (1 / 2)) ?_ ?_).trans_lt ?_
    · intro y _; exact ⟨y, Set.mem_univ y, by simp⟩
    · intro y _
      by_cases hy : y = 1 / 2
      · refine ⟨f 0, Set.mem_range_self 0, ?_⟩
        rw [hy]; simp [f, edist_dist]
      · refine ⟨f (y - 1 / 2), Set.mem_range_self _, ?_⟩
        have hfx : f (y - 1 / 2) = y := by
          dsimp only [f]; split_ifs with h
          · exact absurd (sub_eq_zero.mp h) hy
          · ring
        rw [hfx, edist_self]; simp
    · exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hd : IsDIsometry (1 / 2) f := by
    rw [isDIsometry_iff_abs_dist_sub_le]
    refine ⟨by norm_num, fun x x' ↦ ?_⟩
    dsimp only [f]; simp only [Real.dist_eq]
    split_ifs with hx hx' hx'
    · subst hx; subst hx'; simp
    · subst hx; simp only [zero_sub, abs_neg]
      exact (abs_abs_sub_abs_le (x' + 1 / 2) x').trans_eq (by
        have hsub : x' + 1 / 2 - x' = 1 / 2 := by ring
        rw [hsub, abs_of_pos (by norm_num)])
    · subst hx'; simp only [sub_zero]
      exact (abs_abs_sub_abs_le (x + 1 / 2) x).trans_eq (by
        have hsub : x + 1 / 2 - x = 1 / 2 := by ring
        rw [hsub, abs_of_pos (by norm_num)])
    · have hsub : (x + 1 / 2) - (x' + 1 / 2) = x - x' := by ring
      rw [hsub, sub_self, abs_zero]; norm_num
  exact ⟨hninj, hnsur, hδ, hd, exists_equiv_isDIsometry_of_isDeltaSurjective
    TopologicalSpace.isCardinalityHomogeneous_real
    TopologicalSpace.isCardinalityHomogeneous_real rfl hδ hd⟩

/-- Concrete subset witness on $X = L = (0, 1) \subset \mathbb{R}$: the map sending $1/2$ outside
$L$ to $-1/4$ and fixing all other points is $(1/2)$-surjective onto $L$ and a $(3/2)$-isometry,
and admits a bijective $(9/2)$-isometry $(0, 1) \simeq (0, 1)$. -/
theorem exists_equiv_subtype_isDIsometry_Ioo_witness :
    let X := Set.Ioo (0 : ℝ) 1
    let L : Set ℝ := Set.Ioo (0 : ℝ) 1
    let f : X → ℝ := fun x ↦ if (x : ℝ) = 1 / 2 then -1 / 4 else (x : ℝ)
    ¬ Set.range f ⊆ L ∧
      IsDeltaSurjectiveOnto (1 / 2) f L ∧
      IsDIsometry (3 / 2) f ∧
      ∃ f' : X ≃ L, IsDIsometry (3 / 2 + 6 * (1 / 2)) (f' : X → L) := by
  intro X L f
  have hnot_sub : ¬ Set.range f ⊆ L := fun hsub ↦ by
    have hmem : f ⟨1 / 2, by simp [X]; norm_num⟩ ∈ L := hsub (Set.mem_range_self _)
    simp only [L, f, ↓reduceIte, Set.mem_Ioo] at hmem
    norm_num at hmem
  have hδ : IsDeltaSurjectiveOnto (1 / 2) f L := by
    rw [isDeltaSurjectiveOnto_iff]
    refine (hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (3 / 8)) ?_ ?_).trans_lt ?_
    · rintro _ ⟨x, rfl⟩
      by_cases hx : (x : ℝ) = 1 / 2
      · refine ⟨1 / 16, by simp [L]; norm_num, ?_⟩
        simp only [f, hx, ↓reduceIte, edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · refine ⟨(x : ℝ), x.2, ?_⟩
        simp only [f, hx, ↓reduceIte, edist_self, zero_le]
    · intro z hz
      by_cases hz_half : z = 1 / 2
      · refine ⟨f ⟨1 / 4, by simp [X]; norm_num⟩, Set.mem_range_self _, ?_⟩
        rw [hz_half]; simp only [f, edist_dist, Real.dist_eq]
        split_ifs with h
        · norm_num at h
        · exact ENNReal.ofReal_le_ofReal (by norm_num)
      · refine ⟨f ⟨z, hz⟩, Set.mem_range_self _, ?_⟩
        simp only [f, hz_half, ↓reduceIte, edist_self, zero_le]
    · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hd : IsDIsometry (3 / 2) f := by
    rw [isDIsometry_iff_abs_dist_sub_le]
    refine ⟨by norm_num, fun x x' ↦ ?_⟩
    dsimp only [f]; simp only [Subtype.dist_eq, Real.dist_eq]
    split_ifs with hx hx' hx'
    · rw [hx, hx']; simp; norm_num
    · exact (abs_abs_sub_abs_le (-1 / 4 - (x' : ℝ)) ((x : ℝ) - (x' : ℝ))).trans (by
        have hsub : (-1 / 4 - (x' : ℝ)) - ((x : ℝ) - (x' : ℝ)) = -1 / 4 - (x : ℝ) := by ring
        rw [hsub, hx, abs_of_neg (by norm_num)]; norm_num)
    · exact (abs_abs_sub_abs_le ((x : ℝ) - (-1 / 4)) ((x : ℝ) - (x' : ℝ))).trans (by
        have hsub : ((x : ℝ) - (-1 / 4)) - ((x : ℝ) - (x' : ℝ)) = 1 / 4 + (x' : ℝ) := by ring
        rw [hsub, hx', abs_of_pos (by norm_num)]; norm_num)
    · simp; norm_num
  have hXL : TopologicalSpace.IsCardinalityHomogeneous (Set.Ioo (0 : ℝ) 1) :=
    TopologicalSpace.isCardinalityHomogeneous_real.of_isOpen isOpen_Ioo
  exact ⟨hnot_sub, hδ, hd,
    exists_equiv_subtype_isDIsometry_of_isDeltaSurjectiveOnto hXL hXL rfl hδ hd⟩

end SurjectiveBijections

end Papers.arxiv_2512_22776
