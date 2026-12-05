module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Keshari, Shubhankar Mandal,
   Avijit Pal, "Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and
   $G_{E(3;2;1,2)}$", arXiv:2511.01648, https://arxiv.org/abs/2511.01648. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.01648/README.md.
-/

public import «Papers».arxiv_2511_01648.«ProcedureUW»

/-!
# The Set-Valued Maps $\mathrm{Upper}\,W$ and $\mathrm{Right}\,S$ and Gauge Orbits

This module formalizes the second half of Section 4 of Keshari, Mandal, and Pal,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*
(`arXiv:2511.01648`):

1. **$\mathrm{Upper}\,W$**: `upperW` and `upperWS11`, algebraic factor equivalence
   (`mem_upperW_iff_uw_eq`), $\mathbb{T}^3$ orbit (`diagGauge3_mem_upperW`,
   `mem_upperW_iff_exists_diagGauge3`), right-inverse identities (`upperE3_of_mem_upperW`,
   `upperE2_of_mem_upperWS11`), sharp left-composition (`upperW_upperE3_iff`), and counterexample
   (`counterexample_prop46_unguarded`).
2. **$\mathrm{Right}\,S$**: `rightS`, $\mathbb{T}$-orbit on $\tilde{\mathcal{R}}_1$
   (`rightS_wellDefined_and_orbit`), unconditional composition (`rightS_upperE3`), image under
   $SE$ of `upperW` (`rightS_eq_seMap_upperW`), and non-vacuity witness
   (`nonconstColSchur_mem_R11Tilde_and_S11Tilde`).

## Source correspondence

- `Rich_Structure-2.tex`, Section 4 (lines 995–1219):
  Corollary 4.3 (`\label{cor}`), Definition 4.4, Proposition 4.5 (`\label{comp1}`),
  Proposition 4.6, Definition 4.7, Proposition 4.8, Proposition 4.9 (`\label{comp}`), and
  Proposition 4.10. See `README.md#formalization-notes` §2 for the counterexample and repaired
  characterization in Proposition 4.6.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2511_01648

/-! ### 1. The Set-Valued Map $\mathrm{Upper}\,W$, Right/Left Compositions, and Counterexample -/

section UpperWMap

/-- The set-valued map $\mathrm{Upper}\,W$ on $\tilde{\mathcal{R}}_{11}$, consisting of all
$\Xi \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$ agreeing on $\mathbb{D}$ with the transfer
function of a Hilbert-space contractive colligation $V$ constructed by Procedure $UW$. -/
def upperW (t : KernelFn 3 × KernelFn 3 × KernelFn 3) : Set (MatricialSchur 3) :=
  {Ξ | t ∈ R11Tilde ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (f₁ f₂ g : (Fin 3 → ℂ) → ℂ) (v : unitPolydisc 3 → H)
      (V : ColligationSpace H →L[ℂ] ColligationSpace H) (hV : ‖V‖ ≤ 1),
      DifferentiableOn ℂ f₁ (unitPolydisc 3) ∧
      DifferentiableOn ℂ f₂ (unitPolydisc 3) ∧
      DifferentiableOn ℂ g (unitPolydisc 3) ∧
      (∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
        t.1 p q = starRingEnd ℂ (f₁ q) * f₁ p ∧
        t.2.1 p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
        defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (g q) * g p) ∧
      (∀ p q : unitPolydisc 3, ⟪v q, v p⟫_ℂ = t.2.2 p.1 q.1) ∧
      (∀ p : unitPolydisc 3, V (uwInputVec f₁ f₂ v p) = uwOutputVec f₁ f₂ g v p) ∧
      (∀ z ∈ (Submodule.span ℂ (Set.range (uwInputVec f₁ f₂ v)))ᗮ, V z = 0) ∧
      Set.EqOn Ξ (colligationTransfer V hV) unitDisc}

theorem mem_R11Tilde_of_mem_upperW {t : KernelFn 3 × KernelFn 3 × KernelFn 3}
    {Ξ : MatricialSchur 3} (hΞ : Ξ ∈ upperW t) : t ∈ R11Tilde := hΞ.1

/-- Equivalence between concrete Hilbert-space lurking-colligation membership in `upperW t` and the
algebraic $UW$ factor equation on $\mathbb{D}^3$. -/
theorem mem_upperW_iff_uw_eq {t : KernelFn 3 × KernelFn 3 × KernelFn 3} {Ξ : MatricialSchur 3} :
    Ξ ∈ upperW t ↔
      t ∈ R11Tilde ∧
      ∃ f₁ f₂ g : (Fin 3 → ℂ) → ℂ,
        DifferentiableOn ℂ f₁ (unitPolydisc 3) ∧
        DifferentiableOn ℂ f₂ (unitPolydisc 3) ∧
        DifferentiableOn ℂ g (unitPolydisc 3) ∧
        (∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
          t.1 p q = starRingEnd ℂ (f₁ q) * f₁ p ∧
          t.2.1 p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
          defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (g q) * g p) ∧
        (∀ p ∈ unitPolydisc 3,
          Ξ (p 2) *ᵥ ![1, p 0 * f₁ p, p 1 * f₂ p] = ![g p, f₁ p, f₂ p]) := by
  constructor
  · rintro ⟨ht, H, _, _, _, f₁, f₂, g, v, V, hV, hf₁, hf₂, hg, hfac, _, hmap, _, heqOn⟩
    refine ⟨ht, f₁, f₂, g, hf₁, hf₂, hg, hfac, fun p hp ↦ ?_⟩
    rw [heqOn (mem_unitDisc_iff.mpr (hp 2))]
    exact colligationTransfer_mulVec_of_eq hV (mem_unitDisc_iff.mpr (hp 2)) (hmap ⟨p, hp⟩)
  · rintro ⟨ht, f₁, f₂, g, hf₁, hf₂, hg, hfac, huw⟩
    have ⟨⟨_, _, hN₃, _⟩, hr₁, hr₂⟩ := ht
    have hpsdT := posSemidef_transpose_analyticKernel hN₃
    let v : unitPolydisc 3 → hpsdT.KolmogorovSpace := hpsdT.kolmogorovFeature
    have hv : ∀ p q : unitPolydisc 3, ⟪v q, v p⟫_ℂ = t.2.2 p.1 q.1 :=
      fun p q ↦ Matrix.PosSemidef.inner_kolmogorovFeature hpsdT q p
    have hgram := inner_uwInputVec_eq_uwOutputVec hfac hv
    have hf₁_ne := exists_ne_zero_of_rankOne_factor hr₁ fun p hp q hq ↦ (hfac p hp q hq).1
    have hf₂_ne := exists_ne_zero_of_rankOne_factor hr₂ fun p hp q hq ↦ (hfac p hp q hq).2.1
    refine ⟨ht, hpsdT.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
      f₁, f₂, g, v, _, norm_lurkingContraction_le hgram, hf₁, hf₂, hg, hfac, hv,
      lurkingContraction_apply hgram,
      fun z hz ↦ lurkingContraction_eq_zero_of_mem_orthogonal _ _ hz,
      uw_unique_of_same_factors hf₁_ne hf₂_ne (fun _ hp ↦ uwTransfer_mulVec hfac hv hp) huw⟩

/-- For every $t \in \tilde{\mathcal{R}}_{11}$, `upperW t` is nonempty. -/
theorem upperW_nonempty {t : KernelFn 3 × KernelFn 3 × KernelFn 3} (ht : t ∈ R11Tilde) :
    (upperW t).Nonempty := by
  obtain ⟨f₁, f₂, g, Ξ, _, _, _, hf₁, hf₂, hg, hfac, huw⟩ := procedureUW ht
  exact ⟨Ξ, mem_upperW_iff_uw_eq.mpr ⟨ht, f₁, f₂, g, hf₁, hf₂, hg, hfac, huw⟩⟩

private lemma star_mul_circle_smul {d : ℕ} (η : Circle) (f : (Fin d → ℂ) → ℂ) (p q : Fin d → ℂ) :
    starRingEnd ℂ ((η : ℂ) * f q) * ((η : ℂ) * f p) = starRingEnd ℂ (f q) * f p := by
  have h1 : starRingEnd ℂ (η : ℂ) * (η : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj', Circle.norm_coe]; norm_num
  rw [map_mul]
  calc (starRingEnd ℂ (η : ℂ) * starRingEnd ℂ (f q)) * ((η : ℂ) * f p)
      = (starRingEnd ℂ (η : ℂ) * (η : ℂ)) * (starRingEnd ℂ (f q) * f p) := by ring
    _ = starRingEnd ℂ (f q) * f p := by rw [h1, one_mul]

/-- Diagonal $\mathbb{T}^3$ gauge transformations preserve `upperW t`. -/
theorem diagGauge3_mem_upperW {t : KernelFn 3 × KernelFn 3 × KernelFn 3}
    {Ξ : MatricialSchur 3} (hΞ : Ξ ∈ upperW t) (η₁ η₂ η₃ : Circle) :
    Ξ.diagGauge3 η₁ η₂ η₃ ∈ upperW t := by
  obtain ⟨ht, f₁, f₂, g, hf₁, hf₂, hg, hfac, huw⟩ := mem_upperW_iff_uw_eq.mp hΞ
  refine mem_upperW_iff_uw_eq.mpr
    ⟨ht, fun p ↦ (η₂ : ℂ) * f₁ p, fun p ↦ (η₃ : ℂ) * f₂ p, fun p ↦ (η₁ : ℂ) * g p,
      hf₁.const_mul _, hf₂.const_mul _, hg.const_mul _, fun p hp q hq ↦ ?_,
      diagGauge3_uw_eq Ξ η₁ η₂ η₃ huw⟩
  obtain ⟨h1, h2, h3⟩ := hfac p hp q hq
  exact ⟨by rwa [star_mul_circle_smul], by rwa [star_mul_circle_smul],
    by rwa [star_mul_circle_smul]⟩

/-- Full $\mathbb{T}^3$ orbit characterization of `upperW t` around any $\Xi_0 \in
\mathrm{Upper}\,W(t)$. -/
theorem mem_upperW_iff_exists_diagGauge3 {t : KernelFn 3 × KernelFn 3 × KernelFn 3}
    {Ξ₀ : MatricialSchur 3} (hΞ₀ : Ξ₀ ∈ upperW t) (Ξ : MatricialSchur 3) :
    Ξ ∈ upperW t ↔ ∃ η₁ η₂ η₃ : Circle, Set.EqOn Ξ (Ξ₀.diagGauge3 η₁ η₂ η₃) unitDisc := by
  constructor
  · intro hΞ
    obtain ⟨ht, f₁, f₂, g, _, _, _, hfac₀, huw₀⟩ := mem_upperW_iff_uw_eq.mp hΞ₀
    obtain ⟨_, f₁', f₂', g', _, _, _, hfac, huw⟩ := mem_upperW_iff_uw_eq.mp hΞ
    exact uw_gauge_unique_of_factors ht hfac₀ hfac huw₀ huw
  · rintro ⟨η₁, η₂, η₃, heq⟩
    obtain ⟨ht, f₁, f₂, g, hf₁, hf₂, hg, hfac, huw⟩ :=
      mem_upperW_iff_uw_eq.mp (diagGauge3_mem_upperW hΞ₀ η₁ η₂ η₃)
    refine mem_upperW_iff_uw_eq.mpr ⟨ht, f₁, f₂, g, hf₁, hf₂, hg, hfac, fun p hp ↦ ?_⟩
    rw [heq (mem_unitDisc_iff.mpr (hp 2))]; exact huw p hp

private lemma one_sub_conj_mul_ne_zero {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 - starRingEnd ℂ z * w ≠ 0 := by
  refine sub_ne_zero.mpr fun h1 ↦ ?_
  have hlt : ‖starRingEnd ℂ z * w‖ < 1 := by
    calc ‖starRingEnd ℂ z * w‖ = ‖z‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]
      _ < 1 * 1 := mul_lt_mul'' hz hw (norm_nonneg _) (norm_nonneg _)
      _ = 1 := one_mul 1
  rw [← h1, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- **Right-Inverse Property $\mathrm{Upper}\,E \circ \mathrm{Upper}\,W = \mathrm{id}$ on
$\tilde{\mathcal{R}}_{11}$**: for every $\Xi \in \mathrm{Upper}\,W(t)$,
$N_\Xi^{(1)} = N^{(1)}$, $N_\Xi^{(2)} = N^{(2)}$, and $N_\Xi^{(3)} = N^{(3)}$ on
$\mathbb{D}^3 \times \mathbb{D}^3$. -/
theorem upperE3_of_mem_upperW {t : KernelFn 3 × KernelFn 3 × KernelFn 3}
    {Ξ : MatricialSchur 3} (hΞ : Ξ ∈ upperW t)
    {p q : Fin 3 → ℂ} (hp : p ∈ unitPolydisc 3) (hq : q ∈ unitPolydisc 3) :
    upperKernel1 Ξ p q = t.1 p q ∧
      upperKernel2 Ξ p q = t.2.1 p q ∧
      upperKernel3 Ξ p q = t.2.2 p q := by
  obtain ⟨_, f₁, f₂, g, _, _, _, hfac, huw⟩ := mem_upperW_iff_uw_eq.mp hΞ
  obtain ⟨hf₁_p, hf₂_p, _, hg_p⟩ := uw_factors_eq_lft Ξ huw hp
  obtain ⟨hf₁_q, hf₂_q, _, hg_q⟩ := uw_factors_eq_lft Ξ huw hq
  obtain ⟨hN₁, hN₂, hdef⟩ := hfac p hp q hq
  have hk1 : upperKernel1 Ξ p q = t.1 p q := by rw [upperKernel1_def, ← hf₁_p, ← hf₁_q, hN₁]
  have hk2 : upperKernel2 Ξ p q = t.2.1 p q := by rw [upperKernel2_def, ← hf₂_p, ← hf₂_q, hN₂]
  have hk3 : upperKernel3 Ξ p q = t.2.2 p q := by
    rw [hg_p, hg_q, map_neg, neg_mul_neg] at hdef
    have hdef_eq : defectKernel (upperKernel1 Ξ) (upperKernel2 Ξ) (upperKernel3 Ξ) p q =
        defectKernel t.1 t.2.1 t.2.2 p q :=
      (defectKernel_upperKernels_eq Ξ hp hq).trans hdef.symm
    rw [defectKernel_def, defectKernel_def, hk1, hk2] at hdef_eq
    exact mul_left_cancel₀ (one_sub_conj_mul_ne_zero (hq 2) (hp 2))
      (by linear_combination -hdef_eq)
  exact ⟨hk1, hk2, hk3⟩

private lemma mulVec_lftEta3_of_polydisc (F : MatricialSchur 3) {p : Fin 3 → ℂ}
    (hp : p ∈ unitPolydisc 3) :
    F (p 2) *ᵥ lftEta3 (F (p 2)) (p 0) (p 1) =
      ![lftValue3 (F (p 2)) (p 0) (p 1),
        lftGamma3 (F (p 2)) (p 0) (p 1) 0,
        lftGamma3 (F (p 2)) (p 0) (p 1) 1] := by
  have hd := lftDenominator3_ne_zero_of_norm_le_one
    (F.norm_le_one (mem_unitDisc_iff.mpr (hp 2)))
    (mem_unitDisc_iff.mpr (hp 0)) (mem_unitDisc_iff.mpr (hp 1))
  have hden_eq := lftDenominator3_eq (F (p 2)) (p 0) (p 1)
  have hr1 : F (p 2) 1 0 + F (p 2) 1 1 * (p 0 * lftGamma3 (F (p 2)) (p 0) (p 1) 0) +
      F (p 2) 1 2 * (p 1 * lftGamma3 (F (p 2)) (p 0) (p 1) 1) =
      lftGamma3 (F (p 2)) (p 0) (p 1) 0 := by
    simp only [lftGamma3, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd]; linear_combination F (p 2) 1 0 * hden_eq
  have hr2 : F (p 2) 2 0 + F (p 2) 2 1 * (p 0 * lftGamma3 (F (p 2)) (p 0) (p 1) 0) +
      F (p 2) 2 2 * (p 1 * lftGamma3 (F (p 2)) (p 0) (p 1) 1) =
      lftGamma3 (F (p 2)) (p 0) (p 1) 1 := by
    simp only [lftGamma3, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd]; linear_combination F (p 2) 2 0 * hden_eq
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lftEta3, lftValue3]
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lftEta3, add_assoc] using hr1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lftEta3, add_assoc] using hr2

/-- Every $F \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$ with
$\mathrm{Upper}\,E(F) \in \tilde{\mathcal{R}}_{11}$ belongs to `upperW (upperE3 F)`. -/
theorem self_mem_upperW_upperE3 {F : MatricialSchur 3} (hF : upperE3 F ∈ R11Tilde) :
    F ∈ upperW (upperE3 F) := by
  refine mem_upperW_iff_uw_eq.mpr
    ⟨hF, fun p ↦ lftGamma3 (F (p 2)) (p 0) (p 1) 0,
      fun p ↦ lftGamma3 (F (p 2)) (p 0) (p 1) 1,
      fun p ↦ lftValue3 (F (p 2)) (p 0) (p 1),
      differentiableOn_lftGamma3 F 0, differentiableOn_lftGamma3 F 1,
      differentiableOn_lftValue3 F, fun p hp q hq ↦ ⟨rfl, rfl, ?_⟩,
      fun p hp ↦ mulVec_lftEta3_of_polydisc F hp⟩
  rw [upperE3_def, defectKernel_upperKernels_eq F hp hq]; simp [seMap_def]

/-- **Sharp Left-Composition Orbit $\mathrm{Upper}\,W \circ \mathrm{Upper}\,E$**: for every
$F \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$ with $\mathrm{Upper}\,E(F) \in
\tilde{\mathcal{R}}_{11}$, $\Xi \in \mathrm{Upper}\,W(\mathrm{Upper}\,E(F))$ iff $\Xi$ agrees on
$\mathbb{D}$ with `F.diagGauge3 η₁ η₂ η₃` for some $\eta_1, \eta_2, \eta_3 \in \mathbb{T}$. -/
theorem upperW_upperE3_iff {F : MatricialSchur 3} (hF : upperE3 F ∈ R11Tilde)
    (Ξ : MatricialSchur 3) :
    Ξ ∈ upperW (upperE3 F) ↔
      ∃ η₁ η₂ η₃ : Circle, Set.EqOn Ξ (F.diagGauge3 η₁ η₂ η₃) unitDisc :=
  mem_upperW_iff_exists_diagGauge3 (self_mem_upperW_upperE3 hF) Ξ

/-- The set-valued map $\mathrm{Upper}\,W$ on $\tilde{\mathcal{S}}_{11}$. -/
def upperWS11 (s : KernelFn 2 × KernelFn 2) : Set (MatricialSchur 3) :=
  {Ξ | s ∈ S11Tilde ∧
    ∃ (N₁ N₂ N₃ : KernelFn 2) (f₁ f₂ g : (Fin 2 → ℂ) → ℂ),
      s = (fun p q ↦ N₁ p q + N₂ p q, N₃) ∧
      IsRankOneKernel 2 N₁ ∧ IsRankOneKernel 2 N₂ ∧ IsAnalyticKernel 2 N₃ ∧
      DifferentiableOn ℂ f₁ (unitPolydisc 2) ∧
      DifferentiableOn ℂ f₂ (unitPolydisc 2) ∧
      DifferentiableOn ℂ g (unitPolydisc 2) ∧
      (∀ p ∈ unitPolydisc 2, ∀ q ∈ unitPolydisc 2,
        N₁ p q = starRingEnd ℂ (f₁ q) * f₁ p ∧
        N₂ p q = starRingEnd ℂ (f₂ q) * f₂ p ∧
        defectKernel2 (fun a b ↦ N₁ a b + N₂ a b) N₃ p q = starRingEnd ℂ (g q) * g p) ∧
      (∀ p ∈ unitPolydisc 2,
        Ξ (p 1) *ᵥ ![1, p 0 * f₁ p, p 0 * f₂ p] = ![g p, f₁ p, f₂ p])}

/-- For every $s \in \tilde{\mathcal{S}}_{11}$, `upperWS11 s` is nonempty. -/
theorem upperWS11_nonempty {s : KernelFn 2 × KernelFn 2} (hs : s ∈ S11Tilde) :
    (upperWS11 s).Nonempty := by
  obtain ⟨N₁, N₂, N₃, f₁, f₂, g, Ξ, hs_eq, hr₁, hr₂, hN₃, _, _, _, hf₁, hf₂, hg, hfac, huw⟩ :=
    procedureUW_S11 hs
  exact ⟨Ξ, hs, N₁, N₂, N₃, f₁, f₂, g, hs_eq, hr₁, hr₂, hN₃, hf₁, hf₂, hg, hfac, huw⟩

/-- Right-inverse identity on $\tilde{\mathcal{S}}_{11}$: for every $\Xi \in \mathrm{Upper}\,W(s)$,
$\mathrm{Upper}\,E(\Xi) = s$ on $\mathbb{D}^2 \times \mathbb{D}^2$. -/
theorem upperE2_of_mem_upperWS11 {s : KernelFn 2 × KernelFn 2}
    {Ξ : MatricialSchur 3} (hΞ : Ξ ∈ upperWS11 s)
    {p q : Fin 2 → ℂ} (hp : p ∈ unitPolydisc 2) (hq : q ∈ unitPolydisc 2) :
    (upperE2 Ξ).1 p q = s.1 p q ∧ (upperE2 Ξ).2 p q = s.2 p q := by
  obtain ⟨_, N₁, N₂, N₃, f₁, f₂, g, rfl, _, _, _, _, _, _, hfac, huw⟩ := hΞ
  have hp_den := lftDenominator3_ne_zero_of_norm_le_one
    (Ξ.norm_le_one (mem_unitDisc_iff.mpr (hp 1)))
    (mem_unitDisc_iff.mpr (hp 0)) (mem_unitDisc_iff.mpr (hp 0))
  have hq_den := lftDenominator3_ne_zero_of_norm_le_one
    (Ξ.norm_le_one (mem_unitDisc_iff.mpr (hq 1)))
    (mem_unitDisc_iff.mpr (hq 0)) (mem_unitDisc_iff.mpr (hq 0))
  obtain ⟨hf₁_p, hf₂_p, hg_p⟩ := lft3_unique_of_mulVec_eq hp_den (huw p hp)
  obtain ⟨hf₁_q, hf₂_q, hg_q⟩ := lft3_unique_of_mulVec_eq hq_den (huw q hq)
  obtain ⟨hN₁, hN₂, hdef⟩ := hfac p hp q hq
  have hk12 : (upperE2 Ξ).1 p q = N₁ p q + N₂ p q := by
    simp only [upperE2_def, diagRestrict32_def, diagEmbed32, upperKernel1_def, upperKernel2_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hf₁_p, ← hf₁_q, ← hf₂_p, ← hf₂_q, hN₁, hN₂]
  have hk3 : (upperE2 Ξ).2 p q = N₃ p q := by
    have hdef_Ξ : defectKernel2 (upperE2 Ξ).1 (upperE2 Ξ).2 p q =
        starRingEnd ℂ (g q) * g p := by
      change defectKernel2
        (fun a b ↦ diagRestrict32 (upperKernel1 Ξ) a b + diagRestrict32 (upperKernel2 Ξ) a b)
        (diagRestrict32 (upperKernel3 Ξ)) p q = _
      rw [← diagRestrict32_defectKernel, diagRestrict32_def,
        defectKernel_upperKernels_eq Ξ (diagEmbed32_mem hp) (diagEmbed32_mem hq)]
      simp only [seMap_def, diagEmbed32, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ← hg_p, ← hg_q, map_neg, neg_mul_neg]
    have hdef_eq : defectKernel2 (upperE2 Ξ).1 (upperE2 Ξ).2 p q =
        defectKernel2 (fun a b ↦ N₁ a b + N₂ a b) N₃ p q := hdef_Ξ.trans hdef.symm
    rw [defectKernel2_def, defectKernel2_def, hk12] at hdef_eq
    exact mul_left_cancel₀ (one_sub_conj_mul_ne_zero (hq 1) (hp 1))
      (by linear_combination -hdef_eq)
  exact ⟨hk12, hk3⟩

/-- Constant $3 \times 3$ matrix $\frac{1}{2} E_{00} + \frac{1}{2} E_{10}$. -/
def constHalf0010Matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 / 2 : ℂ), 0, 0; (1 / 2 : ℂ), 0, 0; 0, 0, 0]

/-- Constant $3 \times 3$ matrix $\frac{1}{2} E_{00} + \frac{1}{2} E_{02} + \frac{1}{2} E_{10}$. -/
def constHalf000210Matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 / 2 : ℂ), 0, (1 / 2 : ℂ); (1 / 2 : ℂ), 0, 0; 0, 0, 0]

private lemma norm_constHalf0010Matrix_le_one : ‖constHalf0010Matrix‖ ≤ 1 := by
  refine matrix3_norm_le_one_of_sum_sq_le _ fun v ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, constHalf0010Matrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, norm_zero,
    norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
  nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]

private lemma norm_constHalf000210Matrix_le_one : ‖constHalf000210Matrix‖ ≤ 1 := by
  refine matrix3_norm_le_one_of_sum_sq_le _ fun v ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, constHalf000210Matrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, norm_zero,
    norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
  have htri : ‖(1 / 2 : ℂ) * v 0 + (1 / 2 : ℂ) * v 2‖ ≤
      (1 / 2 : ℝ) * ‖v 0‖ + (1 / 2 : ℝ) * ‖v 2‖ :=
    (norm_add_le _ _).trans (by rw [norm_mul, norm_mul]; norm_num)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖v 0‖ - ‖v 2‖), sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]

/-- Constant $3 \times 3$ Schur function $F(\lambda) \equiv \frac{1}{2} E_{00} +
\frac{1}{2} E_{10}$. -/
def constHalf0010Schur : MatricialSchur 3 where
  toFun := fun _ ↦ constHalf0010Matrix
  differentiableOn' := by exact differentiableOn_const _
  norm_le_one' := by intro _ _; exact norm_constHalf0010Matrix_le_one

/-- Constant $3 \times 3$ Schur function $\Xi(\lambda) \equiv \frac{1}{2} E_{00} +
\frac{1}{2} E_{02} + \frac{1}{2} E_{10}$. -/
def constHalf000210Schur : MatricialSchur 3 where
  toFun := fun _ ↦ constHalf000210Matrix
  differentiableOn' := by exact differentiableOn_const _
  norm_le_one' := by intro _ _; exact norm_constHalf000210Matrix_le_one

/-- Counterexample showing that $(F_{10}(\lambda), F_{20}(\lambda)) \neq (0, 0)$ (even together
with $SE(F) \not\equiv 0$, i.e. $\mathrm{Upper}\,E(F) \in \tilde{\mathcal{R}}_1$) does not place
$\mathrm{Upper}\,E(F)$ in $\tilde{\mathcal{R}}_{11}$ and fails diagonal $\mathbb{T}^3$ gauge
uniqueness: `constHalf0010Schur` and `constHalf000210Schur` have identical `upperE3` triples and
satisfy the same $UW$ factor equation on $\mathbb{D}^3$, yet `constHalf000210Schur` lies outside
the `diagGauge3` orbit of `constHalf0010Schur` on $\mathbb{D}$. -/
theorem counterexample_prop46_unguarded :
    (∀ w ∈ unitDisc, constHalf0010Schur w 1 0 ≠ 0) ∧
      upperE3 constHalf0010Schur ∈ R1Tilde ∧
      upperE3 constHalf0010Schur ∉ R11Tilde ∧
      upperE3 constHalf000210Schur = upperE3 constHalf0010Schur ∧
      (∀ p ∈ unitPolydisc 3,
        constHalf000210Schur (p 2) *ᵥ ![1, p 0 * (1 / 2 : ℂ), p 1 * 0] =
          ![(1 / 2 : ℂ), (1 / 2 : ℂ), 0]) ∧
      ¬ (∃ η₁ η₂ η₃ : Circle,
        Set.EqOn constHalf000210Schur (constHalf0010Schur.diagGauge3 η₁ η₂ η₃) unitDisc) := by
  have h10 : ∀ w ∈ unitDisc, constHalf0010Schur w 1 0 ≠ 0 := fun _ _ ↦ by
    simp [constHalf0010Schur, constHalf0010Matrix]
  have hR1 : upperE3 constHalf0010Schur ∈ R1Tilde := by
    rw [upperE3_mem_R1Tilde_iff]; refine ⟨0, zero_mem_unitPolydisc 3, ?_⟩
    simp [seMap, lftValue3, lftGamma3, lftDenominator3_eq, constHalf0010Schur,
      constHalf0010Matrix]
  have hnot_R11 : upperE3 constHalf0010Schur ∉ R11Tilde := by
    rw [upperE3_mem_R11Tilde_iff]; rintro ⟨_, _, p, _, hp2⟩; apply hp2
    simp [lftGamma3, constHalf0010Schur, constHalf0010Matrix]
  have hγF : ∀ w z₁ z₂ : ℂ, lftGamma3 (constHalf0010Schur w) z₁ z₂ = ![(1 / 2 : ℂ), 0] := by
    intro w z₁ z₂; ext idx; fin_cases idx <;>
      simp [lftGamma3, lftDenominator3_eq, constHalf0010Schur, constHalf0010Matrix]
  have hγΞ : ∀ w z₁ z₂ : ℂ, lftGamma3 (constHalf000210Schur w) z₁ z₂ = ![(1 / 2 : ℂ), 0] := by
    intro w z₁ z₂; ext idx; fin_cases idx <;>
      simp [lftGamma3, lftDenominator3_eq, constHalf000210Schur, constHalf000210Matrix]
  have hupper_eq : upperE3 constHalf000210Schur = upperE3 constHalf0010Schur := by
    have hk1 : upperKernel1 constHalf000210Schur = upperKernel1 constHalf0010Schur := by
      ext p q; simp [upperKernel1, hγF, hγΞ]
    have hk2 : upperKernel2 constHalf000210Schur = upperKernel2 constHalf0010Schur := by
      ext p q; simp [upperKernel2, hγF, hγΞ]
    have hk3 : upperKernel3 constHalf000210Schur = upperKernel3 constHalf0010Schur := by
      ext p q
      have hetaF : ∀ x : Fin 3 → ℂ,
          lftEta3 (constHalf0010Schur (x 2)) (x 0) (x 1) = ![1, x 0 * (1 / 2 : ℂ), 0] :=
        fun x ↦ by simp [lftEta3, hγF]
      have hetaΞ : ∀ x : Fin 3 → ℂ,
          lftEta3 (constHalf000210Schur (x 2)) (x 0) (x 1) = ![1, x 0 * (1 / 2 : ℂ), 0] :=
        fun x ↦ by simp [lftEta3, hγΞ]
      rw [upperKernel3_def, upperKernel3_def, hetaF p, hetaF q, hetaΞ p, hetaΞ q]; congr 1
      simp [constHalf000210Schur, constHalf0010Schur, constHalf000210Matrix, constHalf0010Matrix,
        dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    rw [upperE3_def, upperE3_def, hk1, hk2, hk3]
  have huw_Ξ : ∀ p ∈ unitPolydisc 3,
      constHalf000210Schur (p 2) *ᵥ ![1, p 0 * (1 / 2 : ℂ), p 1 * 0] =
        ![(1 / 2 : ℂ), (1 / 2 : ℂ), 0] := by
    intro p _; ext i; fin_cases i <;>
      simp [constHalf000210Schur, constHalf000210Matrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hnot_orbit : ¬ (∃ η₁ η₂ η₃ : Circle,
      Set.EqOn constHalf000210Schur (constHalf0010Schur.diagGauge3 η₁ η₂ η₃) unitDisc) := by
    rintro ⟨η₁, η₂, η₃, heq⟩
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2) (heq zero_mem_unitDisc)
    simp [MatricialSchur.diagGauge3, constHalf000210Schur, constHalf0010Schur,
      constHalf000210Matrix, constHalf0010Matrix, Matrix.mul_apply, Fin.sum_univ_three] at h02
  exact ⟨h10, hR1, hnot_R11, hupper_eq, huw_Ξ, hnot_orbit⟩

end UpperWMap

/-! ### 2. The Set-Valued Map $\mathrm{Right}\,S$, Orbit Structure, and Non-Vacuity Witness -/

section RightSMap

/-- The set-valued map $\mathrm{Right}\,S$ sending a kernel triple $t$ to the set of polydisc Schur
functions $f \in \mathcal{S}_3(\mathbb{C}, \mathbb{C})$ factoring its defect kernel
$K_t(p, q) = \overline{f(q)} f(p)$ on $\mathbb{D}^3 \times \mathbb{D}^3$. -/
def rightS (t : KernelFn 3 × KernelFn 3 × KernelFn 3) : Set (PolydiscSchur 3) :=
  {f : PolydiscSchur 3 | ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
    defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (f q) * f p}

theorem rightS_def (t : KernelFn 3 × KernelFn 3 × KernelFn 3) :
    rightS t = {f : PolydiscSchur 3 | ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (f q) * f p} := rfl

@[simp, grind =]
theorem mem_rightS_iff {t : KernelFn 3 × KernelFn 3 × KernelFn 3} {f : PolydiscSchur 3} :
    f ∈ rightS t ↔ ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      defectKernel t.1 t.2.1 t.2.2 p q = starRingEnd ℂ (f q) * f p := Iff.rfl

private lemma re_one_sub_norm_sq_mul_diag {K : KernelFn 3} (hK : IsAnalyticKernel 3 K)
    {p : Fin 3 → ℂ} (hp : p ∈ unitPolydisc 3) (k : Fin 3) :
    0 ≤ ((1 - starRingEnd ℂ (p k) * p k) * K p p).re := by
  obtain ⟨hre_nonneg, him0⟩ := hK.diag_nonneg hp
  have h1 : 1 - starRingEnd ℂ (p k) * p k = ((1 - ‖p k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him0, mul_zero, sub_zero]
  have hlt : ‖p k‖ < 1 := hp k
  exact mul_nonneg (by nlinarith [norm_nonneg (p k)]) hre_nonneg

/-- **Well-Definedness and $\mathbb{T}$-Orbit Structure of $\mathrm{Right}\,S$**: for every
$t \in \tilde{\mathcal{R}}_1$, there exists a nonvanishing $f_0 \in \mathrm{Right}\,S(t)$ whose
$\mathbb{T}$-orbit on $\mathbb{D}^3$ equals $\mathrm{Right}\,S(t)$. -/
theorem rightS_wellDefined_and_orbit {t : KernelFn 3 × KernelFn 3 × KernelFn 3}
    (ht : t ∈ R1Tilde) :
    ∃ f₀ ∈ rightS t, (∃ p ∈ unitPolydisc 3, f₀ p ≠ 0) ∧
      ∀ f : PolydiscSchur 3,
        f ∈ rightS t ↔ ∃ η : Circle, Set.EqOn f (f₀.smulCircle η) (unitPolydisc 3) := by
  obtain ⟨hN₁, hN₂, hN₃, hK⟩ := ht
  obtain ⟨f_raw, hf_ne, hf_diff, hf_eq⟩ := isRankOneKernel_iff_exists_holomorphic_factor.mp hK
  have hf_bound : ∀ p ∈ unitPolydisc 3, ‖f_raw p‖ ≤ 1 := fun p hp ↦ by
    have hdiag := congrArg Complex.re (hf_eq p hp p hp)
    have hconj_self : (starRingEnd ℂ (f_raw p) * f_raw p).re = ‖f_raw p‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hconj_self, defectKernel_def, Complex.sub_re, Complex.sub_re, Complex.sub_re,
      Complex.one_re] at hdiag
    have h0 := re_one_sub_norm_sq_mul_diag hN₁ hp 0
    have h1 := re_one_sub_norm_sq_mul_diag hN₂ hp 1
    have h2 := re_one_sub_norm_sq_mul_diag hN₃ hp 2
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith)
  let f₀ : PolydiscSchur 3 := ⟨f_raw, hf_diff, hf_bound⟩
  have hf₀_mem : f₀ ∈ rightS t := hf_eq
  refine ⟨f₀, hf₀_mem, hf_ne, fun f ↦ ?_⟩
  constructor
  · intro hf
    obtain ⟨η, hη, -⟩ := exists_unique_circle_smul_eq_of_star_mul_eq hf_ne fun p hp q hq ↦
      (hf p hp q hq).symm.trans (hf₀_mem p hp q hq)
    exact ⟨η, fun p hp ↦ hη p hp⟩
  · rintro ⟨η, heq⟩ p hp q hq
    rw [heq hp, heq hq, PolydiscSchur.smulCircle_apply, PolydiscSchur.smulCircle_apply,
      star_mul_circle_smul]
    exact hf₀_mem p hp q hq

/-- **Unconditional Composition $\mathrm{Right}\,S \circ \mathrm{Upper}\,E$**: for every
$F \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$ and $f \in \mathcal{S}_3(\mathbb{C},
\mathbb{C})$, $f \in \mathrm{Right}\,S(\mathrm{Upper}\,E(F))$ iff $f$ agrees on $\mathbb{D}^3$
with $\eta\, SE(F)$ for some $\eta \in \mathbb{T}$. -/
theorem rightS_upperE3 (F : MatricialSchur 3) (f : PolydiscSchur 3) :
    f ∈ rightS (upperE3 F) ↔
      ∃ η : Circle, Set.EqOn f ((seMap F).smulCircle η) (unitPolydisc 3) := by
  constructor
  · intro hf
    by_cases hne : ∃ p ∈ unitPolydisc 3, seMap F p ≠ 0
    · obtain ⟨η, hη, -⟩ := exists_unique_circle_smul_eq_of_star_mul_eq hne fun p hp q hq ↦
        (hf p hp q hq).symm.trans (defectKernel_upperKernels_eq F hp hq)
      exact ⟨η, fun p hp ↦ hη p hp⟩
    · push Not at hne
      refine ⟨1, fun p hp ↦ ?_⟩
      have hsq := congrArg Complex.re
        ((hf p hp p hp).symm.trans (defectKernel_upperKernels_eq F hp hp))
      rw [hne p hp, mul_zero, mul_comm (starRingEnd ℂ (f p)), Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hsq
      have hfp0 : f p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      simp [hfp0, hne p hp]
  · rintro ⟨η, heq⟩ p hp q hq
    rw [upperE3_def, defectKernel_upperKernels_eq F hp hq, heq hp, heq hq,
      PolydiscSchur.smulCircle_apply, PolydiscSchur.smulCircle_apply, star_mul_circle_smul]

/-- **Relation $\mathrm{Right}\,S(t) = \{SE(F) : F \in \mathrm{Upper}\,W(t)\}$ on
$\tilde{\mathcal{R}}_{11}$**. -/
theorem rightS_eq_seMap_upperW {t : KernelFn 3 × KernelFn 3 × KernelFn 3}
    (ht : t ∈ R11Tilde) (f : PolydiscSchur 3) :
    f ∈ rightS t ↔ ∃ F ∈ upperW t, Set.EqOn f (seMap F) (unitPolydisc 3) := by
  obtain ⟨A, hA⟩ := upperW_nonempty ht
  have hdef_A : ∀ p ∈ unitPolydisc 3, ∀ q ∈ unitPolydisc 3,
      defectKernel t.1 t.2.1 t.2.2 p q =
        defectKernel (upperKernel1 A) (upperKernel2 A) (upperKernel3 A) p q := by
    intro p hp q hq
    obtain ⟨hk1, hk2, hk3⟩ := upperE3_of_mem_upperW hA hp hq
    rw [defectKernel_def, defectKernel_def, hk1, hk2, hk3]
  have hiff_A : f ∈ rightS t ↔ f ∈ rightS (upperE3 A) := by
    simp only [mem_rightS_iff, upperE3_def]
    exact ⟨fun h p hp q hq ↦ (hdef_A p hp q hq).symm.trans (h p hp q hq),
      fun h p hp q hq ↦ (hdef_A p hp q hq).trans (h p hp q hq)⟩
  rw [hiff_A, rightS_upperE3 A]
  constructor
  · rintro ⟨η, heq⟩
    refine ⟨A.diagGauge3 η 1 1, diagGauge3_mem_upperW hA η 1 1, fun p hp ↦ ?_⟩
    have hp_vec : p = ![p 0, p 1, p 2] := by ext k; fin_cases k <;> rfl
    rw [heq hp, PolydiscSchur.smulCircle_apply]
    conv_rhs => rw [hp_vec, seMap_diagGauge3 A η 1 1 (p 0) (p 1) (p 2), ← hp_vec]
  · rintro ⟨F, hF, heq⟩
    obtain ⟨η₁, η₂, η₃, hFG⟩ := (mem_upperW_iff_exists_diagGauge3 hA F).mp hF
    refine ⟨η₁, fun p hp ↦ ?_⟩
    have hp_vec : p = ![p 0, p 1, p 2] := by ext k; fin_cases k <;> rfl
    have hse_eq : seMap F p = seMap (A.diagGauge3 η₁ η₂ η₃) p := by
      simp only [seMap_def, hFG (mem_unitDisc_iff.mpr (hp 2))]
    rw [heq hp, hse_eq, PolydiscSchur.smulCircle_apply]
    conv_lhs => rw [hp_vec, seMap_diagGauge3 A η₁ η₂ η₃ (p 0) (p 1) (p 2), ← hp_vec]

/-- Non-constant $3 \times 3$ matricial Schur function witnessing joint non-vacuity of
$\tilde{\mathcal{R}}_{11}$ and $\tilde{\mathcal{S}}_{11}$. -/
def nonconstColSchur : MatricialSchur 3 where
  toFun := fun w ↦ !![w / 2, 0, 0; (1 / 2 : ℂ), 0, 0; w / 2, 0, 0]
  differentiableOn' := by
    change DifferentiableOn ℂ
      (fun (w : ℂ) (i j : Fin 3) ↦
        !![w / 2, 0, 0; (1 / 2 : ℂ), 0, 0; w / 2, 0, 0] i j) unitDisc
    rw [differentiableOn_pi]; intro i; rw [differentiableOn_pi]; intro j
    fin_cases i <;> fin_cases j <;>
      first | exact differentiableOn_const _ | exact differentiableOn_id.div_const 2
  norm_le_one' := by
    intro w hw; refine matrix3_norm_le_one_of_sum_sq_le _ fun v ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
    rw [norm_mul, norm_mul, norm_div, norm_div, norm_one, Complex.norm_ofNat]
    have hw_sq : ‖w‖ ^ 2 ≤ 1 := by
      have hw_lt : ‖w‖ < 1 := mem_unitDisc_iff.mp hw; nlinarith [norm_nonneg w]
    nlinarith [mul_le_mul_of_nonneg_right hw_sq (sq_nonneg ‖v 0‖),
      sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]

private lemma nonconstColSchur_apply (w : ℂ) :
    nonconstColSchur w = !![w / 2, 0, 0; (1 / 2 : ℂ), 0, 0; w / 2, 0, 0] := rfl

/-- Non-vacuity witness: `nonconstColSchur` is non-constant on $\mathbb{D}$ and maps into
$\tilde{\mathcal{R}}_{11}$ under `upperE3` and into $\tilde{\mathcal{S}}_{11}$ under `upperE2`. -/
theorem nonconstColSchur_mem_R11Tilde_and_S11Tilde :
    nonconstColSchur 0 ≠ nonconstColSchur (1 / 2) ∧
      upperE3 nonconstColSchur ∈ R11Tilde ∧
      upperE2 nonconstColSchur ∈ S11Tilde := by
  have hnc : nonconstColSchur 0 ≠ nonconstColSchur (1 / 2) := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
    simp only [nonconstColSchur_apply, Matrix.of_apply, Matrix.cons_val_zero] at h00
    norm_num at h00
  let p₀ : Fin 3 → ℂ := ![0, 0, (1 / 2 : ℂ)]
  have hp₀ : p₀ ∈ unitPolydisc 3 := fun k ↦ by fin_cases k <;> simp [p₀]; norm_num
  have hR11 : upperE3 nonconstColSchur ∈ R11Tilde := by
    rw [upperE3_mem_R11Tilde_iff]
    refine ⟨⟨p₀, hp₀, ?_⟩, ⟨p₀, hp₀, ?_⟩, ⟨p₀, hp₀, ?_⟩⟩ <;>
      simp only [p₀, seMap_def, lftValue3_def, lftGamma3_def, lftDenominator3_eq,
        nonconstColSchur_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num
  let q₀ : Fin 2 → ℂ := ![0, (1 / 2 : ℂ)]
  have hq₀ : q₀ ∈ unitPolydisc 2 := fun k ↦ by fin_cases k <;> simp [q₀]; norm_num
  have hdiag_diff : DifferentiableOn ℂ diagEmbed32 (unitPolydisc 2) := by
    rw [differentiableOn_pi]; intro k; fin_cases k
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).differentiableOn
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).differentiableOn
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).differentiableOn
  have hS11 : upperE2 nonconstColSchur ∈ S11Tilde := by
    refine ⟨diagRestrict32 (upperKernel1 nonconstColSchur),
      diagRestrict32 (upperKernel2 nonconstColSchur),
      diagRestrict32 (upperKernel3 nonconstColSchur), ?_, ?_,
      (isAnalyticKernel_upperKernel3 nonconstColSchur).diagRestrict32, ?_, rfl⟩
    · rw [isRankOneKernel_iff_exists_holomorphic_factor]
      refine ⟨fun p ↦ lftGamma3 (nonconstColSchur ((diagEmbed32 p) 2))
          ((diagEmbed32 p) 0) ((diagEmbed32 p) 1) 0,
        ⟨q₀, hq₀, ?_⟩,
        (differentiableOn_lftGamma3 nonconstColSchur 0).comp hdiag_diff
          fun _ hp ↦ diagEmbed32_mem hp,
        fun _ _ _ _ ↦ rfl⟩
      simp only [q₀, diagEmbed32, lftGamma3_def, lftDenominator3_eq, nonconstColSchur_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · rw [isRankOneKernel_iff_exists_holomorphic_factor]
      refine ⟨fun p ↦ lftGamma3 (nonconstColSchur ((diagEmbed32 p) 2))
          ((diagEmbed32 p) 0) ((diagEmbed32 p) 1) 1,
        ⟨q₀, hq₀, ?_⟩,
        (differentiableOn_lftGamma3 nonconstColSchur 1).comp hdiag_diff
          fun _ hp ↦ diagEmbed32_mem hp,
        fun _ _ _ _ ↦ rfl⟩
      simp only [q₀, diagEmbed32, lftGamma3_def, lftDenominator3_eq, nonconstColSchur_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · rw [isRankOneKernel_iff_exists_holomorphic_factor]
      refine ⟨seMapDiag nonconstColSchur, ⟨q₀, hq₀, ?_⟩,
        (seMapDiag nonconstColSchur).differentiableOn, fun p hp q hq ↦ ?_⟩
      · simp only [q₀, seMapDiag_def, seMap_def, lftValue3_def, lftGamma3_def, lftDenominator3_eq,
          nonconstColSchur_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        norm_num
      · rw [← diagRestrict32_defectKernel, diagRestrict32_def,
          defectKernel_upperKernels_eq nonconstColSchur
            (diagEmbed32_mem hp) (diagEmbed32_mem hq)]
        rfl
  exact ⟨hnc, hR11, hS11⟩

end RightSMap

end Papers.arxiv_2511_01648
