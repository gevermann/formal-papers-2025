module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "Fixed Points of
   Meir-Keeler and Leader Contractions with bounded orbits in b-Metric Spaces",
   arXiv:2506.09074, https://arxiv.org/abs/2506.09074. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09074.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Contraction Class Hierarchy and Separation Witnesses

This module formalizes the inclusion hierarchy among Boyd–Wong, Matkowski, Meir–Keeler,
non-expansive Leader, and Leader contractions in $b$-metric spaces from Proposition 2.1 and
Figure 1 of Hassan Khandani, *"Fixed Points of
Meir-Keeler and Leader Contractions with bounded orbits in b-Metric Spaces"* (`arXiv:2506.09074`),
together with explicit metric-space witnesses separating these classes.

## Main declarations

- `IsBoydWongContraction.isMeirKeelerContractionB`: every Boyd–Wong contraction is a Meir–Keeler
  contraction ($\mathrm{BW} \subseteq \mathrm{MK}$).
- `IsMeirKeelerContractionB.isNonexpansive`, `IsMeirKeelerContractionB.isLeaderContraction`,
  `IsMeirKeelerContractionB.isNonexpansiveLeaderContraction`: every Meir–Keeler contraction on a
  $b$-metric space is non-expansive and a Leader contraction
  ($\mathrm{MK} \subseteq \mathrm{N.Le}$).
- `IsMatkowskiContraction.isNonexpansive`, `IsMatkowskiContraction.isLeaderContraction`,
  `IsMatkowskiContraction.isNonexpansiveLeaderContraction`: every Matkowski contraction on a
  nonnegative distance space is non-expansive and a Leader contraction
  ($\mathrm{Ma} \subseteq \mathrm{N.Le}$).
- `IsNonexpansiveLeaderContraction.isLeaderContraction`: every non-expansive Leader contraction
  is a Leader contraction ($\mathrm{N.Le} \subseteq \mathrm{Le}$).
- `exists_matkowski_not_meirKeeler`, `exists_meirKeeler_not_matkowski`,
  `exists_meirKeeler_not_boydWong`: explicit metric-space ($s = 1$) separation witnesses showing
  $\mathrm{Ma} \not\subseteq \mathrm{MK}$, $\mathrm{MK} \not\subseteq \mathrm{Ma}$, and
  $\mathrm{BW} \subsetneq \mathrm{MK}$, hence $\mathrm{Ma} \subsetneq \mathrm{N.Le}$ and
  $\mathrm{MK} \subsetneq \mathrm{N.Le}$.

## Source correspondence

- `Bounded_orbits.tex`, Section 2,
  Proposition 2.1 (`\label{proper}`, lines 204–211) and Section 3, Figure 1
  (`\label{nle:diagram}`, lines 387–395).
-/

public section

namespace Papers.arxiv_2506_09074

open Filter Set
open scoped Topology

section Containment

variable {X : Type*}

/-- Every Boyd–Wong $\phi$-contraction is a Meir–Keeler contraction ($\mathrm{BW} \subseteq
\mathrm{MK}$). -/
theorem IsBoydWongContraction.isMeirKeelerContractionB {d : X → X → ℝ} {T : X → X}
    (hT : IsBoydWongContraction d T) :
    IsMeirKeelerContractionB d T := by
  rcases hT with ⟨φ, _, hφ, hT_le⟩
  intro ε hε
  have hev : ∀ᶠ t in 𝓝[Ici ε] ε, φ t < ε :=
    (hφ.upperSemicontinuousWithinAt hε) ε (hφ.lt hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδ_lt⟩
  refine ⟨δ, hδ, fun x y h1 h2 ↦ (hT_le x y).trans_lt (hδ_lt ?_ h1)⟩
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- Every Meir–Keeler contraction on a $b$-metric space is non-expansive. -/
theorem IsMeirKeelerContractionB.isNonexpansive {s : ℝ} {d : X → X → ℝ} {T : X → X}
    (hd : BMetric.IsBMetric s d) (hT : IsMeirKeelerContractionB d T) :
    IsNonexpansive d T := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    simp [hd.self]
  · rcases hT (d x y) (hd.pos_of_ne hxy) with ⟨δ, hδ, hδ_lt⟩
    exact (hδ_lt x y le_rfl (lt_add_of_pos_right _ hδ)).le

/-- Every Meir–Keeler contraction on a $b$-metric space is a Leader contraction. -/
theorem IsMeirKeelerContractionB.isLeaderContraction {s : ℝ} {d : X → X → ℝ} {T : X → X}
    (hd : BMetric.IsBMetric s d) (hT : IsMeirKeelerContractionB d T) :
    IsLeaderContraction d T := by
  have hne := hT.isNonexpansive hd
  intro ε hε
  rcases hT ε hε with ⟨δ, hδ, hδ_lt⟩
  refine ⟨δ, hδ, 1, le_rfl, fun x y hxy ↦ ?_⟩
  simp only [Function.iterate_one]
  rcases le_or_gt ε (d x y) with hge | hlt
  · exact hδ_lt x y hge hxy
  · exact (hne x y).trans_lt hlt

/-- Every Meir–Keeler contraction on a $b$-metric space is a non-expansive Leader contraction
($\mathrm{MK} \subseteq \mathrm{N.Le}$). -/
theorem IsMeirKeelerContractionB.isNonexpansiveLeaderContraction {s : ℝ} {d : X → X → ℝ}
    {T : X → X} (hd : BMetric.IsBMetric s d) (hT : IsMeirKeelerContractionB d T) :
    IsNonexpansiveLeaderContraction d T :=
  ⟨hT.isNonexpansive hd, hT.isLeaderContraction hd⟩

/-- Every Matkowski $\phi$-contraction with respect to a nonnegative distance is non-expansive. -/
theorem IsMatkowskiContraction.isNonexpansive {d : X → X → ℝ} {T : X → X}
    (hd : ∀ x y : X, 0 ≤ d x y) (hT : IsMatkowskiContraction d T) :
    IsNonexpansive d T := by
  rcases hT with ⟨φ, hφ, hT_le⟩
  exact fun x y ↦ (hT_le x y).trans (hφ.apply_le_self (hd x y))

/-- Every Matkowski $\phi$-contraction with respect to a nonnegative distance is a Leader
contraction. -/
theorem IsMatkowskiContraction.isLeaderContraction {d : X → X → ℝ} {T : X → X}
    (hd : ∀ x y : X, 0 ≤ d x y) (hT : IsMatkowskiContraction d T) :
    IsLeaderContraction d T := by
  rcases hT with ⟨φ, hφ, hT_le⟩
  have h_iter : ∀ (n : ℕ) (x y : X), d ((T^[n]) x) ((T^[n]) y) ≤ (φ^[n]) (d x y) := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ k ih =>
      intro x y
      simp only [Function.iterate_succ_apply']
      exact (hT_le _ _).trans
        (hφ.monotoneOn (hd _ _) (hφ.iterate_nonneg k (hd x y)) (ih x y))
  intro ε hε
  have htend : Tendsto (fun n : ℕ ↦ (φ^[n]) (ε + 1)) atTop (nhds 0) :=
    hφ.tendsto_iterate_of_pos (by linarith)
  rcases eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε)) with ⟨r, hr⟩
  refine ⟨1, zero_lt_one, r + 1, Nat.le_add_left 1 r, fun x y hxy ↦ ?_⟩
  refine (h_iter (r + 1) x y).trans_lt ?_
  have hnonneg : ε + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
  exact (hφ.monotoneOn_iterate (r + 1) (hd x y) hnonneg hxy.le).trans_lt
    (hr (r + 1) (Nat.le_succ r))

/-- Every Matkowski $\phi$-contraction with respect to a nonnegative distance is a non-expansive
Leader contraction ($\mathrm{Ma} \subseteq \mathrm{N.Le}$). -/
theorem IsMatkowskiContraction.isNonexpansiveLeaderContraction {d : X → X → ℝ} {T : X → X}
    (hd : ∀ x y : X, 0 ≤ d x y) (hT : IsMatkowskiContraction d T) :
    IsNonexpansiveLeaderContraction d T :=
  ⟨hT.isNonexpansive hd, hT.isLeaderContraction hd⟩

/-- Every non-expansive Leader contraction is a Leader contraction
($\mathrm{N.Le} \subseteq \mathrm{Le}$). -/
theorem IsNonexpansiveLeaderContraction.isLeaderContraction {d : X → X → ℝ} {T : X → X}
    (hT : IsNonexpansiveLeaderContraction d T) :
    IsLeaderContraction d T :=
  hT.2

end Containment

section MatkowskiNotMeirKeeler

/-- The subset $\{0, 1\} \cup \{2 + \frac{1}{n+1} : n \in \mathbb{N}\} \subset \mathbb{R}$,
carrying a Matkowski contraction that fails to be Meir–Keeler. -/
abbrev MaNotMkSpace : Type :=
  {x : ℝ // x = 0 ∨ x = 1 ∨ ∃ n : ℕ, x = 2 + 1 / ((n : ℝ) + 1)}

/-- Self-map on `MaNotMkSpace` sending $\{0, 1\}$ to $1$ and $\{2 + \frac{1}{n+1}\}$ to $0$. -/
@[expose] noncomputable def maNotMkMap (x : MaNotMkSpace) : MaNotMkSpace :=
  if x.1 ≤ 1 then ⟨1, Or.inr (Or.inl rfl)⟩ else ⟨0, Or.inl rfl⟩

/-- Definitional unfolding of `maNotMkMap`. -/
lemma maNotMkMap_def :
    maNotMkMap = fun x : MaNotMkSpace ↦
      if x.1 ≤ 1 then ⟨1, Or.inr (Or.inl rfl)⟩ else ⟨0, Or.inl rfl⟩ := rfl

/-- Evaluation of `maNotMkMap`. -/
@[simp, grind =]
lemma maNotMkMap_apply (x : MaNotMkSpace) :
    maNotMkMap x = if x.1 ≤ 1 then ⟨1, Or.inr (Or.inl rfl)⟩ else ⟨0, Or.inl rfl⟩ := rfl

private noncomputable def maNotMkPhi (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else 1

private lemma isComparisonFunction_maNotMkPhi : IsComparisonFunction maNotMkPhi := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _; simp only [maNotMkPhi, mem_Ici]; split_ifs <;> norm_num
  · intro s _ t _ hst; simp only [maNotMkPhi]; split_ifs <;> linarith
  · intro t _
    have h_step : ∀ u : ℝ, maNotMkPhi (maNotMkPhi u) = 0 := by
      intro u
      dsimp [maNotMkPhi]
      by_cases hu : u ≤ 1 <;> simp [hu]
    have h_zero : ∀ k : ℕ, (maNotMkPhi^[k]) 0 = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, maNotMkPhi]; norm_num
    have hev : ∀ᶠ n : ℕ in atTop, (maNotMkPhi^[n]) t = 0 := by
      refine eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm, Function.iterate_add_apply]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h_step, h_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma maNotMkSpace_gt_two {x : MaNotMkSpace} (hx : ¬ x.1 ≤ 1) : 2 < x.1 := by
  rcases x.2 with h0 | h1 | ⟨n, hn⟩
  · linarith
  · linarith
  · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- `maNotMkMap` is a Matkowski contraction on `MaNotMkSpace`. -/
theorem isMatkowskiContraction_maNotMkMap :
    IsMatkowskiContraction (dist : MaNotMkSpace → MaNotMkSpace → ℝ) maNotMkMap := by
  refine ⟨maNotMkPhi, isComparisonFunction_maNotMkPhi, fun x y ↦ ?_⟩
  simp only [Subtype.dist_eq, Real.dist_eq, maNotMkMap_apply, maNotMkPhi]
  by_cases hx : x.1 ≤ 1 <;> by_cases hy : y.1 ≤ 1
  · simp only [hx, hy, ↓reduceIte, sub_self, abs_zero]; split_ifs <;> norm_num
  · have hy2 := maNotMkSpace_gt_two hy
    have hdist : ¬ |x.1 - y.1| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
    simp [hx, hy, hdist]
  · have hx2 := maNotMkSpace_gt_two hx
    have hdist : ¬ |x.1 - y.1| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
    simp [hx, hy, hdist]
  · simp only [hx, hy, ↓reduceIte, sub_self, abs_zero]; split_ifs <;> norm_num

/-- `maNotMkMap` is a non-expansive Leader contraction on `MaNotMkSpace`. -/
theorem isNonexpansiveLeaderContraction_maNotMkMap :
    IsNonexpansiveLeaderContraction (dist : MaNotMkSpace → MaNotMkSpace → ℝ) maNotMkMap :=
  isMatkowskiContraction_maNotMkMap.isNonexpansiveLeaderContraction (fun _ _ ↦ dist_nonneg)

/-- `maNotMkMap` fails the Meir–Keeler condition at $\varepsilon = 1$. -/
theorem not_isMeirKeelerContractionB_maNotMkMap :
    ¬ IsMeirKeelerContractionB (dist : MaNotMkSpace → MaNotMkSpace → ℝ) maNotMkMap := by
  intro hMK
  rcases hMK 1 zero_lt_one with ⟨δ, hδ, hδ_lt⟩
  rcases exists_nat_one_div_lt hδ with ⟨n, hn⟩
  let x : MaNotMkSpace := ⟨1, Or.inr (Or.inl rfl)⟩
  let y : MaNotMkSpace := ⟨2 + 1 / ((n : ℝ) + 1), Or.inr (Or.inr ⟨n, rfl⟩)⟩
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hd_eq : dist x y = 1 + 1 / ((n : ℝ) + 1) := by
    simp only [x, y, Subtype.dist_eq, Real.dist_eq]
    rw [abs_of_neg (by linarith)]
    ring
  have hlt := hδ_lt x y (by linarith) (by linarith)
  have hy_not : ¬ y.1 ≤ 1 := by simp only [y]; linarith
  have hmap : dist (maNotMkMap x) (maNotMkMap y) = 1 := by
    simp only [x, maNotMkMap_apply, le_refl, ↓reduceIte, hy_not, Subtype.dist_eq, Real.dist_eq]
    norm_num
  linarith

/-- Concrete separation witness showing $\mathrm{Ma} \not\subseteq \mathrm{MK}$ (and hence
$\mathrm{MK} \subsetneq \mathrm{N.Le}$) on a genuine metric space ($s = 1$). -/
theorem exists_matkowski_not_meirKeeler :
    ∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      BMetric.IsBMetric 1 d ∧ IsMatkowskiContraction d T ∧
        IsNonexpansiveLeaderContraction d T ∧ ¬ IsMeirKeelerContractionB d T :=
  ⟨MaNotMkSpace, dist, maNotMkMap, BMetric.isBMetric_dist, isMatkowskiContraction_maNotMkMap,
    isNonexpansiveLeaderContraction_maNotMkMap, not_isMeirKeelerContractionB_maNotMkMap⟩

end MatkowskiNotMeirKeeler

section MeirKeelerNotMatkowski

/-- Index carrier $\mathbb{N} \times \mathrm{Bool}$ for a metric-space Meir–Keeler contraction
that fails to be a Matkowski contraction. -/
abbrev MkNotMaIdx : Type := ℕ × Bool

/-- Embedding of `MkNotMaIdx` into $\mathbb{R}$ placing block $m$ near $10(m+1)^2$ with intra-block
distance $1 - \frac{1}{m+6}$. -/
@[expose] noncomputable def mkNotMaEmbed : MkNotMaIdx → ℝ
  | (m, false) => 10 * ((m : ℝ) + 1) ^ 2 + 2 / ((m : ℝ) + 6)
  | (m, true) => 10 * ((m : ℝ) + 1) ^ 2 + 1 + 1 / ((m : ℝ) + 6)

/-- Definitional unfolding of `mkNotMaEmbed`. -/
lemma mkNotMaEmbed_def :
    mkNotMaEmbed = fun p : MkNotMaIdx ↦ match p with
      | (m, false) => 10 * ((m : ℝ) + 1) ^ 2 + 2 / ((m : ℝ) + 6)
      | (m, true) => 10 * ((m : ℝ) + 1) ^ 2 + 1 + 1 / ((m : ℝ) + 6) := rfl

/-- Evaluation of `mkNotMaEmbed` on `(m, false)`. -/
@[simp, grind =]
lemma mkNotMaEmbed_false (m : ℕ) :
    mkNotMaEmbed (m, false) = 10 * ((m : ℝ) + 1) ^ 2 + 2 / ((m : ℝ) + 6) := rfl

/-- Evaluation of `mkNotMaEmbed` on `(m, true)`. -/
@[simp, grind =]
lemma mkNotMaEmbed_true (m : ℕ) :
    mkNotMaEmbed (m, true) = 10 * ((m : ℝ) + 1) ^ 2 + 1 + 1 / ((m : ℝ) + 6) := rfl

/-- Induced metric on `MkNotMaIdx` pulled back along `mkNotMaEmbed`. -/
@[expose] noncomputable def mkNotMaDist (x y : MkNotMaIdx) : ℝ :=
  dist (mkNotMaEmbed x) (mkNotMaEmbed y)

/-- Definitional unfolding of `mkNotMaDist`. -/
lemma mkNotMaDist_def :
    mkNotMaDist = fun x y : MkNotMaIdx ↦ dist (mkNotMaEmbed x) (mkNotMaEmbed y) := rfl

/-- Evaluation of `mkNotMaDist`. -/
@[simp, grind =]
lemma mkNotMaDist_apply (x y : MkNotMaIdx) :
    mkNotMaDist x y = dist (mkNotMaEmbed x) (mkNotMaEmbed y) := rfl

/-- Downward shift on `MkNotMaIdx` collapsing block $0$ to `(0, false)`. -/
@[expose] def mkNotMaMap : MkNotMaIdx → MkNotMaIdx
  | (0, _) => (0, false)
  | (m + 1, b) => (m, b)

/-- Definitional unfolding of `mkNotMaMap`. -/
lemma mkNotMaMap_def :
    mkNotMaMap = fun p : MkNotMaIdx ↦ match p with
      | (0, _) => (0, false)
      | (m + 1, b) => (m, b) := rfl

/-- Evaluation of `mkNotMaMap` on block $0$. -/
@[simp, grind =]
lemma mkNotMaMap_zero (b : Bool) : mkNotMaMap (0, b) = (0, false) := rfl

/-- Evaluation of `mkNotMaMap` on positive blocks. -/
@[simp, grind =]
lemma mkNotMaMap_succ (m : ℕ) (b : Bool) : mkNotMaMap (m + 1, b) = (m, b) := rfl

private lemma mkNotMaEmbed_bounds (p : MkNotMaIdx) :
    10 * ((p.1 : ℝ) + 1) ^ 2 < mkNotMaEmbed p ∧
      mkNotMaEmbed p < 10 * ((p.1 : ℝ) + 1) ^ 2 + 2 := by
  rcases p with ⟨m, false | true⟩
  · simp only [mkNotMaEmbed_false]
    have : (0 : ℝ) < 2 / ((m : ℝ) + 6) := by positivity
    have : 2 / ((m : ℝ) + 6) < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    exact ⟨by linarith, by linarith⟩
  · simp only [mkNotMaEmbed_true]
    have : (0 : ℝ) < 1 / ((m : ℝ) + 6) := by positivity
    have : 1 / ((m : ℝ) + 6) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    exact ⟨by linarith, by linarith⟩

private lemma mkNotMaEmbed_lt_of_fst_lt {x y : MkNotMaIdx} (hxy : x.1 < y.1) :
    mkNotMaEmbed x < mkNotMaEmbed y := by
  have hx := (mkNotMaEmbed_bounds x).2
  have hy := (mkNotMaEmbed_bounds y).1
  have hm : (x.1 : ℝ) + 2 ≤ (y.1 : ℝ) + 1 := by
    exact_mod_cast (show x.1 + 2 ≤ y.1 + 1 by omega)
  nlinarith

private lemma mkNotMaEmbed_injective : Function.Injective mkNotMaEmbed := by
  intro x y hxy
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · exact absurd hxy (mkNotMaEmbed_lt_of_fst_lt hlt).ne
  · rcases x with ⟨m₁, b₁⟩
    rcases y with ⟨m₂, b₂⟩
    dsimp at heq
    subst heq
    have hlt2 : 2 / ((m₁ : ℝ) + 6) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have hpos1 : (0 : ℝ) < 1 / ((m₁ : ℝ) + 6) := by positivity
    cases b₁ <;> cases b₂
    · rfl
    · simp only [mkNotMaEmbed_false, mkNotMaEmbed_true] at hxy; linarith
    · simp only [mkNotMaEmbed_false, mkNotMaEmbed_true] at hxy; linarith
    · rfl
  · exact absurd hxy.symm (mkNotMaEmbed_lt_of_fst_lt hgt).ne

/-- `mkNotMaDist` is a genuine metric ($b$-metric with constant $s = 1$) on `MkNotMaIdx`. -/
theorem isBMetric_mkNotMaDist : BMetric.IsBMetric 1 mkNotMaDist := by
  refine ⟨le_rfl, fun _ _ ↦ dist_nonneg, fun x y ↦ ?_, fun _ _ ↦ dist_comm _ _, fun x y z ↦ ?_⟩
  · simp [mkNotMaDist_apply, dist_eq_zero, mkNotMaEmbed_injective.eq_iff]
  · simpa [mkNotMaDist_apply] using dist_triangle (mkNotMaEmbed x) (mkNotMaEmbed z) (mkNotMaEmbed y)

private lemma mkNotMaDist_same_block_ne {m : ℕ} {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    mkNotMaDist (m, b₁) (m, b₂) = 1 - 1 / ((m : ℝ) + 6) := by
  have hlt2 : 2 / ((m : ℝ) + 6) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hpos1 : (0 : ℝ) < 1 / ((m : ℝ) + 6) := by positivity
  cases b₁ <;> cases b₂
  · exact absurd rfl hb
  · simp only [mkNotMaDist_apply, Real.dist_eq, mkNotMaEmbed_false, mkNotMaEmbed_true]
    rw [abs_of_neg (by linarith)]; ring
  · simp only [mkNotMaDist_apply, Real.dist_eq, mkNotMaEmbed_false, mkNotMaEmbed_true]
    rw [abs_of_pos (by linarith)]; ring
  · exact absurd rfl hb

private lemma mkNotMaDist_lt_one_of_fst_eq {x y : MkNotMaIdx} (hxy : x.1 = y.1) :
    mkNotMaDist x y < 1 := by
  rcases x with ⟨m₁, b₁⟩
  rcases y with ⟨m₂, b₂⟩
  dsimp at hxy; subst hxy
  by_cases hb : b₁ = b₂
  · subst hb; simp [mkNotMaDist_apply]
  · rw [mkNotMaDist_same_block_ne hb]
    have : (0 : ℝ) < 1 / ((m₁ : ℝ) + 6) := by positivity
    linarith

private lemma mkNotMaDist_gt_of_fst_lt {x y : MkNotMaIdx} (hxy : x.1 < y.1) :
    20 * (y.1 : ℝ) + 8 < mkNotMaDist x y := by
  have hx := (mkNotMaEmbed_bounds x).2
  have hy := (mkNotMaEmbed_bounds y).1
  have hm : (x.1 : ℝ) + 1 ≤ (y.1 : ℝ) := by exact_mod_cast hxy
  simp only [mkNotMaDist_apply, Real.dist_eq]
  rw [abs_of_neg (by nlinarith)]
  nlinarith

private lemma mkNotMaEmbed_succ_sub_bounds (k : ℕ) (b : Bool) :
    10 * (2 * (k : ℝ) + 3) - 1 ≤ mkNotMaEmbed (k + 1, b) - mkNotMaEmbed (k, b) ∧
      mkNotMaEmbed (k + 1, b) - mkNotMaEmbed (k, b) ≤ 10 * (2 * (k : ℝ) + 3) + 1 := by
  cases b
  · have h_eq : mkNotMaEmbed (k + 1, false) - mkNotMaEmbed (k, false) =
        10 * (2 * (k : ℝ) + 3) + (2 / ((k : ℝ) + 7) - 2 / ((k : ℝ) + 6)) := by
      simp only [mkNotMaEmbed_false, Nat.cast_add, Nat.cast_one]; ring
    have h1 : (0 : ℝ) < 2 / ((k : ℝ) + 7) := by positivity
    have h2 : 2 / ((k : ℝ) + 6) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have h3 : 2 / ((k : ℝ) + 7) ≤ 2 / ((k : ℝ) + 6) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    rw [h_eq]; exact ⟨by linarith, by linarith⟩
  · have h_eq : mkNotMaEmbed (k + 1, true) - mkNotMaEmbed (k, true) =
        10 * (2 * (k : ℝ) + 3) + (1 / ((k : ℝ) + 7) - 1 / ((k : ℝ) + 6)) := by
      simp only [mkNotMaEmbed_true, Nat.cast_add, Nat.cast_one]; ring
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 7) := by positivity
    have h2 : 1 / ((k : ℝ) + 6) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have h3 : 1 / ((k : ℝ) + 7) ≤ 1 / ((k : ℝ) + 6) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [h_eq]; exact ⟨by linarith, by linarith⟩

private lemma mkNotMaDist_map_lt_of_fst_ne {x y : MkNotMaIdx} (hxy : x.1 ≠ y.1) :
    mkNotMaDist (mkNotMaMap x) (mkNotMaMap y) < mkNotMaDist x y := by
  wlog hlt : x.1 < y.1 generalizing x y
  · have hgt : y.1 < x.1 := lt_of_le_of_ne (le_of_not_gt hlt) hxy.symm
    simpa only [mkNotMaDist_apply, dist_comm] using this hxy.symm hgt
  rcases x with ⟨m₁, b₁⟩
  rcases y with ⟨m₂, b₂⟩
  dsimp at hlt
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hlt1 : (m₁, b₁).1 < (m₁ + k₂ + 1, b₂).1 := by dsimp; omega
  have hd_xy : mkNotMaDist (m₁, b₁) (m₁ + k₂ + 1, b₂) =
      mkNotMaEmbed (m₁ + k₂ + 1, b₂) - mkNotMaEmbed (m₁, b₁) := by
    simp only [mkNotMaDist_apply, Real.dist_eq]
    rw [abs_of_neg (by linarith [mkNotMaEmbed_lt_of_fst_lt hlt1])]; ring
  rw [hd_xy]
  cases m₁ with
  | zero =>
    simp only [Nat.zero_add, mkNotMaMap_zero, mkNotMaMap_succ]
    cases k₂ with
    | zero =>
      have h1 : mkNotMaDist (0, false) (0, b₂) < 1 := mkNotMaDist_lt_one_of_fst_eq rfl
      have h2 := (mkNotMaEmbed_bounds (0, b₁)).2
      have h3 := (mkNotMaEmbed_bounds (1, b₂)).1
      dsimp at h2 h3; norm_num at h2 h3
      exact h1.trans (by linarith)
    | succ j =>
      have hlt2 : (0, false).1 < (j + 1, b₂).1 := Nat.succ_pos j
      have hd_map : mkNotMaDist (0, false) (j + 1, b₂) =
          mkNotMaEmbed (j + 1, b₂) - mkNotMaEmbed (0, false) := by
        simp only [mkNotMaDist_apply, Real.dist_eq]
        rw [abs_of_neg (by linarith [mkNotMaEmbed_lt_of_fst_lt hlt2])]; ring
      rw [hd_map]
      have hstep := (mkNotMaEmbed_succ_sub_bounds (j + 1) b₂).1
      have h0a := (mkNotMaEmbed_bounds (0, false)).1
      have h0b := (mkNotMaEmbed_bounds (0, b₁)).2
      dsimp at h0b; linarith
  | succ k₁ =>
    simp only [mkNotMaMap_succ]
    have hlt2 : (k₁, b₁).1 < (k₁ + 1 + k₂, b₂).1 := by dsimp; omega
    have hd_map : mkNotMaDist (k₁, b₁) (k₁ + 1 + k₂, b₂) =
        mkNotMaEmbed (k₁ + 1 + k₂, b₂) - mkNotMaEmbed (k₁, b₁) := by
      simp only [mkNotMaDist_apply, Real.dist_eq]
      rw [abs_of_neg (by linarith [mkNotMaEmbed_lt_of_fst_lt hlt2])]; ring
    rw [hd_map]
    have h_hi := (mkNotMaEmbed_succ_sub_bounds (k₁ + 1 + k₂) b₂).1
    have h_lo := (mkNotMaEmbed_succ_sub_bounds k₁ b₁).2
    have h_cast : ((k₁ + 1 + k₂ : ℕ) : ℝ) = (k₁ : ℝ) + 1 + (k₂ : ℝ) := by push_cast; ring
    rw [h_cast] at h_hi
    linarith

/-- `mkNotMaMap` is a Meir–Keeler contraction with respect to `mkNotMaDist`. -/
theorem isMeirKeelerContractionB_mkNotMaMap :
    IsMeirKeelerContractionB mkNotMaDist mkNotMaMap := by
  intro ε hε
  by_cases hε1 : ε < 1
  · have hex : ∃ m : ℕ, ε ≤ 1 - 1 / ((m : ℝ) + 6) := by
      rcases exists_nat_gt (1 / (1 - ε)) with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h1 : 1 / ((m : ℝ) + 6) ≤ 1 - ε := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by linarith)] at hm
        nlinarith
      linarith
    classical
    let m₀ : ℕ := Nat.find hex
    have hm₀_min : ∀ k < m₀, 1 - 1 / ((k : ℝ) + 6) < ε := fun k hk ↦
      lt_of_not_ge (Nat.find_min hex hk)
    have hδ1 : 0 < (1 - ε) / 2 := by linarith
    have hδ2 : 0 < (1 - 1 / ((m₀ : ℝ) + 7)) - ε := by
      have : 1 / ((m₀ : ℝ) + 7) < 1 / ((m₀ : ℝ) + 6) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have : ε ≤ 1 - 1 / ((m₀ : ℝ) + 6) := Nat.find_spec hex
      linarith
    refine ⟨min ((1 - ε) / 2) ((1 - 1 / ((m₀ : ℝ) + 7)) - ε), lt_min hδ1 hδ2, fun x y h1 h2 ↦ ?_⟩
    have h_lt_one : mkNotMaDist x y < 1 := by
      have := min_le_left ((1 - ε) / 2) ((1 - 1 / ((m₀ : ℝ) + 7)) - ε); linarith
    have h_fst_eq : x.1 = y.1 := by
      by_contra hne
      rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
      · have hgt1 := mkNotMaDist_gt_of_fst_lt hlt
        have : (0 : ℝ) ≤ (y.1 : ℝ) := Nat.cast_nonneg _
        linarith
      · exact hne heq
      · have hgt1 := mkNotMaDist_gt_of_fst_lt hgt
        have : (0 : ℝ) ≤ (x.1 : ℝ) := Nat.cast_nonneg _
        rw [mkNotMaDist_apply, dist_comm, ← mkNotMaDist_apply] at hgt1
        linarith
    rcases x with ⟨m, b₁⟩
    rcases y with ⟨m', b₂⟩
    dsimp at h_fst_eq; subst h_fst_eq
    have hb : b₁ ≠ b₂ := by rintro rfl; simp [mkNotMaDist_apply] at h1; linarith
    rw [mkNotMaDist_same_block_ne hb] at h1 h2
    have h_lt_next : 1 - 1 / ((m : ℝ) + 6) < 1 - 1 / ((m₀ : ℝ) + 7) := by
      have := min_le_right ((1 - ε) / 2) ((1 - 1 / ((m₀ : ℝ) + 7)) - ε); linarith
    have hm_le : m ≤ m₀ := by
      have h_div : 1 / ((m₀ : ℝ) + 7) < 1 / ((m : ℝ) + 6) := by linarith
      have h_nat : (m : ℝ) + 6 < (m₀ : ℝ) + 7 :=
        (one_div_lt_one_div (by positivity) (by positivity)).mp h_div
      have : m < m₀ + 1 := by exact_mod_cast (show (m : ℝ) < (m₀ : ℝ) + 1 by linarith)
      omega
    have hm_eq : m = m₀ := le_antisymm hm_le (Nat.find_min' hex h1)
    subst hm_eq
    cases hm₀ : m₀ with
    | zero => simp [mkNotMaDist_apply, hε]
    | succ k =>
      simp only [mkNotMaMap_succ]
      rw [mkNotMaDist_same_block_ne hb]
      exact hm₀_min k (hm₀ ▸ Nat.lt_succ_self k)
  · push Not at hε1
    rcases exists_nat_gt ((ε + 1) / 20) with ⟨N, hN⟩
    let S : Finset MkNotMaIdx := Finset.Iic N ×ˢ Finset.univ
    let P : Finset (MkNotMaIdx × MkNotMaIdx) :=
      (S ×ˢ S).filter (fun p ↦ ε < mkNotMaDist p.1 p.2 ∧ p.1.1 ≠ p.2.1)
    classical
    let δ : ℝ :=
      if hP : P.Nonempty then min 1 (P.inf' hP (fun p ↦ mkNotMaDist p.1 p.2) - ε) else 1
    have hδ : 0 < δ := by
      dsimp [δ]
      split_ifs with hP
      · refine lt_min zero_lt_one ?_
        have hlt := (Finset.lt_inf'_iff hP).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2.1
        simp only [mkNotMaDist_apply] at hlt
        linarith
      · exact zero_lt_one
    refine ⟨δ, hδ, fun x y h1 h2 ↦ ?_⟩
    have h_fst_ne : x.1 ≠ y.1 := fun heq ↦ by linarith [mkNotMaDist_lt_one_of_fst_eq heq]
    have hδ_le : δ ≤ 1 := by dsimp [δ]; split_ifs; exacts [min_le_left _ _, le_rfl]
    have hN' : ε + 1 < 20 * (N : ℝ) := by linarith [(div_lt_iff₀ (by norm_num)).mp hN]
    have h_le_N : x.1 ≤ N ∧ y.1 ≤ N := by
      rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
      · have hgt1 := mkNotMaDist_gt_of_fst_lt hlt
        have hy_lt : y.1 ≤ N := by
          by_contra hnot; push Not at hnot
          have : (N : ℝ) + 1 ≤ (y.1 : ℝ) := by exact_mod_cast hnot
          have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
          linarith
        exact ⟨by omega, hy_lt⟩
      · exact absurd heq h_fst_ne
      · have hgt1 := mkNotMaDist_gt_of_fst_lt hgt
        rw [mkNotMaDist_apply, dist_comm, ← mkNotMaDist_apply] at hgt1
        have hx_lt : x.1 ≤ N := by
          by_contra hnot; push Not at hnot
          have : (N : ℝ) + 1 ≤ (x.1 : ℝ) := by exact_mod_cast hnot
          have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
          linarith
        exact ⟨hx_lt, by omega⟩
    have hxS : x ∈ S := Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr h_le_N.1, Finset.mem_univ _⟩
    have hyS : y ∈ S := Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr h_le_N.2, Finset.mem_univ _⟩
    have hd_eq : mkNotMaDist x y = ε := by
      refine le_antisymm ?_ h1
      by_contra hgt; push Not at hgt
      have hmem : (x, y) ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, hyS⟩, hgt, h_fst_ne⟩
      have hP : P.Nonempty := ⟨(x, y), hmem⟩
      have hinf : P.inf' hP (fun p ↦ mkNotMaDist p.1 p.2) ≤ mkNotMaDist x y :=
        Finset.inf'_le _ hmem
      have hδ_eq : δ = min 1 (P.inf' hP (fun p ↦ mkNotMaDist p.1 p.2) - ε) := by
        dsimp [δ]; split_ifs; rfl
      have hmin_le : δ ≤ P.inf' hP (fun p ↦ mkNotMaDist p.1 p.2) - ε :=
        hδ_eq ▸ min_le_right 1 _
      linarith
    rw [← hd_eq]
    exact mkNotMaDist_map_lt_of_fst_ne h_fst_ne

/-- `mkNotMaMap` is a non-expansive Leader contraction with respect to `mkNotMaDist`. -/
theorem isNonexpansiveLeaderContraction_mkNotMaMap :
    IsNonexpansiveLeaderContraction mkNotMaDist mkNotMaMap :=
  isMeirKeelerContractionB_mkNotMaMap.isNonexpansiveLeaderContraction isBMetric_mkNotMaDist

/-- `mkNotMaMap` fails to be a Matkowski contraction. -/
theorem not_isMatkowskiContraction_mkNotMaMap :
    ¬ IsMatkowskiContraction mkNotMaDist mkNotMaMap := by
  intro hMa
  rcases hMa with ⟨φ, hφ, h_le⟩
  have h_bound : ∀ m : ℕ, 1 - 1 / ((m : ℝ) + 6) ≤ φ 1 := by
    intro m
    have hd_succ : mkNotMaDist (m + 1, false) (m + 1, true) = 1 - 1 / ((m : ℝ) + 7) := by
      rw [mkNotMaDist_same_block_ne Bool.false_ne_true]; push_cast; ring
    have hd_curr : mkNotMaDist (m, false) (m, true) = 1 - 1 / ((m : ℝ) + 6) :=
      mkNotMaDist_same_block_ne Bool.false_ne_true
    have h0 : 0 ≤ mkNotMaDist (m + 1, false) (m + 1, true) := isBMetric_mkNotMaDist.nonneg _ _
    have h1 : mkNotMaDist (m + 1, false) (m + 1, true) ≤ 1 := by
      rw [hd_succ]
      have : (0 : ℝ) < 1 / ((m : ℝ) + 7) := by positivity
      linarith
    calc
      1 - 1 / ((m : ℝ) + 6)
        = mkNotMaDist (mkNotMaMap (m + 1, false))
            (mkNotMaMap (m + 1, true)) := by
          simpa using hd_curr.symm
      _ ≤ φ (mkNotMaDist (m + 1, false) (m + 1, true)) := h_le _ _
      _ ≤ φ 1 := hφ.monotoneOn h0 zero_le_one h1
  have htend : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 6)) atTop (nhds 1) := by
    have h_shift : (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 6)) =
        fun m : ℕ ↦ 1 - 1 / (((m + 5 : ℕ) : ℝ) + 1) := by
      ext m; push_cast; ring
    rw [h_shift]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 5))
  linarith [le_of_tendsto' htend h_bound, hφ.apply_lt_self zero_lt_one]

/-- Concrete separation witness showing $\mathrm{MK} \not\subseteq \mathrm{Ma}$ (and hence
$\mathrm{Ma} \subsetneq \mathrm{N.Le}$) on a genuine metric space ($s = 1$). -/
theorem exists_meirKeeler_not_matkowski :
    ∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      BMetric.IsBMetric 1 d ∧ IsMeirKeelerContractionB d T ∧
        IsNonexpansiveLeaderContraction d T ∧ ¬ IsMatkowskiContraction d T :=
  ⟨MkNotMaIdx, mkNotMaDist, mkNotMaMap, isBMetric_mkNotMaDist,
    isMeirKeelerContractionB_mkNotMaMap, isNonexpansiveLeaderContraction_mkNotMaMap,
    not_isMatkowskiContraction_mkNotMaMap⟩

end MeirKeelerNotMatkowski

section MeirKeelerNotBoydWong

/-- Index carrier $\mathbb{N} \times \mathrm{Fin}\,4$ for a metric-space Meir–Keeler contraction
that fails to be a Boyd–Wong contraction. -/
abbrev MkNotBwIdx : Type := ℕ × Fin 4

/-- Indicator distinguishing pre-image states `(m, 0)`, `(m, 1)` (`true`) from image states
`(m, 2)`, `(m, 3)` (`false`). -/
@[expose] def mkNotBwIsPre : MkNotBwIdx → Bool
  | (_, 0) => true
  | (_, 1) => true
  | (_, 2) => false
  | (_, 3) => false

/-- Definitional unfolding of `mkNotBwIsPre`. -/
lemma mkNotBwIsPre_def :
    mkNotBwIsPre = fun p : MkNotBwIdx ↦ match p with
      | (_, 0) => true
      | (_, 1) => true
      | (_, 2) => false
      | (_, 3) => false := rfl

/-- Evaluation of `mkNotBwIsPre` on `(m, 0)`. -/
@[simp, grind =]
lemma mkNotBwIsPre_zero (m : ℕ) : mkNotBwIsPre (m, 0) = true := rfl

/-- Evaluation of `mkNotBwIsPre` on `(m, 1)`. -/
@[simp, grind =]
lemma mkNotBwIsPre_one (m : ℕ) : mkNotBwIsPre (m, 1) = true := rfl

/-- Evaluation of `mkNotBwIsPre` on `(m, 2)`. -/
@[simp, grind =]
lemma mkNotBwIsPre_two (m : ℕ) : mkNotBwIsPre (m, 2) = false := rfl

/-- Evaluation of `mkNotBwIsPre` on `(m, 3)`. -/
@[simp, grind =]
lemma mkNotBwIsPre_three (m : ℕ) : mkNotBwIsPre (m, 3) = false := rfl

/-- Metric on `MkNotBwIdx` where block $m$ has pre-pair distance $1 + \frac{1}{m+1}$ and image-pair
distance $1 - \frac{1}{m+2}$. -/
@[expose] noncomputable def mkNotBwDist (x y : MkNotBwIdx) : ℝ :=
  if x = y then 0
  else if x.1 = y.1 ∧ mkNotBwIsPre x = true ∧ mkNotBwIsPre y = true then
    1 + 1 / ((x.1 : ℝ) + 1)
  else if x.1 = y.1 ∧ mkNotBwIsPre x = false ∧ mkNotBwIsPre y = false then
    1 - 1 / ((x.1 : ℝ) + 2)
  else if mkNotBwIsPre x = false ∧ mkNotBwIsPre y = false then 3
  else 5

/-- Definitional unfolding of `mkNotBwDist`. -/
lemma mkNotBwDist_def :
    mkNotBwDist = fun x y : MkNotBwIdx ↦
      if x = y then 0
      else if x.1 = y.1 ∧ mkNotBwIsPre x = true ∧ mkNotBwIsPre y = true then
        1 + 1 / ((x.1 : ℝ) + 1)
      else if x.1 = y.1 ∧ mkNotBwIsPre x = false ∧ mkNotBwIsPre y = false then
        1 - 1 / ((x.1 : ℝ) + 2)
      else if mkNotBwIsPre x = false ∧ mkNotBwIsPre y = false then 3
      else 5 := rfl

/-- Evaluation of `mkNotBwDist` at `(m, 0)` and `(m, 1)`. -/
@[simp, grind =]
lemma mkNotBwDist_zero_one (m : ℕ) :
    mkNotBwDist (m, 0) (m, 1) = 1 + 1 / ((m : ℝ) + 1) := by
  simp [mkNotBwDist, mkNotBwIsPre]

/-- Evaluation of `mkNotBwDist` at `(m, 2)` and `(m, 3)`. -/
@[simp, grind =]
lemma mkNotBwDist_two_three (m : ℕ) :
    mkNotBwDist (m, 2) (m, 3) = 1 - 1 / ((m : ℝ) + 2) := by
  simp [mkNotBwDist, mkNotBwIsPre]

/-- Self-map on `MkNotBwIdx` mapping `(m, 0) ↦ (m, 2)`, `(m, 1) ↦ (m, 3)`, and `(m, 2), (m, 3)`
to `(0, 2)`. -/
@[expose] def mkNotBwMap : MkNotBwIdx → MkNotBwIdx
  | (m, 0) => (m, 2)
  | (m, 1) => (m, 3)
  | (_, 2) => (0, 2)
  | (_, 3) => (0, 2)

/-- Definitional unfolding of `mkNotBwMap`. -/
lemma mkNotBwMap_def :
    mkNotBwMap = fun p : MkNotBwIdx ↦ match p with
      | (m, 0) => (m, 2)
      | (m, 1) => (m, 3)
      | (_, 2) => (0, 2)
      | (_, 3) => (0, 2) := rfl

/-- Evaluation of `mkNotBwMap` on `(m, 0)`. -/
@[simp, grind =]
lemma mkNotBwMap_zero (m : ℕ) : mkNotBwMap (m, 0) = (m, 2) := rfl

/-- Evaluation of `mkNotBwMap` on `(m, 1)`. -/
@[simp, grind =]
lemma mkNotBwMap_one (m : ℕ) : mkNotBwMap (m, 1) = (m, 3) := rfl

/-- Evaluation of `mkNotBwMap` on `(m, 2)`. -/
@[simp, grind =]
lemma mkNotBwMap_two (m : ℕ) : mkNotBwMap (m, 2) = (0, 2) := rfl

/-- Evaluation of `mkNotBwMap` on `(m, 3)`. -/
@[simp, grind =]
lemma mkNotBwMap_three (m : ℕ) : mkNotBwMap (m, 3) = (0, 2) := rfl

private lemma mkNotBwDist_self (x : MkNotBwIdx) : mkNotBwDist x x = 0 := by
  simp [mkNotBwDist]

private lemma mkNotBwDist_of_pre_eq {x y : MkNotBwIdx} (hxy : x ≠ y) (hfst : x.1 = y.1)
    (hx : mkNotBwIsPre x = true) (hy : mkNotBwIsPre y = true) :
    mkNotBwDist x y = 1 + 1 / ((x.1 : ℝ) + 1) := by
  simp [mkNotBwDist, hxy, hfst, hx, hy]

private lemma mkNotBwDist_of_post_eq {x y : MkNotBwIdx} (hxy : x ≠ y) (hfst : x.1 = y.1)
    (hx : mkNotBwIsPre x = false) (hy : mkNotBwIsPre y = false) :
    mkNotBwDist x y = 1 - 1 / ((x.1 : ℝ) + 2) := by
  simp [mkNotBwDist, hxy, hfst, hx, hy]

private lemma mkNotBwDist_of_post_ne {x y : MkNotBwIdx} (hfst : x.1 ≠ y.1)
    (hx : mkNotBwIsPre x = false) (hy : mkNotBwIsPre y = false) :
    mkNotBwDist x y = 3 := by
  have hxy : x ≠ y := fun h ↦ hfst (congrArg Prod.fst h)
  simp [mkNotBwDist, hxy, hfst, hx, hy]

private lemma mkNotBwDist_of_pre_ne {x y : MkNotBwIdx} (hfst : x.1 ≠ y.1)
    (hx : mkNotBwIsPre x = true) (hy : mkNotBwIsPre y = true) :
    mkNotBwDist x y = 5 := by
  have hxy : x ≠ y := fun h ↦ hfst (congrArg Prod.fst h)
  simp [mkNotBwDist, hxy, hfst, hx, hy]

private lemma mkNotBwDist_of_mixed {x y : MkNotBwIdx} (hmix : mkNotBwIsPre x ≠ mkNotBwIsPre y) :
    mkNotBwDist x y = 5 := by
  have hxy : x ≠ y := fun h ↦ hmix (congrArg mkNotBwIsPre h)
  simp only [mkNotBwDist, hxy, ↓reduceIte]
  split_ifs with h1 h2 h3
  · exact absurd (h1.2.1.trans h1.2.2.symm) hmix
  · exact absurd (h2.2.1.trans h2.2.2.symm) hmix
  · exact absurd (h3.1.trans h3.2.symm) hmix
  · rfl

private lemma mkNotBwDist_bounds {x y : MkNotBwIdx} (hxy : x ≠ y) :
    (1 / 2 : ℝ) ≤ mkNotBwDist x y ∧ mkNotBwDist x y ≤ 5 := by
  rcases eq_or_ne x.1 y.1 with hfst | hfst <;>
    cases hx : mkNotBwIsPre x <;> cases hy : mkNotBwIsPre y
  · rw [mkNotBwDist_of_post_eq hxy hfst hx hy]
    have : (0 : ℝ) < 1 / ((x.1 : ℝ) + 2) := by positivity
    have : 1 / ((x.1 : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact ⟨by linarith, by linarith⟩
  · rw [mkNotBwDist_of_mixed (by simp [hx, hy])]; norm_num
  · rw [mkNotBwDist_of_mixed (by simp [hx, hy])]; norm_num
  · rw [mkNotBwDist_of_pre_eq hxy hfst hx hy]
    have : (0 : ℝ) < 1 / ((x.1 : ℝ) + 1) := by positivity
    have : 1 / ((x.1 : ℝ) + 1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact ⟨by linarith, by linarith⟩
  · rw [mkNotBwDist_of_post_ne hfst hx hy]; norm_num
  · rw [mkNotBwDist_of_mixed (by simp [hx, hy])]; norm_num
  · rw [mkNotBwDist_of_mixed (by simp [hx, hy])]; norm_num
  · rw [mkNotBwDist_of_pre_ne hfst hx hy]; norm_num

private lemma mkNotBwDist_symm (x y : MkNotBwIdx) : mkNotBwDist x y = mkNotBwDist y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · rcases eq_or_ne x.1 y.1 with hfst | hfst <;>
      cases hx : mkNotBwIsPre x <;> cases hy : mkNotBwIsPre y
    · rw [mkNotBwDist_of_post_eq hxy hfst hx hy,
        mkNotBwDist_of_post_eq (Ne.symm hxy) hfst.symm hy hx, hfst]
    · rw [mkNotBwDist_of_mixed (by simp [hx, hy]), mkNotBwDist_of_mixed (by simp [hx, hy])]
    · rw [mkNotBwDist_of_mixed (by simp [hx, hy]), mkNotBwDist_of_mixed (by simp [hx, hy])]
    · rw [mkNotBwDist_of_pre_eq hxy hfst hx hy,
        mkNotBwDist_of_pre_eq (Ne.symm hxy) hfst.symm hy hx, hfst]
    · rw [mkNotBwDist_of_post_ne hfst hx hy, mkNotBwDist_of_post_ne (Ne.symm hfst) hy hx]
    · rw [mkNotBwDist_of_mixed (by simp [hx, hy]), mkNotBwDist_of_mixed (by simp [hx, hy])]
    · rw [mkNotBwDist_of_mixed (by simp [hx, hy]), mkNotBwDist_of_mixed (by simp [hx, hy])]
    · rw [mkNotBwDist_of_pre_ne hfst hx hy, mkNotBwDist_of_pre_ne (Ne.symm hfst) hy hx]

/-- `mkNotBwDist` is a genuine metric ($b$-metric with constant $s = 1$) on `MkNotBwIdx`. -/
theorem isBMetric_mkNotBwDist : BMetric.IsBMetric 1 mkNotBwDist := by
  refine ⟨le_rfl, fun x y ↦ ?_, fun x y ↦ ?_, mkNotBwDist_symm, fun x y z ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp [mkNotBwDist_self]
    · linarith [(mkNotBwDist_bounds hxy).1]
  · constructor
    · intro h; by_contra hxy; linarith [(mkNotBwDist_bounds hxy).1]
    · rintro rfl; exact mkNotBwDist_self _
  · by_cases hxy : x = y
    · subst hxy
      rw [mkNotBwDist_self]
      by_cases hxz : x = z
      · subst hxz; simp [mkNotBwDist_self]
      · linarith [(mkNotBwDist_bounds hxz).1, (mkNotBwDist_bounds (Ne.symm hxz)).1]
    by_cases hxz : x = z
    · subst hxz; simp [mkNotBwDist_self]
    by_cases hzy : z = y
    · subst hzy; simp [mkNotBwDist_self]
    have hxz_lo := (mkNotBwDist_bounds hxz).1
    have hzy_lo := (mkNotBwDist_bounds hzy).1
    rcases eq_or_ne x.1 y.1 with hfst | hfst <;>
      cases hx : mkNotBwIsPre x <;> cases hy : mkNotBwIsPre y
    · rw [mkNotBwDist_of_post_eq hxy hfst hx hy]
      have : (0 : ℝ) < 1 / ((x.1 : ℝ) + 2) := by positivity
      linarith
    · rw [mkNotBwDist_of_mixed (by simp [hx, hy])]
      cases hz : mkNotBwIsPre z
      · rw [mkNotBwDist_of_mixed (x := z) (y := y) (by simp [hz, hy])]; linarith
      · rw [mkNotBwDist_of_mixed (x := x) (y := z) (by simp [hx, hz])]; linarith
    · rw [mkNotBwDist_of_mixed (by simp [hx, hy])]
      cases hz : mkNotBwIsPre z
      · rw [mkNotBwDist_of_mixed (x := x) (y := z) (by simp [hx, hz])]; linarith
      · rw [mkNotBwDist_of_mixed (x := z) (y := y) (by simp [hz, hy])]; linarith
    · rw [mkNotBwDist_of_pre_eq hxy hfst hx hy]
      have hle1 : 1 / ((x.1 : ℝ) + 1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hxz_ge1 : 1 ≤ mkNotBwDist x z := by
        cases hz : mkNotBwIsPre z
        · rw [mkNotBwDist_of_mixed (x := x) (y := z) (by simp [hx, hz])]; norm_num
        · by_cases h1 : x.1 = z.1
          · rw [mkNotBwDist_of_pre_eq hxz h1 hx hz]
            have : (0 : ℝ) < 1 / ((x.1 : ℝ) + 1) := by positivity
            linarith
          · rw [mkNotBwDist_of_pre_ne h1 hx hz]; norm_num
      have hzy_ge1 : 1 ≤ mkNotBwDist z y := by
        cases hz : mkNotBwIsPre z
        · rw [mkNotBwDist_of_mixed (x := z) (y := y) (by simp [hz, hy])]; norm_num
        · by_cases h1 : z.1 = y.1
          · rw [mkNotBwDist_of_pre_eq hzy h1 hz hy]
            have : (0 : ℝ) < 1 / ((z.1 : ℝ) + 1) := by positivity
            linarith
          · rw [mkNotBwDist_of_pre_ne h1 hz hy]; norm_num
      linarith
    · rw [mkNotBwDist_of_post_ne hfst hx hy]
      cases hz : mkNotBwIsPre z
      · by_cases h1 : x.1 = z.1
        · have h2 : z.1 ≠ y.1 := fun h ↦ hfst (h1.trans h)
          rw [mkNotBwDist_of_post_ne h2 hz hy]; linarith
        · rw [mkNotBwDist_of_post_ne h1 hx hz]; linarith
      · rw [mkNotBwDist_of_mixed (x := x) (y := z) (by simp [hx, hz])]; linarith
    · rw [mkNotBwDist_of_mixed (by simp [hx, hy])]
      cases hz : mkNotBwIsPre z
      · rw [mkNotBwDist_of_mixed (x := z) (y := y) (by simp [hz, hy])]; linarith
      · rw [mkNotBwDist_of_mixed (x := x) (y := z) (by simp [hx, hz])]; linarith
    · rw [mkNotBwDist_of_mixed (by simp [hx, hy])]
      cases hz : mkNotBwIsPre z
      · rw [mkNotBwDist_of_mixed (x := x) (y := z) (by simp [hx, hz])]; linarith
      · rw [mkNotBwDist_of_mixed (x := z) (y := y) (by simp [hz, hy])]; linarith
    · rw [mkNotBwDist_of_pre_ne hfst hx hy]
      cases hz : mkNotBwIsPre z
      · rw [mkNotBwDist_of_mixed (x := x) (y := z) (by simp [hx, hz])]; linarith
      · by_cases h1 : x.1 = z.1
        · have h2 : z.1 ≠ y.1 := fun h ↦ hfst (h1.trans h)
          rw [mkNotBwDist_of_pre_eq hxz h1 hx hz, mkNotBwDist_of_pre_ne h2 hz hy]
          have : (0 : ℝ) < 1 / ((x.1 : ℝ) + 1) := by positivity
          linarith
        · rw [mkNotBwDist_of_pre_ne h1 hx hz]; linarith

private lemma mkNotBwIsPre_map (x : MkNotBwIdx) : mkNotBwIsPre (mkNotBwMap x) = false := by
  rcases x with ⟨m, i⟩
  fin_cases i <;> rfl

private lemma mkNotBwMap_of_isPre_false {x : MkNotBwIdx} (hx : mkNotBwIsPre x = false) :
    mkNotBwMap x = (0, 2) := by
  rcases x with ⟨m, i⟩
  fin_cases i <;> simp [mkNotBwIsPre] at hx ⊢

private lemma mkNotBwMap_pre_pair {m : ℕ} {i j : Fin 4} (hij : i ≠ j)
    (hi : mkNotBwIsPre (m, i) = true) (hj : mkNotBwIsPre (m, j) = true) :
    mkNotBwDist (mkNotBwMap (m, i)) (mkNotBwMap (m, j)) = 1 - 1 / ((m : ℝ) + 2) := by
  have hmap : mkNotBwMap (m, i) ≠ mkNotBwMap (m, j) ∧
      (mkNotBwMap (m, i)).1 = (mkNotBwMap (m, j)).1 := by
    fin_cases i <;> fin_cases j <;> simp [mkNotBwIsPre] at hi hj hij ⊢
  rw [mkNotBwDist_of_post_eq hmap.1 hmap.2 (mkNotBwIsPre_map _) (mkNotBwIsPre_map _)]
  have hfst : (mkNotBwMap (m, i)).1 = m := by
    fin_cases i <;> simp [mkNotBwIsPre] at hi ⊢
  rw [hfst]

private lemma mkNotBwMap_cases (x y : MkNotBwIdx) :
    (mkNotBwDist x y < 1 ∧ mkNotBwDist (mkNotBwMap x) (mkNotBwMap y) = 0) ∨
    (1 < mkNotBwDist x y ∧ mkNotBwDist x y ≤ 2 ∧ mkNotBwDist (mkNotBwMap x) (mkNotBwMap y) < 1) ∨
    (mkNotBwDist x y = 3 ∧ mkNotBwDist (mkNotBwMap x) (mkNotBwMap y) = 0) ∨
    (mkNotBwDist x y = 5 ∧ mkNotBwDist (mkNotBwMap x) (mkNotBwMap y) ≤ 3) := by
  by_cases hxy : x = y
  · subst hxy; exact Or.inl ⟨by simp [mkNotBwDist_self], by simp [mkNotBwDist_self]⟩
  rcases eq_or_ne x.1 y.1 with hfst | hfst <;>
    cases hx : mkNotBwIsPre x <;> cases hy : mkNotBwIsPre y
  · refine Or.inl ⟨?_, ?_⟩
    · rw [mkNotBwDist_of_post_eq hxy hfst hx hy]
      have : (0 : ℝ) < 1 / ((x.1 : ℝ) + 2) := by positivity
      linarith
    · rw [mkNotBwMap_of_isPre_false hx, mkNotBwMap_of_isPre_false hy, mkNotBwDist_self]
  · refine Or.inr (Or.inr (Or.inr ⟨mkNotBwDist_of_mixed (by simp [hx, hy]), ?_⟩))
    by_cases hmap : mkNotBwMap x = mkNotBwMap y
    · rw [hmap, mkNotBwDist_self]; norm_num
    · rcases eq_or_ne (mkNotBwMap x).1 (mkNotBwMap y).1 with hm1 | hm1
      · rw [mkNotBwDist_of_post_eq hmap hm1 (mkNotBwIsPre_map x) (mkNotBwIsPre_map y)]
        have : (0 : ℝ) < 1 / (((mkNotBwMap x).1 : ℝ) + 2) := by positivity
        linarith
      · rw [mkNotBwDist_of_post_ne hm1 (mkNotBwIsPre_map x) (mkNotBwIsPre_map y)]
  · refine Or.inr (Or.inr (Or.inr ⟨mkNotBwDist_of_mixed (by simp [hx, hy]), ?_⟩))
    by_cases hmap : mkNotBwMap x = mkNotBwMap y
    · rw [hmap, mkNotBwDist_self]; norm_num
    · rcases eq_or_ne (mkNotBwMap x).1 (mkNotBwMap y).1 with hm1 | hm1
      · rw [mkNotBwDist_of_post_eq hmap hm1 (mkNotBwIsPre_map x) (mkNotBwIsPre_map y)]
        have : (0 : ℝ) < 1 / (((mkNotBwMap x).1 : ℝ) + 2) := by positivity
        linarith
      · rw [mkNotBwDist_of_post_ne hm1 (mkNotBwIsPre_map x) (mkNotBwIsPre_map y)]
  · rcases x with ⟨m, i⟩
    rcases y with ⟨m', j⟩
    dsimp at hfst; subst hfst
    have hij : i ≠ j := fun h ↦ hxy (congrArg (Prod.mk m) h)
    have hpos1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hpos2 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
    · rw [mkNotBwDist_of_pre_eq hxy rfl hx hy]; dsimp; linarith
    · rw [mkNotBwDist_of_pre_eq hxy rfl hx hy]; dsimp; linarith
    · rw [mkNotBwMap_pre_pair hij hx hy]; linarith
  · refine Or.inr (Or.inr (Or.inl ⟨mkNotBwDist_of_post_ne hfst hx hy, ?_⟩))
    rw [mkNotBwMap_of_isPre_false hx, mkNotBwMap_of_isPre_false hy, mkNotBwDist_self]
  · refine Or.inr (Or.inr (Or.inr ⟨mkNotBwDist_of_mixed (by simp [hx, hy]), ?_⟩))
    by_cases hmap : mkNotBwMap x = mkNotBwMap y
    · rw [hmap, mkNotBwDist_self]; norm_num
    · rcases eq_or_ne (mkNotBwMap x).1 (mkNotBwMap y).1 with hm1 | hm1
      · rw [mkNotBwDist_of_post_eq hmap hm1 (mkNotBwIsPre_map x) (mkNotBwIsPre_map y)]
        have : (0 : ℝ) < 1 / (((mkNotBwMap x).1 : ℝ) + 2) := by positivity
        linarith
      · rw [mkNotBwDist_of_post_ne hm1 (mkNotBwIsPre_map x) (mkNotBwIsPre_map y)]
  · refine Or.inr (Or.inr (Or.inr ⟨mkNotBwDist_of_mixed (by simp [hx, hy]), ?_⟩))
    by_cases hmap : mkNotBwMap x = mkNotBwMap y
    · rw [hmap, mkNotBwDist_self]; norm_num
    · rcases eq_or_ne (mkNotBwMap x).1 (mkNotBwMap y).1 with hm1 | hm1
      · rw [mkNotBwDist_of_post_eq hmap hm1 (mkNotBwIsPre_map x) (mkNotBwIsPre_map y)]
        have : (0 : ℝ) < 1 / (((mkNotBwMap x).1 : ℝ) + 2) := by positivity
        linarith
      · rw [mkNotBwDist_of_post_ne hm1 (mkNotBwIsPre_map x) (mkNotBwIsPre_map y)]
  · refine Or.inr (Or.inr (Or.inr ⟨mkNotBwDist_of_pre_ne hfst hx hy, ?_⟩))
    by_cases hmap : mkNotBwMap x = mkNotBwMap y
    · rw [hmap, mkNotBwDist_self]; norm_num
    · rcases eq_or_ne (mkNotBwMap x).1 (mkNotBwMap y).1 with hm1 | hm1
      · rw [mkNotBwDist_of_post_eq hmap hm1 (mkNotBwIsPre_map x) (mkNotBwIsPre_map y)]
        have : (0 : ℝ) < 1 / (((mkNotBwMap x).1 : ℝ) + 2) := by positivity
        linarith
      · rw [mkNotBwDist_of_post_ne hm1 (mkNotBwIsPre_map x) (mkNotBwIsPre_map y)]

/-- `mkNotBwMap` is a Meir–Keeler contraction with respect to `mkNotBwDist`. -/
theorem isMeirKeelerContractionB_mkNotBwMap :
    IsMeirKeelerContractionB mkNotBwDist mkNotBwMap := by
  intro ε hε
  by_cases hε1 : ε < 1
  · refine ⟨1 - ε, by linarith, fun x y _ h2 ↦ ?_⟩
    rcases mkNotBwMap_cases x y with ⟨_, h0⟩ | ⟨hgt, _, _⟩ | ⟨h3, _⟩ | ⟨h5, _⟩ <;> linarith
  · push Not at hε1
    by_cases hε3 : ε ≤ 3
    · refine ⟨1, zero_lt_one, fun x y h1 h2 ↦ ?_⟩
      rcases mkNotBwMap_cases x y with ⟨hlt, _⟩ | ⟨_, _, hlt'⟩ | ⟨_, h0⟩ | ⟨h5, _⟩ <;> linarith
    · push Not at hε3
      refine ⟨1, zero_lt_one, fun x y h1 _ ↦ ?_⟩
      rcases mkNotBwMap_cases x y with ⟨hlt, _⟩ | ⟨_, hle, _⟩ | ⟨h3, _⟩ | ⟨_, hle'⟩ <;> linarith

/-- `mkNotBwMap` fails to be a Boyd–Wong contraction because any upper bound $\phi$ must satisfy
$\phi(1 + \frac{1}{m+1}) \ge 1 - \frac{1}{m+2} \to 1$, contradicting right upper semicontinuity
and $\phi(1) < 1$. -/
theorem not_isBoydWongContraction_mkNotBwMap :
    ¬ IsBoydWongContraction mkNotBwDist mkNotBwMap := by
  intro hBW
  rcases hBW with ⟨φ, _, hφ, h_le⟩
  let c : ℝ := (1 + φ 1) / 2
  have hφ1_lt_c : φ 1 < c := by dsimp [c]; linarith [hφ.lt zero_lt_one]
  have hc_lt_one : c < 1 := by dsimp [c]; linarith [hφ.lt zero_lt_one]
  have hev : ∀ᶠ t in 𝓝[Ici 1] 1, φ t < c :=
    (hφ.upperSemicontinuousWithinAt zero_lt_one) c hφ1_lt_c
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδ_lt⟩
  rcases exists_nat_one_div_lt hδ with ⟨m₀, hm₀⟩
  have h_bound : ∀ k : ℕ, 1 - 1 / (((m₀ + k : ℕ) : ℝ) + 2) ≤ c := by
    intro k
    let m : ℕ := m₀ + k
    have hm_ge : (m₀ : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : m₀ ≤ m := Nat.le_add_right m₀ k
      exact_mod_cast Nat.add_le_add_right this 1
    have hdiv_lt : 1 / ((m : ℝ) + 1) < δ :=
      (one_div_le_one_div_of_le (by positivity) hm_ge).trans_lt hm₀
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hmem : 1 + 1 / ((m : ℝ) + 1) ∈ Ici (1 : ℝ) := mem_Ici.mpr (by linarith)
    have hdist : dist (1 + 1 / ((m : ℝ) + 1)) 1 < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have hφ_le : φ (1 + 1 / ((m : ℝ) + 1)) ≤ c := (hδ_lt hdist hmem).le
    calc
      1 - 1 / ((m : ℝ) + 2) = mkNotBwDist (mkNotBwMap (m, 0)) (mkNotBwMap (m, 1)) := by simp
      _ ≤ φ (mkNotBwDist (m, 0) (m, 1)) := h_le (m, 0) (m, 1)
      _ = φ (1 + 1 / ((m : ℝ) + 1)) := by simp
      _ ≤ c := hφ_le
  have htend : Tendsto (fun k : ℕ ↦ 1 - 1 / (((m₀ + k : ℕ) : ℝ) + 2)) atTop (nhds 1) := by
    have h_shift : Tendsto (fun k : ℕ ↦ ((m₀ + k : ℕ) : ℝ) + 2) atTop atTop := by
      have h1 : (fun k : ℕ ↦ ((m₀ + k : ℕ) : ℝ) + 2) = fun k : ℕ ↦ (k : ℝ) + ((m₀ : ℝ) + 2) := by
        ext k; push_cast; ring
      rw [h1]
      exact tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h_shift)
  linarith [le_of_tendsto' htend h_bound]

/-- Concrete separation witness showing $\mathrm{BW} \subsetneq \mathrm{MK}$ (Figure 1) on a
genuine metric space ($s = 1$). -/
theorem exists_meirKeeler_not_boydWong :
    ∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      BMetric.IsBMetric 1 d ∧ IsMeirKeelerContractionB d T ∧ ¬ IsBoydWongContraction d T :=
  ⟨MkNotBwIdx, mkNotBwDist, mkNotBwMap, isBMetric_mkNotBwDist,
    isMeirKeelerContractionB_mkNotBwMap, not_isBoydWongContraction_mkNotBwMap⟩

end MeirKeelerNotBoydWong

end Papers.arxiv_2506_09074
