module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Vojtěch Kaluža, "Extending Bilipschitz Mappings between Separated Nets",
arXiv:2507.22007 (Annales Fennici Mathematici 51(1), 2026, 237-260,
DOI: 10.54330/afm.181562), https://arxiv.org/abs/2507.22007. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2507_22007.Defs
public import Papers.arxiv_2507_22007.Gluing
public import Papers.arxiv_2507_22007.Spin

import Mathlib.Topology.Order.IntermediateValue

/-!
# Simultaneous Bilipschitz Point-Pair Switching

This module formalizes the simultaneous switching theorem for pairwise disjoint segment tubes in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 2`), gluing the single-tube swaps from `Spin.lean` via the simple
gluing principle from `Gluing.lean`.

## Main declarations

- `Papers.arxiv_2507_22007.simultaneous_switching`: given `2 ≤ d`, a subset `X ⊆ ℝ^d`,
  target points `y x`, and radii `r x > 0` whose open segment-tubes `Metric.thickening (r x)
  (segment ℝ x (y x))` are pairwise disjoint, with `r x / dist (y x) x ≤ 1 / 2` and bounded
  ratios `dist (y x) x / r x` on active points `y x ≠ x`, there exists a bijective bi-Lipschitz
  self-map `Γ` of `ℝ^d` swapping every `x` and `y x`, fixing the complement of the active tubes,
  and having bi-Lipschitz constant at most `max 1 (sSup {4 * dist (y x) x ^ 2 / r x ^ 2 | ...})`.
- `Papers.arxiv_2507_22007.simultaneous_switching_of_le`: specialization of
  `simultaneous_switching` with a concrete upper bound `M ≥ 1` on `4 * dist (y x) x ^ 2 / r x ^ 2`
  over active points.
- `Papers.arxiv_2507_22007.simultaneous_switching_d_one_counterexample`: counterexample at
  dimension `d = 1` showing that `2 ≤ d` cannot be omitted.

## Source correspondence

- `ddim_p.tex` (`arXiv:2507.22007`):
  `\label{thm:simultaneous_switching}` (`simultaneous_switching`,
  `simultaneous_switching_of_le`, `simultaneous_switching_d_one_counterexample`).

## Formalization Notes

In `ddim_p.tex`, the literal
statement omits the dimension assumption `d ≥ 2` (stating only `X ⊆ ℝ^d`). Its proof relies on
`\label{lemma:tube_spin}` (`exists_tube_spin`), which requires `d ≥ 2`. At `d = 1`, a continuous
injective self-map of `ℝ` cannot swap two distinct points `x` and `y_x` while fixing the
complement of `B([x, y_x], r_x)` by the intermediate value theorem, as formalized in
`simultaneous_switching_d_one_counterexample`. Adding the hypothesis `2 ≤ d` repairs the statement
and yields `simultaneous_switching`.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2507_22007

section SimultaneousSwitching

private lemma bddAbove_sq_ratio_of_bddAbove_ratio {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r : EuclideanSpace ℝ (Fin d) → ℝ}
    (hr_pos : ∀ x ∈ X, 0 < r x)
    (hsup_bdd : BddAbove {dist (y x) x / r x | (x ∈ X) (_ : y x ≠ x)}) :
    BddAbove {4 * dist (y x) x ^ 2 / r x ^ 2 | (x ∈ X) (_ : y x ≠ x)} := by
  obtain ⟨B, hB⟩ := hsup_bdd
  refine ⟨4 * (max B 0) ^ 2, ?_⟩
  rintro _ ⟨x, hx, hy, rfl⟩
  have hnonneg : 0 ≤ dist (y x) x / r x := div_nonneg dist_nonneg (hr_pos x hx).le
  have hle : dist (y x) x / r x ≤ max B 0 :=
    (hB ⟨x, hx, hy, rfl⟩).trans (le_max_left B 0)
  have hsq : (dist (y x) x / r x) ^ 2 ≤ (max B 0) ^ 2 :=
    pow_le_pow_left₀ hnonneg hle 2
  have hrew : 4 * dist (y x) x ^ 2 / r x ^ 2 = 4 * (dist (y x) x / r x) ^ 2 := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- Simultaneous switching theorem in `EuclideanSpace ℝ (Fin d)` for `2 ≤ d`: given `X`, target
points `y x`, and positive radii `r x` with pairwise disjoint open segment-tubes
`Metric.thickening (r x) (segment ℝ x (y x))`, `r x / dist (y x) x ≤ 1 / 2` on active pairs
`y x ≠ x`, and bounded ratios `dist (y x) x / r x`, there exists a bijective `(C, C)`-bi-Lipschitz
self-map `Γ` of `EuclideanSpace ℝ (Fin d)` with `C = Real.toNNReal (max 1 (sSup {4 * dist (y x) x
^ 2 / r x ^ 2 | ...}))` that swaps `x` and `y x` for every `x ∈ X` and fixes every point outside
the union of the active segment-tubes. -/
theorem simultaneous_switching {d : ℕ} (hd : 2 ≤ d)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (hr_pos : ∀ x ∈ X, 0 < r x)
    (hdisj : X.Pairwise fun x x' ↦
      Disjoint (Metric.thickening (r x) (segment ℝ x (y x)))
        (Metric.thickening (r x') (segment ℝ x' (y x'))))
    (hr_half : ∀ x ∈ X, y x ≠ x → r x / dist (y x) x ≤ 1 / 2)
    (hsup_bdd : BddAbove {dist (y x) x / r x | (x ∈ X) (_ : y x ≠ x)}) :
    ∃ Γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (let C : ℝ≥0 := Real.toNNReal
          (max 1 (sSup {4 * dist (y x) x ^ 2 / r x ^ 2 | (x ∈ X) (_ : y x ≠ x)}))
       BiLipschitzWith C C Γ ∧
         Function.Bijective Γ ∧
         (∀ x ∈ X, Γ x = y x ∧ Γ (y x) = x) ∧
         (∀ p, p ∉ (⋃ x ∈ X, ⋃ (_ : y x ≠ x),
             Metric.thickening (r x) (segment ℝ x (y x))) → Γ p = p)) := by
  let S : Set ℝ := {4 * dist (y x) x ^ 2 / r x ^ 2 | (x ∈ X) (_ : y x ≠ x)}
  have hS_bdd : BddAbove S := bddAbove_sq_ratio_of_bddAbove_ratio hr_pos hsup_bdd
  let C : ℝ≥0 := Real.toNNReal (max 1 (sSup S))
  have h1_le_max : (1 : ℝ) ≤ max 1 (sSup S) := le_max_left 1 (sSup S)
  have h0_le_max : (0 : ℝ) ≤ max 1 (sSup S) := by linarith
  have hC_coe : (C : ℝ) = max 1 (sSup S) := Real.coe_toNNReal _ h0_le_max
  have h1_le_C : (1 : ℝ≥0) ≤ C := by
    rw [← NNReal.coe_le_coe, hC_coe]
    exact h1_le_max
  let I : Type _ := {x : X // y (x : EuclideanSpace ℝ (Fin d)) ≠ x}
  let U : I → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ Metric.thickening (r i.1.1) (segment ℝ i.1.1 (y i.1.1))
  have hU_open : ∀ i : I, IsOpen (U i) := fun _ ↦ Metric.isOpen_thickening
  have hU_disj : Pairwise fun i j : I ↦ Disjoint (U i) (U j) := by
    intro i j hij
    exact hdisj i.1.2 j.1.2 fun h ↦ hij (Subtype.ext (Subtype.ext h))
  have hle_C : ∀ i : I, Real.toNNReal (4 * dist (y i.1.1) i.1.1 ^ 2 / r i.1.1 ^ 2) ≤ C := by
    intro i
    refine Real.toNNReal_le_iff_le_coe.mpr ?_
    rw [hC_coe]
    have hmem : 4 * dist (y i.1.1) i.1.1 ^ 2 / r i.1.1 ^ 2 ∈ S := ⟨i.1.1, i.1.2, i.2, rfl⟩
    exact (le_csSup hS_bdd hmem).trans (le_max_right 1 (sSup S))
  have hτ_ex : ∀ i : I,
      ∃ τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        BiLipschitzWith C C τ ∧
        Function.Bijective τ ∧
        (∀ z, z ∉ U i → τ z = z) ∧
        τ (y i.1.1) = i.1.1 ∧ τ i.1.1 = y i.1.1 := by
    intro i
    have hr0 : 0 < r i.1.1 := hr_pos i.1.1 i.1.2
    have hdyx : 0 < dist (y i.1.1) i.1.1 := dist_pos.mpr i.2
    have hr_le : r i.1.1 ≤ dist (y i.1.1) i.1.1 / 2 := by
      have hhalf := hr_half i.1.1 i.1.2 i.2
      rw [div_le_iff₀ hdyx] at hhalf
      linarith
    obtain ⟨τ, hbi, hbij, hout, hyx, hxy⟩ := exists_tube_spin hd i.1.1 (y i.1.1) hr0 hr_le
    exact ⟨τ, hbi.mono (hle_C i) (hle_C i), hbij, hout, hyx, hxy⟩
  choose τ hτ_bi hτ_bij hτ_out hτ_y hτ_x using hτ_ex
  classical
  let Γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ if h : ∃ i : I, p ∈ U i then τ h.choose p else p
  have hΓ_mem : ∀ {i : I} {p : EuclideanSpace ℝ (Fin d)}, p ∈ U i → Γ p = τ i p := by
    intro i p hp
    have hex : ∃ j : I, p ∈ U j := ⟨i, hp⟩
    simp only [Γ, hex, ↓reduceDIte]
    have hchoose : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hU_disj hne) hex.choose_spec hp
    rw [hchoose]
  have hΓ_notMem : ∀ {p : EuclideanSpace ℝ (Fin d)}, p ∉ (⋃ i : I, U i) → Γ p = p := by
    intro p hp
    have hnex : ¬ ∃ i : I, p ∈ U i := by simpa [Set.mem_iUnion] using hp
    simp only [Γ, hnex, ↓reduceDIte]
  have hΓ_eqOn_cl : ∀ i : I, (closure (U i)).EqOn (τ i) Γ := by
    intro i p hp
    by_cases hpU : p ∈ U i
    · exact (hΓ_mem hpU).symm
    · have hp_not : p ∉ (⋃ j : I, U j) := by
        rw [Set.mem_iUnion]
        rintro ⟨j, hj⟩
        by_cases hij : i = j
        · subst hij
          exact hpU hj
        · exact Set.disjoint_left.mp ((hU_disj hij).closure_left (hU_open j)) hp hj
      rw [hΓ_notMem hp_not, hτ_out i p hpU]
  have hτ_img_U : ∀ i : I, τ i '' U i = U i := by
    intro i
    ext w
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩
      by_contra hnot
      have hfix : τ i (τ i z) = τ i z := hτ_out i (τ i z) hnot
      have heq : τ i z = z := (hτ_bij i).injective hfix
      rw [heq] at hnot
      exact hnot hz
    · obtain ⟨z, rfl⟩ := (hτ_bij i).surjective w
      refine ⟨z, ?_, rfl⟩
      by_contra hnot
      rw [hτ_out i z hnot] at hw
      exact hnot hw
  have hτ_img_cl : ∀ i : I, τ i '' closure (U i) = closure (U i) := by
    intro i
    let e := biLipschitzWith_toHomeomorphEuclidean (hτ_bi i)
    have he_eq : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = τ i :=
      funext fun z ↦ biLipschitzWith_toHomeomorphEuclidean_apply (hτ_bi i) z
    have he_cl : e '' closure (U i) = closure (e '' U i) := e.image_closure (U i)
    rw [he_eq] at he_cl
    rw [he_cl, hτ_img_U i]
  have hΓ_img_cl : ∀ i : I, Γ '' closure (U i) = closure (U i) := fun i ↦ by
    rw [← (hΓ_eqOn_cl i).image_eq, hτ_img_cl i]
  have hcompl_eq : (⋃ i : I, U i)ᶜ.EqOn id Γ := fun _ hp ↦ (hΓ_notMem hp).symm
  have hcompl_bi : BiLipschitzOnWith C C Γ (⋃ i : I, U i)ᶜ :=
    (BiLipschitzOnWith.id.mono_consts h1_le_C h1_le_C).congr hcompl_eq
  have hcompl_img : Γ '' (⋃ i : I, U i)ᶜ = (⋃ i : I, U i)ᶜ := by
    rw [← hcompl_eq.image_eq, Set.image_id]
  have hpiece_bi : ∀ i : I, BiLipschitzOnWith C C Γ (closure (U i)) :=
    fun i ↦ (hτ_bi i).biLipschitzOnWith.congr (hΓ_eqOn_cl i)
  have hΓ_bi : BiLipschitzWith C C Γ :=
    simple_gluing hU_open hU_disj hcompl_bi hcompl_img hpiece_bi hΓ_img_cl
  refine ⟨Γ, hΓ_bi, ⟨hΓ_bi.injective, biLipschitzWith_surjective_euclidean hΓ_bi⟩, ?_, ?_⟩
  · intro x hx
    by_cases hy : y x = x
    · have hx_not : x ∉ (⋃ i : I, U i) := by
        rw [Set.mem_iUnion]
        rintro ⟨i, hi⟩
        have hx_in : x ∈ Metric.thickening (r x) (segment ℝ x (y x)) :=
          left_mem_thickening_segment (hr_pos x hx)
        have hne : x ≠ i.1.1 := by
          intro heq
          apply i.2
          rw [← heq]
          exact hy
        exact Set.disjoint_left.mp (hdisj hx i.1.2 hne) hx_in hi
      have hΓx : Γ x = x := hΓ_notMem hx_not
      rw [hy]
      exact ⟨hΓx, hΓx⟩
    · let i : I := ⟨⟨x, hx⟩, hy⟩
      have hxU : x ∈ U i := left_mem_thickening_segment (hr_pos x hx)
      have hyU : y x ∈ U i := right_mem_thickening_segment (hr_pos x hx)
      rw [hΓ_mem hxU, hΓ_mem hyU]
      exact ⟨hτ_x i, hτ_y i⟩
  · intro p hp
    apply hΓ_notMem
    intro hpU
    apply hp
    rcases Set.mem_iUnion.mp hpU with ⟨i, hi⟩
    exact Set.mem_iUnion₂.mpr ⟨i.1.1, i.1.2, Set.mem_iUnion.mpr ⟨i.2, hi⟩⟩

/-- Specialization of `simultaneous_switching` with a concrete upper bound `M ≥ 1` on
`4 * dist (y x) x ^ 2 / r x ^ 2` across all active points `x ∈ X` with `y x ≠ x`, yielding a
bijective `(Real.toNNReal M, Real.toNNReal M)`-bi-Lipschitz map `Γ`. -/
theorem simultaneous_switching_of_le {d : ℕ} (hd : 2 ≤ d)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (hr_pos : ∀ x ∈ X, 0 < r x)
    (hdisj : X.Pairwise fun x x' ↦
      Disjoint (Metric.thickening (r x) (segment ℝ x (y x)))
        (Metric.thickening (r x') (segment ℝ x' (y x'))))
    (hr_half : ∀ x ∈ X, y x ≠ x → r x / dist (y x) x ≤ 1 / 2)
    {M : ℝ} (hM : 1 ≤ M)
    (hr_le : ∀ x ∈ X, y x ≠ x → 4 * dist (y x) x ^ 2 / r x ^ 2 ≤ M) :
    ∃ Γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith (Real.toNNReal M) (Real.toNNReal M) Γ ∧
        Function.Bijective Γ ∧
        (∀ x ∈ X, Γ x = y x ∧ Γ (y x) = x) ∧
        (∀ p, p ∉ (⋃ x ∈ X, ⋃ (_ : y x ≠ x),
            Metric.thickening (r x) (segment ℝ x (y x))) → Γ p = p) := by
  have hsup_bdd : BddAbove {dist (y x) x / r x | (x ∈ X) (_ : y x ≠ x)} := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, hy, rfl⟩
    set t : ℝ := dist (y x) x / r x
    have ht0 : 0 ≤ t := div_nonneg dist_nonneg (hr_pos x hx).le
    have h4 : 4 * t ^ 2 ≤ M := by
      have hrew : 4 * t ^ 2 = 4 * dist (y x) x ^ 2 / r x ^ 2 := by
        dsimp [t]
        ring
      rw [hrew]
      exact hr_le x hx hy
    by_cases ht1 : t ≤ 1
    · exact ht1.trans hM
    · have hle : t ≤ 4 * t ^ 2 := by nlinarith
      exact hle.trans h4
  obtain ⟨Γ, hΓ_bi, hΓ_bij, hΓ_swap, hΓ_out⟩ :=
    simultaneous_switching hd X y r hr_pos hdisj hr_half hsup_bdd
  have hsSup_le :
      max 1 (sSup {4 * dist (y x) x ^ 2 / r x ^ 2 | (x ∈ X) (_ : y x ≠ x)}) ≤ M := by
    refine max_le hM ?_
    by_cases hne : {4 * dist (y x) x ^ 2 / r x ^ 2 | (x ∈ X) (_ : y x ≠ x)}.Nonempty
    · exact csSup_le hne fun _ ⟨x, hx, hy, hxeq⟩ ↦ hxeq ▸ hr_le x hx hy
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      linarith
  have hC_le :
      Real.toNNReal (max 1 (sSup {4 * dist (y x) x ^ 2 / r x ^ 2 | (x ∈ X) (_ : y x ≠ x)})) ≤
        Real.toNNReal M :=
    Real.toNNReal_le_toNNReal hsSup_le
  exact ⟨Γ, hΓ_bi.mono hC_le hC_le, hΓ_bij, hΓ_swap, hΓ_out⟩

/-- Counterexample at dimension `d = 1` showing that the dimension assumption `2 ≤ d` in
`simultaneous_switching` cannot be omitted: for `X = {0}`, `y _ = EuclideanSpace.single 0 2`, and
`r _ = 1`, every remaining hypothesis of `simultaneous_switching` holds, yet no continuous
injective map (and in particular no bi-Lipschitz map) on `EuclideanSpace ℝ (Fin 1)` swaps `0` and
`EuclideanSpace.single 0 2` while fixing the complement of `Metric.thickening 1 (segment ℝ 0
(EuclideanSpace.single 0 2))`. -/
theorem simultaneous_switching_d_one_counterexample :
    (let X : Set (EuclideanSpace ℝ (Fin 1)) := {0}
     let y : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
       fun _ ↦ EuclideanSpace.single 0 2
     let r : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
     (∀ x ∈ X, 0 < r x) ∧
       (X.Pairwise fun x x' ↦
         Disjoint (Metric.thickening (r x) (segment ℝ x (y x)))
           (Metric.thickening (r x') (segment ℝ x' (y x')))) ∧
       (∀ x ∈ X, y x ≠ x → r x / dist (y x) x ≤ 1 / 2) ∧
       BddAbove {dist (y x) x / r x | (x ∈ X) (_ : y x ≠ x)} ∧
       (∀ Γ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
         Continuous Γ → Function.Injective Γ →
         (∀ x ∈ X, Γ x = y x ∧ Γ (y x) = x) →
         (∀ p, p ∉ (⋃ x ∈ X, ⋃ (_ : y x ≠ x),
             Metric.thickening (r x) (segment ℝ x (y x))) → Γ p = p) → False) ∧
       (∀ (K₁ K₂ : ℝ≥0) (Γ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
         BiLipschitzWith K₁ K₂ Γ →
         (∀ x ∈ X, Γ x = y x ∧ Γ (y x) = x) →
         (∀ p, p ∉ (⋃ x ∈ X, ⋃ (_ : y x ≠ x),
             Metric.thickening (r x) (segment ℝ x (y x))) → Γ p = p) → False)) := by
  dsimp only
  have hnot_cont :
      ∀ Γ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        Continuous Γ → Function.Injective Γ →
        (∀ x ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))),
          Γ x = EuclideanSpace.single 0 2 ∧ Γ (EuclideanSpace.single 0 2) = x) →
        (∀ p, p ∉ (⋃ x ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))),
            ⋃ (_ : EuclideanSpace.single 0 2 ≠ x),
              Metric.thickening (1 : ℝ) (segment ℝ x (EuclideanSpace.single 0 2))) →
          Γ p = p) →
        False := by
    intro Γ hΓ_cont hΓ_inj hΓ_swap hΓ_out
    let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 t
    have he_smul : ∀ t : ℝ, e t = t • e 1 := by
      intro t
      ext i
      rw [Fin.eq_zero i]
      simp [e]
    have he_cont : Continuous e := by
      have h : e = fun t : ℝ ↦ t • e 1 := funext he_smul
      rw [h]
      exact continuous_id.smul continuous_const
    have hcoord_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    let f : ℝ → ℝ := fun t ↦ (Γ (e t)) 0
    have hf_cont : Continuous f := hcoord_cont.comp (hΓ_cont.comp he_cont)
    have he0 : e 0 = 0 := by
      ext i
      rw [Fin.eq_zero i]
      simp [e]
    have he2 : e 2 = EuclideanSpace.single 0 2 := rfl
    have hf0 : f 0 = 2 := by
      dsimp [f]
      rw [he0, (hΓ_swap 0 (Set.mem_singleton 0)).1]
      simp
    have hΓe2 : Γ (e 2) = 0 := by
      rw [he2]
      exact (hΓ_swap 0 (Set.mem_singleton 0)).2
    have hm1_not : e (-1) ∉ (⋃ x ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))),
        ⋃ (_ : EuclideanSpace.single 0 2 ≠ x),
          Metric.thickening (1 : ℝ) (segment ℝ x (EuclideanSpace.single 0 2))) := by
      intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨x, hx, hmem'⟩ := hmem
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [Set.mem_iUnion] at hmem'
      obtain ⟨_, hthick⟩ := hmem'
      rw [mem_thickening_segment_iff] at hthick
      obtain ⟨t, ht, hdist⟩ := hthick
      let v : EuclideanSpace ℝ (Fin 1) := (1 - t) • (0 : EuclideanSpace ℝ (Fin 1)) + t • e 2
      have hcoord_le : |(e (-1)) 0 - v 0| ≤ dist (e (-1)) v := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (e (-1) - v) 0
      have hcoord_eq : |(e (-1)) 0 - v 0| = 1 + 2 * t := by
        have h1 : (e (-1)) 0 = -1 := by simp [e]
        have h2 : v 0 = 2 * t := by
          simp [v, e]
          ring
        rw [h1, h2, abs_of_nonpos (by linarith [ht.1])]
        ring
      change dist (e (-1)) v < 1 at hdist
      linarith [hcoord_le, hcoord_eq, hdist, ht.1]
    have hfm1 : f (-1) = -1 := by
      dsimp [f]
      rw [hΓ_out (e (-1)) hm1_not]
      simp [e]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f (-1)) (f 0) := by
      rw [hfm1, hf0]
      norm_num
    obtain ⟨c, hc, hfc⟩ :=
      intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hf_cont.continuousOn h0_mem
    have hΓec : Γ (e c) = 0 := by
      ext i
      rw [Fin.eq_zero i]
      exact hfc
    have hec : e c = e 2 := hΓ_inj (hΓec.trans hΓe2.symm)
    have hc_eq : c = 2 := by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) hec
      simpa [e] using h0
    linarith [hc.2]
  refine ⟨fun _ _ ↦ one_pos, Set.pairwise_singleton _ _, ?_, ?_, hnot_cont, ?_⟩
  · intro x hx _
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hdist : dist (EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) 0 = 2 := by
      rw [dist_zero_right]
      simp
    norm_num [hdist]
  · refine ⟨2, ?_⟩
    rintro _ ⟨x, hx, _, rfl⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hdist : dist (EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) 0 = 2 := by
      rw [dist_zero_right]
      simp
    rw [hdist]
    norm_num
  · intro K₁ K₂ Γ hΓ_bi hΓ_swap hΓ_out
    exact hnot_cont Γ hΓ_bi.continuous hΓ_bi.injective hΓ_swap hΓ_out

end SimultaneousSwitching

end Papers.arxiv_2507_22007
