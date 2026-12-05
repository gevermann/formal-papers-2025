module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobus Conradi, Ivor van der Hoog, Thijs
   van der Horst, Tim Ophelders, "Computing the Fréchet Distance When Just One Curve is
   $c$-Packed: A Simple Almost-Tight Algorithm", arXiv:2508.10537,
   https://arxiv.org/abs/2508.10537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10537.CurveGeometry
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Fréchet Distance Metric Properties and Reparametrisation Combinators

This module proves the pseudometric properties of `frechetDist` and builds reparametrisation
combinators needed for Alt–Godau reachability and the curve-simplification bounds:

- Composition (`Reparam.comp`), single-segment monotone extension (`IsReachable.extend_linear`,
  `IsReachable.extend_cell`), and diagonal alignment of two reparametrisations (`Reparam.join`).
- Nonnegativity (`frechetDist_nonneg`), reflexivity (`frechetDist_self`), symmetry
  (`frechetDist_symm`), and triangle inequality (`frechetDist_triangle`).
- Characterization of `frechetDist` when one curve has a single vertex.
-/

public section

namespace Papers.arxiv_2508_10537

open scoped BigOperators

/-! ### Reparametrisation Combinators -/

namespace Reparam

/-- Composition of a reparametrisation `f : Reparam L` with a reparametrisation `α : Reparam 1`
of `[0, 1]`. -/
def comp {L : ℝ} (f : Reparam L) (α : Reparam 1) : Reparam L where
  toFun t := f.toFun (α.toFun t)
  monotone_on := fun t₁ ht₁ t₂ ht₂ hle =>
    f.monotone_on (α.maps_to ht₁) (α.maps_to ht₂) (α.monotone_on ht₁ ht₂ hle)
  maps_to := fun t ht => f.maps_to (α.maps_to ht)
  surj_on := by
    intro y hy
    obtain ⟨s, hs, hfs⟩ := f.surj_on hy
    obtain ⟨t, ht, hαt⟩ := α.surj_on hs
    exact ⟨t, ht, by dsimp only; rw [hαt, hfs]⟩

/-- Value of `Reparam.comp`. -/
theorem comp_apply {L : ℝ} (f : Reparam L) (α : Reparam 1) (t : ℝ) :
    (f.comp α).toFun t = f.toFun (α.toFun t) := by
  rfl

/-- Appending a linear segment from `x₁` to `x₂` (`0 ≤ x₁ ≤ x₂`) to a reparametrisation of
`[0, x₁]`, traversing `[0, x₁]` on `[0, 1/2]` and `[x₁, x₂]` linearly on `[1/2, 1]`. -/
noncomputable def appendLinear {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂)
    (f : Reparam x₁) : Reparam x₂ where
  toFun t := by
    classical
    exact if t ≤ 1 / 2 then f.toFun (2 * t)
      else (2 - 2 * t) * x₁ + (2 * t - 1) * x₂
  monotone_on := by
    intro t₁ ht₁ t₂ ht₂ hle
    classical
    dsimp only
    split_ifs with h₁ h₂ h₃
    · exact f.monotone_on ⟨by linarith [ht₁.1], by linarith⟩
        ⟨by linarith [ht₂.1], by linarith⟩ (by linarith)
    · have hf1 : f.toFun (2 * t₁) ≤ x₁ := (f.maps_to ⟨by linarith [ht₁.1], by linarith⟩).2
      have hlin : x₁ ≤ (2 - 2 * t₂) * x₁ + (2 * t₂ - 1) * x₂ := by nlinarith
      exact le_trans hf1 hlin
    · exfalso; linarith
    · nlinarith
  maps_to := by
    intro t ht
    classical
    dsimp only
    split_ifs with h
    · have hm := f.maps_to (x := 2 * t) ⟨by linarith [ht.1], by linarith⟩
      exact ⟨hm.1, le_trans hm.2 hx₁₂⟩
    · constructor <;> nlinarith [ht.2]
  surj_on := by
    intro y hy
    classical
    rcases le_total y x₁ with hy1 | hy1
    · obtain ⟨s, hs, hfs⟩ := f.surj_on ⟨hy.1, hy1⟩
      refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      dsimp only
      rw [ite_eq_left (by linarith [hs.2])]
      have : 2 * (s / 2) = s := by ring
      rw [this, hfs]
    · by_cases hEq : x₁ = x₂
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp only
        rw [ite_eq_left le_rfl]
        have : 2 * (1 / 2 : ℝ) = 1 := by norm_num
        rw [this, f.apply_one hx₁]
        linarith [hy.2]
      · have hlt : x₁ < x₂ := lt_of_le_of_ne hx₁₂ hEq
        let θ : ℝ := (y - x₁) / (x₂ - x₁)
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hlt.le)
        have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hy.2 x₁)
        let t : ℝ := (1 + θ) / 2
        refine ⟨t, ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
        dsimp only
        by_cases hθzero : θ = 0
        · have ht : t = 1 / 2 := by dsimp [t]; rw [hθzero]; ring
          rw [ite_eq_left ht.le, ht]
          have : 2 * (1 / 2 : ℝ) = 1 := by norm_num
          rw [this, f.apply_one hx₁]
          have hsub0 : y - x₁ = 0 := by
            have := congrArg (· * (x₂ - x₁)) hθzero
            simp only [θ, zero_mul] at this
            rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hlt))] at this
          linarith
        · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθzero)
          have hngt : ¬ t ≤ 1 / 2 := by dsimp [t]; linarith
          rw [ite_eq_right hngt]
          have h1 : 2 - 2 * t = 1 - θ := by dsimp [t]; ring
          have h2 : 2 * t - 1 = θ := by dsimp [t]; ring
          rw [h1, h2]
          dsimp only [θ]
          have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
          field_simp [hne]
          ring

/-- Evaluating `appendLinear` on the first half `[0, 1/2]`. -/
theorem appendLinear_of_le_half {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂)
    (f : Reparam x₁) {t : ℝ} (ht : t ≤ 1 / 2) :
    (f.appendLinear hx₁ hx₁₂).toFun t = f.toFun (2 * t) := by
  classical
  change (if t ≤ 1 / 2 then f.toFun (2 * t) else _) = _
  rw [ite_eq_left ht]

/-- Evaluating `appendLinear` on the second half `(1/2, 1]`. -/
theorem appendLinear_of_half_lt {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂)
    (f : Reparam x₁) {t : ℝ} (ht : 1 / 2 < t) :
    (f.appendLinear hx₁ hx₁₂).toFun t = (2 - 2 * t) * x₁ + (2 * t - 1) * x₂ := by
  classical
  change (if t ≤ 1 / 2 then f.toFun (2 * t) else _) = _
  rw [ite_eq_right (not_le.mpr ht)]

/-- Diagonal alignment of two reparametrisations `g₁, f₂ : Reparam L` (`0 ≤ L`): there exist
reparametrisations `α, β : Reparam 1` of `[0, 1]` such that `g₁ (α u) = f₂ (β u)` for all
`u ∈ [0, 1]`. -/
theorem join {L : ℝ} (hL : 0 ≤ L) (g₁ f₂ : Reparam L) :
    ∃ (α β : Reparam 1), ∀ u ∈ Set.Icc (0 : ℝ) 1, g₁.toFun (α.toFun u) = f₂.toFun (β.toFun u) := by
  let smin : ℝ → ℝ := fun u => max 0 (2 * u - 1)
  let smax : ℝ → ℝ := fun u => min 1 (2 * u)
  let S : ℝ → Set ℝ := fun u =>
    {s ∈ Set.Icc (smin u) (smax u) | g₁.toFun s = f₂.toFun (2 * u - s)}
  have hsmin_le_smax : ∀ u ∈ Set.Icc (0 : ℝ) 1, smin u ≤ smax u := fun u hu => by
    simp only [smin, smax, max_le_iff, le_min_iff]
    exact ⟨⟨by norm_num, by linarith [hu.2]⟩, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  have hmem01 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (smin u) (smax u),
      s ∈ Set.Icc (0 : ℝ) 1 ∧ 2 * u - s ∈ Set.Icc (0 : ℝ) 1 := by
    intro u hu s hs
    have h1 : 0 ≤ s := le_trans (le_max_left _ _) hs.1
    have h2 : s ≤ 1 := le_trans hs.2 (min_le_left _ _)
    have h3 : 2 * u - 1 ≤ s := le_trans (le_max_right _ _) hs.1
    have h4 : s ≤ 2 * u := le_trans hs.2 (min_le_right _ _)
    exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
  have hcont_diff : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun s => g₁.toFun s - f₂.toFun (2 * u - s)) (Set.Icc (smin u) (smax u)) := by
    intro u hu
    have h1 : ContinuousOn g₁.toFun (Set.Icc (smin u) (smax u)) :=
      (g₁.continuousOn hL).mono fun s hs => (hmem01 u hu s hs).1
    have h2 : ContinuousOn (fun s => f₂.toFun (2 * u - s)) (Set.Icc (smin u) (smax u)) :=
      (f₂.continuousOn hL).comp (continuous_const.sub continuous_id).continuousOn
        fun s hs => (hmem01 u hu s hs).2
    exact h1.sub h2
  have hleft_le : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      g₁.toFun (smin u) - f₂.toFun (2 * u - smin u) ≤ 0 := by
    intro u hu
    rcases le_total (2 * u) 1 with h2u | h2u
    · have hs : smin u = 0 := max_eq_left (by linarith)
      rw [hs, g₁.apply_zero hL]
      have h0 : 0 ≤ f₂.toFun (2 * u - 0) := (f₂.maps_to ⟨by linarith [hu.1], by linarith⟩).1
      linarith
    · have hs : smin u = 2 * u - 1 := max_eq_right (by linarith)
      rw [hs]
      have hsub : 2 * u - (2 * u - 1) = 1 := by ring
      rw [hsub, f₂.apply_one hL]
      have hle : g₁.toFun (2 * u - 1) ≤ L := (g₁.maps_to ⟨by linarith, by linarith [hu.2]⟩).2
      linarith
  have hright_ge : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ g₁.toFun (smax u) - f₂.toFun (2 * u - smax u) := by
    intro u hu
    rcases le_total (2 * u) 1 with h2u | h2u
    · have hs : smax u = 2 * u := min_eq_right h2u
      rw [hs, sub_self, f₂.apply_zero hL]
      have h0 : 0 ≤ g₁.toFun (2 * u) := (g₁.maps_to ⟨by linarith [hu.1], h2u⟩).1
      linarith
    · have hs : smax u = 1 := min_eq_left h2u
      rw [hs, g₁.apply_one hL]
      have hle : f₂.toFun (2 * u - 1) ≤ L := (f₂.maps_to ⟨by linarith, by linarith [hu.2]⟩).2
      linarith
  have hS_comp : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsCompact (S u) := by
    intro u hu
    have hcont_sub : Continuous (fun s : Set.Icc (smin u) (smax u) =>
        g₁.toFun s.1 - f₂.toFun (2 * u - s.1)) :=
      continuousOn_iff_continuous_domRestrict.mp (hcont_diff u hu)
    have hclosed_pre : IsClosed {s : Set.Icc (smin u) (smax u) |
        g₁.toFun s.1 - f₂.toFun (2 * u - s.1) = 0} :=
      isClosed_eq hcont_sub continuous_const
    have hsub_comp : IsCompact {s : Set.Icc (smin u) (smax u) |
        g₁.toFun s.1 - f₂.toFun (2 * u - s.1) = 0} :=
      IsCompact.of_isClosed_subset (isCompact_iff_isCompact_univ.mp isCompact_Icc)
        hclosed_pre (Set.subset_univ _)
    have himg : Subtype.val '' {s : Set.Icc (smin u) (smax u) |
        g₁.toFun s.1 - f₂.toFun (2 * u - s.1) = 0} = S u := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right, S, sub_eq_zero, exists_prop]
    exact himg ▸ hsub_comp.image continuous_subtype_val
  have hS_ne : ∀ u ∈ Set.Icc (0 : ℝ) 1, (S u).Nonempty := by
    intro u hu
    have hmem : (0 : ℝ) ∈ Set.Icc (g₁.toFun (smin u) - f₂.toFun (2 * u - smin u))
        (g₁.toFun (smax u) - f₂.toFun (2 * u - smax u)) :=
      ⟨hleft_le u hu, hright_ge u hu⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (hsmin_le_smax u hu) (hcont_diff u hu) hmem
    exact ⟨s, hs, sub_eq_zero.mp hs0⟩
  let αFun : ℝ → ℝ := fun u => sInf (S u)
  let βFun : ℝ → ℝ := fun u => 2 * u - αFun u
  have hα_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, αFun u ∈ S u :=
    fun u hu => (hS_comp u hu).sInf_mem (hS_ne u hu)
  have hα_zero : αFun 0 = 0 := by
    have h := (hα_mem 0 ⟨le_rfl, by norm_num⟩).1
    simp only [smin, smax, mul_zero, zero_sub] at h
    have h1 : max (0 : ℝ) (-1) = 0 := max_eq_left (by norm_num)
    have h2 : min (1 : ℝ) 0 = 0 := min_eq_right (by norm_num)
    rw [h1, h2] at h
    exact le_antisymm h.2 h.1
  have hα_one : αFun 1 = 1 := by
    have h := (hα_mem 1 ⟨by norm_num, le_rfl⟩).1
    simp only [smin, smax, mul_one] at h
    have h1 : max (0 : ℝ) (2 - 1) = 1 := by norm_num
    have h2 : min (1 : ℝ) 2 = 1 := by norm_num
    rw [h1, h2] at h
    exact le_antisymm h.2 h.1
  have hα_mono : MonotoneOn αFun (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hle
    by_contra hgt
    push Not at hgt
    have hα₂_mem := hα_mem u₂ hu₂
    have hα₁_mem := hα_mem u₁ hu₁
    have hsmin_le : smin u₁ ≤ smin u₂ := max_le_max_left 0 (by linarith)
    have hα₂_in₁ : αFun u₂ ∈ Set.Icc (smin u₁) (smax u₁) :=
      ⟨le_trans hsmin_le hα₂_mem.1.1, le_trans hgt.le hα₁_mem.1.2⟩
    have hge0 : 0 ≤ g₁.toFun (αFun u₂) - f₂.toFun (2 * u₁ - αFun u₂) := by
      rw [hα₂_mem.2]
      have h1 := (hmem01 u₁ hu₁ (αFun u₂) hα₂_in₁).2
      have h2 := (hmem01 u₂ hu₂ (αFun u₂) hα₂_mem.1).2
      have hmono := f₂.monotone_on h1 h2 (by linarith)
      linarith
    have hsub : Set.Icc (smin u₁) (αFun u₂) ⊆ Set.Icc (smin u₁) (smax u₁) :=
      fun s hs => ⟨hs.1, le_trans hs.2 hα₂_in₁.2⟩
    obtain ⟨s', hs', hs'0⟩ := intermediate_value_Icc hα₂_in₁.1 ((hcont_diff u₁ hu₁).mono hsub)
      ⟨hleft_le u₁ hu₁, hge0⟩
    have hs'_in : s' ∈ S u₁ := ⟨hsub hs', sub_eq_zero.mp hs'0⟩
    have hinf_le : αFun u₁ ≤ s' := csInf_le (hS_comp u₁ hu₁).bddBelow hs'_in
    linarith [hs'.2]
  have hβ_mono : MonotoneOn βFun (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hle
    have hα₁_mem := hα_mem u₁ hu₁
    have hα₂_mem := hα_mem u₂ hu₂
    set sstar := αFun u₁ + 2 * (u₂ - u₁)
    have hα₂_le : αFun u₂ ≤ sstar := by
      rcases le_total sstar 1 with hs1 | hs1
      · have hβ₁_01 := (hmem01 u₁ hu₁ (αFun u₁) hα₁_mem.1).2
        have hsstar_in : sstar ∈ Set.Icc (smin u₂) (smax u₂) := by
          have hsub : 2 * u₂ - sstar = 2 * u₁ - αFun u₁ := by dsimp [sstar]; ring
          refine ⟨max_le ?_ ?_, le_min hs1 ?_⟩
          · have h0 := (hmem01 u₁ hu₁ (αFun u₁) hα₁_mem.1).1.1
            dsimp [sstar]; linarith
          · linarith [hβ₁_01.2]
          · linarith [hβ₁_01.1]
        have hge0 : 0 ≤ g₁.toFun sstar - f₂.toFun (2 * u₂ - sstar) := by
          have hsub : 2 * u₂ - sstar = 2 * u₁ - αFun u₁ := by dsimp [sstar]; ring
          rw [hsub, ← hα₁_mem.2]
          have h1 := (hmem01 u₁ hu₁ (αFun u₁) hα₁_mem.1).1
          have h2 := (hmem01 u₂ hu₂ sstar hsstar_in).1
          have hmono := g₁.monotone_on h1 h2 (by dsimp [sstar]; linarith)
          linarith
        have hsubI : Set.Icc (smin u₂) sstar ⊆ Set.Icc (smin u₂) (smax u₂) :=
          fun s hs => ⟨hs.1, le_trans hs.2 hsstar_in.2⟩
        obtain ⟨s', hs', hs'0⟩ := intermediate_value_Icc hsstar_in.1
          ((hcont_diff u₂ hu₂).mono hsubI) ⟨hleft_le u₂ hu₂, hge0⟩
        have hs'_in : s' ∈ S u₂ := ⟨hsubI hs', sub_eq_zero.mp hs'0⟩
        exact le_trans (csInf_le (hS_comp u₂ hu₂).bddBelow hs'_in) hs'.2
      · exact le_trans (hmem01 u₂ hu₂ (αFun u₂) hα₂_mem.1).1.2 hs1
    dsimp [βFun, sstar] at hα₂_le ⊢
    linarith
  have hα_cont : ContinuousOn αFun (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε / 2, half_pos hε, fun v hv hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total u v with huv | hvu
    · have h1 := hα_mono hu hv huv
      have h2 := hβ_mono hu hv huv
      have h3 : v - u < ε / 2 := by rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hdist; linarith
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      dsimp [βFun] at h2
      linarith
    · have h1 := hα_mono hv hu hvu
      have h2 := hβ_mono hv hu hvu
      have h3 : u - v < ε / 2 := by rw [abs_of_nonpos (sub_nonpos.mpr hvu)] at hdist; linarith
      rw [abs_of_nonpos (sub_nonpos.mpr h1)]
      dsimp [βFun] at h2
      linarith
  have hβ_cont : ContinuousOn βFun (Set.Icc 0 1) :=
    (continuousOn_const.mul continuousOn_id).sub hα_cont
  have hβ_zero : βFun 0 = 0 := by dsimp [βFun]; rw [hα_zero]; ring
  have hβ_one : βFun 1 = 1 := by dsimp [βFun]; rw [hα_one]; ring
  refine ⟨⟨αFun, hα_mono, fun u hu => (hmem01 u hu (αFun u) (hα_mem u hu).1).1, ?_⟩,
    ⟨βFun, hβ_mono, fun u hu => (hmem01 u hu (αFun u) (hα_mem u hu).1).2, ?_⟩,
    fun u hu => (hα_mem u hu).2⟩
  · intro y hy
    have hmem : y ∈ Set.Icc (αFun 0) (αFun 1) := by rw [hα_zero, hα_one]; exact hy
    exact intermediate_value_Icc (by norm_num) hα_cont hmem
  · intro y hy
    have hmem : y ∈ Set.Icc (βFun 0) (βFun 1) := by rw [hβ_zero, hβ_one]; exact hy
    exact intermediate_value_Icc (by norm_num) hβ_cont hmem

end Reparam

/-! ### Cell Convexity and Monotone Reachability Extensions -/

/-- On a single edge interval `[i, i + 1]` (or at a fixed point), `P.eval` is affine. -/
theorem PolygonalCurve.eval_convexComb_of_same_edge {d : ℕ} (P : PolygonalCurve d)
    {x₁ x₂ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsame : x₁ = x₂ ∨ ∃ i : Fin P.numEdges,
      x₁ ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1) ∧ x₂ ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1)) :
    P.eval ((1 - θ) * x₁ + θ * x₂) = (1 - θ) • P.eval x₁ + θ • P.eval x₂ := by
  rcases hsame with rfl | ⟨i, hx₁, hx₂⟩
  · have hcomb : (1 - θ) * x₁ + θ * x₁ = x₁ := by ring
    rw [hcomb]
    module
  · have hmem : (1 - θ) * x₁ + θ * x₂ ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1) :=
      ⟨by nlinarith [hx₁.1, hx₂.1], by nlinarith [hx₁.2, hx₂.2]⟩
    rw [P.eval_of_mem_edge i hmem, P.eval_of_mem_edge i hx₁, P.eval_of_mem_edge i hx₂]
    have hcomb : (1 - θ) * x₁ + θ * x₂ - (i.1 : ℝ) =
        (1 - θ) * (x₁ - (i.1 : ℝ)) + θ * (x₂ - (i.1 : ℝ)) := by ring
    rw [hcomb, Segment.eval_convexComb]

/-- Single-cell convexity of `freeSpace`: if `(x₁, y₁)` and `(x₂, y₂)` lie in the same edge
product (or share a coordinate) and are both `Δ`-free, every convex combination is `Δ`-free. -/
theorem dist_eval_convexComb_le {d : ℕ} (P Q : PolygonalCurve d) {x₁ y₁ x₂ y₂ θ Δ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hx : x₁ = x₂ ∨ ∃ i : Fin P.numEdges,
      x₁ ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1) ∧ x₂ ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1))
    (hy : y₁ = y₂ ∨ ∃ j : Fin Q.numEdges,
      y₁ ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1) ∧ y₂ ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1))
    (h₁ : dist (P.eval x₁) (Q.eval y₁) ≤ Δ) (h₂ : dist (P.eval x₂) (Q.eval y₂) ≤ Δ) :
    dist (P.eval ((1 - θ) * x₁ + θ * x₂)) (Q.eval ((1 - θ) * y₁ + θ * y₂)) ≤ Δ := by
  rw [P.eval_convexComb_of_same_edge hθ0 hθ1 hx, Q.eval_convexComb_of_same_edge hθ0 hθ1 hy,
    dist_eq_norm]
  have hsub :
      (1 - θ) • P.eval x₁ + θ • P.eval x₂ - ((1 - θ) • Q.eval y₁ + θ • Q.eval y₂) =
        (1 - θ) • (P.eval x₁ - Q.eval y₁) + θ • (P.eval x₂ - Q.eval y₂) := by
    module
  rw [hsub]
  calc
    ‖(1 - θ) • (P.eval x₁ - Q.eval y₁) + θ • (P.eval x₂ - Q.eval y₂)‖
        ≤ ‖(1 - θ) • (P.eval x₁ - Q.eval y₁)‖ + ‖θ • (P.eval x₂ - Q.eval y₂)‖ := norm_add_le _ _
    _ = (1 - θ) * dist (P.eval x₁) (Q.eval y₁) + θ * dist (P.eval x₂) (Q.eval y₂) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0,
        ← dist_eq_norm, ← dist_eq_norm]
    _ ≤ (1 - θ) * Δ + θ * Δ := by nlinarith
    _ = Δ := by ring

/-- Extending `IsReachable` along a single monotone linear segment contained in `freeSpace`. -/
theorem IsReachable.extend_linear {d : ℕ} {P Q : PolygonalCurve d} {Δ x₁ y₁ x₂ y₂ : ℝ}
    (hreach : IsReachable P Q Δ x₁ y₁) (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hx₁₂ : x₁ ≤ x₂) (hy₁₂ : y₁ ≤ y₂)
    (hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ((1 - θ) * x₁ + θ * x₂, (1 - θ) * y₁ + θ * y₂) ∈ freeSpace P Q Δ) :
    IsReachable P Q Δ x₂ y₂ := by
  rw [isReachable_iff] at hreach ⊢
  obtain ⟨f, g, hfg⟩ := hreach
  refine ⟨f.appendLinear hx₁ hx₁₂, g.appendLinear hy₁ hy₁₂, fun t ht => ?_⟩
  rcases le_or_gt t (1 / 2) with hle | hgt
  · rw [Reparam.appendLinear_of_le_half hx₁ hx₁₂ f hle,
      Reparam.appendLinear_of_le_half hy₁ hy₁₂ g hle]
    exact hfg (2 * t) ⟨by linarith [ht.1], by linarith⟩
  · rw [Reparam.appendLinear_of_half_lt hx₁ hx₁₂ f hgt,
      Reparam.appendLinear_of_half_lt hy₁ hy₁₂ g hgt]
    have hθ : 2 * t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have h1 : 2 - 2 * t = 1 - (2 * t - 1) := by ring
    rw [h1]
    exact hseg (2 * t - 1) hθ

/-- Extending `IsReachable` within a single cell (or shared edge/coordinate) to a `Δ`-free point. -/
theorem IsReachable.extend_cell {d : ℕ} {P Q : PolygonalCurve d} {Δ x₁ y₁ x₂ y₂ : ℝ}
    (hreach : IsReachable P Q Δ x₁ y₁) (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hx₁₂ : x₁ ≤ x₂) (hy₁₂ : y₁ ≤ y₂)
    (hx₂_le : x₂ ≤ P.paramLen) (hy₂_le : y₂ ≤ Q.paramLen)
    (hx : x₁ = x₂ ∨ ∃ i : Fin P.numEdges,
      x₁ ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1) ∧ x₂ ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1))
    (hy : y₁ = y₂ ∨ ∃ j : Fin Q.numEdges,
      y₁ ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1) ∧ y₂ ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1))
    (hfree₂ : dist (P.eval x₂) (Q.eval y₂) ≤ Δ) :
    IsReachable P Q Δ x₂ y₂ := by
  have hfree₁ : dist (P.eval x₁) (Q.eval y₁) ≤ Δ := by
    rw [isReachable_iff] at hreach
    obtain ⟨f, g, hfg⟩ := hreach
    have h1 := hfg 1 ⟨by norm_num, le_rfl⟩
    rw [mem_freeSpace_iff, isFreePoint_iff, f.apply_one hx₁, g.apply_one hy₁] at h1
    exact h1.2.2
  refine hreach.extend_linear hx₁ hy₁ hx₁₂ hy₁₂ fun θ hθ => ?_
  rw [mem_freeSpace_iff, isFreePoint_iff]
  refine ⟨⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩,
    ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩,
    dist_eval_convexComb_le P Q hθ.1 hθ.2 hx hy hfree₁ hfree₂⟩

/-! ### Metric Properties of Continuous Fréchet Distance -/

/-- Any valid `Δ`-matching upper-bounds `frechetDist P Q`. -/
theorem frechetDist_le_of_matching {d : ℕ} (P Q : PolygonalCurve d) {Δ : ℝ}
    (f : Reparam P.paramLen) (g : Reparam Q.paramLen)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (P.eval (f.toFun t)) (Q.eval (g.toFun t)) ≤ Δ) :
    frechetDist P Q ≤ Δ := by
  rw [frechetDist_eq_sInf]
  refine csInf_le ?_ ⟨f, g, h⟩
  refine ⟨0, ?_⟩
  rintro δ ⟨f', g', h'⟩
  exact le_trans dist_nonneg (h' 0 ⟨le_rfl, by norm_num⟩)

/-- The continuous Fréchet distance is always nonnegative. -/
theorem frechetDist_nonneg {d : ℕ} (P Q : PolygonalCurve d) : 0 ≤ frechetDist P Q := by
  rw [frechetDist_eq_sInf]
  refine Real.sInf_nonneg ?_
  rintro δ ⟨f, g, h⟩
  exact le_trans dist_nonneg (h 0 ⟨le_rfl, by norm_num⟩)

/-- Existence of a finite-cost matching (nonemptiness of the feasible cost set). -/
theorem exists_matching_bound {d : ℕ} (P Q : PolygonalCurve d) :
    ∃ Δ : ℝ, ∃ (f : Reparam P.paramLen) (g : Reparam Q.paramLen),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (P.eval (f.toFun t)) (Q.eval (g.toFun t)) ≤ Δ := by
  let f := Reparam.linear P.paramLen_nonneg
  let g := Reparam.linear Q.paramLen_nonneg
  have hcont : ContinuousOn (fun t => dist (P.eval (f.toFun t)) (Q.eval (g.toFun t)))
      (Set.Icc 0 1) :=
    continuous_dist.comp_continuousOn
      ((P.continuous_eval.comp_continuousOn (f.continuousOn P.paramLen_nonneg)).prodMk
        (Q.continuous_eval.comp_continuousOn (g.continuousOn Q.paramLen_nonneg)))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨M, f, g, fun t ht => ?_⟩
  have := hM t ht
  rw [Real.norm_of_nonneg dist_nonneg] at this
  exact this

/-- For any `Δ > frechetDist P Q`, there exists a `Δ`-matching between `P` and `Q`. -/
theorem exists_matching_of_frechetDist_lt {d : ℕ} {P Q : PolygonalCurve d} {Δ : ℝ}
    (h : frechetDist P Q < Δ) :
    ∃ (f : Reparam P.paramLen) (g : Reparam Q.paramLen),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (P.eval (f.toFun t)) (Q.eval (g.toFun t)) ≤ Δ := by
  rw [frechetDist_eq_sInf] at h
  obtain ⟨Δ₀, hΔ₀⟩ := exists_matching_bound P Q
  obtain ⟨δ, ⟨f, g, hfg⟩, hδlt⟩ := exists_lt_of_csInf_lt ⟨Δ₀, hΔ₀⟩ h
  exact ⟨f, g, fun t ht => le_trans (hfg t ht) hδlt.le⟩

/-- The Fréchet distance from a curve to itself is zero. -/
@[simp]
theorem frechetDist_self {d : ℕ} (P : PolygonalCurve d) : frechetDist P P = 0 := by
  refine le_antisymm ?_ (frechetDist_nonneg P P)
  refine frechetDist_le_of_matching P P (Reparam.linear P.paramLen_nonneg)
    (Reparam.linear P.paramLen_nonneg) fun t _ => ?_
  simp

/-- The continuous Fréchet distance is symmetric. -/
theorem frechetDist_symm {d : ℕ} (P Q : PolygonalCurve d) :
    frechetDist P Q = frechetDist Q P := by
  have hle : ∀ (A B : PolygonalCurve d), frechetDist A B ≤ frechetDist B A := by
    intro A B
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨f, g, hfg⟩ := exists_matching_of_frechetDist_lt (P := B) (Q := A)
      (lt_add_of_pos_right _ hε)
    refine frechetDist_le_of_matching A B g f fun t ht => ?_
    rw [dist_comm]
    exact hfg t ht
  exact le_antisymm (hle P Q) (hle Q P)

/-- Triangle inequality for the continuous Fréchet distance. -/
theorem frechetDist_triangle {d : ℕ} (P Q R : PolygonalCurve d) :
    frechetDist P R ≤ frechetDist P Q + frechetDist Q R := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f₁, g₁, h₁⟩ := exists_matching_of_frechetDist_lt (P := P) (Q := Q)
    (by linarith : frechetDist P Q < frechetDist P Q + ε / 2)
  obtain ⟨f₂, g₂, h₂⟩ := exists_matching_of_frechetDist_lt (P := Q) (Q := R)
    (by linarith : frechetDist Q R < frechetDist Q R + ε / 2)
  obtain ⟨α, β, hjoin⟩ := Reparam.join Q.paramLen_nonneg g₁ f₂
  refine frechetDist_le_of_matching P R (f₁.comp α) (g₂.comp β) fun u hu => ?_
  rw [Reparam.comp_apply, Reparam.comp_apply]
  calc
    dist (P.eval (f₁.toFun (α.toFun u))) (R.eval (g₂.toFun (β.toFun u)))
        ≤ dist (P.eval (f₁.toFun (α.toFun u))) (Q.eval (g₁.toFun (α.toFun u))) +
          dist (Q.eval (g₁.toFun (α.toFun u))) (R.eval (g₂.toFun (β.toFun u))) :=
          dist_triangle _ _ _
    _ = dist (P.eval (f₁.toFun (α.toFun u))) (Q.eval (g₁.toFun (α.toFun u))) +
          dist (Q.eval (f₂.toFun (β.toFun u))) (R.eval (g₂.toFun (β.toFun u))) := by
          rw [hjoin u hu]
    _ ≤ (frechetDist P Q + ε / 2) + (frechetDist Q R + ε / 2) :=
          add_le_add (h₁ _ (α.maps_to hu)) (h₂ _ (β.maps_to hu))
    _ = frechetDist P Q + frechetDist Q R + ε := by ring

/-- Endpoints of `P` and `Q` are at distance at most `frechetDist P Q`. -/
theorem dist_start_le_frechetDist {d : ℕ} (P Q : PolygonalCurve d) :
    dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩) ≤
      frechetDist P Q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, g, hfg⟩ := exists_matching_of_frechetDist_lt (P := P) (Q := Q)
    (lt_add_of_pos_right _ hε)
  have h0 := hfg 0 ⟨le_rfl, by norm_num⟩
  rwa [f.apply_zero P.paramLen_nonneg, g.apply_zero Q.paramLen_nonneg,
    PolygonalCurve.eval_zero, PolygonalCurve.eval_zero] at h0

/-- Final vertices of `P` and `Q` are at distance at most `frechetDist P Q`. -/
theorem dist_end_le_frechetDist {d : ℕ} (P Q : PolygonalCurve d) :
    dist (P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩)
      (Q.vertex ⟨Q.numVertices - 1, Nat.sub_lt Q.numVertices_pos Nat.zero_lt_one⟩) ≤
      frechetDist P Q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, g, hfg⟩ := exists_matching_of_frechetDist_lt (P := P) (Q := Q)
    (lt_add_of_pos_right _ hε)
  have h1 := hfg 1 ⟨by norm_num, le_rfl⟩
  rwa [f.apply_one P.paramLen_nonneg, g.apply_one Q.paramLen_nonneg,
    PolygonalCurve.eval_paramLen, PolygonalCurve.eval_paramLen] at h1

/-- When `P` has a single vertex, `frechetDist P Q ≤ Δ` iff every vertex of `Q` lies within `Δ`
of `P`'s sole vertex. -/
theorem frechetDist_le_iff_of_numVertices_one_left {d : ℕ} (P Q : PolygonalCurve d)
    (hP : P.numVertices = 1) {Δ : ℝ} :
    frechetDist P Q ≤ Δ ↔
      ∀ j : Fin Q.numVertices, dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex j) ≤ Δ := by
  have hPlen : P.paramLen = 0 := by
    rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq, hP]
    norm_num
  constructor
  · intro h j
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨f, g, hfg⟩ := exists_matching_of_frechetDist_lt (P := P) (Q := Q)
      (lt_of_le_of_lt h (lt_add_of_pos_right Δ hε))
    have hj_mem : (j.1 : ℝ) ∈ Set.Icc 0 Q.paramLen := by
      rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have := j.2
      exact_mod_cast Nat.le_sub_one_of_lt this
    obtain ⟨t, ht, hgt⟩ := g.surj_on hj_mem
    have hf0 : f.toFun t = 0 := by
      have hm := f.maps_to ht
      linarith [hm.1, hm.2, hPlen]
    have hdist := hfg t ht
    rwa [hf0, hgt, PolygonalCurve.eval_zero, Q.eval_natCast j] at hdist
  · intro hj
    refine frechetDist_le_of_matching P Q (Reparam.linear P.paramLen_nonneg)
      (Reparam.linear Q.paramLen_nonneg) fun t ht => ?_
    have hf0 : (Reparam.linear P.paramLen_nonneg).toFun t = 0 := by
      have hm := (Reparam.linear P.paramLen_nonneg).maps_to ht
      linarith [hm.1, hm.2, hPlen]
    rw [hf0, PolygonalCurve.eval_zero]
    set y := (Reparam.linear Q.paramLen_nonneg).toFun t
    have hy : y ∈ Set.Icc 0 Q.paramLen := (Reparam.linear Q.paramLen_nonneg).maps_to ht
    by_cases hQ1 : Q.numEdges = 0
    · have hy0 : y = 0 := by
        rw [PolygonalCurve.paramLen_eq, hQ1, Nat.cast_zero] at hy
        exact le_antisymm hy.2 hy.1
      rw [hy0, PolygonalCurve.eval_zero]
      exact hj ⟨0, Q.numVertices_pos⟩
    · have hQpos : 0 < Q.numEdges := Nat.pos_of_ne_zero hQ1
      have hEdge : ∃ j : Fin Q.numEdges, y ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1) := by
        by_cases htop : y = Q.paramLen
        · refine ⟨⟨Q.numEdges - 1, Nat.sub_lt hQpos Nat.zero_lt_one⟩, ?_⟩
          rw [htop, PolygonalCurve.paramLen_eq]
          have hcast : ((Q.numEdges - 1 : ℕ) : ℝ) + 1 = (Q.numEdges : ℝ) := by
            have : Q.numEdges - 1 + 1 = Q.numEdges := Nat.sub_add_cancel hQpos
            exact_mod_cast this
          exact ⟨by linarith, by linarith⟩
        · have hlt : y < (Q.numEdges : ℝ) := by
            rw [PolygonalCurve.paramLen_eq] at hy htop
            exact lt_of_le_of_ne hy.2 htop
          have hfl : Nat.floor y < Q.numEdges := (Nat.floor_lt hy.1).mpr hlt
          exact ⟨⟨Nat.floor y, hfl⟩, Nat.floor_le hy.1, (Nat.lt_floor_add_one y).le⟩
      obtain ⟨j, hjIcc⟩ := hEdge
      rw [Q.eval_of_mem_edge j hjIcc]
      have h01 : y - (j.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hjIcc.1], by linarith [hjIcc.2]⟩
      have hcomb : (1 - (y - (j.1 : ℝ))) * 0 + (y - (j.1 : ℝ)) * 1 = y - (j.1 : ℝ) := by ring
      rw [dist_comm, ← hcomb]
      refine (Q.edge j).dist_eval_convex_le (P.vertex ⟨0, P.numVertices_pos⟩) h01.1 h01.2 ?_ ?_
      · rw [Segment.eval_zero, Q.edge_start j, dist_comm]
        exact hj _
      · rw [Segment.eval_one, Q.edge_finish j, dist_comm]
        exact hj _

end Papers.arxiv_2508_10537
