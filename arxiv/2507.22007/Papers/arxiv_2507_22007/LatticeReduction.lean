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
import Papers.arxiv_2507_22007.SimultaneousSwitching
import Papers.arxiv_2507_22007.LatticeExtension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reduction of Separated-Net Bi-Lipschitz Extension to `ℤ^d`

This module reduces the bi-Lipschitz extension problem for arbitrary separated nets in `ℝ^d` to
the integer lattice `euclideanIntLattice d` (`ℤ^d`), formalizing Lemma
`\label{lemma:rounding_to_integers}` and Theorem `\label{thm:Zd_equiv}` of Dymond and Kaluža
(`arXiv:2507.22007`).

First, `rounding_to_integers` maps any `r`-separated subset `A ⊆ EuclideanSpace ℝ (Fin d)`
(`d ≥ 2`, `r > 0`) into `euclideanIntLattice d` via a globally
`(16 * max (3 * d / r) 1)`-bi-Lipschitz bijection `Φ`, constructed by dilating `A` so its
separation is at least `3 * d` and applying `simultaneous_switching_of_le` on disjoint
segment-tubes inside balls `Metric.ball (y w) (√d)` around nearby lattice points
`y w ∈ euclideanIntLattice d`.

Second, `zd_equiv` proves for every `d : ℕ` the equivalence between global bi-Lipschitz
extendability on `euclideanIntLattice d` and on every discrete net `A ⊆ EuclideanSpace ℝ (Fin d)`:
at `d = 0` both sides hold trivially by subsingleton, at `d = 1` both sides fail by an
elementary intermediate-value-theorem obstruction on `euclideanIntLattice 1`, and at `d ≥ 2` the
reduction combines `rounding_to_integers` with `ext_to_lattice`. Finally, `zd_equiv_quant`
establishes the explicit quantitative bound `K * C_d (24 * √d * R ^ 2 * K ^ 3 * L)` for all
`1 ≤ d` (under `BiLipschitzOnWith L L` quantification on `euclideanIntLattice d`, monotonicity of
`C_d` is redundant and hence omitted from the hypotheses).

## Main declarations

- `Papers.arxiv_2507_22007.rounding_to_integers`: globally bi-Lipschitz bijection mapping an
  `r`-separated subset of `ℝ^d` (`d ≥ 2`) into `euclideanIntLattice d`.
- `Papers.arxiv_2507_22007.zd_equiv`: qualitative equivalence between bi-Lipschitz extension
  from `euclideanIntLattice d` and from arbitrary discrete nets in `ℝ^d` for all `d : ℕ`.
- `Papers.arxiv_2507_22007.zd_equiv_quant`: quantitative bi-Lipschitz distortion bound for
  extending from an `r`-separated `R`-net (`1 ≤ d`).

## Source correspondence

- `ddim_p.tex` (`arXiv:2507.22007`):
  - `\label{lemma:rounding_to_integers}`: `rounding_to_integers`.
  - `\label{thm:Zd_equiv}`: `zd_equiv`, `zd_equiv_quant`.

## Formalization Notes

None. (In `ddim_p.tex`, the proof of `\label{thm:Zd_equiv}`
directly invokes `\label{lemma:rounding_to_integers}` and `\label{lemma:ext_to_lattice}`, which
require `d ≥ 2`; at `d = 1`, both the equivalence and the quantitative conditional implication
remain true because `(i)` fails by the intermediate value theorem.)
-/

public section

open CoarseSpace (euclideanIntLattice mem_euclideanIntLattice_iff)
open Metric Set
open scoped NNReal

namespace Papers.arxiv_2507_22007

section RoundingToIntegers

/-- Every `r`-separated subset `A` of `EuclideanSpace ℝ (Fin d)` (`d ≥ 2`, `r > 0`) is mapped into
`euclideanIntLattice d` by a bijective `(16 * max (3 * d / r) 1)`-bi-Lipschitz self-map of
`EuclideanSpace ℝ (Fin d)`. -/
theorem rounding_to_integers {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Metric.IsSeparatedBy r A) :
    ∃ Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith (Real.toNNReal (16 * max (3 * (d : ℝ) / r) 1))
        (Real.toNNReal (16 * max (3 * (d : ℝ) / r) 1)) Φ ∧
        Function.Bijective Φ ∧ Φ '' A ⊆ euclideanIntLattice d := by
  classical
  let c : ℝ := max (3 * (d : ℝ) / r) 1
  have hc_ge : 1 ≤ c := le_max_right _ _
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ if 3 * (d : ℝ) ≤ r then x else (3 * (d : ℝ) / r) • x
  have hΨ_eq : ∀ x : EuclideanSpace ℝ (Fin d), Ψ x = c • x := by
    intro x
    dsimp [Ψ, c]
    split_ifs with hle
    · have hdiv : 3 * (d : ℝ) / r ≤ 1 := (div_le_one hr).mpr hle
      rw [max_eq_right hdiv, one_smul]
    · have hdiv : 1 ≤ 3 * (d : ℝ) / r := (one_le_div hr).mpr (lt_of_not_ge hle).le
      rw [max_eq_left hdiv]
  have hΨ_dist : ∀ x y : EuclideanSpace ℝ (Fin d), dist (Ψ x) (Ψ y) = c * dist x y := by
    intro x y
    rw [hΨ_eq x, hΨ_eq y, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hΨ_bi1 : BiLipschitzWith 1 (Real.toNNReal c) Ψ := by
    refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.coe_toNNReal c hc_pos.le, hΨ_dist x y]
    refine ⟨?_, le_rfl⟩
    calc dist x y = 1 * dist x y := (one_mul _).symm
      _ ≤ c * dist x y := mul_le_mul_of_nonneg_right hc_ge dist_nonneg
  have h1_le_c : (1 : ℝ≥0) ≤ Real.toNNReal c :=
    NNReal.coe_le_coe.mp (by rw [NNReal.coe_one, Real.coe_toNNReal c hc_pos.le]; exact hc_ge)
  have hΨ_bi : BiLipschitzWith (Real.toNNReal c) (Real.toNNReal c) Ψ :=
    hΨ_bi1.mono h1_le_c le_rfl
  have hΨ_bij : Function.Bijective Ψ :=
    ⟨hΨ_bi.injective, biLipschitzWith_surjective_euclidean hΨ_bi⟩
  let X : Set (EuclideanSpace ℝ (Fin d)) := Ψ '' A
  have hX_sep : Metric.IsSeparatedBy (3 * (d : ℝ)) X := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg Ψ h)
    have hr_le : r ≤ dist x₁ x₂ := hA hx₁ hx₂ hx_ne
    have hdiv_pos : 0 < 3 * (d : ℝ) / r := by positivity
    have hdiv_le : 3 * (d : ℝ) / r ≤ c := le_max_left _ _
    rw [hΨ_dist x₁ x₂]
    calc 3 * (d : ℝ) = (3 * (d : ℝ) / r) * r := by field_simp
      _ ≤ c * dist x₁ x₂ := mul_le_mul hdiv_le hr_le hr.le hc_pos.le
  let y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ Classical.choose (exists_mem_intLattice_dist_le w)
  have hy_lat : ∀ w, y w ∈ euclideanIntLattice d :=
    fun w ↦ (Classical.choose_spec (exists_mem_intLattice_dist_le w)).1
  have hy_dist : ∀ w, dist (y w) w ≤ Real.sqrt d / 2 := fun w ↦ by
    rw [dist_comm]
    exact (Classical.choose_spec (exists_mem_intLattice_dist_le w)).2
  let rad : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w ↦ if y w = w then Real.sqrt d else dist (y w) w / 2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqrt_lt_d : Real.sqrt d < (d : ℝ) := by
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsq_lt : (d : ℝ) < (d : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt d < Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_lt_sqrt hd_pos.le hsq_lt
      _ = (d : ℝ) := Real.sqrt_sq hd_pos.le
  have hrad_pos : ∀ w ∈ X, 0 < rad w := fun w _ ↦ by
    dsimp [rad]
    split_ifs with h
    · exact hsqrt_pos
    · exact half_pos (dist_pos.mpr h)
  have htube_sub : ∀ w,
      Metric.thickening (rad w) (segment ℝ w (y w)) ⊆ Metric.ball (y w) (Real.sqrt d) := by
    intro w p hp
    rw [mem_thickening_segment_iff] at hp
    obtain ⟨t, ht, hp_dist⟩ := hp
    let q : EuclideanSpace ℝ (Fin d) := (1 - t) • w + t • y w
    have hq_sub : q - y w = (1 - t) • (w - y w) := by
      dsimp [q]
      module
    have hq_dist : dist q (y w) ≤ dist (y w) w := by
      rw [dist_eq_norm, hq_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]),
        ← dist_eq_norm, dist_comm w (y w)]
      exact mul_le_of_le_one_left dist_nonneg (by linarith [ht.1])
    rw [Metric.mem_ball]
    have htri : dist p (y w) ≤ dist p q + dist q (y w) := dist_triangle p q (y w)
    dsimp [rad] at hp_dist
    split_ifs at hp_dist with hyw
    · have hq0 : dist q (y w) = 0 := by
        have h0 : dist (y w) w = 0 := by rw [hyw, dist_self]
        exact le_antisymm (hq_dist.trans h0.le) dist_nonneg
      linarith
    · have hle : dist (y w) w / 2 + dist q (y w) ≤ (3 / 2) * (Real.sqrt d / 2) := by
        linarith [hy_dist w, hq_dist]
      linarith
  have hball_disj : X.Pairwise fun w w' ↦
      Disjoint (Metric.ball (y w) (Real.sqrt d)) (Metric.ball (y w') (Real.sqrt d)) := by
    intro w hw w' hw' hne
    refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
    rw [Metric.mem_ball] at hz hz'
    have h1 : dist w w' ≤ dist w (y w) + dist z (y w) + dist z (y w') + dist (y w') w' := by
      calc dist w w' ≤ dist w (y w') + dist (y w') w' := dist_triangle _ _ _
        _ ≤ (dist w (y w) + dist (y w) z + dist z (y w')) + dist (y w') w' :=
          add_le_add (dist_triangle4 w (y w) z (y w')) le_rfl
        _ = dist w (y w) + dist z (y w) + dist z (y w') + dist (y w') w' := by
          rw [dist_comm (y w) z]
    have h2 : 3 * (d : ℝ) ≤ dist w w' := hX_sep hw hw' hne
    have h3 : dist w (y w) ≤ Real.sqrt d / 2 := by rw [dist_comm]; exact hy_dist w
    have h4 : dist (y w') w' ≤ Real.sqrt d / 2 := hy_dist w'
    linarith
  have hdisj : X.Pairwise fun w w' ↦
      Disjoint (Metric.thickening (rad w) (segment ℝ w (y w)))
        (Metric.thickening (rad w') (segment ℝ w' (y w'))) :=
    fun w hw w' hw' hne ↦ (hball_disj hw hw' hne).mono (htube_sub w) (htube_sub w')
  have hrad_half : ∀ w ∈ X, y w ≠ w → rad w / dist (y w) w ≤ 1 / 2 := fun w _ hyw ↦ by
    have hpos : 0 < dist (y w) w := dist_pos.mpr hyw
    dsimp [rad]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyw]
    have heq : dist (y w) w / 2 / dist (y w) w = 1 / 2 := by field_simp
    rw [heq]
  have hrad_le : ∀ w ∈ X, y w ≠ w → 4 * dist (y w) w ^ 2 / rad w ^ 2 ≤ 16 := fun w _ hyw ↦ by
    have hpos : 0 < dist (y w) w := dist_pos.mpr hyw
    dsimp [rad]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyw]
    have heq : 4 * dist (y w) w ^ 2 / (dist (y w) w / 2) ^ 2 = 16 := by field_simp; ring
    rw [heq]
  obtain ⟨Γ, hΓ_bi, hΓ_bij, hΓ_swap, -⟩ := simultaneous_switching_of_le hd X y rad hrad_pos
    hdisj hrad_half (by norm_num : (1 : ℝ) ≤ 16) hrad_le
  refine ⟨Γ ∘ Ψ, ?_, hΓ_bij.comp hΨ_bij, ?_⟩
  · have hcomp := hΓ_bi.comp hΨ_bi
    have hcoe : Real.toNNReal c * Real.toNNReal 16 = Real.toNNReal (16 * c) := by
      rw [mul_comm, ← Real.toNNReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    have hcoe' : Real.toNNReal 16 * Real.toNNReal c = Real.toNNReal (16 * c) :=
      (Real.toNNReal_mul (by norm_num : (0 : ℝ) ≤ 16)).symm
    rwa [hcoe, hcoe'] at hcomp
  · rintro _ ⟨a, ha, rfl⟩
    change Γ (Ψ a) ∈ euclideanIntLattice d
    rw [(hΓ_swap (Ψ a) ⟨a, ha, rfl⟩).1]
    exact hy_lat (Ψ a)

end RoundingToIntegers

section ZdEquiv

private lemma dist_euclidean_fin_one (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
    Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]

private lemma exists_biLipschitzOn_intLattice_one_no_ext :
    ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      BiLipschitzOnWith 2 2 f (euclideanIntLattice 1) ∧
      ∀ F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        Continuous F → Function.Injective F → Set.EqOn F f (euclideanIntLattice 1) → False := by
  let s : ℤ → ℤ := fun k ↦ if k = 0 then 1 else if k = 1 then 0 else k
  have hs_inv : ∀ k : ℤ, s (s k) = k := fun k ↦ by
    dsimp [s]
    split_ifs <;> omega
  have hs_lip : ∀ m n : ℤ, |s m - s n| ≤ 2 * |m - n| := fun m n ↦ by
    rw [abs_le]
    rcases le_total m n with hmn | hmn
    · rw [abs_of_nonpos (sub_nonpos.mpr hmn)]
      dsimp [s]
      split_ifs <;> omega
    · rw [abs_of_nonneg (sub_nonneg.mpr hmn)]
      dsimp [s]
      split_ifs <;> omega
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 t
  have he_apply : ∀ t : ℝ, e t 0 = t := fun t ↦ by simp [e]
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦
    e (if x 0 = 0 then 1 else if x 0 = 1 then 0 else x 0)
  refine ⟨f, ?_, ?_⟩
  · rw [biLipschitzOnWith_iff_dist]
    intro x hx y hy
    rcases mem_euclideanIntLattice_iff.mp hx 0 with ⟨m, hm⟩
    rcases mem_euclideanIntLattice_iff.mp hy 0 with ⟨n, hn⟩
    have hf_val : ∀ k : ℤ, ∀ z : EuclideanSpace ℝ (Fin 1),
        z 0 = (k : ℝ) → (f z) 0 = (s k : ℝ) := by
      intro k z hz
      dsimp [f, s]
      rw [he_apply, hz]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rcases eq_or_ne k 1 with rfl | hk1
        · simp
        · have hk0' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
          have hk1' : (k : ℝ) ≠ 1 := by exact_mod_cast hk1
          simp [hk0, hk1, hk0', hk1']
    have hfx : (f x) 0 = (s m : ℝ) := hf_val m x hm
    have hfy : (f y) 0 = (s n : ℝ) := hf_val n y hn
    have hdist_xy : dist x y = |(m : ℝ) - (n : ℝ)| := by
      rw [dist_euclidean_fin_one, hm, hn]
    have hdist_f : dist (f x) (f y) = |(s m : ℝ) - (s n : ℝ)| := by
      rw [dist_euclidean_fin_one, hfx, hfy]
    have hlip_upper : |(s m : ℝ) - (s n : ℝ)| ≤ 2 * |(m : ℝ) - (n : ℝ)| := by
      exact_mod_cast hs_lip m n
    have hlip_lower : |(m : ℝ) - (n : ℝ)| ≤ 2 * |(s m : ℝ) - (s n : ℝ)| := by
      have h := hs_lip (s m) (s n)
      rw [hs_inv m, hs_inv n] at h
      exact_mod_cast h
    norm_num [hdist_xy, hdist_f]
    exact ⟨hlip_lower, hlip_upper⟩
  · intro F hF_cont hF_inj hF_eq
    have he_smul : ∀ t : ℝ, e t = t • e 1 := fun t ↦ by
      ext i
      rw [Fin.eq_zero i]
      simp [e]
    have he_cont : Continuous e := by
      rw [show e = fun t : ℝ ↦ t • e 1 from funext he_smul]
      exact continuous_id.smul continuous_const
    have hcoord_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    let g : ℝ → ℝ := fun t ↦ (F (e t)) 0
    have hg_cont : Continuous g := hcoord_cont.comp (hF_cont.comp he_cont)
    have he_mem : ∀ k : ℤ, e (k : ℝ) ∈ euclideanIntLattice 1 := fun k i ↦ by
      rw [Fin.eq_zero i]
      exact ⟨k, he_apply k⟩
    have hFm1 : g (-1) = -1 := by
      have hmem : e (-1) ∈ euclideanIntLattice 1 := by simpa using he_mem (-1)
      dsimp [g]
      rw [hF_eq hmem]
      norm_num [f, e]
    have hF0 : g 0 = 1 := by
      have hmem : e 0 ∈ euclideanIntLattice 1 := by simpa using he_mem 0
      dsimp [g]
      rw [hF_eq hmem]
      norm_num [f, e]
    have hF1 : F (e 1) = e 0 := by
      have hmem : e 1 ∈ euclideanIntLattice 1 := by simpa using he_mem 1
      rw [hF_eq hmem]
      norm_num [f, e]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g (-1)) (g 0) := by
      rw [hFm1, hF0]
      norm_num
    obtain ⟨c, hc, hgc⟩ :=
      intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hg_cont.continuousOn h0_mem
    have hFc : F (e c) = e 0 := by
      ext i
      rw [Fin.eq_zero i, he_apply]
      exact hgc
    have hec : e c = e 1 := hF_inj (hFc.trans hF1.symm)
    have hc_eq : c = 1 := by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) hec
      simpa [e] using h0
    linarith [hc.2]

private lemma sep_le_two_mul_net {d : ℕ} (hd : 1 ≤ d) {r R : ℝ} (hr : 0 < r)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_sep : Metric.IsSeparatedBy r A)
    (hA_cov : Metric.thicken R A = Set.univ) : r ≤ 2 * R := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, -⟩ :=
    Metric.mem_thicken.mp (hA_cov ▸ Set.mem_univ (0 : EuclideanSpace ℝ (Fin d)))
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
  let x : EuclideanSpace ℝ (Fin d) := a + (r / 2) • e₀
  obtain ⟨b, hb, hxb⟩ := Metric.mem_thicken.mp (hA_cov ▸ Set.mem_univ x)
  have hxa : dist x a = r / 2 := by
    have hsub : x - a = (r / 2) • e₀ := by dsimp [x]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), he₀_norm,
      mul_one]
  have hba : b ≠ a := by
    intro heq
    rw [heq, hxa] at hxb
    linarith
  have hsep : r ≤ dist b a := hA_sep hb ha hba
  have htri : dist b a ≤ dist x b + dist x a := by
    rw [dist_comm x b]
    exact dist_triangle b x a
  linarith

private lemma ext_to_lattice_of_separated_net {d : ℕ} (hd : 2 ≤ d) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA_sep : Metric.IsSeparatedBy r A) (hA_cov : Metric.thicken R A = Set.univ)
    {L : ℝ≥0} (hL : 1 ≤ L) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : BiLipschitzOnWith L L f A) :
    let K : ℝ := 16 * max (3 * (d : ℝ) / r) 1
    let M : ℝ := 24 * Real.sqrt d * R ^ 2 * K ^ 3 * (L : ℝ)
    ∃ (Φ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      BiLipschitzWith (Real.toNNReal K) (Real.toNNReal K) Φ ∧
      Function.Bijective Φ ∧
      Φ '' A ⊆ euclideanIntLattice d ∧
      1 ≤ M ∧
      BiLipschitzOnWith (Real.toNNReal M) (Real.toNNReal M) g (euclideanIntLattice d) ∧
      ∀ a ∈ A, g (Φ a) = f a := by
  intro K M
  have hK_ge16 : 16 ≤ K := by
    dsimp [K]
    nlinarith [le_max_right (3 * (d : ℝ) / r) 1]
  have hK_pos : 0 < K := by linarith
  have hK_nn_ge : (1 : ℝ≥0) ≤ Real.toNNReal K :=
    NNReal.coe_le_coe.mp (by rw [NNReal.coe_one, Real.coe_toNNReal K hK_pos.le]; linarith)
  have hsep_le : r ≤ 2 * R := sep_le_two_mul_net (by omega : 1 ≤ d) hr hA_sep hA_cov
  have hKR_ge : 1 ≤ K * R := by
    have hK_div : 48 * (d : ℝ) / r ≤ K := by
      calc 48 * (d : ℝ) / r = 16 * (3 * (d : ℝ) / r) := by ring
        _ ≤ 16 * max (3 * (d : ℝ) / r) 1 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have hmul : 48 * (d : ℝ) * R / r ≤ K * R := by
      calc 48 * (d : ℝ) * R / r = (48 * (d : ℝ) / r) * R := by ring
        _ ≤ K * R := mul_le_mul_of_nonneg_right hK_div hR.le
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h24 : 24 * (d : ℝ) ≤ 48 * (d : ℝ) * R / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    nlinarith
  have hsqrt_ge : 1 ≤ Real.sqrt d := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hd1
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hM_ge : 1 ≤ M := by
    dsimp [M]
    have h1 : 1 ≤ (K * R) ^ 2 := by nlinarith
    have h2 : 1 ≤ K * (L : ℝ) := by nlinarith
    have h3 : 1 ≤ (K * R) ^ 2 * (K * (L : ℝ)) := by nlinarith
    have heq : 24 * Real.sqrt d * R ^ 2 * K ^ 3 * (L : ℝ) =
        24 * Real.sqrt d * ((K * R) ^ 2 * (K * (L : ℝ))) := by ring
    rw [heq]
    nlinarith
  obtain ⟨Φ, hΦ_bi, hΦ_bij, hΦ_sub⟩ := rounding_to_integers hd hr hA_sep
  let eΦ := biLipschitzWith_toEquivEuclidean hΦ_bi
  have heΦ_apply : ∀ x, eΦ x = Φ x := fun _ ↦ rfl
  have hmaps : Set.MapsTo eΦ.symm (Φ '' A) A := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← heΦ_apply a, eΦ.symm_apply_apply]
    exact ha
  have hg₀_bi : BiLipschitzOnWith (Real.toNNReal K * L) (Real.toNNReal K * L)
      (f ∘ eΦ.symm) (Φ '' A) := by
    have h := biLipschitzOnWith_comp_biLipschitzWith hf
      (biLipschitzWith_symm_euclidean hΦ_bi) hmaps
    rwa [mul_comm L (Real.toNNReal K)] at h
  have hKL_ge : 1 ≤ Real.toNNReal K * L := by
    calc (1 : ℝ≥0) = 1 * 1 := (one_mul 1).symm
      _ ≤ Real.toNNReal K * L := mul_le_mul' hK_nn_ge hL
  have hY_cov : Metric.thicken (K * R) (Φ '' A) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨a, ha, hxa⟩ := Metric.mem_thicken.mp (hA_cov ▸ Set.mem_univ (eΦ.symm y))
    refine Metric.mem_thicken.mpr ⟨Φ a, ⟨a, ha, rfl⟩, ?_⟩
    have hΦ_lip : dist (Φ (eΦ.symm y)) (Φ a) ≤ (Real.toNNReal K : ℝ) * dist (eΦ.symm y) a :=
      hΦ_bi.lipschitzWith.dist_le_mul (eΦ.symm y) a
    rw [← heΦ_apply (eΦ.symm y), eΦ.apply_symm_apply, Real.coe_toNNReal K hK_pos.le] at hΦ_lip
    exact hΦ_lip.trans (mul_le_mul_of_nonneg_left hxa hK_pos.le)
  obtain ⟨g, hg_bi, hg_eq⟩ := ext_to_lattice hd hKL_ge hΦ_sub hg₀_bi hKR_ge hY_cov
  have hcoe_KL : ((Real.toNNReal K * L : ℝ≥0) : ℝ) = K * (L : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal K hK_pos.le]
  have hM_eq : 24 * (K * R) ^ 2 * ((Real.toNNReal K * L : ℝ≥0) : ℝ) * Real.sqrt d = M := by
    rw [hcoe_KL]
    dsimp [M]
    ring
  have hupper_le : 4 * (K * R) * ((Real.toNNReal K * L : ℝ≥0) : ℝ) ≤ M := by
    rw [hcoe_KL]
    have hfactor : 4 * (K * R) * (K * (L : ℝ)) ≤
        24 * Real.sqrt d * (K * R) * ((K * R) * K * (L : ℝ)) := by
      have h4 : 4 ≤ 24 * Real.sqrt d * (K * R) := by nlinarith
      have hnonneg : 0 ≤ (K * R) * K * (L : ℝ) := by positivity
      calc 4 * (K * R) * (K * (L : ℝ)) = 4 * ((K * R) * K * (L : ℝ)) := by ring
        _ ≤ 24 * Real.sqrt d * (K * R) * ((K * R) * K * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right h4 hnonneg
    calc 4 * (K * R) * (K * (L : ℝ))
      _ ≤ 24 * Real.sqrt d * (K * R) * ((K * R) * K * (L : ℝ)) := hfactor
      _ = M := by dsimp [M]; ring
  have hg_bi' :
      BiLipschitzOnWith (Real.toNNReal M) (Real.toNNReal M) g (euclideanIntLattice d) := by
    rw [hM_eq] at hg_bi
    exact hg_bi.mono_consts le_rfl (Real.toNNReal_le_toNNReal hupper_le)
  refine ⟨Φ, g, hΦ_bi, hΦ_bij, hΦ_sub, hM_ge, hg_bi', fun a ha ↦ ?_⟩
  rw [hg_eq ⟨a, ha, rfl⟩]
  dsimp [Function.comp]
  rw [← heΦ_apply a, eΦ.symm_apply_apply]

/-- Qualitative equivalence for all `d : ℕ`: every `L`-bi-Lipschitz map
(`L ≥ 1`) on `euclideanIntLattice d` admits a global bi-Lipschitz extension to
`EuclideanSpace ℝ (Fin d)` if and only if every `L`-bi-Lipschitz map on any discrete net
`A ⊆ EuclideanSpace ℝ (Fin d)` admits a global bi-Lipschitz extension. -/
theorem zd_equiv (d : ℕ) :
    (∀ (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0), 1 ≤ L →
      BiLipschitzOnWith L L f (euclideanIntLattice d) →
      ∃ (K : ℝ≥0), 1 ≤ K ∧ ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        BiLipschitzWith K K F ∧ Set.EqOn F f (euclideanIntLattice d)) ↔
    (∀ (A : Set (EuclideanSpace ℝ (Fin d))), Metric.IsDiscreteNet A →
      ∀ (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0), 1 ≤ L →
        BiLipschitzOnWith L L f A →
        ∃ (K : ℝ≥0), 1 ≤ K ∧ ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          BiLipschitzWith K K F ∧ Set.EqOn F f A) := by
  refine ⟨fun h_zd ↦ ?_, fun h_net f L hL hf ↦
    h_net (euclideanIntLattice d) (isDiscreteNet_intLattice d) f L hL hf⟩
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd_eq : d = 0 := by omega
    subst hd_eq
    intro A _ f _ _ _
    refine ⟨1, le_rfl, fun _ ↦ 0, ?_, fun x _ ↦ ?_⟩
    · refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
      have hxy : x = y := by ext i; exact Fin.elim0 i
      simp [hxy]
    · ext i; exact Fin.elim0 i
  · obtain ⟨f₀, hf₀_bi, hf₀_no⟩ := exists_biLipschitzOn_intLattice_one_no_ext
    obtain ⟨K, _, F, hF_bi, hF_eq⟩ := h_zd f₀ 2 (by norm_num) hf₀_bi
    exact False.elim (hf₀_no F hF_bi.continuous hF_bi.injective hF_eq)
  · intro A hA f L hL hf
    rcases hA with ⟨⟨R, hR, hA_cov⟩, ⟨r, hr, hA_sep⟩⟩
    let K : ℝ := 16 * max (3 * (d : ℝ) / r) 1
    let M : ℝ := 24 * Real.sqrt d * R ^ 2 * K ^ 3 * (L : ℝ)
    obtain ⟨Φ, g, hΦ_bi, _, hΦ_sub, hM_ge, hg_bi, hg_eq⟩ :=
      ext_to_lattice_of_separated_net hd2 hr hR hA_sep hA_cov hL hf
    have hL'_ge : (1 : ℝ≥0) ≤ Real.toNNReal M := NNReal.coe_le_coe.mp
      (by rw [NNReal.coe_one, Real.coe_toNNReal M (by linarith)]; exact hM_ge)
    obtain ⟨K', hK', G, hG_bi, hG_eq⟩ := h_zd g (Real.toNNReal M) hL'_ge hg_bi
    have hK_ge1 : (1 : ℝ≥0) ≤ Real.toNNReal K := by
      refine NNReal.coe_le_coe.mp ?_
      have hK_ge16 : 16 ≤ K := by dsimp [K]; nlinarith [le_max_right (3 * (d : ℝ) / r) 1]
      rw [NNReal.coe_one, Real.coe_toNNReal K (by linarith)]
      linarith
    refine ⟨Real.toNNReal K * K', ?_, G ∘ Φ, ?_, fun a ha ↦ ?_⟩
    · calc (1 : ℝ≥0) = 1 * 1 := (one_mul 1).symm
        _ ≤ Real.toNNReal K * K' := mul_le_mul' hK_ge1 hK'
    · have hcomp := hG_bi.comp hΦ_bi
      rwa [mul_comm K' (Real.toNNReal K)] at hcomp
    · change G (Φ a) = f a
      rw [hG_eq (hΦ_sub ⟨a, ha, rfl⟩), hg_eq a ha]

/-- Quantitative form of `\label{thm:Zd_equiv}` for `1 ≤ d`: if every `L`-bi-Lipschitz map on
`euclideanIntLattice d` (`L ≥ 1`) extends to a `C_d L`-bi-Lipschitz map on
`EuclideanSpace ℝ (Fin d)` (with `1 ≤ C_d t` for `t ≥ 1`), then every `L`-bi-Lipschitz map on an
`r`-separated `R`-net `A` (`0 < r`, `0 < R`, `1 ≤ L`) extends to a `B`-bi-Lipschitz map on
`EuclideanSpace ℝ (Fin d)` with `K := 16 * max (3 * d / r) 1` and
`B := K * C_d (24 * √d * R ^ 2 * K ^ 3 * L)`. -/
theorem zd_equiv_quant {d : ℕ} (hd : 1 ≤ d) (C_d : ℝ → ℝ)
    (hC_ge : ∀ t ≥ 1, 1 ≤ C_d t)
    (h_zd : ∀ (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0), 1 ≤ L →
      BiLipschitzOnWith L L g (euclideanIntLattice d) →
      ∃ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        BiLipschitzWith (Real.toNNReal (C_d L)) (Real.toNNReal (C_d L)) G ∧
        Set.EqOn G g (euclideanIntLattice d))
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA_sep : Metric.IsSeparatedBy r A) (hA_cov : Metric.thicken R A = Set.univ)
    {L : ℝ≥0} (hL : 1 ≤ L) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : BiLipschitzOnWith L L f A) :
    ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (let K : ℝ := 16 * max (3 * (d : ℝ) / r) 1
       let B : ℝ≥0 := Real.toNNReal (K * C_d (24 * Real.sqrt d * R ^ 2 * K ^ 3 * L))
       BiLipschitzWith B B F ∧ Set.EqOn F f A) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · obtain ⟨f₀, hf₀_bi, hf₀_no⟩ := exists_biLipschitzOn_intLattice_one_no_ext
    obtain ⟨G, hG_bi, hG_eq⟩ := h_zd f₀ 2 (by norm_num) hf₀_bi
    exact False.elim (hf₀_no G hG_bi.continuous hG_bi.injective hG_eq)
  · let K : ℝ := 16 * max (3 * (d : ℝ) / r) 1
    let M : ℝ := 24 * Real.sqrt d * R ^ 2 * K ^ 3 * (L : ℝ)
    obtain ⟨Φ, g, hΦ_bi, _, hΦ_sub, hM_ge, hg_bi, hg_eq⟩ :=
      ext_to_lattice_of_separated_net hd2 hr hR hA_sep hA_cov hL hf
    have hL'_ge : (1 : ℝ≥0) ≤ Real.toNNReal M := NNReal.coe_le_coe.mp
      (by rw [NNReal.coe_one, Real.coe_toNNReal M (by linarith)]; exact hM_ge)
    obtain ⟨G, hG_bi, hG_eq⟩ := h_zd g (Real.toNNReal M) hL'_ge hg_bi
    have hL'_coe : ((Real.toNNReal M : ℝ≥0) : ℝ) = M := Real.coe_toNNReal M (by linarith)
    rw [hL'_coe] at hG_bi
    have hC_nonneg : 0 ≤ C_d M := zero_le_one.trans (hC_ge M hM_ge)
    have hmul2 : Real.toNNReal (C_d M) * Real.toNNReal K = Real.toNNReal (K * C_d M) := by
      rw [← Real.toNNReal_mul hC_nonneg, mul_comm]
    have hmul1 : Real.toNNReal K * Real.toNNReal (C_d M) = Real.toNNReal (K * C_d M) := by
      rw [mul_comm, hmul2]
    refine ⟨G ∘ Φ, ?_, fun a ha ↦ ?_⟩
    · have hcomp := hG_bi.comp hΦ_bi
      rwa [hmul1, hmul2] at hcomp
    · change G (Φ a) = f a
      rw [hG_eq (hΦ_sub ⟨a, ha, rfl⟩), hg_eq a ha]

end ZdEquiv

end Papers.arxiv_2507_22007
