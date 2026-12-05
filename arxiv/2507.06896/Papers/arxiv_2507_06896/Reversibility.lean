module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06896.Defs
public import Papers.arxiv_2507_06896.ReversibilityBase
public import Papers.arxiv_2507_06896.ReversibilitySurj

/-!
# Reversibility of One-Dimensional Non-Uniform Cellular Automata

This module formalizes Lemma 1 (`lemma_inj`) and Theorem 1 (`unif_revers_fin`) from Section 3 of
`samplepaper.tex` (`arXiv:2507.06896`) strictly under standard Lean
axioms, and re-exports `unif_revers_unif` (`ReversibilityBase`) and
`surjective_of_recurrent_of_injective` (`ReversibilitySurj`) (Example 1 is formalized in
`Papers.arxiv_2507_06896.ReversibilityExample`).

* `Papers.arxiv_2507_06896.lemma_inj`: every injective 1D NUCA with a uniformly recurrent rule
  distribution is stably injective.
* `Papers.arxiv_2507_06896.surjective_of_recurrent_of_injective`: every spatially recurrent,
  injective 1D NUCA over a finite alphabet is surjective.
* `Papers.arxiv_2507_06896.unif_revers_fin`: every injective 1D NUCA over a finite alphabet
  with a uniformly recurrent rule distribution is reversible.
* `Papers.arxiv_2507_06896.unif_revers_unif`: the inverse rule distribution of a reversible
  1D NUCA with a uniformly recurrent rule distribution is uniformly recurrent when the inverse
  rule set has no distinct identical rules.

## Source correspondence

Corresponds to `samplepaper.tex` (`arXiv:2507.06896`, Section 3).
-/

public section

namespace Papers.arxiv_2507_06896

open Topology
open scoped Papers.arxiv_2507_06896

/-! ### Lemma 1 and Theorem 1 -/

private lemma globalTransition_apply_of_rule_eq {S : Type*}
    {θ₁ θ₂ : ℤ → GradedLocalRule S} {x : ℤ} (hθ : θ₁ x = θ₂ x) (c : ℤ → S) :
    globalTransition θ₁ c x = globalTransition θ₂ c x := by
  rw [globalTransition_apply, globalTransition_apply]
  exact congrArg (fun f : GradedLocalRule S ↦ f.rule (Dynamics.twoSidedWindow f.radius c x)) hθ

private lemma orbitClosure_mem_copy {S : Type*}
    {θ φ : ℤ → GradedLocalRule S} (hφ : φ ∈ orbitClosure θ) (D : Finset ℤ) :
    ∃ m : ℤ, ∀ z ∈ D, φ z = θ (z + m) := by
  let U : Set (ℤ → GradedLocalRule S) := {ψ | ∀ z ∈ D, ψ z = φ z}
  have hUopen : IsOpen U := by
    have hUeq : U = ⋂ z ∈ D, (fun ψ : ℤ → GradedLocalRule S ↦ ψ z) ⁻¹' {φ z} := by
      ext ψ
      simp [U]
    rw [hUeq]
    exact D.finite_toSet.isOpen_biInter fun z _ ↦
      (isOpen_discrete {φ z}).preimage (continuous_apply z)
  have hφU : φ ∈ U := fun _ _ ↦ rfl
  obtain ⟨ψ, hψU, k, hk⟩ := mem_closure_iff.1 hφ U hUopen hφU
  refine ⟨k, fun z hz ↦ ?_⟩
  have h1 := hψU z hz
  have h2 := congrFun hk z
  simp only [intShift_apply] at h2
  rw [← h1, ← h2]

private lemma orbitClosure_radius_le {S : Type*}
    {ℛ : RuleSet S} {θ φ : ℤ → GradedLocalRule S}
    (hθ : ∀ x : ℤ, θ x ∈ ℛ) (hφ : φ ∈ orbitClosure θ) (x : ℤ) :
    (φ x).radius ≤ maxRadius ℛ := by
  obtain ⟨m, hm⟩ := orbitClosure_mem_copy hφ {x}
  rw [hm x (Finset.mem_singleton_self x)]
  exact radius_le_maxRadius (hθ (x + m))

private lemma exists_limit_pair_eq_transition {S : Type*} [Finite S]
    [TopologicalSpace S] [DiscreteTopology S]
    (θSeq : ℕ → ℤ → GradedLocalRule S) (θLim : ℤ → GradedLocalRule S)
    (cSeq eSeq : ℕ → ℤ → S) (a b : ℤ)
    (hθlim : ∀ x : ℤ, ∀ᶠ n in Filter.atTop, θSeq n x = θLim x)
    (hdiff : ∀ n : ℕ, ∃ i ∈ Finset.Icc a b, cSeq n i ≠ eSeq n i)
    (heq : ∀ n : ℕ, ∀ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      globalTransition (θSeq n) (cSeq n) z = globalTransition (θSeq n) (eSeq n) z) :
    ∃ c'' e'' : ℤ → S,
      (∃ i ∈ Finset.Icc a b, c'' i ≠ e'' i) ∧
      globalTransition θLim c'' = globalTransition θLim e'' := by
  have : CompactSpace S := Finite.compactSpace
  obtain ⟨⟨c'', e''⟩, _, sub, hsub_mono, hsub_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n ↦ (cSeq n, eSeq n)) (fun _ ↦ Set.mem_univ _)
  have hc_lim : Filter.Tendsto (fun n ↦ cSeq (sub n)) Filter.atTop (𝓝 c'') :=
    continuous_fst.continuousAt.tendsto.comp hsub_lim
  have he_lim : Filter.Tendsto (fun n ↦ eSeq (sub n)) Filter.atTop (𝓝 e'') :=
    continuous_snd.continuousAt.tendsto.comp hsub_lim
  refine ⟨c'', e'', ?_, ?_⟩
  · have hev : ∀ᶠ n in Filter.atTop,
        ∀ i ∈ Finset.Icc a b, cSeq (sub n) i = c'' i ∧ eSeq (sub n) i = e'' i := by
      rw [Filter.eventually_all_finset]
      intro i _
      have hci : ∀ᶠ n in Filter.atTop, cSeq (sub n) i = c'' i := by
        have h1 := (continuous_apply i).continuousAt.tendsto.comp hc_lim
        rwa [nhds_discrete, Filter.tendsto_pure] at h1
      have hei : ∀ᶠ n in Filter.atTop, eSeq (sub n) i = e'' i := by
        have h1 := (continuous_apply i).continuousAt.tendsto.comp he_lim
        rwa [nhds_discrete, Filter.tendsto_pure] at h1
      exact hci.and hei
    obtain ⟨N, hN⟩ := hev.exists
    obtain ⟨i, hi, hne⟩ := hdiff (sub N)
    obtain ⟨hci, hei⟩ := hN i hi
    refine ⟨i, hi, ?_⟩
    rw [← hci, ← hei]
    exact hne
  · funext x
    have hθ_sub : ∀ᶠ n in Filter.atTop, θSeq (sub n) x = θLim x :=
      hsub_mono.tendsto_atTop.eventually (hθlim x)
    have hbox_sub : ∀ᶠ n in Filter.atTop, x ∈ Finset.Icc (-(sub n : ℤ)) (sub n : ℤ) := by
      refine (Filter.eventually_ge_atTop x.natAbs).mono fun n hn ↦ ?_
      have hsub_ge : n ≤ sub n := hsub_mono.id_le n
      rw [Finset.mem_Icc]
      omega
    have hev_eq : ∀ᶠ n in Filter.atTop,
        globalTransition θLim (cSeq (sub n)) x = globalTransition θLim (eSeq (sub n)) x := by
      filter_upwards [hθ_sub, hbox_sub] with n hθn hxn
      rw [← globalTransition_apply_of_rule_eq hθn (cSeq (sub n)),
        ← globalTransition_apply_of_rule_eq hθn (eSeq (sub n))]
      exact heq (sub n) x hxn
    have hlim1 : Filter.Tendsto (fun n ↦ globalTransition θLim (cSeq (sub n)) x)
        Filter.atTop (𝓝 (globalTransition θLim c'' x)) :=
      ((continuous_apply x).comp (continuous_globalTransition θLim)).continuousAt.tendsto.comp
        hc_lim
    have hlim2 : Filter.Tendsto (fun n ↦ globalTransition θLim (eSeq (sub n)) x)
        Filter.atTop (𝓝 (globalTransition θLim e'' x)) :=
      ((continuous_apply x).comp (continuous_globalTransition θLim)).continuousAt.tendsto.comp
        he_lim
    exact tendsto_nhds_unique (hlim1.congr' hev_eq) hlim2

/-- If `θ` is a uniformly recurrent rule distribution over a finite rule set `ℛ` and `H_θ` is
injective, then `H_θ` is stably injective (every `φ` in the orbit closure of `θ` induces an
injective global transition function). -/
theorem lemma_inj {S : Type*} [Finite S]
    (ℛ : RuleSet S) (θ : ℤ → GradedLocalRule S) (hθ : ∀ x : ℤ, θ x ∈ ℛ)
    (hur : IsUniformlyRecurrent θ) (hinj : Function.Injective (globalTransition θ)) :
    IsStablyInjective θ := by
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  intro φ hφ c' e' hce
  by_contra hne
  let r : ℕ := maxRadius ℛ
  have hθr : ∀ z : ℤ, (θ z).radius ≤ r := fun z ↦ radius_le_maxRadius (hθ z)
  have hφr : ∀ z : ℤ, (φ z).radius ≤ r := orbitClosure_radius_le hθ hφ
  have hpre : ∀ u v : ℤ → S,
      (∃ a b : ℤ, ∀ z ∉ Finset.Icc a b, u z = v z) →
      globalTransition φ u = globalTransition φ v → u = v := by
    intro u v ⟨a, b, hab⟩ huv
    let D := Finset.Icc (a - (r : ℤ)) (b + (r : ℤ))
    obtain ⟨m, hm⟩ := orbitClosure_mem_copy hφ D
    have hshift_eq : globalTransition θ (intShift (-m) u) =
        globalTransition θ (intShift (-m) v) := by
      funext z
      by_cases hzD : z - m ∈ D
      · have hrule : θ z = intShift (-m) φ z := by
          simp only [intShift_apply]
          have h1 := hm (z - m) hzD
          have h2 : z - m + m = z := by omega
          rw [h2] at h1
          exact h1.symm
        rw [globalTransition_apply_of_rule_eq hrule, globalTransition_apply_of_rule_eq hrule]
        have h1 := congrFun (intShift_globalTransition (-m) φ u) z
        have h2 := congrFun (intShift_globalTransition (-m) φ v) z
        rw [← h1, ← h2]
        simp only [intShift_apply, huv]
      · refine globalTransition_apply_congr θ fun w hw ↦ ?_
        rw [mem_cellNeighborhood_iff] at hw
        rw [Finset.mem_Icc] at hzD
        simp only [intShift_apply]
        refine hab (w + -m) ?_
        rw [Finset.mem_Icc]
        have := hθr z
        omega
    have h1 := hinj hshift_eq
    funext z
    have h2 := congrFun h1 (z + m)
    simp only [intShift_apply] at h2
    have hz : z + m + -m = z := by omega
    rwa [hz] at h2
  have hdir :
      (∃ k₀ : ℤ, ∀ k ≥ k₀, ∃ i ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), c' (k + i) ≠ e' (k + i)) ∨
      (∃ k₀ : ℤ, ∀ k ≤ k₀, ∃ i ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), c' (k + i) ≠ e' (k + i)) := by
    by_contra hnotdir
    obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hne
    rw [not_or] at hnotdir
    obtain ⟨hnoR, hnoL⟩ := hnotdir
    push Not at hnoR hnoL
    obtain ⟨k₂, hk₂_ge, hk₂_agree⟩ := hnoR z₀
    obtain ⟨k₁, hk₁_le, hk₁_agree⟩ := hnoL z₀
    let w : ℤ → S := fun z ↦ if k₁ ≤ z ∧ z ≤ k₂ then c' z else e' z
    have hw_eq : globalTransition φ w = globalTransition φ e' := by
      funext z
      by_cases hz : k₁ ≤ z ∧ z ≤ k₂
      · rw [← hce]
        refine globalTransition_apply_congr φ fun x hx ↦ ?_
        rw [mem_cellNeighborhood_iff] at hx
        have := hφr z
        dsimp only [w]
        split_ifs with hx_in
        · rfl
        · by_cases hxk₁ : x < k₁
          · have h1 := hk₁_agree (x - k₁) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
            rw [show k₁ + (x - k₁) = x by omega] at h1
            exact h1.symm
          · have h1 := hk₂_agree (x - k₂) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
            rw [show k₂ + (x - k₂) = x by omega] at h1
            exact h1.symm
      · refine globalTransition_apply_congr φ fun x hx ↦ ?_
        rw [mem_cellNeighborhood_iff] at hx
        have := hφr z
        dsimp only [w]
        split_ifs with hx_in
        · by_cases hzk₁ : z < k₁
          · have h1 := hk₁_agree (x - k₁) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
            rw [show k₁ + (x - k₁) = x by omega] at h1
            exact h1
          · have h1 := hk₂_agree (x - k₂) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
            rw [show k₂ + (x - k₂) = x by omega] at h1
            exact h1
        · rfl
    have hwe : w = e' := hpre w e' ⟨k₁, k₂, fun z hz ↦ by
      rw [Finset.mem_Icc] at hz
      dsimp only [w]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hz⟩ hw_eq
    have hwz₀ : w z₀ = e' z₀ := congrFun hwe z₀
    simp only [w, hk₁_le, hk₂_ge, and_self, ↓reduceIte] at hwz₀
    exact hz₀ hwz₀
  have hex_shift : ∀ m : ℕ, ∃ k : ℤ,
      (∀ z ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), intShift k φ z = θ z) ∧
      (∃ i ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        intShift k c' i ≠ intShift k e' i) := by
    intro m
    let I := Finset.Icc (-(m : ℤ)) (m : ℤ)
    obtain ⟨L, _, hunif⟩ := hur I
    rcases hdir with ⟨k₀, hk₀⟩ | ⟨k₀, hk₀⟩
    · obtain ⟨s, hs⟩ := orbitClosure_mem_copy hφ
        (Finset.Icc (k₀ - (m : ℤ)) (k₀ + (L : ℤ) + (m : ℤ)))
      obtain ⟨t, hsub, hcopy⟩ := hunif (k₀ + s)
      refine ⟨t - s, fun z hz ↦ ?_, ?_⟩
      · have hzt := hsub (Finset.mem_map.2 ⟨z, hz, rfl⟩)
        rw [Finset.mem_Icc, addRightEmbedding_apply] at hzt
        have hz' := Finset.mem_Icc.1 hz
        simp only [intShift_apply]
        rw [hs _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
          show z + (t - s) + s = z + t by omega, ← hcopy z hz]
      · obtain ⟨i, hi, hne_i⟩ := hk₀ (t - s) (by
          have h0t := hsub (Finset.mem_map.2 ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩)
          rw [Finset.mem_Icc, addRightEmbedding_apply] at h0t; omega)
        exact ⟨i, hi, by simpa [intShift_apply, add_comm] using hne_i⟩
    · obtain ⟨s, hs⟩ := orbitClosure_mem_copy hφ
        (Finset.Icc (k₀ - (L : ℤ) - (m : ℤ)) (k₀ + (m : ℤ)))
      obtain ⟨t, hsub, hcopy⟩ := hunif (k₀ + s - (L : ℤ))
      refine ⟨t - s, fun z hz ↦ ?_, ?_⟩
      · have hzt := hsub (Finset.mem_map.2 ⟨z, hz, rfl⟩)
        rw [Finset.mem_Icc, addRightEmbedding_apply] at hzt
        have hz' := Finset.mem_Icc.1 hz
        simp only [intShift_apply]
        rw [hs _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
          show z + (t - s) + s = z + t by omega, ← hcopy z hz]
      · obtain ⟨i, hi, hne_i⟩ := hk₀ (t - s) (by
          have h0t := hsub (Finset.mem_map.2 ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩)
          rw [Finset.mem_Icc, addRightEmbedding_apply] at h0t; omega)
        exact ⟨i, hi, by simpa [intShift_apply, add_comm] using hne_i⟩
  choose kSeq hk_agree hk_diff using hex_shift
  obtain ⟨c'', e'', ⟨i, _, hne''⟩, htrans''⟩ :=
    exists_limit_pair_eq_transition
      (fun m ↦ intShift (kSeq m) φ) θ
      (fun m ↦ intShift (kSeq m) c') (fun m ↦ intShift (kSeq m) e')
      (-(r : ℤ)) (r : ℤ)
      (fun x ↦ (Filter.eventually_ge_atTop x.natAbs).mono fun m hm ↦
        hk_agree m x (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      hk_diff
      (fun m z _ ↦ by
        rw [← intShift_globalTransition, ← intShift_globalTransition, hce])
  exact hne'' (congrFun (hinj htrans'') i)

/-- Every injective 1D NUCA over a finite alphabet and finite rule set with a uniformly recurrent
rule distribution is reversible. -/
theorem unif_revers_fin {S : Type*} [Finite S]
    (ℛ : RuleSet S) (θ : ℤ → GradedLocalRule S) (hθ : ∀ x : ℤ, θ x ∈ ℛ)
    (hur : IsUniformlyRecurrent θ) (hinj : Function.Injective (globalTransition θ)) :
    IsReversible θ := by
  by_cases hne : Nonempty S
  · obtain ⟨s₀⟩ := hne
    let _ : Fintype S := Fintype.ofFinite S
    let : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    have hstab : IsStablyInjective θ := lemma_inj ℛ θ hθ hur hinj
    have hsurj : Function.Surjective (globalTransition θ) :=
      surjective_of_recurrent_of_injective ℛ θ hθ hur.isSpatiallyRecurrent hinj
    have hunif_radius : ∃ R : ℕ, ∀ (k : ℤ) (c e : ℤ → S),
        (∀ z ∈ Finset.Icc (k - (R : ℤ)) (k + (R : ℤ)),
          globalTransition θ c z = globalTransition θ e z) →
        c k = e k := by
      by_contra hnoR
      push Not at hnoR
      choose kSeq cSeq eSeq hagreeSeq hneSeq using hnoR
      let θSub : ℕ → ℤ → ℛ := fun R x ↦ ⟨θ (x + kSeq R), hθ (x + kSeq R)⟩
      have : CompactSpace ℛ := Finite.compactSpace
      obtain ⟨θLim₀, _, sub₀, hsub₀_mono, hsub₀_lim⟩ :=
        isCompact_univ.tendsto_subseq (x := θSub) (fun _ ↦ Set.mem_univ _)
      let θLim : ℤ → GradedLocalRule S := fun x ↦ (θLim₀ x).1
      have hθLim_mem : θLim ∈ orbitClosure θ := by
        rw [orbitClosure_def, mem_closure_iff]
        intro U hU hθU
        have hcont : Continuous (fun ψ : ℤ → ℛ ↦ (fun x : ℤ ↦ (ψ x).1)) :=
          continuous_pi fun x ↦ continuous_subtype_val.comp (continuous_apply x)
        obtain ⟨N, hN⟩ :=
          ((hcont.continuousAt.tendsto.comp hsub₀_lim).eventually (hU.mem_nhds hθU)).exists
        refine ⟨fun x ↦ (θSub (sub₀ N) x).1, hN, ?_⟩
        rw [orbit_def]
        exact ⟨kSeq (sub₀ N), rfl⟩
      have hθLim_ev : ∀ x : ℤ, ∀ᶠ n in Filter.atTop, intShift (kSeq (sub₀ n)) θ x = θLim x := by
        intro x
        have h1 := (continuous_apply x).continuousAt.tendsto.comp hsub₀_lim
        rw [nhds_discrete, Filter.tendsto_pure] at h1
        exact h1.mono fun n hn ↦ congrArg Subtype.val hn
      obtain ⟨c'', e'', ⟨i, hi, hne''⟩, htrans''⟩ :=
        exists_limit_pair_eq_transition
          (fun n ↦ intShift (kSeq (sub₀ n)) θ) θLim
          (fun n ↦ intShift (kSeq (sub₀ n)) (cSeq (sub₀ n)))
          (fun n ↦ intShift (kSeq (sub₀ n)) (eSeq (sub₀ n)))
          0 0 hθLim_ev
          (fun n ↦ ⟨0, Finset.mem_Icc.2 ⟨le_refl 0, le_refl 0⟩,
            by simpa [intShift_apply] using hneSeq (sub₀ n)⟩)
          (fun n z hz ↦ by
            rw [Finset.mem_Icc] at hz
            have hsub_ge : n ≤ sub₀ n := hsub₀_mono.id_le n
            rw [← intShift_globalTransition, ← intShift_globalTransition, intShift_apply,
              intShift_apply]
            exact hagreeSeq (sub₀ n) (z + kSeq (sub₀ n))
              (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      rw [Finset.mem_Icc] at hi
      have hi0 : i = 0 := by omega
      rw [hi0] at hne''
      exact hne'' (congrFun (hstab θLim hθLim_mem htrans'') 0)
    obtain ⟨R, hR⟩ := hunif_radius
    let Hinv : (ℤ → S) → (ℤ → S) := Function.surjInv hsurj
    let extWin : ℤ → (Fin (2 * R + 1) → S) → (ℤ → S) := fun x w z ↦
      if h : x - (R : ℤ) ≤ z ∧ z ≤ x + (R : ℤ) then
        w ⟨(z - (x - (R : ℤ))).toNat, by omega⟩
      else s₀
    let φ : ℤ → GradedLocalRule S := fun x ↦ ⟨R, fun w ↦ Hinv (extWin x w) x⟩
    classical
    let ℛ₂ : RuleSet S :=
      Finset.univ.image (fun f : LocalRule S R ↦ (⟨R, f⟩ : GradedLocalRule S))
    have hleft : Function.LeftInverse (globalTransition φ) (globalTransition θ) := by
      intro c
      funext x
      let y := globalTransition θ c
      let w := Dynamics.twoSidedWindow R y x
      let c' := Hinv (extWin x w)
      have hagree : ∀ z ∈ Finset.Icc (x - (R : ℤ)) (x + (R : ℤ)),
          globalTransition θ c' z = globalTransition θ c z := by
        intro z hz
        rw [Finset.mem_Icc] at hz
        rw [Function.surjInv_eq hsurj (extWin x w)]
        dsimp only [extWin, w, y]
        rw [dite_eq_left hz, Dynamics.twoSidedWindow_apply]
        congr 1
        dsimp only
        omega
      exact hR x c' c hagree
    exact ⟨ℛ₂, φ,
      fun x ↦ Finset.mem_image.2 ⟨fun w ↦ Hinv (extWin x w) x, Finset.mem_univ _, rfl⟩,
      hleft, fun y ↦ by obtain ⟨c, rfl⟩ := hsurj y; rw [hleft c]⟩
  · have : IsEmpty S := not_nonempty_iff.1 hne
    let f₀ : GradedLocalRule S := ⟨0, fun w ↦ w 0⟩
    exact ⟨{f₀}, fun _ ↦ f₀, fun _ ↦ Finset.mem_singleton_self f₀,
      fun c ↦ False.elim (IsEmpty.false (c 0)),
      fun y ↦ False.elim (IsEmpty.false (y 0))⟩

end Papers.arxiv_2507_06896
