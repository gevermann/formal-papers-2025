module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.SubseqExtraction

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuum `Γ`-Limit Functional and Sequential `Γ`-Liminf Inequality

This module defines the continuum interfacial functional `F^j_∞` (`limitFunctional`) on twisted
phase profiles `TwistedStepProfile (2 * h*) j` and the lifted discrete functional
`renormalizedProfileEnergy` (`F_N`), proves attainment and lower-bound properties of both
functionals, and establishes the Theorem 3.8 `Γ`-liminf lower bound in Definition 3.2 /
`TwistedStepProfile` (`L^1((0, 1])`) and `L^q((0, 1])` (`1 ≤ q`) topologies.

## Main declarations

* `limitFunctional`: continuum anti-phase functional `F^j_∞(r) = ∑ x ∈ r.jumpPoints, φ(Δr(x))`.
* `limitFunctional_ofSingle`, `antiPhaseDensity_le_limitFunctional`: value on single-jump profiles
  and lower bound `φ(j) ≤ F^j_∞(r)`.
* `renormalizedProfileEnergy`, `exists_eq_renormalizedProfileEnergy_of_lt_top`: lifted discrete
  renormalized energy and finite-attainment witness.
* `gamma_liminf_spinSeq`, `gamma_liminf_of_tendsto_Lp`, `renormalizedProfileEnergy_le_liminf`:
  Theorem 3.8 sequential `Γ`-liminf inequalities.

## Source correspondence

* Compiled lines 639–674 of `BraCar.tex` (`arXiv:2503.16230v1`):
  Theorem 3.8 (`F^j_∞` and `Γ`-liminf inequality).

## Formalization Notes

* Uses twisted `1`-periodicity `r(x + 1) = r(x) + j` in `TwistedStepProfile (2 * h*) j` (Erratum
  #3), ensuring `∑ x ∈ r.jumpPoints, r.jumpSize x = j` (`twisted_jump_sum_eq`).
-/

public section

namespace Papers.arxiv_2503_16230

open Filter MeasureTheory Set
open scoped Topology

/-! ### Limit interfacial functional `F^j_∞` and lifted discrete functional `F_N` -/

/-- Continuum limit functional `F^j_∞(r) = ∑ x ∈ r.jumpPoints, φ(Δr(x))` on
`TwistedStepProfile (2 * hStar) j`, where the twisted `1`-periodicity enforces
`∑ x ∈ r.jumpPoints, r.jumpSize x = j`. -/
noncomputable def limitFunctional (p J : ℝ) (hStar : ℕ) [NeZero hStar]
    (j : ZMod (2 * hStar)) (r : TwistedStepProfile (2 * hStar) j) : EReal :=
  ((∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x) : ℝ) : EReal)

/-- Unfolding lemma for `limitFunctional`. -/
theorem limitFunctional_def (p J : ℝ) (hStar : ℕ) [NeZero hStar]
    (j : ZMod (2 * hStar)) (r : TwistedStepProfile (2 * hStar) j) :
    limitFunctional p J hStar j r =
      ((∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x) : ℝ) : EReal) := by
  rfl

/-- Every `r : TwistedStepProfile (2 * hStar) j` automatically satisfies the total-jump condition
`∑ x ∈ r.jumpPoints, r.jumpSize x = j`. -/
theorem limitFunctional_jump_sum_eq {hStar : ℕ} [NeZero hStar] (j : ZMod (2 * hStar))
    (r : TwistedStepProfile (2 * hStar) j) :
    (∑ x ∈ r.jumpPoints, r.jumpSize x) = j :=
  twisted_jump_sum_eq r

/-- Nonnegativity of `limitFunctional`. -/
theorem limitFunctional_nonneg {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} (r : TwistedStepProfile (2 * hStar) j) :
    0 ≤ limitFunctional p J hStar j r := by
  rw [limitFunctional_def, EReal.coe_nonneg]
  exact Finset.sum_nonneg fun x _ ↦ antiPhaseDensity_nonneg hp hregime hmin (r.jumpSize x)

/-- Finiteness of `limitFunctional` on `TwistedStepProfile (2 * hStar) j`. -/
theorem limitFunctional_ne_top (p J : ℝ) {hStar : ℕ} [NeZero hStar]
    {j : ZMod (2 * hStar)} (r : TwistedStepProfile (2 * hStar) j) :
    limitFunctional p J hStar j r ≠ ⊤ := by
  rw [limitFunctional_def]
  exact EReal.coe_ne_top _

/-- Lower bound `φ(j) ≤ F^j_∞(r)` by finite-sum subadditivity of `φ`. -/
theorem antiPhaseDensity_le_limitFunctional {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} (r : TwistedStepProfile (2 * hStar) j) :
    (antiPhaseDensity p J hStar j : EReal) ≤ limitFunctional p J hStar j r := by
  rw [limitFunctional_def, EReal.coe_le_coe_iff]
  exact (le_of_eq (congrArg _ (twisted_jump_sum_eq r).symm)).trans
    (antiPhaseDensity_sum_le hp hJ hregime huniq r.jumpPoints r.jumpSize)

/-- Value of `limitFunctional` on the single-step profile `TwistedStepProfile.ofSingle`. -/
theorem limitFunctional_ofSingle {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h)
    (j v : ZMod (2 * hStar)) :
    limitFunctional p J hStar j (TwistedStepProfile.ofSingle (2 * hStar) j v) =
      (antiPhaseDensity p J hStar j : EReal) := by
  let r := TwistedStepProfile.ofSingle (2 * hStar) j v
  have hsub : r.jumpPoints ⊆ {1} := by
    refine (r.jumpPoints_subset_steps (steps := [(1, v)])
      (by simp [isValidSteps_def]) fun x hx ↦ ?_).trans (by simp)
    rw [TwistedStepProfile.ofSingle_apply_Ioc _ _ hx, evalSteps_cons,
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx.2)]
  have hj1 : r.jumpSize 1 = j := by
    have hr1 : r.toFun 1 = v :=
      TwistedStepProfile.ofSingle_apply_Ioc j v ⟨zero_lt_one, le_rfl⟩
    have hright1 : r.rightLim 1 = v + j :=
      r.rightLim_eq_of_eventually zero_lt_one fun y hy1 hy2 ↦ by
        have hy_sub : y - 1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [show y = (y - 1) + 1 by ring, r.twist_add_one,
          TwistedStepProfile.ofSingle_apply_Ioc j v hy_sub]
    rw [TwistedStepProfile.jumpSize_apply, hright1, hr1]
    ring
  rw [limitFunctional_def]
  congr 1
  by_cases hj0 : j = 0
  · subst hj0
    have hempty : r.jumpPoints = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hx1 : x = 1 := Finset.mem_singleton.mp (hsub hx)
      subst hx1
      have hne := ((r.mem_jumpPoints_iff 1).mp hx).2
      have h0 : r.jumpSize 1 = 0 := hj1
      rw [TwistedStepProfile.jumpSize_apply, sub_eq_zero] at h0
      exact hne h0
    rw [hempty, Finset.sum_empty, antiPhaseDensity_zero hp hregime hmin]
  · have hmem1 : (1 : ℝ) ∈ r.jumpPoints := by
      rw [r.mem_jumpPoints_iff]
      refine ⟨⟨zero_lt_one, le_rfl⟩, ?_⟩
      intro hEq
      have h0 : r.jumpSize 1 = 0 := by rw [TwistedStepProfile.jumpSize_apply, hEq, sub_self]
      exact hj0 (hj1.symm.trans h0)
    have hset : r.jumpPoints = {1} := Finset.Subset.antisymm hsub
      (Finset.singleton_subset_iff.mpr hmem1)
    rw [hset, Finset.sum_singleton, hj1]

/-- Discrete renormalized energy lifted to `TwistedStepProfile (2 * hStar) j`: equals the minimum
of `renormalizedEnergy N p J hStar σ` over all spin states `σ` with `phaseProfile hStar σ = r`,
and `⊤` when no spin state realizes `r`. -/
noncomputable def renormalizedProfileEnergy (N : ℕ) [NeZero N] (p J : ℝ) (hStar : ℕ) [NeZero hStar]
    {j : ZMod (2 * hStar)} (hN : (N : ZMod (2 * hStar)) = j)
    (r : TwistedStepProfile (2 * hStar) j) : EReal :=
  ⨅ (σ : ZMod N → Bool) (_ : (phaseProfile hStar σ).castTwist hN = r),
    (renormalizedEnergy N p J hStar σ : EReal)

/-- Unfolding lemma for `renormalizedProfileEnergy`. -/
theorem renormalizedProfileEnergy_def (N : ℕ) [NeZero N] (p J : ℝ) (hStar : ℕ) [NeZero hStar]
    {j : ZMod (2 * hStar)} (hN : (N : ZMod (2 * hStar)) = j)
    (r : TwistedStepProfile (2 * hStar) j) :
    renormalizedProfileEnergy N p J hStar hN r =
      ⨅ (σ : ZMod N → Bool) (_ : (phaseProfile hStar σ).castTwist hN = r),
        (renormalizedEnergy N p J hStar σ : EReal) := by
  rfl

/-- Nonnegativity of `renormalizedProfileEnergy` in the modulated-phase regime. -/
theorem renormalizedProfileEnergy_nonneg {N : ℕ} [NeZero N] {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} (hN : (N : ZMod (2 * hStar)) = j)
    (r : TwistedStepProfile (2 * hStar) j) :
    0 ≤ renormalizedProfileEnergy N p J hStar hN r := by
  have : NeZero (2 * hStar) := ⟨by have := NeZero.ne hStar; omega⟩
  rw [renormalizedProfileEnergy_def]
  refine le_iInf fun σ ↦ le_iInf fun _ ↦ ?_
  exact EReal.coe_nonneg.mpr ((minRenormalizedEnergy_nonneg hp hregime hmin N).trans
    (minRenormalizedEnergy_le N p J hStar σ))

/-- Exact attainment of `renormalizedProfileEnergy N p J hStar hN r` by a spin state `σ` whenever
the value is strictly less than `⊤`. -/
theorem exists_eq_renormalizedProfileEnergy_of_lt_top {N : ℕ} [NeZero N] {p J : ℝ}
    {hStar : ℕ} [NeZero hStar] {j : ZMod (2 * hStar)} {hN : (N : ZMod (2 * hStar)) = j}
    {r : TwistedStepProfile (2 * hStar) j}
    (hlt : renormalizedProfileEnergy N p J hStar hN r < ⊤) :
    ∃ σ : ZMod N → Bool,
      have : NeZero (2 * hStar) := ⟨by have := NeZero.ne hStar; omega⟩
      (phaseProfile hStar σ).castTwist hN = r ∧
      (renormalizedEnergy N p J hStar σ : EReal) = renormalizedProfileEnergy N p J hStar hN r := by
  classical
  have : NeZero (2 * hStar) := ⟨by have := NeZero.ne hStar; omega⟩
  let S : Finset (ZMod N → Bool) :=
    Finset.univ.filter fun σ : ZMod N → Bool ↦ (phaseProfile hStar σ).castTwist hN = r
  have hne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hnone : ∀ σ : ZMod N → Bool, (phaseProfile hStar σ).castTwist hN ≠ r := fun σ hσ ↦ by
      have : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩
      rw [h0] at this
      simp at this
    have htop : renormalizedProfileEnergy N p J hStar hN r = ⊤ := by
      rw [renormalizedProfileEnergy_def]
      refine iInf_eq_top.mpr fun σ ↦ iInf_eq_top.mpr fun hσ ↦ (hnone σ hσ).elim
    exact hlt.ne htop
  obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ :=
    S.exists_min_image (fun σ : ZMod N → Bool ↦ renormalizedEnergy N p J hStar σ) hne
  have hσ₀_eq : (phaseProfile hStar σ₀).castTwist hN = r := (Finset.mem_filter.mp hσ₀_mem).2
  refine ⟨σ₀, hσ₀_eq, le_antisymm ?_ ?_⟩
  · rw [renormalizedProfileEnergy_def]
    refine le_iInf fun σ ↦ le_iInf fun hσ ↦ EReal.coe_le_coe_iff.mpr ?_
    exact hσ₀_min σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩)
  · rw [renormalizedProfileEnergy_def]
    exact iInf₂_le σ₀ hσ₀_eq

/-- The global infimum of `renormalizedProfileEnergy N p J hStar hN` equals
`(minRenormalizedEnergy N p J hStar : EReal)`. -/
theorem iInf_renormalizedProfileEnergy_eq_minRenormalizedEnergy (N : ℕ) [NeZero N] (p J : ℝ)
    (hStar : ℕ) [NeZero hStar] {j : ZMod (2 * hStar)} (hN : (N : ZMod (2 * hStar)) = j) :
    (⨅ r, renormalizedProfileEnergy N p J hStar hN r) =
      (minRenormalizedEnergy N p J hStar : EReal) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ₀, hσ₀⟩ := exists_minRenormalizedEnergy N p J hStar
    let r₀ := (phaseProfile hStar σ₀).castTwist hN
    calc (⨅ r, renormalizedProfileEnergy N p J hStar hN r)
        ≤ renormalizedProfileEnergy N p J hStar hN r₀ := iInf_le _ r₀
      _ ≤ (renormalizedEnergy N p J hStar σ₀ : EReal) := by
          rw [renormalizedProfileEnergy_def]
          exact iInf_le_of_le σ₀ (iInf_le _ rfl)
      _ = (minRenormalizedEnergy N p J hStar : EReal) := by rw [hσ₀]
  · refine le_iInf fun r ↦ ?_
    rw [renormalizedProfileEnergy_def]
    exact le_iInf fun σ ↦ le_iInf fun _ ↦
      EReal.coe_le_coe_iff.mpr (minRenormalizedEnergy_le N p J hStar σ)

/-! ### Sequential `Γ`-liminf inequality (Theorem 3.8 lower bound) -/

/-- Spin-sequence `Γ`-liminf inequality: along any sequence `N m → ∞` with
`(N m : ZMod (2 * hStar)) = j` and spin configurations `σ m` converging to `r` in
`TwistedStepProfile (2 * hStar) j`, `F^j_∞(r) ≤ liminf F_{N m}(σ m)`. -/
theorem gamma_liminf_spinSeq {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j)
    (σ : ∀ m, ZMod (N m) → Bool) {r : TwistedStepProfile (2 * hStar) j}
    (hr : Tendsto (fun m ↦ (phaseProfile hStar (σ m)).castTwist (hN_mod m)) atTop (𝓝 r)) :
    limitFunctional p J hStar j r ≤
      liminf (fun m ↦ (renormalizedEnergy (N m) p J hStar (σ m) : EReal)) atTop := by
  classical
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  have hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h :=
    fun h hh ↦ if heq : h = hStar then heq ▸ le_rfl else (huniq h hh heq).le
  set L : EReal := liminf (fun m ↦ (renormalizedEnergy (N m) p J hStar (σ m) : EReal)) atTop
  by_cases hL_top : L = ⊤
  · rw [hL_top]; exact le_top
  have hL_nonneg : (0 : EReal) ≤ L := by
    refine le_trans ?_ (Filter.liminf_le_liminf (Eventually.of_forall fun m ↦
      EReal.coe_nonneg.mpr ((minRenormalizedEnergy_nonneg hp hregime hmin (N m)).trans
        (minRenormalizedEnergy_le (N m) p J hStar (σ m)))))
    rw [Filter.liminf_const]
  have hL_bot : L ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (by norm_num) hL_nonneg)
  have hL_coe : (L.toReal : EReal) = L := EReal.coe_toReal hL_top hL_bot
  suffices hreal : (∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x)) ≤ L.toReal by
    rw [← hL_coe, limitFunctional_def, EReal.coe_le_coe_iff]
    exact hreal
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let b : ℝ := L.toReal + δ / 2
  have hL_lt : L < (b : EReal) := by
    rw [← hL_coe, EReal.coe_lt_coe_iff]
    dsimp only [b]; linarith
  have hfreq : ∃ᶠ m in atTop,
      (renormalizedEnergy (N m) p J hStar (σ m) : EReal) < (b : EReal) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hL_lt
  obtain ⟨ψ, hψ_mono, hψ_lt⟩ := extraction_of_frequently_atTop hfreq
  have hψ_bd : ∀ k, renormalizedEnergy (N (ψ k)) p J hStar (σ (ψ k)) ≤ b := fun k ↦
    (EReal.coe_lt_coe_iff.mp (hψ_lt k)).le
  have hN_sub_top : Tendsto (fun k ↦ N (ψ k)) atTop atTop :=
    hN_top.comp hψ_mono.tendsto_atTop
  have hr_sub : Tendsto (fun k ↦ (phaseProfile hStar (σ (ψ k))).castTwist (hN_mod (ψ k)))
      atTop (𝓝 r) :=
    hr.comp hψ_mono.tendsto_atTop
  obtain ⟨φ, S, D₀, defects, counts, hS_pos, _, hlen, hD, hM, hdef_bd, hsum, hE,
      hcnt_top, x_lim, j_seg, hx_lim, hj_seg, hjump⟩ :=
    exists_subseq_modulatedBlocks_of_tendsto hp hJ hregime huniq hN_sub_top
      (fun k ↦ hN_mod (ψ k)) (fun k ↦ σ (ψ k)) hr_sub hψ_bd
  obtain ⟨C, hC_pos, hdec⟩ := iterated_decoupling_renormalized hp J hhStar D₀
  let idx0 : Fin S := ⟨0, hS_pos⟩
  let m_min : ℕ → ℕ := fun k ↦
    (Finset.univ.image fun idx : Fin S ↦ (counts k)[idx.val]?.elim 0 id).min'
      (Finset.image_nonempty.mpr ⟨idx0, Finset.mem_univ _⟩)
  have hm_min_ge2 : ∀ k, 2 ≤ m_min k := fun k ↦ by
    refine Finset.le_min' _ _ _ fun v hv ↦ ?_
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hv
    have hidx_c : idx.val < (counts k).length := by rw [(hlen k).2]; exact idx.isLt
    rw [List.getElem?_eq_getElem hidx_c, Option.elim_some, id_eq]
    exact (hM k _ (List.getElem_mem hidx_c)).2
  have hm_min_top : Tendsto m_min atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    have hev_all : ∀ᶠ k in atTop, ∀ idx : Fin S, B ≤ (counts k)[idx.val]?.elim 0 id :=
      Filter.eventually_all.mpr fun idx ↦ (hcnt_top idx).eventually_ge_atTop B
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_all
    refine ⟨k₀, fun k hk ↦ ?_⟩
    refine Finset.le_min' _ _ _ fun v hv ↦ ?_
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hv
    exact hk₀ k hk idx
  have hdec_all : ∀ k, ∃ Ms : List ℕ,
      Ms.length = S ∧
      (∀ M' ∈ Ms, Even M' ∧ (counts k).sum ≤ M') ∧
      |(renormalizedEnergy (modulatedBlocks hStar (defects k) (counts k)).sum p J hStar
          (stateOfBlocks (modulatedBlocks hStar (defects k) (counts k)))) -
        (List.zipWith (fun D M' ↦
          renormalizedEnergy (singleDefectBlocks hStar D M').sum p J hStar
            (stateOfBlocks (singleDefectBlocks hStar D M'))) (defects k) Ms).sum| ≤
        C * (S : ℝ) * (m_min k : ℝ) ^ (1 - p) := fun k ↦ by
    obtain ⟨Ms, hMs_len, hMs_bd, hMs_est⟩ := hdec (defects k) (counts k)
      (by rw [(hlen k).1, (hlen k).2]) (by rw [(hlen k).1]; exact hS_pos)
      (hD k) (fun M hMk ↦ ⟨(hM k M hMk).1, by have := (hM k M hMk).2; omega⟩)
      (hdef_bd k) (m_min k) (by have := hm_min_ge2 k; omega) (fun M hMk ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMk
        have hi_S : i < S := by rw [← (hlen k).2]; exact hi
        refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨i, hi_S⟩, Finset.mem_univ _, ?_⟩)
        simp [List.getElem?_eq_getElem hi])
    refine ⟨Ms, by rw [hMs_len, (hlen k).1], fun M' hM' ↦ ⟨(hMs_bd M' hM').1, (hMs_bd M' hM').2.1⟩,
      ?_⟩
    simpa only [(hlen k).1, renormalizedEnergy_apply] using hMs_est
  choose Ms hMs_len hMs_bd hMs_est using hdec_all
  have hMs_top : ∀ idx : Fin S, Tendsto (fun k ↦ (Ms k)[idx.val]?.elim 0 id) atTop atTop := by
    intro idx
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨k₀, hk₀⟩ := (tendsto_atTop_atTop.mp hm_min_top) B
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hidx_M : idx.val < (Ms k).length := by rw [hMs_len k]; exact idx.isLt
    rw [List.getElem?_eq_getElem hidx_M, Option.elim_some, id_eq]
    have hsum_ge : m_min k ≤ (counts k).sum := by
      have hidx0 : 0 < (counts k).length := by rw [(hlen k).2]; exact hS_pos
      have hm_le : m_min k ≤ (counts k)[0]'hidx0 := by
        refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨idx0, Finset.mem_univ _, ?_⟩)
        simp [idx0, List.getElem?_eq_getElem hidx0]
      exact hm_le.trans (List.le_sum_of_mem (List.getElem_mem hidx0))
    exact (hk₀ k hk).trans (hsum_ge.trans (hMs_bd k _ (List.getElem_mem hidx_M)).2)
  have hsingle_lim : ∀ idx : Fin S,
      (antiPhaseDensity p J hStar (j_seg idx) : EReal) ≤
      liminf (fun k ↦ (renormalizedEnergy
        (singleDefectBlocks hStar ((defects k)[idx.val]?.elim [] id)
          ((Ms k)[idx.val]?.elim 0 id)).sum p J hStar
        (stateOfBlocks (singleDefectBlocks hStar ((defects k)[idx.val]?.elim [] id)
          ((Ms k)[idx.val]?.elim 0 id))) : EReal)) atTop := fun idx ↦ by
    refine antiPhaseDensity_le_liminf_singleDefect hp hJ hregime huniq
      (fun k ↦ hj_seg k idx) (fun k ↦ ?_) (hMs_top idx)
    have hidx_M : idx.val < (Ms k).length := by rw [hMs_len k]; exact idx.isLt
    rw [List.getElem?_eq_getElem hidx_M, Option.elim_some, id_eq]
    exact (hMs_bd k _ (List.getElem_mem hidx_M)).1
  let η : ℝ := (δ / 2) / ((S : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  have hev_single : ∀ᶠ k in atTop, ∀ idx : Fin S,
      antiPhaseDensity p J hStar (j_seg idx) - η ≤
      renormalizedEnergy
        (singleDefectBlocks hStar ((defects k)[idx.val]?.elim [] id)
          ((Ms k)[idx.val]?.elim 0 id)).sum p J hStar
        (stateOfBlocks (singleDefectBlocks hStar ((defects k)[idx.val]?.elim [] id)
          ((Ms k)[idx.val]?.elim 0 id))) := by
    rw [Filter.eventually_all]
    intro idx
    have hlt_lim : ((antiPhaseDensity p J hStar (j_seg idx) - η : ℝ) : EReal) <
        liminf (fun k ↦ (renormalizedEnergy
          (singleDefectBlocks hStar ((defects k)[idx.val]?.elim [] id)
            ((Ms k)[idx.val]?.elim 0 id)).sum p J hStar
          (stateOfBlocks (singleDefectBlocks hStar ((defects k)[idx.val]?.elim [] id)
            ((Ms k)[idx.val]?.elim 0 id))) : EReal)) atTop :=
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (hsingle_lim idx)
    exact (Filter.eventually_lt_of_lt_liminf hlt_lim).mono fun k hk ↦
      (EReal.coe_lt_coe_iff.mp hk).le
  have herr_tend : Tendsto (fun k ↦ C * (S : ℝ) * (m_min k : ℝ) ^ (1 - p)) atTop (nhds 0) := by
    have hp1 : 0 < p - 1 := by linarith
    have hm_r : Tendsto (fun k ↦ (m_min k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hm_min_top
    have hpow : Tendsto (fun k ↦ (m_min k : ℝ) ^ (1 - p)) atTop (nhds 0) := by
      refine ((tendsto_rpow_neg_atTop hp1).comp hm_r).congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      rw [neg_sub]
    simpa using hpow.const_mul (C * (S : ℝ))
  have hev_err : ∀ᶠ k in atTop, C * (S : ℝ) * (m_min k : ℝ) ^ (1 - p) < η :=
    herr_tend.eventually (gt_mem_nhds hη_pos)
  obtain ⟨k, hk_s, hk_err⟩ := (hev_single.and hev_err).exists
  have hzip_eq : (List.zipWith (fun D M' ↦
        renormalizedEnergy (singleDefectBlocks hStar D M').sum p J hStar
          (stateOfBlocks (singleDefectBlocks hStar D M'))) (defects k) (Ms k)).sum =
      ∑ idx : Fin S, renormalizedEnergy
        (singleDefectBlocks hStar ((defects k)[idx.val]?.elim [] id)
          ((Ms k)[idx.val]?.elim 0 id)).sum p J hStar
        (stateOfBlocks (singleDefectBlocks hStar ((defects k)[idx.val]?.elim [] id)
          ((Ms k)[idx.val]?.elim 0 id))) := by
    let g : List ℕ → ℕ → ℝ := fun D M' ↦
      renormalizedEnergy (singleDefectBlocks hStar D M').sum p J hStar
        (stateOfBlocks (singleDefectBlocks hStar D M'))
    change (List.zipWith g (defects k) (Ms k)).sum = _
    have hlen_zip : (List.zipWith g (defects k) (Ms k)).length = S := by
      rw [List.length_zipWith, (hlen k).1, hMs_len k, min_self]
    have hzip_fn : List.zipWith g (defects k) (Ms k) = List.ofFn fun idx : Fin S ↦
        g ((defects k)[idx.val]?.elim [] id) ((Ms k)[idx.val]?.elim 0 id) := by
      refine List.ext_getElem (by rw [hlen_zip, List.length_ofFn]) fun i h1 h2 ↦ ?_
      have hi_S : i < S := by rw [← hlen_zip]; exact h1
      have hi_d : i < (defects k).length := by rw [(hlen k).1]; exact hi_S
      have hi_m : i < (Ms k).length := by rw [hMs_len k]; exact hi_S
      simp [List.getElem_zipWith, List.getElem_ofFn, hi_d, hi_m]
    rw [hzip_fn, List.sum_ofFn]
  have hsum_single : (∑ idx : Fin S, antiPhaseDensity p J hStar (j_seg idx)) - (S : ℝ) * η ≤
      (List.zipWith (fun D M' ↦
        renormalizedEnergy (singleDefectBlocks hStar D M').sum p J hStar
          (stateOfBlocks (singleDefectBlocks hStar D M'))) (defects k) (Ms k)).sum := by
    rw [hzip_eq]
    have hle := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) ↦ hk_s idx
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hle
    exact hle
  have hmod_le_b : renormalizedEnergy (modulatedBlocks hStar (defects k) (counts k)).sum p J hStar
      (stateOfBlocks (modulatedBlocks hStar (defects k) (counts k))) ≤ b := by
    rw [renormalizedEnergy_apply, ← hE k, hsum k, ← renormalizedEnergy_apply]
    exact hψ_bd (φ k)
  have hdiff_le : (List.zipWith (fun D M' ↦
        renormalizedEnergy (singleDefectBlocks hStar D M').sum p J hStar
          (stateOfBlocks (singleDefectBlocks hStar D M'))) (defects k) (Ms k)).sum -
      C * (S : ℝ) * (m_min k : ℝ) ^ (1 - p) ≤ b := by
    have habs := (abs_sub_le_iff.mp (hMs_est k)).2
    linarith
  have hseg_sum_le : ∑ idx : Fin S, antiPhaseDensity p J hStar (j_seg idx) ≤ b + δ / 2 := by
    have hmul_eq : (S : ℝ) * η + η = δ / 2 := by
      dsimp only [η]
      have hS1 : (S : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hS1]
    linarith
  have hj_sub : r.jumpPoints ⊆ Finset.univ.image x_lim := by
    intro x hx
    have hx_Ioc := r.jumpPoints_subset_Ioc hx
    have hne_sz : r.jumpSize x ≠ 0 := by
      rw [TwistedStepProfile.jumpSize_apply, sub_ne_zero]
      exact ((r.mem_jumpPoints_iff x).mp hx).2
    by_contra hnot
    have hfilt : (Finset.univ.filter fun idx : Fin S ↦ x_lim idx = x) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro idx hidx
      exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩)
    have h0 := hjump x hx_Ioc
    rw [hfilt, Finset.sum_empty] at h0
    exact hne_sz h0
  have hj_bound : (∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x)) ≤
      ∑ idx : Fin S, antiPhaseDensity p J hStar (j_seg idx) := by
    calc ∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x)
        ≤ ∑ x ∈ Finset.univ.image x_lim, antiPhaseDensity p J hStar (r.jumpSize x) :=
            Finset.sum_le_sum_of_subset_of_nonneg hj_sub fun x _ _ ↦
              antiPhaseDensity_nonneg hp hregime hmin _
      _ ≤ ∑ x ∈ Finset.univ.image x_lim,
            ∑ idx ∈ Finset.univ.filter (fun idx : Fin S ↦ x_lim idx = x),
              antiPhaseDensity p J hStar (j_seg idx) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx
          rw [hjump (x_lim idx) (hx_lim idx)]
          exact antiPhaseDensity_sum_le hp hJ hregime huniq _ j_seg
      _ = ∑ idx : Fin S, antiPhaseDensity p J hStar (j_seg idx) :=
          Finset.sum_fiberwise_of_maps_to
            (fun idx _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            (fun idx ↦ antiPhaseDensity p J hStar (j_seg idx))
  dsimp only [b] at hseg_sum_le
  linarith

/-- Sequential `Γ`-liminf in the `L^q((0, 1])` topology (`1 ≤ q`): if `phaseProfile hStar (σ m)`
converges to `r` in `L^q((0, 1])` (`1 ≤ q`), then `F^j_∞(r) ≤ liminf F_{N m}(σ m)`. -/
theorem gamma_liminf_of_tendsto_Lp {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j)
    (σ : ∀ m, ZMod (N m) → Bool) {r : TwistedStepProfile (2 * hStar) j} {q : ℝ} (hq : 1 ≤ q)
    (hr : Tendsto (fun m ↦ ∫ x : ℝ in Set.Ioc 0 1,
      |((((phaseProfile hStar (σ m)).castTwist (hN_mod m)).toFun x).val : ℝ) -
        ((r.toFun x).val : ℝ)| ^ q) atTop (𝓝 0)) :
    limitFunctional p J hStar j r ≤
      liminf (fun m ↦ (renormalizedEnergy (N m) p J hStar (σ m) : EReal)) atTop := by
  have hdist : Tendsto (fun m ↦ dist ((phaseProfile hStar (σ m)).castTwist (hN_mod m)) r)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ ↦ dist_nonneg)
      (fun m ↦ ((phaseProfile hStar (σ m)).castTwist (hN_mod m)).dist_le_integral_rpow r hq)
  exact gamma_liminf_spinSeq hp hJ hregime huniq hN_top hN_mod σ
    (tendsto_iff_dist_tendsto_zero.mpr hdist)

/-- `Γ`-liminf inequality for the lifted discrete functional sequence `renormalizedProfileEnergy`:
whenever `u m → r` in `TwistedStepProfile (2 * hStar) j`, `F^j_∞(r) ≤ liminf F_{N m}(u m)`. -/
theorem renormalizedProfileEnergy_le_liminf {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j)
    {r : TwistedStepProfile (2 * hStar) j}
    {u : ℕ → TwistedStepProfile (2 * hStar) j} (hu : Tendsto u atTop (𝓝 r)) :
    limitFunctional p J hStar j r ≤
      liminf (fun m ↦ renormalizedProfileEnergy (N m) p J hStar (hN_mod m) (u m)) atTop := by
  have hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h :=
    fun h hh ↦ if heq : h = hStar then heq ▸ le_rfl else (huniq h hh heq).le
  set F : ℕ → EReal := fun m ↦ renormalizedProfileEnergy (N m) p J hStar (hN_mod m) (u m)
  set L : EReal := liminf F atTop
  by_cases hL_top : L = ⊤
  · rw [hL_top]; exact le_top
  have hL_nonneg : (0 : EReal) ≤ L := by
    refine le_trans ?_ (Filter.liminf_le_liminf (Eventually.of_forall fun m ↦
      renormalizedProfileEnergy_nonneg hp hregime hmin (hN_mod m) (u m)))
    rw [Filter.liminf_const]
  have hL_bot : L ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (by norm_num) hL_nonneg)
  have hL_coe : (L.toReal : EReal) = L := EReal.coe_toReal hL_top hL_bot
  suffices hreal : (∑ x ∈ r.jumpPoints, antiPhaseDensity p J hStar (r.jumpSize x)) ≤ L.toReal by
    rw [← hL_coe, limitFunctional_def, EReal.coe_le_coe_iff]
    exact hreal
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let b : ℝ := L.toReal + δ
  have hL_lt : L < (b : EReal) := by
    rw [← hL_coe, EReal.coe_lt_coe_iff]
    dsimp only [b]; linarith
  have hfreq : ∃ᶠ m in atTop, F m < (b : EReal) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hL_lt
  obtain ⟨ψ, hψ_mono, hψ_lt⟩ := extraction_of_frequently_atTop hfreq
  have hex : ∀ k : ℕ, ∃ σ_k : ZMod (N (ψ k)) → Bool,
      (phaseProfile hStar σ_k).castTwist (hN_mod (ψ k)) = u (ψ k) ∧
      (renormalizedEnergy (N (ψ k)) p J hStar σ_k : EReal) = F (ψ k) := fun k ↦
    exists_eq_renormalizedProfileEnergy_of_lt_top ((hψ_lt k).trans (EReal.coe_lt_top b))
  choose σ hσ_prof hσ_en using hex
  have hσ_tend : Tendsto (fun k ↦ (phaseProfile hStar (σ k)).castTwist (hN_mod (ψ k)))
      atTop (𝓝 r) := by
    simp_rw [hσ_prof]
    exact hu.comp hψ_mono.tendsto_atTop
  have hN_sub_top : Tendsto (fun k ↦ N (ψ k)) atTop atTop := hN_top.comp hψ_mono.tendsto_atTop
  have hlim_sub := gamma_liminf_spinSeq hp hJ hregime huniq (N := fun k ↦ N (ψ k)) hN_sub_top
    (fun k ↦ hN_mod (ψ k)) σ hσ_tend
  have hlim_le : liminf (fun k ↦ (renormalizedEnergy (N (ψ k)) p J hStar (σ k) : EReal)) atTop ≤
      (b : EReal) := by
    refine (Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)).trans_eq
      (Filter.liminf_const _)
    rw [hσ_en k]
    exact (hψ_lt k).le
  have htot : limitFunctional p J hStar j r ≤ (b : EReal) := hlim_sub.trans hlim_le
  rw [limitFunctional_def, EReal.coe_le_coe_iff] at htot
  exact htot

end Papers.arxiv_2503_16230

end
