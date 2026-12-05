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

public import Papers.arxiv_2503_16230.GammaRecovery
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Full `Γ`-Convergence Theorem, Equicoercivity, and Convergence of Minima

This module completes Theorem 3.8 of Braides and Caragiulo (`arXiv:2503.16230v1`) on
`TwistedStepProfile (2 * h*) j`: it assembles `TauCeti.TendstoGamma` from the sequential
`Γ`-liminf and recovery sequence theorems (`GammaLiminf`, `GammaRecovery`), establishes
equicoercivity (`TauCeti.Equicoercive`) via Bolzano–Weierstrass compactness, computes the
minimum value `⨅ r, F^j_∞(r) = φ(j)`, deduces convergence of global minima and existence of a
continuum minimizer via `TauCeti.TendstoGamma.tendsto_iInf` and `exists_isMinOn`, and provides
an intended-domain witness at `(p, J, h*) = (2, 2, 2)`.

## Main declarations

* `renormalizedProfileEnergy_tendstoGamma`: Theorem 3.8 `Γ`-convergence `TauCeti.TendstoGamma`
  of `renormalizedProfileEnergy (N m)` to `limitFunctional p J hStar j`.
* `renormalizedProfileEnergy_equicoercive`: sequential compactness / `TauCeti.Equicoercive`
  for `renormalizedProfileEnergy (N m)`.
* `gamma_recovery_spinSeq_Lp`: Theorem 3.8 spin-sequence recovery yielding simultaneous
  Definition 3.2, `L^1((0, 1])`, and `L^q((0, 1])` (`1 ≤ q`) convergence.
* `iInf_limitFunctional_eq`, `tendsto_iInf_renormalizedProfileEnergy`,
  `tendsto_minRenormalizedEnergy_eq_iInf_limitFunctional`: infimum identity `⨅ r, F^j_∞(r) = φ(j)`
  and fundamental `Γ`-convergence of global minima.
* `exists_isMinOn_limitFunctional`: existence of a minimizer of `limitFunctional p J hStar j`.
* `gammaLimit_witness_p2_J2`: intended-domain witness at `(p, J, h*) = (2, 2, 2)` for every twist
  class `j : ZMod 4`.

## Source correspondence

* Compiled lines 639–706 of `BraCar.tex` (`arXiv:2503.16230v1`):
  Theorem 3.8 (`Γ`-convergence, equicoercivity, convergence of minima, and `L^p(0, 1)` recovery).

## Formalization Notes

* Uses twisted `1`-periodicity `r(x + 1) = r(x) + j` in `TwistedStepProfile (2 * h*) j` (Erratum
  #3), ensuring non-trivial minimizers and finite infima for every twist `j : ZMod (2 * h*)`.
-/

public section

namespace Papers.arxiv_2503_16230

open Filter MeasureTheory Set
open scoped Topology

private theorem eq_phaseProfile_of_eq {m₁ m₂ hStar : ℕ} [NeZero hStar] [NeZero m₁] [NeZero m₂]
    {j : ZMod (2 * hStar)} {h1 : (m₁ : ZMod (2 * hStar)) = j}
    {h2 : (m₂ : ZMod (2 * hStar)) = j} (heq : m₁ = m₂) (σ : ZMod m₁ → Bool) :
    ∃ τ : ZMod m₂ → Bool,
      (phaseProfile hStar σ).castTwist h1 = (phaseProfile hStar τ).castTwist h2 := by
  subst heq
  exact ⟨σ, rfl⟩

/-! ### `Γ`-convergence and equicoercivity in `TwistedStepProfile` -/

/-- Full `Γ`-convergence via `TauCeti.TendstoGamma`: along any sequence `N m → ∞` with
`(N m : ZMod (2 * hStar)) = j`, the lifted discrete renormalized energies
`renormalizedProfileEnergy (N m) p J hStar (hN_mod m)` `Γ`-converge in
`TwistedStepProfile (2 * hStar) j` to `limitFunctional p J hStar j`. -/
theorem renormalizedProfileEnergy_tendstoGamma {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j) :
    TauCeti.TendstoGamma
      (fun m ↦ renormalizedProfileEnergy (N m) p J hStar (hN_mod m))
      (limitFunctional p J hStar j) where
  le_liminf _ _ hu := renormalizedProfileEnergy_le_liminf hp hJ hregime huniq hN_top hN_mod hu
  exists_tendsto_limsup_le r :=
    renormalizedProfileEnergy_exists_recovery hp hJ hregime huniq hN_top hN_mod r

/-- Sequential recovery construction with simultaneous compact-subinterval
(`ConvergesToPhaseProfile`), `L^1((0, 1])`, and `L^q((0, 1])` (`1 ≤ q`) convergence. -/
theorem gamma_recovery_spinSeq_Lp {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j)
    (r : TwistedStepProfile (2 * hStar) j) :
    ∃ σ : ∀ m, ZMod (N m) → Bool,
      ConvergesToPhaseProfile hN_mod σ r ∧
      Tendsto (fun m ↦ (phaseProfile hStar (σ m)).castTwist (hN_mod m)) atTop (𝓝 r) ∧
      (∀ q : ℝ, 1 ≤ q →
        Tendsto (fun m ↦ ∫ x : ℝ in Set.Ioc 0 1,
          |((((phaseProfile hStar (σ m)).castTwist (hN_mod m)).toFun x).val : ℝ) -
            ((r.toFun x).val : ℝ)| ^ q) atTop (𝓝 0)) ∧
      limsup (fun m ↦ (renormalizedEnergy (N m) p J hStar (σ m) : EReal)) atTop ≤
        limitFunctional p J hStar j r := by
  obtain ⟨σ, hconv, hlimsup⟩ := gamma_recovery_spinSeq hp hJ hregime huniq hN_top hN_mod r
  obtain ⟨hL1, hLq⟩ := tendsto_of_convergesToPhaseProfile hconv
  exact ⟨σ, hconv, hL1, hLq, hlimsup⟩

/-- Equicoercivity of the lifted discrete renormalized energies `renormalizedProfileEnergy (N m)`
on `TwistedStepProfile (2 * hStar) j`: every energy sublevel is relatively sequentially compact,
so its closure is compact. -/
theorem renormalizedProfileEnergy_equicoercive {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j) :
    TauCeti.Equicoercive
      (fun m ↦ renormalizedProfileEnergy (N m) p J hStar (hN_mod m)) := by
  classical
  rw [TauCeti.equicoercive_def]
  intro t
  let F : ℕ → TwistedStepProfile (2 * hStar) j → EReal :=
    fun m ↦ renormalizedProfileEnergy (N m) p J hStar (hN_mod m)
  let A : Set (TwistedStepProfile (2 * hStar) j) := {r | ∃ m : ℕ, F m r ≤ (t : EReal)}
  refine ⟨closure A, ?_, fun m r hm ↦ subset_closure ⟨m, hm⟩⟩
  rw [isCompact_iff_isSeqCompact]
  intro u hu
  have hex_v : ∀ k : ℕ, ∃ v : TwistedStepProfile (2 * hStar) j,
      v ∈ A ∧ dist (u k) v < 1 / ((k : ℝ) + 1) := fun k ↦
    Metric.mem_closure_iff.mp (hu k) (1 / ((k : ℝ) + 1)) (by positivity)
  choose v hv_mem hv_dist using hex_v
  choose n hn_le using hv_mem
  have hex_σ : ∀ k : ℕ, ∃ σ_k : ZMod (N (n k)) → Bool,
      (phaseProfile hStar σ_k).castTwist (hN_mod (n k)) = v k ∧
      (renormalizedEnergy (N (n k)) p J hStar σ_k : EReal) = F (n k) (v k) := fun k ↦
    exists_eq_renormalizedProfileEnergy_of_lt_top ((hn_le k).trans_lt (EReal.coe_lt_top t))
  choose σ hσ_prof hσ_en using hex_σ
  have hd_tend0 : ∀ (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun i ↦ dist (u (φ i)) (v (φ i))) atTop (𝓝 0) := fun φ hφ ↦ by
    have h1 : Tendsto (fun i : ℕ ↦ 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ ↦ dist_nonneg) (fun i ↦ (hv_dist (φ i)).le.trans ?_)
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr (hφ.id_le i)) le_rfl)
  by_cases hbd : ∃ B : ℕ, ∀ k : ℕ, n k ≤ B
  · obtain ⟨B, hB⟩ := hbd
    let nFin : ℕ → Fin (B + 1) := fun k ↦ ⟨n k, Nat.lt_succ_of_le (hB k)⟩
    obtain ⟨b₀, hb₀⟩ := Finite.exists_infinite_fiber nFin
    obtain ⟨ψ₁, hψ₁_mono, hψ₁_eq⟩ := Nat.exists_strictMono_subsequence fun M ↦ by
      obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hb₀).exists_gt M
      exact ⟨k, hk_gt, hk_mem⟩
    have hn_const : ∀ i : ℕ, n (ψ₁ i) = b₀.val := fun i ↦ congrArg Fin.val (hψ₁_eq i)
    have hex_τ : ∀ i : ℕ, ∃ τ_i : ZMod (N b₀.val) → Bool,
        v (ψ₁ i) = (phaseProfile hStar τ_i).castTwist (hN_mod b₀.val) := fun i ↦ by
      obtain ⟨τ_i, hτ_i⟩ := eq_phaseProfile_of_eq (h1 := hN_mod (n (ψ₁ i)))
        (h2 := hN_mod b₀.val) (congrArg N (hn_const i)) (σ (ψ₁ i))
      exact ⟨τ_i, (hσ_prof (ψ₁ i)).symm.trans hτ_i⟩
    choose τ hτ_eq using hex_τ
    obtain ⟨τ₀, hτ₀⟩ := Finite.exists_infinite_fiber τ
    obtain ⟨ψ₂, hψ₂_mono, hψ₂_eq⟩ := Nat.exists_strictMono_subsequence fun M ↦ by
      obtain ⟨i, hi_mem, hi_gt⟩ := (Set.infinite_coe_iff.mp hτ₀).exists_gt M
      exact ⟨i, hi_gt, hi_mem⟩
    let φ : ℕ → ℕ := fun m ↦ ψ₁ (ψ₂ m)
    have hφ_mono : StrictMono φ := hψ₁_mono.comp hψ₂_mono
    let r₀ : TwistedStepProfile (2 * hStar) j :=
      (phaseProfile hStar τ₀).castTwist (hN_mod b₀.val)
    have hv_const : ∀ m : ℕ, v (φ m) = r₀ := fun m ↦ by
      rw [hτ_eq (ψ₂ m), hψ₂_eq m]
    have hr₀_mem : r₀ ∈ closure A := by
      rw [← hv_const 0]
      exact subset_closure ⟨n (φ 0), hn_le (φ 0)⟩
    refine ⟨r₀, hr₀_mem, φ, hφ_mono, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have heq_dist : (fun m ↦ dist ((u ∘ φ) m) r₀) = fun m ↦ dist (u (φ m)) (v (φ m)) := by
      ext m; dsimp only [Function.comp_def]; rw [hv_const m]
    rw [heq_dist]
    exact hd_tend0 φ hφ_mono
  · have hunb : ∀ B k₀ : ℕ, ∃ k : ℕ, k₀ ≤ k ∧ B < n k := by
      intro B k₀
      by_contra hnone
      push Not at hnone
      let M := max B ((Finset.range k₀).sup n)
      refine hbd ⟨M, fun k ↦ ?_⟩
      by_cases hk : k₀ ≤ k
      · exact (hnone k hk).trans (le_max_left _ _)
      · exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_of_not_ge hk))).trans (le_max_right _ _)
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hunb 0 0))
      (fun _ prev ↦ Classical.choose (hunb (n prev) (prev + 1)))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun i ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hunb (n (ψ i)) (ψ i + 1))).1
    have hnψ_mono : StrictMono (n ∘ ψ) := strictMono_nat_of_lt_succ fun i ↦
      (Classical.choose_spec (hunb (n (ψ i)) (ψ i + 1))).2
    have hN_sub_top : Tendsto (fun i ↦ N (n (ψ i))) atTop atTop :=
      hN_top.comp hnψ_mono.tendsto_atTop
    have hE_sub_bd : ∀ i : ℕ, renormalizedEnergy (N (n (ψ i))) p J hStar (σ (ψ i)) ≤ t :=
      fun i ↦ EReal.coe_le_coe_iff.mp ((hσ_en (ψ i)).symm ▸ hn_le (ψ i))
    obtain ⟨φ, r₀, hφ_mono, _, htend_prof⟩ :=
      exists_subseq_convergesToPhaseProfile hp hJ hregime huniq hN_sub_top
        (fun i ↦ hN_mod (n (ψ i))) (fun i ↦ σ (ψ i)) hE_sub_bd
    let χ : ℕ → ℕ := fun m ↦ ψ (φ m)
    have hχ_mono : StrictMono χ := hψ_mono.comp hφ_mono
    have htend_v : Tendsto (fun m ↦ v (χ m)) atTop (𝓝 r₀) := by
      refine htend_prof.congr fun m ↦ ?_
      exact hσ_prof (χ m)
    have hr₀_mem : r₀ ∈ closure A :=
      mem_closure_of_tendsto htend_v (Eventually.of_forall fun m ↦ ⟨n (χ m), hn_le (χ m)⟩)
    refine ⟨r₀, hr₀_mem, χ, hχ_mono, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have hd_v : Tendsto (fun m ↦ dist (v (χ m)) r₀) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp htend_v
    have hd_sum : Tendsto (fun m ↦ dist (u (χ m)) (v (χ m)) + dist (v (χ m)) r₀) atTop (𝓝 0) := by
      simpa using (hd_tend0 χ hχ_mono).add hd_v
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd_sum
      (fun _ ↦ dist_nonneg) (fun m ↦ dist_triangle (u (χ m)) (v (χ m)) r₀)

/-! ### Global minima, convergence of infima, and minimizer existence -/

/-- Exact value of the global infimum of `limitFunctional p J hStar j`:
`⨅ r, F^j_∞(r) = φ(j)`. -/
theorem iInf_limitFunctional_eq {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    (j : ZMod (2 * hStar)) :
    (⨅ r, limitFunctional p J hStar j r) = (antiPhaseDensity p J hStar j : EReal) := by
  have hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h :=
    fun h hh ↦ if heq : h = hStar then heq ▸ le_rfl else (huniq h hh heq).le
  refine le_antisymm ?_ (le_iInf fun r ↦ antiPhaseDensity_le_limitFunctional hp hJ hregime huniq r)
  calc (⨅ r, limitFunctional p J hStar j r)
      ≤ limitFunctional p J hStar j (TwistedStepProfile.ofSingle (2 * hStar) j 0) := iInf_le _ _
    _ = (antiPhaseDensity p J hStar j : EReal) := limitFunctional_ofSingle hp hregime hmin j 0

/-- Convergence of global infima via `TauCeti.TendstoGamma.tendsto_iInf`:
`⨅ r, F_{N m}(r) → ⨅ r, F^j_∞(r)`. -/
theorem tendsto_iInf_renormalizedProfileEnergy {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j) :
    Tendsto (fun m ↦ ⨅ r, renormalizedProfileEnergy (N m) p J hStar (hN_mod m) r)
      atTop (𝓝 (⨅ r, limitFunctional p J hStar j r)) :=
  (renormalizedProfileEnergy_tendstoGamma hp hJ hregime huniq hN_top hN_mod).tendsto_iInf
    (renormalizedProfileEnergy_equicoercive hp hJ hregime huniq hN_top hN_mod)

/-- Convergence of `minRenormalizedEnergy (N m) p J hStar` to the infimum of the `Γ`-limit
functional `limitFunctional p J hStar j`, obtained via `TauCeti.TendstoGamma.tendsto_iInf`. -/
theorem tendsto_minRenormalizedEnergy_eq_iInf_limitFunctional {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    {j : ZMod (2 * hStar)} {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    (hN_top : Tendsto N atTop atTop) (hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j) :
    Tendsto (fun m ↦ (minRenormalizedEnergy (N m) p J hStar : EReal))
      atTop (𝓝 (⨅ r, limitFunctional p J hStar j r)) := by
  simpa only [iInf_renormalizedProfileEnergy_eq_minRenormalizedEnergy] using
    tendsto_iInf_renormalizedProfileEnergy hp hJ hregime huniq hN_top hN_mod

/-- Existence of a global minimizer of `limitFunctional p J hStar j` on
`TwistedStepProfile (2 * hStar) j` via `TauCeti.TendstoGamma.exists_isMinOn`. -/
theorem exists_isMinOn_limitFunctional {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p))
    {hStar : ℕ} [NeZero hStar]
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h)
    (j : ZMod (2 * hStar)) :
    ∃ r₀ : TwistedStepProfile (2 * hStar) j, IsMinOn (limitFunctional p J hStar j) Set.univ r₀ := by
  let N : ℕ → ℕ := fun m ↦ 2 * (m + 1) * hStar + modRep hStar j
  have : ∀ m, NeZero (N m) := fun m ↦
    ⟨by dsimp only [N]; have := modRep_pos hStar j; omega⟩
  have hN_top : Tendsto N atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨B, fun m hm ↦ ?_⟩
    have hh : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
    have hmul : B ≤ 2 * (m + 1) * hStar := by nlinarith
    dsimp only [N]
    omega
  have hN_mod : ∀ m, (N m : ZMod (2 * hStar)) = j := fun m ↦ by
    dsimp only [N]
    rw [Nat.cast_add, show 2 * (m + 1) * hStar = (m + 1) * (2 * hStar) by ring, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, zero_add, modRep_cast]
  have : Nonempty (TwistedStepProfile (2 * hStar) j) :=
    ⟨TwistedStepProfile.ofSingle (2 * hStar) j 0⟩
  exact (renormalizedProfileEnergy_tendstoGamma hp hJ hregime huniq hN_top hN_mod).exists_isMinOn
    (renormalizedProfileEnergy_equicoercive hp hJ hregime huniq hN_top hN_mod)

/-! ### Intended-domain witness at `(p, J, h*) = (2, 2, 2)` -/

/-- Intended-domain witness at `(p, J, h*) = (2, 2, 2)`: for every residue class `j : ZMod 4`,
along `N n = 4 * (n + 1) + j.val`, `h* = 2` is the unique minimizer of `periodicEnergyPerSite 2 2`,
`renormalizedProfileEnergy (N n) 2 2 2` is equicoercive and `Γ`-converges to
`limitFunctional 2 2 2 j`, the global minima converge to `φ(j)`, a continuum minimizer exists,
and `φ(j) > 0` whenever `j ≠ 0`. -/
theorem gammaLimit_witness_p2_J2 (j : ZMod 4) :
    let N : ℕ → ℕ := fun n ↦ 2 * (n + 1) * 2 + j.val
    have : ∀ n, NeZero (N n) := fun n ↦ ⟨by dsimp only [N]; omega⟩
    have hN_mod : ∀ n, (N n : ZMod 4) = j := fun n ↦ by
      dsimp only [N]
      rw [Nat.cast_add, show 2 * (n + 1) * 2 = (n + 1) * 4 by ring, Nat.cast_mul,
        ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
    (∀ h : ℕ, 0 < h → h ≠ 2 → periodicEnergyPerSite 2 2 2 < periodicEnergyPerSite 2 2 h) ∧
    TauCeti.TendstoGamma
      (fun n ↦ renormalizedProfileEnergy (N n) 2 2 2 (hN_mod n))
      (limitFunctional 2 2 2 j) ∧
    TauCeti.Equicoercive
      (fun n ↦ renormalizedProfileEnergy (N n) 2 2 2 (hN_mod n)) ∧
    Tendsto (fun n ↦ ⨅ r, renormalizedProfileEnergy (N n) 2 2 2 (hN_mod n) r)
      atTop (𝓝 (antiPhaseDensity 2 2 2 j : EReal)) ∧
    (∃ r₀ : TwistedStepProfile 4 j, IsMinOn (limitFunctional 2 2 2 j) Set.univ r₀) ∧
    (j ≠ 0 → 0 < antiPhaseDensity 2 2 2 j) := by
  dsimp only
  let N : ℕ → ℕ := fun n ↦ 2 * (n + 1) * 2 + j.val
  have : ∀ n, NeZero (N n) := fun n ↦ ⟨by dsimp only [N]; omega⟩
  have hN_mod : ∀ n, (N n : ZMod 4) = j := fun n ↦ by
    dsimp only [N]
    rw [Nat.cast_add, show 2 * (n + 1) * 2 = (n + 1) * 4 by ring, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
  have hN_top : Tendsto N atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨B, fun n hn ↦ ?_⟩
    dsimp only [N]; omega
  have hp : (1 : ℝ) < 2 := by norm_num
  have hJ : (0 : ℝ) < 2 := by norm_num
  have hreg : (2 : ℝ) ≤ 2 ∨ ((2 : ℝ) < 2 ∧ (2 : ℝ) < 2 * criticalFerroCoupling 2) :=
    Or.inl le_rfl
  refine ⟨unique_minimizer_p2_J2,
    renormalizedProfileEnergy_tendstoGamma hp hJ hreg unique_minimizer_p2_J2 hN_top hN_mod,
    renormalizedProfileEnergy_equicoercive hp hJ hreg unique_minimizer_p2_J2 hN_top hN_mod,
    ?_,
    exists_isMinOn_limitFunctional hp hJ hreg unique_minimizer_p2_J2 j,
    fun hj ↦ antiPhaseDensity_pos hp hJ hreg unique_minimizer_p2_J2 hj⟩
  rw [← iInf_limitFunctional_eq hp hJ hreg unique_minimizer_p2_J2 j]
  exact tendsto_iInf_renormalizedProfileEnergy hp hJ hreg unique_minimizer_p2_J2 hN_top hN_mod

end Papers.arxiv_2503_16230

end
