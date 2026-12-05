module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "$\mathcal{KL}$ and Lyapunov
   Approaches for Discrete-time Peak Computation Problems", arXiv:2509.24689,
   https://arxiv.org/abs/2509.24689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24689.Defs

/-!
# $\mathcal{KL}$ Approach to Discrete-Time Peak Computation (`arXiv:2509.24689`)

Formalization of the paper-specific comparison-function API (`IsPaperClassL`, `IsPaperClassKL`,
reusing canonical `ODE.IsClassK`, `ODE.IsClassKInf`, `ODE.IsClassL`, `ODE.IsClassKL`,
`ODE.IsClassKL.exists_isClassKInf_exp_bound`, `Dynamics.IsPosDefOn`, and
`Dynamics.exists_isClassKInf_sandwich_of_isPosDefOn_univ` from `PaperLib`) and the theoretical
$\mathcal{KL}$-based constructions of upper-envelope pairs $(h, e^{-1}) \in \Gamma(\nu)$
(Section 4.1) from Assalé Adjé, *"$\mathcal{KL}$ and Lyapunov Approaches for Discrete-time Peak
Computation Problems"* (`arXiv:2509.24689`), formalized under standard Lean axioms.

## Main declarations

1. **Paper comparison-function API**:
   - `IsPaperClassL.of_ode`, `IsPaperClassL.const_mul`, `IsPaperClassL.comp_outer`.
   - `IsPaperClassKL.isClassK_left`, `IsPaperClassKL.isClassL_right`, `IsPaperClassKL.to_ode`,
     `IsPaperClassKL.nonneg`, `IsPaperClassKL.map_zero_left`, `IsPaperClassKL.comp_outer`.
   - `isClassKInf_mem_omegaUnitSet`.
2. **Theoretical $\mathcal{KL}$ constructions (Section 4.1)**:
   - `holdsMainAssum_of_relaxed_kl_bound`, `holdsMainAssum_of_kl_bound`.
   - `kl_relaxed_construction`: relaxed $\mathcal{KL}$ upper-bound construction.
   - `kl_classical_construction`, `kl_classical_construction_of_nonempty`: classical $\mathcal{KL}$
     stability upper-bound construction.
   - `kl_bound_map_zero`, `kl_bound_tendsto_zero`, `relaxed_kl_bound_not_map_zero_or_tendsto_zero`:
     origin vanishing, trajectory convergence, and relaxed-bound non-convergence separation
     (Remark 1).

## Source correspondence

- `lyapunovworkarxiv.tex` (`arXiv:2509.24689`):
  - Section 3.2: `\label{defkhalil}`, `\label{khalil}` (formalized via
    canonical `PaperLib.Dynamics.DiscreteStability.SontagLemma`).
  - Section 4.1: `\label{sontag}` (via `ODE.IsClassKL.exists_isClassKInf_exp_bound`),
    and Remark 1.
-/

public section

namespace Papers.arxiv_2509_24689

open Filter Metric Set
open scoped ENNReal Topology

/-! ## 1. Paper Comparison-Function API (`IsPaperClassL`, `IsPaperClassKL`) -/

section ComparisonAPI

namespace IsPaperClassL

variable {σ : ℝ → ℝ}

/-- Continuity of `σ` on `[0, ∞)`. -/
theorem continuousOn (h : IsPaperClassL σ) : ContinuousOn σ (Set.Ici 0) :=
  (isPaperClassL_iff.mp h).1

/-- Nonnegativity of `σ` on `[0, ∞)`. -/
theorem nonneg (h : IsPaperClassL σ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ σ t :=
  (isPaperClassL_iff.mp h).2.1 t ht

/-- Antitonicity of `σ` on `[0, ∞)`. -/
theorem antitoneOn (h : IsPaperClassL σ) : AntitoneOn σ (Set.Ici 0) :=
  (isPaperClassL_iff.mp h).2.2.1

/-- Asymptotic vanishing `lim_{t → +∞} σ t = 0`. -/
theorem tendsto_atTop (h : IsPaperClassL σ) : Filter.Tendsto σ Filter.atTop (𝓝 0) :=
  (isPaperClassL_iff.mp h).2.2.2

/-- Coercion from canonical strict `ODE.IsClassL` to `IsPaperClassL`. -/
theorem of_ode (h : ODE.IsClassL σ) : IsPaperClassL σ :=
  isPaperClassL_iff.mpr ⟨h.continuousOn, fun _ ht ↦ h.nonneg ht, h.antitoneOn, h.tendsto_zero⟩

/-- Scaling of `IsPaperClassL` by a nonnegative constant `c ≥ 0`. -/
theorem const_mul (h : IsPaperClassL σ) {c : ℝ} (hc : 0 ≤ c) :
    IsPaperClassL (fun t ↦ c * σ t) := by
  refine isPaperClassL_iff.mpr
    ⟨continuousOn_const.mul h.continuousOn, fun t ht ↦ mul_nonneg hc (h.nonneg ht),
      fun t₁ ht₁ t₂ ht₂ hle ↦ mul_le_mul_of_nonneg_left (h.antitoneOn ht₁ ht₂ hle) hc, ?_⟩
  simpa [mul_zero] using h.tendsto_atTop.const_mul c

/-- Postcomposition of `IsPaperClassL` by an `ODE.IsClassK` function preserves
`IsPaperClassL`. -/
theorem comp_outer {α : ℝ → ℝ} (hα : ODE.IsClassK α) (h : IsPaperClassL σ) :
    IsPaperClassL (fun t ↦ α (σ t)) := by
  refine isPaperClassL_iff.mpr
    ⟨hα.continuousOn.comp h.continuousOn fun _ ht ↦ h.nonneg ht,
      fun t ht ↦ hα.nonneg (h.nonneg ht),
      fun t₁ ht₁ t₂ ht₂ hle ↦
        hα.monotoneOn (h.nonneg ht₂) (h.nonneg ht₁) (h.antitoneOn ht₁ ht₂ hle), ?_⟩
  have hwithin : Filter.Tendsto σ Filter.atTop (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h.tendsto_atTop
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ h.nonneg ht)
  have hcont0 := (hα.continuousOn 0 le_rfl).tendsto
  rw [hα.map_zero] at hcont0
  exact hcont0.comp hwithin

end IsPaperClassL

namespace IsPaperClassKL

variable {γ : ℝ → ℝ → ℝ}

/-- First-argument `ODE.IsClassK` slice for `t ≥ 0`. -/
theorem isClassK_left (h : IsPaperClassKL γ) {t : ℝ} (ht : 0 ≤ t) :
    ODE.IsClassK (fun s ↦ γ s t) :=
  (isPaperClassKL_iff.mp h).1 t ht

/-- Second-argument `IsPaperClassL` slice for `s ≥ 0`. -/
theorem isClassL_right (h : IsPaperClassKL γ) {s : ℝ} (hs : 0 ≤ s) :
    IsPaperClassL (fun t ↦ γ s t) :=
  (isPaperClassKL_iff.mp h).2 s hs

/-- Coercion of `IsPaperClassKL` to canonical `ODE.IsClassKL`. -/
theorem to_ode (h : IsPaperClassKL γ) : ODE.IsClassKL γ :=
  ODE.isClassKL_iff.mpr
    ⟨fun _ ht ↦ ODE.isClassK_iff.mp (h.isClassK_left ht),
      fun _ hs ↦ ⟨(h.isClassL_right hs).antitoneOn, (h.isClassL_right hs).tendsto_atTop⟩⟩

/-- Nonnegativity of `γ s t` for `s ≥ 0` and `t ≥ 0`. -/
theorem nonneg (h : IsPaperClassKL γ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ γ s t :=
  (h.isClassK_left ht).nonneg hs

/-- Vanishing at zero in the spatial argument: `γ 0 t = 0` for `t ≥ 0`. -/
theorem map_zero_left (h : IsPaperClassKL γ) {t : ℝ} (ht : 0 ≤ t) : γ 0 t = 0 :=
  (h.isClassK_left ht).map_zero

/-- Postcomposition of `IsPaperClassKL` by an `ODE.IsClassK` function preserves
`IsPaperClassKL`. -/
theorem comp_outer {α : ℝ → ℝ} (hα : ODE.IsClassK α) (hγ : IsPaperClassKL γ) :
    IsPaperClassKL (fun s t ↦ α (γ s t)) :=
  isPaperClassKL_iff.mpr
    ⟨fun _ ht ↦ hα.comp (hγ.isClassK_left ht),
      fun _ hs ↦ (hγ.isClassL_right hs).comp_outer hα⟩

end IsPaperClassKL

/-- Every canonical `ODE.IsClassKInf` function restricts to `omegaUnitSet` on `[0, 1]`. -/
theorem isClassKInf_mem_omegaUnitSet {α : ℝ → ℝ} (h : ODE.IsClassKInf α) : α ∈ omegaUnitSet :=
  mem_omegaUnitSet_iff.mpr
    ⟨h.isClassK.continuousOn.mono Set.Icc_subset_Ici_self,
      h.isClassK.strictMonoOn.mono Set.Icc_subset_Ici_self⟩

end ComparisonAPI

/-! ## 2. Theoretical Constructions from $\mathcal{KL}$ Functions (Section 4.1) -/

section KLConstructions

/-- Any relaxed $\mathcal{KL}$ bound `φ (T^[k] x) ≤ γ (ψ x) k` with `ψ ∈ finSet X_in` nonnegative
on nonempty `X_in` automatically yields the standing finiteness assumption `HoldsMainAssum`. -/
theorem holdsMainAssum_of_relaxed_kl_bound {d : ℕ}
    {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ → ℝ}
    (hX_ne : X_in.Nonempty) (hγ : IsPaperClassKL γ)
    (hψ_fin : ψ ∈ finSet X_in) (hψ_nn : ∀ x ∈ X_in, 0 ≤ ψ x)
    (hbound : ∀ x ∈ X_in, ∀ k : ℕ, φ (T^[k] x) ≤ γ (ψ x) k) :
    HoldsMainAssum X_in T φ := by
  refine holdsMainAssum_iff.mpr ⟨hX_ne, fun k ↦ ?_⟩
  have hψ_bdd : BddAbove (ψ '' X_in) := mem_finSet_iff.mp hψ_fin
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hsup_nn : 0 ≤ stateSupOn ψ X_in := by
    rw [stateSupOn_apply]
    exact (hψ_nn x₀ hx₀).trans (le_csSup hψ_bdd ⟨x₀, hx₀, rfl⟩)
  refine ⟨γ (stateSupOn ψ X_in) k, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy
  have hle : ψ x ≤ stateSupOn ψ X_in := by
    rw [stateSupOn_apply]
    exact le_csSup hψ_bdd ⟨x, hx, rfl⟩
  exact (hbound x hx k).trans
    ((hγ.isClassK_left (Nat.cast_nonneg k)).monotoneOn (hψ_nn x hx) hsup_nn hle)

/-- **Relaxed $\mathcal{KL}$ Construction**:
given `HoldsMainAssum X_in T φ`, `IsPaperClassKL γ`, and `ψ ∈ finSet X_in` nonnegative on `X_in`
with `0 < stateSupOn ψ X_in` satisfying `φ (T^[k] x) ≤ γ (ψ x) k` for all `x ∈ X_in` and `k : ℕ`,
we have `dpcpStepVal X_in T φ ∈ bddAboveSeqSet`, `seqLimsup (dpcpStepVal X_in T φ) ≤ 0`,
nonemptiness of `strictLimsupRanks` under `HoldsPositivityAssum`, and a function `h` in
`ODE.IsClassKInf` with `(h, Real.exp (-1)) ∈ gammaPairs (dpcpStepVal X_in T φ)` (which is useful
under `HoldsPositivityAssum`). -/
theorem kl_relaxed_construction {d : ℕ}
    {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ → ℝ}
    (hmain : HoldsMainAssum X_in T φ) (hγ : IsPaperClassKL γ)
    (hψ_fin : ψ ∈ finSet X_in) (hψ_nn : ∀ x ∈ X_in, 0 ≤ ψ x)
    (hψ_pos : 0 < stateSupOn ψ X_in)
    (hbound : ∀ x ∈ X_in, ∀ k : ℕ, φ (T^[k] x) ≤ γ (ψ x) k) :
    dpcpStepVal X_in T φ ∈ bddAboveSeqSet ∧
      seqLimsup (dpcpStepVal X_in T φ) ≤ 0 ∧
      (HoldsPositivityAssum X_in T φ → (strictLimsupRanks (dpcpStepVal X_in T φ)).Nonempty) ∧
      ∃ h : ℝ → ℝ, ODE.IsClassKInf h ∧
        (h, Real.exp (-1)) ∈ gammaPairs (dpcpStepVal X_in T φ) ∧
        (HoldsPositivityAssum X_in T φ →
          IsUsefulPair (dpcpStepVal X_in T φ) h (Real.exp (-1))) := by
  obtain ⟨hX_ne, hν_bdd_step⟩ := holdsMainAssum_iff.mp hmain
  have hψ_bdd : BddAbove (ψ '' X_in) := mem_finSet_iff.mp hψ_fin
  let M : ℝ := stateSupOn ψ X_in
  have hM_pos : 0 < M := hψ_pos
  have hM_nn : 0 ≤ M := hM_pos.le
  have hν_le_γ : ∀ k : ℕ, dpcpStepVal X_in T φ k ≤ γ M k := fun k ↦ by
    rw [dpcpStepVal_apply]
    refine csSup_le (hX_ne.image _) fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hy
    have hle : ψ x ≤ M := by
      rw [show M = stateSupOn ψ X_in from rfl, stateSupOn_apply]
      exact le_csSup hψ_bdd ⟨x, hx, rfl⟩
    exact (hbound x hx k).trans
      ((hγ.isClassK_left (Nat.cast_nonneg k)).monotoneOn (hψ_nn x hx) hM_nn hle)
  have hν_bdd : dpcpStepVal X_in T φ ∈ bddAboveSeqSet := by
    refine mem_bddAboveSeqSet_iff.mpr ⟨γ M 0, fun y hy ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hy
    have hk_anti : γ M k ≤ γ M 0 :=
      (hγ.isClassL_right hM_nn).antitoneOn le_rfl (Nat.cast_nonneg k) (Nat.cast_nonneg k)
    exact (hν_le_γ k).trans hk_anti
  have hlimsup : seqLimsup (dpcpStepVal X_in T φ) ≤ 0 := by
    rw [seqLimsup_def]
    have hlim_real : Filter.Tendsto (fun k : ℕ ↦ γ M (k : ℝ)) Filter.atTop (𝓝 0) :=
      (hγ.isClassL_right hM_nn).tendsto_atTop.comp tendsto_natCast_atTop_atTop
    have hlim_ereal :
        Filter.Tendsto (fun k : ℕ ↦ (γ M (k : ℝ) : EReal)) Filter.atTop (𝓝 (0 : EReal)) := by
      simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr hlim_real
    have hle_lim :
        Filter.limsup (fun k : ℕ ↦ (dpcpStepVal X_in T φ k : EReal)) Filter.atTop ≤
          Filter.limsup (fun k : ℕ ↦ (γ M (k : ℝ) : EReal)) Filter.atTop :=
      Filter.limsup_le_limsup
        (Filter.Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hν_le_γ k))
    simpa only [hlim_ereal.limsup_eq] using hle_lim
  have hranks : HoldsPositivityAssum X_in T φ →
      (strictLimsupRanks (dpcpStepVal X_in T φ)).Nonempty := by
    intro hpos
    obtain ⟨k, x, hx, hφ_pos⟩ := holdsPositivityAssum_iff.mp hpos
    have hν_pos : 0 < dpcpStepVal X_in T φ k := by
      rw [dpcpStepVal_apply]
      exact lt_of_lt_of_le hφ_pos (le_csSup (hν_bdd_step k) ⟨x, hx, rfl⟩)
    refine ⟨k, mem_strictLimsupRanks_iff.mpr ?_⟩
    exact lt_of_le_of_lt hlimsup (EReal.coe_pos.mpr hν_pos)
  obtain ⟨θ₁, θ₂, hθ₁_inf, hθ₂_inf, hsontag⟩ := hγ.to_ode.exists_isClassKInf_exp_bound
  let c : ℝ := θ₂ M
  have hc_pos : 0 < c := hθ₂_inf.isClassK.pos hM_pos
  let h : ℝ → ℝ := fun s ↦ θ₁ (c * s)
  have hh_inf : ODE.IsClassKInf h := hθ₁_inf.comp (ODE.isClassKInf_mul_left hc_pos)
  have hh_omega : h ∈ omegaUnitSet := isClassKInf_mem_omegaUnitSet hh_inf
  have hβ_mem : Real.exp (-1) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hh_bound : ∀ k : ℕ, dpcpStepVal X_in T φ k ≤ h ((Real.exp (-1)) ^ k) := by
    intro k
    have hexp_eq : (Real.exp (-1)) ^ k = Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [dpcpStepVal_apply]
    refine csSup_le (hX_ne.image _) fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hy
    have h1 : φ (T^[k] x) ≤ γ (ψ x) k := hbound x hx k
    have h2 : γ (ψ x) k ≤ θ₁ (θ₂ (ψ x) * Real.exp (-(k : ℝ))) :=
      hsontag (ψ x) (hψ_nn x hx) k (Nat.cast_nonneg k)
    have hψ_le : ψ x ≤ M := by
      rw [show M = stateSupOn ψ X_in from rfl, stateSupOn_apply]
      exact le_csSup hψ_bdd ⟨x, hx, rfl⟩
    have hθ₂_le : θ₂ (ψ x) ≤ c := hθ₂_inf.isClassK.monotoneOn (hψ_nn x hx) hM_nn hψ_le
    have hprod_le : θ₂ (ψ x) * Real.exp (-(k : ℝ)) ≤ c * Real.exp (-(k : ℝ)) :=
      mul_le_mul_of_nonneg_right hθ₂_le (Real.exp_pos _).le
    have hprod_nn : 0 ≤ θ₂ (ψ x) * Real.exp (-(k : ℝ)) :=
      mul_nonneg (hθ₂_inf.isClassK.nonneg (hψ_nn x hx)) (Real.exp_pos _).le
    have h3 : θ₁ (θ₂ (ψ x) * Real.exp (-(k : ℝ))) ≤ θ₁ (c * Real.exp (-(k : ℝ))) :=
      hθ₁_inf.isClassK.monotoneOn hprod_nn (mul_nonneg hc_pos.le (Real.exp_pos _).le) hprod_le
    rw [hexp_eq]
    exact h1.trans (h2.trans h3)
  have hh_gamma : (h, Real.exp (-1)) ∈ gammaPairs (dpcpStepVal X_in T φ) :=
    mem_gammaPairs_iff.mpr ⟨hh_omega, hβ_mem, hh_bound⟩
  refine ⟨hν_bdd, hlimsup, hranks, h, hh_inf, hh_gamma, fun hpos ↦ ?_⟩
  obtain ⟨k, x, hx, hφ_pos⟩ := holdsPositivityAssum_iff.mp hpos
  have hν_pos : 0 < dpcpStepVal X_in T φ k := by
    rw [dpcpStepVal_apply]
    exact lt_of_lt_of_le hφ_pos (le_csSup (hν_bdd_step k) ⟨x, hx, rfl⟩)
  have hh0 : h 0 = 0 := by simp [h, hθ₁_inf.isClassK.map_zero]
  exact isUsefulPair_iff.mpr ⟨hh_gamma, ⟨k, mem_residualRanks_iff.mpr (by rwa [hh0])⟩⟩

/-- Classical $\mathcal{KL}$ stability bound `‖T^[k] x‖ ≤ γ ‖x‖ k` on a bounded nonempty set
`X_in` with continuous `φ` automatically implies `HoldsMainAssum X_in T φ`. -/
theorem holdsMainAssum_of_kl_bound {d : ℕ}
    {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ → ℝ}
    (hX_ne : X_in.Nonempty) (hφ_cont : Continuous φ) (hX_bdd : Bornology.IsBounded X_in)
    (hγ : IsPaperClassKL γ)
    (hbound : ∀ x ∈ X_in, ∀ k : ℕ, ‖T^[k] x‖ ≤ γ ‖x‖ k) :
    HoldsMainAssum X_in T φ := by
  refine holdsMainAssum_iff.mpr ⟨hX_ne, fun k ↦ ?_⟩
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).mp hX_bdd
  let R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  have hsub : T^[k] '' X_in ⊆ Metric.closedBall 0 (γ R₀ 0) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_le : ‖x‖ ≤ R₀ := by
      have hxR : x ∈ Metric.closedBall 0 R := hR hx
      rw [Metric.mem_closedBall, dist_zero_right] at hxR
      exact hxR.trans (le_max_left R 0)
    have h1 : ‖T^[k] x‖ ≤ γ ‖x‖ k := hbound x hx k
    have h2 : γ ‖x‖ k ≤ γ R₀ k :=
      (hγ.isClassK_left (Nat.cast_nonneg k)).monotoneOn (norm_nonneg x) hR₀_nn hx_le
    have h3 : γ R₀ k ≤ γ R₀ 0 :=
      (hγ.isClassL_right hR₀_nn).antitoneOn le_rfl (Nat.cast_nonneg k) (Nat.cast_nonneg k)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact h1.trans (h2.trans h3)
  have hcomp : IsCompact (φ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (γ R₀ 0)) :=
    (isCompact_closedBall 0 (γ R₀ 0)).image hφ_cont
  have himg_sub : (φ ∘ T^[k]) '' X_in ⊆
      φ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (γ R₀ 0) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨T^[k] x, hsub ⟨x, hx, rfl⟩, rfl⟩
  exact hcomp.bddAbove.mono himg_sub

/-- **Classical $\mathcal{KL}$ Construction**:
under `HoldsMainAssum X_in T φ`, `φ 0 = 0`, continuity of `φ`, boundedness of `X_in ≠ {0}`, and
a classical $\mathcal{KL}$ stability bound `‖T^[k] x‖ ≤ γ ‖x‖ k` on `X_in`, the conclusions of
`kl_relaxed_construction` hold. -/
theorem kl_classical_construction {d : ℕ}
    {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ → ℝ}
    (hmain : HoldsMainAssum X_in T φ) (hφ0 : φ 0 = 0) (hφ_cont : Continuous φ)
    (hX_bdd : Bornology.IsBounded X_in) (hX_ne_zero : X_in ≠ {0})
    (hγ : IsPaperClassKL γ)
    (hbound : ∀ x ∈ X_in, ∀ k : ℕ, ‖T^[k] x‖ ≤ γ ‖x‖ k) :
    dpcpStepVal X_in T φ ∈ bddAboveSeqSet ∧
      seqLimsup (dpcpStepVal X_in T φ) ≤ 0 ∧
      (HoldsPositivityAssum X_in T φ → (strictLimsupRanks (dpcpStepVal X_in T φ)).Nonempty) ∧
      ∃ h : ℝ → ℝ, ODE.IsClassKInf h ∧
        (h, Real.exp (-1)) ∈ gammaPairs (dpcpStepVal X_in T φ) ∧
        (HoldsPositivityAssum X_in T φ →
          IsUsefulPair (dpcpStepVal X_in T φ) h (Real.exp (-1))) := by
  let φBar : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max ‖x‖ (φ x)
  have hφBar_cont : Continuous φBar := continuous_norm.max hφ_cont
  have hφBar_pd : Dynamics.IsPosDefOn Set.univ φBar := by
    refine Dynamics.isPosDefOn_iff.mpr
      ⟨trivial, fun x _ ↦ (norm_nonneg x).trans (le_max_left _ _), fun x _ ↦ ⟨fun hx0 ↦ ?_,
        fun hx ↦ by simp [φBar, hx, hφ0]⟩⟩
    have hn : ‖x‖ ≤ 0 := hx0 ▸ le_max_left ‖x‖ (φ x)
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg x))
  have hφBar_coercive :
      Filter.Tendsto φBar (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) Filter.atTop :=
    Filter.tendsto_atTop_mono (fun x ↦ le_max_left ‖x‖ (φ x)) tendsto_norm_cobounded_atTop
  obtain ⟨_, α₂, _, hα₂_inf, hsand⟩ :=
    Dynamics.exists_isClassKInf_sandwich_of_isPosDefOn_univ hφBar_pd hφBar_cont hφBar_coercive
  let γ' : ℝ → ℝ → ℝ := fun s t ↦ α₂ (γ s t)
  have hγ' : IsPaperClassKL γ' := hγ.comp_outer hα₂_inf.isClassK
  have hbound' : ∀ x ∈ X_in, ∀ k : ℕ, φ (T^[k] x) ≤ γ' ‖x‖ k := by
    intro x hx k
    have hφ_le : φ (T^[k] x) ≤ α₂ ‖T^[k] x‖ :=
      (le_max_right ‖T^[k] x‖ (φ (T^[k] x))).trans (hsand (T^[k] x)).2
    have hα₂_mono : α₂ ‖T^[k] x‖ ≤ α₂ (γ ‖x‖ k) :=
      hα₂_inf.isClassK.monotoneOn (norm_nonneg _) (hγ.nonneg (norm_nonneg x) (Nat.cast_nonneg k))
        (hbound x hx k)
    exact hφ_le.trans hα₂_mono
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖
  have hψ_fin : ψ ∈ finSet X_in := by
    obtain ⟨R, hR⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).mp hX_bdd
    refine mem_finSet_iff.mpr ⟨R, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy
    simpa [ψ, Metric.mem_closedBall, dist_zero_right] using hR hx
  have hψ_nn : ∀ x ∈ X_in, 0 ≤ ψ x := fun x _ ↦ norm_nonneg x
  have hψ_pos : 0 < stateSupOn ψ X_in := by
    have hX_ne : X_in.Nonempty := (holdsMainAssum_iff.mp hmain).1
    have hex_ne : ∃ x₁ ∈ X_in, x₁ ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hX_ne_zero
      ext x
      exact ⟨fun hx ↦ hnot x hx, fun hx ↦ by
        obtain ⟨x₀, hx₀⟩ := hX_ne
        rw [Set.mem_singleton_iff.mp hx, ← hnot x₀ hx₀]
        exact hx₀⟩
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := hex_ne
    rw [stateSupOn_apply]
    exact lt_of_lt_of_le (norm_pos_iff.mpr hx₁_ne)
      (le_csSup (mem_finSet_iff.mp hψ_fin) ⟨x₁, hx₁, rfl⟩)
  exact kl_relaxed_construction hmain hγ' hψ_fin hψ_nn hψ_pos hbound'

/-- Self-contained version of `kl_classical_construction` deriving `HoldsMainAssum X_in T φ`
automatically from `X_in.Nonempty`, continuity of `φ`, boundedness of `X_in`, and the classical
$\mathcal{KL}$ stability bound. -/
theorem kl_classical_construction_of_nonempty {d : ℕ}
    {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ → ℝ}
    (hX_ne : X_in.Nonempty) (hφ0 : φ 0 = 0) (hφ_cont : Continuous φ)
    (hX_bdd : Bornology.IsBounded X_in) (hX_ne_zero : X_in ≠ {0})
    (hγ : IsPaperClassKL γ)
    (hbound : ∀ x ∈ X_in, ∀ k : ℕ, ‖T^[k] x‖ ≤ γ ‖x‖ k) :
    dpcpStepVal X_in T φ ∈ bddAboveSeqSet ∧
      seqLimsup (dpcpStepVal X_in T φ) ≤ 0 ∧
      (HoldsPositivityAssum X_in T φ → (strictLimsupRanks (dpcpStepVal X_in T φ)).Nonempty) ∧
      ∃ h : ℝ → ℝ, ODE.IsClassKInf h ∧
        (h, Real.exp (-1)) ∈ gammaPairs (dpcpStepVal X_in T φ) ∧
        (HoldsPositivityAssum X_in T φ → IsUsefulPair (dpcpStepVal X_in T φ) h (Real.exp (-1))) :=
  kl_classical_construction
    (holdsMainAssum_of_kl_bound hX_ne hφ_cont hX_bdd hγ hbound)
    hφ0 hφ_cont hX_bdd hX_ne_zero hγ hbound

/-- First statement of Remark 1: if the classical $\mathcal{KL}$ bound `‖T^[k] x‖ ≤ γ ‖x‖ k`
holds at `0 ∈ X_in`, then `T 0 = 0`. -/
theorem kl_bound_map_zero {d : ℕ}
    {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ → ℝ → ℝ}
    (hγ : IsPaperClassKL γ) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_in)
    (hbound : ∀ x ∈ X_in, ∀ k : ℕ, ‖T^[k] x‖ ≤ γ ‖x‖ k) :
    T 0 = 0 := by
  have h1 : ‖T 0‖ ≤ γ ‖(0 : EuclideanSpace ℝ (Fin d))‖ (1 : ℕ) := by
    simpa only [Function.iterate_one] using hbound 0 h0 1
  rw [norm_zero, Nat.cast_one, hγ.map_zero_left zero_le_one] at h1
  exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg (T 0)))

/-- Second statement of Remark 1: under the classical $\mathcal{KL}$ bound
`‖T^[k] x‖ ≤ γ ‖x‖ k`, every trajectory `(T^[k] x)` starting in `X_in` converges to `0`. -/
theorem kl_bound_tendsto_zero {d : ℕ}
    {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ → ℝ → ℝ}
    (hγ : IsPaperClassKL γ)
    (hbound : ∀ x ∈ X_in, ∀ k : ℕ, ‖T^[k] x‖ ≤ γ ‖x‖ k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X_in) :
    Filter.Tendsto (fun k : ℕ ↦ T^[k] x) Filter.atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hlim : Filter.Tendsto (fun k : ℕ ↦ γ ‖x‖ (k : ℝ)) Filter.atTop (𝓝 0) :=
    (hγ.isClassL_right (norm_nonneg x)).tendsto_atTop.comp tendsto_natCast_atTop_atTop
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hbound x hx k) hlim

/-- Third statement of Remark 1: the relaxed $\mathcal{KL}$ bound `φ (T^[k] x) ≤ γ (ψ x) k` of
`kl_relaxed_construction` does not force `T 0 = 0` or `T^[k] x → 0`. -/
theorem relaxed_kl_bound_not_map_zero_or_tendsto_zero :
    ∃ (X_in : Set (EuclideanSpace ℝ (Fin 1)))
      (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (φ ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (γ : ℝ → ℝ → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      x₀ ∈ X_in ∧ HoldsMainAssum X_in T φ ∧ φ 0 = 0 ∧ IsPaperClassKL γ ∧
        ψ ∈ finSet X_in ∧ (∀ x ∈ X_in, 0 ≤ ψ x) ∧ 0 < stateSupOn ψ X_in ∧
        (∀ x ∈ X_in, ∀ k : ℕ, φ (T^[k] x) ≤ γ (ψ x) k) ∧
        T 0 ≠ 0 ∧ ¬ Filter.Tendsto (fun k : ℕ ↦ T^[k] x₀) Filter.atTop (𝓝 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let X_in : Set (EuclideanSpace ℝ (Fin 1)) := {x₀}
  let T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x₀
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let γ : ℝ → ℝ → ℝ := fun s t ↦ s * Real.exp (-t)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have h0 : x₀ 0 = 0 := by rw [h]; rfl
    simp [x₀] at h0
  have hmain : HoldsMainAssum X_in T φ :=
    holdsMainAssum_iff.mpr ⟨⟨x₀, Set.mem_singleton x₀⟩, fun _ ↦ ⟨0, by simp [X_in, φ]⟩⟩
  have hγ : IsPaperClassKL γ := by
    refine isPaperClassKL_iff.mpr ⟨fun t _ ↦ ?_, fun s hs ↦ ?_⟩
    · convert ODE.isClassK_mul_left (Real.exp_pos (-t)) using 1
      ext s
      dsimp [γ]
      ring
    · simpa [γ, neg_one_mul] using
        (IsPaperClassL.of_ode (ODE.isClassL_exp_neg zero_lt_one)).const_mul hs
  have hψ_fin : ψ ∈ finSet X_in := mem_finSet_iff.mpr ⟨1, by simp [X_in, ψ]⟩
  have hψ_sup : 0 < stateSupOn ψ X_in := by
    rw [stateSupOn_apply]
    have himg : ψ '' X_in = {1} := by simp [X_in, ψ]
    rw [himg, csSup_singleton]
    exact zero_lt_one
  have hbound : ∀ x ∈ X_in, ∀ k : ℕ, φ (T^[k] x) ≤ γ (ψ x) k := by
    intro x _ k
    dsimp [φ, ψ, γ]
    positivity
  have hnot_tendsto : ¬ Filter.Tendsto (fun k : ℕ ↦ T^[k] x₀) Filter.atTop (𝓝 0) := by
    intro hlim
    have hev : ∀ k : ℕ, 1 ≤ k → T^[k] x₀ = x₀ := fun k hk ↦ by
      cases k with
      | zero => omega
      | succ k => simp [T, Function.iterate_succ_apply']
    have hlim' : Filter.Tendsto (fun _ : ℕ ↦ x₀) Filter.atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) :=
      hlim.congr' (Filter.eventually_atTop.mpr ⟨1, hev⟩)
    exact hx₀_ne (tendsto_const_nhds_iff.mp hlim')
  exact ⟨X_in, T, φ, ψ, γ, x₀, Set.mem_singleton x₀, hmain, rfl, hγ, hψ_fin,
    fun _ _ ↦ zero_le_one, hψ_sup, hbound, hx₀_ne, hnot_tendsto⟩

end KLConstructions

end Papers.arxiv_2509_24689
