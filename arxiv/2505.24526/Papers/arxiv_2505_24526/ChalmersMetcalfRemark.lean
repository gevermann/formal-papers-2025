module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.ProjectionConstants
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Chalmers–Metcalf Counterexample on Infinite-Dimensional $\ell_\infty$

This module formalizes Remark 3.5 of Tomasz Kobos, *Spaces with
the maximal projection constant revisited* (`arXiv:2505.24526v2`), uniformly over any `RCLike`
scalar field `𝕜`, proved under standard Lean axioms.

Taking $v = (1, 1, \dots) \in \ell_\infty(\mathbb{N}, \mathbb{K})$ and the one-dimensional
subspace $X = \mathrm{span}_{\mathbb{K}}\{v\}$, we have $\lambda(X) = \lambda(X, \ell_\infty) = 1$.
Using a norm-one functional $f \in (\ell_\infty)^*$ with $f(v) = 1$ and $f(e_i) = 0$ for all
$i \in \mathbb{N}$ (constructed via Hahn–Banach), the operator $E(x) = (x_0 + f(x)) v$ preserves
$X$, satisfies $E(e_0) = v$ and $E(e_i) = 0$ for $i \ge 1$ so $\sum_i \|E(e_i)\|_\infty = 1$,
yet restricts to $2 \cdot \mathrm{id}_X$ on $X$, giving
$\mathrm{tr}(E|_X) = 2 > 1 = \lambda(X)$.

## Main definitions

- `Papers.arxiv_2505_24526.lpTopOnes`: the all-ones sequence $(1, 1, \dots)$ in
  `lp (fun _ : ℕ ↦ 𝕜) ∞`.

## Main results

- `Papers.arxiv_2505_24526.exists_banachLimit_lpTop`: existence of a norm-one functional
  `f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)` satisfying `‖f‖ = 1`, `f (lpTopOnes 𝕜) = 1`, and
  `∀ i, f (lp.single ∞ i 1) = 0`.
- `remark_3_5_chalmersMetcalf_lp_top_counterexample`: Remark 3.5, constructing the operator
  $E(x) = (x_0 + f(x)) v$ on
  $\ell_\infty(\mathbb{N}, \mathbb{K})$ violating the finite-dimensional Chalmers–Metcalf trace
  bound.

## Source correspondence

Corresponds to Remark 3.5 (`\label{remarkcounterexample}`, lines 480–486) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped ENNReal

universe u

/-- The constant all-ones sequence `v = (1, 1, …)` in `lp (fun _ : ℕ ↦ 𝕜) ∞`. -/
noncomputable def lpTopOnes (𝕜 : Type u) [RCLike 𝕜] : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  ⟨fun _ ↦ (1 : 𝕜), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩

variable {𝕜 : Type u} [RCLike 𝕜]

theorem lpTopOnes_apply (k : ℕ) : (lpTopOnes 𝕜 : ℕ → 𝕜) k = 1 := by rfl

@[simp]
theorem norm_lpTopOnes : ‖lpTopOnes 𝕜‖ = 1 := by
  refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun _ ↦ by
    rw [lpTopOnes_apply, norm_one]) ?_
  have h0 := lp.norm_apply_le_norm ENNReal.top_ne_zero (lpTopOnes 𝕜) 0
  rwa [lpTopOnes_apply, norm_one] at h0

theorem lpTopOnes_ne_zero : lpTopOnes 𝕜 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_lpTopOnes]
  exact one_ne_zero

/-- The one-dimensional subspace `X = span {v}` of `lp (fun _ : ℕ ↦ 𝕜) ∞` spanned by
`v = (1, 1, …)` is finite-dimensional of dimension `1` and has both relative and absolute
projection constant equal to `1`. -/
theorem lpTopOnes_span_projectionConstants :
    let X : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := Submodule.span 𝕜 {lpTopOnes 𝕜}
    FiniteDimensional 𝕜 X ∧
      Module.finrank 𝕜 X = 1 ∧
      X.relativeProjectionConstant = 1 ∧
      NormedSpace.projectionConstant 𝕜 X = 1 := by
  intro X
  have hfd : FiniteDimensional 𝕜 X :=
    Module.Finite.span_of_finite 𝕜 (Set.finite_singleton (lpTopOnes 𝕜))
  have hdim : Module.finrank 𝕜 X = 1 := finrank_span_singleton (lpTopOnes_ne_zero (𝕜 := 𝕜))
  have hnt : Nontrivial X :=
    ⟨⟨0, ⟨lpTopOnes 𝕜, Submodule.mem_span_singleton_self (lpTopOnes 𝕜)⟩,
      fun h ↦ lpTopOnes_ne_zero (congrArg Subtype.val h.symm)⟩⟩
  have hrel_le : X.relativeProjectionConstant ≤ 1 := by
    have hks := X.relativeProjectionConstant_le_sqrt_finrank
    simpa [hdim] using hks
  have hrel : X.relativeProjectionConstant = 1 :=
    le_antisymm hrel_le X.one_le_relativeProjectionConstant
  have habs : NormedSpace.projectionConstant 𝕜 X = 1 := by
    have hEq := NormedSpace.projectionConstant_eq_relativeProjectionConstant_lp_top X.subtypeₗᵢ
    have hrange : LinearMap.range X.subtypeₗᵢ.toLinearMap = X := Submodule.range_subtype X
    rw [hEq, hrange, hrel]
  exact ⟨hfd, hdim, hrel, habs⟩

/-- Existence of a norm-one continuous linear functional `f` on `lp (fun _ : ℕ ↦ 𝕜) ∞` satisfying
`‖f‖ = 1`, `f (lpTopOnes 𝕜) = 1`, and `f (lp.single ∞ i 1) = 0` for every `i : ℕ`. -/
theorem exists_banachLimit_lpTop :
    ∃ f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      ‖f‖ = 1 ∧
      f (lpTopOnes 𝕜) = 1 ∧
      ∀ i : ℕ, f (lp.single ∞ i (1 : 𝕜)) = 0 := by
  let v : lp (fun _ : ℕ ↦ 𝕜) ∞ := lpTopOnes 𝕜
  let V₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
    { carrier := {y | ∃ N : ℕ, ∀ k, N ≤ k → (y : ℕ → 𝕜) k = 0}
      zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
      add_mem' := fun {a b} ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦
        ⟨max N₁ N₂, fun k hk ↦ by
          change (a : ℕ → 𝕜) k + (b : ℕ → 𝕜) k = 0
          rw [h₁ k ((le_max_left _ _).trans hk), h₂ k ((le_max_right _ _).trans hk), add_zero]⟩
      smul_mem' := fun c {y} ⟨N, hN⟩ ↦
        ⟨N, fun k hk ↦ by
          change c * (y : ℕ → 𝕜) k = 0
          rw [hN k hk, mul_zero]⟩ }
  have hnorm_ge (c : 𝕜) (y : V₀) : ‖c‖ ≤ ‖c • v + y.1‖ := by
    obtain ⟨N, hN⟩ := y.2
    have hcoord : ((c • v + y.1 : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) N = c := by
      change c * (v : ℕ → 𝕜) N + (y.1 : ℕ → 𝕜) N = c
      rw [lpTopOnes_apply N, hN N le_rfl, mul_one, add_zero]
    have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (c • v + y.1) N
    rwa [hcoord] at hle
  let W_lin : (𝕜 × V₀) →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    { toFun := fun p ↦ p.1 • v + p.2.1
      map_add' := fun p q ↦ by dsimp; rw [add_smul]; abel
      map_smul' := fun c p ↦ by dsimp; rw [smul_add, mul_smul] }
  have hW_inj : Function.Injective W_lin := by
    intro p q hpq
    have hsub : W_lin (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hr0 : ‖p.1 - q.1‖ ≤ 0 := by
      have hle := hnorm_ge (p.1 - q.1) (p.2 - q.2)
      change ‖p.1 - q.1‖ ≤ ‖W_lin (p - q)‖ at hle
      simpa [hsub] using hle
    have hc : p.1 = q.1 := sub_eq_zero.mp (norm_le_zero_iff.mp hr0)
    have hy : p.2 = q.2 := by
      apply Subtype.ext
      have hW : p.1 • v + p.2.1 = q.1 • v + q.2.1 := hpq
      rw [hc] at hW
      exact add_left_cancel hW
    exact Prod.ext hc hy
  let eW : (𝕜 × V₀) ≃ₗ[𝕜] LinearMap.range W_lin := LinearEquiv.ofInjective W_lin hW_inj
  let ψ_lin : LinearMap.range W_lin →ₗ[𝕜] 𝕜 := (LinearMap.fst 𝕜 𝕜 V₀).comp eW.symm.toLinearMap
  have hψ_bound : ∀ u : LinearMap.range W_lin, ‖ψ_lin u‖ ≤ 1 * ‖u‖ := fun u ↦ by
    rw [one_mul]
    set p := eW.symm u
    have hu : (u : lp (fun _ : ℕ ↦ 𝕜) ∞) = p.1 • v + p.2.1 :=
      (congrArg Subtype.val (eW.apply_symm_apply u)).symm
    change ‖p.1‖ ≤ ‖(u : lp (fun _ : ℕ ↦ 𝕜) ∞)‖
    rw [hu]
    exact hnorm_ge p.1 p.2
  let ψ : StrongDual 𝕜 (LinearMap.range W_lin) := ψ_lin.mkContinuous 1 hψ_bound
  have hv_mem : v ∈ LinearMap.range W_lin := ⟨(1, 0), by simp [W_lin]⟩
  have heW_v : eW.symm ⟨v, hv_mem⟩ = (1, 0) :=
    eW.symm_apply_eq.mpr (Subtype.ext (by simp [eW, W_lin]))
  have hψ_v : ψ ⟨v, hv_mem⟩ = 1 := by
    change ψ_lin ⟨v, hv_mem⟩ = 1
    simp [ψ_lin, heW_v]
  have hψ_norm : ‖ψ‖ = 1 := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
    have hle := ψ.le_opNorm ⟨v, hv_mem⟩
    have hv_sub_norm : ‖(⟨v, hv_mem⟩ : LinearMap.range W_lin)‖ = 1 := by
      change ‖v‖ = 1
      exact norm_lpTopOnes
    rw [hψ_v, hv_sub_norm, norm_one, mul_one] at hle
    exact hle
  obtain ⟨f, hf_ext, hf_norm⟩ := exists_extension_norm_eq (LinearMap.range W_lin) ψ
  refine ⟨f, by rw [hf_norm, hψ_norm], ?_, fun i ↦ ?_⟩
  · have hext : f v = ψ ⟨v, hv_mem⟩ := hf_ext ⟨v, hv_mem⟩
    rw [hext, hψ_v]
  · let ei : lp (fun _ : ℕ ↦ 𝕜) ∞ := lp.single ∞ i (1 : 𝕜)
    have hmem_V₀ : ei ∈ V₀ :=
      ⟨i + 1, fun m hm ↦ lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) ∞ i (1 : 𝕜) (j := m) (by omega)⟩
    let sV : V₀ := ⟨ei, hmem_V₀⟩
    have hmem : ei ∈ LinearMap.range W_lin := ⟨(0, sV), by simp [W_lin, sV]⟩
    have heW : eW.symm ⟨ei, hmem⟩ = (0, sV) :=
      eW.symm_apply_eq.mpr (Subtype.ext (by simp [eW, W_lin, sV]))
    have hext : f ei = ψ ⟨ei, hmem⟩ := hf_ext ⟨ei, hmem⟩
    rw [show lp.single ∞ i (1 : 𝕜) = ei from rfl, hext]
    change ψ_lin ⟨ei, hmem⟩ = 0
    simp [ψ_lin, heW]

/-- **Remark 3.5**: for `v = (1, 1, …) ∈ lp (fun _ : ℕ ↦ 𝕜) ∞`
and `X = span {v}`, we have `dim X = 1` and `λ(X) = λ(X, ℓ_∞) = 1`. Using a norm-one functional
`f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)` with `f v = 1` and `f (e_i) = 0` for all `i : ℕ`,
the operator `E x = (x 0 + f x) • v` preserves `X`, satisfies `E (e_0) = v` and `E (e_i) = 0` for
`i ≠ 0` (hence `∑' i, ‖E (e_i)‖ = 1`), yet restricts to `2 • id_X` on `X`, so
`trace (E|_X) = 2` and `λ(X).toReal < ‖trace (E|_X)‖`. -/
theorem remark_3_5_chalmersMetcalf_lp_top_counterexample :
    let v : lp (fun _ : ℕ ↦ 𝕜) ∞ := lpTopOnes 𝕜
    let X : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := Submodule.span 𝕜 {v}
    FiniteDimensional 𝕜 X ∧
      Module.finrank 𝕜 X = 1 ∧
      X.relativeProjectionConstant = 1 ∧
      NormedSpace.projectionConstant 𝕜 X = 1 ∧
      ∃ (f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
        (E : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞)
        (hX : ∀ x ∈ X, E x ∈ X),
        ‖f‖ = 1 ∧
        f v = 1 ∧
        (∀ i : ℕ, f (lp.single ∞ i (1 : 𝕜)) = 0) ∧
        (∀ x, E x = ((x : ℕ → 𝕜) 0 + f x) • v) ∧
        E (lp.single ∞ 0 (1 : 𝕜)) = v ∧
        (∀ i : ℕ, i ≠ 0 → E (lp.single ∞ i (1 : 𝕜)) = 0) ∧
        HasSum (fun i : ℕ ↦ ‖E (lp.single ∞ i (1 : 𝕜))‖) 1 ∧
        (∑' i : ℕ, ‖E (lp.single ∞ i (1 : 𝕜))‖) = 1 ∧
        E.toLinearMap.restrict hX = (2 : 𝕜) • LinearMap.id ∧
        LinearMap.trace 𝕜 X (E.toLinearMap.restrict hX) = 2 ∧
        (NormedSpace.projectionConstant 𝕜 X).toReal <
          ‖LinearMap.trace 𝕜 X (E.toLinearMap.restrict hX)‖ := by
  intro v X
  obtain ⟨hfd, hdim, hrel, habs⟩ := lpTopOnes_span_projectionConstants (𝕜 := 𝕜)
  obtain ⟨f, hf_norm, hf_v, hf_single⟩ := exists_banachLimit_lpTop (𝕜 := 𝕜)
  let π₀_lin : lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦ (x : ℕ → 𝕜) 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let π₀ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
    π₀_lin.mkContinuous 1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x 0
  let E : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    ((ContinuousLinearMap.id 𝕜 𝕜).smulRight v).comp (π₀ + f)
  have hE_apply (x : lp (fun _ : ℕ ↦ 𝕜) ∞) : E x = ((x : ℕ → 𝕜) 0 + f x) • v := rfl
  have hX : ∀ x ∈ X, E x ∈ X := fun x _ ↦ by
    rw [hE_apply]
    exact Submodule.smul_mem X _ (Submodule.mem_span_singleton_self v)
  have hE0 : E (lp.single ∞ 0 (1 : 𝕜)) = v := by
    rw [hE_apply, hf_single 0, add_zero]
    have hs0 : ((lp.single ∞ 0 (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) 0 = 1 :=
      lp.single_apply_self (E := fun _ : ℕ ↦ 𝕜) ∞ 0 (1 : 𝕜)
    rw [hs0, one_smul]
  have hEne : ∀ i : ℕ, i ≠ 0 → E (lp.single ∞ i (1 : 𝕜)) = 0 := fun i hi ↦ by
    rw [hE_apply, hf_single i, add_zero]
    have hsi : ((lp.single ∞ i (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) 0 = 0 :=
      lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) ∞ i (1 : 𝕜) (j := 0) (Ne.symm hi)
    rw [hsi, zero_smul]
  have hhasSum : HasSum (fun i : ℕ ↦ ‖E (lp.single ∞ i (1 : 𝕜))‖) 1 := by
    have hterm (i : ℕ) : ‖E (lp.single ∞ i (1 : 𝕜))‖ = if i = 0 then 1 else 0 := by
      split_ifs with hi
      · subst hi; rw [hE0]; exact norm_lpTopOnes
      · rw [hEne i hi, norm_zero]
    simp_rw [hterm]
    exact hasSum_ite_eq 0 1
  have htsum : (∑' i : ℕ, ‖E (lp.single ∞ i (1 : 𝕜))‖) = 1 := hhasSum.tsum_eq
  have hEv : E v = (2 : 𝕜) • v := by
    rw [hE_apply, lpTopOnes_apply 0, hf_v, one_add_one_eq_two]
  have hrest : E.toLinearMap.restrict hX = (2 : 𝕜) • LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    apply Subtype.ext
    change E (c • v) = (2 : 𝕜) • (c • v)
    rw [map_smul, hEv, smul_comm]
  have htrace : LinearMap.trace 𝕜 X (E.toLinearMap.restrict hX) = 2 := by
    rw [hrest, map_smul, LinearMap.trace_id, hdim, Nat.cast_one, smul_eq_mul, mul_one]
  have hlt : (NormedSpace.projectionConstant 𝕜 X).toReal <
      ‖LinearMap.trace 𝕜 X (E.toLinearMap.restrict hX)‖ := by
    rw [habs, ENNReal.toReal_one, htrace]
    have h2 : ‖(2 : 𝕜)‖ = 2 := by
      rw [← RCLike.ofReal_ofNat (K := 𝕜) 2, RCLike.norm_ofReal]
      norm_num
    rw [h2]
    norm_num
  exact ⟨hfd, hdim, hrel, habs, f, E, hX, hf_norm, hf_v, hf_single, hE_apply, hE0, hEne,
    hhasSum, htsum, hrest, htrace, hlt⟩

end Papers.arxiv_2505_24526
