module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
"Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
https://arxiv.org/abs/2511.05783.
Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2511_05783.Definitions
public import Papers.arxiv_2511_05783.RegularizedInitialData

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Parabolic Limit Tools: Compactness, Gauge Convergence, and Energy Dissipation

This module provides reusable analytical tools for passing regularized non-cylindrical parabolic
solutions `v^{ε_n}, y^{ε_n}` to the limit `ε_n → 0⁺` and verifying all clauses of
`IsSystemSolution` for Section 3.2, part (3) of Lingyang Liu,
*"Stability of parabolic equations in non-cylindrical domains"* (`arXiv:2511.05783`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_05783.exists_subseq_tendstoUniformlyOn_box`:
  sequential Arzelà-Ascoli compactness on compact space-time rectangles `[a, b] × [c, d]`.
- `Papers.arxiv_2511_05783.exists_subseq_tendstoUniformlyOn_box_tuple`:
  joint subsequence extraction for `Fin m`-indexed equicontinuous families on compact boxes.
- `Papers.arxiv_2511_05783.exists_diagonal_subseq`:
  Cantor diagonal subsequence extraction for countable nested exhaustion families.
- `Papers.arxiv_2511_05783.c21_limit_on_box`:
  `C^{2,1}` uniform-limit differentiation and joint Fréchet differentiability on interior boxes.
- `Papers.arxiv_2511_05783.gaugeFactorZero`,
  `Papers.arxiv_2511_05783.gaugeFactorDx`,
  `Papers.arxiv_2511_05783.gaugeFactorDxx`,
  `Papers.arxiv_2511_05783.gaugeFactorDt`,
  `Papers.arxiv_2511_05783.gaugeFactor_c21_tendstoUniformlyOn`:
  explicit `C^{2,1}` partial derivatives of `gaugeFactor` and uniform convergence as `ε → 0⁺`.
- `Papers.arxiv_2511_05783.isSystemSolution_of_classical_bounds`:
  direct energy-dissipation and `IsSystemSolution` constructor from classical PDE and uniform
  boundary/derivative bounds.
-/

public section

namespace Papers.arxiv_2511_05783

open Filter MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ENNReal RealInnerProductSpace

/-! ### Part 1: Sequential Arzelà-Ascoli on Compact Boxes and Diagonal Extraction -/

/-- Sequential Arzelà-Ascoli theorem on a compact rectangle `Icc a b ×ˢ Icc c d ⊆ ℝ × ℝ`:
every uniformly bounded, uniformly equicontinuous sequence of continuous functions admits a
strictly increasing subsequence converging uniformly to a continuous limit on the box. -/
theorem exists_subseq_tendstoUniformlyOn_box {a b c d : ℝ} {f : ℕ → ℝ × ℝ → ℝ}
    (hcont : ∀ n, ContinuousOn (f n) (Icc a b ×ˢ Icc c d))
    (hbdd : ∃ M : ℝ, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc c d, |f n p| ≤ M)
    (hequi : ∀ η > 0, ∃ δ > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc c d, ∀ q ∈ Icc a b ×ˢ Icc c d,
      dist p q < δ → |f n p - f n q| < η) :
    ∃ (σ : ℕ → ℕ) (g : ℝ × ℝ → ℝ), StrictMono σ ∧
      ContinuousOn g (Icc a b ×ˢ Icc c d) ∧
      TendstoUniformlyOn (fun k ↦ f (σ k)) g atTop (Icc a b ×ˢ Icc c d) := by
  classical
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  obtain ⟨M, hM⟩ := hbdd
  let F : ℕ → BoundedContinuousFunction K ℝ := fun n ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : K ↦ f n x.1, continuousOn_iff_continuous_domRestrict.mp (hcont n)⟩
      (2 * max M 0) fun x y ↦ by
        change dist (f n x.1) (f n y.1) ≤ 2 * max M 0
        rw [Real.dist_eq]
        have hx : |f n x.1| ≤ max M 0 := (hM n x.1 x.2).trans (le_max_left _ _)
        have hy : |f n y.1| ≤ max M 0 := (hM n y.1 y.2).trans (le_max_left _ _)
        calc
          |f n x.1 - f n y.1| ≤ |f n x.1| + |f n y.1| := abs_sub _ _
          _ ≤ max M 0 + max M 0 := add_le_add hx hy
          _ = 2 * max M 0 := by ring
  have hin : ∀ g ∈ Set.range F, ∀ x : K, g x ∈ Icc (-max M 0) (max M 0) := by
    rintro _ ⟨n, rfl⟩ x
    have hx : |f n x.1| ≤ max M 0 := (hM n x.1 x.2).trans (le_max_left _ _)
    exact abs_le.mp hx
  have heq : Equicontinuous (fun (g : Set.range F) (x : K) ↦ (g : K →ᵇ ℝ) x) := by
    refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro η hη
    obtain ⟨δ, hδ, hδ_eq⟩ := hequi η hη
    refine ⟨δ, hδ, fun x y hxy g ↦ ?_⟩
    obtain ⟨n, hn⟩ := g.2
    rw [← hn]
    change dist (f n x.1) (f n y.1) < η
    rw [Real.dist_eq]
    exact hδ_eq n x.1 x.2 y.1 y.2 hxy
  have hcomp : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-max M 0) (max M 0)) isCompact_Icc
      (Set.range F) (fun g x hg ↦ hin g hg x) heq
  obtain ⟨G, _, σ, hσ, hlim⟩ := hcomp.isSeqCompact (fun n ↦ subset_closure ⟨n, rfl⟩)
  let g : ℝ × ℝ → ℝ := fun p ↦ if h : p ∈ K then G ⟨p, h⟩ else 0
  have hres : K.domRestrict g = G := by
    ext x
    simp [g, x.2]
  have hg_cont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict, hres]
    exact G.continuous
  have hlim_unif : TendstoUniformly (fun k (x : K) ↦ F (σ k) x) (fun x : K ↦ G x) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hg_unif : TendstoUniformlyOn (fun k ↦ f (σ k)) g atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    rw [Metric.tendstoUniformly_iff] at hlim_unif
    intro ε hε
    filter_upwards [hlim_unif ε hε] with k hk p hp
    have hkp : dist (G ⟨p, hp⟩) (f (σ k) p) < ε := hk ⟨p, hp⟩
    simpa [g, hp] using hkp
  exact ⟨σ, g, hσ, hg_cont, hg_unif⟩

/-- Joint sequential Arzelà-Ascoli theorem for a finite tuple `Fin m` of uniformly bounded,
equicontinuous sequences of continuous functions on a compact rectangle `Icc a b ×ˢ Icc c d`. -/
theorem exists_subseq_tendstoUniformlyOn_box_tuple {m : ℕ} {a b c d : ℝ}
    {f : ℕ → Fin m → ℝ × ℝ → ℝ}
    (hcont : ∀ n i, ContinuousOn (f n i) (Icc a b ×ˢ Icc c d))
    (hbdd : ∀ i, ∃ M : ℝ, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc c d, |f n i p| ≤ M)
    (hequi : ∀ i, ∀ η > 0, ∃ δ > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc c d,
      ∀ q ∈ Icc a b ×ˢ Icc c d, dist p q < δ → |f n i p - f n i q| < η) :
    ∃ (σ : ℕ → ℕ) (g : Fin m → ℝ × ℝ → ℝ), StrictMono σ ∧
      (∀ i, ContinuousOn (g i) (Icc a b ×ˢ Icc c d)) ∧
      (∀ i, TendstoUniformlyOn (fun k ↦ f (σ k) i) (g i) atTop (Icc a b ×ˢ Icc c d)) := by
  induction m with
  | zero =>
    exact ⟨id, Fin.elim0, strictMono_id, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨σ₁, g₁, hσ₁, hg₁_cont, hg₁_unif⟩ := ih
      (f := fun n i ↦ f n i.castSucc)
      (fun n i ↦ hcont n i.castSucc)
      (fun i ↦ hbdd i.castSucc)
      (fun i ↦ hequi i.castSucc)
    obtain ⟨M, hM⟩ := hbdd (Fin.last m)
    obtain ⟨τ, gLast, hτ, hgLast_cont, hgLast_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_box
        (f := fun k ↦ f (σ₁ k) (Fin.last m))
        (fun k ↦ hcont (σ₁ k) (Fin.last m))
        ⟨M, fun k p hp ↦ hM (σ₁ k) p hp⟩
        (fun η hη ↦ by
          obtain ⟨δ, hδ, hδ_eq⟩ := hequi (Fin.last m) η hη
          exact ⟨δ, hδ, fun k p hp q hq hdist ↦ hδ_eq (σ₁ k) p hp q hq hdist⟩)
    refine ⟨σ₁ ∘ τ, Fin.snoc g₁ gLast, hσ₁.comp hτ, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hgLast_cont
      · simpa using hg₁_cont j
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Function.comp_def] using hgLast_unif
      · intro u hu
        simpa [Function.comp_def] using hτ.tendsto_atTop.eventually (hg₁_unif j u hu)

/-- Cantor diagonal subsequence extraction: given a countable family of shift-invariant,
subsequence-hereditary properties `P n σ` such that every strictly increasing `σ` admits a
further subsequence satisfying `P n`, there exists a single strictly increasing `σ` satisfying
`P n σ` for all `n : ℕ`. -/
theorem exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hsub : ∀ n (σ τ : ℕ → ℕ), StrictMono τ → P n σ → P n (σ ∘ τ))
    (hshift : ∀ n (σ : ℕ → ℕ) (k₀ : ℕ), P n (fun j ↦ σ (k₀ + j)) → P n σ)
    (hstep : ∀ n (σ : ℕ → ℕ), StrictMono σ → ∃ τ, StrictMono τ ∧ P n (σ ∘ τ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ n, P n σ := by
  classical
  let next : ∀ (n : ℕ) (p : {φ : ℕ → ℕ // StrictMono φ}),
      {τ : ℕ → ℕ // StrictMono τ ∧ P n (p.1 ∘ τ)} := fun n p ↦
    ⟨Classical.choose (hstep n p.1 p.2), Classical.choose_spec (hstep n p.1 p.2)⟩
  let seq : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun n p ↦ ⟨p.1 ∘ (next n p).1, p.2.comp (next n p).2.1⟩
  let τ : ℕ → ℕ → ℕ := fun n ↦ (next n (seq n)).1
  have hτ_mono : ∀ n, StrictMono (τ n) := fun n ↦ (next n (seq n)).2.1
  have hseq_succ : ∀ n, (seq (n + 1)).1 = (seq n).1 ∘ τ n := fun _ ↦ rfl
  have hseq_P : ∀ n, P n (seq (n + 1)).1 := fun n ↦ (next n (seq n)).2.2
  let trans : ℕ → ℕ → ℕ → ℕ := fun m ↦ Nat.rec id fun d f ↦ f ∘ τ (m + d)
  have htrans_mono : ∀ m d, StrictMono (trans m d) := by
    intro m d
    induction d with
    | zero => exact strictMono_id
    | succ d ih => exact ih.comp (hτ_mono (m + d))
  have htrans_eq : ∀ m d, (seq (m + d)).1 = (seq m).1 ∘ trans m d := by
    intro m d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, hseq_succ (m + d), ih]
      rfl
  let σ : ℕ → ℕ := fun k ↦ (seq (k + 1)).1 k
  have hσ_mono : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    change (seq (k + 1)).1 k < (seq (k + 2)).1 (k + 1)
    rw [hseq_succ (k + 1)]
    have hk : k < τ (k + 1) (k + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self k) ((hτ_mono (k + 1)).id_le (k + 1))
    exact (seq (k + 1)).2 hk
  refine ⟨σ, hσ_mono, fun n ↦ ?_⟩
  refine hshift n σ n ?_
  let ρ : ℕ → ℕ := fun j ↦ trans (n + 1) j (n + j)
  have hρ_mono : StrictMono ρ := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    change trans (n + 1) j (n + j) < trans (n + 1) (j + 1) (n + (j + 1))
    have hstep_eq : trans (n + 1) (j + 1) (n + (j + 1)) =
        trans (n + 1) j (τ (n + 1 + j) (n + (j + 1))) := rfl
    rw [hstep_eq]
    have hlt : n + j < τ (n + 1 + j) (n + (j + 1)) :=
      lt_of_lt_of_le (Nat.lt_succ_self (n + j)) ((hτ_mono (n + 1 + j)).id_le (n + (j + 1)))
    exact htrans_mono (n + 1) j hlt
  have heq : (fun j ↦ σ (n + j)) = (seq (n + 1)).1 ∘ ρ := by
    ext j
    simp only [σ, ρ, Function.comp_apply]
    have hidx : n + j + 1 = n + 1 + j := by omega
    rw [hidx, htrans_eq (n + 1) j]
    rfl
  rw [heq]
  exact hsub n (seq (n + 1)).1 ρ hρ_mono (hseq_P n)

/-! ### Part 2: `C^{2,1}` Uniform-Limit Differentiation and `gaugeFactor` Convergence -/

/-- `C^{2,1}` uniform-limit differentiation on a compact rectangle `Icc a b ×ˢ Icc t₁ T`:
if a sequence `v n` together with its first/second spatial derivatives `v₁ n, v₂ n` and time
derivative `vt n` converges uniformly to `V, V₁, V₂, Vt` with continuous `V₁, V₂`, then `V` is
`C^{2,1}` and jointly Fréchet differentiable on the open interior `Ioo a b ×ˢ Ioo t₁ T`. -/
theorem c21_limit_on_box {a b t₁ T : ℝ} {v v₁ v₂ vt : ℕ → ℝ × ℝ → ℝ}
    {V V₁ V₂ Vt : ℝ × ℝ → ℝ}
    (hv₁ : ∀ n, ∀ x ∈ Ioo a b, ∀ t ∈ Ioo t₁ T,
      HasDerivAt (fun ξ ↦ v n (ξ, t)) (v₁ n (x, t)) x)
    (hv₂ : ∀ n, ∀ x ∈ Ioo a b, ∀ t ∈ Ioo t₁ T,
      HasDerivAt (fun ξ ↦ v₁ n (ξ, t)) (v₂ n (x, t)) x)
    (hvt : ∀ n, ∀ x ∈ Ioo a b, ∀ t ∈ Ioo t₁ T,
      HasDerivAt (fun s ↦ v n (x, s)) (vt n (x, t)) t)
    (hV₁_cont : ContinuousOn V₁ (Icc a b ×ˢ Icc t₁ T))
    (hV₂_cont : ContinuousOn V₂ (Icc a b ×ˢ Icc t₁ T))
    (hv_unif : TendstoUniformlyOn v V atTop (Icc a b ×ˢ Icc t₁ T))
    (hv₁_unif : TendstoUniformlyOn v₁ V₁ atTop (Icc a b ×ˢ Icc t₁ T))
    (hv₂_unif : TendstoUniformlyOn v₂ V₂ atTop (Icc a b ×ˢ Icc t₁ T))
    (hvt_unif : TendstoUniformlyOn vt Vt atTop (Icc a b ×ˢ Icc t₁ T)) :
    ∀ x ∈ Ioo a b, ∀ t ∈ Ioo t₁ T,
      HasDerivAt (fun ξ ↦ V (ξ, t)) (V₁ (x, t)) x ∧
      HasDerivAt (fun ξ ↦ V₁ (ξ, t)) (V₂ (x, t)) x ∧
      ContDiffAt ℝ 2 (fun ξ ↦ V (ξ, t)) x ∧
      HasDerivAt (fun s ↦ V (x, s)) (Vt (x, t)) t ∧
      DifferentiableAt ℝ V (x, t) := by
  have hVx : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo t₁ T,
      HasDerivAt (fun ξ ↦ V (ξ, t)) (V₁ (x, t)) x := by
    intro x hx t ht
    have hslice₁ : TendstoUniformlyOn (fun n ξ ↦ v₁ n (ξ, t)) (fun ξ ↦ V₁ (ξ, t)) atTop
        (Ioo a b) := by
      rw [Metric.tendstoUniformlyOn_iff] at hv₁_unif ⊢
      intro ε hε
      filter_upwards [hv₁_unif ε hε] with n hn ξ hξ
      exact hn (ξ, t) ⟨Ioo_subset_Icc_self hξ, Ioo_subset_Icc_self ht⟩
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hslice₁
      (Eventually.of_forall fun n ξ hξ ↦ hv₁ n ξ hξ t ht)
      (fun ξ hξ ↦ hv_unif.tendsto_at ⟨Ioo_subset_Icc_self hξ, Ioo_subset_Icc_self ht⟩) hx
  have hVxx : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo t₁ T,
      HasDerivAt (fun ξ ↦ V₁ (ξ, t)) (V₂ (x, t)) x := by
    intro x hx t ht
    have hslice₂ : TendstoUniformlyOn (fun n ξ ↦ v₂ n (ξ, t)) (fun ξ ↦ V₂ (ξ, t)) atTop
        (Ioo a b) := by
      rw [Metric.tendstoUniformlyOn_iff] at hv₂_unif ⊢
      intro ε hε
      filter_upwards [hv₂_unif ε hε] with n hn ξ hξ
      exact hn (ξ, t) ⟨Ioo_subset_Icc_self hξ, Ioo_subset_Icc_self ht⟩
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hslice₂
      (Eventually.of_forall fun n ξ hξ ↦ hv₂ n ξ hξ t ht)
      (fun ξ hξ ↦ hv₁_unif.tendsto_at ⟨Ioo_subset_Icc_self hξ, Ioo_subset_Icc_self ht⟩) hx
  have hVt : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo t₁ T,
      HasDerivAt (fun s ↦ V (x, s)) (Vt (x, t)) t := by
    intro x hx t ht
    have hslicet : TendstoUniformlyOn (fun n s ↦ vt n (x, s)) (fun s ↦ Vt (x, s)) atTop
        (Ioo t₁ T) := by
      rw [Metric.tendstoUniformlyOn_iff] at hvt_unif ⊢
      intro ε hε
      filter_upwards [hvt_unif ε hε] with n hn s hs
      exact hn (x, s) ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hs⟩
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hslicet
      (Eventually.of_forall fun n s hs ↦ hvt n x hx s hs)
      (fun s hs ↦ hv_unif.tendsto_at ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hs⟩) ht
  intro x hx t ht
  have hbox_nhds : Icc a b ×ˢ Icc t₁ T ∈ 𝓝 (x, t) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩)
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hV₁_c1 : ContDiffAt ℝ 1 (fun ξ ↦ V₁ (ξ, t)) x := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun ξ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V₂ (ξ, t)),
      ⟨Ioo a b, isOpen_Ioo.mem_nhds hx, fun ξ hξ ↦ (hVxx ξ hξ t ht).hasFDerivAt⟩, ?_⟩
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨Ioo a b, isOpen_Ioo.mem_nhds hx, ?_⟩
    have hV₂_on : ContinuousOn (fun ξ ↦ V₂ (ξ, t)) (Ioo a b) :=
      hV₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun ξ hξ ↦ ⟨Ioo_subset_Icc_self hξ, Ioo_subset_Icc_self ht⟩
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hV₂_on
  have hV_c2 : ContDiffAt ℝ 2 (fun ξ ↦ V (ξ, t)) x := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun ξ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V₁ (ξ, t)),
      ⟨Ioo a b, isOpen_Ioo.mem_nhds hx, fun ξ hξ ↦ (hVx ξ hξ t ht).hasFDerivAt⟩, ?_⟩
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt).comp x hV₁_c1
  have hV_diff : DifferentiableAt ℝ V (x, t) := by
    have hopen : Ioo a b ×ˢ Ioo t₁ T ∈ 𝓝 (x, t) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩
    have hvx_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), DifferentiableAt ℝ (fun ξ ↦ V (ξ, p.2)) p.1 :=
      Filter.mem_of_superset hopen fun p hp ↦ (hVx p.1 hp.1 p.2 hp.2).differentiableAt
    have hvx_eq : (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ V (ξ, p.2)) p.1) =ᶠ[𝓝 (x, t)] V₁ :=
      Filter.mem_of_superset hopen fun p hp ↦ (hVx p.1 hp.1 p.2 hp.2).deriv
    have hvx_cont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ V (ξ, p.2)) p.1) (x, t) :=
      (hV₁_cont.continuousAt hbox_nhds).congr hvx_eq.symm
    exact differentiableAt_uncurry_of_continuousAt_deriv (v := fun ξ s ↦ V (ξ, s))
      hvx_ev hvx_cont (hVt x hx t ht).differentiableAt
  exact ⟨hVx x hx t ht, hVxx x hx t ht, hV_c2, hVt x hx t ht, hV_diff⟩

/-- The `ε = 0` limit of the cylindrical gauge factor `gaugeFactor α L₀ k γ 0 x t`. -/
noncomputable def gaugeFactorZero (α L₀ k γ x t : ℝ) : ℝ :=
  gaugeFactor α L₀ k γ 0 x t

theorem gaugeFactorZero_def (α L₀ k γ : ℝ) :
    gaugeFactorZero α L₀ k γ = fun x t ↦ gaugeFactor α L₀ k γ 0 x t := by
  rfl

@[simp]
theorem gaugeFactorZero_apply (α L₀ k γ x t : ℝ) :
    gaugeFactorZero α L₀ k γ x t = gaugeFactor α L₀ k γ 0 x t := by
  rfl

theorem gaugeFactorZero_pos {α L₀ k γ x t : ℝ} (hx : 0 < x) :
    0 < gaugeFactorZero α L₀ k γ x t := by
  rw [gaugeFactorZero_apply, gaugeFactor_apply]
  have hS : 0 < x ^ 2 + (0 / movingBoundary L₀ k γ t) ^ 2 := by positivity
  exact mul_pos (rpow_pos_of_pos hS _) (Real.exp_pos _)

/-- Closed-form first spatial derivative `∂_x g_ε(x, t)` of `gaugeFactor α L₀ k γ ε x t`,
continuous for all `ε ∈ [0, 1]`, `x > 0`, and `t ≥ 0`. -/
noncomputable def gaugeFactorDx (α L₀ k γ ε x t : ℝ) : ℝ :=
  (-α * x / (2 * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)) -
    (k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2))) * x *
      (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2)) *
    gaugeFactor α L₀ k γ ε x t

theorem gaugeFactorDx_def (α L₀ k γ ε : ℝ) :
    gaugeFactorDx α L₀ k γ ε = fun x t ↦
      (-α * x / (2 * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)) -
        (k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2))) * x *
          (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2)) *
        gaugeFactor α L₀ k γ ε x t := by
  rfl

@[simp]
theorem gaugeFactorDx_apply (α L₀ k γ ε x t : ℝ) :
    gaugeFactorDx α L₀ k γ ε x t =
      (-α * x / (2 * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)) -
        (k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2))) * x *
          (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2)) *
        gaugeFactor α L₀ k γ ε x t := by
  rfl

/-- Closed-form second spatial derivative `∂_{xx} g_ε(x, t)` of `gaugeFactor α L₀ k γ ε x t`,
continuous for all `ε ∈ [0, 1]`, `x > 0`, and `t ≥ 0`. -/
noncomputable def gaugeFactorDxx (α L₀ k γ ε x t : ℝ) : ℝ :=
  let r := ε / movingBoundary L₀ k γ t
  let S := x ^ 2 + r ^ 2
  let c := k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2))
  (α * (x ^ 2 - r ^ 2) / (2 * S ^ 2) - c * (S ^ (-α / 2) - α * x ^ 2 * S ^ (-α / 2 - 1)) +
    (-α * x / (2 * S) - c * x * S ^ (-α / 2)) ^ 2) * gaugeFactor α L₀ k γ ε x t

theorem gaugeFactorDxx_def (α L₀ k γ ε : ℝ) :
    gaugeFactorDxx α L₀ k γ ε = fun x t ↦
      let r := ε / movingBoundary L₀ k γ t
      let S := x ^ 2 + r ^ 2
      let c := k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2))
      (α * (x ^ 2 - r ^ 2) / (2 * S ^ 2) - c * (S ^ (-α / 2) - α * x ^ 2 * S ^ (-α / 2 - 1)) +
        (-α * x / (2 * S) - c * x * S ^ (-α / 2)) ^ 2) * gaugeFactor α L₀ k γ ε x t := by
  rfl

@[simp]
theorem gaugeFactorDxx_apply (α L₀ k γ ε x t : ℝ) :
    gaugeFactorDxx α L₀ k γ ε x t =
      let r := ε / movingBoundary L₀ k γ t
      let S := x ^ 2 + r ^ 2
      let c := k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2))
      (α * (x ^ 2 - r ^ 2) / (2 * S ^ 2) - c * (S ^ (-α / 2) - α * x ^ 2 * S ^ (-α / 2 - 1)) +
        (-α * x / (2 * S) - c * x * S ^ (-α / 2)) ^ 2) * gaugeFactor α L₀ k γ ε x t := by
  rfl

/-- Closed-form time derivative `∂_t g_ε(x, t)` of `gaugeFactor α L₀ k γ ε x t`,
continuous for all `ε ∈ [0, 1]`, `x > 0`, and `t ≥ 0` when `α < 1`. -/
noncomputable def gaugeFactorDt (α L₀ k γ ε x t : ℝ) : ℝ :=
  let p := movingBoundary L₀ k γ t ^ (α - 2)
  let q := k * γ / (1 + k * t)
  let r := ε / movingBoundary L₀ k γ t
  let S := x ^ 2 + r ^ 2
  ((α / 2) * q * r ^ 2 / S -
    (((2 - α) * q - k / (1 + k * t)) * (q / (2 * (2 - α) * p))) *
      (S ^ (1 - α / 2) - r ^ (2 - α)) +
    (q ^ 2 / (2 * p)) * (r ^ 2 * S ^ (-α / 2) - r ^ (2 - α))) *
    gaugeFactor α L₀ k γ ε x t

theorem gaugeFactorDt_def (α L₀ k γ ε : ℝ) :
    gaugeFactorDt α L₀ k γ ε = fun x t ↦
      let p := movingBoundary L₀ k γ t ^ (α - 2)
      let q := k * γ / (1 + k * t)
      let r := ε / movingBoundary L₀ k γ t
      let S := x ^ 2 + r ^ 2
      ((α / 2) * q * r ^ 2 / S -
        (((2 - α) * q - k / (1 + k * t)) * (q / (2 * (2 - α) * p))) *
          (S ^ (1 - α / 2) - r ^ (2 - α)) +
        (q ^ 2 / (2 * p)) * (r ^ 2 * S ^ (-α / 2) - r ^ (2 - α))) *
        gaugeFactor α L₀ k γ ε x t := by
  rfl

@[simp]
theorem gaugeFactorDt_apply (α L₀ k γ ε x t : ℝ) :
    gaugeFactorDt α L₀ k γ ε x t =
      let p := movingBoundary L₀ k γ t ^ (α - 2)
      let q := k * γ / (1 + k * t)
      let r := ε / movingBoundary L₀ k γ t
      let S := x ^ 2 + r ^ 2
      ((α / 2) * q * r ^ 2 / S -
        (((2 - α) * q - k / (1 + k * t)) * (q / (2 * (2 - α) * p))) *
          (S ^ (1 - α / 2) - r ^ (2 - α)) +
        (q ^ 2 / (2 * p)) * (r ^ 2 * S ^ (-α / 2) - r ^ (2 - α))) *
        gaugeFactor α L₀ k γ ε x t := by
  rfl

private noncomputable def gaugeExpLocal (α L₀ k γ ε x t : ℝ) : ℝ :=
  (-α / 4) * Real.log (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) -
    (k * γ / (1 + k * t) / (2 * (2 - α) * movingBoundary L₀ k γ t ^ (α - 2))) *
      ((x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (1 - α / 2) -
        (ε / movingBoundary L₀ k γ t) ^ (2 - α))

private theorem gaugeFactor_eq_exp_local {α L₀ k γ ε x t : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε)
    (ht1 : 0 < 1 + k * t) :
    gaugeFactor α L₀ k γ ε x t = Real.exp (gaugeExpLocal α L₀ k γ ε x t) := by
  have hl : 0 < movingBoundary L₀ k γ t := mul_pos hL₀ (rpow_pos_of_pos ht1 γ)
  have hS : 0 < x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2 := by
    have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε hl
    positivity
  rw [gaugeFactor_apply, gaugeExpLocal]
  dsimp only
  rw [rpow_def_of_pos hS (-α / 4), ← Real.exp_add]
  congr 1
  ring

/-- Exact first spatial derivative of `gaugeFactor` for `ε > 0` and `t ≥ 0`. -/
theorem hasDerivAt_gaugeFactor_x {α L₀ k γ ε x t : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) (ht : 0 ≤ t) :
    HasDerivAt (fun ξ ↦ gaugeFactor α L₀ k γ ε ξ t) (gaugeFactorDx α L₀ k γ ε x t) x := by
  have ht1 : 0 < 1 + k * t := by nlinarith
  have hl : 0 < movingBoundary L₀ k γ t := movingBoundary_pos hL₀ hk ht
  have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε hl
  have hS : 0 < x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2 := by positivity
  have h2α : (2 : ℝ) - α ≠ 0 := by linarith
  have hp : movingBoundary L₀ k γ t ^ (α - 2) ≠ 0 := (rpow_pos_of_pos hl _).ne'
  have hS' : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const ((ε / movingBoundary L₀ k γ t) ^ 2)
  have hlog := (hS'.log hS.ne').const_mul (-α / 4)
  have hrpow := (hS'.rpow_const (p := 1 - α / 2) (Or.inl hS.ne')).sub_const
    ((ε / movingBoundary L₀ k γ t) ^ (2 - α))
  have hΦ : HasDerivAt (fun ξ ↦ gaugeExpLocal α L₀ k γ ε ξ t)
      (-α * x / (2 * (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)) -
        (k * γ / (1 + k * t) / (2 * movingBoundary L₀ k γ t ^ (α - 2))) * x *
          (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2)) x := by
    convert hlog.sub (hrpow.const_mul
      (k * γ / (1 + k * t) / (2 * (2 - α) * movingBoundary L₀ k γ t ^ (α - 2)))) using 1
    · ext ξ; rfl
    · rw [show (1 : ℝ) - α / 2 - 1 = -α / 2 by ring]
      field_simp [hS.ne', h2α, hp, ht1.ne']
      ring
  have heq : (fun ξ ↦ gaugeFactor α L₀ k γ ε ξ t) =
      fun ξ ↦ Real.exp (gaugeExpLocal α L₀ k γ ε ξ t) :=
    funext fun ξ ↦ gaugeFactor_eq_exp_local hL₀ hε ht1
  have hexp := hΦ.exp
  rw [← gaugeFactor_eq_exp_local hL₀ hε ht1, mul_comm] at hexp
  rw [heq, gaugeFactorDx_apply]
  exact hexp

/-- Exact second spatial derivative of `gaugeFactor` for `ε > 0` and `t ≥ 0`. -/
theorem hasDerivAt_gaugeFactorDx_x {α L₀ k γ ε x t : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) (ht : 0 ≤ t) :
    HasDerivAt (fun ξ ↦ gaugeFactorDx α L₀ k γ ε ξ t) (gaugeFactorDxx α L₀ k γ ε x t) x := by
  have hl : 0 < movingBoundary L₀ k γ t := movingBoundary_pos hL₀ hk ht
  have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε hl
  set r := ε / movingBoundary L₀ k γ t
  set p := movingBoundary L₀ k γ t ^ (α - 2)
  set q := k * γ / (1 + k * t)
  set S := x ^ 2 + r ^ 2
  have hS : 0 < S := by positivity
  have hS' : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2 + r ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (r ^ 2)
  have h1 : HasDerivAt (fun ξ : ℝ ↦ -α * ξ / (2 * (ξ ^ 2 + r ^ 2)))
      (α * (x ^ 2 - r ^ 2) / (2 * S ^ 2)) x := by
    have hnum : HasDerivAt (fun ξ : ℝ ↦ -α * ξ) (-α) x := by
      simpa using (hasDerivAt_id x).const_mul (-α)
    have hden : HasDerivAt (fun ξ : ℝ ↦ 2 * (ξ ^ 2 + r ^ 2)) (2 * (2 * x)) x :=
      hS'.const_mul 2
    convert hnum.div hden (mul_ne_zero two_ne_zero hS.ne') using 1
    simp only [S]
    field_simp [hS.ne']
    ring
  have h2 : HasDerivAt (fun ξ : ℝ ↦ (q / (2 * p)) * ξ * (ξ ^ 2 + r ^ 2) ^ (-α / 2))
      ((q / (2 * p)) * (S ^ (-α / 2) - α * x ^ 2 * S ^ (-α / 2 - 1))) x := by
    have hlin : HasDerivAt (fun ξ : ℝ ↦ (q / (2 * p)) * ξ) (q / (2 * p)) x := by
      simpa using (hasDerivAt_id x).const_mul (q / (2 * p))
    have hpow := hS'.rpow_const (p := -α / 2) (Or.inl hS.ne')
    convert hlin.mul hpow using 1
    simp only [S]
    ring
  have hΦx : HasDerivAt
      (fun ξ : ℝ ↦ -α * ξ / (2 * (ξ ^ 2 + r ^ 2)) - (q / (2 * p)) * ξ * (ξ ^ 2 + r ^ 2) ^ (-α / 2))
      (α * (x ^ 2 - r ^ 2) / (2 * S ^ 2) -
        (q / (2 * p)) * (S ^ (-α / 2) - α * x ^ 2 * S ^ (-α / 2 - 1))) x :=
    h1.sub h2
  have hg := hasDerivAt_gaugeFactor_x (α := α) (L₀ := L₀) (k := k) (γ := γ) (ε := ε) (x := x)
    (t := t) hα1 hL₀ hk hε ht
  have hprod := hΦx.mul hg
  convert hprod using 1
  · ext ξ
    rw [gaugeFactorDx_apply]
    rfl
  · rw [gaugeFactorDxx_apply, gaugeFactorDx_apply]
    dsimp only [r, p, q, S]
    ring

/-- Exact time derivative of `gaugeFactor` for `ε > 0` and `t ≥ 0`. -/
theorem hasDerivAt_gaugeFactor_t {α L₀ k γ ε x t : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ gaugeFactor α L₀ k γ ε x s) (gaugeFactorDt α L₀ k γ ε x t) t := by
  have ht1 : 0 < 1 + k * t := by nlinarith
  have hl : 0 < movingBoundary L₀ k γ t := movingBoundary_pos hL₀ hk ht
  have hp : 0 < movingBoundary L₀ k γ t ^ (α - 2) := rpow_pos_of_pos hl _
  have hr : 0 < ε / movingBoundary L₀ k γ t := div_pos hε hl
  have hS : 0 < x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2 := by positivity
  have h2α : (2 : ℝ) - α ≠ 0 := by linarith
  have hl' : HasDerivAt (movingBoundary L₀ k γ)
      ((k * γ / (1 + k * t)) * movingBoundary L₀ k γ t) t := by
    have hbase : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_add 1
    have hrpow := (hbase.rpow_const (p := γ) (Or.inl ht1.ne')).const_mul L₀
    have hrel : (1 + k * t) ^ (γ - 1) = (1 + k * t) ^ γ / (1 + k * t) := by
      rw [rpow_sub ht1, rpow_one]
    convert hrpow using 1
    · ext s; exact movingBoundary_def L₀ k γ s
    · rw [movingBoundary_def, hrel]; ring
  have hr' : HasDerivAt (fun s ↦ ε / movingBoundary L₀ k γ s)
      (-(k * γ / (1 + k * t)) * (ε / movingBoundary L₀ k γ t)) t := by
    have h1 := (hl'.inv hl.ne').const_mul ε
    convert h1 using 1
    · ext s; simp [div_eq_mul_inv]
    · field_simp [hl.ne']
  have hS' : HasDerivAt (fun s ↦ x ^ 2 + (ε / movingBoundary L₀ k γ s) ^ 2)
      (-2 * (k * γ / (1 + k * t)) * (ε / movingBoundary L₀ k γ t) ^ 2) t := by
    convert (hr'.pow 2).const_add (x ^ 2) using 1
    ring
  have hp' : HasDerivAt (fun s ↦ movingBoundary L₀ k γ s ^ (α - 2))
      ((α - 2) * (k * γ / (1 + k * t)) * movingBoundary L₀ k γ t ^ (α - 2)) t := by
    have h1 := hl'.rpow_const (p := α - 2) (Or.inl hl.ne')
    have hpow : movingBoundary L₀ k γ t ^ (α - 2 - 1) * movingBoundary L₀ k γ t =
        movingBoundary L₀ k γ t ^ (α - 2) := by
      rw [rpow_sub hl, rpow_one, div_mul_cancel₀ _ hl.ne']
    convert h1 using 1
    calc
      (α - 2) * (k * γ / (1 + k * t)) * movingBoundary L₀ k γ t ^ (α - 2)
        = (α - 2) * (k * γ / (1 + k * t)) *
            (movingBoundary L₀ k γ t ^ (α - 2 - 1) * movingBoundary L₀ k γ t) := by rw [hpow]
      _ = k * γ / (1 + k * t) * movingBoundary L₀ k γ t * (α - 2) *
            movingBoundary L₀ k γ t ^ (α - 2 - 1) := by ring
  have hq' : HasDerivAt (fun s ↦ k * γ / (1 + k * s))
      (-(k / (1 + k * t)) * (k * γ / (1 + k * t))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_add 1
    convert (hlin.inv ht1.ne').const_mul (k * γ) using 1
    · ext s; simp [div_eq_mul_inv]
    · field_simp [ht1.ne']
  have hψ' : HasDerivAt
      (fun s ↦ k * γ / (1 + k * s) / (2 * (2 - α) * movingBoundary L₀ k γ s ^ (α - 2)))
      (((2 - α) * (k * γ / (1 + k * t)) - k / (1 + k * t)) *
        (k * γ / (1 + k * t) / (2 * (2 - α) * movingBoundary L₀ k γ t ^ (α - 2)))) t := by
    have hden0 : 2 * (2 - α) * movingBoundary L₀ k γ t ^ (α - 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero h2α) hp.ne'
    convert hq'.div (hp'.const_mul (2 * (2 - α))) hden0 using 1
    field_simp [h2α, hp.ne', ht1.ne']
    ring
  have hlog' : HasDerivAt
      (fun s ↦ (-α / 4) * Real.log (x ^ 2 + (ε / movingBoundary L₀ k γ s) ^ 2))
      ((α / 2) * (k * γ / (1 + k * t)) * (ε / movingBoundary L₀ k γ t) ^ 2 /
        (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2)) t := by
    convert (hS'.log hS.ne').const_mul (-α / 4) using 1
    field_simp [hS.ne']
    ring
  have hSr' : HasDerivAt
      (fun s ↦ (x ^ 2 + (ε / movingBoundary L₀ k γ s) ^ 2) ^ (1 - α / 2) -
        (ε / movingBoundary L₀ k γ s) ^ (2 - α))
      (-(2 - α) * (k * γ / (1 + k * t)) *
        ((ε / movingBoundary L₀ k γ t) ^ 2 *
          (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2) -
          (ε / movingBoundary L₀ k γ t) ^ (2 - α))) t := by
    have hA := hS'.rpow_const (p := 1 - α / 2) (Or.inl hS.ne')
    have hB := hr'.rpow_const (p := 2 - α) (Or.inl hr.ne')
    have hBpow : (ε / movingBoundary L₀ k γ t) ^ (2 - α - 1) * (ε / movingBoundary L₀ k γ t) =
        (ε / movingBoundary L₀ k γ t) ^ (2 - α) := by
      rw [rpow_sub hr, rpow_one, div_mul_cancel₀ _ hr.ne']
    convert hA.sub hB using 1
    rw [show (1 : ℝ) - α / 2 - 1 = -α / 2 by ring]
    calc
      -(2 - α) * (k * γ / (1 + k * t)) *
          ((ε / movingBoundary L₀ k γ t) ^ 2 *
            (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2) -
            (ε / movingBoundary L₀ k γ t) ^ (2 - α))
        = -(2 - α) * (k * γ / (1 + k * t)) *
            ((ε / movingBoundary L₀ k γ t) ^ 2 *
              (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2) -
              (ε / movingBoundary L₀ k γ t) ^ (2 - α - 1) * (ε / movingBoundary L₀ k γ t)) := by
            rw [hBpow]
      _ = -2 * (k * γ / (1 + k * t)) * (ε / movingBoundary L₀ k γ t) ^ 2 * (1 - α / 2) *
            (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (-α / 2) -
          -(k * γ / (1 + k * t)) * (ε / movingBoundary L₀ k γ t) * (2 - α) *
            (ε / movingBoundary L₀ k γ t) ^ (2 - α - 1) := by ring
  have hΦt : HasDerivAt (fun s ↦ gaugeExpLocal α L₀ k γ ε x s)
      (let l := movingBoundary L₀ k γ t
       let p := l ^ (α - 2)
       let q := k * γ / (1 + k * t)
       let r := ε / l
       let S := x ^ 2 + r ^ 2
       let ψ := q / (2 * (2 - α) * p)
       let ψ' := ((2 - α) * q - k / (1 + k * t)) * ψ
       (α / 2) * q * r ^ 2 / S - ψ' * (S ^ (1 - α / 2) - r ^ (2 - α)) +
         (q ^ 2 / (2 * p)) * (r ^ 2 * S ^ (-α / 2) - r ^ (2 - α))) t := by
    convert hlog'.sub (hψ'.mul hSr') using 1
    · ext s; rfl
    · dsimp only
      field_simp [h2α, hp.ne', hS.ne', ht1.ne']
      ring
  have hev : (fun s ↦ gaugeFactor α L₀ k γ ε x s) =ᶠ[𝓝 t]
      fun s ↦ Real.exp (gaugeExpLocal α L₀ k γ ε x s) := by
    have hopen : IsOpen {s : ℝ | 0 < 1 + k * s} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopen.mem_nhds ht1] with s hs
    exact gaugeFactor_eq_exp_local hL₀ hε hs
  have hexp := hΦt.exp
  rw [← gaugeFactor_eq_exp_local hL₀ hε ht1, mul_comm] at hexp
  rw [gaugeFactorDt_apply]
  exact hexp.congr_of_eventuallyEq hev

private theorem tendstoUniformlyOn_of_continuousOn_compact_param
    {a b t₁ T : ℝ} {F : ℝ → ℝ × ℝ → ℝ} {ε : ℕ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ (Icc a b ×ˢ Icc t₁ T)))
    (hε_mem : ∀ n, ε n ∈ Ioc (0 : ℝ) 1)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n ↦ F (ε n)) (F 0) atTop (Icc a b ×ˢ Icc t₁ T) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc a b ×ˢ Icc t₁ T)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have huc := hK.uniformContinuousOn_of_continuous hF
  have htend : TendstoUniformlyOn F (F 0) (𝓝[Icc (0 : ℝ) 1] 0) (Icc a b ×ˢ Icc t₁ T) :=
    huc.tendstoUniformlyOn (by simp)
  have hε_nhds : Tendsto ε atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hε_lim
      (Eventually.of_forall fun n ↦ Ioc_subset_Icc_self (hε_mem n))
  exact fun u hu ↦ hε_nhds.eventually (htend u hu)

/-- Uniform `C^{2,1}` convergence of `gaugeFactor α L₀ k γ (ε n)` and its closed-form partial
derivatives to their `ε = 0` limits on any interior rectangle `[a, b] × [t₁, T]` with `0 < a`
and `0 ≤ t₁`. -/
theorem gaugeFactor_c21_tendstoUniformlyOn {α L₀ k γ a b t₁ T : ℝ} {ε : ℕ → ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (ha : 0 < a) (ht₁ : 0 ≤ t₁)
    (hε_mem : ∀ n, ε n ∈ Ioc (0 : ℝ) 1) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    let K := Icc a b ×ˢ Icc t₁ T
    TendstoUniformlyOn (fun n p ↦ gaugeFactor α L₀ k γ (ε n) p.1 p.2)
      (fun p ↦ gaugeFactorZero α L₀ k γ p.1 p.2) atTop K ∧
    TendstoUniformlyOn (fun n p ↦ gaugeFactorDx α L₀ k γ (ε n) p.1 p.2)
      (fun p ↦ gaugeFactorDx α L₀ k γ 0 p.1 p.2) atTop K ∧
    TendstoUniformlyOn (fun n p ↦ gaugeFactorDxx α L₀ k γ (ε n) p.1 p.2)
      (fun p ↦ gaugeFactorDxx α L₀ k γ 0 p.1 p.2) atTop K ∧
    TendstoUniformlyOn (fun n p ↦ gaugeFactorDt α L₀ k γ (ε n) p.1 p.2)
      (fun p ↦ gaugeFactorDt α L₀ k γ 0 p.1 p.2) atTop K := by
  set D : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc a b ×ˢ Icc t₁ T)
  have h2α_pos : 0 ≤ 2 - α := by linarith
  have h2α_ne : (2 : ℝ) - α ≠ 0 := by linarith
  have h1kt_pos : ∀ z ∈ D, 0 < 1 + k * z.2.2 := fun z hz ↦ by
    have : 0 ≤ k * z.2.2 := mul_nonneg hk.le (ht₁.trans hz.2.2.1)
    linarith
  have hl_pos : ∀ z ∈ D, 0 < movingBoundary L₀ k γ z.2.2 := fun z hz ↦
    movingBoundary_pos hL₀ hk (ht₁.trans hz.2.2.1)
  have hp_pos : ∀ z ∈ D, 0 < movingBoundary L₀ k γ z.2.2 ^ (α - 2) := fun z hz ↦
    rpow_pos_of_pos (hl_pos z hz) _
  have hS_pos : ∀ z ∈ D, 0 < z.2.1 ^ 2 + (z.1 / movingBoundary L₀ k γ z.2.2) ^ 2 := fun z hz ↦ by
    have hx : 0 < z.2.1 := ha.trans_le hz.2.1.1
    positivity
  have h1kt_c : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ 1 + k * z.2.2) D := by fun_prop
  have hl_c : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ movingBoundary L₀ k γ z.2.2) D :=
    continuousOn_const.mul (h1kt_c.rpow_const fun z hz ↦ Or.inl (h1kt_pos z hz).ne')
  have hp_c : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ movingBoundary L₀ k γ z.2.2 ^ (α - 2)) D :=
    hl_c.rpow_const fun z hz ↦ Or.inl (hl_pos z hz).ne'
  have hq_c : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ k * γ / (1 + k * z.2.2)) D :=
    continuousOn_const.div h1kt_c fun z hz ↦ (h1kt_pos z hz).ne'
  have hr_c : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ z.1 / movingBoundary L₀ k γ z.2.2) D :=
    continuousOn_fst.div hl_c fun z hz ↦ (hl_pos z hz).ne'
  have hS_c : ContinuousOn
      (fun z : ℝ × ℝ × ℝ ↦ z.2.1 ^ 2 + (z.1 / movingBoundary L₀ k γ z.2.2) ^ 2) D :=
    ((continuous_fst.comp continuous_snd).continuousOn.pow 2).add (hr_c.pow 2)
  have hSr_c : ContinuousOn
      (fun z : ℝ × ℝ × ℝ ↦ (z.1 / movingBoundary L₀ k γ z.2.2) ^ (2 - α)) D :=
    (continuous_rpow_const h2α_pos).comp_continuousOn hr_c
  have hψ_c : ContinuousOn
      (fun z : ℝ × ℝ × ℝ ↦
        k * γ / (1 + k * z.2.2) / (2 * (2 - α) * movingBoundary L₀ k γ z.2.2 ^ (α - 2))) D :=
    hq_c.div (continuousOn_const.mul hp_c) fun z hz ↦
      mul_ne_zero (mul_ne_zero two_ne_zero h2α_ne) (hp_pos z hz).ne'
  have hg_c : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ gaugeFactor α L₀ k γ z.1 z.2.1 z.2.2) D := by
    have h1 := hS_c.rpow_const (p := -α / 4) fun z hz ↦ Or.inl (hS_pos z hz).ne'
    have h2 := Real.continuous_exp.comp_continuousOn ((hψ_c.neg).mul ((hS_c.rpow_const
      (p := 1 - α / 2) fun z hz ↦ Or.inl (hS_pos z hz).ne').sub hSr_c))
    exact (h1.mul h2).congr fun z _ ↦ by simp [gaugeFactor_apply]
  have hΦx_c : ContinuousOn
      (fun z : ℝ × ℝ × ℝ ↦
        -α * z.2.1 / (2 * (z.2.1 ^ 2 + (z.1 / movingBoundary L₀ k γ z.2.2) ^ 2)) -
          (k * γ / (1 + k * z.2.2) / (2 * movingBoundary L₀ k γ z.2.2 ^ (α - 2))) * z.2.1 *
            (z.2.1 ^ 2 + (z.1 / movingBoundary L₀ k γ z.2.2) ^ 2) ^ (-α / 2)) D := by
    have hx_c : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ z.2.1) D := by fun_prop
    have ht1 := ((continuousOn_const (c := -α)).mul hx_c).div
      ((continuousOn_const (c := (2 : ℝ))).mul hS_c)
      fun z hz ↦ mul_ne_zero two_ne_zero (hS_pos z hz).ne'
    have ht2 := ((hq_c.div ((continuousOn_const (c := (2 : ℝ))).mul hp_c)
      fun z hz ↦ mul_ne_zero two_ne_zero (hp_pos z hz).ne').mul hx_c).mul
      (hS_c.rpow_const (p := -α / 2) fun z hz ↦ Or.inl (hS_pos z hz).ne')
    exact ht1.sub ht2
  have hgx_c : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ gaugeFactorDx α L₀ k γ z.1 z.2.1 z.2.2) D :=
    (hΦx_c.mul hg_c).congr fun z _ ↦ by simp [gaugeFactorDx_apply]
  have hgxx_c : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ gaugeFactorDxx α L₀ k γ z.1 z.2.1 z.2.2) D := by
    have hx_c : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ z.2.1) D := by fun_prop
    have hΦxx1 := ((continuousOn_const (c := α)).mul ((hx_c.pow 2).sub (hr_c.pow 2))).div
      ((continuousOn_const (c := (2 : ℝ))).mul (hS_c.pow 2))
      fun z hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hS_pos z hz).ne')
    have hΦxx2 := (hq_c.div ((continuousOn_const (c := (2 : ℝ))).mul hp_c)
      fun z hz ↦ mul_ne_zero two_ne_zero (hp_pos z hz).ne').mul
      ((hS_c.rpow_const (p := -α / 2) fun z hz ↦ Or.inl (hS_pos z hz).ne').sub
        (((continuousOn_const (c := α)).mul (hx_c.pow 2)).mul
          (hS_c.rpow_const (p := -α / 2 - 1) fun z hz ↦ Or.inl (hS_pos z hz).ne')))
    exact (((hΦxx1.sub hΦxx2).add (hΦx_c.pow 2)).mul hg_c).congr fun z _ ↦ by
      simp [gaugeFactorDxx_apply]
  have hgt_c : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ gaugeFactorDt α L₀ k γ z.1 z.2.1 z.2.2) D := by
    have hψ'_c := ((((continuousOn_const (c := 2 - α)).mul hq_c).sub
      ((continuousOn_const (c := k)).div h1kt_c fun z hz ↦ (h1kt_pos z hz).ne'))).mul hψ_c
    have h1 := (((continuousOn_const (c := α / 2)).mul hq_c).mul (hr_c.pow 2)).div hS_c
      fun z hz ↦ (hS_pos z hz).ne'
    have h2 := hψ'_c.mul ((hS_c.rpow_const (p := 1 - α / 2)
      fun z hz ↦ Or.inl (hS_pos z hz).ne').sub hSr_c)
    have h3 := ((hq_c.pow 2).div ((continuousOn_const (c := (2 : ℝ))).mul hp_c)
      fun z hz ↦ mul_ne_zero two_ne_zero (hp_pos z hz).ne').mul
      (((hr_c.pow 2).mul (hS_c.rpow_const (p := -α / 2)
        fun z hz ↦ Or.inl (hS_pos z hz).ne')).sub hSr_c)
    exact (((h1.sub h2).add h3).mul hg_c).congr fun z _ ↦ by simp [gaugeFactorDt_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [gaugeFactorZero_apply] using tendstoUniformlyOn_of_continuousOn_compact_param
      (F := fun e p ↦ gaugeFactor α L₀ k γ e p.1 p.2) hg_c hε_mem hε_lim
  · exact tendstoUniformlyOn_of_continuousOn_compact_param
      (F := fun e p ↦ gaugeFactorDx α L₀ k γ e p.1 p.2) hgx_c hε_mem hε_lim
  · exact tendstoUniformlyOn_of_continuousOn_compact_param
      (F := fun e p ↦ gaugeFactorDxx α L₀ k γ e p.1 p.2) hgxx_c hε_mem hε_lim
  · exact tendstoUniformlyOn_of_continuousOn_compact_param
      (F := fun e p ↦ gaugeFactorDt α L₀ k γ e p.1 p.2) hgt_c hε_mem hε_lim

/-! ### Part 3: Direct Energy-Dissipation and `IsSystemSolution` Constructor -/

private theorem movingBoundary_mono {L₀ k γ : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    movingBoundary L₀ k γ s₁ ≤ movingBoundary L₀ k γ s₂ := by
  rw [movingBoundary_def, movingBoundary_def]
  have h1 : 0 ≤ 1 + k * s₁ := by nlinarith
  have hle : 1 + k * s₁ ≤ 1 + k * s₂ := by nlinarith
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow h1 hle hγ.le) hL₀.le

private theorem abs_sub_le_of_hasDerivAt_bound_local {g g' : ℝ → ℝ} {a b M : ℝ}
    (hdiff : ∀ ξ ∈ uIcc a b, HasDerivAt g (g' ξ) ξ)
    (hbd : ∀ ξ ∈ uIcc a b, |g' ξ| ≤ M) : |g b - g a| ≤ M * |b - a| := by
  have aux : ∀ {u v : ℝ}, u < v → (∀ ξ ∈ Icc u v, HasDerivAt g (g' ξ) ξ) →
      (∀ ξ ∈ Icc u v, |g' ξ| ≤ M) → |g v - g u| ≤ M * (v - u) := by
    intro u v huv hd hb
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope g g' huv
      (fun ξ hξ ↦ (hd ξ hξ).continuousAt.continuousWithinAt)
      (fun ξ hξ ↦ hd ξ (Ioo_subset_Icc_self hξ))
    have hsub : g v - g u = g' ξ * (v - u) := by
      have := (eq_div_iff (sub_ne_zero.2 huv.ne')).1 hs; linarith
    rw [hsub, abs_mul, abs_of_pos (sub_pos.2 huv)]
    exact mul_le_mul_of_nonneg_right (hb ξ (Ioo_subset_Icc_self hξ)) (sub_pos.2 huv).le
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [uIcc_of_le hlt.le] at hdiff hbd
    simpa [abs_of_pos (sub_pos.2 hlt)] using aux hlt hdiff hbd
  · simp
  · rw [uIcc_of_ge hgt.le] at hdiff hbd
    rw [abs_sub_comm (g b), abs_sub_comm b a, abs_of_pos (sub_pos.2 hgt)]
    exact aux hgt hdiff hbd

private theorem setIntegral_Ioo_split' {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hf : IntegrableOn f (Ioo a c)) :
    ∫ ξ in Ioo a c, f ξ = (∫ ξ in Ioo a b, f ξ) + ∫ ξ in Ioo b c, f ξ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hdisj : Disjoint (Ioo a b) (Ico b c) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hunion : Ioo a c = Ioo a b ∪ Ico b c := (Set.Ioo_union_Ico_eq_Ioo hlt hbc).symm
    have h1 : IntegrableOn f (Ioo a b) := hf.mono_set (Ioo_subset_Ioo_right hbc)
    have h2 : IntegrableOn f (Ico b c) :=
      hf.mono_set fun x hx ↦ ⟨hlt.trans_le hx.1, hx.2⟩
    rw [hunion, setIntegral_union hdisj measurableSet_Ico h1 h2,
      setIntegral_congr_set Ioo_ae_eq_Ico.symm]

private theorem energy_hasDerivAt_of_bounds {L₀ k γ t : ℝ} {y : ℝ → ℝ → ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (ht : 0 < t)
    (hy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2)
      (closedNonCylindricalDomain (movingBoundary L₀ k γ) (t + 1)))
    (hy_time : ∀ p ∈ nonCylindricalRegion (movingBoundary L₀ k γ),
      DifferentiableAt ℝ (fun s ↦ y p.1 s) p.2)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hbd : ∀ s ∈ Ioo 0 (t + 1), ∀ ξ ∈ Ioo 0 (movingBoundary L₀ k γ s),
      |y ξ s| ≤ B ∧ |y ξ s| ≤ B * (movingBoundary L₀ k γ s - ξ) ∧
      |deriv (fun r ↦ y ξ r) s| ≤ K) :
    HasDerivAt (fun s ↦ ∫ ξ in Ioo 0 (movingBoundary L₀ k γ s), y ξ s ^ 2)
      (2 * ∫ ξ in Ioo 0 (movingBoundary L₀ k γ t), y ξ t * deriv (fun s ↦ y ξ s) t) t := by
  set l := movingBoundary L₀ k γ
  have hlt : 0 < l t := movingBoundary_pos hL₀ hk ht.le
  have hl_diff : DifferentiableAt ℝ l t := differentiableAt_movingBoundary hk ht.le
  have hl_cont : ContinuousAt l t := hl_diff.continuousAt
  have hcont_slice : ∀ s ∈ Ioo 0 (t + 1), ContinuousOn (fun ξ ↦ y ξ s) (Icc 0 (l s)) := by
    intro s hs
    exact hy_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun ξ hξ ↦ ⟨Ioo_subset_Icc_self hs, hξ⟩
  have hint_slice : ∀ s ∈ Ioo 0 (t + 1), IntegrableOn (fun ξ ↦ y ξ s ^ 2) (Ioo 0 (l s)) := by
    intro s hs
    exact (((hcont_slice s hs).pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [hasDerivAt_iff_tendsto_slope]
  have hstrip : ∀ (r_is_s : Bool),
      Tendsto (fun s ↦
        (if r_is_s then ∫ ξ in Ioo (min (l s) (l t)) (l s), y ξ s ^ 2
         else ∫ ξ in Ioo (min (l s) (l t)) (l t), y ξ t ^ 2) / (s - t))
        (𝓝[≠] t) (𝓝 0) := by
    intro r_is_s
    have hbound_tend : Tendsto (fun s ↦ B ^ 2 * (|l s - l t| / |s - t|) * |l s - l t| ^ 2)
        (𝓝[≠] t) (𝓝 (B ^ 2 * |deriv l t| * |l t - l t| ^ 2)) := by
      have hslope : Tendsto (fun s ↦ |l s - l t| / |s - t|) (𝓝[≠] t) (𝓝 |deriv l t|) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp hl_diff.hasDerivAt).norm
        refine hs.congr' (Eventually.of_forall fun s ↦ ?_)
        simp [slope_def_field, Real.norm_eq_abs]
      have hdiff_l : Tendsto (fun s ↦ |l s - l t| ^ 2) (𝓝[≠] t) (𝓝 (|l t - l t| ^ 2)) :=
        (((hl_cont.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).abs).pow 2
      exact ((tendsto_const_nhds.mul hslope).mul hdiff_l)
    rw [sub_self, abs_zero, zero_pow two_ne_zero, mul_zero] at hbound_tend
    refine squeeze_zero_norm' ?_ hbound_tend
    have hopen : Ioo (t / 2) (t + 1) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs hst
    have hs_mem : s ∈ Ioo 0 (t + 1) := ⟨by linarith [hs.1], hs.2⟩
    have ht_mem : t ∈ Ioo 0 (t + 1) := ⟨ht, by linarith⟩
    have hls : 0 < l s := movingBoundary_pos hL₀ hk hs_mem.1.le
    have hmin_pos : 0 < min (l s) (l t) := lt_min hls hlt
    have haux : ∀ {r : ℝ}, r ∈ Ioo 0 (t + 1) → min (l s) (l t) ≤ l r →
        l r - min (l s) (l t) ≤ |l s - l t| →
        |∫ ξ in Ioo (min (l s) (l t)) (l r), y ξ r ^ 2| ≤ B ^ 2 * |l s - l t| ^ 3 := by
      intro r hr hlr hle_len
      have hnonneg : 0 ≤ ∫ ξ in Ioo (min (l s) (l t)) (l r), y ξ r ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
      rw [abs_of_nonneg hnonneg]
      have hsub : Ioo (min (l s) (l t)) (l r) ⊆ Ioo 0 (l r) :=
        Ioo_subset_Ioo hmin_pos.le le_rfl
      have hint_r : IntegrableOn (fun ξ ↦ y ξ r ^ 2) (Ioo (min (l s) (l t)) (l r)) :=
        (hint_slice r hr).mono_set hsub
      have hpt : ∀ ξ ∈ Ioo (min (l s) (l t)) (l r), y ξ r ^ 2 ≤ B ^ 2 * |l s - l t| ^ 2 := by
        intro ξ hξ
        have hyb := (hbd r hr ξ (hsub hξ)).2.1
        have hdist : l r - ξ ≤ |l s - l t| := by linarith [hξ.1, hle_len]
        have h1 : |y ξ r| ≤ B * |l s - l t| :=
          hyb.trans (mul_le_mul_of_nonneg_left hdist hB)
        calc
          y ξ r ^ 2 = |y ξ r| ^ 2 := (sq_abs _).symm
          _ ≤ (B * |l s - l t|) ^ 2 := by nlinarith [abs_nonneg (y ξ r), abs_nonneg (l s - l t)]
          _ = B ^ 2 * |l s - l t| ^ 2 := by ring
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ B ^ 2 * |l s - l t| ^ 2)
          (Ioo (min (l s) (l t)) (l r)) :=
        integrableOn_const (by simp [Real.volume_Ioo])
      have hle_int := setIntegral_mono_on hint_r hconst_int measurableSet_Ioo hpt
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)] at hle_int
      calc
        ∫ ξ in Ioo (min (l s) (l t)) (l r), y ξ r ^ 2
          ≤ (l r - min (l s) (l t)) * (B ^ 2 * |l s - l t| ^ 2) := hle_int
        _ ≤ |l s - l t| * (B ^ 2 * |l s - l t| ^ 2) :=
            mul_le_mul_of_nonneg_right hle_len (by positivity)
        _ = B ^ 2 * |l s - l t| ^ 3 := by ring
    have hnum : |if r_is_s then ∫ ξ in Ioo (min (l s) (l t)) (l s), y ξ s ^ 2
        else ∫ ξ in Ioo (min (l s) (l t)) (l t), y ξ t ^ 2| ≤ B ^ 2 * |l s - l t| ^ 3 := by
      cases r_is_s
      · refine haux ht_mem (min_le_right _ _) ?_
        rcases le_total (l s) (l t) with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_right h]; linarith [abs_nonneg (l s - l t)]
      · refine haux hs_mem (min_le_left _ _) ?_
        rcases le_total (l s) (l t) with h | h
        · rw [min_eq_left h]; linarith [abs_nonneg (l s - l t)]
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    rw [Real.norm_eq_abs, abs_div]
    have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
    calc
      |(if r_is_s then ∫ ξ in Ioo (min (l s) (l t)) (l s), y ξ s ^ 2
          else ∫ ξ in Ioo (min (l s) (l t)) (l t), y ξ t ^ 2)| / |s - t|
        ≤ (B ^ 2 * |l s - l t| ^ 3) / |s - t| := div_le_div_of_nonneg_right hnum hst_pos.le
      _ = B ^ 2 * (|l s - l t| / |s - t|) * |l s - l t| ^ 2 := by ring
  have hmain : Tendsto (fun s ↦
      ∫ ξ in Ioo 0 (l t), (Ioo 0 (min (l s) (l t))).indicator
        (fun ξ ↦ (y ξ s ^ 2 - y ξ t ^ 2) / (s - t)) ξ)
      (𝓝[≠] t) (𝓝 (∫ ξ in Ioo 0 (l t), 2 * y ξ t * deriv (fun r ↦ y ξ r) t)) := by
    have hopen : Ioo (t / 2) (t + 1) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * B * K) ?_ ?_ ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hopen] with s hs
      have hs_mem : s ∈ Ioo 0 (t + 1) := ⟨by linarith [hs.1], hs.2⟩
      have ht_mem : t ∈ Ioo 0 (t + 1) := ⟨ht, by linarith⟩
      have hcont_m : ContinuousOn (fun ξ ↦ (y ξ s ^ 2 - y ξ t ^ 2) / (s - t))
          (Ioo 0 (min (l s) (l t))) := by
        have hc1 : ContinuousOn (fun ξ ↦ y ξ s) (Ioo 0 (min (l s) (l t))) :=
          (hcont_slice s hs_mem).mono
            ((Ioo_subset_Ioo_right (min_le_left _ _)).trans Ioo_subset_Icc_self)
        have hc2 : ContinuousOn (fun ξ ↦ y ξ t) (Ioo 0 (min (l s) (l t))) :=
          (hcont_slice t ht_mem).mono
            ((Ioo_subset_Ioo_right (min_le_right _ _)).trans Ioo_subset_Icc_self)
        exact ((hc1.pow 2).sub (hc2.pow 2)).div_const (s - t)
      exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hcont_m.aestronglyMeasurable measurableSet_Ioo)).restrict
    · filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs hst
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ hξ ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hm : ξ ∈ Ioo 0 (min (l s) (l t))
      · rw [Set.indicator_of_mem hm]
        have hs_mem : s ∈ Ioo 0 (t + 1) := ⟨by linarith [hs.1], hs.2⟩
        have ht_mem : t ∈ Ioo 0 (t + 1) := ⟨ht, by linarith⟩
        have hm_ls : ξ < l s := hm.2.trans_le (min_le_left _ _)
        have hm_lt : ξ < l t := hm.2.trans_le (min_le_right _ _)
        have hdom : ∀ r ∈ uIcc t s, r ∈ Ioo 0 (t + 1) ∧ ξ ∈ Ioo 0 (l r) := by
          intro r hr
          have hr1 : min t s ≤ r := hr.1
          have hr2 : r ≤ max t s := hr.2
          have hr_pos : 0 < r := lt_of_lt_of_le (lt_min ht hs_mem.1) hr1
          have hr_top : r < t + 1 := lt_of_le_of_lt hr2 (max_lt ht_mem.2 hs_mem.2)
          have hl_min : min (l s) (l t) ≤ l r := by
            rcases le_total t s with hts | hst'
            · exact (min_le_right _ _).trans
                (movingBoundary_mono hL₀ hk hγ ht.le (by simpa [min_eq_left hts] using hr1))
            · exact (min_le_left _ _).trans
                (movingBoundary_mono hL₀ hk hγ hs_mem.1.le (by simpa [min_eq_right hst'] using hr1))
          exact ⟨⟨hr_pos, hr_top⟩, ⟨hm.1, hm.2.trans_le hl_min⟩⟩
        have hmvt : |y ξ s - y ξ t| ≤ K * |s - t| :=
          abs_sub_le_of_hasDerivAt_bound_local (g := fun r ↦ y ξ r)
            (g' := fun r ↦ deriv (fun u ↦ y ξ u) r)
            (fun r hr ↦ (hy_time (ξ, r) ⟨(hdom r hr).1.1, (hdom r hr).2⟩).hasDerivAt)
            (fun r hr ↦ (hbd r (hdom r hr).1 ξ (hdom r hr).2).2.2)
        have hsum : |y ξ s + y ξ t| ≤ 2 * B := by
          have h1 := (hbd s hs_mem ξ ⟨hm.1, hm_ls⟩).1
          have h2 := (hbd t ht_mem ξ ⟨hm.1, hm_lt⟩).1
          calc
            |y ξ s + y ξ t| ≤ |y ξ s| + |y ξ t| := abs_add_le _ _
            _ ≤ B + B := add_le_add h1 h2
            _ = 2 * B := by ring
        have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
        rw [show y ξ s ^ 2 - y ξ t ^ 2 = (y ξ s + y ξ t) * (y ξ s - y ξ t) by ring,
          abs_div, abs_mul]
        calc
          |y ξ s + y ξ t| * |y ξ s - y ξ t| / |s - t|
            ≤ (2 * B) * (K * |s - t|) / |s - t| :=
              div_le_div_of_nonneg_right
                (mul_le_mul hsum hmvt (abs_nonneg _) (by positivity)) hst_pos.le
          _ = 2 * B * K := by field_simp [hst_pos.ne']
      · rw [Set.indicator_of_notMem hm, abs_zero]
        positivity
    · exact integrableOn_const (by simp [Real.volume_Ioo])
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ hξ ↦ ?_)
      have hderiv_sq : HasDerivAt (fun r ↦ y ξ r ^ 2) (2 * y ξ t * deriv (fun r ↦ y ξ r) t) t := by
        have hd := (hy_time (ξ, t) ⟨ht, hξ⟩).hasDerivAt
        convert hd.pow 2 using 1
        ring
      have hlim := hasDerivAt_iff_tendsto_slope.mp hderiv_sq
      have hev_lt : ∀ᶠ s in 𝓝[≠] t, ξ < l s :=
        (hl_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hξ.2)
      refine hlim.congr' ?_
      filter_upwards [hev_lt] with s hs
      have hm : ξ ∈ Ioo 0 (min (l s) (l t)) := ⟨hξ.1, lt_min hs hξ.2⟩
      simp [Set.indicator_of_mem hm, slope_def_field]
  have hcombine : Tendsto (fun s ↦
      (∫ ξ in Ioo 0 (l t), (Ioo 0 (min (l s) (l t))).indicator
        (fun ξ ↦ (y ξ s ^ 2 - y ξ t ^ 2) / (s - t)) ξ) +
      (∫ ξ in Ioo (min (l s) (l t)) (l s), y ξ s ^ 2) / (s - t) -
      (∫ ξ in Ioo (min (l s) (l t)) (l t), y ξ t ^ 2) / (s - t))
      (𝓝[≠] t) (𝓝 (∫ ξ in Ioo 0 (l t), 2 * y ξ t * deriv (fun r ↦ y ξ r) t)) := by
    simpa using (hmain.add (hstrip true)).sub (hstrip false)
  have hfactor : (∫ ξ in Ioo 0 (l t), 2 * y ξ t * deriv (fun r ↦ y ξ r) t) =
      2 * ∫ ξ in Ioo 0 (l t), y ξ t * deriv (fun r ↦ y ξ r) t := by
    rw [← integral_const_mul]
    congr 1; ext ξ; ring
  rw [hfactor] at hcombine
  refine hcombine.congr' ?_
  have hopen : Ioo (t / 2) (t + 1) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs hst
  have hs_mem : s ∈ Ioo 0 (t + 1) := ⟨by linarith [hs.1], hs.2⟩
  have ht_mem : t ∈ Ioo 0 (t + 1) := ⟨ht, by linarith⟩
  have hls : 0 < l s := movingBoundary_pos hL₀ hk hs_mem.1.le
  have hm_nonneg : 0 ≤ min (l s) (l t) := le_min hls.le hlt.le
  have hsplit_s := setIntegral_Ioo_split' hm_nonneg (min_le_left _ _) (hint_slice s hs_mem)
  have hsplit_t := setIntegral_Ioo_split' hm_nonneg (min_le_right _ _) (hint_slice t ht_mem)
  have hint_m_s : IntegrableOn (fun ξ ↦ y ξ s ^ 2) (Ioo 0 (min (l s) (l t))) :=
    (hint_slice s hs_mem).mono_set (Ioo_subset_Ioo_right (min_le_left _ _))
  have hint_m_t : IntegrableOn (fun ξ ↦ y ξ t ^ 2) (Ioo 0 (min (l s) (l t))) :=
    (hint_slice t ht_mem).mono_set (Ioo_subset_Ioo_right (min_le_right _ _))
  have hind : ∫ ξ in Ioo 0 (l t), (Ioo 0 (min (l s) (l t))).indicator
      (fun ξ ↦ (y ξ s ^ 2 - y ξ t ^ 2) / (s - t)) ξ =
      ((∫ ξ in Ioo 0 (min (l s) (l t)), y ξ s ^ 2) -
        ∫ ξ in Ioo 0 (min (l s) (l t)), y ξ t ^ 2) / (s - t) := by
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_right (min_le_right _ _)),
      integral_div, integral_sub hint_m_s hint_m_t]
  rw [hind, slope_def_field, hsplit_s, hsplit_t]
  have hst' : s - t ≠ 0 := sub_ne_zero.mpr hst
  field_simp [hst']
  ring

private theorem norm_sq_L2_eq_setIntegral {L₀ : ℝ}
    (y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))) :
    ‖y₀‖ ^ 2 = ∫ ξ in Ioo 0 L₀, (y₀ : ℝ → ℝ) ξ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  congr 1
  ext ξ
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem continuousOn_energy {L₀ k γ T : ℝ} {y : ℝ → ℝ → ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ)
    (hy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2)
      (closedNonCylindricalDomain (movingBoundary L₀ k γ) T)) :
    ContinuousOn (fun s ↦ ∫ ξ in Ioo 0 (movingBoundary L₀ k γ s), y ξ s ^ 2) (Icc 0 T) := by
  set l := movingBoundary L₀ k γ
  have hl_cont : ContinuousOn l (Icc 0 T) := fun s hs ↦
    (differentiableAt_movingBoundary hk hs.1).continuousAt.continuousWithinAt
  have hdom_compact : IsCompact (closedNonCylindricalDomain l T) := by
    have hclosed : IsClosed (closedNonCylindricalDomain l T) := by
      have heq : closedNonCylindricalDomain l T =
          {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ T} ∩ {p : ℝ × ℝ | 0 ≤ p.1} ∩
          {p : ℝ × ℝ | p.1 ≤ l (max p.2 0)} := by
        ext ⟨x, s⟩
        simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hs0, hsT⟩, hx0, hxl⟩
          rw [max_eq_left hs0]
          exact ⟨⟨⟨hs0, hsT⟩, hx0⟩, hxl⟩
        · rintro ⟨⟨⟨hs0, hsT⟩, hx0⟩, hxl⟩
          rw [max_eq_left hs0] at hxl
          exact ⟨⟨hs0, hsT⟩, hx0, hxl⟩
      rw [heq]
      have hl_max_cont : Continuous (fun p : ℝ × ℝ ↦ l (max p.2 0)) := by
        have h1 : Continuous (fun s : ℝ ↦ 1 + k * max s 0) := by fun_prop
        have hpos : ∀ s : ℝ, 1 + k * max s 0 ≠ 0 := fun s ↦ by
          have : 0 ≤ k * max s 0 := mul_nonneg hk.le (le_max_right _ _)
          linarith
        exact (continuous_const.mul (h1.rpow_const fun s ↦ Or.inl (hpos s))).comp continuous_snd
      exact ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)).inter
        (isClosed_le continuous_const continuous_fst) |>.inter
        (isClosed_le continuous_fst hl_max_cont)
    have hsub : closedNonCylindricalDomain l T ⊆ Icc 0 (l T) ×ˢ Icc 0 T := by
      rintro ⟨x, s⟩ ⟨hs, hx0, hxl⟩
      exact ⟨⟨hx0, hxl.trans (movingBoundary_mono hL₀ hk hγ hs.1 hs.2)⟩, hs⟩
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  obtain ⟨M, hM⟩ : ∃ M ≥ 0, ∀ p ∈ closedNonCylindricalDomain l T, |y p.1 p.2| ≤ M := by
    obtain ⟨M₀, hM₀⟩ := hdom_compact.exists_bound_of_continuousOn hy_cont
    refine ⟨max M₀ 0, le_max_right _ _, fun p hp ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hM₀ p hp).trans (le_max_left _ _)
  intro s₀ hs₀
  change Tendsto (fun s ↦ ∫ ξ in Ioo 0 (l s), y ξ s ^ 2) (𝓝[Icc 0 T] s₀)
    (𝓝 (∫ ξ in Ioo 0 (l s₀), y ξ s₀ ^ 2))
  have hrewrite : ∀ s ∈ Icc 0 T,
      (∫ ξ in Ioo 0 (l s), y ξ s ^ 2) =
      ∫ ξ in Ioo 0 (l T), (Ioo 0 (l s)).indicator (fun ξ ↦ y ξ s ^ 2) ξ := by
    intro s hs
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_right (movingBoundary_mono hL₀ hk hγ hs.1 hs.2))]
  rw [hrewrite s₀ hs₀]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun s ξ ↦ (Ioo 0 (l s)).indicator (fun ξ ↦ y ξ s ^ 2) ξ)
    (fun _ ↦ M ^ 2) ?_ ?_ ?_ ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hc : ContinuousOn (fun ξ ↦ y ξ s ^ 2) (Ioo 0 (l s)) :=
      (hy_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun ξ hξ ↦ ⟨hs, Ioo_subset_Icc_self hξ⟩).pow 2
    exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (hc.aestronglyMeasurable measurableSet_Ioo)).restrict
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ _ ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hmem : ξ ∈ Ioo 0 (l s)
    · rw [Set.indicator_of_mem hmem, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hbd := hM.2 (ξ, s) ⟨hs, Ioo_subset_Icc_self hmem⟩
      nlinarith [abs_nonneg (y ξ s), hM.1]
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      exact sq_nonneg M
  · exact integrableOn_const (by simp [Real.volume_Ioo])
  · have hae_ne : ∀ᵐ ξ ∂volume.restrict (Ioo 0 (l T)), ξ ∈ Ioo 0 (l T) ∧ ξ ≠ l s₀ := by
      have h1 : ∀ᵐ ξ ∂volume.restrict (Ioo 0 (l T)), ξ ∈ Ioo 0 (l T) :=
        ae_restrict_mem measurableSet_Ioo
      have h2 : ∀ᵐ ξ ∂volume.restrict (Ioo 0 (l T)), ξ ≠ l s₀ := by
        rw [ae_iff]
        simp only [not_not]
        have hsing : (volume.restrict (Ioo 0 (l T))) {l s₀} = 0 :=
          le_antisymm ((Measure.restrict_apply_le (Ioo 0 (l T)) {l s₀}).trans_eq
            Real.volume_singleton) zero_le
        exact measure_mono_null (fun _ hx ↦ hx) hsing
      exact h1.and h2
    filter_upwards [hae_ne] with ξ ⟨hξ_mem, hξ_ne⟩
    rcases lt_or_gt_of_ne hξ_ne with hlt | hgt
    · have hev_lt : ∀ᶠ s in 𝓝[Icc 0 T] s₀, ξ < l s :=
        (hl_cont s₀ hs₀).eventually (Ioi_mem_nhds hlt)
      have hpair : Tendsto (fun s ↦ (ξ, s)) (𝓝[Icc 0 T] s₀)
          (𝓝[closedNonCylindricalDomain l T] (ξ, s₀)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)) ?_
        filter_upwards [self_mem_nhdsWithin, hev_lt] with s hs hξs
        exact ⟨hs, hξ_mem.1.le, hξs.le⟩
      have hlim : Tendsto (fun s ↦ y ξ s ^ 2) (𝓝[Icc 0 T] s₀) (𝓝 (y ξ s₀ ^ 2)) :=
        (Tendsto.comp (hy_cont (ξ, s₀) ⟨hs₀, hξ_mem.1.le, hlt.le⟩) hpair).pow 2
      rw [Set.indicator_of_mem (show ξ ∈ Ioo 0 (l s₀) from ⟨hξ_mem.1, hlt⟩)]
      refine hlim.congr' ?_
      filter_upwards [hev_lt] with s hξs
      rw [Set.indicator_of_mem (show ξ ∈ Ioo 0 (l s) from ⟨hξ_mem.1, hξs⟩)]
    · have hev_gt : ∀ᶠ s in 𝓝[Icc 0 T] s₀, l s < ξ :=
        (hl_cont s₀ hs₀).eventually (Iio_mem_nhds hgt)
      rw [Set.indicator_of_notMem (show ξ ∉ Ioo 0 (l s₀) from fun h ↦ not_lt_of_gt hgt h.2)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_gt] with s hξs
      rw [Set.indicator_of_notMem (show ξ ∉ Ioo 0 (l s) from fun h ↦ not_lt_of_gt hξs h.2)]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hrewrite s hs).symm

/-- Direct `IsSystemSolution` constructor from classical interior PDE, boundary vanishing,
continuous extension to `closedNonCylindricalDomain`, and uniform time/flux/boundary bounds.
Verifies all 6 clauses of `IsSystemSolution`, including integrability of the weighted Dirichlet
energy, the exact energy-dissipation identity, initial `L²` energy decay, and compatibility with
every continuous representative of the initial datum `y₀`. -/
theorem isSystemSolution_of_classical_bounds {α L₀ k γ : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ)
    {g₀ : ℝ → ℝ} (hg₀_cont : ContinuousOn g₀ (Icc 0 L₀))
    (hg₀0 : g₀ 0 = 0) (hg₀L : g₀ L₀ = 0)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))}
    (hy₀_ae : (y₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L₀)] g₀)
    {y : ℝ → ℝ → ℝ}
    (hy_cont : ∀ T > 0, ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2)
      (closedNonCylindricalDomain (movingBoundary L₀ k γ) T))
    (hy_lat : ∀ t > 0, y 0 t = 0 ∧ y (movingBoundary L₀ k γ t) t = 0)
    (hy_init : ∀ ξ ∈ Icc 0 L₀, y ξ 0 = g₀ ξ)
    (hy_pde : ∀ p ∈ nonCylindricalRegion (movingBoundary L₀ k γ),
      ContDiffAt ℝ 2 (fun ξ ↦ y ξ p.2) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ y p.1 s) p.2 ∧
      DifferentiableAt ℝ (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ p.2) ξ) p.1 ∧
      deriv (fun s ↦ y p.1 s) p.2 -
        deriv (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ p.2) ξ) p.1 = 0)
    (hy_bounds : ∀ T > 0, ∃ B K F : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 0 ≤ F ∧
      ∀ t ∈ Ioo 0 T, ∀ ξ ∈ Ioo 0 (movingBoundary L₀ k γ t),
        |y ξ t| ≤ B ∧ |y ξ t| ≤ B * (movingBoundary L₀ k γ t - ξ) ∧
        |deriv (fun s ↦ y ξ s) t| ≤ K ∧ |ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ| ≤ F) :
    IsSystemSolution α L₀ k γ y₀ y := by
  set l := movingBoundary L₀ k γ
  have hclause1 : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ →
      ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2)
        {p | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (l p.2)} := fun t₁ t₂ ht₁ ht₁₂ ↦
    (hy_cont t₂ (lt_of_lt_of_le ht₁ ht₁₂)).mono fun p hp ↦
      ⟨⟨ht₁.le.trans hp.1.1, hp.1.2⟩, hp.2⟩
  have hclause4 : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2) (Ioo 0 (l t)) ∧
      DifferentiableAt ℝ (fun s ↦ ∫ ξ in Ioo 0 (l s), y ξ s ^ 2) t ∧
      deriv (fun s ↦ ∫ ξ in Ioo 0 (l s), y ξ s ^ 2) t =
        -2 * ∫ ξ in Ioo 0 (l t), ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2 := by
    intro t ht
    have hlt : 0 < l t := movingBoundary_pos hL₀ hk ht.le
    obtain ⟨B, K, F, hB, hK, hF, hbd⟩ := hy_bounds (t + 1) (by linarith)
    have ht_mem : t ∈ Ioo 0 (t + 1) := ⟨ht, by linarith⟩
    have hf1_int : IntegrableOn (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2) (Ioo 0 (l t)) := by
      have hdom : IntegrableOn (fun ξ : ℝ ↦ F ^ 2 * ξ ^ (-α)) (Ioo 0 (l t)) :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hlt).mpr (by linarith)).const_mul (F ^ 2)
      have hderiv_cont : ContinuousOn (fun ξ ↦ deriv (fun ζ ↦ y ζ t) ξ) (Ioo 0 (l t)) := by
        intro ξ hξ
        have hc2 := (hy_pde (ξ, t) ⟨ht, hξ⟩).1
        have hc1 : ContDiffAt ℝ 1 (fun ζ ↦ deriv (fun w ↦ y w t) ζ) ξ :=
          hc2.derivWithin (m := 1) (by norm_num)
        exact hc1.continuousAt.continuousWithinAt
      have hf1_cont : ContinuousOn (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2) (Ioo 0 (l t)) :=
        (continuousOn_id.rpow_const (s := Ioo 0 (l t)) fun ξ hξ ↦ Or.inl hξ.1.ne').mul
          (hderiv_cont.pow 2)
      refine hdom.mono' (hf1_cont.aestronglyMeasurable measurableSet_Ioo) ?_
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ hξ ↦ ?_)
      have hξpos : 0 < ξ := hξ.1
      have hflux := (hbd t ht_mem ξ hξ).2.2.2
      have hnonneg : 0 ≤ ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2 :=
        mul_nonneg (rpow_pos_of_pos hξpos α).le (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      have hpow : ξ ^ (-α) * (ξ ^ α) ^ 2 = ξ ^ α := by
        rw [sq, ← mul_assoc, ← rpow_add hξpos, neg_add_cancel, rpow_zero, one_mul]
      calc
        ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2
          = ξ ^ (-α) * (ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ) ^ 2 := by
            rw [mul_pow, ← mul_assoc, hpow]
        _ = ξ ^ (-α) * |ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ| ^ 2 := by rw [sq_abs]
        _ ≤ ξ ^ (-α) * F ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (rpow_pos_of_pos hξpos _).le
            nlinarith [abs_nonneg (ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ)]
        _ = F ^ 2 * ξ ^ (-α) := by ring
    have hE_deriv : HasDerivAt (fun s ↦ ∫ ξ in Ioo 0 (l s), y ξ s ^ 2)
        (2 * ∫ ξ in Ioo 0 (l t), y ξ t * deriv (fun s ↦ y ξ s) t) t :=
      energy_hasDerivAt_of_bounds hL₀ hk hγ ht (hy_cont (t + 1) (by linarith))
        (fun p hp ↦ (hy_pde p hp).2.1) hB hK
        (fun s hs ξ hξ ↦ ⟨(hbd s hs ξ hξ).1, (hbd s hs ξ hξ).2.1, (hbd s hs ξ hξ).2.2.1⟩)
    have hf2_int : IntegrableOn (fun ξ ↦ y ξ t * deriv (fun s ↦ y ξ s) t) (Ioo 0 (l t)) := by
      have hmeas_yt : AEStronglyMeasurable (fun ξ ↦ deriv (fun s ↦ y ξ s) t)
          (volume.restrict (Ioo 0 (l t))) := by
        let s : ℕ → ℝ := fun n ↦ t + 1 / (n + 2 : ℝ)
        have hs_mem : ∀ n, s n ∈ Ioo 0 (t + 1) := fun n ↦ by
          refine ⟨by positivity, ?_⟩
          have : (1 : ℝ) / (n + 2 : ℝ) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          linarith
        have hseq_meas : ∀ n, AEStronglyMeasurable
            (fun ξ ↦ (y ξ (s n) - y ξ t) / (s n - t)) (volume.restrict (Ioo 0 (l t))) := by
          intro n
          have hle : l t ≤ l (s n) := movingBoundary_mono hL₀ hk hγ ht.le (by
            have : (0 : ℝ) ≤ 1 / (n + 2 : ℝ) := by positivity
            linarith)
          have hc1 : ContinuousOn (fun ξ ↦ y ξ (s n)) (Ioo 0 (l t)) :=
            (hy_cont (t + 1) (by linarith)).comp (continuousOn_id.prodMk continuousOn_const)
              fun ξ hξ ↦ ⟨Ioo_subset_Icc_self (hs_mem n), hξ.1.le, hξ.2.le.trans hle⟩
          have hc2 : ContinuousOn (fun ξ ↦ y ξ t) (Ioo 0 (l t)) :=
            (hy_cont (t + 1) (by linarith)).comp (continuousOn_id.prodMk continuousOn_const)
              fun ξ hξ ↦ ⟨Ioo_subset_Icc_self ht_mem, Ioo_subset_Icc_self hξ⟩
          exact ((hc1.sub hc2).div_const (s n - t)).aestronglyMeasurable measurableSet_Ioo
        have hseq_lim : ∀ᵐ ξ ∂volume.restrict (Ioo 0 (l t)),
            Tendsto (fun n ↦ (y ξ (s n) - y ξ t) / (s n - t)) atTop
              (𝓝 (deriv (fun r ↦ y ξ r) t)) := by
          refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ hξ ↦ ?_)
          have hlim := hasDerivAt_iff_tendsto_slope.mp (hy_pde (ξ, t) ⟨ht, hξ⟩).2.1.hasDerivAt
          have hs_tend : Tendsto s atTop (𝓝[≠] t) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s ?_
              (Eventually.of_forall fun n ↦ by
                simp only [s, mem_compl_iff, mem_singleton_iff]
                have : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
                linarith)
            have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) := by
              have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                (tendsto_add_atTop_nat 1)
              refine h0.congr fun n ↦ ?_
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
              ring_nf
            simpa [s] using (tendsto_const_nhds (x := t)).add hdiv
          have hc := hlim.comp hs_tend
          refine hc.congr fun n ↦ ?_
          simp [slope_def_field]
        exact aestronglyMeasurable_of_tendsto_ae atTop hseq_meas hseq_lim
      have hmeas_y : AEStronglyMeasurable (fun ξ ↦ y ξ t) (volume.restrict (Ioo 0 (l t))) :=
        ((hy_cont (t + 1) (by linarith)).comp (continuousOn_id.prodMk continuousOn_const)
          fun ξ hξ ↦ ⟨Ioo_subset_Icc_self ht_mem, Ioo_subset_Icc_self hξ⟩).aestronglyMeasurable
          measurableSet_Ioo
      refine (integrableOn_const (C := B * K) (by simp [Real.volume_Ioo])).mono'
        (hmeas_y.mul hmeas_yt) ?_
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ξ hξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hbd t ht_mem ξ hξ).1 (hbd t ht_mem ξ hξ).2.2.1 (abs_nonneg _) hB
    have hibp : ∫ ξ in Ioo 0 (l t), y ξ t * deriv (fun s ↦ y ξ s) t =
        -(∫ ξ in Ioo 0 (l t), ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2) := by
      let H : ℝ → ℝ := fun ξ ↦ y ξ t * (ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ)
      have hH_deriv : ∀ ξ ∈ Ioo 0 (l t),
          HasDerivAt H (ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2 +
            y ξ t * deriv (fun s ↦ y ξ s) t) ξ := by
        intro ξ hξ
        have hpde := hy_pde (ξ, t) ⟨ht, hξ⟩
        have hy_d : HasDerivAt (fun ζ ↦ y ζ t) (deriv (fun ζ ↦ y ζ t) ξ) ξ :=
          (hpde.1.differentiableAt (by norm_num)).hasDerivAt
        have hflux_d : HasDerivAt (fun ζ ↦ ζ ^ α * deriv (fun w ↦ y w t) ζ)
            (deriv (fun s ↦ y ξ s) t) ξ := by
          have heq : deriv (fun ζ ↦ ζ ^ α * deriv (fun w ↦ y w t) ζ) ξ =
              deriv (fun s ↦ y ξ s) t := by linarith [hpde.2.2.2]
          rw [← heq]
          exact hpde.2.2.1.hasDerivAt
        convert hy_d.mul hflux_d using 1
        ring
      have hcont_t : ContinuousOn (fun ξ ↦ y ξ t) (Icc 0 (l t)) :=
        (hy_cont (t + 1) (by linarith)).comp (continuousOn_id.prodMk continuousOn_const)
          fun ξ hξ ↦ ⟨Ioo_subset_Icc_self ht_mem, hξ⟩
      have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 0) := by
        have hev : ∀ᶠ ξ in 𝓝[>] 0, ξ ∈ Ioo 0 (l t) :=
          eventually_nhdsWithin_iff.mpr
            (Filter.mem_of_superset (Iio_mem_nhds hlt) fun ξ hξ hξ0 ↦ ⟨hξ0, hξ⟩)
        have hto : Tendsto id (𝓝[>] 0) (𝓝[Icc 0 (l t)] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
            (tendsto_id.mono_left nhdsWithin_le_nhds)
            (hev.mono fun ξ hξ ↦ Ioo_subset_Icc_self hξ)
        have hy0 : Tendsto (fun ξ ↦ |y ξ t| * F) (𝓝[>] 0) (𝓝 (|y 0 t| * F)) :=
          ((Tendsto.comp (hcont_t 0 ⟨le_rfl, hlt.le⟩) hto).abs).mul tendsto_const_nhds
        rw [(hy_lat t ht).1, abs_zero, zero_mul] at hy0
        refine squeeze_zero_norm' ?_ hy0
        filter_upwards [hev] with ξ hξ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hbd t ht_mem ξ hξ).2.2.2 (abs_nonneg _)
      have hH_top : Tendsto H (𝓝[<] (l t)) (𝓝 0) := by
        have hev : ∀ᶠ ξ in 𝓝[<] (l t), ξ ∈ Ioo 0 (l t) :=
          eventually_nhdsWithin_iff.mpr
            (Filter.mem_of_superset (Ioi_mem_nhds hlt) fun ξ hξ hξL ↦ ⟨hξ, hξL⟩)
        have hto : Tendsto id (𝓝[<] (l t)) (𝓝[Icc 0 (l t)] (l t)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
            (tendsto_id.mono_left nhdsWithin_le_nhds)
            (hev.mono fun ξ hξ ↦ Ioo_subset_Icc_self hξ)
        have hyL : Tendsto (fun ξ ↦ |y ξ t| * F) (𝓝[<] (l t)) (𝓝 (|y (l t) t| * F)) :=
          ((Tendsto.comp (hcont_t (l t) ⟨hlt.le, le_rfl⟩) hto).abs).mul tendsto_const_nhds
        rw [(hy_lat t ht).2, abs_zero, zero_mul] at hyL
        refine squeeze_zero_norm' ?_ hyL
        filter_upwards [hev] with ξ hξ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hbd t ht_mem ξ hξ).2.2.2 (abs_nonneg _)
      have hint_sum : IntervalIntegrable
          (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2 + y ξ t * deriv (fun s ↦ y ξ s) t)
          volume 0 (l t) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le]
        exact hf1_int.add hf2_int
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt
        hH_deriv hint_sum hH_zero hH_top
      rw [sub_self, intervalIntegral.integral_of_le hlt.le,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm, integral_add hf1_int hf2_int] at hftc
      linarith
    refine ⟨hf1_int, hE_deriv.differentiableAt, ?_⟩
    rw [hE_deriv.deriv, hibp]
    ring
  have hclause5 : ∀ t : ℝ, 0 < t → ∫ ξ in Ioo 0 (l t), y ξ t ^ 2 ≤ ‖y₀‖ ^ 2 := by
    intro t ht
    have hE_cont : ContinuousOn (fun s ↦ ∫ ξ in Ioo 0 (l s), y ξ s ^ 2) (Icc 0 t) :=
      continuousOn_energy hL₀ hk hγ (hy_cont t ht)
    have hE_diff : DifferentiableOn ℝ (fun s ↦ ∫ ξ in Ioo 0 (l s), y ξ s ^ 2)
        (interior (Icc 0 t)) := by
      rw [interior_Icc]
      intro s hs
      exact (hclause4 s hs.1).2.1.differentiableWithinAt
    have hE_nonpos : ∀ s ∈ interior (Icc 0 t),
        deriv (fun r ↦ ∫ ξ in Ioo 0 (l r), y ξ r ^ 2) s ≤ 0 := by
      rw [interior_Icc]
      intro s hs
      rw [(hclause4 s hs.1).2.2]
      have hnn : 0 ≤ ∫ ξ in Ioo 0 (l s), ξ ^ α * deriv (fun ζ ↦ y ζ s) ξ ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun ξ hξ ↦
          mul_nonneg (rpow_pos_of_pos hξ.1 α).le (sq_nonneg _)
      linarith
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hE_cont hE_diff hE_nonpos
    have hle : (∫ ξ in Ioo 0 (l t), y ξ t ^ 2) ≤ ∫ ξ in Ioo 0 (l 0), y ξ 0 ^ 2 :=
      hanti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
    have hE0 : ∫ ξ in Ioo 0 (l 0), y ξ 0 ^ 2 = ‖y₀‖ ^ 2 := by
      rw [norm_sq_L2_eq_setIntegral, show l 0 = L₀ from movingBoundary_zero L₀ k γ]
      have h1 : ∫ ξ in Ioo 0 L₀, y ξ 0 ^ 2 = ∫ ξ in Ioo 0 L₀, g₀ ξ ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ by
          rw [hy_init ξ (Ioo_subset_Icc_self hξ)]
      rw [h1]
      exact integral_congr_ae (hy₀_ae.symm.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    exact hle.trans_eq hE0
  have hclause6 : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 L₀) → g 0 = 0 → g L₀ = 0 →
      (y₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L₀)] g →
      (∀ T : ℝ, 0 < T →
        ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2) (closedNonCylindricalDomain l T)) ∧
      ∀ ξ ∈ Icc 0 L₀, y ξ 0 = g ξ := by
    intro g hg_cont hg0 hgL hy₀_g
    refine ⟨hy_cont, fun ξ hξ ↦ ?_⟩
    rw [hy_init ξ hξ]
    rcases eq_or_lt_of_le hξ.1 with rfl | hξ0
    · rw [hg₀0, hg0]
    rcases eq_or_lt_of_le hξ.2 with rfl | hξL
    · rw [hg₀L, hgL]
    have hae : g₀ =ᵐ[volume.restrict (Ioo 0 L₀)] g := hy₀_ae.symm.trans hy₀_g
    by_contra hne
    have hopen : IsOpen {ζ ∈ Ioo 0 L₀ | g₀ ζ ≠ g ζ} := by
      have hsub_cont : ContinuousOn (fun ζ ↦ g₀ ζ - g ζ) (Ioo 0 L₀) :=
        (hg₀_cont.sub hg_cont).mono Ioo_subset_Icc_self
      have hsub_open := hsub_cont.isOpen_inter_preimage isOpen_Ioo (isOpen_ne (x := (0 : ℝ)))
      simpa [Set.inter_def, Set.preimage, sub_ne_zero] using hsub_open
    have hnonempty : ({ζ ∈ Ioo 0 L₀ | g₀ ζ ≠ g ζ} : Set ℝ).Nonempty := ⟨ξ, ⟨hξ0, hξL⟩, hne⟩
    have hpos : 0 < volume {ζ ∈ Ioo 0 L₀ | g₀ ζ ≠ g ζ} := hopen.measure_pos volume hnonempty
    have hzero : volume {ζ ∈ Ioo 0 L₀ | g₀ ζ ≠ g ζ} = 0 := by
      have := ae_restrict_iff' measurableSet_Ioo |>.mp hae
      rw [ae_iff] at this
      have hsub : {ζ ∈ Ioo 0 L₀ | g₀ ζ ≠ g ζ} ⊆ {ζ | ¬ (ζ ∈ Ioo 0 L₀ → g₀ ζ = g ζ)} := by
        intro ζ hζ h
        exact hζ.2 (h hζ.1)
      exact measure_mono_null hsub this
    exact hpos.ne' hzero
  exact ⟨hclause1, hy_lat, hy_pde, hclause4, hclause5, hclause6⟩

end Papers.arxiv_2511_05783
