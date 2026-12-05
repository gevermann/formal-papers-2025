module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wan, Heng Zhang, "Observable sets
   for Schrödinger equations on combinatorial graphs", arXiv:2511.10358,
   https://arxiv.org/abs/2511.10358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.BoundedObservability
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Analysis.Semigroups.Group.Stone.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Operator and Observability Definitions (`arXiv:2511.10358`)

This module defines the Hilbert space, discrete Laplacian, bounded Schrödinger Hamiltonian, and
Schrödinger/heat observability predicates from Zhiqiang Wan and Heng Zhang,
*Observable sets for Schrödinger equations on combinatorial graphs* (`arXiv:2511.10358`):

* Orthogonal subset projection `obsProj E` on `ℓ²(V, ℂ) = lp (fun _ : V ↦ ℂ) 2`.
* Pointwise discrete graph Laplacian `graphLaplacianFun` (`Δ_disc f x = ∑_{y ~ x} (f y - f x)`)
  and bounded self-adjoint operator `graphLaplacianCLM` for uniformly bounded-degree graphs.
* Bounded real potential multiplication `potentialCLM` and Hamiltonian `schrodingerOp`
  (`H = -Δ_disc + V`).
* Schrödinger evolution `schrodingerEvo` (`e^{-i t H}`) and heat evolution `heatEvo` (`e^{-t H}`),
  exact observability predicates `ObservableAtTime`, `ObservableAtSomeTime`, `ObservableAtAnyTime`,
  `HeatObservableAtTime`, `HeatObservableAtSomeTime`, `HeatObservableAtAnyTime`, and bounded
  self-adjoint transfer theorems via `SemigroupObservability`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti.Semigroups
open scoped BigOperators ENNReal InnerProductSpace Real

namespace Papers.arxiv_2511_10358

/-! ### 1. Orthogonal projection on `ℓ²(V, ℂ)` -/

section ObsProj

variable {V : Type*}

private lemma hp2_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp

theorem lp_norm_sq_eq_tsum (f : lp (fun _ : V ↦ ℂ) 2) :
    ‖f‖ ^ 2 = ∑' x : V, ‖f x‖ ^ 2 := by
  have hr := lp.norm_rpow_eq_tsum (p := 2) hp2_toReal_pos f
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hr

theorem lp_le_of_sq_tsum {f g : lp (fun _ : V ↦ ℂ) 2} {c : ℝ} (hc : 0 ≤ c)
    (h : ∑' x : V, ‖f x‖ ^ 2 ≤ (c * ‖g‖) ^ 2) : ‖f‖ ≤ c * ‖g‖ := by
  have hnorm : ‖f‖ ^ 2 ≤ (c * ‖g‖) ^ 2 := by
    rw [lp_norm_sq_eq_tsum]
    exact h
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hnorm

/-- Pointwise restriction of a function `f : V → ℂ` to a subset `E : Set V`. -/
@[expose]
def obsProjFun (E : Set V) (f : V → ℂ) (x : V) : ℂ :=
  by classical exact if x ∈ E then f x else 0

@[simp]
theorem obsProjFun_apply_mem {E : Set V} {x : V} (hx : x ∈ E) (f : V → ℂ) :
    obsProjFun E f x = f x := by
  classical
  change (if x ∈ E then f x else 0) = f x
  simp [hx]

@[simp]
theorem obsProjFun_apply_not_mem {E : Set V} {x : V} (hx : x ∉ E) (f : V → ℂ) :
    obsProjFun E f x = 0 := by
  classical
  change (if x ∈ E then f x else 0) = 0
  simp [hx]

theorem memℓp_obsProjFun (E : Set V) (f : lp (fun _ : V ↦ ℂ) 2) :
    Memℓp (obsProjFun E f) 2 := by
  refine Memℓp.mono' f.2 fun x ↦ ?_
  by_cases hx : x ∈ E <;> simp [hx]

theorem obsProj_bound (E : Set V) (f : lp (fun _ : V ↦ ℂ) 2) :
    ‖(⟨obsProjFun E f, memℓp_obsProjFun E f⟩ : lp (fun _ : V ↦ ℂ) 2)‖ ≤ 1 * ‖f‖ := by
  refine lp_le_of_sq_tsum (by norm_num : (0 : ℝ) ≤ 1) ?_
  rw [one_mul, lp_norm_sq_eq_tsum f]
  have hs0 : Summable fun x : V ↦ ‖f x‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using f.2.summable hp2_toReal_pos
  have hs1 : Summable fun x : V ↦ ‖obsProjFun E f x‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_obsProjFun E f).summable hp2_toReal_pos
  refine hs1.tsum_le_tsum (fun x ↦ ?_) hs0
  by_cases hx : x ∈ E <;> simp [hx]

/-- Orthogonal projection `f ↦ 1_E · f` on `lp (fun _ : V ↦ ℂ) 2`. -/
@[expose]
def obsProj (E : Set V) : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨obsProjFun E f, memℓp_obsProjFun E f⟩
      map_add' := fun f g ↦ by
        ext x
        change obsProjFun E (f + g) x = obsProjFun E f x + obsProjFun E g x
        by_cases hx : x ∈ E <;> simp [hx]
      map_smul' := fun c f ↦ by
        ext x
        change obsProjFun E (c • f) x = c * obsProjFun E f x
        by_cases hx : x ∈ E <;> simp [hx] }
    1
    (obsProj_bound E)

@[simp]
theorem obsProj_apply_mem {E : Set V} {x : V} (hx : x ∈ E) (f : lp (fun _ : V ↦ ℂ) 2) :
    obsProj E f x = f x := by
  change obsProjFun E f x = f x
  simp [hx]

@[simp]
theorem obsProj_apply_not_mem {E : Set V} {x : V} (hx : x ∉ E) (f : lp (fun _ : V ↦ ℂ) 2) :
    obsProj E f x = 0 := by
  change obsProjFun E f x = 0
  simp [hx]

theorem obsProj_apply_eq_ite {E : Set V} [DecidablePred (· ∈ E)]
    (f : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    obsProj E f x = if x ∈ E then f x else 0 := by
  by_cases hx : x ∈ E <;> simp [hx]

@[simp]
theorem obsProj_univ (f : lp (fun _ : V ↦ ℂ) 2) : obsProj (Set.univ : Set V) f = f := by
  ext x; simp

@[simp]
theorem obsProj_empty (f : lp (fun _ : V ↦ ℂ) 2) : obsProj (∅ : Set V) f = 0 := by
  ext x; simp

theorem obsProj_idem (E : Set V) (f : lp (fun _ : V ↦ ℂ) 2) :
    obsProj E (obsProj E f) = obsProj E f := by
  ext x
  by_cases hx : x ∈ E <;> simp [hx]

theorem obsProj_comp_self (E : Set V) : obsProj E ∘L obsProj E = obsProj E := by
  ext1 f; exact obsProj_idem E f

theorem norm_obsProj_le (E : Set V) (f : lp (fun _ : V ↦ ℂ) 2) : ‖obsProj E f‖ ≤ ‖f‖ := by
  have h := obsProj_bound E f
  rw [one_mul] at h
  exact h

theorem norm_obsProj_sq_eq_tsum (E : Set V) (f : lp (fun _ : V ↦ ℂ) 2) :
    ‖obsProj E f‖ ^ 2 = ∑' x : V, ‖obsProj E f x‖ ^ 2 :=
  lp_norm_sq_eq_tsum (obsProj E f)

theorem norm_obsProj_sq_add_compl (E : Set V) (f : lp (fun _ : V ↦ ℂ) 2) :
    ‖obsProj E f‖ ^ 2 + ‖obsProj Eᶜ f‖ ^ 2 = ‖f‖ ^ 2 := by
  have hs1 : Summable fun x : V ↦ ‖obsProj E f x‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (obsProj E f).2.summable hp2_toReal_pos
  have hs2 : Summable fun x : V ↦ ‖obsProj Eᶜ f x‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (obsProj Eᶜ f).2.summable hp2_toReal_pos
  rw [norm_obsProj_sq_eq_tsum E f, norm_obsProj_sq_eq_tsum Eᶜ f,
    ← hs1.tsum_add hs2, lp_norm_sq_eq_tsum f]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ E <;> simp [hx]

theorem isSelfAdjoint_obsProj (E : Set V) : IsSelfAdjoint (obsProj E) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ E <;> simp [hx]

theorem norm_obsProj_sq_eq_sum [Fintype V] (E : Set V) [DecidablePred (· ∈ E)]
    (f : lp (fun _ : V ↦ ℂ) 2) :
    ‖obsProj E f‖ ^ 2 = ∑ x : V, if x ∈ E then ‖f x‖ ^ 2 else 0 := by
  rw [norm_obsProj_sq_eq_tsum,
    tsum_eq_sum (s := Finset.univ) fun _ h ↦ absurd (Finset.mem_univ _) h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ E <;> simp [hx]

end ObsProj

/-! ### 2. Combinatorial graph Laplacian, bounded potentials, and Hamiltonians -/

section GraphLaplacian

variable {V : Type*}

/-- Pointwise discrete graph Laplacian `(Δ_disc f)(x) = ∑_{y ~ x} (f y - f x)`. -/
@[expose]
def graphLaplacianFun (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℂ) (x : V) : ℂ :=
  ∑ y ∈ G.neighborFinset x, (f y - f x)

theorem graphLaplacianFun_apply (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℂ) (x : V) :
    graphLaplacianFun G f x = ∑ y ∈ G.neighborFinset x, (f y - f x) := rfl

theorem graphLaplacianFun_add (G : SimpleGraph V) [G.LocallyFinite] (f g : V → ℂ) (x : V) :
    graphLaplacianFun G (f + g) x = graphLaplacianFun G f x + graphLaplacianFun G g x := by
  simp only [graphLaplacianFun, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

theorem graphLaplacianFun_smul (G : SimpleGraph V) [G.LocallyFinite] (c : ℂ) (f : V → ℂ)
    (x : V) : graphLaplacianFun G (c • f) x = c * graphLaplacianFun G f x := by
  simp only [graphLaplacianFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

theorem graphLaplacianFun_eq_sum_sub_degree (G : SimpleGraph V) [G.LocallyFinite]
    (f : V → ℂ) (x : V) :
    graphLaplacianFun G f x =
      (∑ y ∈ G.neighborFinset x, f y) - (G.degree x : ℂ) * f x := by
  simp only [graphLaplacianFun, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    G.card_neighborFinset_eq_degree]

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) g
  simpa using h

private lemma graphLaplacianFun_norm_sq_bound (G : SimpleGraph V) [G.LocallyFinite]
    {D : ℕ} (hdeg : ∀ x : V, G.degree x ≤ D) (f : V → ℂ) (x : V) :
    ‖graphLaplacianFun G f x‖ ^ 2 ≤
      2 * (D : ℝ) * (∑ y ∈ G.neighborFinset x, ‖f y‖ ^ 2) +
        2 * (D : ℝ) ^ 2 * ‖f x‖ ^ 2 := by
  rw [graphLaplacianFun_eq_sum_sub_degree]
  have htri : ‖(∑ y ∈ G.neighborFinset x, f y) - (G.degree x : ℂ) * f x‖ ≤
      (∑ y ∈ G.neighborFinset x, ‖f y‖) + (D : ℝ) * ‖f x‖ := by
    refine (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg x) (norm_nonneg _)
  have hsq1 : ‖(∑ y ∈ G.neighborFinset x, f y) - (G.degree x : ℂ) * f x‖ ^ 2 ≤
      2 * (∑ y ∈ G.neighborFinset x, ‖f y‖) ^ 2 + 2 * ((D : ℝ) * ‖f x‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg ((∑ y ∈ G.neighborFinset x, ‖f y‖) - (D : ℝ) * ‖f x‖)]
  have hcs : (∑ y ∈ G.neighborFinset x, ‖f y‖) ^ 2 ≤
      (D : ℝ) * ∑ y ∈ G.neighborFinset x, ‖f y‖ ^ 2 := by
    have h0 := sq_sum_le_card_mul_sum_sq_real (G.neighborFinset x) (fun y ↦ ‖f y‖)
    rw [G.card_neighborFinset_eq_degree] at h0
    refine h0.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg x) ?_)
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

private lemma sum_neighbor_norm_sq_le (G : SimpleGraph V) [G.LocallyFinite]
    {D : ℕ} (hdeg : ∀ x : V, G.degree x ≤ D) (f : lp (fun _ : V ↦ ℂ) 2) (S : Finset V) :
    ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, ‖f y‖ ^ 2 ≤ (D : ℝ) * ‖f‖ ^ 2 := by
  classical
  let T : Finset V := S.biUnion fun x ↦ G.neighborFinset x
  have hsub : ∀ x ∈ S, ∀ y ∈ G.neighborFinset x, y ∈ T :=
    fun x hx y hy ↦ Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
  have hrew : ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, ‖f y‖ ^ 2 =
      ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then ‖f y‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext y
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun hy ↦ ⟨hsub x hx y ((G.mem_neighborFinset x y).mpr hy), hy⟩, fun h ↦ h.2⟩
  rw [hrew, Finset.sum_comm]
  have hterm : ∀ y ∈ T, ∑ x ∈ S, (if G.Adj x y then ‖f y‖ ^ 2 else 0) ≤
      (D : ℝ) * ‖f y‖ ^ 2 := fun y _ ↦ by
    have hcnt : ∑ x ∈ S, (if G.Adj x y then ‖f y‖ ^ 2 else 0) =
        ((S.filter fun x ↦ G.Adj x y).card : ℝ) * ‖f y‖ ^ 2 := by
      simp [Finset.sum_ite]
    rw [hcnt]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsub_n : S.filter (fun x ↦ G.Adj x y) ⊆ G.neighborFinset y := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact (G.mem_neighborFinset y x).mpr (G.adj_symm hx.2)
    have hcard : (S.filter (fun x ↦ G.Adj x y)).card ≤ D :=
      (Finset.card_le_card hsub_n).trans
        ((G.card_neighborFinset_eq_degree (v := y)).le.trans (hdeg y))
    exact_mod_cast hcard
  have hT_le : ∑ y ∈ T, (D : ℝ) * ‖f y‖ ^ 2 ≤ (D : ℝ) * ‖f‖ ^ 2 := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)
    have hs : Summable fun y : V ↦ ‖f y‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using f.2.summable hp2_toReal_pos
    have hle := hs.sum_le_tsum T fun _ _ ↦ sq_nonneg _
    rwa [← lp_norm_sq_eq_tsum f] at hle
  exact (Finset.sum_le_sum hterm).trans hT_le

theorem memℓp_graphLaplacian (G : SimpleGraph V) [G.LocallyFinite]
    {D : ℕ} (hdeg : ∀ x : V, G.degree x ≤ D) (f : lp (fun _ : V ↦ ℂ) 2) :
    Memℓp (graphLaplacianFun G f) 2 ∧
      ∑' x : V, ‖graphLaplacianFun G f x‖ ^ 2 ≤ (2 * (D : ℝ) * ‖f‖) ^ 2 := by
  have hs_f : Summable fun x : V ↦ ‖f x‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using f.2.summable hp2_toReal_pos
  have hfin : ∀ S : Finset V,
      ∑ x ∈ S, ‖graphLaplacianFun G f x‖ ^ 2 ≤ (2 * (D : ℝ) * ‖f‖) ^ 2 := fun S ↦ by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ S) ↦ graphLaplacianFun_norm_sq_bound G hdeg f x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := sum_neighbor_norm_sq_le G hdeg f S
    have h3 : ∑ x ∈ S, ‖f x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum f]; exact hs_f.sum_le_tsum S fun _ _ ↦ sq_nonneg _
    have hbd : 2 * (D : ℝ) * (∑ x ∈ S, ∑ y ∈ G.neighborFinset x, ‖f y‖ ^ 2) +
          2 * (D : ℝ) ^ 2 * ∑ x ∈ S, ‖f x‖ ^ 2 ≤
        2 * (D : ℝ) * ((D : ℝ) * ‖f‖ ^ 2) + 2 * (D : ℝ) ^ 2 * ‖f‖ ^ 2 := by
      gcongr
    exact h1.trans (hbd.trans_eq (by ring))
  have hs : Summable fun x : V ↦ ‖graphLaplacianFun G f x‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  refine ⟨?_, hs.tsum_le_of_sum_le hfin⟩
  rw [memℓp_gen_iff hp2_toReal_pos]
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hs

/-- The bounded discrete Laplacian `Δ_disc : ℓ²(V, ℂ) →L[ℂ] ℓ²(V, ℂ)` on a locally finite graph
of uniformly bounded degree. -/
@[expose]
def graphLaplacianCLM (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) :
    lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  let D := Classical.choose hdeg
  let hD : ∀ x : V, G.degree x ≤ D := Classical.choose_spec hdeg
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨graphLaplacianFun G f, (memℓp_graphLaplacian G hD f).1⟩
      map_add' := fun f g ↦ by ext x; exact graphLaplacianFun_add G f g x
      map_smul' := fun c f ↦ by ext x; exact graphLaplacianFun_smul G c f x }
    (2 * (D : ℝ))
    fun f ↦ lp_le_of_sq_tsum (by positivity) (memℓp_graphLaplacian G hD f).2

@[simp]
theorem graphLaplacianCLM_apply (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) (f : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    graphLaplacianCLM G hdeg f x = graphLaplacianFun G f x := rfl

private lemma inner_single_graphLaplacianCLM (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) [DecidableEq V] (x y : V) :
    ⟪graphLaplacianCLM G hdeg (lp.single 2 x (1 : ℂ)), lp.single 2 y (1 : ℂ)⟫_ℂ =
      ⟪lp.single 2 x (1 : ℂ), graphLaplacianCLM G hdeg (lp.single 2 y (1 : ℂ))⟫_ℂ := by
  classical
  rw [lp.inner_single_right, lp.inner_single_left, graphLaplacianCLM_apply,
    graphLaplacianCLM_apply, graphLaplacianFun_apply, graphLaplacianFun_apply,
    RCLike.inner_apply, RCLike.inner_apply]
  have hL : (∑ z ∈ G.neighborFinset y,
      ((lp.single 2 x (1 : ℂ) : V → ℂ) z - (lp.single 2 x (1 : ℂ) : V → ℂ) y)) =
      (if G.Adj y x then (1 : ℂ) else 0) - if x = y then (G.degree y : ℂ) else 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    congr 1
    · have h1 : ∀ z : V, (lp.single (E := fun _ : V ↦ ℂ) 2 x (1 : ℂ)) z =
          if z = x then (1 : ℂ) else 0 := fun z ↦ by
        rw [lp.coeFn_single, Pi.single_apply]
      simp_rw [h1, Finset.sum_ite_eq']
      by_cases hyx : G.Adj y x <;> simp [hyx]
    · by_cases hxy : x = y
      · subst hxy; simp
      · simp [Ne.symm hxy, hxy]
  have hR : (∑ z ∈ G.neighborFinset x,
      ((lp.single 2 y (1 : ℂ) : V → ℂ) z - (lp.single 2 y (1 : ℂ) : V → ℂ) x)) =
      (if G.Adj x y then (1 : ℂ) else 0) - if y = x then (G.degree x : ℂ) else 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    congr 1
    · have h1 : ∀ z : V, (lp.single (E := fun _ : V ↦ ℂ) 2 y (1 : ℂ)) z =
          if z = y then (1 : ℂ) else 0 := fun z ↦ by
        rw [lp.coeFn_single, Pi.single_apply]
      simp_rw [h1, Finset.sum_ite_eq']
      by_cases hxy : G.Adj x y <;> simp [hxy]
    · by_cases hyx : y = x
      · subst hyx; simp
      · simp [Ne.symm hyx, hyx]
  rw [hL, hR]
  by_cases hxy : G.Adj x y
  · have hne : x ≠ y := G.ne_of_adj hxy
    simp [hxy, G.adj_symm hxy, hne, hne.symm]
  · by_cases heq : x = y
    · subst heq; simp
    · simp [hxy, mt G.adj_symm hxy, heq, Ne.symm heq]

private lemma isSelfAdjoint_of_inner_single_eq
    (T : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2)
    (hs : ∀ [DecidableEq V] (x y : V),
      ⟪T (lp.single 2 x (1 : ℂ)), lp.single 2 y (1 : ℂ)⟫_ℂ =
        ⟪lp.single 2 x (1 : ℂ), T (lp.single 2 y (1 : ℂ))⟫_ℂ) :
    IsSelfAdjoint T := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hasSum_single : ∀ f : lp (fun _ : V ↦ ℂ) 2,
      HasSum (fun x : V ↦ f x • lp.single (E := fun _ : V ↦ ℂ) 2 x (1 : ℂ)) f := by
    intro f
    have h0 : HasSum (fun x : V ↦ lp.single (E := fun _ : V ↦ ℂ) 2 x (f x)) f :=
      lp.hasSum_single ENNReal.ofNat_ne_top f
    refine h0.congr_fun fun x ↦ ?_
    have hs1 := lp.single_smul (E := fun _ : V ↦ ℂ) (p := 2) x (f x) (1 : ℂ)
    rw [smul_eq_mul, mul_one] at hs1
    exact hs1.symm
  have hasSum_inner_left : ∀ (z f : lp (fun _ : V ↦ ℂ) 2)
      (L : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2),
      HasSum (fun x : V ↦ ⟪L (f x • lp.single (E := fun _ : V ↦ ℂ) 2 x (1 : ℂ)), z⟫_ℂ)
        ⟪L f, z⟫_ℂ := by
    intro z f L
    have hstar : ∀ w : lp (fun _ : V ↦ ℂ) 2, star ((innerSL ℂ z) w) = ⟪w, z⟫_ℂ := fun w ↦ by
      rw [innerSL_apply_apply, ← starRingEnd_apply, inner_conj_symm]
    have ht := (((hasSum_single f).mapL L).mapL (innerSL ℂ z)).star
    rw [hstar (L f)] at ht
    exact ht.congr_fun fun x ↦ (hstar (L _)).symm
  have hasSum_inner_right : ∀ (z g : lp (fun _ : V ↦ ℂ) 2)
      (L : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2),
      HasSum (fun y : V ↦ ⟪z, L (g y • lp.single (E := fun _ : V ↦ ℂ) 2 y (1 : ℂ))⟫_ℂ)
        ⟪z, L g⟫_ℂ := by
    intro z g L
    have ht := ((hasSum_single g).mapL L).mapL (innerSL ℂ z)
    rw [innerSL_apply_apply] at ht
    exact ht.congr_fun fun y ↦ (innerSL_apply_apply ℂ z (L _)).symm
  have h1 : ∀ (y : V) (f : lp (fun _ : V ↦ ℂ) 2),
      ⟪T f, lp.single 2 y (1 : ℂ)⟫_ℂ = ⟪f, T (lp.single 2 y (1 : ℂ))⟫_ℂ := by
    intro y f
    have hL := hasSum_inner_left (lp.single 2 y (1 : ℂ)) f T
    have hR := hasSum_inner_left (T (lp.single 2 y (1 : ℂ))) f (ContinuousLinearMap.id ℂ _)
    simp only [ContinuousLinearMap.id_apply] at hR
    have hL' : HasSum (fun x : V ↦ ⟪f x • lp.single 2 x (1 : ℂ), T (lp.single 2 y (1 : ℂ))⟫_ℂ)
        ⟪T f, lp.single 2 y (1 : ℂ)⟫_ℂ := by
      refine hL.congr_fun fun x ↦ ?_
      rw [T.map_smul, inner_smul_left, inner_smul_left, hs x y]
    exact hL'.unique hR
  intro f g
  have hL := hasSum_inner_right (T f) g (ContinuousLinearMap.id ℂ _)
  simp only [ContinuousLinearMap.id_apply] at hL
  have hR := hasSum_inner_right f g T
  have hL' : HasSum (fun y : V ↦ ⟪f, T (g y • lp.single 2 y (1 : ℂ))⟫_ℂ) ⟪T f, g⟫_ℂ := by
    refine hL.congr_fun fun y ↦ ?_
    rw [T.map_smul, inner_smul_right, inner_smul_right, h1 y f]
  exact hL'.unique hR

theorem isSelfAdjoint_graphLaplacianCLM (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) :
    IsSelfAdjoint (graphLaplacianCLM G hdeg) :=
  isSelfAdjoint_of_inner_single_eq (graphLaplacianCLM G hdeg)
    (inner_single_graphLaplacianCLM G hdeg)

theorem memℓp_potential (V_pot : V → ℝ) {M : ℝ} (hV : ∀ x : V, |V_pot x| ≤ M)
    (f : lp (fun _ : V ↦ ℂ) 2) :
    Memℓp (fun x : V ↦ (V_pot x : ℂ) * f x) 2 := by
  refine Memℓp.mono' (f.2.const_smul (M : ℂ)) fun x ↦ ?_
  change ‖(V_pot x : ℂ) * f x‖ ≤ ‖(M : ℂ) * f x‖
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (abs_nonneg _ |>.trans (hV x))]
  exact mul_le_mul_of_nonneg_right (hV x) (norm_nonneg _)

theorem potential_norm_le (V_pot : V → ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : V, |V_pot x| ≤ M)
    (f : lp (fun _ : V ↦ ℂ) 2) :
    ‖(⟨fun x ↦ (V_pot x : ℂ) * f x, memℓp_potential V_pot hM f⟩ :
      lp (fun _ : V ↦ ℂ) 2)‖ ≤ M * ‖f‖ := by
  refine lp_le_of_sq_tsum hM0 ?_
  have hs0 : Summable fun x : V ↦ ‖f x‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using f.2.summable hp2_toReal_pos
  have hs1 : Summable fun x : V ↦ ‖(V_pot x : ℂ) * f x‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_potential V_pot hM f).summable hp2_toReal_pos
  rw [mul_pow, lp_norm_sq_eq_tsum f, ← tsum_mul_left]
  refine hs1.tsum_le_tsum (fun x ↦ ?_) (hs0.mul_left (M ^ 2))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hM x) 2) (sq_nonneg _)

/-- Bounded real multiplication operator `(V f)(x) = V(x) f(x)` on `ℓ²(V, ℂ)`. -/
@[expose]
def potentialCLM (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) :
    lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  let M := max (Classical.choose hV) 0
  let hM : ∀ x : V, |V_pot x| ≤ M := fun x ↦ (Classical.choose_spec hV x).trans (le_max_left _ _)
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ (V_pot x : ℂ) * f x, memℓp_potential V_pot hM f⟩
      map_add' := fun f g ↦ by
        ext x
        change (V_pot x : ℂ) * (f x + g x) = (V_pot x : ℂ) * f x + (V_pot x : ℂ) * g x
        ring
      map_smul' := fun c f ↦ by
        ext x
        change (V_pot x : ℂ) * (c * f x) = c * ((V_pot x : ℂ) * f x)
        ring }
    M
    (potential_norm_le V_pot (le_max_right _ _) hM)

@[simp]
theorem potentialCLM_apply (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    (f : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    potentialCLM V_pot hV f x = (V_pot x : ℂ) * f x := rfl

theorem isSelfAdjoint_potentialCLM (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) :
    IsSelfAdjoint (potentialCLM V_pot hV) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  simp [RCLike.inner_apply]
  ring

/-- The discrete Schrödinger Hamiltonian `H = -Δ_disc + V` on `ℓ²(V, ℂ)`. -/
@[expose]
def schrodingerOp (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) :
    lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  -graphLaplacianCLM G hdeg + potentialCLM V_pot hV

theorem schrodingerOp_apply (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    (f : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    schrodingerOp G hdeg V_pot hV f x =
      -graphLaplacianFun G f x + (V_pot x : ℂ) * f x := rfl

theorem isSelfAdjoint_schrodingerOp (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) :
    IsSelfAdjoint (schrodingerOp G hdeg V_pot hV) :=
  (isSelfAdjoint_graphLaplacianCLM G hdeg).neg.add (isSelfAdjoint_potentialCLM V_pot hV)

theorem bounded_zero_potential : ∃ M : ℝ, ∀ _ : V, |(0 : ℝ)| ≤ M :=
  ⟨0, fun _ ↦ by simp⟩

end GraphLaplacian

/-! ### 3. Schrödinger and heat observability -/

section Observability

variable {V : Type*}

/-- Unitary Schrödinger evolution `e^{-i t H}` for `H = -Δ_disc + V` on `ℓ²(V, ℂ)`. -/
@[expose]
def schrodingerEvo (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) (t : ℝ) :
    lp (fun _ : V ↦ ℂ) 2 →L[ℝ] lp (fun _ : V ↦ ℂ) 2 :=
  StronglyContinuousGroup.ofBoundedExp (-schrodingerOp G hdeg V_pot hV) t

/-- Heat semigroup evolution `e^{-t H}` for `H = -Δ_disc + V` on `ℓ²(V, ℂ)`. -/
@[expose]
def heatEvo (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) (t : ℝ) :
    lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  NormedSpace.exp (-(t : ℂ) • schrodingerOp G hdeg V_pot hV)

theorem isUnitary_schrodingerEvo (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) :
    StronglyContinuousGroup.IsUnitary
      (StronglyContinuousGroup.ofBoundedExp (-schrodingerOp G hdeg V_pot hV)) :=
  StronglyContinuousGroup.isUnitary_ofBoundedExp (-schrodingerOp G hdeg V_pot hV)
    (isSelfAdjoint_schrodingerOp G hdeg V_pot hV).neg

/-- Exact observability of `E ⊂ V` at time `T > 0` for the Schrödinger equation `i ∂_t u = H u`. -/
@[expose]
def ObservableAtTime (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    (E : Set V) (T : ℝ) : Prop :=
  ∃ C_obs : ℝ, 0 < C_obs ∧ ∀ u₀ : lp (fun _ : V ↦ ℂ) 2,
    ‖u₀‖ ^ 2 ≤ C_obs * ∫ t in (0 : ℝ)..T, ‖obsProj E (schrodingerEvo G hdeg V_pot hV t u₀)‖ ^ 2

theorem observableAtTime_iff (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    (E : Set V) (T : ℝ) :
    ObservableAtTime G hdeg V_pot hV E T ↔
      ∃ c_T : ℝ, 0 < c_T ∧ ∀ u₀ : lp (fun _ : V ↦ ℂ) 2,
        c_T * ‖u₀‖ ^ 2 ≤
          ∫ t in (0 : ℝ)..T, ‖obsProj E (schrodingerEvo G hdeg V_pot hV t u₀)‖ ^ 2 := by
  constructor
  · rintro ⟨C_obs, hC, h⟩
    refine ⟨C_obs⁻¹, inv_pos.mpr hC, fun u₀ ↦ ?_⟩
    have hu := h u₀
    rwa [inv_mul_le_iff₀ hC]
  · rintro ⟨c_T, hc, h⟩
    refine ⟨c_T⁻¹, inv_pos.mpr hc, fun u₀ ↦ ?_⟩
    have hu := h u₀
    rwa [le_inv_mul_iff₀ hc]

/-- `E ⊂ V` is observable at some time `T > 0` for `i ∂_t u = H u`. -/
@[expose]
def ObservableAtSomeTime (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    (E : Set V) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ObservableAtTime G hdeg V_pot hV E T

/-- `E ⊂ V` is observable at any time `T > 0` for `i ∂_t u = H u`. -/
@[expose]
def ObservableAtAnyTime (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    (E : Set V) : Prop :=
  ∀ T : ℝ, 0 < T → ObservableAtTime G hdeg V_pot hV E T

theorem observableAtAnyTime_imp_someTime (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    {E : Set V} (h : ObservableAtAnyTime G hdeg V_pot hV E) :
    ObservableAtSomeTime G hdeg V_pot hV E :=
  ⟨1, zero_lt_one, h 1 zero_lt_one⟩

/-- Exact heat observability of `E ⊂ V` at time `T > 0` for `∂_t u = -H u`. -/
@[expose]
def HeatObservableAtTime (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    (E : Set V) (T : ℝ) : Prop :=
  ∃ C_T : ℝ, 0 < C_T ∧ ∀ u₀ : lp (fun _ : V ↦ ℂ) 2,
    ‖u₀‖ ^ 2 ≤ C_T * ∫ t in (0 : ℝ)..T, ‖obsProj E (heatEvo G hdeg V_pot hV t u₀)‖ ^ 2

theorem heatObservableAtTime_iff (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    (E : Set V) (T : ℝ) :
    HeatObservableAtTime G hdeg V_pot hV E T ↔
      ∃ c_T : ℝ, 0 < c_T ∧ ∀ u₀ : lp (fun _ : V ↦ ℂ) 2,
        c_T * ‖u₀‖ ^ 2 ≤
          ∫ t in (0 : ℝ)..T, ‖obsProj E (heatEvo G hdeg V_pot hV t u₀)‖ ^ 2 := by
  constructor
  · rintro ⟨C_T, hC, h⟩
    refine ⟨C_T⁻¹, inv_pos.mpr hC, fun u₀ ↦ ?_⟩
    have hu := h u₀
    rwa [inv_mul_le_iff₀ hC]
  · rintro ⟨c_T, hc, h⟩
    refine ⟨c_T⁻¹, inv_pos.mpr hc, fun u₀ ↦ ?_⟩
    have hu := h u₀
    rwa [le_inv_mul_iff₀ hc]

/-- `E ⊂ V` is heat observable at some time `T > 0`. -/
@[expose]
def HeatObservableAtSomeTime (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    (E : Set V) : Prop :=
  ∃ T : ℝ, 0 < T ∧ HeatObservableAtTime G hdeg V_pot hV E T

/-- `E ⊂ V` is heat observable at any time `T > 0`. -/
@[expose]
def HeatObservableAtAnyTime (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    (E : Set V) : Prop :=
  ∀ T : ℝ, 0 < T → HeatObservableAtTime G hdeg V_pot hV E T

/-- Abstract some-time to any-time Schrödinger observability for any bounded-degree graph. -/
theorem observableAtAnyTime_of_observableAtSomeTime (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    {E : Set V} (h : ObservableAtSomeTime G hdeg V_pot hV E) :
    ObservableAtAnyTime G hdeg V_pot hV E := by
  obtain ⟨T₀, hT₀, hobs⟩ := h
  obtain ⟨c₀, hc₀, hbd⟩ := (observableAtTime_iff G hdeg V_pot hV E T₀).mp hobs
  have hfa := SemigroupObservability.forall_obs_ofBoundedExp_of_exists
    (isSelfAdjoint_schrodingerOp G hdeg V_pot hV) (obsProj E) hT₀ hc₀ hbd
  intro T hT
  exact (observableAtTime_iff G hdeg V_pot hV E T).mpr (hfa T hT)

/-- Abstract Schrödinger observability to any-time heat observability comparison for any
bounded-degree graph. -/
theorem heatObservableAtAnyTime_of_observableAtSomeTime (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    {E : Set V} (h : ObservableAtSomeTime G hdeg V_pot hV E) :
    HeatObservableAtAnyTime G hdeg V_pot hV E := by
  obtain ⟨T₀, hT₀, hobs⟩ := h
  obtain ⟨c₀, hc₀, hbd⟩ := (observableAtTime_iff G hdeg V_pot hV E T₀).mp hobs
  have hfa := SemigroupObservability.forall_heat_obs_of_schr_obs
    (schrodingerOp G hdeg V_pot hV) (obsProj E) hT₀ hc₀ hbd
  intro T hT
  exact (heatObservableAtTime_iff G hdeg V_pot hV E T).mpr (hfa T hT)

end Observability

end Papers.arxiv_2511_10358

end
