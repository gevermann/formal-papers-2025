module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2505_04366.GeneralRecurrence
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Separation.Hausdorff

/-!
# Large-Girth Chromatic-Root Constants and Bounds

Formalization of the extremal girth chromatic-root constants $K_{\Delta, g}$ and
$K_{\Delta, \infty}$, the large-girth zero-free disk criteria for `SimpleGraph.forestPolynomial`,
the uniform Lambert-$W$ bound $K_{\Delta, \infty} \le 1 / W(e^{-1})$, and the small-degree
certificates from Ferenc Bencs and Guus Regts, *Improved bounds on the zeros of the chromatic
polynomial of graphs and claw-free graphs* (`arXiv:2505.04366v2`,
`SubmissionCTrervision.tex`), proved under standard Lean axioms.

## Main declarations

- **Extremal girth constants**: `girthRootConstant`, `girthRootConstant_def`,
  `largeGirthRootConstant`, `largeGirthRootConstant_def`, `girthRootConstant_nonneg`,
  `isLeast_girthRootConstant`, `norm_le_girthRootConstant_mul`, `girthRootConstant_anti`,
  `largeGirthRootConstant_eq_iInf`, `largeGirthRootConstant_eq_iInf_Ici_three`,
  `tendsto_girthRootConstant_atTop`, `largeGirthRootConstant_le_girthRootConstant`,
  `largeGirthRootConstant_nonneg`.
- **Large-girth zero-free disks**: `exists_girth_forestPolynomial_aeval_ne_zero_of_pow_le`,
  `exists_girth_forestPolynomial_aeval_ne_zero_of_pow_le_Ioc`,
  `largeGirthRootConstant_le_of_pow_le`, `exists_girth_forestPolynomial_aeval_ne_zero_of_exp_le`,
  `largeGirthRootConstant_le_of_exp_le`.
- **Uniform Lambert-$W$ bound and small-degree bounds**: `largeGirthRootConstant_le_inv_lambertW`,
  `inv_lambertW_exp_neg_one_bounds`, `largeGirthRootConstant_le_three_point_six`,
  `largeGirthRootConstant_three_le`, `largeGirthRootConstant_four_le`,
  `largeGirthRootConstant_five_le`, `largeGirthRootConstant_six_le`,
  `largeGirthRootConstant_twenty_le`, `largeGirthRootConstant_hundred_le`,
  `egirth_cycleGraph`, `cycleGraph_six_largeGirth_witness`.

## Source correspondence

- `SubmissionCTrervision.tex`, lines 143--144 ($K_{\Delta, g}$,
  $K_{\Delta, \infty}$): `girthRootConstant`, `largeGirthRootConstant`,
  `isLeast_girthRootConstant`, `girthRootConstant_anti`, `tendsto_girthRootConstant_atTop`.
- `\label{prop:main general large girth}` (lines 811--817):
  `exists_girth_forestPolynomial_aeval_ne_zero_of_pow_le`,
  `exists_girth_forestPolynomial_aeval_ne_zero_of_pow_le_Ioc`,
  `largeGirthRootConstant_le_of_pow_le`.
- Unlabelled proposition in Section 4.2 (lines 861--867):
  `exists_girth_forestPolynomial_aeval_ne_zero_of_exp_le`, `largeGirthRootConstant_le_of_exp_le`.
- `\label{thm:main large girth}` (lines 146--148, 884--896) & `\label{tab:main large girth}`
  (lines 152--166): `largeGirthRootConstant_le_inv_lambertW`, `inv_lambertW_exp_neg_one_bounds`,
  `largeGirthRootConstant_le_three_point_six`, `largeGirthRootConstant_three_le`--`hundred_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph Filter

universe u

/-! ### 1. Extremal Girth Chromatic-Root Constants $K_{\Delta, g}$ and $K_{\Delta, \infty}$ -/

section GirthRootConstants

/-- Extremal chromatic-root constant $K_{\Delta, g}$: the smallest real constant $K$ such that
every finite graph $G$ of maximum degree at most $\Delta$ and extended girth at least $g$ has all
complex zeros of `G.chromaticPolynomial` in the closed disk of radius $K \cdot \Delta$. -/
noncomputable def girthRootConstant (Δ g : ℕ) : ℝ :=
  sInf {K : ℝ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    G.maxDegree ≤ Δ → (g : ℕ∞) ≤ G.egirth →
      ∀ z : ℂ, Polynomial.aeval z G.chromaticPolynomial = 0 → ‖z‖ ≤ K * (Δ : ℝ)}

/-- Unfolding equation for `girthRootConstant`. -/
theorem girthRootConstant_def (Δ g : ℕ) :
    girthRootConstant Δ g =
      sInf {K : ℝ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        G.maxDegree ≤ Δ → (g : ℕ∞) ≤ G.egirth →
          ∀ z : ℂ, Polynomial.aeval z G.chromaticPolynomial = 0 → ‖z‖ ≤ K * (Δ : ℝ)} := by
  rfl

/-- Asymptotic large-girth chromatic-root constant
$K_{\Delta, \infty} = \lim_{g \to \infty} K_{\Delta, g}$. -/
noncomputable def largeGirthRootConstant (Δ : ℕ) : ℝ :=
  limUnder Filter.atTop (girthRootConstant Δ)

/-- Unfolding equation for `largeGirthRootConstant`. -/
theorem largeGirthRootConstant_def (Δ : ℕ) :
    largeGirthRootConstant Δ = limUnder Filter.atTop (girthRootConstant Δ) := by
  rfl

private def girthRootSet (Δ g : ℕ) : Set ℝ :=
  {K : ℝ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    G.maxDegree ≤ Δ → (g : ℕ∞) ≤ G.egirth →
      ∀ z : ℂ, Polynomial.aeval z G.chromaticPolynomial = 0 → ‖z‖ ≤ K * (Δ : ℝ)}

private lemma nonneg_of_mem_girthRootSet {Δ : ℕ} (hΔ : 1 ≤ Δ) {g : ℕ} {K : ℝ}
    (hK : K ∈ girthRootSet Δ g) : 0 ≤ K := by
  let _ : DecidableRel (⊥ : SimpleGraph (Fin 1)).Adj := Classical.decRel _
  have hdeg : ∀ u : Fin 1, (⊥ : SimpleGraph (Fin 1)).degree u = 0 := fun u ↦ by
    rw [← (⊥ : SimpleGraph (Fin 1)).ncard_neighborSet]; simp
  have hmax : (⊥ : SimpleGraph (Fin 1)).maxDegree ≤ Δ :=
    maxDegree_le_of_forall_degree_le _ Δ fun u ↦ (hdeg u).le.trans (Nat.zero_le _)
  have hz : Polynomial.aeval (0 : ℂ) (⊥ : SimpleGraph (Fin 1)).chromaticPolynomial = 0 := by
    rw [chromaticPolynomial_bot_natCard, Nat.card_fin, pow_one, Polynomial.aeval_X]
  have hbound := hK 1 ⊥ hmax (by simp [egirth_bot]) 0 hz
  rw [norm_zero] at hbound
  exact nonneg_of_mul_nonneg_left hbound (by exact_mod_cast hΔ)

private lemma bddBelow_girthRootSet {Δ : ℕ} (hΔ : 1 ≤ Δ) (g : ℕ) :
    BddBelow (girthRootSet Δ g) :=
  ⟨0, fun _ hK ↦ nonneg_of_mem_girthRootSet hΔ hK⟩

private lemma twelve_mem_girthRootSet {Δ : ℕ} (hΔ : 3 ≤ Δ) (g : ℕ) :
    (12 : ℝ) ∈ girthRootSet Δ g := by
  intro n G _ hmax _ z hz
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  by_cases hz0 : z = 0
  · subst hz0; rw [norm_zero]; positivity
  · by_contra hgt
    push Not at hgt
    let d : ℕ := Δ - 1
    have hd_cast : (d : ℝ) = (Δ - 1 : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hd_ge2 : (2 : ℝ) ≤ (Δ - 1 : ℝ) := by rw [← hd_cast]; exact_mod_cast (by omega : 2 ≤ d)
    have hd_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by linarith
    let f : ℝ := 1 + (1 / 2 : ℝ) / (Δ - 1 : ℝ)
    have hf1 : 1 ≤ f := le_add_of_nonneg_right (by positivity)
    have hf_pos : 0 < f := zero_lt_one.trans_le hf1
    have hq_le : (1 / 2 : ℝ) / (Δ - 1 : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hd_pos]; linarith
    have hprod : 1 - (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range d,
        (1 - (1 / 2 : ℝ) * (f ^ i - (1 / 2 : ℝ)) / ((Δ - 1 : ℝ) * f ^ d)) := by
      have hb0 := one_add_mul_le_pow (n := d) (a := -((1 / 2 : ℝ) / (Δ - 1 : ℝ))) (by linarith)
      have h1 : 1 + (d : ℝ) * -((1 / 2 : ℝ) / (Δ - 1 : ℝ)) = 1 - 1 / 2 := by
        rw [hd_cast]; field_simp; ring
      rw [h1, show 1 + -((1 / 2 : ℝ) / (Δ - 1 : ℝ)) = 1 - (1 / 2 : ℝ) / (Δ - 1 : ℝ) by ring,
        ← Finset.card_range d, ← Finset.prod_const] at hb0
      refine hb0.trans (Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) (fun i hi ↦ ?_))
      have hfi : f ^ i - 1 / 2 ≤ f ^ d := by
        have := pow_le_pow_right₀ hf1 (Nat.le_of_lt (Finset.mem_range.mp hi)); linarith
      have hdiv : (1 / 2 : ℝ) * (f ^ i - 1 / 2) / ((Δ - 1 : ℝ) * f ^ d) ≤
          (1 / 2 : ℝ) * f ^ d / ((Δ - 1 : ℝ) * f ^ d) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfi (by norm_num)) (by positivity)
      have hsimp : (1 / 2 : ℝ) * f ^ d / ((Δ - 1 : ℝ) * f ^ d) =
          (1 / 2 : ℝ) / (Δ - 1 : ℝ) := by field_simp
      linarith
    have hfd_le : f ^ d ≤ 3 := by
      have hexp1 : f ≤ Real.exp ((1 / 2 : ℝ) / (Δ - 1 : ℝ)) := by
        dsimp [f]; linarith [Real.add_one_le_exp ((1 / 2 : ℝ) / (Δ - 1 : ℝ))]
      calc f ^ d ≤ (Real.exp ((1 / 2 : ℝ) / (Δ - 1 : ℝ))) ^ d :=
            pow_le_pow_left₀ hf_pos.le hexp1 d
        _ = Real.exp ((d : ℝ) * ((1 / 2 : ℝ) / (Δ - 1 : ℝ))) := (Real.exp_nat_mul _ d).symm
        _ = Real.exp (1 / 2) := by congr 1; rw [hd_cast]; field_simp
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have hden_le : (Δ - 1 : ℝ) * f ^ d ≤ 3 * (Δ : ℝ) := by
      nlinarith [pow_nonneg hf_pos.le d]
    have hinv_le : ‖(-1 / z : ℂ)‖ ≤
        (1 / 2 : ℝ) * (1 - 1 / 2) / ((Δ - 1 : ℝ) * f ^ d) := by
      rw [norm_div, norm_neg, norm_one]
      calc 1 / ‖z‖ ≤ 1 / (12 * (Δ : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hgt.le
        _ = (1 / 4 : ℝ) / (3 * (Δ : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) / ((Δ - 1 : ℝ) * f ^ d) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
        _ = (1 / 2 : ℝ) * (1 - 1 / 2) / ((Δ - 1 : ℝ) * f ^ d) := by norm_num
    exact forestPolynomial_aeval_ne_zero_of_prod_le G (by omega)
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hprod hinv_le hmax
      ((G.aeval_chromaticPolynomial_eq_zero_iff hz0).mp hz)

private lemma girthRootSet_nonempty {Δ : ℕ} (hΔ : 3 ≤ Δ) (g : ℕ) :
    (girthRootSet Δ g).Nonempty :=
  ⟨12, twelve_mem_girthRootSet hΔ g⟩

/-- For `3 ≤ Δ`, `girthRootConstant Δ g` is nonnegative. -/
theorem girthRootConstant_nonneg {Δ : ℕ} (hΔ : 3 ≤ Δ) (g : ℕ) :
    0 ≤ girthRootConstant Δ g :=
  le_csInf (girthRootSet_nonempty hΔ g) fun _ hK ↦ nonneg_of_mem_girthRootSet (by omega) hK

/-- For `3 ≤ Δ` and any `g : ℕ`, `girthRootConstant Δ g` is the least element of its defining set
of chromatic-root radius factors. -/
theorem isLeast_girthRootConstant {Δ : ℕ} (hΔ : 3 ≤ Δ) (g : ℕ) :
    IsLeast {K : ℝ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      G.maxDegree ≤ Δ → (g : ℕ∞) ≤ G.egirth →
        ∀ z : ℂ, Polynomial.aeval z G.chromaticPolynomial = 0 → ‖z‖ ≤ K * (Δ : ℝ)}
      (girthRootConstant Δ g) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  refine ⟨fun n G hmax heg z hz ↦ ?_,
    fun K hK ↦ csInf_le (bddBelow_girthRootSet (by omega) g) hK⟩
  rw [← div_le_iff₀ hΔ_pos]
  exact le_csInf (girthRootSet_nonempty hΔ g) fun K hK ↦
    (div_le_iff₀ hΔ_pos).mpr (hK n G hmax heg z hz)

/-- Universe-polymorphic chromatic-root bound: for any finite graph `G` with `G.maxDegree ≤ Δ`
(`3 ≤ Δ`) and `(g : ℕ∞) ≤ G.egirth`, every complex root `z` of `G.chromaticPolynomial` satisfies
`‖z‖ ≤ girthRootConstant Δ g * Δ`. -/
theorem norm_le_girthRootConstant_mul {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) {g : ℕ} (hmax : G.maxDegree ≤ Δ)
    (heg : (g : ℕ∞) ≤ G.egirth) {z : ℂ} (hz : Polynomial.aeval z G.chromaticPolynomial = 0) :
    ‖z‖ ≤ girthRootConstant Δ g * (Δ : ℝ) := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ _; simp }
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hdeg_eq : ∀ u : V, G'.degree (e u) = G.degree u := fun u ↦ by
    rw [← G'.ncard_neighborSet, ← G.ncard_neighborSet]
    have himg : G'.neighborSet (e u) = e '' G.neighborSet u := by
      ext w; simp only [mem_neighborSet, Set.mem_image]
      refine ⟨fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩,
        fun ⟨y, hy, hyw⟩ ↦ hyw ▸ iso.map_adj_iff.mpr hy⟩
      change G.Adj (e.symm (e u)) (e.symm w) at hw; rwa [e.symm_apply_apply] at hw
    rw [himg, Set.ncard_image_of_injective _ e.injective]
  have hmax' : G'.maxDegree ≤ Δ := maxDegree_le_of_forall_degree_le _ Δ fun w ↦ by
    obtain ⟨u, rfl⟩ : ∃ u, e u = w := ⟨e.symm w, e.apply_symm_apply w⟩
    exact (hdeg_eq u).le.trans ((G.degree_le_maxDegree u).trans hmax)
  exact (isLeast_girthRootConstant hΔ g).1 n G' hmax' (iso.egirth_eq ▸ heg) z
    (iso.chromaticPolynomial_eq ▸ hz)

/-- Antitonicity of `girthRootConstant Δ` in the girth parameter `g` for `3 ≤ Δ`. -/
theorem girthRootConstant_anti {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    Antitone (girthRootConstant Δ) := by
  intro g₁ g₂ hle
  refine csInf_le_csInf (bddBelow_girthRootSet (by omega) g₂) (girthRootSet_nonempty hΔ g₁) ?_
  intro K hK n G _ hmax heg₂ z hz
  exact hK n G hmax ((ENat.natCast_le_natCast.mpr hle).trans heg₂) z hz

/-- Representation of `largeGirthRootConstant Δ` as `⨅ g : ℕ, girthRootConstant Δ g` for `3 ≤ Δ`. -/
theorem largeGirthRootConstant_eq_iInf {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    largeGirthRootConstant Δ = ⨅ g : ℕ, girthRootConstant Δ g :=
  (tendsto_atTop_ciInf (girthRootConstant_anti hΔ)
    ⟨0, by rintro _ ⟨g, rfl⟩; exact girthRootConstant_nonneg hΔ g⟩).limUnder_eq

/-- Convergence `girthRootConstant Δ g → largeGirthRootConstant Δ` as `g → ∞` for `3 ≤ Δ`. -/
theorem tendsto_girthRootConstant_atTop {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    Filter.Tendsto (girthRootConstant Δ) Filter.atTop (nhds (largeGirthRootConstant Δ)) := by
  rw [largeGirthRootConstant_eq_iInf hΔ]
  exact tendsto_atTop_ciInf (girthRootConstant_anti hΔ)
    ⟨0, by rintro _ ⟨g, rfl⟩; exact girthRootConstant_nonneg hΔ g⟩

/-- Representation of `largeGirthRootConstant Δ` as the infimum over girths `3 ≤ g` for `3 ≤ Δ`. -/
theorem largeGirthRootConstant_eq_iInf_Ici_three {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    largeGirthRootConstant Δ = ⨅ g : {g : ℕ // 3 ≤ g}, girthRootConstant Δ g.1 := by
  rw [largeGirthRootConstant_eq_iInf hΔ]
  have hbdd_nat : BddBelow (Set.range (girthRootConstant Δ)) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact girthRootConstant_nonneg hΔ g⟩
  have hbdd_sub : BddBelow (Set.range fun g : {g : ℕ // 3 ≤ g} ↦ girthRootConstant Δ g.1) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact girthRootConstant_nonneg hΔ g.1⟩
  exact le_antisymm (le_ciInf fun g ↦ ciInf_le hbdd_nat g.1)
    (le_ciInf fun g ↦ (ciInf_le hbdd_sub ⟨max g 3, le_max_right g 3⟩).trans
      (girthRootConstant_anti hΔ (le_max_left g 3)))

/-- For `3 ≤ Δ` and any `g : ℕ`, `largeGirthRootConstant Δ ≤ girthRootConstant Δ g`. -/
theorem largeGirthRootConstant_le_girthRootConstant {Δ : ℕ} (hΔ : 3 ≤ Δ) (g : ℕ) :
    largeGirthRootConstant Δ ≤ girthRootConstant Δ g := by
  rw [largeGirthRootConstant_eq_iInf hΔ]
  exact ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact girthRootConstant_nonneg hΔ k⟩ g

/-- Nonnegativity of `largeGirthRootConstant Δ` for `3 ≤ Δ`. -/
theorem largeGirthRootConstant_nonneg {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    0 ≤ largeGirthRootConstant Δ := by
  rw [largeGirthRootConstant_eq_iInf hΔ]
  exact le_ciInf fun g ↦ girthRootConstant_nonneg hΔ g

private lemma girthRootConstant_le_of_forestPolynomial_ne_zero {Δ : ℕ} (hΔ : 3 ≤ Δ) (g : ℕ)
    {K : ℝ} (hK : 0 < K)
    (hforest : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → (g : ℕ∞) ≤ G.egirth →
        ∀ w : ℂ, ‖w‖ ≤ 1 / (K * (Δ : ℝ)) → Polynomial.aeval w G.forestPolynomial ≠ 0) :
    girthRootConstant Δ g ≤ K := by
  refine (isLeast_girthRootConstant hΔ g).2 fun n G hmax heg z hz ↦ ?_
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  by_cases hz0 : z = 0
  · subst hz0; rw [norm_zero]; positivity
  · by_contra hgt
    push Not at hgt
    have hw_le : ‖(-1 / z : ℂ)‖ ≤ 1 / (K * (Δ : ℝ)) := by
      rw [norm_div, norm_neg, norm_one]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hK hΔ_pos) hgt.le
    exact hforest n G hmax heg (-1 / z) hw_le
      ((G.aeval_chromaticPolynomial_eq_zero_iff hz0).mp hz)

private lemma le_of_forall_div_one_sub {L C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → L ≤ C / (1 - ε)) : L ≤ C := by
  by_contra hlt
  push Not at hlt
  have hL_pos : 0 < L := hC.trans hlt
  let ε : ℝ := (L - C) / (2 * L)
  have hle := (le_div_iff₀ (by dsimp [ε]; rw [sub_pos, div_lt_one (by linarith)]; linarith)).mp
    (h ε (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)))
  have heq : L * (1 - ε) = (L + C) / 2 := by dsimp [ε]; field_simp; ring
  linarith

end GirthRootConstants

/-! ### 2. Large-Girth Zero-Free Disks for `SimpleGraph.forestPolynomial` -/

section LargeGirthDisks

/-- **Large-girth zero-free disk for bounded-degree graphs**: if `2 ≤ Δ`, `a ∈ (0, 1)`, and `b > 0`
satisfy `(1 - b * (1 - a) / ((Δ - 1) * (1 + b / (Δ - 1)) ^ (Δ - 1))) ^ (Δ - 1) ≥ 1 - a`, then for
every `ε ∈ (0, 1)` there exists `g ≥ 3` such that every finite graph `G` with `G.maxDegree ≤ Δ`
and `(g : ℕ∞) ≤ G.egirth` has `Polynomial.aeval z G.forestPolynomial ≠ 0` whenever
`‖z‖ ≤ (1 - ε) * ((1 - a) * b / ((Δ - 1) * (1 + b / (Δ - 1)) ^ (Δ - 1)))`. -/
theorem exists_girth_forestPolynomial_aeval_ne_zero_of_pow_le {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hpow : 1 - a ≤
      (1 - b * (1 - a) / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))) ^ (Δ - 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ g : ℕ, 3 ≤ g ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → (g : ℕ∞) ≤ G.egirth →
        ∀ z : ℂ, ‖z‖ ≤ (1 - ε) * ((1 - a) * b /
          ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))) →
          Polynomial.aeval z G.forestPolynomial ≠ 0 := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ3
  · refine ⟨3, le_rfl, fun G _ hmax _ z hz ↦ ?_⟩
    have hpow2 : b * (1 - a) / (1 + b) ≤ a := by
      have h0 := hpow; norm_num at h0; linarith
    have hz2 : ‖z‖ ≤ (1 - ε) * (b * (1 - a) / (1 + b)) :=
      hz.trans_eq (by rw [show 2 - 1 = 1 from rfl, Nat.cast_ofNat]; ring)
    have hR_lt : b * (1 - a) / (1 + b) < 1 - a := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    have hR_pos : 0 < b * (1 - a) / (1 + b) := by positivity
    exact forestPolynomial_aeval_ne_zero_of_maxDegree_le_two G hmax
      (hz2.trans_lt ((mul_lt_of_lt_one_left hR_pos (by linarith)).trans (by linarith)))
  · obtain ⟨b₀, ⟨hb₀_pos, hb₀_max⟩, harg₀⟩ := exists_Ioc_treeGenArg_eq hΔ3 hb
    have hΔ_ge3 : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ3
    have hd_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by linarith
    have hd2_pos : (0 : ℝ) < (Δ - 2 : ℝ) := by linarith
    let φ : ℝ → ℝ := fun t ↦ t / ((Δ - 1 : ℝ) * (1 + t / (Δ - 1 : ℝ)) ^ (Δ - 1))
    have hφ_eq : ∀ {t : ℝ}, 0 ≤ t → φ t = treeGenArg Δ t := fun ht ↦
      (treeGenArg_eq_div_pow hΔ ht).symm
    let x₀ : ℝ := φ b₀
    have hx₀_eq_b : x₀ = φ b := by dsimp [x₀]; rw [hφ_eq hb₀_pos.le, hφ_eq hb.le, harg₀]
    have hx₀_pos : 0 < x₀ := by dsimp [x₀, φ]; positivity
    let s : ℝ := Real.sqrt (1 - ε)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_lt_one : s < 1 := (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one
    have hs_sq : s * s = 1 - ε := Real.mul_self_sqrt (by linarith)
    have hcont : ContinuousOn φ (Set.Icc 0 b₀) :=
      ContinuousOn.div continuousOn_id (continuousOn_const.mul
        ((continuousOn_const.add (continuousOn_id.div_const _)).pow _))
        fun t ht ↦ by have := ht.1; positivity
    obtain ⟨b', hb'Icc, hb'eq⟩ := intermediate_value_Icc hb₀_pos.le hcont
      ⟨by dsimp only [φ]; rw [zero_div]; positivity, mul_le_of_le_one_right hx₀_pos.le hs_lt_one.le⟩
    change φ b' = x₀ * s at hb'eq
    have hb'_pos : 0 < b' := lt_of_le_of_ne hb'Icc.1 fun h0 ↦ by
      have hz0 : φ b' = 0 := by rw [← h0]; simp [φ]
      linarith [mul_pos hx₀_pos hs_pos]
    have hb'_lt_div : b' < (Δ - 1 : ℝ) / (Δ - 2 : ℝ) :=
      (lt_of_le_of_ne hb'Icc.2 fun heq ↦ by
        rw [heq] at hb'eq; change x₀ = x₀ * s at hb'eq; nlinarith).trans_le hb₀_max
    let r : ℝ := b' / (1 + b' / (Δ - 1 : ℝ))
    have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
    have hr_lt_one : r < 1 := by
      dsimp [r]; rw [div_lt_one (by positivity)]
      have hmul := (lt_div_iff₀ hd2_pos).mp hb'_lt_div
      have h2 := (lt_div_iff₀ hd_pos).mpr (by linarith : b' * (Δ - 1 : ℝ) < (Δ - 1 : ℝ) + b')
      linarith [show ((Δ - 1 : ℝ) + b') / (Δ - 1 : ℝ) = 1 + b' / (Δ - 1 : ℝ) by field_simp]
    let a_ε : ℝ := 1 - s * (1 - a)
    have haε_pos : 0 < a_ε := by dsimp [a_ε]; nlinarith
    have haε_lt_one : a_ε < 1 := by dsimp [a_ε]; nlinarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
      (div_pos (by dsimp [a_ε]; nlinarith : 0 < a_ε - a) (Real.exp_pos b')) hr_lt_one
    let g : ℕ := max (k + 2) 3
    have hg3 : 3 ≤ g := le_max_right _ _
    have hexp_pow : Real.exp b' * r ^ (g - 2) ≤ a_ε - a :=
      ((lt_div_iff₀' (Real.exp_pos b')).mp
        ((pow_le_pow_of_le_one hr_nonneg hr_lt_one.le (by omega : k ≤ g - 2)).trans_lt hk)).le
    have hx₀_le_one : x₀ ≤ 1 := by
      have hb₀_le_d : b₀ ≤ (Δ - 1 : ℝ) := hb₀_max.trans (div_le_self hd_pos.le (by linarith))
      have hf0 : 1 ≤ (1 + b₀ / (Δ - 1 : ℝ)) ^ (Δ - 1) :=
        one_le_pow₀ (le_add_of_nonneg_right (by positivity))
      dsimp [x₀, φ]; rw [div_le_one (by positivity)]; nlinarith
    have hprod_g : 1 - a_ε ≤ ∏ i ∈ Finset.range (Δ - 1),
        (1 - b' * (1 - a_ε + maxLargeRootedTreeGenFun Δ g i b') /
          ((Δ - 1 : ℝ) * (1 + b' / (Δ - 1 : ℝ)) ^ (Δ - 1))) := by
      have h1 : 1 - a_ε ≤ (1 - x₀ * (1 - a)) ^ (Δ - 1) :=
        (by dsimp [a_ε]; nlinarith : 1 - a_ε ≤ 1 - a).trans
          (hpow.trans_eq (by congr 2; rw [hx₀_eq_b]; dsimp [φ]; ring))
      rw [← Finset.card_range (Δ - 1), ← Finset.prod_const] at h1
      refine h1.trans (Finset.prod_le_prod₀ (fun _ _ ↦ by nlinarith) (fun i _ ↦ ?_))
      have ht_le : maxLargeRootedTreeGenFun Δ g i b' ≤ a_ε - a :=
        (maxLargeRootedTreeGenFun_le_exp_mul_pow hΔ g i hb'_pos.le).trans hexp_pow
      have hterm_eq : b' * (1 - a_ε + maxLargeRootedTreeGenFun Δ g i b') /
          ((Δ - 1 : ℝ) * (1 + b' / (Δ - 1 : ℝ)) ^ (Δ - 1)) =
          φ b' * (1 - a_ε + maxLargeRootedTreeGenFun Δ g i b') := by dsimp [φ]; ring
      rw [hterm_eq, hb'eq]
      have hmul1 : (x₀ * s) * (1 - a_ε + maxLargeRootedTreeGenFun Δ g i b') ≤
          (x₀ * s) * (1 - a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hmul2 : (x₀ * s) * (1 - a) ≤ x₀ * (1 - a) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hx₀_pos.le hs_lt_one.le) (by linarith)
      linarith
    refine ⟨g, hg3, fun G _ hmax heg z hz ↦ ?_⟩
    refine forestPolynomial_aeval_ne_zero_of_girth G hΔ hg3 haε_pos haε_lt_one hb'_pos
      hprod_g (hz.trans_eq ?_) hmax heg
    calc (1 - ε) * ((1 - a) * b / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)))
        = (s * s) * ((1 - a) * φ b) := by rw [hs_sq]; dsimp [φ]; ring
      _ = (x₀ * s) * (s * (1 - a)) := by rw [← hx₀_eq_b]; ring
      _ = φ b' * (1 - a_ε) := by rw [hb'eq]; dsimp [a_ε]; ring
      _ = b' * (1 - a_ε) / ((Δ - 1 : ℝ) * (1 + b' / (Δ - 1 : ℝ)) ^ (Δ - 1)) := by dsimp [φ]; ring

/-- Specialization of `exists_girth_forestPolynomial_aeval_ne_zero_of_pow_le` to `3 ≤ Δ` and
`b ∈ Set.Ioc 0 ((Δ - 1) / (Δ - 2))`. -/
theorem exists_girth_forestPolynomial_aeval_ne_zero_of_pow_le_Ioc {Δ : ℕ} (hΔ : 3 ≤ Δ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : b ∈ Set.Ioc 0 ((Δ - 1 : ℝ) / (Δ - 2 : ℝ)))
    (hpow : 1 - a ≤
      (1 - b * (1 - a) / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))) ^ (Δ - 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ g : ℕ, 3 ≤ g ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → (g : ℕ∞) ≤ G.egirth →
        ∀ z : ℂ, ‖z‖ ≤ (1 - ε) * ((1 - a) * b /
          ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))) →
          Polynomial.aeval z G.forestPolynomial ≠ 0 :=
  exists_girth_forestPolynomial_aeval_ne_zero_of_pow_le (by omega) ha0 ha1 hb.1 hpow hε0 hε1

/-- Explicit upper bound on `largeGirthRootConstant Δ` for `3 ≤ Δ` from any certificate pair
`(a, b)` with `a ∈ (0, 1)` and `b > 0` satisfying the `(Δ - 1)`-power inequality. -/
theorem largeGirthRootConstant_le_of_pow_le {Δ : ℕ} (hΔ : 3 ≤ Δ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hpow : 1 - a ≤
      (1 - b * (1 - a) / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))) ^ (Δ - 1)) :
    largeGirthRootConstant Δ ≤
      ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)) / ((1 - a) * b * (Δ : ℝ)) := by
  have hd_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by
    have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have h1a_pos : 0 < 1 - a := by linarith
  let C : ℝ := ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)) / ((1 - a) * b * (Δ : ℝ))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine le_of_forall_div_one_sub hC_pos fun ε hε0 hε1 ↦ ?_
  obtain ⟨g, _, hg⟩ :=
    exists_girth_forestPolynomial_aeval_ne_zero_of_pow_le.{0} (by omega) ha0 ha1 hb hpow hε0 hε1
  refine (largeGirthRootConstant_le_girthRootConstant hΔ g).trans ?_
  refine girthRootConstant_le_of_forestPolynomial_ne_zero hΔ g
    (div_pos hC_pos (by linarith)) fun n G _ hmax heg w hw ↦ hg G hmax heg w (hw.trans_eq ?_)
  have hf_ne : (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1) ≠ 0 := by positivity
  have h1ε_ne : 1 - ε ≠ 0 := by linarith
  field_simp

private lemma exp_sub_sq_lt_one_add_aux {x : ℝ} (hx_ge : -1 / 2 ≤ x) (hx_lt : x < 0) :
    Real.exp (x - x ^ 2) < 1 + x := by
  have hu_pos : 0 < x ^ 2 - x := by nlinarith
  have hquad := Real.quadratic_le_exp_of_nonneg hu_pos.le
  have hid : (1 + x) * (1 + (x ^ 2 - x) + (x ^ 2 - x) ^ 2 / 2) - 1 =
      (x ^ 2 / 2) * (1 / 8 + (x + 1 / 2) * ((x - 3 / 4) ^ 2 + 19 / 16)) := by ring
  have hfac_pos : 0 < 1 / 8 + (x + 1 / 2) * ((x - 3 / 4) ^ 2 + 19 / 16) := by
    have : 0 ≤ (x + 1 / 2) * ((x - 3 / 4) ^ 2 + 19 / 16) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hpoly : 1 < (1 + x) * (1 + (x ^ 2 - x) + (x ^ 2 - x) ^ 2 / 2) := by
    linarith [mul_pos (by nlinarith : 0 < x ^ 2 / 2) hfac_pos]
  have hmul := mul_lt_mul_of_pos_right
    (hpoly.trans_le (mul_le_mul_of_nonneg_left hquad (by linarith))) (Real.exp_pos (x - x ^ 2))
  rwa [one_mul, mul_assoc, ← Real.exp_add, show x ^ 2 - x + (x - x ^ 2) = 0 by ring,
    Real.exp_zero, mul_one] at hmul

/-- **Exponential large-girth zero-free disk criterion**: if `3 ≤ Δ`, `a ∈ (0, 1)`, and
`b ∈ (0, 1]` satisfy `exp (-b * (1 - a) * exp (-b)) ≥ 1 - a`, then for every `ε ∈ (0, 1)` there
exists `g ≥ 3` (in particular `0 < g`) such that every finite graph `G` with `G.maxDegree ≤ Δ` and
`(g : ℕ∞) ≤ G.egirth` has `Polynomial.aeval z G.forestPolynomial ≠ 0` whenever
`‖z‖ ≤ (1 - ε) * ((1 - a) * b / (Δ * exp b))`. -/
theorem exists_girth_forestPolynomial_aeval_ne_zero_of_exp_le {Δ : ℕ} (hΔ : 3 ≤ Δ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hexp : 1 - a ≤ Real.exp (-b * (1 - a) * Real.exp (-b)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ g : ℕ, 3 ≤ g ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → (g : ℕ∞) ≤ G.egirth →
        ∀ z : ℂ, ‖z‖ ≤ (1 - ε) * ((1 - a) * b / ((Δ : ℝ) * Real.exp b)) →
          Polynomial.aeval z G.forestPolynomial ≠ 0 := by
  let d : ℕ := Δ - 1
  have hd_cast : (d : ℝ) = (Δ - 1 : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hΔ_ge3 : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hd_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by linarith
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith
  let P : ℝ := (Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hpow_le_exp : (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1) ≤ Real.exp b := by
    have h1 : 1 + b / (Δ - 1 : ℝ) ≤ Real.exp (b / (Δ - 1 : ℝ)) := by
      linarith [Real.add_one_le_exp (b / (Δ - 1 : ℝ))]
    calc (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)
        ≤ (Real.exp (b / (Δ - 1 : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ = Real.exp ((d : ℝ) * (b / (Δ - 1 : ℝ))) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp b := by congr 1; rw [hd_cast]; field_simp
  have hP_lt : P < (Δ : ℝ) * Real.exp b :=
    (mul_le_mul_of_nonneg_left hpow_le_exp hd_pos.le).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos b))
  have hratio_pos : 0 < P / ((Δ : ℝ) * Real.exp b) := by positivity
  have hratio_lt_one : P / ((Δ : ℝ) * Real.exp b) < 1 := (div_lt_one (by positivity)).mpr hP_lt
  let a_Δ : ℝ := 1 - (1 - a) * (P / ((Δ : ℝ) * Real.exp b))
  have haΔ_gt_a : a < a_Δ := by dsimp [a_Δ]; nlinarith
  have haΔ_lt_one : a_Δ < 1 := by dsimp [a_Δ]; nlinarith
  let y : ℝ := b * (1 - a) / ((Δ : ℝ) * Real.exp b)
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hb1a_le1 : b * (1 - a) ≤ 1 := by nlinarith
  have hy_le_half : y ≤ 1 / 2 := by
    have hden_ge3 : 3 ≤ (Δ : ℝ) * Real.exp b := by nlinarith [Real.one_le_exp hb0.le]
    dsimp [y]; rw [div_le_iff₀ (by positivity)]; linarith
  have hexp_y : Real.exp ((-y - y ^ 2) * (Δ - 1 : ℝ)) ≤ (1 - y) ^ (Δ - 1) := by
    have hlt := exp_sub_sq_lt_one_add_aux (x := -y) (by linarith) (by linarith)
    rw [show -y - (-y) ^ 2 = -y - y ^ 2 by ring, show 1 + -y = 1 - y by ring] at hlt
    calc Real.exp ((-y - y ^ 2) * (Δ - 1 : ℝ))
        = Real.exp ((d : ℝ) * (-y - y ^ 2)) := by rw [hd_cast]; ring_nf
      _ = (Real.exp (-y - y ^ 2)) ^ d := Real.exp_nat_mul _ d
      _ ≤ (1 - y) ^ (Δ - 1) := pow_le_pow_left₀ (Real.exp_pos _).le hlt.le d
  let c : ℝ := b * (1 - a) * Real.exp (-b)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le_one : c ≤ 1 := by
    have hexp_neg_le : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [c]; nlinarith [Real.exp_pos (-b)]
  have hexp_arg_le : -c ≤ (-y - y ^ 2) * (Δ - 1 : ℝ) := by
    have hy_eq_c : y = c / (Δ : ℝ) := by dsimp [y, c]; rw [Real.exp_neg]; field_simp
    have h1 : (y + y ^ 2) * (Δ - 1 : ℝ) ≤ c := by
      rw [hy_eq_c]
      calc (c / (Δ : ℝ) + (c / (Δ : ℝ)) ^ 2) * (Δ - 1 : ℝ)
          = (c * (Δ : ℝ) + c ^ 2) * (Δ - 1 : ℝ) / (Δ : ℝ) ^ 2 := by field_simp
        _ ≤ (c * (Δ : ℝ) + c) * (Δ - 1 : ℝ) / (Δ : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by nlinarith) hd_pos.le) (by positivity)
        _ = c * (((Δ : ℝ) ^ 2 - 1) / (Δ : ℝ) ^ 2) := by ring
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) hc_pos.le
        _ = c := mul_one c
    linarith
  have hpow_aΔ : 1 - a_Δ ≤ (1 - b * (1 - a_Δ) / P) ^ (Δ - 1) := by
    rw [show b * (1 - a_Δ) / P = y by dsimp [a_Δ, y]; field_simp; ring]
    exact (by linarith : 1 - a_Δ ≤ 1 - a).trans
      ((hexp.trans_eq (by dsimp [c]; ring_nf)).trans
        ((Real.exp_le_exp.mpr hexp_arg_le).trans hexp_y))
  obtain ⟨g, hg3, hg⟩ := exists_girth_forestPolynomial_aeval_ne_zero_of_pow_le (by omega)
    (ha0.trans haΔ_gt_a) haΔ_lt_one hb0 hpow_aΔ hε0 hε1
  refine ⟨g, hg3, fun G _ hmax heg z hz ↦ hg G hmax heg z (hz.trans_eq ?_)⟩
  change (1 - ε) * ((1 - a) * b / ((Δ : ℝ) * Real.exp b)) = (1 - ε) * ((1 - a_Δ) * b / P)
  congr 1; dsimp [a_Δ]; field_simp; ring

/-- Corollary of `exists_girth_forestPolynomial_aeval_ne_zero_of_exp_le` for
`largeGirthRootConstant`: if `3 ≤ Δ`, `a ∈ (0, 1)`, and `b ∈ (0, 1]` satisfy
`1 - a ≤ exp (-b * (1 - a) * exp (-b))`, then `largeGirthRootConstant Δ ≤ exp b / ((1 - a) * b)`. -/
theorem largeGirthRootConstant_le_of_exp_le {Δ : ℕ} (hΔ : 3 ≤ Δ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hexp : 1 - a ≤ Real.exp (-b * (1 - a) * Real.exp (-b))) :
    largeGirthRootConstant Δ ≤ Real.exp b / ((1 - a) * b) := by
  let C : ℝ := Real.exp b / ((1 - a) * b)
  have h1a_pos : 0 < 1 - a := by linarith
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  refine le_of_forall_div_one_sub hC_pos fun ε hε0 hε1 ↦ ?_
  obtain ⟨g, _, hg⟩ := exists_girth_forestPolynomial_aeval_ne_zero_of_exp_le.{0} hΔ
    ha0 ha1 hb0 hb1 hexp hε0 hε1
  refine (largeGirthRootConstant_le_girthRootConstant hΔ g).trans ?_
  refine girthRootConstant_le_of_forestPolynomial_ne_zero hΔ g
    (div_pos hC_pos (by linarith)) fun n G _ hmax heg w hw ↦ hg G hmax heg w (hw.trans_eq ?_)
  have h1ε_ne : 1 - ε ≠ 0 := by linarith
  field_simp

end LargeGirthDisks

/-! ### 3. Uniform Lambert-$W$ Bound and Numerical Enclosure -/

section LambertWBound

/-- **Uniform large-girth chromatic-root bound**: for every integer `3 ≤ Δ`,
$K_{\Delta, \infty} \le 1 / W(e^{-1})$, where $W$ is the principal branch `Real.lambertW`. -/
theorem largeGirthRootConstant_le_inv_lambertW {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    largeGirthRootConstant Δ ≤ 1 / Real.lambertW (Real.exp (-1)) := by
  let w₀ : ℝ := Real.lambertW (Real.exp (-1))
  have hw₀_pos : 0 < w₀ := Real.lambertW_pos (Real.exp_pos (-1))
  have hw₀_eq : w₀ * Real.exp w₀ = Real.exp (-1) :=
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
  have he1_mul : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod_one : Real.exp w₀ * (Real.exp 1 * w₀) = 1 := by
    calc Real.exp w₀ * (Real.exp 1 * w₀)
        = Real.exp 1 * (w₀ * Real.exp w₀) := by ring
      _ = 1 := by rw [hw₀_eq, he1_mul]
  let a : ℝ := 1 - Real.exp 1 * w₀
  have ha1 : a < 1 := by dsimp [a]; linarith [mul_pos (Real.exp_pos 1) hw₀_pos]
  have ha0 : 0 < a := by
    have hexp_w₀_gt1 : 1 < Real.exp w₀ := Real.one_lt_exp_iff.mpr hw₀_pos
    have : Real.exp 1 * w₀ < 1 := by nlinarith [mul_pos (Real.exp_pos 1) hw₀_pos]
    dsimp [a]; linarith
  have hexp_cond : 1 - a ≤ Real.exp (-1 * (1 - a) * Real.exp (-1)) := by
    have harg : -1 * (1 - a) * Real.exp (-1) = -w₀ := by
      calc -1 * (1 - a) * Real.exp (-1)
          = -w₀ * (Real.exp 1 * Real.exp (-1)) := by dsimp [a]; ring
        _ = -w₀ := by rw [he1_mul, mul_one]
    rw [harg, Real.exp_neg, inv_eq_of_mul_eq_one_right hprod_one]; dsimp [a]; linarith
  refine (largeGirthRootConstant_le_of_exp_le hΔ ha0 ha1 zero_lt_one le_rfl hexp_cond).trans_eq ?_
  have he1_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hw₀_ne : w₀ ≠ 0 := hw₀_pos.ne'
  change Real.exp 1 / ((1 - a) * 1) = 1 / w₀
  dsimp [a]; field_simp; ring

/-- Tight rational enclosure `3.591 < 1 / W(e⁻¹) < 3.592` for
`1 / Real.lambertW (Real.exp (-1))`. -/
theorem inv_lambertW_exp_neg_one_bounds :
    (3591 / 1000 : ℝ) < 1 / Real.lambertW (Real.exp (-1)) ∧
      1 / Real.lambertW (Real.exp (-1)) < 3592 / 1000 := by
  let x₀ : ℝ := Real.exp (-1)
  let w₀ : ℝ := Real.lambertW x₀
  have hx₀_dom : -Real.exp (-1) ≤ x₀ := by dsimp [x₀]; linarith [Real.exp_pos (-1)]
  have hw₀_pos : 0 < w₀ := Real.lambertW_pos (Real.exp_pos (-1))
  have he_cancel : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let w₁ : ℝ := 1000 / 3592
  let w₂ : ℝ := 1000 / 3591
  have hw₁_lt : w₁ < w₀ := by
    have hexp_w₁ := Real.exp_bound' (x := w₁) (by dsimp [w₁]; norm_num)
      (by dsimp [w₁]; norm_num) (n := 5) (by decide)
    have hsum_w₁ : (∑ m ∈ Finset.range 5, w₁ ^ m / (m.factorial : ℝ)) +
        w₁ ^ 5 * (5 + 1 : ℝ) / ((5).factorial * 5 : ℝ) < 1 / (w₁ * 2.7182818286) := by
      dsimp [w₁]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    have hprod_lt1 : w₁ * Real.exp w₁ * Real.exp 1 < 1 := by
      have hw₁_pos : 0 < w₁ := by dsimp [w₁]; norm_num
      calc w₁ * Real.exp w₁ * Real.exp 1
          < w₁ * (1 / (w₁ * 2.7182818286)) * 2.7182818286 :=
            mul_lt_mul'' (mul_lt_mul_of_pos_left (hexp_w₁.trans_lt hsum_w₁) hw₁_pos)
              Real.exp_one_lt_d9 (by positivity) (Real.exp_pos 1).le
        _ = 1 := by field_simp
    have hlt_x₀ : w₁ * Real.exp w₁ < x₀ := by
      have h := mul_lt_mul_of_pos_right hprod_lt1 (Real.exp_pos (-1))
      rwa [show w₁ * Real.exp w₁ * Real.exp 1 * Real.exp (-1) =
        w₁ * Real.exp w₁ * (Real.exp (-1) * Real.exp 1) by ring, he_cancel, mul_one, one_mul] at h
    exact lt_of_le_of_ne ((Real.le_lambertW_iff hx₀_dom (by dsimp [w₁]; norm_num)).mpr hlt_x₀.le)
      fun heq ↦ hlt_x₀.ne ((Real.lambertW_eq_iff hx₀_dom (by dsimp [w₁]; norm_num)).mp heq.symm)
  have hw₂_gt : w₀ < w₂ := by
    have hexp_w₂ := Real.sum_le_exp_of_nonneg (x := w₂) (by dsimp [w₂]; norm_num) 6
    have hsum_w₂ : 1 / (w₂ * 2.7182818283) <
        ∑ m ∈ Finset.range 6, w₂ ^ m / (m.factorial : ℝ) := by
      dsimp [w₂]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    have hprod_gt1 : 1 < w₂ * Real.exp w₂ * Real.exp 1 := by
      have hw₂_pos : 0 < w₂ := by dsimp [w₂]; norm_num
      calc (1 : ℝ) = w₂ * (1 / (w₂ * 2.7182818283)) * 2.7182818283 := by field_simp
        _ < w₂ * Real.exp w₂ * Real.exp 1 :=
            mul_lt_mul'' (mul_lt_mul_of_pos_left (hsum_w₂.trans_le hexp_w₂) hw₂_pos)
              Real.exp_one_gt_d9 (by positivity) (by norm_num)
    have hgt_x₀ : x₀ < w₂ * Real.exp w₂ := by
      have h := mul_lt_mul_of_pos_right hprod_gt1 (Real.exp_pos (-1))
      rwa [one_mul, show w₂ * Real.exp w₂ * Real.exp 1 * Real.exp (-1) =
        w₂ * Real.exp w₂ * (Real.exp (-1) * Real.exp 1) by ring, he_cancel, mul_one] at h
    exact lt_of_le_of_ne ((Real.lambertW_le_iff hx₀_dom (by dsimp [w₂]; norm_num)).mpr hgt_x₀.le)
      fun heq ↦ hgt_x₀.ne' ((Real.lambertW_eq_iff hx₀_dom (by dsimp [w₂]; norm_num)).mp heq)
  exact ⟨(by dsimp [w₂]; norm_num : (3591 / 1000 : ℝ) = 1 / w₂).trans_lt
      (one_div_lt_one_div_of_lt hw₀_pos hw₂_gt),
    (one_div_lt_one_div_of_lt (by dsimp [w₁]; norm_num) hw₁_lt).trans_eq (by dsimp [w₁]; norm_num)⟩

/-- Decimal corollary: for every integer `3 ≤ Δ`, `largeGirthRootConstant Δ ≤ 3.60`. -/
theorem largeGirthRootConstant_le_three_point_six {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    largeGirthRootConstant Δ ≤ 3.60 :=
  (largeGirthRootConstant_le_inv_lambertW hΔ).trans
    (inv_lambertW_exp_neg_one_bounds.2.le.trans (by norm_num))

end LambertWBound

/-! ### 4. Small-Degree Certificates and Non-Vacuity Witness -/

section SmallDegreeBounds

/-- Certificate `a = 0.314`, `b = 2` for `Δ = 3`: `largeGirthRootConstant 3 ≤ 1.944`. -/
theorem largeGirthRootConstant_three_le : largeGirthRootConstant 3 ≤ 1944 / 1000 :=
  (largeGirthRootConstant_le_of_pow_le (Δ := 3) le_rfl (a := 314 / 1000) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

/-- Certificate `a = 0.286`, `b = 3 / 2` for `Δ = 4`: `largeGirthRootConstant 4 ≤ 2.364`. -/
theorem largeGirthRootConstant_four_le : largeGirthRootConstant 4 ≤ 2364 / 1000 :=
  (largeGirthRootConstant_le_of_pow_le (Δ := 4) (by decide) (a := 286 / 1000) (b := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

/-- Certificate `a = 0.274`, `b = 4 / 3` for `Δ = 5`: `largeGirthRootConstant 5 ≤ 2.612`. -/
theorem largeGirthRootConstant_five_le : largeGirthRootConstant 5 ≤ 2612 / 1000 :=
  (largeGirthRootConstant_le_of_pow_le (Δ := 5) (by decide) (a := 274 / 1000) (b := 4 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

/-- Certificate `a = 0.267`, `b = 5 / 4` for `Δ = 6`: `largeGirthRootConstant 6 ≤ 2.776`. -/
theorem largeGirthRootConstant_six_le : largeGirthRootConstant 6 ≤ 2776 / 1000 :=
  (largeGirthRootConstant_le_of_pow_le (Δ := 6) (by decide) (a := 267 / 1000) (b := 5 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

/-- Certificate `a = 0.249`, `b = 19 / 18` for `Δ = 20`: `largeGirthRootConstant 20 ≤ 3.348`. -/
theorem largeGirthRootConstant_twenty_le : largeGirthRootConstant 20 ≤ 3348 / 1000 :=
  (largeGirthRootConstant_le_of_pow_le (Δ := 20) (by decide) (a := 249 / 1000) (b := 19 / 18)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

/-- Certificate `a = 0.245`, `b = 99 / 98` for `Δ = 100`: `largeGirthRootConstant 100 ≤ 3.547`. -/
theorem largeGirthRootConstant_hundred_le : largeGirthRootConstant 100 ≤ 3547 / 1000 := by
  have hf_bounds : (27321 / 10000 : ℝ) ≤ (1 + (99 / 98 : ℝ) / (100 - 1 : ℝ)) ^ (100 - 1) ∧
      (1 + (99 / 98 : ℝ) / (100 - 1 : ℝ)) ^ (100 - 1) ≤ 27322 / 10000 := by
    rw [show 1 + (99 / 98 : ℝ) / (100 - 1 : ℝ) = 99 / 98 by norm_num]; norm_num
  have hpow : (1 : ℝ) - 245 / 1000 ≤
      (1 - (99 / 98 : ℝ) * (1 - 245 / 1000) /
        ((100 - 1 : ℝ) * (1 + (99 / 98 : ℝ) / (100 - 1 : ℝ)) ^ (100 - 1))) ^ (100 - 1) := by
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (99 / 98) * (1 - 245 / 1000))
      (by norm_num : (0 : ℝ) < (100 - 1) * (27321 / 10000))
      (mul_le_mul_of_nonneg_left hf_bounds.1 (by norm_num : (0 : ℝ) ≤ 100 - 1))
    have hpow_lb : (1 : ℝ) - 245 / 1000 ≤
        (1 - (99 / 98 : ℝ) * (1 - 245 / 1000) /
          ((100 - 1 : ℝ) * (27321 / 10000))) ^ (100 - 1) := by norm_num
    exact hpow_lb.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  refine (largeGirthRootConstant_le_of_pow_le (Δ := 100) (by decide)
    (a := 245 / 1000) (b := 99 / 98) (by norm_num) (by norm_num) (by norm_num) hpow).trans ?_
  have hnum := mul_le_mul_of_nonneg_left hf_bounds.2 (by norm_num : (0 : ℝ) ≤ 100 - 1)
  exact (div_le_div_of_nonneg_right hnum
    (by norm_num : (0 : ℝ) ≤ (1 - 245 / 1000) * (99 / 98) * 100)).trans (by norm_num)

private lemma cycleGraph_step_eq_of_adj {m : ℕ} {x y z : Fin (m + 2)}
    (hxy : (cycleGraph (m + 2)).Adj x y) (hyz : (cycleGraph (m + 2)).Adj y z) (hxz : x ≠ z) :
    y - x = z - y := by
  rcases cycleGraph_adj.mp hxy with h1 | h1 <;> rcases cycleGraph_adj.mp hyz with h2 | h2
  · calc y - x = -(x - y) := (neg_sub x y).symm
      _ = -(y - z) := by rw [h1, h2]
      _ = z - y := neg_sub y z
  · exact False.elim (hxz (by
      calc x = y + (x - y) := (add_sub_cancel y x).symm
        _ = y + (z - y) := by rw [h1, h2]
        _ = z := add_sub_cancel y z))
  · exact False.elim (hxz (by
      calc x = y - (y - x) := (sub_sub_cancel y x).symm
        _ = y - (y - z) := by rw [h1, h2]
        _ = z := sub_sub_cancel y z))
  · exact h1.trans h2.symm

private lemma cycleGraph_walk_endpoint_of_nodup {m : ℕ} :
    ∀ {a b c : Fin (m + 2)} (hadj : (cycleGraph (m + 2)).Adj a b)
      (q : (cycleGraph (m + 2)).Walk b c),
      (Walk.cons hadj q).edges.Nodup → c = a + (q.length + 1) • (b - a) := by
  intro a b c hadj q; induction q generalizing a with
  | nil => intro _; simp only [Walk.length_nil, zero_add, one_smul, add_sub_cancel]
  | @cons u d w hbd r ih =>
    intro hnd
    rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons] at hnd
    have had_ne : a ≠ d := fun h ↦ by
      subst h; exact hnd.1 (List.mem_cons.mpr (Or.inl Sym2.eq_swap))
    have hstep := cycleGraph_step_eq_of_adj hadj hbd had_ne
    refine (ih hbd hnd.2).trans ?_
    rw [Walk.length_cons, ← hstep]
    calc u + (r.length + 1) • (u - a)
        = (a + (u - a)) + (r.length + 1) • (u - a) := by rw [add_sub_cancel]
      _ = a + (r.length + 1 + 1) • (u - a) := by rw [add_assoc, ← succ_nsmul']

private lemma fin_val_nsmul_one (m k : ℕ) :
    (k • (1 : Fin (m + 3))).val = k % (m + 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Fin.val_add, ih, Fin.val_one]
    simp [Nat.add_mod]

/-- Exact extended girth of the finite cycle graph `cycleGraph n` for `3 ≤ n`:
`(cycleGraph n).egirth = n`. -/
theorem egirth_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).egirth = n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  refine le_antisymm ?_ (le_egirth.mpr fun a w hw ↦ ?_)
  · let f : ℕ → Fin (m + 3) := fun k ↦ Fin.ofNat (m + 3) k
    have hf_val : ∀ k : ℕ, (f k).val = k % (m + 3) := fun _ ↦ rfl
    have hf_succ : ∀ k : ℕ, f (k + 1) = f k + 1 := fun k ↦ by
      ext; simp [f, Fin.add_def, Nat.add_mod]
    have hf_adj : ∀ k : ℕ, (cycleGraph ((m + 1) + 2)).Adj (f k) (f (k + 1)) := fun k ↦
      cycleGraph_adj.mpr (Or.inr (by rw [hf_succ, add_sub_cancel_left]))
    have hwalk : ∀ k ≤ m + 2, ∃ p : (cycleGraph (m + 3)).Walk (f 0) (f k),
        p.length = k ∧ p.support = (List.range (k + 1)).map f ∧
          s(f 0, f (m + 2)) ∉ p.edges := by
      intro k hk; induction k with
      | zero => exact ⟨Walk.nil, rfl, rfl, by simp⟩
      | succ k ih =>
        obtain ⟨p, hlen, hsupp, hnot⟩ := ih (by omega)
        refine ⟨p.concat (hf_adj k), by rw [Walk.length_concat, hlen], ?_, ?_⟩
        · rw [Walk.support_concat, hsupp, List.range_succ (n := k + 1),
            List.map_append, List.map_singleton]
        · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
          rintro (hm' | heq)
          · exact hnot hm'
          · rcases Sym2.eq_iff.mp heq with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · have hv0 := congrArg Fin.val h0; have hv1 := congrArg Fin.val h1
              rw [hf_val, hf_val, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv0
              rw [hf_val, hf_val, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv1
              omega
            · have hv0 := congrArg Fin.val h0; have hv1 := congrArg Fin.val h1
              rw [hf_val, hf_val, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv0
              rw [hf_val, hf_val, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv1
              omega
    obtain ⟨p, hlen, hsupp, hnot_mem⟩ := hwalk (m + 2) le_rfl
    have hp_path : p.IsPath := Walk.IsPath.mk' (by
      rw [hsupp, List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj hij
      rw [List.mem_range] at hi hj
      have hval := congrArg Fin.val hij
      rwa [hf_val, hf_val, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval)
    have hadj_close : (cycleGraph (m + 3)).Adj (f 0) (f (m + 2)) := by
      have h := hf_adj (m + 2)
      have heq : f (m + 2 + 1) = f 0 := by ext; simp [f]
      rw [heq] at h; exact h.symm
    have hc : (Walk.cons hadj_close p.reverse).IsCycle := by
      refine (Walk.cons_isCycle_iff p.reverse hadj_close).mpr ⟨hp_path.reverse, ?_⟩
      rw [Walk.edges_reverse, List.mem_reverse]
      intro hm'; exact hnot_mem (by simpa [Sym2.eq_swap] using hm')
    calc (cycleGraph (m + 3)).egirth
        ≤ (Walk.cons hadj_close p.reverse).length := hc.egirth_le_length
      _ = ((m + 3 : ℕ) : ℕ∞) := by rw [Walk.length_cons, Walk.length_reverse, hlen]
  · have hnd := hw.edges_nodup
    have hlen3 := hw.three_le_length
    cases w with
    | nil => simp at hlen3
    | @cons _ b _ hadj q =>
      have hend := cycleGraph_walk_endpoint_of_nodup (m := m + 1) hadj q hnd
      have hsmul : (q.length + 1) • (b - a) = 0 := by
        have := congrArg (fun x ↦ x - a) hend
        simpa [add_sub_cancel_left] using this.symm
      have hdvd : m + 3 ∣ q.length + 1 := by
        rcases (cycleGraph_adj (n := m + 1)).mp hadj with h1 | h1
        · have hba : b - a = -1 := by
            calc b - a = -(a - b) := (neg_sub a b).symm
              _ = -1 := by rw [h1]
          rw [hba, smul_neg, neg_eq_zero] at hsmul
          have hval := congrArg Fin.val hsmul
          rw [fin_val_nsmul_one, Fin.val_zero] at hval
          exact Nat.dvd_of_mod_eq_zero hval
        · rw [h1] at hsmul
          have hval := congrArg Fin.val hsmul
          rw [fin_val_nsmul_one, Fin.val_zero] at hval
          exact Nat.dvd_of_mod_eq_zero hval
      rw [Walk.length_cons]
      exact_mod_cast Nat.le_of_dvd (by omega) hdvd

/-- Non-vacuity witness on `cycleGraph 6` and `cycleGraph 4`:
1. `cycleGraph 6` is a finite cyclic graph with `(cycleGraph 6).maxDegree ≤ 3` and
   `(cycleGraph 6).egirth = 6`, so all hypotheses of `norm_le_girthRootConstant_mul` at
   `(Δ, g) = (3, 6)` hold jointly;
2. `cycleGraph 4` has `(cycleGraph 4).maxDegree ≤ 3`, `(cycleGraph 4).egirth = 4`, and complex
   chromatic root `(3 + I * √3) / 2` of norm `√3`, certifying the positive lower bound
   `√3 / 3 ≤ girthRootConstant 3 4`. -/
theorem cycleGraph_six_largeGirth_witness :
    (cycleGraph 6).maxDegree ≤ 3 ∧
      (cycleGraph 6).egirth = 6 ∧
      (∀ z : ℂ, Polynomial.aeval z (cycleGraph 6).chromaticPolynomial = 0 →
        ‖z‖ ≤ girthRootConstant 3 6 * 3) ∧
      Real.sqrt 3 / 3 ≤ girthRootConstant 3 4 := by
  have hmax_cycle : ∀ m : ℕ, (cycleGraph (m + 2)).maxDegree ≤ 2 := fun m ↦ by
    refine maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
    rw [← (cycleGraph (m + 2)).ncard_neighborSet, cycleGraph_neighborSet]
    exact Set.ncard_insert_le _ _ |>.trans (by simp)
  have hmax6 : (cycleGraph 6).maxDegree ≤ 3 := (hmax_cycle 4).trans (by decide)
  have heg6 : (cycleGraph 6).egirth = 6 := egirth_cycleGraph (by decide)
  have hmax4 : (cycleGraph 4).maxDegree ≤ 3 := (hmax_cycle 2).trans (by decide)
  have heg4 : (4 : ℕ∞) ≤ (cycleGraph 4).egirth := (egirth_cycleGraph (by decide)).ge
  let z₀ : ℂ := (3 + Complex.I * Real.sqrt 3) / 2
  have hbound4 := norm_le_girthRootConstant_mul (cycleGraph 4) (Δ := 3) le_rfl hmax4 heg4
    aeval_chromaticPolynomial_cycleGraph_four_complex_root
  have hnorm_z₀ : ‖z₀‖ = Real.sqrt 3 := by
    have hsq : Complex.normSq z₀ = 3 := by
      have hz_eq : z₀ = ((3 : ℝ) + (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by dsimp [z₀]; ring
      rw [hz_eq, Complex.normSq_div, Complex.normSq_add_mul_I, Complex.normSq_ofNat]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [Complex.norm_def, hsq]
  change ‖z₀‖ ≤ _ at hbound4
  rw [hnorm_z₀, Nat.cast_ofNat] at hbound4
  refine ⟨hmax6, heg6, fun z hz ↦ ?_, by linarith⟩
  simpa using norm_le_girthRootConstant_mul (cycleGraph 6) (Δ := 3) le_rfl hmax6 heg6.ge hz

end SmallDegreeBounds

end Papers.arxiv_2505_04366
