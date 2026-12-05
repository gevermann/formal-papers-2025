module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2510_15546.CanonicalTransfer
public import Papers.arxiv_2510_15546.EdgeIsospectrality
public import Papers.arxiv_2510_15546.KagomeEnergy
public import Papers.arxiv_2510_15546.LatticeRayleigh
public import Papers.arxiv_2510_15546.RewiredLattice

import PaperLib.Analysis.Fredholm.DirectSumSpectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval

/-!
# Edge-Laplacian Sharpness, Periodic Lattice Norms, and Unweighted Transfer

Formalizes Section 7 (`0712_v26.tex`) of Ennaceur and Jadlaoui (`arXiv:2510.15546`) under
standard Lean axioms: `prop:sharpness-bipartite` (`prop_sharpness_bipartite`),
`tab:lattices-combined` (`table_lattices_combined`), the rewired `ℤ²` witness
(`rewiredSquareLatticeGraph_sharpness_witness`), and the unweighted `1`-complex `cor:transfer`
theorems (`canonicalHodgeBlockFriedrichs_one_unit_norm_le`,
`canonicalHodgeBlockFriedrichs_one_unit_exact_transfer`).

## Formalization Notes
None.
-/

public section
noncomputable section

open Finset SimpleGraph
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2510_15546

/-! ### 1. Sharpness criterion `2d` and bipartiteness (`prop:sharpness-bipartite`) -/

section SharpnessBipartite

private lemma lp_two_nontrivial_of_nonempty (V : Type*) [Nonempty V] :
    Nontrivial (lp (fun _ : V ↦ ℂ) 2) := by
  obtain ⟨x₀⟩ := ‹Nonempty V›; classical
  exact ⟨⟨lp.single 2 x₀ 1, 0, fun h ↦ by simpa [lp.single_apply] using congrArg (· x₀) h⟩⟩

private lemma lp_two_norm_sq_eq_tsum {V : Type*} (u : lp (fun _ : V ↦ ℂ) 2) :
    ‖u‖ ^ 2 = ∑' x : V, ‖u x‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) u

private lemma spectrum_real_nonempty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) : (spectrum ℝ T).Nonempty :=
  let ⟨z, hz⟩ := spectrum.nonempty T
  ⟨z.re, (spectrum.algebraMap_mem_iff ℂ).mp (hT.mem_spectrum_eq_re hz ▸ hz)⟩

private lemma mem_spectrum_of_weyl_seq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (l : ℝ)
    (hseq : ∀ ε : ℝ, 0 < ε → ∃ v : H, v ≠ 0 ∧ ‖(T - (l : ℂ) • 1) v‖ < ε * ‖v‖) :
    (l : ℂ) ∈ spectrum ℂ T := by
  rw [← (spectrum.isClosed T).closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨v, hv, hb⟩ := hseq ε hε; obtain ⟨μ, hμ, _⟩ := hT.exists_real_mem_spectrum_dist_lt hv hb
  exact ⟨μ, hμ, by rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm]⟩

private lemma mem_spectrum_graphVertexLaplacian_iff_sub_mem_adjacency {V : Type*}
    (G : SimpleGraph V) (d : ℕ) (hG : IsRegularOfDeg G d) (z : ℂ) :
    z ∈ spectrum ℂ (graphVertexLaplacian G d hG) ↔
      (d : ℂ) - z ∈ spectrum ℂ (graphAdjacencyOp G d hG) := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, graphVertexLaplacian_def]
  have heq : z • (1 : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) -
      ((d : ℂ) • 1 - graphAdjacencyOp G d hG) =
      -(((d : ℂ) - z) • 1 - graphAdjacencyOp G d hG) := by
    ext u x; change z * u x - ((d : ℂ) * u x - graphAdjacencyOp G d hG u x) =
      -(((d : ℂ) - z) * u x - graphAdjacencyOp G d hG u x); ring
  exact heq ▸ not_congr (IsUnit.neg_iff _)

private lemma re_image_spectrum_eq_spectrum_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    Complex.re '' spectrum ℂ T = spectrum ℝ T :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hz, hre⟩ ↦ hre ▸ (spectrum.algebraMap_mem_iff ℂ).mp
    (hT.mem_spectrum_eq_re hz ▸ hz), fun hr ↦ ⟨_, (spectrum.algebraMap_mem_iff ℂ).mpr hr, rfl⟩⟩

/-- Norm formula `‖Δ_0‖ = d - inf spec(A_G)` on any `d`-regular graph on a nonempty vertex set. -/
theorem opNorm_graphVertexLaplacian_eq_deg_sub_inf_spectrum {V : Type*} (G : SimpleGraph V)
    [Nonempty V] (d : ℕ) (hG : IsRegularOfDeg G d) :
    ‖graphVertexLaplacian G d hG‖ =
      (d : ℝ) - sInf (Complex.re '' spectrum ℂ (graphAdjacencyOp G d hG)) := by
  have := lp_two_nontrivial_of_nonempty V
  let Δ₀ := graphVertexLaplacian G d hG; let A := graphAdjacencyOp G d hG
  have hA_sa := isSelfAdjoint_graphAdjacencyOp G d hG
  have hnorm_mem := CStarAlgebra.norm_mem_spectrum_of_nonneg Δ₀
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_graphVertexLaplacian G d hG))
  have hmap : ∀ r : ℝ, r ∈ spectrum ℝ Δ₀ ↔ (d : ℝ) - r ∈ spectrum ℝ A := fun r ↦ by
    rw [← spectrum.algebraMap_mem_iff ℂ (a := Δ₀), ← spectrum.algebraMap_mem_iff ℂ (a := A)]
    simpa [Complex.ofReal_sub] using
      mem_spectrum_graphVertexLaplacian_iff_sub_mem_adjacency G d hG r
  have hinf : (d : ℝ) - ‖Δ₀‖ ≤ sInf (spectrum ℝ A) := le_csInf (spectrum_real_nonempty hA_sa)
    fun μ hμ ↦ by linarith [(((isSelfAdjoint_graphVertexLaplacian G d
      hG).norm_le_iff_spectrum_subset_Icc (norm_nonneg Δ₀)).mp le_rfl
      ((hmap ((d : ℝ) - μ)).mpr (by simpa using hμ))).2]
  have hA_bdd : BddBelow (spectrum ℝ A) := ⟨-(d : ℝ), fun _ hr ↦
    ((hA_sa.norm_le_iff_spectrum_subset_Icc (Nat.cast_nonneg d)).mp
      (opNorm_graphAdjacencyOp_le G d hG) hr).1⟩
  have hsup := csInf_le hA_bdd ((hmap ‖Δ₀‖).mp hnorm_mem)
  rw [re_image_spectrum_eq_spectrum_real hA_sa]
  exact show ‖Δ₀‖ = (d : ℝ) - sInf (spectrum ℝ A) by linarith

/-- **Proposition `prop:sharpness-bipartite` (part 1, connectedness-free)**: on any `d`-regular
unweighted graph (`Nonempty V`), `‖\widetilde{Δ}_1‖ = ‖Δ_0‖ = d - inf spec(A_G) ≤ 2d`. -/
theorem opNorm_normHodgeBoundedOp_one_unit_eq_deg_sub_inf_spectrum {V : Type*} (G : SimpleGraph V)
    [Nonempty V] (d : ℕ) (hG : IsRegularOfDeg G d) :
    ‖normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)
        ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))
        (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ =
      ‖graphVertexLaplacian G d hG‖ ∧
    ‖graphVertexLaplacian G d hG‖ =
      (d : ℝ) - sInf (Complex.re '' spectrum ℂ (graphAdjacencyOp G d hG)) ∧
    (d : ℝ) - sInf (Complex.re '' spectrum ℂ (graphAdjacencyOp G d hG)) ≤ 2 * (d : ℝ) :=
  let h1 := opNorm_normHodgeBoundedOp_one_unit_eq_vertexLaplacian hG
  let h2 := opNorm_graphVertexLaplacian_eq_deg_sub_inf_spectrum G d hG
  ⟨h1, h2, h2 ▸ opNorm_graphVertexLaplacian_le G d hG⟩

/-- Characterization `(0 : ℂ) ∈ spec(Q_G)` via `sInf (Complex.re '' spec(Q_G)) = 0`. -/
theorem zero_mem_spectrum_signless_iff_sInf_eq_zero {V : Type*} (G : SimpleGraph V) [Nonempty V]
    (d : ℕ) (hG : IsRegularOfDeg G d) :
    (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG) ↔
      sInf (Complex.re '' spectrum ℂ (graphSignlessLaplacian G d hG)) = 0 := by
  have := lp_two_nontrivial_of_nonempty V; let Q := graphSignlessLaplacian G d hG
  have hQ_sa := isSelfAdjoint_graphSignlessLaplacian G d hG
  have hQ_nn :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_graphSignlessLaplacian G d hG)
  have hQ_spec : ∀ r ∈ spectrum ℝ Q, 0 ≤ r := fun _ hr ↦ spectrum_nonneg_of_nonneg hQ_nn hr
  rw [re_image_spectrum_eq_spectrum_real hQ_sa]
  refine ⟨fun h0 ↦ le_antisymm (csInf_le ⟨0, hQ_spec⟩ ((spectrum.algebraMap_mem_iff ℂ).mp
      (by simpa using h0))) (le_csInf (spectrum_real_nonempty hQ_sa) hQ_spec), fun hinf ↦ ?_⟩
  simpa using (spectrum.algebraMap_mem_iff ℂ (a := Q) (r := (0 : ℝ))).mpr <| hinf ▸
    ((spectrum.isClosed Q).preimage Complex.continuous_ofReal).csInf_mem
      (spectrum_real_nonempty hQ_sa) ⟨0, hQ_spec⟩

/-- Unnormalized Rayleigh characterization of `0 ∈ spec(Q_G)`. -/
theorem zero_mem_spectrum_graphSignlessLaplacian_iff_exists_energy_lt {V : Type*}
    (G : SimpleGraph V) (d : ℕ) (hG : IsRegularOfDeg G d) :
    (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG) ↔
      Nonempty V ∧ ∀ ε > 0, ∃ u : lp (fun _ : V ↦ ℂ) 2,
        u ≠ 0 ∧ graphSignlessEnergy G u < ε * ‖u‖ ^ 2 := by
  rw [zero_mem_spectrum_graphSignlessLaplacian_iff_rayleigh]
  refine and_congr_right fun _ ↦ ⟨fun h ε hε ↦ let ⟨u, h1, h2⟩ := h ε hε
      ⟨u, fun h0 ↦ by simp [h0] at h1, by simpa [h1] using h2⟩, fun h ε hε ↦ ?_⟩
  obtain ⟨u, hu_ne, hu_en⟩ := h ε hε; have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let v : lp (fun _ : V ↦ ℂ) 2 := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne']
  have hv_en : graphSignlessEnergy G v = ‖u‖⁻¹ ^ 2 * graphSignlessEnergy G u :=
    Complex.ofReal_injective <| by
      rw [Complex.ofReal_mul, Complex.ofReal_pow,
        ← inner_graphSignlessLaplacian_eq_graphSignlessEnergy G d hG,
        ← inner_graphSignlessLaplacian_eq_graphSignlessEnergy G d hG]
      simp only [v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast; ring
  exact ⟨v, hv_norm, hv_en ▸ (mul_lt_mul_of_pos_left hu_en (by positivity)).trans_eq
    (by field_simp [hpos.ne'])⟩

/-- Equivalence between `‖\widetilde{Δ}_1‖ = 2d` and `2d ∈ spec(Δ_0)`. -/
theorem opNorm_normHodgeBoundedOp_one_unit_eq_two_mul_deg_iff {V : Type*} (G : SimpleGraph V)
    [Nonempty V] (d : ℕ) (hG : IsRegularOfDeg G d) :
    ‖normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)
        ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))
        (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ =
      2 * (d : ℝ) ↔
    ((2 * d : ℝ) : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG) := by
  have := lp_two_nontrivial_of_nonempty V; let Δ₀ := graphVertexLaplacian G d hG
  rw [opNorm_normHodgeBoundedOp_one_unit_eq_vertexLaplacian hG]
  refine ⟨fun heq ↦ (spectrum.algebraMap_mem_iff ℂ (a := Δ₀) (r := 2 * (d : ℝ))).mpr (heq ▸
      CStarAlgebra.norm_mem_spectrum_of_nonneg Δ₀
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_graphVertexLaplacian G d hG))),
    fun hmem ↦ le_antisymm (opNorm_graphVertexLaplacian_le G d hG) (by
      simpa [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (d : ℝ))] using
        spectrum.norm_le_norm_of_mem hmem)⟩

/-- **Proposition `prop:sharpness-bipartite`**: TFAE of `‖\widetilde{Δ}_1‖ = 2d`,
`2d ∈ spec(Δ_0)`, `0 ∈ spec(Q_G)`, `inf spec(Q_G) = 0`, and `inf_{‖u‖=1} ⟨Q_G u, u⟩ = 0`. -/
theorem sharpness_bipartite_tfae {V : Type*} (G : SimpleGraph V) [Nonempty V] (d : ℕ)
    (hG : IsRegularOfDeg G d) :
    List.TFAE [
      ‖normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular hG)
          ((hasBoundedRawDownDeg_one_iff _).mpr
            (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))
          (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = 2 * (d : ℝ),
      ((2 * d : ℝ) : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG),
      (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG),
      sInf (Complex.re '' spectrum ℂ (graphSignlessLaplacian G d hG)) = 0,
      ∀ ε > 0, ∃ u : lp (fun _ : V ↦ ℂ) 2, ‖u‖ = 1 ∧ graphSignlessEnergy G u < ε,
      sInf { graphSignlessEnergy G u | (u : lp (fun _ : V ↦ ℂ) 2) (_ : ‖u‖ = 1) } = 0
    ] := by
  let S : Set ℝ := { graphSignlessEnergy G u | (u : lp (fun _ : V ↦ ℂ) 2) (_ : ‖u‖ = 1) }
  have hS_nn : ∀ r ∈ S, 0 ≤ r := fun _ ⟨u, _, h⟩ ↦ h ▸ graphSignlessEnergy_def G u ▸
    tsum_nonneg fun _ ↦ div_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) zero_le_two
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty V›; classical
    exact ⟨_, lp.single 2 x₀ 1, by rw [lp.norm_single (by norm_num), norm_one], rfl⟩
  tfae_have 1 ↔ 2 := opNorm_normHodgeBoundedOp_one_unit_eq_two_mul_deg_iff G d hG
  tfae_have 2 ↔ 3 := two_mul_deg_mem_spectrum_vertex_iff_zero_mem_signless G d hG
  tfae_have 3 ↔ 4 := zero_mem_spectrum_signless_iff_sInf_eq_zero G d hG
  tfae_have 3 ↔ 5 :=
    (zero_mem_spectrum_graphSignlessLaplacian_iff_rayleigh G d hG).trans (and_iff_right ‹_›)
  tfae_have 5 ↔ 6 := ⟨fun h ↦ le_antisymm (le_of_forall_pos_le_add fun ε hε ↦
      let ⟨u, hu, _⟩ := h ε hε; (csInf_le ⟨0, hS_nn⟩ ⟨u, hu, rfl⟩).trans (by linarith))
      (le_csInf hS_ne hS_nn), fun hinf ε hε ↦
      let ⟨_, ⟨u, hu, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne (hinf ▸ hε); ⟨u, hu, hr⟩⟩
  tfae_finish

/-- **Proposition `prop:sharpness-bipartite`**: `0 ∈ spec(Q_G)` implies `d ∈ spec(A_G)`,
`sup spec(A_G) = d`, and `IsGraphAmenable G`. -/
theorem deg_mem_spectrum_adjacency_and_amenable_of_zero_mem_signless {V : Type*}
    (G : SimpleGraph V) (d : ℕ) (hG : IsRegularOfDeg G d)
    (hQ : (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG)) :
    (d : ℂ) ∈ spectrum ℂ (graphAdjacencyOp G d hG) ∧
      sSup (Complex.re '' spectrum ℂ (graphAdjacencyOp G d hG)) = (d : ℝ) ∧
      IsGraphAmenable G := by
  have h0Δ := zero_mem_spectrum_vertex_of_signless G d hG hQ
  have hdA := (zero_mem_spectrum_graphVertexLaplacian_iff_deg_mem_adjacency G d hG).mp h0Δ
  have hA_sa := isSelfAdjoint_graphAdjacencyOp G d hG
  have hdR : (d : ℝ) ∈ spectrum ℝ (graphAdjacencyOp G d hG) :=
    (spectrum.algebraMap_mem_iff ℂ).mp (by simpa using hdA)
  have hle : ∀ r ∈ spectrum ℝ (graphAdjacencyOp G d hG), r ≤ (d : ℝ) := fun r hr ↦
    ((hA_sa.norm_le_iff_spectrum_subset_Icc (Nat.cast_nonneg d)).mp
      (opNorm_graphAdjacencyOp_le G d hG) hr).2
  exact ⟨hdA, (re_image_spectrum_eq_spectrum_real hA_sa).symm ▸
      le_antisymm (csSup_le ⟨(d : ℝ), hdR⟩ hle) (le_csSup ⟨(d : ℝ), hle⟩ hdR),
    (isGraphAmenable_iff_zero_mem_spectrum_vertexLaplacian G d hG).mpr h0Δ⟩

private noncomputable def bipartiteCutoffVec {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (c : G.Coloring (Fin 2)) (Ω : Finset V) : lp (fun _ : V ↦ ℂ) 2 :=
  ⟨fun x ↦ if x ∈ Ω then (-1 : ℂ) ^ (c x : ℕ) else 0, by
    change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_of_ne_finset_zero (s := Ω) fun x hx ↦ by simp [hx]⟩

private lemma norm_sq_graphVertexLaplacian_sub_two_mul_deg_bipartiteCutoffVec_le {V : Type*}
    [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (hG : IsRegularOfDeg G d)
    (c : G.Coloring (Fin 2)) (Ω : Finset V) :
    ‖(graphVertexLaplacian G d hG -
        ((2 * d : ℝ) : ℂ) • (1 : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2))
      (bipartiteCutoffVec G c Ω)‖ ^ 2 ≤
      4 * (d : ℝ) ^ 2 * (1 + (d : ℝ)) * ((innerVertexBoundaryFinset G Ω).card : ℝ) := by
  let f := bipartiteCutoffVec G c Ω; let nb : V → Finset V := fun x ↦ (hG x).choose
  have hnb_mem : ∀ x y, y ∈ nb x ↔ G.Adj x y := fun x y ↦ (hG x).choose_spec.1 y
  have hnb_card : ∀ x, (nb x).card = d := fun x ↦ (hG x).choose_spec.2
  let B := innerVertexBoundaryFinset G Ω; let NB := B ∪ B.biUnion nb
  let res := (graphVertexLaplacian G d hG - ((2 * d : ℝ) : ℂ) • 1) f
  have hres_eq : ∀ x : V, res x = -∑ y ∈ nb x, (f x + f y) := fun x ↦ by
    change graphVertexLaplacian G d hG f x - ((2 * d : ℝ) : ℂ) * f x = _
    rw [graphVertexLaplacian_apply_choose, Finset.sum_add_distrib, Finset.sum_const, hnb_card x,
      nsmul_eq_mul]; push_cast; ring
  have hres_zero : ∀ x ∉ NB, res x = 0 := fun x hxNB ↦ by
    have hxB : x ∉ B := fun h ↦ hxNB (Finset.mem_union_left _ h)
    rw [hres_eq x, Finset.sum_eq_zero fun y hy ↦ ?_, neg_zero]
    have hadj := (hnb_mem x y).mp hy
    have hyB : y ∉ B := fun hyB ↦ hxNB (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨y, hyB, (hnb_mem y x).mpr hadj.symm⟩))
    by_cases hxΩ : x ∈ Ω
    · have hyΩ : y ∈ Ω := by_contra fun h ↦
        hxB (mem_innerVertexBoundaryFinset.mpr ⟨hxΩ, y, h, hadj⟩)
      have : ((c x : ℕ) = 0 ∧ (c y : ℕ) = 1) ∨ ((c x : ℕ) = 1 ∧ (c y : ℕ) = 0) := by
        have := (c x).isLt; have := (c y).isLt; have := Fin.val_ne_of_ne (c.valid hadj); omega
      rcases this with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> simp [f, bipartiteCutoffVec, hxΩ, hyΩ, h0, h1]
    · have hyΩ : y ∉ Ω := fun h ↦ hyB (mem_innerVertexBoundaryFinset.mpr ⟨h, x, hxΩ, hadj.symm⟩)
      simp [f, bipartiteCutoffVec, hxΩ, hyΩ]
  have hf1 : ∀ z : V, ‖f z‖ ≤ 1 := fun z ↦ by
    change ‖if z ∈ Ω then (-1 : ℂ) ^ (c z : ℕ) else 0‖ ≤ 1; split_ifs <;> norm_num
  have hres_pt : ∀ x : V, ‖res x‖ ≤ 2 * (d : ℝ) := fun x ↦ by
    rw [hres_eq x, norm_neg]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun y _ ↦
      (norm_add_le _ _).trans (by linarith [hf1 x, hf1 y])).trans_eq ?_)
    rw [Finset.sum_const, hnb_card x, nsmul_eq_mul]; ring
  have hNB_card : NB.card ≤ (1 + d) * B.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _) |>.trans_eq
      (by simp_rw [hnb_card, Finset.sum_const, smul_eq_mul]; ring)
  calc ‖res‖ ^ 2 = ∑ x ∈ NB, ‖res x‖ ^ 2 := by
        rw [lp_two_norm_sq_eq_tsum, tsum_eq_sum (s := NB) fun x hx ↦ by simp [hres_zero x hx]]
    _ ≤ (NB.card : ℝ) * (2 * (d : ℝ)) ^ 2 := (Finset.sum_le_sum fun x _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hres_pt x) 2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ 4 * (d : ℝ) ^ 2 * (1 + (d : ℝ)) * ((innerVertexBoundaryFinset G Ω).card : ℝ) := by
        have hNB : (NB.card : ℝ) ≤ (1 + (d : ℝ)) * (B.card : ℝ) := by exact_mod_cast hNB_card
        nlinarith [sq_nonneg (d : ℝ)]

/-- **Proposition `prop:sharpness-bipartite` (converse)**: every bipartite amenable `d`-regular
graph satisfies `2d ∈ spec(Δ_0)`. -/
theorem two_mul_deg_mem_spectrum_vertexLaplacian_of_isBipartite_of_isGraphAmenable {V : Type*}
    (G : SimpleGraph V) (d : ℕ) (hG : IsRegularOfDeg G d) (hbip : G.IsBipartite)
    (hamen : IsGraphAmenable G) :
    ((2 * d : ℝ) : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG) := by
  classical
  obtain ⟨c⟩ := hbip
  refine mem_spectrum_of_weyl_seq (isSelfAdjoint_graphVertexLaplacian G d hG) (2 * (d : ℝ))
    fun ε hε ↦ ?_
  let K : ℝ := 4 * (d : ℝ) ^ 2 * (1 + (d : ℝ)) + 1; have hK : 0 < K := by positivity
  obtain ⟨Ω, hΩ_ne, hΩ_lt⟩ := hamen.exists_finset_lt (div_pos (sq_pos_of_pos hε) hK)
  let f := bipartiteCutoffVec G c Ω
  have hf_norm : ‖f‖ ^ 2 = (Ω.card : ℝ) := by
    rw [lp_two_norm_sq_eq_tsum,
      tsum_eq_sum (s := Ω) fun x hx ↦ by simp [f, bipartiteCutoffVec, hx],
      Finset.sum_congr rfl fun x hx ↦ (by simp [f, bipartiteCutoffVec, hx] : ‖f x‖ ^ 2 = 1),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hf_pos : 0 < ‖f‖ ^ 2 := hf_norm ▸ Nat.cast_pos.mpr hΩ_ne.card_pos
  refine ⟨f, fun h0 ↦ by simp [h0] at hf_pos,
    (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hε.le (norm_nonneg _))).mp ?_⟩
  calc ‖(graphVertexLaplacian G d hG - ((2 * d : ℝ) : ℂ) • 1) f‖ ^ 2
      ≤ K * ((innerVertexBoundaryFinset G Ω).card : ℝ) :=
        (norm_sq_graphVertexLaplacian_sub_two_mul_deg_bipartiteCutoffVec_le G d hG c Ω).trans
          (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Nat.cast_nonneg _))
    _ < K * ((ε ^ 2 / K) * (Ω.card : ℝ)) := mul_lt_mul_of_pos_left hΩ_lt hK
    _ = (ε * ‖f‖) ^ 2 := by rw [← hf_norm]; field_simp [hK.ne']

/-- Bipartite amenable `d`-regular graphs satisfy `‖\widetilde{Δ}_1‖ = 2d`. -/
theorem opNorm_normHodgeBoundedOp_one_unit_eq_two_mul_deg_of_isBipartite_of_isGraphAmenable
    {V : Type*} (G : SimpleGraph V) [Nonempty V] (d : ℕ) (hG : IsRegularOfDeg G d)
    (hbip : G.IsBipartite) (hamen : IsGraphAmenable G) :
    ‖normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)
        ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))
        (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ =
      2 * (d : ℝ) :=
  (opNorm_normHodgeBoundedOp_one_unit_eq_two_mul_deg_iff G d hG).mpr
    (two_mul_deg_mem_spectrum_vertexLaplacian_of_isBipartite_of_isGraphAmenable G d hG hbip hamen)

/-- Every finite graph on a nonempty vertex type is amenable. -/
theorem isGraphAmenable_of_finite {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    IsGraphAmenable G := by
  let _ := Fintype.ofFinite V
  refine ⟨fun _ ↦ Finset.univ, fun _ ↦ Finset.univ_nonempty, ?_⟩
  have hbdry : innerVertexBoundaryFinset G Finset.univ = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
      let ⟨_, y, hy, _⟩ := mem_innerVertexBoundaryFinset.mp hx; hy (Finset.mem_univ y)
  simp [hbdry]

private lemma adj_neg_of_signless_eq_zero {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) {u : lp (fun _ : V ↦ ℂ) 2}
    (hQu : graphSignlessLaplacian G d hG u = 0) : ∀ x y : V, G.Adj x y → u y = -u x := by
  have hen := Complex.ofReal_injective <| by
    simpa [hQu] using (inner_graphSignlessLaplacian_eq_graphSignlessEnergy G d hG u).symm
  have hnn (x : V) : 0 ≤ (∑' y : G.neighborSet x, ‖u x + u y‖ ^ 2) / 2 :=
    div_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) zero_le_two
  intro x y hxy
  have hx := le_antisymm ((graphSignlessEnergy_def G u ▸ hen) ▸
    (hG.summable_signlessEnergy u).le_tsum x fun _ _ ↦ hnn _) (hnn x)
  rw [div_eq_zero_iff, or_iff_left two_ne_zero,
    tsum_neighborSet_eq_sum (hG x).choose_spec.1 fun z ↦ ‖u x + u z‖ ^ 2,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hx
  exact eq_neg_of_add_eq_zero_right <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    hx y ((hG x).choose_spec.1 y |>.mpr hxy)

private lemma walk_alternating_of_adj_neg {V : Type*} {G : SimpleGraph V} {u : V → ℂ}
    (hneg : ∀ x y : V, G.Adj x y → u y = -u x) {x y : V} (p : G.Walk x y) :
    u y = (-1 : ℂ) ^ p.length * u x := by
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    simp only [SimpleGraph.Walk.length_cons, pow_succ]; rw [ih, hneg _ _ hadj]; ring

/-- No `2d`-eigenfunction on infinite connected graphs (`prop:sharpness-bipartite`). -/
theorem not_eigenvalue_two_mul_deg_of_infinite_connected {V : Type*} [Infinite V]
    (G : SimpleGraph V) (d : ℕ) (hG : IsRegularOfDeg G d) (hconn : G.Connected)
    (u : lp (fun _ : V ↦ ℂ) 2)
    (hu : graphVertexLaplacian G d hG u = ((2 * d : ℝ) : ℂ) • u) : u = 0 := by
  have hQu : graphSignlessLaplacian G d hG u = 0 := by
    ext x; have hx := congrArg (· x) hu
    rw [graphVertexLaplacian_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hx
    rw [graphSignlessLaplacian_apply, lp.coeFn_zero, Pi.zero_apply]; push_cast at hx ⊢
    linear_combination -hx
  have hconst : ∀ x y : V, ‖u y‖ = ‖u x‖ := fun x y ↦ let ⟨p⟩ := hconn.preconnected x y
    by rw [walk_alternating_of_adj_neg (adj_neg_of_signless_eq_zero hG hQu) p, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul]
  obtain ⟨x₀⟩ := hconn.nonempty
  have h0 := (summable_const_iff (‖u x₀‖ ^ 2)).mp <|
    ((lp.memℓp u).summable (p := (2 : ℝ≥0∞)) (by norm_num)).congr fun x ↦ by simp [hconst x₀ x]
  ext x; exact norm_eq_zero.mp ((hconst x₀ x).symm ▸ sq_eq_zero_iff.mp h0)

/-- Finite connected `0 ∈ spec(Q_G) ↔ G.IsBipartite` (`prop:sharpness-bipartite`). -/
theorem zero_mem_spectrum_graphSignlessLaplacian_iff_isBipartite_of_finite_connected {V : Type*}
    [Finite V] (G : SimpleGraph V) (d : ℕ) (hG : IsRegularOfDeg G d) (hconn : G.Connected) :
    (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG) ↔ G.IsBipartite := by
  have := hconn.nonempty
  refine ⟨fun hQ ↦ ?_, fun hbip ↦ (two_mul_deg_mem_spectrum_vertex_iff_zero_mem_signless G d hG).mp
    (two_mul_deg_mem_spectrum_vertexLaplacian_of_isBipartite_of_isGraphAmenable G d hG hbip
      (isGraphAmenable_of_finite G))⟩
  let _ := Fintype.ofFinite V; let H : Type _ := lp (fun _ : V ↦ ℂ) 2
  let Q : H →L[ℂ] H := graphSignlessLaplacian G d hG
  let e : (V → ℂ) ≃ₗ[ℂ] H := ⟨⟨⟨fun f ↦ ⟨f, (memℓp_zero (Set.toFinite _)).of_exponent_ge
    zero_le_two⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun u x ↦ u x, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have : FiniteDimensional ℂ H := e.finiteDimensional
  have hnunit : ¬ IsUnit Q := by rwa [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at hQ
  obtain ⟨u, hu_ne, hQu⟩ : ∃ u : H, u ≠ 0 ∧ Q u = 0 := by
    by_contra hall
    have hinj : Function.Injective Q :=
      (injective_iff_map_eq_zero Q).mpr fun u hu ↦ by_contra fun h0 ↦ hall ⟨u, h0, hu⟩
    let eqv := LinearEquiv.ofBijective Q.toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact hnunit (isUnit_iff_exists.mpr ⟨⟨eqv.symm, eqv.symm.continuous_of_finiteDimensional⟩,
      ContinuousLinearMap.ext eqv.apply_symm_apply, ContinuousLinearMap.ext eqv.symm_apply_apply⟩)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, u x₀ ≠ 0 := not_forall.mp fun h ↦ hu_ne (by ext x; exact h x)
  have hneg := adj_neg_of_signless_eq_zero hG hQu
  have hdich : ∀ x : V, u x = u x₀ ∨ u x = -u x₀ := fun x ↦ by
    obtain ⟨p⟩ := hconn.preconnected x₀ x; rw [walk_alternating_of_adj_neg hneg p]
    rcases neg_one_pow_eq_or ℂ p.length with h1 | h1 <;> simp [h1]
  have hne_neg : u x₀ ≠ -u x₀ := fun heq ↦ hx₀ ((mul_eq_zero.mp
    (by linear_combination heq : (2 : ℂ) * u x₀ = 0)).resolve_left (by norm_num))
  refine ⟨Coloring.mk (fun x ↦ if u x = u x₀ then 0 else 1) fun {x y} hadj ↦ ?_⟩
  rcases hdich x with hx | hx <;> rcases hdich y with hy | hy <;>
    have hxy := hneg x y hadj <;> simp [hx, hy, hne_neg, hne_neg.symm] at hxy ⊢

/-- **Proposition `prop:sharpness-bipartite` (connected)**: norm identity, TFAE of `(i)–(iii)`,
amenability, bipartite-amenable converse, and infinite/finite connected cases. -/
theorem prop_sharpness_bipartite {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (hconn : G.Connected) :
    (‖normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)
        ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))
        (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ =
      ‖graphVertexLaplacian G d hG‖ ∧
    ‖graphVertexLaplacian G d hG‖ =
      (d : ℝ) - sInf (Complex.re '' spectrum ℂ (graphAdjacencyOp G d hG)) ∧
    (d : ℝ) - sInf (Complex.re '' spectrum ℂ (graphAdjacencyOp G d hG)) ≤ 2 * (d : ℝ)) ∧
    List.TFAE [
      ‖normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular hG)
          ((hasBoundedRawDownDeg_one_iff _).mpr
            (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))
          (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = 2 * (d : ℝ),
      ((2 * d : ℝ) : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG),
      (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG)
    ] ∧
    ((0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG) →
      (d : ℂ) ∈ spectrum ℂ (graphAdjacencyOp G d hG) ∧
      sSup (Complex.re '' spectrum ℂ (graphAdjacencyOp G d hG)) = (d : ℝ) ∧
      IsGraphAmenable G) ∧
    (G.IsBipartite → IsGraphAmenable G →
      ((2 * d : ℝ) : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG)) ∧
    (Infinite V → ∀ u : lp (fun _ : V ↦ ℂ) 2,
      graphVertexLaplacian G d hG u = ((2 * d : ℝ) : ℂ) • u → u = 0) ∧
    (Finite V → ((0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG) ↔ G.IsBipartite)) := by
  have := hconn.nonempty
  refine ⟨opNorm_normHodgeBoundedOp_one_unit_eq_deg_sub_inf_spectrum G d hG, ?_,
    deg_mem_spectrum_adjacency_and_amenable_of_zero_mem_signless G d hG,
    two_mul_deg_mem_spectrum_vertexLaplacian_of_isBipartite_of_isGraphAmenable G d hG,
    fun _ ↦ not_eigenvalue_two_mul_deg_of_infinite_connected G d hG hconn, fun _ ↦
      zero_mem_spectrum_graphSignlessLaplacian_iff_isBipartite_of_finite_connected G d hG hconn⟩
  tfae_have 1 ↔ 2 := opNorm_normHodgeBoundedOp_one_unit_eq_two_mul_deg_iff G d hG
  tfae_have 2 ↔ 3 := two_mul_deg_mem_spectrum_vertex_iff_zero_mem_signless G d hG; tfae_finish

end SharpnessBipartite

/-! ### 2. Table 1 (`tab:lattices-combined`) exact norms and rewired `ℤ²` witness -/

section LatticeNorms

/-- General upper norm bound from the `ℓ²` Dirichlet quadratic form. -/
theorem opNorm_graphVertexLaplacian_le_of_dirichletEnergy_le {V : Type*} (G : SimpleGraph V)
    (d : ℕ) (hG : IsRegularOfDeg G d) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ u : lp (fun _ : V ↦ ℂ) 2, graphDirichletEnergy G u ≤ M * ‖u‖ ^ 2) :
    ‖graphVertexLaplacian G d hG‖ ≤ M := by
  let Δ₀ := graphVertexLaplacian G d hG
  have hΔ₀_nn : 0 ≤ Δ₀ :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_graphVertexLaplacian G d hG)
  rw [CStarAlgebra.norm_le_iff_le_algebraMap Δ₀ hM, ← sub_nonneg,
    ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all M)).sub
      (isSelfAdjoint_graphVertexLaplacian G d hG), fun u ↦ ?_⟩
  have hΔu : ⟪Δ₀ u, u⟫_ℂ = (graphDirichletEnergy G u : ℂ) :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_graphVertexLaplacian G d hG) u u).trans
      (inner_graphVertexLaplacian_eq_graphDirichletEnergy G d hG u)
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_eq_complex_re,
    Algebra.algebraMap_eq_smul_one]
  change 0 ≤ (⟪M • (1 : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) u - Δ₀ u, u⟫_ℂ).re
  rw [one_apply_eq_self, inner_sub_left, ← algebraMap_smul ℂ M u, inner_smul_left,
    Complex.coe_algebraMap, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, hΔu, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re, sub_nonneg]; exact hle u

/-- General lower norm bound from Rayleigh-quotient attainment on `ℓ²(V, ℂ)`. -/
theorem le_opNorm_graphVertexLaplacian_of_rayleigh {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) {M : ℝ}
    (hgt : ∀ ε > 0, ∃ u : lp (fun _ : V ↦ ℂ) 2,
      u ≠ 0 ∧ (M - ε) * ‖u‖ ^ 2 < graphDirichletEnergy G u) :
    M ≤ ‖graphVertexLaplacian G d hG‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hu_ne, hu_lt⟩ := hgt ε hε
  have hupper : graphDirichletEnergy G u ≤ ‖graphVertexLaplacian G d hG‖ * ‖u‖ ^ 2 := by
    rw [← Complex.ofReal_re (graphDirichletEnergy G u),
      ← inner_graphVertexLaplacian_eq_graphDirichletEnergy G d hG u]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left ((graphVertexLaplacian G d hG).le_opNorm u)
        (norm_nonneg u)).trans_eq (by ring)))
  linarith [lt_of_mul_lt_mul_right (hu_lt.trans_le hupper)
    (sq_pos_of_pos (norm_pos_iff.mpr hu_ne)).le]

/-- Exact normalized edge-Laplacian norm from an `ℓ²` Dirichlet bound and Rayleigh sequence. -/
theorem opNorm_normHodgeBoundedOp_one_unit_eq_of_dirichletEnergy {V : Type*} (G : SimpleGraph V)
    (d : ℕ) (hG : IsRegularOfDeg G d) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ u : lp (fun _ : V ↦ ℂ) 2, graphDirichletEnergy G u ≤ M * ‖u‖ ^ 2)
    (hgt : ∀ ε > 0, ∃ u : lp (fun _ : V ↦ ℂ) 2,
      u ≠ 0 ∧ (M - ε) * ‖u‖ ^ 2 < graphDirichletEnergy G u) :
    ‖normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)
        ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))
        (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = M := by
  rw [opNorm_normHodgeBoundedOp_one_unit_eq_vertexLaplacian hG]
  exact le_antisymm (opNorm_graphVertexLaplacian_le_of_dirichletEnergy_le G d hG hM hle)
    (le_opNorm_graphVertexLaplacian_of_rayleigh G d hG hgt)

/-- On any `d`-regular unweighted graph (`Nonempty V`), `downDeg (unit G 1) 1 = 2 * d`. -/
theorem downDeg_one_unit_of_isRegularOfDeg {V : Type*} (G : SimpleGraph V) [Nonempty V] (d : ℕ)
    (hG : IsRegularOfDeg G d) :
    downDeg (WeightedFlagComplex.unit G 1 le_rfl) 1 = 2 * (d : ℝ) := by
  let S := WeightedFlagComplex.unit G 1 le_rfl
  have hdeg_eq : ∀ x : V, S.graph.normalizedDegree x = d :=
    normalizedDegree_unit_eq_of_isRegularOfDeg hG
  rw [downDeg_succ_eq_upDeg S le_rfl, upDeg_zero_eq_two_mul_sup_normalizedDegree S,
    show Set.range S.graph.normalizedDegree = {(d : ℝ)} by
      ext r; simp only [Set.mem_range, hdeg_eq, exists_const, Set.mem_singleton_iff, eq_comm],
    csSup_singleton]

private lemma norm_one_unit_bip {V : Type*} (G : SimpleGraph V) [Nonempty V] {d : ℕ}
    (hG : IsRegularOfDeg G d) (hb : G.IsBipartite) (ha : IsGraphAmenable G) {M : ℝ}
    (hM : 2 * (d : ℝ) = M) :
    ‖normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)
        ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))
        (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = M :=
  (opNorm_normHodgeBoundedOp_one_unit_eq_two_mul_deg_of_isBipartite_of_isGraphAmenable G d hG
    hb ha).trans hM

/-- **Table `tab:lattices-combined`**: bipartiteness, exact `‖\widetilde{Δ}_1‖` across all eight
lattices, and `< downDeg` on the three non-bipartite ones. -/
theorem table_lattices_combined :
    (squareLatticeGraph.IsBipartite ∧
      ‖normHodgeBoundedOp (WeightedFlagComplex.unit squareLatticeGraph 1 le_rfl) 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular isRegularOfDeg_squareLatticeGraph)
          ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg
            isRegularOfDeg_squareLatticeGraph))
          (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = 8) ∧
    (¬ triangularLatticeGraph.IsBipartite ∧
      ‖normHodgeBoundedOp (WeightedFlagComplex.unit triangularLatticeGraph 1 le_rfl) 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular isRegularOfDeg_triangularLatticeGraph)
          ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg
            isRegularOfDeg_triangularLatticeGraph))
          (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = 9 ∧
      (9 : ℝ) < downDeg (WeightedFlagComplex.unit triangularLatticeGraph 1 le_rfl) 1) ∧
    (cubicLatticeGraph.IsBipartite ∧
      ‖normHodgeBoundedOp (WeightedFlagComplex.unit cubicLatticeGraph 1 le_rfl) 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular isRegularOfDeg_cubicLatticeGraph)
          ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg
            isRegularOfDeg_cubicLatticeGraph))
          (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = 12) ∧
    (bccLatticeGraph.IsBipartite ∧
      ‖normHodgeBoundedOp (WeightedFlagComplex.unit bccLatticeGraph 1 le_rfl) 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular isRegularOfDeg_bccLatticeGraph)
          ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg
            isRegularOfDeg_bccLatticeGraph))
          (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = 16) ∧
    (¬ fccLatticeGraph.IsBipartite ∧
      ‖normHodgeBoundedOp (WeightedFlagComplex.unit fccLatticeGraph 1 le_rfl) 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular isRegularOfDeg_fccLatticeGraph)
          ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg
            isRegularOfDeg_fccLatticeGraph))
          (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = 16 ∧
      (16 : ℝ) < downDeg (WeightedFlagComplex.unit fccLatticeGraph 1 le_rfl) 1) ∧
    (¬ kagomeLatticeGraph.IsBipartite ∧
      ‖normHodgeBoundedOp (WeightedFlagComplex.unit kagomeLatticeGraph 1 le_rfl) 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular isRegularOfDeg_kagomeLatticeGraph)
          ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg
            isRegularOfDeg_kagomeLatticeGraph))
          (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = 6 ∧
      (6 : ℝ) < downDeg (WeightedFlagComplex.unit kagomeLatticeGraph 1 le_rfl) 1) ∧
    (diamondLatticeGraph.IsBipartite ∧
      ‖normHodgeBoundedOp (WeightedFlagComplex.unit diamondLatticeGraph 1 le_rfl) 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular isRegularOfDeg_diamondLatticeGraph)
          ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg
            isRegularOfDeg_diamondLatticeGraph))
          (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = 8) ∧
    (hypercubic4LatticeGraph.IsBipartite ∧
      ‖normHodgeBoundedOp (WeightedFlagComplex.unit hypercubic4LatticeGraph 1 le_rfl) 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular isRegularOfDeg_hypercubic4LatticeGraph)
          ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg
            isRegularOfDeg_hypercubic4LatticeGraph))
          (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = 16) := by
  refine ⟨⟨isBipartite_squareLatticeGraph, norm_one_unit_bip _ isRegularOfDeg_squareLatticeGraph
      isBipartite_squareLatticeGraph isGraphAmenable_squareLatticeGraph (by norm_num)⟩,
    ⟨not_isBipartite_triangularLatticeGraph,
      opNorm_normHodgeBoundedOp_one_unit_eq_of_dirichletEnergy _ 6
        isRegularOfDeg_triangularLatticeGraph (by norm_num)
        triangularLatticeGraph_dirichletEnergy_le fun _ hε ↦
          let ⟨u, hu, _, h⟩ := triangularLatticeGraph_dirichletEnergy_rayleigh_gt hε; ⟨u, hu, h⟩,
      by rw [downDeg_one_unit_of_isRegularOfDeg _ 6 isRegularOfDeg_triangularLatticeGraph]
         norm_num⟩,
    ⟨isBipartite_cubicLatticeGraph, norm_one_unit_bip _ isRegularOfDeg_cubicLatticeGraph
      isBipartite_cubicLatticeGraph isGraphAmenable_cubicLatticeGraph (by norm_num)⟩,
    ⟨isBipartite_bccLatticeGraph, norm_one_unit_bip _ isRegularOfDeg_bccLatticeGraph
      isBipartite_bccLatticeGraph isGraphAmenable_bccLatticeGraph (by norm_num)⟩,
    ⟨not_isBipartite_fccLatticeGraph,
      opNorm_normHodgeBoundedOp_one_unit_eq_of_dirichletEnergy _ 12
        isRegularOfDeg_fccLatticeGraph (by norm_num) fccLatticeGraph_dirichletEnergy_le fun _ hε ↦
          let ⟨u, hu, _, h⟩ := fccLatticeGraph_dirichletEnergy_rayleigh_gt hε; ⟨u, hu, h⟩,
      by rw [downDeg_one_unit_of_isRegularOfDeg _ 12 isRegularOfDeg_fccLatticeGraph]; norm_num⟩,
    ⟨not_isBipartite_kagomeLatticeGraph,
      opNorm_normHodgeBoundedOp_one_unit_eq_of_dirichletEnergy _ 4
        isRegularOfDeg_kagomeLatticeGraph (by norm_num) kagomeLatticeGraph_dirichletEnergy_le
        fun _ _ ↦ let hk := kagomeHexagonEigenfn_ne_zero_and_finite_support.1; ⟨_, hk, by
          have := sq_pos_of_pos (norm_pos_iff.mpr hk)
          rw [kagomeLatticeGraph_dirichletEnergy_hexagon]; nlinarith⟩,
      by rw [downDeg_one_unit_of_isRegularOfDeg _ 4 isRegularOfDeg_kagomeLatticeGraph]; norm_num⟩,
    ⟨isBipartite_diamondLatticeGraph, norm_one_unit_bip _ isRegularOfDeg_diamondLatticeGraph
      isBipartite_diamondLatticeGraph isGraphAmenable_diamondLatticeGraph (by norm_num)⟩,
    ⟨isBipartite_hypercubic4LatticeGraph, norm_one_unit_bip _ isRegularOfDeg_hypercubic4LatticeGraph
      isBipartite_hypercubic4LatticeGraph isGraphAmenable_hypercubic4LatticeGraph (by norm_num)⟩⟩

/-- Non-bipartite `4`-regular rewired `ℤ²` witness (`0712_v26.tex`, lines 1503–1506). -/
theorem rewiredSquareLatticeGraph_sharpness_witness :
    IsRegularOfDeg rewiredSquareLatticeGraph 4 ∧
    ¬ rewiredSquareLatticeGraph.IsBipartite ∧
    (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian rewiredSquareLatticeGraph 4
      isRegularOfDeg_rewiredSquareLatticeGraph) ∧
    IsGraphAmenable rewiredSquareLatticeGraph ∧
    ‖normHodgeBoundedOp (WeightedFlagComplex.unit rewiredSquareLatticeGraph 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular isRegularOfDeg_rewiredSquareLatticeGraph)
        ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg
          isRegularOfDeg_rewiredSquareLatticeGraph))
        (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = 8 := by
  have h0Q : (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian rewiredSquareLatticeGraph 4
      isRegularOfDeg_rewiredSquareLatticeGraph) :=
    (zero_mem_spectrum_graphSignlessLaplacian_iff_exists_energy_lt _ 4 _).mpr ⟨inferInstance,
      fun _ hε ↦ let ⟨u, hu, _, h⟩ := rewiredSquareLatticeGraph_signless_inf_zero hε; ⟨u, hu, h⟩⟩
  exact ⟨isRegularOfDeg_rewiredSquareLatticeGraph, not_bipartite_rewiredSquareLatticeGraph, h0Q,
    (deg_mem_spectrum_adjacency_and_amenable_of_zero_mem_signless _ 4 _ h0Q).2.2, by
      rw [(opNorm_normHodgeBoundedOp_one_unit_eq_two_mul_deg_iff _ 4 _).mpr
        ((two_mul_deg_mem_spectrum_vertex_iff_zero_mem_signless _ 4 _).mpr h0Q)]; norm_num⟩

end LatticeNorms

/-! ### 3. Unweighted `1`-complex specialization of `cor:transfer` -/

section CanonicalTransferUnweightedOne

/-- In the bounded-degree regime, `hodgeBlockFriedrichs` equals `weightedHodgeBoundedOp`. -/
theorem hodgeBlockFriedrichs_eq_toPMap_top_of_bounded {V : Type*} {n : ℕ}
    (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) :
    hodgeBlockFriedrichs S k hk hdeg =
      ((weightedHodgeBoundedOp S k hk hdeg hdn hup : _ →ₗ[ℂ] _).toPMap ⊤) := by
  rw [hodgeBlockFriedrichs_def, ← weightedHodgeBlockOpF_def,
    weightedHodgeBlockOpF_eq_toPMap_top S k hk hdeg hdn hup]

/-- Equivalence of operator-norm bounds for `hodgeBlockFriedrichs` and `normHodgeBoundedOp`. -/
theorem hodgeBlockFriedrichs_bound_iff_opNorm_le {V : Type*} {n : ℕ}
    (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k) {M : ℝ} (hM : 0 ≤ M) :
    (∀ f : (hodgeBlockFriedrichs S k hk hdeg).domain,
        ‖hodgeBlockFriedrichs S k hk hdeg f‖ ≤ M * ‖(f : WeightedL2Cochain S k hk)‖) ↔
      ‖normHodgeBoundedOp S k hk hdeg hdn hup‖ ≤ M := by
  have heq := hodgeBlockFriedrichs_eq_toPMap_top_of_bounded S k hk hdeg hdn hup
  set W := weightedHodgeBoundedOp S k hk hdeg hdn hup
  have happ (x : WeightedL2Cochain S k hk) (hx : x ∈ (hodgeBlockFriedrichs S k hk hdeg).domain) :
      hodgeBlockFriedrichs S k hk hdeg ⟨x, hx⟩ = W x :=
    ((LinearPMap.ext_iff.mp heq).2 (hf := hx) (hg := trivial)).trans rfl
  rw [← opNorm_weightedHodgeBoundedOp_eq S k hk hdeg hdn hup]
  refine ⟨fun h ↦ W.opNorm_le_bound hM fun x ↦ ?_, fun hle f ↦ ?_⟩
  · have hx : x ∈ (hodgeBlockFriedrichs S k hk hdeg).domain := heq ▸ trivial
    simpa only [happ x hx] using h ⟨x, hx⟩
  · simpa only [happ f.1 f.2] using
      (W.le_opNorm f.1).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Operator-norm bound transfer for `canonicalHodgeBlockFriedrichs` (`cor:transfer`). -/
theorem canonicalHodgeBlockFriedrichs_bound_iff_opNorm_le {V C : Type*} [LinearOrder C] {n : ℕ}
    (S : WeightedFlagComplex V n) (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k)
    {M : ℝ} (hM : 0 ≤ M) :
    (∀ g : (canonicalHodgeBlockFriedrichs S c k hk hdeg).domain,
        ‖canonicalHodgeBlockFriedrichs S c k hk hdeg g‖ ≤ M * ‖(g : CanonicalL2Cochain S k hk)‖) ↔
      ‖normHodgeBoundedOp S k hk hdeg hdn hup‖ ≤ M := by
  rw [canonicalHodgeBlockFriedrichs_bound_iff]
  exact hodgeBlockFriedrichs_bound_iff_opNorm_le S k hk hdeg hdn hup hM

/-- **`cor:transfer` (bounded regime)**: spectral equality with `normHodgeBoundedOp`. -/
theorem spectrum_canonicalHodgeBlockFriedrichs_eq_normHodgeBoundedOp {V C : Type*} [LinearOrder C]
    {n : ℕ} (S : WeightedFlagComplex V n) (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k)
    (hup : HasBoundedRawUpDeg S k) :
    (canonicalHodgeBlockFriedrichs S c k hk hdeg).spectrum =
      (hodgeBlockFriedrichs S k hk hdeg).spectrum ∧
    (hodgeBlockFriedrichs S k hk hdeg).spectrum =
      spectrum ℂ (normHodgeBoundedOp S k hk hdeg hdn hup) :=
  ⟨spectrum_canonicalHodgeBlockFriedrichs S c k hk hdeg, by
    rw [hodgeBlockFriedrichs_eq_toPMap_top_of_bounded S k hk hdeg hdn hup,
      ContinuousLinearMap.spectrum_toPMap_top, spectrum_weightedHodgeBoundedOp_eq]⟩

private lemma spectrum_canonicalHodgeBlockFriedrichs_subset_of_le {V C : Type*} [LinearOrder C]
    {n : ℕ} (S : WeightedFlagComplex V n) (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k)
    (hup : HasBoundedRawUpDeg S k) {M : ℝ} (hM : 0 ≤ M)
    (hle : ‖normHodgeBoundedOp S k hk hdeg hdn hup‖ ≤ M) :
    (canonicalHodgeBlockFriedrichs S c k hk hdeg).spectrum ⊆ Complex.ofReal '' Set.Icc 0 M := by
  have hsp := spectrum_canonicalHodgeBlockFriedrichs_eq_normHodgeBoundedOp S c k hk hdeg hdn hup
  rw [hsp.1, hsp.2]; intro z hz
  have hT_sa := isSelfAdjoint_normHodgeBoundedOp S k hk hdeg hdn hup
  have hz_eq := hT_sa.mem_spectrum_eq_re hz
  have hr : z.re ∈ spectrum ℝ (normHodgeBoundedOp S k hk hdeg hdn hup) :=
    (spectrum.algebraMap_mem_iff ℂ).mp (hz_eq ▸ hz)
  exact ⟨z.re, ⟨spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (isPositive_normHodgeBoundedOp S k hk hdeg hdn hup)) hr,
    ((hT_sa.norm_le_iff_spectrum_subset_Icc hM).mp hle hr).2⟩, hz_eq.symm⟩

/-- **`cor:transfer` (`n = 1`, `d`-regular unweighted graph)**: universal `2d` norm bound and
`[0, 2d]` spectral containment for `hodgeBlockFriedrichs` and `canonicalHodgeBlockFriedrichs`. -/
theorem canonicalHodgeBlockFriedrichs_one_unit_norm_le {V C : Type*} [LinearOrder C]
    {G : SimpleGraph V} {d : ℕ} (hG : IsRegularOfDeg G d)
    (c : (WeightedFlagComplex.unit G 1 le_rfl).graph.toSimpleGraph.Coloring C) :
    (∀ f : (hodgeBlockFriedrichs (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)).domain,
        ‖hodgeBlockFriedrichs (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular hG) f‖ ≤
          2 * (d : ℝ) * ‖(f : WeightedL2Cochain (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl)‖) ∧
      (∀ g : (canonicalHodgeBlockFriedrichs (WeightedFlagComplex.unit G 1 le_rfl) c 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular hG)).domain,
          ‖canonicalHodgeBlockFriedrichs (WeightedFlagComplex.unit G 1 le_rfl) c 1 le_rfl
            (hasFiniteUpDegrees_unit_of_regular hG) g‖ ≤
            2 * (d : ℝ) *
              ‖(g : CanonicalL2Cochain (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl)‖) ∧
      (canonicalHodgeBlockFriedrichs (WeightedFlagComplex.unit G 1 le_rfl) c 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)).spectrum ⊆
        Complex.ofReal '' Set.Icc 0 (2 * (d : ℝ)) := by
  let S := WeightedFlagComplex.unit G 1 le_rfl; let hdeg := hasFiniteUpDegrees_unit_of_regular hG
  let hdn := (hasBoundedRawDownDeg_one_iff S).mpr
    (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG)
  let hup := hasBoundedRawUpDeg_of_ge S le_rfl; have h2d : 0 ≤ 2 * (d : ℝ) := by positivity
  have hle := le_of_eq_of_le (opNorm_normHodgeBoundedOp_one_unit_eq_vertexLaplacian hG)
    (opNorm_graphVertexLaplacian_le G d hG)
  exact ⟨(hodgeBlockFriedrichs_bound_iff_opNorm_le S 1 le_rfl hdeg hdn hup h2d).mpr hle,
    (canonicalHodgeBlockFriedrichs_bound_iff_opNorm_le S c 1 le_rfl hdeg hdn hup h2d).mpr hle,
    spectrum_canonicalHodgeBlockFriedrichs_subset_of_le S c 1 le_rfl hdeg hdn hup h2d hle⟩

/-- **`cor:transfer` (`n = 1`, `d`-regular unweighted graph)**: exact norm and spectral transfer
of any sharp `normHodgeBoundedOp` value `M` to `canonicalHodgeBlockFriedrichs`. -/
theorem canonicalHodgeBlockFriedrichs_one_unit_exact_transfer {V C : Type*} [LinearOrder C]
    {G : SimpleGraph V} {d : ℕ} (hG : IsRegularOfDeg G d)
    (c : (WeightedFlagComplex.unit G 1 le_rfl).graph.toSimpleGraph.Coloring C)
    {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ‖normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)
        ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))
        (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ = M) :
    (∀ g : (canonicalHodgeBlockFriedrichs (WeightedFlagComplex.unit G 1 le_rfl) c 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)).domain,
        ‖canonicalHodgeBlockFriedrichs (WeightedFlagComplex.unit G 1 le_rfl) c 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular hG) g‖ ≤
          M * ‖(g : CanonicalL2Cochain (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl)‖) ∧
    (∀ {M' : ℝ}, 0 ≤ M' →
      ((∀ g : (canonicalHodgeBlockFriedrichs (WeightedFlagComplex.unit G 1 le_rfl) c 1 le_rfl
          (hasFiniteUpDegrees_unit_of_regular hG)).domain,
          ‖canonicalHodgeBlockFriedrichs (WeightedFlagComplex.unit G 1 le_rfl) c 1 le_rfl
            (hasFiniteUpDegrees_unit_of_regular hG) g‖ ≤
            M' * ‖(g : CanonicalL2Cochain (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl)‖) ↔
        M ≤ M')) ∧
    (canonicalHodgeBlockFriedrichs (WeightedFlagComplex.unit G 1 le_rfl) c 1 le_rfl
      (hasFiniteUpDegrees_unit_of_regular hG)).spectrum ⊆ Complex.ofReal '' Set.Icc 0 M := by
  let S := WeightedFlagComplex.unit G 1 le_rfl; let hdeg := hasFiniteUpDegrees_unit_of_regular hG
  let hdn := (hasBoundedRawDownDeg_one_iff S).mpr
    (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG)
  let hup := hasBoundedRawUpDeg_of_ge S le_rfl
  refine ⟨(canonicalHodgeBlockFriedrichs_bound_iff_opNorm_le S c 1 le_rfl
      hdeg hdn hup hM).mpr hnorm.le,
    fun {M'} hM' ↦ (canonicalHodgeBlockFriedrichs_bound_iff_opNorm_le S c 1 le_rfl
      hdeg hdn hup hM').trans (by rw [hnorm]),
    spectrum_canonicalHodgeBlockFriedrichs_subset_of_le S c 1 le_rfl hdeg hdn hup hM hnorm.le⟩

end CanonicalTransferUnweightedOne

end Papers.arxiv_2510_15546

end
