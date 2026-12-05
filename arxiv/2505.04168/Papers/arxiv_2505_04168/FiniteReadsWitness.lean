module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2505_04168.FiniteReadsModel
public import Papers.arxiv_2505_04168.WassersteinConsistency
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Canonical Joint Product-Space Witness for Finite-Reads Sampling

Explicit product probability space construction (`exists_finiteReads_space`) realizing the
three-level finite-reads sampling law (latent i.i.d. `μ`, conditionally i.i.d. `X`, balanced
independent cell read counts `R`, and conditionally independent multinomial noisy profiles `Y`
under `multinomialReadKernel` and `multinomialReadBlockKernel`) on the Euclidean standard simplex
`Optimization.stdSimplex (Fin d)`.
-/

public section

namespace Papers.arxiv_2505_04168

open Convexity Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 4. Canonical Product-Space Witness (`exists_finiteReads_space`) -/

section Witness

private lemma map_prod_compProd_eq {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (P₀ : Measure α) [SFinite P₀] (κ : Kernel α β) [IsMarkovKernel κ]
    (q₀ : α → γ) (hq₀ : Measurable q₀) (proj : β → δ) (hproj : Measurable proj)
    (K : Kernel γ δ) [IsMarkovKernel K]
    (hmap : ∀ a, (κ a).map proj = K (q₀ a)) :
    (P₀ ⊗ₘ κ).map (fun ω ↦ (q₀ ω.1, proj ω.2)) =
      ((P₀ ⊗ₘ κ).map (fun ω ↦ q₀ ω.1)) ⊗ₘ K := by
  have hψ : Measurable (fun ω : α × β ↦ (q₀ ω.1, proj ω.2)) :=
    (hq₀.comp measurable_fst).prodMk (hproj.comp measurable_snd)
  have hfst : (P₀ ⊗ₘ κ).map (fun ω ↦ q₀ ω.1) = P₀.map q₀ := by
    rw [show (fun ω : α × β ↦ q₀ ω.1) = q₀ ∘ Prod.fst from rfl,
      ← Measure.map_map hq₀ measurable_fst]
    exact congrArg (Measure.map q₀) (Measure.fst_compProd P₀ κ)
  rw [hfst]
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hψ hS, Measure.compProd_apply (hψ hS), Measure.compProd_apply hS]
  have h_inner (a : α) :
      (κ a) (Prod.mk a ⁻¹' ((fun ω : α × β ↦ (q₀ ω.1, proj ω.2)) ⁻¹' S)) =
        (K (q₀ a)) (Prod.mk (q₀ a) ⁻¹' S) := by
    have hpre : Prod.mk a ⁻¹' ((fun ω : α × β ↦ (q₀ ω.1, proj ω.2)) ⁻¹' S) =
        proj ⁻¹' (Prod.mk (q₀ a) ⁻¹' S) := by ext b; rfl
    rw [hpre, ← Measure.map_apply hproj (hS.preimage measurable_prodMk_left), hmap a]
  simp_rw [h_inner]
  rw [lintegral_map (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hS) hq₀]

/-- **Canonical joint-space witness (`exists_finiteReads_space`)**: explicit construction of
`(Ω, P, μ, X, R, Y)` on a product probability space satisfying all hypotheses of
`finite_reads_converges_in_probability`, cell-level read independence, and batch-level
`multinomialReadBlockKernel` conditional law (using balanced deterministic read counts
`RTotal N / M N`). -/
theorem exists_finiteReads_space {d : ℕ} [NeZero d]
    (Λ : ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d))))
    {M RTotal : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (hRTotal : ∀ N, 0 < RTotal N)
    (hMR_lim : Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : ℕ → Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)))
      (X : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
      (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
      (c : ℝ)
      (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d)),
      (∀ i, Measurable (μ i)) ∧
      iIndepFun μ P ∧
      (∀ i, P.map (μ i) = (Λ : Measure _)) ∧
      (∀ N n m, Measurable (X N n m)) ∧
      (∀ N, 0 < N → ∀ n : Fin N,
        P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
          (Λ : Measure _) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N)) ∧
      (∀ N n m, Measurable (fun ω ↦ R N n ω m)) ∧
      0 < c ∧
      Tendsto (fun N ↦ ⨆ n : Fin N, ⨆ m : Fin (M N),
        P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}) atTop (𝓝 0) ∧
      (∀ N n m, Measurable (Y N n m)) ∧
      (∀ N, 0 < N → ∀ n : Fin N, ∀ m : Fin (M N),
        P.map (fun ω ↦ ((R N n ω m, X N n m ω), Y N n m ω)) =
          (P.map (fun ω ↦ (R N n ω m, X N n m ω))) ⊗ₘ multinomialReadKernel) ∧
      (∀ N, 0 < N → ∀ n : Fin N, iIndepFun (fun m ω ↦ R N n ω m) P) ∧
      (∀ N, 0 < N → ∀ n : Fin N,
        P.map (fun ω ↦ ((R N n ω, fun m ↦ X N n m ω), fun m ↦ Y N n m ω)) =
          (P.map (fun ω ↦ (R N n ω, fun m ↦ X N n m ω))) ⊗ₘ
            multinomialReadBlockKernel (M N)) := by
  have _ : CompactSpace (Optimization.stdSimplex (Fin d)) :=
    isCompact_iff_compactSpace.1 Optimization.isCompact_stdSimplex
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, μ₀, X₀, hμ₀_meas, hμ₀_indep, hμ₀_law, hX₀_meas, hX₀_joint⟩ :=
    exists_doublyEmpirical_space_uniform Λ M
  let ι := Σ (N : ℕ), Σ (n : Fin N), Fin (M N)
  let Ω₂ := ι → Optimization.stdSimplex (Fin d)
  let κ : Kernel Ω₀ Ω₂ :=
    { toFun := fun ω₀ ↦ Measure.infinitePi fun p : ι ↦
        (multinomialReadMeasure (RTotal p.1 / M p.1) (X₀ p.1 p.2.1 p.2.2 ω₀) : Measure _)
      measurable' := TauCeti.MeasureTheory.measurable_infinitePi.comp
        (Measurable.of_eval fun p : ι ↦
          (measurable_multinomialReadMeasure_fixed (RTotal p.1 / M p.1)).comp
            (hX₀_meas p.1 p.2.1 p.2.2)) }
  have hκ : IsMarkovKernel κ := ⟨fun _ ↦
    (inferInstance : IsProbabilityMeasure (Measure.infinitePi _))⟩
  let P : Measure (Ω₀ × Ω₂) := P₀ ⊗ₘ κ
  let μ : ℕ → Ω₀ × Ω₂ → ProbabilityMeasure (Optimization.stdSimplex (Fin d)) :=
    fun i ω ↦ μ₀ i ω.1
  let X : (N : ℕ) → Fin N → Fin (M N) → Ω₀ × Ω₂ → Optimization.stdSimplex (Fin d) :=
    fun N n m ω ↦ X₀ N n m ω.1
  let R : (N : ℕ) → Fin N → Ω₀ × Ω₂ → Fin (M N) → ℕ := fun N _ _ _ ↦ RTotal N / M N
  let Y : (N : ℕ) → Fin N → Fin (M N) → Ω₀ × Ω₂ → Optimization.stdSimplex (Fin d) :=
    fun N n m ω ↦ ω.2 ⟨N, n, m⟩
  have hfst : P.map Prod.fst = P₀ := Measure.fst_compProd P₀ κ
  have hμ_meas (i : ℕ) : Measurable (μ i) := (hμ₀_meas i).comp measurable_fst
  have hμ_law (i : ℕ) : P.map (μ i) = (Λ : Measure _) := by
    rw [show μ i = μ₀ i ∘ Prod.fst from rfl, ← Measure.map_map (hμ₀_meas i) measurable_fst, hfst]
    exact hμ₀_law i
  have hμ_indep : iIndepFun μ P := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hμ_meas]
    have h0 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hμ₀_meas).1 hμ₀_indep
    rw [show (fun ω i ↦ μ i ω) = (fun ω₀ i ↦ μ₀ i ω₀) ∘ Prod.fst from rfl,
      ← Measure.map_map (Measurable.of_eval hμ₀_meas) measurable_fst, hfst, h0]
    refine congrArg Measure.infinitePi (funext fun i ↦ ?_)
    rw [hμ₀_law i, hμ_law i]
  have hX_meas (N : ℕ) (n : Fin N) (m : Fin (M N)) : Measurable (X N n m) :=
    (hX₀_meas N n m).comp measurable_fst
  have hX_joint (N : ℕ) (hN : 0 < N) (n : Fin N) :
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (Λ : Measure _) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N) := by
    rw [show (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (fun ω₀ ↦ (μ₀ n ω₀, fun m ↦ X₀ N n m ω₀)) ∘ Prod.fst from rfl,
      ← Measure.map_map ((hμ₀_meas n).prodMk (Measurable.of_eval (hX₀_meas N n))) measurable_fst,
      hfst]
    exact hX₀_joint N hN n
  have hR_meas (N : ℕ) (n : Fin N) (m : Fin (M N)) : Measurable (fun ω ↦ R N n ω m) :=
    measurable_const
  obtain ⟨c, hc, hc_lim⟩ :=
    balancedReads_tendsto_zero P hM hRTotal hMR_lim R (fun _ _ _ _ ↦ le_rfl)
  have hY_meas (N : ℕ) (n : Fin N) (m : Fin (M N)) : Measurable (Y N n m) :=
    (measurable_pi_apply (⟨N, n, m⟩ : ι)).comp measurable_snd
  have hR_indep (N : ℕ) (_hN : 0 < N) (n : Fin N) :
      iIndepFun (fun m ω ↦ R N n ω m) P := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map (fun m ↦ hR_meas N n m)]
    simp [R, Measure.map_const, Measure.infinitePi_dirac]
  have hY_joint (N : ℕ) (_hN : 0 < N) (n : Fin N) (m : Fin (M N)) :
      P.map (fun ω ↦ ((R N n ω m, X N n m ω), Y N n m ω)) =
        (P.map (fun ω ↦ (R N n ω m, X N n m ω))) ⊗ₘ multinomialReadKernel :=
    map_prod_compProd_eq P₀ κ (fun ω₀ ↦ (RTotal N / M N, X₀ N n m ω₀))
      (measurable_const.prodMk (hX₀_meas N n m)) (fun ω₂ : Ω₂ ↦ ω₂ ⟨N, n, m⟩)
      (measurable_pi_apply (⟨N, n, m⟩ : ι)) multinomialReadKernel fun ω₀ ↦ by
        change (Measure.infinitePi _).map (fun ω₂ : Ω₂ ↦ ω₂ ⟨N, n, m⟩) = _
        rw [(measurePreserving_eval_infinitePi _ (⟨N, n, m⟩ : ι)).map_eq,
          multinomialReadKernel_apply]
  have hY_block (N : ℕ) (_hN : 0 < N) (n : Fin N) :
      P.map (fun ω ↦ ((R N n ω, fun m ↦ X N n m ω), fun m ↦ Y N n m ω)) =
        (P.map (fun ω ↦ (R N n ω, fun m ↦ X N n m ω))) ⊗ₘ
          multinomialReadBlockKernel (M N) := by
    classical
    refine map_prod_compProd_eq P₀ κ
      (fun ω₀ ↦ (fun _ : Fin (M N) ↦ RTotal N / M N, fun m ↦ X₀ N n m ω₀))
      (measurable_const.prodMk (Measurable.of_eval (hX₀_meas N n)))
      (fun ω₂ m ↦ ω₂ ⟨N, n, m⟩)
      (Measurable.of_eval fun m ↦ measurable_pi_apply (⟨N, n, m⟩ : ι))
      (multinomialReadBlockKernel (M N)) fun ω₀ ↦ ?_
    rw [multinomialReadBlockKernel_apply]
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply (Measurable.of_eval fun m ↦ measurable_pi_apply (⟨N, n, m⟩ : ι))
      (MeasurableSet.univ_pi ht)]
    let f : Fin (M N) ↪ ι := ⟨fun m ↦ ⟨N, n, m⟩, fun _ _ h ↦ by rcases h; rfl⟩
    let Sfin : Finset ι := Finset.univ.map f
    let t' : ι → Set (Optimization.stdSimplex (Fin d)) := fun p ↦
      if h : ∃ m : Fin (M N), f m = p then t h.choose else Set.univ
    have hpre_pi : (fun ω₂ : Ω₂ ↦ fun m ↦ ω₂ ⟨N, n, m⟩) ⁻¹' Set.univ.pi t =
        (Sfin : Set ι).pi t' := by
      ext ω₂
      constructor
      · intro hω₂ p hp
        rw [Finset.mem_coe, Finset.mem_map] at hp
        rcases hp with ⟨m, _, rfl⟩
        dsimp only [t']
        split_ifs with hex
        · rw [f.injective hex.choose_spec]
          exact hω₂ m (Set.mem_univ m)
        · exact absurd ⟨m, rfl⟩ hex
      · intro hω₂ m _
        have h1 : ω₂ (f m) ∈ t' (f m) :=
          hω₂ (f m) (Finset.mem_coe.2 (Finset.mem_map.2 ⟨m, Finset.mem_univ m, rfl⟩))
        dsimp only [t'] at h1
        split_ifs at h1 with hex
        · rwa [f.injective hex.choose_spec] at h1
        · exact absurd ⟨m, rfl⟩ hex
    have ht'_meas : ∀ p ∈ Sfin, MeasurableSet (t' p) := fun p _ ↦ by
      dsimp only [t']; split_ifs; exacts [ht _, MeasurableSet.univ]
    rw [hpre_pi]
    change (Measure.infinitePi _) ((Sfin : Set ι).pi t') = _
    rw [Measure.infinitePi_pi _ ht'_meas, Finset.prod_map]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    dsimp only [t']
    split_ifs with hex
    · rw [f.injective hex.choose_spec]; rfl
    · exact absurd ⟨m, rfl⟩ hex
  exact ⟨Ω₀ × Ω₂, inferInstance, P, inferInstance, μ, X, R, c, Y,
    hμ_meas, hμ_indep, hμ_law, hX_meas, hX_joint, hR_meas, hc, hc_lim, hY_meas,
    hY_joint, hR_indep, hY_block⟩

end Witness

end Papers.arxiv_2505_04168
