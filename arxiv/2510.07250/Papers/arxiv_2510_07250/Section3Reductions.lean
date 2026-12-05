module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.Computability.Complexity.PlantedClique
public import Papers.arxiv_2510_07250.NonlinearCircuits
public import Papers.arxiv_2510_07250.SparseGLM
public import Papers.arxiv_2510_07250.TensorPCA

import Mathlib.Data.Fintype.EquivFin

/-!
# Section 3 Real-RAM Algorithmic Reductions and Conjecture Recalls (`arXiv:2510.07250`)

Constructive real-RAM `RealCircuit` realizations and polynomial-cost algorithmic transfers for the
high-dimensional applications of Section 3 in Lou, Bresler, and Pananjady (`arXiv:2510.07250`):

## Main definitions

- `kBPCConjecture`, `kHPCConjecture`: 1-to-1 recalls of the Appendix A $k$-$\mathrm{BPC}$ and
  $k$-$\mathrm{HPC}^s$ conjectures from `PaperLib.Computability.Complexity.PlantedClique`.
- `mslrSampleEquiv`, `mslrPairCircuit`, `RealCircuit.replicateBlock`, `mslrToGlmReductionCircuit`,
  `sprReductionCircuit`: real-RAM realizations of `mslrPairKernel` and `mslrToGlmReductionKernel`
  (with zero-oracle specialization to sparse phase retrieval `f θ = θ ^ 2`).
- `tensorFlatEquiv`, `tensorSymmRotateCircuit`: real-RAM realization of `tensorBB20ReductionKernel`
  (symmetrization and Haar $O(n)$ mode rotation).

## Main results

- `toKernel_mslrToGlmReductionCircuit`, `cost_mslrToGlmReductionCircuit_le`,
  `toKernel_sprReductionCircuit`, `cost_sprReductionCircuit_le`.
- `cor_spr_realRAM`: constructive real-RAM estimator transfer from Sparse Phase Retrieval to MSLR
  with explicit polynomial circuit cost.
- `toKernel_tensorSymmRotateCircuit`, `cost_tensorSymmRotateCircuit_le`: exact real-RAM
  realization and explicit polynomial cost bound for `tensorBB20ReductionKernel`.
- `realRAM_reductions_nonvacuous`: concrete non-degenerate non-vacuity witness.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2510_07250

/-! ### Appendix A conjecture recalls (`PaperLib.Computability.Complexity.PlantedClique`) -/

/-- The $k$-part bipartite planted clique conjecture (Appendix A of `arXiv:2510.07250`). -/
abbrev kBPCConjecture : Prop := PaperLib.Computability.kBPCConjecture

/-- The $k$-partite $s$-uniform hypergraph planted clique conjecture (Appendix A of
`arXiv:2510.07250`). -/
abbrev kHPCConjecture (s : ℕ) : Prop := PaperLib.Computability.kHPCConjecture s

/-! ### Block-parallel circuit replication for `piKernelFin` on `(Fin b → ℝ)` -/

private def blockConsRemap₁ (m b u₁ u₂ n₁ n₂ : ℕ) (k : ℕ) : ℕ :=
  let off₁ := b + u₁ + n₁
  let offC := (m + 1) * b + (u₁ + u₂) + (n₁ + n₂)
  if k < b then k
  else if k < b + u₁ then m * b + k
  else if k < off₁ then m * b + u₂ + k
  else k - off₁ + offC

private def blockConsRemap₂ (m b u₁ u₂ n₁ n₂ len₁ : ℕ) (k : ℕ) : ℕ :=
  let off₂ := m * b + u₂ + n₂
  let offC := (m + 1) * b + (u₁ + u₂) + (n₁ + n₂)
  if k < m * b then b + k
  else if k < m * b + u₂ then b + u₁ + k
  else if k < off₂ then b + u₁ + n₁ + k
  else k - off₂ + offC + len₁

private lemma injective_blockConsRemap₁ (m b u₁ u₂ n₁ n₂ : ℕ) :
    Function.Injective (blockConsRemap₁ m b u₁ u₂ n₁ n₂) := by
  intro x y hxy
  have hmb : (m + 1) * b = m * b + b := Nat.add_one_mul m b
  dsimp only [blockConsRemap₁] at hxy
  split_ifs at hxy <;> omega

private lemma injective_blockConsRemap₂ (m b u₁ u₂ n₁ n₂ len₁ : ℕ) :
    Function.Injective (blockConsRemap₂ m b u₁ u₂ n₁ n₂ len₁) := by
  intro x y hxy
  have hmb : (m + 1) * b = m * b + b := Nat.add_one_mul m b
  dsimp only [blockConsRemap₂] at hxy
  split_ifs at hxy <;> omega

/-- Measurable equivalence flattening `Fin (m + 1) → Fin b → ℝ` into `Fin ((m + 1) * b) → ℝ` by
putting block `0` on `[0, b)` and blocks `1 .. m` on `[b, (m + 1) * b)`. -/
def blockConsEquiv (m b : ℕ) :
    (Fin ((m + 1) * b) → ℝ) ≃ᵐ (Fin b → ℝ) × (Fin (m * b) → ℝ) where
  toFun x := (fun i ↦ x ⟨i.1, by have := i.2; have := Nat.add_one_mul m b; omega⟩,
              fun j ↦ x ⟨b + j.1, by have := j.2; have := Nat.add_one_mul m b; omega⟩)
  invFun p i :=
    if hi : i.1 < b then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1 - b, by have := i.2; have := Nat.add_one_mul m b; omega⟩
  left_inv x := funext fun i ↦ by
    by_cases hi : i.1 < b
    · simp [hi]
    · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext
    (funext fun i ↦ by simp [i.2])
    (funext fun j ↦ by
      have hn : ¬ b + j.1 < b := by omega
      simp only [hn, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (by dsimp; omega)))
  measurable_toFun :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    change Measurable fun p : (Fin b → ℝ) × (Fin (m * b) → ℝ) ↦
      if hi : i.1 < b then p.1 ⟨i.1, hi⟩
      else p.2 ⟨i.1 - b, by have := i.2; have := Nat.add_one_mul m b; omega⟩
    by_cases hi : i.1 < b
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_snd

private lemma blockConsEquiv_apply_fst (m b : ℕ) (x : Fin ((m + 1) * b) → ℝ) (i : Fin b) :
    (blockConsEquiv m b x).1 i =
      x ⟨i.1, by have := i.2; have := Nat.add_one_mul m b; omega⟩ := rfl

private lemma blockConsEquiv_apply_snd (m b : ℕ) (x : Fin ((m + 1) * b) → ℝ) (j : Fin (m * b)) :
    (blockConsEquiv m b x).2 j =
      x ⟨b + j.1, by have := j.2; have := Nat.add_one_mul m b; omega⟩ := rfl

private lemma blockConsEquiv_symm_apply (m b : ℕ) (p : (Fin b → ℝ) × (Fin (m * b) → ℝ))
    (i : Fin ((m + 1) * b)) :
    (blockConsEquiv m b).symm p i =
      if hi : i.1 < b then p.1 ⟨i.1, hi⟩
      else p.2 ⟨i.1 - b, by have := i.2; have := Nat.add_one_mul m b; omega⟩ := rfl

/-- Parallel composition of a `b`-dimensional circuit `c₁` on coordinates `[0, b)` and an
`(m * b)`-dimensional circuit `c₂` on coordinates `[b, (m + 1) * b)`. -/
def RealCircuit.blockConsParallel {m b u₁ n₁ u₂ n₂ : ℕ}
    (c₁ : RealCircuit b u₁ n₁ [] b) (c₂ : RealCircuit (m * b) u₂ n₂ [] (m * b)) :
    RealCircuit ((m + 1) * b) (u₁ + u₂) (n₁ + n₂) [] ((m + 1) * b) :=
  let offC := (m + 1) * b + (u₁ + u₂) + (n₁ + n₂)
  let ρ₁ := blockConsRemap₁ m b u₁ u₂ n₁ n₂
  let ρ₂ := blockConsRemap₂ m b u₁ u₂ n₁ n₂ c₁.steps.length
  let wZero := offC + c₁.steps.length + c₂.steps.length
  { steps := c₁.steps.map (RealOp.remap ρ₁) ++ c₂.steps.map (RealOp.remap ρ₂) ++
      [RealOp.const 0]
    outputs := fun i ↦
      if hi : i.1 < b then
        let j : Fin b := ⟨i.1, hi⟩
        if c₁.outputs j < c₁.totalIn + c₁.steps.length then ρ₁ (c₁.outputs j) else wZero
      else
        let j : Fin (m * b) := ⟨i.1 - b, by have := i.2; have := Nat.add_one_mul m b; omega⟩
        if c₂.outputs j < c₂.totalIn + c₂.steps.length then ρ₂ (c₂.outputs j) else wZero }

theorem RealCircuit.cost_blockConsParallel {m b u₁ n₁ u₂ n₂ : ℕ}
    (c₁ : RealCircuit b u₁ n₁ [] b) (c₂ : RealCircuit (m * b) u₂ n₂ [] (m * b)) :
    (c₁.blockConsParallel c₂).cost = c₁.cost + c₂.cost + 1 := by
  simp only [RealCircuit.cost_eq, RealCircuit.blockConsParallel, List.length_append,
    List.length_map,
    List.length_singleton, haarCost_nil]
  omega

theorem RealCircuit.toKernel_blockConsParallel {m b u₁ n₁ u₂ n₂ : ℕ}
    (c₁ : RealCircuit b u₁ n₁ [] b) (c₂ : RealCircuit (m * b) u₂ n₂ [] (m * b)) :
    (c₁.blockConsParallel c₂).toKernel =
      (((c₁.toKernel ∥ₖ c₂.toKernel).comap (blockConsEquiv m b)
        (blockConsEquiv m b).measurable).map (blockConsEquiv m b).symm) := by
  ext1 x
  let ρ₁ := blockConsRemap₁ m b u₁ u₂ n₁ n₂
  let ρ₂ := blockConsRemap₂ m b u₁ u₂ n₁ n₂ c₁.steps.length
  let off₁ := b + u₁ + n₁
  let off₂ := m * b + u₂ + n₂
  let offC := (m + 1) * b + (u₁ + u₂) + (n₁ + n₂)
  let e := blockConsEquiv m b
  have hmb : (m + 1) * b = b + m * b := by ring
  let splitRng : ((Fin (u₁ + u₂) → ℝ) × (Fin (n₁ + n₂) → ℝ) × HaarTape []) →
      ((Fin u₁ → ℝ) × (Fin n₁ → ℝ) × HaarTape []) ×
      ((Fin u₂ → ℝ) × (Fin n₂ → ℝ) × HaarTape []) := fun rng ↦
    let u := piAddEquiv ℝ u₁ u₂ rng.1
    let g := piAddEquiv ℝ n₁ n₂ rng.2.1
    ((u.1, g.1, (fun i ↦ Fin.elim0 i : HaarTape [])),
     (u.2, g.2, (fun i ↦ Fin.elim0 i : HaarTape [])))
  have hsplit_mp : MeasurePreserving splitRng
      (RealCircuit.randMeasure (u₁ + u₂) (n₁ + n₂) [])
      ((RealCircuit.randMeasure u₁ n₁ []).prod (RealCircuit.randMeasure u₂ n₂ [])) := by
    have mpU := measurePreserving_piAddEquiv (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) u₁ u₂
    have mpN := measurePreserving_piAddEquiv (ProbabilityTheory.gaussianReal (0 : ℝ) 1) n₁ n₂
    have mpH := measurePreserving_haarTapeAppendEquiv [] []
    have mpAll := mpU.prod (mpN.prod mpH)
    have mpNH := measurePreserving_prod_four
      (Measure.pi fun _ : Fin n₁ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1)
      (Measure.pi fun _ : Fin n₂ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1)
      (haarTapeMeasure []) (haarTapeMeasure [])
    have mpOuter := measurePreserving_prod_four
      (Measure.pi fun _ : Fin u₁ ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
      (Measure.pi fun _ : Fin u₂ ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
      ((Measure.pi fun _ : Fin n₁ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
        (haarTapeMeasure []))
      ((Measure.pi fun _ : Fin n₂ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
        (haarTapeMeasure []))
    have hsplit_eq : splitRng =
        ((fun q : ((Fin u₁ → ℝ) × (Fin u₂ → ℝ)) ×
            ((Fin n₁ → ℝ) × HaarTape []) × ((Fin n₂ → ℝ) × HaarTape []) ↦
          ((q.1.1, q.2.1), (q.1.2, q.2.2))) ∘
        (Prod.map _root_.id
          (fun q : ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) × HaarTape [] × HaarTape [] ↦
            ((q.1.1, q.2.1), (q.1.2, q.2.2)))) ∘
        (Prod.map (piAddEquiv ℝ u₁ u₂)
          (Prod.map (piAddEquiv ℝ n₁ n₂) (haarTapeAppendEquiv [] [])))) := by
      funext rng
      simp only [Function.comp_apply, splitRng]
      exact Prod.ext
        (Prod.ext rfl (Prod.ext rfl (funext fun i ↦ Fin.elim0 i)))
        (Prod.ext rfl (Prod.ext rfl (funext fun i ↦ Fin.elim0 i)))
    rw [hsplit_eq]
    exact mpOuter.comp (((MeasurePreserving.id _).prod mpNH).comp mpAll)
  have heval : ∀ rng : (Fin (u₁ + u₂) → ℝ) × (Fin (n₁ + n₂) → ℝ) × HaarTape [],
      (c₁.blockConsParallel c₂).evalDet x rng.1 rng.2.1 rng.2.2 =
        e.symm (c₁.evalDet (e x).1 (splitRng rng).1.1 (splitRng rng).1.2.1
            (fun i ↦ Fin.elim0 i : HaarTape []),
          c₂.evalDet (e x).2 (splitRng rng).2.1 (splitRng rng).2.2.1
            (fun i ↦ Fin.elim0 i : HaarTape [])) := by
    intro rng
    let u₁' := (splitRng rng).1.1; let g₁' := (splitRng rng).1.2.1
    let u₂' := (splitRng rng).2.1; let g₂' := (splitRng rng).2.2.1
    let h0Tape : HaarTape [] := fun i ↦ Fin.elim0 i
    let W₀ := RealCircuit.initTape x rng.1 rng.2.1 rng.2.2
    let W₁ := runOps offC W₀ (c₁.steps.map (RealOp.remap ρ₁))
    let W₂ := runOps (offC + c₁.steps.length) W₁ (c₂.steps.map (RealOp.remap ρ₂))
    let wZero := offC + c₁.steps.length + c₂.steps.length
    have hW₁_init : ∀ a : ℕ, W₀ (ρ₁ a) = RealCircuit.initTape (e x).1 u₁' g₁' h0Tape a := by
      intro a
      simp only [W₀, RealCircuit.initTape_eq, ρ₁, blockConsRemap₁, u₁', g₁', splitRng,
        piAddEquiv_apply, haarWireCount_nil, add_zero]
      by_cases h1 : a < b
      · have h1' : a < (m + 1) * b := by omega
        simp only [h1, h1', ↓reduceIte, ↓reduceDIte, e, blockConsEquiv_apply_fst]
      · by_cases h2 : a < b + u₁
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          have ha1 : ¬ m * b + a < (m + 1) * b := by omega
          have ha2 : m * b + a < (m + 1) * b + (u₁ + u₂) := by omega
          simp only [ha1, ha2, ↓reduceDIte]
          exact congrArg rng.1 (Fin.ext (by dsimp; omega))
        · by_cases h3 : a < b + u₁ + n₁
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            have ha1 : ¬ m * b + u₂ + a < (m + 1) * b := by omega
            have ha2 : ¬ m * b + u₂ + a < (m + 1) * b + (u₁ + u₂) := by omega
            have ha3 : m * b + u₂ + a < (m + 1) * b + (u₁ + u₂) + (n₁ + n₂) := by omega
            simp only [ha1, ha2, ha3, ↓reduceDIte]
            exact congrArg rng.2.1 (Fin.ext (by dsimp; omega))
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            have ha1 : ¬ a - (b + u₁ + n₁) + offC < (m + 1) * b := by dsimp [offC]; omega
            have ha2 : ¬ a - (b + u₁ + n₁) + offC < (m + 1) * b + (u₁ + u₂) := by
              dsimp [offC]; omega
            have ha3 : ¬ a - (b + u₁ + n₁) + offC < (m + 1) * b + (u₁ + u₂) + (n₁ + n₂) := by
              dsimp [offC]; omega
            simp [offC, ha1, ha2, ha3]
    have hW₁ : ∀ a : ℕ,
        W₁ (ρ₁ a) = runOps off₁ (RealCircuit.initTape (e x).1 u₁' g₁' h0Tape) c₁.steps a :=
      runOps_map_remap (injective_blockConsRemap₁ m b u₁ u₂ n₁ n₂) (fun t _ ↦ by
        dsimp only [ρ₁, blockConsRemap₁]
        have h1 : ¬ off₁ + t < b := by dsimp [off₁]; omega
        have h2 : ¬ off₁ + t < b + u₁ := by dsimp [off₁]; omega
        have h3 : ¬ off₁ + t < b + u₁ + n₁ := by dsimp [off₁]; omega
        simp only [h1, h2, h3, ↓reduceIte]; dsimp [off₁, offC]; omega) hW₁_init
    have hW₂_init : ∀ a : ℕ,
        W₁ (ρ₂ a) = RealCircuit.initTape (e x).2 u₂' g₂' h0Tape a := by
      intro a
      simp only [RealCircuit.initTape_eq, ρ₂, blockConsRemap₂, u₂', g₂', splitRng,
        piAddEquiv_apply, haarWireCount_nil, add_zero]
      by_cases h1 : a < m * b
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        dsimp only [W₁]; rw [runOps_lt (by dsimp [offC]; omega)]
        simp only [W₀, RealCircuit.initTape_eq]
        have ha1 : b + a < (m + 1) * b := by omega
        simp only [ha1, ↓reduceDIte, e, blockConsEquiv_apply_snd]
      · by_cases h2 : a < m * b + u₂
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          dsimp only [W₁]; rw [runOps_lt (by dsimp [offC]; omega)]
          simp only [W₀, RealCircuit.initTape_eq]
          have ha1 : ¬ b + u₁ + a < (m + 1) * b := by omega
          have ha2 : b + u₁ + a < (m + 1) * b + (u₁ + u₂) := by omega
          simp only [ha1, ha2, ↓reduceDIte]
          exact congrArg rng.1 (Fin.ext (by dsimp; omega))
        · by_cases h3 : a < m * b + u₂ + n₂
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            dsimp only [W₁]; rw [runOps_lt (by dsimp [offC]; omega)]
            simp only [W₀, RealCircuit.initTape_eq]
            have ha1 : ¬ b + u₁ + n₁ + a < (m + 1) * b := by omega
            have ha2 : ¬ b + u₁ + n₁ + a < (m + 1) * b + (u₁ + u₂) := by omega
            have ha3 : b + u₁ + n₁ + a < (m + 1) * b + (u₁ + u₂) + (n₁ + n₂) := by omega
            simp only [ha1, ha2, ha3, ↓reduceDIte]
            exact congrArg rng.2.1 (Fin.ext (by dsimp; omega))
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            dsimp only [W₁]
            rw [runOps_eq_zero_of_ge (by rw [List.length_map]; dsimp [offC]; omega)]
            simp only [W₀, RealCircuit.initTape_eq]
            have ha1 : ¬ a - (m * b + u₂ + n₂) + offC + c₁.steps.length < (m + 1) * b := by
              dsimp [offC]; omega
            have ha2 : ¬ a - (m * b + u₂ + n₂) + offC + c₁.steps.length <
                (m + 1) * b + (u₁ + u₂) := by dsimp [offC]; omega
            have ha3 : ¬ a - (m * b + u₂ + n₂) + offC + c₁.steps.length <
                (m + 1) * b + (u₁ + u₂) + (n₁ + n₂) := by dsimp [offC]; omega
            dsimp only [offC] at ha1 ha2 ha3
            simp [ha1, ha2, ha3]
    have hW₂ : ∀ a : ℕ,
        W₂ (ρ₂ a) = runOps off₂ (RealCircuit.initTape (e x).2 u₂' g₂' h0Tape) c₂.steps a :=
      runOps_map_remap (injective_blockConsRemap₂ m b u₁ u₂ n₁ n₂ c₁.steps.length) (fun t _ ↦ by
        dsimp only [ρ₂, blockConsRemap₂]
        have h1 : ¬ off₂ + t < m * b := by dsimp [off₂]; omega
        have h2 : ¬ off₂ + t < m * b + u₂ := by dsimp [off₂]; omega
        have h3 : ¬ off₂ + t < m * b + u₂ + n₂ := by dsimp [off₂]; omega
        simp only [h1, h2, h3, ↓reduceIte]; dsimp [off₂, offC]; omega) hW₂_init
    funext i
    change runOps offC W₀
        (c₁.steps.map (RealOp.remap ρ₁) ++ c₂.steps.map (RealOp.remap ρ₂) ++ [RealOp.const 0])
        ((c₁.blockConsParallel c₂).outputs i) = _
    rw [runOps_append, runOps_append, List.length_append, List.length_map, List.length_map,
      ← Nat.add_assoc, runOps_cons, runOps_nil]
    simp only [RealOp.eval_const]
    change (if (c₁.blockConsParallel c₂).outputs i = wZero then (0 : ℝ) else
        W₂ ((c₁.blockConsParallel c₂).outputs i)) = _
    by_cases hi : i.1 < b
    · simp only [RealCircuit.blockConsParallel, hi, ↓reduceDIte]
      have hes : e.symm (c₁.evalDet (e x).1 u₁' g₁' h0Tape,
          c₂.evalDet (e x).2 u₂' g₂' h0Tape) i =
          c₁.evalDet (e x).1 u₁' g₁' h0Tape ⟨i.1, hi⟩ := by
        simp only [e, blockConsEquiv_symm_apply, hi, ↓reduceDIte]
      rw [hes]
      by_cases hlt : c₁.outputs ⟨i.1, hi⟩ < c₁.totalIn + c₁.steps.length
      · simp only [hlt, ↓reduceIte]
        have hρlt : ρ₁ (c₁.outputs ⟨i.1, hi⟩) < offC + c₁.steps.length := by
          simp only [ρ₁, blockConsRemap₁, offC, RealCircuit.totalIn_eq, haarWireCount_nil, add_zero]
            at hlt ⊢
          split_ifs <;> omega
        rw [ite_eq_right (by dsimp only [ρ₁, wZero] at hρlt ⊢; omega),
          show W₂ (ρ₁ (c₁.outputs ⟨i.1, hi⟩)) =
            W₁ (ρ₁ (c₁.outputs ⟨i.1, hi⟩)) from runOps_lt hρlt, hW₁]
        rfl
      · simp only [hlt, ↓reduceIte]
        rw [ite_eq_left rfl]
        symm
        simp only [RealCircuit.evalDet_eq]
        have htot : c₁.totalIn = off₁ := by simp [RealCircuit.totalIn_eq, off₁, haarWireCount_nil]
        have hge : off₁ + c₁.steps.length ≤ c₁.outputs ⟨i.1, hi⟩ := by
          simp only [RealCircuit.totalIn_eq, off₁, haarWireCount_nil] at hlt ⊢; omega
        rw [htot, runOps_eq_zero_of_ge hge]
        simp only [RealCircuit.initTape_eq, RealCircuit.totalIn_eq, haarWireCount_nil] at hlt ⊢
        have h1 : ¬ c₁.outputs ⟨i.1, hi⟩ < b := by omega
        have h2 : ¬ c₁.outputs ⟨i.1, hi⟩ < b + u₁ := by omega
        have h3 : ¬ c₁.outputs ⟨i.1, hi⟩ < b + u₁ + n₁ := by omega
        simp [h1, h2, h3]
    · simp only [RealCircuit.blockConsParallel, hi, ↓reduceDIte]
      have hes : e.symm (c₁.evalDet (e x).1 u₁' g₁' h0Tape,
          c₂.evalDet (e x).2 u₂' g₂' h0Tape) i =
          c₂.evalDet (e x).2 u₂' g₂' h0Tape ⟨i.1 - b, by omega⟩ := by
        simp only [e, blockConsEquiv_symm_apply, hi, ↓reduceDIte]
      rw [hes]
      by_cases hlt : c₂.outputs ⟨i.1 - b, by omega⟩ < c₂.totalIn + c₂.steps.length
      · simp only [hlt, ↓reduceIte]
        have hρlt : ρ₂ (c₂.outputs ⟨i.1 - b, by omega⟩) < wZero := by
          simp only [ρ₂, blockConsRemap₂, wZero, offC, RealCircuit.totalIn_eq, haarWireCount_nil,
            add_zero] at hlt ⊢
          split_ifs <;> omega
        rw [ite_eq_right hρlt.ne, hW₂]
        rfl
      · simp only [hlt, ↓reduceIte]
        rw [ite_eq_left rfl]
        symm
        simp only [RealCircuit.evalDet_eq]
        have htot : c₂.totalIn = off₂ := by simp [RealCircuit.totalIn_eq, off₂, haarWireCount_nil]
        have hge : off₂ + c₂.steps.length ≤ c₂.outputs ⟨i.1 - b, by omega⟩ := by
          simp only [RealCircuit.totalIn_eq, off₂, haarWireCount_nil] at hlt ⊢; omega
        rw [htot, runOps_eq_zero_of_ge hge]
        simp only [RealCircuit.initTape_eq, RealCircuit.totalIn_eq, haarWireCount_nil] at hlt ⊢
        have h1 : ¬ c₂.outputs ⟨i.1 - b, by omega⟩ < m * b := by omega
        have h2 : ¬ c₂.outputs ⟨i.1 - b, by omega⟩ < m * b + u₂ := by omega
        have h3 : ¬ c₂.outputs ⟨i.1 - b, by omega⟩ < m * b + u₂ + n₂ := by omega
        simp [h1, h2, h3]
  have hm₁ : Measurable fun r₁ : (Fin u₁ → ℝ) × (Fin n₁ → ℝ) × HaarTape [] ↦
      c₁.evalDet (e x).1 r₁.1 r₁.2.1 r₁.2.2 :=
    (measurable_evalDet c₁).comp (measurable_const.prodMk measurable_id)
  have hm₂ : Measurable fun r₂ : (Fin u₂ → ℝ) × (Fin n₂ → ℝ) × HaarTape [] ↦
      c₂.evalDet (e x).2 r₂.1 r₂.2.1 r₂.2.2 :=
    (measurable_evalDet c₂).comp (measurable_const.prodMk measurable_id)
  rw [RealCircuit.toKernel_apply, ProbabilityTheory.Kernel.map_apply _ e.symm.measurable,
    ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.parallelComp_apply,
    RealCircuit.toKernel_apply, RealCircuit.toKernel_apply, Measure.map_prod_map _ _ hm₁ hm₂,
    Measure.map_map e.symm.measurable (hm₁.prodMap hm₂), ← hsplit_mp.map_eq,
    Measure.map_map (e.symm.measurable.comp (hm₁.prodMap hm₂)) hsplit_mp.measurable]
  congr 1; funext rng; exact heval rng

private def castBlockCircuit {m₁ m₂ u₁ u₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hu : u₁ = u₂) (hn : n₁ = n₂)
    (c : RealCircuit m₁ u₁ n₁ [] m₁) : RealCircuit m₂ u₂ n₂ [] m₂ :=
  hm ▸ hu ▸ hn ▸ c

private lemma cost_castBlockCircuit {m₁ m₂ u₁ u₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hu : u₁ = u₂) (hn : n₁ = n₂)
    (c : RealCircuit m₁ u₁ n₁ [] m₁) : (castBlockCircuit hm hu hn c).cost = c.cost := by
  subst hm; subst hu; subst hn; rfl

private def castRandCircuit {m u₁ u₂ n₁ n₂ k : ℕ} (hu : u₁ = u₂) (hn : n₁ = n₂)
    (c : RealCircuit m u₁ n₁ [] k) : RealCircuit m u₂ n₂ [] k :=
  hu ▸ hn ▸ c

private lemma cost_castRandCircuit {m u₁ u₂ n₁ n₂ k : ℕ} (hu : u₁ = u₂) (hn : n₁ = n₂)
    (c : RealCircuit m u₁ n₁ [] k) : (castRandCircuit hu hn c).cost = c.cost := by
  subst hu; subst hn; rfl

private lemma toKernel_castRandCircuit {m u₁ u₂ n₁ n₂ k : ℕ} (hu : u₁ = u₂) (hn : n₁ = n₂)
    (c : RealCircuit m u₁ n₁ [] k) : (castRandCircuit hu hn c).toKernel = c.toKernel := by
  subst hu; subst hn; rfl

/-- `m`-fold independent block replication of a `b`-dimensional `RealCircuit`. -/
def RealCircuit.replicateBlock {b u n : ℕ} (c : RealCircuit b u n [] b) :
    (m : ℕ) → RealCircuit (m * b) (m * u) (m * n) [] (m * b)
  | 0 => castBlockCircuit (zero_mul b).symm (zero_mul u).symm (zero_mul n).symm
      (RealCircuit.const 0 0 Fin.elim0)
  | m + 1 =>
    castRandCircuit (show u + m * u = (m + 1) * u by ring)
      (show n + m * n = (m + 1) * n by ring) (c.blockConsParallel (c.replicateBlock m))

theorem RealCircuit.cost_replicateBlock {b u n : ℕ} (c : RealCircuit b u n [] b) :
    ∀ m : ℕ, (c.replicateBlock m).cost ≤ m * (c.cost + 1)
  | 0 => by
    rw [RealCircuit.replicateBlock, cost_castBlockCircuit, RealCircuit.cost_const]
    simp
  | m + 1 => by
    have ih := c.cost_replicateBlock m
    rw [RealCircuit.replicateBlock, cost_castRandCircuit, RealCircuit.cost_blockConsParallel]
    nlinarith

theorem RealCircuit.cost_replicateBlock_pos {b u n : ℕ} (c : RealCircuit b u n [] b)
    {m : ℕ} (hm : 0 < m) : 0 < (c.replicateBlock m).cost := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [RealCircuit.replicateBlock, cost_castRandCircuit, RealCircuit.cost_blockConsParallel]
  omega

/-! ### Section 3.2 MSLR-to-GLM and Sparse Phase Retrieval Real-RAM reductions -/

/-- Measurable equivalence identifying `EuclideanSpace ℝ (Fin d) × ℝ` with `Fin (d + 1) → ℝ`
by placing the response `y` at coordinate `0` and covariate `x j` at `j.succ`. -/
def mslrSampleEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) × ℝ ≃ᵐ (Fin (d + 1) → ℝ) :=
  (MeasurableEquiv.prodComm).trans
    (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm)

/-- Measurable equivalence flattening `Fin n → EuclideanSpace ℝ (Fin d) × ℝ` into
`Fin (n * (d + 1)) → ℝ`. -/
def mslrDatasetEquiv (d : ℕ) :
    (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ (Fin (n * (d + 1)) → ℝ)
  | 0 =>
    { toFun := fun _ i ↦ Fin.elim0 ((zero_mul (d + 1) ▸ i) : Fin 0)
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun f ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun f ↦ funext fun i ↦ by
        have h : 0 * (d + 1) = 0 := zero_mul _
        exact Fin.elim0 (h ▸ i)
      measurable_toFun := measurable_const
      measurable_invFun := measurable_const }
  | n + 1 =>
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin d) × ℝ) 0).trans
      (((mslrSampleEquiv d).prodCongr (mslrDatasetEquiv d n)).trans (blockConsEquiv n (d + 1)).symm)

/-- Real-RAM circuit for a single MSLR-to-GLM sample pair `(x, y) ↦ (x, K y)`. -/
def mslrPairCircuit {N : ℕ} (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1)
    (τ : ℝ) (T d : ℕ) : RealCircuit (d + 1) (T * 1) (T * 1) [] (d + 1) :=
  castRandCircuit (add_zero (T * 1)) (add_zero (T * 1))
    ((nonlinearReductionCircuit cFDerivs τ T).consParallel (RealCircuit.id d))

theorem cost_mslrPairCircuit_le {N : ℕ} (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1)
    (τ : ℝ) (T d : ℕ) :
    (mslrPairCircuit cFDerivs τ T d).cost ≤
      T * (2 * (cFDerivs 0).cost + (∑ j : Fin (2 * N + 1), (cFDerivs j).cost) +
        32 * (N + 1) ^ 3 + 78) + 7 := by
  rw [mslrPairCircuit, cost_castRandCircuit, RealCircuit.cost_consParallel,
    RealCircuit.cost_id, add_zero]
  have := cost_nonlinearReductionCircuit_le cFDerivs τ T; omega

theorem toKernel_mslrPairCircuit {N : ℕ} (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hcF : ∀ j : Fin (2 * N + 1), ∀ t : ℝ, (cFDerivs j).evalDet1 t = iteratedDeriv j.1 f t)
    (τ : ℝ) (T d : ℕ) :
    (((mslrPairCircuit cFDerivs τ T d).toKernel.comap (mslrSampleEquiv d)
        (mslrSampleEquiv d).measurable).map (mslrSampleEquiv d).symm) =
      mslrPairKernel d f τ N T := by
  rw [mslrPairCircuit, toKernel_castRandCircuit, RealCircuit.toKernel_consParallel,
    RealCircuit.toKernel_id, toScalarKernel_nonlinearReductionCircuit cFDerivs hf hcF τ T]
  ext1 p
  rw [ProbabilityTheory.Kernel.map_apply _ (mslrSampleEquiv d).symm.measurable,
    ProbabilityTheory.Kernel.comap_apply,
    ProbabilityTheory.Kernel.map_apply _
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm.measurable,
    ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.comap_apply,
    ProbabilityTheory.Kernel.comap_apply, mslrPairKernel_eq,
    ProbabilityTheory.Kernel.parallelComp_apply, ProbabilityTheory.Kernel.id_apply]
  have h0 : (mslrSampleEquiv d p) 0 = p.2 := by
    simp [mslrSampleEquiv]; rfl
  have hsucc : (fun i : Fin d ↦ (mslrSampleEquiv d p) i.succ) = p.1.ofLp := by
    funext i; simp [mslrSampleEquiv]; rfl
  rw [h0, hsucc, Measure.map_map (mslrSampleEquiv d).symm.measurable
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm.measurable]
  have hcomp : ((mslrSampleEquiv d).symm ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm) =
      fun q : ℝ × (Fin d → ℝ) ↦ (MeasurableEquiv.toLp 2 (Fin d → ℝ) q.2, q.1) := by
    funext q; simp [mslrSampleEquiv]; rfl
  have hdir : ((nonlinearReductionKernel f τ N T p.2).prod (Measure.dirac p.1.ofLp)).map
      (fun q : ℝ × (Fin d → ℝ) ↦ (MeasurableEquiv.toLp 2 (Fin d → ℝ) q.2, q.1)) =
      (Measure.dirac p.1).prod (nonlinearReductionKernel f τ N T p.2) := by
    have hdir2 : (Measure.dirac p.1.ofLp).map (MeasurableEquiv.toLp 2 (Fin d → ℝ)) =
        Measure.dirac p.1 := by
      rw [Measure.map_dirac' (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable]; simp
    have hprod : ((Measure.dirac p.1.ofLp).prod (nonlinearReductionKernel f τ N T p.2)).map
        (Prod.map (MeasurableEquiv.toLp 2 (Fin d → ℝ)) _root_.id) =
        (Measure.dirac p.1).prod (nonlinearReductionKernel f τ N T p.2) := by
      rw [← Measure.map_prod_map _ _ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable measurable_id,
        hdir2, Measure.map_id]
    have hm_q : Measurable fun q : ℝ × (Fin d → ℝ) ↦
        (MeasurableEquiv.toLp 2 (Fin d → ℝ) q.2, q.1) :=
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp measurable_snd).prodMk measurable_fst
    rw [← hprod, ← Measure.prod_swap, Measure.map_map hm_q measurable_swap]
    rfl
  rw [hcomp, hdir, ProbabilityTheory.Kernel.id_apply]

/-- Samplewise `n`-fold real-RAM circuit realizing `mslrToGlmReductionKernel n d f τ N T`. -/
def mslrToGlmReductionCircuit {N : ℕ} (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1)
    (τ : ℝ) (T n d : ℕ) :
    RealCircuit (n * (d + 1)) (n * (T * 1)) (n * (T * 1)) [] (n * (d + 1)) :=
  (mslrPairCircuit cFDerivs τ T d).replicateBlock n

theorem cost_mslrToGlmReductionCircuit_le {N : ℕ}
    (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1) (τ : ℝ) (T n d : ℕ) :
    (mslrToGlmReductionCircuit cFDerivs τ T n d).cost ≤
      n * (T * (2 * (cFDerivs 0).cost + (∑ j : Fin (2 * N + 1), (cFDerivs j).cost) +
        32 * (N + 1) ^ 3 + 78) + 8) := by
  dsimp only [mslrToGlmReductionCircuit]
  have h1 := (mslrPairCircuit cFDerivs τ T d).cost_replicateBlock n
  have h2 := cost_mslrPairCircuit_le cFDerivs τ T d
  nlinarith

theorem toKernel_mslrToGlmReductionCircuit {N : ℕ}
    (cFDerivs : Fin (2 * N + 1) → RealCircuit 1 0 0 [] 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hcF : ∀ j : Fin (2 * N + 1), ∀ t : ℝ, (cFDerivs j).evalDet1 t = iteratedDeriv j.1 f t)
    (τ : ℝ) (T d : ℕ) :
    ∀ n : ℕ,
      (((mslrToGlmReductionCircuit cFDerivs τ T n d).toKernel.comap (mslrDatasetEquiv d n)
          (mslrDatasetEquiv d n).measurable).map (mslrDatasetEquiv d n).symm) =
        mslrToGlmReductionKernel n d f τ N T
  | 0 => by
    ext1 z
    have hEq : (mslrToGlmReductionCircuit cFDerivs τ T 0 d).toKernel =
        (castBlockCircuit (zero_mul (d + 1)).symm (zero_mul (T * 1)).symm (zero_mul (T * 1)).symm
          (RealCircuit.const 0 0 Fin.elim0)).toKernel := rfl
    rw [ProbabilityTheory.Kernel.map_apply _ (mslrDatasetEquiv d 0).symm.measurable,
      ProbabilityTheory.Kernel.comap_apply, hEq]
    have hdir : (castBlockCircuit (zero_mul (d + 1)).symm (zero_mul (T * 1)).symm
        (zero_mul (T * 1)).symm (RealCircuit.const 0 0 Fin.elim0)).toKernel
        (mslrDatasetEquiv d 0 z) = Measure.dirac (mslrDatasetEquiv d 0 z) := by
      have h0 : ∀ (m u n' : ℕ) (hm : 0 = m) (hu : 0 = u) (hn : 0 = n') (v : Fin m → ℝ),
          (castBlockCircuit hm hu hn (RealCircuit.const 0 0 Fin.elim0)).toKernel v =
            Measure.dirac v := by
        rintro _ _ _ rfl rfl rfl v
        rw [castBlockCircuit, RealCircuit.toKernel_const]
        congr 1; funext i; exact Fin.elim0 i
      exact h0 _ _ _ (zero_mul (d + 1)).symm (zero_mul (T * 1)).symm (zero_mul (T * 1)).symm _
    rw [hdir, Measure.map_dirac' (mslrDatasetEquiv d 0).symm.measurable,
      MeasurableEquiv.symm_apply_apply]
    simp [mslrToGlmReductionKernel_eq, piKernelFin_zero, Subsingleton.elim z Fin.elim0]
  | n + 1 => by
    have ih := toKernel_mslrToGlmReductionCircuit cFDerivs hf hcF τ T d n
    have hpair := toKernel_mslrPairCircuit cFDerivs hf hcF τ T d
    have hEq : (mslrToGlmReductionCircuit cFDerivs τ T (n + 1) d).toKernel =
        ((mslrPairCircuit cFDerivs τ T d).blockConsParallel
          (mslrToGlmReductionCircuit cFDerivs τ T n d)).toKernel := by
      rw [mslrToGlmReductionCircuit, RealCircuit.replicateBlock, toKernel_castRandCircuit]
      rfl
    ext1 z
    rw [ProbabilityTheory.Kernel.map_apply _ (mslrDatasetEquiv d (n + 1)).symm.measurable,
      ProbabilityTheory.Kernel.comap_apply, hEq, RealCircuit.toKernel_blockConsParallel]
    rw [ProbabilityTheory.Kernel.map_apply _ (blockConsEquiv n (d + 1)).symm.measurable,
      ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.parallelComp_apply]
    have hcomp_in : blockConsEquiv n (d + 1) (mslrDatasetEquiv d (n + 1) z) =
        (mslrSampleEquiv d (z 0), mslrDatasetEquiv d n (fun i ↦ z i.succ)) := by
      simp [mslrDatasetEquiv]; rfl
    rw [hcomp_in, Measure.map_map (mslrDatasetEquiv d (n + 1)).symm.measurable
      (blockConsEquiv n (d + 1)).symm.measurable]
    have hcomp_out : (mslrDatasetEquiv d (n + 1)).symm ∘ (blockConsEquiv n (d + 1)).symm =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin d) × ℝ)
          0).symm ∘ Prod.map (mslrSampleEquiv d).symm (mslrDatasetEquiv d n).symm := by
      funext q
      have h1 : (((mslrSampleEquiv d).prodCongr (mslrDatasetEquiv d n)).symm q).1 =
          (mslrSampleEquiv d).symm q.1 := rfl
      have h2 : (((mslrSampleEquiv d).prodCongr (mslrDatasetEquiv d n)).symm q).2 =
          (mslrDatasetEquiv d n).symm q.2 := rfl
      simp [mslrDatasetEquiv, h1, h2]
    rw [hcomp_out, ← Measure.map_map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin d) × ℝ)
        0).symm.measurable
      ((mslrSampleEquiv d).symm.measurable.prodMap (mslrDatasetEquiv d n).symm.measurable),
      ← Measure.map_prod_map _ _ (mslrSampleEquiv d).symm.measurable
        (mslrDatasetEquiv d n).symm.measurable]
    have h1 : ((mslrPairCircuit cFDerivs τ T d).toKernel (mslrSampleEquiv d (z 0))).map
        (mslrSampleEquiv d).symm = mslrPairKernel d f τ N T (z 0) := by
      have := congrFun (congrArg DFunLike.coe hpair) (z 0)
      rw [ProbabilityTheory.Kernel.map_apply _ (mslrSampleEquiv d).symm.measurable,
        ProbabilityTheory.Kernel.comap_apply] at this
      exact this
    have h2 : ((mslrToGlmReductionCircuit cFDerivs τ T n d).toKernel
        (mslrDatasetEquiv d n (fun i ↦ z i.succ))).map (mslrDatasetEquiv d n).symm =
        mslrToGlmReductionKernel n d f τ N T (fun i ↦ z i.succ) := by
      have := congrFun (congrArg DFunLike.coe ih) (fun i ↦ z i.succ)
      rw [ProbabilityTheory.Kernel.map_apply _ (mslrDatasetEquiv d n).symm.measurable,
        ProbabilityTheory.Kernel.comap_apply] at this
      exact this
    rw [h1, h2, mslrToGlmReductionKernel_eq (n + 1), piKernelFin_succ,
      ProbabilityTheory.Kernel.map_apply _
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin d) × ℝ)
          0).symm.measurable,
      ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.comap_apply,
      ProbabilityTheory.Kernel.comap_apply, mslrToGlmReductionKernel_eq n]

/-- Zero-oracle real-RAM circuit realizing the sparse phase retrieval reduction
`mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T`. -/
def sprReductionCircuit (τ : ℝ) (N T n d : ℕ) :
    RealCircuit (n * (d + 1)) (n * (T * 1)) (n * (T * 1)) [] (n * (d + 1)) :=
  mslrToGlmReductionCircuit (quadDerivsCircuit N) τ T n d

theorem cost_sprReductionCircuit_le (τ : ℝ) (N T n d : ℕ) :
    (sprReductionCircuit τ N T n d).cost ≤ n * (T * (32 * (N + 1) ^ 3 + 4 * N + 84) + 8) := by
  dsimp only [sprReductionCircuit]
  have h1 := cost_mslrToGlmReductionCircuit_le (quadDerivsCircuit N) τ T n d
  have hsum : ∑ j : Fin (2 * N + 1), (quadDerivsCircuit N j).cost ≤ 2 * (2 * N + 1) := by
    calc ∑ j : Fin (2 * N + 1), (quadDerivsCircuit N j).cost
        ≤ ∑ _j : Fin (2 * N + 1), (2 : ℕ) :=
          Finset.sum_le_sum fun j _ ↦ cost_quadDerivsCircuit_le N j
      _ = 2 * (2 * N + 1) := by simp [mul_comm]
  have h0 := cost_quadDerivsCircuit_le N 0
  have hinner : 2 * (quadDerivsCircuit N 0).cost + (∑ j : Fin (2 * N + 1),
      (quadDerivsCircuit N j).cost) + 32 * (N + 1) ^ 3 + 78 ≤
      32 * (N + 1) ^ 3 + 4 * N + 84 := by omega
  have hT := Nat.mul_le_mul_left T hinner
  have hN := Nat.mul_le_mul_left n (Nat.add_le_add_right hT 8)
  exact h1.trans hN

theorem toKernel_sprReductionCircuit (τ : ℝ) (N T n d : ℕ) :
    (((sprReductionCircuit τ N T n d).toKernel.comap (mslrDatasetEquiv d n)
        (mslrDatasetEquiv d n).measurable).map (mslrDatasetEquiv d n).symm) =
      mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T :=
  toKernel_mslrToGlmReductionCircuit (quadDerivsCircuit N) (contDiff_id.pow 2)
    (evalDet1_quadDerivsCircuit N) τ T d n

/-- Constructive real-RAM estimator scaling circuit `v ↦ τ • v` in `2 * d` gates. -/
def scaleVecCircuit (d : ℕ) (τ : ℝ) : RealCircuit d 0 0 [] d where
  steps := [RealOp.const τ] ++ List.ofFn fun i : Fin d ↦ RealOp.mul d i.1
  outputs := fun i ↦ d + 1 + i.1

theorem cost_scaleVecCircuit (d : ℕ) (τ : ℝ) : (scaleVecCircuit d τ).cost = d + 1 := by
  simp [RealCircuit.cost_eq, scaleVecCircuit]

theorem evalDet_scaleVecCircuit (d : ℕ) (τ : ℝ) (v : Fin d → ℝ) :
    (scaleVecCircuit d τ).evalDet v (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ)
      (fun i ↦ Fin.elim0 i : HaarTape []) = fun i ↦ τ * v i := by
  let ops := List.ofFn fun i : Fin d ↦ RealOp.mul d i.1
  set W₀ := RealCircuit.initTape v (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ)
    (fun i ↦ Fin.elim0 i : HaarTape [])
  set W₁ := runOps d W₀ [RealOp.const τ]
  have hW₁_d : W₁ d = τ := by simp [W₁]
  have hW₁_lt : ∀ i : Fin d, W₁ i.1 = v i := fun i ↦ by
    simp [W₁, W₀, RealCircuit.initTape_eq, i.2, i.2.ne]
  have hgen : ∀ (t : ℕ) (ht : t ≤ d),
      (∀ i : Fin d, i.1 < t → runOps (d + 1) W₁ (ops.take t) (d + 1 + i.1) = τ * v i) ∧
      (∀ j ≤ d, runOps (d + 1) W₁ (ops.take t) j = W₁ j) := by
    intro t; induction t with
    | zero => intro _; exact ⟨fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
    | succ t ih =>
      intro ht; obtain ⟨ihI, ihLe⟩ := ih (by omega)
      have hlen : (ops.take t).length = t := by
        rw [List.length_take, Nat.min_eq_left (by simp [ops]; omega)]
      rw [List.take_succ_eq_append_getElem (by simp [ops]; omega)]
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · rw [runOps_append, hlen, runOps_cons, runOps_nil]
        by_cases hit : i.1 = t
        · rw [ite_eq_left (by omega)]
          simp only [ops, List.getElem_ofFn, RealOp.eval_mul]
          rw [ihLe d le_rfl, ihLe t (by omega), hW₁_d, hW₁_lt ⟨t, ht⟩]
          congr 2; exact Fin.ext hit.symm
        · rw [ite_eq_right (by omega)]; exact ihI i (by omega)
      · rw [runOps_append, hlen, runOps_cons, runOps_nil, ite_eq_right (by omega)]; exact ihLe j hj
  funext i
  simp only [RealCircuit.evalDet_eq, scaleVecCircuit, RealCircuit.totalIn_eq, haarWireCount_nil,
    add_zero]
  rw [runOps_append]
  have h := (hgen d le_rfl).1 i i.2
  rwa [List.take_of_length_le (by simp [ops])] at h

/-- **Corollary `corollary:spr` (Constructive Real-RAM Algorithmic Reduction)**: given any
randomized real-RAM circuit estimator `cA` for `n`-sample Sparse Phase Retrieval, composing
`sprReductionCircuit` with `cA` and `scaleVecCircuit` yields a concrete `RealCircuit` estimator
`cA'` for `n`-sample MSLR achieving error `≤ τ * r` with probability at least `p - 2 / n` and
explicit polynomial cost `cA.cost + n * (T * O(N^3) + 8) + d + 1 + n * (d + 1) + d`. -/
theorem cor_spr_realRAM :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n d k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (S : Finset (Fin d)) (hS : S.card = k)
        {η τ : ℝ} (hτ_pos : 0 < τ) (hητ : τ * |η| ≤ 1)
        (hτ_ge : C * (Real.log (C * (n : ℝ) ^ 2)) ^ 24 +
          constCThm2 * (10 * (Real.log n) ^ 2) ^ 2 ≤ τ ^ 2),
        let w : EuclideanSpace ℝ (Fin d) := sparseBinaryVector d S η
        let v : EuclideanSpace ℝ (Fin d) := sparseBinaryVector d S (τ * η)
        let hE := evenLinkAssumptions_monomial (B := 2) (by norm_num) (by decide)
        let N := hE.paramN ((n : ℝ)⁻¹ ^ 2)
        let T := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 * (n : ℝ) ^ 2))
        ∀ {uA nA : ℕ} (cA : RealCircuit (n * (d + 1)) uA nA [] d) (r : ℝ),
          let cRed := (sprReductionCircuit τ N T n d).comp (cA.comp (scaleVecCircuit d τ))
          let K_A := ((cA.toKernel.comap (mslrDatasetEquiv d n)
              (mslrDatasetEquiv d n).measurable).map (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
          let K_red := ((cRed.toKernel.comap (mslrDatasetEquiv d n)
              (mslrDatasetEquiv d n).measurable).map (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
          cRed.cost ≤ cA.cost + n * (T * (32 * (N + 1) ^ 3 + 4 * N + 84) + 8) +
              n * (d + 1) + 2 * d + 1 ∧
            ((sparsePhaseRetrievalJointMeasure n d w).bind K_A).real {u | ‖u - w‖ ≤ r} -
                2 * (n : ℝ)⁻¹ ≤
              ((mslrRademacherJointMeasure n d v).bind K_red).real {u | ‖u - v‖ ≤ τ * r} := by
  obtain ⟨C, hC, hspr⟩ := cor_spr
  refine ⟨C, hC, fun {n d k} hn hk S hS {η τ} hτ_pos hητ hτ_ge ↦ ?_⟩
  intro w v hE N T uA nA cA r cRed K_A K_red
  have hcost : cRed.cost ≤ cA.cost + n * (T * (32 * (N + 1) ^ 3 + 4 * N + 84) + 8) +
      n * (d + 1) + 2 * d + 1 := by
    dsimp only [cRed]
    rw [RealCircuit.cost_comp, RealCircuit.cost_comp, cost_scaleVecCircuit]
    have := cost_sprReductionCircuit_le τ N T n d
    omega
  refine ⟨hcost, ?_⟩
  obtain ⟨_, htv, _⟩ := hspr hn hk S hS hτ_pos hητ hτ_ge
  let eD := mslrDatasetEquiv d n
  let eV := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hK_red_eq : ((mslrRademacherJointMeasure n d v).bind K_red) =
      (((mslrRademacherJointMeasure n d v).bind
        (mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T)).bind K_A).map (fun u ↦ τ • u) := by
    have hred_k := toKernel_sprReductionCircuit τ N T n d
    have hm_scale : Measurable fun y : Fin d → ℝ ↦ fun i ↦ τ * y i :=
      measurable_pi_iff.mpr fun i ↦ (measurable_const_mul τ).comp (measurable_pi_apply i)
    have hscale : (scaleVecCircuit d τ).toKernel =
        ProbabilityTheory.Kernel.deterministic (fun x : Fin d → ℝ ↦ fun i ↦ τ * x i) hm_scale := by
      ext1 x
      rw [RealCircuit.toKernel_det, evalDet_scaleVecCircuit,
        ProbabilityTheory.Kernel.deterministic_apply]
    have hK_eq : K_red = (K_A.map (fun u : EuclideanSpace ℝ (Fin d) ↦ τ • u)) ∘ₖ
        mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T := by
      ext1 z
      dsimp only [K_red, cRed]
      rw [ProbabilityTheory.Kernel.map_apply _ eV.measurable,
        ProbabilityTheory.Kernel.comap_apply,
        RealCircuit.toKernel_comp, RealCircuit.toKernel_comp,
        ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.comp_apply,
        ← hred_k, ProbabilityTheory.Kernel.map_apply _ eD.symm.measurable,
        ProbabilityTheory.Kernel.comap_apply]
      have hsub : ∀ x, ((scaleVecCircuit d τ).toKernel ∘ₖ cA.toKernel) x =
          (cA.toKernel x).map (fun y i ↦ τ * y i) := fun x ↦ by
        rw [ProbabilityTheory.Kernel.comp_apply, hscale]
        ext s hs
        rw [Measure.bind_apply hs
            (ProbabilityTheory.Kernel.deterministic _ hm_scale).measurable.aemeasurable,
          Measure.map_apply hm_scale hs]
        simp_rw [ProbabilityTheory.Kernel.deterministic_apply, Measure.dirac_apply' _ hs]
        exact lintegral_indicator_one (hm_scale hs)
      have hstep : ∀ x, (((scaleVecCircuit d τ).toKernel ∘ₖ cA.toKernel) x).map eV =
          ((cA.toKernel x).map eV).map (fun u ↦ τ • u) := fun x ↦ by
        rw [hsub x, Measure.map_map eV.measurable hm_scale,
          Measure.map_map (continuous_const_smul τ).measurable eV.measurable]
        rfl
      rw [Measure.map_bind ((scaleVecCircuit d τ).toKernel ∘ₖ cA.toKernel).measurable.aemeasurable
          eV.measurable.aemeasurable,
        Measure.bind_map eD.symm.measurable.aemeasurable
          (K_A.map (fun u ↦ τ • u)).measurable.aemeasurable]
      refine Measure.bind_congr_right (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [K_A]
      rw [ProbabilityTheory.Kernel.map_apply _ (continuous_const_smul τ).measurable,
        ProbabilityTheory.Kernel.map_apply _ eV.measurable,
        ProbabilityTheory.Kernel.comap_apply, MeasurableEquiv.apply_symm_apply, hstep x]
    rw [hK_eq]
    have hcomp_bind : (mslrRademacherJointMeasure n d v).bind
        ((K_A.map (fun u : EuclideanSpace ℝ (Fin d) ↦ τ • u)) ∘ₖ
          mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T) =
        ((mslrRademacherJointMeasure n d v).bind
          (mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T)).bind
            (K_A.map (fun u : EuclideanSpace ℝ (Fin d) ↦ τ • u)) := by
      rw [Measure.bind_bind
        (mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T).measurable.aemeasurable
        (K_A.map (fun u ↦ τ • u)).measurable.aemeasurable]
      refine Measure.bind_congr_right (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [ProbabilityTheory.Kernel.comp_apply]
    rw [hcomp_bind]
    have hmap_bind : ∀ μ : Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
        μ.bind (K_A.map (fun u ↦ τ • u)) = (μ.bind K_A).map (fun u ↦ τ • u) := fun μ ↦ by
      rw [Measure.map_bind K_A.measurable.aemeasurable
        (continuous_const_smul τ).measurable.aemeasurable]
      refine Measure.bind_congr_right (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [ProbabilityTheory.Kernel.map_apply _ (continuous_const_smul τ).measurable]
    exact hmap_bind _
  have hw_eq : v = τ • w := (sparseBinaryVector_smul S τ η).symm
  have hE_meas : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | ‖u - w‖ ≤ r} :=
    measurableSet_le (measurable_id.sub measurable_const).norm measurable_const
  have hE_scaled : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | ‖u - v‖ ≤ τ * r} :=
    measurableSet_le (measurable_id.sub measurable_const).norm measurable_const
  have hpre : (fun u : EuclideanSpace ℝ (Fin d) ↦ τ • u) ⁻¹' {u | ‖u - v‖ ≤ τ * r} =
      {u | ‖u - w‖ ≤ r} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hw_eq, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hτ_pos.le, mul_le_mul_iff_right₀ hτ_pos]
  rw [hK_red_eq, measureReal_def (μ := (((mslrRademacherJointMeasure n d v).bind
        (mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T)).bind K_A).map (fun u ↦ τ • u)),
    Measure.map_apply (continuous_const_smul τ).measurable hE_scaled, hpre, ← measureReal_def]
  have : IsMarkovKernel K_A := ⟨fun z ↦ ⟨by
    dsimp only [K_A]
    rw [ProbabilityTheory.Kernel.map_apply _ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable,
      ProbabilityTheory.Kernel.comap_apply,
      Measure.map_apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩
  have hprob_spr : IsProbabilityMeasure (sparsePhaseRetrievalJointMeasure n d w) := inferInstance
  have hprob_bind : IsProbabilityMeasure ((mslrRademacherJointMeasure n d v).bind
      (mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T)) :=
    isProbabilityMeasure_bind
      (mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have hprob_K1 : IsProbabilityMeasure ((sparsePhaseRetrievalJointMeasure n d w).bind K_A) :=
    isProbabilityMeasure_bind K_A.measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have hprob_K2 : IsProbabilityMeasure
      (((mslrRademacherJointMeasure n d v).bind
        (mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T)).bind K_A) :=
    isProbabilityMeasure_bind K_A.measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have htv_bind : probTvDist
      (((mslrRademacherJointMeasure n d v).bind
        (mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T)).bind K_A)
      ((sparsePhaseRetrievalJointMeasure n d w).bind K_A) ≤ 2 * (n : ℝ)⁻¹ :=
    (probTvDist_bind_le _ _ K_A).trans htv
  have habs := abs_measureReal_sub_le_probTvDist
    (((mslrRademacherJointMeasure n d v).bind
      (mslrToGlmReductionKernel n d (fun θ ↦ θ ^ 2) τ N T)).bind K_A)
    ((sparsePhaseRetrievalJointMeasure n d w).bind K_A) hE_meas
  linarith [(abs_le.mp (habs.trans htv_bind)).1]

/-! ### Section 3.1 Tensor PCA BB20 Real-RAM Reduction Circuit -/

/-- Canonical measurable equivalence flattening `(Fin s → Fin n) → ℝ` into `Fin (n ^ s) → ℝ`. -/
def tensorFlatEquiv (s n : ℕ) : ((Fin s → Fin n) → ℝ) ≃ᵐ (Fin (n ^ s) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (n ^ s) ↦ ℝ)
    (Fintype.equivFinOfCardEq (by simp))

private lemma sum_map_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe]
  change (Multiset.map f (s.toList : Multiset α)).sum = _
  rw [Finset.coe_toList]
  rfl

private def emitTensorSymm (s n : ℕ) (e : (Fin s → Fin n) ≃ Fin (n ^ s)) (off : ℕ) :
    (m : ℕ) → (m ≤ n ^ s) → List RealOp × (ℕ → ℕ)
  | 0, _ => ([], fun _ ↦ 0)
  | m + 1, hm =>
    let prev := emitTensorSymm s n e off m (by omega)
    let cur := off + prev.1.length
    let idx := e.symm ⟨m, hm⟩
    let ws := ((Finset.univ : Finset (Equiv.Perm (Fin s))).toList).map fun π : Equiv.Perm (Fin s) ↦
      (e (idx ∘ π)).1
    let sSum := emitSum cur ws
    let post := cur + sSum.1.length
    (prev.1 ++ sSum.1 ++ [RealOp.const ((s ! : ℝ)⁻¹), RealOp.mul post sSum.2],
     fun k ↦ if k = m then post + 1 else prev.2 k)

private lemma emitTensorSymm_spec (s n : ℕ) (e : (Fin s → Fin n) ≃ Fin (n ^ s))
    (off : ℕ) (hoff : n ^ s ≤ off) (tape : ℕ → ℝ) (T : (Fin s → Fin n) → ℝ)
    (hT : ∀ idx : Fin s → Fin n, tape (e idx).1 = T idx) :
    ∀ (m : ℕ) (hm : m ≤ n ^ s),
      (emitTensorSymm s n e off m hm).1.length ≤ m * (s ! + 3) ∧
      (∀ k < m, (emitTensorSymm s n e off m hm).2 k <
        off + (emitTensorSymm s n e off m hm).1.length) ∧
      (∀ k, (hk : k < m) →
        runOps off tape (emitTensorSymm s n e off m hm).1
          ((emitTensorSymm s n e off m hm).2 k) =
          symmetrizeTensor T (e.symm ⟨k, by omega⟩))
  | 0, _ => ⟨by simp [emitTensorSymm], fun _ h ↦ by omega, fun _ h ↦ by omega⟩
  | m + 1, hm => by
    obtain ⟨ihLen, ihLt, ihVal⟩ := emitTensorSymm_spec s n e off hoff tape T hT m (by omega)
    let prev := emitTensorSymm s n e off m (by omega)
    let cur := off + prev.1.length
    let W₁ := runOps off tape prev.1
    let idx := e.symm ⟨m, hm⟩
    let permList := (Finset.univ : Finset (Equiv.Perm (Fin s))).toList
    let ws := permList.map fun π : Equiv.Perm (Fin s) ↦ (e (idx ∘ π)).1
    have hws_lt : ∀ x ∈ ws, x < cur := by
      intro x hx; simp only [ws, List.mem_map] at hx; rcases hx with ⟨π, _, rfl⟩
      have := (e (idx ∘ π)).2; dsimp [cur]; omega
    have hS := emitSum_spec cur ws W₁ hws_lt
    have hws_len : ws.length = s ! := by
      simp [ws, permList, Finset.length_toList, Fintype.card_perm, Fintype.card_fin]
    let sSum := emitSum cur ws
    let post := cur + sSum.1.length
    refine ⟨?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [emitTensorSymm, List.length_append, List.length_cons, List.length_nil]
      have h1 : sSum.1.length ≤ s ! + 1 := by simpa [hws_len] using hS.1
      dsimp only [prev, sSum] at ihLen h1 ⊢
      nlinarith
    · dsimp only [emitTensorSymm]
      simp only [List.length_append, List.length_cons, List.length_nil]
      split_ifs with hkm
      · omega
      · have := ihLt k (by omega); omega
    · dsimp only [emitTensorSymm]
      rw [runOps_append, runOps_append, List.length_append, ← Nat.add_assoc]
      split_ifs with hkm
      · subst hkm
        let W₂ := runOps cur W₁ sSum.1
        let W₂a : ℕ → ℝ := fun j ↦ if j = post then ((s ! : ℝ)⁻¹) else W₂ j
        have hstep : runOps post W₂ [RealOp.const ((s ! : ℝ)⁻¹), RealOp.mul post sSum.2]
            (post + 1) = W₂a post * W₂a sSum.2 := by
          rw [runOps_cons]; change runOps (post + 1) W₂a _ (post + 1) = _
          rw [runOps_cons, runOps_nil]; simp only [RealOp.eval_mul, ↓reduceIte]
        change runOps post W₂ [RealOp.const ((s ! : ℝ)⁻¹), RealOp.mul post sSum.2]
            (post + 1) = _
        have hs_lt : sSum.2 < post := hS.2.1
        have h2a_p : W₂a post = (s ! : ℝ)⁻¹ := by simp [W₂a]
        have h2a_s : W₂a sSum.2 = W₂ sSum.2 := by simp [W₂a, hs_lt.ne]
        rw [hstep, h2a_p, h2a_s, show W₂ sSum.2 = (ws.map W₁).sum from hS.2.2]
        have hmap : ws.map W₁ = permList.map fun π : Equiv.Perm (Fin s) ↦ T (idx ∘ π) := by
          simp only [ws, List.map_map]
          refine List.map_congr_left fun π _ ↦ ?_
          simp only [Function.comp_apply]
          dsimp only [W₁]
          rw [runOps_lt (by have := (e (idx ∘ π)).2; omega), hT]
        have hsum : (ws.map W₁).sum = ∑ π : Equiv.Perm (Fin s), T (idx ∘ π) := by
          rw [hmap, sum_map_toList]
        rw [hsum, symmetrizeTensor_apply]
      · have hlt := ihLt k (by omega)
        have hlt2 : prev.2 k < cur + sSum.1.length := by dsimp [cur, prev]; omega
        dsimp only [prev, cur, sSum] at hlt hlt2 ⊢
        rw [runOps_lt hlt2, runOps_lt hlt, ihVal k (by omega)]

private def emitTensorRotTerm (s n : ℕ) (e : (Fin s → Fin n) ≃ Fin (n ^ s))
    (wSymm : ℕ → ℕ) (idx : Fin s → Fin n) :
    ℕ → List (Fin s → Fin n) → List RealOp × List ℕ
  | _, [] => ([], [])
  | cur, j :: rest =>
    let wsU : List ℕ := (List.finRange s).map fun k ↦ n ^ s + ((idx k).1 * n + (j k).1)
    let p := emitProd cur wsU
    let cur' := cur + p.1.length
    let mulOp := RealOp.mul p.2 (wSymm (e j).1)
    let tail := emitTensorRotTerm s n e wSymm idx (cur' + 1) rest
    (p.1 ++ [mulOp] ++ tail.1, cur' :: tail.2)

private lemma emitTensorRotTerm_spec (s n : ℕ) (e : (Fin s → Fin n) ≃ Fin (n ^ s))
    (wSymm : ℕ → ℕ) (idx : Fin s → Fin n) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (S : (Fin s → Fin n) → ℝ) :
    ∀ (l : List (Fin s → Fin n)) (cur : ℕ) (tape : ℕ → ℝ),
      n ^ s + n * n ≤ cur →
      (∀ i : Fin n, ∀ j : Fin n, tape (n ^ s + (i.1 * n + j.1)) =
        (U : Matrix (Fin n) (Fin n) ℝ) i j) →
      (∀ j : Fin s → Fin n, wSymm (e j).1 < cur ∧ tape (wSymm (e j).1) = S j) →
      (emitTensorRotTerm s n e wSymm idx cur l).1.length ≤ l.length * (s + 2) ∧
      (∀ x ∈ (emitTensorRotTerm s n e wSymm idx cur l).2,
        x < cur + (emitTensorRotTerm s n e wSymm idx cur l).1.length) ∧
      ((emitTensorRotTerm s n e wSymm idx cur l).2.map
          (runOps cur tape (emitTensorRotTerm s n e wSymm idx cur l).1)).sum =
        (l.map fun j ↦ (∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) * S j).sum
  | [], _, _, _, _, _ => by simp [emitTensorRotTerm]
  | j :: rest, cur, tape, hcur, hU, hS => by
    let wsU : List ℕ := (List.finRange s).map fun k ↦ n ^ s + ((idx k).1 * n + (j k).1)
    have hwsU_lt : ∀ x ∈ wsU, x < cur := by
      intro x hx; simp only [wsU, List.mem_map] at hx; rcases hx with ⟨k, _, rfl⟩
      have h1 : (idx k).1 * n + (j k).1 < n * n := by nlinarith [(idx k).2, (j k).2]
      omega
    have hP := emitProd_spec cur wsU tape hwsU_lt
    let p := emitProd cur wsU
    let cur' := cur + p.1.length
    let W₁ := runOps cur tape p.1
    let W₂ := runOps cur' W₁ [RealOp.mul p.2 (wSymm (e j).1)]
    have htail := emitTensorRotTerm_spec s n e wSymm idx U S rest (cur' + 1) W₂
      (by dsimp [cur']; omega)
      (fun a b ↦ by
        have hlt : n ^ s + (a.1 * n + b.1) < cur := by
          have : a.1 * n + b.1 < n * n := by nlinarith [a.2, b.2]
          omega
        dsimp only [W₂, W₁]
        rw [runOps_lt (by dsimp [cur']; omega), runOps_lt hlt, hU a b])
      (fun j' ↦ ⟨lt_of_lt_of_le (hS j').1 (by dsimp [cur']; omega), by
        dsimp only [W₂, W₁]
        rw [runOps_lt (lt_of_lt_of_le (hS j').1 (by dsimp [cur']; omega)),
          runOps_lt (hS j').1, (hS j').2]⟩)
    refine ⟨?_, fun x hx ↦ ?_, ?_⟩
    · simp only [emitTensorRotTerm, List.length_append, List.length_cons, List.length_nil]
      have h1 : p.1.length ≤ s + 1 := by
        simpa [wsU, List.length_map, List.length_finRange] using hP.1
      have h2 := htail.1
      dsimp only [p, cur', wsU] at h1 h2 ⊢
      nlinarith
    · simp only [emitTensorRotTerm, List.mem_cons, List.length_append, List.length_cons,
        List.length_nil] at hx ⊢
      rcases hx with rfl | hx
      · omega
      · have h2 := htail.2.1 x hx; dsimp only [cur'] at h2; dsimp only [p, wsU] at h2 ⊢; omega
    · simp only [emitTensorRotTerm, List.map_cons, List.sum_cons]
      rw [runOps_append, runOps_append, List.length_append, List.length_singleton]
      have hhead : runOps (cur' + 1) W₂ (emitTensorRotTerm s n e wSymm idx (cur' + 1) rest).1
          cur' = (∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) * S j := by
        rw [runOps_lt (by omega)]
        dsimp only [W₂]
        rw [runOps_cons, runOps_nil]
        simp only [↓reduceIte, RealOp.eval_mul]
        dsimp only [W₁]
        rw [hP.2.2, runOps_lt (hS j).1, (hS j).2]
        have hmap : wsU.map tape =
            List.ofFn fun k : Fin s ↦ (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k) := by
          rw [List.ofFn_eq_map]
          simp only [wsU, List.map_map]
          exact List.map_congr_left fun k _ ↦ hU (idx k) (j k)
        rw [hmap, List.prod_ofFn]
      change runOps (cur' + 1) W₂ (emitTensorRotTerm s n e wSymm idx (cur' + 1) rest).1 cur' +
          ((emitTensorRotTerm s n e wSymm idx (cur' + 1) rest).2.map
            (runOps (cur' + 1) W₂ (emitTensorRotTerm s n e wSymm idx (cur' + 1) rest).1)).sum = _
      rw [hhead, htail.2.2]

private def emitTensorRot (s n : ℕ) (e : (Fin s → Fin n) ≃ Fin (n ^ s))
    (wSymm : ℕ → ℕ) (off : ℕ) : (m : ℕ) → (m ≤ n ^ s) → List RealOp × (ℕ → ℕ)
  | 0, _ => ([], fun _ ↦ 0)
  | m + 1, hm =>
    let prev := emitTensorRot s n e wSymm off m (by omega)
    let cur := off + prev.1.length
    let idxList := (Finset.univ : Finset (Fin s → Fin n)).toList
    let jRes := emitTensorRotTerm s n e wSymm (e.symm ⟨m, hm⟩) cur idxList
    let sSum := emitSum (cur + jRes.1.length) jRes.2
    (prev.1 ++ jRes.1 ++ sSum.1, fun k ↦ if k = m then sSum.2 else prev.2 k)

private lemma emitTensorRot_spec (s n : ℕ) (e : (Fin s → Fin n) ≃ Fin (n ^ s))
    (wSymm : ℕ → ℕ) (off : ℕ) (hoff : n ^ s + n * n ≤ off) (tape : ℕ → ℝ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (S : (Fin s → Fin n) → ℝ)
    (hU : ∀ i j : Fin n, tape (n ^ s + (i.1 * n + j.1)) = (U : Matrix (Fin n) (Fin n) ℝ) i j)
    (hS : ∀ j : Fin s → Fin n, wSymm (e j).1 < off ∧ tape (wSymm (e j).1) = S j) :
    ∀ (m : ℕ) (hm : m ≤ n ^ s),
      (emitTensorRot s n e wSymm off m hm).1.length ≤ m * (n ^ s * (s + 3) + 1) ∧
      (∀ k < m, (emitTensorRot s n e wSymm off m hm).2 k <
        off + (emitTensorRot s n e wSymm off m hm).1.length) ∧
      (∀ k, (hk : k < m) →
        runOps off tape (emitTensorRot s n e wSymm off m hm).1
          ((emitTensorRot s n e wSymm off m hm).2 k) =
          tensorModeAction U S (e.symm ⟨k, by omega⟩))
  | 0, _ => ⟨by simp [emitTensorRot], fun _ h ↦ by omega, fun _ h ↦ by omega⟩
  | m + 1, hm => by
    obtain ⟨ihLen, ihLt, ihVal⟩ := emitTensorRot_spec s n e wSymm off hoff tape U S hU hS m
      (by omega)
    let prev := emitTensorRot s n e wSymm off m (by omega)
    let cur := off + prev.1.length
    let W₁ := runOps off tape prev.1
    let idxList := (Finset.univ : Finset (Fin s → Fin n)).toList
    have hJ := emitTensorRotTerm_spec s n e wSymm (e.symm ⟨m, hm⟩) U S idxList cur W₁
      (by dsimp [cur]; omega)
      (fun a b ↦ by
        have hlt : n ^ s + (a.1 * n + b.1) < off := by
          have : a.1 * n + b.1 < n * n := by nlinarith [a.2, b.2]
          omega
        dsimp only [W₁]
        rw [runOps_lt hlt, hU a b])
      (fun j ↦ ⟨lt_of_lt_of_le (hS j).1 (by dsimp [cur]; omega), by
        dsimp only [W₁]; rw [runOps_lt (hS j).1, (hS j).2]⟩)
    let jRes := emitTensorRotTerm s n e wSymm (e.symm ⟨m, hm⟩) cur idxList
    have hSum := emitSum_spec (cur + jRes.1.length) jRes.2 (runOps cur W₁ jRes.1) hJ.2.1
    have hidxLen : idxList.length = n ^ s := by
      simp [idxList, Finset.length_toList]
    refine ⟨?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [emitTensorRot, List.length_append]
      have h1 := hJ.1; have h2 := hSum.1
      have hJ2 : jRes.2.length ≤ idxList.length := by
        have : ∀ (l : List (Fin s → Fin n)) c,
            (emitTensorRotTerm s n e wSymm (e.symm ⟨m, hm⟩) c l).2.length = l.length := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons _ _ ih => intro _; simp [emitTensorRotTerm, ih]
        rw [this]
      rw [hidxLen] at h1 hJ2
      dsimp only [prev, cur, jRes, idxList] at ihLen h1 h2 hJ2 ⊢
      nlinarith
    · dsimp only [emitTensorRot]; simp only [List.length_append]
      split_ifs with hkm
      · have hs1 := hSum.2.1
        dsimp only [cur, jRes, prev, idxList] at hs1; omega
      · have hlt := ihLt k (by omega); omega
    · dsimp only [emitTensorRot]
      rw [runOps_append, runOps_append, List.length_append, ← Nat.add_assoc]
      split_ifs with hkm
      · subst hkm
        rw [hSum.2.2, hJ.2.2, sum_map_toList, tensorModeAction_def]
      · have hlt := ihLt k (by omega)
        have hlt2 : prev.2 k < cur + jRes.1.length := by
          dsimp only [cur, prev] at hlt ⊢; omega
        dsimp only [prev, cur, jRes, idxList] at hlt hlt2 ⊢
        rw [runOps_lt hlt2, runOps_lt hlt, ihVal k (by omega)]

/-- Real-RAM circuit realizing `tensorBB20ReductionKernel s n` (symmetrization + Haar $O(n)$ mode
rotation) with `rHaar = [n]` and zero extra uniform/Gaussian draws. -/
def tensorSymmRotateCircuit (s n : ℕ) : RealCircuit (n ^ s) 0 0 [n] (n ^ s) :=
  let e : (Fin s → Fin n) ≃ Fin (n ^ s) := Fintype.equivFinOfCardEq (by simp)
  let off0 := n ^ s + n * n
  let symmRes := emitTensorSymm s n e off0 (n ^ s) le_rfl
  let rotRes := emitTensorRot s n e symmRes.2 (off0 + symmRes.1.length) (n ^ s) le_rfl
  { steps := symmRes.1 ++ rotRes.1
    outputs := fun i ↦ rotRes.2 i.1 }

theorem cost_tensorSymmRotateCircuit_le (s n : ℕ) :
    (tensorSymmRotateCircuit s n).cost ≤
      n ^ 3 + n ^ s * (s ! + n ^ s * (s + 3) + 4) := by
  let e : (Fin s → Fin n) ≃ Fin (n ^ s) := Fintype.equivFinOfCardEq (by simp)
  let off0 := n ^ s + n * n
  let U0 : HaarTape [n] := fun i ↦ (1 : Matrix.orthogonalGroup (Fin ([n][i.1])) ℝ)
  let W₀ := RealCircuit.initTape (fun _ : Fin (n ^ s) ↦ (0 : ℝ)) (Fin.elim0 : Fin 0 → ℝ)
    (Fin.elim0 : Fin 0 → ℝ) U0
  let symmRes := emitTensorSymm s n e off0 (n ^ s) le_rfl
  let W₁ := runOps off0 W₀ symmRes.1
  have hT : ∀ idx : Fin s → Fin n, W₀ (e idx).1 = 0 := fun idx ↦ by
    simp only [W₀, RealCircuit.initTape_eq, (e idx).2, ↓reduceDIte]
  have hSym := emitTensorSymm_spec s n e off0 (by dsimp [off0]; omega) W₀ (fun _ ↦ 0) hT
    (n ^ s) le_rfl
  have hU : ∀ i j : Fin n, W₁ (n ^ s + (i.1 * n + j.1)) =
      ((1 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j := fun i j ↦ by
    have hlt : n ^ s + (i.1 * n + j.1) < off0 := by
      have : i.1 * n + j.1 < n * n := by nlinarith [i.2, j.2]
      dsimp [off0]; omega
    dsimp only [W₁]
    rw [runOps_lt hlt]
    have ha1 : ¬ n ^ s + (i.1 * n + j.1) < n ^ s := by omega
    have hlt' : n ^ s + (i.1 * n + j.1) < n ^ s + n * n := hlt
    simp only [W₀, RealCircuit.initTape_eq, haarWireCount_cons, haarWireCount_nil, add_zero, ha1,
      ↓reduceDIte, hlt', Nat.add_sub_cancel_left]
    exact haarWireAt_singleton U0 i j
  have hRot := emitTensorRot_spec s n e symmRes.2 (off0 + symmRes.1.length)
    (by dsimp [off0]; omega) W₁ (1 : Matrix.orthogonalGroup (Fin n) ℝ) (fun _ ↦ 0) hU
    (fun j ↦ ⟨hSym.2.1 (e j).1 (e j).2, by
      have hv := hSym.2.2 (e j).1 (e j).2
      simpa [symmetrizeTensor_apply] using hv⟩)
    (n ^ s) le_rfl
  simp only [RealCircuit.cost_eq, tensorSymmRotateCircuit, List.length_append, add_zero,
    haarCost_singleton]
  have h1 := hSym.1
  have h2 := hRot.1
  dsimp only [symmRes, off0] at h1 h2 ⊢
  nlinarith

theorem toKernel_tensorSymmRotateCircuit (s n : ℕ) :
    (((tensorSymmRotateCircuit s n).toKernel.comap (tensorFlatEquiv s n)
        (tensorFlatEquiv s n).measurable).map (tensorFlatEquiv s n).symm) =
      tensorBB20ReductionKernel s n := by
  let e : (Fin s → Fin n) ≃ Fin (n ^ s) := Fintype.equivFinOfCardEq (by simp)
  ext1 T
  have hm_eval : Measurable fun rng : (Fin 0 → ℝ) × (Fin 0 → ℝ) × HaarTape [n] ↦
      (tensorSymmRotateCircuit s n).evalDet (tensorFlatEquiv s n T) rng.1 rng.2.1 rng.2.2 :=
    (measurable_evalDet _).comp (measurable_const.prodMk measurable_id)
  rw [ProbabilityTheory.Kernel.map_apply _ (tensorFlatEquiv s n).symm.measurable,
    ProbabilityTheory.Kernel.comap_apply, RealCircuit.toKernel_apply,
    tensorBB20ReductionKernel_apply,
    Measure.map_map (tensorFlatEquiv s n).symm.measurable hm_eval]
  let pick0 : HaarTape [n] → Matrix.orthogonalGroup (Fin n) ℝ := fun U ↦ U 0
  have hmp : MeasurePreserving
      (fun rng : (Fin 0 → ℝ) × (Fin 0 → ℝ) × HaarTape [n] ↦ pick0 rng.2.2)
      (RealCircuit.randMeasure 0 0 [n]) (orthogonalGroupProbMeasure n) := by
    have mpH : MeasurePreserving pick0 (haarTapeMeasure [n]) (orthogonalGroupProbMeasure n) :=
      MeasureTheory.measurePreserving_eval _ 0
    have hsnd : MeasurePreserving (fun rng : (Fin 0 → ℝ) × (Fin 0 → ℝ) × HaarTape [n] ↦ rng.2.2)
        (RealCircuit.randMeasure 0 0 [n]) (haarTapeMeasure [n]) :=
      MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd
    exact mpH.comp hsnd
  have hm_act : Measurable fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      tensorModeAction U (symmetrizeTensor T) :=
    (measurable_tensorModeAction_uncurry s n).comp (measurable_id.prodMk measurable_const)
  rw [← hmp.map_eq, Measure.map_map hm_act hmp.measurable]
  congr 1
  funext rng
  simp only [Function.comp_apply]
  let off0 := n ^ s + n * n
  let W₀ := RealCircuit.initTape (tensorFlatEquiv s n T) rng.1 rng.2.1 rng.2.2
  have hT : ∀ idx : Fin s → Fin n, W₀ (e idx).1 = T idx := fun idx ↦ by
    simp only [W₀, RealCircuit.initTape_eq, (e idx).2, ↓reduceDIte, Fin.eta]
    exact congrFun ((tensorFlatEquiv s n).symm_apply_apply T) idx
  have hSym := emitTensorSymm_spec s n e off0 (by dsimp [off0]; omega) W₀ T hT (n ^ s) le_rfl
  let symmRes := emitTensorSymm s n e off0 (n ^ s) le_rfl
  let W₁ := runOps off0 W₀ symmRes.1
  have hU : ∀ i j : Fin n, W₁ (n ^ s + (i.1 * n + j.1)) =
      (pick0 rng.2.2 : Matrix (Fin n) (Fin n) ℝ) i j := fun i j ↦ by
    have hlt : n ^ s + (i.1 * n + j.1) < off0 := by
      have : i.1 * n + j.1 < n * n := by nlinarith [i.2, j.2]
      dsimp [off0]; omega
    dsimp only [W₁]
    rw [runOps_lt hlt]
    have ha1 : ¬ n ^ s + (i.1 * n + j.1) < n ^ s := by omega
    have hlt' : n ^ s + (i.1 * n + j.1) < n ^ s + n * n := hlt
    simp only [W₀, RealCircuit.initTape_eq, haarWireCount_cons, haarWireCount_nil, add_zero, ha1,
      ↓reduceDIte, hlt', Nat.add_sub_cancel_left]
    exact haarWireAt_singleton rng.2.2 i j
  have hRot := emitTensorRot_spec s n e symmRes.2 (off0 + symmRes.1.length)
    (by dsimp [off0]; omega) W₁ (pick0 rng.2.2) (symmetrizeTensor T) hU
    (fun j ↦ ⟨hSym.2.1 (e j).1 (e j).2, by simpa using hSym.2.2 (e j).1 (e j).2⟩)
    (n ^ s) le_rfl
  funext idx
  change (tensorSymmRotateCircuit s n).evalDet (tensorFlatEquiv s n T) rng.1 rng.2.1 rng.2.2
      (e idx) = _
  simp only [RealCircuit.evalDet_eq, tensorSymmRotateCircuit, RealCircuit.totalIn_eq,
    haarWireCount_cons, haarWireCount_nil, add_zero]
  rw [runOps_append]
  simpa using hRot.2.2 (e idx).1 (e idx).2

/-! ### Concrete joint non-vacuity witness -/

/-- Non-vacuity witness: concrete non-degenerate parameters (`n = 2, d = 2, N = 1, T = 1, τ = 1`)
yield finite positive real-RAM costs and exact Markov-kernel equalities for both the Section 3.3
submatrix reduction and the Section 3.2 sparse phase retrieval reduction. -/
theorem realRAM_reductions_nonvacuous :
    0 < (submatrixReductionCircuit 2 1 1 1).cost ∧
      (((submatrixReductionCircuit 2 1 1 1).toKernel.comap (matrixFlatMeasurableEquiv 2)
          (matrixFlatMeasurableEquiv 2).measurable).map (matrixFlatMeasurableEquiv 2).symm) =
        submatrixReductionKernel 2 1 1 1 ∧
    0 < (sprReductionCircuit 1 1 1 2 2).cost ∧
      (((sprReductionCircuit 1 1 1 2 2).toKernel.comap (mslrDatasetEquiv 2 2)
          (mslrDatasetEquiv 2 2).measurable).map (mslrDatasetEquiv 2 2).symm) =
        mslrToGlmReductionKernel 2 2 (fun θ ↦ θ ^ 2) 1 1 1 :=
  ⟨cost_submatrixReductionCircuit_pos (by norm_num) 1 1 1,
    toKernel_submatrixReductionCircuit 2 1 1 1,
    by dsimp only [sprReductionCircuit, mslrToGlmReductionCircuit]
       exact RealCircuit.cost_replicateBlock_pos _ (by norm_num),
    toKernel_sprReductionCircuit 1 1 1 2 2⟩

end Papers.arxiv_2510_07250
