module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2504_12710.StatePrepAux

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Sard.LowDimension

/-!
# Circuit-Depth Lower Bounds for Qudit State Preparation (Section 4.1, Corollary 2)

This module formalizes the circuit-depth lower bounds of Section 4.1 (Corollary 2) of
arXiv:2504.12710 using both the parameter-counting method and the backward light-cone method,
combined with Sard's theorem (`TauCeti.Analysis.Calculus.Sard.LowDimension`) and the canonical
spherical Haar measure (`MeasureTheory.Measure.toSphere`).

## Main definitions

* `QuditGate.IsPhaseOrFixed` — gate predicate for diagonal phase gates `phaseGate θ` (including
  all `R_{d,z}` gates), a finite fixed single-qudit gate library `F`, and `SUM_d` gates.
* `quditStateHaarMeasure` — canonical additive Haar measure on `QuditState d n`, giving a nonzero
  finite spherical measure `toSphere` on the unit sphere `Metric.sphere (0 : QuditState d n) 1`.

## Main results

* `toSphere_eq_zero_of_differentiable_cone` — Sard-to-sphere null-set theorem: the intersection of
  the unit sphere with the range of a differentiable `ℝ`-cone map from strictly lower dimension has
  zero spherical Haar measure.
* `exists_lightCone_slice` — backward light-cone factorization: any depth-`D` circuit on `n + m`
  wires cleanly preparing `ψ` reduces to a circuit on `K = n * 2^D` wires of size `≤ n * (2^D - 1)`
  independent of `m`.
* `corollary2_counting_phaseGates` / `corollary2_lightCone_phaseGates` — Corollary 2 for `R_{d,z}`
  / diagonal phase gates + finite fixed gates + `SUM_d`: spherical measure zero whenever
  `D * (n + m) + 1 < 2 * d^(n - 1)` (counting: `Ω(d^(n - 1) / (n + m))`) or
  `n * 2^D < 2 * d^(n - 1)` simultaneously over all `m : ℕ` (light cone: `Ω(n log d)`).
* `corollary2_counting_arbitrarySingle` / `corollary2_lightCone_arbitrarySingle` — Corollary 2 for
  arbitrary single-qudit `U(d)` gates + `SUM_d`: spherical measure zero whenever
  `d^2 * D * (n + m) + 1 < d^n` (counting: `Ω(d^(n - 2) / (n + m))`) or
  `d^2 * n * 2^D < d^n` simultaneously over all `m : ℕ` (light cone: `Ω((n - 2) log d)`).
-/

namespace Papers.arxiv_2504_12710

open scoped BigOperators Matrix ComplexConjugate Pointwise
open MeasureTheory

public section

/-! ### 1. Canonical Spherical Haar Measure and Sard-to-Sphere Null-Set Bridge -/

/-- Canonical additive Haar measure on `QuditState d n`, defined via an `ℝ`-basis. -/
noncomputable def quditStateHaarMeasure (d n : ℕ) [NeZero d] : Measure (QuditState d n) :=
  (Module.finBasis ℝ (QuditState d n)).addHaar

theorem isAddHaarMeasure_quditStateHaarMeasure (d n : ℕ) [NeZero d] :
    (quditStateHaarMeasure d n).IsAddHaarMeasure :=
  isAddHaarMeasure_basis_addHaar _

theorem finrank_real_quditState (d n : ℕ) [NeZero d] :
    Module.finrank ℝ (QuditState d n) = 2 * d ^ n := by
  have h1 : Module.finrank ℝ (QuditState d n) =
      Module.finrank ℝ ((Fin n → ZMod d) → ℂ) :=
    (WithLp.linearEquiv 2 ℝ ((Fin n → ZMod d) → ℂ)).finrank_eq
  rw [h1, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Complex.finrank_real_complex, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

theorem toSphere_quditStateHaarMeasure_univ_ne_zero (d n : ℕ) [NeZero d] :
    (quditStateHaarMeasure d n).toSphere Set.univ ≠ 0 := by
  have : (quditStateHaarMeasure d n).IsAddHaarMeasure :=
    isAddHaarMeasure_quditStateHaarMeasure d n
  have hpos : 0 < Module.finrank ℝ (QuditState d n) := by
    rw [finrank_real_quditState]
    have : 0 < d ^ n := pow_pos (NeZero.pos d) n
    omega
  have : Nontrivial (QuditState d n) := Module.nontrivial_of_finrank_pos hpos
  exact fun h ↦ (Measure.toSphere_ne_zero (quditStateHaarMeasure d n))
    (Measure.measure_univ_eq_zero.mp h)

/-- **Sard-to-sphere null-set bridge**: if `f : E → F` is `ℝ`-differentiable with
`finrank ℝ E < finrank ℝ F` and the radial cone `(0, 1) • S` over `S ⊆ sphere 0 1` lies in
`Set.range f`, then `μ.toSphere S = 0` for every additive Haar measure `μ` on `F` (without
requiring `MeasurableSet S`). -/
theorem toSphere_eq_zero_of_differentiable_cone
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure]
    (f : E → F) (hf : Differentiable ℝ f)
    (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    (S : Set (Metric.sphere (0 : F) 1))
    (hcone : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : F) 1 → F) '' S) ⊆
      Set.range f) :
    μ.toSphere S = 0 := by
  have hrange0 : μ (Set.range f) = 0 :=
    hf.addHaar_range_eq_zero_of_finrank_lt_finrank μ hdim
  let r1 : Set.Ioi (0 : ℝ) := ⟨1, one_pos⟩
  let A : Set F := Subtype.val '' (homeomorphUnitSphereProd F ⁻¹' (S ×ˢ Set.Iio r1))
  have hA0 : μ A = 0 := by
    exact measure_mono_null (by
      rw [show A = Subtype.val '' (homeomorphUnitSphereProd F ⁻¹' (S ×ˢ Set.Iio r1)) from rfl]
      intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : F) 1 → F) '' S) := by
        rcases hx with ⟨y, hy, rfl⟩
        have hy1 : (homeomorphUnitSphereProd F y).1 ∈ S := hy.1
        have hy2 : ((homeomorphUnitSphereProd F y).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨(homeomorphUnitSphereProd F y).2.2, hy.2⟩
        have hmem := Set.smul_mem_smul hy2 (Set.mem_image_of_mem Subtype.val hy1)
        have hsmul : ((homeomorphUnitSphereProd F y).2 : ℝ) •
            ((homeomorphUnitSphereProd F y).1 : F) = (y : F) :=
          congrArg Subtype.val ((homeomorphUnitSphereProd F).symm_apply_apply y)
        rwa [hsmul] at hmem
      exact hcone hx') hrange0
  rcases exists_measurable_superset_of_null hA0 with ⟨T, hAT, hTm, hT0⟩
  let U : Set (Metric.sphere (0 : F) 1 × Set.Ioi (0 : ℝ)) :=
    (Subtype.val ∘ (homeomorphUnitSphereProd F).symm) ⁻¹' T
  have hsub : S ×ˢ Set.Iio r1 ⊆ U := by
    intro p hp
    have hp' : (homeomorphUnitSphereProd F).symm p ∈
        homeomorphUnitSphereProd F ⁻¹' (S ×ˢ Set.Iio r1) := by
      simpa using hp
    exact hAT ⟨(homeomorphUnitSphereProd F).symm p, hp', rfl⟩
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (E := F) (μ := μ)
  have hUm : MeasurableSet U :=
    hTm.preimage
      (continuous_subtype_val.measurable.comp (homeomorphUnitSphereProd F).symm.measurable)
  have hU0 : (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ F - 1))) U = 0 := by
    rw [← hmp.measure_preimage hUm.nullMeasurableSet]
    have hpre : homeomorphUnitSphereProd F ⁻¹' U = Subtype.val ⁻¹' T := by
      ext y; simp [U]
    rw [hpre]
    have hme : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set F) → F) :=
      MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl
    rw [hme.comap_apply]
    exact measure_mono_null (Set.image_preimage_subset _ _) hT0
  have hprod0 : (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ F - 1)))
      (S ×ˢ Set.Iio r1) = 0 :=
    measure_mono_null hsub hU0
  rw [Measure.prod_prod] at hprod0
  have hIio_ne : Measure.volumeIoiPow (Module.finrank ℝ F - 1) (Set.Iio r1) ≠ 0 := by
    rw [Measure.volumeIoiPow_apply_Iio]
    have hpos : (0 : ℝ) < (r1.1 ^ (Module.finrank ℝ F - 1 + 1)) /
        (((Module.finrank ℝ F - 1 : ℕ) : ℝ) + 1) := by
      have : r1.1 = 1 := rfl
      rw [this, one_pow]
      positivity
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  exact (mul_eq_zero.mp hprod0).resolve_right hIio_ne

/-! ### 2. Backward Light-Cone Factorization & Wire-Count Reduction -/

private theorem quditLayer_ext {d N : ℕ} [NeZero d] {L₁ L₂ : QuditLayer d N}
    (h : L₁.gates = L₂.gates) : L₁ = L₂ := by
  cases L₁; cases L₂; congr

/-- Total wire support of a layer `L`. -/
private def layerWireSupport {d N : ℕ} [NeZero d] (L : QuditLayer d N) : Finset (Fin N) :=
  L.gates.foldr (fun g s ↦ g.support ∪ s) ∅

private theorem mem_layerWireSupport_iff {d N : ℕ} [NeZero d] (L : QuditLayer d N) (w : Fin N) :
    w ∈ layerWireSupport L ↔ ∃ g ∈ L.gates, w ∈ g.support := by
  have haux : ∀ gs : List (QuditGate d N),
      w ∈ gs.foldr (fun g s ↦ g.support ∪ s) ∅ ↔ ∃ g ∈ gs, w ∈ g.support := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih => simp [ih]
  exact haux L.gates

private theorem gate_support_nonempty {d N : ℕ} [NeZero d] (g : QuditGate d N) :
    g.support.Nonempty := by
  cases g with
  | single w _ => exact ⟨w, by simp⟩
  | sum c _ _ => exact ⟨c, by simp⟩

private theorem gate_support_card_le_two {d N : ℕ} [NeZero d] (g : QuditGate d N) :
    g.support.card ≤ 2 := by
  cases g with
  | single _ _ => simp
  | sum c t _ =>
    rw [QuditGate.support_sum]
    exact le_trans (Finset.card_insert_le _ _) (by simp)

private theorem layer_gates_length_le {d N : ℕ} [NeZero d] (L : QuditLayer d N) :
    L.gates.length ≤ N := by
  classical
  have hlen : ∀ (gs : List (QuditGate d N)),
      gs.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) →
      gs.length ≤ (gs.foldr (fun (g : QuditGate d N) s ↦ g.support ∪ s)
        (∅ : Finset (Fin N))).card := by
    intro gs hpw
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have hpw' := List.pairwise_cons.mp hpw
      have hdisj : Disjoint g.support
          (gs.foldr (fun (g' : QuditGate d N) s ↦ g'.support ∪ s) (∅ : Finset (Fin N))) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have : ∃ g' ∈ gs, w ∈ g'.support := by
          clear hpw hpw' ih hw1
          induction gs with
          | nil => simp at hw2
          | cons g' gs' ih' =>
            simp only [List.foldr_cons, Finset.mem_union] at hw2
            rcases hw2 with h | h
            · exact ⟨g', List.mem_cons_self, h⟩
            · rcases ih' h with ⟨g'', hg'', hw''⟩
              exact ⟨g'', List.mem_cons_of_mem _ hg'', hw''⟩
        rcases this with ⟨g', hg', hwg'⟩
        exact Finset.disjoint_left.mp (hpw'.1 g' hg') hw1 hwg'
      rw [List.length_cons, List.foldr_cons, Finset.card_union_of_disjoint hdisj]
      have hpos : 1 ≤ g.support.card := Finset.card_pos.mpr (gate_support_nonempty g)
      have := ih hpw'.2
      omega
  have h1 := hlen L.gates L.disjoint
  have h2 : (L.gates.foldr (fun (g : QuditGate d N) s ↦ g.support ∪ s)
      (∅ : Finset (Fin N))).card ≤ N := by
    calc (L.gates.foldr (fun (g : QuditGate d N) s ↦ g.support ∪ s) (∅ : Finset (Fin N))).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := Fintype.card_fin N
  omega

/-- Every depth-`D` circuit on `N` wires has at most `D * N` gates. -/
theorem circuit_size_le_depth_mul {d N : ℕ} [NeZero d] (C : QuditCircuit d N) :
    QuditCircuit.size C ≤ QuditCircuit.depth C * N := by
  induction C with
  | nil => simp
  | cons L C ih =>
    simp only [QuditCircuit.size_cons, QuditCircuit.depth_cons]
    have hL := layer_gates_length_le L
    have : (QuditCircuit.depth C + 1) * N = QuditCircuit.depth C * N + N := by ring
    omega

/-- Splitting a parallel layer `L` by a predicate `p` on gates commutes and preserves evaluation:
`L.eval = (filter ¬p).eval * (filter p).eval`. -/
private theorem layer_split_eval {d N : ℕ} [NeZero d] (L : QuditLayer d N)
    (p : QuditGate d N → Bool) :
    let Lin : QuditLayer d N := ⟨L.gates.filter p, L.disjoint.filter p⟩
    let Lout : QuditLayer d N := ⟨L.gates.filter (fun g ↦ !p g), L.disjoint.filter _⟩
    L.eval = Lout.eval * Lin.eval := by
  rcases L with ⟨gs, hpw⟩
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hpw' := List.pairwise_cons.mp hpw
    have hcomm_gs : ∀ (l : List (QuditGate d N))
        (hl : l.Pairwise fun g₁ g₂ ↦ Disjoint g₁.support g₂.support),
        (∀ g' ∈ l, Disjoint g.support g'.support) →
        g.eval * (QuditLayer.mk l hl).eval = (QuditLayer.mk l hl).eval * g.eval := by
      intro l hl hdisj
      induction l with
      | nil => simp
      | cons g' gs' ih' =>
        have hl' := List.pairwise_cons.mp hl
        rw [QuditLayer.eval_gates_cons, ← mul_assoc,
          ih' hl'.2 (fun x hx ↦ hdisj x (List.mem_cons_of_mem _ hx)), mul_assoc,
          QuditGate.eval_comm_of_disjoint (hdisj g' List.mem_cons_self), ← mul_assoc]
    dsimp only
    rw [QuditLayer.eval_gates_cons]
    have ih' := ih hpw'.2
    cases hpg : p g
    · -- `p g = false`: `g` goes to `Lout`
      have hin : (g :: gs).filter p = gs.filter p := by simp [hpg]
      have hout : (g :: gs).filter (fun g' ↦ !p g') = g :: gs.filter (fun g' ↦ !p g') := by
        simp [hpg]
      have heq_in : (⟨(g :: gs).filter p, hpw.filter p⟩ : QuditLayer d N).eval =
          (⟨gs.filter p, hpw'.2.filter p⟩ : QuditLayer d N).eval := by
        congr 1; exact quditLayer_ext hin
      have heq_out : (⟨(g :: gs).filter (fun g' ↦ !p g'), hpw.filter _⟩ : QuditLayer d N).eval =
          (⟨gs.filter (fun g' ↦ !p g'), hpw'.2.filter _⟩ : QuditLayer d N).eval * g.eval := by
        have hmk : (⟨(g :: gs).filter (fun g' ↦ !p g'), hpw.filter _⟩ : QuditLayer d N) =
            ⟨g :: gs.filter (fun g' ↦ !p g'), by rw [← hout]; exact hpw.filter _⟩ :=
          quditLayer_ext hout
        rw [hmk, QuditLayer.eval_gates_cons]
      rw [heq_in, heq_out, ih', mul_assoc, ← hcomm_gs (gs.filter p) (hpw'.2.filter p) (fun g' hg' ↦
        hpw'.1 g' (List.mem_of_mem_filter hg')), ← mul_assoc]
    · -- `p g = true`: `g` goes to `Lin`
      have hin : (g :: gs).filter p = g :: gs.filter p := by simp [hpg]
      have hout : (g :: gs).filter (fun g' ↦ !p g') = gs.filter (fun g' ↦ !p g') := by simp [hpg]
      have heq_out : (⟨(g :: gs).filter (fun g' ↦ !p g'), hpw.filter _⟩ : QuditLayer d N).eval =
          (⟨gs.filter (fun g' ↦ !p g'), hpw'.2.filter _⟩ : QuditLayer d N).eval := by
        congr 1; exact quditLayer_ext hout
      have heq_in : (⟨(g :: gs).filter p, hpw.filter p⟩ : QuditLayer d N).eval =
          (⟨gs.filter p, hpw'.2.filter p⟩ : QuditLayer d N).eval * g.eval := by
        have hmk : (⟨(g :: gs).filter p, hpw.filter p⟩ : QuditLayer d N) =
            ⟨g :: gs.filter p, by rw [← hin]; exact hpw.filter p⟩ :=
          quditLayer_ext hin
        rw [hmk, QuditLayer.eval_gates_cons]
      rw [heq_out, heq_in, ih', mul_assoc]

/-- Two circuits whose gate supports are pairwise disjoint commute in unitary evaluation. -/
private theorem circuit_eval_comm_of_disjoint {d N : ℕ} [NeZero d]
    (C₁ C₂ : QuditCircuit d N) (S₁ S₂ : Finset (Fin N)) (hdisj : Disjoint S₁ S₂)
    (h₁ : ∀ L ∈ C₁, ∀ g ∈ L.gates, g.support ⊆ S₁)
    (h₂ : ∀ L ∈ C₂, ∀ g ∈ L.gates, g.support ⊆ S₂) :
    C₁.eval * C₂.eval = C₂.eval * C₁.eval := by
  have hgate_layer : ∀ (g : QuditGate d N) (L : QuditLayer d N),
      (∀ g' ∈ L.gates, Disjoint g.support g'.support) → g.eval * L.eval = L.eval * g.eval := by
    intro g L hgL
    rcases L with ⟨gs, hpw⟩
    induction gs with
    | nil => simp
    | cons g' gs ih =>
      have hpw' := List.pairwise_cons.mp hpw
      rw [QuditLayer.eval_gates_cons, ← mul_assoc,
        ih hpw'.2 (fun x hx ↦ hgL x (List.mem_cons_of_mem _ hx)), mul_assoc,
        QuditGate.eval_comm_of_disjoint (hgL g' List.mem_cons_self), ← mul_assoc]
  have hlayer_layer : ∀ (L₁ L₂ : QuditLayer d N),
      (∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, Disjoint g₁.support g₂.support) →
      L₁.eval * L₂.eval = L₂.eval * L₁.eval := by
    intro L₁ L₂ h12
    rcases L₁ with ⟨gs₁, hpw₁⟩
    induction gs₁ with
    | nil => simp
    | cons g₁ gs₁ ih =>
      have hpw₁' := List.pairwise_cons.mp hpw₁
      rw [QuditLayer.eval_gates_cons, mul_assoc,
        hgate_layer g₁ L₂ (fun g₂ hg₂ ↦ h12 g₁ List.mem_cons_self g₂ hg₂), ← mul_assoc,
        ih hpw₁'.2 (fun x hx g₂ hg₂ ↦ h12 x (List.mem_cons_of_mem _ hx) g₂ hg₂), mul_assoc]
  have hlayer_circ : ∀ (L₁ : QuditLayer d N) (C : QuditCircuit d N),
      (∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C, ∀ g₂ ∈ L₂.gates, Disjoint g₁.support g₂.support) →
      L₁.eval * C.eval = C.eval * L₁.eval := by
    intro L₁ C hLC
    induction C with
    | nil => simp
    | cons L₂ C ih =>
      rw [QuditCircuit.eval_cons, ← mul_assoc,
        ih (fun g₁ hg₁ L' hL' g₂ hg₂ ↦ hLC g₁ hg₁ L' (List.mem_cons_of_mem _ hL') g₂ hg₂),
        mul_assoc, hlayer_layer L₁ L₂ (fun g₁ hg₁ g₂ hg₂ ↦ hLC g₁ hg₁ L₂ List.mem_cons_self g₂ hg₂),
        ← mul_assoc]
  induction C₁ with
  | nil => simp
  | cons L₁ C₁ ih =>
    rw [QuditCircuit.eval_cons, mul_assoc,
      hlayer_circ L₁ C₂ (fun g₁ hg₁ L₂ hL₂ g₂ hg₂ ↦
        hdisj.mono (h₁ L₁ List.mem_cons_self g₁ hg₁) (h₂ L₂ hL₂ g₂ hg₂)),
      ← mul_assoc, ih (fun L hL g hg ↦ h₁ L (List.mem_cons_of_mem _ hL) g hg), mul_assoc]

/-- **Backward light-cone factorization**: for any circuit `C : QuditCircuit d N` and target wire
set `S`, `C.eval = C_out.eval * C_cone.eval` where `C_out` acts strictly outside `S`, `C_cone` is
supported in an active wire set `S₀ ⊇ S` with `S₀.card ≤ S.card * 2^C.depth`,
`C_cone.size ≤ S.card * (2^C.depth - 1)`, and every gate of `C_cone` belongs to `C`. -/
theorem exists_backward_lightCone {d N : ℕ} [NeZero d] (C : QuditCircuit d N)
    (P : QuditGate d N → Prop) (hP : QuditCircuit.AllGates P C) (S : Finset (Fin N)) :
    ∃ (S₀ : Finset (Fin N)) (C_cone C_out : QuditCircuit d N),
      S ⊆ S₀ ∧
      S₀.card ≤ S.card * 2 ^ QuditCircuit.depth C ∧
      QuditCircuit.size C_cone ≤ S.card * (2 ^ QuditCircuit.depth C - 1) ∧
      QuditCircuit.AllGates P C_cone ∧
      (∀ L ∈ C_cone, ∀ g ∈ L.gates, g.support ⊆ S₀) ∧
      (∀ L ∈ C_out, ∀ g ∈ L.gates, Disjoint g.support S) ∧
      C.eval = C_out.eval * C_cone.eval := by
  classical
  induction C using List.reverseRecOn generalizing S with
  | nil =>
    exact ⟨S, [], [], Finset.Subset.refl _, by simp, by simp,
      QuditCircuit.allGates_nil P, fun _ hL ↦ by simp at hL, fun _ hL ↦ by simp at hL, by simp⟩
  | append_singleton C L ih =>
    have hPC : QuditCircuit.AllGates P C := (QuditCircuit.allGates_iff P C).mpr fun L' hL' g hg ↦
      (QuditCircuit.allGates_iff P (C ++ [L])).mp hP L' (List.mem_append_left _ hL') g hg
    have hPL : ∀ g ∈ L.gates, P g := fun g hg ↦
      (QuditCircuit.allGates_iff P (C ++ [L])).mp hP L
        (List.mem_append_right _ List.mem_cons_self) g hg
    let pred : QuditGate d N → Bool := fun g ↦ decide (¬ Disjoint g.support S)
    let Lin : QuditLayer d N := ⟨L.gates.filter pred, L.disjoint.filter pred⟩
    let Lout : QuditLayer d N := ⟨L.gates.filter (fun g ↦ !pred g), L.disjoint.filter _⟩
    let S' : Finset (Fin N) := S ∪ layerWireSupport Lin
    have hLin_len_and_S' : Lin.gates.length ≤ S.card ∧ S'.card ≤ 2 * S.card := by
      have hboth : ∀ (gs : List (QuditGate d N)),
          gs.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) →
          (∀ g ∈ gs, ¬ Disjoint g.support S) →
          gs.length ≤ (S ∩ gs.foldr (fun g s ↦ g.support ∪ s) ∅).card ∧
          (S ∪ gs.foldr (fun g s ↦ g.support ∪ s) ∅).card ≤ S.card + gs.length := by
        intro gs hpw hmeet
        induction gs with
        | nil => simp
        | cons g gs ihg =>
          have hpw' := List.pairwise_cons.mp hpw
          have ih' := ihg hpw'.2 (fun g' hg' ↦ hmeet g' (List.mem_cons_of_mem _ hg'))
          have hdisj_g : Disjoint g.support (gs.foldr (fun g' s ↦ g'.support ∪ s) ∅) := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            have hmem : ∃ g' ∈ gs, w ∈ g'.support := by
              clear hpw hpw' ihg ih' hmeet hw1
              induction gs with
              | nil => simp at hw2
              | cons g' gs' ihs =>
                simp only [List.foldr_cons, Finset.mem_union] at hw2
                rcases hw2 with h | h
                · exact ⟨g', List.mem_cons_self, h⟩
                · rcases ihs h with ⟨g'', hg'', hw''⟩
                  exact ⟨g'', List.mem_cons_of_mem _ hg'', hw''⟩
            rcases hmem with ⟨g', hg', hwg'⟩
            exact Finset.disjoint_left.mp (hpw'.1 g' hg') hw1 hwg'
          have hmeet_g : (S ∩ g.support).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            exact hmeet g List.mem_cons_self (Finset.disjoint_iff_inter_eq_empty.mpr (by
              rw [Finset.inter_comm]; exact hemp))
          have h1 : (g :: gs).length ≤ (S ∩ (g :: gs).foldr (fun g s ↦ g.support ∪ s) ∅).card := by
            rw [List.length_cons, List.foldr_cons, Finset.inter_union_distrib_left,
              Finset.card_union_of_disjoint
                (hdisj_g.mono Finset.inter_subset_right Finset.inter_subset_right)]
            have hpos : 1 ≤ (S ∩ g.support).card := Finset.card_pos.mpr hmeet_g
            omega
          have h2 : (S ∪ (g :: gs).foldr (fun g s ↦ g.support ∪ s) ∅).card ≤
              S.card + (g :: gs).length := by
            rw [List.length_cons, List.foldr_cons, Finset.union_left_comm]
            have hcard_u := Finset.card_union_add_card_inter g.support
              (S ∪ gs.foldr (fun g s ↦ g.support ∪ s) ∅)
            have hle2 : g.support.card ≤ 2 := gate_support_card_le_two g
            have hinter1 : 1 ≤ (g.support ∩ (S ∪ gs.foldr (fun g s ↦ g.support ∪ s) ∅)).card := by
              rcases hmeet_g with ⟨w, hw⟩
              rw [Finset.mem_inter] at hw
              exact Finset.card_pos.mpr
                ⟨w, Finset.mem_inter.mpr ⟨hw.2, Finset.mem_union_left _ hw.1⟩⟩
            omega
          exact ⟨h1, h2⟩
      have hres := hboth Lin.gates Lin.disjoint fun g hg ↦ by
        have := (List.mem_filter.mp hg).2
        simpa [pred] using this
      have hle_S : (S ∩ Lin.gates.foldr (fun g s ↦ g.support ∪ s) ∅).card ≤ S.card :=
        Finset.card_le_card Finset.inter_subset_left
      exact ⟨le_trans hres.1 hle_S, by change (S ∪ Lin.gates.foldr _ ∅).card ≤ _; omega⟩
    rcases ih hPC S' with
      ⟨S₀, C_cone, C_out, hS'_sub, hS₀_card, hcone_size, hcone_P, hcone_supp, hout_disj, heval⟩
    refine ⟨S₀, C_cone ++ [Lin], C_out ++ [Lout],
      Finset.Subset.trans Finset.subset_union_left hS'_sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [QuditCircuit.depth_append, QuditCircuit.depth_cons, QuditCircuit.depth_nil]
      calc S₀.card ≤ S'.card * 2 ^ QuditCircuit.depth C := hS₀_card
        _ ≤ (2 * S.card) * 2 ^ QuditCircuit.depth C := Nat.mul_le_mul_right _ hLin_len_and_S'.2
        _ = S.card * 2 ^ (QuditCircuit.depth C + 1) := by rw [pow_succ]; ring
    · simp only [QuditCircuit.size_append, QuditCircuit.size_cons, QuditCircuit.size_nil,
        QuditCircuit.depth_append, QuditCircuit.depth_cons, QuditCircuit.depth_nil, add_zero,
        zero_add]
      have hpow1 : 1 ≤ 2 ^ QuditCircuit.depth C := Nat.one_le_pow _ _ (by omega)
      have h1 : QuditCircuit.size C_cone ≤ (2 * S.card) * (2 ^ QuditCircuit.depth C - 1) :=
        le_trans hcone_size (Nat.mul_le_mul_right _ hLin_len_and_S'.2)
      have h2 : (2 * S.card) * (2 ^ QuditCircuit.depth C - 1) + S.card =
          S.card * (2 ^ (QuditCircuit.depth C + 1) - 1) := by
        zify [hpow1, Nat.one_le_pow (QuditCircuit.depth C + 1) 2 (by omega)]
        rw [pow_succ]; ring
      omega
    · refine QuditCircuit.allGates_append hcone_P ((QuditCircuit.allGates_iff P [Lin]).mpr ?_)
      intro L' hL' g hg
      simp only [List.mem_singleton] at hL'; subst hL'
      exact hPL g (List.mem_of_mem_filter hg)
    · intro L' hL' g hg
      rcases List.mem_append.mp hL' with h1 | h2
      · exact hcone_supp L' h1 g hg
      · simp only [List.mem_singleton] at h2; subst h2
        refine Finset.Subset.trans (fun w hw ↦ ?_) hS'_sub
        exact Finset.mem_union_right S ((mem_layerWireSupport_iff Lin w).mpr ⟨g, hg, hw⟩)
    · intro L' hL' g hg
      rcases List.mem_append.mp hL' with h1 | h2
      · exact Finset.disjoint_of_subset_right Finset.subset_union_left (hout_disj L' h1 g hg)
      · simp only [List.mem_singleton] at h2; subst h2
        have hp := (List.mem_filter.mp hg).2
        simpa [pred] using hp
    · have hLsplit : L.eval = Lout.eval * Lin.eval := layer_split_eval L pred
      have hcomm : Lin.eval * C_out.eval = C_out.eval * Lin.eval := by
        have h := circuit_eval_comm_of_disjoint [Lin] C_out S' S'ᶜ disjoint_compl_right
          (fun L' hL' g hg ↦ by
            simp only [List.mem_singleton] at hL'; subst hL'
            intro w hw
            exact Finset.mem_union_right S ((mem_layerWireSupport_iff Lin w).mpr ⟨g, hg, hw⟩))
          (fun L' hL' g hg ↦ by
            rw [Finset.subset_compl_iff_disjoint_right]
            exact hout_disj L' hL' g hg)
        simpa only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul] using h
      simp only [QuditCircuit.eval_append, QuditCircuit.eval_cons, QuditCircuit.eval_nil,
        one_mul, heval, hLsplit]
      calc Lout.eval * Lin.eval * (C_out.eval * C_cone.eval)
          = Lout.eval * (Lin.eval * C_out.eval) * C_cone.eval := by simp only [mul_assoc]
        _ = Lout.eval * (C_out.eval * Lin.eval) * C_cone.eval := by rw [hcomm]
        _ = Lout.eval * C_out.eval * (Lin.eval * C_cone.eval) := by simp only [mul_assoc]

/-- Combine data string `x : Fin n → ZMod d` and ancilla string `a : Fin m → ZMod d`. -/
def combineDataAnc {d n m : ℕ} (x : Fin n → ZMod d) (a : Fin m → ZMod d) :
    Fin (n + m) → ZMod d :=
  fun i ↦ if h : i.1 < n then x ⟨i.1, h⟩ else a ⟨i.1 - n, by omega⟩

/-- Pull a circuit supported strictly inside `Set.range f` back along `f : Fin k ↪ Fin N`. -/
private noncomputable def pullCircuitAlong {d k N : ℕ} [NeZero d] (f : Fin k ↪ Fin N)
    (C : QuditCircuit d N) (hsupp : ∀ L ∈ C, ∀ g ∈ L.gates, ∀ w ∈ g.support, w ∈ Set.range f) :
    { C₀ : QuditCircuit d k //
      liftCircuit f C₀ = C ∧
      QuditCircuit.size C₀ = QuditCircuit.size C ∧
      ∀ L₀ ∈ C₀, ∀ g₀ ∈ L₀.gates, ∃ L ∈ C, ∃ g ∈ L.gates, liftGate f g₀ = g } := by
  classical
  have hgate : ∀ (g : QuditGate d N), (∀ w ∈ g.support, w ∈ Set.range f) →
      { g₀ : QuditGate d k // liftGate f g₀ = g } := fun g hg ↦
    match g with
    | QuditGate.single w U =>
      let hw : ∃ j : Fin k, f j = w := hg w (by simp)
      ⟨QuditGate.single hw.choose U, by rw [liftGate_single, hw.choose_spec]⟩
    | QuditGate.sum c t hne =>
      let hc : ∃ j : Fin k, f j = c := hg c (by simp)
      let ht : ∃ j : Fin k, f j = t := hg t (by simp)
      ⟨QuditGate.sum hc.choose ht.choose
        (fun h ↦ hne (by rw [← hc.choose_spec, ← ht.choose_spec, h])),
        by rw [liftGate_sum]; simp only [hc.choose_spec, ht.choose_spec]⟩
  have hlayer : ∀ (L : QuditLayer d N), (∀ g ∈ L.gates, ∀ w ∈ g.support, w ∈ Set.range f) →
      { L₀ : QuditLayer d k // liftLayer f L₀ = L ∧ L₀.gates.length = L.gates.length } := by
    intro L hL
    let gs₀ : List (QuditGate d k) := L.gates.attach.map fun ⟨g, hg⟩ ↦ (hgate g (hL g hg)).1
    have hmap : gs₀.map (liftGate f) = L.gates := by
      simp only [gs₀, List.map_map]
      have hcongr : L.gates.attach.map (liftGate f ∘ fun x ↦ (hgate x.1 (hL x.1 x.2)).1) =
          L.gates.attach.map (fun x ↦ id x.1) :=
        List.map_congr_left fun ⟨g, hg⟩ _ ↦ (hgate g (hL g hg)).2
      rw [hcongr, List.attach_map_val, List.map_id]
    have hdisj₀ : gs₀.Pairwise fun g₁ g₂ ↦ Disjoint g₁.support g₂.support := by
      have hp : (gs₀.map (liftGate f)).Pairwise fun g₁ g₂ ↦ Disjoint g₁.support g₂.support := by
        rw [hmap]; exact L.disjoint
      rw [List.pairwise_map] at hp
      exact hp.imp fun h ↦ by simpa only [support_liftGate, Finset.disjoint_map] using h
    refine ⟨⟨gs₀, hdisj₀⟩, quditLayer_ext (by rw [liftLayer_gates, hmap]), by simp [gs₀]⟩
  induction C with
  | nil => exact ⟨[], liftCircuit_nil f, by simp, fun _ h ↦ by simp at h⟩
  | cons L C ih =>
    have hL : ∀ g ∈ L.gates, ∀ w ∈ g.support, w ∈ Set.range f :=
      hsupp L List.mem_cons_self
    have hC : ∀ L' ∈ C, ∀ g ∈ L'.gates, ∀ w ∈ g.support, w ∈ Set.range f :=
      fun L' hL' ↦ hsupp L' (List.mem_cons_of_mem _ hL')
    let L₀ := hlayer L hL
    let C₀ := ih hC
    refine ⟨L₀.1 :: C₀.1, ?_, ?_, ?_⟩
    · rw [liftCircuit_cons, L₀.2.1, C₀.2.1]
    · simp only [QuditCircuit.size_cons, L₀.2.2, C₀.2.2.1]
    · intro L' hL' g' hg'
      rcases List.mem_cons.mp hL' with rfl | hmem
      · refine ⟨L, List.mem_cons_self, liftGate f g', ?_, rfl⟩
        rw [← L₀.2.1, liftLayer_gates]
        exact List.mem_map.mpr ⟨g', hg', rfl⟩
      · rcases C₀.2.2.2 L' hmem g' hg' with ⟨L'', hL'', g'', hg'', heq⟩
        exact ⟨L'', List.mem_cons_of_mem _ hL'', g'', hg'', heq⟩

/-- Gate predicate requiring every single-qudit gate to satisfy `P` (and allowing all `SUM_d`). -/
def QuditGate.SingleSatisfies {d N : ℕ} [NeZero d]
    (P : Matrix.unitaryGroup (ZMod d) ℂ → Prop) : QuditGate d N → Prop
  | QuditGate.single _ U => P U
  | QuditGate.sum _ _ _ => True

theorem QuditGate.singleSatisfies_single {d N : ℕ} [NeZero d]
    (P : Matrix.unitaryGroup (ZMod d) ℂ → Prop) (w : Fin N)
    (U : Matrix.unitaryGroup (ZMod d) ℂ) :
    QuditGate.SingleSatisfies P (QuditGate.single w U : QuditGate d N) ↔ P U := by
  simp only [QuditGate.SingleSatisfies]

theorem QuditGate.singleSatisfies_sum {d N : ℕ} [NeZero d]
    (P : Matrix.unitaryGroup (ZMod d) ℂ → Prop) (c t : Fin N) (hne : c ≠ t) :
    QuditGate.SingleSatisfies P (QuditGate.sum c t hne : QuditGate d N) := by
  simp only [QuditGate.SingleSatisfies]

/-- **Light-cone slicing theorem (m-independent wire reduction)**:
If `C : QuditCircuit d (n + m)` of depth `D` cleanly prepares a unit state `ψ : QuditState d n`,
then there exist a circuit `C'` on `K = n * 2^D` wires (`n ≤ K`) with `size C' ≤ n * (2^D - 1)`
(using only gates from the same single-qudit library), an ancilla string
`b₀ : Fin (K - n) → ZMod d`, and a scalar `c : ℂ` such that
`ψ x = c * (C'.eval |0⟩) (combineDataAnc x b₀)` for all `x`. -/
theorem exists_lightCone_slice {d n m D : ℕ} [NeZero d]
    (C : QuditCircuit d (n + m)) (hD : QuditCircuit.depth C ≤ D)
    (P : Matrix.unitaryGroup (ZMod d) ℂ → Prop)
    (hP : QuditCircuit.AllGates (QuditGate.SingleSatisfies P) C)
    (ψ : QuditState d n) (hψ : ‖ψ‖ = 1) (hPrep : PreparesStateOnData C ψ) :
    let K := n * 2 ^ D
    ∃ (C' : QuditCircuit d K) (b₀ : Fin (K - n) → ZMod d) (c : ℂ),
      QuditCircuit.size C' ≤ n * (2 ^ D - 1) ∧
      QuditCircuit.AllGates (QuditGate.SingleSatisfies P) C' ∧
      ∀ x : Fin n → ZMod d,
        ψ.ofLp x = c * (Cslib.Quantum.unitaryEquiv C'.eval (Cslib.Quantum.ket 0)).ofLp
          (fun i : Fin K ↦
            if h : i.1 < n then x ⟨i.1, h⟩ else b₀ ⟨i.1 - n, by omega⟩) := by
  classical
  intro K
  have hpow_le : 2 ^ QuditCircuit.depth C ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) hD
  have hn_le_K : n ≤ K := Nat.le_mul_of_pos_right n (Nat.two_pow_pos D)
  let dataWires : Finset (Fin (n + m)) := Finset.univ.filter fun i ↦ i.1 < n
  have hdata_card : dataWires.card = n := by
    have hbij : dataWires.card = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    rw [hbij, Finset.card_fin]
  rcases exists_backward_lightCone C _ hP dataWires with
    ⟨S₀, C_cone, C_out, hdata_sub, hS₀_card, hcone_size, hcone_P, hcone_supp, hout_disj, heval⟩
  let ancEmb : Fin m ↪ Fin (n + m) := Fin.natAddEmb n
  have hout_rng : ∀ L ∈ C_out, ∀ g ∈ L.gates, ∀ w ∈ g.support, w ∈ Set.range ancEmb := by
    intro L hL g hg w hw
    have hnot : w ∉ dataWires := Finset.disjoint_left.mp (hout_disj L hL g hg) hw
    have hge : n ≤ w.1 := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
    exact ⟨⟨w.1 - n, by omega⟩, Fin.ext (by simp [ancEmb]; omega)⟩
  let C_anc_sub := pullCircuitAlong ancEmb C_out hout_rng
  have hCout_eval : C_out.eval = liftUnitary ancEmb C_anc_sub.1.eval := by
    have h1 := eval_liftCircuit ancEmb C_anc_sub.1
    rw [C_anc_sub.2.1] at h1
    exact h1
  let χ : QuditState d m :=
    Cslib.Quantum.unitaryEquiv C_anc_sub.1.eval⁻¹ (Cslib.Quantum.ket (0 : Fin m → ZMod d))
  have hχ_norm : ‖χ‖ = 1 := by
    dsimp [χ]
    rw [LinearIsometryEquiv.norm_map, Cslib.Quantum.norm_ket]
  have hχ_ne : ∃ a₀ : Fin m → ZMod d, χ.ofLp a₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hχ0 : χ = 0 := by ext a; exact hall a
    rw [hχ0, norm_zero] at hχ_norm; exact zero_ne_one hχ_norm
  rcases hχ_ne with ⟨a₀, ha₀_ne⟩
  have hcone_val : ∀ x : Fin n → ZMod d,
      (Cslib.Quantum.unitaryEquiv C_cone.eval (Cslib.Quantum.ket 0)).ofLp (combineDataAnc x a₀) =
        χ.ofLp a₀ * ψ.ofLp x := by
    intro x
    have hprep := preparesStateOnData_iff.mp hPrep
    rw [heval, Cslib.Quantum.unitaryEquiv_mul] at hprep
    have hinv : Cslib.Quantum.unitaryEquiv C_cone.eval (Cslib.Quantum.ket 0) =
        Cslib.Quantum.unitaryEquiv (liftUnitary ancEmb C_anc_sub.1.eval⁻¹)
          (embedState (m := m) ψ) := by
      have h1 := congrArg (Cslib.Quantum.unitaryEquiv C_out.eval⁻¹) hprep
      rw [← Cslib.Quantum.unitaryEquiv_mul, inv_mul_cancel, Cslib.Quantum.unitaryEquiv_one] at h1
      have hlu_inv : C_out.eval⁻¹ = liftUnitary ancEmb C_anc_sub.1.eval⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        rw [hCout_eval, ← liftUnitary_mul, mul_inv_cancel, liftUnitary_one]
      rw [h1, hlu_inv]
    rw [hinv]
    have hde : embedState (m := m) ψ =
        ∑ y : Fin n → ZMod d, ψ.ofLp y • Cslib.Quantum.ket (zeroPad (m := m) y) := by
      conv_lhs => rw [← Cslib.Quantum.sum_smul_ket ψ]
      rw [embedState_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by rw [embedState_smul, embedState_ket]
    rw [hde, map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, unitaryEquiv_liftUnitary_ket, Cslib.Quantum.ket_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    let UancInv : Matrix.unitaryGroup (Fin m → ZMod d) ℂ := C_anc_sub.1.eval⁻¹
    have hrest : ∑ y ∈ Finset.univ.erase x,
        ψ.ofLp y * ∑ u : Fin m → ZMod d,
          (UancInv : Matrix _ _ ℂ) u (zeroPad (m := m) y ∘ ancEmb) *
            (if combineDataAnc x a₀ = patchConfig ancEmb (zeroPad (m := m) y) u then 1 else 0) =
          0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : y ≠ x := (Finset.mem_erase.mp hy).1
      suffices h0 : (∑ u : Fin m → ZMod d,
          (UancInv : Matrix _ _ ℂ) u (zeroPad (m := m) y ∘ ancEmb) *
            (if combineDataAnc x a₀ = patchConfig ancEmb (zeroPad (m := m) y) u then 1 else 0)) =
          0 by rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne_cfg : combineDataAnc x a₀ ≠ patchConfig ancEmb (zeroPad (m := m) y) u := by
        intro heq
        apply hne; ext i
        have hi := congrFun heq ⟨i.1, by omega⟩
        have hnot : (⟨i.1, by omega⟩ : Fin (n + m)) ∉ Set.range ancEmb := by
          rintro ⟨j, hj⟩; have hv := congrArg Fin.val hj; simp [ancEmb] at hv; omega
        rw [patchConfig_of_not_mem ancEmb _ _ hnot] at hi
        simp only [combineDataAnc, zeroPad_apply, i.2, ↓reduceDIte] at hi
        exact hi.symm
      simp [hne_cfg]
    rw [hrest, add_zero]
    have hcomp0 : zeroPad (m := m) x ∘ ancEmb = 0 := by
      ext j; simp [ancEmb, zeroPad_apply]
    rw [hcomp0]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    have hrest2 : ∑ u ∈ Finset.univ.erase a₀,
        (UancInv : Matrix _ _ ℂ) u (0 : Fin m → ZMod d) *
          (if combineDataAnc x a₀ = patchConfig ancEmb (zeroPad (m := m) x) u then 1 else 0) =
        0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : u ≠ a₀ := (Finset.mem_erase.mp hu).1
      have hne_cfg : combineDataAnc x a₀ ≠ patchConfig ancEmb (zeroPad (m := m) x) u := by
        intro heq
        apply hne; ext j
        have hj := congrFun heq (ancEmb j)
        rw [patchConfig_apply_mem] at hj
        have hnot : ¬ ((ancEmb j).1 < n) := by simp [ancEmb]
        simp only [combineDataAnc, hnot, ↓reduceDIte] at hj
        have hsub : (ancEmb j).1 - n = j.1 := by simp [ancEmb]
        exact (hj.symm.trans (congrArg a₀ (Fin.ext hsub)))
      simp [hne_cfg]
    rw [hrest2, add_zero]
    have heq_cfg : combineDataAnc x a₀ = patchConfig ancEmb (zeroPad (m := m) x) a₀ := by
      ext i
      by_cases hi : i.1 < n
      · have hnot : i ∉ Set.range ancEmb := by
          rintro ⟨j, hj⟩; have hv := congrArg Fin.val hj; simp [ancEmb] at hv; omega
        rw [patchConfig_of_not_mem ancEmb _ _ hnot]
        simp [combineDataAnc, zeroPad_apply, hi]
      · have hj : ancEmb ⟨i.1 - n, by omega⟩ = i := Fin.ext (by simp [ancEmb]; omega)
        rw [← hj, patchConfig_apply_mem]
        simp only [combineDataAnc, hj, hi, ↓reduceDIte]
    rw [heq_cfg]
    simp only [↓reduceIte, mul_one]
    have hχ_a₀ : χ.ofLp a₀ = (UancInv : Matrix _ _ ℂ) a₀ (0 : Fin m → ZMod d) := by
      simp [χ, UancInv, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        Cslib.Quantum.ket_apply]
    rw [hχ_a₀, mul_comm]
  have hS₀_le_K : S₀.card ≤ K := by
    calc S₀.card ≤ dataWires.card * 2 ^ QuditCircuit.depth C := hS₀_card
      _ = n * 2 ^ QuditCircuit.depth C := by rw [hdata_card]
      _ ≤ n * 2 ^ D := Nat.mul_le_mul_left n hpow_le
  let ancS₀ : Finset (Fin (n + m)) := S₀ \ dataWires
  have hanc_card : ancS₀.card ≤ K - n := by
    have hdisj : Disjoint dataWires ancS₀ := Finset.disjoint_sdiff
    have hunion : dataWires ∪ ancS₀ = S₀ := Finset.union_sdiff_of_subset hdata_sub
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hdata_card] at hsum; omega
  let eAnc : ancS₀ ≃ Fin ancS₀.card :=
    (Fintype.equivFin ancS₀).trans (finCongr (Fintype.card_coe _))
  let fS₀ : Fin (n + ancS₀.card) ↪ Fin (n + m) :=
    ⟨fun i ↦ if h : i.1 < n then ⟨i.1, by omega⟩
      else (eAnc.symm ⟨i.1 - n, by omega⟩).1, by
      intro a b hab
      by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hmem : (eAnc.symm ⟨b.1 - n, by omega⟩).1 ∈ ancS₀ := (eAnc.symm _).2
        have hnot := (Finset.mem_sdiff.mp hmem).2
        exact absurd (hab ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) hnot
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hmem : (eAnc.symm ⟨a.1 - n, by omega⟩).1 ∈ ancS₀ := (eAnc.symm _).2
        have hnot := (Finset.mem_sdiff.mp hmem).2
        exact absurd (hab.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩) hnot
      · simp only [ha, hb, ↓reduceDIte] at hab
        have heq := eAnc.symm.injective (Subtype.ext hab)
        have hv := congrArg Fin.val heq
        exact Fin.ext (by dsimp only at hv; omega)⟩
  let gS₀ : Fin (n + ancS₀.card) ↪ Fin K :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hfS₀_lt : ∀ (i : Fin (n + ancS₀.card)) (h : i.1 < n), fS₀ i = ⟨i.1, by omega⟩ :=
    fun i h ↦ by change (if h' : i.1 < n then _ else _) = _; simp only [h, ↓reduceDIte]
  have hfS₀_ge : ∀ (i : Fin (n + ancS₀.card)) (h : ¬ i.1 < n),
      fS₀ i = (eAnc.symm ⟨i.1 - n, by omega⟩).1 :=
    fun i h ↦ by change (if h' : i.1 < n then _ else _) = _; simp only [h, ↓reduceDIte]
  have hgS₀_eq : ∀ i : Fin (n + ancS₀.card), gS₀ i = ⟨i.1, by omega⟩ := fun _ ↦ rfl
  have hcone_rng : ∀ L ∈ C_cone, ∀ g ∈ L.gates, ∀ w ∈ g.support, w ∈ Set.range fS₀ := by
    intro L hL g hg w hw
    have hwS₀ : w ∈ S₀ := hcone_supp L hL g hg hw
    by_cases hlt : w.1 < n
    · refine ⟨⟨w.1, by omega⟩, ?_⟩
      rw [hfS₀_lt _ hlt]
    · have hw_anc : w ∈ ancS₀ :=
        Finset.mem_sdiff.mpr ⟨hwS₀, fun hm ↦ hlt (Finset.mem_filter.mp hm).2⟩
      refine ⟨⟨n + (eAnc ⟨w, hw_anc⟩).1, by omega⟩, ?_⟩
      rw [hfS₀_ge _ (by dsimp only; omega)]
      simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
  let C_mid := pullCircuitAlong fS₀ C_cone hcone_rng
  let C' : QuditCircuit d K := liftCircuit gS₀ C_mid.1
  have ha₀_out : ∀ w : Fin (n + m),
      w ∉ Set.range fS₀ → combineDataAnc (0 : Fin n → ZMod d) a₀ w = 0 := by
    have hψ_ne : ∃ x₀ : Fin n → ZMod d, ψ.ofLp x₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ψ = 0 := by ext x; exact hall x
      rw [h0, norm_zero] at hψ; exact zero_ne_one hψ
    rcases hψ_ne with ⟨x₀, hx₀⟩
    have hnz : (Cslib.Quantum.unitaryEquiv C_cone.eval (Cslib.Quantum.ket 0)).ofLp
        (combineDataAnc x₀ a₀) ≠ 0 := by
      rw [hcone_val x₀]; exact mul_ne_zero ha₀_ne hx₀
    have hCe := eval_liftCircuit fS₀ C_mid.1
    rw [C_mid.2.1] at hCe
    rw [hCe] at hnz
    simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, liftUnitary_apply, Pi.zero_apply] at hnz
    intro w hw
    have hall : ∀ i, i ∉ Set.range fS₀ → combineDataAnc x₀ a₀ i = 0 := by
      by_contra hnot
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hnz
      exact hnz rfl
    have hw_ge : ¬ (w.1 < n) := fun hlt ↦ hw ⟨⟨w.1, by omega⟩, hfS₀_lt _ hlt⟩
    have h1 := hall w hw
    simpa only [combineDataAnc, hw_ge, ↓reduceDIte] using h1
  let b₀ : Fin (K - n) → ZMod d := fun j ↦
    if h : j.1 < ancS₀.card then combineDataAnc (0 : Fin n → ZMod d) a₀ (fS₀ ⟨n + j.1, by omega⟩)
    else 0
  refine ⟨C', b₀, (χ.ofLp a₀)⁻¹, ?_, ?_, ?_⟩
  · rw [size_liftCircuit, C_mid.2.2.1]
    have hpow_le' : 2 ^ QuditCircuit.depth C - 1 ≤ 2 ^ D - 1 := Nat.sub_le_sub_right hpow_le 1
    calc QuditCircuit.size C_cone ≤ dataWires.card * (2 ^ QuditCircuit.depth C - 1) := hcone_size
      _ = n * (2 ^ QuditCircuit.depth C - 1) := by rw [hdata_card]
      _ ≤ n * (2 ^ D - 1) := Nat.mul_le_mul_left n hpow_le'
  · rw [QuditCircuit.allGates_iff]
    intro L' hL' g' hg'
    rcases (mem_liftCircuit_iff gS₀ C_mid.1 L').mp hL' with ⟨L₀, hL₀, rfl⟩
    rw [liftLayer_gates] at hg'
    rcases List.mem_map.mp hg' with ⟨g₀, hg₀, rfl⟩
    rcases C_mid.2.2.2 L₀ hL₀ g₀ hg₀ with ⟨L, hL, g, hg, hlift⟩
    have hPg := (QuditCircuit.allGates_iff _ _).mp hcone_P L hL g hg
    cases g₀ with
    | single w U =>
      rw [liftGate_single] at hlift ⊢
      rw [← hlift, QuditGate.singleSatisfies_single] at hPg
      exact (QuditGate.singleSatisfies_single _ _ _).mpr hPg
    | sum c t hne =>
      rw [liftGate_sum]
      exact QuditGate.singleSatisfies_sum _ _ _ _
  · intro x
    rw [← inv_mul_cancel_left₀ ha₀_ne (ψ.ofLp x), ← hcone_val x]
    congr 1
    have hCe := eval_liftCircuit fS₀ C_mid.1
    rw [C_mid.2.1] at hCe
    rw [hCe, eval_liftCircuit]
    simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, liftUnitary_apply, Pi.zero_apply]
    have h1 : ∀ i, i ∉ Set.range fS₀ → combineDataAnc x a₀ i = 0 := fun i hi ↦ by
      have hge : ¬ (i.1 < n) := fun hlt ↦ hi ⟨⟨i.1, by omega⟩, hfS₀_lt _ hlt⟩
      have h0 := ha₀_out i hi
      simpa only [combineDataAnc, hge, ↓reduceDIte] using h0
    have h2 : ∀ i : Fin K, i ∉ Set.range gS₀ →
        (if h : i.1 < n then x ⟨i.1, h⟩ else b₀ ⟨i.1 - n, by omega⟩) = 0 := by
      intro i hi
      have hge : ¬ (i.1 < n) := fun hlt ↦ hi ⟨⟨i.1, by omega⟩, Fin.ext (by rw [hgS₀_eq])⟩
      have hge2 : ¬ (i.1 - n < ancS₀.card) := fun hlt ↦
        hi ⟨⟨i.1, by omega⟩, Fin.ext (by rw [hgS₀_eq])⟩
      simp only [hge, ↓reduceDIte, b₀, hge2]
    have hcomp : (combineDataAnc x a₀ ∘ fS₀) =
        ((fun i : Fin K ↦ if h : i.1 < n then x ⟨i.1, h⟩ else b₀ ⟨i.1 - n, by omega⟩) ∘ gS₀) := by
      ext j
      simp only [Function.comp_apply, hgS₀_eq]
      by_cases hj : j.1 < n
      · rw [hfS₀_lt j hj]
        simp only [combineDataAnc, hj, ↓reduceDIte]
      · have hj2 : j.1 - n < ancS₀.card := by omega
        have hf_ge : ¬ ((fS₀ j).1 < n) := by
          intro hlt
          have hmem : (eAnc.symm ⟨j.1 - n, by omega⟩).1 ∈ ancS₀ := (eAnc.symm _).2
          have hnot := (Finset.mem_sdiff.mp hmem).2
          rw [hfS₀_ge j hj] at hlt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have hj_eq : (⟨n + (j.1 - n), by omega⟩ : Fin (n + ancS₀.card)) = j :=
          Fin.ext (by dsimp only; omega)
        simp only [hj, ↓reduceDIte, b₀, hj2, hj_eq, combineDataAnc, hf_ge]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), hcomp]
    rfl

/-! ### 3. Smooth Circuit-Template Parameterizations (Counting & Light-Cone Models) -/

/-- Gate predicate for Model B: diagonal phase gates (`phaseGate θ`, including all `R_{d,z}`
gates), any finite fixed single-qudit library `F`, and `SUM_d` gates. -/
def QuditGate.IsPhaseOrFixed {d N : ℕ} [NeZero d]
    (F : Finset (Matrix.unitaryGroup (ZMod d) ℂ)) : QuditGate d N → Prop
  | QuditGate.single _ U => (∃ θ : ZMod d → ℝ, U = phaseGate θ) ∨ U ∈ F
  | QuditGate.sum _ _ _ => True

/-- Discrete topology slot for Model A (arbitrary single-qudit `U(d)` + `SUM_d`). -/
private inductive ArbGateOp (K : ℕ) where
  | single (w : Fin K)
  | sum (c t : Fin K)
  deriving DecidableEq

private instance (K : ℕ) : Fintype (ArbGateOp K) :=
  Fintype.ofEquiv (Fin K ⊕ (Fin K × Fin K))
    { toFun := fun s ↦ match s with | Sum.inl w => .single w | Sum.inr (c, t) => .sum c t
      invFun := fun op ↦ match op with | .single w => Sum.inl w | .sum c t => Sum.inr (c, t)
      left_inv := fun s ↦ by rcases s with w | ⟨c, t⟩ <;> rfl
      right_inv := fun op ↦ by cases op <;> rfl }

/-- Discrete topology slot for Model B (diagonal phase gates + finite library `F` + `SUM_d`). -/
private inductive PhaseGateOp (d K : ℕ) [NeZero d]
    (F : Finset (Matrix.unitaryGroup (ZMod d) ℂ)) where
  | phase (w : Fin K)
  | fixed (w : Fin K) (u : F)
  | sum (c t : Fin K)

private noncomputable instance (d K : ℕ) [NeZero d]
    (F : Finset (Matrix.unitaryGroup (ZMod d) ℂ)) : Fintype (PhaseGateOp d K F) :=
  Fintype.ofEquiv (Fin K ⊕ (Fin K × F) ⊕ (Fin K × Fin K))
    { toFun := fun s ↦ match s with
        | Sum.inl w => .phase w
        | Sum.inr (Sum.inl (w, u)) => .fixed w u
        | Sum.inr (Sum.inr (c, t)) => .sum c t
      invFun := fun op ↦ match op with
        | .phase w => Sum.inl w
        | .fixed w u => Sum.inr (Sum.inl (w, u))
        | .sum c t => Sum.inr (Sum.inr (c, t))
      left_inv := fun s ↦ by rcases s with w | ⟨w, u⟩ | ⟨c, t⟩ <;> rfl
      right_inv := fun op ↦ by cases op <;> rfl }

/-- Matrix action of an `ArbGateOp` slot given a `d × d` complex parameter array `M`. -/
private def arbGateMat {d K : ℕ} (op : ArbGateOp K)
    (M : ZMod d → ZMod d → ℂ) : Matrix (Fin K → ZMod d) (Fin K → ZMod d) ℂ :=
  match op with
  | .single w => Matrix.of fun y x ↦ if ∀ i, i ≠ w → y i = x i then M (y w) (x w) else 0
  | .sum c t => Matrix.of fun y x ↦ if y = Function.update x t (x t + x c) then 1 else 0

/-- Matrix action of a `PhaseGateOp` slot given a diagonal angle vector `θ : ZMod d → ℝ`. -/
private noncomputable def phaseGateMat {d K : ℕ} [NeZero d]
    {F : Finset (Matrix.unitaryGroup (ZMod d) ℂ)}
    (op : PhaseGateOp d K F) (θ : ZMod d → ℝ) :
    Matrix (Fin K → ZMod d) (Fin K → ZMod d) ℂ :=
  match op with
  | .phase w => Matrix.of fun y x ↦ if y = x then Complex.exp (Complex.I * (θ (x w) : ℂ)) else 0
  | .fixed w u => (placeSingle w u.1 : Matrix _ _ ℂ)
  | .sum c t => Matrix.of fun y x ↦ if y = Function.update x t (x t + x c) then 1 else 0

/-- Apply a sequence of `L` matrices to the basis ket `|0⟩`. -/
private def evalMatSeq {d K : ℕ} [NeZero d] :
    (L : ℕ) → (Fin L → Matrix (Fin K → ZMod d) (Fin K → ZMod d) ℂ) → ((Fin K → ZMod d) → ℂ)
  | 0, _ => fun x ↦ if x = 0 then 1 else 0
  | L + 1, Ms => Matrix.mulVec (Ms (Fin.last L)) (evalMatSeq L (fun i ↦ Ms i.castSucc))

private theorem evalMatSeq_congr {d K n₁ n₂ : ℕ} [NeZero d] (heq : n₁ = n₂)
    (f₁ : Fin n₁ → Matrix (Fin K → ZMod d) (Fin K → ZMod d) ℂ)
    (f₂ : Fin n₂ → Matrix (Fin K → ZMod d) (Fin K → ZMod d) ℂ)
    (hf : ∀ i : Fin n₁, f₁ i = f₂ ⟨i.1, heq ▸ i.2⟩) :
    evalMatSeq n₁ f₁ = evalMatSeq n₂ f₂ := by
  subst heq; congr 1; exact funext hf

private theorem differentiable_evalMatSeq {d K L : ℕ} [NeZero d] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ms : Fin L → E → Matrix (Fin K → ZMod d) (Fin K → ZMod d) ℂ)
    (hMs : ∀ i y x, Differentiable ℝ (fun e ↦ Ms i e y x)) :
    ∀ y : Fin K → ZMod d, Differentiable ℝ (fun e ↦ evalMatSeq L (fun i ↦ Ms i e) y) := by
  induction L with
  | zero =>
    intro y; simp only [evalMatSeq]; exact differentiable_const _
  | succ L ih =>
    intro y
    simp only [evalMatSeq, Matrix.mulVec, dotProduct]
    refine Differentiable.fun_sum fun z _ ↦ ?_
    exact (hMs (Fin.last L) y z).mul (ih (fun i ↦ Ms i.castSucc) (fun i ↦ hMs i.castSucc) z)

private theorem differentiable_slice_toLp {d n K : ℕ} [NeZero d] (hn : n ≤ K)
    (b₀ : Fin (K - n) → ZMod d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → (Fin K → ZMod d) → ℂ) (hv : ∀ y, Differentiable ℝ (fun e ↦ v e y)) :
    Differentiable ℝ (fun p : ℂ × E ↦
      WithLp.toLp 2 (fun x : Fin n → ZMod d ↦
        p.1 * v p.2 (fun i : Fin K ↦
          if h : i.1 < n then x ⟨i.1, h⟩ else b₀ ⟨i.1 - n, by omega⟩))) := by
  have hpi : Differentiable ℝ (fun p : ℂ × E ↦
      fun x : Fin n → ZMod d ↦
        p.1 * v p.2 (fun i : Fin K ↦
          if h : i.1 < n then x ⟨i.1, h⟩ else b₀ ⟨i.1 - n, by omega⟩)) := by
    rw [differentiable_pi]
    intro x
    exact differentiable_fst.mul ((hv _).comp differentiable_snd)
  exact (WithLp.linearEquiv 2 ℝ ((Fin n → ZMod d) → ℂ)).symm.toContinuousLinearEquiv
    |>.differentiable.comp hpi

private theorem eval_circuit_eq_evalMatSeq_arb {d K : ℕ} [NeZero d] (C : QuditCircuit d K) :
    ∃ (T : Fin (QuditCircuit.size C) → ArbGateOp K)
      (P : Fin (QuditCircuit.size C) → (ZMod d → ZMod d → ℂ)),
      (Cslib.Quantum.unitaryEquiv C.eval (Cslib.Quantum.ket 0)).ofLp =
        evalMatSeq (QuditCircuit.size C) (fun i ↦ arbGateMat (T i) (P i)) := by
  have hgate : ∀ (g : QuditGate d K),
      ∃ (op : ArbGateOp K) (M : ZMod d → ZMod d → ℂ),
        (g.eval : Matrix _ _ ℂ) = arbGateMat op M := by
    intro g
    cases g with
    | single w U =>
      refine ⟨.single w, fun a b ↦ (U : Matrix _ _ ℂ) a b, ?_⟩
      ext y x; simp [arbGateMat, placeSingle_apply]
    | sum c t hne =>
      refine ⟨.sum c t, 0, ?_⟩
      ext y x
      have hket := congrArg (fun v : QuditState d K ↦ v.ofLp y)
        (unitaryEquiv_sumGateMat_ket (d := d) c t hne x)
      simpa only [QuditGate.eval_sum, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, arbGateMat, Matrix.of_apply] using hket
  have hlist : ∀ (gs : List (QuditGate d K)),
      ∃ (T : Fin gs.length → ArbGateOp K) (P : Fin gs.length → (ZMod d → ZMod d → ℂ)),
        (Cslib.Quantum.unitaryEquiv (gs.foldl (fun acc g ↦ g.eval * acc) 1)
          (Cslib.Quantum.ket 0)).ofLp =
          evalMatSeq gs.length (fun i ↦ arbGateMat (T i) (P i)) := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      refine ⟨Fin.elim0, Fin.elim0, ?_⟩
      ext x; simp [evalMatSeq, Cslib.Quantum.ket_apply]
    | append_singleton gs g ih =>
      rcases ih with ⟨T₀, P₀, h₀⟩
      rcases hgate g with ⟨op, M, hgM⟩
      have hlen : (gs ++ [g]).length = gs.length + 1 := by simp
      let T : Fin (gs ++ [g]).length → ArbGateOp K := fun i ↦
        if h : i.1 < gs.length then T₀ ⟨i.1, h⟩ else op
      let P : Fin (gs ++ [g]).length → (ZMod d → ZMod d → ℂ) := fun i ↦
        if h : i.1 < gs.length then P₀ ⟨i.1, h⟩ else M
      refine ⟨T, P, ?_⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Cslib.Quantum.unitaryEquiv_mul,
        Cslib.Quantum.unitaryEquiv_apply, hgM, h₀]
      rw [evalMatSeq_congr hlen _ (fun i ↦
          if h : i.1 < gs.length then arbGateMat (T₀ ⟨i.1, h⟩) (P₀ ⟨i.1, h⟩)
          else arbGateMat op M) (fun i ↦ by
        simp only [T, P]; split_ifs <;> rfl)]
      simp only [evalMatSeq, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      congr 2; ext i; simp [Fin.val_castSucc, i.2]
  have hflat_eq : ∀ C : QuditCircuit d K,
      C.eval = (C.flatMap QuditLayer.gates).foldl (fun acc g ↦ g.eval * acc) 1 ∧
      (C.flatMap QuditLayer.gates).length = QuditCircuit.size C := by
    intro C
    have hshift : ∀ (gs : List (QuditGate d K)) (acc : Matrix.unitaryGroup (Fin K → ZMod d) ℂ),
        gs.foldl (fun a g ↦ g.eval * a) acc = gs.foldl (fun a g ↦ g.eval * a) 1 * acc := by
      intro gs acc
      induction gs generalizing acc with
      | nil => simp
      | cons g gs ih => simp only [List.foldl_cons, mul_one]; rw [ih, ih g.eval, mul_assoc]
    have hlayer_fold : ∀ L : QuditLayer d K,
        L.eval = L.gates.foldl (fun acc g ↦ g.eval * acc) 1 := by
      intro L; rcases L with ⟨gs, hpw⟩
      induction gs with
      | nil => simp
      | cons g gs ih =>
        have hpw' := List.pairwise_cons.mp hpw
        rw [QuditLayer.eval_gates_cons, ih hpw'.2]
        simp only [List.foldl_cons, mul_one, hshift gs g.eval]
    induction C with
    | nil => simp
    | cons L C ih =>
      rw [QuditCircuit.eval_cons, List.flatMap_cons, List.foldl_append, hshift, ← ih.1,
        ← hlayer_fold, List.length_append, ih.2, QuditCircuit.size_cons]
      exact ⟨rfl, rfl⟩
  rcases hlist (C.flatMap QuditLayer.gates) with ⟨T, P, hTP⟩
  rcases hflat_eq C with ⟨he, hl⟩
  rw [he]
  refine ⟨fun i ↦ T ⟨i.1, hl.symm ▸ i.2⟩, fun i ↦ P ⟨i.1, hl.symm ▸ i.2⟩, ?_⟩
  rw [hTP]
  exact evalMatSeq_congr hl _ _ fun i ↦ rfl

private theorem eval_circuit_eq_evalMatSeq_phase {d K : ℕ} [NeZero d]
    (F : Finset (Matrix.unitaryGroup (ZMod d) ℂ))
    (C : QuditCircuit d K) (hF : QuditCircuit.AllGates (QuditGate.IsPhaseOrFixed F) C) :
    ∃ (T : Fin (QuditCircuit.size C) → PhaseGateOp d K F)
      (P : Fin (QuditCircuit.size C) → (ZMod d → ℝ)),
      (Cslib.Quantum.unitaryEquiv C.eval (Cslib.Quantum.ket 0)).ofLp =
        evalMatSeq (QuditCircuit.size C) (fun i ↦ phaseGateMat (T i) (P i)) := by
  have hgate : ∀ (g : QuditGate d K), QuditGate.IsPhaseOrFixed F g →
      ∃ (op : PhaseGateOp d K F) (θ : ZMod d → ℝ),
        (g.eval : Matrix _ _ ℂ) = phaseGateMat op θ := by
    intro g hg
    cases g with
    | single w U =>
      rcases hg with ⟨θ, rfl⟩ | hmem
      · refine ⟨.phase w, θ, ?_⟩
        ext y x
        simp only [QuditGate.eval_single, placeSingle_phaseGate, diagUnitary_apply, phaseGateMat,
          Matrix.of_apply]
        by_cases h : y = x <;> simp [h]
      · refine ⟨.fixed w ⟨U, hmem⟩, 0, ?_⟩
        rw [QuditGate.eval_single]; rfl
    | sum c t hne =>
      refine ⟨.sum c t, 0, ?_⟩
      ext y x
      have hket := congrArg (fun v : QuditState d K ↦ v.ofLp y)
        (unitaryEquiv_sumGateMat_ket (d := d) c t hne x)
      simpa only [QuditGate.eval_sum, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, phaseGateMat, Matrix.of_apply] using hket
  have hlist : ∀ (gs : List (QuditGate d K)),
      (∀ g ∈ gs, QuditGate.IsPhaseOrFixed F g) →
      ∃ (T : Fin gs.length → PhaseGateOp d K F) (P : Fin gs.length → (ZMod d → ℝ)),
        (Cslib.Quantum.unitaryEquiv (gs.foldl (fun acc g ↦ g.eval * acc) 1)
          (Cslib.Quantum.ket 0)).ofLp =
          evalMatSeq gs.length (fun i ↦ phaseGateMat (T i) (P i)) := by
    intro gs hgs
    induction gs using List.reverseRecOn with
    | nil =>
      refine ⟨Fin.elim0, Fin.elim0, ?_⟩
      ext x; simp [evalMatSeq, Cslib.Quantum.ket_apply]
    | append_singleton gs g ih =>
      rcases ih (fun g' hg' ↦ hgs g' (List.mem_append_left _ hg')) with ⟨T₀, P₀, h₀⟩
      rcases hgate g (hgs g (List.mem_append_right _ List.mem_cons_self)) with ⟨op, θ, hgM⟩
      have hlen : (gs ++ [g]).length = gs.length + 1 := by simp
      let T : Fin (gs ++ [g]).length → PhaseGateOp d K F := fun i ↦
        if h : i.1 < gs.length then T₀ ⟨i.1, h⟩ else op
      let P : Fin (gs ++ [g]).length → (ZMod d → ℝ) := fun i ↦
        if h : i.1 < gs.length then P₀ ⟨i.1, h⟩ else θ
      refine ⟨T, P, ?_⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Cslib.Quantum.unitaryEquiv_mul,
        Cslib.Quantum.unitaryEquiv_apply, hgM, h₀]
      rw [evalMatSeq_congr hlen _ (fun i ↦
          if h : i.1 < gs.length then phaseGateMat (T₀ ⟨i.1, h⟩) (P₀ ⟨i.1, h⟩)
          else phaseGateMat op θ) (fun i ↦ by
        simp only [T, P]; split_ifs <;> rfl)]
      simp only [evalMatSeq, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      congr 2; ext i; simp [Fin.val_castSucc, i.2]
  have hflat_eq : ∀ C : QuditCircuit d K,
      C.eval = (C.flatMap QuditLayer.gates).foldl (fun acc g ↦ g.eval * acc) 1 ∧
      (C.flatMap QuditLayer.gates).length = QuditCircuit.size C := by
    intro C
    have hshift : ∀ (gs : List (QuditGate d K)) (acc : Matrix.unitaryGroup (Fin K → ZMod d) ℂ),
        gs.foldl (fun a g ↦ g.eval * a) acc = gs.foldl (fun a g ↦ g.eval * a) 1 * acc := by
      intro gs acc
      induction gs generalizing acc with
      | nil => simp
      | cons g gs ih => simp only [List.foldl_cons, mul_one]; rw [ih, ih g.eval, mul_assoc]
    have hlayer_fold : ∀ L : QuditLayer d K,
        L.eval = L.gates.foldl (fun acc g ↦ g.eval * acc) 1 := by
      intro L; rcases L with ⟨gs, hpw⟩
      induction gs with
      | nil => simp
      | cons g gs ih =>
        have hpw' := List.pairwise_cons.mp hpw
        rw [QuditLayer.eval_gates_cons, ih hpw'.2]
        simp only [List.foldl_cons, mul_one, hshift gs g.eval]
    induction C with
    | nil => simp
    | cons L C ih =>
      rw [QuditCircuit.eval_cons, List.flatMap_cons, List.foldl_append, hshift, ← ih.1,
        ← hlayer_fold, List.length_append, ih.2, QuditCircuit.size_cons]
      exact ⟨rfl, rfl⟩
  have hmemF : ∀ g ∈ C.flatMap QuditLayer.gates, QuditGate.IsPhaseOrFixed F g := by
    intro g hg
    rcases List.mem_flatMap.mp hg with ⟨L, hL, hgL⟩
    exact (QuditCircuit.allGates_iff _ _).mp hF L hL g hgL
  rcases hlist (C.flatMap QuditLayer.gates) hmemF with ⟨T, P, hTP⟩
  rcases hflat_eq C with ⟨he, hl⟩
  rw [he]
  refine ⟨fun i ↦ T ⟨i.1, hl.symm ▸ i.2⟩, fun i ↦ P ⟨i.1, hl.symm ▸ i.2⟩, ?_⟩
  rw [hTP]
  exact evalMatSeq_congr hl _ _ fun i ↦ rfl

/-- Generic null-set lemma for all unit states slice-expressible from circuits on `K` wires of
size `≤ Smax` using arbitrary single-qudit gates (`Model A`). -/
private theorem toSphere_zero_of_arb_sizeBound {d n K Smax : ℕ} [NeZero d]
    (hn : n ≤ K) (hdim : 2 + 2 * d ^ 2 * Smax < 2 * d ^ n)
    (μ : Measure (QuditState d n)) [μ.IsAddHaarMeasure] :
    μ.toSphere { ψ : Metric.sphere (0 : QuditState d n) 1 |
      ∃ (C : QuditCircuit d K) (b₀ : Fin (K - n) → ZMod d) (c : ℂ),
        QuditCircuit.size C ≤ Smax ∧
        ∀ x : Fin n → ZMod d,
          ψ.1.ofLp x = c * (Cslib.Quantum.unitaryEquiv C.eval (Cslib.Quantum.ket 0)).ofLp
            (fun i : Fin K ↦
              if h : i.1 < n then x ⟨i.1, h⟩ else b₀ ⟨i.1 - n, by omega⟩) } = 0 := by
  have hpos : 0 < Module.finrank ℝ (QuditState d n) := by
    rw [finrank_real_quditState]; have : 0 < d ^ n := pow_pos (NeZero.pos d) n; omega
  have : Nontrivial (QuditState d n) := Module.nontrivial_of_finrank_pos hpos
  let Idx := (L : Fin (Smax + 1)) × (Fin L.1 → ArbGateOp K) × (Fin (K - n) → ZMod d)
  let evalF : Idx → (ℂ × (Fin Smax → (ZMod d → ZMod d → ℂ))) → QuditState d n :=
    fun ⟨L, T, b₀⟩ ⟨c, P⟩ ↦
      WithLp.toLp 2 fun x : Fin n → ZMod d ↦
        c * evalMatSeq L.1 (fun i ↦ arbGateMat (T i) (P ⟨i.1, by omega⟩))
          (fun i : Fin K ↦ if h : i.1 < n then x ⟨i.1, h⟩ else b₀ ⟨i.1 - n, by omega⟩)
  let piece : Idx → Set (Metric.sphere (0 : QuditState d n) 1) :=
    fun idx ↦ { ψ : Metric.sphere (0 : QuditState d n) 1 | ψ.1 ∈ Set.range (evalF idx) }
  have hcover : { ψ : Metric.sphere (0 : QuditState d n) 1 |
      ∃ (C : QuditCircuit d K) (b₀ : Fin (K - n) → ZMod d) (c : ℂ),
        QuditCircuit.size C ≤ Smax ∧
        ∀ x : Fin n → ZMod d,
          ψ.1.ofLp x = c * (Cslib.Quantum.unitaryEquiv C.eval (Cslib.Quantum.ket 0)).ofLp
            (fun i : Fin K ↦ if h : i.1 < n then x ⟨i.1, h⟩ else b₀ ⟨i.1 - n, by omega⟩) } ⊆
      ⋃ idx : Idx, piece idx := by
    rintro ψ ⟨C, b₀, c, hsize, hψ⟩
    rcases eval_circuit_eq_evalMatSeq_arb C with ⟨T, P, hTP⟩
    refine Set.mem_iUnion.mpr ⟨⟨⟨QuditCircuit.size C, Nat.lt_succ_of_le hsize⟩, T, b₀⟩, ?_⟩
    refine ⟨⟨c, fun i ↦ if h : i.1 < QuditCircuit.size C then P ⟨i.1, h⟩ else 0⟩, ?_⟩
    ext x
    rw [hψ x, hTP]
    simp only [evalF]
    congr 1
    have hP : (fun i : Fin (QuditCircuit.size C) ↦
        arbGateMat (T i) (if h : i.1 < QuditCircuit.size C then P ⟨i.1, h⟩ else 0)) =
        fun i : Fin (QuditCircuit.size C) ↦ arbGateMat (T i) (P i) :=
      funext fun i ↦ by simp [i.2]
    rw [hP]
  refine measure_mono_null hcover (measure_iUnion_null fun idx ↦ ?_)
  rcases idx with ⟨L, T, b₀⟩
  have hdiff : Differentiable ℝ (evalF ⟨L, T, b₀⟩) := by
    refine differentiable_slice_toLp hn b₀ _ (differentiable_evalMatSeq
      (fun i (P : Fin Smax → (ZMod d → ZMod d → ℂ)) ↦
        arbGateMat (T i) (P ⟨i.1, by omega⟩)) fun i y x ↦ ?_)
    cases hTi : T i with
    | single w =>
      simp only [arbGateMat, Matrix.of_apply]
      split_ifs
      · let L : (Fin Smax → (ZMod d → ZMod d → ℂ)) →L[ℝ] ℂ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod d ↦ ℂ) (x w)).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod d ↦ ZMod d → ℂ) (y w)).comp
              (ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : Fin Smax ↦ ZMod d → ZMod d → ℂ) (⟨i.1, by omega⟩ : Fin Smax)))
        exact L.differentiable
      · exact differentiable_const 0
    | sum c t =>
      simp only [arbGateMat, Matrix.of_apply]
      exact differentiable_const _
  have hfin : Module.finrank ℝ (ℂ × (Fin Smax → (ZMod d → ZMod d → ℂ))) <
      Module.finrank ℝ (QuditState d n) := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_real_quditState,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hmat : Module.finrank ℝ (ZMod d → ZMod d → ℂ) = 2 * d ^ 2 := by
      simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ZMod.card, Complex.finrank_real_complex]
      ring
    rw [hmat, mul_comm Smax]; omega
  refine toSphere_eq_zero_of_differentiable_cone μ (evalF ⟨L, T, b₀⟩) hdiff hfin _ ?_
  rintro _ ⟨t, ht, _, ⟨ψ, ⟨⟨c, P⟩, hψ⟩, rfl⟩, rfl⟩
  refine ⟨⟨(t : ℂ) * c, P⟩, ?_⟩
  ext x
  have hx := congrArg (fun v : QuditState d n ↦ v.ofLp x) hψ
  simp only [evalF, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul] at hx ⊢
  rw [← hx]; ring

/-- Generic null-set lemma for all unit states slice-expressible from circuits on `K` wires of
size `≤ Smax` using diagonal phase gates + finite library `F` + `SUM_d` (`Model B`). -/
private theorem toSphere_zero_of_phase_sizeBound {d n K Smax : ℕ} [NeZero d]
    (F : Finset (Matrix.unitaryGroup (ZMod d) ℂ))
    (hn : n ≤ K) (hdim : 2 + d * Smax < 2 * d ^ n)
    (μ : Measure (QuditState d n)) [μ.IsAddHaarMeasure] :
    μ.toSphere { ψ : Metric.sphere (0 : QuditState d n) 1 |
      ∃ (C : QuditCircuit d K) (b₀ : Fin (K - n) → ZMod d) (c : ℂ),
        QuditCircuit.size C ≤ Smax ∧
        QuditCircuit.AllGates (QuditGate.IsPhaseOrFixed F) C ∧
        ∀ x : Fin n → ZMod d,
          ψ.1.ofLp x = c * (Cslib.Quantum.unitaryEquiv C.eval (Cslib.Quantum.ket 0)).ofLp
            (fun i : Fin K ↦
              if h : i.1 < n then x ⟨i.1, h⟩ else b₀ ⟨i.1 - n, by omega⟩) } = 0 := by
  have hpos : 0 < Module.finrank ℝ (QuditState d n) := by
    rw [finrank_real_quditState]; have : 0 < d ^ n := pow_pos (NeZero.pos d) n; omega
  have : Nontrivial (QuditState d n) := Module.nontrivial_of_finrank_pos hpos
  let Idx := (L : Fin (Smax + 1)) × (Fin L.1 → PhaseGateOp d K F) × (Fin (K - n) → ZMod d)
  let evalF : Idx → (ℂ × (Fin Smax → (ZMod d → ℝ))) → QuditState d n :=
    fun ⟨L, T, b₀⟩ ⟨c, P⟩ ↦
      WithLp.toLp 2 fun x : Fin n → ZMod d ↦
        c * evalMatSeq L.1 (fun i ↦ phaseGateMat (T i) (P ⟨i.1, by omega⟩))
          (fun i : Fin K ↦ if h : i.1 < n then x ⟨i.1, h⟩ else b₀ ⟨i.1 - n, by omega⟩)
  let piece : Idx → Set (Metric.sphere (0 : QuditState d n) 1) :=
    fun idx ↦ { ψ : Metric.sphere (0 : QuditState d n) 1 | ψ.1 ∈ Set.range (evalF idx) }
  have hcover : { ψ : Metric.sphere (0 : QuditState d n) 1 |
      ∃ (C : QuditCircuit d K) (b₀ : Fin (K - n) → ZMod d) (c : ℂ),
        QuditCircuit.size C ≤ Smax ∧
        QuditCircuit.AllGates (QuditGate.IsPhaseOrFixed F) C ∧
        ∀ x : Fin n → ZMod d,
          ψ.1.ofLp x = c * (Cslib.Quantum.unitaryEquiv C.eval (Cslib.Quantum.ket 0)).ofLp
            (fun i : Fin K ↦ if h : i.1 < n then x ⟨i.1, h⟩ else b₀ ⟨i.1 - n, by omega⟩) } ⊆
      ⋃ idx : Idx, piece idx := by
    rintro ψ ⟨C, b₀, c, hsize, hF, hψ⟩
    rcases eval_circuit_eq_evalMatSeq_phase F C hF with ⟨T, P, hTP⟩
    refine Set.mem_iUnion.mpr ⟨⟨⟨QuditCircuit.size C, Nat.lt_succ_of_le hsize⟩, T, b₀⟩, ?_⟩
    refine ⟨⟨c, fun i ↦ if h : i.1 < QuditCircuit.size C then P ⟨i.1, h⟩ else 0⟩, ?_⟩
    ext x
    rw [hψ x, hTP]
    simp only [evalF]
    congr 1
    have hP : (fun i : Fin (QuditCircuit.size C) ↦
        phaseGateMat (T i) (if h : i.1 < QuditCircuit.size C then P ⟨i.1, h⟩ else 0)) =
        fun i : Fin (QuditCircuit.size C) ↦ phaseGateMat (T i) (P i) :=
      funext fun i ↦ by simp [i.2]
    rw [hP]
  refine measure_mono_null hcover (measure_iUnion_null fun idx ↦ ?_)
  rcases idx with ⟨L, T, b₀⟩
  have hdiff : Differentiable ℝ (evalF ⟨L, T, b₀⟩) := by
    refine differentiable_slice_toLp hn b₀ _ (differentiable_evalMatSeq
      (fun i (P : Fin Smax → (ZMod d → ℝ)) ↦
        phaseGateMat (T i) (P ⟨i.1, by omega⟩)) fun i y x ↦ ?_)
    cases hTi : T i with
    | phase w =>
      simp only [phaseGateMat, Matrix.of_apply]
      split_ifs
      · let L : (Fin Smax → (ZMod d → ℝ)) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod d ↦ ℝ) (x w)).comp
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin Smax ↦ ZMod d → ℝ) (⟨i.1, by omega⟩ : Fin Smax))
        have harg : Differentiable ℝ (fun P : Fin Smax → (ZMod d → ℝ) ↦
            Complex.I * (P ⟨i.1, by omega⟩ (x w) : ℂ)) :=
          (differentiable_const Complex.I).mul
            (Complex.ofRealCLM.differentiable.comp L.differentiable)
        exact ((Complex.differentiable_exp : Differentiable ℂ Complex.exp).restrictScalars ℝ).comp
          harg
      · exact differentiable_const 0
    | fixed w u => exact differentiable_const _
    | sum c t => exact differentiable_const _
  have hfin : Module.finrank ℝ (ℂ × (Fin Smax → (ZMod d → ℝ))) <
      Module.finrank ℝ (QuditState d n) := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_real_quditState,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hvec : Module.finrank ℝ (ZMod d → ℝ) = d := by
      simp [ZMod.card]
    rw [hvec, mul_comm Smax]; omega
  refine toSphere_eq_zero_of_differentiable_cone μ (evalF ⟨L, T, b₀⟩) hdiff hfin _ ?_
  rintro _ ⟨t, ht, _, ⟨ψ, ⟨⟨c, P⟩, hψ⟩, rfl⟩, rfl⟩
  refine ⟨⟨(t : ℂ) * c, P⟩, ?_⟩
  ext x
  have hx := congrArg (fun v : QuditState d n ↦ v.ofLp x) hψ
  simp only [evalF, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul] at hx ⊢
  rw [← hx]; ring

/-! ### 4. Corollary 2: Counting & Light-Cone Depth Lower Bounds (Section 4.1) -/

/-- **Corollary 2 (Counting lower bound, `R_{d,z}` / phase gates + finite library + `SUM_d`)**:
Whenever `2 + d * (D * (n + m)) < 2 * d^n` (i.e., `D = o(d^(n - 1) / (m + n))`), the set of unit
`n`-qudit states preparable by depth-`≤ D` circuits with `m` ancillas has zero spherical Haar
measure (`μ.toSphere = 0`) for every additive Haar measure `μ` on `QuditState d n`. -/
theorem corollary2_counting_phaseGates {d n m D : ℕ} [NeZero d]
    (F : Finset (Matrix.unitaryGroup (ZMod d) ℂ))
    (hD : 2 + d * (D * (n + m)) < 2 * d ^ n)
    (μ : Measure (QuditState d n)) [μ.IsAddHaarMeasure] :
    μ.toSphere { ψ : Metric.sphere (0 : QuditState d n) 1 |
      ∃ C : QuditCircuit d (n + m),
        QuditCircuit.depth C ≤ D ∧
        QuditCircuit.AllGates (QuditGate.IsPhaseOrFixed F) C ∧
        PreparesStateOnData C ψ.1 } = 0 := by
  refine measure_mono_null ?_
    (toSphere_zero_of_phase_sizeBound (K := n + m) (Smax := D * (n + m)) F (by omega) hD μ)
  rintro ψ ⟨C, hCD, hCF, hPrep⟩
  refine ⟨C, 0, 1, le_trans (circuit_size_le_depth_mul C) (Nat.mul_le_mul_right _ hCD), hCF, ?_⟩
  intro x
  have hp := congrArg (fun v : QuditState d (n + m) ↦ v.ofLp (zeroPad (m := m) x))
    (preparesStateOnData_iff.mp hPrep)
  have hzp : (fun i : Fin (n + m) ↦
      if h : i.1 < n then x ⟨i.1, h⟩ else (0 : Fin (n + m - n) → ZMod d) ⟨i.1 - n, by omega⟩) =
      zeroPad (m := m) x := by
    ext i; simp only [zeroPad_apply, Pi.zero_apply]
  rw [hzp, one_mul, hp, embedState_apply_zeroPad]

/-- **Corollary 2 (Light-cone lower bound, `R_{d,z}` / phase gates + finite library + `SUM_d`,
simultaneously over ALL `m : ℕ`)**:
Whenever `2 + d * (n * (2^D - 1)) < 2 * d^n` (which holds whenever `n * 2^D < 2 * d^(n - 1)`,
i.e., `D = o(n log d)`), the set of unit `n`-qudit states preparable by ANY depth-`≤ D` circuit
with ANY number `m : ℕ` of ancillas has zero spherical Haar measure. -/
theorem corollary2_lightCone_phaseGates {d n D : ℕ} [NeZero d]
    (F : Finset (Matrix.unitaryGroup (ZMod d) ℂ))
    (hD : 2 + d * (n * (2 ^ D - 1)) < 2 * d ^ n)
    (μ : Measure (QuditState d n)) [μ.IsAddHaarMeasure] :
    μ.toSphere { ψ : Metric.sphere (0 : QuditState d n) 1 |
      ∃ (m : ℕ) (C : QuditCircuit d (n + m)),
        QuditCircuit.depth C ≤ D ∧
        QuditCircuit.AllGates (QuditGate.IsPhaseOrFixed F) C ∧
        PreparesStateOnData C ψ.1 } = 0 := by
  refine measure_mono_null ?_
    (toSphere_zero_of_phase_sizeBound (K := n * 2 ^ D) (Smax := n * (2 ^ D - 1)) F
      (Nat.le_mul_of_pos_right n (Nat.two_pow_pos D)) hD μ)
  rintro ψ ⟨m, C, hCD, hCF, hPrep⟩
  have hnorm : ‖ψ.1‖ = 1 := by simp
  let Ppred : Matrix.unitaryGroup (ZMod d) ℂ → Prop :=
    fun U ↦ (∃ θ : ZMod d → ℝ, U = phaseGate θ) ∨ U ∈ F
  have hCF' : QuditCircuit.AllGates (QuditGate.SingleSatisfies Ppred) C := by
    rw [QuditCircuit.allGates_iff] at hCF ⊢
    intro L hL g hg
    have := hCF L hL g hg
    cases g with
    | single w U =>
      exact (QuditGate.singleSatisfies_single _ _ _).mpr this
    | sum c t hne =>
      exact QuditGate.singleSatisfies_sum _ _ _ _
  rcases exists_lightCone_slice C hCD Ppred hCF' ψ.1 hnorm hPrep with
    ⟨C', b₀, c, hsize, hP', hslice⟩
  refine ⟨C', b₀, c, hsize, ?_, hslice⟩
  rw [QuditCircuit.allGates_iff] at hP' ⊢
  intro L hL g hg
  have := hP' L hL g hg
  cases g with
  | single w U => exact (QuditGate.singleSatisfies_single _ _ _).mp this
  | sum c t hne => trivial

/-- **Corollary 2 (Counting lower bound, arbitrary single-qudit `U(d)` gates + `SUM_d`)**:
Whenever `2 + 2 * d^2 * (D * (n + m)) < 2 * d^n` (i.e., `D = o(d^(n - 2) / (m + n))`), the set of
unit `n`-qudit states preparable by depth-`≤ D` circuits with `m` ancillas using arbitrary
single-qudit `U(d)` gates and `SUM_d` has zero spherical Haar measure. -/
theorem corollary2_counting_arbitrarySingle {d n m D : ℕ} [NeZero d]
    (hD : 2 + 2 * d ^ 2 * (D * (n + m)) < 2 * d ^ n)
    (μ : Measure (QuditState d n)) [μ.IsAddHaarMeasure] :
    μ.toSphere { ψ : Metric.sphere (0 : QuditState d n) 1 |
      ∃ C : QuditCircuit d (n + m),
        QuditCircuit.depth C ≤ D ∧ PreparesStateOnData C ψ.1 } = 0 := by
  refine measure_mono_null ?_
    (toSphere_zero_of_arb_sizeBound (K := n + m) (Smax := D * (n + m)) (by omega) hD μ)
  rintro ψ ⟨C, hCD, hPrep⟩
  refine ⟨C, 0, 1, le_trans (circuit_size_le_depth_mul C) (Nat.mul_le_mul_right _ hCD), ?_⟩
  intro x
  have hp := congrArg (fun v : QuditState d (n + m) ↦ v.ofLp (zeroPad (m := m) x))
    (preparesStateOnData_iff.mp hPrep)
  have hzp : (fun i : Fin (n + m) ↦
      if h : i.1 < n then x ⟨i.1, h⟩ else (0 : Fin (n + m - n) → ZMod d) ⟨i.1 - n, by omega⟩) =
      zeroPad (m := m) x := by
    ext i; simp only [zeroPad_apply, Pi.zero_apply]
  rw [hzp, one_mul, hp, embedState_apply_zeroPad]

/-- **Corollary 2 (Light-cone lower bound, arbitrary single-qudit `U(d)` + `SUM_d`,
simultaneously over ALL `m : ℕ`)**:
Whenever `2 + 2 * d^2 * (n * (2^D - 1)) < 2 * d^n` (i.e., `D = o((n - 2) log d)`), the set of unit
`n`-qudit states preparable by ANY depth-`≤ D` circuit with ANY number `m : ℕ` of ancillas has
zero spherical Haar measure. -/
theorem corollary2_lightCone_arbitrarySingle {d n D : ℕ} [NeZero d]
    (hD : 2 + 2 * d ^ 2 * (n * (2 ^ D - 1)) < 2 * d ^ n)
    (μ : Measure (QuditState d n)) [μ.IsAddHaarMeasure] :
    μ.toSphere { ψ : Metric.sphere (0 : QuditState d n) 1 |
      ∃ (m : ℕ) (C : QuditCircuit d (n + m)),
        QuditCircuit.depth C ≤ D ∧ PreparesStateOnData C ψ.1 } = 0 := by
  refine measure_mono_null ?_
    (toSphere_zero_of_arb_sizeBound (K := n * 2 ^ D) (Smax := n * (2 ^ D - 1))
      (Nat.le_mul_of_pos_right n (Nat.two_pow_pos D)) hD μ)
  rintro ψ ⟨m, C, hCD, hPrep⟩
  have hnorm : ‖ψ.1‖ = 1 := by simp
  let Ptrue : Matrix.unitaryGroup (ZMod d) ℂ → Prop := fun _ ↦ True
  have hP : QuditCircuit.AllGates (QuditGate.SingleSatisfies Ptrue) C := by
    rw [QuditCircuit.allGates_iff]
    intro L _ g _
    cases g with
    | single w U => exact (QuditGate.singleSatisfies_single _ _ _).mpr trivial
    | sum c t hne => exact QuditGate.singleSatisfies_sum _ _ _ _
  rcases exists_lightCone_slice C hCD Ptrue hP ψ.1 hnorm hPrep with
    ⟨C', b₀, c, hsize, _, hslice⟩
  exact ⟨C', b₀, c, hsize, hslice⟩

/-- Elementary logarithmic sufficient condition for the `R_{d,z}` light-cone lower bound:
for `2 ≤ d` and `2 ≤ n`, any depth `D` with `(D : ℝ) < (n - 1 : ℝ) * log₂ d - log₂ n` satisfies
`2 + d * (n * (2^D - 1)) < 2 * d^n`. -/
theorem lightCone_bound_of_logb {d n D : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hD : (D : ℝ) < ((n - 1 : ℕ) : ℝ) * Real.logb 2 (d : ℝ) - Real.logb 2 (n : ℝ)) :
    2 + d * (n * (2 ^ D - 1)) < 2 * d ^ n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmul_lt : (D : ℝ) * Real.log 2 + Real.log (n : ℝ) <
      ((n - 1 : ℕ) : ℝ) * Real.log (d : ℝ) := by
    rw [Real.logb, Real.logb] at hD
    have h1 := (mul_lt_mul_iff_left₀ hlog2).mpr hD
    field_simp [hlog2.ne'] at h1
    linarith
  have hexp_lt : (2 : ℝ) ^ D * (n : ℝ) < (d : ℝ) ^ (n - 1) := by
    have h1 := Real.exp_lt_exp.mpr hmul_lt
    rw [Real.exp_add, Real.exp_log hn_pos] at h1
    have h2 : Real.exp ((D : ℝ) * Real.log 2) = (2 : ℝ) ^ D := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    have h3 : Real.exp (((n - 1 : ℕ) : ℝ) * Real.log (d : ℝ)) = (d : ℝ) ^ (n - 1) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hd_pos, Real.rpow_natCast]
    rwa [h2, h3] at h1
  have hnat : n * 2 ^ D < d ^ (n - 1) := by
    have hcast : ((n * 2 ^ D : ℕ) : ℝ) < ((d ^ (n - 1) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  have hdn : d ^ n = d * d ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
  have hle : n * (2 ^ D - 1) ≤ n * 2 ^ D := Nat.mul_le_mul_left n (Nat.sub_le _ _)
  have h1 : d * (n * (2 ^ D - 1)) < d ^ n := by
    rw [hdn]; exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hle hnat) (by omega)
  have hdn2 : 4 ≤ d ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      _ ≤ d ^ n := Nat.pow_le_pow_left hd n
  omega

end

end Papers.arxiv_2504_12710
