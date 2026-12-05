module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.HaarPauliMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pseudorandomness Distinguisher for Low Stabilizer Rank States (`main.tex:190-196`)

This module constructs the explicit polynomial-size parallel Bell difference sampling circuit
`repeatedBellDiffCircuit` (`8 * n * M` gates, all `arity ≤ 3`, zero ancillas) on
`tensorPower ψ (6 * M)` and proves the pseudorandomness distinguisher corollary
(`main.tex:190-196`): for every `C > 0`, polynomially many copies and a polynomial-size unitary
circuit distinguish with probability `≥ 1 - 1 / n` between states with stabilizer rank
`χ(|ψ⟩) ≤ C * log n / log (log n)` and Haar-random unit vectors `|ψ⟩ ~ haarQubits n`.

## Main definitions

- `blockEquiv`, `blockOf`, `embedGate`, `embedCircuit`: blockwise parallel circuit embedding.
- `repeatedBellDiffCircuit`: the `8 * n * M`-gate (`arity ≤ 3`) `M`-trial circuit.
- `repeatedBellDiffAcceptSet`: the computational-basis acceptance event (empirical frequency `≥ τ`).

## Main results

- `repeatedBellDiffCircuit_length`, `repeatedBellDiffCircuit_arity_le`: exact gate count and arity.
- `measureProb_repeatedBellDiffCircuit`: exact `Binomial(M, 1/2 + pauliBias ψ / 2)` acceptance law.
- `cor_pseudorandom_distinguisher`: the pseudorandomness corollary (`main.tex:190-196`).
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset MeasureTheory

/-! ### Parallel Multi-Trial Bell Difference Sampling Circuit & Chebyshev Concentration -/

/-- Canonical reindexing `Fin (n * 6) × Fin M ≃ Fin (n * (6 * M))` compatible with
`tensorPower ψ (6 * M)`. -/
def blockEquiv (n M : ℕ) : Fin (n * 6) × Fin M ≃ Fin (n * (6 * M)) :=
  { toFun := fun p ↦
      finProdFinEquiv
        ((finProdFinEquiv.symm p.1).1, finProdFinEquiv ((finProdFinEquiv.symm p.1).2, p.2))
    invFun := fun idx ↦
      (finProdFinEquiv ((finProdFinEquiv.symm idx).1,
          (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1),
       (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).2)
    left_inv := fun ⟨q, t⟩ ↦ by
      apply Prod.ext
      · simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      · simp only [Equiv.symm_apply_apply]
    right_inv := fun idx ↦ by
      simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply] }

/-- Extract the `t`-th 6-copy block (`6n` bits) from `w : Fin (n * (6 * M)) → Bool`. -/
def blockOf {n M : ℕ} (w : Fin (n * (6 * M)) → Bool) (t : Fin M) : Fin (n * 6) → Bool :=
  fun q ↦ w (blockEquiv n M (q, t))

/-- Embed a single `PlacedGate (n * 6)` into trial block `t : Fin M` of `n * (6 * M)` qubits. -/
def embedGate {n M : ℕ} (t : Fin M) (g : PlacedGate (n * 6)) : PlacedGate (n * (6 * M)) :=
  { arity := g.arity
    gate := g.gate
    wires := g.wires.trans
      ⟨fun q ↦ blockEquiv n M (q, t), fun _ _ h ↦
        congrArg Prod.fst ((blockEquiv n M).injective h)⟩ }

/-- Embed a circuit `C : Circuit (n * 6)` into trial block `t : Fin M`. -/
def embedCircuit {n M : ℕ} (t : Fin M) (C : Circuit (n * 6)) : Circuit (n * (6 * M)) :=
  C.map (embedGate t)

/-- Explicit `8 * n * M`-gate (`arity ≤ 3`, zero ancillas) parallel `M`-trial Bell difference
sampling circuit acting on `tensorPower ψ (6 * M)`. -/
noncomputable def repeatedBellDiffCircuit (n M : ℕ) : Circuit (n * (6 * M)) :=
  ((List.finRange M).map fun t ↦ embedCircuit t (bellDiffCircuit n)).flatten

theorem repeatedBellDiffCircuit_length (n M : ℕ) :
    (repeatedBellDiffCircuit n M).length = 8 * n * M := by
  dsimp only [repeatedBellDiffCircuit]
  rw [List.length_flatten, List.map_map]
  have hlen : ∀ t : Fin M, (embedCircuit t (bellDiffCircuit n)).length = 8 * n := fun t ↦ by
    simp only [embedCircuit, List.length_map, bellDiffCircuit_length]
  simp only [Function.comp_def, hlen, List.map_const', List.sum_replicate, List.length_finRange,
    smul_eq_mul]
  ring

theorem repeatedBellDiffCircuit_arity_le (n M : ℕ) :
    ∀ g ∈ repeatedBellDiffCircuit n M, g.arity ≤ 3 := by
  intro g hg
  simp only [repeatedBellDiffCircuit, List.mem_flatten, List.mem_map, List.mem_finRange,
    true_and] at hg
  rcases hg with ⟨_, ⟨t, rfl⟩, hmem⟩
  rw [embedCircuit, List.mem_map] at hmem
  rcases hmem with ⟨g₀, hg₀, rfl⟩
  exact bellDiffCircuit_arity_le n g₀ hg₀

/-- Acceptance event of the `M`-trial Bell difference sampling distinguisher: empirical acceptance
frequency across the `M` parallel trials is at least `τ`. -/
noncomputable def repeatedBellDiffAcceptSet (n M : ℕ) (τ : ℝ) :
    Finset (Fin (n * (6 * M)) → Bool) :=
  Finset.univ.filter fun w ↦
    τ * (M : ℝ) ≤ ∑ t : Fin M, if blockOf w t ∈ bellDiffAcceptSet n then (1 : ℝ) else 0

/-- Tensor product of `M` `6n`-qubit states arranged across the `M` trial blocks of `blockEquiv`. -/
private noncomputable def prodBlocks {n M : ℕ} (φ : Fin M → Qubits (n * 6)) :
    Qubits (n * (6 * M)) :=
  WithLp.toLp 2 fun w ↦ ∏ t : Fin M, (φ t).ofLp (blockOf w t)

private theorem tensorPower_six_mul_eq_prodBlocks {n M : ℕ} (ψ : Qubits n) :
    tensorPower ψ (6 * M) = prodBlocks (fun _ : Fin M ↦ tensorPower ψ 6) := by
  ext w
  rw [tensorPower_apply]
  change ∏ j : Fin (6 * M), ψ.ofLp (fun i ↦ w (finProdFinEquiv (i, j))) =
    ∏ t : Fin M, (tensorPower ψ 6).ofLp (blockOf w t)
  simp_rw [tensorPower_apply]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl fun t _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  simp only [blockOf, blockEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

private theorem eval_embedGate_prodBlocks {n M : ℕ} (t₀ : Fin M) (g : PlacedGate (n * 6))
    (φ : Fin M → Qubits (n * 6)) :
    (embedGate t₀ g).eval (prodBlocks φ) =
      prodBlocks (Function.update φ t₀ (g.eval (φ t₀))) := by
  ext w
  change (unitaryEquiv (embedGate t₀ g).matrix (prodBlocks φ)).ofLp w =
    ∏ t : Fin M, (Function.update φ t₀ (g.eval (φ t₀)) t).ofLp (blockOf w t)
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  -- Parameterize `x` matching `w` outside block `t₀` by `u : Fin (n * 6) → Bool`.
  let updBlock (u : Fin (n * 6) → Bool) : Fin (n * (6 * M)) → Bool :=
    fun idx ↦ if ((blockEquiv n M).symm idx).2 = t₀ then u ((blockEquiv n M).symm idx).1 else w idx
  have hupd_self (u : Fin (n * 6) → Bool) : blockOf (updBlock u) t₀ = u := by
    funext q; dsimp only [blockOf, updBlock]; simp
  have hupd_ne (u : Fin (n * 6) → Bool) {t : Fin M} (ht : t ≠ t₀) :
      blockOf (updBlock u) t = blockOf w t := by
    funext q; dsimp only [blockOf, updBlock]; simp [ht]
  have hupd_inj : Function.Injective updBlock := fun u₁ u₂ h ↦ by
    have := congrArg (fun v ↦ blockOf v t₀) h
    simpa [hupd_self] using this
  have hew (i : Fin (embedGate t₀ g).arity) :
      (embedGate t₀ g).wires i = blockEquiv n M (g.wires i, t₀) := rfl
  have hsum_img :
      ∑ x : Fin (n * (6 * M)) → Bool,
          ((embedGate t₀ g).matrix : Matrix _ _ ℂ) w x * (prodBlocks φ).ofLp x =
        ∑ u : Fin (n * 6) → Bool,
          ((embedGate t₀ g).matrix : Matrix _ _ ℂ) w (updBlock u) *
            (prodBlocks φ).ofLp (updBlock u) := by
    have hsub :
        ∑ x ∈ Finset.univ.image updBlock,
            ((embedGate t₀ g).matrix : Matrix _ _ ℂ) w x * (prodBlocks φ).ofLp x =
          ∑ x : Fin (n * (6 * M)) → Bool,
            ((embedGate t₀ g).matrix : Matrix _ _ ℂ) w x * (prodBlocks φ).ofLp x := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      rw [PlacedGate.matrix_apply]
      have hnot : ¬ ∀ j : Fin (n * (6 * M)),
          (¬ ∃ i, (embedGate t₀ g).wires i = j) → w j = x j := by
        intro hrest
        apply hx
        refine Finset.mem_image.mpr ⟨blockOf x t₀, Finset.mem_univ _, funext fun idx ↦ ?_⟩
        dsimp only [updBlock, blockOf]
        by_cases ht : ((blockEquiv n M).symm idx).2 = t₀
        · rw [ite_eq_left ht]
          have hpair : (((blockEquiv n M).symm idx).1, t₀) = (blockEquiv n M).symm idx :=
            Prod.ext rfl ht.symm
          rw [hpair, Equiv.apply_symm_apply]
        · rw [ite_eq_right ht]
          refine hrest idx ?_
          rintro ⟨i, hi⟩
          apply ht
          rw [hew] at hi
          have h2 := congrArg (fun z ↦ ((blockEquiv n M).symm z).2) hi
          simp only [Equiv.symm_apply_apply] at h2
          exact h2.symm
      rw [ite_eq_right hnot, zero_mul]
    rw [← hsub, Finset.sum_image (fun _ _ _ _ h ↦ hupd_inj h)]
  rw [hsum_img]
  have hmat (u : Fin (n * 6) → Bool) :
      ((embedGate t₀ g).matrix : Matrix _ _ ℂ) w (updBlock u) =
        (g.matrix : Matrix _ _ ℂ) (blockOf w t₀) u := by
    rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
    have hcond :
        (∀ j : Fin (n * (6 * M)),
            (¬ ∃ i, (embedGate t₀ g).wires i = j) → w j = updBlock u j) ↔
          (∀ q : Fin (n * 6), (¬ ∃ i, g.wires i = q) → blockOf w t₀ q = u q) := by
      constructor
      · intro h q hq
        have h1 := h (blockEquiv n M (q, t₀)) (by
          rintro ⟨i, hi⟩
          apply hq
          rw [hew] at hi
          exact ⟨i, congrArg Prod.fst ((blockEquiv n M).injective hi)⟩)
        simpa [blockOf, updBlock] using h1
      · intro h j hj
        dsimp only [updBlock]
        by_cases ht : ((blockEquiv n M).symm j).2 = t₀
        · rw [ite_eq_left ht]
          have hq : ¬ ∃ i, g.wires i = ((blockEquiv n M).symm j).1 := by
            rintro ⟨i, hi⟩
            apply hj
            refine ⟨i, ?_⟩
            change blockEquiv n M (g.wires i, t₀) = j
            have hp : (g.wires i, t₀) = (blockEquiv n M).symm j := Prod.ext hi ht.symm
            rw [hp, Equiv.apply_symm_apply]
          have h2 := h ((blockEquiv n M).symm j).1 hq
          have hp : (((blockEquiv n M).symm j).1, t₀) = (blockEquiv n M).symm j :=
            Prod.ext rfl ht.symm
          simpa [blockOf, hp] using h2
        · rw [ite_eq_right ht]
    have hcomp1 : w ∘ (embedGate t₀ g).wires = blockOf w t₀ ∘ g.wires := rfl
    have hcomp2 : updBlock u ∘ (embedGate t₀ g).wires = u ∘ g.wires := by
      funext i
      change updBlock u ((embedGate t₀ g).wires i) = u (g.wires i)
      rw [hew]
      simp [updBlock]
    by_cases hc : ∀ q : Fin (n * 6), (¬ ∃ i, g.wires i = q) → blockOf w t₀ q = u q
    · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, hcomp1, hcomp2]
      rfl
    · rw [ite_eq_right (fun h ↦ hc (hcond.mp h)), ite_eq_right hc]
  have hprod_upd (u : Fin (n * 6) → Bool) :
      (prodBlocks φ).ofLp (updBlock u) =
        (φ t₀).ofLp u * ∏ t ∈ Finset.univ.erase t₀, (φ t).ofLp (blockOf w t) := by
    change ∏ t : Fin M, (φ t).ofLp (blockOf (updBlock u) t) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀), hupd_self]
    congr 1
    exact Finset.prod_congr rfl fun t ht ↦ by rw [hupd_ne u (Finset.ne_of_mem_erase ht)]
  simp_rw [hmat, hprod_upd]
  have hrhs :
      (∏ t : Fin M, (Function.update φ t₀ (g.eval (φ t₀)) t).ofLp (blockOf w t)) =
        (g.eval (φ t₀)).ofLp (blockOf w t₀) *
          ∏ t ∈ Finset.univ.erase t₀, (φ t).ofLp (blockOf w t) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun t ht ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  rw [hrhs]
  change ∑ u, (g.matrix : Matrix _ _ ℂ) (blockOf w t₀) u * ((φ t₀).ofLp u * _) =
    ((g.matrix : Matrix _ _ ℂ) *ᵥ (φ t₀).ofLp) (blockOf w t₀) * _
  rw [mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ by ring

private theorem eval_embedCircuit_prodBlocks {n M : ℕ} (t₀ : Fin M) (C : Circuit (n * 6))
    (φ : Fin M → Qubits (n * 6)) :
    (embedCircuit t₀ C).eval (prodBlocks φ) =
      prodBlocks (Function.update φ t₀ (C.eval (φ t₀))) := by
  induction C generalizing φ with
  | nil =>
    simp only [embedCircuit, List.map_nil, Circuit.eval_nil]
    congr 1; funext t; by_cases ht : t = t₀ <;> simp [ht]
  | cons g C ih =>
    simp only [embedCircuit, List.map_cons, Circuit.eval_cons]
    rw [eval_embedGate_prodBlocks]
    change (embedCircuit t₀ C).eval _ = _
    rw [ih]
    congr 1
    funext t
    by_cases ht : t = t₀
    · subst ht; simp
    · simp [Function.update_of_ne ht]

private theorem eval_repeatedBellDiffCircuit {n M : ℕ} (ψ : Qubits n) :
    (repeatedBellDiffCircuit n M).eval (tensorPower ψ (6 * M)) =
      prodBlocks (fun _ : Fin M ↦ (bellDiffCircuit n).eval (tensorPower ψ 6)) := by
  rw [tensorPower_six_mul_eq_prodBlocks]
  suffices hL : ∀ (L : List (Fin M)), L.Nodup → ∀ (φ : Fin M → Qubits (n * 6)),
      Circuit.eval (L.map fun t ↦ embedCircuit t (bellDiffCircuit n)).flatten (prodBlocks φ) =
        prodBlocks (fun t ↦ if t ∈ L then (bellDiffCircuit n).eval (φ t) else φ t) by
    have h := hL (List.finRange M) (List.nodup_finRange M) (fun _ ↦ tensorPower ψ 6)
    simpa [repeatedBellDiffCircuit, List.mem_finRange] using h
  intro L hnd
  induction L with
  | nil => intro φ; simp [Circuit.eval_nil]
  | cons t₀ L ih =>
    rw [List.nodup_cons] at hnd
    intro φ
    rw [List.map_cons, List.flatten_cons, Circuit.eval_append, eval_embedCircuit_prodBlocks,
      ih hnd.2]
    congr 1
    funext t
    by_cases ht : t = t₀
    · subst ht; simp [hnd.1]
    · simp [ht]

/-- Exact binomial tail acceptance probability of `repeatedBellDiffCircuit n M`:
with single-trial acceptance probability `p = 1 / 2 + 1 / 2 * pauliBias ψ`,
`measureProb` equals the exact `Binomial(M, p)` tail probability `P[∑ b_t ≥ τ M]`. -/
theorem measureProb_repeatedBellDiffCircuit {n M : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (τ : ℝ) :
    let p : ℝ := 1 / 2 + 1 / 2 * pauliBias ψ
    measureProb ((repeatedBellDiffCircuit n M).eval (tensorPower ψ (6 * M)))
        (repeatedBellDiffAcceptSet n M τ) =
      ∑ b : Fin M → Bool,
        if τ * (M : ℝ) ≤ ∑ t : Fin M, (if b t then (1 : ℝ) else 0) then
          ∏ t : Fin M, if b t then p else 1 - p
        else 0 := by
  intro p
  let Φ₁ : Qubits (n * 6) := (bellDiffCircuit n).eval (tensorPower ψ 6)
  have hp_eq : p = measureProb Φ₁ (bellDiffAcceptSet n) := (measureProb_bellDiffCircuit hψ).symm
  have hnorm1 : ‖Φ₁‖ ^ 2 = 1 := by
    dsimp only [Φ₁]; rw [Circuit.norm_eval, norm_tensorPower, hψ, one_pow, one_pow]
  have hsum_acc : ∑ u ∈ bellDiffAcceptSet n, ‖Φ₁.ofLp u‖ ^ 2 = p := by
    rw [hp_eq, measureProb]
  have hsum_rej : ∑ u ∈ (bellDiffAcceptSet n)ᶜ, ‖Φ₁.ofLp u‖ ^ 2 = 1 - p := by
    have htot : ∑ u ∈ bellDiffAcceptSet n, ‖Φ₁.ofLp u‖ ^ 2 +
        ∑ u ∈ (bellDiffAcceptSet n)ᶜ, ‖Φ₁.ofLp u‖ ^ 2 = 1 := by
      rw [Finset.sum_add_sum_compl, ← EuclideanSpace.norm_sq_eq, hnorm1]
    linarith
  have hblock_sum (b : Bool) :
      (∑ u : Fin (n * 6) → Bool,
          if decide (u ∈ bellDiffAcceptSet n) = b then ‖Φ₁.ofLp u‖ ^ 2 else 0) =
        if b then p else 1 - p := by
    cases b
    · simp only [decide_eq_false_iff_not, Bool.false_eq_true, ↓reduceIte]
      rw [← Finset.sum_filter]
      have hfilt :
          Finset.univ.filter (fun u ↦ u ∉ bellDiffAcceptSet n) = (bellDiffAcceptSet n)ᶜ := by
        ext u; simp
      rw [hfilt, hsum_rej]
    · simp only [decide_eq_true_eq, ↓reduceIte]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun u ↦ u ∈ bellDiffAcceptSet n) = bellDiffAcceptSet n := by
        ext u; simp
      rw [hfilt, hsum_acc]
  rw [measureProb, eval_repeatedBellDiffCircuit]
  -- Biject `Fin (n * (6 * M)) → Bool` with `Fin M → (Fin (n * 6) → Bool)`.
  let eW : (Fin M → (Fin (n * 6) → Bool)) ≃ (Fin (n * (6 * M)) → Bool) :=
    { toFun := fun f idx ↦ f ((blockEquiv n M).symm idx).2 ((blockEquiv n M).symm idx).1
      invFun := fun w t ↦ blockOf w t
      left_inv := fun f ↦ funext fun t ↦ funext fun q ↦ by simp [blockOf]
      right_inv := fun w ↦ funext fun idx ↦ by simp [blockOf] }
  have hblock_eW (f : Fin M → (Fin (n * 6) → Bool)) (t : Fin M) : blockOf (eW f) t = f t := by
    funext q; simp [eW, blockOf]
  have hfilt :
      ∑ w ∈ repeatedBellDiffAcceptSet n M τ, ‖(prodBlocks (fun _ : Fin M ↦ Φ₁)).ofLp w‖ ^ 2 =
        ∑ w : Fin (n * (6 * M)) → Bool,
          if τ * (M : ℝ) ≤ ∑ t : Fin M, (if blockOf w t ∈ bellDiffAcceptSet n then (1 : ℝ) else 0)
          then ‖(prodBlocks (fun _ : Fin M ↦ Φ₁)).ofLp w‖ ^ 2 else 0 := by
    dsimp only [repeatedBellDiffAcceptSet]
    rw [Finset.sum_filter]
  rw [hfilt, ← eW.sum_comp]
  have hterm_eW (f : Fin M → (Fin (n * 6) → Bool)) :
      (if τ * (M : ℝ) ≤ ∑ t : Fin M, (if blockOf (eW f) t ∈ bellDiffAcceptSet n then (1 : ℝ) else 0)
        then ‖(prodBlocks (fun _ : Fin M ↦ Φ₁)).ofLp (eW f)‖ ^ 2 else 0) =
      ∑ b : Fin M → Bool,
        (if τ * (M : ℝ) ≤ ∑ t : Fin M, (if b t then (1 : ℝ) else 0) then 1 else 0) *
          ∏ t : Fin M,
            if decide (f t ∈ bellDiffAcceptSet n) = b t then ‖Φ₁.ofLp (f t)‖ ^ 2 else 0 := by
    let b₀ : Fin M → Bool := fun t ↦ decide (f t ∈ bellDiffAcceptSet n)
    rw [Finset.sum_eq_single b₀]
    · simp_rw [hblock_eW]
      have hcond :
          (∑ t : Fin M, if f t ∈ bellDiffAcceptSet n then (1 : ℝ) else 0) =
            ∑ t : Fin M, if b₀ t then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun t _ ↦ by simp [b₀]
      have hnorm_prod : ‖(prodBlocks (fun _ : Fin M ↦ Φ₁)).ofLp (eW f)‖ ^ 2 =
          ∏ t : Fin M, ‖Φ₁.ofLp (f t)‖ ^ 2 := by
        change ‖∏ t : Fin M, Φ₁.ofLp (blockOf (eW f) t)‖ ^ 2 = _
        simp_rw [hblock_eW, norm_prod, Finset.prod_pow]
      rw [hcond, hnorm_prod]
      have hprod_id :
          (∏ t : Fin M,
              if decide (f t ∈ bellDiffAcceptSet n) = b₀ t then ‖Φ₁.ofLp (f t)‖ ^ 2 else 0) =
            ∏ t : Fin M, ‖Φ₁.ofLp (f t)‖ ^ 2 :=
        Finset.prod_congr rfl fun t _ ↦ by simp [b₀]
      rw [hprod_id]
      split_ifs <;> ring
    · intro b _ hb
      have hex : ∃ t : Fin M, b₀ t ≠ b t := by
        by_contra h; push Not at h; exact hb (funext fun t ↦ (h t).symm)
      rcases hex with ⟨t, ht⟩
      have hzero :
          (∏ s : Fin M,
              if decide (f s ∈ bellDiffAcceptSet n) = b s then ‖Φ₁.ofLp (f s)‖ ^ 2 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (by simp [b₀, ht])
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  simp_rw [hterm_eW]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.mul_sum,
    ← Fintype.prod_sum (fun (t : Fin M) (u : Fin (n * 6) → Bool) ↦
      if decide (u ∈ bellDiffAcceptSet n) = b t then ‖Φ₁.ofLp u‖ ^ 2 else 0)]
  simp_rw [hblock_sum]
  split_ifs <;> ring

/-- Elementary Chebyshev tail inequalities on `Binomial(M, p)` for `0 ≤ p ≤ 1`. -/
private theorem binomial_chebyshev_bounds {M : ℕ} (hM : 0 < M) {p τ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (τ < p →
      1 - 1 / (4 * (M : ℝ) * (p - τ) ^ 2) ≤
        ∑ b : Fin M → Bool,
          if τ * (M : ℝ) ≤ ∑ t : Fin M, (if b t then (1 : ℝ) else 0) then
            ∏ t : Fin M, if b t then p else 1 - p
          else 0) ∧
    (p < τ →
      (∑ b : Fin M → Bool,
          if τ * (M : ℝ) ≤ ∑ t : Fin M, (if b t then (1 : ℝ) else 0) then
            ∏ t : Fin M, if b t then p else 1 - p
          else 0) ≤ 1 / (4 * (M : ℝ) * (τ - p) ^ 2)) := by
  let w (b : Fin M → Bool) : ℝ := ∏ t : Fin M, if b t then p else 1 - p
  let S (b : Fin M → Bool) : ℝ := ∑ t : Fin M, if b t then (1 : ℝ) else 0
  have hw_nn (b : Fin M → Bool) : 0 ≤ w b :=
    Finset.prod_nonneg fun t _ ↦ by cases b t <;> simp <;> linarith
  have hw_sum : ∑ b : Fin M → Bool, w b = 1 := by
    dsimp only [w]
    rw [← Fintype.prod_sum (fun (_ : Fin M) (x : Bool) ↦ if x then p else 1 - p)]
    refine Finset.prod_eq_one fun _ _ ↦ by rw [Fintype.sum_bool]; norm_num
  -- Exact variance `∑ b, w b * (S b - M * p)^2 = M * p * (1 - p) ≤ M / 4`.
  have hvar : ∑ b : Fin M → Bool, w b * (S b - (M : ℝ) * p) ^ 2 = (M : ℝ) * p * (1 - p) := by
    have hdiff (b : Fin M → Bool) :
        S b - (M : ℝ) * p = ∑ t : Fin M, ((if b t then (1 : ℝ) else 0) - p) := by
      dsimp only [S]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hsq (b : Fin M → Bool) :
        w b * (S b - (M : ℝ) * p) ^ 2 =
          ∑ t₁ : Fin M, ∑ t₂ : Fin M,
            w b * (((if b t₁ then (1 : ℝ) else 0) - p) * ((if b t₂ then (1 : ℝ) else 0) - p)) := by
      rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hinner (t₁ : Fin M) :
        (∑ b : Fin M → Bool, ∑ t₂ : Fin M,
            w b * (((if b t₁ then (1 : ℝ) else 0) - p) * ((if b t₂ then (1 : ℝ) else 0) - p))) =
          p * (1 - p) := by
      rw [Finset.sum_comm, Finset.sum_eq_single t₁]
      · have hterm (b : Fin M → Bool) :
            w b * (((if b t₁ then (1 : ℝ) else 0) - p) * ((if b t₁ then (1 : ℝ) else 0) - p)) =
              ∏ t : Fin M,
                if t = t₁ then
                  (if b t then p else 1 - p) * (((if b t then (1 : ℝ) else 0) - p) ^ 2)
                else (if b t then p else 1 - p) := by
          dsimp only [w]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁)]
          have hrest :
              ∏ t ∈ Finset.univ.erase t₁,
                  (if t = t₁ then
                    (if b t then p else 1 - p) * (((if b t then (1 : ℝ) else 0) - p) ^ 2)
                  else (if b t then p else 1 - p)) =
                ∏ t ∈ Finset.univ.erase t₁, if b t then p else 1 - p :=
            Finset.prod_congr rfl fun t ht ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase ht)]
          rw [hrest, ite_eq_left rfl]
          ring
        simp_rw [hterm]
        rw [← Fintype.prod_sum (fun (t : Fin M) (x : Bool) ↦
            if t = t₁ then (if x then p else 1 - p) * (((if x then (1 : ℝ) else 0) - p) ^ 2)
            else (if x then p else 1 - p)),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁)]
        have hrest :
            ∏ t ∈ Finset.univ.erase t₁,
                ∑ x : Bool,
                  (if t = t₁ then
                    (if x then p else 1 - p) * (((if x then (1 : ℝ) else 0) - p) ^ 2)
                  else (if x then p else 1 - p)) = 1 :=
          Finset.prod_eq_one fun t ht ↦ by
            simp only [ite_eq_right (Finset.ne_of_mem_erase ht), Fintype.sum_bool, ↓reduceIte,
              Bool.false_eq_true]
            ring
        rw [hrest, mul_one]
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        ring
      · intro t₂ _ ht₂
        have hterm (b : Fin M → Bool) :
            w b * (((if b t₁ then (1 : ℝ) else 0) - p) * ((if b t₂ then (1 : ℝ) else 0) - p)) =
              ∏ t : Fin M,
                if t = t₁ then (if b t then p else 1 - p) * ((if b t then (1 : ℝ) else 0) - p)
                else if t = t₂ then (if b t then p else 1 - p) * ((if b t then (1 : ℝ) else 0) - p)
                else (if b t then p else 1 - p) := by
          dsimp only [w]
          have hmem2 : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨ht₂, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
            ← Finset.mul_prod_erase _ _ hmem2,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
            ← Finset.mul_prod_erase _ _ hmem2]
          have hrest :
              ∏ t ∈ (Finset.univ.erase t₁).erase t₂,
                  (if t = t₁ then (if b t then p else 1 - p) * ((if b t then (1 : ℝ) else 0) - p)
                  else if t = t₂ then
                    (if b t then p else 1 - p) * ((if b t then (1 : ℝ) else 0) - p)
                  else (if b t then p else 1 - p)) =
                ∏ t ∈ (Finset.univ.erase t₁).erase t₂, if b t then p else 1 - p :=
            Finset.prod_congr rfl fun t ht ↦ by
              have h2 := Finset.ne_of_mem_erase ht
              have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
              rw [ite_eq_right h1, ite_eq_right h2]
          rw [hrest, ite_eq_left rfl, ite_eq_right ht₂, ite_eq_left rfl]
          ring
        simp_rw [hterm]
        rw [← Fintype.prod_sum (fun (t : Fin M) (x : Bool) ↦
          if t = t₁ then (if x then p else 1 - p) * ((if x then (1 : ℝ) else 0) - p)
          else if t = t₂ then (if x then p else 1 - p) * ((if x then (1 : ℝ) else 0) - p)
          else (if x then p else 1 - p))]
        refine Finset.prod_eq_zero (Finset.mem_univ t₁) ?_
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        ring
      · intro h; exact absurd (Finset.mem_univ t₁) h
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hvar_le : ∑ b : Fin M → Bool, w b * (S b - (M : ℝ) * p) ^ 2 ≤ (M : ℝ) / 4 := by
    rw [hvar]
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith [sq_nonneg (p - 1 / 2)]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  constructor
  · intro hτp
    have hδ : 0 < p - τ := sub_pos.mpr hτp
    have hrej :
        (∑ b : Fin M → Bool, if ¬ (τ * (M : ℝ) ≤ S b) then w b else 0) *
            ((p - τ) * (M : ℝ)) ^ 2 ≤ (M : ℝ) / 4 := by
      rw [Finset.sum_mul]
      calc ∑ b : Fin M → Bool, (if ¬ (τ * (M : ℝ) ≤ S b) then w b else 0) * ((p - τ) * (M : ℝ)) ^ 2
          ≤ ∑ b : Fin M → Bool, w b * (S b - (M : ℝ) * p) ^ 2 := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            split_ifs with hlt
            · rw [zero_mul]; exact mul_nonneg (hw_nn b) (sq_nonneg _)
            · refine mul_le_mul_of_nonneg_left ?_ (hw_nn b)
              have h1 : (p - τ) * (M : ℝ) ≤ (M : ℝ) * p - S b := by linarith
              have hpos : 0 ≤ (p - τ) * (M : ℝ) := mul_nonneg hδ.le hM_pos.le
              nlinarith
        _ ≤ (M : ℝ) / 4 := hvar_le
    have hrej_le :
        (∑ b : Fin M → Bool, if ¬ (τ * (M : ℝ) ≤ S b) then w b else 0) ≤
          1 / (4 * (M : ℝ) * (p - τ) ^ 2) := by
      have hpos : 0 < ((p - τ) * (M : ℝ)) ^ 2 := by positivity
      calc (∑ b : Fin M → Bool, if ¬ (τ * (M : ℝ) ≤ S b) then w b else 0)
          ≤ ((M : ℝ) / 4) / ((p - τ) * (M : ℝ)) ^ 2 := (le_div_iff₀ hpos).mpr hrej
        _ = 1 / (4 * (M : ℝ) * (p - τ) ^ 2) := by field_simp
    have hcomp :
        (∑ b : Fin M → Bool, if τ * (M : ℝ) ≤ S b then w b else 0) +
          (∑ b : Fin M → Bool, if ¬ (τ * (M : ℝ) ≤ S b) then w b else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hw_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
    linarith
  · intro hpτ
    have hδ : 0 < τ - p := sub_pos.mpr hpτ
    have hacc :
        (∑ b : Fin M → Bool, if τ * (M : ℝ) ≤ S b then w b else 0) *
            ((τ - p) * (M : ℝ)) ^ 2 ≤ (M : ℝ) / 4 := by
      rw [Finset.sum_mul]
      calc ∑ b : Fin M → Bool, (if τ * (M : ℝ) ≤ S b then w b else 0) * ((τ - p) * (M : ℝ)) ^ 2
          ≤ ∑ b : Fin M → Bool, w b * (S b - (M : ℝ) * p) ^ 2 := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            split_ifs with hge
            · refine mul_le_mul_of_nonneg_left ?_ (hw_nn b)
              have h1 : (τ - p) * (M : ℝ) ≤ S b - (M : ℝ) * p := by linarith
              have hpos : 0 ≤ (τ - p) * (M : ℝ) := mul_nonneg hδ.le hM_pos.le
              nlinarith
            · rw [zero_mul]; exact mul_nonneg (hw_nn b) (sq_nonneg _)
        _ ≤ (M : ℝ) / 4 := hvar_le
    have hpos : 0 < ((τ - p) * (M : ℝ)) ^ 2 := by positivity
    calc (∑ b : Fin M → Bool, if τ * (M : ℝ) ≤ S b then w b else 0)
        ≤ ((M : ℝ) / 4) / ((τ - p) * (M : ℝ)) ^ 2 := (le_div_iff₀ hpos).mpr hacc
      _ = 1 / (4 * (M : ℝ) * (τ - p) ^ 2) := by field_simp

private theorem pauliBias_mem_Icc {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    0 ≤ pauliBias ψ ∧ pauliBias ψ ≤ 1 := by
  have hp := measureProb_bellDiffCircuit hψ
  have hle1 :
      measureProb ((bellDiffCircuit n).eval (tensorPower ψ 6)) (bellDiffAcceptSet n) ≤ 1 := by
    rw [measureProb]
    calc ∑ w ∈ bellDiffAcceptSet n, ‖((bellDiffCircuit n).eval (tensorPower ψ 6)).ofLp w‖ ^ 2
        ≤ ∑ w : Fin (n * 6) → Bool, ‖((bellDiffCircuit n).eval (tensorPower ψ 6)).ofLp w‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ‖(bellDiffCircuit n).eval (tensorPower ψ 6)‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
      _ = 1 := by rw [Circuit.norm_eval, norm_tensorPower, hψ, one_pow, one_pow]
  constructor
  · rw [pauliBias_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  · linarith

/-! ### Headline Pseudorandomness Distinguisher Corollary (`main.tex:190-196`) -/

/-- Pseudorandomness distinguisher corollary (`main.tex:190-196`): for every constant `C > 0`,
there exists a polynomial degree `D` (using `6 * (32 * n ^ (2 * D + 1))` copies and the explicit
`(8 * n * (32 * n ^ (2 * D + 1)))`-gate unitary circuit `repeatedBellDiffCircuit`, all gates of
arity `≤ 3`, zero ancillas) and threshold `N₀` such that for all `n ≥ N₀`:
1. every unit `n`-qubit state `|ψ⟩` with `χ(|ψ⟩) ≤ C * log n / log (log n)` is accepted with
   probability at least `1 - 1 / n`;
2. a Haar-random unit vector `|ψ⟩ ~ haarQubits n` is accepted with average probability at most
   `1 / n`. -/
theorem cor_pseudorandom_distinguisher {C : ℝ} (hC : 0 < C) :
    ∃ (D N₀ : ℕ),
      ∀ n ≥ N₀,
        (∀ ψ : Qubits n, ‖ψ‖ = 1 →
          (stabilizerRank ψ : ℝ) ≤ C * Real.log n / Real.log (Real.log n) →
          1 - 1 / (n : ℝ) ≤
            measureProb
              ((repeatedBellDiffCircuit n (32 * n ^ (2 * D + 1))).eval
                (tensorPower ψ (6 * (32 * n ^ (2 * D + 1)))))
              (repeatedBellDiffAcceptSet n (32 * n ^ (2 * D + 1))
                (1 / 2 + 1 / (4 * (n : ℝ) ^ D)))) ∧
        (∫ ψ : Metric.sphere (0 : Qubits n) 1,
          measureProb
            ((repeatedBellDiffCircuit n (32 * n ^ (2 * D + 1))).eval
              (tensorPower ψ.1 (6 * (32 * n ^ (2 * D + 1)))))
            (repeatedBellDiffAcceptSet n (32 * n ^ (2 * D + 1))
              (1 / 2 + 1 / (4 * (n : ℝ) ^ D)))
          ∂haarQubits n ≤ 1 / (n : ℝ)) := by
  let D : ℕ := Nat.ceil (12 * C) + 13
  have hD_ge : 12 * C + 13 ≤ (D : ℝ) := by
    have := Nat.le_ceil (12 * C)
    dsimp only [D]; push_cast; linarith
  -- Choose `N₁` so `log (log (log n)) ≥ max (log (2 * C)) 1` and `log n ≥ 1` and `n ≥ 16`.
  let L₀ : ℝ := Real.exp (Real.exp (max (Real.log (2 * C)) 1))
  let N₁ : ℕ := max 16 (Nat.ceil (Real.exp L₀) + 1)
  -- Choose `N₂` so `8 * (729 * 12^6 + 1) * n^(D+1) / 2^n ≤ 1` for all `n ≥ N₂`.
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (D + 1) / (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (D + 1) (by norm_num)
  have hK_pos : (0 : ℝ) < 8 * (729 * (12 : ℝ) ^ 6 + 1) := by positivity
  obtain ⟨N₂, hN₂⟩ :=
    Metric.tendsto_atTop.mp htend ((8 * (729 * (12 : ℝ) ^ 6 + 1))⁻¹) (by positivity)
  refine ⟨D, max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge16 : 16 ≤ n := le_trans (le_max_left _ _) hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : 1 ≤ n := by omega
  let M : ℕ := 32 * n ^ (2 * D + 1)
  let ε : ℝ := 1 / (4 * (n : ℝ) ^ D)
  let τ : ℝ := 1 / 2 + ε
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  -- Useful log bounds for `n ≥ N₁`.
  have hn_gt_exp : Real.exp L₀ < (n : ℝ) := by
    have h1 : (Nat.ceil (Real.exp L₀) + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn1
    have h2 : Real.exp L₀ ≤ (Nat.ceil (Real.exp L₀) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (Real.exp L₀) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h1
    push_cast at h3
    linarith
  have hL₀_ge_e : Real.exp 1 ≤ L₀ := by
    dsimp only [L₀]
    exact Real.exp_le_exp.mpr (le_trans (le_of_lt (Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      |>.trans_le' (by norm_num))) (Real.exp_le_exp.mpr (le_max_right _ _)))
  have hlogn_gt : L₀ < Real.log n := by
    have := Real.log_lt_log (Real.exp_pos L₀) hn_gt_exp
    rwa [Real.log_exp] at this
  have hlogn_gt1 : 1 < Real.log n := by
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    linarith
  have hloglog_gt : Real.exp (max (Real.log (2 * C)) 1) < Real.log (Real.log n) := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hlogn_gt
    rwa [Real.log_exp] at h1
  have hloglog_pos : 0 < Real.log (Real.log n) := lt_trans (Real.exp_pos _) hloglog_gt
  have hlogloglog_gt : max (Real.log (2 * C)) 1 < Real.log (Real.log (Real.log n)) := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hloglog_gt
    rwa [Real.log_exp] at h1
  constructor
  · -- Part 1: Low stabilizer rank state is accepted with probability `≥ 1 - 1 / n`.
    intro ψ hψ hχ
    have hψ0 : ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [hψ]; norm_num)
    let k : ℕ := stabilizerRank ψ
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (stabilizerRank_pos hψ0)
    -- Show `1 / (n : ℝ) ^ D ≤ pauliBias ψ`.
    have hbias_ge : 1 / (n : ℝ) ^ D ≤ pauliBias ψ := by
      have hB_le : (Real.exp 1 * (2 * (k : ℝ)) ^ (2 * k + 1)) ^ 6 ≤ (n : ℝ) ^ D := by
        -- Compare logs: `6 + 6 * (2k + 1) * log (2k) ≤ D * log n`.
        have h2k_le : 2 * (k : ℝ) ≤ 2 * C * Real.log n / Real.log (Real.log n) := by
          have h1 : (k : ℝ) ≤ C * Real.log n / Real.log (Real.log n) := hχ
          have h2 : 2 * (C * Real.log n / Real.log (Real.log n)) =
              2 * C * Real.log n / Real.log (Real.log n) := by ring
          linarith
        have hlog2k : Real.log (2 * (k : ℝ)) ≤ Real.log (Real.log n) := by
          have h1 : Real.log (2 * (k : ℝ)) ≤
              Real.log (2 * C * Real.log n / Real.log (Real.log n)) :=
            Real.log_le_log (by positivity) h2k_le
          rw [Real.log_div (by positivity) hloglog_pos.ne',
            Real.log_mul (by positivity) (by linarith : Real.log n ≠ 0)] at h1
          have h2 : Real.log (2 * C) ≤ Real.log (Real.log (Real.log n)) :=
            le_of_lt (lt_of_le_of_lt (le_max_left _ _) hlogloglog_gt)
          linarith
        have h2k1_log : (2 * (k : ℝ) + 1) * Real.log (2 * (k : ℝ)) ≤
            (2 * C + 1) * Real.log n := by
          have hlog2k_nn : 0 ≤ Real.log (2 * (k : ℝ)) := by
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast stabilizerRank_pos hψ0
            exact Real.log_nonneg (by linarith)
          calc (2 * (k : ℝ) + 1) * Real.log (2 * (k : ℝ))
              ≤ (2 * C * Real.log n / Real.log (Real.log n) + 1) * Real.log (Real.log n) := by
                refine mul_le_mul (by linarith) hlog2k hlog2k_nn (by positivity)
            _ = 2 * C * Real.log n + Real.log (Real.log n) := by
                field_simp [hloglog_pos.ne']
            _ ≤ 2 * C * Real.log n + Real.log n := by
                have hll : Real.log (Real.log n) ≤ Real.log n - 1 :=
                  Real.log_le_sub_one_of_pos (by linarith)
                linarith
            _ = (2 * C + 1) * Real.log n := by ring
        have hlog_lhs :
            Real.log ((Real.exp 1 * (2 * (k : ℝ)) ^ (2 * k + 1)) ^ 6) ≤
              Real.log ((n : ℝ) ^ D) := by
          rw [Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
            Real.log_pow, Real.log_pow]
          push_cast
          have : (6 : ℝ) * (1 + (2 * (k : ℝ) + 1) * Real.log (2 * (k : ℝ))) ≤
              (D : ℝ) * Real.log n := by
            nlinarith
          exact this
        exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_lhs
      have hinv : ((n : ℝ) ^ D)⁻¹ ≤ (Real.exp 1 * (2 * (k : ℝ)) ^ (2 * k + 1))⁻¹ ^ 6 := by
        rw [inv_pow]
        exact inv_anti₀ (by positivity) hB_le
      rw [one_div]
      exact hinv.trans (pauliBias_ge_of_stabilizerRank hψ)
    -- Apply Chebyshev on `Binomial(M, p)` with `p - τ ≥ ε = 1 / (4 n^D)`.
    have hpb := pauliBias_mem_Icc hψ
    let p : ℝ := 1 / 2 + 1 / 2 * pauliBias ψ
    have hp0 : 0 ≤ p := by dsimp only [p]; linarith
    have hp1 : p ≤ 1 := by dsimp only [p]; linarith
    have hgap : ε ≤ p - τ := by
      dsimp only [p, τ, ε]
      have hhalf : 2 * (1 / (4 * (n : ℝ) ^ D)) = 1 / 2 * (1 / (n : ℝ) ^ D) := by ring
      linarith
    have hτp : τ < p := by linarith
    rw [measureProb_repeatedBellDiffCircuit hψ]
    have hcheb := (binomial_chebyshev_bounds hM_pos hp0 hp1).1 hτp
    have htail : 1 / (4 * (M : ℝ) * (p - τ) ^ 2) ≤ 1 / (n : ℝ) := by
      have h1 : 4 * (M : ℝ) * ε ^ 2 = 8 * (n : ℝ) := by
        dsimp only [M, ε]
        push_cast
        have h2d : (n : ℝ) ^ (2 * D + 1) = ((n : ℝ) ^ D) ^ 2 * (n : ℝ) := by
          rw [pow_succ, mul_comm 2 D, pow_mul]
        rw [h2d]
        field_simp [hn_pos.ne']
        ring
      have h2 : (n : ℝ) ≤ 4 * (M : ℝ) * (p - τ) ^ 2 := by
        have hsq : ε ^ 2 ≤ (p - τ) ^ 2 := by nlinarith
        have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        nlinarith
      exact one_div_le_one_div_of_le hn_pos h2
    linarith
  · -- Part 2: Haar-random unit state is accepted with average probability `≤ 1 / n`.
    have : IsProbabilityMeasure (haarQubits n) := isProbabilityMeasure_haarQubits n
    let P_acc (ψ : Qubits n) : ℝ :=
      measureProb
        ((repeatedBellDiffCircuit n M).eval (tensorPower ψ (6 * M)))
        (repeatedBellDiffAcceptSet n M τ)
    -- Pointwise bound: for every unit `ψ`, `P_acc ψ ≤ 1 / (2 n) + pauliBias ψ / ε`.
    have hpt (ψ : Metric.sphere (0 : Qubits n) 1) :
        P_acc ψ.1 ≤ 1 / (2 * (n : ℝ)) + pauliBias ψ.1 / ε := by
      have hψ : ‖ψ.1‖ = 1 := by simp
      have hpb := pauliBias_mem_Icc hψ
      by_cases hgood : pauliBias ψ.1 ≤ ε
      · let p : ℝ := 1 / 2 + 1 / 2 * pauliBias ψ.1
        have hp0 : 0 ≤ p := by dsimp only [p]; linarith
        have hp1 : p ≤ 1 := by dsimp only [p]; linarith
        have hgap : ε / 2 ≤ τ - p := by dsimp only [p, τ]; linarith
        have hpτ : p < τ := by linarith
        have hcheb : P_acc ψ.1 ≤ 1 / (4 * (M : ℝ) * (τ - p) ^ 2) := by
          dsimp only [P_acc]
          rw [measureProb_repeatedBellDiffCircuit hψ]
          exact (binomial_chebyshev_bounds hM_pos hp0 hp1).2 hpτ
        have htail : 1 / (4 * (M : ℝ) * (τ - p) ^ 2) ≤ 1 / (2 * (n : ℝ)) := by
          have h1 : 4 * (M : ℝ) * (ε / 2) ^ 2 = 2 * (n : ℝ) := by
            dsimp only [M, ε]
            push_cast
            have h2d : (n : ℝ) ^ (2 * D + 1) = ((n : ℝ) ^ D) ^ 2 * (n : ℝ) := by
              rw [pow_succ, mul_comm 2 D, pow_mul]
            rw [h2d]
            field_simp [hn_pos.ne']
            ring
          have h2 : 2 * (n : ℝ) ≤ 4 * (M : ℝ) * (τ - p) ^ 2 := by
            have hsq : (ε / 2) ^ 2 ≤ (τ - p) ^ 2 := by nlinarith
            have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
            nlinarith
          exact one_div_le_one_div_of_le (by positivity) h2
        have hnn : 0 ≤ pauliBias ψ.1 / ε := div_nonneg hpb.1 hε_pos.le
        linarith
      · push Not at hgood
        have hP1 : P_acc ψ.1 ≤ 1 := by
          dsimp only [P_acc, measureProb]
          calc ∑ w ∈ repeatedBellDiffAcceptSet n M τ,
                  ‖((repeatedBellDiffCircuit n M).eval (tensorPower ψ.1 (6 * M))).ofLp w‖ ^ 2
              ≤ ∑ w : Fin (n * (6 * M)) → Bool,
                  ‖((repeatedBellDiffCircuit n M).eval (tensorPower ψ.1 (6 * M))).ofLp w‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
            _ = ‖(repeatedBellDiffCircuit n M).eval (tensorPower ψ.1 (6 * M))‖ ^ 2 :=
                (EuclideanSpace.norm_sq_eq _).symm
            _ = 1 := by rw [Circuit.norm_eval, norm_tensorPower, hψ, one_pow, one_pow]
        have hge1 : 1 ≤ pauliBias ψ.1 / ε := (one_le_div hε_pos).mpr hgood.le
        have hnn : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
        linarith
    -- Continuity and integrability of `P_acc` and `pauliBias` on the compact sphere.
    have hP_cont : Continuous (fun ψ : Metric.sphere (0 : Qubits n) 1 ↦ P_acc ψ.1) := by
      have htp : Continuous (fun ψ : Qubits n ↦ tensorPower ψ (6 * M)) := by
        have hfun : (fun ψ : Qubits n ↦ tensorPower ψ (6 * M)) =
            (WithLp.toLp 2 : ((Fin (n * (6 * M)) → Bool) → ℂ) → Qubits (n * (6 * M))) ∘
              fun ψ w ↦ ∏ j : Fin (6 * M), ψ.ofLp (fun i ↦ w (finProdFinEquiv (i, j))) := by
          funext ψ; ext w; exact tensorPower_apply ψ (6 * M) w
        rw [hfun]
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun w ↦ ?_)
        exact continuous_finsetProd _ fun j _ ↦
          (EuclideanSpace.proj (fun i ↦ w (finProdFinEquiv (i, j)))).continuous
      have hev_cont : Continuous (fun ψ : Qubits n ↦
          (repeatedBellDiffCircuit n M).eval (tensorPower ψ (6 * M))) :=
        (repeatedBellDiffCircuit n M).eval.continuous.comp htp
      have hP_q : Continuous P_acc := by
        dsimp only [P_acc, measureProb]
        refine continuous_finsetSum _ fun w _ ↦ ?_
        exact (((EuclideanSpace.proj w).continuous.comp hev_cont).norm).pow 2
      exact hP_q.comp continuous_subtype_val
    have hbias_cont : Continuous (fun ψ : Metric.sphere (0 : Qubits n) 1 ↦ pauliBias ψ.1) := by
      have hpauli (a : (Fin n → Bool) × (Fin n → Bool)) :
          Continuous (fun ψ : Qubits n ↦ pauliExp a ψ) := by
        have hfun : (fun ψ : Qubits n ↦ pauliExp a ψ) =
            fun ψ ↦ (inner ℂ ψ (unitaryEquiv (pauliOp a) ψ)).re := by
          funext ψ
          have h := congrArg Complex.re (inner_pauliOp_eq_ofReal a ψ)
          simpa using h.symm
        rw [hfun]
        exact Complex.continuous_re.comp
          (continuous_id.inner (unitaryEquiv (pauliOp a)).continuous)
      have h1 : Continuous (fun ψ : Qubits n ↦ pauliBias ψ) := by
        simp_rw [pauliBias_eq]
        exact continuous_const.mul <| continuous_finsetSum _ fun a _ ↦ (hpauli a).pow 6
      exact h1.comp continuous_subtype_val
    have hP_int : Integrable (fun ψ : Metric.sphere (0 : Qubits n) 1 ↦ P_acc ψ.1) (haarQubits n) :=
      hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hbias_int :
        Integrable (fun ψ : Metric.sphere (0 : Qubits n) 1 ↦ pauliBias ψ.1) (haarQubits n) :=
      hbias_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrhs_int :
        Integrable (fun ψ : Metric.sphere (0 : Qubits n) 1 ↦
          1 / (2 * (n : ℝ)) + pauliBias ψ.1 / ε) (haarQubits n) :=
      (integrable_const _).add (hbias_int.div_const ε)
    calc (∫ ψ : Metric.sphere (0 : Qubits n) 1, P_acc ψ.1 ∂haarQubits n)
        ≤ ∫ ψ : Metric.sphere (0 : Qubits n) 1,
            (1 / (2 * (n : ℝ)) + pauliBias ψ.1 / ε) ∂haarQubits n :=
          MeasureTheory.integral_mono hP_int hrhs_int hpt
      _ = 1 / (2 * (n : ℝ)) +
            (∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliBias ψ.1 ∂haarQubits n) / ε := by
          rw [MeasureTheory.integral_add (integrable_const _) (hbias_int.div_const ε),
            MeasureTheory.integral_const, MeasureTheory.integral_div]
          simp
      _ ≤ 1 / (2 * (n : ℝ)) + ((729 * (12 : ℝ) ^ 6 + 1) / (2 : ℝ) ^ n) / ε := by
          gcongr
          exact integral_pauliBias_haarQubits_le hn_ge1
      _ ≤ 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) := by
          have hsmall := hN₂ n hn2
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
          have hbound :
              8 * (729 * (12 : ℝ) ^ 6 + 1) * ((n : ℝ) ^ (D + 1) / (2 : ℝ) ^ n) ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hsmall.le hK_pos.le
            rwa [mul_inv_cancel₀ hK_pos.ne'] at this
          have heq_term :
              ((729 * (12 : ℝ) ^ 6 + 1) / (2 : ℝ) ^ n) / ε =
                (8 * (729 * (12 : ℝ) ^ 6 + 1) * ((n : ℝ) ^ (D + 1) / (2 : ℝ) ^ n)) /
                  (2 * (n : ℝ)) := by
            dsimp only [ε]
            rw [pow_succ]
            field_simp [hn_pos.ne']
            ring
          rw [heq_term]
          gcongr
      _ = 1 / (n : ℝ) := by ring

end Papers.arxiv_2503_04101

end
